module
public import Batteries.Data.HashMap
public import Std.Data.HashSet
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptBackendOptimizer.Syntax
public import PurescriptBackendOptimizer.Pair
public import PurescriptLanguageCstParser.Types.PType
@[expose] public section

namespace PurescriptBackendOptimizer.Analysis

open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Syntax
open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open NonEmpty.ArrayUtil
open NonEmpty.ArrayCorrectByConstruction

inductive Complexity
  | Trivial
  | Deref
  | KnownSize
  | NonTrivial
  deriving BEq, Ord, Repr
instance : Inhabited Complexity := ⟨.Trivial⟩
instance : LE Complexity := leOfOrd
instance : Max Complexity := maxOfLe
-- instance : Add Complexity where add := max

inductive Capture
  | CaptureNone
  | CaptureBranch
  | CaptureClosure
  deriving BEq, Ord, Repr
instance : Inhabited Capture := ⟨.CaptureNone⟩
instance : LE Capture := leOfOrd
instance : Max Capture := maxOfLe
-- instance : Add Capture where add := max

structure Usage where
  total : Nat
  captured : Capture
  arities : Std.HashSet Nat
  call : Nat
  access : Nat
  «case» : Nat
  update : Nat
  deriving Repr

instance : BEq Usage where
  beq a b :=
    a.total == b.total &&
    a.captured == b.captured &&
    a.arities.toList == b.arities.toList &&
    a.call == b.call &&
    a.access == b.access &&
    a.«case» == b.«case» &&
    a.update == b.update

instance : Inhabited Usage where default := {
  total := 0
  captured := default
  arities := ∅
  call := 0
  access := 0
  «case» := 0
  update := 0
}

def Usage.merge (a b : Usage) : Usage :=
  {
    total := a.total + b.total
    captured := a.captured |> max <| b.captured
    arities := a.arities.union b.arities
    call := a.call + b.call
    access := a.access + b.access
    «case» := a.«case» + b.«case»
    update := a.update + b.update
  }

-- instance : Add Usage where
--   add := Usage.merge

inductive ResultTerm
  | KnownNeutral
  | Unknown
  deriving BEq, Ord, Repr
instance : Inhabited ResultTerm := ⟨.KnownNeutral⟩
instance : LE ResultTerm := leOfOrd
instance : Max ResultTerm := maxOfLe
-- instance : Add ResultTerm where add := max

structure BackendAnalysis where
  usages : Std.HashMap Level Usage
  size : Nat
  complexity : Complexity
  args : Array Usage
  rewrite : Bool
  deps : Std.HashSet (Qualified Ident)
  result : ResultTerm
  externs : Bool
  deriving Repr

instance : BEq BackendAnalysis where
  beq a b :=
    a.usages.toList == b.usages.toList &&
    a.size == b.size &&
    a.complexity == b.complexity &&
    a.args == b.args &&
    a.rewrite == b.rewrite &&
    a.deps.toList == b.deps.toList &&
    a.result == b.result &&
    a.externs == b.externs

instance : Inhabited BackendAnalysis where default := {
  usages := ∅
  size := 0
  complexity := default
  args := #[]
  rewrite := false
  deps := ∅
  result := default
  externs := false
}

def backendAnalysisUsagesMerge (a b : Std.HashMap Level Usage) : Std.HashMap Level Usage :=
  Std.HashMap.mergeWith (fun _ va vb => va.merge vb) a b

def BackendAnalysis.merge (a b : BackendAnalysis) : BackendAnalysis :=
  {
    usages := backendAnalysisUsagesMerge a.usages b.usages
    size := a.size + b.size
    complexity := a.complexity |> max <| b.complexity
    args := #[]
    rewrite := a.rewrite || b.rewrite
    deps := a.deps.union b.deps
    result := a.result |> max <| b.result
    externs := a.externs || b.externs
  }

class HasAnalysis (a : Type) where
  analysisOf : a -> BackendAnalysis

def resultOf [HasAnalysis a] (x : a) : ResultTerm := (HasAnalysis.analysisOf x).result


namespace BackendAnalysis
def bound (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.erase level }

def boundArg (level : Level) (a : BackendAnalysis) : BackendAnalysis := -- put from one to other
  { a with
    usages := a.usages.erase level
    args   :=
    let u := a.usages.getD level (default : Usage)
    a.args.insertIdx 0 u
  }

def boundArgs (levels : Array Level) (a : BackendAnalysis) : BackendAnalysis :=
  let newUsages := levels.foldl (fun us lvl => us.erase lvl) a.usages
  let newArgs := levels.map (fun lvl => a.usages.getD lvl default)
  { a with usages := newUsages, args := newArgs ++ a.args }

def withArgs (args : Array Usage) (a : BackendAnalysis) : BackendAnalysis := { a with args }
def withRewrite (a : BackendAnalysis) : BackendAnalysis := { a with rewrite := true }

def used (level : Level) : BackendAnalysis :=
  { (default : BackendAnalysis) with
    usages := (∅ : Std.HashMap Level Usage).insert level
      { (default : Usage) with total := 1 } }

def accessed (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify level (fun u => { u with access := u.access + 1 }) }

def withLocalSyntax [HasSyntax a] (hd : a) (f : Level → BackendAnalysis → BackendAnalysis) (analysis : BackendAnalysis) : BackendAnalysis :=
  match HasSyntax.syntaxOf hd with
  | some (.Local _ lvl) => f lvl analysis
  | _ => analysis

def cased (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify level (fun u => { u with «case» := u.«case» + 1 }) }

def updated (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify level (fun u => { u with update := u.update + 1 }) }

def usedDep (dep : Qualified Ident) (a : BackendAnalysis) : BackendAnalysis :=
  { a with deps := a.deps.insert dep }

def bump (a : BackendAnalysis) : BackendAnalysis := { a with size := a.size + 1 }

def complex (c : Complexity) (a : BackendAnalysis) : BackendAnalysis :=
  { a with complexity := a.complexity |> max <| c }

def capture (cap : Capture) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.fold (fun m k u => m.insert k { u with captured := cap }) ∅ }

def callArity (lvl : Level) (arity : Nat) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify lvl (fun u =>
    { u with arities := u.arities.insert arity, call := u.call + 1 }) }

def withResult (r : ResultTerm) (a : BackendAnalysis) : BackendAnalysis := { a with result := r }

def withClosure (a : BackendAnalysis) : BackendAnalysis :=
  capture .CaptureClosure a

def withEffect (a : BackendAnalysis) : BackendAnalysis :=
  withResult .Unknown (withClosure a)

def withAbs (args : Array LocalRef) (a : BackendAnalysis) : BackendAnalysis :=
  withResult .KnownNeutral <|
    complex .KnownSize <|
    withClosure <|
    boundArgs (args.map (·.level)) a

def externsMark (a : BackendAnalysis) : BackendAnalysis := { a with externs := true }

end BackendAnalysis

open BackendAnalysis

def analyzeDefault [HasAnalysis a] (expr : BackendSyntax a) : BackendAnalysis :=
  bump (expr.foldMap merge (default : BackendAnalysis) HasAnalysis.analysisOf)

def analyzeLet [HasAnalysis α] (lvl : Level) (val body : α) : BackendAnalysis :=
  withResult (resultOf body) <|
    complex .NonTrivial <|
    bump <|
    HasAnalysis.analysisOf val |> merge (bound lvl (HasAnalysis.analysisOf body))

def analyzeLetRec [HasAnalysis α] (lvl : Level) (as : NonEmptyArray (Ident × α)) (b : α) : BackendAnalysis :=
  withResult (resultOf b) <|
    complex .NonTrivial <|
    bound lvl <|
    bump <|
    as.foldMap merge (fun (_, value) => HasAnalysis.analysisOf value) |> merge (HasAnalysis.analysisOf b)

def analyzeEffectBind [HasAnalysis α] (lvl : Level) (a b : α) (isBlock : Bool) : BackendAnalysis :=
  let analysis := bump (HasAnalysis.analysisOf a |> merge (bound lvl (HasAnalysis.analysisOf b)))
  let analysis := if isBlock then analysis else withClosure analysis
  withResult .Unknown (complex .NonTrivial analysis)

def analyzeEffectPure [HasAnalysis α] (a : α) (isBlock : Bool) : BackendAnalysis :=
  let analysis := bump (HasAnalysis.analysisOf a)
  let analysis := if isBlock then analysis else withClosure analysis
  withResult .Unknown analysis

def analyzeEffectDefer [HasAnalysis α] (a : α) (isBlock : Bool) : BackendAnalysis :=
  analyzeEffectPure a isBlock

def analyzeUncurriedAbs [HasAnalysis α] (args : Array LocalRef) (expr : BackendSyntax α) : BackendAnalysis :=
  withAbs args (analyzeDefault expr)

def analyzeUncurriedApp [HasAnalysis α] [HasSyntax α] (hd : α) (tl_size : Nat) (expr : BackendSyntax α) : BackendAnalysis :=
  let analysis := withResult .Unknown <| complex .NonTrivial <| analyzeDefault expr
  withLocalSyntax hd (fun lvl => callArity lvl tl_size) analysis

def analyzeUncurriedEffectApp [HasAnalysis α] [HasSyntax α] (hd : α) (tl_size : Nat) (expr : BackendSyntax α) (isBlock : Bool) : BackendAnalysis :=
  if isBlock then
    analyzeUncurriedApp hd tl_size expr
  else
    let analysis := withEffect <| complex .NonTrivial <| analyzeDefault expr
    withLocalSyntax hd (fun lvl => callArity lvl tl_size) analysis

def analyzePrimEffect [HasAnalysis α] (expr : BackendSyntax α) (isBlock : Bool) : BackendAnalysis :=
  let analysis := complex .NonTrivial <| analyzeDefault expr
  let analysis := if isBlock then analysis else capture .CaptureClosure analysis
  withResult .Unknown analysis

def analyze [HasAnalysis a] [HasSyntax a]
  (externAnalysis : Qualified Ident → Option String → Option BackendAnalysis)
  (expr : BackendSyntax a) : BackendAnalysis :=
  match expr with
  | .Var qi =>
    let analysis := bump (externsMark (usedDep qi (default : BackendAnalysis)))
    match externAnalysis qi none with
    | some ext => withArgs ext.args analysis
    | none => analysis
  | .Local _ lvl =>
    bump (used lvl)
  | .Let _ lvl a b =>
    analyzeLet lvl a b
  | .LetRec lvl as b =>
    analyzeLetRec lvl as b
  | .EffectBind _ lvl a b =>
    analyzeEffectBind lvl a b false
  | .EffectPure a =>
    analyzeEffectPure a false
  | .EffectDefer a =>
    analyzeEffectDefer a false
  | .Abs args _ =>
    analyzeUncurriedAbs args.toArr expr
  | .UncurriedAbs args _ =>
    analyzeUncurriedAbs args expr
  | .UncurriedApp hd tl =>
    analyzeUncurriedApp hd tl.size expr
  | .UncurriedEffectAbs args _ =>
    analyzeUncurriedAbs args expr
  | .UncurriedEffectApp hd tl =>
    analyzeUncurriedEffectApp hd tl.size expr false
  | .App hd tl =>
    let hdAnalysis := HasAnalysis.analysisOf hd
    let remainingArgs := hdAnalysis.args.extract tl.size hdAnalysis.args.size
    let analysis :=
      if remainingArgs.isEmpty then
        complex .NonTrivial (analyzeDefault expr)
      else
        analyzeDefault expr
    let analysis := bump (withResult .Unknown analysis)
    withLocalSyntax hd (fun lvl => callArity lvl tl.size) analysis
  | .Update hd _ =>
    let analysis := withResult .Unknown <| complex .NonTrivial <| analyzeDefault expr
    withLocalSyntax hd updated analysis
  | .CtorSaturated qi _ _ _ cs =>
    withResult .KnownNeutral <|
      bump <|
      usedDep qi <|
      NonEmpty.ArrayUtil.foldMap merge (fun (_, val) => HasAnalysis.analysisOf val) (default : BackendAnalysis) cs
  | .CtorDef _ _ _ _ =>
    complex .NonTrivial (analyzeDefault expr)
  | .Branch bs def_expr =>
    let result := bs.foldMap max (fun p => resultOf p.snd)
    let analysis := HasAnalysis.analysisOf bs.head.fst
      |> merge (capture .CaptureBranch (HasAnalysis.analysisOf bs.head.snd))
      |> merge (capture .CaptureBranch (NonEmpty.ArrayUtil.foldMap merge (fun p => p.foldMap merge HasAnalysis.analysisOf) (default : BackendAnalysis) bs.tail))
      |> merge (capture .CaptureBranch (HasAnalysis.analysisOf def_expr))
    withResult result <| complex .NonTrivial analysis
  | .Fail _ =>
    complex .NonTrivial (analyzeDefault expr)
  | .PrimOp op =>
    let analysis := withResult .Unknown <| complex .NonTrivial <| analyzeDefault expr
    match op with
    | .Op1 (.OpIsTag qi) b =>
      match HasSyntax.syntaxOf b with
      | some (.Local _ lvl) => cased lvl (usedDep qi analysis)
      | _ => usedDep qi analysis
    | _ => analysis
  | .PrimEffect _ =>
    analyzePrimEffect expr false
  | .PrimUndefined =>
    analyzeDefault expr
  | .Accessor hd acc =>
    let analysis := match acc with
      | .GetCtorField qi .. => withResult .Unknown (usedDep qi (analyzeDefault expr))
      | _ => withResult .Unknown (analyzeDefault expr)
    match HasSyntax.syntaxOf hd with
    | some (.Accessor ..) => analysis
    | some (.Local _ lvl) => accessed lvl (complex .Deref analysis)
    | some (.Var qi) =>
      match acc with
      | .GetProp prop =>
        match externAnalysis qi (some prop) with
        | some ext => withArgs ext.args (complex .Trivial analysis)
        | _ => complex .Trivial analysis
      | _ => complex .Trivial analysis
    | _ => complex .Deref analysis
  | .Lit lit =>
    let analysis := withResult .KnownNeutral (analyzeDefault expr)
    match lit with
    | .LitArray as =>
      if as.size > 0 then complex .KnownSize analysis else analysis
    | .LitRecord ps =>
      if ps.size > 0 then complex .KnownSize analysis else analysis
    | .LitString str =>
      if str.length > 128 then complex .KnownSize analysis else analysis
    | _ => analysis

def analyzeEffectBlock [HasAnalysis a] [HasSyntax a]
  (externAnalysis : Qualified Ident → Option String → Option BackendAnalysis)
  (expr : BackendSyntax a) : BackendAnalysis :=
  match expr with
  | .Let _ lvl a b =>
    analyzeLet lvl a b
  | .LetRec lvl as b =>
    analyzeLetRec lvl as b
  | .EffectBind _ lvl a b =>
    analyzeEffectBind lvl a b true
  | .EffectPure a =>
    analyzeEffectPure a true
  | .EffectDefer a =>
    analyzeEffectDefer a true
  | .UncurriedEffectApp hd tl =>
    analyzeUncurriedEffectApp hd tl.size expr true
  | .PrimEffect _ =>
    analyzePrimEffect expr true
  | _ =>
    analyze externAnalysis expr

end PurescriptBackendOptimizer.Analysis
