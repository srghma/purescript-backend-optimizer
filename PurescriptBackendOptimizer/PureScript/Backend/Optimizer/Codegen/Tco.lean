import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import Std.Data.TreeMap
import Std.Data.TreeSet

namespace PureScript.Backend.Optimizer.Codegen.Tco

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Syntax

abbrev LocalRef := Option Ident × Level

inductive TcoRef
  | TcoTopLevel (qual : Qualified Ident)
  | TcoLocal (ident : Option Ident) (level : Level)
deriving BEq, Ord, Repr

abbrev TcoScopeItem := Ident × Array TcoRef
abbrev TcoScope := List TcoScopeItem
abbrev TcoEnv := Array (TcoRef × Int)

structure TcoPop where
  ident : Ident
  group : Array TcoRef
  index : Int
  stack : List Ident
deriving Repr

structure TcoUsage where
  total : Int
  arities : Std.TreeSet Int
  call : Int
  readWrite : Int
deriving Repr

instance : Inhabited TcoUsage := ⟨{ total := 0, arities := ∅, call := 0, readWrite := 0 }⟩

instance : Append TcoUsage where
  append a b :=
    { total := a.total + b.total
    , arities := a.arities.union b.arities
    , call := a.call + b.call
    , readWrite := a.readWrite + b.readWrite
    }

instance : EmptyCollection TcoUsage where
  emptyCollection := default

structure TcoRole where
  joins : Array TcoRef
  isLoop : Bool
deriving Repr

def noTcoRole : TcoRole := { joins := #[], isLoop := false }

def hasTcoRole (role : TcoRole) : Bool :=
  role.isLoop || !role.joins.isEmpty

structure TcoAnalysis where
  usages : Std.TreeMap TcoRef TcoUsage
  tailCalls : Std.TreeMap TcoRef Int
  role : TcoRole
deriving Repr

instance : Inhabited TcoAnalysis := ⟨{ usages := ∅, tailCalls := ∅, role := noTcoRole }⟩

private def insertWith [Ord α] (m : Std.TreeMap α β) (key : α) (value : β) (f : β → β → β) :
    Std.TreeMap α β :=
  match m.get? key with
  | some prev => m.insert key (f prev value)
  | none => m.insert key value

private def unionWith [Ord α] (lhs rhs : Std.TreeMap α β) (f : β → β → β) : Std.TreeMap α β :=
  rhs.foldl (init := lhs) fun acc key value => insertWith acc key value f

instance : Append TcoAnalysis where
  append a b :=
    { usages := unionWith a.usages b.usages (· ++ ·)
    , tailCalls := unionWith a.tailCalls b.tailCalls (· + ·)
    , role := noTcoRole
    }

instance : EmptyCollection TcoAnalysis where
  emptyCollection := default

inductive TcoExpr where
  | TcoExpr (analysis : TcoAnalysis) (expr : BackendSyntax TcoExpr)
deriving Repr

instance : Inhabited TcoExpr := ⟨.TcoExpr ∅ .PrimUndefined⟩

structure TcoRefBinding where
  ref : TcoRef
  analysis : TcoAnalysis
  arity : Int
deriving Repr

def unTcoExpr : TcoExpr → BackendSyntax TcoExpr
  | .TcoExpr _ expr => expr

def tcoAnalysisOf : TcoExpr → TcoAnalysis
  | .TcoExpr analysis _ => analysis

def overTcoAnalysis (f : TcoAnalysis → TcoAnalysis) : TcoExpr → TcoExpr
  | .TcoExpr analysis expr => .TcoExpr (f analysis) expr

def popTcoScope (ref : TcoRef) (scope : TcoScope) : Option TcoPop :=
  let rec go (stack : List Ident) : TcoScope → Option TcoPop
    | [] => none
    | (ident, group) :: rest =>
        match group.findIdx? (· == ref) with
        | some index =>
            some { ident, group, index := Int.ofNat index, stack }
        | none =>
            go (ident :: stack) rest
  go [] scope

def inTcoScope (ref : TcoRef) : TcoScope → Bool
  | [] => false
  | (_, group) :: rest =>
      if group.contains ref then true else inTcoScope ref rest

def unwindTcoScope (scope : TcoScope) : Option (Ident × List Ident) :=
  let rec go (pop : List Ident) : TcoScope → Option (Ident × List Ident)
    | [] => none
    | (tcoIdent, _) :: rest =>
        if rest.isEmpty then some (tcoIdent, pop) else go (tcoIdent :: pop) rest
  go [] scope

def usedTopLevel (analysis : TcoAnalysis) : Std.TreeSet (Qualified Ident) :=
  analysis.usages.foldl (init := (∅ : Std.TreeSet (Qualified Ident))) fun acc key _ =>
    match key with
    | .TcoTopLevel qual => acc.insert qual
    | .TcoLocal .. => acc

def tcoCall (ident : TcoRef) (arity : Int) (analysis : TcoAnalysis) : TcoAnalysis :=
  let usage : TcoUsage := { total := 1, call := 1, arities := (∅ : Std.TreeSet Int).insert arity, readWrite := 0 }
  { analysis with
      usages := insertWith analysis.usages ident usage (· ++ ·)
      tailCalls := analysis.tailCalls.insert ident 1
  }

def tcoRefEffect (ident : TcoRef) (analysis : TcoAnalysis) : TcoAnalysis :=
  let usage : TcoUsage := { total := 1, call := 0, arities := ∅, readWrite := 1 }
  { analysis with usages := insertWith analysis.usages ident usage (· ++ ·) }

def tcoNoTailCalls (analysis : TcoAnalysis) : TcoAnalysis :=
  { analysis with tailCalls := ∅, role := { analysis.role with joins := #[] } }

def withTcoRole (role : TcoRole) (analysis : TcoAnalysis) : TcoAnalysis :=
  { analysis with role := role }

def isUniformTailCall (analysis : TcoAnalysis) (ref : TcoRef) (arity : Int) : Option Bool := do
  let numTailCalls ← analysis.tailCalls.get? ref
  let usage ← analysis.usages.get? ref
  let arities := usage.arities.toList
  match arities with
  | [n] => some (n == arity && usage.total == numTailCalls)
  | _ => none

def syntacticArity {α : Type} : BackendSyntax α → Option Int
  | .Abs args _ => some (Int.ofNat args.size)
  | .UncurriedAbs args _ => some (Int.ofNat args.size)
  | _ => none

def tcoRefBinding (ref : TcoRef) : TcoExpr → Option TcoRefBinding
  | .TcoExpr _ (.Abs args (.TcoExpr analysis _)) =>
      some { ref, analysis, arity := Int.ofNat args.size }
  | .TcoExpr _ (.UncurriedAbs args (.TcoExpr analysis _)) =>
      some { ref, analysis, arity := Int.ofNat args.size }
  | _ => none

def tcoRefBindings (toTcoRef : Ident → TcoRef) (bindings : Array (Ident × TcoExpr)) :
    Option (Array TcoRefBinding) :=
  bindings.foldl
    (init := some #[])
    (fun acc (ident, expr) => do
      let bindings' ← acc
      let binding ← tcoRefBinding (toTcoRef ident) expr
      some (bindings'.push binding))

def tcoEnvGroup (toTcoRef : Ident → TcoRef) (bindings : Array (Ident × NeutralExpr)) : TcoEnv :=
  bindings.foldl (init := #[]) fun acc (ident, expr) =>
    match expr with
    | .ExprSyntax _ syn =>
        match syntacticArity syn with
        | some arity => acc.push (toTcoRef ident, arity)
        | none => acc
    | .ExprRewrite _ _ => acc

def localTcoRefBindings (level : Level) (bindings : Array (Ident × TcoExpr)) : Option (Array TcoRefBinding) :=
  tcoRefBindings (fun ident => .TcoLocal (some ident) level) bindings

def localTcoEnvGroup (level : Level) (bindings : Array (Ident × NeutralExpr)) : TcoEnv :=
  tcoEnvGroup (fun ident => .TcoLocal (some ident) level) bindings

def topLevelTcoRefBindings (mod : ModuleName) (bindings : Array (Ident × TcoExpr)) : Option (Array TcoRefBinding) :=
  tcoRefBindings (fun ident => .TcoTopLevel { moduleName := some mod, value := ident }) bindings

def topLevelTcoEnvGroup (mod : ModuleName) (bindings : Array (Ident × NeutralExpr)) : TcoEnv :=
  tcoEnvGroup (fun ident => .TcoTopLevel { moduleName := some mod, value := ident }) bindings

def isTailCalledIn (analysis : TcoAnalysis) (group : Array TcoRefBinding) : Bool :=
  let tailCalled :=
    group.foldl (init := #[]) fun acc binding =>
      match isUniformTailCall analysis binding.ref binding.arity with
      | some value => acc.push value
      | none => acc
  !tailCalled.isEmpty && tailCalled.all id

def tcoRoleIsLoop (group : Array TcoRefBinding) : Bool :=
  group.all fun binding => isTailCalledIn binding.analysis group

private def nubRefs (refs : Array TcoRef) : Array TcoRef :=
  (refs.foldl (init := ((∅ : Std.TreeSet TcoRef), #[])) fun (seen, out) ref =>
    if seen.contains ref then
      (seen, out)
    else
      (seen.insert ref, out.push ref)).2

def tcoRoleJoins (env : TcoEnv) (analysis : TcoAnalysis) (group : Array TcoRefBinding) : Array TcoRef :=
  if !isTailCalledIn analysis group then
    #[]
  else
    nubRefs <| group.foldl (init := #[]) fun acc binding =>
      acc ++ env.foldl (init := #[]) fun acc' (ref, arity) =>
        match isUniformTailCall binding.analysis ref arity with
        | some true => acc'.push ref
        | _ => acc'

private def foldTcoArray (xs : Array TcoExpr) : TcoAnalysis :=
  xs.foldl (init := (∅ : TcoAnalysis)) fun acc x => acc ++ tcoAnalysisOf x

private def foldPairArray (xs : Array (Pair TcoExpr)) : TcoAnalysis :=
  xs.foldl (init := (∅ : TcoAnalysis)) fun acc pair =>
    acc ++ tcoAnalysisOf pair.fst ++ tcoAnalysisOf pair.snd

partial def analyze (env : TcoEnv) : NeutralExpr → TcoExpr
  | .ExprSyntax _ expr =>
      match expr with
      | .Var ident =>
          .TcoExpr (tcoCall (.TcoTopLevel ident) 0 ∅) (.Var ident)
      | .Local ident level =>
          .TcoExpr (tcoCall (.TcoLocal ident level) 0 ∅) (.Local ident level)
      | .App hd tl =>
          match hd with
          | .ExprSyntax _ (.Local ident level) =>
              let hd' := analyze env hd
              let tl' := tl.map (overTcoAnalysis tcoNoTailCalls <| analyze env ·)
              let analysis := tcoCall (.TcoLocal ident level) (Int.ofNat tl'.size) (foldTcoArray tl')
              .TcoExpr analysis (.App hd' tl')
          | .ExprSyntax _ (.Var ident) =>
              let hd' := analyze env hd
              let tl' := tl.map (overTcoAnalysis tcoNoTailCalls <| analyze env ·)
              let analysis := tcoCall (.TcoTopLevel ident) (Int.ofNat tl'.size) (foldTcoArray tl')
              .TcoExpr analysis (.App hd' tl')
          | _ =>
              let expr' := expr.map (analyze env)
              .TcoExpr (tcoNoTailCalls (foldTcoArray (#[analyze env hd] ++ tl.map (analyze env ·)))) expr'
      | .UncurriedApp hd tl =>
          match hd with
          | .ExprSyntax _ (.Local ident level) =>
              let hd' := analyze env hd
              let tl' := tl.map (overTcoAnalysis tcoNoTailCalls <| analyze env ·)
              let analysis := tcoCall (.TcoLocal ident level) (Int.ofNat tl'.size) (foldTcoArray tl')
              .TcoExpr analysis (.UncurriedApp hd' tl')
          | .ExprSyntax _ (.Var ident) =>
              let hd' := analyze env hd
              let tl' := tl.map (overTcoAnalysis tcoNoTailCalls <| analyze env ·)
              let analysis := tcoCall (.TcoTopLevel ident) (Int.ofNat tl'.size) (foldTcoArray tl')
              .TcoExpr analysis (.UncurriedApp hd' tl')
          | _ =>
              let expr' := expr.map (analyze env)
              .TcoExpr (tcoNoTailCalls (foldTcoArray (#[analyze env hd] ++ tl.map (analyze env ·)))) expr'
      | .PrimEffect (.EffectRefRead ref) =>
          match ref with
          | .ExprSyntax _ (.Local ident level) =>
              let ref' := analyze env ref
              let analysis := tcoRefEffect (.TcoLocal ident level) ∅
              .TcoExpr analysis (.PrimEffect (.EffectRefRead ref'))
          | _ =>
              let expr' := expr.map (analyze env)
              .TcoExpr (tcoNoTailCalls (foldTcoArray #[analyze env ref])) expr'
      | .PrimEffect (.EffectRefWrite ref val) =>
          match ref with
          | .ExprSyntax _ (.Local ident level) =>
              let ref' := analyze env ref
              let val' := analyze env val
              let analysis := tcoRefEffect (.TcoLocal ident level) (tcoAnalysisOf val')
              .TcoExpr analysis (.PrimEffect (.EffectRefWrite ref' val'))
          | _ =>
              let expr' := expr.map (analyze env)
              .TcoExpr (tcoNoTailCalls (foldTcoArray #[analyze env ref, analyze env val])) expr'
      | .Branch branches deflt =>
          let branches' := branches.map fun pair =>
            { fst := overTcoAnalysis tcoNoTailCalls (analyze env pair.fst), snd := analyze env pair.snd }
          let deflt' := analyze env deflt
          .TcoExpr (foldPairArray branches' ++ tcoAnalysisOf deflt') (.Branch branches' deflt')
      | .Let ident level binding body =>
          let binding' := analyze env binding
          let body' := analyze env body
          let expr' := BackendSyntax.Let ident level binding' body'
          let refBinding := tcoRefBinding (.TcoLocal ident level) binding'
          let joins :=
            match refBinding with
            | some rb => tcoRoleJoins env (tcoAnalysisOf body') #[rb]
            | none => #[]
          let role : TcoRole := { isLoop := false, joins := joins }
          match refBinding with
          | some rb =>
              if hasTcoRole role then
                .TcoExpr (withTcoRole role (rb.analysis ++ tcoAnalysisOf body')) expr'
              else
                .TcoExpr (tcoNoTailCalls (tcoAnalysisOf binding') ++ tcoAnalysisOf body') expr'
          | none =>
              .TcoExpr (tcoNoTailCalls (tcoAnalysisOf binding') ++ tcoAnalysisOf body') expr'
      | .LetRec level bindings body =>
          let group := localTcoEnvGroup level bindings
          let env' := group ++ env
          let bindings' := bindings.map fun (ident, value) => (ident, analyze env' value)
          let body' := analyze env' body
          let expr' := BackendSyntax.LetRec level bindings' body'
          let refBindings := localTcoRefBindings level bindings'
          let isLoop := refBindings.map tcoRoleIsLoop |>.getD false
          let joins := refBindings.map (tcoRoleJoins env (tcoAnalysisOf body')) |>.getD #[]
          let role : TcoRole := { isLoop, joins }
          if hasTcoRole role then
            let analysis :=
              refBindings.map (·.foldl (init := (∅ : TcoAnalysis)) fun acc binding => acc ++ binding.analysis) |>.getD ∅
            .TcoExpr (withTcoRole role (analysis ++ tcoAnalysisOf body')) expr'
          else
            let bindingAnalysis := bindings'.foldl (init := (∅ : TcoAnalysis)) fun acc (_, value) => acc ++ tcoAnalysisOf value
            .TcoExpr (tcoNoTailCalls bindingAnalysis ++ tcoAnalysisOf body') expr'
      | _ =>
          let expr' := expr.map (analyze env)
          let analysis :=
            tcoNoTailCalls <|
              match expr' with
              | .Var _ | .Local _ _ | .PrimUndefined | .Fail _ => ∅
              | .Lit lit =>
                  (litChildren lit).foldl (init := (∅ : TcoAnalysis)) fun acc expr'' => acc ++ tcoAnalysisOf expr''
              | .App fn args
              | .UncurriedApp fn args
              | .UncurriedEffectApp fn args =>
                  foldTcoArray (#[fn] ++ args)
              | .Abs _ body
              | .UncurriedAbs _ body
              | .UncurriedEffectAbs _ body
              | .EffectPure body
              | .EffectDefer body =>
                  tcoAnalysisOf body
              | .Accessor expr'' _ => tcoAnalysisOf expr''
              | .Update expr'' props =>
                  props.foldl (init := tcoAnalysisOf expr'') fun acc prop => acc ++ tcoAnalysisOf prop.value
              | .CtorSaturated _ _ _ _ fields =>
                  fields.foldl (init := (∅ : TcoAnalysis)) fun acc (_, value) => acc ++ tcoAnalysisOf value
              | .CtorDef _ _ _ _ => ∅
              | .LetRec _ bindings'' body'' =>
                  bindings''.foldl (init := tcoAnalysisOf body'') fun acc (_, value) => acc ++ tcoAnalysisOf value
              | .Let _ _ value body''
              | .EffectBind _ _ value body'' =>
                  tcoAnalysisOf value ++ tcoAnalysisOf body''
              | .Branch branches'' deflt'' =>
                  foldPairArray branches'' ++ tcoAnalysisOf deflt''
              | .PrimOp op =>
                  match op with
                  | .Op1 _ value => tcoAnalysisOf value
                  | .Op2 _ left right => tcoAnalysisOf left ++ tcoAnalysisOf right
              | .PrimEffect effect =>
                  match effect with
                  | .EffectRefNew value => tcoAnalysisOf value
                  | .EffectRefRead ref => tcoAnalysisOf ref
                  | .EffectRefWrite ref value => tcoAnalysisOf ref ++ tcoAnalysisOf value
          .TcoExpr analysis expr'
  | .ExprRewrite _ _ =>
      .TcoExpr ∅ .PrimUndefined

end PureScript.Backend.Optimizer.Codegen.Tco
