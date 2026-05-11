module
public import Std.Data.TreeMap
public import Std.Data.TreeSet
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptBackendOptimizer.Syntax
public import PurescriptBackendOptimizer.Pair
public import PurescriptBackendOptimizer.Analysis
public import PurescriptLanguageCstParser.Types.PType
@[expose] public section

namespace PurescriptBackendOptimizer.Semantics

open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Syntax
open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open NonEmpty.ArrayUtil
open NonEmpty.ArrayCorrectByConstruction
open PurescriptBackendOptimizer.Analysis

inductive EvalRef where
  | EvalExtern (name : Qualified Ident)
  | EvalLocal (ident : Option Ident) (level : Level)
deriving BEq, Ord, Hashable, Repr

inductive InlineAccessor where
  | InlineProp (name : String)
  | InlineSpineProp (name : String)
  | InlineRef
deriving BEq, Ord, Hashable, Repr

inductive InlineDirective where
  | InlineDefault
  | InlineNever
  | InlineAlways
  | InlineArity (arity : Nat)
deriving BEq, Repr

abbrev InlineDirectiveMap := Std.TreeMap EvalRef (Std.TreeMap InlineAccessor InlineDirective)

structure CtorMeta where
  fields : Array String
  tag : Int
deriving BEq, Repr

structure DataTypeMeta where
  constructors : Std.TreeMap Ident CtorMeta
  size : Int
deriving BEq, Repr

mutual
  inductive BackendExpr where
    | ExprSyntax (ann : BackendAnalysis) (syn : BackendSyntax BackendExpr)
    | ExprRewrite (ann : BackendAnalysis) (rw : BackendRewrite)

  inductive BackendRewrite where
    | RewriteInline (ident : Option Ident) (level : Level) (value : BackendExpr) (body : BackendExpr)
    | RewriteUncurry (ident : Option Ident) (level : Level) (args : Array (Option Ident × Level)) (value : BackendExpr) (body : BackendExpr)
    | RewriteStop (name : Qualified Ident)
    | RewriteUnpackOp (ident : Option Ident) (level : Level) (op : UnpackOp) (body : BackendExpr)
    | RewriteDistBranchesLet (ident : Option Ident) (level : Level) (branches : Array (Pair BackendExpr)) (value : BackendExpr) (body : BackendExpr)
    | RewriteDistBranchesOp (branches : Array (Pair BackendExpr)) (default : BackendExpr) (op : DistOp)

  inductive UnpackOp where
    | UnpackRecord (props : Array (BackendProp BackendExpr))
    | UnpackUpdate (expression : BackendExpr) (updates : Array (BackendProp BackendExpr))
    | UnpackArray (elements : Array BackendExpr)
    | UnpackData (name : Qualified Ident) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fields : Array (String × BackendExpr))

  inductive DistOp where
    | DistApp (arguments : Array BackendExpr)
    | DistUncurriedApp (arguments : Array BackendExpr)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (right : BackendExpr)
    | DistPrimOp2R (left : BackendExpr) (op : BackendOperator2)
end

instance : Inhabited BackendExpr := ⟨.ExprSyntax default .PrimUndefined⟩

instance : HasAnalysis BackendExpr where
  analysisOf
    | .ExprSyntax ann _ => ann
    | .ExprRewrite ann _ => ann

instance : HasSyntax BackendExpr where
  syntaxOf
    | .ExprSyntax _ syn => some syn
    | .ExprRewrite _ _ => none

abbrev NeutralExpr := BackendExpr

inductive ExternImpl where
  | ExternExpr (deps : Array (Qualified Ident)) (expr : NeutralExpr)
  | ExternDict (deps : Array (Qualified Ident)) (props : Array (BackendProp (BackendAnalysis × NeutralExpr)))
  | ExternCtor (datatypeMeta : DataTypeMeta) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fieldNames : Array String)

inductive LocalBinding (a : Type) where
  | One (value : a)
  | Group (bindings : Array (Ident × (Unit → a)))

mutual
  structure SemEnv where
    currentModule : ModuleName
    locals : Array (LocalBinding BackendSemantics)
    directives : InlineDirectiveMap

  inductive MkFnSem where
    | MkFnApplied (value : BackendSemantics)
    | MkFnNext (ident : Option Ident) (capturedEnv : SemEnv) (body : BackendExpr)
    | MkFnNextApply (remaining : Nat) (sem : BackendSemantics) (capturedEnv : SemEnv)

  inductive ExternSpine where
    | ExternApp (spine : Array BackendSemantics)
    | ExternUncurriedApp (spine : Array BackendSemantics)
    | ExternAccessor (accessor : BackendAccessor)
    | ExternPrimOp (op : BackendOperator1)

  inductive SemBranchContext where
    | DistApp (arguments : Array BackendSemantics)
    | DistUncurriedApp (arguments : Array BackendSemantics)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (rhs : BackendSemantics)
    | DistPrimOp2R (lhs : BackendSemantics) (op : BackendOperator2)
    | DistLet (macroEnv : SemEnv) (ident : Option Ident) (level : Level) (body : BackendExpr)
    | MkFnNext (macroEnv : SemEnv) (ident : Option Ident) (level : Level) (body : BackendExpr)
    | MkUncurriedAppRewrite (macroEnv : SemEnv) (spine : Array BackendSemantics)

  inductive BackendSemantics where
    | SemRef (ref : EvalRef) (spine : Array ExternSpine) (next : Unit → BackendSemantics)
    | SemLam (ident : Option Ident) (capturedEnv : SemEnv) (body : BackendExpr)
    | SemMkFn (fn : MkFnSem)
    | SemMkEffectFn (fn : MkFnSem)
    | SemLet (ident : Option Ident) (value : BackendSemantics) (capturedEnv : SemEnv) (body : BackendExpr) (ctxs : List SemBranchContext)
    | SemLetRec (capturedEnv : SemEnv) (bindings : Array (Ident × BackendExpr)) (body : BackendExpr) (ctxs : List SemBranchContext)
    | SemEffectBind (ident : Option Ident) (value : BackendSemantics) (capturedEnv : SemEnv) (body : BackendExpr) (ctxs : List SemBranchContext)
    | SemEffectPure (value : BackendSemantics)
    | SemEffectDefer (capturedEnv : SemEnv) (body : BackendExpr)
    | SemBranch (branches : Array ((Unit → BackendSemantics) × (Unit → BackendSemantics))) (default : Unit → BackendSemantics) (ctxs : List SemBranchContext)
    | SemAssocOp (op : Sum (Qualified Ident) BackendOperator2) (args : Array BackendSemantics)
    | NeutLocal (ident : Option Ident) (level : Level)
    | NeutVar (name : Qualified Ident)
    | NeutStop (name : Qualified Ident)
    | NeutData (name : Qualified Ident) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fields : Array (String × BackendSemantics))
    | NeutCtorDef (name : Qualified Ident) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fieldNames : Array String)
    | NeutApp (fn : BackendSemantics) (args : Array BackendSemantics)
    | NeutAccessor (expr : BackendSemantics) (accessor : BackendAccessor)
    | NeutUpdate (expr : BackendSemantics) (updates : Array (BackendProp BackendSemantics))
    | NeutLit (lit : Literal BackendSemantics)
    | NeutFail (msg : String)
    | NeutUncurriedApp (fn : BackendSemantics) (args : Array BackendSemantics)
    | NeutUncurriedEffectApp (fn : BackendSemantics) (args : Array BackendSemantics)
    | NeutPrimOp (op : BackendOperator BackendSemantics)
    | NeutPrimEffect (effect : BackendEffect BackendSemantics)
    | NeutPrimUndefined
    | NeutCurriedAppRewrite (capturedEnv : SemEnv) (fn : BackendSemantics) (acc : Array BackendSemantics) (remaining : Nat)
end

instance : Inhabited BackendSemantics := ⟨.NeutPrimUndefined⟩
instance : Inhabited MkFnSem := ⟨.MkFnApplied .NeutPrimUndefined⟩
instance : Inhabited SemBranchContext := ⟨.DistAccessor (.GetProp "")⟩

abbrev ImplMap := Std.TreeMap (Qualified Ident) (BackendAnalysis × ExternImpl)

structure Env where
  currentModule : ModuleName
  locals : Array (LocalBinding BackendSemantics)
  directives : InlineDirectiveMap
  implementations : ImplMap
  foreignSemantics : Std.TreeMap (Qualified Ident) (SemEnv → Qualified Ident → Array ExternSpine → Option BackendSemantics)

abbrev ForeignEval := SemEnv → Qualified Ident → Array ExternSpine → Option BackendSemantics

def Env.toSemEnv (env : Env) : SemEnv :=
  { currentModule := env.currentModule, locals := env.locals, directives := env.directives }

def Env.withSemEnv (env : Env) (semEnv : SemEnv) : Env :=
  { env with currentModule := semEnv.currentModule, locals := semEnv.locals, directives := semEnv.directives }

def lookupLocal (env : Env) (level : Level) : Option (LocalBinding BackendSemantics) :=
  env.locals[level.value.toNat]?

def bindLocal (env : Env) (sem : LocalBinding BackendSemantics) : Env :=
  { env with locals := env.locals.push sem }

def insertDirective (ref : EvalRef) (acc : InlineAccessor) (dir : InlineDirective) (m : InlineDirectiveMap) : InlineDirectiveMap :=
  match m.get? ref with
  | some dirs => m.insert ref (dirs.insert acc dir)
  | none => m.insert ref ((∅ : Std.TreeMap InlineAccessor InlineDirective).insert acc dir)

def addStop (env : Env) (ref : EvalRef) (acc : InlineAccessor) : Env :=
  { env with directives := insertDirective ref acc .InlineNever env.directives }

private def lookupDirective (env : Env) (ref : EvalRef) (acc : InlineAccessor) : Option InlineDirective := do
  let dirs ← env.directives.get? ref
  dirs.get? acc

def liftBoolean (b : Bool) : BackendSemantics := .NeutLit (.LitBoolean b)
def liftInt (n : Int) : BackendSemantics := .NeutLit (.LitInt n)
def liftNumber (n : Float) : BackendSemantics := .NeutLit (.LitNumber n)
def liftString (s : String) : BackendSemantics := .NeutLit (.LitString s)
def liftOp1 (op : BackendOperator1) (a : BackendSemantics) : BackendSemantics := .NeutPrimOp (.Op1 op a)
def liftOp2 (op : BackendOperator2) (a b : BackendSemantics) : BackendSemantics := .NeutPrimOp (.Op2 op a b)

def deref : BackendSemantics → BackendSemantics
  | .SemRef _ _ next => next ()
  | sem => sem

def evalEvalRef : EvalRef → BackendSemantics
  | .EvalExtern qual => .NeutVar qual
  | .EvalLocal ident level => .NeutLocal ident level

private def snocApp (prev : Array ExternSpine) (next : BackendSemantics) : Array ExternSpine :=
  match prev.back? with
  | some (.ExternApp apps) =>
      prev.pop.push (.ExternApp (apps.push next))
  | _ => prev.push (.ExternApp #[next])

private def snocSpine (spine : Array ExternSpine) : ExternSpine → Array ExternSpine
  | .ExternApp apps => apps.foldl snocApp spine
  | other => spine.push other

private def envForGroup (env : Env) (ref : EvalRef) (acc : InlineAccessor)
    (group : Array (Qualified Ident)) : Env :=
  if group.isEmpty then env else addStop env ref acc

def neutralSpine (sem : BackendSemantics) (spine : Array ExternSpine) : BackendSemantics :=
  spine.foldl
    (fun hd step =>
      match step with
      | .ExternApp apps => .NeutApp hd apps
      | .ExternUncurriedApp apps => .NeutUncurriedApp hd apps
      | .ExternAccessor accessor => .NeutAccessor hd accessor
      | .ExternPrimOp op => .NeutPrimOp (.Op1 op hd))
    sem

private def caseExternVar : BackendSemantics → Option (Qualified Ident)
  | .NeutVar qual => some qual
  | .SemRef (.EvalExtern qual) #[] _ => some qual
  | sem =>
      match deref sem with
      | .NeutVar qual => some qual
      | _ => none

private def evalPrimOpOrd (op : BackendOperatorOrd) (ord : Ordering) : Bool :=
  match op with
  | .OpEq => ord == .eq
  | .OpNotEq => ord != .eq
  | .OpGt => ord == .gt
  | .OpGte => ord == .gt || ord == .eq
  | .OpLt => ord == .lt
  | .OpLte => ord == .lt || ord == .eq

private def compareBool (a b : Bool) : Ordering :=
  if a == b then .eq else if a then .gt else .lt

private def compareChar (a b : Char) : Ordering :=
  compare a.val b.val

private def evalNumberOrd (op : BackendOperatorOrd) (a b : Float) : Bool :=
  match op with
  | .OpEq => a == b
  | .OpNotEq => a != b
  | .OpGt => a > b
  | .OpGte => a >= b
  | .OpLt => a < b
  | .OpLte => a <= b

private def evalIntNum (op : BackendOperatorNum) (a b : Int) : BackendSemantics :=
  match op with
  | .OpAdd => liftInt (a + b)
  | .OpSubtract => liftInt (a - b)
  | .OpMultiply => liftInt (a * b)
  | .OpDivide => liftInt (a / b)

private def evalNumberNum (op : BackendOperatorNum) (a b : Float) : BackendSemantics :=
  match op with
  | .OpAdd => liftNumber (a + b)
  | .OpSubtract => liftNumber (a - b)
  | .OpMultiply => liftNumber (a * b)
  | .OpDivide => liftNumber (a / b)

def evalUpdate (lhs : BackendSemantics) (props : Array (BackendProp BackendSemantics)) : BackendSemantics :=
  .NeutUpdate lhs props

def floatLet (binding : BackendSemantics) (k : BackendSemantics → BackendSemantics) : BackendSemantics :=
  k binding

def makeLet (_ : Option Ident) (binding : BackendSemantics) (k : BackendSemantics → BackendSemantics) : BackendSemantics :=
  k binding

def makeEffectBind (ident : Option Ident) (binding : BackendSemantics) (_ : BackendSemantics → BackendSemantics) : BackendSemantics :=
  .SemEffectBind ident binding { currentModule := { name := "" }, locals := #[], directives := ∅ } default []

mutual

partial def evalBranches (branches : Array ((Unit → BackendSemantics) × (Unit → BackendSemantics))) (default : Unit → BackendSemantics) : BackendSemantics :=
  if branches.isEmpty then default () else .SemBranch branches default []

partial def applySemBranchContext (leafEnv : Env) (ctx : SemBranchContext) (sem : BackendSemantics) : BackendSemantics :=
  match ctx with
  | .DistApp args => evalApp leafEnv sem args
  | .DistUncurriedApp args => evalUncurriedApp leafEnv sem args
  | .DistAccessor acc => evalAccessor leafEnv sem acc
  | .DistPrimOp1 op => evalPrimOp leafEnv (.Op1 op sem)
  | .DistPrimOp2L op rhs => evalPrimOp leafEnv (.Op2 op sem rhs)
  | .DistPrimOp2R lhs op => evalPrimOp leafEnv (.Op2 op lhs sem)
  | .DistLet macroEnv _ level body =>
      let env := { leafEnv with currentModule := macroEnv.currentModule, locals := macroEnv.locals, directives := macroEnv.directives }
      let env' := bindLocal env (.One sem)
      eval env' body
  | .MkFnNext macroEnv ident level body =>
      let env := { leafEnv with currentModule := macroEnv.currentModule, locals := macroEnv.locals, directives := macroEnv.directives }
      let env' := bindLocal env (.One sem)
      .SemMkFn (.MkFnNext ident env'.toSemEnv body)
  | .MkUncurriedAppRewrite macroEnv spine =>
      let env := { leafEnv with currentModule := macroEnv.currentModule, locals := macroEnv.locals, directives := macroEnv.directives }
      mkUncurriedAppRewrite env sem spine.size

partial def rewriteBranches (leafEnv : Env) (ctx : SemBranchContext) (sem : BackendSemantics) : BackendSemantics :=
  match sem with
  | .SemLet ident val captured body ctxs =>
      .SemLet ident val captured body (ctxs ++ [ctx])
  | .SemLetRec captured bindings body ctxs =>
      .SemLetRec captured bindings body (ctxs ++ [ctx])
  | .SemBranch branches default ctxs =>
      .SemBranch branches default (ctxs ++ [ctx])
  | .SemEffectBind ident val captured body ctxs =>
      .SemEffectBind ident val captured body (ctxs ++ [ctx])
  | _ => applySemBranchContext leafEnv ctx sem

partial def evalRefSpine (env : Env) (ref : EvalRef) (spine : Array ExternSpine)
    (next : Unit → BackendSemantics) : ExternSpine → BackendSemantics
  | .ExternApp _ => neutralSpine (evalEvalRef ref) spine
  | .ExternUncurriedApp _ => neutralSpine (evalEvalRef ref) spine
  | .ExternAccessor accessor => evalAccessor env (next ()) accessor
  | .ExternPrimOp op => evalPrimOp env (.Op1 op (next ()))

partial def evalAccessor (env : Env) (lhs : BackendSemantics) (accessor : BackendAccessor) : BackendSemantics :=
  match deref lhs with
  | .SemRef ref spine next => evalRef env ref spine (.ExternAccessor accessor) next
  | .NeutLit (.LitRecord props) =>
      match accessor with
      | .GetProp prop =>
          match props.findSome? (fun p => if p.key == prop then some p.value else none) with
          | some value => value
          | none => .NeutAccessor lhs accessor
      | _ => .NeutAccessor lhs accessor
  | .NeutLit (.LitArray values) =>
      match accessor with
      | .GetIndex idx =>
          match values[idx.toNat]? with
          | some value => value
          | none => .NeutAccessor lhs accessor
      | _ => .NeutAccessor lhs accessor
  | .NeutData _ _ _ _ fields =>
      match accessor with
      | .GetCtorField _ _ _ _ _ idx =>
          match fields[idx.toNat]? with
          | some (_, value) => value
          | none => .NeutAccessor lhs accessor
      | _ => .NeutAccessor lhs accessor
  | .NeutFail err => .NeutFail err
  | lhs' => .NeutAccessor lhs' accessor

partial def evalPrimOp (env : Env) : BackendOperator BackendSemantics → BackendSemantics
  | .Op1 op value =>
      match op, deref value with
      | .OpBooleanNot, .NeutLit (.LitBoolean b) => liftBoolean (!b)
      | .OpIntBitNot, .NeutLit (.LitInt n) => liftInt (~~~n)
      | .OpIntNegate, .NeutLit (.LitInt n) => liftInt (-n)
      | .OpNumberNegate, .NeutLit (.LitNumber n) => liftNumber (-n)
      | .OpArrayLength, .NeutLit (.LitArray arr) => liftInt arr.size
      | .OpIsTag qual, .NeutData qual' _ _ _ _ => liftBoolean (qual == qual')
      | _, .SemRef ref spine next => evalRef env ref spine (.ExternPrimOp op) next
      | _, .NeutFail err => .NeutFail err
      | _, value' => .NeutPrimOp (.Op1 op value')
  | .Op2 op left right =>
      match op, deref left, deref right with
      | .OpBooleanAnd, .NeutLit (.LitBoolean false), _ => liftBoolean false
      | .OpBooleanAnd, .NeutLit (.LitBoolean true), rhs => rhs
      | .OpBooleanOr, .NeutLit (.LitBoolean true), _ => liftBoolean true
      | .OpBooleanOr, .NeutLit (.LitBoolean false), rhs => rhs
      | .OpBooleanOrd ord, .NeutLit (.LitBoolean a), .NeutLit (.LitBoolean b) =>
          liftBoolean (evalPrimOpOrd ord (compareBool a b))
      | .OpCharOrd ord, .NeutLit (.LitChar a), .NeutLit (.LitChar b) =>
          liftBoolean (evalPrimOpOrd ord (compareChar a b))
      | .OpIntOrd ord, .NeutLit (.LitInt a), .NeutLit (.LitInt b) =>
          liftBoolean (evalPrimOpOrd ord (compare a b))
      | .OpNumberOrd ord, .NeutLit (.LitNumber a), .NeutLit (.LitNumber b) =>
          liftBoolean (evalNumberOrd ord a b)
      | .OpStringOrd ord, .NeutLit (.LitString a), .NeutLit (.LitString b) =>
          liftBoolean (evalPrimOpOrd ord (compare a b))
      | .OpIntNum num, .NeutLit (.LitInt a), .NeutLit (.LitInt b) =>
          evalIntNum num a b
      | .OpNumberNum num, .NeutLit (.LitNumber a), .NeutLit (.LitNumber b) =>
          evalNumberNum num a b
      | .OpStringAppend, .NeutLit (.LitString a), .NeutLit (.LitString b) =>
          liftString (a ++ b)
      | .OpArrayIndex, lhs, .NeutLit (.LitInt idx) =>
          evalAccessor env lhs (.GetIndex idx)
      | _, .NeutFail err, _ => .NeutFail err
      | _, _, .NeutFail err => .NeutFail err
      | _, lhs, rhs => .NeutPrimOp (.Op2 op lhs rhs)

partial def evalAssocOp (_ : Env) (op : Sum (Qualified Ident) BackendOperator2) (a b : BackendSemantics) : BackendSemantics :=
  .SemAssocOp op #[a, b]

partial def evalMkFn (env : Env) (n : Nat) (sem : BackendSemantics) : MkFnSem :=
  if n == 0 then
    .MkFnApplied sem
  else
    match sem with
    | .SemLam ident captured body =>
        if n == 1 then
          .MkFnNext ident captured body
        else
          .MkFnNextApply (n - 1) sem env.toSemEnv
    | _ =>
        .MkFnNextApply (n - 1) sem env.toSemEnv

partial def evalUncurriedApp (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
  match hd with
  | .SemMkFn mk => evalUncurriedBeta env .NeutUncurriedApp mk spine
  | .SemLet ident val captured body ctxs =>
      rewriteBranches env (.DistUncurriedApp spine) hd
  | .NeutFail err => .NeutFail err
  | _ => .NeutUncurriedApp hd spine

partial def evalUncurriedEffectApp (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
  match hd with
  | .SemMkEffectFn mk => evalUncurriedBeta env .NeutUncurriedEffectApp mk spine
  | .SemLet ident val captured body ctxs =>
      rewriteBranches env (.DistUncurriedApp spine) hd
  | .NeutFail err => .NeutFail err
  | _ => .NeutUncurriedEffectApp hd spine

partial def evalUncurriedBeta (env : Env)
    (fn : BackendSemantics → Array BackendSemantics → BackendSemantics)
    (mk : MkFnSem) (spine : Array BackendSemantics) : BackendSemantics :=
  let rec go (mk' : MkFnSem) (args : List BackendSemantics) : BackendSemantics :=
    match mk', args with
    | .MkFnNext _ _ _, (.NeutFail err) :: _ => .NeutFail err
    | .MkFnNext ident captured body, arg :: rest =>
        makeLet none arg fun nextArg =>
          let env' := bindLocal (env.withSemEnv captured) (.One nextArg)
          let sem := eval env' body
          match sem with
          | .SemMkFn mkNext => go mkNext rest
          | _ => go (.MkFnApplied sem) rest
    | .MkFnNext _ _ _, [] => .NeutFail "Uncurried function applied to too few arguments"
    | .MkFnNextApply _ _ _, (.NeutFail err) :: _ => .NeutFail err
    | .MkFnNextApply remaining sem captured, arg :: rest =>
        makeLet none arg fun nextArg =>
          let env' := bindLocal (env.withSemEnv captured) (.One nextArg)
          go (evalMkFn env' remaining (evalApp env' sem #[nextArg])) rest
    | .MkFnNextApply _ _ _, [] => .NeutFail "Uncurried function applied to too few arguments"
    | .MkFnApplied a, [] => a
    | .MkFnApplied a, rest => fn a rest.toArray
  go mk spine.toList

partial def mkFnFromArgs (env : Env) (args : Array (Option Ident × Level)) (body : BackendExpr) : MkFnSem :=
  match args.toList with
  | [] => .MkFnApplied (eval env body)
  | (ident, _) :: rest =>
      let nextBody :=
        match rest with
        | [] => body
        | _ =>
            .ExprSyntax default (.UncurriedAbs
              (rest.toArray.map fun (ident', level') => ({ ident := ident', level := level' } : LocalRef))
              body)
      .MkFnNext ident env.toSemEnv nextBody

partial def mkUncurriedAppRewrite (_ : Env) (hd : BackendSemantics) (_ : Nat) : BackendSemantics :=
  hd

private partial def isAbs : BackendExpr → Bool
  | .ExprSyntax _ (.Abs _ _)
  | .ExprSyntax _ (.UncurriedAbs _ _)
  | .ExprSyntax _ (.UncurriedEffectAbs _ _)
  | .ExprSyntax _ (.EffectDefer _) => true
  | _ => false

private partial def isKnownEffect : BackendExpr → Bool
  | .ExprSyntax _ (.PrimEffect _)
  | .ExprSyntax _ (.UncurriedEffectApp _ _)
  | .ExprSyntax _ (.EffectBind _ _ _ _)
  | .ExprSyntax _ (.EffectDefer _) => true
  | _ => false

partial def shouldInlineLet (level : Level) (a b : BackendExpr) : Bool :=
  let s1 := HasAnalysis.analysisOf a
  let s2 := HasAnalysis.analysisOf b
  match s2.usages.get? level with
  | none => true
  | some u =>
      s1.complexity == .Trivial
        || (u.captured == .CaptureNone && u.total == 1)
        || (compare u.captured .CaptureBranch != .gt && compare s1.complexity .Deref != .gt && s1.size < 5)
        || (s1.complexity == .Deref && u.call == u.total)
        || (s1.complexity == .KnownSize && u.total == 1)
        || (isAbs a && (u.total == 1 || s1.usages.isEmpty || s1.size < 16))
        || (isKnownEffect a && u.total == 1)

private partial def isRefExpr : BackendExpr → Bool
  | .ExprSyntax _ (.Var _) => true
  | .ExprSyntax _ (.Lit lit) =>
      match lit with
      | .LitInt _ | .LitNumber _ | .LitString _ | .LitChar _ | .LitBoolean _ => true
      | .LitArray values => values.isEmpty
      | .LitRecord props => props.isEmpty
  | .ExprSyntax _ (.Accessor _ _) => true
  | .ExprSyntax _ (.Update _ _) => true
  | .ExprSyntax _ (.CtorSaturated _ _ _ _ _) => true
  | .ExprSyntax _ (.PrimOp _) => true
  | _ => false

private partial def shouldInlineExternReference (analysis : BackendAnalysis) : Bool :=
  compare analysis.complexity .Deref != .gt && analysis.size < 16

private partial def shouldInlineExternAppArg (usage : Usage) : BackendSemantics → Bool
  | .SemLam _ _ _ =>
      compare usage.captured .CaptureBranch != .gt && usage.total > 0 && usage.call == usage.total
  | _ => false

private partial def shouldInlineExternApp (analysis : BackendAnalysis) (args : Array BackendSemantics) : Bool :=
  let delayed := analysis.args.size > 0
  (compare analysis.complexity .Deref != .gt && analysis.size < 16) ||
  (analysis.usages.isEmpty && !analysis.externs && analysis.size < 64) ||
  (delayed && analysis.args.size <= args.size && analysis.size < 16) ||
  (delayed && (Array.zipWith shouldInlineExternAppArg analysis.args args).any id && analysis.size < 16)

private partial def shouldInlineExternAccessor (analysis : BackendAnalysis) : Bool :=
  compare analysis.complexity .Deref != .gt && analysis.size < 16

private partial def shouldInlineExternLiteral : Literal BackendExpr → Bool
  | .LitInt _ => true
  | .LitNumber _ => true
  | .LitString value => value.length <= 32
  | .LitChar _ => true
  | .LitBoolean _ => true
  | .LitArray values => values.isEmpty
  | .LitRecord props => props.isEmpty

partial def evalExternFromImpl (env : Env) (qual : Qualified Ident)
    (impl : BackendAnalysis × ExternImpl) (spine : Array ExternSpine) : Option BackendSemantics :=
  match impl, spine with
  | (analysis, .ExternExpr group expr), #[] =>
      let ref : EvalRef := .EvalExtern qual
      let env' := envForGroup env ref .InlineRef group
      match lookupDirective env ref .InlineRef with
      | some .InlineNever => some (.NeutVar qual)
      | some .InlineAlways => some (eval env' expr)
      | some (.InlineArity _) => none
      | some .InlineDefault
      | none =>
          match expr with
          | .ExprSyntax _ (.Lit lit) =>
              if shouldInlineExternLiteral lit then some (eval env' expr) else none
          | _ =>
              if isRefExpr expr && shouldInlineExternReference analysis then
                some (eval env' expr)
              else
                none
  | (analysis, .ExternExpr group expr), #[.ExternApp args] =>
      let ref : EvalRef := .EvalExtern qual
      let env' := envForGroup env ref .InlineRef group
      match lookupDirective env ref .InlineRef with
      | some .InlineNever => some (neutralSpine (.NeutVar qual) spine)
      | some .InlineAlways => some (evalApp env (eval env' expr) args)
      | some (.InlineArity arity) =>
          if arity <= args.size then some (evalApp env (eval env' expr) args) else none
      | some .InlineDefault
      | none =>
          if shouldInlineExternApp analysis args then
            some (evalApp env (eval env' expr) args)
          else
            none
  | (_, .ExternDict group props), #[.ExternAccessor (.GetProp prop)] =>
      let ref : EvalRef := .EvalExtern qual
      let env' := envForGroup env ref (.InlineProp prop) group
      match props.findSome? (fun entry => if entry.key == prop then some entry.value else none) with
      | some (propAnalysis, body) =>
          match lookupDirective env ref (.InlineProp prop) with
          | some .InlineNever => some (neutralSpine (.NeutVar qual) spine)
          | some .InlineAlways => some (eval env' body)
          | some (.InlineArity _) => none
          | some .InlineDefault
          | none =>
              if shouldInlineExternAccessor propAnalysis then
                some (eval env' body)
              else
                none
      | none => none
  | (_, .ExternDict group props), #[.ExternAccessor (.GetProp prop), .ExternApp args] =>
      let ref : EvalRef := .EvalExtern qual
      let env' := envForGroup env ref (.InlineProp prop) group
      match props.findSome? (fun entry => if entry.key == prop then some entry.value else none) with
      | some (propAnalysis, body) =>
          match lookupDirective env ref (.InlineProp prop) with
          | some .InlineNever => some (neutralSpine (.NeutVar qual) spine)
          | some .InlineAlways => some (evalApp env (eval env' body) args)
          | some (.InlineArity arity) =>
              if arity <= args.size then some (evalApp env (eval env' body) args) else none
          | some .InlineDefault
          | none =>
              if shouldInlineExternApp propAnalysis args then
                some (evalApp env (eval env' body) args)
              else
                none
      | none => none
  | (_, .ExternCtor _ ty proper ident fields), #[.ExternApp args] =>
      if fields.size == args.size then
        some (.NeutData qual ty proper ident (Array.zip fields args))
      else
        none
  | _, _ => none

partial def evalExternRefFromImpl (env : Env) (qual : Qualified Ident) (impl : BackendAnalysis × ExternImpl) : BackendSemantics :=
  match impl with
  | (_, .ExternExpr group expr) =>
      if isRefExpr expr then
        eval (envForGroup env (.EvalExtern qual) .InlineRef group) expr
      else
        .NeutVar qual
  | (_, .ExternDict group props) =>
      let env' := envForGroup env (.EvalExtern qual) .InlineRef group
      .NeutLit (.LitRecord (props.map fun prop =>
        { key := prop.key
        , value := eval (envForGroup env' (.EvalExtern qual) (.InlineProp prop.key) group) prop.value.snd
        }))
  | _ => .NeutVar qual

partial def evalRef (env : Env) (ref : EvalRef) (spine : Array ExternSpine)
    (last : ExternSpine) (next : Unit → BackendSemantics) : BackendSemantics :=
  let spine' := snocSpine spine last
  match ref with
  | .EvalExtern qual =>
      match env.foreignSemantics.get? qual with
      | some foreign =>
          match foreign env.toSemEnv qual spine' with
          | some sem => sem
          | none =>
              match env.implementations.get? qual with
              | some impl =>
                  match evalExternFromImpl env qual impl spine' with
                  | some sem => sem
                  | none => .SemRef ref spine' (fun _ => deref (evalRefSpine env ref spine' next last))
              | none => .SemRef ref spine' (fun _ => deref (evalRefSpine env ref spine' next last))
      | none =>
          match env.implementations.get? qual with
          | some impl =>
              match evalExternFromImpl env qual impl spine' with
              | some sem => sem
              | none => .SemRef ref spine' (fun _ => deref (evalRefSpine env ref spine' next last))
          | none => .SemRef ref spine' (fun _ => deref (evalRefSpine env ref spine' next last))
  | _ => .SemRef ref spine' (fun _ => deref (evalRefSpine env ref spine' next last))

partial def evalApp (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    match spine.toList with
    | [] => hd
    | arg :: rest =>
        match hd with
        | .SemLam ident captured body =>
            makeLet none arg fun nextArg =>
              let env' := bindLocal (env.withSemEnv captured) (.One nextArg)
              evalApp env' (eval env' body) rest.toArray
        | .SemLet ident value captured body ctxs =>
            let shouldInline :=
              match value with
              | .SemRef _ #[] _ => true
              | .NeutLocal _ _ => true
              | .NeutStop _ => true
              | .NeutVar _ => true
              | _ => false
            if shouldInline then
              let env' := bindLocal (env.withSemEnv captured) (.One value)
              evalApp env' (eval env' body) spine
            else
              rewriteBranches env (.DistApp #[arg]) hd
        | .SemRef ref prev next =>
            let nextHd := evalRef env ref prev (.ExternApp #[arg]) next
            evalApp env nextHd rest.toArray
        | .NeutFail err => .NeutFail err
        | fn =>
            .NeutApp fn spine

partial def eval (env : Env) (expr : BackendExpr) : BackendSemantics :=
    match expr with
    | .ExprRewrite _ rewrite =>
        match rewrite with
        | .RewriteInline _ _ binding body =>
            eval (bindLocal env (.One (eval env binding))) body
        | .RewriteUncurry ident _ args binding body =>
            let newFn := .SemMkFn (mkFnFromArgs env args binding)
            let env' := bindLocal env (.One (mkUncurriedAppRewrite env newFn args.size))
            .SemLet ident newFn env.toSemEnv body []
        | .RewriteStop qual => .NeutStop qual
        | .RewriteUnpackOp _ _ op body =>
            match op with
            | .UnpackRecord props =>
                let rec goRecord (rest : List (BackendProp BackendExpr)) (acc : Array (CoreProp BackendSemantics)) : BackendSemantics :=
                  match rest with
                  | [] => eval (bindLocal env (.One (.NeutLit (.LitRecord acc)))) body
                  | prop :: tail =>
                      makeLet none (eval env prop.value) fun val =>
                        goRecord tail (acc.push { key := prop.key, value := val })
                goRecord props.toList #[]
            | .UnpackUpdate hd props =>
                makeLet none (eval env hd) fun hd' =>
                  let rec goUpdate (rest : List (BackendProp BackendExpr)) (acc : Array (BackendProp BackendSemantics)) : BackendSemantics :=
                    match rest with
                    | [] => eval (bindLocal env (.One (.NeutUpdate hd' acc))) body
                    | prop :: tail =>
                        makeLet none (eval env prop.value) fun val =>
                          goUpdate tail (acc.push { key := prop.key, value := val })
                  goUpdate props.toList #[]
            | .UnpackArray exprs =>
                let rec goArray (rest : List BackendExpr) (acc : Array BackendSemantics) : BackendSemantics :=
                  match rest with
                  | [] => eval (bindLocal env (.One (.NeutLit (.LitArray acc)))) body
                  | expr :: tail =>
                      makeLet none (eval env expr) fun val =>
                        goArray tail (acc.push val)
                goArray exprs.toList #[]
            | .UnpackData qual ct proper tag fields =>
                let rec goData (rest : List (String × BackendExpr)) (acc : Array (String × BackendSemantics)) : BackendSemantics :=
                  match rest with
                  | [] => eval (bindLocal env (.One (.NeutData qual ct proper tag acc))) body
                  | (field, expr) :: tail =>
                      makeLet none (eval env expr) fun val =>
                        goData tail (acc.push (field, val))
                goData fields.toList #[]
        | .RewriteDistBranchesLet ident level branches deflt body =>
            rewriteBranches env (.DistLet env.toSemEnv ident level body) <|
              evalBranches
                (branches.map fun pair => ((fun _ => eval env pair.fst), (fun _ => eval env pair.snd)))
                (fun _ => eval env deflt)
        | .RewriteDistBranchesOp branches deflt op =>
            let dist : SemBranchContext :=
              match op with
              | .DistApp spine => .DistApp (spine.map (eval env))
              | .DistUncurriedApp spine => .DistUncurriedApp (spine.map (eval env))
              | .DistAccessor acc => .DistAccessor acc
              | .DistPrimOp1 op1 => .DistPrimOp1 op1
              | .DistPrimOp2L op2 rhs => .DistPrimOp2L op2 (eval env rhs)
              | .DistPrimOp2R lhs op2 => .DistPrimOp2R (eval env lhs) op2
            rewriteBranches env dist <|
              evalBranches
                (branches.map fun pair => ((fun _ => eval env pair.fst), (fun _ => eval env pair.snd)))
                (fun _ => eval env deflt)
    | .ExprSyntax _ syn =>
        match syn with
        | .Var qual =>
            match env.foreignSemantics.get? qual with
            | some foreign =>
                match foreign env.toSemEnv qual #[] with
                | some sem => sem
                | none =>
                    match env.implementations.get? qual with
                    | some impl =>
                        match evalExternFromImpl env qual impl #[] with
                        | some sem => sem
                        | none =>
                            .SemRef (.EvalExtern qual) #[] (fun _ =>
                              match env.implementations.get? qual with
                              | some impl' => evalExternRefFromImpl env qual impl'
                              | none => .NeutVar qual)
                    | none => .SemRef (.EvalExtern qual) #[] (fun _ => .NeutVar qual)
            | none =>
                match env.implementations.get? qual with
                | some impl =>
                    match evalExternFromImpl env qual impl #[] with
                    | some sem => sem
                    | none =>
                        .SemRef (.EvalExtern qual) #[] (fun _ => evalExternRefFromImpl env qual impl)
                | none => .SemRef (.EvalExtern qual) #[] (fun _ => .NeutVar qual)
        | .Local ident level =>
            match lookupLocal env level with
            | some (.One value) => value
            | some (.Group group) =>
                match ident with
                | some ident' =>
                    match group.findSome? (fun (name, thunk) => if name == ident' then some (thunk ()) else none) with
                    | some value => value
                    | none => .NeutLocal ident level
                | none => .NeutLocal ident level
            | _ => .NeutLocal ident level
        | .Lit lit => .NeutLit (lit.map (eval env))
        | .App abstraction arguments => evalApp env (eval env abstraction) (arguments.map (eval env))
        | .Abs arguments body =>
            match arguments.toList with
            | [] => eval env body
            | { ident, .. } :: rest =>
                let body' :=
                  if rest.isEmpty then body
                  else .ExprSyntax default (.Abs rest.toArray body)
                .SemLam ident env.toSemEnv body'
        | .UncurriedApp abstraction arguments =>
            .NeutUncurriedApp (eval env abstraction) (arguments.map (eval env))
        | .UncurriedAbs arguments body =>
            let rec loopUncurried (env' : Env) : List LocalRef → MkFnSem
              | [] => .MkFnApplied (eval env' body)
              | arg :: rest =>
                  let nextBody :=
                    if rest.isEmpty then body
                    else .ExprSyntax default (.UncurriedAbs rest.toArray body)
                  .MkFnNext arg.ident env'.toSemEnv nextBody
            .SemMkFn (loopUncurried env arguments.toList)
        | .UncurriedEffectApp abstraction arguments =>
            .NeutUncurriedEffectApp (eval env abstraction) (arguments.map (eval env))
        | .UncurriedEffectAbs arguments body =>
            let rec loopUncurriedEffect (env' : Env) : List LocalRef → MkFnSem
              | [] => .MkFnApplied (eval env' body)
              | arg :: rest =>
                  let nextBody :=
                    if rest.isEmpty then body
                    else .ExprSyntax default (.UncurriedEffectAbs rest.toArray body)
                  .MkFnNext arg.ident env'.toSemEnv nextBody
            .SemMkEffectFn (loopUncurriedEffect env arguments.toList)
        | .Accessor expression accessor => evalAccessor env (eval env expression) accessor
        | .Update expression updates =>
            evalUpdate (eval env expression) (updates.map fun prop => { prop with value := eval env prop.value })
        | .CtorSaturated name ty proper ident fields =>
            .NeutData name ty proper ident (fields.map fun (field, value) => (field, eval env value))
        | .CtorDef ty proper ident fieldNames =>
            .NeutCtorDef { moduleName := some env.currentModule, value := ident } ty proper ident fieldNames
        | .Let ident level value body =>
            let value' := eval env value
            if shouldInlineLet level value body then
              let env' := bindLocal env (.One value')
              eval env' body
            else
              .SemLet ident value' env.toSemEnv body []
        | .LetRec _ bindings body =>
            .SemLetRec env.toSemEnv bindings body []
        | .EffectBind ident _ value body =>
            .SemEffectBind ident (eval env value) env.toSemEnv body []
        | .EffectPure value => .SemEffectPure (eval env value)
        | .EffectDefer value => .SemEffectDefer env.toSemEnv (.ExprSyntax default (.EffectDefer value))
        | .Branch branches default =>
            evalBranches
              (branches.map fun pair => ((fun _ => eval env pair.fst), (fun _ => eval env pair.snd)))
              (fun _ => eval env default)
        | .PrimOp op => evalPrimOp env (op.map (eval env))
        | .PrimEffect effect => .NeutPrimEffect (effect.map (eval env))
        | .PrimUndefined => .NeutPrimUndefined
        | .Fail msg => .NeutFail msg
end

structure Ctx where
  currentLevel : Int
  analyzeCustom : BackendSyntax BackendExpr → Option BackendAnalysis
  effect : Bool

def nextLevel (ctx : Ctx) : Level × Ctx :=
  ({ value := ctx.currentLevel }, { ctx with currentLevel := ctx.currentLevel + 1 })

def effectfully (ctx : Ctx) : Ctx :=
  if ctx.effect then ctx else { ctx with effect := true }

def purely (ctx : Ctx) : Ctx :=
  if ctx.effect then { ctx with effect := false } else ctx

def buildDefault (ctx : Ctx) (expr : BackendSyntax BackendExpr) : BackendExpr :=
  .ExprSyntax (ctx.analyzeCustom expr |>.getD default) expr

def buildStop (ctx : Ctx) (stop : Qualified Ident) : BackendExpr :=
  .ExprRewrite (ctx.analyzeCustom (.Var stop) |>.getD default) (.RewriteStop stop)

def build (ctx : Ctx) (expr : BackendSyntax BackendExpr) : BackendExpr :=
  buildDefault ctx expr

partial def quote (env : Env) (ctx : Ctx) (sem : BackendSemantics) : BackendExpr :=
  match sem with
  | .SemRef ref spine _ => quote env ctx (neutralSpine (evalEvalRef ref) spine)
  | .SemLet ident value captured body ctxs =>
      let ctx' := purely ctx
      let (level, ctx'') := nextLevel ctx'
      let env' := bindLocal (env.withSemEnv captured) (.One (.NeutLocal ident level))
      let semBody := ctxs.foldl (fun s c => applySemBranchContext env' c s) (eval env' body)
      build ctx (.Let ident level (quote env ctx' value) (quote env' ctx'' semBody))
  | .SemLetRec captured bindings body ctxs =>
      let ctx' := purely ctx
      let (level, ctx'') := nextLevel ctx'
      let neutBindings : Array (Ident × (Unit → BackendSemantics)) := bindings.map fun (ident, _) => (ident, fun _ => .NeutLocal (some ident) level)
      let env' := bindLocal (env.withSemEnv captured) (.Group neutBindings)
      let quotedBindings := bindings.map fun (ident, value) => (ident, quote env ctx' (eval env' value))
      let semBody := ctxs.foldl (fun s c => applySemBranchContext env' c s) (eval env' body)
      build ctx (.LetRec level quotedBindings (quote env' ctx'' semBody))
  | .SemEffectBind ident value captured body ctxs =>
      let ctx' := effectfully ctx
      let (level, ctx'') := nextLevel ctx'
      let env' := bindLocal (env.withSemEnv captured) (.One (.NeutLocal ident level))
      let semBody := ctxs.foldl (fun s c => applySemBranchContext env' c s) (eval env' body)
      build ctx (.EffectBind ident level (quote env ctx' value) (quote env' ctx'' semBody))
  | .SemBranch branches default ctxs =>
      let pureCtx := purely ctx
      let applyCtxs := fun sem => ctxs.foldl (fun s c => applySemBranchContext env c s) sem
      build ctx (.Branch
        (branches.map fun (cond, body) => { fst := quote env pureCtx (cond ()), snd := quote env ctx (applyCtxs (body ())) })
        (quote env ctx (applyCtxs (default ()))))
  | .SemLam ident captured body =>
      let (level, ctx') := nextLevel (purely ctx)
      let env' := bindLocal (env.withSemEnv captured) (.One (.NeutLocal ident level))
      build ctx (.Abs #[{ ident, level }] (quote env' (purely ctx') (eval env' body)))
  | .SemEffectPure value => build ctx (.EffectPure (quote env (purely ctx) value))
  | .SemEffectDefer captured body =>
      let env' := env.withSemEnv captured
      build ctx (.EffectDefer (quote env' (effectfully ctx) (eval env' body)))
  | .NeutLocal ident level => buildDefault ctx (.Local ident level)
  | .NeutVar qual => buildDefault ctx (.Var qual)
  | .NeutStop qual => buildStop ctx qual
  | .NeutData name type properName ident fields =>
      buildDefault ctx (.CtorSaturated name type properName ident (fields.map fun (field, value) => (field, quote env ctx value)))
  | .NeutCtorDef _ type properName ident fieldNames =>
      buildDefault ctx (.CtorDef type properName ident fieldNames)
  | .NeutApp fn args =>
      buildDefault ctx (.App (quote env (purely ctx) fn) (args.map (quote env (purely ctx))))
  | .NeutAccessor expr accessor =>
      buildDefault ctx (.Accessor (quote env ctx expr) accessor)
  | .NeutUpdate expr updates =>
      buildDefault ctx (.Update (quote env ctx expr) (updates.map fun prop => { prop with value := quote env ctx prop.value }))
  | .NeutLit lit => buildDefault ctx (.Lit (lit.map (quote env ctx)))
  | .NeutFail msg => buildDefault ctx (.Fail msg)
  | .NeutUncurriedApp fn args =>
      buildDefault ctx (.UncurriedApp (quote env (purely ctx) fn) (args.map (quote env (purely ctx))))
  | .NeutUncurriedEffectApp fn args =>
      buildDefault ctx (.UncurriedEffectApp (quote env (purely ctx) fn) (args.map (quote env (purely ctx))))
  | .NeutPrimOp op => buildDefault ctx (.PrimOp (op.map (quote env ctx)))
  | .NeutPrimEffect effect => buildDefault ctx (.PrimEffect (effect.map (quote env (purely ctx))))
  | .NeutPrimUndefined => buildDefault ctx .PrimUndefined
  | _ => default

def optimize (traceSteps : Bool) (ctx : Ctx) (env : Env) (_ : Qualified Ident) (_ : Int) (original : BackendExpr) : Array BackendExpr × BackendExpr :=
  let quoted := quote env ctx (eval env original)
  (if traceSteps then #[original, quoted] else #[], quoted)

partial def foldBackendExpr [Inhabited α] (foldSyntax : BackendSyntax α → α) (foldRewrite : BackendRewrite → α → α) (expr : BackendExpr) : α :=
  let go := foldBackendExpr foldSyntax foldRewrite
  match expr with
  | .ExprSyntax _ syn => foldSyntax (syn.map go)
  | .ExprRewrite _ rw =>
      let folded :=
        match rw with
        | .RewriteInline ident level value body => foldSyntax (.Let ident level (go value) (go body))
        | .RewriteUncurry ident level args value body =>
            let localArgs := args.map fun (ident, level) => { ident, level : LocalRef }
            foldSyntax (.Let ident level (foldSyntax (.Abs localArgs (go value))) (go body))
        | .RewriteStop qual => foldSyntax (.Var qual)
        | .RewriteUnpackOp ident level op body =>
            match op with
            | .UnpackRecord props => foldSyntax (.Let ident level (foldSyntax (.Lit (.LitRecord (props.map fun prop => { prop with value := go prop.value })))) (go body))
            | .UnpackUpdate expression updates => foldSyntax (.Let ident level (foldSyntax (.Update (go expression) (updates.map fun prop => { prop with value := go prop.value }))) (go body))
            | .UnpackArray elements => foldSyntax (.Let ident level (foldSyntax (.Lit (.LitArray (elements.map go)))) (go body))
            | .UnpackData name type properName ident' fields => foldSyntax (.Let ident level (foldSyntax (.CtorSaturated name type properName ident' (fields.map fun (field, value) => (field, go value)))) (go body))
        | .RewriteDistBranchesLet ident level branches default body =>
            foldSyntax (.Let ident level (foldSyntax (.Branch (branches.map fun pair => { fst := go pair.fst, snd := go pair.snd }) (go default))) (go body))
        | .RewriteDistBranchesOp branches default op =>
            let branchExpr := foldSyntax (.Branch (branches.map fun pair => { fst := go pair.fst, snd := go pair.snd }) (go default))
            match op with
            | .DistApp arguments => foldSyntax (.App branchExpr (arguments.map go))
            | .DistUncurriedApp arguments => foldSyntax (.UncurriedApp branchExpr (arguments.map go))
            | .DistAccessor accessor => foldSyntax (.Accessor branchExpr accessor)
            | .DistPrimOp1 op1 => foldSyntax (.PrimOp (.Op1 op1 branchExpr))
            | .DistPrimOp2L op2 right => foldSyntax (.PrimOp (.Op2 op2 branchExpr (go right)))
            | .DistPrimOp2R left op2 => foldSyntax (.PrimOp (.Op2 op2 (go left) branchExpr))
      foldRewrite rw folded

def freeze (init : BackendExpr) : BackendAnalysis × NeutralExpr :=
  (HasAnalysis.analysisOf init, foldBackendExpr (fun syn => .ExprSyntax default syn) (fun _ neutral => neutral) init)

end Semantics
