import Lean.Data.PersistentArray
import Std.Data.TreeMap
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Analysis
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Utils

namespace PureScript.Backend.Optimizer.Semantics

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Syntax
open PureScript.Backend.Optimizer.Analysis
open Lean (PersistentArray)

abbrev PSIdent := PureScript.Backend.Optimizer.CoreFn.Ident

inductive EvalRef where
  | EvalExtern (name : Qualified PSIdent)
  | EvalLocal (ident : Option PSIdent) (level : Level)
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
  constructors : Std.TreeMap PSIdent CtorMeta
  size : Int
deriving BEq, Repr

mutual
  inductive BackendExpr : Type where
    | ExprSyntax (ann : BackendAnalysis) (syn : BackendSyntax BackendExpr)
    | ExprRewrite (ann : BackendAnalysis) (rw : BackendRewrite)

  inductive BackendRewrite : Type where
    | RewriteInline (ident : Option PSIdent) (level : Level) (value : BackendExpr) (body : BackendExpr)
    | RewriteUncurry (ident : Option PSIdent) (level : Level) (args : Array (Option PSIdent × Level)) (value : BackendExpr) (body : BackendExpr)
    | RewriteStop (name : Qualified PSIdent)
    | RewriteUnpackOp (ident : Option PSIdent) (level : Level) (op : UnpackOp) (body : BackendExpr)
    | RewriteDistBranchesLet (ident : Option PSIdent) (level : Level) (branches : Array (Pair BackendExpr)) (value : BackendExpr) (body : BackendExpr)
    | RewriteDistBranchesOp (branches : Array (Pair BackendExpr)) (default : BackendExpr) (op : DistOp)

  inductive UnpackOp : Type where
    | UnpackRecord (props : Array (CoreProp BackendExpr))
    | UnpackUpdate (expression : BackendExpr) (updates : Array (CoreProp BackendExpr))
    | UnpackArray (elements : Array BackendExpr)
    | UnpackData (name : Qualified PSIdent) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fields : Array (String × BackendExpr))

  inductive DistOp : Type where
    | DistApp (arguments : Array BackendExpr)
    | DistUncurriedApp (arguments : Array BackendExpr)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (right : BackendExpr)
    | DistPrimOp2R (left : BackendExpr) (op : BackendOperator2)
end

deriving instance Repr for BackendExpr
deriving instance Repr for BackendRewrite
deriving instance Repr for UnpackOp
deriving instance Repr for DistOp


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
  | ExternExpr (deps : Array (Qualified PSIdent)) (expr : NeutralExpr)
  | ExternDict (deps : Array (Qualified PSIdent)) (props : Array (CoreProp (BackendAnalysis × NeutralExpr)))
  | ExternCtor (datatypeMeta : DataTypeMeta) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fieldNames : Array String)

inductive LocalBinding (a : Type) where
  | One (value : a)
  | Group (bindings : Array (PSIdent × (Nat → a)))
  deriving Inhabited

mutual
  structure SemEnv : Type where
    currentModule : ModuleName
    locals : PersistentArray (LocalBinding BackendSemantics)
    directives : InlineDirectiveMap

  inductive MkFnSem : Type where
    | MkFnApplied (value : BackendSemantics)
    | MkFnNext (ident : Option PSIdent) (capturedEnv : SemEnv) (body : BackendExpr)
    | MkFnNextApply (remaining : Nat) (sem : BackendSemantics) (capturedEnv : SemEnv)

  inductive ExternSpine : Type where
    | ExternApp (spine : Array BackendSemantics)
    | ExternUncurriedApp (spine : Array BackendSemantics)
    | ExternAccessor (accessor : BackendAccessor)
    | ExternPrimOp (op : BackendOperator1)

  inductive SemBranchContext : Type where
    | DistApp (arguments : Array BackendSemantics)
    | DistUncurriedApp (arguments : Array BackendSemantics)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (rhs : BackendSemantics)
    | DistPrimOp2R (lhs : BackendSemantics) (op : BackendOperator2)
    | DistLet (macroEnv : SemEnv) (ident : Option PSIdent) (level : Level) (body : BackendExpr)
    | MkFnNext (macroEnv : SemEnv) (ident : Option PSIdent) (level : Level) (body : BackendExpr)
    | MkUncurriedAppRewrite (macroEnv : SemEnv) (spine : Array BackendSemantics)

  inductive BackendSemantics : Type where
    | SemRef (ref : EvalRef) (spine : Array ExternSpine) (next : Nat → BackendSemantics)
    | SemLam (ident : Option PSIdent) (capturedEnv : SemEnv) (body : BackendExpr)
    | SemMkFn (fn : MkFnSem)
    | SemMkEffectFn (fn : MkFnSem)
    | SemLet (ident : Option PSIdent) (value : BackendSemantics) (capturedEnv : SemEnv) (body : BackendExpr) (ctxs : List SemBranchContext)
    | SemLetRec (capturedEnv : SemEnv) (bindings : Array (PSIdent × BackendExpr)) (body : BackendExpr) (ctxs : List SemBranchContext)
    | SemEffectBind (ident : Option PSIdent) (value : BackendSemantics) (capturedEnv : SemEnv) (body : BackendExpr) (ctxs : List SemBranchContext)
    | SemEffectPure (value : BackendSemantics)
    | SemEffectDefer (capturedEnv : SemEnv) (body : BackendExpr)
    | SemBranch (branches : Array ((Nat → BackendSemantics) × (Nat → BackendSemantics))) (default : Nat → BackendSemantics) (ctxs : List SemBranchContext)
    | SemAssocOp (op : Sum (Qualified PSIdent) BackendOperator2) (args : Array BackendSemantics)
    | NeutLocal (ident : Option PSIdent) (level : Level)
    | NeutVar (name : Qualified PSIdent)
    | NeutStop (name : Qualified PSIdent)
    | NeutData (name : Qualified PSIdent) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fields : Array (String × BackendSemantics))
    | NeutCtorDef (name : Qualified PSIdent) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fieldNames : Array String)
    | NeutApp (fn : BackendSemantics) (args : Array BackendSemantics)
    | NeutAccessor (expr : BackendSemantics) (accessor : BackendAccessor)
    | NeutUpdate (expr : BackendSemantics) (updates : Array (CoreProp BackendSemantics))
    | NeutLit (lit : Literal BackendSemantics)
    | NeutFail (msg : String)
    | NeutUncurriedApp (fn : BackendSemantics) (args : Array BackendSemantics)
    | NeutUncurriedEffectApp (fn : BackendSemantics) (args : Array BackendSemantics)
    | NeutPrimOp (op : BackendOperator BackendSemantics)
    | NeutPrimEffect (effect : BackendEffect BackendSemantics)
    | NeutPrimUndefined
    | NeutCurriedAppRewrite (capturedEnv : SemEnv) (fn : BackendSemantics) (acc : Array BackendSemantics) (remaining : Nat)
end

deriving instance Repr for BackendExpr
deriving instance Repr for BackendRewrite
deriving instance Repr for UnpackOp
deriving instance Repr for DistOp


instance : Inhabited BackendSemantics := ⟨.NeutPrimUndefined⟩
instance : Inhabited MkFnSem := ⟨.MkFnApplied .NeutPrimUndefined⟩
instance : Inhabited SemBranchContext := ⟨.DistAccessor (.GetProp "")⟩

instance : EmptyCollection (PersistentArray α) := ⟨.empty⟩

instance [Repr α] : Repr (PersistentArray α) where
  reprPrec pa prec := reprPrec pa.toArray prec

abbrev ImplMap := Std.TreeMap (Qualified PSIdent) (BackendAnalysis × ExternImpl)
instance : Inhabited ImplMap := ⟨∅⟩

abbrev ForeignEval := Nat → SemEnv → Qualified PSIdent → Array ExternSpine → Option BackendSemantics

structure Env : Type where
  currentModule : ModuleName
  locals : PersistentArray (LocalBinding BackendSemantics)
  directives : InlineDirectiveMap
  implementations : Std.TreeMap (Qualified PSIdent) (BackendAnalysis × ExternImpl)
  foreignSemantics : Std.TreeMap (Qualified PSIdent) ForeignEval

instance : Inhabited Env where
  default :=
    { currentModule := { name := "" }
    , locals := .empty
    , directives := ∅
    , implementations := ∅
    , foreignSemantics := ∅
    }

def Env.toSemEnv (env : Env) : SemEnv :=
  { currentModule := env.currentModule, locals := env.locals, directives := env.directives }

def Env.withSemEnv (env : Env) (semEnv : SemEnv) : Env :=
  { env with currentModule := semEnv.currentModule, locals := semEnv.locals, directives := semEnv.directives }

def lookupLocal (env : Env) (level : Level) : Option (LocalBinding BackendSemantics) :=
  let idx := level.value.toNat
  if idx < env.locals.size then some (env.locals.get! idx) else none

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

def deref (fuel : Nat) : BackendSemantics → BackendSemantics
  | .SemRef _ _ next =>
      if fuel == 0 then .NeutFail "Out of fuel in deref" else next (fuel - 1)
  | sem => sem

def evalEvalRef : EvalRef → BackendSemantics
  | .EvalExtern qual => .NeutVar qual
  | .EvalLocal ident level => .NeutLocal ident level

structure Ctx : Type where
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

def buildStop (ctx : Ctx) (stop : Qualified PSIdent) : BackendExpr :=
  .ExprRewrite (ctx.analyzeCustom (.Var stop) |>.getD default) (.RewriteStop stop)

def build (ctx : Ctx) (expr : BackendSyntax BackendExpr) : BackendExpr :=
  buildDefault ctx expr

private def snocApp (prev : Array ExternSpine) (next : BackendSemantics) : Array ExternSpine :=
  match prev.back? with
  | some (.ExternApp apps) =>
      prev.pop.push (.ExternApp (apps.push next))
  | _ => prev.push (.ExternApp #[next])

private def snocSpine (spine : Array ExternSpine) : ExternSpine → Array ExternSpine
  | .ExternApp apps => apps.foldl snocApp spine
  | other => spine.push other

private def envForGroup (env : Env) (ref : EvalRef) (acc : InlineAccessor)
    (group : Array (Qualified PSIdent)) : Env :=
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

private def caseExternVar (fuel : Nat) : BackendSemantics → Option (Qualified PSIdent)
  | .NeutVar qual => some qual
  | .SemRef (.EvalExtern qual) #[] _ => some qual
  | sem =>
    match deref fuel sem with
      | .NeutVar qual => some qual
      | _ => none

private def isRefExpr (fuel : Nat) : BackendSemantics → Bool :=
  Option.isSome ∘ caseExternVar fuel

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

def evalUpdate (lhs : BackendSemantics) (props : Array (CoreProp BackendSemantics)) : BackendSemantics :=
  .NeutUpdate lhs props

def mkUncurriedAppRewrite (_ : Nat) (_ : Env) (hd : BackendSemantics) (_ : Nat) : BackendSemantics :=
  hd

private def isAbs : BackendExpr → Bool
  | .ExprSyntax _ (.Abs _ _)
  | .ExprSyntax _ (.UncurriedAbs _ _)
  | .ExprSyntax _ (.UncurriedEffectAbs _ _)
  | .ExprSyntax _ (.EffectDefer _) => true
  | _ => false

private def isKnownEffect : BackendExpr → Bool
  | .ExprSyntax _ (.PrimEffect _)
  | .ExprSyntax _ (.UncurriedEffectApp _ _)
  | .ExprSyntax _ (.EffectBind _ _ _ _)
  | .ExprSyntax _ (.EffectDefer _) => true
  | _ => false

def shouldInlineLet (level : Level) (a b : BackendExpr) : Bool :=
  let s1 : BackendAnalysis := HasAnalysis.analysisOf a
  let s2 : BackendAnalysis := HasAnalysis.analysisOf b
  match s2.usages.get? level with
  | none => true
  | some (u : Usage) =>
      s1.complexity == .Trivial
        || (u.captured == .CaptureNone && u.total == 1)
        || (compare u.captured .CaptureBranch != .gt && compare s1.complexity .Deref != .gt && s1.size < 5)
        || (s1.complexity == .Deref && u.call == u.total)
        || (s1.complexity == .KnownSize && u.total == 1)
        || (isAbs a && (u.total == 1 || s1.usages.isEmpty || s1.size < 16))
        || (isKnownEffect a && u.total == 1)

private def shouldInlineExternReference (an : BackendAnalysis) : Bool :=
  compare an.complexity .Deref != .gt && an.size < 16

private def shouldInlineExternAppArg (usage : Usage) : BackendSemantics → Bool
  | .SemLam _ _ _ =>
      compare usage.captured .CaptureBranch != .gt && usage.total > 0 && usage.call == usage.total
  | _ => false

private def shouldInlineExternApp (an : BackendAnalysis) (args : Array BackendSemantics) : Bool :=
  let delayed := an.args.size > 0
  (compare an.complexity .Deref != .gt && an.size < 16) ||
  (an.usages.isEmpty && !an.externs && an.size < 64) ||
  (delayed && an.args.size <= args.size && an.size < 16) ||
  (delayed && (Array.zipWith shouldInlineExternAppArg an.args args).any (fun b => b) && an.size < 16)

private def shouldInlineExternAccessor (an : BackendAnalysis) : Bool :=
  compare an.complexity .Deref != .gt && an.size < 16

private def shouldInlineExternLiteral : Literal BackendExpr → Bool
  | .LitInt _ => true
  | .LitNumber _ => true
  | .LitString value => value.length <= 32
  | .LitChar _ => true
  | .LitBoolean _ => true
  | .LitArray values => values.isEmpty
  | .LitRecord props => props.isEmpty

mutual
  def makeLet (fuel : Nat) (_ident : Option PSIdent) (binding : BackendSemantics) (k : BackendSemantics → BackendSemantics) : BackendSemantics :=
    k binding
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def makeEffectBind (fuel : Nat) (_ident : Option PSIdent) (binding : BackendSemantics) (k : BackendSemantics → BackendSemantics) : BackendSemantics :=
    k binding
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

    | prop :: tail =>
        makeLet f' none (eval f' env prop.value) fun val =>
          evalGoRecord f' env body tail (acc.push { key := prop.key, value := val })
  termination_by f
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalGoUpdate (f : Nat) (env : Env) (hd' : BackendSemantics) (body : BackendExpr) (rest : List (CoreProp BackendExpr)) (acc : Array (CoreProp BackendSemantics)) : BackendSemantics :=
    if f == 0 then .NeutFail "Out of fuel in evalGoUpdate" else
    let f' := f - 1
    match rest with
    | [] => eval f' (bindLocal env (.One (.NeutUpdate hd' acc))) body
    | prop :: tail =>
        makeLet f' none (eval f' env prop.value) fun val =>
          evalGoUpdate f' env hd' body tail (acc.push { key := prop.key, value := val })
  termination_by f
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalGoArray (f : Nat) (env : Env) (body : BackendExpr) (rest : List BackendExpr) (acc : Array BackendSemantics) : BackendSemantics :=
    if f == 0 then .NeutFail "Out of fuel in evalGoArray" else
    let f' := f - 1
    match rest with
    | [] => eval f' (bindLocal env (.One (.NeutLit (.LitArray acc)))) body
    | expr :: tail =>
        makeLet f' none (eval f' env expr) fun val =>
          evalGoArray f' env body tail (acc.push val)
  termination_by f
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalGoData (f : Nat) (env : Env) (qual : Qualified PSIdent) (ct : ConstructorType) (proper : ProperName) (tag : PSIdent) (body : BackendExpr) (rest : List (String × BackendExpr)) (acc : Array (String × BackendSemantics)) : BackendSemantics :=
    if f == 0 then .NeutFail "Out of fuel in evalGoData" else
    let f' := f - 1
    match rest with
    | [] => eval f' (bindLocal env (.One (.NeutData qual ct proper tag acc))) body
    | (field, expr) :: tail =>
        makeLet f' none (eval f' env expr) fun val =>
          evalGoData f' env qual ct proper tag body tail (acc.push (field, val))
  termination_by f
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)
  decreasing_by sorry

  def evalBranches (fuel : Nat) (branches : Array ((Nat → BackendSemantics) × (Nat → BackendSemantics))) (default : Nat → BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalBranches" else
    let fuel' := fuel - 1
    .SemBranch (branches.map fun (cond, res) => (cond, res)) (default) []
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def applySemBranchContext (fuel : Nat) (leafEnv : SemEnv) (ctx : Ctx) (sem : BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in applySemBranchContext" else
    let fuel' := fuel - 1
    match ctx with
    | [] => sem
    | head :: tail =>
        match head with
        | .DistLet macroEnv _ _ body =>
            let env := { leafEnv with currentModule := macroEnv.currentModule, locals := macroEnv.locals, directives := macroEnv.directives }
            let env' := bindLocal env (.One sem)
            eval fuel' env' body
        | .MkFnNext macroEnv ident _ body =>
            let env := { leafEnv with currentModule := macroEnv.currentModule, locals := macroEnv.locals, directives := macroEnv.directives }
            let env' := bindLocal env (.One sem)
            .SemMkFn (.MkFnNext ident env'.toSemEnv body)
        | .MkUncurriedAppRewrite macroEnv spine =>
            let env := { leafEnv with currentModule := macroEnv.currentModule, locals := macroEnv.locals, directives := macroEnv.directives }
            mkUncurriedAppRewrite fuel' env sem spine.size
        | .DistApp args => evalApp fuel' (leafEnv.withSemEnv .empty) sem args
        | .DistUncurriedApp args => evalUncurriedApp fuel' (leafEnv.withSemEnv .empty) sem args
        | .DistAccessor acc => evalAccessor fuel' (leafEnv.withSemEnv .empty) sem acc
        | .DistPrimOp1 op => evalPrimOp fuel' (leafEnv.withSemEnv .empty) (.Op1 op sem)
        | .DistPrimOp2L op rhs => evalPrimOp fuel' (leafEnv.withSemEnv .empty) (.Op2 op sem rhs)
        | .DistPrimOp2R lhs op => evalPrimOp fuel' (leafEnv.withSemEnv .empty) (.Op2 op lhs sem)
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def rewriteBranches (fuel : Nat) (leafEnv : Env) (ctx : SemBranchContext) (sem : BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in rewriteBranches" else
    let fuel' := fuel - 1
    match sem with
    | .SemLet ident val captured body ctxs =>
        .SemLet ident val captured body (ctx :: ctxs)
    | .SemLetRec captured bindings body ctxs =>
        .SemLetRec captured bindings body (ctx :: ctxs)
    | .SemBranch branches default ctxs =>
        .SemBranch branches default (ctx :: ctxs)
    | .SemEffectBind ident val captured body ctxs =>
        .SemEffectBind ident val captured body (ctx :: ctxs)
    | _ => applySemBranchContext fuel' leafEnv ctx sem
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalRefSpine (fuel : Nat) (env : Env) (ref : EvalRef) (spine : Array ExternSpine)
      (next : Nat → BackendSemantics) : ExternSpine → BackendSemantics
    | .ExternApp args => evalApp fuel env (next fuel) args
    | .ExternUncurriedApp args => evalUncurriedApp fuel env (next fuel) args
    | .ExternAccessor acc => evalAccessor fuel env (next fuel) acc
    | .ExternPrimOp op => evalPrimOp fuel env (.Op1 op (next fuel))
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalAccessor (fuel : Nat) (env : Env) (lhs : BackendSemantics) (accessor : BackendAccessor) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalAccessor" else
    let fuel' := fuel - 1
    match deref fuel lhs with
    | .SemRef ref spine next => evalRef fuel env ref spine (.ExternAccessor accessor) next (fun f => evalAccessor f env lhs accessor)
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
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalPrimOp (fuel : Nat) (env : Env) : BackendOperator BackendSemantics → BackendSemantics
    | .Op1 op value =>
        match op, deref fuel value with
        | .OpBooleanNot, .NeutLit (.LitBoolean b) => liftBoolean (!b)
        | .OpIntBitNot, .NeutLit (.LitInt n) => liftInt (~~~n)
        | .OpIntNegate, .NeutLit (.LitInt n) => liftInt (-n)
        | .OpNumberNegate, .NeutLit (.LitNumber n) => liftNumber (-n)
        | .OpArrayLength, .NeutLit (.LitArray arr) => liftInt arr.size
        | .OpIsTag qual, .NeutData qual' _ _ _ _ => liftBoolean (qual == qual')
        | _, .SemRef ref spine next => evalRef fuel env ref spine (.ExternPrimOp op) next (fun f => evalPrimOp f env (.Op1 op value))
        | _, .NeutFail err => .NeutFail err
        | _, value' => .NeutPrimOp (.Op1 op value')
    | .Op2 op left right =>
        match op, deref fuel left, deref fuel right with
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
            evalAccessor fuel env lhs (.GetIndex idx)
        | _, .NeutFail err, _ => .NeutFail err
        | _, _, .NeutFail err => .NeutFail err
        | _, lhs, rhs => .NeutPrimOp (.Op2 op lhs rhs)
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalMkFn (_ : Nat) (env : Env) (arity : Nat) (sem : BackendSemantics) : MkFnSem :=
    if arity == 0 then .MkFnApplied sem
    else .MkFnNextApply arity sem env.toSemEnv
  termination_by _fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalUncurriedApp (fuel : Nat) (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalUncurriedApp" else
    let fuel' := fuel - 1
    match hd with
    | .SemMkFn mk => evalUncurriedBeta fuel' env .NeutUncurriedApp mk spine
    | .SemLet _ _ _ _ _ =>
        rewriteBranches fuel' env (.DistUncurriedApp spine) hd
    | .NeutFail err => .NeutFail err
    | _ => .NeutUncurriedApp hd spine
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalUncurriedEffectApp (fuel : Nat) (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalUncurriedEffectApp" else
    let fuel' := fuel - 1
    match hd with
    | .SemMkEffectFn mk => evalUncurriedBeta fuel' env .NeutUncurriedEffectApp mk spine
    | .SemLet _ _ _ _ _ =>
        rewriteBranches fuel' env (.DistUncurriedApp spine) hd
    | .NeutFail err => .NeutFail err
    | _ => .NeutUncurriedEffectApp hd spine
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalUncurriedBeta (fuel : Nat) (env : Env)
      (fn : BackendSemantics → Array BackendSemantics → BackendSemantics)
      (mk : MkFnSem) (spine : Array BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalUncurriedBeta" else
    let fuel' := fuel - 1
    evalUncurriedBetaGo fuel' env fn spine mk 0
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def evalUncurriedBetaGo (fuel : Nat) (env : Env)
      (fn : BackendSemantics → Array BackendSemantics → BackendSemantics)
      (spine : Array BackendSemantics) (mk' : MkFnSem) (idx : Nat) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalUncurriedBetaGo" else
    let fuel' := fuel - 1
    if h : idx < spine.size then
      let arg := spine[idx]'h
      match mk' with
      | .MkFnNext _ captured body =>
          match arg with
          | .NeutFail err => BackendSemantics.NeutFail err
          | _ =>
              makeLet fuel' none arg fun nextArg =>
                let env' := bindLocal (env.withSemEnv captured) (.One nextArg)
                let sem := eval fuel' env' body
                match sem with
                | .SemMkFn mkNext => evalUncurriedBetaGo fuel' env fn spine mkNext (idx + 1)
                | _ => evalUncurriedBetaGo fuel' env fn spine (.MkFnApplied sem) (idx + 1)
      | .MkFnNextApply remaining sem' captured =>
          match arg with
          | .NeutFail err => BackendSemantics.NeutFail err
          | _ =>
              makeLet fuel' none arg fun nextArg =>
                let env' := bindLocal (env.withSemEnv captured) (.One nextArg)
                evalUncurriedBetaGo fuel' env fn spine (evalMkFn fuel' env' remaining (evalApp fuel' env' sem' #[nextArg])) (idx + 1)
      | .MkFnApplied a => fn a (spine.extract idx spine.size)
    else
      match mk' with
      | .MkFnApplied a => a
      | _ => BackendSemantics.NeutFail "Uncurried function applied to too few arguments"
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def mkFnFromArgs (fuel : Nat) (env : Env) (args : Array (Option PSIdent × Level)) (body : BackendExpr) : MkFnSem :=
    match args.toList with
    | [] => .MkFnApplied (eval fuel env body)
    | (ident, _) :: rest =>
        let nextBody :=
          match rest with
          | [] => body
          | _ =>
              .ExprSyntax default (.UncurriedAbs
                (rest.toArray.map fun (ident', level') => ({ ident := ident', level := level' } : LocalRef))
                body)
        .MkFnNext ident env.toSemEnv nextBody
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalExternFromImpl (fuel : Nat) (env : Env) (qual : Qualified PSIdent)
      (impl : BackendAnalysis × ExternImpl) (spine : Array ExternSpine) : Option BackendSemantics :=
    if fuel == 0 then none else
    let fuel' := fuel - 1
    match impl, spine with
    | (analysis, .ExternExpr group expr), #[] =>
        let ref : EvalRef := .EvalExtern qual
        let env' := envForGroup env ref .InlineRef group
        match lookupDirective env ref .InlineRef with
        | some .InlineNever => some (.NeutVar qual)
        | some .InlineAlways => some (eval fuel' env' expr)
        | some (.InlineArity _) => none
        | some .InlineDefault
        | none =>
            match expr with
            | .ExprSyntax _ (.Lit lit) =>
                if shouldInlineExternLiteral lit then some (eval fuel' env' expr) else none
            | _ =>
                if isRefExpr fuel' (eval fuel' env' expr) && shouldInlineExternReference analysis then
                  some (eval fuel' env' expr)
                else
                  none
    | (analysis, .ExternExpr group expr), #[.ExternApp args] =>
        let ref : EvalRef := .EvalExtern qual
        let env' := envForGroup env ref .InlineRef group
        match lookupDirective env ref .InlineRef with
        | some .InlineNever => some (neutralSpine (.NeutVar qual) spine)
        | some .InlineAlways => some (evalApp fuel' env (eval fuel' env' expr) args)
        | some (.InlineArity arity) =>
            if arity <= args.size then some (evalApp fuel' env (eval fuel' env' expr) args) else none
        | some .InlineDefault
        | none =>
            if shouldInlineExternApp analysis args then
              some (evalApp fuel' env (eval fuel' env' expr) args)
            else
              none
    | (_, .ExternDict group props), #[.ExternAccessor (.GetProp prop)] =>
        let ref : EvalRef := .EvalExtern qual
        let env' := envForGroup env ref (.InlineProp prop) group
        match props.findSome? (fun entry => if entry.key == prop then some entry.value else none) with
        | some (propAnalysis, body) =>
            match lookupDirective env ref (.InlineProp prop) with
            | some .InlineNever => some (neutralSpine (.NeutVar qual) spine)
            | some .InlineAlways => some (eval fuel' env' body)
            | some (.InlineArity _) => none
            | some .InlineDefault
            | none =>
                if shouldInlineExternAccessor propAnalysis then
                  some (eval fuel' env' body)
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
            | some .InlineAlways => some (evalApp fuel' env (eval fuel' env' body) args)
            | some (.InlineArity arity) =>
                if arity <= args.size then some (evalApp fuel' env (eval fuel' env' body) args) else none
            | some .InlineDefault
            | none =>
                if shouldInlineExternApp propAnalysis args then
                  some (evalApp fuel' env (eval fuel' env' body) args)
                else
                  none
        | none => none
    | (_, .ExternCtor _ ty proper ident fields), #[.ExternApp args] =>
        if fields.size == args.size then
          some (.NeutData qual ty proper ident (Array.zip fields args))
        else
          none
    | _, _ => none
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalExternRefFromImpl (fuel : Nat) (env : Env) (qual : Qualified PSIdent) (impl : BackendAnalysis × ExternImpl) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalExternRefFromImpl" else
    let fuel' := fuel - 1
    match impl with
    | (_, .ExternExpr group expr) =>
        if isRefExpr fuel' (eval fuel' env expr) then
          eval fuel' (envForGroup env (.EvalExtern qual) .InlineRef group) expr
        else
          .NeutVar qual
    | (_, .ExternDict group props) =>
        let env' := envForGroup env (.EvalExtern qual) .InlineRef group
        .NeutLit (.LitRecord (props.map fun prop =>
          { key := prop.key
          , value := eval fuel' (envForGroup env' (.EvalExtern qual) (.InlineProp prop.key) group) prop.value.snd
          }))
    | _ => .NeutVar qual


  def evalRef (fuel : Nat) (env : Env) (ref : EvalRef) (spine : Array ExternSpine)
      (last : ExternSpine) (next : Nat → BackendSemantics) (onFail : Nat → BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail s!"Out of fuel in evalRef: {repr ref}" else
    let fuel' := fuel - 1
    let spine' := snocSpine spine last
    match ref with
    | .EvalExtern qual =>
        match env.foreignSemantics.get? qual with
        | some foreign =>
            match foreign fuel' env.toSemEnv qual spine' with
            | some sem => sem
            | none =>
                match env.implementations.get? qual with
                | some impl =>
                    match evalExternFromImpl fuel' env qual impl spine' with
                    | some sem => sem
                    | none => .SemRef ref spine' (fun f => deref f (evalRefSpine f env ref spine next last))
                | none => .SemRef ref spine' (fun f => deref f (evalRefSpine f env ref spine next last))
        | none =>
            match env.implementations.get? qual with
            | some impl =>
                match evalExternFromImpl fuel' env qual impl spine' with
                | some sem => sem
                | none => .SemRef ref spine' (fun f => deref f (evalRefSpine f env ref spine next last))
            | none => .SemRef ref spine' (fun f => deref f (evalRefSpine f env ref spine next last))
    | _ => .SemRef ref spine' (fun f => deref f (evalRefSpine f env ref spine next last))
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalAppGo (fuel : Nat) (env : Env) (spine : Array BackendSemantics) (hd : BackendSemantics) (idx : Nat) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalAppGo" else
    let fuel' := fuel - 1
    if h : idx < spine.size then
      let arg := spine[idx]'h
      match hd with
      | .SemLam _ captured body =>
          makeLet fuel' none arg fun nextArg =>
            let env' := bindLocal (env.withSemEnv captured) (.One nextArg)
            evalAppGo fuel' env spine (eval fuel' env' body) (idx + 1)
      | .SemLet _ value captured body _ =>
          let shouldInline :=
            match value with
            | .NeutLocal _ _ => true
            | .NeutStop _ => true
            | .NeutVar _ => true
            | _ => false
          if shouldInline then
            let env' := bindLocal (env.withSemEnv captured) (.One value)
            evalAppGo fuel' env spine (eval fuel' env' body) idx
          else
            rewriteBranches fuel' env (.DistApp spine) hd
      | .SemRef ref prev next =>
          let nextHd := evalRef fuel env ref prev (.ExternApp #[arg]) next (fun f => evalApp f env (next f) (spine.extract idx spine.size))
          evalAppGo fuel' env spine nextHd (idx + 1)
      | .NeutFail err => BackendSemantics.NeutFail err
      | _ => .NeutApp hd (spine.extract idx spine.size)
    else
      hd

  def evalApp (fuel : Nat) (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    if fuel == 0 then .NeutFail "Out of fuel in evalApp" else
    let fuel' := fuel - 1
    evalAppGo fuel' env spine hd 0
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)


  def evalLoopUncurried (fuel : Nat) (env' : Env) (body : BackendExpr) : List LocalRef → MkFnSem
    | [] => .MkFnApplied (eval fuel env' body)
    | arg :: rest =>
        let nextBody :=
          if rest.isEmpty then body
          else .ExprSyntax default (.UncurriedAbs rest.toArray body)
        .MkFnNext arg.ident env'.toSemEnv nextBody

  def evalLoopUncurriedEffect (fuel : Nat) (env' : Env) (body : BackendExpr) : List LocalRef → MkFnSem
    | [] => .MkFnApplied (eval fuel env' body)
    | arg :: rest =>
        let nextBody :=
          if rest.isEmpty then body
          else .ExprSyntax default (.UncurriedEffectAbs rest.toArray body)
        .MkFnNext arg.ident env'.toSemEnv nextBody

  def eval (fuel : Nat) (env : Env) (expr : BackendExpr) : BackendSemantics :=
    if fuel == 0 then .NeutFail s!"Out of fuel in eval: {repr expr}" else
    let fuel' := fuel - 1
    match expr with
    | .ExprRewrite _ rewrite =>
        match rewrite with
        | .RewriteInline _ _ binding body =>
            eval fuel' (bindLocal env (.One (eval fuel' env binding))) body
        | .RewriteUncurry ident _ args binding body =>
            let newFn := .SemMkFn (mkFnFromArgs fuel' env args binding)
            let env' := bindLocal env (.One (mkUncurriedAppRewrite fuel' env newFn args.size))
            .SemLet ident newFn env.toSemEnv body []
        | .RewriteStop qual => .NeutStop qual
        | .RewriteUnpackOp _ _ op body =>
            match op with
            | .UnpackRecord props =>
                evalGoRecord fuel' env body props.toList #[]
            | .UnpackUpdate hd props =>
                makeLet fuel' none (eval fuel' env hd) fun hd' =>
                  evalGoUpdate fuel' env hd' body props.toList #[]
            | .UnpackArray exprs =>
                evalGoArray fuel' env body exprs.toList #[]
            | .UnpackData qual ct proper tag fields =>
                evalGoData fuel' env qual ct proper tag body fields.toList #[]
        | .RewriteDistBranchesLet ident level branches deflt body =>
            rewriteBranches fuel' env (.DistLet env.toSemEnv ident level body) <|
              evalBranches fuel'
                (branches.map fun pair => ((fun _ => eval fuel' env pair.fst), (fun _ => eval fuel' env pair.snd)))
                (fun _ => eval fuel' env deflt)
        | .RewriteDistBranchesOp branches deflt op =>
            let dist : SemBranchContext :=
              match op with
              | .DistApp spine => .DistApp (spine.map (eval fuel' env))
              | .DistUncurriedApp spine => .DistUncurriedApp (spine.map (eval fuel' env))
              | .DistAccessor acc => .DistAccessor acc
              | .DistPrimOp1 op1 => .DistPrimOp1 op1
              | .DistPrimOp2L op2 rhs => .DistPrimOp2L op2 (eval fuel' env rhs)
              | .DistPrimOp2R lhs op2 => .DistPrimOp2R (eval fuel' env lhs) op2
            rewriteBranches fuel' env dist <|
              evalBranches fuel'
                (branches.map fun pair => ((fun _ => eval fuel' env pair.fst), (fun _ => eval fuel' env pair.snd)))
                (fun _ => eval fuel' env deflt)
    | .ExprSyntax _ syn =>
        match syn with
        | .Var qual =>
            match env.foreignSemantics.get? qual with
            | some foreign =>
                match foreign fuel' env.toSemEnv qual #[] with
                | some sem => sem
                | none =>
                    match env.implementations.get? qual with
                    | some impl =>
                        match evalExternFromImpl fuel' env qual impl #[] with
                        | some sem => sem
                        | none =>
                            .SemRef (.EvalExtern qual) #[] (fun _ =>
                              match env.implementations.get? qual with
                              | some impl' => evalExternRefFromImpl fuel' env qual impl'
                              | none => .NeutVar qual)
                    | none => .SemRef (.EvalExtern qual) #[] (fun _ => .NeutVar qual)
            | none =>
                match env.implementations.get? qual with
                | some impl =>
                    match evalExternFromImpl fuel' env qual impl #[] with
                    | some sem => sem
                    | none =>
                        .SemRef (.EvalExtern qual) #[] (fun _ => evalExternRefFromImpl fuel' env qual impl)
                | none => .SemRef (.EvalExtern qual) #[] (fun _ => .NeutVar qual)
        | .Local ident level =>
            match lookupLocal env level with
            | some (.One value) => value
            | some (.Group group) =>
                match ident with
                | some ident' =>
                    match group.findSome? (fun (name, thunk) => if name == ident' then some (thunk fuel') else none) with
                    | some value => value
                    | none => .NeutLocal ident level
                | none => .NeutLocal ident level
            | _ => .NeutLocal ident level
        | .Lit lit => .NeutLit (lit.map (eval fuel' env))
        | .App abstraction arguments => evalApp fuel' env (eval fuel' env abstraction) (arguments.map (eval fuel' env))
        | .Abs arguments body =>
            match arguments.toList with
            | [] => eval fuel' env body
            | { ident, .. } :: rest =>
                let body' :=
                  if rest.isEmpty then body
                  else .ExprSyntax default (.Abs rest.toArray body)
                .SemLam ident env.toSemEnv body'
        | .UncurriedApp abstraction arguments =>
            evalUncurriedApp fuel' env (eval fuel' env abstraction) (arguments.map (eval fuel' env))
        | .UncurriedAbs arguments body =>
            .SemMkFn (evalLoopUncurried fuel' env body arguments.toList)
        | .UncurriedEffectApp abstraction arguments =>
            evalUncurriedEffectApp fuel' env (eval fuel' env abstraction) (arguments.map (eval fuel' env))
        | .UncurriedEffectAbs arguments body =>
            .SemMkEffectFn (evalLoopUncurriedEffect fuel' env body arguments.toList)
        | .Accessor expression accessor => evalAccessor fuel' env (eval fuel' env expression) accessor
        | .Update expression updates =>
            evalUpdate (eval fuel' env expression) (updates.map fun prop => { prop with value := eval fuel' env prop.value })
        | .CtorSaturated name ty proper ident fields =>
            .NeutData name ty proper ident (fields.map fun (field, value) => (field, eval fuel' env value))
        | .CtorDef ty proper ident fieldNames =>
            .NeutCtorDef { moduleName := some env.currentModule, value := ident } ty proper ident fieldNames
        | .Let ident level value body =>
            let value' := eval fuel' env value
            if shouldInlineLet level value body then
              let env' := bindLocal env (.One value')
              eval fuel' env' body
            else
              .SemLet ident value' env.toSemEnv body []
        | .LetRec _ bindings body =>
            .SemLetRec env.toSemEnv bindings body []
        | .EffectBind ident _ value body =>
            .SemEffectBind ident (eval fuel' env value) env.toSemEnv body []
        | .EffectPure value => .SemEffectPure (eval fuel' env value)
        | .EffectDefer value => .SemEffectDefer env.toSemEnv (.ExprSyntax default (.EffectDefer value))
        | .Branch branches default =>
            evalBranches fuel'
              (branches.map fun pair => ((fun _ => eval fuel' env pair.fst), (fun _ => eval fuel' env pair.snd)))
              (fun _ => eval fuel' env default)
        | .PrimOp op => evalPrimOp fuel' env (op.map (eval fuel' env))
        | .PrimEffect effect => .NeutPrimEffect (effect.map (eval fuel' env))
        | .PrimUndefined => .NeutPrimUndefined
        | .Fail msg => .NeutFail msg
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)

  def quote (fuel : Nat) (env : Env) (ctx : Ctx) (sem : BackendSemantics) : BackendExpr :=
    if fuel == 0 then .ExprSyntax default (.Fail "Out of fuel in quote") else
    let fuel' := fuel - 1
    match sem with
    | .SemRef ref spine _ => quote fuel' env ctx (neutralSpine (evalEvalRef ref) spine)
    | .SemLet ident value captured body ctxs =>
        let ctx' := purely ctx
        let (level, ctx'') := nextLevel ctx'
        let env' := bindLocal (env.withSemEnv captured) (.One (.NeutLocal ident level))
        let semBody := ctxs.foldr (fun c s => applySemBranchContext fuel' env' c s) (eval fuel' env' body)
        build ctx (.Let ident level (quote fuel' env ctx' value) (quote fuel' env' ctx'' semBody))
    | .SemLetRec captured bindings body ctxs =>
        let ctx' := purely ctx
        let (level, ctx'') := nextLevel ctx'
        let neutBindings : Array (PSIdent × (Nat → BackendSemantics)) := bindings.map fun (ident, _) => (ident, fun _ => .NeutLocal (some ident) level)
        let env' := bindLocal (env.withSemEnv captured) (.Group neutBindings)
        let quotedBindings := bindings.map fun (ident, value) => (ident, quote fuel' env ctx' (eval fuel' env' value))
        let semBody := ctxs.foldr (fun c s => applySemBranchContext fuel' env' c s) (eval fuel' env' body)
        build ctx (.LetRec level quotedBindings (quote fuel' env' ctx'' semBody))
    | .SemEffectBind ident value captured body ctxs =>
        let ctx' := effectfully ctx
        let (level, ctx'') := nextLevel ctx'
        let env' := bindLocal (env.withSemEnv captured) (.One (.NeutLocal ident level))
        let semBody := ctxs.foldr (fun c s => applySemBranchContext fuel' env' c s) (eval fuel' env' body)
        build ctx (.EffectBind ident level (quote fuel' env ctx' value) (quote fuel' env' ctx'' semBody))
    | .SemBranch branches default ctxs =>
        let pureCtx := purely ctx
        let applyCtxs := fun sem f => ctxs.foldr (fun c s => applySemBranchContext f env c s) sem
        build ctx (.Branch
          (branches.map fun (cond, body) => { fst := quote fuel' env pureCtx (cond fuel'), snd := quote fuel' env ctx (applyCtxs (body fuel') fuel') })
          (quote fuel' env ctx (applyCtxs (default fuel') fuel')))
    | .SemLam ident captured body =>
        let (level, ctx') := nextLevel (purely ctx)
        let env' := bindLocal (env.withSemEnv captured) (.One (.NeutLocal ident level))
        build ctx (.Abs #[{ ident, level }] (quote fuel' env' (purely ctx') (eval fuel' env' body)))
    | .SemEffectPure value => build ctx (.EffectPure (quote fuel' env (purely ctx) value))
    | .SemEffectDefer captured body =>
        let env' := env.withSemEnv captured
        build ctx (.EffectDefer (quote fuel' env' (effectfully ctx) (eval fuel' env' body)))
    | .NeutLocal ident level => buildDefault ctx (.Local ident level)
    | .NeutVar qual => buildDefault ctx (.Var qual)
    | .NeutStop qual => buildStop ctx qual
    | .NeutData name type properName ident fields =>
        buildDefault ctx (.CtorSaturated name type properName ident (fields.map fun (field, value) => (field, quote fuel' env ctx value)))
    | .NeutCtorDef _ type properName ident fieldNames =>
        buildDefault ctx (.CtorDef type properName ident fieldNames)
    | .NeutApp fn args =>
        buildDefault ctx (.App (quote fuel' env (purely ctx) fn) (args.map (quote fuel' env (purely ctx))))
    | .NeutAccessor expr accessor =>
        buildDefault ctx (.Accessor (quote fuel' env ctx expr) accessor)
    | .NeutUpdate expr updates =>
        buildDefault ctx (.Update (quote fuel' env ctx expr) (updates.map fun prop => { prop with value := quote fuel' env ctx prop.value }))
    | .NeutLit lit => buildDefault ctx (.Lit (lit.map (quote fuel' env ctx)))
    | .NeutFail msg => buildDefault ctx (.Fail msg)
    | .NeutUncurriedApp fn args =>
        buildDefault ctx (.UncurriedApp (quote fuel' env (purely ctx) fn) (args.map (quote fuel' env (purely ctx))))
    | .NeutUncurriedEffectApp fn args =>
        buildDefault ctx (.UncurriedEffectApp (quote fuel' env (purely ctx) fn) (args.map (quote fuel' env (purely ctx))))
    | .NeutPrimOp op => buildDefault ctx (.PrimOp (op.map (quote fuel' env ctx)))
    | .NeutPrimEffect effect => buildDefault ctx (.PrimEffect (effect.map (quote fuel' env (purely ctx))))
    | .NeutPrimUndefined => buildDefault ctx .PrimUndefined
    | _ => .ExprSyntax default .PrimUndefined
  termination_by fuel
  decreasing_by
    simp_wf
    repeat (first | apply Nat.sub_lt_self | apply Nat.lt_succ_self | rfl | assumption | aesop)
end

def optimize (traceSteps : Bool) (ctx : Ctx) (env : Env) (_ : Qualified PSIdent) (limit : Int) (original : BackendExpr) : Array BackendExpr × BackendExpr :=
  let fuel : Nat := limit.toNat
  let quoted : BackendExpr := quote fuel env ctx (eval fuel env original)
  (if traceSteps then #[original, quoted] else #[], quoted)

partial def foldBackendExpr {α : Type} [Inhabited α] (foldSyntax : BackendSyntax α → α) (foldRewrite : BackendRewrite → α → α) (expr : BackendExpr) : α :=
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

end PureScript.Backend.Optimizer.Semantics
