module
public import Std.Data.TreeMap
public import Std.Data.TreeSet
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptBackendOptimizer.Syntax
public import PurescriptBackendOptimizer.Pair
public import PurescriptBackendOptimizer.Analysis
public import PurescriptLanguageCstParser.Types.PType.Basic
@[expose] public section

namespace PurescriptBackendOptimizer.Semantics

open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Syntax
open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open NonEmpty.ArrayUtil
open NonEmpty.ArrayCorrectByConstruction
open NonEmpty.String
open PurescriptBackendOptimizer.Analysis

def beq_BackendAnalysis (a b : BackendAnalysis) : Bool := a == b

def beq_array (f : α → α → Bool) (as bs : Array α) : Bool :=
  as.size == bs.size && (as.zip bs).all (fun (a, b) => f a b)

inductive EvalRef where
  | EvalExtern (name : Qualified Ident)
  | EvalLocal (ident : Option Ident) (level : Level)
deriving BEq, Ord, Hashable, Repr

instance : Inhabited EvalRef where
  default := .EvalExtern default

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

abbrev InlineDirectiveMap := Array (EvalRef × Array (InlineAccessor × InlineDirective))

def InlineDirectiveMap.get? (m : InlineDirectiveMap) (ref : EvalRef) : Option (Array (InlineAccessor × InlineDirective)) :=
  m.find? (fun x => x.1 == ref) |>.map (·.2)

def InlineDirectiveMap.getD (m : InlineDirectiveMap) (ref : EvalRef) (default : Array (InlineAccessor × InlineDirective)) : Array (InlineAccessor × InlineDirective) :=
  m.get? ref |>.getD default

def InlineDirectiveMap.insert (m : InlineDirectiveMap) (ref : EvalRef) (accs : Array (InlineAccessor × InlineDirective)) : InlineDirectiveMap :=
  match m.findIdx? (fun x => x.1 == ref) with
  | some idx => m.set! idx (ref, accs)
  | none => m.push (ref, accs)

def InlineAccessorMap.get? (m : Array (InlineAccessor × InlineDirective)) (acc : InlineAccessor) : Option InlineDirective :=
  m.find? (fun x => x.1 == acc) |>.map (·.2)

def InlineAccessorMap.insert (m : Array (InlineAccessor × InlineDirective)) (acc : InlineAccessor) (dir : InlineDirective) : Array (InlineAccessor × InlineDirective) :=
  match m.findIdx? (fun x => x.1 == acc) with
  | some idx => m.set! idx (acc, dir)
  | none => m.push (acc, dir)

structure CtorMeta where
  fields : Array String
  tag : Int
deriving BEq, Repr

structure DataTypeMeta where
  constructors : Array (Ident × CtorMeta)
  size : Int
deriving BEq, Repr

inductive LocalBinding (a : Type) where
  | One (value : a)
  | Group (bindings : Array (Ident × a))
deriving BEq, Repr

mutual
  inductive BackendExpr where
    | ExprSyntax (ann : BackendAnalysis) (syn : BackendSyntax BackendExpr)
    | ExprRewrite (ann : BackendAnalysis) (rw : BackendRewrite)
  deriving BEq, Repr

  inductive BackendRewrite where
    | RewriteInline (ident : Option Ident) (level : Level) (value : BackendExpr) (body : BackendExpr)
    | RewriteUncurry (ident : Option Ident) (level : Level) (args : Array (Option Ident × Level)) (value : BackendExpr) (body : BackendExpr)
    | RewriteStop (name : Qualified Ident)
    | RewriteUnpackOp (ident : Option Ident) (level : Level) (op : UnpackOp) (body : BackendExpr)
    | RewriteDistBranchesLet (ident : Option Ident) (level : Level) (branches : Array (Pair BackendExpr)) (value : BackendExpr) (body : BackendExpr)
    | RewriteDistBranchesOp (branches : Array (Pair BackendExpr)) (default : BackendExpr) (op : DistOp)
  deriving BEq, Repr

  inductive UnpackOp where
    | UnpackRecord (props : Array (CoreProp BackendExpr))
    | UnpackUpdate (expression : BackendExpr) (updates : Array (CoreProp BackendExpr))
    | UnpackArray (elements : Array BackendExpr)
    | UnpackData (name : Qualified Ident) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fields : Array (String × BackendExpr))
  deriving BEq, Repr

  inductive DistOp where
    | DistApp (arguments : Array BackendExpr)
    | DistUncurriedApp (arguments : Array BackendExpr)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (right : BackendExpr)
    | DistPrimOp2R (left : BackendExpr) (op : BackendOperator2)

  structure Env where
    currentModule : ModuleName
    locals : Array (LocalBinding BackendSemantics)
    directives : InlineDirectiveMap
    implementations : Array (Qualified Ident × (BackendAnalysis × ExternImpl))

  inductive MkFnSem where
    | MkFnApplied (value : BackendSemantics)
    | MkFnNext (ident : Option Ident) (capturedEnv : Env) (body : BackendExpr)
    | MkFnNextApply (remaining : Nat) (sem : BackendSemantics) (capturedEnv : Env)
    | MkFnUncurriedAppRewrite (remaining : Nat) (hd : BackendSemantics) (acc : Array BackendSemantics)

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
    | DistLet (macroEnv : Env) (ident : Option Ident) (level : Level) (body : BackendExpr)
    | DistEffectBind (macroEnv : Env) (ident : Option Ident) (level : Level) (body : BackendExpr)
    | DistUpdate (updates : Array (CoreProp BackendSemantics))
    | DistAppL (hd : BackendSemantics) (rest : Array BackendSemantics)
    | DistUncurriedAppL (hd : BackendSemantics) (rest : Array BackendSemantics)
    | MkFnNext (macroEnv : Env) (ident : Option Ident) (level : Level) (body : BackendExpr)
    | MkUncurriedAppRewrite (macroEnv : Env) (spine : Array BackendSemantics)

  inductive BackendSemantics where
    | SemRef (name : Qualified Ident) (spine : Array ExternSpine) (next : Unit → BackendSemantics)
    | SemLam (ident : Option Ident) (capturedEnv : Env) (body : BackendExpr)
    | SemMkFn (fn : MkFnSem)
    | SemMkEffectFn (fn : MkFnSem)
    | SemLet (ident : Option Ident) (value : BackendSemantics) (capturedEnv : Env) (body : BackendExpr) (ctxs : Array SemBranchContext)
    | SemLetRec (capturedEnv : Env) (bindings : Array (Ident × BackendExpr)) (body : BackendExpr) (ctxs : Array SemBranchContext)
    | SemEffectBind (ident : Option Ident) (value : BackendSemantics) (capturedEnv : Env) (body : BackendExpr) (ctxs : Array SemBranchContext)
    | SemEffectPure (value : BackendSemantics)
    | SemEffectDefer (capturedEnv : Env) (body : BackendExpr)
    | SemBranch (branches : Array (BackendSemantics × BackendSemantics)) (default : Unit → BackendSemantics) (ctxs : Array SemBranchContext)
    | SemAssocOp (op : Sum (Qualified Ident) BackendOperator2) (args : Array BackendSemantics)
    | NeutLocal (ident : Option Ident) (level : Level)
    | NeutVar (name : Qualified Ident)
    | NeutStop (name : Qualified Ident)
    | NeutData (name : Qualified Ident) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fields : Array (String × BackendSemantics))
    | NeutCtorDef (name : Qualified Ident) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fieldNames : Array String)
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
    | NeutCurriedAppRewrite (capturedEnv : Env) (name : Qualified Ident) (acc : Array BackendSemantics) (remaining : Nat)

  inductive ExternImpl where
    | ExternExpr (deps : Array (Qualified Ident)) (expr : BackendExpr)
    | ExternDict (deps : Array (Qualified Ident)) (props : Array (CoreProp (BackendAnalysis × BackendExpr)))
    | ExternCtor (datatypeMeta : DataTypeMeta) (type : ConstructorType) (properName : ProperName) (ident : Ident) (fieldNames : Array String)
end

mutual
  partial def beq_BackendExpr (a b : BackendExpr) : Bool :=
    let _ : BEq BackendExpr := ⟨beq_BackendExpr⟩
    match a, b with
    | .ExprSyntax _ s1, .ExprSyntax _ s2 => s1 == s2
    | .ExprRewrite _ r1, .ExprRewrite _ r2 => beq_BackendRewrite r1 r2
    | _, _ => false

  partial def beq_BackendRewrite (a b : BackendRewrite) : Bool :=
    let _ : BEq BackendExpr := ⟨beq_BackendExpr⟩
    match a, b with
    | .RewriteInline id1 l1 v1 b1, .RewriteInline id2 l2 v2 b2 => id1 == id2 && l1 == l2 && v1 == v2 && b1 == b2
    | .RewriteUncurry id1 l1 as1 v1 b1, .RewriteUncurry id2 l2 as2 v2 b2 => id1 == id2 && l1 == l2 && as1 == as2 && v1 == v2 && b1 == b2
    | .RewriteStop n1, .RewriteStop n2 => n1 == n2
    | .RewriteUnpackOp id1 l1 o1 b1, .RewriteUnpackOp id2 l2 o2 b2 => id1 == id2 && l1 == l2 && beq_UnpackOp o1 o2 && b1 == b2
    | .RewriteDistBranchesLet id1 l1 bs1 v1 b1, .RewriteDistBranchesLet id2 l2 bs2 v2 b2 => id1 == id2 && l1 == l2 && bs1 == bs2 && v1 == v2 && b1 == b2
    | .RewriteDistBranchesOp bs1 d1 o1, .RewriteDistBranchesOp bs2 d2 o2 => bs1 == bs2 && d1 == d2 && beq_DistOp o1 o2
    | _, _ => false

  partial def beq_UnpackOp (a b : UnpackOp) : Bool :=
    let _ : BEq BackendExpr := ⟨beq_BackendExpr⟩
    match a, b with
    | .UnpackRecord ps1, .UnpackRecord ps2 => ps1 == ps2
    | .UnpackUpdate e1 us1, .UnpackUpdate e2 us2 => e1 == e2 && us1 == us2
    | .UnpackArray es1, .UnpackArray es2 => es1 == es2
    | .UnpackData n1 t1 p1 id1 f1, .UnpackData n2 t2 p2 id2 f2 => n1 == n2 && t1 == t2 && p1 == p2 && id1 == id2 && f1 == f2
    | _, _ => false

  partial def beq_DistOp (a b : DistOp) : Bool :=
    let _ : BEq BackendExpr := ⟨beq_BackendExpr⟩
    match a, b with
    | .DistApp as1, .DistApp as2 => as1 == as2
    | .DistUncurriedApp as1, .DistUncurriedApp as2 => as1 == as2
    | .DistPrimOp1 o1, .DistPrimOp1 o2 => o1 == o2
    | .DistPrimOp2L o1 r1, .DistPrimOp2L o2 r2 => o1 == o2 && r1 == r2
    | .DistPrimOp2R l1 o1, .DistPrimOp2R l2 o2 => l1 == l2 && o1 == o2
    | _, _ => false
end

instance : BEq BackendExpr := ⟨beq_BackendExpr⟩
instance : BEq BackendRewrite := ⟨beq_BackendRewrite⟩
instance : BEq UnpackOp := ⟨beq_UnpackOp⟩
instance : BEq DistOp := ⟨beq_DistOp⟩

instance : Repr (Unit → BackendSemantics) where reprPrec _ _ := "λ"
instance : Repr MkFnSem where reprPrec _ _ := "MkFnSem"
instance : Repr BackendSemantics where reprPrec _ _ := "BackendSemantics"
instance : Repr Env where reprPrec _ _ := "Env"
instance : Repr ExternSpine where reprPrec _ _ := "ExternSpine"
instance : Repr SemBranchContext where reprPrec _ _ := "SemBranchContext"
instance : Repr (LocalBinding BackendSemantics) where reprPrec _ _ := "LocalBinding"

instance : BEq ExternImpl where
  beq a b :=
    let beq_expr := beq_BackendExpr
    let beq_pair (p1 p2 : BackendAnalysis × BackendExpr) : Bool :=
      beq_BackendAnalysis p1.1 p2.1 && beq_expr p1.2 p2.2
    let beq_coreprop_pair (cp1 cp2 : CoreProp (BackendAnalysis × BackendExpr)) : Bool :=
      cp1.key == cp2.key && beq_pair cp1.value cp2.value
    match a, b with
    | .ExternExpr d1 e1, .ExternExpr d2 e2 => d1 == d2 && beq_expr e1 e2
    | .ExternDict d1 p1, .ExternDict d2 p2 => d1 == d2 && beq_array beq_coreprop_pair p1 p2
    | .ExternCtor m1 t1 p1 id1 f1, .ExternCtor m2 t2 p2 id2 f2 => m1 == m2 && t1 == t2 && p1 == p2 && id1 == id2 && f1 == f2
    | _, _ => false

deriving instance Repr for BackendExpr, BackendRewrite, UnpackOp, DistOp, ExternImpl

instance : Inhabited BackendExpr where
  default := BackendExpr.ExprSyntax default .PrimUndefined

instance : Inhabited Env where
  default := { currentModule := default, locals := #[], directives := #[], implementations := #[] }

instance : Inhabited (Ident × BackendExpr) where
  default := (default, default)

structure Ctx where
  currentLevel : Nat
  lookupExtern : Qualified Ident → Option String → Option BackendAnalysis
  effect : Bool

instance : HasAnalysis BackendExpr where
  analysisOf
    | .ExprSyntax ann _ => ann
    | .ExprRewrite ann _ => ann

instance : HasSyntax BackendExpr where
  syntaxOf
    | .ExprSyntax _ syn => some syn
    | _ => none

instance : Inhabited BackendSemantics := ⟨.NeutPrimUndefined⟩
instance : Inhabited MkFnSem := ⟨.MkFnApplied .NeutPrimUndefined⟩
instance : Inhabited SemBranchContext := ⟨.DistAccessor (.GetProp "<DEFAULT GetProp NAME>")⟩

instance : Inhabited Ctx where
  default := { currentLevel := 0, lookupExtern := fun _ _ => none, effect := false }

partial def deref : BackendSemantics → BackendSemantics
  | .SemRef _ _ next => deref (next ())
  | sem => sem

def nextLevel (ctx : Ctx) : Level × Ctx :=
  (Int.ofNat ctx.currentLevel, { ctx with currentLevel := ctx.currentLevel + 1 })

def effectfully (ctx : Ctx) : Ctx :=
  if ctx.effect then ctx else { ctx with effect := true }

def purely (ctx : Ctx) : Ctx :=
  if ctx.effect then { ctx with effect := false } else ctx

def lookupLocal (env : Env) (level : Level) : Option (LocalBinding BackendSemantics) :=
  env.locals[level.toNat]?

def bindLocal (env : Env) (binding : LocalBinding BackendSemantics) : Env :=
  { env with locals := env.locals.push binding }

def envForGroup (capturedEnv : Env) (lvl : Level) (bindings : Array (Ident × BackendExpr)) : Env :=
  bindLocal capturedEnv (.Group (bindings.map fun (ident, _) => (ident, BackendSemantics.NeutLocal (some ident) lvl)))

def liftBoolean (b : Bool) : BackendSemantics := BackendSemantics.NeutLit (Literal.LitBoolean b)
def liftInt (n : Int) : BackendSemantics := BackendSemantics.NeutLit (Literal.LitInt n)
def liftNumber (n : Float) : BackendSemantics := BackendSemantics.NeutLit (Literal.LitNumber n)
def liftString (s : String) : BackendSemantics := BackendSemantics.NeutLit (Literal.LitString s)

def lookupDirective (env : Env) (ref : EvalRef) (acc : InlineAccessor) : InlineDirective :=
  match env.directives.find? (fun (r, _) => r == ref) with
  | some (_, accs) =>
      match accs.find? (fun (a, _) => a == acc) with
      | some (_, dir) => dir
      | none => .InlineDefault
  | none => .InlineDefault

def addStop (env : Env) (ref : EvalRef) (acc : InlineAccessor) : Env :=
  let directives :=
    match env.directives.findIdx? (fun (r, _) => r == ref) with
    | some i =>
        let (r, accs) := env.directives[i]!
        match accs.findIdx? (fun (a, _) => a == acc) with
        | some j =>
            let accs' := accs.set! j (acc, .InlineNever)
            env.directives.set! i (r, accs')
        | none =>
            let accs' := accs.push (acc, .InlineNever)
            env.directives.set! i (r, accs')
    | none =>
        env.directives.push (ref, #[(acc, .InlineNever)])
  { env with directives := directives }

def envForExternGroup (env : Env) (ref : EvalRef) (acc : InlineAccessor) (deps : Array (Qualified Ident)) : Env :=
  if deps.isEmpty then env else addStop env ref acc

def isRefExpr : BackendSyntax BackendExpr → Bool
  | .Var _ => true
  | .Lit _ => true
  | .CtorSaturated _ _ _ _ _ => true
  | .Accessor _ _ => true
  | .Update _ _ => true
  | .PrimOp _ => true
  | _ => false

def shouldInlineExternLiteral : Literal BackendSemantics → Bool
  | .LitBoolean _ => true
  | .LitInt _ => true
  | .LitNumber _ => true
  | .LitString _ => true
  | .LitChar _ => true
  | _ => false

def shouldInlineExternReference (ann : BackendAnalysis) : Bool :=
  ann.complexity <= .Deref && ann.size < 16

def shouldInlineExternAccessor (ann : BackendAnalysis) : Bool :=
  ann.complexity <= .Deref && ann.size < 16

def shouldInlineExternApp (ann : BackendAnalysis) : Bool :=
  ann.complexity <= .Deref && ann.size < 16

def liftOp1 (op : BackendOperator1) (x : BackendSemantics) : BackendSemantics :=
  BackendSemantics.NeutPrimOp (BackendOperator.Op1 op x)

def liftOp2 (op : BackendOperator2) (x y : BackendSemantics) : BackendSemantics :=
  BackendSemantics.NeutPrimOp (BackendOperator.Op2 op x y)

def evalPrimOpOrd (op : BackendOperatorOrd) (ord : Ordering) : Bool :=
  match op with
  | .OpEq => ord == .eq
  | .OpNotEq => ord != .eq
  | .OpGt => ord == .gt
  | .OpGte => ord != .lt
  | .OpLt => ord == .lt
  | .OpLte => ord != .gt

def compareBool (a b : Bool) : Ordering :=
  if a == b then .eq else if a then .gt else .lt

def evalNumberOrd (op : BackendOperatorOrd) (a b : Float) : Bool :=
  match op with
  | .OpEq => a == b
  | .OpNotEq => a != b
  | .OpGt => a > b
  | .OpGte => a >= b
  | .OpLt => a < b
  | .OpLte => a <= b

def evalPrimOpNumNumber (op : BackendOperatorNum) (a b : BackendSemantics) : Option BackendSemantics :=
  match deref a, deref b with
  | .NeutLit (.LitNumber a'), .NeutLit (.LitNumber b') =>
      some <| liftNumber <| match op with
        | .OpAdd => a' + b'
        | .OpMultiply => a' * b'
        | .OpSubtract => a' - b'
        | .OpDivide => a' / b'
  | _, _ => none

def evalPrimOpNumInt (op : BackendOperatorNum) (a b : BackendSemantics) : Option BackendSemantics :=
  match deref a, deref b with
  | .NeutLit (.LitInt a'), .NeutLit (.LitInt b') =>
      match op with
      | .OpAdd =>
          let res := a' + b'
          if b' > 0 && res < a' || b' < 0 && res > a' then none
          else some (liftInt res)
      | .OpMultiply =>
          let res := a' * b'
          if a' != 0 && res / a' != b' then none
          else some (liftInt res)
      | .OpSubtract =>
          let res := a' - b'
          if b' > 0 && res > a' || b' < 0 && res < a' then none
          else some (liftInt res)
      | .OpDivide => if b' == 0 then none else some (liftInt (a' / b'))
  | _, _ => none

def primOpOrdNot : BackendOperatorOrd → BackendOperatorOrd
  | .OpEq => .OpNotEq
  | .OpNotEq => .OpEq
  | .OpLt => .OpGte
  | .OpLte => .OpGt
  | .OpGt => .OpLte
  | .OpGte => .OpLt

def isAssocPrimOp : BackendOperator2 → Bool
  | .OpIntNum .OpAdd => true
  | .OpIntNum .OpMultiply => true
  | .OpNumberNum .OpAdd => true
  | .OpNumberNum .OpMultiply => true
  | .OpStringAppend => true
  | .OpIntBitAnd => true
  | .OpIntBitOr => true
  | .OpIntBitXor => true
  | _ => false

def isAbs : BackendExpr → Bool
  | .ExprSyntax _ (.Abs _ _) => true
  | .ExprSyntax _ (.UncurriedAbs _ _) => true
  | .ExprSyntax _ (.UncurriedEffectAbs _ _) => true
  | .ExprSyntax _ (.EffectDefer _) => true
  | _ => false

def isKnownEffect : BackendExpr → Bool
  | .ExprSyntax _ (.PrimEffect _) => true
  | .ExprSyntax _ (.UncurriedEffectApp _ _) => true
  | .ExprSyntax _ (.EffectBind _ _ _ _) => true
  | .ExprSyntax _ (.EffectDefer _) => true
  | .ExprSyntax _ (.EffectPure _) => true
  | _ => false

def isReference : BackendSyntax BackendExpr → Bool
  | .Var _ => true
  | .Local _ _ => true
  | _ => false

def floatCtx (sem : BackendSemantics) (ctx : SemBranchContext) : Option BackendSemantics :=
  match sem with
  | .SemLet i v c b ctxs        => some <| .SemLet i v c b (ctxs.push ctx)
  | .SemLetRec c bs b ctxs      => some <| .SemLetRec c bs b (ctxs.push ctx)
  | .SemEffectBind i v c b ctxs => some <| .SemEffectBind i v c b (ctxs.push ctx)
  | .SemBranch bs d ctxs        => some <| .SemBranch bs d (ctxs.push ctx)
  | _                           => none



mutual
  partial def buildMkFnChain (env0 : Env) (argList : List (Option Ident × Level)) (fnBody : BackendExpr) : MkFnSem :=
    match argList with
    | []             => MkFnSem.MkFnApplied (eval env0 fnBody)
    | [(i, _)]       => MkFnSem.MkFnNext i env0 fnBody
    | (i, _) :: rest =>
        MkFnSem.MkFnNext i env0 (BackendExpr.ExprSyntax default
          (BackendSyntax.UncurriedAbs (rest.toArray.map fun (i2, l) => { ident := i2, level := l }) fnBody))

  partial def mkFnFromArgs (env0 : Env) (argList : Array (Option Ident × Level)) (fnBody : BackendExpr) : BackendSemantics :=
    .SemMkFn (buildMkFnChain env0 argList.toList fnBody)

  partial def mkUncurriedAppRewrite (hd : BackendSemantics) (n : Nat) : BackendSemantics :=
    .SemMkFn (MkFnSem.MkFnUncurriedAppRewrite n hd #[])

  -- ---------------------------------------------------------------------------
  -- Helper: quote a MkFnSem / SemMkEffectFn chain into UncurriedAbs/EffectAbs.
  -- Shared by the SemMkFn and SemMkEffectFn cases in `quote`.
  -- ---------------------------------------------------------------------------
  partial def quoteMkFnChain
      (wrapSem  : MkFnSem → BackendSemantics)
      (wrapSyn  : Array LocalRef → BackendExpr → BackendSyntax BackendExpr)
      (ctx0     : Ctx)
      (mk       : MkFnSem)
      (analyze  : Ctx → BackendSyntax BackendExpr → BackendAnalysis) : BackendExpr :=
    let rec loop ctx' idents sem :=
      match sem with
      | .SemMkFn (.MkFnNext ident captured body)
      | .SemMkEffectFn (.MkFnNext ident captured body) =>
          let (lvl, ctx'') := nextLevel ctx'
          loop ctx'' (idents.push ({ ident := ident, level := lvl } : LocalRef))
            (eval (bindLocal captured (.One (BackendSemantics.NeutLocal ident lvl))) body)
      | .SemMkFn (.MkFnApplied val)
      | .SemMkEffectFn (.MkFnApplied val)            => (idents, val)
      | .SemMkFn (.MkFnNextApply _ sem' _)
      | .SemMkEffectFn (.MkFnNextApply _ sem' _)     => (idents, sem')
      | .SemMkFn (.MkFnUncurriedAppRewrite _ hd _ )
      | .SemMkEffectFn (.MkFnUncurriedAppRewrite _ hd _) => (idents, hd)
      | val                                          => (idents, val)
    let (idents, bodySem) := loop ctx0 #[] (wrapSem mk)
    build ctx0 analyze (wrapSyn idents (quote (purely ctx0) analyze bodySem))

  -- ---------------------------------------------------------------------------
  -- eval
  -- ---------------------------------------------------------------------------
  partial def eval (env : Env) (expr : BackendExpr) : BackendSemantics :=
    match expr with
    | .ExprSyntax _ syn => evalSyntax env syn
    | .ExprRewrite _ rw => evalRewrite env rw

  partial def evalSyntax (env : Env) (syn : BackendSyntax BackendExpr) : BackendSemantics :=
    match syn with
    | .Var qual =>
        match evalExternSpine env qual #[] with
        | some sem => sem
        | none     => .SemRef qual #[] (fun _ => deref (evalEvalRef env (.EvalExtern qual)))
    | .Local ident level =>
        match lookupLocal env level with
        | some (.One val) => val
        | some (.Group bindings) =>
            match ident with
            | some id =>
                match bindings.find? (fun (n, _) => n == id) with
                | some (_, val) => val
                | none => BackendSemantics.NeutLocal ident level
            | none => BackendSemantics.NeutLocal ident level
        | none => BackendSemantics.NeutLocal ident level
    | .Lit lit => BackendSemantics.NeutLit (lit.map (eval env))
    | .App hd args => evalApp env (eval env hd) (args.toArr.map (eval env))
    | .Abs args body => BackendSemantics.SemLam args.head.ident env body
    | .UncurriedAbs args body =>
        BackendSemantics.SemMkFn (buildMkFnChain env (args.toList.map (fun r => (r.ident, r.level))) body)
    | .UncurriedEffectAbs args body =>
        BackendSemantics.SemMkEffectFn (buildMkFnChain env (args.toList.map (fun r => (r.ident, r.level))) body)
    | .UncurriedApp hd args => evalUncurriedApp env (eval env hd) (args.map (eval env))
    | .UncurriedEffectApp hd args => evalUncurriedEffectApp env (eval env hd) (args.map (eval env))
    | .Accessor hd acc => evalAccessor env (eval env hd) acc
    | .Update hd updates => evalUpdate (eval env hd) (updates.map (fun p => { key := p.key, value := eval env p.value }))
    | .Let ident level val body =>
        let valSem := eval env val
        (floatCtx valSem (.DistLet env ident level body)).getD
          (.SemLet ident valSem env body #[])
    | .LetRec _ bindings body =>
        .SemLetRec env bindings.toArr body #[]
    | .Branch branches deflt =>
        evalBranches (branches.toArr.map fun p => (eval env p.fst, eval env p.snd)) (fun _ => eval env deflt)
    | .EffectBind ident level val body =>
        let valSem := eval env val
        (floatCtx valSem (.DistEffectBind env ident level body)).getD
          (.SemEffectBind ident valSem env body #[])
    | .EffectPure val   => .SemEffectPure (eval env val)
    | .EffectDefer body => .SemEffectDefer env body
    | .PrimOp op        => evalPrimOp env (op.map (eval env))
    | .PrimEffect eff   => BackendSemantics.NeutPrimEffect (eff.map (eval env))
    | .PrimUndefined    => BackendSemantics.NeutPrimUndefined
    | .Fail msg         => BackendSemantics.NeutFail msg
    | .CtorSaturated qual ct proper tag fields =>
        BackendSemantics.NeutData qual ct proper tag (fields.map (fun (n, v) => (n, eval env v)))
    | .CtorDef ct proper tag fields =>
        BackendSemantics.NeutCtorDef default ct proper tag fields

  partial def evalRewrite (env : Env) : BackendRewrite → BackendSemantics
    | .RewriteInline _ _ val body =>
        eval (bindLocal env (.One (eval env val))) body
    | .RewriteUncurry _ident _ args val body =>
        -- _ident is a debug label only; the wrapper is bound as an anonymous One
        let fn      := mkFnFromArgs env args val
        let wrapper := mkUncurriedAppRewrite fn args.size
        eval (bindLocal env (.One wrapper)) body
    | .RewriteStop qual => BackendSemantics.NeutStop qual
    | .RewriteUnpackOp _ _ op body =>
        match op with
        | .UnpackRecord props =>
            eval (bindLocal env (.One (BackendSemantics.NeutLit
              (Literal.LitRecord (props.map (fun p => { key := p.key, value := eval env p.value })))))) body
        | .UnpackUpdate hd props =>
            eval (bindLocal env (.One (BackendSemantics.NeutUpdate
              (eval env hd) (props.map (fun p => { key := p.key, value := eval env p.value }))))) body
        | .UnpackArray elements =>
            eval (bindLocal env (.One (BackendSemantics.NeutLit
              (Literal.LitArray (elements.map (eval env)))))) body
        | .UnpackData qual ct proper tag fields =>
            eval (bindLocal env (.One (BackendSemantics.NeutData
              qual ct proper tag (fields.map (fun (n, v) => (n, eval env v)))))) body
    | .RewriteDistBranchesLet _ _ branches val body =>
        let evalArm sem := eval (bindLocal env (.One sem)) body
        let branchSem := evalBranches
          (branches.map fun p => (eval env p.fst, eval env p.snd))
          (fun _ => eval env val)
        match branchSem with
        | .SemBranch bs d ctxs =>
            .SemBranch (bs.map fun (cond, arm) => (cond, evalArm arm))
                       (fun () => evalArm (d ())) ctxs
        | _ => evalArm branchSem
    | .RewriteDistBranchesOp branches deflt op =>
        let branchSem := BackendSemantics.SemBranch
          (branches.map fun p => (eval env p.fst, eval env p.snd))
          (fun _ => eval env deflt) #[]
        match op with
        | .DistApp args         => evalApp env branchSem (args.map (eval env))
        | .DistUncurriedApp args => evalUncurriedApp env branchSem (args.map (eval env))
        | .DistAccessor acc     => evalAccessor env branchSem acc
        | .DistPrimOp1 op1      => evalPrimOp env (BackendOperator.Op1 op1 branchSem)
        | .DistPrimOp2L op2 rhs => evalPrimOp env (BackendOperator.Op2 op2 branchSem (eval env rhs))
        | .DistPrimOp2R lhs op2 => evalPrimOp env (BackendOperator.Op2 op2 (eval env lhs) branchSem)

  partial def evalUpdate (lhs : BackendSemantics) (props : Array (CoreProp BackendSemantics)) : BackendSemantics :=
    (floatCtx lhs (.DistUpdate props)).getD <|
      match lhs with
      | .NeutLit (.LitRecord props') =>
          let merged := (props' ++ props).foldl
            (init := (Std.TreeMap.empty : Std.TreeMap String (CoreProp BackendSemantics))) (fun m p => m.insert p.key p)
          .NeutLit (.LitRecord (merged.toArray.map (·.2)))
      | .NeutUpdate rec props' =>
          let merged := (props' ++ props).foldl
            (init := (Std.TreeMap.empty : Std.TreeMap String (CoreProp BackendSemantics))) (fun m p => m.insert p.key p)
          .NeutUpdate rec (merged.toArray.map (·.2))
      | _ => .NeutUpdate lhs props

  partial def evalApp (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    match spine.toList with
    | [] => hd
    | arg :: rest =>
        match hd with
        | .SemLam _ captured body =>
            (floatCtx arg (.DistAppL hd rest.toArray)).getD <|
              let env' := bindLocal captured (.One arg)
              evalApp env' (eval env' body) rest.toArray
        | .SemMkFn mk => evalApp env (applyMkFn env mk arg) rest.toArray
        | .SemRef ref sp next =>
            evalRef env ref sp (ExternSpine.ExternApp #[arg]) (next ()) |> (evalApp env · rest.toArray)
        | _ =>
            (floatCtx hd (.DistApp spine)).getD <|
              match hd with
              | .NeutFail err => .NeutFail err
              | _ => .NeutApp hd spine

  partial def applyMkFn (env : Env) (mk : MkFnSem) (arg : BackendSemantics) : BackendSemantics :=
    match mk with
    | .MkFnApplied val =>
        -- env unused here because MkFnApplied carries its own closure
        evalApp env val #[arg]
    | .MkFnNext _ captured body =>
        eval (bindLocal captured (.One arg)) body
    | .MkFnNextApply n sem captured =>
        if n == 1 then sem
        else BackendSemantics.SemMkFn (MkFnSem.MkFnNextApply (n - 1) sem captured)
    | .MkFnUncurriedAppRewrite n hd acc =>
        let acc' := acc.push arg
        if n == 1 then evalUncurriedApp env hd acc'
        else BackendSemantics.SemMkFn (.MkFnUncurriedAppRewrite (n - 1) hd acc')

  partial def evalUncurriedApp (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    match hd with
    | .SemMkFn mk  => evalUncurriedBeta .NeutUncurriedApp .SemMkFn env mk spine
    | .SemRef ref sp next => evalRef env ref sp (ExternSpine.ExternUncurriedApp spine) (next ())
    | _ =>
        (floatCtx hd (.DistUncurriedApp spine)).getD <|
          match hd with
          | .NeutFail err => .NeutFail err
          | _ => .NeutUncurriedApp hd spine

  partial def evalUncurriedEffectApp (env : Env) (hd : BackendSemantics) (spine : Array BackendSemantics) : BackendSemantics :=
    match hd with
    | .SemMkEffectFn mk => evalUncurriedBeta .NeutUncurriedEffectApp .SemMkEffectFn env mk spine
    | _ =>
        (floatCtx hd (.DistUncurriedApp spine)).getD <|
          match hd with
          | .NeutFail err => .NeutFail err
          | _ => .NeutUncurriedEffectApp hd spine

  -- Shared beta-reduction for both uncurried and uncurried-effect apps.
  partial def evalUncurriedBeta
      (neutral : BackendSemantics → Array BackendSemantics → BackendSemantics)
      (mkSem   : MkFnSem → BackendSemantics)
      (env     : Env)
      (mk      : MkFnSem)
      (spine   : Array BackendSemantics) : BackendSemantics :=
    match spine.toList with
    | [] =>
        match mk with
        | .MkFnApplied val => val
        | _ => mkSem mk
    | arg :: rest =>
        match mk with
        | .MkFnApplied val => neutral val spine
        | .MkFnNext _ captured body =>
            (floatCtx arg (.DistUncurriedAppL (mkSem mk) rest.toArray)).getD <|
              let env' := bindLocal captured (.One arg)
              evalUncurriedBeta neutral mkSem env' (.MkFnApplied (eval env' body)) rest.toArray
        | .MkFnNextApply n sem captured =>
            if spine.size >= n then
              evalUncurriedApp env sem (spine.extract n spine.size)
            else
              mkSem (.MkFnNextApply (n - spine.size) sem captured)
        | .MkFnUncurriedAppRewrite n hd acc =>
            if spine.size >= n then
              let applied := evalUncurriedApp env hd (acc.append (spine.extract 0 n))
              evalApp env applied (spine.extract n spine.size)
            else
              mkSem (.MkFnUncurriedAppRewrite (n - spine.size) hd (acc.append spine))

  partial def evalAccessor (env : Env) (lhs : BackendSemantics) (accessor : BackendAccessor) : BackendSemantics :=
    match deref lhs with
    | .SemRef ref spine next => evalRef env ref spine (ExternSpine.ExternAccessor accessor) (next ())
    | .NeutLit (Literal.LitRecord props) =>
        match accessor with
        | .GetProp prop =>
            match props.find? (fun p => p.key == prop) with
            | some p => p.value
            | none   => .NeutAccessor lhs accessor
        | _ => .NeutAccessor lhs accessor
    | .NeutUpdate rec props =>
        match accessor with
        | .GetProp prop =>
            match props.find? (fun p => p.key == prop) with
            | some p => p.value
            | none   => evalAccessor env rec accessor
        | _ => .NeutAccessor lhs accessor
    | .NeutLit (Literal.LitArray values) =>
        match accessor with
        | .GetIndex n =>
            if n < 0 then .NeutAccessor lhs accessor
            else match values[n.toNat]? with
                 | some sem => sem
                 | none     => .NeutAccessor lhs accessor
        | _ => .NeutAccessor lhs accessor
    | .NeutData _ _ _ _ fields =>
        match accessor with
        | .GetCtorField _ _ _ _ _ idx =>
            match fields[idx.toNat]? with
            | some (_, val) => val
            | none          => .NeutAccessor lhs accessor
        | _ => .NeutAccessor lhs accessor
    | _ =>
        (floatCtx lhs (.DistAccessor accessor)).getD <|
          match lhs with
          | .NeutFail err => .NeutFail err
          | _             => .NeutAccessor lhs accessor

  partial def evalBranches (branches : Array (BackendSemantics × BackendSemantics)) (deflt : Unit → BackendSemantics) : BackendSemantics :=
    let rec go acc remaining :=
      match remaining.toList with
      | [] =>
          if acc.isEmpty then deflt ()
          else .SemBranch acc deflt #[]
      | (cond, body) :: rest =>
          match deref cond with
          | .NeutLit (.LitBoolean true)  =>
              if acc.isEmpty then body
              else .SemBranch acc (fun _ => body) #[]
          | .NeutLit (.LitBoolean false) => go acc rest.toArray
          | .NeutFail err                => .NeutFail err
          | _                            => go (acc.push (cond, body)) rest.toArray
    go #[] branches

  partial def evalPrimOpBase (env : Env) (op : BackendOperator BackendSemantics) : BackendSemantics :=
    match op with
    | .Op1 op1 x =>
        match deref x with
        | .NeutLit (.LitBoolean bool) =>
            if op1 == .OpBooleanNot then liftBoolean (!bool) else .NeutPrimOp (.Op1 op1 x)
        | .NeutPrimOp op' =>
            if op1 == .OpBooleanNot then evalPrimOpNot op' else .NeutPrimOp (.Op1 op1 x)
        | .NeutLit (.LitArray arr) =>
            if op1 == .OpArrayLength then liftInt arr.size else .NeutPrimOp (.Op1 op1 x)
        | .NeutLit (.LitInt a) =>
            if op1 == .OpIntNegate then liftInt (-a) else .NeutPrimOp (.Op1 op1 x)
        | .NeutLit (.LitNumber a) =>
            if op1 == .OpNumberNegate then liftNumber (-a) else .NeutPrimOp (.Op1 op1 x)
        | .SemRef ref spine next => evalRef env ref spine (ExternSpine.ExternPrimOp op1) (next ())
        | .NeutFail err => .NeutFail err
        | _ => .NeutPrimOp (.Op1 op1 x)
    | .Op2 op2 x y =>
        match op2 with
        | .OpBooleanAnd =>
            match deref x, deref y with
            | .NeutLit (.LitBoolean false), _ => x
            | _, .NeutLit (.LitBoolean false) => y
            | .NeutLit (.LitBoolean true), _  => y
            | _, .NeutLit (.LitBoolean true)  => x
            | .NeutFail err, _ => .NeutFail err
            | _, .NeutFail err => .NeutFail err
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpBooleanOr =>
            match deref x, deref y with
            | .NeutLit (.LitBoolean false), _ => y
            | _, .NeutLit (.LitBoolean false) => x
            | .NeutLit (.LitBoolean true), _  => x
            | _, .NeutLit (.LitBoolean true)  => y
            | .NeutFail err, _ => .NeutFail err
            | _, .NeutFail err => .NeutFail err
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpBooleanOrd op' =>
            match deref x, deref y with
            | .NeutLit (.LitBoolean a), .NeutLit (.LitBoolean b) =>
                liftBoolean (evalPrimOpOrd op' (compareBool a b))
            | .NeutLit (.LitBoolean true), _ =>
                if op' == .OpEq then y else evalPrimOp env (.Op1 .OpBooleanNot y)
            | .NeutLit (.LitBoolean false), _ =>
                if op' == .OpEq then evalPrimOp env (.Op1 .OpBooleanNot y) else y
            | _, .NeutLit (.LitBoolean true) =>
                if op' == .OpEq then x else evalPrimOp env (.Op1 .OpBooleanNot x)
            | _, .NeutLit (.LitBoolean false) =>
                if op' == .OpEq then evalPrimOp env (.Op1 .OpBooleanNot x) else x
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpIntNum op' =>
            match evalPrimOpNumInt op' x y with
            | some res => res
            | none =>
                match op' with
                | .OpSubtract =>
                    match deref x with
                    | .NeutLit (.LitInt 0) => evalPrimOp env (.Op1 .OpIntNegate y)
                    | _ => .NeutPrimOp (.Op2 op2 x y)
                | _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpNumberNum op' =>
            match evalPrimOpNumNumber op' x y with
            | some res => res
            | none =>
                match op' with
                | .OpSubtract =>
                    match deref x with
                    | .NeutLit (.LitNumber n) =>
                        if n == 0.0 then evalPrimOp env (.Op1 .OpNumberNegate y)
                        else .NeutPrimOp (.Op2 op2 x y)
                    | _ => .NeutPrimOp (.Op2 op2 x y)
                | _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpIntOrd op' =>
            match deref x, deref y with
            | .NeutLit (.LitInt a), .NeutLit (.LitInt b) => liftBoolean (evalPrimOpOrd op' (compare a b))
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpNumberOrd op' =>
            match deref x, deref y with
            | .NeutLit (.LitNumber a), .NeutLit (.LitNumber b) => liftBoolean (evalNumberOrd op' a b)
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpStringOrd op' =>
            match deref x, deref y with
            | .NeutLit (.LitString a), .NeutLit (.LitString b) => liftBoolean (evalPrimOpOrd op' (compare a b))
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpCharOrd op' =>
            match deref x, deref y with
            | .NeutLit (.LitChar a), .NeutLit (.LitChar b) => liftBoolean (evalPrimOpOrd op' (compare a b))
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpStringAppend =>
            match deref x, deref y with
            | .NeutLit (.LitString a), .NeutLit (.LitString b) => liftString (a ++ b)
            | _, _ => .NeutPrimOp (.Op2 op2 x y)
        | .OpIntBitAnd => .NeutPrimOp (.Op2 op2 x y)
        | .OpIntBitOr  => .NeutPrimOp (.Op2 op2 x y)
        | .OpIntBitXor => .NeutPrimOp (.Op2 op2 x y)
        | .OpArrayIndex =>
            match deref y with
            | .NeutLit (.LitInt n) => evalAccessor env x (.GetIndex n)
            | _ => .NeutPrimOp (.Op2 op2 x y)
        | _ => .NeutPrimOp (.Op2 op2 x y)

  partial def evalPrimOp (env : Env) (op : BackendOperator BackendSemantics) : BackendSemantics :=
    match op with
    | .Op1 op1 x =>
        (floatCtx (deref x) (.DistPrimOp1 op1)).getD (evalPrimOpBase env op)
    | .Op2 op2 x y =>
        (floatCtx (deref x) (.DistPrimOp2L op2 y)).getD <|
          (floatCtx (deref y) (.DistPrimOp2R x op2)).getD <|
            if isAssocPrimOp op2 then evalAssocOp env (.inr op2) x y
            else evalPrimOpBase env op

  partial def evalPrimOpNot (op : BackendOperator BackendSemantics) : BackendSemantics :=
    match op with
    | .Op1 .OpBooleanNot x      => x
    | .Op1 op1 x                => liftOp1 .OpBooleanNot (liftOp1 op1 x)
    | .Op2 (.OpIntOrd ord) x y     => liftOp2 (.OpIntOrd (primOpOrdNot ord)) x y
    | .Op2 (.OpNumberOrd ord) x y  => liftOp2 (.OpNumberOrd (primOpOrdNot ord)) x y
    | .Op2 (.OpStringOrd ord) x y  => liftOp2 (.OpStringOrd (primOpOrdNot ord)) x y
    | .Op2 (.OpCharOrd ord) x y    => liftOp2 (.OpCharOrd (primOpOrdNot ord)) x y
    | .Op2 (.OpBooleanOrd ord) x y => liftOp2 (.OpBooleanOrd (primOpOrdNot ord)) x y
    | .Op2 op2 x y              => liftOp1 .OpBooleanNot (liftOp2 op2 x y)

  partial def evalAssocOp (env : Env) (op : Sum (Qualified Ident) BackendOperator2) (a b : BackendSemantics) : BackendSemantics :=
    match a, b with
    | .SemAssocOp op2 as, .SemAssocOp op3 bs =>
        if op == op2 && op2 == op3 then
          if as.size > 0 && bs.size > 0 then
            let cs := evalAssocOp' env op (as[as.size - 1]!) (bs[0]!)
            match cs with
            | BackendSemantics.SemAssocOp op4 ds =>
                if op3 == op4 then BackendSemantics.SemAssocOp op (as.pop ++ ds ++ bs.extract 1 bs.size)
                else BackendSemantics.SemAssocOp op (as.pop.push cs ++ bs.extract 1 bs.size)
            | _ => BackendSemantics.SemAssocOp op (as.pop.push cs ++ bs.extract 1 bs.size)
          else if as.size > 0 then BackendSemantics.SemAssocOp op as
          else BackendSemantics.SemAssocOp op bs
        else BackendSemantics.SemAssocOp op #[a, b]
    | a, .SemAssocOp op2 bs =>
        if op == op2 && bs.size > 0 then
          let a' := evalAssocOp' env op a (bs[0]!)
          match a' with
          | BackendSemantics.SemAssocOp op3 cs =>
              if op2 == op3 then BackendSemantics.SemAssocOp op (cs ++ bs.extract 1 bs.size)
              else BackendSemantics.SemAssocOp op (#[a'] ++ bs.extract 1 bs.size)
          | _ => BackendSemantics.SemAssocOp op (#[a'] ++ bs.extract 1 bs.size)
        else BackendSemantics.SemAssocOp op #[a, b]
    | .SemAssocOp op2 as, b =>
        if op == op2 && as.size > 0 then
          let b' := evalAssocOp' env op (as[as.size - 1]!) b
          match b' with
          | BackendSemantics.SemAssocOp op3 cs =>
              if op2 == op3 then BackendSemantics.SemAssocOp op (as.pop ++ cs)
              else BackendSemantics.SemAssocOp op (as.pop.push b')
          | _ => BackendSemantics.SemAssocOp op (as.pop.push b')
        else BackendSemantics.SemAssocOp op #[a, b]
    | a, b =>
        BackendSemantics.SemAssocOp op #[a, b]

  partial def evalAssocOp' (env : Env) (op : Sum (Qualified Ident) BackendOperator2) (a b : BackendSemantics) : BackendSemantics :=
    match op with
    | .inl qual =>
        match evalExternSpine env qual #[ExternSpine.ExternApp #[a, b]] with
        | some res => res
        | none     => BackendSemantics.SemAssocOp op #[a, b]
    | .inr primOp =>
        evalPrimOp env (BackendOperator.Op2 primOp a b)

  partial def evalEvalRef (env : Env) (ref : EvalRef) : BackendSemantics :=
    match ref with
    | .EvalExtern qual =>
        match env.implementations.find? (fun (n, _) => n == qual) with
        | some (_, (_, impl)) => evalExternFromImpl env qual impl
        | none                => BackendSemantics.NeutVar qual
    | .EvalLocal ident level =>
        match lookupLocal env level with
        | some (.One val) => val
        | some (.Group bindings) =>
            match ident with
            | some id =>
                match bindings.find? (fun (n, _) => n == id) with
                | some (_, val) => val
                | none => BackendSemantics.NeutLocal ident level
            | none => BackendSemantics.NeutLocal ident level
        | none => BackendSemantics.NeutLocal ident level

  partial def evalRef (env : Env) (qual : Qualified Ident) (spine : Array ExternSpine) (nextSpine : ExternSpine) (next : BackendSemantics) : BackendSemantics :=
    let spine' := spine.push nextSpine
    match evalExternSpine env qual spine' with
    | some res => res
    | none     => .SemRef qual spine' (fun _ => next)

  partial def evalExternSpine (env : Env) (qual : Qualified Ident) (spine : Array ExternSpine) : Option BackendSemantics :=
    match env.implementations.find? (fun (n, _) => n == qual) with
    | some (_, (ann, impl)) => evalExternRef env qual ann impl spine
    | none => none

  partial def evalExternRef (env : Env) (qual : Qualified Ident) (ann : BackendAnalysis) (impl : ExternImpl) (spine : Array ExternSpine) : Option BackendSemantics :=
    match spine.toList with
    | [] =>
        match impl with
        | .ExternCtor _ ct proper ident fieldNames =>
            if fieldNames.isEmpty then some (.NeutData qual ct proper ident #[])
            else some (.NeutCtorDef qual ct proper ident fieldNames)
        | .ExternExpr deps expr =>
            let ref := EvalRef.EvalExtern qual
            match lookupDirective env ref .InlineRef with
            | .InlineNever  => some (.NeutStop qual)
            | .InlineAlways => some (eval (envForExternGroup env ref .InlineRef deps) expr)
            | .InlineArity _ => none
            | _ =>
                match expr with
                | .ExprSyntax _ (.Lit lit) =>
                    if shouldInlineExternLiteral (lit.map (eval env)) then
                      some (eval (envForExternGroup env ref .InlineRef deps) expr)
                    else none
                | _ =>
                    if shouldInlineExternReference ann then
                      some (eval (envForExternGroup env ref .InlineRef deps) expr)
                    else none
        | .ExternDict deps props =>
            let ref := EvalRef.EvalExtern qual
            match lookupDirective env ref .InlineRef with
            | .InlineNever  => some (.NeutStop qual)
            | .InlineAlways =>
                some (.NeutLit (.LitRecord (props.map (fun p =>
                  { key := p.key, value := eval (envForExternGroup env ref (.InlineProp p.key) deps) p.value.snd }))))
            | _ => none
    | [ExternSpine.ExternAccessor acc@(.GetProp prop)] =>
        let ref := EvalRef.EvalExtern qual
        match impl with
        | .ExternExpr deps expr =>
            match lookupDirective env ref (.InlineProp prop) with
            | .InlineNever  => some (neutralSpine (.NeutStop qual) spine)
            | .InlineAlways => some (evalAccessor env (eval (envForExternGroup env ref (.InlineProp prop) deps) expr) acc)
            | _ => none
        | .ExternDict deps props =>
            match props.find? (fun p => p.key == prop) with
            | some p =>
                let ann' := p.value.fst
                let expr' := p.value.snd
                match lookupDirective env ref (.InlineProp prop) with
                | .InlineNever   => some (neutralSpine (.NeutStop qual) spine)
                | .InlineAlways  => some (eval (envForExternGroup env ref (.InlineProp prop) deps) expr')
                | .InlineArity _ => none
                | _ =>
                    if shouldInlineExternAccessor ann' then
                      some (eval (envForExternGroup env ref (.InlineProp prop) deps) expr')
                    else none
            | none => none
        | _ => none
    | [ExternSpine.ExternAccessor (.GetProp prop), ExternSpine.ExternApp args] =>
        let ref := EvalRef.EvalExtern qual
        match impl with
        | .ExternExpr deps expr =>
            match lookupDirective env ref (.InlineProp prop) with
            | .InlineNever   => some (neutralSpine (.NeutStop qual) spine)
            | .InlineAlways  => some (evalApp env (evalAccessor env (eval (envForExternGroup env ref (.InlineProp prop) deps) expr) (.GetProp prop)) args)
            | .InlineArity n =>
                if args.size >= n then some (evalApp env (evalAccessor env (eval (envForExternGroup env ref (.InlineProp prop) deps) expr) (.GetProp prop)) args)
                else none
            | _ => none
        | .ExternDict deps props =>
            match props.find? (fun p => p.key == prop) with
            | some p =>
                let ann' := p.value.fst
                let expr' := p.value.snd
                match lookupDirective env ref (.InlineProp prop) with
                | .InlineNever   => some (neutralSpine (.NeutStop qual) spine)
                | .InlineAlways  => some (evalApp env (eval (envForExternGroup env ref (.InlineProp prop) deps) expr') args)
                | .InlineArity n =>
                    if args.size >= n then some (evalApp env (eval (envForExternGroup env ref (.InlineProp prop) deps) expr') args)
                    else none
                | _ =>
                    if shouldInlineExternApp ann' then
                      some (evalApp env (eval (envForExternGroup env ref (.InlineProp prop) deps) expr') args)
                    else none
            | none => none
        | _ => none
    | [ExternSpine.ExternApp args] =>
        let ref := EvalRef.EvalExtern qual
        match impl with
        | .ExternExpr deps expr =>
            match lookupDirective env ref .InlineRef with
            | .InlineNever   => some (neutralSpine (.NeutStop qual) spine)
            | .InlineAlways  => some (evalApp env (eval (envForExternGroup env ref .InlineRef deps) expr) args)
            | .InlineArity n =>
                if args.size >= n then some (evalApp env (eval (envForExternGroup env ref .InlineRef deps) expr) args)
                else none
            | _ =>
                if shouldInlineExternApp ann then
                  some (evalApp env (eval (envForExternGroup env ref .InlineRef deps) expr) args)
                else none
        | .ExternCtor _ ct proper ident fieldNames =>
            if args.size == fieldNames.size then
              some (BackendSemantics.NeutData qual ct proper ident (fieldNames.zip args))
            else none
        | _ => none
    | [ExternSpine.ExternApp args, ExternSpine.ExternAccessor (.GetProp prop)] =>
        let ref := EvalRef.EvalExtern qual
        match impl with
        | .ExternExpr deps expr =>
            match lookupDirective env ref (.InlineSpineProp prop) with
            | .InlineNever  => some (neutralSpine (.NeutStop qual) spine)
            | .InlineAlways => some (evalAccessor env (evalApp env (eval (envForExternGroup env ref (.InlineSpineProp prop) deps) expr) args) (.GetProp prop))
            | _ => none
        | _ => none
    | [ExternSpine.ExternApp args, ExternSpine.ExternAccessor (.GetProp prop), ExternSpine.ExternApp args2] =>
        let ref := EvalRef.EvalExtern qual
        match impl with
        | .ExternExpr deps expr =>
            match lookupDirective env ref (.InlineSpineProp prop) with
            | .InlineNever  => some (neutralSpine (.NeutStop qual) spine)
            | .InlineAlways => some (evalApp env (evalAccessor env (evalApp env (eval (envForExternGroup env ref (.InlineSpineProp prop) deps) expr) args) (.GetProp prop)) args2)
            | .InlineArity n =>
                if args2.size >= n then some (evalApp env (evalAccessor env (evalApp env (eval (envForExternGroup env ref (.InlineSpineProp prop) deps) expr) args) (.GetProp prop)) args2)
                else none
            | _ => none
        | _ => none
    | _ => none

  partial def evalExternFromImpl (env : Env) (qual : Qualified Ident) (impl : ExternImpl) : BackendSemantics :=
    match impl with
    | .ExternExpr deps expr =>
        if isRefExpr (HasSyntax.syntaxOf expr |>.getD .PrimUndefined) then
          eval (envForExternGroup env (EvalRef.EvalExtern qual) .InlineRef deps) expr
        else .NeutVar qual
    | .ExternDict deps props =>
        .NeutLit (.LitRecord (props.map (fun p =>
          { key := p.key, value := eval (envForExternGroup env (EvalRef.EvalExtern qual) (.InlineProp p.key) deps) p.value.snd })))
    | .ExternCtor _ ct proper ident fieldNames =>
        if fieldNames.isEmpty then .NeutData qual ct proper ident #[]
        else .NeutCtorDef qual ct proper ident fieldNames

  -- ---------------------------------------------------------------------------
  -- quote  (back-translate BackendSemantics to BackendExpr)
  -- ---------------------------------------------------------------------------
  partial def quote (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (sem : BackendSemantics) : BackendExpr :=
    match sem with
    | .SemLet ident binding captured body ctxs =>
        let (lvl, ctx') := nextLevel ctx
        let binding' := quote (purely ctx) analyze binding
        let res := quote ctx' analyze (eval (bindLocal captured (.One (BackendSemantics.NeutLocal ident lvl))) body)
        build ctx analyze (BackendSyntax.Let ident lvl binding' (applySemBranchContexts ctx analyze ctxs res))
    | .SemLetRec captured bindings body ctxs =>
        let (lvl, ctx') := nextLevel ctx
        let bindings' := bindings.map fun (ident, expr) =>
          (ident, quote (purely ctx') analyze (eval captured expr))
        if bindings'.size > 0 then
          let res := quote ctx' analyze
            (eval (bindLocal captured (.Group (bindings.map fun (ident, _) =>
              (ident, BackendSemantics.NeutLocal (some ident) lvl)))) body)
          build ctx analyze (BackendSyntax.LetRec lvl
            (NonEmptyArray.mk (bindings'[0]!) (bindings'.extract 1 bindings'.size))
            (applySemBranchContexts ctx analyze ctxs res))
        else quote ctx analyze .NeutPrimUndefined
    | .SemEffectBind ident binding captured body ctxs =>
        let ctx' := effectfully ctx
        let (lvl, ctx'') := nextLevel ctx'
        let binding' := quote ctx' analyze binding
        let res := quote ctx'' analyze (eval (bindLocal captured (.One (BackendSemantics.NeutLocal ident lvl))) body)
        build ctx analyze (BackendSyntax.EffectBind ident lvl binding' (applySemBranchContexts ctx analyze ctxs res))
    | .SemEffectPure val =>
        build ctx analyze (BackendSyntax.EffectPure (quote (purely ctx) analyze val))
    | .SemEffectDefer captured body =>
        build ctx analyze (BackendSyntax.EffectDefer (quote (effectfully ctx) analyze (eval captured body)))
    | .SemBranch branches deflt ctxs =>
        let ctx' := purely ctx
        let branches' := branches.map fun (c, t) =>
          { fst := quote ctx' analyze c, snd := quote ctx analyze t }
        let deflt' := quote ctx analyze (deflt ())
        applySemBranchContexts ctx analyze ctxs
          (branches'.foldr (fun pair acc => buildBranchCond ctx analyze pair acc) deflt')
    | .SemRef name spine _ =>
        quote ctx analyze (neutralSpine (evalEvalRef default (.EvalExtern name)) spine)
    | .SemLam ident captured body =>
        let (lvl, ctx') := nextLevel ctx
        build ctx analyze (BackendSyntax.Abs (NonEmptyArray.singleton { ident := ident, level := lvl })
          (quote (purely ctx') analyze
            (eval (bindLocal captured (.One (BackendSemantics.NeutLocal ident lvl))) body)))
    | .SemMkFn mk =>
        quoteMkFnChain .SemMkFn (fun ids b => .UncurriedAbs ids b) ctx mk analyze
    | .SemMkEffectFn mk =>
        quoteMkFnChain .SemMkEffectFn (fun ids b => .UncurriedEffectAbs ids b) ctx mk analyze
    | .SemAssocOp op spine =>
        if spine.size > 0 then
          let start := quote ctx analyze (spine[0]!)
          (spine.extract 1 spine.size).foldl (fun acc b =>
            match op with
            | .inl qual =>
                build ctx analyze (BackendSyntax.App
                  (build ctx analyze (BackendSyntax.Var qual))
                  (NonEmptyArray.mk acc #[quote ctx analyze b]))
            | .inr primOp =>
                build ctx analyze (BackendSyntax.PrimOp (BackendOperator.Op2 primOp acc (quote ctx analyze b))))
            start
        else quote ctx analyze BackendSemantics.NeutPrimUndefined
    | .NeutLocal ident level  => build ctx analyze (BackendSyntax.Local ident level)
    | .NeutVar qual           => build ctx analyze (BackendSyntax.Var qual)
    | .NeutStop qual          => buildStop ctx analyze qual
    | .NeutData qual ct proper tag fields =>
        build ctx analyze (BackendSyntax.CtorSaturated qual ct proper tag
          (fields.map (fun (n, v) => (n, quote ctx analyze v))))
    | .NeutCtorDef _ ct proper tag fields =>
        build ctx analyze (BackendSyntax.CtorDef ct proper tag fields)
    | .NeutUncurriedApp hd spine =>
        let ctx' := purely ctx
        build ctx analyze (BackendSyntax.UncurriedApp (quote ctx' analyze hd) (spine.map (quote ctx' analyze)))
    | .NeutUncurriedEffectApp hd spine =>
        let ctx' := purely ctx
        build ctx analyze (BackendSyntax.UncurriedEffectApp (quote ctx' analyze hd) (spine.map (quote ctx' analyze)))
    | .NeutApp hd spine =>
        let ctx' := purely ctx
        let hd' := quote ctx' analyze hd
        match NonEmptyArray.fromArray? (spine.map (quote ctx' analyze)) with
        | some args => build ctx analyze (BackendSyntax.App hd' args)
        | none      => hd'
    | .NeutAccessor lhs acc =>
        build ctx analyze (BackendSyntax.Accessor (quote ctx analyze lhs) acc)
    | .NeutUpdate lhs updates =>
        build ctx analyze (BackendSyntax.Update (quote ctx analyze lhs)
          (updates.map (fun p => { key := p.key, value := quote ctx analyze p.value })))
    | .NeutLit lit       => build ctx analyze (BackendSyntax.Lit (lit.map (quote ctx analyze)))
    | .NeutPrimOp op     => build ctx analyze (BackendSyntax.PrimOp (op.map (quote ctx analyze)))
    | .NeutPrimEffect eff =>
        build ctx analyze (BackendSyntax.PrimEffect (eff.map (quote (purely ctx) analyze)))
    | .NeutPrimUndefined => build ctx analyze BackendSyntax.PrimUndefined
    | .NeutFail msg      => build ctx analyze (BackendSyntax.Fail msg)
    | .NeutCurriedAppRewrite _ name acc _ =>
        quote ctx analyze (BackendSemantics.NeutApp (BackendSemantics.NeutVar name) acc)

  -- ---------------------------------------------------------------------------
  -- build  (apply local rewrites and produce BackendExpr)
  -- ---------------------------------------------------------------------------
  partial def build (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (syn : BackendSyntax BackendExpr) : BackendExpr :=
    match syn with
    -- Flatten nested App/Abs
    | .App (.ExprSyntax _ (.App hd tl1)) tl2 =>
        build ctx analyze (BackendSyntax.App hd (NonEmptyArray.mk tl1.head (tl1.tail ++ tl2.toArr)))
    | .Abs ids1 (.ExprSyntax _ (.Abs ids2 body)) =>
        build ctx analyze (BackendSyntax.Abs (NonEmptyArray.mk ids1.head (ids1.tail ++ ids2.toArr)) body)
    -- Let-binding optimisations
    | .Let ident level binding body =>
        if shouldInlineLet level binding body then
          rewriteInline ident level binding body
        else if let some res := shouldUncurryAbs ident level binding body then res
        else if let some res := shouldUnpackRecord ident level binding body then res
        else if let some res := shouldUnpackUpdate ident level binding body then res
        else if let some res := shouldUnpackCtor ident level binding body then res
        else if let some res := shouldUnpackArray ident level binding body then res
        else if let some res := shouldDistributeBranches ident level binding body then res
        else if let some res := shouldEtaReduce level binding body then res
        else buildDefault ctx analyze syn
    -- Branch-distribution into applications / accessors / prim-ops
    | .App (.ExprSyntax ann (.Branch bs deflt)) tl =>
        (shouldDistributeBranchApps ann bs.toArr deflt tl).getD (buildDefault ctx analyze syn)
    | .UncurriedApp (.ExprSyntax ann (.Branch bs deflt)) tl =>
        (shouldDistributeBranchUncurriedApps ann bs.toArr deflt tl).getD (buildDefault ctx analyze syn)
    | .Accessor (.ExprSyntax ann (.Branch bs deflt)) acc =>
        (shouldDistributeBranchAccessor ann bs.toArr deflt acc).getD (buildDefault ctx analyze syn)
    | .PrimOp (.Op1 op1 (.ExprSyntax ann (.Branch bs deflt))) =>
        (shouldDistributeBranchPrimOp1 ann bs.toArr deflt op1).getD (buildDefault ctx analyze syn)
    | .PrimOp (.Op2 op2 (.ExprSyntax ann (.Branch bs deflt)) rhs) =>
        (shouldDistributeBranchPrimOp2L ann bs.toArr deflt op2 rhs).getD (buildDefault ctx analyze syn)
    | .PrimOp (.Op2 op2 lhs (.ExprSyntax ann (.Branch bs deflt))) =>
        (shouldDistributeBranchPrimOp2R ann bs.toArr deflt lhs op2).getD (buildDefault ctx analyze syn)
    -- Effect simplifications
    | .EffectBind ident level (.ExprSyntax _ (.EffectPure binding)) body =>
        build ctx analyze (BackendSyntax.EffectDefer (build ctx analyze (BackendSyntax.Let ident level binding body)))
    | .EffectBind ident level (.ExprSyntax _ (.EffectDefer binding)) body =>
        build ctx analyze (BackendSyntax.EffectBind ident level binding body)
    | .EffectBind ident level binding (.ExprSyntax _ (.EffectDefer body)) =>
        build ctx analyze (BackendSyntax.EffectBind ident level binding body)
    | .EffectBind _ level binding (.ExprSyntax _ (.EffectPure (.ExprSyntax _ (.Local _ level2)))) =>
        if level == level2 then binding else buildDefault ctx analyze syn
    | .EffectDefer (.ExprSyntax _ (.EffectDefer body)) =>
        BackendExpr.ExprSyntax (HasAnalysis.analysisOf body) (BackendSyntax.EffectDefer body)
    -- Double negation
    | .PrimOp (.Op1 .OpBooleanNot (.ExprSyntax _ (.PrimOp (.Op1 .OpBooleanNot expr)))) =>
        expr
    | _ => buildDefault ctx analyze syn

  partial def buildStop (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (stop : Qualified Ident) : BackendExpr :=
    BackendExpr.ExprRewrite (analyze ctx (.Var stop)) (BackendRewrite.RewriteStop stop)

  partial def buildDefault (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (syn : BackendSyntax BackendExpr) : BackendExpr :=
    BackendExpr.ExprSyntax (analyze ctx syn) syn

  partial def buildBranchCond (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (pair : Pair BackendExpr) (deflt : BackendExpr) : BackendExpr :=
    if let some res := simplifyCondIsTag pair deflt then res
    else if let some res := simplifyCondBoolean ctx analyze pair deflt then res
    else if let some res := simplifyCondLiftAnd ctx analyze pair deflt then res
    else if let some res := simplifyCondRedundantElse ctx analyze pair deflt then res
    else
      match deflt with
      | .ExprSyntax _ (.Branch pairs deflt') =>
          build ctx analyze (BackendSyntax.Branch (NonEmptyArray.mk pair (pairs.toArr)) deflt')
      | _ =>
          build ctx analyze (BackendSyntax.Branch (NonEmptyArray.singleton pair) deflt)

  -- No ctx/analyze needed — pure structural check on the expressions.
  partial def simplifyCondIsTag (pair : Pair BackendExpr) (deflt : BackendExpr) : Option BackendExpr :=
    match pair.fst, pair.snd, deflt with
    | .ExprSyntax _ (.PrimOp (.Op1 (.OpIsTag tag1) x1)),
      .ExprSyntax _ (.Lit (.LitBoolean false)),
      .ExprSyntax _ (.PrimOp (.Op1 (.OpIsTag tag2) x2)) =>
        if x1 == x2 && tag1 != tag2 then some deflt else none
    | _, _, _ => none

  partial def simplifyCondBoolean (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (pair : Pair BackendExpr) (deflt : BackendExpr) : Option BackendExpr :=
    match pair.fst, pair.snd, deflt with
    | expr, .ExprSyntax _ (.Lit (.LitBoolean b)), .ExprSyntax _ (.Lit (.LitBoolean d)) =>
        if b == d then some pair.snd
        else if b && !d then some expr
        else if !b && d then some (build ctx analyze (BackendSyntax.PrimOp (BackendOperator.Op1 .OpBooleanNot expr)))
        else none
    | expr, .ExprSyntax _ (.Lit (.LitBoolean true)), other =>
        if isSimplePredicate other then
          some (build ctx analyze (BackendSyntax.PrimOp (BackendOperator.Op2 .OpBooleanOr expr other)))
        else none
    | expr, body, .ExprSyntax _ (.Lit (.LitBoolean false)) =>
        some (build ctx analyze (BackendSyntax.PrimOp (BackendOperator.Op2 .OpBooleanAnd expr body)))
    | _, _, _ => none

  partial def simplifyCondLiftAnd (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (pair : Pair BackendExpr) (deflt : BackendExpr) : Option BackendExpr :=
    match pair.fst, pair.snd, deflt with
    | x, .ExprSyntax _ (.Branch pairs deflt2), deflt1 =>
        if pairs.size == 1 && deflt1 == deflt2 then
          let y := pairs.head.fst
          let z := pairs.head.snd
          some (buildBranchCond ctx analyze
            (Pair.mk (build ctx analyze (BackendSyntax.PrimOp (BackendOperator.Op2 .OpBooleanAnd x y))) z) deflt1)
        else none
    | _, _, _ => none

  partial def simplifyCondRedundantElse (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (pair : Pair BackendExpr) (deflt : BackendExpr) : Option BackendExpr :=
    match pair.fst, deflt with
    | expr1, .ExprSyntax _ (.Branch pairs _) =>
        let pair2 := pairs.head
        match pair2.fst with
        | .ExprSyntax _ (.PrimOp (.Op1 .OpBooleanNot expr2)) =>
            if expr1 == expr2 then some (buildBranchCond ctx analyze pair pair2.snd)
            else none
        | _ => none
    | _, _ => none

  partial def isSimplePredicate : BackendExpr → Bool
    | .ExprSyntax _ syn =>
        match syn with
        | .Lit _ | .Var _ | .Local _ _ | .PrimOp _ => true
        | _ => false
    | _ => false

  partial def rewriteInline (ident : Option Ident) (level : Level) (binding : BackendExpr) (body : BackendExpr) : BackendExpr :=
    BackendExpr.ExprRewrite (HasAnalysis.analysisOf body) (BackendRewrite.RewriteInline ident level binding body)

  partial def applySemBranchContexts (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (ctxs : Array SemBranchContext) (res : BackendExpr) : BackendExpr :=
    ctxs.foldl (init := res) fun acc c =>
      match c with
      | .DistApp args =>
          match NonEmptyArray.fromArray? (args.map (quote ctx analyze)) with
          | some args' => BackendExpr.ExprSyntax default (BackendSyntax.App acc args')
          | none => acc
      | .DistUncurriedApp args =>
          BackendExpr.ExprSyntax default (BackendSyntax.UncurriedApp acc (args.map (quote ctx analyze)))
      | .DistAccessor acc_ =>
          BackendExpr.ExprSyntax default (BackendSyntax.Accessor acc acc_)
      | .DistPrimOp1 op =>
          BackendExpr.ExprSyntax default (BackendSyntax.PrimOp (BackendOperator.Op1 op acc))
      | .DistPrimOp2L op rhs =>
          BackendExpr.ExprSyntax default (BackendSyntax.PrimOp (BackendOperator.Op2 op acc (quote ctx analyze rhs)))
      | .DistPrimOp2R lhs op =>
          BackendExpr.ExprSyntax default (BackendSyntax.PrimOp (BackendOperator.Op2 op (quote ctx analyze lhs) acc))
      | .DistLet _ ident level body =>
          BackendExpr.ExprSyntax default (BackendSyntax.Let ident level acc body)
      | .DistEffectBind _ ident level body =>
          BackendExpr.ExprSyntax default (BackendSyntax.EffectBind ident level acc body)
      | .DistUpdate props =>
          BackendExpr.ExprSyntax default
            (BackendSyntax.Update acc (props.map (fun p => { key := p.key, value := quote ctx analyze p.value })))
      | .DistAppL hd rest =>
          let hd'   := quote ctx analyze hd
          let rest' := rest.map (quote ctx analyze)
          BackendExpr.ExprSyntax default
            (BackendSyntax.App hd' ((NonEmptyArray.fromArray? (#[acc] ++ rest')).getD (NonEmptyArray.singleton acc)))
      | .DistUncurriedAppL hd rest =>
          let hd'   := quote ctx analyze hd
          let rest' := rest.map (quote ctx analyze)
          BackendExpr.ExprSyntax default (BackendSyntax.UncurriedApp hd' (#[acc] ++ rest'))
      | .MkFnNext _ ident level body =>
          BackendExpr.ExprSyntax default
            (BackendSyntax.App
              (BackendExpr.ExprSyntax default (BackendSyntax.Abs (NonEmptyArray.singleton { ident := ident, level := level }) body))
              (NonEmptyArray.singleton acc))
      | .MkUncurriedAppRewrite _ spine =>
          BackendExpr.ExprSyntax default (BackendSyntax.UncurriedApp acc (spine.map (quote ctx analyze)))

  -- ---------------------------------------------------------------------------
  -- Inlining decisions
  -- ---------------------------------------------------------------------------
  partial def shouldInlineLet (level : Level) (a : BackendExpr) (b : BackendExpr) : Bool :=
    let ann1 := HasAnalysis.analysisOf a
    let ann2 := HasAnalysis.analysisOf b
    match ann2.usages.get? level with
    | none => true
    | some usage =>
        let captured := usage.captured
        let total    := usage.total
        let call     := usage.call
        (ann1.complexity == .Trivial)
          || (captured == .CaptureNone && total == 1)
          || (captured <= .CaptureBranch && ann1.complexity <= .Deref && ann1.size < 5)
          || (ann1.complexity == .Deref && call == total)
          || (ann1.complexity == .KnownSize && total == 1)
          || (isAbs a && (total == 1 || ann1.usages.isEmpty || ann1.size < 16))
          || (isKnownEffect a && total == 1)

  partial def shouldUncurryAbs (ident : Option Ident) (level : Level) (a : BackendExpr) (b : BackendExpr) : Option BackendExpr := do
    let ann2 := HasAnalysis.analysisOf b
    let usage <- ann2.usages.get? level
    if usage.arities.size == 1 then
      let n := usage.arities.toList.head!
      match a with
      | .ExprSyntax _ (.Abs args body) =>
          if n == args.size then
            let ann1 := HasAnalysis.analysisOf a
            let analysis := BackendAnalysis.withResult (resultOf b)
              (BackendAnalysis.bump (BackendAnalysis.complex .NonTrivial
                (ann1.merge (BackendAnalysis.bound level ann2))))
            some (BackendExpr.ExprRewrite (BackendAnalysis.withRewrite analysis)
              (BackendRewrite.RewriteUncurry ident level (args.toArr.map (fun r => (r.ident, r.level))) body b))
          else none
      | _ => none
    else none

  -- ---------------------------------------------------------------------------
  -- Unpack helpers — all share the same shape:
  --   check usage condition → build rewrite analysis → return RewriteUnpackOp
  -- ---------------------------------------------------------------------------
  partial def mkUnpackRewrite (ident : Option Ident) (level : Level) (body : BackendExpr)
      (op : UnpackOp) (fieldAnalyses : Array BackendAnalysis) : BackendExpr :=
    let bodyBound := BackendAnalysis.complex .NonTrivial (BackendAnalysis.bound level (HasAnalysis.analysisOf body))
    let analysis  := fieldAnalyses.foldr (fun fa acc => acc.merge fa) bodyBound
    BackendExpr.ExprRewrite (BackendAnalysis.withRewrite analysis)
      (BackendRewrite.RewriteUnpackOp ident level op body)

  partial def shouldUnpackCtor (ident : Option Ident) (level : Level) (a : BackendExpr) (body : BackendExpr) : Option BackendExpr := do
    let ann2 := HasAnalysis.analysisOf body
    match a with
    | .ExprSyntax _ (.CtorSaturated qual ct ty tag fields) =>
        let usage <- ann2.usages.get? level
        if usage.total == usage.access + usage.«case» then
          some (mkUnpackRewrite ident level body (UnpackOp.UnpackData qual ct ty tag fields)
            (fields.map (fun (_, v) => HasAnalysis.analysisOf v)))
        else none
    | _ => none

  partial def shouldUnpackRecord (ident : Option Ident) (level : Level) (binding : BackendExpr) (body : BackendExpr) : Option BackendExpr := do
    let ann2 := HasAnalysis.analysisOf body
    match binding with
    | .ExprSyntax _ (.Lit (.LitRecord props)) =>
        let usage <- ann2.usages.get? level
        if usage.total == usage.access + usage.update then
          some (mkUnpackRewrite ident level body (UnpackOp.UnpackRecord props)
            (props.map (fun p => HasAnalysis.analysisOf p.value)))
        else none
    | _ => none

  partial def shouldUnpackUpdate (ident : Option Ident) (level : Level) (binding : BackendExpr) (body : BackendExpr) : Option BackendExpr := do
    let ann2 := HasAnalysis.analysisOf body
    match binding with
    | .ExprSyntax _ (.Update hd props) =>
        let usage <- ann2.usages.get? level
        if usage.total == usage.access + usage.update then
          -- Update also records the hd-variable as accessed
          let analysis := BackendAnalysis.updated level
            ((HasAnalysis.analysisOf hd).merge
              ((props.map (fun p => HasAnalysis.analysisOf p.value)).foldr
                (fun fa acc => acc.merge fa)
                (BackendAnalysis.complex .NonTrivial (BackendAnalysis.bound level ann2))))
          some (BackendExpr.ExprRewrite (BackendAnalysis.withRewrite analysis)
            (BackendRewrite.RewriteUnpackOp ident level
              (UnpackOp.UnpackUpdate hd (props.map (fun p => { key := p.key, value := p.value }))) body))
        else none
    | _ => none

  partial def shouldUnpackArray (ident : Option Ident) (level : Level) (binding : BackendExpr) (body : BackendExpr) : Option BackendExpr := do
    let ann2 := HasAnalysis.analysisOf body
    match binding with
    | .ExprSyntax _ (.Lit (.LitArray elements)) =>
        let usage <- ann2.usages.get? level
        if usage.total == usage.access then
          some (mkUnpackRewrite ident level body (UnpackOp.UnpackArray elements)
            (elements.map HasAnalysis.analysisOf))
        else none
    | _ => none

  partial def shouldDistributeBranches (ident : Option Ident) (level : Level) (a : BackendExpr) (body : BackendExpr) : Option BackendExpr := do
    let ann2 := HasAnalysis.analysisOf body
    match a with
    | .ExprSyntax ann1 (.Branch branches deflt) =>
        if ann2.size <= 128 && ann1.result == .KnownNeutral then
          let usage <- ann2.usages.get? level
          if usage.total == usage.access + usage.«case» then
            let analysis := (HasAnalysis.analysisOf a).merge (BackendAnalysis.bound level ann2)
            some (BackendExpr.ExprRewrite (BackendAnalysis.withRewrite analysis)
              (BackendRewrite.RewriteDistBranchesLet ident level branches.toArr deflt body))
          else none
        else none
    | _ => none

  partial def shouldEtaReduce (level1 : Level) (binding : BackendExpr) (body : BackendExpr) : Option BackendExpr :=
    match body with
    | .ExprSyntax _ (.Abs args1 (.ExprSyntax _ (.App (.ExprSyntax _ (.Local _ level2)) args2))) =>
        if level1 == level2 && args1.size == args2.size &&
           (args1.toArr.zip args2.toArr |>.all fun (r, a) =>
             match a with | .ExprSyntax _ (.Local _ l) => r.level == l | _ => false)
        then some binding
        else none
    | _ => none

  -- ---------------------------------------------------------------------------
  -- Branch-distribution helpers
  -- All share: build a RewriteDistBranchesOp with the appropriate DistOp.
  -- ---------------------------------------------------------------------------
  partial def mkDistBranchesOp (baseAnn : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (op : DistOp) (extraAnn : BackendAnalysis) : BackendExpr :=
    let analysis := BackendAnalysis.withRewrite (BackendAnalysis.bump (baseAnn.merge extraAnn))
    BackendExpr.ExprRewrite analysis (BackendRewrite.RewriteDistBranchesOp bs deflt op)

  partial def shouldDistributeBranchApps (ann : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (tl : NonEmptyArray BackendExpr) : Option BackendExpr :=
    if tl.toArr.all (fun e => (HasAnalysis.analysisOf e).complexity <= .Deref) then
      let extra := tl.foldMap BackendAnalysis.merge HasAnalysis.analysisOf
      some (mkDistBranchesOp ann bs deflt (DistOp.DistApp tl.toArr) extra)
    else none

  partial def shouldDistributeBranchUncurriedApps (ann : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (tl : Array BackendExpr) : Option BackendExpr :=
    if tl.all (fun e => (HasAnalysis.analysisOf e).complexity <= .Deref) then
      let extra := NonEmpty.ArrayUtil.foldMap BackendAnalysis.merge HasAnalysis.analysisOf (default : BackendAnalysis) tl
      some (mkDistBranchesOp ann bs deflt (DistOp.DistUncurriedApp tl) extra)
    else none

  -- Accessor and PrimOp1 always succeed (no guard needed)
  partial def shouldDistributeBranchAccessor (ann : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (acc : BackendAccessor) : Option BackendExpr :=
    some (mkDistBranchesOp ann bs deflt (DistOp.DistAccessor acc) default)

  partial def shouldDistributeBranchPrimOp1 (ann : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (op : BackendOperator1) : Option BackendExpr :=
    some (mkDistBranchesOp ann bs deflt (DistOp.DistPrimOp1 op) default)

  partial def shouldDistributeBranchPrimOp2L (ann : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (op : BackendOperator2) (rhs : BackendExpr) : Option BackendExpr :=
    if (HasAnalysis.analysisOf rhs).complexity <= .Deref then
      some (mkDistBranchesOp ann bs deflt (DistOp.DistPrimOp2L op rhs) (HasAnalysis.analysisOf rhs))
    else none

  partial def shouldDistributeBranchPrimOp2R (ann : BackendAnalysis) (bs : Array (Pair BackendExpr))
      (deflt : BackendExpr) (lhs : BackendExpr) (op : BackendOperator2) : Option BackendExpr :=
    if (HasAnalysis.analysisOf lhs).complexity <= .Deref then
      some (mkDistBranchesOp ann bs deflt (DistOp.DistPrimOp2R lhs op) (HasAnalysis.analysisOf lhs))
    else none

  partial def neutralSpine (hd : BackendSemantics) (spine : Array ExternSpine) : BackendSemantics :=
    spine.foldl (fun acc s =>
      match s with
      | .ExternApp args           => BackendSemantics.NeutApp acc args
      | .ExternUncurriedApp args  => BackendSemantics.NeutUncurriedApp acc args
      | .ExternAccessor acc_      => BackendSemantics.NeutAccessor acc acc_
      | .ExternPrimOp op          => BackendSemantics.NeutPrimOp (BackendOperator.Op1 op acc))
      hd

  partial def optimize (traceSteps : Bool) (ctx : Ctx) (analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis) (env : Env) (initN : Nat) (originalExpr : BackendExpr) : Array BackendExpr × BackendExpr :=
    let rec go steps n expr1 :=
      if n == 0 then
        (steps.reverse, expr1)
      else
        let expr2   := quote ctx analyze (eval env expr1)
        let ann     := HasAnalysis.analysisOf expr2
        let rewrite := ann.rewrite
        let nextSteps := if traceSteps then steps.push expr2 else steps
        if rewrite then go nextSteps (n - 1) expr2
        else (nextSteps.reverse, expr2)
    go (if traceSteps then #[originalExpr] else #[]) initN originalExpr
end

def analysisFromDirective (ann : BackendAnalysis) : InlineDirective → BackendAnalysis
  | .InlineAlways    => { ann with rewrite := true }
  | .InlineNever     => { ann with complexity := .NonTrivial, size := 1000000 }
  | .InlineArity n   => { ann with args := ann.args.extract 0 n }
  | .InlineDefault   => ann

end PurescriptBackendOptimizer.Semantics
