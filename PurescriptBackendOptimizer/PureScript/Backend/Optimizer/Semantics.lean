import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Analysis
import Std.Data.TreeMap
import Lean.Data.Json

namespace PureScript.Backend.Optimizer.Semantics

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Syntax
open PureScript.Backend.Optimizer.Analysis

-- Use qualified name to avoid clash with Lean.Ident
private abbrev PSIdent := PureScript.Backend.Optimizer.CoreFn.Ident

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
  inductive BackendExpr where
    | ExprSyntax (ann : BackendAnalysis) («syntax» : BackendSyntax BackendExpr)
    | ExprRewrite (ann : BackendAnalysis) (rewrite : BackendRewrite)

  inductive BackendRewrite where
    | RewriteInline (ident : Option PSIdent) (level : Level) (value : BackendExpr) (body : BackendExpr)
    | RewriteUncurry (ident : Option PSIdent) (level : Level) (args : Array (Option PSIdent × Level)) (value : BackendExpr) (body : BackendExpr)
    | RewriteStop (name : Qualified PSIdent)
    | RewriteUnpackOp (ident : Option PSIdent) (level : Level) (op : UnpackOp) (body : BackendExpr)
    | RewriteDistBranchesLet (ident : Option PSIdent) (level : Level) (branches : Array (Pair BackendExpr)) (value : BackendExpr) (body : BackendExpr)
    | RewriteDistBranchesOp (branches : Array (Pair BackendExpr)) (default : BackendExpr) (op : DistOp)

  inductive UnpackOp where
    | UnpackRecord (props : Array (BackendProp BackendExpr))
    | UnpackUpdate (expression : BackendExpr) (updates : Array (BackendProp BackendExpr))
    | UnpackArray (elements : Array BackendExpr)
    | UnpackData (name : Qualified PSIdent) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fields : Array (String × BackendExpr))

  inductive DistOp where
    | DistApp (arguments : Array BackendExpr)
    | DistUncurriedApp (arguments : Array BackendExpr)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (right : BackendExpr)
    | DistPrimOp2R (left : BackendExpr) (op : BackendOperator2)
end

instance : HasAnalysis BackendExpr where
  analysisOf e := match e with
    | .ExprSyntax ann _ => ann
    | .ExprRewrite ann _ => ann

instance : HasSyntax BackendExpr where
  syntaxOf e := match e with
    | .ExprSyntax _ s => some s
    | .ExprRewrite _ _ => none

abbrev NeutralExpr := BackendExpr

inductive ExternImpl where
  | ExternExpr (deps : Array (Qualified PSIdent)) (expr : NeutralExpr)
  | ExternDict (deps : Array (Qualified PSIdent)) (props : Array (BackendProp (BackendAnalysis × NeutralExpr)))
  | ExternCtor (datatypeMeta : DataTypeMeta) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fieldNames : Array String)

inductive MkFn (a : Type) where
  | MkFnApplied (value : a)
  | MkFnNext (ident : Option PSIdent) (body : a -> MkFn a)

inductive ExternSpine where
  | ExternApp (spine : Array BackendExpr)
  | ExternUncurriedApp (spine : Array BackendExpr)
  | ExternAccessor (accessor : BackendAccessor)
  | ExternPrimOp (op : BackendOperator1)

inductive LocalBinding (a : Type) where
  | One (value : a)
  | Group (bindings : Array (PSIdent × (Unit -> a)))

-- BackendSemantics has function types so requires unsafe
unsafe inductive BackendSemantics : Type where
  | SemRef (ref : EvalRef) (spine : Array ExternSpine) (next : Unit -> BackendSemantics)
  | SemLam (ident : Option PSIdent) (body : BackendSemantics -> BackendSemantics)
  | SemMkFn (fn : MkFn BackendSemantics)
  | SemMkEffectFn (fn : MkFn BackendSemantics)
  | SemLet (ident : Option PSIdent) (value : BackendSemantics) (body : BackendSemantics -> BackendSemantics)
  | SemLetRec (bindings : Array (PSIdent × (Array (PSIdent × (Unit -> BackendSemantics)) -> BackendSemantics)))
               (body : Array (PSIdent × (Unit -> BackendSemantics)) -> BackendSemantics)
  | SemEffectBind (ident : Option PSIdent) (value : BackendSemantics) (body : BackendSemantics -> BackendSemantics)
  | SemEffectPure (value : BackendSemantics)
  | SemEffectDefer (value : BackendSemantics)
  | SemBranch (branches : Array ((Unit -> BackendSemantics) × (Unit -> BackendSemantics))) (default : Unit -> BackendSemantics)
  | SemAssocOp (op : Sum (Qualified PSIdent) BackendOperator2) (args : Array BackendSemantics)
  | NeutLocal (ident : Option PSIdent) (level : Level)
  | NeutVar (name : Qualified PSIdent)
  | NeutStop (name : Qualified PSIdent)
  | NeutData (name : Qualified PSIdent) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fields : Array (String × BackendSemantics))
  | NeutCtorDef (name : Qualified PSIdent) (type : ConstructorType) (properName : ProperName) (ident : PSIdent) (fieldNames : Array String)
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

-- Env has recursive function types, requires unsafe
unsafe structure Env where
  currentModule : ModuleName
  evalExternRef : Env -> Qualified PSIdent -> Option BackendSemantics
  evalExternSpine : Env -> Qualified PSIdent -> Array ExternSpine -> Option BackendSemantics
  locals : Array (LocalBinding BackendSemantics)
  directives : InlineDirectiveMap

unsafe def lookupLocal (env : Env) (level : Level) : Option (LocalBinding BackendSemantics) :=
  env.locals[level.value.toNat]?

unsafe def bindLocal (env : Env) (sem : LocalBinding BackendSemantics) : Env :=
  { env with locals := env.locals.push sem }

def insertDirective (ref : EvalRef) (acc : InlineAccessor) (dir : InlineDirective) (m : InlineDirectiveMap) : InlineDirectiveMap :=
  match m.get? ref with
  | some dirs => m.insert ref (dirs.insert acc dir)
  | none => m.insert ref ((∅ : Std.TreeMap InlineAccessor InlineDirective).insert acc dir)

end PureScript.Backend.Optimizer.Semantics
