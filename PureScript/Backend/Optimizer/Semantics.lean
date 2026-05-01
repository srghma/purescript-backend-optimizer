import PureScript.Backend.Optimizer.CoreFn
import PureScript.Backend.Optimizer.Syntax
import PureScript.Backend.Optimizer.Analysis
import Lean.Data.Json

namespace PureScript.Backend.Optimizer.Semantics

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Syntax
open PureScript.Backend.Optimizer.Analysis
open Lean

inductive EvalRef where
  | EvalExtern (name : Qualified CoreFn.Ident)
  | EvalLocal (ident : Option CoreFn.Ident) (level : Level)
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

structure CtorMeta where
  fields : Array String
  tag : Int
  deriving BEq, Repr

structure DataTypeMeta where
  size : Nat
  deriving BEq, Repr

inductive ExternImpl where
  | ExternExpr (deps : Array (Qualified CoreFn.Ident)) (expr : Json)
  | ExternDict (deps : Array (Qualified CoreFn.Ident)) (props : Array (BackendProp (BackendAnalysis × Json)))
  | ExternCtor (metaData : DataTypeMeta) (type : ConstructorType) (properName : ProperName) (ident : CoreFn.Ident) (fieldNames : Array String)

instance : Repr ExternImpl where
  reprPrec _ _ := "ExternImpl"

mutual
  inductive BackendExpr where
    | ExprSyntax (ann : BackendAnalysis) (syntaxData : BackendSyntax BackendExpr)
    | ExprRewrite (ann : BackendAnalysis) (rewriteData : BackendRewrite)
    deriving Repr

  inductive BackendRewrite where
    | RewriteInline (ident : Option CoreFn.Ident) (level : Level) (value : BackendExpr) (body : BackendExpr)
    | RewriteUncurry (ident : Option CoreFn.Ident) (level : Level) (args : Array (Option CoreFn.Ident × Level)) (value : BackendExpr) (body : BackendExpr)
    | RewriteStop (name : Qualified CoreFn.Ident)
    | RewriteUnpackOp (ident : Option CoreFn.Ident) (level : Level) (op : UnpackOp) (body : BackendExpr)
    | RewriteDistBranchesLet (ident : Option CoreFn.Ident) (level : Level) (branches : Array (Pair BackendExpr)) (value : BackendExpr) (body : BackendExpr)
    | RewriteDistBranchesOp (branches : Array (Pair BackendExpr)) (default : BackendExpr) (op : DistOp)
    deriving Repr

  inductive UnpackOp where
    | UnpackRecord (props : Array (BackendProp BackendExpr))
    | UnpackUpdate (expression : BackendExpr) (updates : Array (BackendProp BackendExpr))
    | UnpackArray (elements : Array BackendExpr)
    | UnpackData (name : Qualified CoreFn.Ident) (type : ConstructorType) (properName : ProperName) (ident : CoreFn.Ident) (fields : Array (String × BackendExpr))
    deriving Repr

  inductive DistOp where
    | DistApp (arguments : Array BackendExpr)
    | DistUncurriedApp (arguments : Array BackendExpr)
    | DistAccessor (accessor : BackendAccessor)
    | DistPrimOp1 (op : BackendOperator1)
    | DistPrimOp2L (op : BackendOperator2) (right : BackendExpr)
    | DistPrimOp2R (left : BackendExpr) (op : BackendOperator2)
    deriving Repr
end

instance : Inhabited BackendExpr where
  default := .ExprSyntax Inhabited.default .PrimUndefined

instance : HasAnalysis BackendExpr where
  analysisOf e := match e with
    | .ExprSyntax ann _ => ann
    | .ExprRewrite ann _ => ann

instance : HasSyntax BackendExpr where
  syntaxOf e := match e with
    | .ExprSyntax _ s => some s
    | .ExprRewrite _ _ => none

inductive BackendSemantics where
  | SemLam (ident : Option CoreFn.Ident)
  | NeutLocal (ident : Option CoreFn.Ident) (level : Level)
  | NeutVar (name : Qualified CoreFn.Ident)
  | NeutLit (lit : Literal BackendSemantics)
  | NeutFail (msg : String)
  deriving Repr

end PureScript.Backend.Optimizer.Semantics
