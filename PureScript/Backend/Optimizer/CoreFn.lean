namespace PureScript.Backend.Optimizer.CoreFn

structure Ident where
  name : String
deriving BEq, Ord, Hashable, Repr

structure ModuleName where
  name : String
deriving BEq, Ord, Hashable, Repr

structure ProperName where
  name : String
deriving BEq, Ord, Hashable, Repr

structure Qualified (a : Type) where
  moduleName : Option ModuleName
  value : a
deriving BEq, Ord, Hashable, Repr

structure SourcePos where
  line : Int
  column : Int
deriving BEq, Ord, Hashable, Repr

structure SourceSpan where
  path : String
  start : SourcePos
  «end» : SourcePos
deriving BEq, Ord, Hashable, Repr

inductive ConstructorType
  | ProductType
  | SumType
deriving BEq, Ord, Hashable, Repr

inductive Meta
  | IsConstructor (type : ConstructorType) (idents : Array Ident)
  | IsNewtype
  | IsTypeClassConstructor
  | IsForeign
  | IsWhere
  | IsSyntheticApp
deriving BEq, Ord, Hashable, Repr

structure Ann where
  span : SourceSpan
  metaData : Option Meta
deriving BEq, Hashable, Repr

inductive Comment
  | LineComment (comment : String)
  | BlockComment (comment : String)
deriving BEq, Ord, Hashable, Repr

structure CoreProp (a : Type) where
  key : String
  value : a
deriving BEq, Hashable

instance [Repr a] : Repr (CoreProp a) where
  reprPrec p pr := Repr.addAppParen (reprPrec p.key pr ++ " : " ++ reprPrec p.value pr) pr

inductive Literal (a : Type)
  | LitInt (value : Int)
  | LitNumber (value : Float)
  | LitString (value : String)
  | LitChar (value : Char)
  | LitBoolean (value : Bool)
  | LitArray (value : Array a)
  | LitRecord (value : Array (CoreProp a))
deriving BEq, Repr

namespace Literal
def map (f : a -> b) : Literal a -> Literal b
  | .LitInt v => .LitInt v
  | .LitNumber v => .LitNumber v
  | .LitString v => .LitString v
  | .LitChar v => .LitChar v
  | .LitBoolean v => .LitBoolean v
  | .LitArray vs => .LitArray (vs.map f)
  | .LitRecord ps => .LitRecord (ps.map (fun p => { key := p.key, value := f p.value }))
end Literal

mutual
  inductive Binder (a : Type)
    | BinderNull (ann : a)
    | BinderVar (ann : a) (ident : Ident)
    | BinderNamed (ann : a) (ident : Ident) (binder : Binder a)
    | BinderLit (ann : a) (literal : Literal (Binder a))
    | BinderConstructor (ann : a) (typeName : Qualified ProperName) (constructorName : Qualified Ident) (binders : Array (Binder a))
  deriving Repr

  inductive Expr (a : Type)
    | ExprVar (ann : a) (name : Qualified Ident)
    | ExprLit (ann : a) (literal : Literal (Expr a))
    | ExprConstructor (ann : a) (typeName : ProperName) (constructorName : Ident) (fieldNames : Array String)
    | ExprAccessor (ann : a) (expression : Expr a) (fieldName : String)
    | ExprUpdate (ann : a) (expression : Expr a) (updates : Array (CoreProp (Expr a)))
    | ExprAbs (ann : a) (argument : Ident) (body : Expr a)
    | ExprApp (ann : a) (abstraction : Expr a) (argument : Expr a)
    | ExprCase (ann : a) (caseExpressions : Array (Expr a)) (caseAlternatives : Array (CaseAlternative a))
    | ExprLet (ann : a) (binds : Array (Bind a)) (expression : Expr a)
  deriving Repr

  inductive CaseAlternative (a : Type)
    | mk (binders : Array (Binder a)) (caseGuard : CaseGuard a)
  deriving Repr

  inductive CaseGuard (a : Type)
    | Unconditional (expression : Expr a)
    | Guarded (guards : Array (Guard a))
  deriving Repr

  inductive Guard (a : Type)
    | mk («guard» : Expr a) (expression : Expr a)
  deriving Repr

  inductive Bind (a : Type)
    | NonRec (binding : Binding a)
    | Rec (bindings : Array (Binding a))
  deriving Repr

  inductive Binding (a : Type)
    | mk (ann : a) (ident : Ident) (expression : Expr a)
  deriving Repr
end

structure ReExport where
  moduleName : ModuleName
  ident : Ident
deriving BEq, Ord, Hashable, Repr

structure Import (a : Type) where
  ann : a
  moduleName : ModuleName
deriving BEq, Repr

structure Module (a : Type) where
  name : ModuleName
  path : String
  span : SourceSpan
  imports : Array (Import a)
  exports : Array Ident
  reExports : Array ReExport
  decls : Array (Bind a)
  «foreign» : Array Ident
  comments : Array Comment
deriving Repr

def isPrimModule (m : ModuleName) : Bool :=
  m.name == "Prim" || m.name.startsWith "Prim."

end PureScript.Backend.Optimizer.CoreFn
