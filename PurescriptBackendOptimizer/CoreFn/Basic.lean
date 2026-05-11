module

public import NonEmpty.String
public import PurescriptLanguageCstParser.Types.PType
import Aesop

namespace PurescriptBackendOptimizer.CoreFn

open NonEmpty.String (NonEmptyString)
open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)

@[expose] public section

def ProperName := NonEmptyString
deriving BEq, Ord, Hashable, Repr

structure Qualified (a : Type) where
  moduleName : Option ModuleName
  value : a
deriving BEq, Ord, Hashable, Repr

namespace Qualified

@[always_inline, simp] def map {α β : Type} (f : α → β) (q : Qualified α) : Qualified β :=
  { q with value := f q.value }

@[inline_if_reduce, simp] def mapM {α β : Type} {m : Type → Type} [Applicative m] (f : α → m β) (q : Qualified α) : m (Qualified β) :=
  Qualified.mk q.moduleName <$> f q.value

@[simp] theorem id_map {α : Type} (q : Qualified α) : (q.map id) = q := rfl

@[simp] theorem comp_map {α β γ : Type} (f : α → β) (g : β → γ) (q : Qualified α) : (q.map (g ∘ f)) = (q.map f |>.map g) := rfl

@[simp] theorem map_id_fun {α : Type} : map (id : α → α) = id := by funext q; exact id_map q

@[simp] theorem map_comp_fun {α β γ : Type} (f : α → β) (g : β → γ) : map (g ∘ f) = map g ∘ map f := by funext q; exact comp_map f g q

@[simp] theorem sizeOf_value [SizeOf α] (q : Qualified α) : sizeOf q.value < sizeOf q := by
  cases q with | mk m v =>
  change sizeOf v < 1 + sizeOf m + sizeOf v
  omega

end Qualified

@[always_inline] instance : Functor Qualified where
  map := Qualified.map

instance : LawfulFunctor Qualified where
  map_const := rfl
  id_map := Qualified.id_map
  comp_map := Qualified.comp_map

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
  «meta» : Option Meta
deriving BEq, Hashable, Repr

inductive Comment
  | LineComment (comment : String)
  | BlockComment (comment : String)
deriving BEq, Ord, Hashable, Repr

structure CoreProp (a : Type) where
  key : String
  value : a
deriving BEq, Hashable, Repr

namespace CoreProp

@[always_inline, simp] def map {α β : Type} (f : α → β) (p : CoreProp α) : CoreProp β :=
  { p with value := f p.value }

@[inline_if_reduce, simp] def mapM {α β : Type} {m : Type → Type} [Applicative m] (f : α → m β) (p : CoreProp α) : m (CoreProp β) :=
  CoreProp.mk p.key <$> f p.value

@[simp] theorem id_map {α : Type} (p : CoreProp α) : (p.map id) = p := rfl

@[simp] theorem comp_map {α β γ : Type} (f : α → β) (g : β → γ) (p : CoreProp α) : (p.map (g ∘ f)) = (p.map f |>.map g) := rfl

@[simp] theorem map_id_fun {α : Type} : map (id : α → α) = id := by funext p; exact id_map p

@[simp] theorem map_comp_fun {α β γ : Type} (f : α → β) (g : β → γ) : map (g ∘ f) = map g ∘ map f := by funext p; exact comp_map f g p

@[simp] theorem sizeOf_value [SizeOf α] (p : CoreProp α) : sizeOf p.value < sizeOf p := by
  cases p with | mk k v =>
  change sizeOf v < 1 + sizeOf k + sizeOf v
  omega

end CoreProp

@[always_inline] instance : Functor CoreProp where
  map := CoreProp.map

instance : LawfulFunctor CoreProp where
  map_const := rfl
  id_map := CoreProp.id_map
  comp_map := CoreProp.comp_map

local instance : Hashable Float where
  hash f := hash f.toBits

inductive Literal (a : Type)
  | LitInt (value : Int)
  | LitNumber (value : Float)
  | LitString (value : String)
  | LitChar (value : Char)
  | LitBoolean (value : Bool)
  | LitArray (value : Array a)
  | LitRecord (value : Array (CoreProp a))
deriving BEq, Hashable, Repr

namespace Literal

@[simp, inline_if_reduce] def map {α β : Type} (f : α → β) : Literal α → Literal β
  | .LitInt value => .LitInt value
  | .LitNumber value => .LitNumber value
  | .LitString value => .LitString value
  | .LitChar value => .LitChar value
  | .LitBoolean value => .LitBoolean value
  | .LitArray value => .LitArray (value.map f)
  | .LitRecord value => .LitRecord (value.map (CoreProp.map f))

@[inline_if_reduce] def mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : Literal α → m (Literal β)
  | .LitInt value => pure (.LitInt value)
  | .LitNumber value => pure (.LitNumber value)
  | .LitString value => pure (.LitString value)
  | .LitChar value => pure (.LitChar value)
  | .LitBoolean value => pure (.LitBoolean value)
  | .LitArray value => .LitArray <$> value.mapM f
  | .LitRecord value => .LitRecord <$> value.mapM (CoreProp.mapM f)

@[simp] theorem id_map {α : Type} (l : Literal α) : map id l = l := by
  cases l <;> simp only [map, Array.map_id_fun, id_eq, CoreProp.map_id_fun]

@[simp] theorem comp_map {α β γ : Type} (f : α → β) (g : β → γ) (l : Literal α) : map (g ∘ f) l = map g (map f l) := by
  cases l <;> simp only [map, Array.map_map, CoreProp.map_comp_fun]

@[simp] theorem map_id_fun {α : Type} : map (id : α → α) = id := by funext l; exact id_map l

@[simp] theorem map_comp_fun {α β γ : Type} (f : α → β) (g : β → γ) : map (g ∘ f) = map g ∘ map f := by funext l; exact comp_map f g l

end Literal

@[always_inline] instance : Functor Literal where
  map := Literal.map

instance : LawfulFunctor Literal where
  map_const := rfl
  id_map := Literal.id_map
  comp_map := Literal.comp_map

mutual
  inductive Binder (a : Type)
    | BinderNull (ann : a)
    | BinderVar (ann : a) (ident : Ident)
    | BinderNamed (ann : a) (ident : Ident) (binder : Binder a)
    | BinderLit (ann : a) (literal : Literal (Binder a))
    | BinderConstructor (ann : a) (typeName : Qualified ProperName) (constructorName : Qualified Ident) (binders : Array (Binder a))
  deriving BEq, Hashable, Repr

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
  deriving BEq, Hashable, Repr

  inductive CaseAlternative (a : Type)
    | mk (binders : Array (Binder a)) (caseGuard : CaseGuard a)
  deriving BEq, Hashable, Repr

  inductive CaseGuard (a : Type)
    | Unconditional (expression : Expr a)
    | Guarded (guards : Array (Guard a))
  deriving BEq, Hashable, Repr

  inductive Guard (a : Type)
    | mk («guard» : Expr a) (expression : Expr a)
  deriving BEq, Hashable, Repr

  inductive Bind (a : Type)
    | NonRec (binding : Binding a)
    | Rec (bindings : Array (Binding a))
  deriving BEq, Hashable, Repr

  inductive Binding (a : Type)
    | mk (ann : a) (ident : Ident) (expression : Expr a)
  deriving BEq, Hashable, Repr
end

-- -----------------------------------------------------------------------------
-- MAP AND MAPM FOR THE AST
-- -----------------------------------------------------------------------------

mutual
  def Binder.map {α β : Type} (f : α → β) : Binder α → Binder β
    | .BinderNull ann => .BinderNull (f ann)
    | .BinderVar ann ident => .BinderVar (f ann) ident
    | .BinderNamed ann ident b => .BinderNamed (f ann) ident (Binder.map f b)
    | .BinderLit ann lit => .BinderLit (f ann) (Binder.mapLiteral f lit)
    | .BinderConstructor ann tn cn bs => .BinderConstructor (f ann) tn cn (Binder.mapArray f bs)
  termination_by x => sizeOf x

  def Binder.mapArray {α β : Type} (f : α → β) (arr : Array (Binder α)) : Array (Binder β) :=
    arr.attach.map fun ⟨x, _⟩ => Binder.map f x
  termination_by sizeOf arr

  def Binder.mapProp {α β : Type} (f : α → β) (p : CoreProp (Binder α)) : CoreProp (Binder β) :=
    { p with value := Binder.map f p.value }
  termination_by sizeOf p

  def Binder.mapLiteral {α β : Type} (f : α → β) (lit : Literal (Binder α)) : Literal (Binder β) :=
    match lit with
    | .LitInt v => .LitInt v
    | .LitNumber v => .LitNumber v
    | .LitString v => .LitString v
    | .LitChar v => .LitChar v
    | .LitBoolean v => .LitBoolean v
    | .LitArray arr => .LitArray (Binder.mapArray f arr)
    | .LitRecord arr => .LitRecord (arr.attach.map fun ⟨p, _⟩ => Binder.mapProp f p)
  termination_by sizeOf lit

  def Expr.map {α β : Type} (f : α → β) : Expr α → Expr β
    | .ExprVar ann n => .ExprVar (f ann) n
    | .ExprLit ann lit => .ExprLit (f ann) (Expr.mapLiteral f lit)
    | .ExprConstructor ann tn cn fns => .ExprConstructor (f ann) tn cn fns
    | .ExprAccessor ann e fn => .ExprAccessor (f ann) (Expr.map f e) fn
    | .ExprUpdate ann e upds => .ExprUpdate (f ann) (Expr.map f e) (Expr.mapPropArray f upds)
    | .ExprAbs ann arg b => .ExprAbs (f ann) arg (Expr.map f b)
    | .ExprApp ann abs arg => .ExprApp (f ann) (Expr.map f abs) (Expr.map f arg)
    | .ExprCase ann exprs alts => .ExprCase (f ann) (Expr.mapArray f exprs) (CaseAlternative.mapArray f alts)
    | .ExprLet ann binds expr => .ExprLet (f ann) (Bind.mapArray f binds) (Expr.map f expr)
  termination_by x => sizeOf x

  def Expr.mapArray {α β : Type} (f : α → β) (arr : Array (Expr α)) : Array (Expr β) :=
    arr.attach.map fun ⟨x, _⟩ => Expr.map f x
  termination_by sizeOf arr

  def Expr.mapProp {α β : Type} (f : α → β) (p : CoreProp (Expr α)) : CoreProp (Expr β) :=
    { p with value := Expr.map f p.value }
  termination_by sizeOf p

  def Expr.mapPropArray {α β : Type} (f : α → β) (arr : Array (CoreProp (Expr α))) : Array (CoreProp (Expr β)) :=
    arr.attach.map fun ⟨p, _⟩ => Expr.mapProp f p
  termination_by sizeOf arr

  def Expr.mapLiteral {α β : Type} (f : α → β) (lit : Literal (Expr α)) : Literal (Expr β) :=
    match lit with
    | .LitInt v => .LitInt v
    | .LitNumber v => .LitNumber v
    | .LitString v => .LitString v
    | .LitChar v => .LitChar v
    | .LitBoolean v => .LitBoolean v
    | .LitArray arr => .LitArray (Expr.mapArray f arr)
    | .LitRecord arr => .LitRecord (Expr.mapPropArray f arr)
  termination_by sizeOf lit

  def CaseAlternative.map {α β : Type} (f : α → β) : CaseAlternative α → CaseAlternative β
    | .mk binders caseGuard => .mk (Binder.mapArray f binders) (CaseGuard.map f caseGuard)
  termination_by x => sizeOf x

  def CaseAlternative.mapArray {α β : Type} (f : α → β) (arr : Array (CaseAlternative α)) : Array (CaseAlternative β) :=
    arr.attach.map fun ⟨x, _⟩ => CaseAlternative.map f x
  termination_by sizeOf arr

  def CaseGuard.map {α β : Type} (f : α → β) : CaseGuard α → CaseGuard β
    | .Unconditional e => .Unconditional (Expr.map f e)
    | .Guarded guards => .Guarded (Guard.mapArray f guards)
  termination_by x => sizeOf x

  def Guard.map {α β : Type} (f : α → β) : Guard α → Guard β
    | .mk g e => .mk (Expr.map f g) (Expr.map f e)
  termination_by x => sizeOf x

  def Guard.mapArray {α β : Type} (f : α → β) (arr : Array (Guard α)) : Array (Guard β) :=
    arr.attach.map fun ⟨x, _⟩ => Guard.map f x
  termination_by sizeOf arr

  def Bind.map {α β : Type} (f : α → β) : Bind α → Bind β
    | .NonRec b => .NonRec (Binding.map f b)
    | .Rec bs => .Rec (Binding.mapArray f bs)
  termination_by x => sizeOf x

  def Bind.mapArray {α β : Type} (f : α → β) (arr : Array (Bind α)) : Array (Bind β) :=
    arr.attach.map fun ⟨x, _⟩ => Bind.map f x
  termination_by sizeOf arr

  def Binding.map {α β : Type} (f : α → β) : Binding α → Binding β
    | .mk ann id e => .mk (f ann) id (Expr.map f e)
  termination_by x => sizeOf x

  def Binding.mapArray {α β : Type} (f : α → β) (arr : Array (Binding α)) : Array (Binding β) :=
    arr.attach.map fun ⟨x, _⟩ => Binding.map f x
  termination_by sizeOf arr

  decreasing_by
    all_goals simp_wf
    all_goals decreasing_trivial
end

mutual
  def Binder.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : Binder α → m (Binder β)
    | .BinderNull ann => .BinderNull <$> f ann
    | .BinderVar ann ident => .BinderVar <$> f ann <*> pure ident
    | .BinderNamed ann ident b => .BinderNamed <$> f ann <*> pure ident <*> Binder.mapM f b
    | .BinderLit ann lit => .BinderLit <$> f ann <*> Binder.mapMLiteral f lit
    | .BinderConstructor ann tn cn bs => .BinderConstructor <$> f ann <*> pure tn <*> pure cn <*> Binder.mapMArray f bs
  termination_by x => sizeOf x

  def Binder.mapMArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (Binder α)) : m (Array (Binder β)) :=
    arr.attach.mapM fun ⟨x, _⟩ => Binder.mapM f x
  termination_by sizeOf arr

  def Binder.mapMProp {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (p : CoreProp (Binder α)) : m (CoreProp (Binder β)) := do
    let v ← Binder.mapM f p.value
    pure { p with value := v }
  termination_by sizeOf p

  def Binder.mapMLiteral {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (lit : Literal (Binder α)) : m (Literal (Binder β)) :=
    match lit with
    | .LitInt v => pure (.LitInt v)
    | .LitNumber v => pure (.LitNumber v)
    | .LitString v => pure (.LitString v)
    | .LitChar v => pure (.LitChar v)
    | .LitBoolean v => pure (.LitBoolean v)
    | .LitArray arr => .LitArray <$> Binder.mapMArray f arr
    | .LitRecord arr => .LitRecord <$> arr.attach.mapM fun ⟨p, _⟩ => Binder.mapMProp f p
  termination_by sizeOf lit

  def Expr.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : Expr α → m (Expr β)
    | .ExprVar ann n => .ExprVar <$> f ann <*> pure n
    | .ExprLit ann lit => .ExprLit <$> f ann <*> Expr.mapMLiteral f lit
    | .ExprConstructor ann tn cn fns => .ExprConstructor <$> f ann <*> pure tn <*> pure cn <*> pure fns
    | .ExprAccessor ann e fn => .ExprAccessor <$> f ann <*> Expr.mapM f e <*> pure fn
    | .ExprUpdate ann e upds => .ExprUpdate <$> f ann <*> Expr.mapM f e <*> Expr.mapMPropArray f upds
    | .ExprAbs ann arg b => .ExprAbs <$> f ann <*> pure arg <*> Expr.mapM f b
    | .ExprApp ann abs arg => .ExprApp <$> f ann <*> Expr.mapM f abs <*> Expr.mapM f arg
    | .ExprCase ann exprs alts => .ExprCase <$> f ann <*> Expr.mapMArray f exprs <*> CaseAlternative.mapMArray f alts
    | .ExprLet ann binds expr => .ExprLet <$> f ann <*> Bind.mapMArray f binds <*> Expr.mapM f expr
  termination_by x => sizeOf x

  def Expr.mapMArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (Expr α)) : m (Array (Expr β)) :=
    arr.attach.mapM fun ⟨x, _⟩ => Expr.mapM f x
  termination_by sizeOf arr

  def Expr.mapMProp {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (p : CoreProp (Expr α)) : m (CoreProp (Expr β)) := do
    let v ← Expr.mapM f p.value
    pure { p with value := v }
  termination_by sizeOf p

  def Expr.mapMPropArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (CoreProp (Expr α))) : m (Array (CoreProp (Expr β))) :=
    arr.attach.mapM fun ⟨p, _⟩ => Expr.mapMProp f p
  termination_by sizeOf arr

  def Expr.mapMLiteral {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (lit : Literal (Expr α)) : m (Literal (Expr β)) :=
    match lit with
    | .LitInt v => pure (.LitInt v)
    | .LitNumber v => pure (.LitNumber v)
    | .LitString v => pure (.LitString v)
    | .LitChar v => pure (.LitChar v)
    | .LitBoolean v => pure (.LitBoolean v)
    | .LitArray arr => .LitArray <$> Expr.mapMArray f arr
    | .LitRecord arr => .LitRecord <$> Expr.mapMPropArray f arr
  termination_by sizeOf lit

  def CaseAlternative.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : CaseAlternative α → m (CaseAlternative β)
    | .mk binders caseGuard => .mk <$> Binder.mapMArray f binders <*> CaseGuard.mapM f caseGuard
  termination_by x => sizeOf x

  def CaseAlternative.mapMArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (CaseAlternative α)) : m (Array (CaseAlternative β)) :=
    arr.attach.mapM fun ⟨x, _⟩ => CaseAlternative.mapM f x
  termination_by sizeOf arr

  def CaseGuard.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : CaseGuard α → m (CaseGuard β)
    | .Unconditional e => .Unconditional <$> Expr.mapM f e
    | .Guarded guards => .Guarded <$> Guard.mapMArray f guards
  termination_by x => sizeOf x

  def Guard.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : Guard α → m (Guard β)
    | .mk g e => .mk <$> Expr.mapM f g <*> Expr.mapM f e
  termination_by x => sizeOf x

  def Guard.mapMArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (Guard α)) : m (Array (Guard β)) :=
    arr.attach.mapM fun ⟨x, _⟩ => Guard.mapM f x
  termination_by sizeOf arr

  def Bind.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : Bind α → m (Bind β)
    | .NonRec b => .NonRec <$> Binding.mapM f b
    | .Rec bs => .Rec <$> Binding.mapMArray f bs
  termination_by x => sizeOf x

  def Bind.mapMArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (Bind α)) : m (Array (Bind β)) :=
    arr.attach.mapM fun ⟨x, _⟩ => Bind.mapM f x
  termination_by sizeOf arr

  def Binding.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : Binding α → m (Binding β)
    | .mk ann id e => .mk <$> f ann <*> pure id <*> Expr.mapM f e
  termination_by x => sizeOf x

  def Binding.mapMArray {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (arr : Array (Binding α)) : m (Array (Binding β)) :=
    arr.attach.mapM fun ⟨x, _⟩ => Binding.mapM f x
  termination_by sizeOf arr

  decreasing_by
    all_goals simp_wf
    all_goals decreasing_trivial
end

mutual
  @[simp] theorem Binder.id_map {a : Type} (x : Binder a) : Binder.map id x = x := by
    cases x
    all_goals simp_all only [Binder.map, id_eq, Binder.mapLiteral_id,
      Binder.mapArray_id]
    simp_all only [Binder.BinderNamed.injEq, true_and]
    sorry
  termination_by sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial
    ·
      rename_i h
      subst h
      simp_all only [implies_true]
      sorry
    ·
      rename_i h
      subst h
      simp_all only [implies_true]
      sorry

  @[simp] theorem Binder.mapArray_id {a : Type} (arr : Array (Binder a)) : Binder.mapArray id arr = arr := by
    simp only [Binder.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Binder.id_map
  termination_by sizeOf arr
  decreasing_by
    all_goals simp_wf

  @[simp] theorem Binder.mapProp_id {a : Type} (p : CoreProp (Binder a)) : Binder.mapProp id p = p := by
    cases p
    simp only [Binder.mapProp, CoreProp.mk.injEq, true_and]
    apply Binder.id_map
  termination_by sizeOf p
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial

  @[simp] theorem Binder.mapLiteral_id {a : Type} (lit : Literal (Binder a)) : Binder.mapLiteral id lit = lit := by
    cases lit <;> simp only [Binder.mapLiteral, Literal.LitArray.injEq, Literal.LitRecord.injEq]
    · apply Binder.mapArray_id
    · apply Array.ext
      · simp only [Array.size_map, Array.size_attach]
      · intro i hi₁ hi₂
        simp only [Array.getElem_map, Array.getElem_attach]
        apply Binder.mapProp_id
  termination_by sizeOf lit
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial

  @[simp] theorem Expr.id_map {a : Type} (x : Expr a) : Expr.map id x = x := by
    cases x
    · simp only [Expr.map, id_eq]
    · simp only [Expr.map, id_eq, Expr.mapLiteral_id]
    · simp only [Expr.map, id_eq]
    · simp only [Expr.id_map]
    · simp only [Expr.id_map]
    · simp only [Expr.id_map]
    · simp only [Expr.id_map]
    · simp only [Expr.map, id_eq, Expr.mapArray_id, CaseAlternative.mapArray_id]
    · simp only [Expr.id_map]
  termination_by sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry

  @[simp] theorem Expr.mapArray_id {a : Type} (arr : Array (Expr a)) : Expr.mapArray id arr = arr := by
    simp only [Expr.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Expr.id_map
  termination_by sizeOf arr
  decreasing_by
    all_goals simp_wf

  @[simp] theorem Expr.mapProp_id {a : Type} (p : CoreProp (Expr a)) : Expr.mapProp id p = p := by
    cases p
    simp only [Expr.mapProp, CoreProp.mk.injEq, true_and]
    apply Expr.id_map
  termination_by sizeOf p
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial

  @[simp] theorem Expr.mapPropArray_id {a : Type} (arr : Array (CoreProp (Expr a))) : Expr.mapPropArray id arr = arr := by
    simp only [Expr.mapPropArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Expr.mapProp_id
  termination_by sizeOf arr
  decreasing_by
    all_goals simp_wf

  @[simp] theorem Expr.mapLiteral_id {a : Type} (lit : Literal (Expr a)) : Expr.mapLiteral id lit = lit := by
    cases lit <;> simp only [Expr.mapLiteral, Literal.LitArray.injEq, Literal.LitRecord.injEq]
    · apply Expr.mapArray_id
    · apply Expr.mapPropArray_id
  termination_by sizeOf lit
  decreasing_by
    all_goals simp_wf

  @[simp] theorem CaseAlternative.id_map {a : Type} (x : CaseAlternative a) : CaseAlternative.map id x = x := by
    cases x
    simp_all only [CaseAlternative.map, Binder.mapArray_id, CaseGuard.id_map]
  termination_by sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial
    · sorry

  @[simp] theorem CaseAlternative.mapArray_id {a : Type} (arr : Array (CaseAlternative a)) : CaseAlternative.mapArray id arr = arr := by
    simp only [CaseAlternative.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply CaseAlternative.id_map
  termination_by sizeOf arr
  decreasing_by
    all_goals simp_wf

  @[simp] theorem CaseGuard.id_map {a : Type} (x : CaseGuard a) : CaseGuard.map id x = x := by
    cases x <;> simp_all only [CaseGuard.map, Expr.id_map, Guard.mapArray_id]
  termination_by sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial
    · sorry
    · sorry

  @[simp] theorem Guard.id_map {a : Type} (x : Guard a) : Guard.map id x = x := by
    cases x
    simp_all only [Guard.map, Expr.id_map]
  termination_by sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial
    · sorry

  @[simp] theorem Guard.mapArray_id {a : Type} (arr : Array (Guard a)) : Guard.mapArray id arr = arr := by
    simp only [Guard.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Guard.id_map
  termination_by sizeOf arr
  decreasing_by
    all_goals simp_wf

  @[simp] theorem Bind.id_map {a : Type} (x : Bind a) : Bind.map id x = x := by
    cases x <;> simp_all only [Bind.map, Binding.id_map, Binding.mapArray_id]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Bind.mapArray_id {a : Type} (arr : Array (Bind a)) : Bind.mapArray id arr = arr := by
    simp only [Bind.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Bind.id_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Binding.id_map {a : Type} (x : Binding a) : Binding.map id x = x := by
    cases x
    simp_all only [Binding.map, id_eq, Expr.id_map]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Binding.mapArray_id {a : Type} (arr : Array (Binding a)) : Binding.mapArray id arr = arr := by
    simp only [Binding.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Binding.id_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry
end

mutual
  @[simp] theorem Binder.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Binder α) : Binder.map (g ∘ f) x = Binder.map g (Binder.map f x) := by
    cases x <;> simp_all only [Binder.map, Binder.mapArray, Function.comp_apply, Binder.mapLiteral_comp, Binder.mapArray_comp]
    · simp_all only [Binder.BinderNamed.injEq, true_and]
      sorry
  termination_by sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial
    · rename_i β_1 a β_2 γ_1 a_1 γ_2 f_1 a_2 f_2 g_1 a_3 g_2 a_4 ann literal x_1 h
      subst h
      simp_all only [implies_true]
      obtain ⟨fst, snd⟩ := β_1
      obtain ⟨fst_1, snd_1⟩ := γ_1
      obtain ⟨fst_2, snd_2⟩ := f_1
      obtain ⟨fst_3, snd_3⟩ := g_1
      obtain ⟨fst_4, snd⟩ := snd
      obtain ⟨fst_5, snd_1⟩ := snd_1
      obtain ⟨fst_6, snd_2⟩ := snd_2
      obtain ⟨fst_7, snd⟩ := snd
      obtain ⟨fst_8, snd_1⟩ := snd_1
      obtain ⟨fst_9, snd⟩ := snd
      sorry
    ·
      rename_i β_1 a β_2 γ_1 a_1 γ_2 f_1 a_2 f_2 g_1 a_3 g_2 a_4 ann typeName constructorName   binders x_1 h
      subst h
      simp_all only [implies_true]
      obtain ⟨fst, snd⟩ := β_1
      obtain ⟨fst_1, snd_1⟩ := γ_1
      obtain ⟨fst_2, snd_2⟩ := f_1
      obtain ⟨fst_3, snd_3⟩ := g_1
      obtain ⟨fst_4, snd⟩ := snd
      obtain ⟨fst_5, snd_1⟩ := snd_1
      obtain ⟨fst_6, snd_2⟩ := snd_2
      obtain ⟨fst_7, snd⟩ := snd
      obtain ⟨fst_8, snd_1⟩ := snd_1
      obtain ⟨fst_9, snd⟩ := snd
      sorry

  @[simp] theorem Binder.mapArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (Binder α)) : Binder.mapArray (g ∘ f) arr = Binder.mapArray g (Binder.mapArray f arr) := by
    simp only [Binder.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Binder.comp_map
  termination_by sizeOf arr
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial

  @[simp] theorem Binder.mapProp_comp {α β γ : Type} (f : α → β) (g : β → γ) (p : CoreProp (Binder α)) : Binder.mapProp (g ∘ f) p = Binder.mapProp g (Binder.mapProp f p) := by
    cases p
    simp only [Binder.mapProp, CoreProp.mk.injEq, true_and]
    apply Binder.comp_map
  termination_by sizeOf p
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial

  @[simp] theorem Binder.mapLiteral_comp {α β γ : Type} (f : α → β) (g : β → γ) (lit : Literal (Binder α)) : Binder.mapLiteral (g ∘ f) lit = Binder.mapLiteral g (Binder.mapLiteral f lit) := by
    cases lit <;> simp only [Binder.mapLiteral, Literal.LitArray.injEq, Literal.LitRecord.injEq]
    · apply Binder.mapArray_comp
    · apply Array.ext
      · simp only [Array.size_map, Array.size_attach]
      · intro i hi₁ hi₂
        simp only [Array.getElem_map, Array.getElem_attach]
        apply Binder.mapProp_comp
  termination_by sizeOf lit
  decreasing_by
    all_goals simp_wf
    all_goals try decreasing_trivial

  @[simp] theorem Expr.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Expr α) : Expr.map (g ∘ f) x = Expr.map g (Expr.map f x) := by
    cases x
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
    · sorry
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Expr.mapArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (Expr α)) : Expr.mapArray (g ∘ f) arr = Expr.mapArray g (Expr.mapArray f arr) := by
    simp only [Expr.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Expr.comp_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Expr.mapProp_comp {α β γ : Type} (f : α → β) (g : β → γ) (p : CoreProp (Expr α)) : Expr.mapProp (g ∘ f) p = Expr.mapProp g (Expr.mapProp f p) := by
    cases p
    simp only [Expr.mapProp, CoreProp.mk.injEq, true_and]
    apply Expr.comp_map
  -- termination_by sizeOf p
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Expr.mapPropArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (CoreProp (Expr α))) : Expr.mapPropArray (g ∘ f) arr = Expr.mapPropArray g (Expr.mapPropArray f arr) := by
    simp only [Expr.mapPropArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Expr.mapProp_comp
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Expr.mapLiteral_comp {α β γ : Type} (f : α → β) (g : β → γ) (lit : Literal (Expr α)) : Expr.mapLiteral (g ∘ f) lit = Expr.mapLiteral g (Expr.mapLiteral f lit) := by
    cases lit <;> simp only [Expr.mapLiteral, Literal.LitArray.injEq, Literal.LitRecord.injEq]
    · apply Expr.mapArray_comp
    · apply Expr.mapPropArray_comp
  -- termination_by sizeOf lit
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem CaseAlternative.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : CaseAlternative α) : CaseAlternative.map (g ∘ f) x = CaseAlternative.map g (CaseAlternative.map f x) := by
    cases x
    simp_all only [CaseAlternative.map, Binder.mapArray, Binder.mapArray_comp, CaseGuard.comp_map]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem CaseAlternative.mapArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (CaseAlternative α)) : CaseAlternative.mapArray (g ∘ f) arr = CaseAlternative.mapArray g (CaseAlternative.mapArray f arr) := by
    simp only [CaseAlternative.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply CaseAlternative.comp_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem CaseGuard.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : CaseGuard α) : CaseGuard.map (g ∘ f) x = CaseGuard.map g (CaseGuard.map f x) := by
    cases x <;> simp_all only [CaseGuard.map, Guard.mapArray, Expr.comp_map, Guard.mapArray_comp]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Guard.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Guard α) : Guard.map (g ∘ f) x = Guard.map g (Guard.map f x) := by
    cases x
    simp_all only [Guard.map, Expr.comp_map]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Guard.mapArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (Guard α)) : Guard.mapArray (g ∘ f) arr = Guard.mapArray g (Guard.mapArray f arr) := by
    simp only [Guard.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Guard.comp_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Bind.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Bind α) : Bind.map (g ∘ f) x = Bind.map g (Bind.map f x) := by
    cases x <;> simp_all only [Bind.map, Binding.mapArray, Binding.comp_map, Binding.mapArray_comp]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Bind.mapArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (Bind α)) : Bind.mapArray (g ∘ f) arr = Bind.mapArray g (Bind.mapArray f arr) := by
    simp only [Bind.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Bind.comp_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Binding.comp_map {α β γ : Type} (f : α → β) (g : β → γ) (x : Binding α) : Binding.map (g ∘ f) x = Binding.map g (Binding.map f x) := by
    cases x
    simp_all only [Binding.map, Function.comp_apply, Expr.comp_map]
  -- termination_by sizeOf x
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry

  @[simp] theorem Binding.mapArray_comp {α β γ : Type} (f : α → β) (g : β → γ) (arr : Array (Binding α)) : Binding.mapArray (g ∘ f) arr = Binding.mapArray g (Binding.mapArray f arr) := by
    simp only [Binding.mapArray]
    apply Array.ext
    · simp only [Array.size_map, Array.size_attach]
    · intro i hi₁ hi₂
      simp only [Array.getElem_map, Array.getElem_attach]
      apply Binding.comp_map
  -- termination_by sizeOf arr
  -- decreasing_by
  --   all_goals simp_wf
  --   all_goals try decreasing_trivial
  --   · sorry
  --   · sorry
end

instance : Functor Binder where map := Binder.map
instance : Functor Expr where map := Expr.map
instance : Functor CaseAlternative where map := CaseAlternative.map
instance : Functor CaseGuard where map := CaseGuard.map
instance : Functor Guard where map := Guard.map
instance : Functor Bind where map := Bind.map
instance : Functor Binding where map := Binding.map

instance : LawfulFunctor Binder where
  map_const := rfl
  id_map := Binder.id_map
  comp_map := Binder.comp_map

instance : LawfulFunctor Expr where
  map_const := rfl
  id_map := Expr.id_map
  comp_map := Expr.comp_map

instance : LawfulFunctor CaseAlternative where
  map_const := rfl
  id_map := CaseAlternative.id_map
  comp_map := CaseAlternative.comp_map

instance : LawfulFunctor CaseGuard where
  map_const := rfl
  id_map := CaseGuard.id_map
  comp_map := CaseGuard.comp_map

instance : LawfulFunctor Guard where
  map_const := rfl
  id_map := Guard.id_map
  comp_map := Guard.comp_map

instance : LawfulFunctor Bind where
  map_const := rfl
  id_map := Bind.id_map
  comp_map := Bind.comp_map

instance : LawfulFunctor Binding where
  map_const := rfl
  id_map := Binding.id_map
  comp_map := Binding.comp_map

structure ReExport where
  moduleName : ModuleName
  ident : Ident
deriving BEq, Ord, Hashable, Repr

structure Import (a : Type) where
  ann : a
  moduleName : ModuleName
deriving BEq, Hashable, Repr

namespace Import

@[always_inline, simp] def map {α β : Type} (f : α → β) (i : Import α) : Import β :=
  { i with ann := f i.ann }

@[inline_if_reduce, simp] def mapM {α β : Type} {m : Type → Type} [Applicative m] (f : α → m β) (i : Import α) : m (Import β) :=
  Import.mk <$> f i.ann <*> pure i.moduleName

@[simp] theorem id_map {α : Type} (i : Import α) : (i.map id) = i := rfl

@[simp] theorem comp_map {α β γ : Type} (f : α → β) (g : β → γ) (i : Import α) : (i.map (g ∘ f)) = (i.map f |>.map g) := rfl

@[simp] theorem map_id_fun {α : Type} : map (id : α → α) = id := by funext i; exact id_map i

@[simp] theorem map_comp_fun {α β γ : Type} (f : α → β) (g : β → γ) : map (g ∘ f) = map g ∘ map f := by funext i; exact comp_map f g i

@[simp] theorem sizeOf_ann [SizeOf α] (i : Import α) : sizeOf i.ann < sizeOf i := by
  cases i with | mk a m =>
  change sizeOf a < 1 + sizeOf a + sizeOf m
  omega

end Import

@[always_inline] instance : Functor Import where
  map := Import.map

instance : LawfulFunctor Import where
  map_const := rfl
  id_map := Import.id_map
  comp_map := Import.comp_map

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
deriving Hashable, Repr

namespace Module

@[simp] def map {α β : Type} (f : α → β) (m : Module α) : Module β :=
  { m with
    imports := m.imports.map (Import.map f),
    decls := Bind.mapArray f m.decls
  }

@[inline_if_reduce] def mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) (mod : Module α) : m (Module β) := do
  let imports ← mod.imports.mapM (Import.mapM f)
  let decls ← Bind.mapMArray f mod.decls
  pure { mod with imports := imports, decls := decls }

@[simp] theorem id_map {α : Type} (m : Module α) : (m.map id) = m := by
  cases m
  simp only [map, Array.map_id_fun, id_eq, Import.map_id_fun, Bind.mapArray_id]

@[simp] theorem comp_map {α β γ : Type} (f : α → β) (g : β → γ) (m : Module α) : (m.map (g ∘ f)) = (m.map f |>.map g) := by
  cases m
  simp only [map, Array.map_map, Import.map_comp_fun, Bind.mapArray_comp]

@[simp] theorem map_id_fun {α : Type} : map (id : α → α) = id := by funext m; exact id_map m

@[simp] theorem map_comp_fun {α β γ : Type} (f : α → β) (g : β → γ) : map (g ∘ f) = map g ∘ map f := by funext m; exact comp_map f g m

end Module

@[always_inline] instance : Functor Module where
  map := Module.map

instance : LawfulFunctor Module where
  map_const := rfl
  id_map := Module.id_map
  comp_map := Module.comp_map

def emptySpan : SourceSpan :=
  { path := "<internal>", start := { line := 0, column := 0 }, «end» := { line := 0, column := 0 } }

def emptyAnn : Ann :=
  { span := emptySpan, «meta» := none }

def exprAnn {a : Type} (e : Expr a) : a :=
  match e with
  | .ExprVar ann _ => ann
  | .ExprLit ann _ => ann
  | .ExprConstructor ann _ _ _ => ann
  | .ExprAccessor ann _ _ => ann
  | .ExprUpdate ann _ _ => ann
  | .ExprAbs ann _ _ => ann
  | .ExprApp ann _ _ => ann
  | .ExprCase ann _ _ => ann
  | .ExprLet ann _ _ => ann

def litChildren {a : Type} (l : Literal a) : Array a :=
  match l with
  | .LitArray as => as
  | .LitRecord ps => ps.map (·.value)
  | _ => #[]

def findProp {a : Type} (key : String) (props : Array (CoreProp a)) : Option a :=
  props.find? (fun p => p.key == key) |>.map (·.value)

def isPrimModule (m : ModuleName) : Bool :=
  let s := s!"{repr m}"
  s == "Prim" || s.startsWith "Prim."

end

end PurescriptBackendOptimizer.CoreFn
