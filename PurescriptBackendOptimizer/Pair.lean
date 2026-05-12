module
@[expose] public section
structure Pair (a : Type) where
  fst : a
  snd : a
deriving BEq, Hashable, Repr, Inhabited

namespace Pair

def mapM [Monad m] (f : α → m β) (p : Pair α) : m (Pair β) :=
  Pair.mk <$> f p.fst <*> f p.snd

def map (f : α → β) (p : Pair α) : Pair β :=
  Id.run (p.mapM (fun a => pure (f a)))

def foldMap (op : ω → ω → ω) (f : α → ω) (p : Pair α) : ω :=
  op (f p.fst) (f p.snd)

def foldl (f : β → α → β) (init : β) (p : Pair α) : β :=
  f (f init p.fst) p.snd

def foldr (f : α → β → β) (init : β) (p : Pair α) : β :=
  f p.fst (f p.snd init)

end Pair

instance : Functor Pair where
  map := Pair.map
