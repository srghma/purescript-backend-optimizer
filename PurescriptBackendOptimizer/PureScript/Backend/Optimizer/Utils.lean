module
namespace PureScript.Backend.Optimizer.Utils

def foldl1Array {a b : Type} (f : b -> a -> b) (g : a -> b) (as : Array a) : Option b :=
  match as.toList with
  | [] => none
  | h :: t => some (t.foldl f (g h))

def foldr1Array {a b : Type} (f : a -> b -> b) (g : a -> b) (as : Array a) : Option b :=
  match as.toList.reverse with
  | [] => none
  | h :: t => some (t.foldl (λ acc x => f x acc) (g h))

end PureScript.Backend.Optimizer.Utils
