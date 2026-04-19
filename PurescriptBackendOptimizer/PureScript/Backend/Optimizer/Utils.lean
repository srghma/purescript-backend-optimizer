namespace PureScript.Backend.Optimizer.Utils

def foldl1Array (f : a -> a -> a) (as : Array a) : Option a :=
  match as.toList with
  | [] => none
  | h :: t => some (t.foldl f h)

def foldr1Array (f : a -> a -> a) (as : Array a) : Option a :=
  match as.toList.reverse with
  | [] => none
  | h :: t => some (t.foldl (flip f) h)

end PureScript.Backend.Optimizer.Utils
