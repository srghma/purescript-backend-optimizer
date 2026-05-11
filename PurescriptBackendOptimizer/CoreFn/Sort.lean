module
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptLanguageCstParser.Types.PType.FromToJson
public import NonEmpty.String
import Std.Data.TreeMap
import Std.Data.TreeSet

namespace PurescriptBackendOptimizer.CoreFn.Json

open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open PurescriptBackendOptimizer.CoreFn
open NonEmpty.String

namespace PurescriptBackendOptimizer.CoreFn.Sort

open PurescriptBackendOptimizer.CoreFn

private inductive StackEntry (a : Type) where
  | Emit (mod : Module a)
  | Visit (name : ModuleName)

partial def runSort (modIndex : Std.TreeMap ModuleName (Bool × Module a))
    (stk : List (StackEntry a))
    (acc : List (Module a)) : List (Module a) :=
  match stk with
  | [] => acc.reverse
  | .Emit mod :: rest => runSort modIndex rest (mod :: acc)
  | .Visit name :: rest =>
    match modIndex.get? name with
    | some (false, mod) =>
      let modIndex' := modIndex.insert name (true, mod)
      let importEntries : List (StackEntry a) :=
        mod.imports.foldr (fun imp acc' => .Visit imp.moduleName :: acc') []
      runSort modIndex' (importEntries ++ (.Emit mod :: rest)) acc
    | _ => runSort modIndex rest acc

def sortModules (modules : Array (Module a)) : List (Module a) :=
  let modIndex := modules.foldl (fun m mod => m.insert mod.name (false, mod))
    (∅ : Std.TreeMap ModuleName (Bool × Module a))
  let stk := modules.foldr (fun mod s => .Visit mod.name :: s) ([] : List (StackEntry a))
  runSort modIndex stk []

-- Pull represents incremental module loading state.
-- The original PureScript version encoded state as a closure (Module a -> Pull a),
-- but in Lean we represent the state explicitly to avoid recursive function types.
structure Pull (a : Type) where
  index : Std.TreeMap ModuleName (Bool × Module a)
  needed : Std.TreeSet ModuleName

def emptyPull : Pull a :=
  { index := ∅, needed := ∅ }

def resumePull (p : Pull a) (mod : Module a) : Pull a :=
  let index' := p.index.insert mod.name (false, mod)
  let needed' : Std.TreeSet ModuleName :=
    mod.imports.foldl (fun s imp =>
      if !index'.contains imp.moduleName && !isPrimModule imp.moduleName
      then s.insert imp.moduleName else s)
      (p.needed.erase mod.name)
  { index := index', needed := needed' }

def pullResult (p : Pull a) : Sum (Std.TreeSet ModuleName) (List (Module a)) :=
  if p.needed.isEmpty then
    let stk := p.index.foldl (fun s k _ => .Visit k :: s) ([] : List (StackEntry a))
    .inr (runSort p.index stk [])
  else
    .inl p.needed

end CoreFn.Sort
