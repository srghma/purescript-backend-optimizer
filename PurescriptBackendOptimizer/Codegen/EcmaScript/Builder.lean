import Lean.Data.Json
import PurescriptBackendOptimizer.Builder
import PurescriptBackendOptimizer.CoreFn
import PurescriptBackendOptimizer.CoreFn.Json
import PurescriptBackendOptimizer.CoreFn.Sort
import PurescriptBackendOptimizer.Directives
import PurescriptBackendOptimizer.Directives.Defaults
import PurescriptBackendOptimizer.Semantics

namespace PurescriptBackendOptimizer.Codegen.EcmaScript.Builder

open PurescriptBackendOptimizer.Lean
open PurescriptBackendOptimizer.Builder
open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.CoreFn.Json
open PurescriptBackendOptimizer.CoreFn.Sort
open PurescriptBackendOptimizer.Directives
open PurescriptBackendOptimizer.Semantics

private partial def collectCoreFnPaths (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut paths := #[]
  for entry in (← dir.readDir) do
    if (← entry.path.isDir) then
      paths := paths ++ (← collectCoreFnPaths entry.path)
    else if entry.path.fileName == "corefn.json" then
      paths := paths.push entry.path
  pure paths

def readCoreFnModule (filePath : System.FilePath) : IO (Except (System.FilePath × String) (Module Ann)) := do
  let contents ← IO.FS.readFile filePath
  match Json.parse contents with
  | .error err => pure (.error (filePath, err))
  | .ok json =>
      match decodeModule decodeAnn json with
      | .ok mod => pure (.ok mod)
      | .error err => pure (.error (filePath, err))

def coreFnModulesFromOutput (dir : System.FilePath) : IO (Except (Array (System.FilePath × String)) (List (Module Ann))) := do
  let paths ← collectCoreFnPaths dir
  let mut errors := #[]
  let mut modules := #[]
  for path in paths do
    match ← readCoreFnModule path with
    | .ok mod => modules := modules.push mod
    | .error err => errors := errors.push err
  if errors.isEmpty then
    pure (.ok (sortModules modules))
  else
    pure (.error errors)

def externalDirectivesFromFile (filePath : System.FilePath) : IO InlineDirectiveMap := do
  let fileContent ← IO.FS.readFile filePath
  pure (parseDirectiveFile fileContent).directives

def defaultDirectiveMap : InlineDirectiveMap :=
  (parseDirectiveFile Directives.Defaults.defaultDirectives).directives

end Codegen.EcmaScript.Builder
