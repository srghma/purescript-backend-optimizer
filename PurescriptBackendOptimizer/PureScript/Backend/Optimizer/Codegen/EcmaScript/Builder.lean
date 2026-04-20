import Lean.Data.Json
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Builder
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn.Json
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn.Sort
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Directives
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Directives.Defaults
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Builder

open Lean
open PureScript.Backend.Optimizer.Builder
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.CoreFn.Json
open PureScript.Backend.Optimizer.CoreFn.Sort
open PureScript.Backend.Optimizer.Directives
open PureScript.Backend.Optimizer.Semantics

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
  (parseDirectiveFile PureScript.Backend.Optimizer.Directives.Defaults.defaultDirectives).directives

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Builder
