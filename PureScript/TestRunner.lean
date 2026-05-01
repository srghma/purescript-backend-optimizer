import PureScript.Backend.Optimizer.CoreFn
import PureScript.Backend.Optimizer.CoreFn.Json
import Lean.Data.Json

namespace PureScript.TestRunner

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.CoreFn.Json
open Lean

instance : ToString ModuleName where
  toString mn := mn.name

def runSnapshotTest (jsonPath : String) : IO Unit := do
  let content ← IO.FS.readFile jsonPath
  match Json.parse content with
  | Except.error err => IO.println s!"Failed to parse JSON: {err}"
  | Except.ok json =>
    match decodeModule json with
    | Except.error err => IO.println s!"Failed to decode CoreFn: {err}"
    | Except.ok m =>
      IO.println s!"Successfully decoded module: {m.name}"

end PureScript.TestRunner
