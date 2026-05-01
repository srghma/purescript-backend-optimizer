import PureScript.Backend.Optimizer.CoreFn
import PureScript.Backend.Optimizer.CoreFn.Json
import PureScript.Backend.Optimizer.Convert
import PureScript.Backend.Optimizer.Codegen.EcmaScript
import PureScript.TestRunner
import Lean.Data.Json
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.CoreFn.Json
open PureScript.Backend.Optimizer.Convert
open PureScript.Backend.Optimizer.Codegen.EcmaScript
open PureScript.TestRunner
open Lean
def main (args : List String) : IO Unit := do match args with | "test" :: jsonPath :: _ => runSnapshotTest jsonPath | _ => IO.println "purs-backend-es (Lean port)"; IO.println "Usage: purs-backend-es test <corefn.json>"
