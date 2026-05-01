import PureScript.Backend.Optimizer.CoreFn
import Lean.Data.Json

namespace PureScript.Backend.Optimizer.CoreFn.Json

open PureScript.Backend.Optimizer.CoreFn
open Lean

def decodeModule (_json : Json) : Except String (Module Ann) :=
  Except.error "Not implemented"

end PureScript.Backend.Optimizer.CoreFn.Json
