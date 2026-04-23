import Init.Data.Format.Basic
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Convert
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics

namespace PureScript.Backend.Optimizer.Tracer.Printer

open PureScript.Backend.Optimizer.Convert
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open Std

def printIdent (ident : Ident) : String :=
  ident.name

def printQualifiedIdent (qual : Qualified Ident) : String :=
  match qual.moduleName with
  | some modName => s!"{modName.name}.{qual.value.name}"
  | none => qual.value.name

def printBackendExpr (_ : BackendExpr) : Format :=
  Format.text "<backend-expr>"

def printSteps (qual : Qualified Ident) (steps : Array BackendExpr) : Format :=
  let header := Format.text (printQualifiedIdent qual)
  let rec loop (idx : Nat) (rest : List BackendExpr) : Format :=
    match rest with
    | [] => Format.nil
    | step :: tail =>
        Format.line ++ Format.text s!"Step {idx + 1}" ++ Format.line ++ printBackendExpr step ++ loop (idx + 1) tail
  let body := loop 0 steps.toList
  header ++ body

def printModuleSteps (modName : ModuleName) (steps : OptimizationSteps) : Format :=
  steps.foldl
    (fun acc (qual, exprs) =>
      if acc.isNil then
        Format.text modName.name ++ Format.line ++ printSteps qual exprs
      else
        acc ++ Format.line ++ Format.line ++ printSteps qual exprs)
    Format.nil

end PureScript.Backend.Optimizer.Tracer.Printer
