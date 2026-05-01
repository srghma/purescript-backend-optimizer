import PureScript.Backend.Optimizer.CoreFn
import PureScript.Backend.Optimizer.Syntax

namespace PureScript.Backend.Optimizer.Analysis

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Syntax

inductive Complexity
  | Trivial
  | Deref
  | KnownSize
  | NonTrivial
  deriving BEq, Ord, Repr

def combineComplexity (a b : Complexity) : Complexity :=
  match a, b with
  | .NonTrivial, _ => .NonTrivial
  | _, .NonTrivial => .NonTrivial
  | .KnownSize, _ => .KnownSize
  | _, .KnownSize => .KnownSize
  | .Deref, _ => .Deref
  | _, .Deref => .Deref
  | .Trivial, .Trivial => .Trivial

inductive Capture
  | CaptureNone
  | CaptureBranch
  | CaptureClosure
  deriving BEq, Ord, Repr

def combineCapture (a b : Capture) : Capture :=
  match a, b with
  | .CaptureClosure, _ => .CaptureClosure
  | _, .CaptureClosure => .CaptureClosure
  | .CaptureBranch, _ => .CaptureBranch
  | _, .CaptureBranch => .CaptureBranch
  | .CaptureNone, .CaptureNone => .CaptureNone

structure Usage where
  total : Nat
  captured : Capture
  call : Nat
  access : Nat
  «case» : Nat
  update : Nat
  deriving Repr

instance : Inhabited Usage where
  default := { total := 0, captured := .CaptureNone, call := 0, access := 0, «case» := 0, update := 0 }

def combineUsage (u1 u2 : Usage) : Usage :=
  { total := u1.total + u2.total
  , captured := combineCapture u1.captured u2.captured
  , call := u1.call + u2.call
  , access := u1.access + u2.access
  , «case» := u1.«case» + u2.«case»
  , update := u1.update + u2.update
  }

inductive ResultTerm
  | KnownNeutral
  | Unknown
  deriving BEq, Ord, Repr

def combineResultTerm (a b : ResultTerm) : ResultTerm :=
  match a, b with
  | .Unknown, _ => .Unknown
  | _, .Unknown => .Unknown
  | .KnownNeutral, .KnownNeutral => .KnownNeutral

structure BackendAnalysis where
  size : Nat
  complexity : Complexity
  args : Array Usage
  rewrite : Bool
  result : ResultTerm
  externs : Bool
  deriving Repr

instance : Inhabited BackendAnalysis where
  default := { size := 0, complexity := .Trivial, args := #[], rewrite := false, result := .KnownNeutral, externs := false }

def combineAnalysis (a b : BackendAnalysis) : BackendAnalysis :=
  { size := a.size + b.size
  , complexity := combineComplexity a.complexity b.complexity
  , args := #[]
  , rewrite := a.rewrite || b.rewrite
  , result := combineResultTerm a.result b.result
  , externs := a.externs || b.externs
  }

class HasAnalysis (a : Type) where
  analysisOf : a → BackendAnalysis

def resultOf [HasAnalysis a] (x : a) : ResultTerm :=
  (HasAnalysis.analysisOf x).result

end PureScript.Backend.Optimizer.Analysis
