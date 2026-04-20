import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import Std.Data.TreeMap
import Std.Data.TreeSet

namespace PureScript.Backend.Optimizer.Analysis

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Syntax

inductive Complexity | Trivial | Deref | KnownSize | NonTrivial
  deriving BEq, Ord, Repr
instance : Inhabited Complexity := ⟨.Trivial⟩
instance : LE Complexity := ⟨fun a b => compare a b != .gt⟩
instance : Mul Complexity where mul a b := if (compare a b).isGE then a else b
instance : One Complexity where one := .Trivial

inductive Capture | CaptureNone | CaptureBranch | CaptureClosure
  deriving BEq, Ord, Repr
instance : Inhabited Capture := ⟨.CaptureNone⟩
instance : LE Capture := ⟨fun a b => compare a b != .gt⟩
instance : Mul Capture where mul a b := if (compare a b).isGE then a else b
instance : One Capture where one := .CaptureNone

structure Usage where
  total : Nat
  captured : Capture
  arities : Std.TreeSet Nat
  call : Nat
  access : Nat
  «case» : Nat
  update : Nat
  deriving Repr

instance : Inhabited Usage where default := {
  total := 0, captured := .CaptureNone, arities := ∅,
  call := 0, access := 0, «case» := 0, update := 0 }

instance : Mul Usage where
  mul u1 u2 := {
    total := u1.total + u2.total
    captured := u1.captured * u2.captured
    arities := u1.arities.union u2.arities
    call := u1.call + u2.call
    access := u1.access + u2.access
    «case» := u1.«case» + u2.«case»
    update := u1.update + u2.update
  }

instance : One Usage where
  one := { total := 0, captured := 1, arities := ∅, call := 0, access := 0, «case» := 0, update := 0 }

inductive ResultTerm | KnownNeutral | Unknown
  deriving BEq, Repr
instance : Inhabited ResultTerm := ⟨.KnownNeutral⟩
instance : Mul ResultTerm where
  mul a b := match a, b with | .Unknown, _ | _, .Unknown => .Unknown | _, _ => .KnownNeutral
instance : One ResultTerm where one := .KnownNeutral

structure BackendAnalysis : Type where
  usages : Std.TreeMap Level Usage
  size : Nat
  complexity : Complexity
  args : Array Usage
  rewrite : Bool
  deps : Std.TreeSet (Qualified Ident)
  result : ResultTerm
  externs : Bool
  deriving Repr

instance : Inhabited BackendAnalysis where default := {
  usages := ∅, size := 0, complexity := .Trivial, args := #[],
  rewrite := false, deps := ∅, result := .KnownNeutral, externs := false }

instance : Mul BackendAnalysis where
  mul a b := {
    usages := b.usages.foldl (fun m k v =>
      m.insert k (match m.get? k with | some v' => v' * v | none => v)) a.usages
    size := a.size + b.size
    complexity := a.complexity * b.complexity
    args := #[]
    rewrite := a.rewrite || b.rewrite
    deps := a.deps.union b.deps
    result := a.result * b.result
    externs := a.externs || b.externs
  }

instance : One BackendAnalysis where
  one := { usages := ∅, size := 0, complexity := 1, args := #[], rewrite := false,
           deps := ∅, result := 1, externs := false }

def bound (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.erase level }

def boundArg (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  let u := a.usages.get? level |>.getD (1 : Usage)
  { a with usages := a.usages.erase level, args := #[u] ++ a.args }

def withArgs (args : Array Usage) (a : BackendAnalysis) : BackendAnalysis := { a with args }
def withRewrite (a : BackendAnalysis) : BackendAnalysis := { a with rewrite := true }

def used (level : Level) : BackendAnalysis :=
  { (1 : BackendAnalysis) with
    usages := (∅ : Std.TreeMap Level Usage).insert level
      { (1 : Usage) with total := 1 } }

def accessed (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify level (fun u => { u with access := u.access + 1 }) }

def cased (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify level (fun u => { u with «case» := u.«case» + 1 }) }

def updated (level : Level) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify level (fun u => { u with update := u.update + 1 }) }

def usedDep (dep : Qualified Ident) (a : BackendAnalysis) : BackendAnalysis :=
  { a with deps := a.deps.insert dep }

def bump (a : BackendAnalysis) : BackendAnalysis := { a with size := a.size + 1 }

def complex (c : Complexity) (a : BackendAnalysis) : BackendAnalysis :=
  { a with complexity := a.complexity * c }

def capture (cap : Capture) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.map (fun _ u => { u with captured := cap }) }

def callArity (lvl : Level) (arity : Nat) (a : BackendAnalysis) : BackendAnalysis :=
  { a with usages := a.usages.modify lvl (fun u =>
    { u with arities := u.arities.insert arity, call := u.call + 1 }) }

def withResult (r : ResultTerm) (a : BackendAnalysis) : BackendAnalysis := { a with result := r }
def externsMark (a : BackendAnalysis) : BackendAnalysis := { a with externs := true }

class HasAnalysis (a : Type) where
  analysisOf : a -> BackendAnalysis

def resultOf [HasAnalysis a] (x : a) : ResultTerm := (HasAnalysis.analysisOf x).result

end PureScript.Backend.Optimizer.Analysis
