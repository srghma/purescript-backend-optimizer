import PureScript.Backend.Optimizer.CoreFn
import PureScript.Backend.Optimizer.Semantics
import PureScript.Backend.Optimizer.Analysis
import PureScript.Backend.Optimizer.Syntax

namespace PureScript.Backend.Optimizer.Convert

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Analysis
open PureScript.Backend.Optimizer.Syntax

structure BackendBindingGroup (a b : Type) where
  recursive : Bool
  bindings : Array (a × b)
  deriving Repr

structure BackendModule where
  name : ModuleName
  comments : Array Comment
  dataTypes : Array (ProperName × DataTypeMeta)
  bindings : Array (BackendBindingGroup CoreFn.Ident BackendExpr)
  reExports : Array ReExport
  «foreign» : Array CoreFn.Ident
  directives : Array (EvalRef × InlineDirective)
  deriving Repr

partial def exprToBackend {a : Type} (e : Expr a) : BackendExpr :=
  match e with
  | .ExprVar _ name => .ExprSyntax Inhabited.default (.Var name)
  | .ExprLit _ lit => .ExprSyntax Inhabited.default (.Lit (Literal.map exprToBackend lit))
  | .ExprApp _ f x => .ExprSyntax Inhabited.default (.App (exprToBackend f) #[exprToBackend x])
  | .ExprAbs _ arg body => .ExprSyntax Inhabited.default (.Abs #[(some arg, Level.mk (0 : Int))] (exprToBackend body))
  | _ => .ExprSyntax Inhabited.default .PrimUndefined

def bindToBackendFixed {a : Type} : CoreFn.Bind a → BackendBindingGroup CoreFn.Ident BackendExpr
  | .NonRec (.mk _ ident expr) => { recursive := false, bindings := #[(ident, exprToBackend expr)] }
  | .Rec bs => { recursive := true, bindings := bs.map (fun (.mk _ ident expr) => (ident, exprToBackend expr)) }

def toBackendModule {a : Type} (m : Module a) : BackendModule :=
  { name := m.name
  , comments := m.comments
  , dataTypes := #[]
  , bindings := m.decls.map bindToBackendFixed
  , reExports := m.reExports
  , «foreign» := m.«foreign»
  , directives := #[]
  }

end PureScript.Backend.Optimizer.Convert
