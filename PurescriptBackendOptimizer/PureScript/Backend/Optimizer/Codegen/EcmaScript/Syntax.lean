import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Common
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import Lean.Data.Format
import Std.Data.HashSet

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Common

inductive EsIdent
  | Embedded (ident : Ident) (suffix : String)
  | Generated (ident : String)
deriving BEq, Ord, Repr, Inhabited

inductive EsBindingPattern
  | EsBindingIdent (ident : EsIdent)
deriving BEq, Repr

inductive EsBinaryOp
  | EsOr
  | EsAnd
  | EsLessThan
  | EsLessThanEqual
  | EsGreaterThan
  | EsGreaterThanEqual
  | EsAdd
  | EsSubtract
  | EsDivide
  | EsMultiply
  | EsBitAnd
  | EsBitOr
  | EsBitShiftLeft
  | EsBitShitRight
  | EsBitXor
  | EsZeroFillShiftRight
  | EsEquals
  | EsNotEquals
deriving BEq, Repr

inductive EsUnaryOp
  | EsNot
  | EsNegate
  | EsBitNegate
  | EsDelete
deriving BEq, Repr

inductive EsPrec
  | EsPrecStatement
  | EsPrecControl
  | EsPrecArrow
  | EsPrecAssign
  | EsPrecBinary (precedence : Nat)
  | EsPrecPrefix
  | EsPrecCall
  | EsPrecAtom
deriving BEq, Ord, Repr

structure EsAnalysis where
  deps : Std.HashSet ModuleName
  runtime : Bool
  pure : Bool
  size : Nat
deriving Repr

instance : Inhabited EsAnalysis := ⟨{ deps := ∅, runtime := false, pure := true, size := 0 }⟩

mutual
  inductive EsExpr where
    | mk (analysis : EsAnalysis) (syn : EsSyntax)
  deriving Repr

  inductive EsArrayElement where
    | EsArrayValue (value : EsExpr)
    | EsArraySpread (value : EsExpr)
  deriving Repr

  inductive EsObjectElement where
    | EsObjectPun (ident : EsIdent)
    | EsObjectField (field : String) (value : EsExpr)
    | EsObjectSpread (value : EsExpr)
  deriving Repr, Inhabited

  inductive EsRuntimeOp where
    | EsBinding (expr : EsExpr)
    | EsRange (start : EsExpr) (stop : EsExpr)
    | EsFail
    | EsIntDiv (lhs : EsExpr) (rhs : EsExpr)
  deriving Repr

  inductive EsSyntax where
    | EsString (value : String)
    | EsNumber (value : Float)
    | EsInt (value : Int)
    | EsBoolean (value : Bool)
    | EsArray (elements : Array EsArrayElement)
    | EsObject (elements : Array EsObjectElement)
    | EsAccess (expr : EsExpr) (prop : String)
    | EsIndex (expr : EsExpr) (index : EsExpr)
    | EsIdent (ident : Qualified EsIdent)
    | EsRuntime (op : EsRuntimeOp)
    | EsCall (fn : EsExpr) (args : Array EsArrayElement)
    | EsTernary (cond : EsExpr) (yes : EsExpr) (no : EsExpr)
    | EsBinary (op : EsBinaryOp) (lhs : EsExpr) (rhs : EsExpr)
    | EsUnary (op : EsUnaryOp) (arg : EsExpr)
    | EsAssign (lhs : EsExpr) (rhs : EsExpr)
    | EsArrowFunction (args : Array EsIdent) (body : Array EsExpr)
    | EsCommentTrailing (expr : EsExpr) (comment : String)
    | EsConst (bindings : Array (EsBindingPattern × EsExpr))
    | EsLet (bindings : Array (EsIdent × Option EsExpr))
    | EsIfElse (cond : EsExpr) (yes : Array EsExpr) (no : Array EsExpr)
    | EsWhile (cond : EsExpr) (body : Array EsExpr)
    | EsForOf (binder : EsBindingPattern) (iter : EsExpr) (body : Array EsExpr)
    | EsReturn (expr : Option EsExpr)
    | EsContinue
    | EsUndefined
  deriving Repr
end

inductive EsModuleStatement
  | EsImport (idents : Array EsIdent) (path : String)
  | EsImportAllAs (ident : EsIdent) (path : String)
  | EsExport (idents : Array EsIdent) (path : Option String)
  | EsExportAllFrom (path : String)
  | EsStatement (stmt : EsExpr)
deriving Repr

instance : Inhabited EsExpr := ⟨.mk default .EsUndefined⟩
instance : Inhabited EsArrayElement := ⟨.EsArrayValue default⟩
instance : Inhabited EsObjectElement := ⟨.EsObjectPun default⟩

def esAnalysisOf : EsExpr → EsAnalysis
  | EsExpr.mk analysis _ => analysis

class HasSyntax (α : Type) where
  syntaxOf : α → EsSyntax

instance : HasSyntax EsExpr where
  syntaxOf
    | EsExpr.mk _ syn => syn

def build (syn : EsSyntax) : EsExpr :=
  let deps :=
    match syn with
    | EsSyntax.EsIdent { moduleName := some mn, .. } => (∅ : Std.HashSet ModuleName).insert mn
    | _ => ∅
  let runtime :=
    match syn with
    | EsSyntax.EsRuntime _ => true
    | _ => false
  let pure :=
    match syn with
    | EsSyntax.EsAccess _ _ | EsSyntax.EsIndex _ _ | EsSyntax.EsBinary _ _ _ | EsSyntax.EsUnary _ _ | EsSyntax.EsAssign _ _ => false
    | _ => true
  EsExpr.mk { deps, runtime, pure, size := 1 } syn

def printIdentStringEscape (escape : String → String) : EsIdent → String
  | .Embedded ident "" => escape ident.name
  | .Embedded ident suffix => escape ident.name ++ "$" ++ suffix
  | .Generated ident => ident

def printIdentString : EsIdent → String :=
  printIdentStringEscape esEscapeIdent

private def printIdentQualifiedString : EsIdent → String :=
  printIdentStringEscape esEscapeSpecial

class ToEsIdent (α : Type) where
  toEsIdent : α → EsIdent
  toEsIdentWith : String → α → EsIdent

instance : ToEsIdent ModuleName where
  toEsIdent modName := .Embedded { name := modName.name } ""
  toEsIdentWith suffix modName := .Embedded { name := modName.name } suffix

instance : ToEsIdent Ident where
  toEsIdent ident := .Embedded ident ""
  toEsIdentWith suffix ident := .Embedded ident suffix

instance : ToEsIdent EsIdent where
  toEsIdent ident := ident
  toEsIdentWith suffix
    | .Embedded ident "" => .Embedded ident suffix
    | .Embedded ident prev => .Embedded ident (prev ++ "$" ++ suffix)
    | .Generated ident => .Generated (ident ++ "$" ++ suffix)

structure PrintOptions where
  pureAnns : Bool
  selfModule : Option ModuleName

def defaultPrintOptions : PrintOptions := { pureAnns := true, selfModule := none }

private def joinComma (xs : List Std.Format) : Std.Format :=
  Std.Format.joinSep xs (Std.Format.text ", ")

private def joinLines (xs : List Std.Format) : Std.Format :=
  Std.Format.joinSep xs Std.Format.line

private def formatOptions : Lean.Options :=
  (Lean.Options.empty.insert `format.indent (.ofNat 2)).insert `format.width (.ofNat 120)

def renderFormat (doc : Std.Format) : String :=
  Std.Format.pretty' doc formatOptions

private def textDoc (s : String) : Std.Format :=
  Std.Format.text s

private def joinLineDocs (xs : List Std.Format) : Std.Format :=
  Std.Format.joinSep xs Std.Format.line

private def printBindingPattern : EsBindingPattern → String
  | .EsBindingIdent ident => printIdentString ident

private def printBinaryOp : EsBinaryOp → String
  | .EsOr => "||"
  | .EsAnd => "&&"
  | .EsLessThan => "<"
  | .EsLessThanEqual => "<="
  | .EsGreaterThan => ">"
  | .EsGreaterThanEqual => ">="
  | .EsAdd => "+"
  | .EsSubtract => "-"
  | .EsDivide => "/"
  | .EsMultiply => "*"
  | .EsBitAnd => "&"
  | .EsBitOr => "|"
  | .EsBitShiftLeft => "<<"
  | .EsBitShitRight => ">>"
  | .EsBitXor => "^"
  | .EsZeroFillShiftRight => ">>>"
  | .EsEquals => "==="
  | .EsNotEquals => "!=="

private def printUnaryOp : EsUnaryOp → String
  | .EsNot => "!"
  | .EsNegate => "-"
  | .EsBitNegate => "~"
  | .EsDelete => "delete "

mutual
  private partial def blockDoc (opts : PrintOptions) (body : Array EsExpr) : Std.Format :=
    if body.isEmpty then
      textDoc "{ }"
    else
      textDoc "{"
        ++ Std.Format.line
        ++ Std.Format.nest 2 (joinLineDocs (body.toList.map fun stmt => printStatement opts stmt))
        ++ Std.Format.line
        ++ textDoc "}"

  partial def print (opts : PrintOptions) : EsSyntax → Std.Format
    | EsSyntax.EsString value => textDoc (esEscapeString value)
    | EsSyntax.EsNumber value => textDoc (toString value)
    | EsSyntax.EsInt value => textDoc (toString value)
    | EsSyntax.EsBoolean true => textDoc "true"
    | EsSyntax.EsBoolean false => textDoc "false"
    | EsSyntax.EsArray elements =>
        textDoc "[" ++ joinComma (elements.toList.map fun e =>
          match e with
          | .EsArrayValue value => print opts (HasSyntax.syntaxOf value)
          | .EsArraySpread value => textDoc "..." ++ print opts (HasSyntax.syntaxOf value)) ++ textDoc "]"
    | EsSyntax.EsObject elements =>
        textDoc "{" ++ joinComma (elements.toList.map fun e =>
          match e with
          | .EsObjectPun ident => textDoc (printIdentString ident)
          | .EsObjectField field value => textDoc ((esEscapeProp field).getD field ++ ": ") ++ print opts (HasSyntax.syntaxOf value)
          | .EsObjectSpread value => textDoc "..." ++ print opts (HasSyntax.syntaxOf value)) ++ textDoc "}"
    | EsSyntax.EsAccess expr prop => print opts (HasSyntax.syntaxOf expr) ++ textDoc "." ++ textDoc (esEscapeSpecial prop)
    | EsSyntax.EsIndex expr index => print opts (HasSyntax.syntaxOf expr) ++ textDoc "[" ++ print opts (HasSyntax.syntaxOf index) ++ textDoc "]"
    | EsSyntax.EsIdent qual =>
        match qual.moduleName with
        | some mn =>
            match opts.selfModule with
            | some selfMn =>
                if mn == selfMn then
                  textDoc (printIdentString qual.value)
                else
                  textDoc (esModuleName mn ++ ".") ++ textDoc (printIdentQualifiedString qual.value)
            | none => textDoc (esModuleName mn ++ ".") ++ textDoc (printIdentQualifiedString qual.value)
        | none => textDoc (printIdentString qual.value)
    | EsSyntax.EsRuntime (EsRuntimeOp.EsBinding expr) => textDoc "$runtime.binding(" ++ print opts (HasSyntax.syntaxOf expr) ++ textDoc ")"
    | EsSyntax.EsRuntime (EsRuntimeOp.EsRange start stop) => textDoc "$runtime.range(" ++ print opts (HasSyntax.syntaxOf start) ++ textDoc ", " ++ print opts (HasSyntax.syntaxOf stop) ++ textDoc ")"
    | EsSyntax.EsRuntime EsRuntimeOp.EsFail => textDoc "$runtime.fail()"
    | EsSyntax.EsRuntime (EsRuntimeOp.EsIntDiv lhs rhs) => textDoc "$runtime.intDiv(" ++ print opts (HasSyntax.syntaxOf lhs) ++ textDoc ", " ++ print opts (HasSyntax.syntaxOf rhs) ++ textDoc ")"
    | EsSyntax.EsCall fn args =>
        print opts (HasSyntax.syntaxOf fn) ++ textDoc "(" ++
          joinComma (args.toList.map fun e =>
            match e with
            | .EsArrayValue value => print opts (HasSyntax.syntaxOf value)
            | .EsArraySpread value => textDoc "..." ++ print opts (HasSyntax.syntaxOf value)) ++ textDoc ")"
    | EsSyntax.EsTernary cond yes no => print opts (HasSyntax.syntaxOf cond) ++ textDoc " ? " ++ print opts (HasSyntax.syntaxOf yes) ++ textDoc " : " ++ print opts (HasSyntax.syntaxOf no)
    | EsSyntax.EsBinary op lhs rhs => print opts (HasSyntax.syntaxOf lhs) ++ textDoc " " ++ textDoc (printBinaryOp op) ++ textDoc " " ++ print opts (HasSyntax.syntaxOf rhs)
    | EsSyntax.EsUnary op arg => textDoc (printUnaryOp op) ++ print opts (HasSyntax.syntaxOf arg)
    | EsSyntax.EsAssign lhs rhs => print opts (HasSyntax.syntaxOf lhs) ++ textDoc " = " ++ print opts (HasSyntax.syntaxOf rhs)
    | EsSyntax.EsArrowFunction args body =>
        let argsStr :=
          match args.toList.map printIdentString with
          | [arg] => textDoc arg
          | many => textDoc "(" ++ joinComma (many.map textDoc) ++ textDoc ")"
        match body with
        | #[bodyExpr] =>
            match HasSyntax.syntaxOf bodyExpr with
            | .EsReturn (.some value) => argsStr ++ textDoc " => " ++ print opts (HasSyntax.syntaxOf value)
            | _ => argsStr ++ textDoc " => " ++ blockDoc opts body
        | _ => argsStr ++ textDoc " => " ++ blockDoc opts body
    | EsSyntax.EsCommentTrailing expr comment => print opts (HasSyntax.syntaxOf expr) ++ textDoc (" /* " ++ comment ++ " */")
    | EsSyntax.EsConst bindings => textDoc "const " ++ joinComma (bindings.toList.map fun (lhs, rhs) => textDoc (printBindingPattern lhs ++ " = ") ++ print opts (HasSyntax.syntaxOf rhs))
    | EsSyntax.EsLet bindings => textDoc "let " ++ joinComma (bindings.toList.map fun (lhs, rhs) => match rhs with | some value => textDoc (printIdentString lhs ++ " = ") ++ print opts (HasSyntax.syntaxOf value) | none => textDoc (printIdentString lhs))
    | EsSyntax.EsIfElse cond yes no =>
          textDoc ("if (" ) ++ print opts (HasSyntax.syntaxOf cond) ++ textDoc ") "
            ++ blockDoc opts yes
            ++
            if no.isEmpty then
              Std.Format.nil
            else
              textDoc " else " ++ blockDoc opts no
    | EsSyntax.EsWhile cond body =>
        textDoc ("while (" ) ++ print opts (HasSyntax.syntaxOf cond) ++ textDoc ") " ++ blockDoc opts body
    | EsSyntax.EsForOf binder iter body =>
          textDoc ("for (const " ++ printBindingPattern binder ++ " of ") ++ print opts (HasSyntax.syntaxOf iter) ++ textDoc ") "
            ++ blockDoc opts body
    | EsSyntax.EsReturn expr =>
        match expr with
        | some value => textDoc "return " ++ print opts (HasSyntax.syntaxOf value)
        | none => textDoc "return"
    | EsSyntax.EsContinue => textDoc "continue"
    | EsSyntax.EsUndefined => textDoc "undefined"

  partial def printStatement (opts : PrintOptions) (expr : EsExpr) : Std.Format :=
    match HasSyntax.syntaxOf expr with
    | EsSyntax.EsIfElse _ _ _ | EsSyntax.EsWhile _ _ | EsSyntax.EsForOf _ _ _ => print opts (HasSyntax.syntaxOf expr)
    | _ => print opts (HasSyntax.syntaxOf expr) ++ textDoc ";"
end

def printModuleStatement (opts : PrintOptions) : EsModuleStatement → Std.Format
  | EsModuleStatement.EsImport idents path => textDoc "import {" ++ joinComma (idents.toList.map (textDoc ∘ printIdentString)) ++ textDoc "} from " ++ textDoc (esEscapeString path ++ ";")
  | EsModuleStatement.EsImportAllAs ident path => textDoc "import * as " ++ textDoc (printIdentString ident) ++ textDoc " from " ++ textDoc (esEscapeString path ++ ";")
  | EsModuleStatement.EsExport idents path =>
      textDoc "export {" ++ joinComma (idents.toList.map (textDoc ∘ printIdentString)) ++ textDoc "}" ++
        match path with
        | some p => textDoc (" from " ++ esEscapeString p ++ ";")
        | none => textDoc ";"
  | EsModuleStatement.EsExportAllFrom path => textDoc ("export * from " ++ esEscapeString path ++ ";")
  | EsModuleStatement.EsStatement stmt => printStatement opts stmt

def esArrowFunction (args : Array EsIdent) (body : Array EsExpr) : EsExpr :=
  build (EsSyntax.EsArrowFunction args body)

def esCurriedFunction (args : Array EsIdent) (body : Array EsExpr) : EsExpr :=
  match args.back? with
  | none => esArrowFunction #[] body
  | some last =>
      let init := args.extract 0 (args.size - 1)
      init.foldr (fun arg acc => esArrowFunction #[arg] #[build (EsSyntax.EsReturn (some acc))]) (esArrowFunction #[last] body)

def esBinding (ident : EsIdent) (expr : EsExpr) : EsExpr :=
  build (EsSyntax.EsConst #[(EsBindingPattern.EsBindingIdent ident, expr)])

def esLazyBinding (expr : EsExpr) : EsExpr :=
  build (EsSyntax.EsRuntime (EsRuntimeOp.EsBinding (esArrowFunction #[] #[build (EsSyntax.EsReturn (some expr))])))

def esAssignIdent (ident : EsIdent) (expr : EsExpr) : EsExpr :=
  build (EsSyntax.EsAssign (build (EsSyntax.EsIdent { moduleName := none, value := ident })) expr)

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
