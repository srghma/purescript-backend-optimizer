module

public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptLanguageCstParser.Types.PType.FromToJson
public import NonEmpty.String
import Lean.Data.Json
import Lean.Data.Json.FromToJson

namespace PurescriptBackendOptimizer.CoreFn.Json

open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open PurescriptBackendOptimizer.CoreFn
open Lean (Json FromJson fromJson?)
open NonEmpty.String

-- deriving instance Lean.FromJson for PurescriptLanguageCstParser.Types.Ident
-- deriving instance Lean.FromJson for PurescriptLanguageCstParser.Types.ModuleName

def decodeSourcePos (j : Json) : Except String SourcePos := do
  let arr ← j.getArr?
  if arr.size == 2 then
    let line ← arr[0]!.getNat?
    let column ← arr[1]!.getNat?
    pure { line := line.toUSize, column := column.toUSize }
  else
    throw "TypeMismatch SourcePos"

def decodeSourceSpan (path : String) (j : Json) : Except String SourceSpan := do
  let start ← decodeSourcePos (← j.getObjVal? "start")
  let «end» ← decodeSourcePos (← j.getObjVal? "end")
  pure { path := path, start := start, «end» := «end» }

instance : FromJson ConstructorType where
  fromJson?
    | Json.str "ProductType" => pure .ProductType
    | Json.str "SumType" => pure .SumType
    | _ => throw "TypeMismatch ConstructorType"

instance : FromJson ProperName where
  fromJson? j := do
    let str ← j.getStr?
    match NonEmptyString.fromString? str with
    | some n => pure n
    | none => throw "TypeMismatch ProperName (empty string)"

instance {a} [FromJson a] : FromJson (Qualified a) where
  fromJson? j := do
    let moduleName ← match j.getObjVal? "moduleName" with
      | .ok m => if m.isNull then pure none else some <$> fromJson? m
      | .error _ => pure none
    let identifier ← j.getObjValAs? a "identifier"
    pure { moduleName, value := identifier }

instance : FromJson Meta where
  fromJson? j := do
    let typ ← j.getObjValAs? String "metaType"
    match typ with
    | "IsConstructor" =>
      let ct ← j.getObjValAs? ConstructorType "constructorType"
      let is ← j.getObjValAs? (Array Ident) "identifiers"
      pure <| .IsConstructor ct is
    | "IsNewtype" => pure .IsNewtype
    | "IsTypeClassConstructor" => pure .IsTypeClassConstructor
    | "IsForeign" => pure .IsForeign
    | "IsWhere" => pure .IsWhere
    | "IsSyntheticApp" => pure .IsSyntheticApp
    | _ => throw s!"TypeMismatch Meta: {typ}"

def decodeAnn (_path : String) (j : Json) : Except String Ann := do
  let meta_ ← match j.getObjVal? "meta" with
    | .ok m => if m.isNull then pure none else some <$> fromJson? m
    | .error _ => pure none
  pure { span := emptySpan, «meta» := meta_ }

def decodeStringLiteral (j : Json) : Except String String :=
  match j.getStr? with
  | .ok s => pure s
  | .error _ => do
    let arr ← j.getArr?
    let mut str := ""
    for v in arr do
      let cp ← v.getNat?
      str := str.push (Char.ofNat cp)
    pure str

def decodeCoreProp {α : Type} (decA : Json → Except String α) (j : Json) : Except String (CoreProp α) := do
  let arr ← j.getArr?
  if arr.size == 2 then
    let key ← arr[0]!.getStr?
    let value ← decA arr[1]!
    pure { key, value }
  else
    throw "TypeMismatch Tuple for CoreProp"

def decodeLiteral {α : Type} (decA : Json → Except String α) (j : Json) : Except String (Literal α) := do
  let typ ← j.getObjValAs? String "literalType"
  match typ with
  | "IntLiteral" =>
    let val ← j.getObjValAs? Int "value"
    pure <| .LitInt val
  | "NumberLiteral" =>
    let val ← j.getObjValAs? Float "value"
    pure <| .LitNumber val
  | "StringLiteral" =>
    let val ← j.getObjVal? "value"
    let str ← decodeStringLiteral val
    pure <| .LitString str
  | "CharLiteral" =>
    let str ← j.getObjValAs? String "value"
    match str.toList with
    | [c] => pure <| .LitChar c
    | _ => throw "TypeMismatch Char"
  | "BooleanLiteral" =>
    let val ← j.getObjValAs? Bool "value"
    pure <| .LitBoolean val
  | "ArrayLiteral" =>
    let arr ← j.getObjValAs? (Array Json) "value"
    let vals ← arr.mapM decA
    pure <| .LitArray vals
  | "ObjectLiteral" =>
    let arr ← j.getObjValAs? (Array Json) "value"
    let props ← arr.mapM (decodeCoreProp decA)
    pure <| .LitRecord props
  | _ => throw s!"TypeMismatch Literal: {typ}"

mutual
  partial def decodeBinder {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (Binder a) := do
    let ann ← decAnn (← j.getObjVal? "annotation")
    let typ ← j.getObjValAs? String "binderType"
    match typ with
    | "NullBinder" => pure <| .BinderNull ann
    | "VarBinder" =>
      let ident : Ident ← fromJson? (← j.getObjVal? "identifier")
      pure <| .BinderVar ann ident
    | "LiteralBinder" =>
      let lit ← decodeLiteral (decodeBinder decAnn) (← j.getObjVal? "literal")
      pure <| .BinderLit ann lit
    | "ConstructorBinder" =>
      let tyn : Qualified ProperName ← fromJson? (← j.getObjVal? "typeName")
      let ctn : Qualified Ident ← fromJson? (← j.getObjVal? "constructorName")
      let binders ← (← j.getObjValAs? (Array Json) "binders").mapM (decodeBinder decAnn)
      pure <| .BinderConstructor ann tyn ctn binders
    | "NamedBinder" =>
      let ident : Ident ← fromJson? (← j.getObjVal? "identifier")
      let binder ← decodeBinder decAnn (← j.getObjVal? "binder")
      pure <| .BinderNamed ann ident binder
    | _ => throw s!"TypeMismatch Binder: {typ}"

  partial def decodeExpr {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (Expr a) := do
    let ann ← decAnn (← j.getObjVal? "annotation")
    let typ ← j.getObjValAs? String "type"
    match typ with
    | "Var" =>
      let name : Qualified Ident ← fromJson? (← j.getObjVal? "value")
      pure <| .ExprVar ann name
    | "Literal" =>
      let lit ← decodeLiteral (decodeExpr decAnn) (← j.getObjVal? "value")
      pure <| .ExprLit ann lit
    | "Constructor" =>
      let tyn : ProperName ← fromJson? (← j.getObjVal? "typeName")
      let con : Ident ← fromJson? (← j.getObjVal? "constructorName")
      let is ← j.getObjValAs? (Array String) "fieldNames"
      pure <| .ExprConstructor ann tyn con is
    | "Accessor" =>
      let e ← decodeExpr decAnn (← j.getObjVal? "expression")
      let f ← j.getObjValAs? String "fieldName"
      pure <| .ExprAccessor ann e f
    | "ObjectUpdate" =>
      let e ← decodeExpr decAnn (← j.getObjVal? "expression")
      let us ← (← j.getObjValAs? (Array Json) "updates").mapM (decodeCoreProp (decodeExpr decAnn))
      pure <| .ExprUpdate ann e us
    | "Abs" =>
      let idn : Ident ← fromJson? (← j.getObjVal? "argument")
      let e ← decodeExpr decAnn (← j.getObjVal? "body")
      pure <| .ExprAbs ann idn e
    | "App" =>
      let e1 ← decodeExpr decAnn (← j.getObjVal? "abstraction")
      let e2 ← decodeExpr decAnn (← j.getObjVal? "argument")
      pure <| .ExprApp ann e1 e2
    | "Case" =>
      let cs ← (← j.getObjValAs? (Array Json) "caseExpressions").mapM (decodeExpr decAnn)
      let cas ← (← j.getObjValAs? (Array Json) "caseAlternatives").mapM (decodeCaseAlternative decAnn)
      pure <| .ExprCase ann cs cas
    | "Let" =>
      let bs ← (← j.getObjValAs? (Array Json) "binds").mapM (decodeBind decAnn)
      let e ← decodeExpr decAnn (← j.getObjVal? "expression")
      pure <| .ExprLet ann bs e
    | _ => throw s!"TypeMismatch Expr: {typ}"

  partial def decodeCaseAlternative {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (CaseAlternative a) := do
    let binders ← (← j.getObjValAs? (Array Json) "binders").mapM (decodeBinder decAnn)
    let isGuarded ← j.getObjValAs? Bool "isGuarded"
    if isGuarded then
      let es ← (← j.getObjValAs? (Array Json) "expressions").mapM (decodeGuard decAnn)
      pure <| .mk binders (.Guarded es)
    else
      let e ← decodeExpr decAnn (← j.getObjVal? "expression")
      pure <| .mk binders (.Unconditional e)

  partial def decodeGuard {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (Guard a) := do
    let guard ← decodeExpr decAnn (← j.getObjVal? "guard")
    let expr ← decodeExpr decAnn (← j.getObjVal? "expression")
    pure <| .mk guard expr

  partial def decodeBind {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (Bind a) := do
    let typ ← j.getObjValAs? String "bindType"
    match typ with
    | "NonRec" =>
      let binding ← decodeBinding decAnn j
      pure <| .NonRec binding
    | "Rec" =>
      let binds ← (← j.getObjValAs? (Array Json) "binds").mapM (decodeBinding decAnn)
      pure <| .Rec binds
    | _ => throw s!"TypeMismatch Bind: {typ}"

  partial def decodeBinding {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (Binding a) := do
    let ann ← decAnn (← j.getObjVal? "annotation")
    let ident : Ident ← fromJson? (← j.getObjVal? "identifier")
    let expr ← decodeExpr decAnn (← j.getObjVal? "expression")
    pure <| .mk ann ident expr

end

def decodeImport {a : Type} (decAnn : Json → Except String a) (j : Json) : Except String (Import a) := do
  let ann ← decAnn (← j.getObjVal? "annotation")
  let moduleName : ModuleName ← fromJson? (← j.getObjVal? "moduleName")
  pure { ann, moduleName }

def decodeComment (j : Json) : Except String Comment := do
  match j.getObjVal? "LineComment" with
  | .ok val => pure <| .LineComment (← val.getStr?)
  | .error _ =>
    match j.getObjVal? "BlockComment" with
    | .ok val => pure <| .BlockComment (← val.getStr?)
    | .error _ => throw "TypeMismatch Comment"

def decodeReExports (j : Json) : Except String (Array ReExport) := do
  let obj ← j.getObj?
  let mut res := #[]
  for (mn, identsJ) in obj.toArray do
    let moduleName : ModuleName ← fromJson? (Json.str mn)
    let idents : Array Ident ← fromJson? identsJ
    for ident in idents do
      res := res.push { moduleName := moduleName, ident := ident }
  pure res

def decodeModule' {a : Type} (decAnn : String → Json → Except String a) (j : Json) : Except String (Module a) := do
  let name : ModuleName ← fromJson? (← j.getObjVal? "moduleName")
  let path ← j.getObjValAs? String "modulePath"
  let span ← decodeSourceSpan path (← j.getObjVal? "sourceSpan")
  let imports ← (← j.getObjValAs? (Array Json) "imports").mapM (decodeImport (decAnn path))
  let exports : Array Ident ← fromJson? (← j.getObjVal? "exports")
  let reExports ← decodeReExports (← j.getObjVal? "reExports")
  let decls ← (← j.getObjValAs? (Array Json) "decls").mapM (decodeBind (decAnn path))
  let «foreign» : Array Ident ← fromJson? (← j.getObjVal? "foreign")
  let comments ← (← j.getObjValAs? (Array Json) "comments").mapM decodeComment
  pure {
    name := name,
    path := path,
    span := span,
    imports := imports,
    exports := exports,
    reExports := reExports,
    decls := decls,
    «foreign» := «foreign»,
    comments := comments
  }

def decodeModule (j : Json) : Except String (Module Ann) :=
  decodeModule' decodeAnn j

end PurescriptBackendOptimizer.CoreFn.Json
