import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import Lean.Data.Json
import Lean.Data.Json.FromToJson

namespace PureScript.Backend.Optimizer.CoreFn.Json

open PureScript.Backend.Optimizer.CoreFn
open Lean

def withContext (ctx : String) (x : Except String α) : Except String α :=
  x.mapError (fun err => s!"{ctx}: {err}")

private def decodeStringCodePointArray (j : Json) : Except String String := do
  let arr <- j.getArr?
  let chars ← arr.mapM fun value => do
    let n <- value.getNat?
    if h : n <= 0x10FFFF then
      pure (Char.ofNat n)
    else
      .error s!"Invalid codepoint: {n}"
  pure (String.ofList chars.toList)

def decodeString (j : Json) : Except String String :=
  match j.getStr? with
  | .ok s => .ok s
  | .error _ => decodeStringCodePointArray j
def decodeInt (j : Json) : Except String Int := j.getInt?
def decodeBool (j : Json) : Except String Bool := j.getBool?

def decodeArray (decoder : Json -> Except String a) (j : Json) : Except String (Array a) := do
  let arr <- j.getArr?
  let mut out := #[]
  for h : i in [:arr.size] do
    let value := arr[i]
    out := out.push (<- withContext s!"[{i}]" (decoder value))
  pure out

def getField (j : Json) (field : String) : Except String Json :=
  withContext s!".{field}" (j.getObjVal? field)

def getFieldOptional (j : Json) (field : String) : Except String (Option Json) :=
  match j with
  | .obj o =>
      match o.get? field with
      | some .null => .ok none
      | other => .ok other
  | _ => .error s!"while reading optional field .{field}: Expected object"

def decodeSourcePos (j : Json) : Except String SourcePos := do
  let arr <- j.getArr?
  if h : arr.size = 2 then
    return { line := <- decodeInt (arr[0]'(by simp [h])), column := <- decodeInt (arr[1]'(by simp [h])) }
  else .error "Expected array of size 2 for SourcePos"

def decodeSourceSpan (j : Json) (path : String) : Except String SourceSpan := do
  return { path, start := <- (getField j "start" >>= decodeSourcePos), «end» := <- (getField j "end" >>= decodeSourcePos) }

def decodeConstructorType (j : Json) : Except String ConstructorType := do
  match <- decodeString j with
  | "ProductType" => .ok .ProductType
  | "SumType" => .ok .SumType
  | s => .error s!"Unknown ConstructorType: {s}"

def decodeIdent (j : Json) : Except String Ident := Ident.mk <$> decodeString j
def decodeProperName (j : Json) : Except String ProperName := ProperName.mk <$> decodeString j

def decodeModuleName (j : Json) : Except String ModuleName := do
  let parts <- decodeArray decodeString j
  return ModuleName.mk (String.intercalate "." parts.toList)

def decodeQualified (decoder : Json -> Except String a) (j : Json) : Except String (Qualified a) := do
  let moduleName <- (getFieldOptional j "moduleName" >>= fun
    | some v => some <$> decodeModuleName v
    | none => .ok none)
  return { moduleName, value := <- (getField j "identifier" >>= decoder) }

def decodeMeta (j : Json) : Except String Meta := do
  match <- (getField j "metaType" >>= decodeString) with
  | "IsConstructor" =>
    return .IsConstructor (<- (getField j "constructorType" >>= decodeConstructorType))
                          (<- (getField j "identifiers" >>= decodeArray decodeIdent))
  | "IsNewtype" => .ok .IsNewtype
  | "IsTypeClassConstructor" => .ok .IsTypeClassConstructor
  | "IsForeign" => .ok .IsForeign
  | "IsWhere" => .ok .IsWhere
  | "IsSyntheticApp" => .ok .IsSyntheticApp
  | s => .error s!"Unknown metaType: {s}"

def decodeAnn (j : Json) : Except String Ann := do
  let span <- match getFieldOptional j "sourceSpan" with
    | .ok (some ss) => withContext ".sourceSpan" (decodeSourceSpan ss "")
    | .ok none => .ok { path := "", start := { line := 0, column := 0 }, «end» := { line := 0, column := 0 } }
    | .error _ => .ok { path := "", start := { line := 0, column := 0 }, «end» := { line := 0, column := 0 } }
  let «meta» <- getFieldOptional j "meta" >>= fun
    | some m => some <$> withContext ".meta" (decodeMeta m)
    | none => .ok none
  return { span, «meta» }

def decodeImport (decAnn : Json -> Except String a) (j : Json) : Except String (Import a) := do
  return { ann := <- (getField j "annotation" >>= decAnn), moduleName := <- (getField j "moduleName" >>= decodeModuleName) }

def decodeReExport (j : Json) : Except String (Array ReExport) := do
  let obj <- withContext "<reExports>" j.getObj?
  obj.foldlM (fun results mn identsJson => do
    let idents <- withContext s!".{mn}" (decodeArray decodeIdent identsJson)
    return results ++ idents.map (fun ident => { moduleName := ModuleName.mk mn, ident })) #[]

def decodeComment (j : Json) : Except String Comment := do
  match withContext ".LineComment" (j.getObjVal? "LineComment") with
  | .ok v => return .LineComment (<- decodeString v)
  | _ => pure ()
  match withContext ".BlockComment" (j.getObjVal? "BlockComment") with
  | .ok v => return .BlockComment (<- decodeString v)
  | _ => pure ()
  .error "Unknown comment type"

def decodeProp (decoder : Json -> Except String a) (j : Json) : Except String (CoreProp a) := do
  let arr <- j.getArr?
  if h : arr.size = 2 then
    return { key := <- decodeString (arr[0]'(by simp [h])), value := <- decoder (arr[1]'(by simp [h])) }
  else .error "Expected array of size 2 for Prop"

def decodeRecord (decoder : Json -> Except String a) (j : Json) : Except String (Array (CoreProp a)) :=
  withContext "<record>" (decodeArray (decodeProp decoder) j)

def decodeLiteral (decoder : Json -> Except String a) (j : Json) : Except String (Literal a) := do
  match <- (getField j "literalType" >>= decodeString) with
  | "IntLiteral" => .LitInt <$> (getField j "value" >>= decodeInt)
  | "NumberLiteral" => do
     match <- getField j "value" with
     | .num n => .ok (.LitNumber n.toFloat)
     | _ => .error "Expected number"
  | "StringLiteral" => .LitString <$> (getField j "value" >>= decodeString)
  | "CharLiteral" => do
    match (<- (getField j "value" >>= decodeString)).toList with
    | [c] => return .LitChar c
    | _ => .error "Expected single char"
  | "BooleanLiteral" => .LitBoolean <$> (getField j "value" >>= decodeBool)
  | "ArrayLiteral" => .LitArray <$> (getField j "value" >>= decodeArray decoder)
  | "ObjectLiteral" => .LitRecord <$> (getField j "value" >>= decodeRecord decoder)
  | s => .error s!"Unknown literalType: {s}"

mutual
  partial def decodeBinder (decAnn : Json -> Except String a) (j : Json) : Except String (Binder a) := do
    let ann <- (getField j "annotation" >>= decAnn)
    match <- (getField j "binderType" >>= decodeString) with
    | "NullBinder" => return .BinderNull ann
    | "VarBinder" => .BinderVar ann <$> (getField j "identifier" >>= decodeIdent)
    | "LiteralBinder" => .BinderLit ann <$> (getField j "literal" >>= decodeLiteral (decodeBinder decAnn))
    | "ConstructorBinder" => do
      return .BinderConstructor ann (<- (getField j "typeName" >>= decodeQualified decodeProperName))
        (<- (getField j "constructorName" >>= decodeQualified decodeIdent))
        (<- (getField j "binders" >>= decodeArray (decodeBinder decAnn)))
    | "NamedBinder" => do
      return .BinderNamed ann (<- (getField j "identifier" >>= decodeIdent))
        (<- (getField j "binder" >>= decodeBinder decAnn))
    | s => .error s!"Unknown binderType: {s}"

  partial def decodeExpr (decAnn : Json -> Except String a) (j : Json) : Except String (Expr a) := do
    let ann <- (getField j "annotation" >>= decAnn)
    match <- (getField j "type" >>= decodeString) with
    | "Var" => .ExprVar ann <$> (getField j "value" >>= decodeQualified decodeIdent)
    | "Literal" => .ExprLit ann <$> (getField j "value" >>= decodeLiteral (decodeExpr decAnn))
    | "Constructor" => do
      return .ExprConstructor ann (<- (getField j "typeName" >>= decodeProperName))
        (<- (getField j "constructorName" >>= decodeIdent))
        (<- (getField j "fieldNames" >>= decodeArray decodeString))
    | "Accessor" => do
      return .ExprAccessor ann (<- (getField j "expression" >>= decodeExpr decAnn))
        (<- (getField j "fieldName" >>= decodeString))
    | "ObjectUpdate" => do
      return .ExprUpdate ann (<- (getField j "expression" >>= decodeExpr decAnn))
        (<- (getField j "updates" >>= decodeRecord (decodeExpr decAnn)))
    | "Abs" => do
      return .ExprAbs ann (<- (getField j "argument" >>= decodeIdent))
        (<- (getField j "body" >>= decodeExpr decAnn))
    | "App" => do
      return .ExprApp ann (<- (getField j "abstraction" >>= decodeExpr decAnn))
        (<- (getField j "argument" >>= decodeExpr decAnn))
    | "Case" => do
      return .ExprCase ann (<- (getField j "caseExpressions" >>= decodeArray (decodeExpr decAnn)))
        (<- (getField j "caseAlternatives" >>= decodeArray (decodeCaseAlternative decAnn)))
    | "Let" => do
      return .ExprLet ann (<- (getField j "binds" >>= decodeArray (decodeBind decAnn)))
        (<- (getField j "expression" >>= decodeExpr decAnn))
    | s => .error s!"Unknown expr type: {s}"

  partial def decodeCaseAlternative (decAnn : Json -> Except String a) (j : Json) : Except String (CaseAlternative a) := do
    let binders <- (getField j "binders" >>= decodeArray (decodeBinder decAnn))
    let isGuarded <- (getField j "isGuarded" >>= decodeBool)
    let caseGuard <- if isGuarded then
      .Guarded <$> (getField j "expressions" >>= decodeArray (decodeGuard decAnn))
    else
      .Unconditional <$> (getField j "expression" >>= decodeExpr decAnn)
    return .mk binders caseGuard

  partial def decodeGuard (decAnn : Json -> Except String a) (j : Json) : Except String (Guard a) := do
    return .mk (<- (getField j "guard" >>= decodeExpr decAnn)) (<- (getField j "expression" >>= decodeExpr decAnn))

  partial def decodeBind (decAnn : Json -> Except String a) (j : Json) : Except String (Bind a) := do
    match <- (getField j "bindType" >>= decodeString) with
    | "NonRec" => .NonRec <$> decodeBinding decAnn j
    | "Rec" => .Rec <$> (getField j "binds" >>= decodeArray (decodeBinding decAnn))
    | s => .error s!"Unknown bindType: {s}"

  partial def decodeBinding (decAnn : Json -> Except String a) (j : Json) : Except String (Binding a) := do
    return .mk (<- (getField j "annotation" >>= decAnn)) (<- (getField j "identifier" >>= decodeIdent))
      (<- (getField j "expression" >>= decodeExpr decAnn))
end

def decodeModule (decAnn : Json -> Except String a) (j : Json) : Except String (Module a) := do
  let name <- (getField j "moduleName" >>= decodeModuleName)
  let path <- (getField j "modulePath" >>= decodeString)
  let span <- (getField j "sourceSpan" >>= fun s => decodeSourceSpan s path)
  let imports <- (getField j "imports" >>= decodeArray (decodeImport decAnn))
  let exports <- (getField j "exports" >>= decodeArray decodeIdent)
  let reExports <- (getField j "reExports" >>= decodeReExport)
  let decls <- (getField j "decls" >>= decodeArray (decodeBind decAnn))
  let foreign_ <- (getField j "foreign" >>= decodeArray decodeIdent)
  let comments <- (getField j "comments" >>= decodeArray decodeComment)
  return { name, path, span, imports, exports, reExports, decls, «foreign» := foreign_, comments }

end PureScript.Backend.Optimizer.CoreFn.Json
