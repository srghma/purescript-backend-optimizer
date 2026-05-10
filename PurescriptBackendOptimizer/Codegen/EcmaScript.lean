import PurescriptBackendOptimizer.Codegen.EcmaScript.Common
import PurescriptBackendOptimizer.Codegen.EcmaScript.Convert
import PurescriptBackendOptimizer.Codegen.EcmaScript.Inline
import PurescriptBackendOptimizer.Codegen.EcmaScript.Syntax
import PurescriptBackendOptimizer.Convert
import PurescriptBackendOptimizer.CoreFn
import PurescriptBackendOptimizer.Semantics

namespace PurescriptBackendOptimizer.Codegen.EcmaScript

open PurescriptBackendOptimizer.Convert
open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Semantics
open PurescriptBackendOptimizer.Syntax
open PurescriptBackendOptimizer.Codegen.EcmaScript.Common
open PurescriptBackendOptimizer.Codegen.EcmaScript.Convert
open PurescriptBackendOptimizer.Codegen.EcmaScript.Inline
open PurescriptBackendOptimizer.Codegen.EcmaScript.Syntax

private partial def exprUsesRuntime : EsExpr → Bool
  | .mk _ (.EsRuntime _) => true
  | .mk _ (.EsArray elements) =>
      elements.any fun
        | .EsArrayValue value => exprUsesRuntime value
        | .EsArraySpread value => exprUsesRuntime value
  | .mk _ (.EsObject elements) =>
      elements.any fun
        | .EsObjectPun _ => false
        | .EsObjectField _ value => exprUsesRuntime value
        | .EsObjectSpread value => exprUsesRuntime value
  | .mk _ (.EsAccess expr _) => exprUsesRuntime expr
  | .mk _ (.EsIndex expr index) => exprUsesRuntime expr || exprUsesRuntime index
  | .mk _ (.EsCall fn args) =>
      exprUsesRuntime fn || args.any (fun
        | .EsArrayValue value => exprUsesRuntime value
        | .EsArraySpread value => exprUsesRuntime value)
  | .mk _ (.EsTernary cond yes no) => exprUsesRuntime cond || exprUsesRuntime yes || exprUsesRuntime no
  | .mk _ (.EsBinary _ lhs rhs) => exprUsesRuntime lhs || exprUsesRuntime rhs
  | .mk _ (.EsUnary _ arg) => exprUsesRuntime arg
  | .mk _ (.EsAssign lhs rhs) => exprUsesRuntime lhs || exprUsesRuntime rhs
  | .mk _ (.EsArrowFunction _ body) => body.any exprUsesRuntime
  | .mk _ (.EsCommentTrailing expr _) => exprUsesRuntime expr
  | .mk _ (.EsConst bindings) => bindings.any (fun (_, rhs) => exprUsesRuntime rhs)
  | .mk _ (.EsLet bindings) => bindings.any (fun (_, rhs) => rhs.any (Option.any exprUsesRuntime))
  | .mk _ (.EsIfElse cond yes no) => exprUsesRuntime cond || yes.any exprUsesRuntime || no.any exprUsesRuntime
  | .mk _ (.EsWhile cond body) => exprUsesRuntime cond || body.any exprUsesRuntime
  | .mk _ (.EsForOf _ iter body) => exprUsesRuntime iter || body.any exprUsesRuntime
  | .mk _ (.EsReturn expr) => expr.any exprUsesRuntime
  | _ => false

private def esComment : Comment → String
  | .LineComment comment => "//" ++ comment
  | .BlockComment comment => "/*" ++ comment ++ "*/"

def esModulePath (mn : ModuleName) : String :=
  "../" ++ mn.name ++ "/index.js"

def esForeignModulePath (_ : ModuleName) : String :=
  "./foreign.js"

private def stripSelfModuleQualifier (modName : ModuleName) (line : String) : String :=
  line.replace (esModuleName modName ++ ".") ""

private def sortEsIdents (idents : Array EsIdent) : Array EsIdent :=
  let withStrings := idents.map fun i => (printIdentString i, i)
  let sorted := withStrings.qsort (fun a b => a.1 < b.1)
  sorted.map (fun a => a.2)

def codegenModule (options : Convert.CodegenOptions)
    (mod : BackendModule) : String :=
  let commentLines :=
    if mod.comments.isEmpty then
      []
    else
      (mod.comments.toList.map esComment) ++ [""]
  
  let env0 : CodegenEnv :=
    { names := ∅
    , currentModule := mod.name
    , implementations := mod.implementations
    , bound := ∅
    , options := options
    }

  let (allExprs, _) := mod.bindings.foldl (init := (#[], env0)) fun (exprsAcc, env) group =>
    let (newExprs, env') := codegenTopLevelBindingGroup esInliner env group
    (exprsAcc ++ newExprs, env')
  
  let dataTypeLines :=
    mod.dataTypes.foldl (init := []) fun acc properName datatypeMeta =>
      acc ++ [printStatement defaultPrintOptions (codegenCtorForType options properName datatypeMeta)]

  let importLines :=
    mod.imports.toList.map fun mn =>
      printModuleStatement defaultPrintOptions (.EsImportAllAs (ToEsIdent.toEsIdent mn) (esModulePath mn))
  
  let foreignImportLines :=
    if mod.foreign.isEmpty then
      []
    else
      [printModuleStatement defaultPrintOptions (.EsImport (mod.foreign.toArray.map ToEsIdent.toEsIdent) (esForeignModulePath mod.name))]

  let runtimeImportLines :=
    if allExprs.any exprUsesRuntime then
      [printModuleStatement defaultPrintOptions (.EsImportAllAs (.Generated "$runtime") "../runtime.js")]
    else
      []

  let bindingLines :=
    allExprs.map (fun es => stripSelfModuleQualifier mod.name <| printStatement defaultPrintOptions es) |>.toList

  let exportIdents : Array EsIdent := sortEsIdents (mod.exports.toArray.map ToEsIdent.toEsIdent)
  
  let exportLines :=
    if exportIdents.isEmpty then
      []
    else
      [printModuleStatement defaultPrintOptions (.EsExport exportIdents none)]
  
  let foreignExportLines :=
    if mod.foreign.isEmpty then
      []
    else
      [printModuleStatement defaultPrintOptions (.EsExportAllFrom (esForeignModulePath mod.name))]
  
  String.intercalate "\n" (commentLines ++ runtimeImportLines ++ importLines ++ foreignImportLines ++ dataTypeLines ++ bindingLines ++ exportLines ++ foreignExportLines ++ [""])

end Codegen.EcmaScript
