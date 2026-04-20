import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Common
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Inline
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Convert
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript

open PureScript.Backend.Optimizer.Convert
open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Syntax
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Common
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Convert
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Inline
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax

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

private def sortEsIdents (idents : Array EsIdent) : Array EsIdent :=
  let withStrings := idents.map fun i => (printIdentString i, i)
  let sorted := withStrings.qsort (fun a b => a.1 < b.1)
  sorted.map (fun a => a.2)

def codegenModule (options : Convert.CodegenOptions)
    (mod : BackendModule) : String := Id.run do
  let printOpts : PrintOptions := { defaultPrintOptions with selfModule := some mod.name }

  let commentLines : List Std.Format :=
    if mod.comments.isEmpty then
      []
    else
      mod.comments.toList.map (Std.Format.text ∘ esComment) ++ [Std.Format.nil]
  
  let env0 : CodegenEnv :=
    { names := ∅
    , currentModule := mod.name
    , implementations := mod.implementations
    , bound := ∅
    , options := options
    }

  let mut allUsesRuntime := false
  let mut bindingDocs := #[]
  let mut env := env0

  for group in mod.bindings do
    let (newExprs, env') := codegenTopLevelBindingGroup esInliner env group
    for es in newExprs do
      allUsesRuntime := allUsesRuntime || exprUsesRuntime es
      bindingDocs := bindingDocs.push (printStatement printOpts es)
    env := env'
  
  let mut dataTypeDocs := #[]
  for pair in mod.dataTypes.toList do
    let (properName, datatypeMeta) := pair
    dataTypeDocs := dataTypeDocs.push (printStatement printOpts (codegenCtorForType options properName datatypeMeta))

  let importDocs :=
    mod.imports.toList.map fun mn =>
      printModuleStatement printOpts (.EsImportAllAs (ToEsIdent.toEsIdent mn) (esModulePath mn))
  
  let foreignImportDocs :=
    if mod.foreign.isEmpty then
      []
    else
      [printModuleStatement printOpts (.EsImport (mod.foreign.toArray.map ToEsIdent.toEsIdent) (esForeignModulePath mod.name))]

  let runtimeImportDocs :=
    if allUsesRuntime then
      [printModuleStatement printOpts (.EsImportAllAs (.Generated "$runtime") "../runtime.js")]
    else
      []

  let exportIdents : Array EsIdent := sortEsIdents (mod.exports.toArray.map ToEsIdent.toEsIdent)
  
  let exportDocs :=
    if exportIdents.isEmpty then
      []
    else
      [printModuleStatement printOpts (.EsExport exportIdents none)]
  
  let foreignExportDocs :=
    if mod.foreign.isEmpty then
      []
    else
      [printModuleStatement printOpts (.EsExportAllFrom (esForeignModulePath mod.name))]
  
  let allDocs := 
    commentLines ++ 
    runtimeImportDocs ++ 
    importDocs ++ 
    foreignImportDocs ++ 
    dataTypeDocs.toList ++ 
    bindingDocs.toList ++ 
    exportDocs ++ 
    foreignExportDocs

  return Syntax.renderFormat (Std.Format.joinSep allDocs Std.Format.line) ++ "\n"

end PureScript.Backend.Optimizer.Codegen.EcmaScript
