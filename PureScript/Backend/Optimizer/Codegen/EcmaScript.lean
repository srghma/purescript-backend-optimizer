import PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript
open PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax

def codegen : EsExpr → String
  | EsExpr.EsIdent s => s
  | EsExpr.EsString s => "\"" ++ s ++ "\""
  | EsExpr.EsInt i => toString i
  | EsExpr.EsArray es => "[" ++ (", ".intercalate (es.map codegen)) ++ "]"
  | EsExpr.EsCall f args => codegen f ++ "(" ++ (", ".intercalate (args.map codegen)) ++ ")"

end PureScript.Backend.Optimizer.Codegen.EcmaScript
