namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax

inductive EsExpr where
  | EsIdent : String → EsExpr
  | EsString : String → EsExpr
  | EsInt : Int → EsExpr
  | EsArray : List EsExpr → EsExpr
  | EsCall : EsExpr → List EsExpr → EsExpr
  deriving Repr

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Syntax
