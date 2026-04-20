import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import Std.Data.TreeMap

namespace PureScript.Backend.Optimizer.Semantics.Foreign

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics
open PureScript.Backend.Optimizer.Syntax

abbrev ForeignSemantics := Qualified PSIdent × ForeignEval

def qualified (modName ident : String) : Qualified PSIdent :=
  { moduleName := some { name := modName }, value := { name := ident } }

private def mkLocalRef (ident : Option Ident) (level : Level) : LocalRef :=
  { ident, level }

private def isQualified (modName ident : String) (qual : Qualified PSIdent) : Bool :=
  match qual.moduleName with
  | some mn => mn.name == modName && qual.value.name == ident
  | none => false

private def externVar? : BackendSemantics → Option (Qualified PSIdent)
  | .NeutVar qual => some qual
  | .SemRef (.EvalExtern qual) #[] _ => some qual
  | sem =>
      match deref sem with
      | .NeutVar qual => some qual
      | _ => none

private def mkBinaryOpLambda (env : SemEnv) (op : BackendOperator2) (capturedArgs : Array BackendSemantics := #[]) : BackendSemantics :=
  match capturedArgs.size with
  | 0 =>
      let base := env.locals.size
      let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
      let bExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 1 })
      let body : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef none { value := base + 1 }] (.ExprSyntax default (.PrimOp (.Op2 op aExpr bExpr))))
      .SemLam none env body
  | 1 =>
      let captured : SemEnv := { env with locals := env.locals.push (.One capturedArgs[0]!) }
      let base := env.locals.size
      let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
      let bExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 1 })
      let body : BackendExpr := .ExprSyntax default (.PrimOp (.Op2 op aExpr bExpr))
      .SemLam none captured body
  | _ => liftOp2 op capturedArgs[0]! capturedArgs[1]!

private def mkUnaryOpLambda (env : SemEnv) (op : BackendOperator1) (capturedArgs : Array BackendSemantics := #[]) : BackendSemantics :=
  match capturedArgs.size with
  | 0 =>
      let base := env.locals.size
      let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
      let body : BackendExpr := .ExprSyntax default (.PrimOp (.Op1 op aExpr))
      .SemLam none env body
  | _ =>
      let captured : SemEnv := { env with locals := env.locals.push (.One capturedArgs[0]!) }
      let base := env.locals.size
      let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
      let body : BackendExpr := .ExprSyntax default (.PrimOp (.Op1 op aExpr))
      .SemLam none captured body

private def semiringNumOp? (dict : BackendSemantics) (name : String) : Option BackendOperator2 := do
  let qual ← externVar? dict
  match qual.moduleName, qual.value.name, name with
  | some { name := "Data.Semiring" }, "semiringInt", "add" => some (.OpIntNum .OpAdd)
  | some { name := "Data.Semiring" }, "semiringInt", "mul" => some (.OpIntNum .OpMultiply)
  | some { name := "Data.Semiring" }, "semiringNumber", "add" => some (.OpNumberNum .OpAdd)
  | some { name := "Data.Semiring" }, "semiringNumber", "mul" => some (.OpNumberNum .OpMultiply)
  | _, _, _ => none

private def ringUnaryOp? (dict : BackendSemantics) : Option BackendOperator1 := do
  let qual ← externVar? dict
  match qual.moduleName, qual.value.name with
  | some { name := "Data.Ring" }, "ringInt" => some .OpIntNegate
  | some { name := "Data.Ring" }, "ringNumber" => some .OpNumberNegate
  | _, _ => none

private def ringBinaryOp? (dict : BackendSemantics) : Option BackendOperator2 := do
  let qual ← externVar? dict
  match qual.moduleName, qual.value.name with
  | some { name := "Data.Ring" }, "ringInt" => some (.OpIntNum .OpSubtract)
  | some { name := "Data.Ring" }, "ringNumber" => some (.OpNumberNum .OpSubtract)
  | _, _ => none

private def eqOrdOp? (dict : BackendSemantics) (name : String) : Option BackendOperator2 := do
  let qual ← externVar? dict
  match qual.moduleName, qual.value.name, name with
  | some { name := "Data.Eq" }, "eqInt", "eq" => some (.OpIntOrd .OpEq)
  | some { name := "Data.Eq" }, "eqInt", "notEq" => some (.OpIntOrd .OpNotEq)
  | some { name := "Data.Eq" }, "eqNumber", "eq" => some (.OpNumberOrd .OpEq)
  | some { name := "Data.Eq" }, "eqNumber", "notEq" => some (.OpNumberOrd .OpNotEq)
  | some { name := "Data.Eq" }, "eqString", "eq" => some (.OpStringOrd .OpEq)
  | some { name := "Data.Eq" }, "eqString", "notEq" => some (.OpStringOrd .OpNotEq)
  | some { name := "Data.Eq" }, "eqChar", "eq" => some (.OpCharOrd .OpEq)
  | some { name := "Data.Eq" }, "eqChar", "notEq" => some (.OpCharOrd .OpNotEq)
  | some { name := "Data.Eq" }, "eqBoolean", "eq" => some (.OpBooleanOrd .OpEq)
  | some { name := "Data.Eq" }, "eqBoolean", "notEq" => some (.OpBooleanOrd .OpNotEq)
  | _, _, _ => none

private def ordOp? (dict : BackendSemantics) (name : String) : Option BackendOperator2 := do
  let qual ← externVar? dict
  match qual.moduleName, qual.value.name, name with
  | some { name := "Data.Ord" }, "ordInt", "lessThan" => some (.OpIntOrd .OpLt)
  | some { name := "Data.Ord" }, "ordInt", "lessThanOrEq" => some (.OpIntOrd .OpLte)
  | some { name := "Data.Ord" }, "ordInt", "greaterThan" => some (.OpIntOrd .OpGt)
  | some { name := "Data.Ord" }, "ordInt", "greaterThanOrEq" => some (.OpIntOrd .OpGte)
  | some { name := "Data.Ord" }, "ordNumber", "lessThan" => some (.OpNumberOrd .OpLt)
  | some { name := "Data.Ord" }, "ordNumber", "lessThanOrEq" => some (.OpNumberOrd .OpLte)
  | some { name := "Data.Ord" }, "ordNumber", "greaterThan" => some (.OpNumberOrd .OpGt)
  | some { name := "Data.Ord" }, "ordNumber", "greaterThanOrEq" => some (.OpNumberOrd .OpGte)
  | some { name := "Data.Ord" }, "ordString", "lessThan" => some (.OpStringOrd .OpLt)
  | some { name := "Data.Ord" }, "ordString", "lessThanOrEq" => some (.OpStringOrd .OpLte)
  | some { name := "Data.Ord" }, "ordString", "greaterThan" => some (.OpStringOrd .OpGt)
  | some { name := "Data.Ord" }, "ordString", "greaterThanOrEq" => some (.OpStringOrd .OpGte)
  | some { name := "Data.Ord" }, "ordChar", "lessThan" => some (.OpCharOrd .OpLt)
  | some { name := "Data.Ord" }, "ordChar", "lessThanOrEq" => some (.OpCharOrd .OpLte)
  | some { name := "Data.Ord" }, "ordChar", "greaterThan" => some (.OpCharOrd .OpGt)
  | some { name := "Data.Ord" }, "ordChar", "greaterThanOrEq" => some (.OpCharOrd .OpGte)
  | some { name := "Data.Ord" }, "ordBoolean", "lessThan" => some (.OpBooleanOrd .OpLt)
  | some { name := "Data.Ord" }, "ordBoolean", "lessThanOrEq" => some (.OpBooleanOrd .OpLte)
  | some { name := "Data.Ord" }, "ordBoolean", "greaterThan" => some (.OpBooleanOrd .OpGt)
  | some { name := "Data.Ord" }, "ordBoolean", "greaterThanOrEq" => some (.OpBooleanOrd .OpGte)
  | _, _, _ => none

private def euclideanOp? (dict : BackendSemantics) : Option BackendOperator2 := do
  let qual ← externVar? dict
  match qual.moduleName, qual.value.name with
  | some { name := "Data.EuclideanRing" }, "euclideanRingInt" => some (.OpIntNum .OpDivide)
  | some { name := "Data.EuclideanRing" }, "euclideanRingNumber" => some (.OpNumberNum .OpDivide)
  | _, _ => none

private def primBinaryFromDict (pick : BackendSemantics → Option BackendOperator2) : ForeignEval :=
  fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[dict]] =>
        match pick dict with
        | some op => some (mkBinaryOpLambda env op)
        | none => none
    | #[.ExternApp #[dict, a]] =>
        match pick dict with
        | some op => some (mkBinaryOpLambda env op #[a])
        | none => none
    | #[.ExternApp #[dict, a, b]] =>
        match pick dict with
        | some op => some (liftOp2 op a b)
        | none => none
    | _ => none

private def primUnaryFromDict (pick : BackendSemantics → Option BackendOperator1) : ForeignEval :=
  fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[dict]] =>
        match pick dict with
        | some op => some (mkUnaryOpLambda env op)
        | none => none
    | #[.ExternApp #[dict, a]] =>
        match pick dict with
        | some op => some (liftOp1 op a)
        | none => none
    | _ => none

private def primBinaryOperator (op : BackendOperator2) : ForeignEval :=
  fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[]] => some (mkBinaryOpLambda env op)
    | #[.ExternApp #[a]] => some (mkBinaryOpLambda env op #[a])
    | #[.ExternApp #[a, b]] => some (liftOp2 op a b)
    | _ => none

private def semEnvAsEnv (env : SemEnv) : Env :=
  { currentModule := env.currentModule, locals := env.locals, directives := env.directives, implementations := ∅, foreignSemantics := ∅ }

private def primOrdOperator (mkOp : BackendOperatorOrd → BackendOperator2) : ForeignEval :=
  fun fuel env _ spine =>
    match spine with
    | #[.ExternAccessor (.GetProp "compare"), .ExternApp #[a, b], .ExternPrimOp (.OpIsTag tag)] =>
        let evalEnv := semEnvAsEnv env
        if isQualified "Data.Ordering" "LT" tag then
          some (evalPrimOp fuel evalEnv (.Op2 (mkOp .OpLt) a b))
        else if isQualified "Data.Ordering" "GT" tag then
          some (evalPrimOp fuel evalEnv (.Op2 (mkOp .OpGt) a b))
        else if isQualified "Data.Ordering" "EQ" tag then
          some (evalPrimOp fuel evalEnv (.Op2 (mkOp .OpEq) a b))
        else
          none
    | _ => none

private def dictAccessorBinary (modName dictName prop : String) (op : BackendOperator2) : ForeignSemantics :=
  (qualified modName dictName, fun fuel env _ spine =>
    match spine with
    | #[.ExternAccessor (.GetProp prop'), .ExternApp #[a, b]] =>
        if prop' == prop then some (liftOp2 op a b) else none
    | _ => none)

private def dictAccessorOrd (modName dictName : String) (mkOp : BackendOperatorOrd → BackendOperator2) : ForeignSemantics :=
  (qualified modName dictName, primOrdOperator mkOp)

private def mkComposeFn (env : SemEnv) (f g : BackendSemantics) : BackendSemantics :=
  let base := env.locals.size
  let fIdent : Ident := { name := "f" }
  let gIdent : Ident := { name := "g" }
  let xIdent : Ident := { name := "x" }
  let captured : SemEnv :=
    { currentModule := env.currentModule
    , locals := env.locals.push (.One f) |>.push (.One g)
    , directives := env.directives
    }
  let fExpr : BackendExpr := .ExprSyntax default (.Local (some fIdent) { value := base })
  let gExpr : BackendExpr := .ExprSyntax default (.Local (some gIdent) { value := base + 1 })
  let xExpr : BackendExpr := .ExprSyntax default (.Local (some xIdent) { value := base + 2 })
  let gx : BackendExpr := .ExprSyntax default (.App gExpr #[xExpr])
  let body : BackendExpr := .ExprSyntax default (.App fExpr #[gx])
  .SemLam (some xIdent) captured body

private def mkComposeWithF (env : SemEnv) (f : BackendSemantics) : BackendSemantics :=
  let base := env.locals.size
  let fIdent : Ident := { name := "f" }
  let gIdent : Ident := { name := "g" }
  let xIdent : Ident := { name := "x" }
  let captured : SemEnv :=
    { currentModule := env.currentModule
    , locals := env.locals.push (.One f)
    , directives := env.directives
    }
  let fExpr : BackendExpr := .ExprSyntax default (.Local (some fIdent) { value := base })
  let gExpr : BackendExpr := .ExprSyntax default (.Local (some gIdent) { value := base + 1 })
  let xExpr : BackendExpr := .ExprSyntax default (.Local (some xIdent) { value := base + 2 })
  let gx : BackendExpr := .ExprSyntax default (.App gExpr #[xExpr])
  let inner : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef (some xIdent) { value := base + 2 }] (.ExprSyntax default (.App fExpr #[gx])))
  let body : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef (some gIdent) { value := base + 1 }] inner)
  .SemLam (some fIdent) captured body

private def mkComposeBase (env : SemEnv) : BackendSemantics :=
  let base := env.locals.size
  let fIdent : Ident := { name := "f" }
  let gIdent : Ident := { name := "g" }
  let xIdent : Ident := { name := "x" }
  let fExpr : BackendExpr := .ExprSyntax default (.Local (some fIdent) { value := base })
  let gExpr : BackendExpr := .ExprSyntax default (.Local (some gIdent) { value := base + 1 })
  let xExpr : BackendExpr := .ExprSyntax default (.Local (some xIdent) { value := base + 2 })
  let gx : BackendExpr := .ExprSyntax default (.App gExpr #[xExpr])
  let innerMost : BackendExpr := .ExprSyntax default (.App fExpr #[gx])
  let inner : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef (some xIdent) { value := base + 2 }] innerMost)
  let body : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef (some gIdent) { value := base + 1 }] inner)
  .SemLam (some fIdent) env body

private def mkFlipWithFnAndArg (env : SemEnv) (f b : BackendSemantics) : BackendSemantics :=
  let base := env.locals.size
  let captured : SemEnv :=
    { currentModule := env.currentModule
    , locals := env.locals.push (.One f) |>.push (.One b)
    , directives := env.directives
    }
  let fExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
  let bExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 1 })
  let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 2 })
  let body : BackendExpr := .ExprSyntax default (.App fExpr #[aExpr, bExpr])
  .SemLam none captured body

private def mkFlipWithFn (env : SemEnv) (f : BackendSemantics) : BackendSemantics :=
  let base := env.locals.size
  let captured : SemEnv :=
    { currentModule := env.currentModule
    , locals := env.locals.push (.One f)
    , directives := env.directives
    }
  let fExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
  let bExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 1 })
  let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 2 })
  let inner : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef none { value := base + 2 }] (.ExprSyntax default (.App fExpr #[aExpr, bExpr])))
  let body : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef none { value := base + 1 }] inner)
  .SemLam none captured body

private def mkFlipBase (env : SemEnv) : BackendSemantics :=
  let base := env.locals.size
  let fExpr : BackendExpr := .ExprSyntax default (.Local none { value := base })
  let bExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 1 })
  let aExpr : BackendExpr := .ExprSyntax default (.Local none { value := base + 2 })
  let innerMost : BackendExpr := .ExprSyntax default (.App fExpr #[aExpr, bExpr])
  let inner : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef none { value := base + 2 }] innerMost)
  let body : BackendExpr := .ExprSyntax default (.Abs #[mkLocalRef none { value := base + 1 }] inner)
  .SemLam none env body

private def controlSemigroupoidCompose : ForeignSemantics :=
  (qualified "Control.Semigroupoid" "compose", fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[dict]] =>
        match externVar? dict with
        | some qual =>
            if isQualified "Control.Semigroupoid" "semigroupoidFn" qual then
              some (mkComposeBase env)
            else
              none
        | none => none
    | #[.ExternApp #[dict, f]] =>
        match externVar? dict with
        | some qual =>
            if isQualified "Control.Semigroupoid" "semigroupoidFn" qual then
              some (mkComposeWithF env f)
            else
              none
        | none => none
    | #[.ExternApp #[dict, f, g]] =>
        match externVar? dict with
        | some qual =>
            if isQualified "Control.Semigroupoid" "semigroupoidFn" qual then
              some (mkComposeFn env f g)
            else
              none
        | none => none
    | _ => none)

private def dataFunctionFlip : ForeignSemantics :=
  (qualified "Data.Function" "flip", fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[]] => some (mkFlipBase env)
    | #[.ExternApp #[f]] => some (mkFlipWithFn env f)
    | #[.ExternApp #[f, b]] => some (mkFlipWithFnAndArg env f b)
    | #[.ExternApp #[f, b, a]] => some (.NeutApp f #[a, b])
    | _ => none)

private def arrayLength : ForeignEval :=
  fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[a]] => some (liftOp1 .OpArrayLength a)
    | _ => none

private def arrayUnsafeIndex : ForeignEval :=
  fun fuel env _ spine =>
    match spine with
    | #[.ExternApp #[_, arr, ix]] => some (liftOp2 .OpArrayIndex arr ix)
    | _ => none

private def dataSemiringAdd : ForeignSemantics :=
  (qualified "Data.Semiring" "add", primBinaryFromDict (fun dict => semiringNumOp? dict "add"))

private def dataSemiringMul : ForeignSemantics :=
  (qualified "Data.Semiring" "mul", primBinaryFromDict (fun dict => semiringNumOp? dict "mul"))

private def dataRingSub : ForeignSemantics :=
  (qualified "Data.Ring" "sub", primBinaryFromDict ringBinaryOp?)

private def dataRingNegate : ForeignSemantics :=
  (qualified "Data.Ring" "negate", primUnaryFromDict ringUnaryOp?)

private def dataEqEq : ForeignSemantics :=
  (qualified "Data.Eq" "eq", primBinaryFromDict (fun dict => eqOrdOp? dict "eq"))

private def dataEqNotEq : ForeignSemantics :=
  (qualified "Data.Eq" "notEq", primBinaryFromDict (fun dict => eqOrdOp? dict "notEq"))

private def dataEqEqBooleanImpl : ForeignSemantics :=
  (qualified "Data.Eq" "eqBooleanImpl", primBinaryOperator (.OpBooleanOrd .OpEq))

private def dataEqEqIntImpl : ForeignSemantics :=
  (qualified "Data.Eq" "eqIntImpl", primBinaryOperator (.OpIntOrd .OpEq))

private def dataEqEqNumberImpl : ForeignSemantics :=
  (qualified "Data.Eq" "eqNumberImpl", primBinaryOperator (.OpNumberOrd .OpEq))

private def dataEqEqCharImpl : ForeignSemantics :=
  (qualified "Data.Eq" "eqCharImpl", primBinaryOperator (.OpCharOrd .OpEq))

private def dataEqEqStringImpl : ForeignSemantics :=
  (qualified "Data.Eq" "eqStringImpl", primBinaryOperator (.OpStringOrd .OpEq))

private def dataHeytingAlgebraConj : ForeignSemantics :=
  (qualified "Data.HeytingAlgebra" "conj", primBinaryFromDict (fun dict =>
    match externVar? dict with
    | some qual =>
        match qual.moduleName, qual.value.name with
        | some { name := "Data.HeytingAlgebra" }, "heytingAlgebraBoolean" => some .OpBooleanAnd
        | _, _ => none
    | none => none))

private def dataHeytingAlgebraDisj : ForeignSemantics :=
  (qualified "Data.HeytingAlgebra" "disj", primBinaryFromDict (fun dict =>
    match externVar? dict with
    | some qual =>
        match qual.moduleName, qual.value.name with
        | some { name := "Data.HeytingAlgebra" }, "heytingAlgebraBoolean" => some .OpBooleanOr
        | _, _ => none
    | none => none))

private def dataHeytingAlgebraNot : ForeignSemantics :=
  (qualified "Data.HeytingAlgebra" "not", primUnaryFromDict (fun dict =>
    match externVar? dict with
    | some qual =>
        match qual.moduleName, qual.value.name with
        | some { name := "Data.HeytingAlgebra" }, "heytingAlgebraBoolean" => some .OpBooleanNot
        | _, _ => none
    | none => none))

private def dataSemigroupAppend : ForeignSemantics :=
  (qualified "Data.Semigroup" "append", primBinaryFromDict (fun dict =>
    match externVar? dict with
    | some qual =>
        match qual.moduleName, qual.value.name with
        | some { name := "Data.Semigroup" }, "semigroupString" => some .OpStringAppend
        | _, _ => none
    | none => none))

private def dataSemigroupConcatString : ForeignSemantics :=
  (qualified "Data.Semigroup" "concatString", primBinaryOperator .OpStringAppend)

private def dataOrdLessThan : ForeignSemantics :=
  (qualified "Data.Ord" "lessThan", primBinaryFromDict (fun dict => ordOp? dict "lessThan"))

private def dataOrdLessThanOrEq : ForeignSemantics :=
  (qualified "Data.Ord" "lessThanOrEq", primBinaryFromDict (fun dict => ordOp? dict "lessThanOrEq"))

private def dataOrdGreaterThan : ForeignSemantics :=
  (qualified "Data.Ord" "greaterThan", primBinaryFromDict (fun dict => ordOp? dict "greaterThan"))

private def dataOrdGreaterThanOrEq : ForeignSemantics :=
  (qualified "Data.Ord" "greaterThanOrEq", primBinaryFromDict (fun dict => ordOp? dict "greaterThanOrEq"))

private def dataOrdOrdBoolean : ForeignSemantics :=
  (qualified "Data.Ord" "ordBoolean", primOrdOperator .OpBooleanOrd)

private def dataOrdOrdInt : ForeignSemantics :=
  (qualified "Data.Ord" "ordInt", primOrdOperator .OpIntOrd)

private def dataOrdOrdNumber : ForeignSemantics :=
  (qualified "Data.Ord" "ordNumber", primOrdOperator .OpNumberOrd)

private def dataOrdOrdChar : ForeignSemantics :=
  (qualified "Data.Ord" "ordChar", primOrdOperator .OpCharOrd)

private def dataOrdOrdString : ForeignSemantics :=
  (qualified "Data.Ord" "ordString", primOrdOperator .OpStringOrd)

private def dataEqEqStringDict : ForeignSemantics :=
  dictAccessorBinary "Data.Eq" "eqString" "eq" (.OpStringOrd .OpEq)

private def dataEqEqBooleanDict : ForeignSemantics :=
  dictAccessorBinary "Data.Eq" "eqBoolean" "eq" (.OpBooleanOrd .OpEq)

private def dataSemigroupStringDict : ForeignSemantics :=
  dictAccessorBinary "Data.Semigroup" "semigroupString" "append" .OpStringAppend

private def dataOrdOrdStringDict : ForeignSemantics :=
  dictAccessorOrd "Data.Ord" "ordString" .OpStringOrd

private def dataEuclideanRingDiv : ForeignSemantics :=
  (qualified "Data.EuclideanRing" "div", primBinaryFromDict euclideanOp?)

private def dataArrayLength : ForeignSemantics :=
  (qualified "Data.Array" "length", arrayLength)

private def dataArrayUnsafeIndex : ForeignSemantics :=
  (qualified "Data.Array" "unsafeIndex", arrayUnsafeIndex)

private def dataArrayNonEmptyLength : ForeignSemantics :=
  (qualified "Data.Array.NonEmpty" "length", arrayLength)

private def dataArrayNonEmptyUnsafeIndex : ForeignSemantics :=
  (qualified "Data.Array.NonEmpty" "unsafeIndex", arrayUnsafeIndex)

def coreForeignSemantics : Std.TreeMap (Qualified PSIdent) ForeignEval :=
  (∅ : Std.TreeMap (Qualified PSIdent) ForeignEval)
    |>.insert dataSemiringAdd.1 dataSemiringAdd.2
    |>.insert dataSemiringMul.1 dataSemiringMul.2
    |>.insert dataRingSub.1 dataRingSub.2
    |>.insert dataRingNegate.1 dataRingNegate.2
    |>.insert dataEqEqBooleanImpl.1 dataEqEqBooleanImpl.2
    |>.insert dataEqEqIntImpl.1 dataEqEqIntImpl.2
    |>.insert dataEqEqNumberImpl.1 dataEqEqNumberImpl.2
    |>.insert dataEqEqCharImpl.1 dataEqEqCharImpl.2
    |>.insert dataEqEqStringImpl.1 dataEqEqStringImpl.2
    |>.insert dataHeytingAlgebraConj.1 dataHeytingAlgebraConj.2
    |>.insert dataHeytingAlgebraDisj.1 dataHeytingAlgebraDisj.2
    |>.insert dataHeytingAlgebraNot.1 dataHeytingAlgebraNot.2
    |>.insert dataOrdOrdBoolean.1 dataOrdOrdBoolean.2
    |>.insert dataOrdOrdInt.1 dataOrdOrdInt.2
    |>.insert dataOrdOrdNumber.1 dataOrdOrdNumber.2
    |>.insert dataOrdOrdChar.1 dataOrdOrdChar.2
    |>.insert dataOrdOrdString.1 dataOrdOrdString.2
    |>.insert dataArrayLength.1 dataArrayLength.2
    |>.insert dataEuclideanRingDiv.1 dataEuclideanRingDiv.2
    |>.insert dataSemigroupConcatString.1 dataSemigroupConcatString.2
    |>.insert dataEqEqStringDict.1 dataEqEqStringDict.2
    |>.insert dataEqEqBooleanDict.1 dataEqEqBooleanDict.2
    |>.insert dataSemigroupStringDict.1 dataSemigroupStringDict.2
    |>.insert dataOrdOrdStringDict.1 dataOrdOrdStringDict.2
    |>.insert dataArrayUnsafeIndex.1 dataArrayUnsafeIndex.2
    |>.insert dataArrayNonEmptyLength.1 dataArrayNonEmptyLength.2
    |>.insert dataArrayNonEmptyUnsafeIndex.1 dataArrayNonEmptyUnsafeIndex.2

end PureScript.Backend.Optimizer.Semantics.Foreign
