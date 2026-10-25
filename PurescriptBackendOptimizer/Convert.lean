module
import PurescriptBackendOptimizer.Analysis
import PurescriptBackendOptimizer.CoreFn.Basic
import PurescriptBackendOptimizer.Directives
import PurescriptBackendOptimizer.Semantics
import PurescriptBackendOptimizer.Syntax
import Std.Data.HashSet
public import Batteries.Data.HashMap
public import Std.Data.HashSet

namespace PurescriptBackendOptimizer.Convert

open PurescriptBackendOptimizer.Directives
open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Syntax
open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open NonEmpty.ArrayUtil
open NonEmpty.ArrayCorrectByConstruction
open NonEmpty.String
open PurescriptBackendOptimizer.Analysis
open PurescriptBackendOptimizer.Semantics
open NonEmpty.StringTrimmed

abbrev OptimizationSteps := Array (Qualified Ident × Array BackendExpr)
abbrev NeutralExpr := BackendExpr

structure BackendBindingGroup where
  recursive : Bool
  bindings : Array (Ident × NeutralExpr)

structure BackendModule where
  name : ModuleName
  comments : Array Comment
  imports : Std.HashSet ModuleName
  dataTypes : Std.HashMap ProperName DataTypeMeta
  bindings : Array BackendBindingGroup
  exports : Std.HashSet Ident
  reExports : Std.HashSet ReExport
  «foreign» : Std.HashSet Ident
  implementations : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  directives : InlineDirectiveMap

structure ConvertEnv where
  analyzeCustom : Ctx → BackendSyntax BackendExpr → Option BackendAnalysis
  currentLevel : Nat
  currentModule : ModuleName
  dataTypes : Std.HashMap ProperName DataTypeMeta
  toLevel : Std.HashMap Ident Level
  implementations : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  moduleImplementations : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl)
  optimizationSteps : OptimizationSteps
  directives : InlineDirectiveMap
  foreignSemantics : Std.HashMap (Qualified Ident) ForeignEval
  rewriteLimit : Nat
  traceIdents : Std.HashSet (Qualified Ident)
  traceModules : Std.HashSet ModuleName
  failOnBinding : Option (ModuleName × String)
  failOnPhase : Option (ModuleName × String)

private def traceModuleEnabled (env : ConvertEnv) : Bool :=
  env.traceModules.contains env.currentModule

private def checkPhaseProbe (env : ConvertEnv) (phase : String) : Unit :=
  match env.failOnPhase with
  | some (modName, phaseName) =>
      if env.currentModule == modName && phaseName == phase then
        panic! s!"Reached phase probe {env.currentModule.toString}:{phase}"
      else
        ()
  | none => ()

structure TopLevelExt where
  dataTypes : Std.HashMap ProperName DataTypeMeta
  directives : InlineDirectiveMap

private def mkExpr (syn : BackendSyntax BackendExpr) : BackendExpr :=
  .ExprSyntax default syn

private partial def freeze : BackendExpr → BackendAnalysis × NeutralExpr
  | .ExprSyntax ann syn =>
      (ann, .ExprSyntax ann (syn.map fun expr => (freeze expr).2))
  | .ExprRewrite ann rw =>
      match rw with
      | .RewriteInline ident level binding body =>
          let (_, binding') := freeze binding
          let (_, body') := freeze body
          (ann, .ExprSyntax ann (.Let ident level binding' body'))
      | .RewriteUncurry ident level args binding body =>
          let (_, binding') := freeze binding
          let (_, body') := freeze body
          let args' : Array LocalRef := args.map fun (ident', level') => { ident := ident', level := level' }
          (ann, .ExprSyntax ann (.Let ident level (.ExprSyntax ann (.UncurriedAbs args' binding')) body'))
      | .RewriteStop qual =>
          (ann, .ExprSyntax ann (.Var qual))
      | .RewriteUnpackOp ident level op body =>
          let (_, body') := freeze body
          match op with
          | .UnpackRecord props =>
              (ann, .ExprSyntax ann (.Let ident level (.ExprSyntax ann (.Lit (.LitRecord (props.map fun p => { key := p.key, value := (freeze p.value).2 })))) body'))
          | .UnpackUpdate hd props =>
              let (_, hd') := freeze hd
              (ann, .ExprSyntax ann (.Let ident level (.ExprSyntax ann (.Update hd' (props.map fun p => { key := p.key, value := (freeze p.value).2 }))) body'))
          | .UnpackArray exprs =>
              (ann, .ExprSyntax ann (.Let ident level (.ExprSyntax ann (.Lit (.LitArray (exprs.map fun e => (freeze e).2)))) body'))
          | .UnpackData qual ct proper tag values =>
              (ann, .ExprSyntax ann (.Let ident level (.ExprSyntax ann (.CtorSaturated qual ct proper tag (values.map fun (n, e) => (n, (freeze e).2)))) body'))
      | .RewriteDistBranchesLet ident level branches deflt body =>
          let (_, deflt') := freeze deflt
          let (_, body') := freeze body
          let branches' : Array (Pair BackendExpr) := branches.map fun p => Pair.mk (freeze p.fst).2 (freeze p.snd).2
          let branchesNE := NonEmptyArray.fromArray! branches'
          (ann, .ExprSyntax ann (.Let ident level (.ExprSyntax ann (.Branch branchesNE deflt')) body'))
      | .RewriteDistBranchesOp branches deflt op =>
          let branches' : Array (Pair BackendExpr) := branches.map fun p => Pair.mk (freeze p.fst).2 (freeze p.snd).2
          let (_, deflt') := freeze deflt
          let branchesNE := NonEmptyArray.fromArray! branches'
          let syn :=
            match op with
            | .DistApp args => .App (.ExprSyntax ann (.Branch branchesNE deflt')) (NonEmptyArray.fromArray! (args.map fun e => (freeze e).2))
            | .DistUncurriedApp args => .UncurriedApp (.ExprSyntax ann (.Branch branchesNE deflt')) (args.map fun e => (freeze e).2)
            | .DistAccessor acc => .Accessor (.ExprSyntax ann (.Branch branchesNE deflt')) acc
            | .DistPrimOp1 op1 => .PrimOp (.Op1 op1 (.ExprSyntax ann (.Branch branchesNE deflt')))
            | .DistPrimOp2L op2 rhs => .PrimOp (.Op2 op2 (.ExprSyntax ann (.Branch branchesNE deflt')) (freeze rhs).2)
            | .DistPrimOp2R lhs op2 => .PrimOp (.Op2 op2 (freeze lhs).2 (.ExprSyntax ann (.Branch branchesNE deflt')))
          (ann, .ExprSyntax ann syn)

private def inferCtorType (dataTypes : Std.HashMap ProperName DataTypeMeta) (typeName : ProperName) : ConstructorType :=
  match dataTypes.get? typeName with
  | some dt =>
      if dt.constructors.size <= 1 then .ProductType else .SumType
  | none => .ProductType

def extractConstructors (decls : Array (Bind Ann)) : Array (ProperName × (Ident × Array String)) :=
  decls.foldl (fun acc bind =>
    match bind with
    | .NonRec (.mk _ _ (.ExprConstructor _ typeName ctor fieldNames)) =>
        acc.push (typeName, (ctor, fieldNames))
    | .Rec bindings =>
        bindings.foldl (fun acc' binding =>
          match binding with
          | .mk _ _ (.ExprConstructor _ typeName ctor fieldNames) =>
              acc'.push (typeName, (ctor, fieldNames))
          | _ => acc') acc
    | _ => acc
  ) #[]

def buildDataTypes (ctors : Array (ProperName × (Ident × Array String))) : Std.HashMap ProperName DataTypeMeta :=
  ctors.foldl (fun acc (typeName, (ctor, fields)) =>
    match acc.get? typeName with
    | some existing =>
        let newCtors := existing.constructors.insert ctor { fields, tag := existing.constructors.size }
        acc.insert typeName { constructors := newCtors, size := existing.size }
    | none =>
        let constructors : Std.HashMap Ident CtorMeta := (∅ : Std.HashMap Ident CtorMeta).insert ctor { fields, tag := 0 }
        acc.insert typeName { constructors, size := 1 }
  ) ∅

private def qualifyVar (env : ConvertEnv) (qual : Qualified Ident) : Qualified Ident :=
  match qual with
  | { moduleName := none, value } =>
      match env.toLevel.get? value with
      | some _ => qual
      | none => { moduleName := some env.currentModule, value }
  | { moduleName := some mn, value } =>
      if mn == env.currentModule then
        match env.toLevel.get? value with
        | some _ => { moduleName := none, value }
        | none => qual
      else
        qual

private def withLocal (env : ConvertEnv) (ident : Ident) : Level × ConvertEnv :=
  let level : Level := Int.ofNat env.currentLevel
  (level, { env with currentLevel := env.currentLevel + 1, toLevel := env.toLevel.insert ident level })

private def freshCaseIdent (env : ConvertEnv) : Ident :=
  nes!"$case" ++ toString env.currentLevel

private partial def collectExprDeps (bound : Std.HashSet Level) : BackendExpr → Std.HashSet (Qualified Ident)
  | .ExprSyntax _ syn =>
      match syn with
      | .Var qual => ((∅ : Std.HashSet (Qualified Ident))).insert qual
      | .Local _ level =>
          if bound.contains level then ∅ else ∅
      | .Lit lit =>
          match lit with
          | .LitInt _ | .LitNumber _ | .LitString _ | .LitChar _ | .LitBoolean _ => ∅
          | .LitArray values => values.foldl (fun acc value => acc.union (collectExprDeps bound value)) ∅
          | .LitRecord props => props.foldl (fun acc prop => acc.union (collectExprDeps bound prop.value)) ∅
      | .App abstraction arguments =>
          arguments.toArr.foldl
            (fun acc arg => acc.union (collectExprDeps bound arg))
            (collectExprDeps bound abstraction)
      | .UncurriedApp abstraction arguments
      | .UncurriedEffectApp abstraction arguments =>
          arguments.foldl
            (fun acc arg => acc.union (collectExprDeps bound arg))
            (collectExprDeps bound abstraction)
      | .Abs arguments body =>
          let bound' := arguments.toArr.foldl (fun acc ref => acc.insert ref.level) bound
          collectExprDeps bound' body
      | .UncurriedAbs arguments body
      | .UncurriedEffectAbs arguments body =>
          let bound' := arguments.foldl (fun acc ref => acc.insert ref.level) bound
          collectExprDeps bound' body
      | .Accessor expression _ => collectExprDeps bound expression
      | .Update expression updates =>
          updates.foldl
            (fun acc prop => Std.HashSet.union acc (collectExprDeps bound prop.value))
            (collectExprDeps bound expression)
      | .CtorSaturated name _ _ _ fields =>
          fields.foldl
            (fun acc (_, value) => Std.HashSet.union acc (collectExprDeps bound value))
            (((∅ : Std.HashSet (Qualified Ident)).insert name))
      | .CtorDef _ _ _ _ => ∅
      | .Let _ level value body
      | .EffectBind _ level value body =>
          let bound' := bound.insert level
          Std.HashSet.union (collectExprDeps bound value) (collectExprDeps bound' body)
      | .LetRec level bindings body =>
          let bound' := bound.insert level
          let bindingDeps := bindings.toArr.foldl (fun acc (_, value) => Std.HashSet.union acc (collectExprDeps bound' value)) (∅ : Std.HashSet (Qualified Ident))
          Std.HashSet.union bindingDeps (collectExprDeps bound' body)
      | .EffectPure value
      | .EffectDefer value => collectExprDeps bound value
      | .Branch branches default =>
          branches.toArr.foldl
            (fun acc branch => Std.HashSet.union (Std.HashSet.union acc (collectExprDeps bound branch.fst)) (collectExprDeps bound branch.snd))
            (collectExprDeps bound default)
      | .PrimOp op =>
          match op with
          | .Op1 _ value => collectExprDeps bound value
          | .Op2 _ left right => collectExprDeps bound left |>.union (collectExprDeps bound right)
      | .PrimEffect effect =>
          match effect with
          | .EffectRefNew value => collectExprDeps bound value
          | .EffectRefRead ref => collectExprDeps bound ref
          | .EffectRefWrite ref value => Std.HashSet.union (collectExprDeps bound ref) (collectExprDeps bound value)
      | .PrimUndefined
      | .Fail _ => ∅
  | .ExprRewrite _ rw =>
      match rw with
      | .RewriteInline _ level value body =>
          Std.HashSet.union (collectExprDeps bound value) (collectExprDeps (bound.insert level) body)
      | .RewriteUncurry _ level args value body =>
          let bound' := args.foldl (fun acc (_, argLevel) => acc.insert argLevel) (bound.insert level)
          Std.HashSet.union (collectExprDeps bound' value) (collectExprDeps bound' body)
      | .RewriteStop qual => ((∅ : Std.HashSet (Qualified Ident))).insert qual
      | .RewriteUnpackOp _ level op body =>
          let bound' := bound.insert level
          let opDeps :=
            match op with
            | .UnpackRecord props => props.foldl (fun acc prop => Std.HashSet.union acc (collectExprDeps bound prop.value)) (∅ : Std.HashSet (Qualified Ident))
            | .UnpackUpdate expression updates =>
                updates.foldl
                  (fun acc prop => Std.HashSet.union acc (collectExprDeps bound prop.value))
                  (collectExprDeps bound expression)
            | .UnpackArray elements => elements.foldl (fun acc elem => Std.HashSet.union acc (collectExprDeps bound elem)) (∅ : Std.HashSet (Qualified Ident))
            | .UnpackData name _ _ _ fields =>
                fields.foldl (fun acc (_, value) => Std.HashSet.union acc (collectExprDeps bound value)) (((∅ : Std.HashSet (Qualified Ident)).insert name))
          Std.HashSet.union opDeps (collectExprDeps bound' body)
      | .RewriteDistBranchesLet _ level branches value body =>
          let bound' := bound.insert level
          let branchDeps :=
            branches.foldl
              (fun acc branch => Std.HashSet.union (Std.HashSet.union acc (collectExprDeps bound branch.fst)) (collectExprDeps bound branch.snd))
              (collectExprDeps bound value)
          Std.HashSet.union branchDeps (collectExprDeps bound' body)
      | .RewriteDistBranchesOp branches default op =>
          let branchDeps :=
            branches.foldl
              (fun acc branch => acc.union (collectExprDeps bound branch.fst) |>.union (collectExprDeps bound branch.snd))
              (collectExprDeps bound default)
          let opDeps :=
            match op with
            | .DistApp arguments
            | .DistUncurriedApp arguments =>
                arguments.foldl (fun acc arg => acc.union (collectExprDeps bound arg)) ∅
            | .DistAccessor _ => ∅
            | .DistPrimOp1 _ => ∅
            | .DistPrimOp2L _ right => collectExprDeps bound right
            | .DistPrimOp2R left _ => collectExprDeps bound left
          branchDeps.union opDeps

private partial def collectApps : Expr Ann → Expr Ann × Array (Expr Ann)
  | .ExprApp _ abstraction argument =>
      let (head, args) := collectApps abstraction
      (head, args.push argument)
  | expr => (expr, #[])

private def eqLiteralExpr (scrutinee : BackendExpr) : Literal BackendExpr → Option BackendExpr
  | .LitInt value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpIntOrd .OpEq) scrutinee (mkExpr (.Lit (.LitInt value)))))
  | .LitNumber value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpNumberOrd .OpEq) scrutinee (mkExpr (.Lit (.LitNumber value)))))
  | .LitString value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpStringOrd .OpEq) scrutinee (mkExpr (.Lit (.LitString value)))))
  | .LitChar value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpCharOrd .OpEq) scrutinee (mkExpr (.Lit (.LitChar value)))))
  | .LitBoolean value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpBooleanOrd .OpEq) scrutinee (mkExpr (.Lit (.LitBoolean value)))))
  | _ => none

private def eqBinderLiteralExpr (scrutinee : BackendExpr) : Literal (Binder Ann) → Option BackendExpr
  | .LitInt value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpIntOrd .OpEq) scrutinee (mkExpr (.Lit (.LitInt value)))))
  | .LitNumber value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpNumberOrd .OpEq) scrutinee (mkExpr (.Lit (.LitNumber value)))))
  | .LitString value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpStringOrd .OpEq) scrutinee (mkExpr (.Lit (.LitString value)))))
  | .LitChar value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpCharOrd .OpEq) scrutinee (mkExpr (.Lit (.LitChar value)))))
  | .LitBoolean value =>
      some <| mkExpr (.PrimOp (.Op2 (.OpBooleanOrd .OpEq) scrutinee (mkExpr (.Lit (.LitBoolean value)))))
  | _ => none
private def lookupCtorFields (env : ConvertEnv) (ty : Qualified ProperName) (ctor : Qualified Ident) : Array String :=
  match env.implementations.get? ctor with
  | some (_, .ExternCtor _ _ _ _ fields) => fields
  | _ =>
      match env.dataTypes.get? ty.value with
      | some dt =>
          match dt.constructors.get? ctor.value with
          | some ctorMeta => ctorMeta.fields
          | none => #[]
      | none => #[]

private def letBindAnon (env : ConvertEnv) (value : BackendExpr) (k : Level → ConvertEnv → BackendExpr) : BackendExpr :=
  let ident := freshCaseIdent env
  let (lvl, env') := withLocal env ident
  mkExpr (.Let (some ident) lvl value (k lvl env'))

mutual
  private partial def compileBinder (env : ConvertEnv) (scrutinee : BackendExpr)
    (binder : Binder Ann) (success : ConvertEnv → BackendExpr) (fallback : BackendExpr) : BackendExpr :=
  match binder with
  | .BinderNull _ => success env
  | .BinderVar _ ident =>
      let (lvl, env') := withLocal env ident
      mkExpr (.Let (some ident) lvl scrutinee (success env'))
  | .BinderNamed _ ident inner =>
      let (lvl, env') := withLocal env ident
      let localRef := mkExpr (.Local (some ident) lvl)
      mkExpr (.Let (some ident) lvl scrutinee (compileBinder env' localRef inner success fallback))
  | .BinderLit _ lit =>
      match lit with
      | .LitArray elems =>
          let cond := mkExpr (.PrimOp (.Op2 (.OpIntOrd .OpEq)
            (mkExpr (.PrimOp (.Op1 .OpArrayLength scrutinee)))
            (mkExpr (.Lit (.LitInt elems.size)))))
          let inner :=
            compileBinderList env
              ((elems.mapIdx fun idx b => (mkExpr (.Accessor scrutinee (.GetIndex (Int.ofNat idx))), b)).toList)
              success
              fallback
          mkExpr (.Branch (NonEmptyArray.singleton { fst := cond, snd := inner }) fallback)
      | .LitRecord fields =>
          compileBinderList env
            (fields.toList.map fun field => (mkExpr (.Accessor scrutinee (.GetProp field.key)), field.value))
            success
            fallback
      | _ =>
          match eqBinderLiteralExpr scrutinee lit with
          | some cond => mkExpr (.Branch (NonEmptyArray.singleton { fst := cond, snd := success env }) fallback)
          | none => fallback
  | .BinderConstructor ann tyName ctorName args =>
      match ann.meta with
      | some .IsNewtype =>
          match args[0]? with
          | some arg => compileBinder env scrutinee arg success fallback
          | none => fallback
      | some (.IsConstructor ctorType _) =>
          let ctorFields := lookupCtorFields env tyName ctorName
          let argPairs :=
            ((Array.zip args ctorFields).mapIdx fun idx (arg, field) =>
              (mkExpr (.Accessor scrutinee (.GetCtorField ctorName ctorType tyName.value ctorName.value field (Int.ofNat idx))), arg)
            ).toList
          let inner := compileBinderList env argPairs success fallback
          match ctorType with
          | .ProductType => inner
          | .SumType =>
              let cond := mkExpr (.PrimOp (.Op1 (.OpIsTag ctorName) scrutinee))
              mkExpr (.Branch (NonEmptyArray.singleton { fst := cond, snd := inner }) fallback)
      | _ => fallback

  private partial def compileBinderList (env : ConvertEnv) (pairs : List (BackendExpr × Binder Ann))
    (success : ConvertEnv → BackendExpr) (fallback : BackendExpr) : BackendExpr :=
  match pairs with
  | [] => success env
  | (scrutinee, binder) :: rest =>
      compileBinder env scrutinee binder (fun env' => compileBinderList env' rest success fallback) fallback

  private partial def compileGuards (env : ConvertEnv) (guards : Array (Guard Ann)) (fallback : BackendExpr) : BackendExpr :=
  guards.foldr (init := fallback) fun g next =>
    match g with
    | .mk pred body =>
        mkExpr (.Branch (NonEmptyArray.singleton { fst := toBackendExpr env pred, snd := toBackendExpr env body }) next)

  private partial def compileCaseAlternative (env : ConvertEnv) (scrutinees : Array BackendExpr)
    (alt : CaseAlternative Ann) (fallback : BackendExpr) : BackendExpr :=
  match alt with
  | .mk binders guard =>
      let pairs := (scrutinees.zip binders).toList
      match guard with
      | .Unconditional body =>
          compileBinderList env pairs (fun env' => toBackendExpr env' body) fallback
      | .Guarded guards =>
          compileBinderList env pairs (fun env' => compileGuards env' guards fallback) fallback

  private partial def toBackendExpr (env : ConvertEnv) : Expr Ann → BackendExpr
    | .ExprVar _ qual =>
        match qualifyVar env qual with
        | { moduleName := none, value } =>
            match env.toLevel.get? value with
            | some level => mkExpr (.Local (some value) level)
            | none => mkExpr (.Var { moduleName := some env.currentModule, value })
        | { moduleName := some mn, value := ident } =>
            if mn.toString == "Prim" && ident.toString == "undefined" then
              mkExpr .PrimUndefined
            else
              mkExpr (.Var { moduleName := some mn, value := ident })
    | .ExprLit _ literal =>
        mkExpr (.Lit (literal.map (toBackendExpr env)))
    | .ExprConstructor _ typeName ctor fieldNames =>
        mkExpr (.CtorDef (inferCtorType env.dataTypes typeName) typeName ctor fieldNames)
    | .ExprAccessor _ expr fieldName =>
        mkExpr (.Accessor (toBackendExpr env expr) (.GetProp fieldName))
    | .ExprUpdate _ expr updates =>
        mkExpr (.Update (toBackendExpr env expr) (updates.map fun prop => { key := prop.key, value := toBackendExpr env prop.value }))
    | .ExprAbs _ arg body =>
        let (level, env') := withLocal env arg
        mkExpr (.Abs (NonEmptyArray.singleton { ident := some arg, level := level }) (toBackendExpr env' body))
    | expr@(.ExprApp _ _ _) =>
        let (head, args) := collectApps expr
        match head with
        | .ExprVar _ { moduleName := some mn, value := ident } =>
            if mn.toString == "Partial.Unsafe" && ident.toString == "unsafePartial" then
              match args.toList with
              | [] => toBackendExpr env head
              | fn :: rest =>
                  let args' := (#[mkExpr .PrimUndefined] ++ rest.toArray.map (toBackendExpr env))
                  match NonEmptyArray.fromArray? args' with
                  | some nea => mkExpr (.App (toBackendExpr env fn) nea)
                  | none => toBackendExpr env fn
            else
              let args' := args.map (toBackendExpr env)
              match NonEmptyArray.fromArray? args' with
              | some nea => mkExpr (.App (toBackendExpr env head) nea)
              | none => toBackendExpr env head
        | _ =>
            let args' := args.map (toBackendExpr env)
            match NonEmptyArray.fromArray? args' with
            | some nea => mkExpr (.App (toBackendExpr env head) nea)
            | none => toBackendExpr env head
    | .ExprLet _ binds body =>
        toBackendLet env binds body
    | .ExprCase _ caseExprs alts =>
        let rec bindCaseExprs (env : ConvertEnv) (exprs : List (Expr Ann)) (scrutinees : Array BackendExpr) : BackendExpr :=
          match exprs with
          | [] =>
              alts.foldr
                (fun alt fallback => compileCaseAlternative env scrutinees alt fallback)
                (mkExpr (.Fail "Failed pattern match"))
          | expr :: rest =>
              letBindAnon env (toBackendExpr env expr) fun lvl env' =>
                bindCaseExprs env' rest (scrutinees.push (mkExpr (.Local none lvl)))
        bindCaseExprs env caseExprs.toList #[]

  private partial def toBackendLet (env : ConvertEnv) (binds : Array (Bind Ann)) (body : Expr Ann) : BackendExpr :=
    let rec go (env : ConvertEnv) (rest : List (Bind Ann)) : BackendExpr :=
      match rest with
      | [] => toBackendExpr env body
      | bind :: tail =>
          match bind with
          | .NonRec (.mk _ ident expr) =>
              let (level, env') := withLocal env ident
              mkExpr (.Let (some ident) level (toBackendExpr env expr) (go env' tail))
          | .Rec bindings =>
              let idents := bindings.map (fun binding => match binding with | .mk _ ident _ => ident)
              let baseLevel : Level := Int.ofNat env.currentLevel
              let env' :=
                { env with
                  currentLevel := env.currentLevel + bindings.size
                  toLevel := idents.foldl (fun levels ident => levels.insert ident baseLevel) env.toLevel
                }
              let recBindings := bindings.map (fun binding =>
                match binding with
                | .mk _ ident expr => (ident, toBackendExpr env' expr))
              mkExpr (.LetRec baseLevel (NonEmptyArray.fromArray! recBindings) (go env' tail))
    termination_by rest => rest.length
    decreasing_by
      simp_wf
    go env binds.toList
end

private partial def toBackendBinding (env : ConvertEnv) : Binding Ann → Ident × NeutralExpr
  | .mk _ ident expr => (ident, (freeze (toBackendExpr env expr)).2)

def inferTransitiveDirective (directives : InlineDirectiveMap) (impl : ExternImpl) :
    Option (Std.HashMap InlineAccessor InlineDirective) :=
  let emptyDirs : Std.HashMap InlineAccessor InlineDirective := ∅
  let fromImpl : Option (Std.HashMap InlineAccessor InlineDirective) :=
    match impl with
    | .ExternExpr _ (.ExprSyntax _ (.App (.ExprSyntax _ (.Var qual)) args)) =>
        match directives.get? (.EvalExtern qual) with
        | some dirs =>
            let newDirs :=
              dirs.foldl (fun acc entry =>
                match entry with
                | (key, dir) =>
                    match key, dir with
                | .InlineRef, .InlineArity n =>
                    acc.insert .InlineRef (.InlineArity (n - args.size))
                | .InlineSpineProp prop, _ =>
                    (acc.insert (.InlineProp prop) dir).insert (.InlineSpineProp prop) dir
                | _, _ => acc
              ) emptyDirs
            if newDirs.isEmpty then none else some newDirs
        | none => none
    | .ExternExpr _ (.ExprSyntax _ (.Accessor (.ExprSyntax _ (.App (.ExprSyntax _ (.Var qual)) _)) (.GetProp prop))) =>
        match directives.get? (.EvalExtern qual) with
        | some dirs =>
            match dirs.find? (fun x => x.1 == .InlineSpineProp prop) with
            | some (_, .InlineArity n) => some (emptyDirs.insert .InlineRef (.InlineArity n))
            | _ => none
        | none => none
    | _ => none
  fromImpl

def exprImports (currentModule : ModuleName) (expr : BackendExpr) : Std.HashSet ModuleName :=
  (collectExprDeps (∅ : Std.HashSet Level) expr).fold (fun acc dep =>
    match dep.moduleName with
    | some mn =>
        if mn == currentModule || isPrimModule mn then acc else acc.insert mn
    | none => acc
  ) ∅

private def traceBindingConvertStart (env : ConvertEnv) (ident : Ident) : Unit :=
  let _ :=
    match env.failOnBinding with
    | some (modName, bindingName) =>
        if env.currentModule == modName && ident.toString == bindingName then
          panic! s!"Reached binding probe {env.currentModule.toString}.{ident.toString}"
        else
          ()
    | none => ()
  if traceModuleEnabled env then
    (dbg_trace s!"[trace-module] convert begin {env.currentModule.toString}.{ident.toString}"; ())
  else
    ()

private def traceBindingConvertDone (env : ConvertEnv) (ident : Ident) : Unit :=
  if traceModuleEnabled env then
    (dbg_trace s!"[trace-module] convert done {env.currentModule.toString}.{ident.toString}"; ())
  else
    ()

def toBackendBindingGroup (env : ConvertEnv) : Bind Ann → BackendBindingGroup
  | .Rec bindings =>
      let idents := bindings.map (fun binding => match binding with | .mk _ ident _ => ident)
      let baseLevel : Level := Int.ofNat env.currentLevel
      let env' :=
        { env with
          currentLevel := env.currentLevel + bindings.size
          toLevel := idents.foldl (fun levels ident => levels.insert ident baseLevel) env.toLevel
        }
      { recursive := true
      , bindings := bindings.map (fun binding =>
          match binding with
          | .mk _ ident expr =>
              let _ := traceBindingConvertStart env ident
              let converted := toBackendExpr env' expr
              let _ := traceBindingConvertDone env ident
              (ident, (freeze converted).2))
      }
  | .NonRec binding =>
      match binding with
      | .mk _ ident expr =>
          let _ := traceBindingConvertStart env ident
          let converted := toBackendExpr env expr
          let _ := traceBindingConvertDone env ident
          { recursive := false, bindings := #[(ident, (freeze converted).2)] }

def optimizeTopLevelBinding (env : ConvertEnv)
    (implementations : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl))
    (binding : Ident × NeutralExpr) :
    (Ident × NeutralExpr) × (Qualified Ident) × (BackendAnalysis × ExternImpl) × OptimizationSteps :=
  let (ident, expr) := binding
  let qual : Qualified Ident := { moduleName := some env.currentModule, value := ident }
  let _ :=
    if traceModuleEnabled env then
      (dbg_trace s!"[trace-module] begin {env.currentModule.toString}.{ident.toString}"; ())
    else
      ()
  let semEnv : Env :=
    { currentModule := env.currentModule
    , locals := #[]
    , directives := env.directives
    , implementations := implementations.toArray
    }
  let ctx : Ctx :=
    { currentLevel := 0
    , lookupExtern := fun qual prop =>
        match implementations.get? qual with
        | some (analysis, impl) =>
            match prop with
            | none => some analysis
            | some propName =>
                match impl with
                | .ExternDict _ props =>
                    match props.find? (fun p => p.key == propName) with
                    | some prop => some prop.value.1
                    | none => some analysis
                | _ => some analysis
        | none => none
    , effect := false
    }
  let traceSteps := env.traceIdents.contains qual
  let skipOptimize :=
    (env.currentModule.toString == "Data.Lens.Traversal" && ident.toString == "iforOf") ||
    env.currentModule.toString == "Data.Semigroup.Foldable" ||
    env.currentModule.toString == "Data.String.NonEmpty.Internal" ||
    env.currentModule.toString == "Data.String.NonEmpty.CodeUnits" ||
    env.currentModule.toString == "Data.String.NonEmpty.CodePoints"
  let analyze : Ctx → BackendSyntax BackendExpr → BackendAnalysis :=
    fun ctx syn => PurescriptBackendOptimizer.Analysis.analyze ctx.lookupExtern syn
  let (steps, optimized) :=
    if skipOptimize then
      (#[], expr)
    else
      optimize traceSteps ctx analyze semEnv env.rewriteLimit expr
  let deps := collectExprDeps (∅ : Std.HashSet Level) optimized
  let _analysis : BackendAnalysis := { (default : BackendAnalysis) with deps := deps }
  let (frozenAnalysis, frozenExpr) := freeze optimized
  let impl : BackendAnalysis × ExternImpl :=
    match optimized with
    | .ExprSyntax ann (.Lit (.LitRecord props)) =>
        let dictProps :=
          props.map fun prop =>
            let (_, pFrozen) := freeze prop.value
            { key := prop.key, value := (HasAnalysis.analysisOf prop.value, pFrozen) }
        (ann, .ExternDict deps.toArray dictProps)
    | .ExprSyntax _ (.CtorSaturated _ ct ty tag fields) =>
        let ctorFields := lookupCtorFields env { moduleName := none, value := ty } qual
        let dtMeta : DataTypeMeta :=
          match env.dataTypes.get? ty with
          | some m => m
          | none => { constructors := ∅, size := 1 } -- Just stub for safety
        (frozenAnalysis, .ExternCtor dtMeta ct ty tag ctorFields)
    | _ =>
        (frozenAnalysis, .ExternExpr deps.toArray frozenExpr)
  let recordedSteps :=
    if steps.isEmpty then
      #[]
    else
      #[(qual, steps)]
  let _ :=
    if traceModuleEnabled env then
      (dbg_trace s!"[trace-module] done {env.currentModule.toString}.{ident.toString}"; ())
    else
      ()
  ((ident, frozenExpr), qual, impl, recordedSteps)

def optimizeModuleBindings (env : ConvertEnv) (groups : Array BackendBindingGroup) :
    Array BackendBindingGroup × Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl) × OptimizationSteps :=
  let allowTransitiveDirectives := env.currentModule.toString.startsWith "Snapshot."
  let initState :
      Array BackendBindingGroup ×
      Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl) ×
      OptimizationSteps ×
      InlineDirectiveMap :=
    (#[], env.implementations, #[], env.directives)
  let result := groups.foldl (fun (groupsAcc, implsAcc, stepsAcc, dirsAcc) group =>
    let (newBindings, newImpls, newStepsAcc, newDirsAcc) :=
      group.bindings.foldl (fun (bindingsAcc, localImplsAcc, localStepsAcc, localDirsAcc) binding =>
        let (binding', qual, impl, steps) := optimizeTopLevelBinding env localImplsAcc binding
        let nextDirs :=
          if allowTransitiveDirectives then
            match inferTransitiveDirective localDirsAcc impl.2 with
            | some dirs =>
                match localDirsAcc.get? (.EvalExtern qual) with
                | some oldDirs => localDirsAcc.insert (.EvalExtern qual) (dirs.fold (fun acc key value => acc.push (key, value)) oldDirs)
                | none => localDirsAcc.insert (.EvalExtern qual) dirs.toArray
            | none => localDirsAcc
          else
            localDirsAcc
        (bindingsAcc.push binding', localImplsAcc.insert qual impl, localStepsAcc ++ steps, nextDirs)
      ) (#[], implsAcc, stepsAcc, dirsAcc)
    (groupsAcc.push { group with bindings := newBindings }, newImpls, newStepsAcc, newDirsAcc)
  ) initState
  (result.1, result.2.1, result.2.2.1)

private def localBindingDeps (modName : ModuleName) (groups : Array BackendBindingGroup) :
    Std.HashMap (Qualified Ident) (Std.HashSet (Qualified Ident)) :=
  groups.foldl (fun acc group =>
    group.bindings.foldl (fun inner (ident, expr) =>
      inner.insert { moduleName := some modName, value := ident } (collectExprDeps (∅ : Std.HashSet Level) expr)
    ) acc
  ) ∅

private partial def closeNeededBindings (modName : ModuleName)
    (depMap : Std.HashMap (Qualified Ident) (Std.HashSet (Qualified Ident)))
    (needed : Std.HashSet (Qualified Ident)) : Std.HashSet (Qualified Ident) :=
  let next :=
    needed.fold (fun acc qual =>
      match depMap.get? qual with
      | some deps =>
          deps.fold (fun acc' dep =>
            match dep.moduleName with
            | some mn =>
                if mn == modName then acc'.insert dep else acc'
            | none => acc') acc
      | none => acc) needed
  if next.size == needed.size then next else closeNeededBindings modName depMap next

def filterUsedBindings (modName : ModuleName) (exports : Array Ident)
    (groups : Array BackendBindingGroup) :
    Array BackendBindingGroup × Std.HashSet (Qualified Ident) :=
  let depMap := localBindingDeps modName groups
  let initialNeeded :=
    exports.foldl (fun acc ident => acc.insert { moduleName := some modName, value := ident }) (∅ : Std.HashSet (Qualified Ident))
  let needed := closeNeededBindings modName depMap initialNeeded
  let keptGroups :=
    groups.foldl (fun acc group =>
      let keptBindings := group.bindings.filter (fun (ident, _) => needed.contains { moduleName := some modName, value := ident })
      if keptBindings.isEmpty then acc else acc.push { group with bindings := keptBindings }
    ) #[]
  (keptGroups, needed)

def toBackendModule (mod : Module Ann) (env : ConvertEnv) : OptimizationSteps × BackendModule :=
  let env := { env with currentModule := mod.name }
  let _ := checkPhaseProbe env "start"
  let directives := parseDirectiveHeader mod.name mod.comments
  let _ := checkPhaseProbe env "afterDirectives"
  let dataTypes := buildDataTypes (extractConstructors mod.decls)
  let _ := checkPhaseProbe env "afterDataTypes"
  let env' := { env with dataTypes }
  let _ := checkPhaseProbe env' "beforeRawBindings"
  let rawBindings := mod.decls.map (toBackendBindingGroup env')
  let _ := checkPhaseProbe env' "afterRawBindings"
  let (optimizedBindings, allImplementations, optimizationSteps) := optimizeModuleBindings env' rawBindings
  let _ := checkPhaseProbe env' "afterOptimizeBindings"
  let localExports := mod.exports.foldl (fun acc x => acc.insert x) (∅ : Std.HashSet Ident)
  let (keptBindings, neededLocals) := filterUsedBindings mod.name mod.exports optimizedBindings
  let _ := checkPhaseProbe env' "afterFilterBindings"
  let implementations :=
    allImplementations.fold (fun acc qual impl =>
      if neededLocals.contains qual then acc.insert qual impl else acc
    ) (∅ : Std.HashMap (Qualified Ident) (BackendAnalysis × ExternImpl))
  let usedImports :=
    keptBindings.foldl (fun acc group =>
      group.bindings.foldl (fun inner (_, expr) => inner.union (exprImports mod.name expr)) acc
    ) ∅
  ( optimizationSteps,
    { name := mod.name
    , comments := mod.comments
    , imports := usedImports
    , dataTypes
    , bindings := keptBindings
    , exports := localExports
    , reExports := mod.reExports.foldl (fun acc x => acc.insert x) ∅
    , «foreign» := mod.foreign.foldl (fun acc x => acc.insert x) ∅
    , implementations := implementations
    , directives := directives.exports
    } )

def toBackendTopLevelBindingGroups (binds : Array (Bind Ann)) (env : ConvertEnv) (_ext : TopLevelExt) : Array BackendBindingGroup :=
  binds.map (toBackendBindingGroup env)

end Convert
