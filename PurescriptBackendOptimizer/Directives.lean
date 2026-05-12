module
public import Std.Data.HashMap
public import Std.Data.HashSet
public import PurescriptBackendOptimizer.CoreFn.Basic
public import PurescriptBackendOptimizer.Syntax
public import PurescriptBackendOptimizer.Pair
public import PurescriptBackendOptimizer.Analysis
public import PurescriptLanguageCstParser.Types.PType.Basic
public import PurescriptBackendOptimizer.Semantics
public import NonEmpty.StringTrimmed.Basic
@[expose] public section

namespace PurescriptBackendOptimizer.Directives

open PurescriptBackendOptimizer.CoreFn
open PurescriptBackendOptimizer.Syntax
open PurescriptLanguageCstParser.Types (Ident ModuleName SourcePos)
open NonEmpty.ArrayUtil
open NonEmpty.ArrayCorrectByConstruction
open NonEmpty.String
open PurescriptBackendOptimizer.Analysis
open PurescriptBackendOptimizer.Semantics
open NonEmpty.StringTrimmed

/-- Inserts or updates an inline directive in the map. -/
def insertDirective (ref : EvalRef) (acc : InlineAccessor) (dir : InlineDirective) (m : InlineDirectiveMap) : InlineDirectiveMap :=
  match m.findIdx? (fun (r, _) => r == ref) with
  | some i =>
    let (r, accs) := m[i]!
    let accs' := match accs.findIdx? (fun (a, _) => a == acc) with
      | some j => accs.set! j (acc, dir)
      | none   => accs.push (acc, dir)
    m.set! i (r, accs')
  | none => m.push (ref, #[(acc, dir)])

/-- Parse a qualified module identifier like "Module.Name.ident".
    The last dot-separated segment starting with lowercase is the identifier. -/
def parseModuleQualifiedIdent (s : String) : Option (Qualified Ident) := do
  let parts := s.splitOn "."
  let identStr ← parts.getLast?
  if identStr.front?.map (·.isLower) == some true then
    let modStr := String.intercalate "." (parts.dropLast)
    let moduleName := if modStr.isEmpty then none else some (NonEmptyStringTrimmed.fromString! modStr).toNonEmptyString
    let value := (NonEmptyStringTrimmed.fromString! identStr).toNonEmptyString
    some { moduleName, value }
  else none

/-- Parse the inline accessor suffix from remaining tokens.
    Formats: (nothing) = InlineRef, "." label = InlineProp, ".." label = InlineSpineProp. -/
def parseInlineAccessor (tokens : List String) : Option (InlineAccessor × List String) :=
  match tokens with
  | [] => some (.InlineRef, [])
  | ".." :: prop :: rest => some (.InlineSpineProp prop, rest)
  | tok :: rest =>
    if tok.startsWith "." && tok.length > 1 then
      some (.InlineProp (tok.drop 1).toString, rest)
    else
      some (.InlineRef, tokens)

/-- Parse the inline directive keyword (always, never, default, or arity=N). -/
def parseInlineDirective (tokens : List String) : Option InlineDirective :=
  match tokens with
  | ["always"]  => some .InlineAlways
  | ["never"]   => some .InlineNever
  | ["default"] => some .InlineDefault
  | [arityStr]  =>
    if arityStr.startsWith "arity=" then
      (arityStr.drop 6).toNat?.map .InlineArity
    else none
  | _ => none

/-- Parse a single directive line into an EvalRef, Accessor, and Directive. -/
def parseDirectiveLine (line : String) : Option (Except String (EvalRef × InlineAccessor × InlineDirective)) := do
  let trimmed ← NonEmptyStringTrimmed.fromString? line
  let s := trimmed.toString
  if s.startsWith "--" || s.startsWith "//" then none
  else
    let tokens := s.splitOn " " |>.filter (!·.isEmpty)
    match tokens with
    | [] => none
    | qualTok :: rest =>
      match parseModuleQualifiedIdent qualTok with
      | none => some (.error s!"Cannot parse qualified ident: {qualTok}")
      | some qual =>
        match parseInlineAccessor rest with
        | none => some (.error s!"Cannot parse accessor in: {s}")
        | some (acc, rest') =>
          match parseInlineDirective rest' with
          | none => some (.error s!"Cannot parse directive in: {s}")
          | some dir => some (.ok (.EvalExtern qual, acc, dir))

structure DirectiveFileResult where
  errors : Array (String × String)
  directives : InlineDirectiveMap
  deriving Inhabited

/-- Parse a directive file content line by line. -/
def parseDirectiveFile (content : String) : DirectiveFileResult :=
  let lines := content.splitOn "\n"
  lines.foldl (fun result line =>
    match parseDirectiveLine line with
    | some (.error msg) => { result with errors := result.errors.push (line, msg) }
    | some (.ok (ref, acc, dir)) => { result with directives := insertDirective ref acc dir result.directives }
    | none => result
  ) { errors := #[], directives := #[] }

structure DirectiveHeaderResult where
  errors : Array (String × String)
  locals : InlineDirectiveMap
  exports : InlineDirectiveMap
  deriving Inhabited

/-- Helper to parse the @inline comment line logic. -/
def parseInlineCommentLine (modName : ModuleName) (lineStr : String) (result : DirectiveHeaderResult) : DirectiveHeaderResult :=
  if lineStr.startsWith "export " then
    let identStr := (lineStr.drop 7).trimAscii.toString
    let tokens := identStr.splitOn " " |>.filter (!·.isEmpty)
    match tokens with
    | identTok :: rest =>
      let parsed := do
        let (acc, rest') ← parseInlineAccessor rest
        let dir ← parseInlineDirective rest'
        pure (acc, dir)
      match parsed with
      | some (acc, dir) =>
        let val := (NonEmptyStringTrimmed.fromString! identTok).toNonEmptyString
        let ref : EvalRef := .EvalExtern { moduleName := some modName, value := val }
        { result with exports := insertDirective ref acc dir result.exports }
      | none => result
    | _ => result
  else
    match parseDirectiveLine lineStr with
    | some (.error msg) => { result with errors := result.errors.push (lineStr, msg) }
    | some (.ok (ref, acc, dir)) => { result with locals := insertDirective ref acc dir result.locals }
    | none => result

/-- Parse directive headers from module comments. -/
def parseDirectiveHeader (modName : ModuleName) (comments : Array Comment) : DirectiveHeaderResult :=
  comments.foldl (fun result comment =>
    match comment with
    | .LineComment str =>
      let parsed := do
        let trimmed ← NonEmptyStringTrimmed.fromString? str
        let s := trimmed.toString
        if s.startsWith "@inline" then
          some (s.drop 7 |>.trimAscii.toString)
        else none
      match parsed with
      | some lineStr => parseInlineCommentLine modName lineStr result
      | none => result
    | _ => result
  ) { errors := #[], locals := #[], exports := #[] }

end PurescriptBackendOptimizer.Directives
