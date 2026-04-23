import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Semantics

namespace PureScript.Backend.Optimizer.Directives

open PureScript.Backend.Optimizer.CoreFn
open PureScript.Backend.Optimizer.Semantics

-- String helpers using the new String.Slice API
private def strTrim (s : String) : String :=
  s.trimAscii.copy

private def strDropPrefix (s : String) (pre : String) : Option String :=
  if s.startsWith pre then some (s.drop pre.length).copy else none

-- Parse a qualified module identifier like "Module.Name.ident"
-- The last dot-separated segment starting with lowercase is the identifier
private def parseModuleQualifiedIdent (s : String) : Option (Qualified Ident) :=
  let parts := s.splitOn "."
  match parts.reverse with
  | [] => none
  | [single] =>
    if single.front?.map (·.isLower) == some true then
      some { moduleName := none, value := Ident.mk single }
    else none
  | ident :: rest =>
    if ident.front?.map (·.isLower) == some true then
      let modStr := String.intercalate "." rest.reverse
      some { moduleName := if modStr.isEmpty then none else some (ModuleName.mk modStr)
           , value := Ident.mk ident }
    else none

-- Parse the inline accessor suffix from remaining tokens
-- Formats: (nothing) = InlineRef, "." label = InlineProp, ".." "." label = InlineSpineProp
private def parseInlineAccessor (tokens : List String) : Option (InlineAccessor × List String) :=
  match tokens with
  | [] => some (.InlineRef, [])
  | ".." :: rest =>
    match rest with
    | prop :: rest2 => some (.InlineSpineProp prop, rest2)
    | [] => none
  | tok :: rest =>
    -- ".propName" format
    if tok.startsWith "." && tok.length > 1 then
      some (.InlineProp (tok.drop 1).copy, rest)
    else
      some (.InlineRef, tokens)

-- Parse the inline directive keyword
private def parseInlineDirective (tokens : List String) : Option InlineDirective :=
  match tokens with
  | ["always"] => some .InlineAlways
  | ["never"] => some .InlineNever
  | ["default"] => some .InlineDefault
  | [arityStr] =>
    -- "arity=N" format
    if arityStr.startsWith "arity=" then
      (arityStr.drop 6).toNat?.map .InlineArity
    else none
  | _ => none

def parseDirectiveLine (line : String)
    : Option (Except String (EvalRef × InlineAccessor × InlineDirective)) :=
  let trimmed := strTrim line
  if trimmed.isEmpty || trimmed.startsWith "--" || trimmed.startsWith "//" then
    none
  else
    let tokens := trimmed.splitOn " " |>.filter (fun s => !s.isEmpty)
    match tokens with
    | [] => none
    | qualTok :: rest =>
      match parseModuleQualifiedIdent qualTok with
      | none => some (.error s!"Cannot parse qualified ident: {qualTok}")
      | some qual =>
        match parseInlineAccessor rest with
        | none => some (.error s!"Cannot parse accessor in: {trimmed}")
        | some (acc, directiveTokens) =>
          match parseInlineDirective directiveTokens with
          | none => some (.error s!"Cannot parse directive in: {trimmed}")
          | some dir =>
            some (.ok (.EvalExtern qual, acc, dir))

structure DirectiveFileResult where
  errors : Array (String × String)
  directives : InlineDirectiveMap

def parseDirectiveFile (content : String) : DirectiveFileResult :=
  let lines := content.splitOn "\n"
  lines.foldl (fun result line =>
    match parseDirectiveLine line with
    | none => result
    | some (.error msg) =>
      { result with errors := result.errors.push (line, msg) }
    | some (.ok (ref, acc, dir)) =>
      { result with directives := insertDirective ref acc dir result.directives }
  ) { errors := #[], directives := (∅ : InlineDirectiveMap) }

structure DirectiveHeaderResult where
  errors : Array (String × String)
  locals : InlineDirectiveMap
  exports : InlineDirectiveMap

def parseDirectiveHeader (modName : ModuleName) (comments : Array Comment)
    : DirectiveHeaderResult :=
  comments.foldl (fun result comment =>
    match comment with
    | .LineComment str =>
      match strDropPrefix (strTrim str) "@inline" with
      | none => result
      | some rest =>
        let line := strTrim rest
        if line.startsWith "export " then
          let identStr := strTrim (line.drop 7).copy
          let tokens := identStr.splitOn " " |>.filter (fun s => !s.isEmpty)
          match tokens with
          | [] => result
          | identTok :: rest2 =>
            match parseInlineAccessor rest2 with
            | none => result
            | some (acc, directiveTokens) =>
              match parseInlineDirective directiveTokens with
              | none => result
              | some dir =>
                let ref : EvalRef := .EvalExtern { moduleName := some modName, value := Ident.mk identTok }
                { result with exports := insertDirective ref acc dir result.exports }
        else
          match parseDirectiveLine line with
          | none => result
          | some (.error msg) =>
            { result with errors := result.errors.push (line, msg) }
          | some (.ok (ref, acc, dir)) =>
            { result with locals := insertDirective ref acc dir result.locals }
    | _ => result
  ) { errors := #[], locals := (∅ : InlineDirectiveMap), exports := (∅ : InlineDirectiveMap) }

end PureScript.Backend.Optimizer.Directives
