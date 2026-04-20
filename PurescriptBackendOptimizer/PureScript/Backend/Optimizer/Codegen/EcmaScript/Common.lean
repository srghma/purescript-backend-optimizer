import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.CoreFn
import PurescriptBackendOptimizer.PureScript.Backend.Optimizer.Syntax
import Std.Data.HashSet

namespace PureScript.Backend.Optimizer.Codegen.EcmaScript.Common

open PureScript.Backend.Optimizer.CoreFn

private def esReservedNames : Array String :=
  #[ "AggregateError", "Array", "ArrayBuffer", "AsyncFunction", "AsyncGenerator", "AsyncGeneratorFunction"
    , "Atomics", "BigInt", "BigInt64Array", "BigUint64Array", "Boolean", "DataView", "Date", "Error"
    , "EvalError", "Float32Array", "Float64Array", "Function", "Generator", "GeneratorFunction", "Infinity"
    , "Int16Array", "Int32Array", "Int8Array", "Intl", "JSON", "Map", "Math", "NaN", "Number", "Object"
    , "Promise", "Proxy", "RangeError", "ReferenceError", "Reflect", "RegExp", "Set", "SharedArrayBuffer"
    , "String", "Symbol", "SyntaxError", "TypeError", "URIError", "Uint16Array", "Uint32Array", "Uint8Array"
    , "Uint8ClampedArray", "WeakMap", "WeakSet", "WebAssembly", "abstract", "arguments", "await", "boolean"
    , "break", "byte", "case", "catch", "char", "class", "const", "continue", "debugger", "default", "delete"
    , "do", "double", "else", "enum", "eval", "export", "extends", "false", "final", "finally", "float"
    , "for", "function", "get", "globalThis", "goto", "if", "implements", "import", "in", "instanceof"
    , "int", "interface", "let", "long", "native", "new", "null", "package", "private", "protected"
    , "public", "return", "set", "short", "static", "super", "switch", "synchronized", "this", "throw"
    , "throws", "transient", "true", "try", "typeof", "undefined", "var", "void", "volatile", "while"
    , "with", "yield"
    ].qsort (fun a b => a < b)

def esEscapeSpecial (s : String) : String :=
  if !s.any (fun c => not (c.isAlpha || c.isDigit || c == '_' || c == '$')) then
    s
  else
    s.foldl (fun acc c =>
      match c with
      | '\'' => acc.push '$' |>.push 'p'
      | '.' => acc.push '$' |>.push 'd'
      | _ =>
        if c.isAlpha || c.isDigit || c == '_' || c == '$' then
          acc.push c
        else
          acc.push '_') ""

def esEscapeIdent (s : String) : String :=
  if esReservedNames.binSearchContains s (fun a b => a < b) then
    "$$" ++ s
  else
    esEscapeSpecial s

def esEscapeString (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def esEscapeProp (prop : String) : Option String :=
  match prop.front? with
  | none => some "\"\""
  | some first =>
      if first.isAlpha || first == '_' || first == '$' then
        let safe := prop.toList.all (fun c => c.isAlpha || c.isDigit || c == '_' || c == '$')
        if safe then none else some (esEscapeString prop)
      else
        some (esEscapeString prop)

def esModuleName (mn : ModuleName) : String :=
  esEscapeIdent mn.name

end PureScript.Backend.Optimizer.Codegen.EcmaScript.Common
