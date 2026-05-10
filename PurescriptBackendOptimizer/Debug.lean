namespace PurescriptBackendOptimizer.Debug

def traceWhen (_ : Bool) (_ : α) (value : β) : β :=
  value

def spyWhen (_ : Bool) (value : α) : α :=
  value

def time (_ : String) (f : Unit → α) : α :=
  f ()

end Debug
