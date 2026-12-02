import Obj3.Front.Commands
open Obj3

def defaultPrelude : String := "../source/obj3/prelude/obj3sp.obj"

def main (args : List String) : IO UInt32 := do
  let mut prelude := defaultPrelude
  let mut files : Array String := #[]
  let mut trace := false
  let mut cert := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--prelude" :: p :: r => prelude := p; rest := r
    | "--trace" :: r => trace := true; rest := r
    | "--cert" :: r => cert := true; rest := r
    | f :: r => files := files.push f; rest := r
    | [] => pure ()
  let act : TopM Unit := do
    -- the prelude is read quietly
    modify fun s => { s with quiet := true }
    let _ ← runFile prelude
    modify fun s => { s with includeBool := true, cur := none, quiet := false, traceSteps := trace, certify := cert }
    IO.println "OBJ> "
    for f in files do
      runFile f
  let ((), _) ← act.run {}
  return 0
