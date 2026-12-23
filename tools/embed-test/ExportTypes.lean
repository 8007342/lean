import Lean

/-!
The corpus of our Mathlib index in the layout that Lean Finder was built with: one JSON object per line with name, kind,
typeFull (the type as Lean prints it) and docString, in the order of the names.

    lake env lean --run ExportTypes.lean <records.tsv> <out.jsonl> <tasks>
-/

open Lean Meta

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | _ => "definition"

def one (env : Environment) (n : Name) (text : String) : CoreM String := do
  let some i := env.find? n | throwError "no constant {text}"
  let type ← MetaM.run' (ppExpr i.type)
  let doc := (← findDocString? env n).map Json.str |>.getD .null
  return (Json.mkObj [("name", text), ("kind", kindOf i), ("typeFull", type.pretty), ("docString", doc)]).compress

unsafe def main (args : List String) : IO Unit := do
  let [records, out, tasks] := args | throw <| IO.userError "usage: <records.tsv> <out.jsonl> <tasks>"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Mathlib }] {} (loadExts := true)
  -- Names as printed: `toName` would read a quoted name wrongly.
  let mut byText : Std.HashMap String Name := {}
  for m in env.header.moduleData do
    for n in m.constNames do byText := byText.insert (toString n) n
  let names := ((← IO.FS.lines records).extract 1 (← IO.FS.lines records).size).filterMap fun l => (l.splitOn "\t").head?
  let names := names.filter (· ≠ "")
  let size := names.size / tasks.toNat! + 1
  let work (lo : Nat) : IO (Array String) := do
    let mut acc := #[]
    for t in names.extract lo (lo + size) do
      let some n := byText[t]? | throw <| IO.userError s!"unknown name {t}"
      let (s, _) ← (one env n t).toIO
        { fileName := "", fileMap := default, options := {}, maxHeartbeats := 0 } { env }
      acc := acc.push s
    return acc
  let jobs ← (List.range tasks.toNat!).mapM fun t => IO.asTask (work (t * size)) .dedicated
  let h ← IO.FS.Handle.mk (out ++ ".part") .write
  for j in jobs do for s in (← IO.ofExcept (← IO.wait j)) do h.putStrLn s
  h.flush
  IO.FS.rename (out ++ ".part") out
  IO.println s!"{names.size} records"
