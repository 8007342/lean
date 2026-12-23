import Lean
/-!
# Does the receipt of a replay cover every declaration in the compiled files?

    lake env lean --run CheckReceipts.lean <receipt file> <proof module>=<statement module> [...]

A separate reading of the same files as `ReplayOnce.lean`, and on purpose without any of its code: it decides by the
folder of a compiled file, not by a list of library names, which modules are ours. Every declaration of ours behind
a proof must be in the receipt with the same content, `accepted`, or skipped for a reason that is true of it.

Prints one tab-separated line per proof: module, `complete` or `incomplete`, the modules of ours behind the proof
and the statement (commas), reason. The format of a receipt is described in `ReplayOnce.lean`.
-/
open Lean

/-- Modules of ours that `start` reaches, found breadth first, with what their compiled files declare. -/
def behind (ours : System.FilePath) (start : Name) : IO (Array (Name × ModuleData)) := do
  let mut found : Array (Name × ModuleData) := #[]
  let mut queued : Std.HashSet Name := {start}
  let mut queue := #[start]
  let mut i := 0
  while h : i < queue.size do
    let m := queue[i]
    i := i + 1
    let file ← IO.FS.realPath (← findOLean m)
    unless ours.toString.isPrefixOf file.toString do continue
    let (data, _) ← readModuleData file
    found := found.push (m, data)
    for d in data.imports do
      unless queued.contains d.module do
        queued := queued.insert d.module
        queue := queue.push d.module
  return found

/-- The line that the receipt must hold for one declaration. -/
def expected (proof module : Name) (c : ConstantInfo) : String :=
  let value : UInt64 := match c with
    | .thmInfo v => v.value.hash
    | .defnInfo v => v.value.hash
    | .opaqueInfo v => v.value.hash
    | _ => 0
  let outcome := if c.isUnsafe then "skipped:unsafe" else if c.isPartial then "skipped:partial" else "accepted"
  "\t".intercalate [toString proof, toString module, String.quote (toString c.name), toString (mixHash c.type.hash value), outcome]

def main : List String → IO UInt32
  | file :: pairs => do
    initSearchPath (← findSysroot)
    let ours ← IO.FS.realPath (".lake" / "build" / "lib" / "lean")
    let mut receipt : Std.HashMap String (Std.HashSet String) := {}
    let mut twice := false
    for l in (← IO.FS.lines file) do
      let proof := (l.splitOn "\t").headD ""
      let lines := receipt.getD proof {}
      if lines.contains l then twice := true
      receipt := receipt.insert proof (lines.insert l)
    let mut bad := twice
    for pair in pairs do
      let [proof, stmt] := pair.splitOn "=" | throw <| .userError s!"not <proof>=<statement>: {pair}"
      let own ← behind ours proof.toName
      let lines := receipt.getD proof {}
      let mut count := 0
      let mut reason := if twice then "the receipt has a line twice" else ""
      if own.isEmpty then reason := "the proof is not one of our compiled files"
      for (m, data) in own do
        if data.constNames != data.constants.map (·.name) then reason := s!"{m} lists other names than it declares"
        for c in data.constants do
          count := count + 1
          unless lines.contains (expected proof.toName m c) do reason := s!"no matching line for {c.name} of {m}"
      if reason == "" && count != lines.size then reason := s!"{lines.size} lines for {count} declarations"
      let all := (own ++ (← behind ours stmt.toName)).foldl (fun (s : Std.HashSet Name) x => s.insert x.1) {}
      if reason != "" then bad := true
      IO.println s!"{proof}\t{if reason == "" then "complete" else "incomplete"}\t{",".intercalate (all.toList.map toString)}\t{(reason.replace "\n" " ").replace "\t" " "}"
    return if bad then 1 else 0
  | [] => do
    IO.eprintln "usage: lake env lean --run CheckReceipts.lean <receipt file> <proof module>=<statement module> ..."
    return 2
