import Lean
import Lean.Replay
/-!
# A kernel replay of many proofs on one loaded Mathlib

    lake env lean --run ReplayOnce.lean <receipt file> <proof module> [<proof module> ...]

`leanchecker` loads Mathlib again for every module it replays, about 3 s each. This loads it once and replays, for each
proof on a thread of its own, all modules outside the libraries (`Defs` too), imports first, with the same function
as `leanchecker`: `Lean.Kernel.Environment.replay`. The compiled files are only read: no code of a proof runs here.

Prints one tab-separated line per proof: module, `ok` or `rejected`, milliseconds, modules replayed, reason.
**`ok` is not "proved".** `scripts/check_proofs.lua` calls it `replayed`; only `leanchecker` gives `kernel-checked`.

The receipt has one line for each declaration in the replayed files: proof, module, quoted name, a hash of its type and
value, and `accepted`, `skipped:unsafe` or `skipped:partial`. "Accepted" is read back from the environment the kernel
built. `CheckReceipts.lean` compares it with the files, so a declaration that never reached the kernel is noticed.
-/
open Lean

def libraries : List Name := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
   `ImportGraph, `LeanSearchClient, `Cli]

structure OwnModule where
  name : Name
  data : ModuleData

/-- The modules of our own that `m` needs, imports first, and the library modules they import. -/
partial def visit (m : Name) (acc : Array OwnModule × NameSet × NameSet) : IO (Array OwnModule × NameSet × NameSet) := do
  let (mods, seen, libs) := acc
  if libraries.contains m.getRoot then return (mods, seen, libs.insert m)
  if seen.contains m then return acc
  let (data, _) ← readModuleData (← findOLean m)
  if data.isModule then throw <| .userError s!"{m} uses the module system, which this replay does not read"
  let mut a := (mods, seen.insert m, libs)
  for i in data.imports do a ← visit i.module a
  return (a.1.push { name := m, data }, a.2.1, a.2.2)

/-- Replays one module and returns the new environment and the receipt lines. -/
def replayModule (proof : Name) (env : Kernel.Environment) (m : OwnModule) : IO (Kernel.Environment × Array String) := do
  let mut new : Std.HashMap Name ConstantInfo := {}
  -- Two files may both hold a theorem that Lean made by itself, such as `f.eq_1`. `replay` passes over the second one
  -- without looking at its proof, so it goes to the kernel under a name of its own.
  let mut again : Std.HashMap Name TheoremVal := {}
  for n in m.data.constNames, c in m.data.constants do
    if new.contains n || again.contains n || c.name != n then throw <| .userError s!"{m.name} declares {n} twice"
    match env.find? n, c with
    | none, _ => new := new.insert n c
    | some (.thmInfo old), .thmInfo t =>
      unless old.type == t.type && old.levelParams == t.levelParams do
        throw <| .userError s!"{n} in {m.name} differs from the one in another file"
      again := again.insert n t
    | some _, _ => throw <| .userError s!"{n} in {m.name} was already declared in another file"
  let mut env ← env.replay new
  let copy (n : Name) : Name := `ReplayOnce.again ++ m.name ++ n
  for (n, t) in again.toList do
    match env.addDeclCore 0 0 (.thmDecl { t with name := copy n, all := [copy n] }) none with
    | .ok e => env := e
    | .error _ => throw <| .userError s!"the kernel refuses the proof of {n} in {m.name}, a name that another file declares too"
  let mut lines := #[]
  for n in m.data.constNames, c in m.data.constants do
    let outcome ←
      if c.isUnsafe then pure "skipped:unsafe"
      else if c.isPartial then pure "skipped:partial"
      else
        let same := match env.find? (if again.contains n then copy n else n), c with
          | some (.thmInfo k), .thmInfo t => k.type == t.type && k.value == t.value
          | some k, c => k == c
          | none, _ => false
        if same then pure "accepted" else throw <| .userError s!"{n} of {m.name} did not reach the kernel as it is in the file"
    let content := mixHash c.type.hash ((c.value? (allowOpaque := true)).map (·.hash) |>.getD 0)
    lines := lines.push s!"{proof}\t{m.name}\t{(toString n).quote}\t{content}\t{outcome}"
  return (env, lines)

unsafe def main : List String → IO UInt32
  | receipt :: proofs => do
    initSearchPath (← findSysroot)
    let mut libs : NameSet := {}
    let mut work : Array (Name × Except IO.Error (Array OwnModule)) := #[]
    for p in proofs do
      try
        let (mods, _, l) ← visit p.toName ({}, {}, {})
        work := work.push (p.toName, .ok mods)
        libs := l.toList.foldl (·.insert ·) libs
      catch e => work := work.push (p.toName, .error e)
    let base ← importModules (libs.toList.toArray.map fun m => { module := m }) {} (loadExts := false)
    let kernel := base.toKernelEnv
    let tasks ← work.mapM fun (p, mods) => do
      let t ← IO.asTask (prio := .dedicated) do
        let t0 ← IO.monoMsNow
        let mut env := kernel
        let mut lines := #[]
        let mods ← IO.ofExcept mods
        for m in mods do
          let (e, l) ← replayModule p env m
          env := e
          lines := lines ++ l
        return (lines, (← IO.monoMsNow) - t0, mods.size)
      return (p, t)
    let out ← IO.FS.Handle.mk receipt .write
    let mut bad := false
    for (p, t) in tasks do
      match t.get with
      | .ok (lines, ms, n) =>
        for l in lines do out.putStrLn l
        IO.println s!"{p}\tok\t{ms}\t{n}\t"
      | .error e =>
        bad := true
        IO.println s!"{p}\trejected\t0\t0\t{((toString e).replace "\n" " ").replace "\t" " "}"
    out.flush
    return if bad then 1 else 0
  | [] => do
    IO.eprintln "usage: lake env lean --run ReplayOnce.lean <receipt file> <proof module> ..."
    return 2
