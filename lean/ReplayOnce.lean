import Lean
import Lean.Replay
/-!
# Prototype: a kernel replay of many proofs on one loaded Mathlib

    lake env lean --run ReplayOnce.lean <proof module> [<proof module> ...]

`leanchecker` loads Mathlib again for every module it replays, about 3 s each. This loads it once and replays, for each
proof on a thread of its own, all modules outside the libraries (`Defs` too), imports first, with the same function
as `leanchecker`: `Lean.Kernel.Environment.replay`. **It gives no verdict yet:** `proved` still comes from
`scripts/check_proofs.lua` with `leanchecker`. Design and measurements: `plan/bottlenecks.md`.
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
  if data.isModule then throw <| .userError s!"{m} uses the module system"
  let mut a := (mods, seen.insert m, libs)
  for i in data.imports do a ← visit i.module a
  return (a.1.push { name := m, data }, a.2.1, a.2.2)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  let mut libs : NameSet := {}
  let mut work := #[]
  for a in args do
    let (mods, _, l) ← visit a.toName (#[], {}, {})
    work := work.push (a.toName, mods)
    libs := l.toList.foldl (·.insert ·) libs
  let base ← importModules (libs.toList.toArray.map fun m => { module := m }) {} (loadExts := false)
  let kernel := base.toKernelEnv
  let t1 ← IO.monoMsNow
  IO.eprintln s!"load {t1 - t0} ms, {libs.toList.length} library imports, {args.length} proofs"
  let tasks ← work.mapM fun (p, mods) => do
    let t ← IO.asTask (prio := .dedicated) do
      let mut env := kernel
      let mut out := #[]
      for m in mods do
        let s ← IO.monoMsNow
        let mut new : Std.HashMap Name ConstantInfo := {}
        for n in m.data.constNames, c in m.data.constants do new := new.insert n c
        env ← env.replay new
        out := out.push (m.name, (← IO.monoMsNow) - s, m.data.constants.size)
      return out
    return (p, t)
  let mut bad := 0
  for (p, t) in tasks do
    match t.get with
    | .ok out =>
      IO.println s!"{p}\tok\t{out.foldl (· + ·.2.1) 0} ms\t{out.size} modules\tslowest {out.foldl (fun (a : Name × Nat × Nat) b => if b.2.1 > a.2.1 then b else a) (`none, 0, 0)}"
    | .error e => bad := bad + 1; IO.println s!"{p}\tREJECTED\t{(toString e).take 200}"
  IO.eprintln s!"replay {(← IO.monoMsNow) - t1} ms"
  return if bad = 0 then 0 else 1
