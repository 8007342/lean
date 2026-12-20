import Lean

/-!
# Does a proof prove the trusted statement, with only the standard axioms?

    lake env lean --run CheckProof.lean <decl> <statement module> <proof module>

Prints one tab-separated line: level, axioms, untrusted modules, reason. Lists use commas.
Levels: `ok`, `has-sorry`, `extra-axioms`, `rejected`. `ok` is not yet "proved":
`scripts/check_proofs.lua` also replays every untrusted module through the kernel.

The two modules are loaded into separate environments. Axioms are found by walking the proof
terms here, not by trusting anything the proof file recorded about itself.
-/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Libraries pinned by `lean-toolchain` and `lake-manifest.json`. -/
def trustedRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
   `ImportGraph, `LeanSearchClient, `Cli]

/-- `<Project>.Defs.*` is trusted too: the runner checks those files against the lock. -/
def trusted (m : Name) : Bool :=
  trustedRoots.contains m.getRoot || (m.components.drop 1).head? == some `Defs

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def constsOf (i : ConstantInfo) : Array Name :=
  i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    ++ (match i with
        | .inductInfo v => v.ctors.toArray
        | _ => #[])

/-- Everything reachable from `start`, going only through constants where `enter` holds. -/
partial def reach (env : Environment) (start : Array Name) (enter : Name → Bool) :
    Except Name NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | return .error c
    if enter c then todo := todo ++ constsOf i
  return .ok seen

structure Verdict where
  level : String
  axioms : List Name := []
  modules : List Name := []
  reason : String := ""

def check (stmtEnv proofEnv : Environment) (decl : Name) : Verdict := Id.run do
  let modules := (proofEnv.header.moduleNames.filter (!trusted ·)).toList
  let reject (r : String) : Verdict := { level := "rejected", modules, reason := r }
  let some s := stmtEnv.find? decl | return reject "the statement file does not declare it"
  let some p := proofEnv.find? decl | return reject "the proof file does not declare it"
  unless s matches .thmInfo _ do return reject "the trusted statement is not a theorem"
  -- Axioms first, so that `sorry` and user axioms are named even when something else is wrong too.
  let used ← match reach proofEnv #[decl] (fun _ => true) with
    | .error c => return reject s!"cannot look inside {c}"
    | .ok cs => pure cs
  let axioms := used.toList.filter fun c => (proofEnv.find? c).any (· matches .axiomInfo _)
  let extra := axioms.filter (!standardAxioms.contains ·)
  let fail (level reason : String) : Verdict := { level, axioms, modules, reason }
  if used.toList.any fun c => (proofEnv.find? c).any (·.isUnsafe) then
    return fail "rejected" "uses an unsafe declaration"
  unless s.levelParams == p.levelParams && s.type == p.type do
    return fail "rejected" "the statement differs from the trusted one"
  -- Equal types can still mean different things if the proof file redefines a name they mention.
  for (env, side) in [(stmtEnv, "statement"), (proofEnv, "proof")] do
    match reach env s.type.getUsedConstants
        (fun c => (moduleOf env c).components.drop 1 |>.head? |>.isEqSome `Defs) with
    | .error c => return fail "rejected" s!"cannot look inside {c}"
    | .ok cs =>
      for c in cs.toList do
        unless trusted (moduleOf env c) do
          return fail "rejected" s!"the {side} uses {c}, defined in {moduleOf env c}"
        if c == ``sorryAx then return fail "rejected" s!"the {side} itself contains sorry"
  if extra.contains ``sorryAx then return fail "has-sorry" "depends on sorry"
  unless extra.isEmpty do
    return fail "extra-axioms" s!"axioms beyond the standard three: {extra}"
  unless p matches .thmInfo _ do return fail "rejected" "the proof is not a theorem"
  return { level := "ok", axioms, modules }

unsafe def main : List String → IO UInt32
  | [decl, stmt, proof] => do
    initSearchPath (← findSysroot)
    let load (m : String) := importModules #[{ module := m.toName }] {} (loadExts := false)
    let v ← try pure (check (← load stmt) (← load proof) decl.toName)
      catch _ => pure { level := "rejected", reason := "the statement or the proof did not build" }
    let commas (ns : List Name) := ",".intercalate (ns.map toString)
    IO.println s!"{v.level}\t{commas v.axioms}\t{commas v.modules}\t{v.reason}"
    return 0
  | _ => do
    IO.eprintln "usage: lake env lean --run CheckProof.lean <decl> <statement module> <proof module>"
    return 2
