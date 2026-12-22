import Lean

/-!
# Does a proof prove the trusted statement, with only the standard axioms?

    lake env lean --run CheckProof.lean <decl> <statement module> <proof module>

Prints one tab-separated line: level, axioms, untrusted modules, reason. Lists use commas.
Levels: `ok`, `has-sorry`, `extra-axioms`, `rejected`. `ok` is not yet "proved":
`scripts/check_proofs.lua` also replays every untrusted module through the kernel.

Only the proof is loaded with Mathlib. Of the statement, the compiled file is read, and those of the `Defs` it
imports: a second Mathlib in one process cannot be mapped at its fixed address, so Lean copies all of it, and a few
checks at once ran out of memory. Axioms are found by walking the proof terms here, not by trusting anything the
proof file recorded about itself.
-/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Libraries pinned by `lean-toolchain` and `lake-manifest.json`. -/
def trustedRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
   `ImportGraph, `LeanSearchClient, `Cli]

/-- `<Project>.Defs.*` is trusted too: the runner checks those files against the lock. -/
def isDefs (m : Name) : Bool := (m.components.drop 1).head? == some `Defs

def trusted (m : Name) : Bool := trustedRoots.contains m.getRoot || isDefs m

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

/-- What the statement file says: its declaration, the names it declares itself, and the `Defs` modules behind it. -/
structure Statement where
  info : Option ConstantInfo
  own : Array Name
  defs : List Name

/-- Reads the statement's compiled file and follows its imports through `Defs`. -/
partial def readStatement (module decl : Name) : IO (Except String Statement) := do
  let (data, _) ← readModuleData (← findOLean module)
  if data.isModule then return .error "the statement file uses the module system, which this check does not read"
  let mut defs : List Name := []
  let mut todo := data.imports.map (·.module)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if trustedRoots.contains m.getRoot || defs.contains m then continue
    unless isDefs m do return .error s!"the statement imports {m}, which is not trusted"
    defs := m :: defs
    todo := todo ++ (← readModuleData (← findOLean m)).1.imports.map (·.module)
  return .ok { info := data.constants.find? (·.name == decl), own := data.constNames, defs }

def check (stmt : Statement) (proofEnv : Environment) (decl : Name) : Verdict := Id.run do
  let modules := (proofEnv.header.moduleNames.filter (!trusted ·)).toList
  let reject (r : String) : Verdict := { level := "rejected", modules, reason := r }
  let some s := stmt.info | return reject "the statement file does not declare it"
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
  -- Equal types can still mean different things if a name they mention is defined differently: by the proof file, by
  -- the statement file itself, or by a `Defs` file that the statement does not use.
  match reach proofEnv s.type.getUsedConstants (fun c => isDefs (moduleOf proofEnv c)) with
  | .error c => return fail "rejected" s!"cannot look inside {c}"
  | .ok cs =>
    for c in cs.toList do
      let m := moduleOf proofEnv c
      unless trusted m do return fail "rejected" s!"the proof uses {c}, defined in {m}"
      if stmt.own.contains c then return fail "rejected" s!"the statement file itself defines {c}"
      if isDefs m && !stmt.defs.contains m then
        return fail "rejected" s!"the proof takes {c} from {m}, which the statement does not use"
      if c == ``sorryAx then return fail "rejected" "the statement itself contains sorry"
  if extra.contains ``sorryAx then return fail "has-sorry" "depends on sorry"
  unless extra.isEmpty do
    return fail "extra-axioms" s!"axioms beyond the standard three: {extra}"
  unless p matches .thmInfo _ do return fail "rejected" "the proof is not a theorem"
  return { level := "ok", axioms, modules }

unsafe def main : List String → IO UInt32
  | [decl, stmt, proof] => do
    initSearchPath (← findSysroot)
    let v ← try
        -- The proof first, so that Mathlib gets its fixed address.
        let env ← importModules #[{ module := proof.toName }] {} (loadExts := false)
        match ← readStatement stmt.toName decl.toName with
        | .ok s => pure (check s env decl.toName)
        | .error reason => pure { level := "rejected", reason }
      catch _ => pure { level := "rejected", reason := "the statement or the proof did not build" }
    let commas (ns : List Name) := ",".intercalate (ns.map toString)
    IO.println s!"{v.level}\t{commas v.axioms}\t{commas v.modules}\t{v.reason}"
    return 0
  | _ => do
    IO.eprintln "usage: lake env lean --run CheckProof.lean <decl> <statement module> <proof module>"
    return 2
