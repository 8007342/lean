import Lean

/-!
# Do many proofs prove their trusted statements, with only the standard axioms?

    lake env lean --run CheckStatements.lean <decl>=<statement module>=<proof module> ...

The question and the answers of `CheckProof.lean`, for many proofs on one loaded Mathlib. `CheckProof` loads it once per
proof. Here the libraries are loaded once, and the files of a proof are read as data and looked up beside them.
**This is the check of `check_proofs.lua --fast`; `CheckProof.lean` stays the judge of `kernel-checked`.** Every full run
does both and fails when they differ, so keep the two in step.

Prints one tab-separated line per proof: proof module, level, axioms, untrusted modules, reason. Where two files declare
the same theorem, both proofs are searched for axioms.
-/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def libraries : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
   `ImportGraph, `LeanSearchClient, `Cli]

def isDefs (m : Name) : Bool := (m.components.drop 1).head? == some `Defs

/-- Every module of our own behind `m`, and the library modules they import. -/
partial def visit (m : Name) (acc : Array (Name × ModuleData) × NameSet) : IO (Array (Name × ModuleData) × NameSet) := do
  if libraries.contains m.getRoot then return (acc.1, acc.2.insert m)
  if acc.1.any (·.1 == m) then return acc
  let (data, _) ← readModuleData (← findOLean m)
  if data.isModule then throw <| .userError "the module system is not read here"
  let mut a := (acc.1.push (m, data), acc.2)
  for i in data.imports do a ← visit i.module a
  return a

structure Job where
  decl : Name
  stmt : Name
  proof : Name
  files : Array (Name × ModuleData)

/-- The constants of our own files, each with its module. More than one only for a theorem that two files declare. -/
abbrev Own := Std.HashMap Name (List (Name × ConstantInfo))

structure Verdict where
  level : String
  axioms : List Name := []
  modules : List Name := []
  reason : String := ""

def notBuilt : Verdict := { level := "rejected", reason := "the statement or the proof did not build" }

/-- As when Lean imports the files: a name may come twice only as a theorem with the same statement. -/
def collect (base : Environment) (files : Array (Name × ModuleData)) : Option Own := Id.run do
  let mut own : Own := {}
  let same (a b : ConstantInfo) : Bool := match a, b with
    | .thmInfo a, .thmInfo b => a.type == b.type && a.levelParams == b.levelParams
    | _, _ => false
  for (m, data) in files do
    for n in data.constNames, c in data.constants do
      let old := own.getD n []
      if old.any (!same ·.2 c) || (base.find? n).any (!same · c) then return none
      own := own.insert n (old ++ [(m, c)])
  return some own

def constsOf (i : ConstantInfo) : Array Name :=
  i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    ++ (match i with
        | .inductInfo v => v.ctors.toArray
        | _ => #[])

def lookup (base : Environment) (own : Own) (c : Name) : List ConstantInfo :=
  (base.find? c).toList ++ (own.getD c []).map (·.2)

partial def reach (find : Name → List ConstantInfo) (start : Array Name) (enter : Name → Bool) :
    Except Name NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let is := find c
    if is.isEmpty then return .error c
    if enter c then for i in is do todo := todo ++ constsOf i
  return .ok seen

structure Statement where
  info : Option ConstantInfo
  own : Array Name
  defs : List Name

partial def readStatement (module decl : Name) : IO (Except String Statement) := do
  let (data, _) ← readModuleData (← findOLean module)
  if data.isModule then return .error "the statement file uses the module system, which this check does not read"
  let mut defs : List Name := []
  let mut todo := data.imports.map (·.module)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if libraries.contains m.getRoot || defs.contains m then continue
    unless isDefs m do return .error s!"the statement imports {m}, which is not trusted"
    defs := m :: defs
    todo := todo ++ (← readModuleData (← findOLean m)).1.imports.map (·.module)
  return .ok { info := data.constants.find? (·.name == decl), own := data.constNames, defs }

def judge (base : Environment) (job : Job) (stmt : Statement) : Verdict := Id.run do
  let some own := collect base job.files | return notBuilt
  let modules := (job.files.map (·.1)).toList.filter (!isDefs ·)
  let find := lookup base own
  let reject (r : String) : Verdict := { level := "rejected", modules, reason := r }
  let some s := stmt.info | return reject "the statement file does not declare it"
  let some p := (find job.decl).head? | return reject "the proof file does not declare it"
  unless s matches .thmInfo _ do return reject "the trusted statement is not a theorem"
  let used ← match reach find #[job.decl] (fun _ => true) with
    | .error c => return reject s!"cannot look inside {c}"
    | .ok cs => pure cs.toList
  let axioms := used.filter fun c => (find c).any (· matches .axiomInfo _)
  let extra := axioms.filter (!standardAxioms.contains ·)
  let fail (level reason : String) : Verdict := { level, axioms, modules, reason }
  if used.any fun c => (find c).any (·.isUnsafe) then return fail "rejected" "uses an unsafe declaration"
  unless s.levelParams == p.levelParams && s.type == p.type do
    return fail "rejected" "the statement differs from the trusted one"
  let homes (c : Name) : List Name := (own.getD c []).map (·.1)
  match reach find s.type.getUsedConstants (fun c => (homes c).any isDefs) with
  | .error c => return fail "rejected" s!"cannot look inside {c}"
  | .ok cs =>
    for c in cs.toList do
      for m in homes c do
        unless isDefs m do return fail "rejected" s!"the proof uses {c}, defined in {m}"
      if stmt.own.contains c then return fail "rejected" s!"the statement file itself defines {c}"
      for m in homes c do
        unless stmt.defs.contains m do
          return fail "rejected" s!"the proof takes {c} from {m}, which the statement does not use"
      if c == ``sorryAx then return fail "rejected" "the statement itself contains sorry"
  if extra.contains ``sorryAx then return fail "has-sorry" "depends on sorry"
  unless extra.isEmpty do return fail "extra-axioms" s!"axioms beyond the standard three: {extra}"
  unless p matches .thmInfo _ do return fail "rejected" "the proof is not a theorem"
  return { level := "ok", axioms, modules }

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut jobs : Array (String × Option Job) := #[]
  let mut libs : NameSet := {}
  for a in args do
    let [decl, stmt, proof] := (a.splitOn "=") | do
      IO.eprintln "usage: lake env lean --run CheckStatements.lean <decl>=<statement module>=<proof module> ..."
      return 2
    try
      let (files, l) ← visit proof.toName (#[], {})
      libs := l.toList.foldl (·.insert ·) libs
      jobs := jobs.push (proof, some { decl := decl.toName, stmt := stmt.toName, proof := proof.toName, files })
    catch _ => jobs := jobs.push (proof, none)
  let base ← importModules (libs.toList.toArray.map fun m => { module := m }) {} (loadExts := false)
  let tasks ← jobs.mapM fun (proof, job) => do
    let t ← IO.asTask (prio := .dedicated) do
      let some job := job | return notBuilt
      try
        match ← readStatement job.stmt job.decl with
        | .ok s => return judge base job s
        | .error reason => return { level := "rejected", reason }
      catch _ => return notBuilt
    return (proof, t)
  for (proof, t) in tasks do
    let v ← IO.ofExcept t.get
    let commas (ns : List Name) := ",".intercalate (ns.map toString)
    IO.println s!"{proof}\t{v.level}\t{commas v.axioms}\t{commas v.modules}\t{v.reason}"
  return 0
