import Lean

/-!
One tab-separated line for each theorem and definition of our own files: name, kind, module, line, signature,
docstring, `private` or `-`, what Lean says (`ok`, `sorry`, or `axioms` for one beyond the standard three), and
`refutes` for a theorem in `Tail.Refuted` that says `¬ P`, else `-`.

    lake env lean --run ExtractOwn.lean <out file> <folder with the compiled Tail files> <module> ...

`lemma-finder own` calls this for the files that changed. The modules must be compiled.
-/

open Lean Meta

/-- Defined outside the libraries, so its proof has to be looked into. -/
def ownModule (m : Name) : Bool := m.getRoot == `LeanBoard || m.getRoot == `Tail

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Follows the uses of `n` through our own files, and stops at the libraries: they have no `sorry`. -/
partial def verdict (env : Environment) (n : Name) : String := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[n]
  let mut res := "ok"
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | return "axioms"
    if i matches .axiomInfo _ then
      if c == ``sorryAx then return "sorry"
      unless standardAxioms.contains c do res := "axioms"
    if ownModule (moduleOf env c) then
      todo := todo ++ i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if let .inductInfo v := i then todo := todo ++ v.ctors.toArray
  return res

def oneLine (s : String) (max : Nat) : String :=
  let s := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (· ≠ ""))
  if s.length ≤ max then s else (s.take max).toString ++ " ..."

def kindOf (env : Environment) (n : Name) (i : ConstantInfo) : Option String :=
  match i with
  | .thmInfo _ => some "theorem"
  | .inductInfo _ => if isClass env n then some "class" else
      if isStructure env n then some "structure" else some "inductive"
  | .defnInfo d => if env.isProjectionFn n then none else
      if isInstanceCore env n then some "instance" else
      if d.hints.isAbbrev then some "abbrev" else some "def"
  | .axiomInfo _ => some "axiom"
  | _ => none

def line (env : Environment) (n : Name) (i : ConstantInfo) (m : Name) : CoreM (Option String) := do
  let user := (privateToUserName? n).getD n
  if user.isInternalDetail || isAuxRecursor env n || isNoConfusion env n then return none
  let some kind := kindOf env n i | return none
  let some r ← findDeclarationRanges? n | return none
  let tail := m.getRoot == `Tail
  -- `abbrev F01 : Prop := ...` only names a statement; the theorem about it shows it in full.
  if tail && kind == "abbrev" && i.type.isProp then return none
  let short (c : Name) : Bool := tail && moduleOf env c == m && (env.find? c).any (·.type.isProp)
  let (sig, refutes) ← MetaM.run' do
    let type ← if kind == "theorem" then deltaExpand i.type short else pure i.type
    let refutes := kind == "theorem" && (`Tail.Refuted).isPrefixOf m && type.isAppOf ``Not
    if type != i.type then
      return (s!"{user} : {(← ppExpr type).pretty}", refutes)
    let (stx, _) ← PrettyPrinter.delabCore (.const n (i.levelParams.map mkLevelParam))
      (delab := PrettyPrinter.Delaborator.delabConstWithSignature (universes := false))
    -- Lean marks a private name with a dagger; the record says `private` in a field of its own.
    return ((← PrettyPrinter.ppTerm ⟨stx⟩).pretty.replace s!"{user}✝" s!"{user}", refutes)
  let doc := (← findDocString? env n).getD ""
  return some ("\t".intercalate [toString user, kind, toString m, toString r.range.pos.line, oneLine sig 1200,
    oneLine doc 600, if isPrivateName n then "private" else "-", verdict env n, if refutes then "refutes" else "-"])

unsafe def main (args : List String) : IO Unit := do
  let out :: tail :: mods := args | throw <| IO.userError "usage: <out> <tail folder> <module> ..."
  initSearchPath (← findSysroot)
  searchPathRef.modify (· ++ [(tail : System.FilePath)])
  enableInitializersExecution
  let env ← importModules (#[{ module := `Mathlib }] ++ mods.toArray.map ({ module := ·.toName })) {} (loadExts := true)
  let h ← IO.FS.Handle.mk (out ++ ".part") .write
  for m in mods do
    let some k := env.getModuleIdx? m.toName | throw <| IO.userError s!"{m} was not loaded"
    let d := env.header.moduleData[k.toNat]!
    for n in d.constNames, i in d.constants do
      let opts := Options.empty.set `pp.maxSteps 20000
      let (s, _) ← (line env n i m.toName).toIO
        { fileName := "", fileMap := default, options := opts, maxHeartbeats := 0 } { env }
      if let some s := s then h.putStrLn s
  h.flush
  IO.FS.rename (out ++ ".part") out
