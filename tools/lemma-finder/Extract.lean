import Lean

/-!
One tab-separated line for each documented-size declaration Lean can see:
name, kind, module, line, signature, docstring. Names and types come from the environment, so
names made by `to_additive` or `simps` are there too.

    lake env lean --run Extract.lean <out file> <module prefix, or ""> <tasks>
-/

open Lean Meta

def roots : List Name := [`Mathlib, `Batteries, `Init]
/-- Tactic and metaprogramming modules: no mathematics in them. -/
def skipped : List Name :=
  [`Mathlib.Tactic, `Mathlib.Lean, `Mathlib.Util, `Batteries.Tactic, `Batteries.Lean,
   `Batteries.Linter, `Batteries.Util, `Init.Grind, `Init.Meta]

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
  | _ => none

def generatedInstance : Name → Bool
  | .str _ s => s.startsWith "inst" && ((s.drop 4).toString.toList.head?.map Char.isUpper).getD true
  | _ => true

def line (env : Environment) (n : Name) (i : ConstantInfo) (m : Name) :
    CoreM (Option String) := do
  let some kind := kindOf env n i | return none
  if kind == "instance" && generatedInstance n then return none
  let some r ← findDeclarationRanges? n | return none
  let sig ← try
      let (stx, _) ← MetaM.run' <| PrettyPrinter.delabCore (.const n (i.levelParams.map mkLevelParam))
        (delab := PrettyPrinter.Delaborator.delabConstWithSignature (universes := false))
      pure (← PrettyPrinter.ppTerm ⟨stx⟩).pretty
    catch _ => return none
  let doc := (← findDocString? env n).getD ""
  return some ("\t".intercalate [toString n, kind, toString m, toString r.range.pos.line,
    oneLine sig 1200, oneLine doc 600])

unsafe def main (args : List String) : IO Unit := do
  let [out, pre, tasks] := args | throw <| IO.userError "usage: <out> <module prefix> <tasks>"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Mathlib }] {} (loadExts := true)
  let mods := env.header.moduleNames
  let mut all : Array (Name × ConstantInfo × Name) := #[]
  for h : k in [0:mods.size] do
    let m := mods[k]
    unless roots.contains m.getRoot && !skipped.any (·.isPrefixOf m) do continue
    unless pre == "" || pre.toName.isPrefixOf m do continue
    let d := env.header.moduleData[k]!
    for n in d.constNames, i in d.constants do
      if n.isInternalDetail || isPrivateName n || Linter.isDeprecated env n then continue
      all := all.push (n, i, m)
  let size := all.size / tasks.toNat! + 1
  let work (lo : Nat) : IO (Array String) := do
    let mut acc := #[]
    for (n, i, m) in all.extract lo (lo + size) do
      let opts := Options.empty.set `pp.maxSteps 20000
      -- A fresh state each time: caches must not grow over a hundred thousand types.
      let (s, _) ← (line env n i m).toIO
        { fileName := "", fileMap := default, options := opts, maxHeartbeats := 0 } { env }
      if let some s := s then acc := acc.push s
    return acc
  let jobs ← (List.range tasks.toNat!).mapM fun t => IO.asTask (work (t * size)) .dedicated
  let h ← IO.FS.Handle.mk (out ++ ".part") .write
  let mut count := 0
  for j in jobs do
    for s in (← IO.ofExcept (← IO.wait j)) do
      h.putStrLn s
      count := count + 1
  h.flush
  IO.FS.rename (out ++ ".part") out
  IO.eprintln s!"{count} records from {all.size} constants"
