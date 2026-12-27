import Lean

/-!
# What does each proof here use?

    cd lean && lake env lean --run ../tools/graph/Uses.lean LeanBoard.Proofs.A LeanBoard.Proofs.B …

`tools/graph/make.lua` calls this and writes `lean/graph.json`. It reads compiled files only.

For every declaration that a person wrote in the modules `LeanBoard.*` behind these proofs, this prints the constants in
its type and value (`ConstantInfo.getUsedConstantsAsSet`). Lean also makes helper declarations (`foo._proof_1`,
`foo.match_1`, …). A reader cannot find those in the source, so a use of a helper of ours counts as a use of
everything inside it. Of Mathlib, only theorems that a person wrote are printed, and no instances, each with its
file, its lines and its docstring.

Tab-separated lines:

    D  key  kind  module  line           a declaration of ours; key is `module:name`, kind is `theorem` or `def`
    O  key  key                          the first uses the second (both ours)
    M  key  theorem                      our declaration uses this Mathlib theorem directly
    T  theorem  module  line  end  docstring
-/

open Lean

def ours (m : Name) : Bool := (`LeanBoard).isPrefixOf m

def oneLine (s : String) : String :=
  " ".intercalate ((s.split fun c => c == '\n' || c == '\t' || c == ' ').toList.map (·.toString) |>.filter (· ≠ ""))

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (args.toArray.map fun a => { module := a.toName }) {} (loadExts := true)
  let moduleOf (c : Name) : Name :=
    match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let range (c : Name) : Option DeclarationRange := (declRangeExt.find? (level := .server) env c).map (·.range)
  -- Made by Lean: an instance from a `deriving` clause (it does not start its line), and the syntax of a tactic macro.
  let made (c : Name) : Bool :=
    let parts := (privateToUserName c).components.map (·.toString)
    (parts.any (·.startsWith "inst") && (range c).any (·.pos.column > 0))
      || (parts.getLast?.any (·.startsWith "tactic") && (env.find? c).any (·.type.isConstOf ``ParserDescr))
  -- Written by a person: it has a place in the source and a name without generated parts.
  let written (c : Name) : Bool :=
    (range c).isSome && !(privateToUserName c).isInternalDetail && !(env.isProjectionFn c)
      && !(env.find? c matches some (.ctorInfo _)) && !(env.find? c matches some (.recInfo _))
      && !made c
  let key (c : Name) : String := s!"{moduleOf c}:{privateToUserName c}"
  let mut theorems : NameSet := {}
  let own := (env.header.moduleNames.zip env.header.moduleData).filter (ours ·.1)
  for c in own.flatMap (·.2.constNames) do
    unless written c do continue
    let some info := env.find? c | continue
    let kind := if info matches ConstantInfo.thmInfo _ then "theorem" else "def"
    IO.println s!"D\t{key c}\t{kind}\t{moduleOf c}\t{(range c).get!.pos.line}"
    let mut seen : NameSet := {}
    let mut todo : List Name := info.getUsedConstantsAsSet.toList
    while !todo.isEmpty do
      let u := todo.head!
      todo := todo.tail!
      if seen.contains u || u == c then continue
      seen := seen.insert u
      let some i := env.find? u | throw <| IO.userError s!"no constant {u}"
      let m := moduleOf u
      if ours m then
        if written u then IO.println s!"O\t{key c}\t{key u}"
        else todo := i.getUsedConstantsAsSet.toList ++ todo
      else if m.getRoot == `Mathlib && i matches ConstantInfo.thmInfo _ && written u
          && !(Meta.instanceExtension.getState env).instanceNames.contains u then
        IO.println s!"M\t{key c}\t{u}"
        theorems := theorems.insert u
  for t in theorems.toList do
    let doc ← findDocString? env t
    let (a, b) := match range t with | some r => (r.pos.line, r.endPos.line) | none => (0, 0)
    IO.println s!"T\t{t}\t{moduleOf t}\t{a}\t{b}\t{oneLine (doc.getD "")}"
  return 0
