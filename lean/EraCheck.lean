import Lean

/-!
# Does a proof use only the mathematics on an allowlist?

    lake env lean --run EraCheck.lean <module> <allowlist file> [<declaration or namespace>...]

Walks every declaration of `<module>` (or only those under the names given) and, through types and values, every declaration of ours (a module under
`LeanBoard.`) that they use. Each constant that is not ours must be on the allowlist. Tactics leave their lemmas in
the term, so `simp`, `omega`, `ring` and `decide` are checked through what they put there. Constants of other
libraries are not entered: the list is about what our proofs use directly, not what Mathlib's proofs use.

Names that Lean makes for our own declarations (`match_1`, `proof_1`, `eq_1`, `_auxLemma.3`, private names) live
in our modules and are walked like ours. An equation lemma that Lean made in our module for a constant of another
library (`Nat.gcd.eq_1`) counts as that constant.

Allowlist: one fully qualified name per line, `prefix A.B.` for every name that starts so, `include <file>` for
another list (relative to this one), `#` for a comment. Prints `ok: N constants, all allowed` and exits 0, or one
line per forbidden constant with the declaration of ours that uses it first, and exits 1. Exit 2: bad input.
-/

open Lean

/-- Our modules. -/
def ourRoot : Name := `LeanBoard

structure Allow where
  names : NameSet := {}
  prefixes : Array String := #[]

def Allow.has (a : Allow) (c : Name) : Bool :=
  a.names.contains c || (let s := c.toString (escape := false); a.prefixes.any (s.startsWith ·))

partial def readAllow (path : System.FilePath) (acc : Allow) (depth : Nat := 0) : IO Allow := do
  if depth > 8 then throw <| IO.userError s!"{path}: includes nest too deep"
  let mut a := acc
  for raw in (← IO.FS.lines path) do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    match line.splitOn " " |>.filter (· ≠ "") with
    | ["prefix", p] => a := { a with prefixes := a.prefixes.push p }
    | ["include", f] => a ← readAllow ((path.parent.getD ".") / f) a (depth + 1)
    | [n] => a := { a with names := a.names.insert n.toName }
    | _ => throw <| IO.userError s!"{path}: cannot read the line `{raw}`"
  return a

def constsOf (i : ConstantInfo) : Array Name :=
  i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    ++ (match i with
        | .inductInfo v => v.ctors.toArray
        | _ => #[])

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Last components that Lean gives to the equation lemmas and unfolding theorems it makes. -/
def isEqnSuffix (s : String) : Bool :=
  s == "eq_def" || s == "_unfold" || s == "_sunfold" ||
    (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)

/-- A name that Lean made for a declaration of ours: `foo._proof_1_1`, `foo.match_2`, `_auxLemma.3`. -/
def isAux (c : Name) : Bool :=
  (privateToUserName? c |>.getD c).components.any fun
    | .str _ s => s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_"
    | _ => true

/-- Shows a name of ours without the private prefix. -/
def shown (c : Name) : String := (privateToUserName? c |>.getD c).toString

unsafe def main : List String → IO UInt32
  | mod :: allowPath :: only => do
    let only := only.map String.toName
    initSearchPath (← findSysroot)
    let allow ← try readAllow allowPath {}
      catch e => IO.eprintln s!"error: {e}"; return 2
    let env ← try importModules #[{ module := mod.toName }] {} (loadExts := false)
      catch e => IO.eprintln s!"error: cannot load {mod}: {e}"; return 2
    let some idx := env.getModuleIdx? mod.toName
      | IO.eprintln s!"error: {mod} is not loaded"; return 2
    let roots := (env.header.moduleData[idx.toNat]!).constNames.filter fun c =>
      only.isEmpty || only.any fun o => o.isPrefixOf (privateToUserName? c |>.getD c)
    if roots.isEmpty then IO.eprintln s!"error: no declaration of {mod} starts with {only}"; return 2
    let ours (c : Name) : Bool := ourRoot.isPrefixOf (moduleOf env c)
    -- Breadth first, in declaration order, so that "first" means the nearest use.
    let mut seen : NameSet := {}
    let mut queue : Array (Name × Name) := roots.map fun r => (r, r)
    let mut head := 0
    let mut walked := 0
    let mut foreign : Array Name := #[]
    let mut bad : Array (Name × Name) := #[]
    while head < queue.size do
      let (c, user) := queue[head]!
      head := head + 1
      if seen.contains c then continue
      seen := seen.insert c
      if ours c then
        -- An equation lemma of ours for a constant of another library stands for that constant.
        if let .str base s := c then
          if isEqnSuffix s && !base.isAnonymous && !ours base then
            queue := queue.push (base, user)
        let some i := env.find? c
          | IO.eprintln s!"error: cannot look inside {c}"; return 2
        walked := walked + 1
        -- Uses inside `foo.proof_1` or `_auxLemma.3` are reported as uses by the declaration that made them.
        let user' := if isAux c then user else c
        for d in constsOf i do
          unless seen.contains d do queue := queue.push (d, user')
      else
        foreign := foreign.push c
        unless allow.has c do bad := bad.push (c, user)
    if bad.isEmpty then
      IO.println s!"ok: {foreign.size} constants, all allowed ({walked} declarations of ours walked)"
      return 0
    IO.println s!"forbidden: {bad.size} of {foreign.size} constants ({walked} declarations of ours walked)"
    for (c, u) in bad.qsort (fun a b => a.1.toString < b.1.toString) do
      IO.println s!"  {c}\tused by {shown u}"
    return 1
  | _ => do
    IO.eprintln "usage: lake env lean --run EraCheck.lean <module> <allowlist file> [<declaration or namespace>...]"
    return 2
