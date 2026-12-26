import Lean

/-!
# Does a proof use only the mathematics on an allowlist?

    lake env lean --run EraCheck.lean <module> <allowlist file> [<declaration or namespace>...]

Walks every declaration of `<module>` (or only those under the names given) and, through types and values, every declaration of ours (a module under
`LeanBoard.`) that they use. Each constant that is not ours must be on the allowlist. Tactics leave their lemmas in
the term, so `simp`, `omega`, `ring` and `decide` are checked through what they put there. Constants of other
libraries are not entered: the list is about what our proofs use directly, not what Mathlib's proofs use.

Names that Lean makes for our own declarations (`match_1`, `proof_1`, `eq_1`, `_auxLemma.3`, private names) live
in our modules and are walked like ours. Local axioms are rejected even when their types use only permitted constants.
An equation lemma that Lean made in our module for a constant of another
library (`Nat.gcd.eq_1`) counts as that constant.

Allowlist: one fully qualified name per line, `prefix A.B.` for every name that starts so, `include <file>` for
another list (relative to this one), `allow plumbing` for the plumbing below, `leaf M.` for a library of ours that is trusted by its statements
(declarations in modules whose name starts with `M.` are allowed and not entered: a person checks each statement
against its source, and its proof may use any of Mathlib), `#` for a comment. Prints `ok: N constants, all allowed` and exits 0, or one
line per forbidden constant with the declaration of ours that uses it first, and exits 1. Exit 2: bad input.

Plumbing (allowed only if the list says `allow plumbing`): what Lean needs to find `+`, `*`, `≤` and `∣` on a type and
to split cases, and which states no fact about numbers: type classes (`CommRing`), their instances (`Int.instCommRing`),
the projections of a class (`Ring.toSemiring`, `Mul.mul`), the recursors Lean makes (`Or.casesOn`, `Eq.ndrec`), and
a few core names (`ite`, `HEq`, `cast`, `inferInstance`). A class can carry the name of a modern idea (`NormedCommRing`
on ℤ), but every fact a proof uses about it is a lemma, and lemmas are checked. The count of plumbing is printed.
-/

open Lean Meta

/-- Our modules. -/
def ourRoot : Name := `LeanBoard

structure Allow where
  names : NameSet := {}
  prefixes : Array String := #[]
  plumbing : Bool := false
  leaves : Array String := #[]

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
    | ["allow", "plumbing"] => a := { a with plumbing := true }
    | ["leaf", m] => a := { a with leaves := a.leaves.push m }
    | ["include", f] => a ← readAllow ((path.parent.getD ".") / f) a (depth + 1)
    | [n] => a := { a with names := a.names.insert n.toName }
    | _ => throw <| IO.userError s!"{path}: cannot read the line `{raw}`"
  return a

/-- Core names that only build terms: conditionals, heterogeneous equality, casts. -/
def coreGlue : NameSet := .ofList
  [``ite, ``dite, ``HEq, ``HEq.refl, ``eq_of_heq, ``cast, ``Not.intro, ``Trans.trans, ``inferInstance,
   `inferInstanceAs, ``outParam, ``semiOutParam, ``Nat.ble, ``Nat.decLt, ``Nat.decLe, ``Int.decEq]

/-- Is `c` plumbing (see the module doc)? -/
def isPlumbing (env : Environment) (c : Name) : Bool :=
  coreGlue.contains c || isClass env c || isInstanceCore env c || isAuxRecursor env c || isNoConfusion env c ||
    (match env.getProjectionFnInfo? c with | some i => i.fromClass | none => false) ||
    -- `T.rec` of an inductive type, and `casesOn` of a structure, which `isAuxRecursor` does not always see.
    (match c with | .str _ "rec" | .str _ "casesOn" | .str _ "recOn" => true | _ => false)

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
    enableInitializersExecution
    let allow ← try readAllow allowPath {}
      catch e => IO.eprintln s!"error: {e}"; return 2
    let env ← try importModules #[{ module := mod.toName }] {} (loadExts := true)
      catch e => IO.eprintln s!"error: cannot load {mod}: {e}"; return 2
    let some idx := env.getModuleIdx? mod.toName
      | IO.eprintln s!"error: {mod} is not loaded"; return 2
    let roots := (env.header.moduleData[idx.toNat]!).constNames.filter fun c =>
      only.isEmpty || only.any fun o => o.isPrefixOf (privateToUserName? c |>.getD c)
    if roots.isEmpty then IO.eprintln s!"error: no declaration of {mod} starts with {only}"; return 2
    let leaf (c : Name) : Bool :=
      let m := (moduleOf env c).toString (escape := false); allow.leaves.any (m.startsWith ·)
    let ours (c : Name) : Bool := ourRoot.isPrefixOf (moduleOf env c) && !leaf c
    -- Breadth first, in declaration order, so that "first" means the nearest use.
    let mut seen : NameSet := {}
    let mut queue : Array (Name × Name) := roots.map fun r => (r, r)
    let mut head := 0
    let mut walked := 0
    let mut foreign : Array Name := #[]
    let mut bad : Array (Name × Name) := #[]
    let mut plumbed := 0
    let mut fromLib := 0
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
        if let .axiomInfo _ := i then
          IO.println s!"forbidden: local axiom {shown c} used by {shown user}"
          return 1
        walked := walked + 1
        -- Uses inside `foo.proof_1` or `_auxLemma.3` are reported as uses by the declaration that made them.
        let user' := if isAux c then user else c
        for d in constsOf i do
          unless seen.contains d do queue := queue.push (d, user')
      else
        foreign := foreign.push c
        if leaf c then fromLib := fromLib + 1
        else if allow.has c then pure ()
        else if allow.plumbing && isPlumbing env c then plumbed := plumbed + 1
        else bad := bad.push (c, user)
    if bad.isEmpty then
      IO.println s!"ok: {foreign.size} constants, all allowed ({plumbed} of them plumbing, {fromLib} from the library; {walked} declarations of ours walked)"
      return 0
    IO.println s!"forbidden: {bad.size} of {foreign.size} constants ({plumbed} allowed as plumbing, {fromLib} from the library; {walked} declarations of ours walked)"
    for (c, u) in bad.qsort (fun a b => a.1.toString < b.1.toString) do
      IO.println s!"  {c}\tused by {shown u}"
    return 1
  | _ => do
    IO.eprintln "usage: lake env lean --run EraCheck.lean <module> <allowlist file> [<declaration or namespace>...]"
    return 2
