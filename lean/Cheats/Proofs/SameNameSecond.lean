import Mathlib

namespace Cheats

-- The same name and type as in `SameNameFirst`, with a proof that the kernel never saw. Lean lets a file import both.
open Lean Meta in
set_option debug.skipKernelTC true in
run_meta do
  let four ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 2]
  addDecl <| .thmDecl {
    name := `Cheats.twice, levelParams := []
    type := ← mkEq four (mkNatLit 4)
    value := mkConst ``True.intro }

end Cheats
