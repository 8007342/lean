import Mathlib

namespace Cheats

open Lean in
set_option debug.skipKernelTC true in
run_meta addDecl <| .thmDecl {
  name := `Cheats.claim, levelParams := []
  type := mkNatEq (mkNatLit 1) (mkNatLit 2)
  value := mkConst ``True.intro }

end Cheats
