import Lake
open Lake DSL

package «Teorema786Mod3Sistema153» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema786Mod3Sistema153» where
  roots := #[`Teorema786Mod3Sistema153, `Teorema786Mod3Sistema153Verificado]
