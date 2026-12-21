import Lake
open Lake DSL

package «Teorema1357MorfismoHipereliptica» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1357MorfismoHipereliptica» where
  roots := #[`Teorema1357MorfismoHipereliptica, `Teorema1357MorfismoHiperelipticaVerificado]
