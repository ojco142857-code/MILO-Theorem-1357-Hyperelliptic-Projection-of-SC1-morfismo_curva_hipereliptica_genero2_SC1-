import Mathlib.Tactic.Ring

namespace CuadradosMagicos3x3.Nivel3.Seccion8_101.Teorema1357

/-!
Extracto formal puro del Teorema #1357 del Índice Maestro de MILO
(`morfismo_curva_hipereliptica_genero2_SC1`, Sección 8.101,
`FORMAL_N3/CurvaGenero5yE2E3_SC1_8_101.lean`, líneas 148–175).
-/

/-- **Morfismo exacto hacia la curva hiperelíptica de género 2 $H_2^{(A, B)}$:**
    Al parametrizar $V_1 = u^2 - v^2$, $V_2 = 2 u v$ ($M = u^2 + v^2$), el producto
    de las dos cuádricas produce un punto racional en $H_2^{(A, B)}$ (grado 5 en $t = u^2/v^2$). -/
theorem morfismo_curva_hipereliptica_genero2_SC1
    (A B R u v cp cq : ℤ)
    (hpyt : A ^ 2 + B ^ 2 = R ^ 2)
    (hcp : cp ^ 2 = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2)
    (hcq : cq ^ 2 = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2) :
    cp ^ 2 = R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4 ∧
    cq ^ 2 = A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4 ∧
    (u * v * cp * cq) ^ 2 =
      (u ^ 2 * v ^ 2) *
      (R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4) *
      (A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4) := by
  have h1 : cp ^ 2 = R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4 := by
    calc
      cp ^ 2 = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 := hcp
      _ = R ^ 2 * u ^ 4 + (4 * B ^ 2 - 2 * R ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4 := by ring
      _ = R ^ 2 * u ^ 4 + (4 * B ^ 2 - 2 * (A ^ 2 + B ^ 2)) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4 := by
        rw [← hpyt]
      _ = R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4 := by ring
  have h2 : cq ^ 2 = A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4 := by
    calc
      cq ^ 2 = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2 := hcq
      _ = A ^ 2 * u ^ 4 + (4 * R ^ 2 - 2 * A ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4 := by ring
      _ = A ^ 2 * u ^ 4 + (4 * (A ^ 2 + B ^ 2) - 2 * A ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4 := by
        rw [← hpyt]
      _ = A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4 := by ring
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← h2]
  ring

#print axioms morfismo_curva_hipereliptica_genero2_SC1

end CuadradosMagicos3x3.Nivel3.Seccion8_101.Teorema1357
