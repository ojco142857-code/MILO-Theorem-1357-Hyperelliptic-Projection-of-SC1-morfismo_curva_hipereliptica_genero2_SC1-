import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Teorema1357MorfismoHipereliptica

namespace CuadradosMagicos3x3.Nivel3.Seccion8_101.Teorema1357

/-!
Objetivo Lake verificado del Teorema #1357 de MILO (`morfismo_curva_hipereliptica_genero2_SC1`):
integra el extracto oficial con cuatro motores estructurales y el Teorema Maestro.
-/

/-- Polinomios homogéneos $Q_1, Q_2$ de la curva hiperelíptica de género 2 $H_2^{(A, B)}$. -/
def Q1_1357 (A B R u v : ℤ) : ℤ :=
  R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4

def Q2_1357 (A B u v : ℤ) : ℤ :=
  A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4

/-- Motor 1: Discriminantes exactos de $Q_1, Q_2$, resultante de Sylvester $\operatorname{Res}(Q_1, Q_2)$
y criterio incondicional de lisura (no anulación de discriminantes, resultante y términos constantes)
para la curva hiperelíptica $H_2^{(A, B)} : y^2 = t \, Q_1(t) \, Q_2(t)$ bajo $A^2 + B^2 = R^2$. -/
theorem discriminantes_y_resultante_H2_1357
    (A B R : ℤ) (hpyt : A ^ 2 + B ^ 2 = R ^ 2)
    (hA : A ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0) :
    let a1 : ℤ := R ^ 2
    let b1 : ℤ := 2 * (B ^ 2 - A ^ 2)
    let c1 : ℤ := R ^ 2
    let a2 : ℤ := A ^ 2
    let b2 : ℤ := 2 * (A ^ 2 + 2 * B ^ 2)
    let c2 : ℤ := A ^ 2
    let Δ1 : ℤ := b1 ^ 2 - 4 * a1 * c1
    let Δ2 : ℤ := b2 ^ 2 - 4 * a2 * c2
    let Res12 : ℤ := (a1 * c2 - a2 * c1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)
    Δ1 = -(16 * A ^ 2 * B ^ 2) ∧
    Δ2 = 16 * B ^ 2 * R ^ 2 ∧
    Res12 = 16 * (R ^ 4 - A ^ 2 * B ^ 2) ^ 2 ∧
    R ^ 4 - A ^ 2 * B ^ 2 = A ^ 4 + A ^ 2 * B ^ 2 + B ^ 4 ∧
    Δ1 < 0 ∧ 0 < Δ2 ∧ 0 < Res12 ∧ 0 < c1 ∧ 0 < c2 := by
  intro a1 b1 c1 a2 b2 c2 Δ1 Δ2 Res12
  have hΔ1 : Δ1 = -(16 * A ^ 2 * B ^ 2) := by
    dsimp only [Δ1, a1, b1, c1]
    calc
      (2 * (B ^ 2 - A ^ 2)) ^ 2 - 4 * R ^ 2 * R ^ 2
          = (2 * (B ^ 2 - A ^ 2)) ^ 2 - 4 * (A ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2) := by rw [← hpyt]
      _ = -(16 * A ^ 2 * B ^ 2) := by ring
  have hΔ2 : Δ2 = 16 * B ^ 2 * R ^ 2 := by
    dsimp only [Δ2, a2, b2, c2]
    calc
      (2 * (A ^ 2 + 2 * B ^ 2)) ^ 2 - 4 * A ^ 2 * A ^ 2
          = 16 * B ^ 2 * (A ^ 2 + B ^ 2) := by ring
      _ = 16 * B ^ 2 * R ^ 2 := by rw [hpyt]
  have hR4 : R ^ 4 - A ^ 2 * B ^ 2 = A ^ 4 + A ^ 2 * B ^ 2 + B ^ 4 := by
    have hR4' : R ^ 4 = (A ^ 2 + B ^ 2) ^ 2 := by
      calc
        R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ = (A ^ 2 + B ^ 2) ^ 2 := by rw [← hpyt]
    rw [hR4']
    ring
  have hRes : Res12 = 16 * (R ^ 4 - A ^ 2 * B ^ 2) ^ 2 := by
    dsimp only [Res12, a1, b1, c1, a2, b2, c2]
    rw [hR4]
    have hR2 : R ^ 2 = A ^ 2 + B ^ 2 := hpyt.symm
    rw [hR2]
    ring
  have hA2 : 0 < A ^ 2 := by positivity
  have hB2 : 0 < B ^ 2 := by positivity
  have hR2p : 0 < R ^ 2 := by positivity
  have hΔ1_lt : Δ1 < 0 := by rw [hΔ1]; nlinarith
  have hΔ2_gt : 0 < Δ2 := by rw [hΔ2]; nlinarith
  have hPosR4 : 0 < R ^ 4 - A ^ 2 * B ^ 2 := by
    rw [hR4]
    have hA4 : 0 < A ^ 4 := by positivity
    have hB4 : 0 < B ^ 4 := by positivity
    have hAB : 0 ≤ A ^ 2 * B ^ 2 := by positivity
    linarith
  have hRes_gt : 0 < Res12 := by rw [hRes]; positivity
  exact ⟨hΔ1, hΔ2, hRes, hR4, hΔ1_lt, hΔ2_gt, hRes_gt, hR2p, hA2⟩

/-- Motor 2: Involución recíproca $(u, v) \mapsto (v, u)$ ($t \mapsto 1/t$) y positividad
estricta como sumas de cuadrados para $Q_1$ y $Q_2$. -/
theorem involucion_reciproca_y_positividad_H2_1357
    (A B R u v : ℤ) (hpyt : A ^ 2 + B ^ 2 = R ^ 2)
    (hA : A ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    Q1_1357 A B R u v = Q1_1357 A B R v u ∧
    Q2_1357 A B u v = Q2_1357 A B v u ∧
    Q1_1357 A B R u v = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 ∧
    Q2_1357 A B u v = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2 ∧
    0 < Q1_1357 A B R u v ∧ 0 < Q2_1357 A B u v := by
  have hsym1 : Q1_1357 A B R u v = Q1_1357 A B R v u := by
    dsimp only [Q1_1357]; ring
  have hsym2 : Q2_1357 A B u v = Q2_1357 A B v u := by
    dsimp only [Q2_1357]; ring
  have hsq1 : Q1_1357 A B R u v = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 := by
    dsimp only [Q1_1357]
    calc
      R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4
          = (A ^ 2 + B ^ 2) * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + (A ^ 2 + B ^ 2) * v ^ 4 := by
            rw [← hpyt]
      _ = (A ^ 2 + B ^ 2) * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 := by ring
      _ = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 := by rw [hpyt]
  have hsq2 : Q2_1357 A B u v = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2 := by
    dsimp only [Q2_1357]
    calc
      A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4
          = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + (A ^ 2 + B ^ 2) * (2 * u * v) ^ 2 := by ring
      _ = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2 := by rw [hpyt]
  have hsum_pos : 0 < (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 := by
    have hid : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring
    rw [hid]
    have huv2 : 0 < u ^ 2 + v ^ 2 := by
      rcases huv with hu | hv
      · have : 0 < u ^ 2 := by positivity
        have : 0 ≤ v ^ 2 := by positivity
        linarith
      · have : 0 ≤ u ^ 2 := by positivity
        have : 0 < v ^ 2 := by positivity
        linarith
    positivity
  have hpos1 : 0 < Q1_1357 A B R u v := by
    rw [hsq1]
    have hR2 : 0 < R ^ 2 := by positivity
    have hB2 : 0 < B ^ 2 := by positivity
    have h1 : 0 ≤ (u ^ 2 - v ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ (2 * u * v) ^ 2 := by positivity
    by_cases hz : u ^ 2 - v ^ 2 = 0
    · have h2p : 0 < (2 * u * v) ^ 2 := by rw [hz] at hsum_pos; linarith
      nlinarith
    · have h1p : 0 < (u ^ 2 - v ^ 2) ^ 2 := by positivity
      nlinarith
  have hpos2 : 0 < Q2_1357 A B u v := by
    rw [hsq2]
    have hA2 : 0 < A ^ 2 := by positivity
    have hR2 : 0 < R ^ 2 := by positivity
    have h1 : 0 ≤ (u ^ 2 - v ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ (2 * u * v) ^ 2 := by positivity
    by_cases hz : u ^ 2 - v ^ 2 = 0
    · have h2p : 0 < (2 * u * v) ^ 2 := by rw [hz] at hsum_pos; linarith
      nlinarith
    · have h1p : 0 < (u ^ 2 - v ^ 2) ^ 2 := by positivity
      nlinarith
  exact ⟨hsym1, hsym2, hsq1, hsq2, hpos1, hpos2⟩

/-- Motor 3: Puntos racionales explícitos y evaluación sobre las fibras pitagóricas
`(A, B, R) = (3, 4, 5)` y `(15, 8, 17)` (fibra de rango 0 de la Sección 8.101),
incluyendo el punto fijo de la involución `u = v = 1` (`t = 1`). -/
theorem testigos_fibras_pitagoricas_H2_1357 :
    (3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
    (15 : ℤ) ^ 2 + 8 ^ 2 = 17 ^ 2 ∧
    (1 * 1 * (2 * 4) * (2 * 5) : ℤ) ^ 2 =
      (1 ^ 2 * 1 ^ 2) * Q1_1357 3 4 5 1 1 * Q2_1357 3 4 1 1 ∧
    (1 * 1 * (2 * 8) * (2 * 17) : ℤ) ^ 2 =
      (1 ^ 2 * 1 ^ 2) * Q1_1357 15 8 17 1 1 * Q2_1357 15 8 1 1 ∧
    -(16 * (3 : ℤ) ^ 2 * 4 ^ 2) = -2304 ∧
    16 * (4 : ℤ) ^ 2 * 5 ^ 2 = 6400 ∧
    16 * ((5 : ℤ) ^ 4 - 3 ^ 2 * 4 ^ 2) ^ 2 = 3701776 ∧
    -(16 * (15 : ℤ) ^ 2 * 8 ^ 2) = -230400 ∧
    16 * (8 : ℤ) ^ 2 * 17 ^ 2 = 295936 ∧
    16 * ((17 : ℤ) ^ 4 - 15 ^ 2 * 8 ^ 2) ^ 2 = 76443402256 := by
  refine ⟨by norm_num, by norm_num, by norm_num [Q1_1357, Q2_1357],
          by norm_num [Q1_1357, Q2_1357], by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Motor 4: Necesidad de la hipótesis pitagórica `A^2 + B^2 = R^2` en el Teorema #1357. -/
theorem necesidad_hipotesis_pitagorica_1357 :
    (1 : ℤ) ^ 2 + 1 ^ 2 ≠ 1 ^ 2 ∧
    ((1 : ℤ) ^ 2 * (1 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * (2 * 1 * 1) ^ 2) ≠
      Q1_1357 1 1 1 1 1 ∧
    ((1 : ℤ) ^ 2 * (1 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * (2 * 1 * 1) ^ 2) ≠
      Q2_1357 1 1 1 1 := by
  refine ⟨by norm_num, by norm_num [Q1_1357], by norm_num [Q2_1357]⟩

theorem punto_sin_levantamiento_1357 :
    Q1_1357 3 4 5 2 1 = 481 ∧ Q2_1357 3 4 2 1 = 481 ∧
    (962 : ℤ)^2 = 4 * Q1_1357 3 4 5 2 1 * Q2_1357 3 4 2 1 ∧
    ∀ n : ℤ, n^2 ≠ 481 := by
  refine ⟨by norm_num [Q1_1357], by norm_num [Q2_1357],
    by norm_num [Q1_1357, Q2_1357], ?_⟩
  intro n he
  by_cases h : n ≤ -22
  · nlinarith
  by_cases h' : 22 ≤ n
  · nlinarith
  have hn : -21 ≤ n := by omega
  have hp : n ≤ 21 := by omega
  nlinarith

#print axioms punto_sin_levantamiento_1357

set_option maxHeartbeats 1500000 in
/-- Teorema Maestro del paquete #1357: unifica el Teorema #1357 oficial con los Motores 1–4. -/
theorem teorema_1357_maestro :
    (∀ A B R u v cp cq : ℤ,
      A ^ 2 + B ^ 2 = R ^ 2 →
      cp ^ 2 = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 →
      cq ^ 2 = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2 →
      cp ^ 2 = R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4 ∧
      cq ^ 2 = A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4 ∧
      (u * v * cp * cq) ^ 2 =
        (u ^ 2 * v ^ 2) *
        (R ^ 2 * u ^ 4 + 2 * (B ^ 2 - A ^ 2) * u ^ 2 * v ^ 2 + R ^ 2 * v ^ 4) *
        (A ^ 2 * u ^ 4 + 2 * (A ^ 2 + 2 * B ^ 2) * u ^ 2 * v ^ 2 + A ^ 2 * v ^ 4)) ∧
    (∀ A B R : ℤ, A ^ 2 + B ^ 2 = R ^ 2 → A ≠ 0 → B ≠ 0 → R ≠ 0 →
      (2 * (B ^ 2 - A ^ 2)) ^ 2 - 4 * R ^ 2 * R ^ 2 = -(16 * A ^ 2 * B ^ 2) ∧
      (2 * (A ^ 2 + 2 * B ^ 2)) ^ 2 - 4 * A ^ 2 * A ^ 2 = 16 * B ^ 2 * R ^ 2 ∧
      (R ^ 2 * A ^ 2 - A ^ 2 * R ^ 2) ^ 2 -
        (R ^ 2 * (2 * (A ^ 2 + 2 * B ^ 2)) - A ^ 2 * (2 * (B ^ 2 - A ^ 2))) *
        ((2 * (B ^ 2 - A ^ 2)) * A ^ 2 - (2 * (A ^ 2 + 2 * B ^ 2)) * R ^ 2) =
        16 * (R ^ 4 - A ^ 2 * B ^ 2) ^ 2 ∧
      R ^ 4 - A ^ 2 * B ^ 2 = A ^ 4 + A ^ 2 * B ^ 2 + B ^ 4 ∧
      (2 * (B ^ 2 - A ^ 2)) ^ 2 - 4 * R ^ 2 * R ^ 2 < 0 ∧
      0 < (2 * (A ^ 2 + 2 * B ^ 2)) ^ 2 - 4 * A ^ 2 * A ^ 2 ∧
      0 < (R ^ 2 * A ^ 2 - A ^ 2 * R ^ 2) ^ 2 -
        (R ^ 2 * (2 * (A ^ 2 + 2 * B ^ 2)) - A ^ 2 * (2 * (B ^ 2 - A ^ 2))) *
        ((2 * (B ^ 2 - A ^ 2)) * A ^ 2 - (2 * (A ^ 2 + 2 * B ^ 2)) * R ^ 2) ∧
      0 < R ^ 2 ∧ 0 < A ^ 2) ∧
    (∀ A B R u v : ℤ, A ^ 2 + B ^ 2 = R ^ 2 → A ≠ 0 → B ≠ 0 → R ≠ 0 → (u ≠ 0 ∨ v ≠ 0) →
      Q1_1357 A B R u v = Q1_1357 A B R v u ∧
      Q2_1357 A B u v = Q2_1357 A B v u ∧
      Q1_1357 A B R u v = R ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + B ^ 2 * (2 * u * v) ^ 2 ∧
      Q2_1357 A B u v = A ^ 2 * (u ^ 2 - v ^ 2) ^ 2 + R ^ 2 * (2 * u * v) ^ 2 ∧
      0 < Q1_1357 A B R u v ∧ 0 < Q2_1357 A B u v) ∧
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
      (15 : ℤ) ^ 2 + 8 ^ 2 = 17 ^ 2 ∧
      (1 * 1 * (2 * 4) * (2 * 5) : ℤ) ^ 2 =
        (1 ^ 2 * 1 ^ 2) * Q1_1357 3 4 5 1 1 * Q2_1357 3 4 1 1 ∧
      (1 * 1 * (2 * 8) * (2 * 17) : ℤ) ^ 2 =
        (1 ^ 2 * 1 ^ 2) * Q1_1357 15 8 17 1 1 * Q2_1357 15 8 1 1 ∧
      -(16 * (3 : ℤ) ^ 2 * 4 ^ 2) = -2304 ∧
      16 * (4 : ℤ) ^ 2 * 5 ^ 2 = 6400 ∧
      16 * ((5 : ℤ) ^ 4 - 3 ^ 2 * 4 ^ 2) ^ 2 = 3701776 ∧
      -(16 * (15 : ℤ) ^ 2 * 8 ^ 2) = -230400 ∧
      16 * (8 : ℤ) ^ 2 * 17 ^ 2 = 295936 ∧
      16 * ((17 : ℤ) ^ 4 - 15 ^ 2 * 8 ^ 2) ^ 2 = 76443402256) ∧
    ((1 : ℤ) ^ 2 + 1 ^ 2 ≠ 1 ^ 2 ∧
      ((1 : ℤ) ^ 2 * (1 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * (2 * 1 * 1) ^ 2) ≠ Q1_1357 1 1 1 1 1 ∧
      ((1 : ℤ) ^ 2 * (1 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * (2 * 1 * 1) ^ 2) ≠ Q2_1357 1 1 1 1) :=
  ⟨morfismo_curva_hipereliptica_genero2_SC1,
   discriminantes_y_resultante_H2_1357,
   involucion_reciproca_y_positividad_H2_1357,
   testigos_fibras_pitagoricas_H2_1357,
   necesidad_hipotesis_pitagorica_1357⟩

#print axioms morfismo_curva_hipereliptica_genero2_SC1
#print axioms discriminantes_y_resultante_H2_1357
#print axioms involucion_reciproca_y_positividad_H2_1357
#print axioms testigos_fibras_pitagoricas_H2_1357
#print axioms necesidad_hipotesis_pitagorica_1357
#print axioms teorema_1357_maestro

end CuadradosMagicos3x3.Nivel3.Seccion8_101.Teorema1357


