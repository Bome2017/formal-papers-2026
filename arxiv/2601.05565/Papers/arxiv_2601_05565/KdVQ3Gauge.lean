module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.CrossRatio
public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.KdVQ3

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Autonomous KdV-Q3, ABS Q3, Lattice Schwarzian KdV, and Gauge Derivation

Formalization of Section 1 (`\eqref{eq:kdvq3abs}`), the autonomous/degeneration properties of
Section 2.2 (`(2.9)`–`\eqref{eq:lskdv}`), the discrete gauge derivation Steps 1–5
(`\eqref{eq:KDVUV1}`–`(2.26)`), and literal Section 1/2 errata counterexamples from
Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`).

## Main declarations

* `literal_kdvQ3_3d_inconsistent`: counterexample showing literal `(2.7)–(2.8)` fails 3D
  consistency without the face factor `1 / ((a^2 - p^2) * (b^2 - p^2))`.
* `kdvQ3AutoQuad`, `IsKdVQ3Auto`, `kdvQ3ToAuto`, `absQ3Quad`, `absQ3Step`,
  `absQ3_3d_consistency`, `absQ3_3d_nonvacuous`, `kdvQ3_iff_kdvQ3Auto`, `kdvQ3Auto_iff_absQ3`,
  `literal_1_1_inconsistent_and_ineq`, `literal_2_10_2_11_counterexample`: autonomous KdV-Q3
  `(2.11)`, ABS Q3 `\eqref{eq:kdvq3abs}`, their equivalences, 3D consistency, and literal errata.
* `kdv_schwarzian_of_q3_degenerate`, `kdv_schwarzian_moebius_invariant`,
  `literal_2_12_counterexample`: lattice Schwarzian KdV `\eqref{eq:lskdv}` (`(2.12)`) via
  `Field.crossRatio`, Möbius invariance via `Field.crossRatio_moebius`, and literal `(2.12)`
  counterexample.
* `kdvGaugeStep`, `det_kdvGauge_eq`, `kdvGaugeU_eq_cols`, `kdvGaugeU_gl2_eq_cols`,
  `kdvGauge_shifts`, `kdvGauge_miura_diff`, `kdvGauge_miura_cross`,
  `kdvGauge_miura_cross_alt`, `kdvGauge_miura_internal_consistency`, `kdvGauge_to_lpKdV`,
  `kdvGauge_to_kdvQ3`, `literal_2_25_counterexample`: Steps 1–5 discrete gauge construction.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eq. `\eqref{eq:kdvq3abs}` (Section 1, lines 219–224): `absQ3Quad`, `absQ3_3d_consistency`
  - Eq. `(2.9)`–`\eqref{eq:lskdv}` (Section 2.2, lines 476–496): `IsKdVQ3Auto`,
    `kdvQ3_iff_kdvQ3Auto`, `kdv_schwarzian_of_q3_degenerate`
  - Steps 1–5 `\eqref{eq:KDVUV1}`–`(2.26)` (Section 2.2, lines 504–605): `kdvGauge_shifts`,
    `kdvGauge_miura_cross`, `kdvGauge_to_kdvQ3`

## Formalization Notes

* `main.tex:220–224` (Eq. `(1.1)`): swaps `\wt{\chi}`/`\wh{\chi}` in the second terms and prints
  `\delta/(PQ)` instead of `\delta(P - 1/P)(Q - 1/Q)`.
* `main.tex:462–468` (Eqs. `(2.7)–(2.8)`): omits `1/((a^2 - p^2)(b^2 - p^2))`.
* `main.tex:482, 486` (Eqs. `(2.10)`, `(2.11)`): prints `\chi = u \mu^n \nu^m / (s^n t^m)` and
  `+(st/(\mu\nu))\delta` instead of `u s^n t^m / (\mu^n \nu^m)` and `+\delta/(s t \mu \nu)`.
* `main.tex:494` (Eq. `(2.12)`): RHS prints `(\alpha^2 - p^2)/(\alpha^2 - p^2)`.
* `main.tex:568, 588` (Step 4 & Eq. `(2.25)`): claims
  `\delta = \det M (\alpha^2 - p^2)(\beta^2 - p^2)` instead of
  `\Delta_{(α,β)} = ((p^2 - q^2)^2 / ((\alpha^2 - p^2)(\beta^2 - p^2))) \det G`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Literal `(2.7)–(2.8)` 3D consistency counterexample -/

section LiteralKdVQ3

/-- Concrete rational counterexample showing literal `(2.7)–(2.8)` without the face factor
`1 / ((a^2 - p^2) * (b^2 - p^2))` fails 3D consistency around `(0, 0, 0)`. -/
theorem literal_kdvQ3_3d_inconsistent :
    ∃ (α β γ p q δ u₀ u₁ u₂ u₃ : ℚ),
      α ^ 2 - p ^ 2 ≠ 0 ∧ β ^ 2 - p ^ 2 ≠ 0 ∧ γ ^ 2 - p ^ 2 ≠ 0 ∧
      α ^ 2 - q ^ 2 ≠ 0 ∧ β ^ 2 - q ^ 2 ≠ 0 ∧ γ ^ 2 - q ^ 2 ≠ 0 ∧
      ((α ^ 2 - p ^ 2) * u₁ - (β ^ 2 - p ^ 2) * u₂ - (α ^ 2 - β ^ 2) * u₀ ≠ 0) ∧
      ((α ^ 2 - p ^ 2) * u₁ - (γ ^ 2 - p ^ 2) * u₃ - (α ^ 2 - γ ^ 2) * u₀ ≠ 0) ∧
      ((β ^ 2 - p ^ 2) * u₂ - (γ ^ 2 - p ^ 2) * u₃ - (β ^ 2 - γ ^ 2) * u₀ ≠ 0) ∧
      let Δ₀₀₀ := kdvQ3Delta α β γ p q δ 0 0 0
      let Δ₁₀₀ := kdvQ3Delta α β γ p q δ 1 0 0
      let Δ₀₁₀ := kdvQ3Delta α β γ p q δ 0 1 0
      let u₁₂ := kdvQ3Step α β p q Δ₀₀₀ u₀ u₁ u₂
      let u₁₃ := kdvQ3Step α γ p q Δ₀₀₀ u₀ u₁ u₃
      let u₂₃ := kdvQ3Step β γ p q Δ₀₀₀ u₀ u₂ u₃
      kdvQ3Step β γ p q Δ₁₀₀ u₁ u₁₂ u₁₃ ≠ kdvQ3Step α γ p q Δ₀₁₀ u₂ u₁₂ u₂₃ := by
  refine ⟨2, 3, 4, 0, 1, 1, 0, 1, 2, 3, ?_⟩
  simp only [kdvQ3Delta_apply, kdvQ3Step_apply]
  norm_num

end LiteralKdVQ3

/-! ### 2. Autonomous KdV-Q3 `(2.11)` and ABS Q3 `\eqref{eq:kdvq3abs}` -/

section AutonomousAndABS

variable {K : Type*} [Field K]

/-- Repaired autonomous KdV-Q3 quadrilateral relation `(2.11)` with parameter `δ`:
`s μ (χ wh + wt wth) - t ν (χ wt + wh wth) = (α^2 - β^2) (wt wh + χ wth + δ / (s t μ ν))`. -/
def kdvQ3AutoQuad (α β s μ t ν δ χ wt wh wth : K) : Prop :=
  s * μ * (χ * wh + wt * wth) - t * ν * (χ * wt + wh * wth) =
    (α ^ 2 - β ^ 2) * (wt * wh + χ * wth + δ / (s * t * μ * ν))

theorem kdvQ3AutoQuad_def (α β s μ t ν δ χ wt wh wth : K) :
    kdvQ3AutoQuad α β s μ t ν δ χ wt wh wth =
      (s * μ * (χ * wh + wt * wth) - t * ν * (χ * wt + wh * wth) =
        (α ^ 2 - β ^ 2) * (wt * wh + χ * wth + δ / (s * t * μ * ν))) := by
  rfl

/-- 2D autonomous KdV-Q3 system `(2.11)` on `ℤ × ℤ → K`. -/
def IsKdVQ3Auto (α β s μ t ν δ : K) (χ : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ,
    kdvQ3AutoQuad α β s μ t ν δ (χ (n, m)) (shift2N χ (n, m)) (shift2M χ (n, m))
      (shift2M (shift2N χ) (n, m))

/-- Repaired transformation `(2.10)`: `χ(n, m) = u(n, m) * (s^n t^m) / (μ^n ν^m)`. -/
def kdvQ3ToAuto (s μ t ν : K) (u : ℤ × ℤ → K) : ℤ × ℤ → K :=
  fun q ↦ u q * (s ^ q.1 * t ^ q.2) / (μ ^ q.1 * ν ^ q.2)

/-- Literal (erroneous) transformation `(2.10)` (`main.tex:482`). -/
def kdvQ3ToAutoLit (s μ t ν : K) (u : ℤ × ℤ → K) : ℤ × ℤ → K :=
  fun q ↦ u q * (μ ^ q.1 * ν ^ q.2) / (s ^ q.1 * t ^ q.2)

/-- Literal (erroneous) autonomous KdV-Q3 relation `(2.11)` (`main.tex:486`). -/
def kdvQ3AutoQuadLit (α β s μ t ν δ χ wt wh wth : K) : Prop :=
  s * μ * (χ * wh + wt * wth) - t * ν * (χ * wt + wh * wth) =
    (α ^ 2 - β ^ 2) * (wt * wh + χ * wth + (s * t / (μ * ν)) * δ)

/-- Repaired ABS Q3 quadrilateral equation `\eqref{eq:kdvq3abs}` with parameter `δ`:
`(P - 1/P)(χ wt + wh wth) - (Q - 1/Q)(χ wh + wt wth) =
(P/Q - Q/P)(wt wh + χ wth + δ * (P - 1/P) * (Q - 1/Q))`. -/
def absQ3Quad (P Q δ χ wt wh wth : K) : Prop :=
  (P - 1 / P) * (χ * wt + wh * wth) - (Q - 1 / Q) * (χ * wh + wt * wth) =
    (P / Q - Q / P) * (wt * wh + χ * wth + δ * (P - 1 / P) * (Q - 1 / Q))

theorem absQ3Quad_def (P Q δ χ wt wh wth : K) :
    absQ3Quad P Q δ χ wt wh wth =
      ((P - 1 / P) * (χ * wt + wh * wth) - (Q - 1 / Q) * (χ * wh + wt * wth) =
        (P / Q - Q / P) * (wt * wh + χ * wth + δ * (P - 1 / P) * (Q - 1 / Q))) := by
  rfl

/-- Literal (erroneous) ABS Q3 equation (`main.tex:220-224`). -/
def absQ3QuadLit (P Q δ χ wt wh wth : K) : Prop :=
  (P - 1 / P) * (χ * wt + wt * wth) - (Q - 1 / Q) * (χ * wh + wh * wth) =
    (P / Q - Q / P) * (wt * wh + χ * wth + δ / (P * Q))

/-- Affine-linear solver for `wth` in repaired ABS Q3 `absQ3Quad`. -/
def absQ3Step (P Q δ χ wt wh : K) : K :=
  ((Q - 1 / Q) * χ * wh - (P - 1 / P) * χ * wt +
      (P / Q - Q / P) * (wt * wh + δ * (P - 1 / P) * (Q - 1 / Q))) /
    ((P - 1 / P) * wh - (Q - 1 / Q) * wt - (P / Q - Q / P) * χ)

theorem absQ3Step_def (P Q δ χ wt wh : K) :
    absQ3Step P Q δ χ wt wh =
      ((Q - 1 / Q) * χ * wh - (P - 1 / P) * χ * wt +
          (P / Q - Q / P) * (wt * wh + δ * (P - 1 / P) * (Q - 1 / Q))) /
        ((P - 1 / P) * wh - (Q - 1 / Q) * wt - (P / Q - Q / P) * χ) := by
  rfl

/-- Equivalence between `absQ3Quad` and `wth = absQ3Step P Q δ χ wt wh`. -/
theorem absQ3Quad_iff_eq_absQ3Step {P Q δ χ wt wh wth : K}
    (hden : (P - 1 / P) * wh - (Q - 1 / Q) * wt - (P / Q - Q / P) * χ ≠ 0) :
    absQ3Quad P Q δ χ wt wh wth ↔ wth = absQ3Step P Q δ χ wt wh := by
  rw [absQ3Quad_def, absQ3Step_def]
  constructor
  · intro h
    rw [eq_div_iff hden]
    linear_combination h
  · intro h
    have hm : ((P - 1 / P) * wh - (Q - 1 / Q) * wt - (P / Q - Q / P) * χ) * wth =
        (Q - 1 / Q) * χ * wh - (P - 1 / P) * χ * wt +
          (P / Q - Q / P) * (wt * wh + δ * (P - 1 / P) * (Q - 1 / Q)) := by
      rw [h, mul_div_cancel₀ _ hden]
    linear_combination hm

private lemma kdvQ3_auto_poly_id {α β s μ t ν δ χ wt wh wth L : K}
    (hs : s ≠ 0) (hmu : μ ≠ 0) (ht : t ≠ 0) (hnu : ν ≠ 0) :
    (μ ^ 2 * (L * χ) * ((ν / t) * L * wh) +
      s ^ 2 * ((μ / s) * L * wt) * ((μ * ν / (s * t)) * L * wth) -
      ν ^ 2 * (L * χ) * ((μ / s) * L * wt) -
      t ^ 2 * ((ν / t) * L * wh) * ((μ * ν / (s * t)) * L * wth)) -
      (α ^ 2 - β ^ 2) * (((μ / s) * L * wt) * ((ν / t) * L * wh) +
        (L * χ) * ((μ * ν / (s * t)) * L * wth) + L ^ 2 * δ / (s ^ 2 * t ^ 2)) =
      (L ^ 2 * (μ * ν / (s * t))) *
        (s * μ * (χ * wh + wt * wth) - t * ν * (χ * wt + wh * wth) -
          (α ^ 2 - β ^ 2) * (wt * wh + χ * wth + δ / (s * t * μ * ν))) := by
  field_simp; ring

/-- Equivalence on `ℤ × ℤ` between non-autonomous KdV-Q3 (slice `ℓ = 0`) and repaired
autonomous KdV-Q3 `(2.11)` under `χ = u * (s^n t^m) / (μ^n ν^m)`. -/
theorem kdvQ3_iff_kdvQ3Auto {α β γ p q δ s μ t ν : K}
    (hs2 : s ^ 2 = α ^ 2 - p ^ 2) (hmu2 : μ ^ 2 = α ^ 2 - q ^ 2)
    (ht2 : t ^ 2 = β ^ 2 - p ^ 2) (hnu2 : ν ^ 2 = β ^ 2 - q ^ 2)
    (hs : s ≠ 0) (hmu : μ ≠ 0) (ht : t ≠ 0) (hnu : ν ≠ 0)
    (u : ℤ × ℤ → K) :
    (∀ n m : ℤ,
      kdvQ3Quad α β p q (kdvQ3FaceDelta α β γ p q δ α β n m 0)
        (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m)) (shift2M (shift2N u) (n, m))) ↔
      IsKdVQ3Auto α β s μ t ν δ (kdvQ3ToAuto s μ t ν u) := by
  have ha2 : α ^ 2 - p ^ 2 = s ^ 2 := hs2.symm
  have haq2 : α ^ 2 - q ^ 2 = μ ^ 2 := hmu2.symm
  have hb2 : β ^ 2 - p ^ 2 = t ^ 2 := ht2.symm
  have hbq2 : β ^ 2 - q ^ 2 = ν ^ 2 := hnu2.symm
  refine forall₂_congr fun n m ↦ ?_
  let L : K := μ ^ n * ν ^ m / (s ^ n * t ^ m)
  have hL : L ≠ 0 := div_ne_zero (mul_ne_zero (zpow_ne_zero n hmu) (zpow_ne_zero m hnu))
    (mul_ne_zero (zpow_ne_zero n hs) (zpow_ne_zero m ht))
  have hL2 : L ^ 2 * (μ * ν / (s * t)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hL) (div_ne_zero (mul_ne_zero hmu hnu) (mul_ne_zero hs ht))
  have h00 : u (n, m) = L * kdvQ3ToAuto s μ t ν u (n, m) := by
    simp only [kdvQ3ToAuto, L]; field_simp
  have h10 : shift2N u (n, m) = (μ / s) * L * shift2N (kdvQ3ToAuto s μ t ν u) (n, m) := by
    simp only [shift2N_apply, kdvQ3ToAuto, L, zpow_add_one₀ hmu, zpow_add_one₀ hs]; field_simp
  have h01 : shift2M u (n, m) = (ν / t) * L * shift2M (kdvQ3ToAuto s μ t ν u) (n, m) := by
    simp only [shift2M_apply, kdvQ3ToAuto, L, zpow_add_one₀ hnu, zpow_add_one₀ ht]; field_simp
  have h11 : shift2M (shift2N u) (n, m) =
      (μ * ν / (s * t)) * L * shift2M (shift2N (kdvQ3ToAuto s μ t ν u)) (n, m) := by
    simp only [shift2M_apply, shift2N_apply, kdvQ3ToAuto, L, zpow_add_one₀ hmu,
      zpow_add_one₀ hnu, zpow_add_one₀ hs, zpow_add_one₀ ht]; field_simp
  have hsq1 : ∀ (x : K) (k : ℤ), (x ^ k) ^ 2 = x ^ (2 * k) := fun x k ↦ by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm]
  have hsq2 : ∀ (x : K) (k : ℤ), (x ^ 2) ^ k = x ^ (2 * k) := fun x k ↦ by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
  have hD : kdvQ3FaceDelta α β γ p q δ α β n m 0 = L ^ 2 * δ / (s ^ 2 * t ^ 2) := by
    simp only [kdvQ3FaceDelta_apply, kdvQ3Delta_apply, ha2, haq2, hb2, hbq2, zpow_zero, mul_one,
      L, div_pow, mul_pow, hsq1, hsq2]
  rw [kdvQ3Quad_iff, kdvQ3AutoQuad_def, h00, h10, h01, h11, hD, ha2, haq2, hb2, hbq2]
  have hid := kdvQ3_auto_poly_id (α := α) (β := β) (δ := δ)
    (χ := kdvQ3ToAuto s μ t ν u (n, m)) (wt := shift2N (kdvQ3ToAuto s μ t ν u) (n, m))
    (wh := shift2M (kdvQ3ToAuto s μ t ν u) (n, m))
    (wth := shift2M (shift2N (kdvQ3ToAuto s μ t ν u)) (n, m)) (L := L) hs hmu ht hnu
  constructor <;> intro h
  · have h' := sub_eq_zero.mpr h
    rw [hid] at h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hL2)
  · apply sub_eq_zero.mp
    rw [hid, sub_eq_zero.mpr h, mul_zero]

/-- Equivalence between repaired autonomous KdV-Q3 `(2.11)` and repaired ABS Q3
`\eqref{eq:kdvq3abs}` under `P = μ / s`, `Q = ν / t`, and `δ = (p^2 - q^2)^2 * δ_abs`. -/
theorem kdvQ3Auto_iff_absQ3 {α β p q s μ t ν δ_abs χ wt wh wth : K}
    (hs2 : s ^ 2 = α ^ 2 - p ^ 2) (hmu2 : μ ^ 2 = α ^ 2 - q ^ 2)
    (ht2 : t ^ 2 = β ^ 2 - p ^ 2) (hnu2 : ν ^ 2 = β ^ 2 - q ^ 2)
    (hs : s ≠ 0) (hmu : μ ≠ 0) (ht : t ≠ 0) (hnu : ν ≠ 0) (hpq : p ^ 2 - q ^ 2 ≠ 0) :
    kdvQ3AutoQuad α β s μ t ν ((p ^ 2 - q ^ 2) ^ 2 * δ_abs) χ wt wh wth ↔
      absQ3Quad (μ / s) (ν / t) δ_abs χ wt wh wth := by
  let P := μ / s; let Q := ν / t
  have hc : -(p ^ 2 - q ^ 2) / (s * t * μ * ν) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hpq)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) hmu) hnu)
  have hP1 : P - 1 / P = (p ^ 2 - q ^ 2) / (s * μ) := by
    dsimp only [P]
    have hdiff : μ ^ 2 - s ^ 2 = p ^ 2 - q ^ 2 := by rw [hmu2, hs2]; ring
    field_simp; linear_combination hdiff
  have hQ1 : Q - 1 / Q = (p ^ 2 - q ^ 2) / (t * ν) := by
    dsimp only [Q]
    have hdiff : ν ^ 2 - t ^ 2 = p ^ 2 - q ^ 2 := by rw [hnu2, ht2]; ring
    field_simp; linear_combination hdiff
  have hPQ : P / Q - Q / P = -((α ^ 2 - β ^ 2) * (p ^ 2 - q ^ 2)) / (s * t * μ * ν) := by
    dsimp only [P, Q]
    have hid : μ ^ 2 * t ^ 2 - s ^ 2 * ν ^ 2 = -(α ^ 2 - β ^ 2) * (p ^ 2 - q ^ 2) := by
      rw [hmu2, hs2, hnu2, ht2]; ring
    field_simp; linear_combination hid
  rw [kdvQ3AutoQuad_def, absQ3Quad_def]
  change _ ↔ (P - 1 / P) * (χ * wt + wh * wth) - (Q - 1 / Q) * (χ * wh + wt * wth) =
      (P / Q - Q / P) * (wt * wh + χ * wth + δ_abs * (P - 1 / P) * (Q - 1 / Q))
  rw [hP1, hQ1, hPQ]
  have hid :
      ((p ^ 2 - q ^ 2) / (s * μ) * (χ * wt + wh * wth) -
        (p ^ 2 - q ^ 2) / (t * ν) * (χ * wh + wt * wth)) -
        (-((α ^ 2 - β ^ 2) * (p ^ 2 - q ^ 2)) / (s * t * μ * ν)) *
          (wt * wh + χ * wth + δ_abs * ((p ^ 2 - q ^ 2) / (s * μ)) *
            ((p ^ 2 - q ^ 2) / (t * ν))) =
      (-(p ^ 2 - q ^ 2) / (s * t * μ * ν)) *
        (s * μ * (χ * wh + wt * wth) - t * ν * (χ * wt + wh * wth) -
          (α ^ 2 - β ^ 2) * (wt * wh + χ * wth +
            (p ^ 2 - q ^ 2) ^ 2 * δ_abs / (s * t * μ * ν))) := by
    field_simp; ring
  constructor <;> intro h
  · apply sub_eq_zero.mp; rw [hid, sub_eq_zero.mpr h, mul_zero]
  · have h' := sub_eq_zero.mpr h; rw [hid] at h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc)

private lemma absQ3_face_num_d2 (P Q R : K) :
    let a := P ^ 2 - 1; let b := Q ^ 2 - 1; let c := R ^ 2 - 1
    let kab := P ^ 2 - Q ^ 2; let kac := P ^ 2 - R ^ 2; let kbc := Q ^ 2 - R ^ 2
    Q * R * (kbc * ((kab * a * b) * (kac * a * c))) =
      (Q * R * b * c * a ^ 2) * (kab * kac * kbc) := by
  dsimp only; ring

private lemma absQ3_face_num_d1_monom (P Q R a b c kab kac kbc u₀ u₁ u₂ u₃ : K) :
    let d12 := a * Q * u₂ - b * P * u₁ - kab * u₀
    let d13 := a * R * u₃ - c * P * u₁ - kac * u₀
    let m12 := b * P * u₀ * u₂ - a * Q * u₀ * u₁ + kab * (u₁ * u₂)
    let m13 := c * P * u₀ * u₃ - a * R * u₀ * u₁ + kac * (u₁ * u₃)
    let k12 := kab * a * b; let k13 := kac * a * c
    Q ^ 2 * c * u₁ * (k13 * d12) - R ^ 2 * b * u₁ * (k12 * d13) +
        kbc * (Q * m12 * k13 + R * k12 * m13) + P * kbc * b * c * (d12 * d13) =
      (P * b * c * kab * kac * kbc) * u₀ ^ 2 +
        (P ^ 2 * b ^ 2 * c * kac * kbc + P ^ 2 * b * c ^ 2 * kab * kbc -
          Q ^ 2 * a ^ 2 * c * kac * kbc - Q ^ 2 * a * c ^ 2 * kab * kac -
          R ^ 2 * a ^ 2 * b * kab * kbc + R ^ 2 * a * b ^ 2 * kab * kac) * (u₀ * u₁) +
        (P * b * c * (P ^ 2 * b * c * kbc - Q ^ 2 * a * c * kac + R ^ 2 * a * b * kab)) *
          u₁ ^ 2 +
        (Q * a * c * (-(P ^ 2 * b * c * kbc) + Q ^ 2 * a * c * kac + kab * kac * kbc)) *
          (u₁ * u₂) +
        (-R * a * b * (P ^ 2 * b * c * kbc + R ^ 2 * a * b * kab - kab * kac * kbc)) *
          (u₁ * u₃) +
        (P * Q * R * a ^ 2 * b * c * kbc) * (u₂ * u₃) := by
  ring

private lemma absQ3_face_num_d1 (P Q R u₀ u₁ u₂ u₃ : K) :
    let a := P ^ 2 - 1; let b := Q ^ 2 - 1; let c := R ^ 2 - 1
    let kab := P ^ 2 - Q ^ 2; let kac := P ^ 2 - R ^ 2; let kbc := Q ^ 2 - R ^ 2
    let d12 := a * Q * u₂ - b * P * u₁ - kab * u₀
    let d13 := a * R * u₃ - c * P * u₁ - kac * u₀
    let m12 := b * P * u₀ * u₂ - a * Q * u₀ * u₁ + kab * (u₁ * u₂)
    let m13 := c * P * u₀ * u₃ - a * R * u₀ * u₁ + kac * (u₁ * u₃)
    let k12 := kab * a * b; let k13 := kac * a * c
    Q ^ 2 * c * u₁ * (k13 * d12) - R ^ 2 * b * u₁ * (k12 * d13) +
        kbc * (Q * m12 * k13 + R * k12 * m13) + P * kbc * b * c * (d12 * d13) =
      Q * R * b * c * a ^ 2 * (R * kab * u₁ * u₂ - Q * kac * u₁ * u₃ + P * kbc * u₂ * u₃) +
        b * c * (-(P ^ 2 * u₀ * u₁) + P * u₀ ^ 2 + P * u₁ ^ 2 - u₀ * u₁) * (kab * kac * kbc) := by
  dsimp only
  let A := P ^ 2; let B := Q ^ 2; let C := R ^ 2
  let a := A - 1; let b := B - 1; let c := C - 1
  let kab := A - B; let kac := A - C; let kbc := B - C
  have hc01 : A * b ^ 2 * c * kac * kbc + A * b * c ^ 2 * kab * kbc -
      B * a ^ 2 * c * kac * kbc - B * a * c ^ 2 * kab * kac -
      C * a ^ 2 * b * kab * kbc + C * a * b ^ 2 * kab * kac =
      b * c * (-(A + 1)) * (kab * kac * kbc) := by
    dsimp only [a, b, c, kab, kac, kbc]; ring
  have hc11 : A * b * c * kbc - B * a * c * kac + C * a * b * kab = kab * kac * kbc := by
    dsimp only [a, b, c, kab, kac, kbc]; ring
  have hc12 : -(A * b * c * kbc) + B * a * c * kac + kab * kac * kbc = R ^ 2 * a * b * kab := by
    change -(A * b * c * kbc) + B * a * c * kac + kab * kac * kbc = C * a * b * kab
    dsimp only [a, b, c, kab, kac, kbc]; ring
  have hc13 : A * b * c * kbc + C * a * b * kab - kab * kac * kbc = Q ^ 2 * a * c * kac := by
    change A * b * c * kbc + C * a * b * kab - kab * kac * kbc = B * a * c * kac
    dsimp only [a, b, c, kab, kac, kbc]; ring
  rw [absQ3_face_num_d1_monom]
  change (P * b * c * kab * kac * kbc) * u₀ ^ 2 +
      (A * b ^ 2 * c * kac * kbc + A * b * c ^ 2 * kab * kbc -
        B * a ^ 2 * c * kac * kbc - B * a * c ^ 2 * kab * kac -
        C * a ^ 2 * b * kab * kbc + C * a * b ^ 2 * kab * kac) * (u₀ * u₁) +
      (P * b * c * (A * b * c * kbc - B * a * c * kac + C * a * b * kab)) * u₁ ^ 2 +
      (Q * a * c * (-(A * b * c * kbc) + B * a * c * kac + kab * kac * kbc)) * (u₁ * u₂) +
      (-R * a * b * (A * b * c * kbc + C * a * b * kab - kab * kac * kbc)) * (u₁ * u₃) +
      (P * Q * R * a ^ 2 * b * c * kbc) * (u₂ * u₃) = _
  rw [hc01, hc11, hc12, hc13]
  dsimp only [A]
  ring

private lemma absQ3_face_den_d1 (P Q R u₀ u₁ u₂ u₃ : K) :
    let a := P ^ 2 - 1; let b := Q ^ 2 - 1; let c := R ^ 2 - 1
    let kab := P ^ 2 - Q ^ 2; let kac := P ^ 2 - R ^ 2; let kbc := Q ^ 2 - R ^ 2
    let d12 := a * Q * u₂ - b * P * u₁ - kab * u₀
    let d13 := a * R * u₃ - c * P * u₁ - kac * u₀
    let k12 := kab * a * b; let k13 := kac * a * c
    b * (k13 * d12) - c * (k12 * d13) =
      b * c * a ^ 2 * (-P * kbc * u₁ + Q * kac * u₂ - R * kab * u₃) := by
  dsimp only; ring

private lemma absQ3_face_d0 (P Q R u₀ u₁ u₂ u₃ : K) :
    let a := P ^ 2 - 1; let b := Q ^ 2 - 1; let c := R ^ 2 - 1
    let kab := P ^ 2 - Q ^ 2; let kac := P ^ 2 - R ^ 2; let kbc := Q ^ 2 - R ^ 2
    let d12 := a * Q * u₂ - b * P * u₁ - kab * u₀
    let d13 := a * R * u₃ - c * P * u₁ - kac * u₀
    let m12 := b * P * u₀ * u₂ - a * Q * u₀ * u₁ + kab * (u₁ * u₂)
    let m13 := c * P * u₀ * u₃ - a * R * u₀ * u₁ + kac * (u₁ * u₃)
    (c * Q * u₁ * (m13 * d12) - b * R * u₁ * (m12 * d13) + kbc * (m12 * m13) =
      b * c * (-(P ^ 2 * u₀ * u₁) + P * u₀ ^ 2 + P * u₁ ^ 2 - u₀ * u₁) *
        (R * kab * u₁ * u₂ - Q * kac * u₁ * u₃ + P * kbc * u₂ * u₃)) ∧
    (b * R * (m13 * d12) - c * Q * (m12 * d13) - kbc * u₁ * (d12 * d13) =
      b * c * (-(P ^ 2 * u₀ * u₁) + P * u₀ ^ 2 + P * u₁ ^ 2 - u₀ * u₁) *
        (-P * kbc * u₁ + Q * kac * u₂ - R * kab * u₃)) := by
  dsimp only
  constructor <;> ring

private lemma absQ3_face_num_split (P Q R δ u₁ d12 d13 m12 m13 k12 k13 b c kbc : K) :
    let D12 := P * Q * d12; let D13 := P * R * d13
    let N12 := P * Q * m12 + δ * k12; let N13 := P * R * m13 + δ * k13
    Q * R * (c * Q * u₁ * (N13 * D12) - b * R * u₁ * (N12 * D13) + kbc * (N12 * N13)) +
        kbc * δ * b * c * (D12 * D13) =
      δ ^ 2 * (Q * R * (kbc * (k12 * k13))) +
        (P * Q * R * δ) * (Q ^ 2 * c * u₁ * (k13 * d12) - R ^ 2 * b * u₁ * (k12 * d13) +
          kbc * (Q * m12 * k13 + R * k12 * m13) + P * kbc * b * c * (d12 * d13)) +
        (P ^ 2 * Q ^ 2 * R ^ 2) * (c * Q * u₁ * (m13 * d12) - b * R * u₁ * (m12 * d13) +
          kbc * (m12 * m13)) := by
  ring

private lemma absQ3_face_rhs_num_split (P Q R δ u₀ u₁ b c kab kac kbc S1 : K) :
    Q * R * b * c *
        (P ^ 4 * δ - P ^ 3 * u₀ * u₁ - 2 * P ^ 2 * δ + P ^ 2 * u₀ ^ 2 +
          P ^ 2 * u₁ ^ 2 - P * u₀ * u₁ + δ) *
        (kab * kac * kbc * δ + P * Q * R * S1) =
      δ ^ 2 * (Q * R * b * c * (P ^ 2 - 1) ^ 2 * (kab * kac * kbc)) +
        (P * Q * R * δ) * (Q * R * b * c * (P ^ 2 - 1) ^ 2 * S1 +
          b * c * (-(P ^ 2 * u₀ * u₁) + P * u₀ ^ 2 + P * u₁ ^ 2 - u₀ * u₁) *
            (kab * kac * kbc)) +
        (P ^ 2 * Q ^ 2 * R ^ 2) *
          (b * c * (-(P ^ 2 * u₀ * u₁) + P * u₀ ^ 2 + P * u₁ ^ 2 - u₀ * u₁) * S1) := by
  ring

private lemma absQ3_face_den_split (P Q R δ u₁ d12 d13 m12 m13 k12 k13 b c kbc : K) :
    let D12 := P * Q * d12; let D13 := P * R * d13
    let N12 := P * Q * m12 + δ * k12; let N13 := P * R * m13 + δ * k13
    Q * R * (b * R * (N13 * D12) - c * Q * (N12 * D13) - kbc * u₁ * (D12 * D13)) =
      (P * Q ^ 2 * R ^ 2 * δ) * (b * (k13 * d12) - c * (k12 * d13)) +
        (P ^ 2 * Q ^ 2 * R ^ 2) *
          (b * R * (m13 * d12) - c * Q * (m12 * d13) - kbc * u₁ * (d12 * d13)) := by
  ring

private lemma absQ3_face_rhs_den_split (P Q R δ u₀ u₁ b c S0 : K) :
    Q * R * b * c *
        (P ^ 4 * δ - P ^ 3 * u₀ * u₁ - 2 * P ^ 2 * δ + P ^ 2 * u₀ ^ 2 +
          P ^ 2 * u₁ ^ 2 - P * u₀ * u₁ + δ) *
        (P * Q * R * S0) =
      (P * Q ^ 2 * R ^ 2 * δ) * (b * c * (P ^ 2 - 1) ^ 2 * S0) +
        (P ^ 2 * Q ^ 2 * R ^ 2) *
          (b * c * (-(P ^ 2 * u₀ * u₁) + P * u₀ ^ 2 + P * u₁ ^ 2 - u₀ * u₁) * S0) := by
  ring

private def absD (P Q u₀ u₁ u₂ : K) : K :=
  P * Q * ((P ^ 2 - 1) * Q * u₂ - (Q ^ 2 - 1) * P * u₁ - (P ^ 2 - Q ^ 2) * u₀)

private def absN (P Q δ u₀ u₁ u₂ : K) : K :=
  P * Q * ((Q ^ 2 - 1) * P * u₀ * u₂ - (P ^ 2 - 1) * Q * u₀ * u₁ + (P ^ 2 - Q ^ 2) * (u₁ * u₂)) +
    (P ^ 2 - Q ^ 2) * δ * (P ^ 2 - 1) * (Q ^ 2 - 1)

private def absF (P Q R δ u₀ u₁ : K) : K :=
  Q * R * (Q ^ 2 - 1) * (R ^ 2 - 1) *
    (P ^ 4 * δ - P ^ 3 * u₀ * u₁ - 2 * P ^ 2 * δ + P ^ 2 * u₀ ^ 2 +
      P ^ 2 * u₁ ^ 2 - P * u₀ * u₁ + δ)

private def absNumS (P Q R δ u₁ u₂ u₃ : K) : K :=
  (P ^ 2 - Q ^ 2) * (P ^ 2 - R ^ 2) * (Q ^ 2 - R ^ 2) * δ +
    P * Q * R * (R * (P ^ 2 - Q ^ 2) * u₁ * u₂ - Q * (P ^ 2 - R ^ 2) * u₁ * u₃ +
      P * (Q ^ 2 - R ^ 2) * u₂ * u₃)

private def absDenS (P Q R u₁ u₂ u₃ : K) : K :=
  P * Q * R * (-P * (Q ^ 2 - R ^ 2) * u₁ + Q * (P ^ 2 - R ^ 2) * u₂ -
    R * (P ^ 2 - Q ^ 2) * u₃)

private lemma absQ3_face_pair (P Q R δ u₀ u₁ u₂ u₃ : K) :
    (Q * R * ((R ^ 2 - 1) * Q * u₁ * (absN P R δ u₀ u₁ u₃ * absD P Q u₀ u₁ u₂) -
        (Q ^ 2 - 1) * R * u₁ * (absN P Q δ u₀ u₁ u₂ * absD P R u₀ u₁ u₃) +
        (Q ^ 2 - R ^ 2) * (absN P Q δ u₀ u₁ u₂ * absN P R δ u₀ u₁ u₃)) +
      (Q ^ 2 - R ^ 2) * δ * (Q ^ 2 - 1) * (R ^ 2 - 1) *
        (absD P Q u₀ u₁ u₂ * absD P R u₀ u₁ u₃) =
      absF P Q R δ u₀ u₁ * absNumS P Q R δ u₁ u₂ u₃) ∧
    (Q * R * ((Q ^ 2 - 1) * R * (absN P R δ u₀ u₁ u₃ * absD P Q u₀ u₁ u₂) -
        (R ^ 2 - 1) * Q * (absN P Q δ u₀ u₁ u₂ * absD P R u₀ u₁ u₃) -
        (Q ^ 2 - R ^ 2) * u₁ * (absD P Q u₀ u₁ u₂ * absD P R u₀ u₁ u₃)) =
      absF P Q R δ u₀ u₁ * absDenS P Q R u₁ u₂ u₃) := by
  have hd2 := absQ3_face_num_d2 P Q R
  have hd1 := absQ3_face_num_d1 P Q R u₀ u₁ u₂ u₃
  have he1 := absQ3_face_den_d1 P Q R u₀ u₁ u₂ u₃
  obtain ⟨hd0, he0⟩ := absQ3_face_d0 P Q R u₀ u₁ u₂ u₃
  dsimp only at hd2 hd1 he1 hd0 he0
  have hn12 : absN P Q δ u₀ u₁ u₂ = P * Q * ((Q ^ 2 - 1) * P * u₀ * u₂ -
      (P ^ 2 - 1) * Q * u₀ * u₁ + (P ^ 2 - Q ^ 2) * (u₁ * u₂)) +
      δ * ((P ^ 2 - Q ^ 2) * (P ^ 2 - 1) * (Q ^ 2 - 1)) := by
    dsimp only [absN]; ring
  have hn13 : absN P R δ u₀ u₁ u₃ = P * R * ((R ^ 2 - 1) * P * u₀ * u₃ -
      (P ^ 2 - 1) * R * u₀ * u₁ + (P ^ 2 - R ^ 2) * (u₁ * u₃)) +
      δ * ((P ^ 2 - R ^ 2) * (P ^ 2 - 1) * (R ^ 2 - 1)) := by
    dsimp only [absN]; ring
  have hd12 : absD P Q u₀ u₁ u₂ = P * Q * ((P ^ 2 - 1) * Q * u₂ -
      (Q ^ 2 - 1) * P * u₁ - (P ^ 2 - Q ^ 2) * u₀) := rfl
  have hd13 : absD P R u₀ u₁ u₃ = P * R * ((P ^ 2 - 1) * R * u₃ -
      (R ^ 2 - 1) * P * u₁ - (P ^ 2 - R ^ 2) * u₀) := rfl
  rw [hn12, hn13, hd12, hd13]
  dsimp only [absF, absNumS, absDenS]
  constructor
  · rw [absQ3_face_num_split P Q R δ u₁ _ _ _ _ _ _ (Q ^ 2 - 1) (R ^ 2 - 1) (Q ^ 2 - R ^ 2),
      hd2, hd1, hd0, absQ3_face_rhs_num_split]
  · rw [absQ3_face_den_split P Q R δ u₁ _ _ _ _ _ _ (Q ^ 2 - 1) (R ^ 2 - 1) (Q ^ 2 - R ^ 2),
      he1, he0, absQ3_face_rhs_den_split]

private lemma absQ3_cube_symm_factor (F1 F2 F3 numS denS num1 den1 num2 den2 num3 den3 : K)
    (h1n : num1 = F1 * numS) (h1d : den1 = F1 * denS)
    (h2n : num2 = F2 * numS) (h2d : den2 = F2 * denS)
    (h3n : num3 = F3 * numS) (h3d : den3 = F3 * denS) :
    num1 * den2 = num2 * den1 ∧ num1 * den3 = num3 * den1 := by
  rw [h1n, h1d, h2n, h2d, h3n, h3d]
  constructor <;> ring

private lemma absQ3_cube_poly_id (P Q R δ u₀ u₁ u₂ u₃ : K) :
    let a := P ^ 2 - 1; let b := Q ^ 2 - 1; let c := R ^ 2 - 1
    let kab := P ^ 2 - Q ^ 2; let kac := P ^ 2 - R ^ 2; let kbc := Q ^ 2 - R ^ 2
    let d12 := P * Q * (a * Q * u₂ - b * P * u₁ - kab * u₀)
    let d13 := P * R * (a * R * u₃ - c * P * u₁ - kac * u₀)
    let d23 := Q * R * (b * R * u₃ - c * Q * u₂ - kbc * u₀)
    let n12 := P * Q * (b * P * u₀ * u₂ - a * Q * u₀ * u₁ + kab * (u₁ * u₂)) + kab * δ * a * b
    let n13 := P * R * (c * P * u₀ * u₃ - a * R * u₀ * u₁ + kac * (u₁ * u₃)) + kac * δ * a * c
    let n23 := Q * R * (c * Q * u₀ * u₃ - b * R * u₀ * u₂ + kbc * (u₂ * u₃)) + kbc * δ * b * c
    let num1 := Q * R * (c * Q * u₁ * (n13 * d12) - b * R * u₁ * (n12 * d13) +
      kbc * (n12 * n13)) + kbc * δ * b * c * (d12 * d13)
    let den1 := Q * R * (b * R * (n13 * d12) - c * Q * (n12 * d13) - kbc * u₁ * (d12 * d13))
    let num2 := P * R * (c * P * u₂ * (n23 * d12) - a * R * u₂ * (n12 * d23) +
      kac * (n12 * n23)) + kac * δ * a * c * (d12 * d23)
    let den2 := P * R * (a * R * (n23 * d12) - c * P * (n12 * d23) - kac * u₂ * (d12 * d23))
    let num3 := P * Q * (b * P * u₃ * (n23 * d13) - a * Q * u₃ * (n13 * d23) +
      kab * (n13 * n23)) + kab * δ * a * b * (d13 * d23)
    let den3 := P * Q * (a * Q * (n23 * d13) - b * P * (n13 * d23) - kab * u₃ * (d13 * d23))
    num1 * den2 = num2 * den1 ∧ num1 * den3 = num3 * den1 := by
  dsimp only
  obtain ⟨hn1, hd1⟩ := absQ3_face_pair P Q R δ u₀ u₁ u₂ u₃
  obtain ⟨hn2', hd2'⟩ := absQ3_face_pair Q P R δ u₀ u₂ u₁ u₃
  obtain ⟨hn3', hd3'⟩ := absQ3_face_pair R P Q δ u₀ u₃ u₁ u₂
  have hdqp : absD Q P u₀ u₂ u₁ = -absD P Q u₀ u₁ u₂ := by dsimp only [absD]; ring
  have hnqp : absN Q P δ u₀ u₂ u₁ = -absN P Q δ u₀ u₁ u₂ := by dsimp only [absN]; ring
  have hdrp : absD R P u₀ u₃ u₁ = -absD P R u₀ u₁ u₃ := by dsimp only [absD]; ring
  have hnrp : absN R P δ u₀ u₃ u₁ = -absN P R δ u₀ u₁ u₃ := by dsimp only [absN]; ring
  have hdrq : absD R Q u₀ u₃ u₂ = -absD Q R u₀ u₂ u₃ := by dsimp only [absD]; ring
  have hnrq : absN R Q δ u₀ u₃ u₂ = -absN Q R δ u₀ u₂ u₃ := by dsimp only [absN]; ring
  have hns2 : absNumS Q P R δ u₂ u₁ u₃ = -absNumS P Q R δ u₁ u₂ u₃ := by
    dsimp only [absNumS]; ring
  have hds2 : absDenS Q P R u₂ u₁ u₃ = -absDenS P Q R u₁ u₂ u₃ := by
    dsimp only [absDenS]; ring
  have hns3 : absNumS R P Q δ u₃ u₁ u₂ = absNumS P Q R δ u₁ u₂ u₃ := by
    dsimp only [absNumS]; ring
  have hds3 : absDenS R P Q u₃ u₁ u₂ = absDenS P Q R u₁ u₂ u₃ := by
    dsimp only [absDenS]; ring
  rw [hdqp, hnqp, hns2] at hn2'
  rw [hdqp, hnqp, hds2] at hd2'
  rw [hdrp, hnrp, hdrq, hnrq, hns3] at hn3'
  rw [hdrp, hnrp, hdrq, hnrq, hds3] at hd3'
  have hn2 : P * R * ((R ^ 2 - 1) * P * u₂ * (absN Q R δ u₀ u₂ u₃ * absD P Q u₀ u₁ u₂) -
      (P ^ 2 - 1) * R * u₂ * (absN P Q δ u₀ u₁ u₂ * absD Q R u₀ u₂ u₃) +
      (P ^ 2 - R ^ 2) * (absN P Q δ u₀ u₁ u₂ * absN Q R δ u₀ u₂ u₃)) +
      (P ^ 2 - R ^ 2) * δ * (P ^ 2 - 1) * (R ^ 2 - 1) *
        (absD P Q u₀ u₁ u₂ * absD Q R u₀ u₂ u₃) =
      absF Q P R δ u₀ u₂ * absNumS P Q R δ u₁ u₂ u₃ := by
    linear_combination -hn2'
  have hd2 : P * R * ((P ^ 2 - 1) * R * (absN Q R δ u₀ u₂ u₃ * absD P Q u₀ u₁ u₂) -
      (R ^ 2 - 1) * P * (absN P Q δ u₀ u₁ u₂ * absD Q R u₀ u₂ u₃) -
      (P ^ 2 - R ^ 2) * u₂ * (absD P Q u₀ u₁ u₂ * absD Q R u₀ u₂ u₃)) =
      absF Q P R δ u₀ u₂ * absDenS P Q R u₁ u₂ u₃ := by
    linear_combination -hd2'
  have hn3 : P * Q * ((Q ^ 2 - 1) * P * u₃ * (absN Q R δ u₀ u₂ u₃ * absD P R u₀ u₁ u₃) -
      (P ^ 2 - 1) * Q * u₃ * (absN P R δ u₀ u₁ u₃ * absD Q R u₀ u₂ u₃) +
      (P ^ 2 - Q ^ 2) * (absN P R δ u₀ u₁ u₃ * absN Q R δ u₀ u₂ u₃)) +
      (P ^ 2 - Q ^ 2) * δ * (P ^ 2 - 1) * (Q ^ 2 - 1) *
        (absD P R u₀ u₁ u₃ * absD Q R u₀ u₂ u₃) =
      absF R P Q δ u₀ u₃ * absNumS P Q R δ u₁ u₂ u₃ := by
    linear_combination hn3'
  have hd3 : P * Q * ((P ^ 2 - 1) * Q * (absN Q R δ u₀ u₂ u₃ * absD P R u₀ u₁ u₃) -
      (Q ^ 2 - 1) * P * (absN P R δ u₀ u₁ u₃ * absD Q R u₀ u₂ u₃) -
      (P ^ 2 - Q ^ 2) * u₃ * (absD P R u₀ u₁ u₃ * absD Q R u₀ u₂ u₃)) =
      absF R P Q δ u₀ u₃ * absDenS P Q R u₁ u₂ u₃ := by
    linear_combination hd3'
  change (Q * R * ((R ^ 2 - 1) * Q * u₁ * (absN P R δ u₀ u₁ u₃ * absD P Q u₀ u₁ u₂) -
        (Q ^ 2 - 1) * R * u₁ * (absN P Q δ u₀ u₁ u₂ * absD P R u₀ u₁ u₃) +
        (Q ^ 2 - R ^ 2) * (absN P Q δ u₀ u₁ u₂ * absN P R δ u₀ u₁ u₃)) +
      (Q ^ 2 - R ^ 2) * δ * (Q ^ 2 - 1) * (R ^ 2 - 1) *
        (absD P Q u₀ u₁ u₂ * absD P R u₀ u₁ u₃)) * _ = _ ∧ _
  exact absQ3_cube_symm_factor (absF P Q R δ u₀ u₁) (absF Q P R δ u₀ u₂)
    (absF R P Q δ u₀ u₃) (absNumS P Q R δ u₁ u₂ u₃) (absDenS P Q R u₁ u₂ u₃)
    _ _ _ _ _ _ hn1 hd1 hn2 hd2 hn3 hd3

private lemma absQ3Step_clear_frac {P Q δ x a b c d : K} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hb : b ≠ 0) (hd : d ≠ 0)
    (hden : (P - 1 / P) * (c / d) - (Q - 1 / Q) * (a / b) - (P / Q - Q / P) * x ≠ 0) :
    absQ3Step P Q δ x (a / b) (c / d) =
      (P * Q * ((Q ^ 2 - 1) * P * x * (c * b) - (P ^ 2 - 1) * Q * x * (a * d) +
          (P ^ 2 - Q ^ 2) * (a * c)) +
        (P ^ 2 - Q ^ 2) * δ * (P ^ 2 - 1) * (Q ^ 2 - 1) * (b * d)) /
        (P * Q * ((P ^ 2 - 1) * Q * (c * b) - (Q ^ 2 - 1) * P * (a * d) -
          (P ^ 2 - Q ^ 2) * x * (b * d))) := by
  rw [absQ3Step_def]
  have hden' : P * Q * ((P ^ 2 - 1) * Q * (c * b) - (Q ^ 2 - 1) * P * (a * d) -
      (P ^ 2 - Q ^ 2) * x * (b * d)) ≠ 0 := by
    intro h0
    apply hden
    calc (P - 1 / P) * (c / d) - (Q - 1 / Q) * (a / b) - (P / Q - Q / P) * x
        = (P * Q * ((P ^ 2 - 1) * Q * (c * b) - (Q ^ 2 - 1) * P * (a * d) -
            (P ^ 2 - Q ^ 2) * x * (b * d))) / (P ^ 2 * Q ^ 2 * (b * d)) := by
          field_simp
      _ = 0 := by rw [h0, zero_div]
  rw [div_eq_div_iff hden hden']
  field_simp; ring

/-- 3D consistency of the repaired ABS Q3 equation `\eqref{eq:kdvq3abs}` around an elementary cube
over any field `K`. -/
theorem absQ3_3d_consistency (P Q R δ u₀ u₁ u₂ u₃ : K)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hd12 : (P - 1 / P) * u₂ - (Q - 1 / Q) * u₁ - (P / Q - Q / P) * u₀ ≠ 0)
    (hd13 : (P - 1 / P) * u₃ - (R - 1 / R) * u₁ - (P / R - R / P) * u₀ ≠ 0)
    (hd23 : (Q - 1 / Q) * u₃ - (R - 1 / R) * u₂ - (Q / R - R / Q) * u₀ ≠ 0)
    (hd123_1 : (Q - 1 / Q) * absQ3Step P R δ u₀ u₁ u₃ -
        (R - 1 / R) * absQ3Step P Q δ u₀ u₁ u₂ - (Q / R - R / Q) * u₁ ≠ 0)
    (hd123_2 : (P - 1 / P) * absQ3Step Q R δ u₀ u₂ u₃ -
        (R - 1 / R) * absQ3Step P Q δ u₀ u₁ u₂ - (P / R - R / P) * u₂ ≠ 0)
    (hd123_3 : (P - 1 / P) * absQ3Step Q R δ u₀ u₂ u₃ -
        (Q - 1 / Q) * absQ3Step P R δ u₀ u₁ u₃ - (P / Q - Q / P) * u₃ ≠ 0) :
    let u₁₂ := absQ3Step P Q δ u₀ u₁ u₂
    let u₁₃ := absQ3Step P R δ u₀ u₁ u₃
    let u₂₃ := absQ3Step Q R δ u₀ u₂ u₃
    absQ3Step Q R δ u₁ u₁₂ u₁₃ = absQ3Step P R δ u₂ u₁₂ u₂₃ ∧
      absQ3Step Q R δ u₁ u₁₂ u₁₃ = absQ3Step P Q δ u₃ u₁₃ u₂₃ := by
  dsimp only
  let a := P ^ 2 - 1; let b := Q ^ 2 - 1; let c := R ^ 2 - 1
  let kab := P ^ 2 - Q ^ 2; let kac := P ^ 2 - R ^ 2; let kbc := Q ^ 2 - R ^ 2
  let d12 := P * Q * (a * Q * u₂ - b * P * u₁ - kab * u₀)
  let d13 := P * R * (a * R * u₃ - c * P * u₁ - kac * u₀)
  let d23 := Q * R * (b * R * u₃ - c * Q * u₂ - kbc * u₀)
  let n12 := P * Q * (b * P * u₀ * u₂ - a * Q * u₀ * u₁ + kab * (u₁ * u₂)) + kab * δ * a * b
  let n13 := P * R * (c * P * u₀ * u₃ - a * R * u₀ * u₁ + kac * (u₁ * u₃)) + kac * δ * a * c
  let n23 := Q * R * (c * Q * u₀ * u₃ - b * R * u₀ * u₂ + kbc * (u₂ * u₃)) + kbc * δ * b * c
  have hd12_ne : d12 ≠ 0 := fun h0 ↦ hd12 (by
    calc (P - 1 / P) * u₂ - (Q - 1 / Q) * u₁ - (P / Q - Q / P) * u₀
        = d12 / (P ^ 2 * Q ^ 2) := by dsimp only [d12, a, b, kab]; field_simp
      _ = 0 := by rw [h0, zero_div])
  have hd13_ne : d13 ≠ 0 := fun h0 ↦ hd13 (by
    calc (P - 1 / P) * u₃ - (R - 1 / R) * u₁ - (P / R - R / P) * u₀
        = d13 / (P ^ 2 * R ^ 2) := by dsimp only [d13, a, c, kac]; field_simp
      _ = 0 := by rw [h0, zero_div])
  have hd23_ne : d23 ≠ 0 := fun h0 ↦ hd23 (by
    calc (Q - 1 / Q) * u₃ - (R - 1 / R) * u₂ - (Q / R - R / Q) * u₀
        = d23 / (Q ^ 2 * R ^ 2) := by dsimp only [d23, b, c, kbc]; field_simp
      _ = 0 := by rw [h0, zero_div])
  have hu12 : absQ3Step P Q δ u₀ u₁ u₂ = n12 / d12 := by
    rw [absQ3Step_def, div_eq_div_iff hd12 hd12_ne]
    dsimp only [n12, d12, a, b, kab]; field_simp; ring
  have hu13 : absQ3Step P R δ u₀ u₁ u₃ = n13 / d13 := by
    rw [absQ3Step_def, div_eq_div_iff hd13 hd13_ne]
    dsimp only [n13, d13, a, c, kac]; field_simp; ring
  have hu23 : absQ3Step Q R δ u₀ u₂ u₃ = n23 / d23 := by
    rw [absQ3Step_def, div_eq_div_iff hd23 hd23_ne]
    dsimp only [n23, d23, b, c, kbc]; field_simp; ring
  rw [hu12, hu13] at hd123_1; rw [hu12, hu23] at hd123_2; rw [hu13, hu23] at hd123_3
  rw [hu12, hu13, hu23]
  rw [absQ3Step_clear_frac hQ hR hd12_ne hd13_ne hd123_1,
    absQ3Step_clear_frac hP hR hd12_ne hd23_ne hd123_2,
    absQ3Step_clear_frac hP hQ hd13_ne hd23_ne hd123_3]
  have hden1 : Q * R * ((Q ^ 2 - 1) * R * (n13 * d12) - (R ^ 2 - 1) * Q * (n12 * d13) -
      (Q ^ 2 - R ^ 2) * u₁ * (d12 * d13)) ≠ 0 := fun h0 ↦ hd123_1 (by
    calc (Q - 1 / Q) * (n13 / d13) - (R - 1 / R) * (n12 / d12) - (Q / R - R / Q) * u₁
        = (Q * R * ((Q ^ 2 - 1) * R * (n13 * d12) - (R ^ 2 - 1) * Q * (n12 * d13) -
            (Q ^ 2 - R ^ 2) * u₁ * (d12 * d13))) / (Q ^ 2 * R ^ 2 * (d12 * d13)) := by
          field_simp
      _ = 0 := by rw [h0, zero_div])
  have hden2 : P * R * ((P ^ 2 - 1) * R * (n23 * d12) - (R ^ 2 - 1) * P * (n12 * d23) -
      (P ^ 2 - R ^ 2) * u₂ * (d12 * d23)) ≠ 0 := fun h0 ↦ hd123_2 (by
    calc (P - 1 / P) * (n23 / d23) - (R - 1 / R) * (n12 / d12) - (P / R - R / P) * u₂
        = (P * R * ((P ^ 2 - 1) * R * (n23 * d12) - (R ^ 2 - 1) * P * (n12 * d23) -
            (P ^ 2 - R ^ 2) * u₂ * (d12 * d23))) / (P ^ 2 * R ^ 2 * (d12 * d23)) := by
          field_simp
      _ = 0 := by rw [h0, zero_div])
  have hden3 : P * Q * ((P ^ 2 - 1) * Q * (n23 * d13) - (Q ^ 2 - 1) * P * (n13 * d23) -
      (P ^ 2 - Q ^ 2) * u₃ * (d13 * d23)) ≠ 0 := fun h0 ↦ hd123_3 (by
    calc (P - 1 / P) * (n23 / d23) - (Q - 1 / Q) * (n13 / d13) - (P / Q - Q / P) * u₃
        = (P * Q * ((P ^ 2 - 1) * Q * (n23 * d13) - (Q ^ 2 - 1) * P * (n13 * d23) -
            (P ^ 2 - Q ^ 2) * u₃ * (d13 * d23))) / (P ^ 2 * Q ^ 2 * (d13 * d23)) := by
          field_simp
      _ = 0 := by rw [h0, zero_div])
  obtain ⟨hid12, hid13⟩ := absQ3_cube_poly_id P Q R δ u₀ u₁ u₂ u₃
  constructor <;> [rw [div_eq_div_iff hden1 hden2]; rw [div_eq_div_iff hden1 hden3]]
  · exact hid12
  · exact hid13

/-- Rational non-vacuity witness for `absQ3_3d_consistency` (`\eqref{eq:kdvq3abs}`, `(1.1)`). -/
theorem absQ3_3d_nonvacuous :
    ∃ (P Q R δ u₀ u₁ u₂ u₃ : ℚ),
      P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧
      (P - 1 / P) * u₂ - (Q - 1 / Q) * u₁ - (P / Q - Q / P) * u₀ ≠ 0 ∧
      (P - 1 / P) * u₃ - (R - 1 / R) * u₁ - (P / R - R / P) * u₀ ≠ 0 ∧
      (Q - 1 / Q) * u₃ - (R - 1 / R) * u₂ - (Q / R - R / Q) * u₀ ≠ 0 ∧
      (let u₁₂ := absQ3Step P Q δ u₀ u₁ u₂
       let u₁₃ := absQ3Step P R δ u₀ u₁ u₃
       let u₂₃ := absQ3Step Q R δ u₀ u₂ u₃
       (Q - 1 / Q) * u₁₃ - (R - 1 / R) * u₁₂ - (Q / R - R / Q) * u₁ ≠ 0 ∧
       (P - 1 / P) * u₂₃ - (R - 1 / R) * u₁₂ - (P / R - R / P) * u₂ ≠ 0 ∧
       (P - 1 / P) * u₂₃ - (Q - 1 / Q) * u₁₃ - (P / Q - Q / P) * u₃ ≠ 0 ∧
       absQ3Step Q R δ u₁ u₁₂ u₁₃ = absQ3Step P R δ u₂ u₁₂ u₂₃ ∧
       absQ3Step Q R δ u₁ u₁₂ u₁₃ = absQ3Step P Q δ u₃ u₁₃ u₂₃) := by
  refine ⟨2, 3, 4, 1, 0, 1, 2, 4, ?_⟩
  have hcons := absQ3_3d_consistency (2 : ℚ) 3 4 1 0 1 2 4
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [absQ3Step_def]) (by norm_num [absQ3Step_def]) (by norm_num [absQ3Step_def])
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [absQ3Step_def], by norm_num [absQ3Step_def], by norm_num [absQ3Step_def],
    hcons.1, hcons.2⟩

/-- Concrete rational counterexamples refuting literal `(1.1)` (both 3D inconsistency and
non-equivalence with repaired `(1.1)`). -/
theorem literal_1_1_inconsistent_and_ineq :
    (∃ (P Q R δ u₀ u₁ u₂ u₃ : ℚ),
      P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧
      ((P - 1 / P) * u₁ - (Q - 1 / Q) * u₂ - (P / Q - Q / P) * u₀ ≠ 0) ∧
      ((P - 1 / P) * u₁ - (R - 1 / R) * u₃ - (P / R - R / P) * u₀ ≠ 0) ∧
      ((Q - 1 / Q) * u₂ - (R - 1 / R) * u₃ - (Q / R - R / Q) * u₀ ≠ 0) ∧
      let u₁₂ := ((P / Q - Q / P) * (u₁ * u₂ + δ / (P * Q)) - (P - 1 / P) * u₀ * u₁ +
        (Q - 1 / Q) * u₀ * u₂) / ((P - 1 / P) * u₁ - (Q - 1 / Q) * u₂ - (P / Q - Q / P) * u₀)
      let u₁₃ := ((P / R - R / P) * (u₁ * u₃ + δ / (P * R)) - (P - 1 / P) * u₀ * u₁ +
        (R - 1 / R) * u₀ * u₃) / ((P - 1 / P) * u₁ - (R - 1 / R) * u₃ - (P / R - R / P) * u₀)
      let u₂₃ := ((Q / R - R / Q) * (u₂ * u₃ + δ / (Q * R)) - (Q - 1 / Q) * u₀ * u₂ +
        (R - 1 / R) * u₀ * u₃) / ((Q - 1 / Q) * u₂ - (R - 1 / R) * u₃ - (Q / R - R / Q) * u₀)
      let c1 := ((Q / R - R / Q) * (u₁₂ * u₁₃ + δ / (Q * R)) - (Q - 1 / Q) * u₁ * u₁₂ +
        (R - 1 / R) * u₁ * u₁₃) / ((Q - 1 / Q) * u₁₂ - (R - 1 / R) * u₁₃ - (Q / R - R / Q) * u₁)
      let c2 := ((P / R - R / P) * (u₁₂ * u₂₃ + δ / (P * R)) - (P - 1 / P) * u₂ * u₁₂ +
        (R - 1 / R) * u₂ * u₂₃) / ((P - 1 / P) * u₁₂ - (R - 1 / R) * u₂₃ - (P / R - R / P) * u₂)
      c1 ≠ c2) ∧
    (∃ (P Q δ χ wt wh wth : ℚ),
      P ≠ 0 ∧ Q ≠ 0 ∧ absQ3Quad P Q δ χ wt wh wth ∧ ¬ absQ3QuadLit P Q δ χ wt wh wth) := by
  constructor
  · refine ⟨2, 3, 5, 1, 0, 1, 2, 3, ?_⟩
    norm_num
  · refine ⟨2, 3, 1, 0, 1, 2, absQ3Step (2 : ℚ) 3 1 0 1 2, ?_⟩
    norm_num [absQ3Quad_def, absQ3QuadLit, absQ3Step_def]

/-- Concrete rational counterexamples refuting literal `(2.10)` and literal `(2.11)`. -/
theorem literal_2_10_2_11_counterexample :
    ∃ (α β γ p q δ s μ t ν : ℚ) (u : ℤ × ℤ → ℚ),
      s ^ 2 = α ^ 2 - p ^ 2 ∧ μ ^ 2 = α ^ 2 - q ^ 2 ∧
      t ^ 2 = β ^ 2 - p ^ 2 ∧ ν ^ 2 = β ^ 2 - q ^ 2 ∧
      s ≠ 0 ∧ μ ≠ 0 ∧ t ≠ 0 ∧ ν ≠ 0 ∧
      kdvQ3Quad α β p q (kdvQ3FaceDelta α β γ p q δ α β 0 0 0)
        (u (0, 0)) (shift2N u (0, 0)) (shift2M u (0, 0)) (shift2M (shift2N u) (0, 0)) ∧
      ¬ kdvQ3AutoQuadLit α β s μ t ν δ
          (kdvQ3ToAuto s μ t ν u (0, 0)) (shift2N (kdvQ3ToAuto s μ t ν u) (0, 0))
          (shift2M (kdvQ3ToAuto s μ t ν u) (0, 0))
          (shift2M (shift2N (kdvQ3ToAuto s μ t ν u)) (0, 0)) ∧
      ¬ kdvQ3AutoQuad α β s μ t ν δ
          (kdvQ3ToAutoLit s μ t ν u (0, 0)) (shift2N (kdvQ3ToAutoLit s μ t ν u) (0, 0))
          (shift2M (kdvQ3ToAutoLit s μ t ν u) (0, 0))
          (shift2M (shift2N (kdvQ3ToAutoLit s μ t ν u)) (0, 0)) := by
  let α : ℚ := 13; let β : ℚ := 15; let γ : ℚ := 20
  let p : ℚ := 12; let q : ℚ := 0; let δ : ℚ := 1
  let s : ℚ := 5; let μ : ℚ := 13; let t : ℚ := 9; let ν : ℚ := 15
  let u00 : ℚ := 0; let u10 : ℚ := 1; let u01 : ℚ := 2
  let u11 := kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β 0 0 0) u00 u10 u01
  let u : ℤ × ℤ → ℚ := fun x ↦
    if x = (0, 0) then u00 else if x = (1, 0) then u10 else if x = (0, 1) then u01 else u11
  refine ⟨α, β, γ, p, q, δ, s, μ, t, ν, u, ?_⟩
  norm_num [kdvQ3Quad_iff, kdvQ3FaceDelta_apply, kdvQ3Delta_apply, kdvQ3Step_apply,
    kdvQ3AutoQuadLit, kdvQ3AutoQuad_def, kdvQ3ToAuto, kdvQ3ToAutoLit,
    shift2N_apply, shift2M_apply, u, u11, u00, u10, u01, α, β, γ, p, q, δ, s, μ, t, ν]

end AutonomousAndABS

/-! ### 3. Lattice Schwarzian KdV degeneration `\eqref{eq:lskdv}` (`(2.12)`) -/

section SchwarzianKdV

variable {K : Type*} [Field K]

/-- Degeneration of KdV-Q3 `(2.7)` at `δ = 0, q = p`: repaired lattice Schwarzian KdV equation
`\eqref{eq:lskdv}` (`(2.12)`) expressed via `Field.crossRatio`. -/
theorem kdv_schwarzian_of_q3_degenerate {α β p u ut uh uth : K}
    (hb : β ^ 2 - p ^ 2 ≠ 0) (hut : u ≠ ut) (huh : uh ≠ uth)
    (hq : kdvQ3Quad α β p p 0 u ut uh uth) :
    ((u - uh) * (ut - uth) / ((u - ut) * (uh - uth)) =
      (α ^ 2 - p ^ 2) / (β ^ 2 - p ^ 2)) ∧
      Field.crossRatio u ut uth uh = (α ^ 2 - p ^ 2) / (β ^ 2 - p ^ 2) := by
  rw [kdvQ3Quad_iff] at hq
  have hmul : (α ^ 2 - p ^ 2) * ((u - ut) * (uh - uth)) =
      (β ^ 2 - p ^ 2) * ((u - uh) * (ut - uth)) := by
    linear_combination hq
  have hden : (u - ut) * (uh - uth) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hut) (sub_ne_zero.mpr huh)
  have h1 : (u - uh) * (ut - uth) / ((u - ut) * (uh - uth)) =
      (α ^ 2 - p ^ 2) / (β ^ 2 - p ^ 2) := by
    rw [div_eq_div_iff hden hb]
    linear_combination -hmul
  have hcr : Field.crossRatio u ut uth uh =
      (u - uh) * (ut - uth) / ((u - ut) * (uh - uth)) := by
    rw [Field.crossRatio_def,
      div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr huh) (sub_ne_zero.mpr hut.symm)) hden]
    ring
  exact ⟨h1, hcr.trans h1⟩

/-- `PGL_2` (Möbius) invariance of the lattice Schwarzian KdV equation `\eqref{eq:lskdv}`. -/
theorem kdv_schwarzian_moebius_invariant {a b c d α β p u ut uh uth : K}
    (had : a * d - b * c ≠ 0) (hu : c * u + d ≠ 0) (hut : c * ut + d ≠ 0)
    (huh : c * uh + d ≠ 0) (huth : c * uth + d ≠ 0)
    (hcr : Field.crossRatio u ut uth uh = (α ^ 2 - p ^ 2) / (β ^ 2 - p ^ 2)) :
    let m := fun t : K ↦ (a * t + b) / (c * t + d)
    Field.crossRatio (m u) (m ut) (m uth) (m uh) = (α ^ 2 - p ^ 2) / (β ^ 2 - p ^ 2) := by
  dsimp only
  rw [Field.crossRatio_moebius had hu hut huth huh, hcr]

/-- Concrete rational counterexample refuting literal `(2.12)` (`(\alpha^2 - p^2)/(\alpha^2 - p^2)`
on the RHS instead of `(\alpha^2 - p^2)/(\beta^2 - p^2)`). -/
theorem literal_2_12_counterexample :
    ∃ (α β p u ut uh uth : ℚ),
      α ^ 2 - p ^ 2 ≠ 0 ∧ β ^ 2 - p ^ 2 ≠ 0 ∧ u ≠ ut ∧ uh ≠ uth ∧
      kdvQ3Quad α β p p 0 u ut uh uth ∧
      ((u - uh) * (ut - uth)) / ((u - ut) * (uh - uth)) ≠
        (α ^ 2 - p ^ 2) / (α ^ 2 - p ^ 2) := by
  refine ⟨2, 3, 0, 0, 1, 2, kdvQ3Step 2 3 0 0 0 0 1 2, ?_⟩
  norm_num [kdvQ3Quad_iff, kdvQ3Step_apply]

end SchwarzianKdV

/-! ### 4. Discrete gauge construction Steps 1–5 (`\eqref{eq:KDVUV1}`–`(2.26)`) -/

section GaugeConstruction

variable {K : Type*} [Field K]

/-- One-step `2 × 2` discrete gauge update `G' = U_q * G * U_p⁻¹` solving `G' * U_p = U_q * G`. -/
noncomputable def kdvGaugeStep (U_p U_q G : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  U_q * G * U_p⁻¹

theorem kdvGaugeStep_def (U_p U_q G : Matrix (Fin 2) (Fin 2) K) :
    kdvGaugeStep U_p U_q G = U_q * G * U_p⁻¹ := by rfl

theorem kdvGaugeStep_mul {U_p U_q G : Matrix (Fin 2) (Fin 2) K} (hdet : U_p.det ≠ 0) :
    kdvGaugeStep U_p U_q G * U_p = U_q * G := by
  rw [kdvGaugeStep_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.mul_one]

theorem eq_kdvGaugeStep_of_mul {U_p U_q G G' : Matrix (Fin 2) (Fin 2) K}
    (hdet : U_p.det ≠ 0) (h : G' * U_p = U_q * G) : G' = kdvGaugeStep U_p U_q G := by
  rw [kdvGaugeStep_def, ← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet.isUnit,
    Matrix.mul_one]

theorem det_kdvGaugeStep (U_p U_q G : Matrix (Fin 2) (Fin 2) K) :
    (kdvGaugeStep U_p U_q G).det = (U_q.det / U_p.det) * G.det := by
  rw [kdvGaugeStep_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', div_eq_mul_inv]
  ring

/-- Step 1 / Step 5 determinant formula `(2.16)` / `(2.25)`: `det(Φ_q * M * Φ_p⁻¹)`. -/
theorem det_kdvGauge_eq (Φ_p Φ_q M : Matrix (Fin 2) (Fin 2) K) (α β γ p q : K) (n m l : ℤ)
    (hp : Φ_p.det = (α ^ 2 - p ^ 2) ^ n * (β ^ 2 - p ^ 2) ^ m * (γ ^ 2 - p ^ 2) ^ l)
    (hq : Φ_q.det = (α ^ 2 - q ^ 2) ^ n * (β ^ 2 - q ^ 2) ^ m * (γ ^ 2 - q ^ 2) ^ l) :
    (Φ_q * M * Φ_p⁻¹).det = kdvQ3Delta α β γ p q M.det n m l := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hp, hq,
    kdvQ3Delta_apply, div_eq_mul_inv]
  ring

/-- Determinant of the `2 × 2` matrix with column vectors `c₁, c₂ : Fin 2 → K`. -/
def det2Cols (c₁ c₂ : Fin 2 → K) : K :=
  c₁ 0 * c₂ 1 - c₁ 1 * c₂ 0

theorem det2Cols_def (c₁ c₂ : Fin 2 → K) :
    det2Cols c₁ c₂ = c₁ 0 * c₂ 1 - c₁ 1 * c₂ 0 := by
  rfl

/-- Step 2 formula `(2.18)`: `u = tr(Φ_q * Φ_p⁻¹)` in terms of `2 × 2` column determinants. -/
theorem kdvGaugeU_eq_cols (Φ_p Φ_q : Matrix (Fin 2) (Fin 2) K) :
    (Φ_q * Φ_p⁻¹).trace =
      (det2Cols (fun i ↦ Φ_q i 0) (fun i ↦ Φ_p i 1) -
        det2Cols (fun i ↦ Φ_q i 1) (fun i ↦ Φ_p i 0)) / Φ_p.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.adjugate_fin_two, det2Cols_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Step 5 formula `(2.26)`: `u = tr(Φ_q * M * Φ_p⁻¹)` for a `2 × 2` constant matrix `M`. -/
theorem kdvGaugeU_gl2_eq_cols (Φ_p Φ_q M : Matrix (Fin 2) (Fin 2) K) :
    (Φ_q * M * Φ_p⁻¹).trace =
      (M 0 0 * det2Cols (fun i ↦ Φ_q i 0) (fun i ↦ Φ_p i 1) -
        M 0 1 * det2Cols (fun i ↦ Φ_q i 0) (fun i ↦ Φ_p i 0) +
        M 1 0 * det2Cols (fun i ↦ Φ_q i 1) (fun i ↦ Φ_p i 1) -
        M 1 1 * det2Cols (fun i ↦ Φ_q i 1) (fun i ↦ Φ_p i 0)) / Φ_p.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.adjugate_fin_two, det2Cols_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma kdvGaugeStep_trace (α p q w ws : K) (G : Matrix (Fin 2) (Fin 2) K)
    (ha : α ^ 2 - p ^ 2 ≠ 0) :
    (kdvGaugeStep (kdvLaxMat α p w ws) (kdvLaxMat α q w ws) G).trace =
      ((α ^ 2 - q ^ 2) * G.trace + (p ^ 2 - q ^ 2) * (G 0 1 * ws - G 1 1)) /
        (α ^ 2 - p ^ 2) := by
  rw [kdvGaugeStep_def, Matrix.inv_def, Ring.inverse_eq_inv', det_kdvLaxMat, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, eq_div_iff ha]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.adjugate_fin_two, kdvLaxMat_zero_zero, kdvLaxMat_zero_one, kdvLaxMat_one_zero,
    kdvLaxMat_one_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  ring

/-- Step 3 shift identities `\eqref{eq:thu1}` and `\eqref{eq:thu2}` for `u = tr G`. -/
theorem kdvGauge_shifts {α β p q w wt wh : K} {G Gt Gh : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0)
    (hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G)
    (hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G) :
    Gt.trace = ((α ^ 2 - q ^ 2) * G.trace + (p ^ 2 - q ^ 2) * (G 0 1 * wt - G 1 1)) /
        (α ^ 2 - p ^ 2) ∧
      Gh.trace = ((β ^ 2 - q ^ 2) * G.trace + (p ^ 2 - q ^ 2) * (G 0 1 * wh - G 1 1)) /
        (β ^ 2 - p ^ 2) := by
  have hGt' := eq_kdvGaugeStep_of_mul (by rw [det_kdvLaxMat]; exact ha) hGt
  have hGh' := eq_kdvGaugeStep_of_mul (by rw [det_kdvLaxMat]; exact hb) hGh
  subst hGt' hGh'
  exact ⟨kdvGaugeStep_trace α p q w wt G ha, kdvGaugeStep_trace β p q w wh G hb⟩

/-- Step 4 Miura difference `\eqref{eq:mkdv1}` for `\wt{w} - \wh{w}`. -/
theorem kdvGauge_miura_diff {α β p q w wt wh : K} {G Gt Gh : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0)
    (hpq : p ^ 2 - q ^ 2 ≠ 0) (hg12 : G 0 1 ≠ 0)
    (hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G)
    (hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G) :
    let u := G.trace; let ut := Gt.trace; let uh := Gh.trace
    wt - wh = (p ^ 2 * (uh - ut) + α ^ 2 * (ut - u) - β ^ 2 * (uh - u)) /
        (G 0 1 * (p ^ 2 - q ^ 2)) := by
  obtain ⟨hut, huh⟩ := kdvGauge_shifts ha hb hGt hGh
  dsimp only
  have hden : G 0 1 * (p ^ 2 - q ^ 2) ≠ 0 := mul_ne_zero hg12 hpq
  rw [eq_div_iff hden, hut, huh]
  field_simp
  ring

private lemma kdvGauge_cross_entries (α β p q w wh wth : K) (G : Matrix (Fin 2) (Fin 2) K)
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0) :
    let Gh := kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G
    let Gth := kdvGaugeStep (kdvLaxMat α p wh wth) (kdvLaxMat α q wh wth) Gh
    let u := G.trace; let uh := Gh.trace; let uth := Gth.trace
    ((β ^ 2 - p ^ 2) * (uh - u) * (q ^ 2 * u - p ^ 2 * uh + β ^ 2 * (uh - u)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det) * (wth - w) =
      G 0 1 * ((p ^ 2 - q ^ 2) * (β ^ 2 - p ^ 2) *
        (q ^ 2 * u - p ^ 2 * uth + β ^ 2 * (uh - u) + α ^ 2 * (uth - uh))) := by
  dsimp only
  have hu : G.trace = G 0 0 + G 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have huh : (kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G).trace =
      ((β ^ 2 - q ^ 2) * G.trace + (p ^ 2 - q ^ 2) * (G 0 1 * wh - G 1 1)) /
        (β ^ 2 - p ^ 2) :=
    kdvGaugeStep_trace β p q w wh G hb
  have huth : (kdvGaugeStep (kdvLaxMat α p wh wth) (kdvLaxMat α q wh wth)
        (kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G)).trace =
      ((α ^ 2 - q ^ 2) * (kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G).trace +
        (p ^ 2 - q ^ 2) *
          (kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G 0 1 * wth -
            kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G 1 1)) /
        (α ^ 2 - p ^ 2) :=
    kdvGaugeStep_trace α p q wh wth _ ha
  have hgh01 : kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G 0 1 =
      (wh * G 0 0 - G 1 0 + wh ^ 2 * G 0 1 - wh * G 1 1) / (β ^ 2 - p ^ 2) := by
    rw [kdvGaugeStep_def, Matrix.inv_def, Ring.inverse_eq_inv', det_kdvLaxMat, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm _ (β ^ 2 - p ^ 2)⁻¹]
    congr 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      kdvLaxMat_zero_zero, kdvLaxMat_zero_one, kdvLaxMat_one_zero, kdvLaxMat_one_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hgh11 : kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) G 1 1 =
      ((β ^ 2 - q ^ 2 + w * wh) * (G 0 0 + wh * G 0 1) - w * (G 1 0 + wh * G 1 1)) /
        (β ^ 2 - p ^ 2) := by
    rw [kdvGaugeStep_def, Matrix.inv_def, Ring.inverse_eq_inv', det_kdvLaxMat, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm _ (β ^ 2 - p ^ 2)⁻¹]
    congr 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      kdvLaxMat_zero_zero, kdvLaxMat_zero_one, kdvLaxMat_one_zero, kdvLaxMat_one_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [huth, hgh01, hgh11, huh, hu, Matrix.det_fin_two]
  field_simp
  ring

/-- Step 4 Miura expression `\eqref{eq:miura2}` for `\wh{\wt{w}} - w` in terms of
`u, \wh{u}, \wh{\wt{u}}` and `G`. -/
theorem kdvGauge_miura_cross {α β p q w wh wth : K} {G Gh Gth : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0)
    (hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G)
    (hGth : Gth * kdvLaxMat α p wh wth = kdvLaxMat α q wh wth * Gh)
    (hden : (β ^ 2 - p ^ 2) * (Gh.trace - G.trace) *
        (q ^ 2 * G.trace - p ^ 2 * Gh.trace + β ^ 2 * (Gh.trace - G.trace)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det ≠ 0) :
    let u := G.trace; let uh := Gh.trace; let uth := Gth.trace
    wth - w = G 0 1 * ((p ^ 2 - q ^ 2) * (β ^ 2 - p ^ 2) *
        (q ^ 2 * u - p ^ 2 * uth + β ^ 2 * (uh - u) + α ^ 2 * (uth - uh))) /
        ((β ^ 2 - p ^ 2) * (uh - u) * (q ^ 2 * u - p ^ 2 * uh + β ^ 2 * (uh - u)) +
          (p ^ 2 - q ^ 2) ^ 2 * G.det) := by
  have hGh' := eq_kdvGaugeStep_of_mul (by rw [det_kdvLaxMat]; exact hb) hGh
  subst hGh'
  have hGth' := eq_kdvGaugeStep_of_mul (by rw [det_kdvLaxMat]; exact ha) hGth
  subst hGth'
  rw [eq_div_iff hden]
  linear_combination kdvGauge_cross_entries α β p q w wh wth G ha hb

/-- Step 4 alternative Miura expression `\eqref{eq:miura3}` for `\wt{\wh{w}} - w` obtained by
exchanging `(\wt{~}, \alpha)` and `(\wh{~}, \beta)`. -/
theorem kdvGauge_miura_cross_alt {α β p q w wt wht : K} {G Gt Ght : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0)
    (hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G)
    (hGht : Ght * kdvLaxMat β p wt wht = kdvLaxMat β q wt wht * Gt)
    (hden : (α ^ 2 - p ^ 2) * (Gt.trace - G.trace) *
        (q ^ 2 * G.trace - p ^ 2 * Gt.trace + α ^ 2 * (Gt.trace - G.trace)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det ≠ 0) :
    let u := G.trace; let ut := Gt.trace; let uht := Ght.trace
    wht - w = G 0 1 * ((p ^ 2 - q ^ 2) * (α ^ 2 - p ^ 2) *
        (q ^ 2 * u - p ^ 2 * uht + α ^ 2 * (ut - u) + β ^ 2 * (uht - ut))) /
        ((α ^ 2 - p ^ 2) * (ut - u) * (q ^ 2 * u - p ^ 2 * ut + α ^ 2 * (ut - u)) +
          (p ^ 2 - q ^ 2) ^ 2 * G.det) :=
  kdvGauge_miura_cross hb ha hGt hGht hden

private lemma kdvGauge_q3_poly_id (α β p q u ut uh uth D : K) :
    (p ^ 2 * (uh - ut) + α ^ 2 * (ut - u) - β ^ 2 * (uh - u)) *
        ((β ^ 2 - p ^ 2) * (q ^ 2 * u - p ^ 2 * uth + β ^ 2 * (uh - u) + α ^ 2 * (uth - uh))) -
      (α ^ 2 - β ^ 2) *
        ((β ^ 2 - p ^ 2) * (uh - u) * (q ^ 2 * u - p ^ 2 * uh + β ^ 2 * (uh - u)) +
          (p ^ 2 - q ^ 2) ^ 2 * D) =
      (α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2) *
        ((α ^ 2 - q ^ 2) * u * uh + (α ^ 2 - p ^ 2) * ut * uth -
          (β ^ 2 - q ^ 2) * u * ut - (β ^ 2 - p ^ 2) * uh * uth -
          (α ^ 2 - β ^ 2) * (ut * uh + u * uth)) -
        (α ^ 2 - β ^ 2) * (p ^ 2 - q ^ 2) ^ 2 * D := by
  ring

private lemma kdvGauge_cross_eq_aux0 (A B P Q u ut uh uth : K) :
    (B - P) * (Q * u - P * uth + B * (uh - u) + A * (uth - uh)) *
        ((A - P) * (ut - u) * (Q * u - P * ut + A * (ut - u))) -
      (A - P) * (Q * u - P * uth + A * (ut - u) + B * (uth - ut)) *
        ((B - P) * (uh - u) * (Q * u - P * uh + B * (uh - u))) =
      (A * (ut - u) + B * (uh - u) - P * (ut + uh - u) + Q * u) *
        ((A - P) * (B - P) *
          ((A - Q) * u * uh + (A - P) * ut * uth -
            (B - Q) * u * ut - (B - P) * uh * uth -
            (A - B) * (ut * uh + u * uth))) := by
  ring

private lemma kdvGauge_cross_eq_auxD (A B P Q u ut uh uth : K) :
    (B - P) * (Q * u - P * uth + B * (uh - u) + A * (uth - uh)) -
      (A - P) * (Q * u - P * uth + A * (ut - u) + B * (uth - ut)) =
      -(A * (ut - u) + B * (uh - u) - P * (ut + uh - u) + Q * u) * (A - B) := by
  ring

private lemma kdvGauge_cross_eq_poly_id (α β p q u ut uh uth D : K) :
    (β ^ 2 - p ^ 2) * (q ^ 2 * u - p ^ 2 * uth + β ^ 2 * (uh - u) + α ^ 2 * (uth - uh)) *
        ((α ^ 2 - p ^ 2) * (ut - u) * (q ^ 2 * u - p ^ 2 * ut + α ^ 2 * (ut - u)) +
          (p ^ 2 - q ^ 2) ^ 2 * D) -
      (α ^ 2 - p ^ 2) * (q ^ 2 * u - p ^ 2 * uth + α ^ 2 * (ut - u) + β ^ 2 * (uth - ut)) *
        ((β ^ 2 - p ^ 2) * (uh - u) * (q ^ 2 * u - p ^ 2 * uh + β ^ 2 * (uh - u)) +
          (p ^ 2 - q ^ 2) ^ 2 * D) =
      (α ^ 2 * (ut - u) + β ^ 2 * (uh - u) - p ^ 2 * (ut + uh - u) + q ^ 2 * u) *
        ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2) *
          ((α ^ 2 - q ^ 2) * u * uh + (α ^ 2 - p ^ 2) * ut * uth -
            (β ^ 2 - q ^ 2) * u * ut - (β ^ 2 - p ^ 2) * uh * uth -
            (α ^ 2 - β ^ 2) * (ut * uh + u * uth)) -
          (α ^ 2 - β ^ 2) * (p ^ 2 - q ^ 2) ^ 2 * D) := by
  have h0 := kdvGauge_cross_eq_aux0 (α ^ 2) (β ^ 2) (p ^ 2) (q ^ 2) u ut uh uth
  have hD := kdvGauge_cross_eq_auxD (α ^ 2) (β ^ 2) (p ^ 2) (q ^ 2) u ut uh uth
  linear_combination h0 + ((p ^ 2 - q ^ 2) ^ 2 * D) * hD

private lemma kdvGauge_miura_prod (g01 pq N1 N2 bp D1 : K)
    (hg01 : g01 ≠ 0) (hpq : pq ≠ 0) :
    (N1 / (g01 * pq)) * (g01 * (pq * bp * N2) / D1) = (N1 * (bp * N2)) / D1 := by
  rw [div_mul_div_comm]
  field_simp

/-- Miura expressions `\eqref{eq:mkdv1}` and `\eqref{eq:miura2}` transform `lpKdV` into the
repaired lattice KdV-Q3 equation `(2.7)` with `Δ_{(α,β)} = ((p^2 - q^2)^2 / ((α^2 - p^2) *
(β^2 - p^2))) * det G`. -/
theorem kdvGauge_to_kdvQ3 {α β p q w wt wh wth : K} {G Gt Gh Gth : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0) (hpq : p ^ 2 - q ^ 2 ≠ 0)
    (hg12 : G 0 1 ≠ 0)
    (hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G)
    (hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G)
    (hGth : Gth * kdvLaxMat α p wh wth = kdvLaxMat α q wh wth * Gh)
    (hden : (β ^ 2 - p ^ 2) * (Gh.trace - G.trace) *
        (q ^ 2 * G.trace - p ^ 2 * Gh.trace + β ^ 2 * (Gh.trace - G.trace)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det ≠ 0)
    (hlp : lpKdVQuad α β w wt wh wth) :
    kdvQ3Quad α β p q (((p ^ 2 - q ^ 2) ^ 2 / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) * G.det)
      G.trace Gt.trace Gh.trace Gth.trace := by
  have hdiff := kdvGauge_miura_diff ha hb hpq hg12 hGt hGh
  have hcross := kdvGauge_miura_cross ha hb hGh hGth hden
  dsimp only at hdiff hcross
  rw [lpKdVQuad_iff, hdiff, hcross] at hlp
  rw [kdvGauge_miura_prod (hg01 := hg12) (hpq := hpq), div_eq_iff hden] at hlp
  have hmul :
      (p ^ 2 * (Gh.trace - Gt.trace) + α ^ 2 * (Gt.trace - G.trace) -
          β ^ 2 * (Gh.trace - G.trace)) *
        ((β ^ 2 - p ^ 2) *
          (q ^ 2 * G.trace - p ^ 2 * Gth.trace + β ^ 2 * (Gh.trace - G.trace) +
            α ^ 2 * (Gth.trace - Gh.trace))) -
        (α ^ 2 - β ^ 2) *
          ((β ^ 2 - p ^ 2) * (Gh.trace - G.trace) *
            (q ^ 2 * G.trace - p ^ 2 * Gh.trace + β ^ 2 * (Gh.trace - G.trace)) +
            (p ^ 2 - q ^ 2) ^ 2 * G.det) = 0 := by
    linear_combination hlp
  rw [kdvGauge_q3_poly_id] at hmul
  rw [kdvQ3Quad_iff]
  field_simp
  linear_combination hmul

/-- Compatibility `Gth = Ght` of the `2 × 2` gauge matrices plus repaired KdV-Q3 `(2.7)` forces
`lpKdV` when `G 0 1 ≠ 0` and `(p^2 - q^2) ≠ 0`. -/
theorem kdvGauge_to_lpKdV {α β p q w wt wh wth : K} {G Gt Gh Gth : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0) (hpq : p ^ 2 - q ^ 2 ≠ 0)
    (hg12 : G 0 1 ≠ 0)
    (hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G)
    (hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G)
    (hGth : Gth * kdvLaxMat α p wh wth = kdvLaxMat α q wh wth * Gh)
    (hden1 : (β ^ 2 - p ^ 2) * (Gh.trace - G.trace) *
        (q ^ 2 * G.trace - p ^ 2 * Gh.trace + β ^ 2 * (Gh.trace - G.trace)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det ≠ 0)
    (hq3 : kdvQ3Quad α β p q
        (((p ^ 2 - q ^ 2) ^ 2 / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) * G.det)
        G.trace Gt.trace Gh.trace Gth.trace) :
    lpKdVQuad α β w wt wh wth := by
  have hdiff := kdvGauge_miura_diff ha hb hpq hg12 hGt hGh
  have hcross := kdvGauge_miura_cross ha hb hGh hGth hden1
  dsimp only at hdiff hcross
  rw [lpKdVQuad_iff, hdiff, hcross, kdvGauge_miura_prod (hg01 := hg12) (hpq := hpq),
    div_eq_iff hden1]
  rw [kdvQ3Quad_iff] at hq3
  have hid := kdvGauge_q3_poly_id α β p q G.trace Gt.trace Gh.trace Gth.trace G.det
  have hq3' : (α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2) *
      ((α ^ 2 - q ^ 2) * G.trace * Gh.trace + (α ^ 2 - p ^ 2) * Gt.trace * Gth.trace -
        (β ^ 2 - q ^ 2) * G.trace * Gt.trace - (β ^ 2 - p ^ 2) * Gh.trace * Gth.trace -
        (α ^ 2 - β ^ 2) * (Gt.trace * Gh.trace + G.trace * Gth.trace)) -
      (α ^ 2 - β ^ 2) * (p ^ 2 - q ^ 2) ^ 2 * G.det = 0 := by
    field_simp at hq3
    linear_combination hq3
  rw [hq3'] at hid
  linear_combination hid

/-- Internal consistency between `\eqref{eq:miura2}` and `\eqref{eq:miura3}`: equating both Miura
cross expressions for `wht = wth` and `uht = uth` yields the repaired KdV-Q3 equation, and
combining with `\eqref{eq:mkdv1}` yields `lpKdV`. -/
theorem kdvGauge_miura_internal_consistency {α β p q w wt wh wth wht : K}
    {G Gt Gh Gth Ght : Matrix (Fin 2) (Fin 2) K}
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0) (hpq : p ^ 2 - q ^ 2 ≠ 0)
    (hg12 : G 0 1 ≠ 0)
    (hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G)
    (hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G)
    (hGth : Gth * kdvLaxMat α p wh wth = kdvLaxMat α q wh wth * Gh)
    (hGht : Ght * kdvLaxMat β p wt wht = kdvLaxMat β q wt wht * Gt)
    (hden1 : (β ^ 2 - p ^ 2) * (Gh.trace - G.trace) *
        (q ^ 2 * G.trace - p ^ 2 * Gh.trace + β ^ 2 * (Gh.trace - G.trace)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det ≠ 0)
    (hden2 : (α ^ 2 - p ^ 2) * (Gt.trace - G.trace) *
        (q ^ 2 * G.trace - p ^ 2 * Gt.trace + α ^ 2 * (Gt.trace - G.trace)) +
        (p ^ 2 - q ^ 2) ^ 2 * G.det ≠ 0)
    (hwht : wht = wth) (huht : Ght.trace = Gth.trace)
    (hne : α ^ 2 * (Gt.trace - G.trace) + β ^ 2 * (Gh.trace - G.trace) -
        p ^ 2 * (Gt.trace + Gh.trace - G.trace) + q ^ 2 * G.trace ≠ 0) :
    kdvQ3Quad α β p q (((p ^ 2 - q ^ 2) ^ 2 / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) * G.det)
      G.trace Gt.trace Gh.trace Gth.trace ∧
      lpKdVQuad α β w wt wh wth := by
  have hcross1 := kdvGauge_miura_cross ha hb hGh hGth hden1
  have hcross2 := kdvGauge_miura_cross_alt ha hb hGt hGht hden2
  dsimp only at hcross1 hcross2
  rw [hwht, huht] at hcross2
  have heq := hcross1.symm.trans hcross2
  rw [div_eq_div_iff hden1 hden2] at heq
  have hpoly1 : G 0 1 * (p ^ 2 - q ^ 2) *
      ((β ^ 2 - p ^ 2) * (q ^ 2 * G.trace - p ^ 2 * Gth.trace + β ^ 2 * (Gh.trace - G.trace) +
          α ^ 2 * (Gth.trace - Gh.trace)) *
        ((α ^ 2 - p ^ 2) * (Gt.trace - G.trace) *
          (q ^ 2 * G.trace - p ^ 2 * Gt.trace + α ^ 2 * (Gt.trace - G.trace)) +
          (p ^ 2 - q ^ 2) ^ 2 * G.det) -
      (α ^ 2 - p ^ 2) * (q ^ 2 * G.trace - p ^ 2 * Gth.trace + α ^ 2 * (Gt.trace - G.trace) +
          β ^ 2 * (Gth.trace - Gt.trace)) *
        ((β ^ 2 - p ^ 2) * (Gh.trace - G.trace) *
          (q ^ 2 * G.trace - p ^ 2 * Gh.trace + β ^ 2 * (Gh.trace - G.trace)) +
          (p ^ 2 - q ^ 2) ^ 2 * G.det)) = 0 := by
    linear_combination heq
  have hpoly2 := (mul_eq_zero.mp hpoly1).resolve_left (mul_ne_zero hg12 hpq)
  rw [kdvGauge_cross_eq_poly_id] at hpoly2
  have hq3_poly := (mul_eq_zero.mp hpoly2).resolve_left hne
  have hq3 : kdvQ3Quad α β p q
      (((p ^ 2 - q ^ 2) ^ 2 / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) * G.det)
      G.trace Gt.trace Gh.trace Gth.trace := by
    rw [kdvQ3Quad_iff]
    field_simp
    linear_combination hq3_poly
  exact ⟨hq3, kdvGauge_to_lpKdV ha hb hpq hg12 hGt hGh hGth hden1 hq3⟩

/-- Concrete rational counterexample refuting literal Step 4 & Eq. `(2.25)` prose
(`δ = det M * (α^2 - p^2) * (β^2 - p^2)` without `(p^2 - q^2)^2` and with inverted
`(α^2 - p^2) * (β^2 - p^2)` factor). -/
theorem literal_2_25_counterexample :
    ∃ (α β p q : ℚ) (w wt wh wth : ℚ) (G M Gt Gh Gth : Matrix (Fin 2) (Fin 2) ℚ),
      M.det ≠ 0 ∧ G = M ∧
      α ^ 2 - p ^ 2 ≠ 0 ∧ β ^ 2 - p ^ 2 ≠ 0 ∧ p ^ 2 - q ^ 2 ≠ 0 ∧
      Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * G ∧
      Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * G ∧
      Gth * kdvLaxMat α p wh wth = kdvLaxMat α q wh wth * Gh ∧
      lpKdVQuad α β w wt wh wth ∧
      kdvQ3Quad α β p q
        (((p ^ 2 - q ^ 2) ^ 2 / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) * M.det)
        G.trace Gt.trace Gh.trace Gth.trace ∧
      ¬ kdvQ3Quad α β p q (M.det * (α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))
        G.trace Gt.trace Gh.trace Gth.trace := by
  let α : ℚ := 2; let β : ℚ := 3; let p : ℚ := 1; let q : ℚ := 0
  let w : ℚ := 0; let wt : ℚ := 1; let wh : ℚ := 2
  let wth : ℚ := lpKdVStep α β w wt wh
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 1]]
  let Gt := kdvGaugeStep (kdvLaxMat α p w wt) (kdvLaxMat α q w wt) M
  let Gh := kdvGaugeStep (kdvLaxMat β p w wh) (kdvLaxMat β q w wh) M
  let Gth := kdvGaugeStep (kdvLaxMat α p wh wth) (kdvLaxMat α q wh wth) Gh
  have hGt : Gt * kdvLaxMat α p w wt = kdvLaxMat α q w wt * M :=
    kdvGaugeStep_mul (by rw [det_kdvLaxMat]; norm_num [α, p])
  have hGh : Gh * kdvLaxMat β p w wh = kdvLaxMat β q w wh * M :=
    kdvGaugeStep_mul (by rw [det_kdvLaxMat]; norm_num [β, p])
  have hGth : Gth * kdvLaxMat α p wh wth = kdvLaxMat α q wh wth * Gh :=
    kdvGaugeStep_mul (by rw [det_kdvLaxMat]; norm_num [α, p])
  refine ⟨α, β, p, q, w, wt, wh, wth, M, M, Gt, Gh, Gth, ?_⟩
  refine ⟨by norm_num [M], rfl, by norm_num, by norm_num, by norm_num, hGt, hGh, hGth, ?_, ?_, ?_⟩
  · norm_num [lpKdVQuad_iff, lpKdVStep_def, wth, w, wt, wh, α, β]
  · refine kdvGauge_to_kdvQ3 (by norm_num) (by norm_num) (by norm_num) (by norm_num [M])
      hGt hGh hGth ?_ ?_
    · simp only [Gh, kdvGaugeStep_def, Matrix.inv_def, Ring.inverse_eq_inv',
        kdvLaxMat_def, M]
      norm_num [Matrix.trace, Matrix.diag, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
    · norm_num [lpKdVQuad_iff, lpKdVStep_def, wth, w, wt, wh, α, β]
  · simp only [Gt, Gh, Gth, kdvGaugeStep_def, Matrix.inv_def, Ring.inverse_eq_inv',
      kdvLaxMat_def, M, kdvQ3Quad_iff]
    norm_num [Matrix.trace, Matrix.diag, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.det_fin_two, wth, lpKdVStep_def]

end GaugeConstruction

end Papers.arxiv_2601_05565
