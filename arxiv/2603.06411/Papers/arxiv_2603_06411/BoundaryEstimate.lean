module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.Diagonality
public import Papers.arxiv_2603_06411.SteadyState

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonpositivity of the Boundary Dissipation Form

This module formalizes Section 4.2 (`\label{ssec:bound}`, Proposition 4.3)
of Hayat–Lichtlé (`arXiv:2603.06411v1`), proving that the boundary term `ℬ` in the Lyapunov energy
identity is nonpositive for all sufficiently small viscosity `μ ∈ (0, μ_b)` whenever the boundary
feedback parameters `(b₀, b₁, c₁)` satisfy the subcritical threshold constraints.

## Main declarations

* `lyapBoundaryCoeffA1`, `lyapBoundaryCoeffA2`, `lyapBoundaryCoeffA3`, `lyapBoundaryCoeffA4`:
  quadratic form coefficients `a₁(μ), a₂(μ), a₃(μ), a₄(μ)` in the expansion of `ℬ`
  (Equation (38)).
* `lyapBoundaryTerm_eq_quadratic`: exact expansion of `ℬ` along linearized boundary conditions
  (Equation (37)).
* `lyapBoundaryDiscD1`, `lyapBoundaryDiscD2`, `lyapBoundaryDiscD3`,
  `lyapBoundary_discriminant_eq`: discriminant factorization
  `a₄(μ)² - 4 a₂(μ) a₃(μ) = μ² (d₁(μ) c₁² + d₂(μ) c₁ + d₃(μ))` (Equations (41)–(42)).
* `bcB0_quadratic_neg`, `bcB1_quadratic_neg`, `bcC1_quadratic_neg`: strict negativity of the
  `μ = 0` boundary quadratic forms on the admissible parameter intervals.
* `lyapBoundaryTerm_nonpos`: Proposition 4.3, showing `ℬ ≤ 0` for all
  `μ ∈ (0, μ_b)` and all classical domain states `(h, v)`.

## Source correspondence

* Section 4.2, Equations (36)–(44): `lyapBoundaryCoeffA1`,
  `lyapBoundaryCoeffA2`, `lyapBoundaryCoeffA3`, `lyapBoundaryCoeffA4`,
  `lyapBoundaryTerm_eq_quadratic`, `lyapBoundaryDiscD1`, `lyapBoundaryDiscD2`,
  `lyapBoundaryDiscD3`, `lyapBoundary_discriminant_eq`.
* Proposition 4.3: `lyapBoundaryTerm_nonpos`,
  `exists_steadyState_lyapBoundaryTerm_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2603_06411

/-! ## Boundary Quadratic Form and Discriminant Factorization -/

/-- Boundary quadratic form coefficient `a₁(μ)` at `x = 0` (Equation (38)). -/
def lyapBoundaryCoeffA1 (g μ b₀ : ℝ) (Hstar Vstar : ℝ → ℝ) : ℝ :=
  let QB0 := lyapWeightQ g μ Hstar Vstar 0 * linMatrixB g μ Hstar Vstar 0;
  let q₂x0 := (1 + μ) * deriv Hstar 0;
  dotProduct ![1, -b₀] (QB0.mulVec ![1, -b₀]) + 4 * μ * b₀ ^ 2 * q₂x0

/-- Boundary quadratic form coefficient `a₂(μ)` at `x = L` (Equation (38)). -/
def lyapBoundaryCoeffA2 (L g μ b₁ : ℝ) (Hstar Vstar : ℝ → ℝ) : ℝ :=
  let QBL := lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L;
  let q₂xL := (1 + μ) * deriv Hstar L;
  -dotProduct ![1, b₁] (QBL.mulVec ![1, b₁]) - 4 * μ * b₁ ^ 2 * q₂xL

/-- Boundary quadratic form coefficient `a₃(μ)` at `x = L` (Equation (38)). -/
def lyapBoundaryCoeffA3 (L g μ c₁ : ℝ) (Hstar Vstar : ℝ → ℝ) : ℝ :=
  let QBL := lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L;
  let q₂L := (1 + μ) * Hstar L;
  let q₂xL := (1 + μ) * deriv Hstar L;
  -dotProduct ![0, μ * c₁] (QBL.mulVec ![0, μ * c₁]) +
    8 * μ ^ 2 * c₁ * q₂L - 4 * μ ^ 3 * c₁ ^ 2 * q₂xL

/-- Boundary quadratic form coefficient `a₄(μ)` at `x = L` (Equation (38)). -/
def lyapBoundaryCoeffA4 (L g μ b₁ c₁ : ℝ) (Hstar Vstar : ℝ → ℝ) : ℝ :=
  let QBL := lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L;
  let q₂L := (1 + μ) * Hstar L;
  let q₂xL := (1 + μ) * deriv Hstar L;
  -2 * dotProduct ![1, b₁] (QBL.mulVec ![0, μ * c₁]) +
    8 * μ * b₁ * q₂L - 8 * μ ^ 2 * b₁ * c₁ * q₂xL

/-- Discriminant quadratic coefficient `d₁(μ)` in `a₄² - 4 a₂ a₃ = μ² (d₁ c₁² + d₂ c₁ + d₃)`
(Equation (42)). -/
def lyapBoundaryDiscD1 (L g μ : ℝ) (Hstar Vstar : ℝ → ℝ) : ℝ :=
  let QBL := lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L;
  let q₂xL := (1 + μ) * deriv Hstar L;
  -4 * QBL 0 0 * QBL 1 1 + 4 * QBL 0 1 ^ 2 - 16 * QBL 0 0 * μ * q₂xL

/-- Discriminant linear coefficient `d₂(μ)` in `a₄² - 4 a₂ a₃ = μ² (d₁ c₁² + d₂ c₁ + d₃)`
(Equation (42)). -/
def lyapBoundaryDiscD2 (L g μ b₁ : ℝ) (Hstar Vstar : ℝ → ℝ) : ℝ :=
  let QBL := lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L;
  let q₂L := (1 + μ) * Hstar L;
  32 * q₂L * (QBL 0 0 + QBL 0 1 * b₁)

/-- Discriminant constant coefficient `d₃(μ)` in `a₄² - 4 a₂ a₃ = μ² (d₁ c₁² + d₂ c₁ + d₃)`
(Equation (42)). -/
def lyapBoundaryDiscD3 (L μ b₁ : ℝ) (Hstar : ℝ → ℝ) : ℝ :=
  let q₂L := (1 + μ) * Hstar L;
  64 * b₁ ^ 2 * q₂L ^ 2

private lemma lyapWeightQ_deriv_entries {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar) (hHx : Hstar x ≠ 0) :
    (deriv (lyapWeightQ g μ Hstar Vstar) x) 0 1 = 0 ∧
    (deriv (lyapWeightQ g μ Hstar Vstar) x) 1 1 = (1 + μ) * deriv Hstar x := by
  have hdV : ContDiff ℝ 1 (deriv Vstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
  have hH1 : ContDiffAt ℝ 1 Hstar x := hH.contDiffAt.of_le one_le_two
  have hQ_eq : lyapWeightQ g μ Hstar Vstar = fun t ↦
      (g + μ * (g - 4 * (1 + μ) * deriv Vstar t / Hstar t)) •
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 + μ) * Hstar t) • !![0, 0; 0, 1] := by
    ext t i j
    fin_cases i <;> fin_cases j <;>
      simp [lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def]; ring
  have hQ_cd : ContDiffAt ℝ 1 (lyapWeightQ g μ Hstar Vstar) x := by
    rw [hQ_eq]
    exact ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiffAt_const.mul hdV.contDiffAt).div hH1 hHx)))).smul contDiffAt_const).add
      ((contDiffAt_const.mul hH1).smul contDiffAt_const)
  have hdQ : HasDerivAt (lyapWeightQ g μ Hstar Vstar)
      (deriv (lyapWeightQ g μ Hstar Vstar) x) x :=
    (hQ_cd.differentiableAt one_ne_zero).hasDerivAt
  refine ⟨?_, ?_⟩
  · have hd01_mat : HasDerivAt (fun t ↦ lyapWeightQ g μ Hstar Vstar t 0 1)
        ((deriv (lyapWeightQ g μ Hstar Vstar) x) 0 1) x :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) (0 : Fin 2))).hasFDerivAt.comp_hasDerivAt x hdQ)
    have hfun0 : (fun t ↦ lyapWeightQ g μ Hstar Vstar t 0 1) = fun _ ↦ (0 : ℝ) := by
      ext t; simp [lyapWeightQ_def]
    rw [hfun0] at hd01_mat
    exact hd01_mat.unique (hasDerivAt_const x (0 : ℝ))
  · have hd11_mat : HasDerivAt (fun t ↦ lyapWeightQ g μ Hstar Vstar t 1 1)
        ((deriv (lyapWeightQ g μ Hstar Vstar) x) 1 1) x :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) (1 : Fin 2))).hasFDerivAt.comp_hasDerivAt x hdQ)
    have hd11_fun : HasDerivAt (fun t ↦ (1 + μ) * Hstar t) ((1 + μ) * deriv Hstar x) x :=
      ((hH.differentiable two_ne_zero x).hasDerivAt).const_mul (1 + μ)
    have hfun_eq : (fun t ↦ lyapWeightQ g μ Hstar Vstar t 1 1) = fun t ↦ (1 + μ) * Hstar t := by
      ext t
      simp [lyapWeightQ_def, lyapTildeQ2_def]
      ring
    rw [hfun_eq] at hd11_mat
    exact hd11_mat.unique hd11_fun

/-- Exact quadratic form expansion of the boundary term `ℬ` along functions satisfying the
linearized boundary conditions (Section 4.2, Equations (36)–(38)). -/
theorem lyapBoundaryTerm_eq_quadratic {L g μ b₀ b₁ c₁ : ℝ}
    {Hstar Vstar h v : ℝ → ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hH0 : Hstar 0 ≠ 0) (hHL : Hstar L ≠ 0)
    (hv0 : v 0 = -b₀ * h 0) (hdv0 : deriv v 0 = 0)
    (hvL : v L = b₁ * h L + μ * c₁ * deriv v L) :
    lyapBoundaryTerm L g μ Hstar Vstar (lyapWeightQ g μ Hstar Vstar) h v =
      lyapBoundaryCoeffA1 g μ b₀ Hstar Vstar * h 0 ^ 2 +
      lyapBoundaryCoeffA2 L g μ b₁ Hstar Vstar * h L ^ 2 +
      lyapBoundaryCoeffA3 L g μ c₁ Hstar Vstar * deriv v L ^ 2 +
      lyapBoundaryCoeffA4 L g μ b₁ c₁ Hstar Vstar * h L * deriv v L := by
  obtain ⟨hdQ0_01, hdQ0_11⟩ := lyapWeightQ_deriv_entries (g := g) (μ := μ) hH hV hH0
  obtain ⟨hdQL_01, hdQL_11⟩ := lyapWeightQ_deriv_entries (g := g) (μ := μ) hH hV hHL
  have hQBL_sym :
      (1 + μ) * Hstar L * linMatrixB g μ Hstar Vstar L 1 0 =
        (g + μ * lyapTildeQ1 g μ Hstar Vstar L) * linMatrixB g μ Hstar Vstar L 0 1 := by
    have hmat : (lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L)ᵀ =
        lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L :=
      lyapWeightQ_mul_linMatrixB_transpose
        (g := g) (μ := μ) (Hstar := Hstar) (Vstar := Vstar) (x := L) hHL
    have h0 := congr_fun (congr_fun hmat 0) 1
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      lyapWeightQ_def, lyapTildeQ2_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add] at h0
    linear_combination h0
  dsimp only [lyapBoundaryTerm_def, lyapBoundaryCoeffA1, lyapBoundaryCoeffA2,
    lyapBoundaryCoeffA3, lyapBoundaryCoeffA4]
  simp only [linMatrixA_def, dotProduct, Matrix.mulVec,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    hdQ0_01, hdQ0_11, hdQL_01, hdQL_11, hv0, hdv0, hvL]
  simp only [lyapWeightQ_def, lyapTildeQ2_def, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (-h L * μ * c₁ * deriv v L) * hQBL_sym

/-- Discriminant factorization `a₄(μ)² - 4 a₂(μ) a₃(μ) = μ² (d₁(μ) c₁² + d₂(μ) c₁ + d₃(μ))`
(Section 4.2, Equations (41)–(42)). -/
theorem lyapBoundary_discriminant_eq {L g μ b₁ c₁ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hHL : Hstar L ≠ 0) :
    lyapBoundaryCoeffA4 L g μ b₁ c₁ Hstar Vstar ^ 2 -
      4 * lyapBoundaryCoeffA2 L g μ b₁ Hstar Vstar *
        lyapBoundaryCoeffA3 L g μ c₁ Hstar Vstar =
    μ ^ 2 * (lyapBoundaryDiscD1 L g μ Hstar Vstar * c₁ ^ 2 +
      lyapBoundaryDiscD2 L g μ b₁ Hstar Vstar * c₁ +
      lyapBoundaryDiscD3 L μ b₁ Hstar) := by
  have hQBL_sym :
      (lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L) 1 0 =
        (lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L) 0 1 := by
    have hmat : (lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L)ᵀ =
        lyapWeightQ g μ Hstar Vstar L * linMatrixB g μ Hstar Vstar L :=
      lyapWeightQ_mul_linMatrixB_transpose
        (g := g) (μ := μ) (Hstar := Hstar) (Vstar := Vstar) (x := L) hHL
    simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hmat 0) 1
  dsimp only [lyapBoundaryCoeffA2, lyapBoundaryCoeffA3, lyapBoundaryCoeffA4,
    lyapBoundaryDiscD1, lyapBoundaryDiscD2, lyapBoundaryDiscD3]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hQBL_sym]
  ring

/-! ## Threshold Negativity at `μ = 0` -/

/-- Strict negativity of the `x = 0` boundary quadratic coefficient at `μ = 0` when
`b₀ ∈ (b₀⁻, b₀⁺)`. -/
theorem bcB0_quadratic_neg {g H₀ V₀ b₀ : ℝ}
    (hg : 0 < g) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub : IsSubcritical g H₀ V₀)
    (hb₀_lo : bcB0Lower g H₀ V₀ < b₀) (hb₀_hi : b₀ < bcB0Upper g H₀ V₀) :
    g * V₀ - 2 * g * H₀ * b₀ + H₀ * V₀ * b₀ ^ 2 < 0 := by
  rw [isSubcritical_iff] at hsub
  have hdisc_pos : 0 < 1 / V₀ ^ 2 - 1 / (g * H₀) := by
    rw [sub_pos, div_lt_div_iff₀ (mul_pos hg hH₀) (sq_pos_of_pos hV₀)]
    nlinarith only [hsub]
  set s := Real.sqrt (1 / V₀ ^ 2 - 1 / (g * H₀))
  have hs_sq : s ^ 2 = 1 / V₀ ^ 2 - 1 / (g * H₀) := Real.sq_sqrt hdisc_pos.le
  simp only [bcB0Lower_def, bcB0Upper_def] at hb₀_lo hb₀_hi
  have h1 : -g * s < b₀ - g / V₀ := by
    have : g * (1 / V₀ - s) = g / V₀ - g * s := by ring
    linarith only [hb₀_lo, this]
  have h2 : b₀ - g / V₀ < g * s := by
    have : g * (1 / V₀ + s) = g / V₀ + g * s := by ring
    linarith only [hb₀_hi, this]
  have hsq : (b₀ - g / V₀) ^ 2 < (g * s) ^ 2 := by nlinarith only [h1, h2]
  have hgs_eq : (g * s) ^ 2 = g ^ 2 / V₀ ^ 2 - g / H₀ := by
    calc (g * s) ^ 2 = g ^ 2 * s ^ 2 := by ring
      _ = g ^ 2 * (1 / V₀ ^ 2 - 1 / (g * H₀)) := by rw [hs_sq]
      _ = g ^ 2 / V₀ ^ 2 - g / H₀ := by field_simp [hg.ne', hH₀.ne', hV₀.ne']
  rw [hgs_eq] at hsq
  have hquad_div : b₀ ^ 2 - 2 * g * b₀ / V₀ + g / H₀ < 0 := by
    have hdiff : (b₀ - g / V₀) ^ 2 - (g ^ 2 / V₀ ^ 2 - g / H₀) =
        b₀ ^ 2 - 2 * g * b₀ / V₀ + g / H₀ := by ring
    linarith only [hsq, hdiff]
  have hmul : H₀ * V₀ * (b₀ ^ 2 - 2 * g * b₀ / V₀ + g / H₀) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hH₀ hV₀) hquad_div
  have hident : H₀ * V₀ * (b₀ ^ 2 - 2 * g * b₀ / V₀ + g / H₀) =
      g * V₀ - 2 * g * H₀ * b₀ + H₀ * V₀ * b₀ ^ 2 := by
    field_simp [hH₀.ne', hV₀.ne']
    ring
  linarith only [hmul, hident]

/-- Strict negativity of the `x = L` boundary quadratic coefficient at `μ = 0` when
`b₁ ∈ ℝ \ [b₁⁻, b₁⁺]`. -/
theorem bcB1_quadratic_neg {g HL VL b₁ : ℝ}
    (hg : 0 < g) (hHL : 0 < HL) (hVL : 0 < VL) (hsub : IsSubcritical g HL VL)
    (hb₁ : b₁ < bcB1Lower g HL VL ∨ bcB1Upper g HL VL < b₁) :
    -(g * VL + 2 * g * HL * b₁ + HL * VL * b₁ ^ 2) < 0 := by
  rw [isSubcritical_iff] at hsub
  have hdisc_pos : 0 < 1 / VL ^ 2 - 1 / (g * HL) := by
    rw [sub_pos, div_lt_div_iff₀ (mul_pos hg hHL) (sq_pos_of_pos hVL)]
    nlinarith only [hsub]
  set s := Real.sqrt (1 / VL ^ 2 - 1 / (g * HL))
  have hs_sq : s ^ 2 = 1 / VL ^ 2 - 1 / (g * HL) := Real.sq_sqrt hdisc_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hgs_pos : 0 < g * s := mul_pos hg hs_pos
  simp only [bcB1Lower_def, bcB1Upper_def] at hb₁
  have hneg_div : -g / VL = -(g / VL) := neg_div VL g
  have hsq : (g * s) ^ 2 < (b₁ + g / VL) ^ 2 := by
    rcases hb₁ with hlo | hhi
    · have h1 : b₁ + g / VL < -g * s := by
        have : g * (-1 / VL - s) = -g / VL - g * s := by ring
        linarith only [hlo, this, hneg_div]
      nlinarith only [h1, hgs_pos]
    · have h2 : g * s < b₁ + g / VL := by
        have : g * (-1 / VL + s) = -g / VL + g * s := by ring
        linarith only [hhi, this, hneg_div]
      nlinarith only [h2, hgs_pos]
  have hgs_eq : (g * s) ^ 2 = g ^ 2 / VL ^ 2 - g / HL := by
    calc (g * s) ^ 2 = g ^ 2 * s ^ 2 := by ring
      _ = g ^ 2 * (1 / VL ^ 2 - 1 / (g * HL)) := by rw [hs_sq]
      _ = g ^ 2 / VL ^ 2 - g / HL := by field_simp [hg.ne', hHL.ne', hVL.ne']
  rw [hgs_eq] at hsq
  have hquad_div : 0 < b₁ ^ 2 + 2 * g * b₁ / VL + g / HL := by
    have hdiff : (b₁ + g / VL) ^ 2 - (g ^ 2 / VL ^ 2 - g / HL) =
        b₁ ^ 2 + 2 * g * b₁ / VL + g / HL := by ring
    linarith only [hsq, hdiff]
  have hmul : 0 < HL * VL * (b₁ ^ 2 + 2 * g * b₁ / VL + g / HL) :=
    mul_pos (mul_pos hHL hVL) hquad_div
  have hident : HL * VL * (b₁ ^ 2 + 2 * g * b₁ / VL + g / HL) =
      g * VL + 2 * g * HL * b₁ + HL * VL * b₁ ^ 2 := by
    field_simp [hHL.ne', hVL.ne']
    ring
  linarith only [hmul, hident]

/-- Strict negativity of the `μ = 0` discriminant polynomial `d₁(0) c₁² + d₂(0) c₁ + d₃(0)`
when `c₁ ∈ (c₁⁻, c₁⁺)`. -/
theorem bcC1_quadratic_neg {g HL VL b₁ c₁ : ℝ}
    (hg : 0 < g) (hHL : 0 < HL) (hVL : 0 < VL) (hsub : IsSubcritical g HL VL)
    (hb₁ : b₁ < bcB1Lower g HL VL ∨ bcB1Upper g HL VL < b₁)
    (hc₁_lo : bcC1Lower g HL VL b₁ < c₁) (hc₁_hi : c₁ < bcC1Upper g HL VL b₁) :
    4 * g * HL * (g * HL - VL ^ 2) * c₁ ^ 2 +
      32 * HL * g * (VL + HL * b₁) * c₁ + 64 * b₁ ^ 2 * HL ^ 2 < 0 := by
  have hb₁_quad : 0 < g * VL + 2 * g * HL * b₁ + HL * VL * b₁ ^ 2 := by
    linarith only [bcB1_quadratic_neg hg hHL hVL hsub hb₁]
  rw [isSubcritical_iff] at hsub
  have hsub_pos : 0 < HL * g - VL ^ 2 := by linarith only [hsub]
  have hrad_pos : 0 < VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL) := by
    have hident : VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL) =
        (VL / g) * (g * VL + 2 * g * HL * b₁ + HL * VL * b₁ ^ 2) := by
      field_simp [hg.ne']
      ring
    rw [hident]
    exact mul_pos (div_pos hVL hg) hb₁_quad
  set r := Real.sqrt (VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL))
  have hr_sq : r ^ 2 = VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL) :=
    Real.sq_sqrt hrad_pos.le
  simp only [bcC1Lower_def, bcC1Upper_def] at hc₁_lo hc₁_hi
  have hc₁_lo' : 4 * (-VL - b₁ * HL - r) < c₁ * (HL * g - VL ^ 2) :=
    (div_lt_iff₀ hsub_pos).mp hc₁_lo
  have hc₁_hi' : c₁ * (HL * g - VL ^ 2) < 4 * (-VL - b₁ * HL + r) :=
    (lt_div_iff₀ hsub_pos).mp hc₁_hi
  have h1 : -4 * r < c₁ * (HL * g - VL ^ 2) + 4 * VL + 4 * b₁ * HL := by linarith only [hc₁_lo']
  have h2 : c₁ * (HL * g - VL ^ 2) + 4 * VL + 4 * b₁ * HL < 4 * r := by linarith only [hc₁_hi']
  have hsq : (c₁ * (HL * g - VL ^ 2) + 4 * VL + 4 * b₁ * HL) ^ 2 < (4 * r) ^ 2 := by
    nlinarith only [h1, h2]
  have hr4_eq : (4 * r) ^ 2 = 16 * VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL) := by
    calc (4 * r) ^ 2 = 16 * r ^ 2 := by ring
      _ = 16 * (VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL)) := by rw [hr_sq]
      _ = 16 * VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL) := by ring
  rw [hr4_eq] at hsq
  have hmul_g : g * (c₁ * (HL * g - VL ^ 2) + 4 * VL + 4 * b₁ * HL) ^ 2 <
      g * (16 * VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL)) :=
    mul_lt_mul_of_pos_left hsq hg
  have hfact : g * (c₁ * (HL * g - VL ^ 2) + 4 * VL + 4 * b₁ * HL) ^ 2 -
      g * (16 * VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL)) =
      (HL * g - VL ^ 2) *
        (g * (HL * g - VL ^ 2) * c₁ ^ 2 + 8 * g * (VL + HL * b₁) * c₁ + 16 * b₁ ^ 2 * HL) := by
    field_simp [hg.ne']
    ring
  have hprod_neg : (HL * g - VL ^ 2) *
      (g * (HL * g - VL ^ 2) * c₁ ^ 2 + 8 * g * (VL + HL * b₁) * c₁ + 16 * b₁ ^ 2 * HL) < 0 := by
    linarith only [hmul_g, hfact]
  have hinner_neg :
      g * (HL * g - VL ^ 2) * c₁ ^ 2 + 8 * g * (VL + HL * b₁) * c₁ + 16 * b₁ ^ 2 * HL < 0 := by
    nlinarith only [hprod_neg, hsub_pos]
  have hscale : 4 * HL *
      (g * (HL * g - VL ^ 2) * c₁ ^ 2 + 8 * g * (VL + HL * b₁) * c₁ + 16 * b₁ ^ 2 * HL) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hinner_neg
  have hscale_eq : 4 * HL *
      (g * (HL * g - VL ^ 2) * c₁ ^ 2 + 8 * g * (VL + HL * b₁) * c₁ + 16 * b₁ ^ 2 * HL) =
      4 * g * HL * (g * HL - VL ^ 2) * c₁ ^ 2 +
        32 * HL * g * (VL + HL * b₁) * c₁ + 64 * b₁ ^ 2 * HL ^ 2 := by
    ring
  linarith only [hscale, hscale_eq]

/-! ## Nonpositivity of the Boundary Quadratic Form -/

/-- A binary quadratic form `a₂ x² + a₃ z² + a₄ x z` with `a₂ < 0` and discriminant
`a₄² - 4 a₂ a₃ ≤ 0` is nonpositive everywhere on `ℝ²`. -/
theorem quadratic_two_var_nonpos {a₂ a₃ a₄ : ℝ}
    (ha₂ : a₂ < 0) (hdisc : a₄ ^ 2 - 4 * a₂ * a₃ ≤ 0) (x z : ℝ) :
    a₂ * x ^ 2 + a₃ * z ^ 2 + a₄ * x * z ≤ 0 := by
  have hident : 4 * a₂ * (a₂ * x ^ 2 + a₃ * z ^ 2 + a₄ * x * z) =
      (2 * a₂ * x + a₄ * z) ^ 2 - (a₄ ^ 2 - 4 * a₂ * a₃) * z ^ 2 := by
    ring
  have hsq1 : 0 ≤ (2 * a₂ * x + a₄ * z) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ -(a₄ ^ 2 - 4 * a₂ * a₃) * z ^ 2 :=
    mul_nonneg (neg_nonneg.mpr hdisc) (sq_nonneg z)
  have h4 : 0 ≤ 4 * a₂ * (a₂ * x ^ 2 + a₃ * z ^ 2 + a₄ * x * z) := by
    linarith only [hident, hsq1, hsq2]
  nlinarith only [ha₂, h4]

/-- Nonpositivity of `lyapBoundaryTerm` whenever `a₁(μ) ≤ 0`, `a₂(μ) < 0`, and
`d₁(μ) c₁² + d₂(μ) c₁ + d₃(μ) ≤ 0`. -/
theorem lyapBoundaryTerm_nonpos_of_coeff_bounds {L g μ b₀ b₁ c₁ : ℝ}
    {Hstar Vstar h v : ℝ → ℝ}
    (hH : ContDiff ℝ 2 Hstar) (hV : ContDiff ℝ 2 Vstar)
    (hH0 : Hstar 0 ≠ 0) (hHL : Hstar L ≠ 0)
    (hdom : IsClassicalDomainState L b₀ b₁ c₁ μ h v)
    (ha₁ : lyapBoundaryCoeffA1 g μ b₀ Hstar Vstar ≤ 0)
    (ha₂ : lyapBoundaryCoeffA2 L g μ b₁ Hstar Vstar < 0)
    (hPd : lyapBoundaryDiscD1 L g μ Hstar Vstar * c₁ ^ 2 +
      lyapBoundaryDiscD2 L g μ b₁ Hstar Vstar * c₁ +
      lyapBoundaryDiscD3 L μ b₁ Hstar ≤ 0) :
    lyapBoundaryTerm L g μ Hstar Vstar (lyapWeightQ g μ Hstar Vstar) h v ≤ 0 := by
  obtain ⟨_, _, hv0, hdv0, hvL⟩ := hdom
  rw [lyapBoundaryTerm_eq_quadratic hH hV hH0 hHL hv0 hdv0 hvL]
  have hdisc_eq := lyapBoundary_discriminant_eq
    (L := L) (g := g) (μ := μ) (b₁ := b₁) (c₁ := c₁) (Vstar := Vstar) hHL
  have hdisc : lyapBoundaryCoeffA4 L g μ b₁ c₁ Hstar Vstar ^ 2 -
      4 * lyapBoundaryCoeffA2 L g μ b₁ Hstar Vstar *
        lyapBoundaryCoeffA3 L g μ c₁ Hstar Vstar ≤ 0 := by
    rw [hdisc_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) hPd
  have h1 : lyapBoundaryCoeffA1 g μ b₀ Hstar Vstar * h 0 ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha₁ (sq_nonneg (h 0))
  have h2 := quadratic_two_var_nonpos ha₂ hdisc (h L) (deriv v L)
  linarith only [h1, h2]

/-! ## `O(μ)` Perturbation Bounds and Proposition 4.3 -/

private lemma steadyState_QB_O_mu_bounds
    {g H₀ V₀ C_V C_H C_Vx1 C_Hx1 μ : ℝ}
    (hg : 0 < g) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hμ_pos : 0 < μ) (hμ_lt_one : μ < 1)
    {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hHx_pos : 0 < Hstar x)
    (hV_lo : V₀ / 2 ≤ Vstar x) (hV_hi : Vstar x ≤ 2 * V₀)
    (hH_lo : H₀ / 2 ≤ Hstar x) (hH_hi : Hstar x ≤ 2 * H₀)
    (hV_diff : |Vstar x - V₀| ≤ C_V * μ)
    (hH_diff : |Hstar x - H₀| ≤ C_H * μ)
    (hdV_bd : |deriv Vstar x| ≤ C_Vx1 * μ)
    (hdH_bd : |deriv Hstar x| ≤ C_Hx1 * μ)
    (hCV_nn : 0 ≤ C_V) (hCH_nn : 0 ≤ C_H) (hCVx1_nn : 0 ≤ C_Vx1) (hCHx1_nn : 0 ≤ C_Hx1) :
    let QB := lyapWeightQ g μ Hstar Vstar x * linMatrixB g μ Hstar Vstar x
    let q₂ := (1 + μ) * Hstar x
    let q₂x := (1 + μ) * deriv Hstar x
    let C_q1 := g + 16 * C_Vx1 / H₀
    let C_q2 := C_H + 2 * H₀
    let C_q2x := 2 * C_Hx1
    let C_α := 2 * V₀ * C_q1 + g * C_V
    let C_β := 2 * H₀ * C_q1 + g * C_H
    let C_γ := 2 * V₀ * C_q2 + H₀ * C_V + 8 * C_Hx1
    |QB 0 0 - g * V₀| ≤ C_α * μ ∧
    |QB 0 1 - g * H₀| ≤ C_β * μ ∧
    |QB 1 1 - H₀ * V₀| ≤ C_γ * μ ∧
    |q₂ - H₀| ≤ C_q2 * μ ∧
    |μ * q₂x| ≤ C_q2x * μ ∧
    |QB 0 0| ≤ (g + C_q1) * (2 * V₀) ∧
    |QB 0 1| ≤ (g + C_q1) * (2 * H₀) ∧
    |QB 1 1| ≤ H₀ * V₀ + C_γ ∧
    |q₂| ≤ 4 * H₀ := by
  dsimp only
  set QB := lyapWeightQ g μ Hstar Vstar x * linMatrixB g μ Hstar Vstar x
  set q₁ := g + μ * lyapTildeQ1 g μ Hstar Vstar x
  set q₂ := (1 + μ) * Hstar x
  set q₂x := (1 + μ) * deriv Hstar x
  set C_q1 := g + 16 * C_Vx1 / H₀
  set C_q2 := C_H + 2 * H₀
  set C_q2x := 2 * C_Hx1
  set C_α := 2 * V₀ * C_q1 + g * C_V
  set C_β := 2 * H₀ * C_q1 + g * C_H
  set C_γ := 2 * V₀ * C_q2 + H₀ * C_V + 8 * C_Hx1
  have hVx_pos : 0 < Vstar x := by linarith only [hV₀, hV_lo]
  have habs_Vx : |Vstar x| ≤ 2 * V₀ := by rw [abs_of_pos hVx_pos]; exact hV_hi
  have habs_Hx : |Hstar x| ≤ 2 * H₀ := by rw [abs_of_pos hHx_pos]; exact hH_hi
  have hdV_le : |deriv Vstar x| ≤ C_Vx1 := by nlinarith only [hdV_bd, hμ_lt_one, hCVx1_nn]
  have hdH_le : |deriv Hstar x| ≤ C_Hx1 := by nlinarith only [hdH_bd, hμ_lt_one, hCHx1_nn]
  have hq1_diff : |q₁ - g| ≤ C_q1 * μ := by
    have hdiff_eq : q₁ - g = μ * (g - 4 * (1 + μ) * deriv Vstar x / Hstar x) := by
      dsimp [q₁]; rw [lyapTildeQ1_def]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hμ_pos]
    have htri := abs_sub g (4 * (1 + μ) * deriv Vstar x / Hstar x)
    rw [abs_of_pos hg] at htri
    have hfrac : |4 * (1 + μ) * deriv Vstar x / Hstar x| ≤ 16 * C_Vx1 / H₀ := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos (by positivity : 0 < 1 + μ), abs_of_pos hHx_pos]
      calc 4 * (1 + μ) * |deriv Vstar x| / Hstar x
          ≤ 4 * 2 * C_Vx1 / (H₀ / 2) :=
            div_le_div₀ (by positivity) (by gcongr; linarith only [hμ_lt_one])
              (by positivity) hH_lo
        _ = 16 * C_Vx1 / H₀ := by ring
    have hCq1_def : C_q1 = g + 16 * C_Vx1 / H₀ := rfl
    have hmul : |g - 4 * (1 + μ) * deriv Vstar x / Hstar x| * μ ≤ C_q1 * μ :=
      mul_le_mul_of_nonneg_right (by linarith only [htri, hfrac, hCq1_def]) hμ_pos.le
    linarith only [hmul, mul_comm μ |g - 4 * (1 + μ) * deriv Vstar x / Hstar x|]
  have hq1_abs : |q₁| ≤ g + C_q1 := by
    have htri := abs_add_le (q₁ - g) g
    have hsub : q₁ - g + g = q₁ := by ring
    rw [hsub, abs_of_pos hg] at htri
    have hCq1_nn : 0 ≤ C_q1 := by positivity
    nlinarith only [htri, hq1_diff, hμ_lt_one, hCq1_nn]
  have hq2_diff : |q₂ - H₀| ≤ C_q2 * μ := by
    have heq : q₂ - H₀ = (Hstar x - H₀) + μ * Hstar x := by dsimp [q₂]; ring
    rw [heq]
    have htri := abs_add_le (Hstar x - H₀) (μ * Hstar x)
    rw [abs_mul, abs_of_pos hμ_pos] at htri
    have hmul : μ * |Hstar x| ≤ 2 * H₀ * μ := by nlinarith only [habs_Hx, hμ_pos]
    have hCq2_def : C_q2 = C_H + 2 * H₀ := rfl
    linarith only [htri, hH_diff, hmul, hCq2_def]
  have hq2_abs : |q₂| ≤ 4 * H₀ := by
    rw [abs_of_pos (by positivity : 0 < q₂)]
    dsimp only [q₂]
    nlinarith only [hH_hi, hμ_pos, hμ_lt_one, hH₀]
  have hq2x_abs : |μ * q₂x| ≤ C_q2x * μ := by
    rw [abs_mul, abs_of_pos hμ_pos]
    have h1 : |q₂x| ≤ C_q2x := by
      dsimp only [q₂x, C_q2x]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + μ)]
      nlinarith only [hdH_le, hμ_pos, hμ_lt_one, hCHx1_nn]
    nlinarith only [h1, hμ_pos, mul_comm μ |q₂x|]
  have hQB00_eq : QB 0 0 = q₁ * Vstar x := by
    simp [QB, lyapWeightQ_def, linMatrixB_def, q₁]
  have hQB01_eq : QB 0 1 = q₁ * Hstar x := by
    simp [QB, lyapWeightQ_def, linMatrixB_def, q₁]
  have hQB11_eq : QB 1 1 = q₂ * Vstar x - 4 * μ * q₂x := by
    have hraw : QB 1 1 = q₂ * (Vstar x - 4 * μ * deriv Hstar x / Hstar x) := by
      simp only [QB, lyapWeightQ_def, lyapTildeQ2_def, linMatrixB_def, q₂, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
      ring
    rw [hraw]
    dsimp only [q₂, q₂x]
    field_simp [hHx_pos.ne']
  have hα_diff : |QB 0 0 - g * V₀| ≤ C_α * μ := by
    rw [hQB00_eq]
    have heq : q₁ * Vstar x - g * V₀ = (q₁ - g) * Vstar x + g * (Vstar x - V₀) := by ring
    rw [heq]
    have htri := abs_add_le ((q₁ - g) * Vstar x) (g * (Vstar x - V₀))
    rw [abs_mul, abs_mul, abs_of_pos hg] at htri
    have ht1 : |q₁ - g| * |Vstar x| ≤ (2 * V₀ * C_q1) * μ := by
      calc |q₁ - g| * |Vstar x| ≤ (C_q1 * μ) * (2 * V₀) := by gcongr
        _ = (2 * V₀ * C_q1) * μ := by ring
    have ht2 : g * |Vstar x - V₀| ≤ (g * C_V) * μ := by
      calc g * |Vstar x - V₀| ≤ g * (C_V * μ) := by gcongr
        _ = (g * C_V) * μ := by ring
    have hCα_def : C_α = 2 * V₀ * C_q1 + g * C_V := rfl
    linarith only [htri, ht1, ht2, hCα_def]
  have hβ_diff : |QB 0 1 - g * H₀| ≤ C_β * μ := by
    rw [hQB01_eq]
    have heq : q₁ * Hstar x - g * H₀ = (q₁ - g) * Hstar x + g * (Hstar x - H₀) := by ring
    rw [heq]
    have htri := abs_add_le ((q₁ - g) * Hstar x) (g * (Hstar x - H₀))
    rw [abs_mul, abs_mul, abs_of_pos hg] at htri
    have ht1 : |q₁ - g| * |Hstar x| ≤ (2 * H₀ * C_q1) * μ := by
      calc |q₁ - g| * |Hstar x| ≤ (C_q1 * μ) * (2 * H₀) := by gcongr
        _ = (2 * H₀ * C_q1) * μ := by ring
    have ht2 : g * |Hstar x - H₀| ≤ (g * C_H) * μ := by
      calc g * |Hstar x - H₀| ≤ g * (C_H * μ) := by gcongr
        _ = (g * C_H) * μ := by ring
    have hCβ_def : C_β = 2 * H₀ * C_q1 + g * C_H := rfl
    linarith only [htri, ht1, ht2, hCβ_def]
  have hγ_diff : |QB 1 1 - H₀ * V₀| ≤ C_γ * μ := by
    rw [hQB11_eq]
    have heq : q₂ * Vstar x - 4 * μ * q₂x - H₀ * V₀ =
        ((q₂ - H₀) * Vstar x + H₀ * (Vstar x - V₀)) + (-4 * (μ * q₂x)) := by ring
    rw [heq]
    have htri1 := abs_add_le ((q₂ - H₀) * Vstar x + H₀ * (Vstar x - V₀)) (-4 * (μ * q₂x))
    have htri2 := abs_add_le ((q₂ - H₀) * Vstar x) (H₀ * (Vstar x - V₀))
    simp only [abs_mul, abs_of_pos hH₀, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 4)] at htri1 htri2
    have ht1 : |q₂ - H₀| * |Vstar x| ≤ (2 * V₀ * C_q2) * μ := by
      calc |q₂ - H₀| * |Vstar x| ≤ (C_q2 * μ) * (2 * V₀) := by gcongr
        _ = (2 * V₀ * C_q2) * μ := by ring
    have ht2 : H₀ * |Vstar x - V₀| ≤ (H₀ * C_V) * μ := by
      calc H₀ * |Vstar x - V₀| ≤ H₀ * (C_V * μ) := by gcongr
        _ = (H₀ * C_V) * μ := by ring
    have ht3 : 4 * (|μ| * |q₂x|) ≤ (8 * C_Hx1) * μ := by
      rw [← abs_mul]
      calc 4 * |μ * q₂x| ≤ 4 * (C_q2x * μ) := by gcongr
        _ = (8 * C_Hx1) * μ := by dsimp only [C_q2x]; ring
    have hCγ_def : C_γ = 2 * V₀ * C_q2 + H₀ * C_V + 8 * C_Hx1 := rfl
    linarith only [htri1, htri2, ht1, ht2, ht3, hCγ_def]
  have hα_abs : |QB 0 0| ≤ (g + C_q1) * (2 * V₀) := by
    rw [hQB00_eq, abs_mul]
    exact mul_le_mul hq1_abs habs_Vx (abs_nonneg _) (by positivity)
  have hβ_abs : |QB 0 1| ≤ (g + C_q1) * (2 * H₀) := by
    rw [hQB01_eq, abs_mul]
    exact mul_le_mul hq1_abs habs_Hx (abs_nonneg _) (by positivity)
  have hγ_abs : |QB 1 1| ≤ H₀ * V₀ + C_γ := by
    have htri := abs_add_le (QB 1 1 - H₀ * V₀) (H₀ * V₀)
    have hsub : QB 1 1 - H₀ * V₀ + H₀ * V₀ = QB 1 1 := by ring
    rw [hsub, abs_of_pos (mul_pos hH₀ hV₀)] at htri
    have hCγ_nn : 0 ≤ C_γ := by positivity
    nlinarith only [htri, hγ_diff, hμ_lt_one, hCγ_nn]
  exact ⟨hα_diff, hβ_diff, hγ_diff, hq2_diff, hq2x_abs, hα_abs, hβ_abs, hγ_abs, hq2_abs⟩

/-- Nonpositivity of the boundary term `ℬ` for all sufficiently small viscosity `μ ∈ (0, μ_b)`
and all classical domain states `(h, v)` along a steady-state family satisfying the
singular-perturbation bounds of Proposition 2.1 (Section 4.2, Proposition 4.3). -/
theorem lyapBoundaryTerm_nonpos
    {L g H₀ V₀ b₀ b₁ c₁ μ_star C_V C_H C_Vx1 C_Hx1 : ℝ}
    {Hstar Vstar : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀)
    (hbc : SatisfiesBCConstraints g H₀ V₀ H₀ V₀ b₀ b₁ c₁)
    (hμ_star : 0 < μ_star)
    (hCV : 0 < C_V) (hCH : 0 < C_H) (hCVx1 : 0 < C_Vx1) (hCHx1 : 0 < C_Hx1)
    (hSteady_family : ∀ μ ∈ Ioo (0 : ℝ) μ_star,
      ContDiff ℝ 2 (Hstar μ) ∧ ContDiff ℝ 2 (Vstar μ) ∧
      (∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar μ x ∧ 0 < Vstar μ x) ∧
      (∀ x ∈ Icc (0 : ℝ) L,
        V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
        H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
        |Vstar μ x - V₀| ≤ C_V * μ ∧
        |Hstar μ x - H₀| ≤ C_H * μ ∧
        |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
        |deriv (Hstar μ) x| ≤ C_Hx1 * μ)) :
    ∃ μ_b > 0, μ_b ≤ μ_star ∧
      ∀ μ ∈ Ioo (0 : ℝ) μ_b, ∀ h v : ℝ → ℝ,
        IsClassicalDomainState L b₀ b₁ c₁ μ h v →
        lyapBoundaryTerm L g μ (Hstar μ) (Vstar μ)
          (lyapWeightQ g μ (Hstar μ) (Vstar μ)) h v ≤ 0 := by
  obtain ⟨hb₀_lo, hb₀_hi, hb₁, hc₁_lo, hc₁_hi⟩ := hbc
  set a₁₀ := g * V₀ - 2 * g * H₀ * b₀ + H₀ * V₀ * b₀ ^ 2
  set a₂₀ := -(g * V₀ + 2 * g * H₀ * b₁ + H₀ * V₀ * b₁ ^ 2)
  set d₁₀ := 4 * g * H₀ * (g * H₀ - V₀ ^ 2)
  set d₂₀ := 32 * H₀ * g * (V₀ + H₀ * b₁)
  set d₃₀ := 64 * b₁ ^ 2 * H₀ ^ 2
  set Pd₀ := d₁₀ * c₁ ^ 2 + d₂₀ * c₁ + d₃₀
  have ha₁₀_neg : a₁₀ < 0 := bcB0_quadratic_neg hg hH₀ hV₀ hsub₀ hb₀_lo hb₀_hi
  have ha₂₀_neg : a₂₀ < 0 := bcB1_quadratic_neg hg hH₀ hV₀ hsub₀ hb₁
  have hPd₀_neg : Pd₀ < 0 := bcC1_quadratic_neg hg hH₀ hV₀ hsub₀ hb₁ hc₁_lo hc₁_hi
  set ε₁ := -a₁₀
  set ε₂ := -a₂₀
  set ε₃ := -Pd₀
  have hε₁ : 0 < ε₁ := neg_pos.mpr ha₁₀_neg
  have hε₂ : 0 < ε₂ := neg_pos.mpr ha₂₀_neg
  have hε₃ : 0 < ε₃ := neg_pos.mpr hPd₀_neg
  set C_q1 := g + 16 * C_Vx1 / H₀
  set C_q2 := C_H + 2 * H₀
  set C_q2x := 2 * C_Hx1
  set C_α := 2 * V₀ * C_q1 + g * C_V
  set C_β := 2 * H₀ * C_q1 + g * C_H
  set C_γ := 2 * V₀ * C_q2 + H₀ * C_V + 8 * C_Hx1
  set M_α := (g + C_q1) * (2 * V₀)
  set M_β := (g + C_q1) * (2 * H₀)
  set M_γ := H₀ * V₀ + C_γ
  set K₁ := C_α + 2 * |b₀| * C_β + b₀ ^ 2 * C_γ + 4 * b₀ ^ 2 * C_q2x + 1
  set K₂ := C_α + 2 * |b₁| * C_β + b₁ ^ 2 * C_γ + 4 * b₁ ^ 2 * C_q2x + 1
  set K_d1 := 4 * (C_α * M_γ + g * V₀ * C_γ) + 4 * C_β * (M_β + g * H₀) + 16 * M_α * C_q2x
  set K_d2 := 32 * C_q2 * (M_α + M_β * |b₁|) + 32 * H₀ * (C_α + C_β * |b₁|)
  set K_d3 := 64 * b₁ ^ 2 * C_q2 * (4 * H₀ + H₀)
  set K₃ := K_d1 * c₁ ^ 2 + K_d2 * |c₁| + K_d3 + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁, C_α, C_β, C_γ, C_q1, C_q2, C_q2x]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂, C_α, C_β, C_γ, C_q1, C_q2, C_q2x]; positivity
  have hK₃ : 0 < K₃ := by
    dsimp [K₃, K_d1, K_d2, K_d3, M_α, M_β, M_γ, C_α, C_β, C_γ, C_q1, C_q2, C_q2x]; positivity
  set μ_b := min (min μ_star 1) (min (ε₁ / (2 * K₁)) (min (ε₂ / (2 * K₂)) (ε₃ / (2 * K₃))))
  have hμ_b_pos : 0 < μ_b := by
    dsimp [μ_b]
    refine lt_min (lt_min hμ_star zero_lt_one) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hμ_b_le : μ_b ≤ μ_star := le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨μ_b, hμ_b_pos, hμ_b_le, fun μ hμ h v hdom ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  have hμ_lt_one : μ < 1 :=
    lt_of_lt_of_le hμ.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hμ_in_star : μ ∈ Ioo 0 μ_star := ⟨hμ.1, lt_of_lt_of_le hμ.2 hμ_b_le⟩
  have hμ_K1 : μ ≤ ε₁ / (2 * K₁) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hμ_K2 : μ ≤ ε₂ / (2 * K₂) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hμ_K3 : μ ≤ ε₃ / (2 * K₃) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨hH_cd, hV_cd, hHV_pos, hbd⟩ := hSteady_family μ hμ_in_star
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hL_mem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hbd0 := hbd 0 h0_mem
  have hbdL := hbd L hL_mem
  obtain ⟨hα0_diff, hβ0_diff, hγ0_diff, _, hq2x0_abs, _, _, _, _⟩ :=
    steadyState_QB_O_mu_bounds hg hH₀ hV₀ hμ_pos hμ_lt_one
      (hHV_pos 0 h0_mem).1 hbd0.1 hbd0.2.1 hbd0.2.2.1 hbd0.2.2.2.1
      hbd0.2.2.2.2.1 hbd0.2.2.2.2.2.1 hbd0.2.2.2.2.2.2.1 hbd0.2.2.2.2.2.2.2
      hCV.le hCH.le hCVx1.le hCHx1.le
  obtain ⟨hαL_diff, hβL_diff, hγL_diff, hq2L_diff, hq2xL_abs,
    hαL_abs, hβL_abs, hγL_abs, hq2L_abs⟩ :=
    steadyState_QB_O_mu_bounds hg hH₀ hV₀ hμ_pos hμ_lt_one
      (hHV_pos L hL_mem).1 hbdL.1 hbdL.2.1 hbdL.2.2.1 hbdL.2.2.2.1
      hbdL.2.2.2.2.1 hbdL.2.2.2.2.2.1 hbdL.2.2.2.2.2.2.1 hbdL.2.2.2.2.2.2.2
      hCV.le hCH.le hCVx1.le hCHx1.le
  have hQB0_sym :
      (lyapWeightQ g μ (Hstar μ) (Vstar μ) 0 * linMatrixB g μ (Hstar μ) (Vstar μ) 0) 1 0 =
        (lyapWeightQ g μ (Hstar μ) (Vstar μ) 0 * linMatrixB g μ (Hstar μ) (Vstar μ) 0) 0 1 := by
    simpa using congr_fun
      (congr_fun (lyapWeightQ_mul_linMatrixB_transpose (g := g) (μ := μ)
        (hHV_pos 0 h0_mem).1.ne') 0) 1
  have hQBL_sym :
      (lyapWeightQ g μ (Hstar μ) (Vstar μ) L * linMatrixB g μ (Hstar μ) (Vstar μ) L) 1 0 =
        (lyapWeightQ g μ (Hstar μ) (Vstar μ) L * linMatrixB g μ (Hstar μ) (Vstar μ) L) 0 1 := by
    simpa using congr_fun
      (congr_fun (lyapWeightQ_mul_linMatrixB_transpose (g := g) (μ := μ)
        (hHV_pos L hL_mem).1.ne') 0) 1
  set QB0 := lyapWeightQ g μ (Hstar μ) (Vstar μ) 0 * linMatrixB g μ (Hstar μ) (Vstar μ) 0
  set QBL := lyapWeightQ g μ (Hstar μ) (Vstar μ) L * linMatrixB g μ (Hstar μ) (Vstar μ) L
  set q₂L := (1 + μ) * Hstar μ L
  set q₂x0 := (1 + μ) * deriv (Hstar μ) 0
  set q₂xL := (1 + μ) * deriv (Hstar μ) L
  have ha₁_diff : |lyapBoundaryCoeffA1 g μ b₀ (Hstar μ) (Vstar μ) - a₁₀| ≤ K₁ * μ := by
    have heq : lyapBoundaryCoeffA1 g μ b₀ (Hstar μ) (Vstar μ) - a₁₀ =
        (QB0 0 0 - g * V₀) + (-2 * b₀) * (QB0 0 1 - g * H₀) +
        b₀ ^ 2 * (QB0 1 1 - H₀ * V₀) + 4 * b₀ ^ 2 * (μ * q₂x0) := by
      simp only [lyapBoundaryCoeffA1, QB0, q₂x0, a₁₀, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hQB0_sym]
      ring
    rw [heq]
    have htri1 := abs_add_le
      ((QB0 0 0 - g * V₀) + (-2 * b₀) * (QB0 0 1 - g * H₀) + b₀ ^ 2 * (QB0 1 1 - H₀ * V₀))
      (4 * b₀ ^ 2 * (μ * q₂x0))
    have htri2 := abs_add_le
      ((QB0 0 0 - g * V₀) + (-2 * b₀) * (QB0 0 1 - g * H₀))
      (b₀ ^ 2 * (QB0 1 1 - H₀ * V₀))
    have htri3 := abs_add_le (QB0 0 0 - g * V₀) ((-2 * b₀) * (QB0 0 1 - g * H₀))
    simp only [abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_sq] at htri1 htri2 htri3
    have hK1_mul : K₁ * μ =
        (C_α + 2 * |b₀| * C_β + b₀ ^ 2 * C_γ + 4 * b₀ ^ 2 * C_q2x) * μ + μ := by
      dsimp only [K₁]; ring
    have hsum :
        |QB0 0 0 - g * V₀| + 2 * |b₀| * |QB0 0 1 - g * H₀| +
          b₀ ^ 2 * |QB0 1 1 - H₀ * V₀| + 4 * b₀ ^ 2 * (|μ| * |q₂x0|) ≤
        (C_α + 2 * |b₀| * C_β + b₀ ^ 2 * C_γ + 4 * b₀ ^ 2 * C_q2x) * μ := by
      have ht1 : 2 * |b₀| * |QB0 0 1 - g * H₀| ≤ 2 * |b₀| * (C_β * μ) :=
        mul_le_mul_of_nonneg_left hβ0_diff (by positivity)
      have ht2 : b₀ ^ 2 * |QB0 1 1 - H₀ * V₀| ≤ b₀ ^ 2 * (C_γ * μ) :=
        mul_le_mul_of_nonneg_left hγ0_diff (sq_nonneg b₀)
      have ht3 : 4 * b₀ ^ 2 * (|μ| * |q₂x0|) ≤ 4 * b₀ ^ 2 * (C_q2x * μ) := by
        rw [← abs_mul]; exact mul_le_mul_of_nonneg_left hq2x0_abs (by positivity)
      linarith only [hα0_diff, ht1, ht2, ht3]
    linarith only [htri1, htri2, htri3, hsum, hK1_mul, hμ_pos]
  have ha₂_diff : |lyapBoundaryCoeffA2 L g μ b₁ (Hstar μ) (Vstar μ) - a₂₀| ≤ K₂ * μ := by
    have heq : lyapBoundaryCoeffA2 L g μ b₁ (Hstar μ) (Vstar μ) - a₂₀ =
        -(QBL 0 0 - g * V₀) + (-2 * b₁) * (QBL 0 1 - g * H₀) +
        (-b₁ ^ 2) * (QBL 1 1 - H₀ * V₀) + (-4 * b₁ ^ 2) * (μ * q₂xL) := by
      have hQBL_sym' :
          (lyapWeightQ g μ (Hstar μ) (Vstar μ) L * linMatrixB g μ (Hstar μ) (Vstar μ) L) 1 0 =
            (lyapWeightQ g μ (Hstar μ) (Vstar μ) L * linMatrixB g μ (Hstar μ) (Vstar μ) L) 0 1 :=
        hQBL_sym
      dsimp only [lyapBoundaryCoeffA2]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hQBL_sym']
      dsimp only [q₂xL, a₂₀]
      ring
    rw [heq]
    have htri1 := abs_add_le
      (-(QBL 0 0 - g * V₀) + (-2 * b₁) * (QBL 0 1 - g * H₀) + (-b₁ ^ 2) * (QBL 1 1 - H₀ * V₀))
      ((-4 * b₁ ^ 2) * (μ * q₂xL))
    have htri2 := abs_add_le
      (-(QBL 0 0 - g * V₀) + (-2 * b₁) * (QBL 0 1 - g * H₀))
      ((-b₁ ^ 2) * (QBL 1 1 - H₀ * V₀))
    have htri3 := abs_add_le (-(QBL 0 0 - g * V₀)) ((-2 * b₁) * (QBL 0 1 - g * H₀))
    simp only [abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_sq] at htri1 htri2 htri3
    have hK2_mul : K₂ * μ =
        (C_α + 2 * |b₁| * C_β + b₁ ^ 2 * C_γ + 4 * b₁ ^ 2 * C_q2x) * μ + μ := by
      dsimp only [K₂]; ring
    have hsum :
        |QBL 0 0 - g * V₀| + 2 * |b₁| * |QBL 0 1 - g * H₀| +
          b₁ ^ 2 * |QBL 1 1 - H₀ * V₀| + 4 * b₁ ^ 2 * (|μ| * |q₂xL|) ≤
        (C_α + 2 * |b₁| * C_β + b₁ ^ 2 * C_γ + 4 * b₁ ^ 2 * C_q2x) * μ := by
      have ht1 : 2 * |b₁| * |QBL 0 1 - g * H₀| ≤ 2 * |b₁| * (C_β * μ) :=
        mul_le_mul_of_nonneg_left hβL_diff (by positivity)
      have ht2 : b₁ ^ 2 * |QBL 1 1 - H₀ * V₀| ≤ b₁ ^ 2 * (C_γ * μ) :=
        mul_le_mul_of_nonneg_left hγL_diff (sq_nonneg b₁)
      have ht3 : 4 * b₁ ^ 2 * (|μ| * |q₂xL|) ≤ 4 * b₁ ^ 2 * (C_q2x * μ) := by
        rw [← abs_mul]; exact mul_le_mul_of_nonneg_left hq2xL_abs (by positivity)
      linarith only [hαL_diff, ht1, ht2, ht3]
    linarith only [htri1, htri2, htri3, hsum, hK2_mul, hμ_pos]
  have hd1_diff : |lyapBoundaryDiscD1 L g μ (Hstar μ) (Vstar μ) - d₁₀| ≤ K_d1 * μ := by
    have hd1_val : lyapBoundaryDiscD1 L g μ (Hstar μ) (Vstar μ) =
        -4 * QBL 0 0 * QBL 1 1 + 4 * QBL 0 1 ^ 2 - 16 * QBL 0 0 * (μ * q₂xL) := by
      dsimp only [lyapBoundaryDiscD1]
      change -4 * QBL 0 0 * QBL 1 1 + 4 * QBL 0 1 ^ 2 - 16 * QBL 0 0 * μ * q₂xL =
        -4 * QBL 0 0 * QBL 1 1 + 4 * QBL 0 1 ^ 2 - 16 * QBL 0 0 * (μ * q₂xL)
      ring
    have heq : lyapBoundaryDiscD1 L g μ (Hstar μ) (Vstar μ) - d₁₀ =
        ((-4) * ((QBL 0 0 - g * V₀) * QBL 1 1 + g * V₀ * (QBL 1 1 - H₀ * V₀)) +
          4 * ((QBL 0 1 - g * H₀) * (QBL 0 1 + g * H₀))) +
          (-16 * QBL 0 0) * (μ * q₂xL) := by
      rw [hd1_val]
      dsimp only [d₁₀]
      ring
    rw [heq]
    have htri1 := abs_add_le
      ((-4) * ((QBL 0 0 - g * V₀) * QBL 1 1 + g * V₀ * (QBL 1 1 - H₀ * V₀)) +
        4 * ((QBL 0 1 - g * H₀) * (QBL 0 1 + g * H₀)))
      ((-16 * QBL 0 0) * (μ * q₂xL))
    have htri2 := abs_add_le
      ((-4) * ((QBL 0 0 - g * V₀) * QBL 1 1 + g * V₀ * (QBL 1 1 - H₀ * V₀)))
      (4 * ((QBL 0 1 - g * H₀) * (QBL 0 1 + g * H₀)))
    have htri3 := abs_add_le ((QBL 0 0 - g * V₀) * QBL 1 1) (g * V₀ * (QBL 1 1 - H₀ * V₀))
    simp only [abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos (by positivity : (0 : ℝ) < 16),
      abs_of_pos hg, abs_of_pos hV₀] at htri1 htri2 htri3
    have hq2xL_abs' : |μ| * |q₂xL| ≤ C_q2x * μ := by
      rw [← abs_mul]; exact hq2xL_abs
    have ht1 : |QBL 0 0 - g * V₀| * |QBL 1 1| ≤ (C_α * M_γ) * μ := by
      calc |QBL 0 0 - g * V₀| * |QBL 1 1| ≤ (C_α * μ) * M_γ := by gcongr
        _ = (C_α * M_γ) * μ := by ring
    have ht2 : g * V₀ * |QBL 1 1 - H₀ * V₀| ≤ (g * V₀ * C_γ) * μ := by
      calc g * V₀ * |QBL 1 1 - H₀ * V₀| ≤ g * V₀ * (C_γ * μ) := by gcongr
        _ = (g * V₀ * C_γ) * μ := by ring
    have hbeta_sum : |QBL 0 1 + g * H₀| ≤ M_β + g * H₀ := by
      have := abs_add_le (QBL 0 1) (g * H₀)
      rw [abs_of_pos (mul_pos hg hH₀)] at this
      linarith only [this, hβL_abs]
    have ht3 : |QBL 0 1 - g * H₀| * |QBL 0 1 + g * H₀| ≤ (C_β * (M_β + g * H₀)) * μ := by
      calc |QBL 0 1 - g * H₀| * |QBL 0 1 + g * H₀|
          ≤ (C_β * μ) * (M_β + g * H₀) := by gcongr
        _ = (C_β * (M_β + g * H₀)) * μ := by ring
    have ht4 : 16 * |QBL 0 0| * (|μ| * |q₂xL|) ≤ (16 * M_α * C_q2x) * μ := by
      calc 16 * |QBL 0 0| * (|μ| * |q₂xL|) ≤ 16 * M_α * (C_q2x * μ) := by gcongr
        _ = (16 * M_α * C_q2x) * μ := by ring
    have hKd1_def : K_d1 =
        4 * (C_α * M_γ + g * V₀ * C_γ) + 4 * C_β * (M_β + g * H₀) + 16 * M_α * C_q2x := rfl
    linarith only [htri1, htri2, htri3, ht1, ht2, ht3, ht4, hKd1_def]
  have hd2_diff : |lyapBoundaryDiscD2 L g μ b₁ (Hstar μ) (Vstar μ) - d₂₀| ≤ K_d2 * μ := by
    have heq : lyapBoundaryDiscD2 L g μ b₁ (Hstar μ) (Vstar μ) - d₂₀ =
        32 * ((q₂L - H₀) * (QBL 0 0 + QBL 0 1 * b₁)) +
          32 * H₀ * ((QBL 0 0 - g * V₀) + (QBL 0 1 - g * H₀) * b₁) := by
      dsimp only [lyapBoundaryDiscD2, q₂L, d₂₀]; ring
    rw [heq]
    have htri1 := abs_add_le
      (32 * ((q₂L - H₀) * (QBL 0 0 + QBL 0 1 * b₁)))
      (32 * H₀ * ((QBL 0 0 - g * V₀) + (QBL 0 1 - g * H₀) * b₁))
    have htri2 := abs_add_le (QBL 0 0) (QBL 0 1 * b₁)
    have htri3 := abs_add_le (QBL 0 0 - g * V₀) ((QBL 0 1 - g * H₀) * b₁)
    have h32 : |(32 : ℝ)| = 32 := abs_of_pos (by positivity)
    have hH₀_abs : |H₀| = H₀ := abs_of_pos hH₀
    simp only [abs_mul, h32, hH₀_abs] at htri1 htri2 htri3
    have ht1 : 32 * (|q₂L - H₀| * |QBL 0 0 + QBL 0 1 * b₁|) ≤
        (32 * C_q2 * (M_α + M_β * |b₁|)) * μ := by
      have hsub1 : |QBL 0 0 + QBL 0 1 * b₁| ≤ M_α + M_β * |b₁| := by
        have : |QBL 0 1| * |b₁| ≤ M_β * |b₁| :=
          mul_le_mul_of_nonneg_right hβL_abs (abs_nonneg b₁)
        linarith only [htri2, hαL_abs, this]
      calc 32 * (|q₂L - H₀| * |QBL 0 0 + QBL 0 1 * b₁|)
          ≤ 32 * ((C_q2 * μ) * (M_α + M_β * |b₁|)) := by gcongr
        _ = (32 * C_q2 * (M_α + M_β * |b₁|)) * μ := by ring
    have ht2 : 32 * H₀ * |(QBL 0 0 - g * V₀) + (QBL 0 1 - g * H₀) * b₁| ≤
        (32 * H₀ * (C_α + C_β * |b₁|)) * μ := by
      have hsub2 : |(QBL 0 0 - g * V₀) + (QBL 0 1 - g * H₀) * b₁| ≤ (C_α + C_β * |b₁|) * μ := by
        have : |QBL 0 1 - g * H₀| * |b₁| ≤ (C_β * μ) * |b₁| :=
          mul_le_mul_of_nonneg_right hβL_diff (abs_nonneg b₁)
        linarith only [htri3, hαL_diff, this]
      calc 32 * H₀ * |(QBL 0 0 - g * V₀) + (QBL 0 1 - g * H₀) * b₁|
          ≤ 32 * H₀ * ((C_α + C_β * |b₁|) * μ) := by gcongr
        _ = (32 * H₀ * (C_α + C_β * |b₁|)) * μ := by ring
    have hKd2_def : K_d2 = 32 * C_q2 * (M_α + M_β * |b₁|) + 32 * H₀ * (C_α + C_β * |b₁|) := rfl
    linarith only [htri1, ht1, ht2, hKd2_def]
  have hd3_diff : |lyapBoundaryDiscD3 L μ b₁ (Hstar μ) - d₃₀| ≤ K_d3 * μ := by
    have heq : lyapBoundaryDiscD3 L μ b₁ (Hstar μ) - d₃₀ =
        64 * b₁ ^ 2 * ((q₂L - H₀) * (q₂L + H₀)) := by
      dsimp [lyapBoundaryDiscD3, q₂L, d₃₀]; ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64), abs_sq]
    have hq2_sum : |q₂L + H₀| ≤ 4 * H₀ + H₀ := by
      have := abs_add_le q₂L H₀
      rw [abs_of_pos hH₀] at this
      linarith only [this, hq2L_abs]
    calc 64 * b₁ ^ 2 * (|q₂L - H₀| * |q₂L + H₀|)
        ≤ 64 * b₁ ^ 2 * ((C_q2 * μ) * (4 * H₀ + H₀)) := by gcongr
      _ = K_d3 * μ := by dsimp [K_d3]; ring
  have hPd_diff :
      |(lyapBoundaryDiscD1 L g μ (Hstar μ) (Vstar μ) * c₁ ^ 2 +
          lyapBoundaryDiscD2 L g μ b₁ (Hstar μ) (Vstar μ) * c₁ +
          lyapBoundaryDiscD3 L μ b₁ (Hstar μ)) - Pd₀| ≤ K₃ * μ := by
    set d₁ := lyapBoundaryDiscD1 L g μ (Hstar μ) (Vstar μ)
    set d₂ := lyapBoundaryDiscD2 L g μ b₁ (Hstar μ) (Vstar μ)
    set d₃ := lyapBoundaryDiscD3 L μ b₁ (Hstar μ)
    have heq : (d₁ * c₁ ^ 2 + d₂ * c₁ + d₃) - Pd₀ =
        (d₁ - d₁₀) * c₁ ^ 2 + (d₂ - d₂₀) * c₁ + (d₃ - d₃₀) := by
      dsimp [Pd₀]; ring
    rw [heq]
    have htri1 := abs_add_le ((d₁ - d₁₀) * c₁ ^ 2 + (d₂ - d₂₀) * c₁) (d₃ - d₃₀)
    have htri2 := abs_add_le ((d₁ - d₁₀) * c₁ ^ 2) ((d₂ - d₂₀) * c₁)
    simp only [abs_mul, abs_sq] at htri2
    have ht1 : |d₁ - d₁₀| * c₁ ^ 2 ≤ (K_d1 * c₁ ^ 2) * μ := by
      calc |d₁ - d₁₀| * c₁ ^ 2 ≤ (K_d1 * μ) * c₁ ^ 2 := by gcongr
        _ = (K_d1 * c₁ ^ 2) * μ := by ring
    have ht2 : |d₂ - d₂₀| * |c₁| ≤ (K_d2 * |c₁|) * μ := by
      calc |d₂ - d₂₀| * |c₁| ≤ (K_d2 * μ) * |c₁| := by gcongr
        _ = (K_d2 * |c₁|) * μ := by ring
    have hK3_mul : K₃ * μ = (K_d1 * c₁ ^ 2 + K_d2 * |c₁| + K_d3) * μ + μ := by
      dsimp [K₃]; ring
    linarith only [htri1, htri2, ht1, ht2, hd3_diff, hK3_mul, hμ_pos]
  have ha₁_le : lyapBoundaryCoeffA1 g μ b₀ (Hstar μ) (Vstar μ) ≤ 0 := by
    have h1 := (abs_le.mp ha₁_diff).2
    have h2 : K₁ * μ ≤ ε₁ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hμ_K1
      linarith only [hμ_K1]
    have hε1_def : ε₁ = -a₁₀ := rfl
    linarith only [h1, h2, hε1_def, hε₁]
  have ha₂_lt : lyapBoundaryCoeffA2 L g μ b₁ (Hstar μ) (Vstar μ) < 0 := by
    have h1 := (abs_le.mp ha₂_diff).2
    have h2 : K₂ * μ ≤ ε₂ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hμ_K2
      linarith only [hμ_K2]
    have hε2_def : ε₂ = -a₂₀ := rfl
    linarith only [h1, h2, hε2_def, hε₂]
  have hPd_le :
      lyapBoundaryDiscD1 L g μ (Hstar μ) (Vstar μ) * c₁ ^ 2 +
        lyapBoundaryDiscD2 L g μ b₁ (Hstar μ) (Vstar μ) * c₁ +
        lyapBoundaryDiscD3 L μ b₁ (Hstar μ) ≤ 0 := by
    have h1 := (abs_le.mp hPd_diff).2
    have h2 : K₃ * μ ≤ ε₃ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hμ_K3
      linarith only [hμ_K3]
    have hε3_def : ε₃ = -Pd₀ := rfl
    linarith only [h1, h2, hε3_def, hε₃]
  exact lyapBoundaryTerm_nonpos_of_coeff_bounds hH_cd hV_cd
    (hHV_pos 0 h0_mem).1.ne' (hHV_pos L hL_mem).1.ne' hdom ha₁_le ha₂_lt hPd_le

/-- Existence of a subcritical steady-state family `(H*(μ), V*(μ))` and a viscosity threshold
`μ_b > 0` such that the boundary term `ℬ` is nonpositive for all `μ ∈ (0, μ_b)` and all
classical domain states `(h, v)` (combining Proposition 2.1 and Proposition 4.3). -/
theorem exists_steadyState_lyapBoundaryTerm_nonpos
    {L g κ H₀ V₀ b₀ b₁ c₁ : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀)
    (hbc : SatisfiesBCConstraints g H₀ V₀ H₀ V₀ b₀ b₁ c₁) :
    ∃ μ_b > 0, ∃ Hstar Vstar : ℝ → ℝ → ℝ,
      ∀ μ ∈ Ioo (0 : ℝ) μ_b,
        IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
        (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
        Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
        ∀ h v : ℝ → ℝ,
          IsClassicalDomainState L b₀ b₁ c₁ μ h v →
          lyapBoundaryTerm L g μ (Hstar μ) (Vstar μ)
            (lyapWeightQ g μ (Hstar μ) (Vstar μ)) h v ≤ 0 := by
  obtain ⟨μ_star, hμ_star, Hstar, Vstar,
    C_V, hCV, C_H, hCH, C_Vx1, hCVx1, C_Hx1, hCHx1,
    _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
    exists_unique_steadyState hL hg hκ hH₀ hV₀ hsub₀
  obtain ⟨μ_b, hμ_b_pos, hμ_b_le, hbdry⟩ :=
    lyapBoundaryTerm_nonpos hL hg hH₀ hV₀ hsub₀ hbc hμ_star hCV hCH hCVx1 hCHx1
      fun μ hμ ↦ by
        obtain ⟨hSt, _, _, _, _, _, hpt⟩ := hspec μ hμ
        obtain ⟨hH, hV, hHV, _, _⟩ := hSt
        refine ⟨hH, hV, hHV, fun x hx ↦ ?_⟩
        obtain ⟨_, _, h1, h2, h3, h4, _, _, h5, h6, h7, h8, _⟩ := hpt x hx
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨μ_b, hμ_b_pos, Hstar, Vstar, fun μ hμ ↦ ?_⟩
  have hμ' : μ ∈ Ioo 0 μ_star := ⟨hμ.1, lt_of_lt_of_le hμ.2 hμ_b_le⟩
  obtain ⟨hSt, hsub, hH0, hV0, hdV0, _, _⟩ := hspec μ hμ'
  exact ⟨hSt, hsub, hH0, hV0, hdV0, fun h v hdom ↦ hbdry μ hμ h v hdom⟩

end Papers.arxiv_2603_06411

end
