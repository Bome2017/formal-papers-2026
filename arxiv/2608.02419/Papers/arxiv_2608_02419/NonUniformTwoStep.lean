module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.NonUniformSplitting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Meso-Step Non-Uniform Splitting, Six-Root Bound, and Three-Interval Transitions

Formalization of the finite-`M`, two-meso-step (`l = 2`) non-uniform stability splitting theory in
Section 3.1.2 of `GPI_Scheme.tex`: the quadratic critical equation, discriminant identities and
intermediate-display discrepancy repair, strict interleaving of critical points `ρ₋ < r_min < ρ₊`,
monotone decomposition on `[0, ∞)`, at-most-6 real boundary roots, exact 1-, 2-, and 3-interval
stability characterizations, and concrete parameter witnesses.

## Main declarations

  - `nonUniformS`, `nonUniformA`, `nonUniformB`, `nonUniformDisc`, `nonUniformQuad`,
    `nonUniformCritSign`, `nonUniformCritPlus`, `nonUniformCritMinus`, `nonUniformDisc_eq`,
    `nonUniformDisc_intermediate_discrepancy`: `l = 2` critical quadratic and discriminant.
  - `nonUniformMacroAmpDeriv_two`, `nonUniformCritSum_two_eq_zero_iff`,
    `nonUniformQuad_eq_mul_sub`, `nonUniformCrit_interleave`, `nonUniformCrit_eq_of_eq`: critical
    root factorization, strict interleaving, and uniform specialization.
  - `nonUniformMacroAmp_two_roots_le_six`, `nonUniformRealStabilityRegion_two_eq_Icc_of_le`,
    `nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt`,
    `nonUniformRealStabilityRegion_two_eq_two_Icc_of_right_gt`,
    `nonUniformRealStabilityRegion_two_eq_three_Icc_of_gt`: 6-root bound and 1/2/3-component
    stability region classifications.
  - `nonUniform_fig7_cases`, `nonUniform_fig2_fig3_cases`, `nonUniform_fig5_cases`: concrete
    parameter witnesses for Figures 2--3, 5, and 7 showing connected, 2-component, and
    3-component regimes.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:M_Critical_Roots_l2}`,
    `\label{fig:One_To_Three_Regions_k5}`.

## Formalization Notes

- In `\label{subsubsec:Non_Uni_R_nm}`, the intermediate line of the `l_n = 2` discriminant expansion
  writes `(R^{n,1} + 2)` instead of `(R^{n,1} + 1)`, whereas the surrounding lines use the exact
  `(R^{n,1} + 1)` expression. `nonUniformDisc_intermediate_discrepancy` exhibits the discrepancy
  (`24 ≠ 16` at `M = 1, R₀ = 1, R₁ = 1` and strict excess `4 R₀ R₁ (R₀ + 1)` for `R₀, R₁ > 0`)
  and verifies the repaired `(R₁ + 1)` equality.
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

/-! ### Two-Meso-Step (`l = 2`) Critical Quadratic, Interleaving, and Discriminant Repair -/

section TwoMesoStepQuadratic

/-- Auxiliary sum `S := R₀ (R₁ + 1) + R₁ (R₀ + 1)` in the `l = 2` critical quadratic. -/
def nonUniformS (R₀ R₁ : ℝ) : ℝ := R₀ * (R₁ + 1) + R₁ * (R₀ + 1)
lemma nonUniformS_def (R₀ R₁ : ℝ) :
    nonUniformS R₀ R₁ = R₀ * (R₁ + 1) + R₁ * (R₀ + 1) := rfl
/-- Difference `A := R₀ - R₁` appearing in the `l = 2` discriminant. -/
def nonUniformA (R₀ R₁ : ℝ) : ℝ := R₀ - R₁
lemma nonUniformA_def (R₀ R₁ : ℝ) : nonUniformA R₀ R₁ = R₀ - R₁ := rfl
/-- Product `B := R₀ R₁ (R₀ + 1) (R₁ + 1)` appearing in the `l = 2` discriminant. -/
def nonUniformB (R₀ R₁ : ℝ) : ℝ := R₀ * R₁ * (R₀ + 1) * (R₁ + 1)
lemma nonUniformB_def (R₀ R₁ : ℝ) :
    nonUniformB R₀ R₁ = R₀ * R₁ * (R₀ + 1) * (R₁ + 1) := rfl
/-- Discriminant `(M + 1)^2 (R₀ - R₁)^2 + 4 R₀ R₁ (R₀ + 1) (R₁ + 1)` of the `l = 2` critical
quadratic. -/
def nonUniformDisc (M : ℕ) (R₀ R₁ : ℝ) : ℝ :=
  ((M : ℝ) + 1) ^ 2 * nonUniformA R₀ R₁ ^ 2 + 4 * nonUniformB R₀ R₁
lemma nonUniformDisc_def (M : ℕ) (R₀ R₁ : ℝ) :
    nonUniformDisc M R₀ R₁ =
      ((M : ℝ) + 1) ^ 2 * nonUniformA R₀ R₁ ^ 2 + 4 * nonUniformB R₀ R₁ := rfl

/-- Quadratic polynomial `(M + 2)(R₀ + 1)(R₁ + 1) ρ² - (M + 1) S ρ + M R₀ R₁` for `l = 2`. -/
def nonUniformQuad (M : ℕ) (R₀ R₁ ρ : ℝ) : ℝ :=
  ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) * ρ ^ 2 -
    ((M : ℝ) + 1) * nonUniformS R₀ R₁ * ρ + (M : ℝ) * R₀ * R₁
lemma nonUniformQuad_def (M : ℕ) (R₀ R₁ ρ : ℝ) :
    nonUniformQuad M R₀ R₁ ρ =
      ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) * ρ ^ 2 -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁ * ρ + (M : ℝ) * R₀ * R₁ := rfl

/-- Signed root formula `((M + 1) S + s √disc) / (2 (M + 2) (R₀ + 1) (R₁ + 1))` for `l = 2`. -/
noncomputable def nonUniformCritSign (s : ℝ) (M : ℕ) (R₀ R₁ : ℝ) : ℝ :=
  (((M : ℝ) + 1) * nonUniformS R₀ R₁ + s * Real.sqrt (nonUniformDisc M R₀ R₁)) /
    (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))
lemma nonUniformCritSign_def (s : ℝ) (M : ℕ) (R₀ R₁ : ℝ) :
    nonUniformCritSign s M R₀ R₁ =
      (((M : ℝ) + 1) * nonUniformS R₀ R₁ + s * Real.sqrt (nonUniformDisc M R₀ R₁)) /
        (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) := rfl

/-- Larger critical root `ρ₊` for `l = 2`. -/
noncomputable def nonUniformCritPlus (M : ℕ) (R₀ R₁ : ℝ) : ℝ := nonUniformCritSign 1 M R₀ R₁
lemma nonUniformCritPlus_def (M : ℕ) (R₀ R₁ : ℝ) :
    nonUniformCritPlus M R₀ R₁ =
      (((M : ℝ) + 1) * nonUniformS R₀ R₁ + Real.sqrt (nonUniformDisc M R₀ R₁)) /
        (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) := by
  simp [nonUniformCritPlus, nonUniformCritSign_def]

/-- Smaller critical root `ρ₋` for `l = 2`. -/
noncomputable def nonUniformCritMinus (M : ℕ) (R₀ R₁ : ℝ) : ℝ := nonUniformCritSign (-1) M R₀ R₁
lemma nonUniformCritMinus_def (M : ℕ) (R₀ R₁ : ℝ) :
    nonUniformCritMinus M R₀ R₁ =
      (((M : ℝ) + 1) * nonUniformS R₀ R₁ - Real.sqrt (nonUniformDisc M R₀ R₁)) /
        (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) := by
  simp [nonUniformCritMinus, nonUniformCritSign_def, sub_eq_add_neg]

lemma nonUniformCritSign_comm (s : ℝ) (M : ℕ) (R₀ R₁ : ℝ) :
    nonUniformCritSign s M R₀ R₁ = nonUniformCritSign s M R₁ R₀ := by
  simp only [nonUniformCritSign_def, nonUniformS, nonUniformDisc_def, nonUniformA, nonUniformB]
  rw [show R₀ * (R₁ + 1) + R₁ * (R₀ + 1) = R₁ * (R₀ + 1) + R₀ * (R₁ + 1) from by ring,
    show (R₀ - R₁) ^ 2 = (R₁ - R₀) ^ 2 from by ring,
    show R₀ * R₁ * (R₀ + 1) * (R₁ + 1) = R₁ * R₀ * (R₁ + 1) * (R₀ + 1) from by ring]
  ring_nf

/-- Discriminant identity `((M + 1) S)^2 - 4 M (M + 2) B = (M + 1)^2 A^2 + 4 B`. -/
theorem nonUniformDisc_eq (M : ℕ) (R₀ R₁ : ℝ) :
    ((M : ℝ) + 1) ^ 2 * nonUniformS R₀ R₁ ^ 2 -
        4 * (M : ℝ) * ((M : ℝ) + 2) * nonUniformB R₀ R₁ =
      nonUniformDisc M R₀ R₁ := by
  rw [nonUniformDisc_def, nonUniformS, nonUniformA, nonUniformB]; ring

lemma nonUniformDisc_pos (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    0 < nonUniformDisc M R₀ R₁ := by
  rw [nonUniformDisc_def, nonUniformB]
  have hB : 0 < R₀ * R₁ * (R₀ + 1) * (R₁ + 1) := by positivity
  linarith [mul_nonneg (sq_nonneg ((M : ℝ) + 1)) (sq_nonneg (nonUniformA R₀ R₁))]

/-- Discrepancy in the intermediate discriminant display for `l = 2`: replacing `(R₁ + 1)` by
`(R₁ + 2)` yields `24 ≠ 16` at `M = 1, R₀ = 1, R₁ = 1` and strictly exceeds `nonUniformDisc` for all
`R₀, R₁ > 0`, whereas `(R₁ + 1)` recovers `nonUniformDisc`. -/
theorem nonUniformDisc_intermediate_discrepancy :
    let alt : ℕ → ℝ → ℝ → ℝ := fun M R₀ R₁ ↦
      ((M : ℝ) + 1) ^ 2 * (R₀ * (R₁ + 1) - R₁ * (R₀ + 1)) ^ 2 +
        4 * R₀ * R₁ * (R₀ + 1) * (R₁ + 2)
    let repaired : ℕ → ℝ → ℝ → ℝ := fun M R₀ R₁ ↦
      ((M : ℝ) + 1) ^ 2 * (R₀ * (R₁ + 1) - R₁ * (R₀ + 1)) ^ 2 +
        4 * R₀ * R₁ * (R₀ + 1) * (R₁ + 1)
    (alt 1 1 1 = 24 ∧ nonUniformDisc 1 1 1 = 16 ∧ alt 1 1 1 ≠ nonUniformDisc 1 1 1) ∧
      (∀ (M : ℕ) {R₀ R₁ : ℝ}, 0 < R₀ → 0 < R₁ →
        alt M R₀ R₁ - nonUniformDisc M R₀ R₁ = 4 * R₀ * R₁ * (R₀ + 1) ∧
          0 < alt M R₀ R₁ - nonUniformDisc M R₀ R₁) ∧
      (∀ (M : ℕ) (R₀ R₁ : ℝ), repaired M R₀ R₁ = nonUniformDisc M R₀ R₁) := by
  intro alt repaired
  refine ⟨⟨by norm_num [alt], by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB],
    by dsimp only [alt]; norm_num [nonUniformDisc_def, nonUniformA, nonUniformB]⟩, ?_, ?_⟩
  · intro M R₀ R₁ h₀ h₁
    have heq : alt M R₀ R₁ - nonUniformDisc M R₀ R₁ = 4 * R₀ * R₁ * (R₀ + 1) := by
      dsimp only [alt]
      rw [nonUniformDisc_def, nonUniformA, nonUniformB]; ring
    exact ⟨heq, by rw [heq]; positivity⟩
  · intro M R₀ R₁
    dsimp only [repaired]
    rw [nonUniformDisc_def, nonUniformA, nonUniformB]; ring

lemma nonUniformMacroAmp_two (M : ℕ) (R₀ R₁ ρ : ℝ) :
    nonUniformMacroAmp 2 M ![R₀, R₁] ρ = ((R₀ + 1) * ρ - R₀) * ((R₁ + 1) * ρ - R₁) * ρ ^ M := by
  simp [nonUniformMacroAmp_apply, Fin.prod_univ_two]

/-- Exact factorization of `nonUniformMacroAmpDeriv` for `l = 2` and `1 ≤ M`. -/
theorem nonUniformMacroAmpDeriv_two {M : ℕ} (hM : 1 ≤ M) (R₀ R₁ ρ : ℝ) :
    nonUniformMacroAmpDeriv 2 M ![R₀, R₁] ρ = ρ ^ (M - 1) * nonUniformQuad M R₀ R₁ ρ := by
  rw [nonUniformMacroAmpDeriv_def, Fin.sum_univ_two, nonUniformQuad_def, nonUniformS]
  have hpow : ρ ^ M = ρ * ρ ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel hM]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1]; simp [Fin.prod_univ_two, hpow]; ring

private lemma lin_factor_eq_mul_sub' {r ρ : ℝ} (hr : r + 1 ≠ 0) :
    (r + 1) * ρ - r = (r + 1) * (ρ - rhoHat r) := by
  rw [rhoHat_apply, mul_sub, mul_div_cancel₀ _ hr]

/-- Equivalence between `nonUniformCritSum 2 M ![R₀, R₁] ρ = 0` and `nonUniformQuad = 0`. -/
theorem nonUniformCritSum_two_eq_zero_iff (M : ℕ) {R₀ R₁ ρ : ℝ}
    (hR₀ : R₀ ≠ -1) (hR₁ : R₁ ≠ -1) (hρ0 : ρ ≠ 0)
    (hρhat₀ : ρ ≠ rhoHat R₀) (hρhat₁ : ρ ≠ rhoHat R₁) :
    nonUniformCritSum 2 M ![R₀, R₁] ρ = 0 ↔ nonUniformQuad M R₀ R₁ ρ = 0 := by
  have hr₀ : R₀ + 1 ≠ 0 := fun h ↦ hR₀ (by linarith)
  have hr₁ : R₁ + 1 ≠ 0 := fun h ↦ hR₁ (by linarith)
  let f₀ := (R₀ + 1) * ρ - R₀; let f₁ := (R₁ + 1) * ρ - R₁
  have hf₀ : f₀ ≠ 0 := by
    dsimp [f₀]; rw [lin_factor_eq_mul_sub' hr₀]; exact mul_ne_zero hr₀ (sub_ne_zero.mpr hρhat₀)
  have hf₁ : f₁ ≠ 0 := by
    dsimp [f₁]; rw [lin_factor_eq_mul_sub' hr₁]; exact mul_ne_zero hr₁ (sub_ne_zero.mpr hρhat₁)
  rw [nonUniformCritSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (M : ℝ) / ρ + ((R₀ + 1) / f₀ + (R₁ + 1) / f₁) = 0 ↔ nonUniformQuad M R₀ R₁ ρ = 0
  have hclear : ρ * f₀ * f₁ * ((M : ℝ) / ρ + ((R₀ + 1) / f₀ + (R₁ + 1) / f₁)) =
      nonUniformQuad M R₀ R₁ ρ := by
    calc ρ * f₀ * f₁ * ((M : ℝ) / ρ + ((R₀ + 1) / f₀ + (R₁ + 1) / f₁))
        = f₀ * f₁ * (ρ * ((M : ℝ) / ρ)) + ρ * f₁ * (f₀ * ((R₀ + 1) / f₀)) +
            ρ * f₀ * (f₁ * ((R₁ + 1) / f₁)) := by ring
      _ = f₀ * f₁ * (M : ℝ) + ρ * f₁ * (R₀ + 1) + ρ * f₀ * (R₁ + 1) := by
          rw [mul_div_cancel₀ _ hρ0, mul_div_cancel₀ _ hf₀, mul_div_cancel₀ _ hf₁]
      _ = nonUniformQuad M R₀ R₁ ρ := by
          dsimp [f₀, f₁]; rw [nonUniformQuad_def, nonUniformS]; ring
  rw [← hclear, mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hρ0 hf₀) hf₁)]

/-- Complete root factorization of `nonUniformQuad` whenever `0 < R₀` and `0 < R₁`. -/
theorem nonUniformQuad_eq_mul_sub (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) (ρ : ℝ) :
    nonUniformQuad M R₀ R₁ ρ =
      ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) *
        (ρ - nonUniformCritMinus M R₀ R₁) * (ρ - nonUniformCritPlus M R₀ R₁) := by
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  have hR01 : R₀ + 1 ≠ 0 := by positivity
  have hR11 : R₁ + 1 ≠ 0 := by positivity
  have hdisc : 0 ≤ nonUniformDisc M R₀ R₁ := (nonUniformDisc_pos M h₀ h₁).le
  have hsum : nonUniformCritMinus M R₀ R₁ + nonUniformCritPlus M R₀ R₁ =
      ((M : ℝ) + 1) * nonUniformS R₀ R₁ / (((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) := by
    rw [nonUniformCritMinus_def, nonUniformCritPlus_def]
    field_simp [hM2, hR01, hR11]; ring
  have hprod : nonUniformCritMinus M R₀ R₁ * nonUniformCritPlus M R₀ R₁ =
      (M : ℝ) * R₀ * R₁ / (((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) := by
    have hnum : (((M : ℝ) + 1) * nonUniformS R₀ R₁ - Real.sqrt (nonUniformDisc M R₀ R₁)) *
        (((M : ℝ) + 1) * nonUniformS R₀ R₁ + Real.sqrt (nonUniformDisc M R₀ R₁)) =
        4 * (M : ℝ) * ((M : ℝ) + 2) * nonUniformB R₀ R₁ := by
      have h1 : (((M : ℝ) + 1) * nonUniformS R₀ R₁ - Real.sqrt (nonUniformDisc M R₀ R₁)) *
          (((M : ℝ) + 1) * nonUniformS R₀ R₁ + Real.sqrt (nonUniformDisc M R₀ R₁)) =
          ((M : ℝ) + 1) ^ 2 * nonUniformS R₀ R₁ ^ 2 -
            Real.sqrt (nonUniformDisc M R₀ R₁) ^ 2 := by ring
      rw [h1, Real.sq_sqrt hdisc, ← nonUniformDisc_eq M R₀ R₁]; ring
    rw [nonUniformCritMinus_def, nonUniformCritPlus_def, div_mul_div_comm, hnum, nonUniformB]
    field_simp [hM2, hR01, hR11]; ring
  calc nonUniformQuad M R₀ R₁ ρ
      = ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) *
          (ρ ^ 2 - (nonUniformCritMinus M R₀ R₁ + nonUniformCritPlus M R₀ R₁) * ρ +
            nonUniformCritMinus M R₀ R₁ * nonUniformCritPlus M R₀ R₁) := by
          rw [hsum, hprod, nonUniformQuad_def]; field_simp [hM2, hR01, hR11]
    _ = ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) *
          (ρ - nonUniformCritMinus M R₀ R₁) * (ρ - nonUniformCritPlus M R₀ R₁) := by ring

lemma nonUniformCritMinus_lt_nonUniformCritPlus (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    nonUniformCritMinus M R₀ R₁ < nonUniformCritPlus M R₀ R₁ := by
  rw [nonUniformCritMinus_def, nonUniformCritPlus_def]
  have hsqrt : 0 < Real.sqrt (nonUniformDisc M R₀ R₁) :=
    Real.sqrt_pos.mpr (nonUniformDisc_pos M h₀ h₁)
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

lemma nonUniformCritMinus_pos {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    0 < nonUniformCritMinus M R₀ R₁ := by
  rw [nonUniformCritMinus_def]
  refine div_pos ?_ (by positivity)
  have hS : 0 < ((M : ℝ) + 1) * nonUniformS R₀ R₁ := by rw [nonUniformS]; positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt : nonUniformDisc M R₀ R₁ < (((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2 := by
    rw [← nonUniformDisc_eq M R₀ R₁, nonUniformB]
    have h4 : 0 < 4 * (M : ℝ) * ((M : ℝ) + 2) * (R₀ * R₁ * (R₀ + 1) * (R₁ + 1)) := by positivity
    linarith
  linarith [Real.sqrt_lt' hS |>.mpr hlt]

private lemma nonUniformQuad_at_rhoHat (M : ℕ) {R₀ R₁ : ℝ} (h₀ : R₀ + 1 ≠ 0) :
    nonUniformQuad M R₀ R₁ (rhoHat R₀) = R₀ * (R₀ - R₁) / (R₀ + 1) := by
  rw [nonUniformQuad_def, nonUniformS, rhoHat_apply]; field_simp [h₀]; ring

/-- Strict interleaving of the two critical roots `0 < ρ₋ < min (r₀, r₁) < ρ₊ < max (r₀, r₁)`
whenever `1 ≤ M`, `0 < R₀`, `0 < R₁`, and `R₀ ≠ R₁`. -/
theorem nonUniformCrit_interleave {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) (hne : R₀ ≠ R₁) :
    0 < nonUniformCritMinus M R₀ R₁ ∧
      nonUniformCritMinus M R₀ R₁ < min (rhoHat R₀) (rhoHat R₁) ∧
      min (rhoHat R₀) (rhoHat R₁) < nonUniformCritPlus M R₀ R₁ ∧
      nonUniformCritPlus M R₀ R₁ < max (rhoHat R₀) (rhoHat R₁) := by
  have hpos := nonUniformCritMinus_pos hM h₀ h₁
  have haux : ∀ {a b : ℝ}, 0 < a → 0 < b → a < b →
      nonUniformCritMinus M a b < rhoHat a ∧ rhoHat a < nonUniformCritPlus M a b ∧
        nonUniformCritPlus M a b < rhoHat b := fun {a b} ha₀ hb₀ hab ↦ by
    have hQa : nonUniformQuad M a b (rhoHat a) < 0 := by
      rw [nonUniformQuad_at_rhoHat M (by linarith)]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha₀ (sub_neg.mpr hab)) (by linarith)
    have hQb : 0 < nonUniformQuad M a b (rhoHat b) := by
      rw [show nonUniformQuad M a b (rhoHat b) = nonUniformQuad M b a (rhoHat b) from by
          simp only [nonUniformQuad_def, nonUniformS]; ring,
        nonUniformQuad_at_rhoHat M (by linarith)]
      exact div_pos (mul_pos hb₀ (sub_pos.mpr hab)) (by linarith)
    rw [nonUniformQuad_eq_mul_sub M ha₀ hb₀] at hQa hQb
    have hprod_a : (rhoHat a - nonUniformCritMinus M a b) *
        (rhoHat a - nonUniformCritPlus M a b) < 0 := by
      nlinarith [show 0 < ((M : ℝ) + 2) * (a + 1) * (b + 1) by positivity]
    have hprod_b : 0 < (rhoHat b - nonUniformCritMinus M a b) *
        (rhoHat b - nonUniformCritPlus M a b) := by
      nlinarith [show 0 < ((M : ℝ) + 2) * (a + 1) * (b + 1) by positivity]
    have hcrit_lt := nonUniformCritMinus_lt_nonUniformCritPlus M ha₀ hb₀
    have ha_bounds :
        nonUniformCritMinus M a b < rhoHat a ∧ rhoHat a < nonUniformCritPlus M a b := by
      rcases mul_neg_iff.mp hprod_a with ⟨hp, hn⟩ | ⟨hn, hp⟩ <;>
        [exact ⟨by linarith, by linarith⟩; linarith]
    have hab_rho : rhoHat a < rhoHat b :=
      rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hab
    have hb_gt : nonUniformCritPlus M a b < rhoHat b := by
      rcases mul_pos_iff.mp hprod_b with ⟨_, hp2⟩ | ⟨_, _⟩ <;> linarith
    exact ⟨ha_bounds.1, ha_bounds.2, hb_gt⟩
  rcases lt_or_gt_of_ne hne with h01 | h10
  · obtain ⟨hA, hB, hC⟩ := haux h₀ h₁ h01
    have hhat := rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith)) h01
    rw [min_eq_left hhat.le, max_eq_right hhat.le]; exact ⟨hpos, hA, hB, hC⟩
  · obtain ⟨hA, hB, hC⟩ := haux h₁ h₀ h10
    have hhat := rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith)) h10
    have hmin_c : nonUniformCritMinus M R₁ R₀ = nonUniformCritMinus M R₀ R₁ := by
      simp only [nonUniformCritMinus, nonUniformCritSign_comm]
    have hmax_c : nonUniformCritPlus M R₁ R₀ = nonUniformCritPlus M R₀ R₁ := by
      simp only [nonUniformCritPlus, nonUniformCritSign_comm]
    rw [hmin_c] at hA; rw [hmax_c] at hB hC
    rw [min_eq_right hhat.le, max_eq_left hhat.le]; exact ⟨hpos, hA, hB, hC⟩

/-- Uniform specialization of `nonUniformCritMinus` and `nonUniformCritPlus` when `R₀ = R₁`. -/
theorem nonUniformCrit_eq_of_eq (M : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    nonUniformCritMinus M R R = (M : ℝ) / ((M : ℝ) + 2) * rhoHat R ∧
      nonUniformCritPlus M R R = rhoHat R := by
  have hdisc : nonUniformDisc M R R = (2 * R * (R + 1)) ^ 2 := by
    rw [nonUniformDisc_def, nonUniformA, nonUniformB]; ring
  have hsqrt : Real.sqrt (nonUniformDisc M R R) = 2 * R * (R + 1) := by
    rw [hdisc, Real.sqrt_sq (by positivity)]
  have hS : nonUniformS R R = 2 * R * (R + 1) := by rw [nonUniformS]; ring
  have hden : R + 1 ≠ 0 := by linarith
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  exact ⟨by rw [nonUniformCritMinus_def, hS, hsqrt, rhoHat_apply]; field_simp [hden, hM2]; ring,
    by rw [nonUniformCritPlus_def, hS, hsqrt, rhoHat_apply]; field_simp [hden, hM2]; ring⟩

end TwoMesoStepQuadratic

/-! ### Monotone Regions, Six-Root Bound, and Connected Component Classification (`l = 2`) -/

section TwoMesoStepSplittingRegions

private lemma crit_bounds_all {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    0 < nonUniformCritMinus M R₀ R₁ ∧
      nonUniformCritMinus M R₀ R₁ < min (rhoHat R₀) (rhoHat R₁) ∧
      min (rhoHat R₀) (rhoHat R₁) ≤ nonUniformCritPlus M R₀ R₁ ∧
      nonUniformCritPlus M R₀ R₁ ≤ max (rhoHat R₀) (rhoHat R₁) := by
  by_cases heq : R₀ = R₁
  · subst heq
    obtain ⟨hcm, hcp⟩ := nonUniformCrit_eq_of_eq M h₀.le
    have hrp := rhoHat_pos h₀
    have hlt1 : (M : ℝ) / ((M : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    simp only [min_self, max_self, hcm, hcp]
    refine ⟨mul_pos (by positivity) hrp, (mul_lt_iff_lt_one_left hrp).mpr hlt1, le_rfl, le_rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := nonUniformCrit_interleave hM h₀ h₁ heq
    exact ⟨h1, h2, h3.le, h4.le⟩

lemma nonUniformMacroAmp_two_pos_of_Ioo (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 (min (rhoHat R₀) (rhoHat R₁))) :
    0 < nonUniformMacroAmp 2 M ![R₀, R₁] ρ := by
  have hr₀ : (0 : ℝ) < R₀ + 1 := by linarith
  have hr₁ : (0 : ℝ) < R₁ + 1 := by linarith
  rw [nonUniformMacroAmp_two, lin_factor_eq_mul_sub' hr₀.ne', lin_factor_eq_mul_sub' hr₁.ne']
  have hlt0 : ρ - rhoHat R₀ < 0 := sub_neg.mpr (lt_of_lt_of_le hρ.2 (min_le_left _ _))
  have hlt1 : ρ - rhoHat R₁ < 0 := sub_neg.mpr (lt_of_lt_of_le hρ.2 (min_le_right _ _))
  exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr₀ hlt0)
    (mul_neg_of_pos_of_neg hr₁ hlt1)) (pow_pos hρ.1 M)

lemma nonUniformMacroAmp_two_neg_of_Ioo (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁))) :
    nonUniformMacroAmp 2 M ![R₀, R₁] ρ < 0 := by
  have hρ_pos : 0 < ρ := lt_trans (lt_min (rhoHat_pos h₀) (rhoHat_pos h₁)) hρ.1
  have hr₀ : (0 : ℝ) < R₀ + 1 := by linarith
  have hr₁ : (0 : ℝ) < R₁ + 1 := by linarith
  rw [nonUniformMacroAmp_two, lin_factor_eq_mul_sub' hr₀.ne', lin_factor_eq_mul_sub' hr₁.ne']
  rcases le_total (rhoHat R₀) (rhoHat R₁) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hρ
    have hpos0 : 0 < (R₀ + 1) * (ρ - rhoHat R₀) := mul_pos hr₀ (sub_pos.mpr hρ.1)
    have hneg1 : (R₁ + 1) * (ρ - rhoHat R₁) < 0 := mul_neg_of_pos_of_neg hr₁ (sub_neg.mpr hρ.2)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos0 hneg1) (pow_pos hρ_pos M)
  · rw [min_eq_right hle, max_eq_left hle] at hρ
    have hneg0 : (R₀ + 1) * (ρ - rhoHat R₀) < 0 := mul_neg_of_pos_of_neg hr₀ (sub_neg.mpr hρ.2)
    have hpos1 : 0 < (R₁ + 1) * (ρ - rhoHat R₁) := mul_pos hr₁ (sub_pos.mpr hρ.1)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg0 hpos1) (pow_pos hρ_pos M)

lemma nonUniformMacroAmp_two_at_min_eq_zero (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    nonUniformMacroAmp 2 M ![R₀, R₁] (min (rhoHat R₀) (rhoHat R₁)) = 0 := by
  have hr₀ : R₀ + 1 ≠ 0 := by linarith
  have hr₁ : R₁ + 1 ≠ 0 := by linarith
  rw [nonUniformMacroAmp_two, lin_factor_eq_mul_sub' hr₀, lin_factor_eq_mul_sub' hr₁]
  rcases min_cases (rhoHat R₀) (rhoHat R₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, sub_self] <;> ring

lemma nonUniformMacroAmp_two_at_max_eq_zero (M : ℕ) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    nonUniformMacroAmp 2 M ![R₀, R₁] (max (rhoHat R₀) (rhoHat R₁)) = 0 := by
  have hr₀ : R₀ + 1 ≠ 0 := by linarith
  have hr₁ : R₁ + 1 ≠ 0 := by linarith
  rw [nonUniformMacroAmp_two, lin_factor_eq_mul_sub' hr₀, lin_factor_eq_mul_sub' hr₁]
  rcases max_cases (rhoHat R₀) (rhoHat R₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, sub_self] <;> ring

private lemma deriv_pos_two_of_Ioo {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    {x : ℝ} (hx0 : 0 < x)
    (hxquad : (x < nonUniformCritMinus M R₀ R₁) ∨ (nonUniformCritPlus M R₀ R₁ < x)) :
    0 < deriv (nonUniformMacroAmp 2 M ![R₀, R₁]) x := by
  rw [deriv_nonUniformMacroAmp, nonUniformMacroAmpDeriv_two hM, nonUniformQuad_eq_mul_sub M h₀ h₁]
  have hlt := nonUniformCritMinus_lt_nonUniformCritPlus M h₀ h₁
  have hq : 0 < (x - nonUniformCritMinus M R₀ R₁) * (x - nonUniformCritPlus M R₀ R₁) := by
    rcases hxquad with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hlt))
    · exact mul_pos (sub_pos.mpr (hlt.trans h)) (sub_pos.mpr h)
  have hc : 0 < ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) := by positivity
  have hqc : 0 < ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) *
      (x - nonUniformCritMinus M R₀ R₁) * (x - nonUniformCritPlus M R₀ R₁) := by
    rw [mul_assoc (((M : ℝ) + 2) * _ * _)]; exact mul_pos hc hq
  exact mul_pos (pow_pos hx0 (M - 1)) hqc

private lemma deriv_neg_two_of_Ioo {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    {x : ℝ} (h1 : nonUniformCritMinus M R₀ R₁ < x) (h2 : x < nonUniformCritPlus M R₀ R₁) :
    deriv (nonUniformMacroAmp 2 M ![R₀, R₁]) x < 0 := by
  have hx0 : 0 < x := (nonUniformCritMinus_pos hM h₀ h₁).trans h1
  rw [deriv_nonUniformMacroAmp, nonUniformMacroAmpDeriv_two hM, nonUniformQuad_eq_mul_sub M h₀ h₁]
  have hq : (x - nonUniformCritMinus M R₀ R₁) * (x - nonUniformCritPlus M R₀ R₁) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
  have hc : 0 < ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) := by positivity
  have hqc : ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) *
      (x - nonUniformCritMinus M R₀ R₁) * (x - nonUniformCritPlus M R₀ R₁) < 0 := by
    rw [mul_assoc (((M : ℝ) + 2) * _ * _)]; exact mul_neg_of_pos_of_neg hc hq
  exact mul_neg_of_pos_of_neg (pow_pos hx0 (M - 1)) hqc

lemma strictMonoOn_nonUniformMacroAmp_two_left {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    StrictMonoOn (nonUniformMacroAmp 2 M ![R₀, R₁]) (Set.Icc 0 (nonUniformCritMinus M R₀ R₁)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  exact deriv_pos_two_of_Ioo hM h₀ h₁ hx.1 (Or.inl hx.2)

lemma strictAntiOn_nonUniformMacroAmp_two_midLeft {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    StrictAntiOn (nonUniformMacroAmp 2 M ![R₀, R₁])
      (Set.Icc (nonUniformCritMinus M R₀ R₁) (min (rhoHat R₀) (rhoHat R₁))) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  exact deriv_neg_two_of_Ioo hM h₀ h₁ hx.1 (lt_of_lt_of_le hx.2 (crit_bounds_all hM h₀ h₁).2.2.1)

lemma strictAntiOn_nonUniformMacroAmp_two_midRight {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    StrictAntiOn (nonUniformMacroAmp 2 M ![R₀, R₁])
      (Set.Icc (min (rhoHat R₀) (rhoHat R₁)) (nonUniformCritPlus M R₀ R₁)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  exact deriv_neg_two_of_Ioo hM h₀ h₁ ((crit_bounds_all hM h₀ h₁).2.1.trans hx.1) hx.2

lemma strictMonoOn_nonUniformMacroAmp_two_right {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    StrictMonoOn (nonUniformMacroAmp 2 M ![R₀, R₁])
      (Set.Icc (nonUniformCritPlus M R₀ R₁) (max (rhoHat R₀) (rhoHat R₁))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  have hx0 : 0 < x :=
    ((nonUniformCritMinus_pos hM h₀ h₁).trans
      (nonUniformCritMinus_lt_nonUniformCritPlus M h₀ h₁)).trans hx.1
  exact deriv_pos_two_of_Ioo hM h₀ h₁ hx0 (Or.inr hx.1)

/-- Maximum of `nonUniformMacroAmp 2 M ![R₀, R₁]` on `[0, min(r₀, r₁)]` occurs at `ρ₋`. -/
lemma nonUniformMacroAmp_two_le_critMinus_of_Icc {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 (min (rhoHat R₀) (rhoHat R₁))) :
    nonUniformMacroAmp 2 M ![R₀, R₁] ρ ≤
      nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) := by
  have hb := crit_bounds_all hM h₀ h₁
  rcases le_total ρ (nonUniformCritMinus M R₀ R₁) with hle | hge
  · exact (strictMonoOn_nonUniformMacroAmp_two_left hM h₀ h₁).monotoneOn
      ⟨hρ.1, hle⟩ ⟨hb.1.le, le_rfl⟩ hle
  · exact (strictAntiOn_nonUniformMacroAmp_two_midLeft hM h₀ h₁).antitoneOn
      ⟨le_rfl, hb.2.1.le⟩ ⟨hge, hρ.2⟩ hge

/-- Maximum of `|nonUniformMacroAmp 2 M ![R₀, R₁]|` on `[min(r₀, r₁), max(r₀, r₁)]` occurs at
`ρ₊`. -/
lemma abs_nonUniformMacroAmp_two_le_critPlus_of_Icc {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁))) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤
      |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| := by
  rcases eq_or_ne R₀ R₁ with rfl | hne
  · simp only [min_self, max_self, Set.Icc_self, Set.mem_singleton_iff] at hρ
    rw [hρ, (nonUniformCrit_eq_of_eq M h₀.le).2]
  · have hb := nonUniformCrit_interleave hM h₀ h₁ hne
    have hnonpos : ∀ x ∈ Set.Icc (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁)),
        nonUniformMacroAmp 2 M ![R₀, R₁] x ≤ 0 := fun x hx ↦ by
      rcases hx.1.eq_or_lt with rfl | hx1
      · rw [nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₁]
      · rcases hx.2.eq_or_lt with rfl | hx2
        · rw [nonUniformMacroAmp_two_at_max_eq_zero M h₀ h₁]
        · exact (nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁ ⟨hx1, hx2⟩).le
    rw [abs_of_nonpos (hnonpos ρ hρ),
      abs_of_nonpos (hnonpos _ ⟨hb.2.2.1.le, hb.2.2.2.le⟩)]
    have hmin_ge : nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁) ≤
        nonUniformMacroAmp 2 M ![R₀, R₁] ρ := by
      rcases le_total ρ (nonUniformCritPlus M R₀ R₁) with hle | hge
      · exact (strictAntiOn_nonUniformMacroAmp_two_midRight hM h₀ h₁).antitoneOn
          ⟨hρ.1, hle⟩ ⟨hb.2.2.1.le, le_rfl⟩ hle
      · exact (strictMonoOn_nonUniformMacroAmp_two_right hM h₀ h₁).monotoneOn
          ⟨le_rfl, hb.2.2.2.le⟩ ⟨hge, hρ.2⟩ hge
    linarith

/-- On `(min (rhoHat R₀) (rhoHat R₁), max (rhoHat R₀) (rhoHat R₁))`, `|nonUniformMacroAmp| = 1`
admits at most 2 real roots. -/
theorem nonUniformMacroAmp_two_roots_mid_le_two {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    let S := {ρ : ℝ | ρ ∈ Set.Ioo (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁)) ∧
      |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| = 1}
    S.Finite ∧ S.ncard ≤ 2 := by
  intro S
  have h1 : ∀ T : Finset ℝ, (↑T ⊆ S) → T.card ≤ 2 := by
    intro T hT
    rcases le_or_gt T.card 2 with hle | hgt
    · exact hle
    · have hlen : 3 ≤ (T.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
      let x₀ := (T.sort (· ≤ ·))[0]; let x₁ := (T.sort (· ≤ ·))[1]
      let x₂ := (T.sort (· ≤ ·))[2]
      have hpw := List.pairwise_iff_getElem.mp T.sortedLT_sort.pairwise
      have hx01 : x₀ < x₁ := hpw 0 1 (by omega) (by omega) (by omega)
      have hx12 : x₁ < x₂ := hpw 1 2 (by omega) (by omega) (by omega)
      have hm0 : x₀ ∈ S := hT ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
      have hm1 : x₁ ∈ S := hT ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
      have hm2 : x₂ ∈ S := hT ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
      have hsub : ∀ x ∈ S, nonUniformMacroAmp 2 M ![R₀, R₁] x = -1 := fun x hx ↦ by
        have hneg := nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁ hx.1
        have hx2 := hx.2
        rw [abs_of_neg hneg] at hx2; linarith
      rcases le_total x₁ (nonUniformCritPlus M R₀ R₁) with hle | hge
      · have heq := (strictAntiOn_nonUniformMacroAmp_two_midRight hM h₀ h₁).injOn
          ⟨hm0.1.1.le, (hx01.trans_le hle).le⟩ ⟨hm1.1.1.le, hle⟩
          ((hsub x₀ hm0).trans (hsub x₁ hm1).symm)
        exact absurd heq hx01.ne
      · have heq := (strictMonoOn_nonUniformMacroAmp_two_right hM h₀ h₁).injOn
          ⟨hge, hm1.1.2.le⟩ ⟨(hx12.le.trans' hge), hm2.1.2.le⟩
          ((hsub x₁ hm1).trans (hsub x₂ hm2).symm)
        exact absurd heq hx12.ne
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    have := h1 T hTsub; omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact h1 hfin.toFinset (by simp)

/-- For `l = 2`, `1 ≤ M`, `0 < R₀`, `0 < R₁`, the boundary equation `|nonUniformMacroAmp| = 1`
admits at most 6 distinct real roots across all of `ℝ`. -/
theorem nonUniformMacroAmp_two_roots_le_six {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
    let S := {ρ : ℝ | |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| = 1}
    S.Finite ∧ S.ncard ≤ 6 := by
  intro S
  have hl : (0 : ℕ) < 2 := by omega
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  have hout := nonUniformMacroAmp_roots_outside_Icc_le_four hl hM hR
  have hmid := nonUniformMacroAmp_two_roots_mid_le_two hM h₀ h₁
  let S₁ := {ρ : ℝ | ρ ∉ Set.Icc (rhoHatMin hl ![R₀, R₁]) (rhoHatMax hl ![R₀, R₁]) ∧
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| = 1}
  let S₂ := {ρ : ℝ | ρ ∈ Set.Ioo (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁)) ∧
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| = 1}
  have hsub : S ⊆ S₁ ∪ S₂ := fun ρ hρ ↦ by
    by_cases hmem : ρ ∈ Set.Icc (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁))
    · rcases hmem.1.eq_or_lt with rfl | h1
      · have h0 := nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₁
        rw [Set.mem_ofPred_eq, h0, abs_zero] at hρ; norm_num at hρ
      · rcases hmem.2.eq_or_lt with rfl | h2
        · have h0 := nonUniformMacroAmp_two_at_max_eq_zero M h₀ h₁
          rw [Set.mem_ofPred_eq, h0, abs_zero] at hρ; norm_num at hρ
        · exact Or.inr ⟨⟨h1, h2⟩, hρ⟩
    · rw [← rhoHatMin_two R₀ R₁, ← rhoHatMax_two R₀ R₁] at hmem
      exact Or.inl ⟨hmem, hρ⟩
  have hU : (S₁ ∪ S₂).Finite := hout.1.union hmid.1
  refine ⟨hU.subset hsub, ?_⟩
  calc S.ncard ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub hU
    _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    _ ≤ 4 + 2 := by linarith [hout.2, hmid.2]
    _ = 6 := by norm_num

private lemma stab_neg_iff_two {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    {ρ_neg : ℝ} (hneg : ρ_neg < 0) (habs : |nonUniformMacroAmp 2 M ![R₀, R₁] ρ_neg| = 1)
    {ρ : ℝ} (hρ : ρ ≤ 0) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤ 1 ↔ ρ_neg ≤ ρ := by
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  have hanti := abs_nonUniformMacroAmp_strictAntiOn_Iic_zero 2 hM hR
  exact ⟨fun hle ↦ not_lt.mp fun hlt ↦ by linarith [hanti hρ hneg.le hlt],
    fun hle ↦ (hanti.antitoneOn hneg.le hρ hle).trans habs.le⟩

private lemma stab_right_iff_two {M : ℕ} {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    {ρ : ℝ} (hρ : max (rhoHat R₀) (rhoHat R₁) ≤ ρ) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤ 1 ↔ ρ ≤ 1 := by
  have hl : (0 : ℕ) < 2 := by omega
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  have hmono := nonUniformMacroAmp_strictMonoOn_gt_rhoHatMax hl (M := M) hR
  rw [rhoHatMax_two] at hmono
  have hmax_lt1 : max (rhoHat R₀) (rhoHat R₁) < 1 :=
    max_lt (rhoHat_lt_one (by linarith)) (rhoHat_lt_one (by linarith))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (lt_max_of_lt_left (rhoHat_pos h₀)) hρ
  have hnonneg : 0 ≤ nonUniformMacroAmp 2 M ![R₀, R₁] ρ := by
    rw [nonUniformMacroAmp_two, lin_factor_eq_mul_sub' (by linarith),
      lin_factor_eq_mul_sub' (by linarith)]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (sub_nonneg.mpr ((le_max_left _ _).trans hρ)))
      (mul_nonneg (by linarith) (sub_nonneg.mpr ((le_max_right _ _).trans hρ))))
      (pow_nonneg hρ_pos.le M)
  rw [abs_of_nonneg hnonneg]
  exact ⟨fun hle ↦ not_lt.mp fun hgt ↦ by
      linarith [hmono hmax_lt1.le hρ hgt, nonUniformMacroAmp_one 2 M ![R₀, R₁]],
    fun hle ↦ (hmono.monotoneOn hρ hmax_lt1.le hle).trans (nonUniformMacroAmp_one 2 M ![R₀, R₁]).le⟩

private lemma stab_left_le_one {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hle : nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 (min (rhoHat R₀) (rhoHat R₁))) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤ 1 := by
  have hnonneg : 0 ≤ nonUniformMacroAmp 2 M ![R₀, R₁] ρ := by
    rcases hρ.1.eq_or_lt with rfl | h1
    · rw [nonUniformMacroAmp_zero_of_pos hM]
    · rcases hρ.2.eq_or_lt with rfl | h2
      · rw [nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₁]
      · exact (nonUniformMacroAmp_two_pos_of_Ioo M h₀ h₁ ⟨h1, h2⟩).le
  rw [abs_of_nonneg hnonneg]
  exact (nonUniformMacroAmp_two_le_critMinus_of_Icc hM h₀ h₁ hρ).trans hle

private lemma stab_left_gt_one {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hgt : 1 < nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁)) :
    ∃ ρa ρb : ℝ, 0 < ρa ∧ ρa < nonUniformCritMinus M R₀ R₁ ∧
      nonUniformCritMinus M R₀ R₁ < ρb ∧ ρb < min (rhoHat R₀) (rhoHat R₁) ∧
      ∀ ρ ∈ Set.Icc 0 (min (rhoHat R₀) (rhoHat R₁)),
        |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤ 1 ↔ ρ ≤ ρa ∨ ρb ≤ ρ := by
  have hb := crit_bounds_all hM h₀ h₁
  have h0 : nonUniformMacroAmp 2 M ![R₀, R₁] 0 = 0 := nonUniformMacroAmp_zero_of_pos hM _
  have hm : nonUniformMacroAmp 2 M ![R₀, R₁] (min (rhoHat R₀) (rhoHat R₁)) = 0 :=
    nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₁
  obtain ⟨ρa, ha_mem, ha_eq⟩ := intermediate_value_Icc hb.1.le
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn
    (⟨by rw [h0]; norm_num, hgt.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨ρb, hb_mem, hb_eq⟩ := intermediate_value_Icc' hb.2.1.le
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn
    (⟨by rw [hm]; norm_num, hgt.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
  have ha_pos : 0 < ρa := lt_of_le_of_ne ha_mem.1 fun h ↦ by
    rw [← h, h0] at ha_eq; norm_num at ha_eq
  have ha_lt : ρa < nonUniformCritMinus M R₀ R₁ := lt_of_le_of_ne ha_mem.2 fun h ↦ by
    rw [h] at ha_eq; linarith
  have hb_gt : nonUniformCritMinus M R₀ R₁ < ρb := lt_of_le_of_ne hb_mem.1 fun h ↦ by
    rw [← h] at hb_eq; linarith
  have hb_lt : ρb < min (rhoHat R₀) (rhoHat R₁) := lt_of_le_of_ne hb_mem.2 fun h ↦ by
    rw [h, hm] at hb_eq; norm_num at hb_eq
  have hmono := strictMonoOn_nonUniformMacroAmp_two_left hM h₀ h₁
  have hanti := strictAntiOn_nonUniformMacroAmp_two_midLeft hM h₀ h₁
  refine ⟨ρa, ρb, ha_pos, ha_lt, hb_gt, hb_lt, fun ρ hρ ↦ ?_⟩
  have hnonneg : 0 ≤ nonUniformMacroAmp 2 M ![R₀, R₁] ρ := by
    rcases hρ.1.eq_or_lt with rfl | h1
    · rw [h0]
    · rcases hρ.2.eq_or_lt with rfl | h2
      · rw [hm]
      · exact (nonUniformMacroAmp_two_pos_of_Ioo M h₀ h₁ ⟨h1, h2⟩).le
  rw [abs_of_nonneg hnonneg]
  rcases le_total ρ (nonUniformCritMinus M R₀ R₁) with hle | hge
  · refine ⟨fun h1 ↦ Or.inl (not_lt.mp fun hgt_a ↦ by
        linarith [hmono ha_mem ⟨hρ.1, hle⟩ hgt_a]), ?_⟩
    rintro (hle_a | hge_b)
    · exact ha_eq ▸ hmono.monotoneOn ⟨hρ.1, hle⟩ ha_mem hle_a
    · linarith
  · refine ⟨fun h1 ↦ Or.inr (not_lt.mp fun hlt_b ↦ by
        linarith [hanti ⟨hge, hρ.2⟩ hb_mem hlt_b]), ?_⟩
    rintro (hle_a | hge_b)
    · linarith
    · exact hb_eq ▸ hanti.antitoneOn hb_mem ⟨hge, hρ.2⟩ hge_b

private lemma stab_mid_le_one {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hle : |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| ≤ 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁))) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤ 1 :=
  (abs_nonUniformMacroAmp_two_le_critPlus_of_Icc hM h₀ h₁ hρ).trans hle

private lemma stab_mid_gt_one {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hgt : 1 < |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)|) :
    min (rhoHat R₀) (rhoHat R₁) < nonUniformCritPlus M R₀ R₁ ∧
    nonUniformCritPlus M R₀ R₁ < max (rhoHat R₀) (rhoHat R₁) ∧
    ∃ ρc ρd : ℝ, min (rhoHat R₀) (rhoHat R₁) < ρc ∧ ρc < nonUniformCritPlus M R₀ R₁ ∧
      nonUniformCritPlus M R₀ R₁ < ρd ∧ ρd < max (rhoHat R₀) (rhoHat R₁) ∧
      ∀ ρ ∈ Set.Icc (min (rhoHat R₀) (rhoHat R₁)) (max (rhoHat R₀) (rhoHat R₁)),
        |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| ≤ 1 ↔ ρ ≤ ρc ∨ ρd ≤ ρ := by
  have hne : R₀ ≠ R₁ := by
    rintro rfl
    rw [(nonUniformCrit_eq_of_eq M h₀.le).2, ← min_self (rhoHat R₀),
      nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₀, abs_zero] at hgt
    norm_num at hgt
  have hb := nonUniformCrit_interleave hM h₀ h₁ hne
  have hneg_p : nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁) < 0 :=
    nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁ ⟨hb.2.2.1, hb.2.2.2⟩
  have hp_neg1 : nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁) < -1 := by
    rw [abs_of_neg hneg_p] at hgt; linarith
  have hm1 : nonUniformMacroAmp 2 M ![R₀, R₁] (min (rhoHat R₀) (rhoHat R₁)) = 0 :=
    nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₁
  have hm2 : nonUniformMacroAmp 2 M ![R₀, R₁] (max (rhoHat R₀) (rhoHat R₁)) = 0 :=
    nonUniformMacroAmp_two_at_max_eq_zero M h₀ h₁
  obtain ⟨ρc, hc_mem, hc_eq⟩ := intermediate_value_Icc' hb.2.2.1.le
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn
    (⟨hp_neg1.le, by rw [hm1]; norm_num⟩ : (-1 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨ρd, hd_mem, hd_eq⟩ := intermediate_value_Icc hb.2.2.2.le
    (continuous_nonUniformMacroAmp 2 M ![R₀, R₁]).continuousOn
    (⟨hp_neg1.le, by rw [hm2]; norm_num⟩ : (-1 : ℝ) ∈ Set.Icc _ _)
  have hc_gt : min (rhoHat R₀) (rhoHat R₁) < ρc := lt_of_le_of_ne hc_mem.1 fun h ↦ by
    rw [← h, hm1] at hc_eq; norm_num at hc_eq
  have hc_lt : ρc < nonUniformCritPlus M R₀ R₁ := lt_of_le_of_ne hc_mem.2 fun h ↦ by
    rw [h] at hc_eq; linarith
  have hd_gt : nonUniformCritPlus M R₀ R₁ < ρd := lt_of_le_of_ne hd_mem.1 fun h ↦ by
    rw [← h] at hd_eq; linarith
  have hd_lt : ρd < max (rhoHat R₀) (rhoHat R₁) := lt_of_le_of_ne hd_mem.2 fun h ↦ by
    rw [h, hm2] at hd_eq; norm_num at hd_eq
  have hanti := strictAntiOn_nonUniformMacroAmp_two_midRight hM h₀ h₁
  have hmono := strictMonoOn_nonUniformMacroAmp_two_right hM h₀ h₁
  refine ⟨hb.2.2.1, hb.2.2.2, ρc, ρd, hc_gt, hc_lt, hd_gt, hd_lt, fun ρ hρ ↦ ?_⟩
  have hnonpos : nonUniformMacroAmp 2 M ![R₀, R₁] ρ ≤ 0 := by
    rcases hρ.1.eq_or_lt with rfl | h1
    · rw [hm1]
    · rcases hρ.2.eq_or_lt with rfl | h2
      · rw [hm2]
      · exact (nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁ ⟨h1, h2⟩).le
  rw [abs_of_nonpos hnonpos]
  rcases le_total ρ (nonUniformCritPlus M R₀ R₁) with hle | hge
  · refine ⟨fun h1 ↦ Or.inl (not_lt.mp fun hgt_c ↦ by
        linarith [hanti hc_mem ⟨hρ.1, hle⟩ hgt_c]), ?_⟩
    rintro (hle_c | hge_d)
    · have := hanti.antitoneOn ⟨hρ.1, hle⟩ hc_mem hle_c; linarith
    · linarith
  · refine ⟨fun h1 ↦ Or.inr (not_lt.mp fun hlt_d ↦ by
        linarith [hmono ⟨hge, hρ.2⟩ hd_mem hlt_d]), ?_⟩
    rintro (hle_c | hge_d)
    · linarith
    · have := hmono.monotoneOn hd_mem ⟨hge, hρ.2⟩ hge_d; linarith

/-- Case 1 (connected): if both critical peak magnitudes `≤ 1`, the `l = 2` stability region is
a single closed interval `[ρ_neg, 1]` and is connected. -/
theorem nonUniformRealStabilityRegion_two_eq_Icc_of_le {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hp₁ : nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) ≤ 1)
    (hp₂ : |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| ≤ 1) :
    ∃ ρ_neg : ℝ, ρ_neg < 0 ∧
      nonUniformRealStabilityRegion 2 M ![R₀, R₁] = Set.Icc ρ_neg 1 ∧
      IsConnected (nonUniformRealStabilityRegion 2 M ![R₀, R₁]) := by
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  obtain ⟨ρ_neg, ⟨hneg, habs⟩, _⟩ := existsUnique_neg_root_nonUniformMacroAmp 2 hM hR
  have hmax1 : max (rhoHat R₀) (rhoHat R₁) < 1 :=
    max_lt (rhoHat_lt_one (by linarith)) (rhoHat_lt_one (by linarith))
  have hmin0 : 0 < min (rhoHat R₀) (rhoHat R₁) := lt_min (rhoHat_pos h₀) (rhoHat_pos h₁)
  have heq : nonUniformRealStabilityRegion 2 M ![R₀, R₁] = Set.Icc ρ_neg 1 := by
    ext ρ; rw [mem_nonUniformRealStabilityRegion_iff, Set.mem_Icc]
    rcases le_total ρ 0 with hle0 | hge0
    · rw [stab_neg_iff_two hM h₀ h₁ hneg habs hle0]
      exact ⟨fun h ↦ ⟨h, hle0.trans zero_le_one⟩, fun h ↦ h.1⟩
    · rcases le_total ρ (min (rhoHat R₀) (rhoHat R₁)) with hmin | hmin
      · exact ⟨fun _ ↦ ⟨hneg.le.trans hge0, hmin.trans (min_le_max.trans hmax1.le)⟩,
          fun _ ↦ stab_left_le_one hM h₀ h₁ hp₁ ⟨hge0, hmin⟩⟩
      · rcases le_total ρ (max (rhoHat R₀) (rhoHat R₁)) with hmax | hmax
        · exact ⟨fun _ ↦ ⟨hneg.le.trans (hmin0.le.trans hmin), hmax.trans hmax1.le⟩,
            fun _ ↦ stab_mid_le_one hM h₀ h₁ hp₂ ⟨hmin, hmax⟩⟩
        · rw [stab_right_iff_two h₀ h₁ hmax]
          exact ⟨fun h ↦ ⟨hneg.le.trans (hmin0.le.trans (min_le_max.trans hmax)), h⟩,
            fun h ↦ h.2⟩
  exact ⟨ρ_neg, hneg, heq, heq ▸ isConnected_Icc (by linarith)⟩

/-- Case 2 (two components, left split): if `1 < amp(ρ₋)` and `|amp(ρ₊)| ≤ 1`, the `l = 2`
stability region is `[ρ_neg, ρa] ∪ [ρb, 1]` and is disconnected. -/
theorem nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hp₁ : 1 < nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁))
    (hp₂ : |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| ≤ 1) :
    ∃ ρ_neg ρa ρb : ℝ, ρ_neg < 0 ∧ 0 < ρa ∧ ρa < nonUniformCritMinus M R₀ R₁ ∧
      nonUniformCritMinus M R₀ R₁ < ρb ∧ ρb < min (rhoHat R₀) (rhoHat R₁) ∧
      nonUniformRealStabilityRegion 2 M ![R₀, R₁] = Set.Icc ρ_neg ρa ∪ Set.Icc ρb 1 ∧
      ¬ IsPreconnected (nonUniformRealStabilityRegion 2 M ![R₀, R₁]) := by
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  obtain ⟨ρ_neg, ⟨hneg, habs⟩, _⟩ := existsUnique_neg_root_nonUniformMacroAmp 2 hM hR
  obtain ⟨ρa, ρb, ha0, ha_lt, hb_gt, hb_lt, hleft⟩ := stab_left_gt_one hM h₀ h₁ hp₁
  have hmax1 : max (rhoHat R₀) (rhoHat R₁) < 1 :=
    max_lt (rhoHat_lt_one (by linarith)) (rhoHat_lt_one (by linarith))
  have heq : nonUniformRealStabilityRegion 2 M ![R₀, R₁] = Set.Icc ρ_neg ρa ∪ Set.Icc ρb 1 := by
    ext ρ; rw [mem_nonUniformRealStabilityRegion_iff, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
    rcases le_total ρ 0 with hle0 | hge0
    · rw [stab_neg_iff_two hM h₀ h₁ hneg habs hle0]
      exact ⟨fun h ↦ Or.inl ⟨h, hle0.trans ha0.le⟩, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith⟩
    · rcases le_total ρ (min (rhoHat R₀) (rhoHat R₁)) with hmin | hmin
      · rw [hleft ρ ⟨hge0, hmin⟩]
        exact ⟨by rintro (ha | hb); exacts [Or.inl ⟨hneg.le.trans hge0, ha⟩,
            Or.inr ⟨hb, hmin.trans (min_le_max.trans hmax1.le)⟩],
          by rintro (⟨_, ha⟩ | ⟨hb, _⟩); exacts [Or.inl ha, Or.inr hb]⟩
      · rcases le_total ρ (max (rhoHat R₀) (rhoHat R₁)) with hmax | hmax
        · exact ⟨fun _ ↦ Or.inr ⟨hb_lt.le.trans hmin, hmax.trans hmax1.le⟩,
            fun _ ↦ stab_mid_le_one hM h₀ h₁ hp₂ ⟨hmin, hmax⟩⟩
        · rw [stab_right_iff_two h₀ h₁ hmax]
          refine ⟨fun h1 ↦ Or.inr ⟨hb_lt.le.trans (min_le_max.trans hmax), h1⟩, ?_⟩
          rintro (⟨_, ha⟩ | ⟨_, h1⟩)
          · exact absurd (hb_lt.trans_le (min_le_max.trans hmax)) (by linarith)
          · exact h1
  refine ⟨ρ_neg, ρa, ρb, hneg, ha0, ha_lt, hb_gt, hb_lt, heq, fun hpre ↦ ?_⟩
  rw [heq] at hpre
  have hsub : Set.Icc ρ_neg ρa ∪ Set.Icc ρb 1 ⊆
      Set.Iio (nonUniformCritMinus M R₀ R₁) ∪ Set.Ioi (nonUniformCritMinus M R₀ R₁) := by
    rintro x (hx | hx)
    · exact Or.inl (hx.2.trans_lt ha_lt)
    · exact Or.inr (hb_gt.trans_le hx.1)
  obtain ⟨x, _, hx1, hx2⟩ := hpre _ _ isOpen_Iio isOpen_Ioi hsub
    ⟨0, Or.inl ⟨hneg.le, ha0.le⟩, ha0.trans ha_lt⟩
    ⟨1, Or.inr ⟨hb_lt.le.trans (min_le_max.trans hmax1.le), le_rfl⟩,
      hb_gt.trans (hb_lt.trans (lt_of_le_of_lt min_le_max hmax1))⟩
  exact (hx1.trans hx2).false

/-- Case 3 (two components, right split): if `amp(ρ₋) ≤ 1` and `1 < |amp(ρ₊)|`, the `l = 2`
stability region is `[ρ_neg, ρc] ∪ [ρd, 1]` and is disconnected. -/
theorem nonUniformRealStabilityRegion_two_eq_two_Icc_of_right_gt {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hp₁ : nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) ≤ 1)
    (hp₂ : 1 < |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)|) :
    ∃ ρ_neg ρc ρd : ℝ, ρ_neg < 0 ∧ min (rhoHat R₀) (rhoHat R₁) < ρc ∧
      ρc < nonUniformCritPlus M R₀ R₁ ∧ nonUniformCritPlus M R₀ R₁ < ρd ∧
      ρd < max (rhoHat R₀) (rhoHat R₁) ∧
      nonUniformRealStabilityRegion 2 M ![R₀, R₁] = Set.Icc ρ_neg ρc ∪ Set.Icc ρd 1 ∧
      ¬ IsPreconnected (nonUniformRealStabilityRegion 2 M ![R₀, R₁]) := by
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  obtain ⟨ρ_neg, ⟨hneg, habs⟩, _⟩ := existsUnique_neg_root_nonUniformMacroAmp 2 hM hR
  obtain ⟨_, _, ρc, ρd, hc_gt, hc_lt, hd_gt, hd_lt, hmid⟩ := stab_mid_gt_one hM h₀ h₁ hp₂
  have hmax1 : max (rhoHat R₀) (rhoHat R₁) < 1 :=
    max_lt (rhoHat_lt_one (by linarith)) (rhoHat_lt_one (by linarith))
  have hmin0 : 0 < min (rhoHat R₀) (rhoHat R₁) := lt_min (rhoHat_pos h₀) (rhoHat_pos h₁)
  have heq : nonUniformRealStabilityRegion 2 M ![R₀, R₁] = Set.Icc ρ_neg ρc ∪ Set.Icc ρd 1 := by
    ext ρ; rw [mem_nonUniformRealStabilityRegion_iff, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
    rcases le_total ρ 0 with hle0 | hge0
    · rw [stab_neg_iff_two hM h₀ h₁ hneg habs hle0]
      exact ⟨fun h ↦ Or.inl ⟨h, hle0.trans (hmin0.trans hc_gt).le⟩,
        by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith⟩
    · rcases le_total ρ (min (rhoHat R₀) (rhoHat R₁)) with hmin | hmin
      · exact ⟨fun _ ↦ Or.inl ⟨hneg.le.trans hge0, hmin.trans hc_gt.le⟩,
          fun _ ↦ stab_left_le_one hM h₀ h₁ hp₁ ⟨hge0, hmin⟩⟩
      · rcases le_total ρ (max (rhoHat R₀) (rhoHat R₁)) with hmax | hmax
        · rw [hmid ρ ⟨hmin, hmax⟩]
          exact ⟨by rintro (hc | hd); exacts [Or.inl ⟨hneg.le.trans (hmin0.le.trans hmin), hc⟩,
              Or.inr ⟨hd, hmax.trans hmax1.le⟩],
            by rintro (⟨_, hc⟩ | ⟨hd, _⟩); exacts [Or.inl hc, Or.inr hd]⟩
        · rw [stab_right_iff_two h₀ h₁ hmax]
          refine ⟨fun h1 ↦ Or.inr ⟨hd_lt.le.trans hmax, h1⟩, ?_⟩
          rintro (⟨_, hc⟩ | ⟨_, h1⟩)
          · exact absurd (hc_lt.trans (hd_gt.trans hd_lt)) (by linarith)
          · exact h1
  refine ⟨ρ_neg, ρc, ρd, hneg, hc_gt, hc_lt, hd_gt, hd_lt, heq, fun hpre ↦ ?_⟩
  rw [heq] at hpre
  have hsub : Set.Icc ρ_neg ρc ∪ Set.Icc ρd 1 ⊆
      Set.Iio (nonUniformCritPlus M R₀ R₁) ∪ Set.Ioi (nonUniformCritPlus M R₀ R₁) := by
    rintro x (hx | hx)
    · exact Or.inl (hx.2.trans_lt hc_lt)
    · exact Or.inr (hd_gt.trans_le hx.1)
  obtain ⟨x, _, hx1, hx2⟩ := hpre _ _ isOpen_Iio isOpen_Ioi hsub
    ⟨0, Or.inl ⟨hneg.le, (hmin0.trans hc_gt).le⟩, hmin0.trans (hc_gt.trans hc_lt)⟩
    ⟨1, Or.inr ⟨(hd_lt.trans hmax1).le, le_rfl⟩, hd_gt.trans (hd_lt.trans hmax1)⟩
  exact (hx1.trans hx2).false

/-- Case 4 (three components): if `1 < amp(ρ₋)` and `1 < |amp(ρ₊)|`, the `l = 2` stability
region decomposes into three pairwise disjoint nonempty closed intervals
`[ρ_neg, ρa] ∪ [ρb, ρc] ∪ [ρd, 1]`. -/
theorem nonUniformRealStabilityRegion_two_eq_three_Icc_of_gt {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hp₁ : 1 < nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁))
    (hp₂ : 1 < |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)|) :
    ∃ ρ_neg ρa ρb ρc ρd : ℝ, ρ_neg < 0 ∧ 0 < ρa ∧ ρa < nonUniformCritMinus M R₀ R₁ ∧
      nonUniformCritMinus M R₀ R₁ < ρb ∧ ρb < min (rhoHat R₀) (rhoHat R₁) ∧
      min (rhoHat R₀) (rhoHat R₁) < ρc ∧ ρc < nonUniformCritPlus M R₀ R₁ ∧
      nonUniformCritPlus M R₀ R₁ < ρd ∧ ρd < max (rhoHat R₀) (rhoHat R₁) ∧
      max (rhoHat R₀) (rhoHat R₁) < 1 ∧
      nonUniformRealStabilityRegion 2 M ![R₀, R₁] =
        Set.Icc ρ_neg ρa ∪ Set.Icc ρb ρc ∪ Set.Icc ρd 1 ∧
      ¬ IsPreconnected (nonUniformRealStabilityRegion 2 M ![R₀, R₁]) := by
  have hR : ∀ m : Fin 2, 0 < ![R₀, R₁] m := fun m ↦ by fin_cases m <;> assumption
  obtain ⟨ρ_neg, ⟨hneg, habs⟩, _⟩ := existsUnique_neg_root_nonUniformMacroAmp 2 hM hR
  obtain ⟨ρa, ρb, ha0, ha_lt, hb_gt, hb_lt, hleft⟩ := stab_left_gt_one hM h₀ h₁ hp₁
  obtain ⟨_, _, ρc, ρd, hc_gt, hc_lt, hd_gt, hd_lt, hmid⟩ := stab_mid_gt_one hM h₀ h₁ hp₂
  have hmax1 : max (rhoHat R₀) (rhoHat R₁) < 1 :=
    max_lt (rhoHat_lt_one (by linarith)) (rhoHat_lt_one (by linarith))
  have heq : nonUniformRealStabilityRegion 2 M ![R₀, R₁] =
      Set.Icc ρ_neg ρa ∪ Set.Icc ρb ρc ∪ Set.Icc ρd 1 := by
    ext ρ
    rw [mem_nonUniformRealStabilityRegion_iff, Set.mem_union, Set.mem_union,
      Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]
    rcases le_total ρ 0 with hle0 | hge0
    · rw [stab_neg_iff_two hM h₀ h₁ hneg habs hle0]
      exact ⟨fun h ↦ Or.inl (Or.inl ⟨h, hle0.trans ha0.le⟩),
        by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> linarith⟩
    · rcases le_total ρ (min (rhoHat R₀) (rhoHat R₁)) with hmin | hmin
      · rw [hleft ρ ⟨hge0, hmin⟩]
        exact ⟨by rintro (ha | hb); exacts [Or.inl (Or.inl ⟨hneg.le.trans hge0, ha⟩),
            Or.inl (Or.inr ⟨hb, hmin.trans hc_gt.le⟩)],
          by rintro ((⟨_, ha⟩ | ⟨hb, _⟩) | ⟨hd, _⟩); exacts [Or.inl ha, Or.inr hb,
            by linarith]⟩
      · rcases le_total ρ (max (rhoHat R₀) (rhoHat R₁)) with hmax | hmax
        · rw [hmid ρ ⟨hmin, hmax⟩]
          exact ⟨by rintro (hc | hd); exacts [Or.inl (Or.inr ⟨hb_lt.le.trans hmin, hc⟩),
              Or.inr ⟨hd, hmax.trans hmax1.le⟩],
            by rintro ((⟨_, ha⟩ | ⟨_, hc⟩) | ⟨hd, _⟩); exacts [by linarith, Or.inl hc, Or.inr hd]⟩
        · rw [stab_right_iff_two h₀ h₁ hmax]
          exact ⟨fun h1 ↦ Or.inr ⟨hd_lt.le.trans hmax, h1⟩,
            by rintro ((⟨_, ha⟩ | ⟨_, hc⟩) | ⟨_, h1⟩); exacts [by linarith, by linarith, h1]⟩
  refine ⟨ρ_neg, ρa, ρb, ρc, ρd, hneg, ha0, ha_lt, hb_gt, hb_lt, hc_gt, hc_lt, hd_gt, hd_lt,
    hmax1, heq, fun hpre ↦ ?_⟩
  rw [heq] at hpre
  have hsub : Set.Icc ρ_neg ρa ∪ Set.Icc ρb ρc ∪ Set.Icc ρd 1 ⊆
      Set.Iio (nonUniformCritMinus M R₀ R₁) ∪ Set.Ioi (nonUniformCritMinus M R₀ R₁) := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl (hx.2.trans_lt ha_lt)
    · exact Or.inr (hb_gt.trans_le hx.1)
    · exact Or.inr (hb_gt.trans_le (((hb_lt.trans hc_gt).trans (hc_lt.trans hd_gt)).le.trans hx.1))
  obtain ⟨x, _, hx1, hx2⟩ := hpre _ _ isOpen_Iio isOpen_Ioi hsub
    ⟨0, Or.inl (Or.inl ⟨hneg.le, ha0.le⟩), ha0.trans ha_lt⟩
    ⟨1, Or.inr ⟨(hd_lt.trans hmax1).le, le_rfl⟩,
      hb_gt.trans (hb_lt.trans (hc_gt.trans (hc_lt.trans (hd_gt.trans (hd_lt.trans hmax1)))))⟩
  exact (hx1.trans hx2).false

end TwoMesoStepSplittingRegions

/-! ### Concrete Numerical Witnesses for Two-Meso-Step Splitting Regimes -/

section ConcreteTwoStepWitnesses

private lemma amp_gt_one_critMinus {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ min (rhoHat R₀) (rhoHat R₁))
    (hf : 1 < nonUniformMacroAmp 2 M ![R₀, R₁] q) :
    1 < nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) :=
  lt_of_lt_of_le hf (nonUniformMacroAmp_two_le_critMinus_of_Icc hM h₀ h₁ ⟨hq0, hq1⟩)

private lemma abs_amp_gt_one_critPlus {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (q : ℝ) (hq0 : min (rhoHat R₀) (rhoHat R₁) ≤ q) (hq1 : q ≤ max (rhoHat R₀) (rhoHat R₁))
    (hf : 1 < |nonUniformMacroAmp 2 M ![R₀, R₁] q|) :
    1 < |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| :=
  lt_of_lt_of_le hf (abs_nonUniformMacroAmp_two_le_critPlus_of_Icc hM h₀ h₁ ⟨hq0, hq1⟩)

private lemma critMinus_mem_Icc_sq {M : ℕ} (R₀ R₁ qlo qhi : ℝ)
    (hden : 0 < 2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))
    (hphi : 0 ≤ ((M : ℝ) + 1) * nonUniformS R₀ R₁ -
      qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)))
    (hlo : nonUniformDisc M R₀ R₁ ≤
      (((M : ℝ) + 1) * nonUniformS R₀ R₁ -
        qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))) ^ 2)
    (hhi : (((M : ℝ) + 1) * nonUniformS R₀ R₁ -
        qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))) ^ 2 ≤
      nonUniformDisc M R₀ R₁) :
    qlo ≤ nonUniformCritMinus M R₀ R₁ ∧ nonUniformCritMinus M R₀ R₁ ≤ qhi := by
  have h1 : Real.sqrt (nonUniformDisc M R₀ R₁) ≤
      ((M : ℝ) + 1) * nonUniformS R₀ R₁ - qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) :=
    Real.sqrt_le_iff.mpr ⟨hphi, hlo⟩
  have h2 : ((M : ℝ) + 1) * nonUniformS R₀ R₁ -
      qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) ≤ Real.sqrt (nonUniformDisc M R₀ R₁) :=
    Real.le_sqrt_of_sq_le hhi
  rw [nonUniformCritMinus_def]
  exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩

private lemma critPlus_mem_Icc_sq {M : ℕ} (R₀ R₁ qlo qhi : ℝ)
    (hden : 0 < 2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))
    (hlo : (qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2 ≤
      nonUniformDisc M R₀ R₁)
    (hphi : 0 ≤ qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
      ((M : ℝ) + 1) * nonUniformS R₀ R₁)
    (hhi : nonUniformDisc M R₀ R₁ ≤
      (qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2) :
    qlo ≤ nonUniformCritPlus M R₀ R₁ ∧ nonUniformCritPlus M R₀ R₁ ≤ qhi := by
  have h1 : qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
      ((M : ℝ) + 1) * nonUniformS R₀ R₁ ≤ Real.sqrt (nonUniformDisc M R₀ R₁) :=
    Real.le_sqrt_of_sq_le hlo
  have h2 : Real.sqrt (nonUniformDisc M R₀ R₁) ≤
      qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) - ((M : ℝ) + 1) * nonUniformS R₀ R₁ :=
    Real.sqrt_le_iff.mpr ⟨hphi, hhi⟩
  rw [nonUniformCritPlus_def]
  exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩

private lemma amp_two_critMinus_lt_one_sq {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ qlo qhi : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hphi : 0 ≤ ((M : ℝ) + 1) * nonUniformS R₀ R₁ -
      qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)))
    (hlo : nonUniformDisc M R₀ R₁ ≤
      (((M : ℝ) + 1) * nonUniformS R₀ R₁ -
        qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))) ^ 2)
    (hhi : (((M : ℝ) + 1) * nonUniformS R₀ R₁ -
        qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))) ^ 2 ≤
      nonUniformDisc M R₀ R₁)
    (hub : (R₀ - (R₀ + 1) * qlo) * (R₁ - (R₁ + 1) * qlo) * qhi ^ M < 1) :
    nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) < 1 := by
  have hmem := critMinus_mem_Icc_sq (M := M) R₀ R₁ qlo qhi (by positivity) hphi hlo hhi
  set ρ := nonUniformCritMinus M R₀ R₁
  have hb := crit_bounds_all hM h₀ h₁
  have hlt0 : ρ < rhoHat R₀ := lt_of_lt_of_le hb.2.1 (min_le_left _ _)
  have hlt1 : ρ < rhoHat R₁ := lt_of_lt_of_le hb.2.1 (min_le_right _ _)
  have hf0_pos : 0 < R₀ - (R₀ + 1) * ρ := by
    rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hlt0; linarith
  have hf1_pos : 0 < R₁ - (R₁ + 1) * ρ := by
    rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hlt1; linarith
  have hf0_le : R₀ - (R₀ + 1) * ρ ≤ R₀ - (R₀ + 1) * qlo := by nlinarith [hmem.1]
  have hf1_le : R₁ - (R₁ + 1) * ρ ≤ R₁ - (R₁ + 1) * qlo := by nlinarith [hmem.1]
  have hpow : ρ ^ M ≤ qhi ^ M := pow_le_pow_left₀ hb.1.le hmem.2 M
  have hprod : nonUniformMacroAmp 2 M ![R₀, R₁] ρ =
      (R₀ - (R₀ + 1) * ρ) * (R₁ - (R₁ + 1) * ρ) * ρ ^ M := by
    rw [nonUniformMacroAmp_two]; ring
  rw [hprod]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul hf0_le hf1_le hf1_pos.le (by linarith)) hpow
    (pow_nonneg hb.1.le M) (mul_nonneg (by linarith) (by linarith))) hub

private lemma abs_amp_two_critPlus_lt_one_of_box {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) (hle : R₀ ≤ R₁)
    (hub : (R₁ - (R₁ + 1) * rhoHat R₀) * ((R₀ + 1) * rhoHat R₁ - R₀) * (rhoHat R₁) ^ M < 1) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| < 1 := by
  rcases hle.eq_or_lt with rfl | hlt
  · rw [(nonUniformCrit_eq_of_eq M h₀.le).2, ← min_self (rhoHat R₀),
      nonUniformMacroAmp_two_at_min_eq_zero M h₀ h₀, abs_zero]; norm_num
  · have hb := nonUniformCrit_interleave hM h₀ h₁ hlt.ne
    have hhat : rhoHat R₀ < rhoHat R₁ :=
      rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlt
    rw [min_eq_left hhat.le, max_eq_right hhat.le] at hb
    set ρ := nonUniformCritPlus M R₀ R₁
    have hρ_pos : 0 < ρ := (rhoHat_pos h₀).trans hb.2.2.1
    have hf0 : 0 ≤ (R₀ + 1) * ρ - R₀ := by
      have := hb.2.2.1; rw [rhoHat_apply, div_lt_iff₀ (by linarith)] at this; linarith
    have hf1 : 0 ≤ R₁ - (R₁ + 1) * ρ := by
      have := hb.2.2.2; rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at this; linarith
    have h1 : R₁ - (R₁ + 1) * ρ ≤ R₁ - (R₁ + 1) * rhoHat R₀ := by nlinarith [hb.2.2.1]
    have h2 : (R₀ + 1) * ρ - R₀ ≤ (R₀ + 1) * rhoHat R₁ - R₀ := by nlinarith [hb.2.2.2]
    have h3 : ρ ^ M ≤ (rhoHat R₁) ^ M := pow_le_pow_left₀ hρ_pos.le hb.2.2.2.le M
    have habs : |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| =
        (R₁ - (R₁ + 1) * ρ) * ((R₀ + 1) * ρ - R₀) * ρ ^ M := by
      have hneg := nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁
        (by rw [min_eq_left hhat.le, max_eq_right hhat.le]; exact ⟨hb.2.2.1, hb.2.2.2⟩)
      rw [abs_of_neg hneg, nonUniformMacroAmp_two]; ring
    rw [habs]
    exact lt_of_le_of_lt (mul_le_mul (mul_le_mul h1 h2 hf0 (by linarith)) h3
      (pow_nonneg hρ_pos.le M) (mul_nonneg (by linarith) (by linarith))) hub

private lemma abs_amp_two_critPlus_lt_one_sq {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ qlo qhi : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) (hlt : R₁ < R₀)
    (hlo : (qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2 ≤
      nonUniformDisc M R₀ R₁)
    (hphi : 0 ≤ qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
      ((M : ℝ) + 1) * nonUniformS R₀ R₁)
    (hhi : nonUniformDisc M R₀ R₁ ≤
      (qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2)
    (hub : (R₀ - (R₀ + 1) * qlo) * ((R₁ + 1) * qhi - R₁) * qhi ^ M < 1) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| < 1 := by
  have hmem := critPlus_mem_Icc_sq (M := M) R₀ R₁ qlo qhi (by positivity) hlo hphi hhi
  have hb := nonUniformCrit_interleave hM h₀ h₁ hlt.ne'
  have hhat : rhoHat R₁ < rhoHat R₀ :=
    rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlt
  rw [min_eq_right hhat.le, max_eq_left hhat.le] at hb
  set ρ := nonUniformCritPlus M R₀ R₁
  have hρ_pos : 0 < ρ := (rhoHat_pos h₁).trans hb.2.2.1
  have hf1 : 0 ≤ (R₁ + 1) * ρ - R₁ := by
    have := hb.2.2.1; rw [rhoHat_apply, div_lt_iff₀ (by linarith)] at this; linarith
  have hf0 : 0 ≤ R₀ - (R₀ + 1) * ρ := by
    have := hb.2.2.2; rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at this; linarith
  have h1 : R₀ - (R₀ + 1) * ρ ≤ R₀ - (R₀ + 1) * qlo := by nlinarith [hmem.1]
  have h2 : (R₁ + 1) * ρ - R₁ ≤ (R₁ + 1) * qhi - R₁ := by nlinarith [hmem.2]
  have h3 : ρ ^ M ≤ qhi ^ M := pow_le_pow_left₀ hρ_pos.le hmem.2 M
  have habs : |nonUniformMacroAmp 2 M ![R₀, R₁] ρ| =
      (R₀ - (R₀ + 1) * ρ) * ((R₁ + 1) * ρ - R₁) * ρ ^ M := by
    have hneg := nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁
      (by rw [min_eq_right hhat.le, max_eq_left hhat.le]; exact ⟨hb.2.2.1, hb.2.2.2⟩)
    rw [abs_of_neg hneg, nonUniformMacroAmp_two]; ring
  rw [habs]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul h1 h2 hf1 (by linarith)) h3
    (pow_nonneg hρ_pos.le M) (mul_nonneg (by linarith) (by linarith))) hub

/-- Figure 7: transition across 1, 2, and 3 stability
components (`M = 5`, `R₁ = 4`, `R₀ ∈ {30, 40, 50}`). -/
theorem nonUniform_fig7_cases :
    IsConnected (nonUniformRealStabilityRegion 2 5 ![30, 4]) ∧
    (∃ ρ_neg ρa ρb : ℝ, ρ_neg < 0 ∧ 0 < ρa ∧ ρa < ρb ∧ ρb < 1 ∧
      nonUniformRealStabilityRegion 2 5 ![40, 4] = Set.Icc ρ_neg ρa ∪ Set.Icc ρb 1 ∧
      ¬ IsPreconnected (nonUniformRealStabilityRegion 2 5 ![40, 4])) ∧
    (∃ ρ_neg ρa ρb ρc ρd : ℝ,
      ρ_neg < 0 ∧ 0 < ρa ∧ ρa < ρb ∧ ρb < ρc ∧ ρc < ρd ∧ ρd < 1 ∧
      nonUniformRealStabilityRegion 2 5 ![50, 4] =
        Set.Icc ρ_neg ρa ∪ Set.Icc ρb ρc ∪ Set.Icc ρd 1 ∧
      ¬ IsPreconnected (nonUniformRealStabilityRegion 2 5 ![50, 4])) := by
  have h30_m : nonUniformMacroAmp 2 5 ![30, 4] (nonUniformCritMinus 5 30 4) < 1 :=
    amp_two_critMinus_lt_one_sq (M := 5) (by decide) (by norm_num) (by norm_num)
      (qlo := 6125 / 10000) (qhi := 613 / 1000) (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  have h30_p : |nonUniformMacroAmp 2 5 ![30, 4] (nonUniformCritPlus 5 30 4)| < 1 :=
    abs_amp_two_critPlus_lt_one_sq (M := 5) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 902 / 1000) (qhi := 9025 / 10000)
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  obtain ⟨_, _, _, h30⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) h30_m.le h30_p.le
  have h40_m : 1 < nonUniformMacroAmp 2 5 ![40, 4] (nonUniformCritMinus 5 40 4) :=
    amp_gt_one_critMinus (by decide) (by norm_num) (by norm_num) (307 / 500) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num) (by rw [nonUniformMacroAmp_two]; norm_num)
  have h40_p : |nonUniformMacroAmp 2 5 ![40, 4] (nonUniformCritPlus 5 40 4)| < 1 :=
    abs_amp_two_critPlus_lt_one_sq (M := 5) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 9075 / 10000) (qhi := 908 / 1000)
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  obtain ⟨ρn4, ρa4, ρb4, hn4, ha4, halt4, hbgt4, hblt4, heq4, hnc4⟩ :=
    nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt (by decide) (by norm_num)
      (by norm_num) h40_m h40_p.le
  have hmax4 : min (rhoHat (40 : ℝ)) (rhoHat 4) < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (rhoHat_lt_one (by norm_num))
  have h50_m : 1 < nonUniformMacroAmp 2 5 ![50, 4] (nonUniformCritMinus 5 50 4) :=
    amp_gt_one_critMinus (by decide) (by norm_num) (by norm_num) (123 / 200) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num) (by rw [nonUniformMacroAmp_two]; norm_num)
  have h50_p : 1 < |nonUniformMacroAmp 2 5 ![50, 4] (nonUniformCritPlus 5 50 4)| :=
    abs_amp_gt_one_critPlus (by decide) (by norm_num) (by norm_num) (911 / 1000)
      (by simp only [rhoHat_apply]; norm_num) (by simp only [rhoHat_apply]; norm_num)
      (by rw [nonUniformMacroAmp_two]; norm_num)
  obtain ⟨ρn5, ρa5, ρb5, ρc5, ρd5, hn5, ha5, h1, h2, h3, h4, h5, h6, h7, hmax5, heq5, hnc5⟩ :=
    nonUniformRealStabilityRegion_two_eq_three_Icc_of_gt (by decide) (by norm_num)
      (by norm_num) h50_m h50_p
  exact ⟨h30,
    ⟨ρn4, ρa4, ρb4, hn4, ha4, halt4.trans hbgt4, hblt4.trans hmax4, heq4, hnc4⟩,
    ⟨ρn5, ρa5, ρb5, ρc5, ρd5, hn5, ha5, h1.trans h2, h3.trans h4, h5.trans h6,
      h7.trans hmax5, heq5, hnc5⟩⟩

/-- Figures 2--3:
varying `(R₀, R₁)` with `M = 5`, where `(2, 20)` and `(6, 16)` give connected real stability
regions and `(10, 12)` splits into two disconnected intervals. -/
theorem nonUniform_fig2_fig3_cases :
    IsConnected (nonUniformRealStabilityRegion 2 5 ![2, 20]) ∧
    IsConnected (nonUniformRealStabilityRegion 2 5 ![6, 16]) ∧
    ¬ IsPreconnected (nonUniformRealStabilityRegion 2 5 ![10, 12]) := by
  have h2_m : nonUniformMacroAmp 2 5 ![2, 20] (nonUniformCritMinus 5 2 20) < 1 :=
    amp_two_critMinus_lt_one_sq (M := 5) (by decide) (by norm_num) (by norm_num)
      (qlo := 5265 / 10000) (qhi := 527 / 1000) (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  have h2_p : |nonUniformMacroAmp 2 5 ![2, 20] (nonUniformCritPlus 5 2 20)| < 1 := by
    have hcomm : nonUniformMacroAmp 2 5 ![2, 20] (nonUniformCritPlus 5 2 20) =
        nonUniformMacroAmp 2 5 ![20, 2] (nonUniformCritPlus 5 20 2) := by
      rw [nonUniformMacroAmp_two, nonUniformMacroAmp_two,
        show nonUniformCritPlus 5 20 2 = nonUniformCritPlus 5 2 20 from
          nonUniformCritSign_comm 1 5 20 2]
      ring
    rw [hcomm]
    exact abs_amp_two_critPlus_lt_one_sq (M := 5) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (qlo := 861 / 1000) (qhi := 8615 / 10000)
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  have h6_m : nonUniformMacroAmp 2 5 ![6, 16] (nonUniformCritMinus 5 6 16) < 1 :=
    amp_two_critMinus_lt_one_sq (M := 5) (by decide) (by norm_num) (by norm_num)
      (qlo := 637 / 1000) (qhi := 6375 / 10000) (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  have h6_p : |nonUniformMacroAmp 2 5 ![6, 16] (nonUniformCritPlus 5 6 16)| < 1 :=
    abs_amp_two_critPlus_lt_one_of_box (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num)
  have h10_m : 1 < nonUniformMacroAmp 2 5 ![10, 12] (nonUniformCritMinus 5 10 12) :=
    amp_gt_one_critMinus (by decide) (by norm_num) (by norm_num) (327 / 500) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num) (by rw [nonUniformMacroAmp_two]; norm_num)
  have h10_p : |nonUniformMacroAmp 2 5 ![10, 12] (nonUniformCritPlus 5 10 12)| < 1 :=
    abs_amp_two_critPlus_lt_one_of_box (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num)
  obtain ⟨_, _, _, hc2⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) h2_m.le h2_p.le
  obtain ⟨_, _, _, hc6⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) h6_m.le h6_p.le
  obtain ⟨_, _, _, _, _, _, _, _, _, hnc10⟩ :=
    nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt (by decide) (by norm_num)
      (by norm_num) h10_m h10_p.le
  exact ⟨hc2, hc6, hnc10⟩

/-- Figure 5: increasing `M ∈ {4, 6, 8}` for
`(R₀, R₁) = (10, 12)` shows `M = 4` is disconnected while `M = 6` and `M = 8` are connected. -/
theorem nonUniform_fig5_cases :
    ¬ IsPreconnected (nonUniformRealStabilityRegion 2 4 ![10, 12]) ∧
    IsConnected (nonUniformRealStabilityRegion 2 6 ![10, 12]) ∧
    IsConnected (nonUniformRealStabilityRegion 2 8 ![10, 12]) := by
  have h4_m : 1 < nonUniformMacroAmp 2 4 ![10, 12] (nonUniformCritMinus 4 10 12) :=
    amp_gt_one_critMinus (by decide) (by norm_num) (by norm_num) (611 / 1000) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num) (by rw [nonUniformMacroAmp_two]; norm_num)
  have h4_p : |nonUniformMacroAmp 2 4 ![10, 12] (nonUniformCritPlus 4 10 12)| < 1 :=
    abs_amp_two_critPlus_lt_one_of_box (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num)
  have h6_m : nonUniformMacroAmp 2 6 ![10, 12] (nonUniformCritMinus 6 10 12) < 1 :=
    amp_two_critMinus_lt_one_sq (M := 6) (by decide) (by norm_num) (by norm_num)
      (qlo := 6865 / 10000) (qhi := 687 / 1000) (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  have h6_p : |nonUniformMacroAmp 2 6 ![10, 12] (nonUniformCritPlus 6 10 12)| < 1 :=
    abs_amp_two_critPlus_lt_one_of_box (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num)
  have h8_m : nonUniformMacroAmp 2 8 ![10, 12] (nonUniformCritMinus 8 10 12) < 1 :=
    amp_two_critMinus_lt_one_sq (M := 8) (by decide) (by norm_num) (by norm_num)
      (qlo := 7325 / 10000) (qhi := 733 / 1000) (by norm_num [nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS])
      (by norm_num [nonUniformDisc_def, nonUniformA, nonUniformB, nonUniformS]) (by norm_num)
  have h8_p : |nonUniformMacroAmp 2 8 ![10, 12] (nonUniformCritPlus 8 10 12)| < 1 :=
    abs_amp_two_critPlus_lt_one_of_box (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [rhoHat_apply]; norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, hnc4⟩ :=
    nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt (by decide) (by norm_num)
      (by norm_num) h4_m h4_p.le
  obtain ⟨_, _, _, hc6⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) h6_m.le h6_p.le
  obtain ⟨_, _, _, hc8⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) h8_m.le h8_p.le
  exact ⟨hnc4, hc6, hc8⟩

end ConcreteTwoStepWitnesses

end Papers.arxiv_2608_02419
