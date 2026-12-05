module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stephan, "Sharpness characterizes Hill
   functions", arXiv:2606.11426 (v1), https://arxiv.org/abs/2606.11426v1. Original paper
   copyright (c) 2026 Marc Stephan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PopoviciuVariance
public import Papers.arxiv_2606_11426.SharpnessBasics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Universal Hopfield Barrier for Sharpness

Formalization of Section 3 (Hill functions as the universal Hopfield barrier) and the
Abstract/Introduction universal
Hill-function sharpness characterization from Marc Stephan, *Sharpness characterizes Hill
functions* (`arXiv:2606.11426v1`).

## Main declarations

- **Coefficient ratios (`m_{\alpha/\beta}`, `M_{\alpha/\beta}`)**: `coeffRatioSet`,
  `coeffRatioMin`, `coeffRatioMax`, `coeffRatioSet_nonempty`,
  `coeffRatioSet_finite`, `coeffRatioMin_mem`, `coeffRatioMax_mem`,
  `coeffRatioMin_le`, `le_coeffRatioMax`, `coeffRatioMin_le_coeffRatioMax`,
  `coeffRatioMin_nonneg_of_nonneg`, `coeffRatioMax_le_one_of_le`,
  `coeffRatioMin_le_rationalResponse`, `rationalResponse_le_coeffRatioMax`,
  `Papers.arxiv_2606_11426.coeffRatioMin_eq_coeffRatioMax_iff`,
  `Papers.arxiv_2606_11426.coeffRatioMin_lt_coeffRatioMax_and_pos_of_not_const`.
- **Bhatia–Davis variance bound and rational-response sharpness**:
  `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis`,
  `abs_semiLogDeriv_rationalResponse_le`, `absSharpness_rationalResponse_le_coeffRatio`,
  `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_rationalResponse_eq_iff`,
  `exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const`, and their `Set.EqOn`
  variants `Papers.arxiv_2606_11426.abs_semiLogDeriv_le_sqrt_bhatiaDavis_of_eqOn`,
  `abs_semiLogDeriv_le_of_eqOn_rationalResponse`, `absSharpness_le_coeffRatio_of_eqOn`,
  `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_eq_iff_of_eqOn_rationalResponse`.
- **Universal Hopfield barrier and Hill-function characterization**:
  `semiLogDeriv_rationalResponse_mem_Icc`, `absSharpness_rationalResponse_le`,
  `Papers.arxiv_2606_11426.exists_semiLogDeriv_rationalResponse_eq_div_four_iff`,
  `Papers.arxiv_2606_11426.exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff`,
  `Papers.arxiv_2606_11426.posSharpness_rationalResponse_eq_div_four_iff`,
  `Papers.arxiv_2606_11426.negSharpness_rationalResponse_eq_neg_div_four_iff`,
  `absSharpness_rationalResponse_eq_div_four_iff`, and their `Set.EqOn` variants
  `Papers.arxiv_2606_11426.semiLogDeriv_mem_Icc_of_eqOn_rationalResponse`,
  `Papers.arxiv_2606_11426.absSharpness_le_of_eqOn_rationalResponse`,
  `Papers.arxiv_2606_11426.exists_semiLogDeriv_eq_div_four_iff_of_eqOn_rationalResponse`,
  `Papers.arxiv_2606_11426.exists_semiLogDeriv_eq_neg_div_four_iff_of_eqOn_rationalResponse`,
  `Papers.arxiv_2606_11426.posSharpness_eq_div_four_iff_of_eqOn_rationalResponse`,
  `Papers.arxiv_2606_11426.negSharpness_eq_neg_div_four_iff_of_eqOn_rationalResponse`,
  `Papers.arxiv_2606_11426.absSharpness_eq_div_four_iff_of_eqOn_rationalResponse`.
- **Owen–Horowitz comparison, counterexample family, and vertical normalization**:
  `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_sqrt_mul_one_sub`,
  `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_mul_nat`,
  `Papers.arxiv_2606_11426.bhatiaDavis_lt_owenHorowitz_of_gt_one_fifth`,
  `Papers.arxiv_2606_11426.owenHorowitz_lt_bhatiaDavis_of_lt_one_fifth`,
  `bhatiaDavis_eq_owenHorowitz_at_one_fifth`, `sqrt_mul_one_sub_le_half`,
  `sqrt_mul_one_sub_eq_half_iff`, `isMaxOn_sqrt_mul_one_sub_Icc`,
  `Papers.arxiv_2606_11426.sSup_sqrt_mul_one_sub_Icc`, `Papers.arxiv_2606_11426.counterexResponse`,
  `counterexResponse_eq_rationalResponse`, `semiLogDeriv_counterexResponse`,
  `Papers.arxiv_2606_11426.semiLogDeriv_counterexResponse_half`,
  `Papers.arxiv_2606_11426.bddAbove_abs_semiLogDeriv_counterexResponse`,
  `bddAbove_semiLogDeriv_counterexResponse`, `posSharpness_counterexResponse_ge_half`,
  `Papers.arxiv_2606_11426.absSharpness_counterexResponse_ge_half`,
  `Papers.arxiv_2606_11426.tendsto_posSharpness_counterexResponse_atTop`,
  `Papers.arxiv_2606_11426.tendsto_absSharpness_counterexResponse_atTop`,
  `Papers.arxiv_2606_11426.posSharpness_counterexResponse_two_gt_half`,
  `absSharpness_counterexResponse_two_gt_half`, `verticalNorm`,
  `verticalNorm_eq_rationalResponse`, `semiLogDeriv_verticalNorm`.
- **Non-vacuity witnesses**: `Papers.arxiv_2606_11426.posSharpness_hillFunction_one_tenth_four`,
  `Papers.arxiv_2606_11426.exists_strict_nonHill_degFour_rationalResponse`.

## Source correspondence

- Abstract & Section 1 (Introduction): `Papers.arxiv_2606_11426.absSharpness_rationalResponse_le`,
  `Papers.arxiv_2606_11426.posSharpness_rationalResponse_eq_div_four_iff`,
  `absSharpness_rationalResponse_eq_div_four_iff`, and their `Set.EqOn` variants.
- Section 3 (Hill functions as the universal Hopfield barrier):
  - Theorem 3.1: `Papers.arxiv_2606_11426.coeffRatioSet`, `Papers.arxiv_2606_11426.coeffRatioMin`,
    `coeffRatioMax`, `abs_semiLogDeriv_rationalResponse_le`,
    `Papers.arxiv_2606_11426.absSharpness_rationalResponse_le_coeffRatio`,
    `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_rationalResponse_eq_iff`,
    `Papers.arxiv_2606_11426.exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const`.
  - Remark 3.2:
    `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis`.
  - Corollary 3.3: `Papers.arxiv_2606_11426.semiLogDeriv_rationalResponse_mem_Icc`,
    `Papers.arxiv_2606_11426.absSharpness_rationalResponse_le`,
    `Papers.arxiv_2606_11426.exists_semiLogDeriv_rationalResponse_eq_div_four_iff`,
    `Papers.arxiv_2606_11426.exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff`,
    `Papers.arxiv_2606_11426.posSharpness_rationalResponse_eq_div_four_iff`,
    `Papers.arxiv_2606_11426.negSharpness_rationalResponse_eq_neg_div_four_iff`,
    `Papers.arxiv_2606_11426.absSharpness_rationalResponse_eq_div_four_iff`.
  - Remark 3.4: `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_sqrt_mul_one_sub`,
    `Papers.arxiv_2606_11426.abs_semiLogDeriv_rationalResponse_le_mul_nat`,
    `Papers.arxiv_2606_11426.bhatiaDavis_lt_owenHorowitz_of_gt_one_fifth`,
    `Papers.arxiv_2606_11426.owenHorowitz_lt_bhatiaDavis_of_lt_one_fifth`,
    `bhatiaDavis_eq_owenHorowitz_at_one_fifth`, `isMaxOn_sqrt_mul_one_sub_Icc`,
    `Papers.arxiv_2606_11426.sSup_sqrt_mul_one_sub_Icc`.
  - Example 3.5: `counterexResponse`, `counterexResponse_eq_rationalResponse`,
    `semiLogDeriv_counterexResponse`, `semiLogDeriv_counterexResponse_half`,
    `Papers.arxiv_2606_11426.bddAbove_abs_semiLogDeriv_counterexResponse`,
    `Papers.arxiv_2606_11426.bddAbove_semiLogDeriv_counterexResponse`,
    `posSharpness_counterexResponse_ge_half`, `absSharpness_counterexResponse_ge_half`,
    `Papers.arxiv_2606_11426.tendsto_posSharpness_counterexResponse_atTop`,
    `Papers.arxiv_2606_11426.tendsto_absSharpness_counterexResponse_atTop`,
    `Papers.arxiv_2606_11426.posSharpness_counterexResponse_two_gt_half`,
    `Papers.arxiv_2606_11426.absSharpness_counterexResponse_two_gt_half`.
  - Remark 3.6: `verticalNorm`, `verticalNorm_eq_rationalResponse`,
    `Papers.arxiv_2606_11426.semiLogDeriv_verticalNorm`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology Polynomial

namespace Papers.arxiv_2606_11426

/-! ### Coefficient Ratios (`m_{\alpha/\beta}`, `M_{\alpha/\beta}`) -/

section CoefficientRatios

/-- Set of coefficient ratios `α i / β i` over indices `i` with `β i ≠ 0`. -/
noncomputable def coeffRatioSet {n : ℕ} (α β : Fin (n + 1) → ℝ) : Set ℝ :=
  (fun i : Fin (n + 1) ↦ α i / β i) '' {i | β i ≠ 0}

/-- Definitional expansion of `Real.coeffRatioSet`. -/
theorem coeffRatioSet_def {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    coeffRatioSet α β = (fun i : Fin (n + 1) ↦ α i / β i) '' {i | β i ≠ 0} := rfl

/-- Minimum coefficient ratio `m_{\alpha/\beta} = \inf \{\alpha_i / \beta_i \mid \beta_i \neq
0\}`. -/
noncomputable def coeffRatioMin {n : ℕ} (α β : Fin (n + 1) → ℝ) : ℝ :=
  sInf (coeffRatioSet α β)

/-- Definitional expansion of `Real.coeffRatioMin`. -/
theorem coeffRatioMin_def {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    coeffRatioMin α β = sInf (coeffRatioSet α β) := rfl

/-- Maximum coefficient ratio `M_{\alpha/\beta} = \sup \{\alpha_i / \beta_i \mid \beta_i \neq
0\}`. -/
noncomputable def coeffRatioMax {n : ℕ} (α β : Fin (n + 1) → ℝ) : ℝ :=
  sSup (coeffRatioSet α β)

/-- Definitional expansion of `Real.coeffRatioMax`. -/
theorem coeffRatioMax_def {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    coeffRatioMax α β = sSup (coeffRatioSet α β) := rfl

/-- `Real.coeffRatioSet α β` is nonempty whenever `∃ i, β i ≠ 0`. -/
theorem coeffRatioSet_nonempty {n : ℕ} {α β : Fin (n + 1) → ℝ} (hβ_ne : ∃ i, β i ≠ 0) :
    (coeffRatioSet α β).Nonempty :=
  let ⟨i, hi⟩ := hβ_ne; ⟨α i / β i, i, hi, rfl⟩

/-- `Real.coeffRatioSet α β` is always finite. -/
theorem coeffRatioSet_finite {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    (coeffRatioSet α β).Finite :=
  (Set.toFinite {i : Fin (n + 1) | β i ≠ 0}).image _

/-- `Real.coeffRatioMin α β` belongs to `Real.coeffRatioSet α β` when `∃ i, β i ≠ 0`. -/
theorem coeffRatioMin_mem {n : ℕ} {α β : Fin (n + 1) → ℝ} (hβ_ne : ∃ i, β i ≠ 0) :
    coeffRatioMin α β ∈ coeffRatioSet α β :=
  (coeffRatioSet_nonempty hβ_ne).csInf_mem (coeffRatioSet_finite α β)

/-- `Real.coeffRatioMax α β` belongs to `Real.coeffRatioSet α β` when `∃ i, β i ≠ 0`. -/
theorem coeffRatioMax_mem {n : ℕ} {α β : Fin (n + 1) → ℝ} (hβ_ne : ∃ i, β i ≠ 0) :
    coeffRatioMax α β ∈ coeffRatioSet α β :=
  (coeffRatioSet_nonempty hβ_ne).csSup_mem (coeffRatioSet_finite α β)

/-- Lower bound `coeffRatioMin α β ≤ α i / β i` for every index `i` with `β i ≠ 0`. -/
theorem coeffRatioMin_le {n : ℕ} {α β : Fin (n + 1) → ℝ} {i : Fin (n + 1)} (hi : β i ≠ 0) :
    coeffRatioMin α β ≤ α i / β i :=
  csInf_le (coeffRatioSet_finite α β).bddBelow ⟨i, hi, rfl⟩

/-- Upper bound `α i / β i ≤ coeffRatioMax α β` for every index `i` with `β i ≠ 0`. -/
theorem le_coeffRatioMax {n : ℕ} {α β : Fin (n + 1) → ℝ} {i : Fin (n + 1)} (hi : β i ≠ 0) :
    α i / β i ≤ coeffRatioMax α β :=
  le_csSup (coeffRatioSet_finite α β).bddAbove ⟨i, hi, rfl⟩

/-- `coeffRatioMin α β ≤ coeffRatioMax α β` whenever `∃ i, β i ≠ 0`. -/
theorem coeffRatioMin_le_coeffRatioMax {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_ne : ∃ i, β i ≠ 0) : coeffRatioMin α β ≤ coeffRatioMax α β :=
  let ⟨_, hi⟩ := hβ_ne; (coeffRatioMin_le hi).trans (le_coeffRatioMax hi)

/-- Nonnegativity `0 ≤ coeffRatioMin α β` when `0 ≤ α i` and `0 ≤ β i` for all `i`. -/
theorem coeffRatioMin_nonneg_of_nonneg {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) : 0 ≤ coeffRatioMin α β :=
  Real.sInf_nonneg fun _ ⟨i, _, hy⟩ ↦ hy ▸ div_nonneg (hα_nn i) (hβ_nn i)

/-- Upper bound `coeffRatioMax α β ≤ 1` when `0 ≤ β i` and `α i ≤ β i` for all `i`. -/
theorem coeffRatioMax_le_one_of_le {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hα_le : ∀ i, α i ≤ β i) : coeffRatioMax α β ≤ 1 :=
  Real.sSup_le (fun _ ⟨i, _, hy⟩ ↦ hy ▸ div_le_one_of_le₀ (hα_le i) (hβ_nn i)) zero_le_one

private lemma eval_polyOfCoeffs_ratio_bounds {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hαβ : ∀ i, β i = 0 → α i = 0) {x : ℝ} (hx : 0 < x) :
    coeffRatioMin α β * (polyOfCoeffs β).eval x ≤ (polyOfCoeffs α).eval x ∧
      (polyOfCoeffs α).eval x ≤ coeffRatioMax α β * (polyOfCoeffs β).eval x := by
  rw [eval_polyOfCoeffs, eval_polyOfCoeffs, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩ <;>
  · rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx.le _)
    by_cases hi : β i = 0
    · simp [hi, hαβ i hi]
    · have hβi : 0 < β i := lt_of_le_of_ne (hβ_nn i) (Ne.symm hi)
      first | exact (le_div_iff₀ hβi).1 (coeffRatioMin_le hi)
            | exact (div_le_iff₀ hβi).1 (le_coeffRatioMax hi)

/-- Lower bound `coeffRatioMin α β ≤ rationalResponse α β x` on `(0, ∞)`. -/
theorem coeffRatioMin_le_rationalResponse {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) : coeffRatioMin α β ≤ rationalResponse α β x := by
  rw [rationalResponse_def, le_div_iff₀ (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx)]
  exact (eval_polyOfCoeffs_ratio_bounds α β hβ_nn hαβ hx).1

/-- Upper bound `rationalResponse α β x ≤ coeffRatioMax α β` on `(0, ∞)`. -/
theorem rationalResponse_le_coeffRatioMax {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) : rationalResponse α β x ≤ coeffRatioMax α β := by
  rw [rationalResponse_def, div_le_iff₀ (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx)]
  exact (eval_polyOfCoeffs_ratio_bounds α β hβ_nn hαβ hx).2

/-- Characterization of constant rational responses on `(0, ∞)` by equality of
`Real.coeffRatioMin` and `Real.coeffRatioMax`. -/
theorem coeffRatioMin_eq_coeffRatioMax_iff {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    coeffRatioMin α β = coeffRatioMax α β ↔
      ∃ c : ℝ, ∀ x > 0, rationalResponse α β x = c := by
  constructor
  · intro heq
    exact ⟨coeffRatioMin α β, fun x hx ↦ le_antisymm
      (heq ▸ rationalResponse_le_coeffRatioMax hβ_nn hβ_ne hαβ hx)
      (coeffRatioMin_le_rationalResponse hβ_nn hβ_ne hαβ hx)⟩
  · rintro ⟨c, hc⟩
    have hpoly : polyOfCoeffs α - Polynomial.C c * polyOfCoeffs β = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ ?_)
      have hrx := hc x hx
      rw [rationalResponse_def, div_eq_iff (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx).ne'] at hrx
      change (polyOfCoeffs α - Polynomial.C c * polyOfCoeffs β).eval x = 0; simp [hrx]
    have hcoeff : ∀ i : Fin (n + 1), β i ≠ 0 → α i / β i = c := fun i hi ↦ by
      have hci := congrArg (fun p : ℝ[X] ↦ p.coeff (i : ℕ)) (sub_eq_zero.mp hpoly)
      simp only [coeff_polyOfCoeffs_fin, Polynomial.coeff_C_mul] at hci
      exact div_eq_of_eq_mul hi hci
    have hset : coeffRatioSet α β = {c} := by
      ext y
      exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ Set.mem_singleton_iff.mpr (hcoeff i hi),
        fun hy ↦ let ⟨i₀, hi₀⟩ := hβ_ne; hy ▸ ⟨i₀, hi₀, hcoeff i₀ hi₀⟩⟩
    rw [coeffRatioMin_def, coeffRatioMax_def, hset, csInf_singleton, csSup_singleton]

/-- Non-constant rational responses on `(0, ∞)` satisfy `coeffRatioMin α β < coeffRatioMax α β`
and `0 < n`. -/
theorem coeffRatioMin_lt_coeffRatioMax_and_pos_of_not_const {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    (hnc : ¬ (∃ c : ℝ, ∀ x > 0, rationalResponse α β x = c)) :
    coeffRatioMin α β < coeffRatioMax α β ∧ 0 < n := by
  refine ⟨lt_of_le_of_ne (coeffRatioMin_le_coeffRatioMax hβ_ne)
    ((coeffRatioMin_eq_coeffRatioMax_iff α β hβ_nn hβ_ne hαβ).not.mpr hnc), ?_⟩
  by_contra hn0; obtain rfl := Nat.eq_zero_of_not_pos hn0
  exact hnc ⟨α 0 / β 0, fun x _ ↦ by simp [rationalResponse_def, eval_polyOfCoeffs]⟩

end CoefficientRatios

/-! ### Probabilistic Variance Decomposition, Bhatia–Davis, and Sharpness Bound -/

section HopfieldTheorem31

private lemma weight_pos_of_mem {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) {x : ℝ} (hx : 0 < x)
    {i : Fin (n + 1)} (hi : β i ≠ 0) :
    0 < β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x :=
  div_pos (mul_pos (lt_of_le_of_ne (hβ_nn i) hi.symm) (pow_pos hx _))
    (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx)

private lemma sum_weight_eq_one {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) {x : ℝ} (hx : 0 < x)
    (I : Finset (Fin (n + 1))) (hI : ∀ i, i ∈ I ↔ β i ≠ 0) :
    ∑ i ∈ I, β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x = 1 := by
  have hD : (polyOfCoeffs β).eval x ≠ 0 := (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx).ne'
  rw [← Finset.sum_div]
  have hsum : ∑ i ∈ I, β i * x ^ (i : ℕ) = (polyOfCoeffs β).eval x := by
    rw [eval_polyOfCoeffs]
    exact Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ by
      have hbi : β i = 0 := not_not.mp ((hI i).not.mp hiI); simp [hbi]
  rw [hsum, div_self hD]

private lemma sum_weight_mul_ratio_eq {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hαβ : ∀ i, β i = 0 → α i = 0) (x : ℝ)
    (I : Finset (Fin (n + 1))) (hI : ∀ i, i ∈ I ↔ β i ≠ 0) :
    ∑ i ∈ I, (β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x) * (α i / β i) =
      rationalResponse α β x := by
  calc
    ∑ i ∈ I, (β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x) * (α i / β i)
        = ∑ i ∈ I, α i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x :=
          Finset.sum_congr rfl fun i hiI ↦ by have hbi : β i ≠ 0 := (hI i).mp hiI; field_simp
    _ = ∑ i : Fin (n + 1), α i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ by
          simp [hαβ i (not_not.mp ((hI i).not.mp hiI))]
    _ = rationalResponse α β x := by
        rw [← Finset.sum_div, ← eval_polyOfCoeffs α x, rationalResponse_def]

private lemma semiLogDeriv_rationalResponse_eq_sum_weighted {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) (I : Finset (Fin (n + 1))) (hI : ∀ i, i ∈ I ↔ β i ≠ 0) :
    let p : Fin (n + 1) → ℝ := fun i ↦ β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x
    let r : ℝ := rationalResponse α β x
    let kbar : ℝ := ∑ j ∈ I, p j * (j : ℝ)
    semiLogDeriv (rationalResponse α β) x = ∑ i ∈ I, p i * (α i / β i) * ((i : ℝ) - kbar) ∧
      semiLogDeriv (rationalResponse α β) x =
        ∑ i ∈ I, p i * (α i / β i - r) * ((i : ℝ) - kbar) := by
  intro p r kbar
  have hD : (polyOfCoeffs β).eval x ≠ 0 := (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx).ne'
  have hsum1 := sum_weight_eq_one hβ_nn hβ_ne hx I hI
  have hsumr := sum_weight_mul_ratio_eq hαβ x I hI
  have hmain : semiLogDeriv (rationalResponse α β) x =
      ∑ i ∈ I, p i * (α i / β i) * (i : ℝ) - r * kbar := by
    rw [semiLogDeriv_rationalResponse_eq_of_pos α β hβ_nn hβ_ne hx]
    have hnum : (∑ i : Fin (n + 1), (i : ℝ) * α i * x ^ (i : ℕ)) / (polyOfCoeffs β).eval x =
        ∑ i ∈ I, p i * (α i / β i) * (i : ℝ) := by
      rw [Finset.sum_div]
      refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun i hiI ↦ ?_)
      · simp [hαβ i (not_not.mp ((hI i).not.mp hiI))]
      · have hbi : β i ≠ 0 := (hI i).mp hiI; dsimp [p]; field_simp
    have hden : (∑ i : Fin (n + 1), (i : ℝ) * β i * x ^ (i : ℕ)) / (polyOfCoeffs β).eval x =
        kbar := by
      rw [Finset.sum_div]
      refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ by dsimp [p]; ring)
      have hbi : β i = 0 := not_not.mp ((hI i).not.mp hiI); simp [hbi]
    rw [show ((∑ i : Fin (n + 1), (i : ℝ) * α i * x ^ (i : ℕ)) * (polyOfCoeffs β).eval x -
        (polyOfCoeffs α).eval x * (∑ i : Fin (n + 1), (i : ℝ) * β i * x ^ (i : ℕ))) /
          ((polyOfCoeffs β).eval x) ^ 2 =
        (∑ i : Fin (n + 1), (i : ℝ) * α i * x ^ (i : ℕ)) / (polyOfCoeffs β).eval x -
          r * ((∑ i : Fin (n + 1), (i : ℝ) * β i * x ^ (i : ℕ)) / (polyOfCoeffs β).eval x) from by
        dsimp [r]; rw [rationalResponse_def]; field_simp, hnum, hden]
  have hw_eq : ∑ i ∈ I, p i * (α i / β i) * ((i : ℝ) - kbar) =
      ∑ i ∈ I, p i * (α i / β i) * (i : ℝ) - r * kbar := by
    calc
      ∑ i ∈ I, p i * (α i / β i) * ((i : ℝ) - kbar)
          = ∑ i ∈ I, (p i * (α i / β i) * (i : ℝ) - kbar * (p i * (α i / β i))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i ∈ I, p i * (α i / β i) * (i : ℝ)) - kbar * (∑ i ∈ I, p i * (α i / β i)) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ i ∈ I, p i * (α i / β i) * (i : ℝ) - r * kbar := by rw [hsumr]; ring
  have hk_zero : ∑ i ∈ I, p i * r * ((i : ℝ) - kbar) = 0 := by
    calc
      ∑ i ∈ I, p i * r * ((i : ℝ) - kbar) = r * (∑ i ∈ I, p i * (i : ℝ) - kbar * ∑ i ∈ I, p i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hsum1, mul_one]; dsimp [kbar]; ring
  refine ⟨hmain.trans hw_eq.symm, hmain.trans (hw_eq.symm.trans ?_)⟩
  calc
    ∑ i ∈ I, p i * (α i / β i) * ((i : ℝ) - kbar)
        = (∑ i ∈ I, p i * (α i / β i) * ((i : ℝ) - kbar)) -
            ∑ i ∈ I, p i * r * ((i : ℝ) - kbar) := by rw [hk_zero, sub_zero]
    _ = ∑ i ∈ I, p i * (α i / β i - r) * ((i : ℝ) - kbar) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rationalResponse_var_bounds {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) (I : Finset (Fin (n + 1))) (hI : ∀ i, i ∈ I ↔ β i ≠ 0) :
    let p : Fin (n + 1) → ℝ := fun i ↦ β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x
    let r : ℝ := rationalResponse α β x
    let kbar : ℝ := ∑ j ∈ I, p j * (j : ℝ)
    (semiLogDeriv (rationalResponse α β) x) ^ 2 ≤
        (∑ i ∈ I, p i * (α i / β i - r) ^ 2) * (∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2) ∧
      ∑ i ∈ I, p i * (α i / β i - r) ^ 2 ≤ (coeffRatioMax α β - r) * (r - coeffRatioMin α β) ∧
      ∑ i ∈ I, p i * (α i / β i - r) ^ 2 ≤ ((coeffRatioMax α β - coeffRatioMin α β) / 2) ^ 2 ∧
      ∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
  intro p r kbar
  have hp_nn : ∀ i ∈ I, 0 ≤ p i := fun i hi ↦
    (weight_pos_of_mem hβ_nn hβ_ne hx ((hI i).mp hi)).le
  have hp_sum := sum_weight_eq_one hβ_nn hβ_ne hx I hI
  have hsumr := sum_weight_mul_ratio_eq hαβ x I hI
  have hW : ∀ i ∈ I, α i / β i ∈ Set.Icc (coeffRatioMin α β) (coeffRatioMax α β) :=
    fun i hi ↦ ⟨coeffRatioMin_le ((hI i).mp hi), le_coeffRatioMax ((hI i).mp hi)⟩
  have hK : ∀ i ∈ I, (i : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
    fun i _ ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  have hcs : (semiLogDeriv (rationalResponse α β) x) ^ 2 ≤
      (∑ i ∈ I, p i * (α i / β i - r) ^ 2) * (∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2) := by
    rw [(semiLogDeriv_rationalResponse_eq_sum_weighted hβ_nn hβ_ne hαβ hx I hI).2]
    have hsum_eq : ∑ i ∈ I, p i * (α i / β i - r) * ((i : ℝ) - kbar) =
        ∑ i ∈ I, (√(p i) * (α i / β i - r)) * (√(p i) * ((i : ℝ) - kbar)) :=
      Finset.sum_congr rfl fun i hiI ↦ by
        calc
          p i * (α i / β i - r) * ((i : ℝ) - kbar)
              = (√(p i) * √(p i)) * (α i / β i - r) * ((i : ℝ) - kbar) := by
                rw [Real.mul_self_sqrt (hp_nn i hiI)]
          _ = (√(p i) * (α i / β i - r)) * (√(p i) * ((i : ℝ) - kbar)) := by ring
    have hsq1 : ∑ i ∈ I, (√(p i) * (α i / β i - r)) ^ 2 = ∑ i ∈ I, p i * (α i / β i - r) ^ 2 :=
      Finset.sum_congr rfl fun i hiI ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i hiI)]
    have hsq2 : ∑ i ∈ I, (√(p i) * ((i : ℝ) - kbar)) ^ 2 = ∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2 :=
      Finset.sum_congr rfl fun i hiI ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i hiI)]
    rw [hsum_eq, ← hsq1, ← hsq2]; exact Finset.sum_mul_sq_le_sq_mul_sq I _ _
  refine ⟨hcs, ?_, ?_, ?_⟩
  · have hbd := ProbabilityTheory.finset_variance_le_sub_mul_sub hp_nn hp_sum hW
    rwa [hsumr] at hbd
  · have hpop := ProbabilityTheory.finset_variance_le_sq_of_bounded hp_nn hp_sum hW
    rwa [hsumr] at hpop
  · have hpop := ProbabilityTheory.finset_variance_le_sq_of_bounded hp_nn hp_sum hK
    simpa only [sub_zero] using hpop

/-- Bhatia–Davis semi-log derivative bound: for a rational response `rationalResponse α β` with
`0 ≤ β`, `∃ i, β i ≠ 0`, and `β i = 0 → α i = 0`, at every `x > 0`,
`0 ≤ (M_{\alpha/\beta} - r(x)) (r(x) - m_{\alpha/\beta})` and
`|x * r'(x)| ≤ √((M_{\alpha/\beta} - r(x)) (r(x) - m_{\alpha/\beta})) * (n / 2)`. -/
theorem abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ (coeffRatioMax α β - rationalResponse α β x) *
        (rationalResponse α β x - coeffRatioMin α β) ∧
      |semiLogDeriv (rationalResponse α β) x| ≤
        √((coeffRatioMax α β - rationalResponse α β x) *
          (rationalResponse α β x - coeffRatioMin α β)) * ((n : ℝ) / 2) := by
  have hbd_nn : 0 ≤ (coeffRatioMax α β - rationalResponse α β x) *
      (rationalResponse α β x - coeffRatioMin α β) :=
    mul_nonneg (sub_nonneg.mpr (rationalResponse_le_coeffRatioMax hβ_nn hβ_ne hαβ hx))
      (sub_nonneg.mpr (coeffRatioMin_le_rationalResponse hβ_nn hβ_ne hαβ hx))
  refine ⟨hbd_nn, ?_⟩
  classical
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ β i ≠ 0
  have hI : ∀ i, i ∈ I ↔ β i ≠ 0 := by simp [I]
  obtain ⟨hcs, hbd, _, hpopK⟩ := rationalResponse_var_bounds hβ_nn hβ_ne hαβ hx I hI
  have hsq_le : (semiLogDeriv (rationalResponse α β) x) ^ 2 ≤
      (coeffRatioMax α β - rationalResponse α β x) *
        (rationalResponse α β x - coeffRatioMin α β) * ((n : ℝ) / 2) ^ 2 :=
    hcs.trans (mul_le_mul hbd hpopK (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (weight_pos_of_mem hβ_nn hβ_ne hx ((hI i).mp hi)).le (sq_nonneg _)) hbd_nn)
  calc
    |semiLogDeriv (rationalResponse α β) x|
        = √((semiLogDeriv (rationalResponse α β) x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((coeffRatioMax α β - rationalResponse α β x) *
          (rationalResponse α β x - coeffRatioMin α β) * ((n : ℝ) / 2) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = √((coeffRatioMax α β - rationalResponse α β x) *
          (rationalResponse α β x - coeffRatioMin α β)) * ((n : ℝ) / 2) := by
        rw [Real.sqrt_mul hbd_nn, Real.sqrt_sq (by positivity)]

/-- Sharp pointwise semi-log derivative bound: for `0 ≤ β`, `∃ i, β i ≠ 0`, and
`β i = 0 → α i = 0`,
`|semiLogDeriv (rationalResponse α β) x| ≤ (coeffRatioMax α β - coeffRatioMin α β) * n / 4`
for all `x > 0`. -/
theorem abs_semiLogDeriv_rationalResponse_le {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) :
    |semiLogDeriv (rationalResponse α β) x| ≤
      (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4 := by
  have hbd := (abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis α β hβ_nn hβ_ne hαβ hx).2
  have hpop : (coeffRatioMax α β - rationalResponse α β x) *
      (rationalResponse α β x - coeffRatioMin α β) ≤
      ((coeffRatioMax α β - coeffRatioMin α β) / 2) ^ 2 := by
    linarith [sq_nonneg (rationalResponse α β x - (coeffRatioMin α β + coeffRatioMax α β) / 2)]
  have hmM : 0 ≤ coeffRatioMax α β - coeffRatioMin α β :=
    sub_nonneg.mpr (coeffRatioMin_le_coeffRatioMax hβ_ne)
  exact hbd.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpop) (by positivity)).trans_eq
    (by rw [Real.sqrt_sq (by positivity)]; ring))

/-- Absolute sharpness bound:
`absSharpness (rationalResponse α β) ≤ (coeffRatioMax α β - coeffRatioMin α β) * n / 4`
when `0 ≤ β`, `∃ i, β i ≠ 0`, and `β i = 0 → α i = 0`. -/
theorem absSharpness_rationalResponse_le_coeffRatio {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    absSharpness (rationalResponse α β) ≤
      (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4 :=
  absSharpness_le fun _ hx ↦ abs_semiLogDeriv_rationalResponse_le α β hβ_nn hβ_ne hαβ hx

private lemma eval_polyOfCoeffs_two_point {n : ℕ} (hn : 0 < n) {c : Fin (n + 1) → ℝ}
    (hc : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → c i = 0) (x : ℝ) :
    (polyOfCoeffs c).eval x = c 0 + c (Fin.last n) * x ^ n := by
  have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    hn.ne' (by simpa [Fin.val_zero, Fin.val_last] using (congrArg Fin.val h).symm)
  rw [eval_polyOfCoeffs]
  have hsum : ∑ i : Fin (n + 1), c i * x ^ (i : ℕ) =
      ∑ i ∈ ({0, Fin.last n} : Finset (Fin (n + 1))), c i * x ^ (i : ℕ) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [hc i hi.1 hi.2]
  rw [hsum, Finset.sum_pair h0_ne]; simp

private lemma semiLogDeriv_rationalResponse_two_point {n : ℕ} (hn : 0 < n)
    (α β : Fin (n + 1) → ℝ) (hβ_nn : ∀ i, 0 ≤ β i)
    (hα_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → α i = 0)
    (hβ_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → β i = 0)
    (hβ0 : β 0 ≠ 0) {x : ℝ} (hx : 0 < x) :
    semiLogDeriv (rationalResponse α β) x =
      (n : ℝ) * (α (Fin.last n) * β 0 - α 0 * β (Fin.last n)) * x ^ n /
        (β 0 + β (Fin.last n) * x ^ n) ^ 2 := by
  have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    hn.ne' (by simpa [Fin.val_zero, Fin.val_last] using (congrArg Fin.val h).symm)
  rw [semiLogDeriv_rationalResponse_eq_of_pos α β hβ_nn ⟨0, hβ0⟩ hx,
    eval_polyOfCoeffs_two_point hn hα_mid x, eval_polyOfCoeffs_two_point hn hβ_mid x]
  have hwsum : ∀ c : Fin (n + 1) → ℝ,
      (∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → c i = 0) →
      ∑ i : Fin (n + 1), (i : ℝ) * c i * x ^ (i : ℕ) = (n : ℝ) * c (Fin.last n) * x ^ n := by
    intro c hc
    have hs : ∑ i : Fin (n + 1), (i : ℝ) * c i * x ^ (i : ℕ) =
        ∑ i ∈ ({0, Fin.last n} : Finset (Fin (n + 1))), (i : ℝ) * c i * x ^ (i : ℕ) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [hc i hi.1 hi.2]
    rw [hs, Finset.sum_pair h0_ne]; simp
  rw [hwsum α hα_mid, hwsum β hβ_mid]; ring

private lemma variance_eq_of_abs_semiLogDeriv_eq {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    (hmM : coeffRatioMin α β < coeffRatioMax α β) (hn : 0 < n) {x : ℝ} (hx : 0 < x)
    (heq : |semiLogDeriv (rationalResponse α β) x| =
      (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4)
    (I : Finset (Fin (n + 1))) (hI : ∀ i, i ∈ I ↔ β i ≠ 0) :
    let p : Fin (n + 1) → ℝ := fun i ↦ β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x
    let r : ℝ := rationalResponse α β x
    let kbar : ℝ := ∑ j ∈ I, p j * (j : ℝ)
    ∑ i ∈ I, p i * (α i / β i - r) ^ 2 = ((coeffRatioMax α β - coeffRatioMin α β) / 2) ^ 2 ∧
      ∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2 = ((n : ℝ) / 2) ^ 2 := by
  intro p r kbar
  obtain ⟨hcs, _, hvarW_le, hvarK_le⟩ := rationalResponse_var_bounds hβ_nn hβ_ne hαβ hx I hI
  have hvarW_nn : 0 ≤ ∑ i ∈ I, p i * (α i / β i - r) ^ 2 := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (weight_pos_of_mem hβ_nn hβ_ne hx ((hI i).mp hi)).le (sq_nonneg _)
  have hvarK_nn : 0 ≤ ∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2 := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (weight_pos_of_mem hβ_nn hβ_ne hx ((hI i).mp hi)).le (sq_nonneg _)
  have hA_pos : 0 < ((coeffRatioMax α β - coeffRatioMin α β) / 2) ^ 2 :=
    sq_pos_of_pos (div_pos (sub_pos.mpr hmM) two_pos)
  have hB_pos : 0 < ((n : ℝ) / 2) ^ 2 := sq_pos_of_pos (div_pos (Nat.cast_pos.mpr hn) two_pos)
  have hsq_eq : (semiLogDeriv (rationalResponse α β) x) ^ 2 =
      ((coeffRatioMax α β - coeffRatioMin α β) / 2) ^ 2 * ((n : ℝ) / 2) ^ 2 := by
    rw [← sq_abs (semiLogDeriv (rationalResponse α β) x), heq]; ring
  have hprod_ge : ((coeffRatioMax α β - coeffRatioMin α β) / 2) ^ 2 * ((n : ℝ) / 2) ^ 2 ≤
      (∑ i ∈ I, p i * (α i / β i - r) ^ 2) * (∑ i ∈ I, p i * ((i : ℝ) - kbar) ^ 2) :=
    hsq_eq ▸ hcs
  constructor <;> by_contra hne
  · have hstrict := (mul_le_mul_of_nonneg_left hvarK_le hvarW_nn).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_le_of_ne hvarW_le hne) hB_pos)
    linarith
  · have hstrict := (mul_le_mul_of_nonneg_right hvarW_le hvarK_nn).trans_lt
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne hvarK_le hne) hA_pos)
    linarith

/-- Equality characterization for non-constant rational responses: if `rationalResponse α β` is
non-constant on `(0, ∞)`, then `|x * r'(x)| = (M_{\alpha/\beta} - m_{\alpha/\beta}) * n / 4`
attains equality at some `x > 0` iff `β i = 0` for `0 < i < n`, `β 0 ≠ 0`, and
`β (Fin.last n) ≠ 0`. -/
theorem exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const {n : ℕ}
    (α β : Fin (n + 1) → ℝ) (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0)
    (hαβ : ∀ i, β i = 0 → α i = 0)
    (hnc : ¬ (∃ c : ℝ, ∀ x > 0, rationalResponse α β x = c)) :
    (∃ x > 0, |semiLogDeriv (rationalResponse α β) x| =
        (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4) ↔
      (∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → β i = 0) ∧
        β 0 ≠ 0 ∧ β (Fin.last n) ≠ 0 := by
  obtain ⟨hmM, hn⟩ :=
    coeffRatioMin_lt_coeffRatioMax_and_pos_of_not_const α β hβ_nn hβ_ne hαβ hnc
  constructor
  · rintro ⟨x, hx, heq⟩
    classical
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ β i ≠ 0
    have hI : ∀ i, i ∈ I ↔ β i ≠ 0 := by simp [I]
    have hvarK := (variance_eq_of_abs_semiLogDeriv_eq
      hβ_nn hβ_ne hαβ hmM hn hx heq I hI).2
    have hpair := ProbabilityTheory.finset_mem_pair_of_variance_eq_sq
      (Nat.cast_pos.mpr hn) (fun i hi ↦ weight_pos_of_mem hβ_nn hβ_ne hx ((hI i).mp hi))
      (sum_weight_eq_one hβ_nn hβ_ne hx I hI)
      (fun i _ ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩)
      (by simpa only [sub_zero] using hvarK)
    refine ⟨fun i hi0 hin ↦ ?_, ?_, ?_⟩
    · by_contra hbi
      rcases hpair.1 i ((hI i).mpr hbi) with h0 | hn'
      · exact hi0 (Fin.ext (Nat.cast_eq_zero.mp h0))
      · exact hin (Fin.ext (by simpa [Fin.val_last] using Nat.cast_injective (R := ℝ) hn'))
    · obtain ⟨i, hiI, hi0⟩ := hpair.2.1
      have hiz : i = 0 := Fin.ext (Nat.cast_eq_zero.mp hi0)
      exact hiz ▸ (hI i).mp hiI
    · obtain ⟨i, hiI, hin'⟩ := hpair.2.2
      have hil : i = Fin.last n :=
        Fin.ext (by simpa [Fin.val_last] using Nat.cast_injective (R := ℝ) hin')
      exact hil ▸ (hI i).mp hiI
  · rintro ⟨hβ_mid, hβ0, hβn⟩
    have hα_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → α i = 0 :=
      fun i hi0 hin ↦ hαβ i (hβ_mid i hi0 hin)
    have hset : coeffRatioSet α β = {α 0 / β 0, α (Fin.last n) / β (Fin.last n)} := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases eq_or_ne i 0 with rfl | hi0
        · exact Set.mem_insert _ _
        · rcases eq_or_ne i (Fin.last n) with rfl | hin
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
          · exact absurd (hβ_mid i hi0 hin) hi
      · rintro (rfl | rfl) <;> [exact ⟨0, hβ0, rfl⟩; exact ⟨Fin.last n, hβn, rfl⟩]
    have hdiff : coeffRatioMax α β - coeffRatioMin α β =
        |α (Fin.last n) / β (Fin.last n) - α 0 / β 0| := by
      rw [coeffRatioMax_def, coeffRatioMin_def, hset, csSup_pair, csInf_pair,
        max_sub_min_eq_abs, abs_sub_comm]
    have hβ0_pos : 0 < β 0 := lt_of_le_of_ne (hβ_nn 0) hβ0.symm
    have hβn_pos : 0 < β (Fin.last n) := lt_of_le_of_ne (hβ_nn (Fin.last n)) hβn.symm
    let x₀ : ℝ := (β 0 / β (Fin.last n)) ^ (1 / (n : ℝ))
    have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos (div_pos hβ0_pos hβn_pos) _
    have hx₀n : x₀ ^ n = β 0 / β (Fin.last n) := by
      dsimp [x₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hβ0_pos hβn_pos).le,
        one_div_mul_cancel (Nat.cast_pos.mpr hn).ne', Real.rpow_one]
    refine ⟨x₀, hx₀, ?_⟩
    rw [semiLogDeriv_rationalResponse_two_point hn α β hβ_nn hα_mid hβ_mid hβ0 hx₀, hx₀n, hdiff]
    have hden_eq : β 0 + β (Fin.last n) * (β 0 / β (Fin.last n)) = 2 * β 0 := by
      field_simp; ring
    have hnum_eq : α (Fin.last n) / β (Fin.last n) - α 0 / β 0 =
        (α (Fin.last n) * β 0 - α 0 * β (Fin.last n)) / (β 0 * β (Fin.last n)) := by field_simp
    rw [hden_eq, hnum_eq]
    simp only [abs_div, abs_mul, abs_pow]
    rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hβ0_pos, abs_of_pos hβn_pos, abs_two]
    field_simp; ring

private lemma const_rationalResponse_of_det_zero {n : ℕ} (a₀ aₙ b₀ bₙ : ℝ)
    (hb₀ : 0 ≤ b₀) (hbₙ : 0 ≤ bₙ) (ha₀ : b₀ = 0 → a₀ = 0) (haₙ : bₙ = 0 → aₙ = 0)
    (hdet : a₀ * bₙ - aₙ * b₀ = 0) :
    ∃ c : ℝ, ∀ x > 0, (a₀ + aₙ * x ^ n) / (b₀ + bₙ * x ^ n) = c := by
  by_cases hb0 : b₀ = 0
  · refine ⟨aₙ / bₙ, fun x hx ↦ ?_⟩
    have hxn : x ^ n ≠ 0 := (pow_pos hx n).ne'; simp [hb0, ha₀ hb0]; field_simp
  · by_cases hbn : bₙ = 0
    · exact ⟨a₀ / b₀, fun x _ ↦ by simp [hbn, haₙ hbn]⟩
    · refine ⟨a₀ / b₀, fun x hx ↦ ?_⟩
      have hd : 0 < b₀ + bₙ * x ^ n :=
        add_pos_of_pos_of_nonneg (lt_of_le_of_ne hb₀ (Ne.symm hb0))
          (mul_nonneg hbₙ (pow_nonneg hx.le n))
      rw [div_eq_div_iff hd.ne' hb0]; linear_combination x ^ n * (-hdet)

/-- Equality characterization for all degrees `n ≥ 0`: equality holds at some `x > 0` in
`Real.abs_semiLogDeriv_rationalResponse_le` iff `rationalResponse α β` coincides on `(0, ∞)` with
`(a₀ + aₙ * x ^ n) / (b₀ + bₙ * x ^ n)` for some coefficients `a₀, aₙ, b₀, bₙ` with `0 ≤ b₀`,
`0 ≤ bₙ`, `b₀ = 0 → a₀ = 0`, `bₙ = 0 → aₙ = 0`, and `0 < b₀ + bₙ`. -/
theorem exists_abs_semiLogDeriv_rationalResponse_eq_iff {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    (∃ x > 0, |semiLogDeriv (rationalResponse α β) x| =
        (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4) ↔
      ∃ a₀ aₙ b₀ bₙ : ℝ, 0 ≤ b₀ ∧ 0 ≤ bₙ ∧ (b₀ = 0 → a₀ = 0) ∧ (bₙ = 0 → aₙ = 0) ∧
        0 < b₀ + bₙ ∧ ∀ x > 0, rationalResponse α β x = (a₀ + aₙ * x ^ n) / (b₀ + bₙ * x ^ n) := by
  by_cases hconst : ∃ c : ℝ, ∀ x > 0, rationalResponse α β x = c
  · obtain ⟨c, hc⟩ := hconst
    have hmM := (coeffRatioMin_eq_coeffRatioMax_iff α β hβ_nn hβ_ne hαβ).mpr ⟨c, hc⟩
    have hsemi1 : semiLogDeriv (rationalResponse α β) 1 = 0 := by
      rw [semiLogDeriv_congr_Ioi (fun x hx ↦ hc x hx) zero_lt_one, semiLogDeriv_const]
    refine ⟨fun _ ↦ ⟨c, c, 1, 1, zero_le_one, zero_le_one, fun h ↦ absurd h one_ne_zero,
      fun h ↦ absurd h one_ne_zero, by norm_num, fun x hx ↦ ?_⟩, fun _ ↦ ⟨1, zero_lt_one, ?_⟩⟩
    · rw [hc x hx, eq_div_iff (by positivity)]; ring
    · simp [hsemi1, hmM]
  · constructor
    · intro hex
      obtain ⟨_, hn⟩ := coeffRatioMin_lt_coeffRatioMax_and_pos_of_not_const
        α β hβ_nn hβ_ne hαβ hconst
      obtain ⟨hβ_mid, hβ0, hβn⟩ := (exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const
        α β hβ_nn hβ_ne hαβ hconst).mp hex
      have hα_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → α i = 0 :=
        fun i hi0 hin ↦ hαβ i (hβ_mid i hi0 hin)
      refine ⟨α 0, α (Fin.last n), β 0, β (Fin.last n), hβ_nn 0, hβ_nn (Fin.last n),
        fun h ↦ absurd h hβ0, fun h ↦ absurd h hβn,
        add_pos (lt_of_le_of_ne (hβ_nn 0) hβ0.symm)
          (lt_of_le_of_ne (hβ_nn (Fin.last n)) hβn.symm), fun x _ ↦ ?_⟩
      rw [rationalResponse_def, eval_polyOfCoeffs_two_point hn hα_mid x,
        eval_polyOfCoeffs_two_point hn hβ_mid x]
    · rintro ⟨a₀, aₙ, b₀, bₙ, hb₀, hbₙ, ha₀, haₙ, _, hr_eq⟩
      obtain ⟨_, hn⟩ := coeffRatioMin_lt_coeffRatioMax_and_pos_of_not_const
        α β hβ_nn hβ_ne hαβ hconst
      have hdet : a₀ * bₙ - aₙ * b₀ ≠ 0 := fun hdet0 ↦
        let ⟨c, hc⟩ := const_rationalResponse_of_det_zero a₀ aₙ b₀ bₙ hb₀ hbₙ ha₀ haₙ hdet0
        hconst ⟨c, fun x hx ↦ (hr_eq x hx).trans (hc x hx)⟩
      have hb0_ne : b₀ ≠ 0 := fun h ↦ hdet (by simp [h, ha₀ h])
      have hbn_ne : bₙ ≠ 0 := fun h ↦ hdet (by simp [h, haₙ h])
      let P := polyOfCoeffs α; let Q := polyOfCoeffs β
      let A := Polynomial.C a₀ + Polynomial.C aₙ * Polynomial.X ^ n
      let B := Polynomial.C b₀ + Polynomial.C bₙ * Polynomial.X ^ n
      have hpoly_eq : P * B = Q * A := by
        refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _
          ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ ?_))
        have hQx : Q.eval x ≠ 0 := (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx).ne'
        have hBx : B.eval x ≠ 0 := by
          have : B.eval x = b₀ + bₙ * x ^ n := by simp [B]
          rw [this]
          exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hb₀ hb0_ne.symm)
            (mul_nonneg hbₙ (pow_nonneg hx.le n))).ne'
        have hdiv : P.eval x / Q.eval x = A.eval x / B.eval x := by
          simpa [P, Q, A, B, rationalResponse_def] using hr_eq x hx
        rw [div_eq_div_iff hQx hBx] at hdiv
        change (P * B - Q * A).eval x = 0; simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        linarith
      let d : ℝ := b₀ * aₙ - a₀ * bₙ
      have hd : d ≠ 0 := fun hd0 ↦ hdet (by linarith)
      let U₀ := Polynomial.C (aₙ / d); let V₀ := Polynomial.C (-bₙ / d)
      have huv : U₀ * B + V₀ * A = 1 := by
        calc
          U₀ * B + V₀ * A
              = (Polynomial.C (aₙ / d) * Polynomial.C b₀ +
                  Polynomial.C (-bₙ / d) * Polynomial.C a₀) +
                (Polynomial.C (aₙ / d) * Polynomial.C bₙ +
                  Polynomial.C (-bₙ / d) * Polynomial.C aₙ) * Polynomial.X ^ n := by
                  dsimp [U₀, V₀, A, B]; ring
          _ = Polynomial.C ((aₙ / d) * b₀ + (-bₙ / d) * a₀) +
                Polynomial.C ((aₙ / d) * bₙ + (-bₙ / d) * aₙ) * Polynomial.X ^ n := by
                simp only [← Polynomial.C_mul, ← Polynomial.C_add]
          _ = 1 := by
                have h1 : (aₙ / d) * b₀ + (-bₙ / d) * a₀ = 1 := by
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
                  dsimp [d]; ring
                have h2 : (aₙ / d) * bₙ + (-bₙ / d) * aₙ = 0 := by
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
                  exact Or.inl (by ring)
                rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
      let U : ℝ[X] := Q * U₀ + V₀ * P
      have hQU : Q = B * U := calc
        Q = Q * (U₀ * B + V₀ * A) := by rw [huv, mul_one]
        _ = B * (Q * U₀) + V₀ * (Q * A) := by ring
        _ = B * (Q * U₀) + V₀ * (P * B) := by rw [hpoly_eq]
        _ = B * U := by dsimp [U]; ring
      have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
        have hpos := eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne zero_lt_one
        change 0 < Q.eval 1 at hpos; simp [hQ0] at hpos
      have hU_ne : U ≠ 0 := fun hU0 ↦ hQ_ne (by simp [hQU, hU0])
      have hB_coeff : ∀ k : ℕ, B.coeff k =
          (if k = 0 then b₀ else 0) + (if k = n then bₙ else 0) := fun k ↦ by
        simp [B, Polynomial.coeff_C]
      have hB_coeff_n : B.coeff n = bₙ := by simp [hB_coeff, hn.ne']
      have hB_ne : B ≠ 0 := fun hB0 ↦ hbn_ne (by simpa [hB0] using hB_coeff_n.symm)
      have hB_deg : B.natDegree = n :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
            have hk0 : k ≠ 0 := by omega
            have hkn : k ≠ n := by omega
            simp [hB_coeff, hk0, hkn]) (hB_coeff_n ▸ hbn_ne)
      have hU_deg : U.natDegree = 0 := by
        have hQ_deg : Q.natDegree ≤ n := natDegree_polyOfCoeffs_le β
        rw [hQU, Polynomial.natDegree_mul hB_ne hU_ne, hB_deg] at hQ_deg; omega
      let c : ℝ := U.coeff 0
      have hUc : U = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
      have hc_ne : c ≠ 0 := fun hc0 ↦ hU_ne (by simp [hUc, hc0])
      have hQc : Q = Polynomial.C c * B := by rw [hQU, hUc, mul_comm]
      have hβ_coeff : ∀ i : Fin (n + 1), β i = c * B.coeff (i : ℕ) := fun i ↦ by
        have hi := congrArg (fun p : ℝ[X] ↦ p.coeff (i : ℕ)) hQc
        simpa [Q, coeff_polyOfCoeffs, i.isLt, Polynomial.coeff_C_mul] using hi
      refine (exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const
        α β hβ_nn hβ_ne hαβ hconst).mpr ⟨fun i hi0 hin ↦ ?_, ?_, ?_⟩
      · have h0' : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hn' : (i : ℕ) ≠ n := fun h ↦ hin (Fin.ext (by simpa [Fin.val_last] using h))
        simp [hβ_coeff i, hB_coeff, h0', hn']
      · rw [hβ_coeff 0]; simp [hB_coeff, hn.ne, hc_ne, hb0_ne]
      · rw [hβ_coeff (Fin.last n)]; simp [hB_coeff, hn.ne', hc_ne, hbn_ne]

/-- Bhatia–Davis semi-log derivative bound on `(0, ∞)` for functions agreeing with
`rationalResponse α β` on `Set.Ioi 0`. -/
theorem abs_semiLogDeriv_le_sqrt_bhatiaDavis_of_eqOn {n : ℕ} {f : ℝ → ℝ}
    (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ (coeffRatioMax α β - f x) * (f x - coeffRatioMin α β) ∧
      |semiLogDeriv f x| ≤
        √((coeffRatioMax α β - f x) * (f x - coeffRatioMin α β)) * ((n : ℝ) / 2) := by
  rw [hf hx, semiLogDeriv_congr_Ioi hf hx]
  exact abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis α β hβ_nn hβ_ne hαβ hx

/-- Pointwise semi-log derivative bound for functions agreeing with `rationalResponse α β`
on `Set.Ioi 0`. -/
theorem abs_semiLogDeriv_le_of_eqOn_rationalResponse {n : ℕ} {f : ℝ → ℝ}
    (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    {x : ℝ} (hx : 0 < x) :
    |semiLogDeriv f x| ≤ (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4 := by
  rw [semiLogDeriv_congr_Ioi hf hx]
  exact abs_semiLogDeriv_rationalResponse_le α β hβ_nn hβ_ne hαβ hx

/-- Absolute sharpness bound for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem absSharpness_le_coeffRatio_of_eqOn {n : ℕ} {f : ℝ → ℝ}
    (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    absSharpness f ≤ (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4 := by
  rw [absSharpness_congr_Ioi hf]
  exact absSharpness_rationalResponse_le_coeffRatio α β hβ_nn hβ_ne hαβ

/-- Equality characterization for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem exists_abs_semiLogDeriv_eq_iff_of_eqOn_rationalResponse {n : ℕ} {f : ℝ → ℝ}
    (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0) :
    (∃ x > 0, |semiLogDeriv f x| =
        (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4) ↔
      ∃ a₀ aₙ b₀ bₙ : ℝ, 0 ≤ b₀ ∧ 0 ≤ bₙ ∧ (b₀ = 0 → a₀ = 0) ∧ (bₙ = 0 → aₙ = 0) ∧
        0 < b₀ + bₙ ∧ ∀ x > 0, f x = (a₀ + aₙ * x ^ n) / (b₀ + bₙ * x ^ n) := by
  have hex : (∃ x > 0, |semiLogDeriv f x| =
        (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4) ↔
      (∃ x > 0, |semiLogDeriv (rationalResponse α β) x| =
        (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4) :=
    exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [semiLogDeriv_congr_Ioi hf hx]
  have hrep : (∃ a₀ aₙ b₀ bₙ : ℝ, 0 ≤ b₀ ∧ 0 ≤ bₙ ∧ (b₀ = 0 → a₀ = 0) ∧ (bₙ = 0 → aₙ = 0) ∧
        0 < b₀ + bₙ ∧ ∀ x > 0, f x = (a₀ + aₙ * x ^ n) / (b₀ + bₙ * x ^ n)) ↔
      ∃ a₀ aₙ b₀ bₙ : ℝ, 0 ≤ b₀ ∧ 0 ≤ bₙ ∧ (b₀ = 0 → a₀ = 0) ∧ (bₙ = 0 → aₙ = 0) ∧
        0 < b₀ + bₙ ∧ ∀ x > 0, rationalResponse α β x = (a₀ + aₙ * x ^ n) / (b₀ + bₙ * x ^ n) :=
    ⟨fun ⟨a₀, aₙ, b₀, bₙ, hb₀, hbₙ, ha₀, haₙ, hb_sum, h⟩ ↦
      ⟨a₀, aₙ, b₀, bₙ, hb₀, hbₙ, ha₀, haₙ, hb_sum, fun x hx ↦ (hf hx).symm.trans (h x hx)⟩,
     fun ⟨a₀, aₙ, b₀, bₙ, hb₀, hbₙ, ha₀, haₙ, hb_sum, h⟩ ↦
      ⟨a₀, aₙ, b₀, bₙ, hb₀, hbₙ, ha₀, haₙ, hb_sum, fun x hx ↦ (hf hx).trans (h x hx)⟩⟩
  exact hex.trans ((exists_abs_semiLogDeriv_rationalResponse_eq_iff α β hβ_nn hβ_ne hαβ).trans
    hrep.symm)

end HopfieldTheorem31

/-! ### Universal Hopfield Barrier and Hill-Function Characterization -/

section Corollary33

private lemma nonneg_and_imp_zero_of_le {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) :
    (∀ i, 0 ≤ β i) ∧ (∀ i, β i = 0 → α i = 0) :=
  ⟨fun i ↦ (hα_nn i).trans (hα_le i), fun i hbi ↦ le_antisymm (hbi ▸ hα_le i) (hα_nn i)⟩

/-- Semi-log derivative bounds for normalized rational responses: for `0 ≤ α i ≤ β i` with
`∃ i, β i ≠ 0`, `-(n : ℝ) / 4 ≤ semiLogDeriv (rationalResponse α β) x ≤ (n : ℝ) / 4`
for every `x > 0`. -/
theorem semiLogDeriv_rationalResponse_mem_Icc {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    -(n : ℝ) / 4 ≤ semiLogDeriv (rationalResponse α β) x ∧
      semiLogDeriv (rationalResponse α β) x ≤ (n : ℝ) / 4 := by
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  have hm := coeffRatioMin_nonneg_of_nonneg hα_nn hβ_nn
  have hM := coeffRatioMax_le_one_of_le hβ_nn hα_le
  have hbound := abs_semiLogDeriv_rationalResponse_le α β hβ_nn hβ_ne hαβ hx
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simpa only [neg_div] using abs_le.mp (hbound.trans (by nlinarith))

/-- Universal Hopfield barrier: `absSharpness (rationalResponse α β) ≤ (n : ℝ) / 4`
when `0 ≤ α i ≤ β i` and `∃ i, β i ≠ 0`. -/
theorem absSharpness_rationalResponse_le {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    absSharpness (rationalResponse α β) ≤ (n : ℝ) / 4 :=
  absSharpness_le fun x hx ↦
    abs_le.mpr (by simpa only [neg_div] using
      semiLogDeriv_rationalResponse_mem_Icc α β hα_nn hα_le hβ_ne hx)

/-- Positive Hill equality characterization: for `0 < n` and `0 ≤ α i ≤ β i` with
`∃ i, β i ≠ 0`, `semiLogDeriv (rationalResponse α β) x = n / 4` for some `x > 0` if and only
if `rationalResponse α β` coincides on `(0, ∞)` with `hillFunction K n` for some `K > 0`. -/
theorem exists_semiLogDeriv_rationalResponse_eq_div_four_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin (n + 1) → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i)
    (hβ_ne : ∃ i, β i ≠ 0) :
    (∃ x > 0, semiLogDeriv (rationalResponse α β) x = (n : ℝ) / 4) ↔
      ∃ K > 0, ∀ x > 0, rationalResponse α β x = hillFunction K n x := by
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  constructor
  · rintro ⟨x₀, hx₀, heq⟩
    have hm_nn := coeffRatioMin_nonneg_of_nonneg hα_nn hβ_nn
    have hM_le := coeffRatioMax_le_one_of_le hβ_nn hα_le
    have hbound := abs_semiLogDeriv_rationalResponse_le α β hβ_nn hβ_ne hαβ hx₀
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have habs_val : |semiLogDeriv (rationalResponse α β) x₀| = (n : ℝ) / 4 := by
      rw [heq, abs_of_pos (div_pos hn_pos (by norm_num))]
    have hmM_ge : 1 ≤ coeffRatioMax α β - coeffRatioMin α β := by rw [habs_val] at hbound; nlinarith
    have hm_zero : coeffRatioMin α β = 0 := by linarith
    have hM_one : coeffRatioMax α β = 1 := by linarith
    have hmM : coeffRatioMin α β < coeffRatioMax α β := by linarith
    have hnc : ¬ (∃ c : ℝ, ∀ x > 0, rationalResponse α β x = c) :=
      (coeffRatioMin_eq_coeffRatioMax_iff α β hβ_nn hβ_ne hαβ).not.mp hmM.ne
    have habs_eq : |semiLogDeriv (rationalResponse α β) x₀| =
        (coeffRatioMax α β - coeffRatioMin α β) * (n : ℝ) / 4 := by
      rw [habs_val, hm_zero, hM_one]; ring
    obtain ⟨hβ_mid, hβ0, hβn⟩ := (exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const
      α β hβ_nn hβ_ne hαβ hnc).mp ⟨x₀, hx₀, habs_eq⟩
    have hα_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → α i = 0 :=
      fun i hi0 hin ↦ hαβ i (hβ_mid i hi0 hin)
    classical
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ β i ≠ 0
    have hI : ∀ i, i ∈ I ↔ β i ≠ 0 := by simp [I]
    let p : Fin (n + 1) → ℝ := fun i ↦ β i * x₀ ^ (i : ℕ) / (polyOfCoeffs β).eval x₀
    have hvarW := (variance_eq_of_abs_semiLogDeriv_eq
      hβ_nn hβ_ne hαβ hmM hn hx₀ habs_eq I hI).1
    have hsumr := sum_weight_mul_ratio_eq hαβ x₀ I hI
    have hpairW := ProbabilityTheory.finset_mem_pair_of_variance_eq_sq
      hmM (fun i hi ↦ weight_pos_of_mem hβ_nn hβ_ne hx₀ ((hI i).mp hi))
      (sum_weight_eq_one hβ_nn hβ_ne hx₀ I hI)
      (fun i hi ↦ ⟨coeffRatioMin_le ((hI i).mp hi), le_coeffRatioMax ((hI i).mp hi)⟩)
      (by rwa [hsumr])
    have hr0 : α 0 / β 0 = 0 ∨ α 0 / β 0 = 1 := by
      simpa only [hm_zero, hM_one] using hpairW.1 0 ((hI 0).mpr hβ0)
    have hrn : α (Fin.last n) / β (Fin.last n) = 0 ∨ α (Fin.last n) / β (Fin.last n) = 1 := by
      simpa only [hm_zero, hM_one] using hpairW.1 (Fin.last n) ((hI (Fin.last n)).mpr hβn)
    have hβ0_pos : 0 < β 0 := lt_of_le_of_ne (hβ_nn 0) hβ0.symm
    have hβn_pos : 0 < β (Fin.last n) := lt_of_le_of_ne (hβ_nn (Fin.last n)) hβn.symm
    have hnum_pos : 0 < α (Fin.last n) * β 0 - α 0 * β (Fin.last n) := by
      have hs := semiLogDeriv_rationalResponse_two_point hn α β hβ_nn hα_mid hβ_mid hβ0 hx₀
      rw [heq] at hs
      have hden_pos : 0 < (β 0 + β (Fin.last n) * x₀ ^ n) ^ 2 := by positivity
      have hprod_pos : 0 < (n : ℝ) * (α (Fin.last n) * β 0 - α 0 * β (Fin.last n)) * x₀ ^ n := by
        have : 0 < ((n : ℝ) / 4) * (β 0 + β (Fin.last n) * x₀ ^ n) ^ 2 := by positivity
        nlinarith [div_mul_cancel₀ ((n : ℝ) * (α (Fin.last n) * β 0 - α 0 * β (Fin.last n)) *
          x₀ ^ n) hden_pos.ne']
      have hnx_pos : 0 < (n : ℝ) * x₀ ^ n := mul_pos hn_pos (pow_pos hx₀ n)
      by_contra hle; push Not at hle
      have hnonpos : (n : ℝ) * (α (Fin.last n) * β 0 - α 0 * β (Fin.last n)) * x₀ ^ n ≤ 0 := by
        nlinarith
      linarith
    have hα0_zero : α 0 = 0 := by
      rcases hr0 with h0 | h1
      · exact (div_eq_zero_iff.mp h0).resolve_right hβ0
      · have hα0_eq : α 0 = β 0 := (div_eq_one_iff_eq hβ0).mp h1
        exfalso
        rcases hrn with hn0 | hn1
        · have hαn_eq : α (Fin.last n) = 0 := (div_eq_zero_iff.mp hn0).resolve_right hβn
          nlinarith
        · have hαn_eq : α (Fin.last n) = β (Fin.last n) := (div_eq_one_iff_eq hβn).mp hn1
          rw [hα0_eq, hαn_eq, mul_comm (β (Fin.last n)), sub_self] at hnum_pos; linarith
    have hαn_eq : α (Fin.last n) = β (Fin.last n) := by
      rcases hrn with hn0 | hn1
      · have hαn0 : α (Fin.last n) = 0 := (div_eq_zero_iff.mp hn0).resolve_right hβn
        rw [hα0_zero, hαn0] at hnum_pos; linarith
      · exact (div_eq_one_iff_eq hβn).mp hn1
    let K : ℝ := (β 0 / β (Fin.last n)) ^ (1 / (n : ℝ))
    have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos hβ0_pos hβn_pos) _
    have hKn : K ^ n = β 0 / β (Fin.last n) := by
      dsimp [K]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hβ0_pos hβn_pos).le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    refine ⟨K, hK_pos, fun x hx ↦ ?_⟩
    rw [rationalResponse_def, hillFunction_def, eval_polyOfCoeffs_two_point hn hα_mid x,
      eval_polyOfCoeffs_two_point hn hβ_mid x, hα0_zero, hαn_eq, hKn, zero_add]
    have hden1 : β 0 + β (Fin.last n) * x ^ n ≠ 0 := by positivity
    have hden2 : β 0 / β (Fin.last n) + x ^ n ≠ 0 := by positivity
    field_simp
  · rintro ⟨K, hK, hEq⟩
    exact ⟨K, hK, by rw [semiLogDeriv_congr_Ioi (fun x hx ↦ hEq x hx) hK,
      semiLogDeriv_hillFunction_self hK n]⟩

/-- Negative Hill equality characterization: for `0 < n` and `0 ≤ α i ≤ β i` with
`∃ i, β i ≠ 0`, `semiLogDeriv (rationalResponse α β) x = -n / 4` for some `x > 0` if and only
if `rationalResponse α β` coincides on `(0, ∞)` with `negHillFunction K n` for some `K > 0`. -/
theorem exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin (n + 1) → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i)
    (hβ_ne : ∃ i, β i ≠ 0) :
    (∃ x > 0, semiLogDeriv (rationalResponse α β) x = -(n : ℝ) / 4) ↔
      ∃ K > 0, ∀ x > 0, rationalResponse α β x = negHillFunction K n x := by
  let α' : Fin (n + 1) → ℝ := fun i ↦ β i - α i
  have hα'_nn : ∀ i, 0 ≤ α' i := fun i ↦ sub_nonneg.mpr (hα_le i)
  have hα'_le : ∀ i, α' i ≤ β i := fun i ↦ sub_le_self (β i) (hα_nn i)
  have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦ (hα_nn i).trans (hα_le i)
  have hcongr : Set.EqOn (rationalResponse α' β) (fun y ↦ 1 - rationalResponse α β y)
      (Set.Ioi 0) := fun y hy ↦ by
    have hD : (polyOfCoeffs β).eval y ≠ 0 := (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hy).ne'
    have hA' : (polyOfCoeffs α').eval y = (polyOfCoeffs β).eval y - (polyOfCoeffs α).eval y := by
      simp only [eval_polyOfCoeffs, α', sub_mul, Finset.sum_sub_distrib]
    dsimp only; rw [rationalResponse_def, rationalResponse_def, hA']; field_simp
  have hsemi : ∀ x > 0, semiLogDeriv (rationalResponse α' β) x =
      -semiLogDeriv (rationalResponse α β) x := fun x hx ↦ by
    rw [semiLogDeriv_congr_Ioi hcongr hx, semiLogDeriv_def, semiLogDeriv_def]
    have hdiff := differentiableAt_rationalResponse α β
      (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx).ne'
    rw [(HasDerivAt.const_sub (1 : ℝ) hdiff.hasDerivAt).deriv]; ring
  have hiff1 : (∃ x > 0, semiLogDeriv (rationalResponse α β) x = -(n : ℝ) / 4) ↔
      (∃ x > 0, semiLogDeriv (rationalResponse α' β) x = (n : ℝ) / 4) :=
    exists_congr fun x ↦ and_congr_right fun hx ↦ by
      rw [hsemi x hx]; constructor <;> intro h <;> linarith
  refine hiff1.trans ((exists_semiLogDeriv_rationalResponse_eq_div_four_iff
    hn α' β hα'_nn hα'_le hβ_ne).trans (exists_congr fun K ↦ and_congr_right fun hK ↦ ?_))
  refine forall₂_congr fun x hx ↦ ?_
  rw [hcongr hx, negHillFunction_eq_one_sub_hillFunction hK n hx.le]
  constructor <;> intro h <;> linarith

private lemma posSharpness_hillFunction {K : ℝ} (hK : 0 < K) (n : ℕ) :
    posSharpness (hillFunction K n) = (n : ℝ) / 4 := by
  have hle : ∀ x > 0, semiLogDeriv (hillFunction K n) x ≤ (n : ℝ) / 4 :=
    fun x hx ↦ semiLogDeriv_hillFunction_le hK n hx.le
  exact le_antisymm (posSharpness_le hle)
    (le_posSharpness ⟨(n : ℝ) / 4, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hle x hx⟩ hK
      (semiLogDeriv_hillFunction_self hK n).ge)

private lemma negSharpness_negHillFunction {K : ℝ} (hK : 0 < K) (n : ℕ) :
    negSharpness (negHillFunction K n) = -(n : ℝ) / 4 := by
  have hle : ∀ x > 0, -(n : ℝ) / 4 ≤ semiLogDeriv (negHillFunction K n) x :=
    fun x hx ↦ neg_div_le_semiLogDeriv_negHillFunction hK n hx.le
  exact le_antisymm
    (negSharpness_le ⟨-(n : ℝ) / 4, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hle x hx⟩ hK
      (semiLogDeriv_negHillFunction_self hK n).le) (le_negSharpness hle)

/-- Positive sharpness characterization: for `0 < n` and `0 ≤ α i ≤ β i` with
`∃ i, β i ≠ 0`, `posSharpness (rationalResponse α β) = n / 4` if and only if
`rationalResponse α β` coincides on `(0, ∞)` with `hillFunction K n` for some `K > 0`. -/
theorem posSharpness_rationalResponse_eq_div_four_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin (n + 1) → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i)
    (hβ_ne : ∃ i, β i ≠ 0) :
    posSharpness (rationalResponse α β) = (n : ℝ) / 4 ↔
      ∃ K > 0, ∀ x > 0, rationalResponse α β x = hillFunction K n x := by
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  constructor
  · intro heq
    obtain ⟨x, hx, hxeq⟩ := exists_semiLogDeriv_eq_posSharpness_of_pos
      hβ_nn hβ_ne hαβ (by rw [heq]; positivity)
    exact (exists_semiLogDeriv_rationalResponse_eq_div_four_iff
      hn α β hα_nn hα_le hβ_ne).mp ⟨x, hx, heq ▸ hxeq⟩
  · rintro ⟨K, hK, hEq⟩
    rw [posSharpness_congr_Ioi (fun x hx ↦ hEq x hx), posSharpness_hillFunction hK n]

/-- Negative sharpness characterization: for `0 < n` and `0 ≤ α i ≤ β i` with
`∃ i, β i ≠ 0`, `negSharpness (rationalResponse α β) = -n / 4` if and only if
`rationalResponse α β` coincides on `(0, ∞)` with `negHillFunction K n` for some `K > 0`. -/
theorem negSharpness_rationalResponse_eq_neg_div_four_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin (n + 1) → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i)
    (hβ_ne : ∃ i, β i ≠ 0) :
    negSharpness (rationalResponse α β) = -(n : ℝ) / 4 ↔
      ∃ K > 0, ∀ x > 0, rationalResponse α β x = negHillFunction K n x := by
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  constructor
  · intro heq
    have hneg : negSharpness (rationalResponse α β) < 0 := by
      rw [heq]; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
    obtain ⟨x, hx, hxeq⟩ := exists_semiLogDeriv_eq_negSharpness_of_neg hβ_nn hβ_ne hαβ hneg
    exact (exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff
      hn α β hα_nn hα_le hβ_ne).mp ⟨x, hx, heq ▸ hxeq⟩
  · rintro ⟨K, hK, hEq⟩
    rw [negSharpness_congr_Ioi (fun x hx ↦ hEq x hx), negSharpness_negHillFunction hK n]

/-- Absolute sharpness characterization: for `0 < n` and `0 ≤ α i ≤ β i` with
`∃ i, β i ≠ 0`, `absSharpness (rationalResponse α β) = n / 4` if and only if
`rationalResponse α β` coincides on `(0, ∞)` with either `hillFunction K n` or
`negHillFunction K n` for some `K > 0`. -/
theorem absSharpness_rationalResponse_eq_div_four_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin (n + 1) → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i)
    (hβ_ne : ∃ i, β i ≠ 0) :
    absSharpness (rationalResponse α β) = (n : ℝ) / 4 ↔
      ∃ K > 0, (∀ x > 0, rationalResponse α β x = hillFunction K n x) ∨
        (∀ x > 0, rationalResponse α β x = negHillFunction K n x) := by
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  constructor
  · intro heq
    obtain ⟨x, hx, hxeq⟩ := exists_abs_semiLogDeriv_eq_absSharpness_of_pos
      hβ_nn hβ_ne hαβ (by rw [heq]; positivity)
    rw [heq] at hxeq
    rcases abs_eq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4) |>.mp hxeq with hpos' | hneg'
    · obtain ⟨K, hK, hEq⟩ := (exists_semiLogDeriv_rationalResponse_eq_div_four_iff
        hn α β hα_nn hα_le hβ_ne).mp ⟨x, hx, hpos'⟩
      exact ⟨K, hK, Or.inl hEq⟩
    · obtain ⟨K, hK, hEq⟩ := (exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff
        hn α β hα_nn hα_le hβ_ne).mp ⟨x, hx, by linarith⟩
      exact ⟨K, hK, Or.inr hEq⟩
  · rintro ⟨K, hK, hEq | hEq⟩
    · rw [absSharpness_congr_Ioi (fun x hx ↦ hEq x hx), absSharpness_hillFunction hK n]
    · rw [absSharpness_congr_Ioi (fun x hx ↦ hEq x hx), absSharpness_negHillFunction hK n]

private lemma exists_hill_eqOn_congr {f g : ℝ → ℝ} (hf : Set.EqOn f g (Set.Ioi 0))
    (H : ℝ → ℝ → ℝ) :
    (∃ K > 0, ∀ x > 0, f x = H K x) ↔ ∃ K > 0, ∀ x > 0, g x = H K x :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by rw [hf hx]

/-- Semi-log derivative bounds on `(0, ∞)` for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem semiLogDeriv_mem_Icc_of_eqOn_rationalResponse {n : ℕ} {f : ℝ → ℝ}
    (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    -(n : ℝ) / 4 ≤ semiLogDeriv f x ∧ semiLogDeriv f x ≤ (n : ℝ) / 4 := by
  rw [semiLogDeriv_congr_Ioi hf hx]
  exact semiLogDeriv_rationalResponse_mem_Icc α β hα_nn hα_le hβ_ne hx

/-- Absolute sharpness bound for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem absSharpness_le_of_eqOn_rationalResponse {n : ℕ} {f : ℝ → ℝ}
    (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    absSharpness f ≤ (n : ℝ) / 4 := by
  rw [absSharpness_congr_Ioi hf]
  exact absSharpness_rationalResponse_le α β hα_nn hα_le hβ_ne

/-- Positive Hill equality characterization for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem exists_semiLogDeriv_eq_div_four_iff_of_eqOn_rationalResponse {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    (∃ x > 0, semiLogDeriv f x = (n : ℝ) / 4) ↔
      ∃ K > 0, ∀ x > 0, f x = hillFunction K n x :=
  (exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [semiLogDeriv_congr_Ioi hf hx]).trans
    ((exists_semiLogDeriv_rationalResponse_eq_div_four_iff hn α β hα_nn hα_le hβ_ne).trans
      (exists_hill_eqOn_congr hf (fun K x ↦ hillFunction K n x)).symm)

/-- Negative Hill equality characterization for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem exists_semiLogDeriv_eq_neg_div_four_iff_of_eqOn_rationalResponse {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    (∃ x > 0, semiLogDeriv f x = -(n : ℝ) / 4) ↔
      ∃ K > 0, ∀ x > 0, f x = negHillFunction K n x :=
  (exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [semiLogDeriv_congr_Ioi hf hx]).trans
    ((exists_semiLogDeriv_rationalResponse_eq_neg_div_four_iff
      hn α β hα_nn hα_le hβ_ne).trans
      (exists_hill_eqOn_congr hf (fun K x ↦ negHillFunction K n x)).symm)

/-- Positive sharpness characterization for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem posSharpness_eq_div_four_iff_of_eqOn_rationalResponse {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    posSharpness f = (n : ℝ) / 4 ↔ ∃ K > 0, ∀ x > 0, f x = hillFunction K n x := by
  rw [posSharpness_congr_Ioi hf]
  exact (posSharpness_rationalResponse_eq_div_four_iff hn α β hα_nn hα_le hβ_ne).trans
    (exists_hill_eqOn_congr hf (fun K x ↦ hillFunction K n x)).symm

/-- Negative sharpness characterization for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem negSharpness_eq_neg_div_four_iff_of_eqOn_rationalResponse {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    negSharpness f = -(n : ℝ) / 4 ↔ ∃ K > 0, ∀ x > 0, f x = negHillFunction K n x := by
  rw [negSharpness_congr_Ioi hf]
  exact (negSharpness_rationalResponse_eq_neg_div_four_iff hn α β hα_nn hα_le hβ_ne).trans
    (exists_hill_eqOn_congr hf (fun K x ↦ negHillFunction K n x)).symm

/-- Absolute sharpness characterization for functions agreeing with `rationalResponse α β` on
`Set.Ioi 0`. -/
theorem absSharpness_eq_div_four_iff_of_eqOn_rationalResponse {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ} (α β : Fin (n + 1) → ℝ) (hf : Set.EqOn f (rationalResponse α β) (Set.Ioi 0))
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) :
    absSharpness f = (n : ℝ) / 4 ↔
      ∃ K > 0, (∀ x > 0, f x = hillFunction K n x) ∨
        (∀ x > 0, f x = negHillFunction K n x) := by
  rw [absSharpness_congr_Ioi hf,
    absSharpness_rationalResponse_eq_div_four_iff hn α β hα_nn hα_le hβ_ne]
  constructor <;> rintro ⟨K, hK, hEq | hEq⟩
  · exact ⟨K, hK, Or.inl fun x hx ↦ (hf hx).trans (hEq x hx)⟩
  · exact ⟨K, hK, Or.inr fun x hx ↦ (hf hx).trans (hEq x hx)⟩
  · exact ⟨K, hK, Or.inl fun x hx ↦ (hf hx).symm.trans (hEq x hx)⟩
  · exact ⟨K, hK, Or.inr fun x hx ↦ (hf hx).symm.trans (hEq x hx)⟩

end Corollary33

/-! ### Owen–Horowitz Comparison, Counterexample Family, and Vertical Normalization -/

section RemarksAndExamples

/-- Bhatia–Davis response bound: under `0 ≤ α i ≤ β i` and `∃ i, β i ≠ 0`, for every `x > 0`,
`|x * r'(x)| ≤ √(r(x) * (1 - r(x))) * (n / 2)`. -/
theorem abs_semiLogDeriv_rationalResponse_le_sqrt_mul_one_sub {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ β i) (hβ_ne : ∃ i, β i ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    |semiLogDeriv (rationalResponse α β) x| ≤
      √(rationalResponse α β x * (1 - rationalResponse α β x)) * ((n : ℝ) / 2) := by
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  have hbd := (abs_semiLogDeriv_rationalResponse_le_sqrt_bhatiaDavis α β hβ_nn hβ_ne hαβ hx).2
  have hm_nn := coeffRatioMin_nonneg_of_nonneg hα_nn hβ_nn
  have hM_le := coeffRatioMax_le_one_of_le hβ_nn hα_le
  have hm_r := coeffRatioMin_le_rationalResponse hβ_nn hβ_ne hαβ hx
  have hr_M := rationalResponse_le_coeffRatioMax hβ_nn hβ_ne hαβ hx
  have hprod : (coeffRatioMax α β - rationalResponse α β x) *
      (rationalResponse α β x - coeffRatioMin α β) ≤
      rationalResponse α β x * (1 - rationalResponse α β x) := by
    calc
      (coeffRatioMax α β - rationalResponse α β x) *
          (rationalResponse α β x - coeffRatioMin α β)
          ≤ (1 - rationalResponse α β x) * rationalResponse α β x :=
            mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hm_r)
              (sub_nonneg.mpr (hr_M.trans hM_le))
      _ = rationalResponse α β x * (1 - rationalResponse α β x) := by ring
  exact hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hprod) (by positivity))

/-- Owen–Horowitz elasticity bound: under `0 ≤ α i`, `0 ≤ β i`, `∃ i, β i ≠ 0`, and
`β i = 0 → α i = 0`, for every `x > 0`, `|x * r'(x)| ≤ r(x) * n`. -/
theorem abs_semiLogDeriv_rationalResponse_le_mul_nat {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0)
    (hαβ : ∀ i, β i = 0 → α i = 0) {x : ℝ} (hx : 0 < x) :
    |semiLogDeriv (rationalResponse α β) x| ≤ rationalResponse α β x * (n : ℝ) := by
  classical
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ β i ≠ 0
  have hI : ∀ i, i ∈ I ↔ β i ≠ 0 := by simp [I]
  let p : Fin (n + 1) → ℝ := fun i ↦ β i * x ^ (i : ℕ) / (polyOfCoeffs β).eval x
  let kbar : ℝ := ∑ j ∈ I, p j * (j : ℝ)
  have hp_nn : ∀ i ∈ I, 0 ≤ p i := fun i hi ↦
    (weight_pos_of_mem hβ_nn hβ_ne hx ((hI i).mp hi)).le
  have hp_sum := sum_weight_eq_one hβ_nn hβ_ne hx I hI
  have hsumr := sum_weight_mul_ratio_eq hαβ x I hI
  have hkbar_nn : 0 ≤ kbar := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hp_nn i hi) (Nat.cast_nonneg _)
  have hkbar_le : kbar ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) (hp_nn i hi)).trans_eq
      (by rw [← Finset.sum_mul, hp_sum, one_mul])
  rw [(semiLogDeriv_rationalResponse_eq_sum_weighted hβ_nn hβ_ne hαβ hx I hI).1]
  have hpw_nn : ∀ i ∈ I, 0 ≤ p i * (α i / β i) := fun i hi ↦
    mul_nonneg (hp_nn i hi) (div_nonneg (hα_nn i) (hβ_nn i))
  calc
    |∑ i ∈ I, p i * (α i / β i) * ((i : ℝ) - kbar)|
        ≤ ∑ i ∈ I, |p i * (α i / β i) * ((i : ℝ) - kbar)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ I, p i * (α i / β i) * |(i : ℝ) - kbar| := Finset.sum_congr rfl fun i hi ↦ by
        rw [abs_mul, abs_of_nonneg (hpw_nn i hi)]
    _ ≤ ∑ i ∈ I, p i * (α i / β i) * (n : ℝ) := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by
          have hi_le : (i : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt); linarith⟩)
          (hpw_nn i hi)
    _ = rationalResponse α β x * (n : ℝ) := by rw [← Finset.sum_mul, hsumr]

/-- For `n > 0` and `t > 1 / 5`, the Bhatia–Davis bound `√(t * (1 - t)) * (n / 2)` is strictly
sharper than the Owen–Horowitz bound `t * n`. -/
theorem bhatiaDavis_lt_owenHorowitz_of_gt_one_fifth {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 1 / 5 < t) : √(t * (1 - t)) * ((n : ℝ) / 2) < t * (n : ℝ) := by
  have hsqrt : √(t * (1 - t)) < 2 * t := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hmul := mul_lt_mul_of_pos_right hsqrt (half_pos (Nat.cast_pos.mpr hn))
  linarith

/-- For `n > 0` and `0 < t < 1 / 5`, the Owen–Horowitz bound `t * n` is strictly sharper than
the Bhatia–Davis bound `√(t * (1 - t)) * (n / 2)`. -/
theorem owenHorowitz_lt_bhatiaDavis_of_lt_one_fifth {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht_pos : 0 < t) (ht_lt : t < 1 / 5) : t * (n : ℝ) < √(t * (1 - t)) * ((n : ℝ) / 2) := by
  have hsq : 2 * t < √(t * (1 - t)) := by rw [Real.lt_sqrt (by linarith)]; nlinarith
  have hmul := mul_lt_mul_of_pos_right hsq (half_pos (Nat.cast_pos.mpr hn))
  linarith

/-- At `t = 1 / 5`, the Bhatia–Davis and Owen–Horowitz bounds coincide. -/
theorem bhatiaDavis_eq_owenHorowitz_at_one_fifth (n : ℕ) :
    √((1 / 5 : ℝ) * (1 - 1 / 5)) * ((n : ℝ) / 2) = (1 / 5 : ℝ) * (n : ℝ) := by
  have hsq : √((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  rw [hsq]; ring

/-- Upper bound `√(t * (1 - t)) ≤ 1 / 2` for all `t : ℝ`. -/
theorem sqrt_mul_one_sub_le_half (t : ℝ) : √(t * (1 - t)) ≤ 1 / 2 :=
  (Real.sqrt_le_left (by norm_num)).2 (by nlinarith [sq_nonneg (t - 1 / 2)])

/-- Equality characterization `√(t * (1 - t)) = 1 / 2 ↔ t = 1 / 2` for `t : ℝ`. -/
theorem sqrt_mul_one_sub_eq_half_iff (t : ℝ) : √(t * (1 - t)) = 1 / 2 ↔ t = 1 / 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  exact ⟨fun h ↦ by linarith [sq_eq_zero_iff.mp (by linarith : (t - 1 / 2) ^ 2 = 0)],
    fun h ↦ by subst h; norm_num⟩

/-- The point `1 / 2` maximizes `t ↦ √(t * (1 - t))` on `Set.Icc 0 1`. -/
theorem isMaxOn_sqrt_mul_one_sub_Icc :
    IsMaxOn (fun t : ℝ ↦ √(t * (1 - t))) (Set.Icc 0 1) (1 / 2) := fun t _ ↦
  (sqrt_mul_one_sub_le_half t).trans_eq ((sqrt_mul_one_sub_eq_half_iff (1 / 2)).mpr rfl).symm

/-- Supremum `sSup ((fun t : ℝ ↦ √(t * (1 - t))) '' Set.Icc 0 1) = 1 / 2`. -/
theorem sSup_sqrt_mul_one_sub_Icc :
    sSup ((fun t : ℝ ↦ √(t * (1 - t))) '' Set.Icc 0 1) = 1 / 2 := by
  have hmem : (1 / 2 : ℝ) ∈ (fun t : ℝ ↦ √(t * (1 - t))) '' Set.Icc 0 1 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (sqrt_mul_one_sub_eq_half_iff (1 / 2)).mpr rfl⟩
  exact le_antisymm (csSup_le ⟨1 / 2, hmem⟩ fun _ ⟨t, _, hy⟩ ↦ hy ▸ sqrt_mul_one_sub_le_half t)
    (le_csSup ⟨1 / 2, fun _ ⟨t, _, hy⟩ ↦ hy ▸ sqrt_mul_one_sub_le_half t⟩ hmem)

/-- Counterexample rational-response family `r(x) = (α₁ x + x^2) / (1 + x^2)`. -/
noncomputable def counterexResponse (α₁ x : ℝ) : ℝ := (α₁ * x + x ^ 2) / (1 + x ^ 2)

/-- Definitional expansion of `Real.counterexResponse`. -/
theorem counterexResponse_def (α₁ x : ℝ) :
    counterexResponse α₁ x = (α₁ * x + x ^ 2) / (1 + x ^ 2) := rfl

/-- Representation of `Real.counterexResponse α₁` as a degree-2 `rationalResponse` (violating
`α i ≤ β i` at `i = 1` whenever `α₁ > 0`). -/
theorem counterexResponse_eq_rationalResponse (α₁ : ℝ) :
    ∃ α β : Fin 3 → ℝ, (∀ i, 0 ≤ β i) ∧ (∃ i, β i ≠ 0) ∧
      ∀ x, counterexResponse α₁ x = rationalResponse α β x := by
  let α : Fin 3 → ℝ := ![0, α₁, 1]
  let β : Fin 3 → ℝ := ![1, 0, 1]
  refine ⟨α, β, fun i ↦ by fin_cases i <;> norm_num [β], ⟨0, by simp [β]⟩, fun x ↦ ?_⟩
  rw [counterexResponse_def, rationalResponse_def, eval_polyOfCoeffs, eval_polyOfCoeffs,
    Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [α, β]; norm_num

/-- Explicit semi-log derivative formula
`x * r'(x) = (-α₁ * x ^ 3 + 2 * x ^ 2 + α₁ * x) / (x ^ 2 + 1) ^ 2`
for `Real.counterexResponse α₁`. -/
theorem semiLogDeriv_counterexResponse (α₁ x : ℝ) :
    semiLogDeriv (counterexResponse α₁) x =
      (-α₁ * x ^ 3 + 2 * x ^ 2 + α₁ * x) / (x ^ 2 + 1) ^ 2 := by
  have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun y : ℝ ↦ α₁ * y + y ^ 2) (α₁ + 2 * x) x := by
    simpa using ((hasDerivAt_const x α₁).fun_mul (hasDerivAt_id x)).fun_add (hasDerivAt_pow 2 x)
  have hden_d : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
  have hq : HasDerivAt (counterexResponse α₁)
      (((α₁ + 2 * x) * (1 + x ^ 2) - (α₁ * x + x ^ 2) * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
    HasDerivAt.fun_div hnum hden_d hden
  rw [semiLogDeriv_def, hq.deriv]; ring

/-- Value of `semiLogDeriv (counterexResponse α₁)` at `x = 1 / 2`. -/
theorem semiLogDeriv_counterexResponse_half (α₁ : ℝ) :
    semiLogDeriv (counterexResponse α₁) (1 / 2) = (6 * α₁ + 8) / 25 := by
  rw [semiLogDeriv_counterexResponse]; ring

private lemma abs_semiLogDeriv_counterexResponse_le (α₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    |semiLogDeriv (counterexResponse α₁) x| ≤ 2 * |α₁| + 2 := by
  rw [semiLogDeriv_counterexResponse, abs_div]
  have hden_pos : 0 < (x ^ 2 + 1) ^ 2 := by positivity
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hx_le : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hx2_le : x ^ 2 ≤ x ^ 2 + 1 := by linarith
  have hx3_le : x ^ 3 ≤ (x ^ 2 + 1) ^ 2 := by
    have : x ^ 3 = x * x ^ 2 := by ring
    rw [this]; exact (mul_le_mul hx_le hx2_le (sq_nonneg x) (by positivity)).trans_eq (by ring)
  have hx_sq_le : x ≤ (x ^ 2 + 1) ^ 2 := hx_le.trans (by nlinarith [sq_nonneg x])
  have hx2_sq_le : x ^ 2 ≤ (x ^ 2 + 1) ^ 2 := hx2_le.trans (by nlinarith [sq_nonneg x])
  have htri : |-α₁ * x ^ 3 + 2 * x ^ 2 + α₁ * x| ≤
      |-α₁ * x ^ 3| + |2 * x ^ 2| + |α₁ * x| :=
    (abs_add_le (-α₁ * x ^ 3 + 2 * x ^ 2) (α₁ * x)).trans
      (add_le_add (abs_add_le (-α₁ * x ^ 3) (2 * x ^ 2)) le_rfl)
  have h1 : |-α₁ * x ^ 3| = |α₁| * x ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_pos (pow_pos hx 3)]
  have h2 : |2 * x ^ 2| = 2 * x ^ 2 := abs_of_nonneg (by positivity)
  have h3 : |α₁ * x| = |α₁| * x := by rw [abs_mul, abs_of_pos hx]
  nlinarith [abs_nonneg α₁]

/-- Boundedness above of `|semiLogDeriv (counterexResponse α₁) x|` on `(0, ∞)`. -/
theorem bddAbove_abs_semiLogDeriv_counterexResponse (α₁ : ℝ) :
    BddAbove ((fun x ↦ |semiLogDeriv (counterexResponse α₁) x|) '' Set.Ioi 0) :=
  ⟨2 * |α₁| + 2, fun _ ⟨_, hx, hy⟩ ↦ hy ▸ abs_semiLogDeriv_counterexResponse_le α₁ hx⟩

/-- Boundedness above of `semiLogDeriv (counterexResponse α₁) x` on `(0, ∞)`. -/
theorem bddAbove_semiLogDeriv_counterexResponse (α₁ : ℝ) :
    BddAbove (semiLogDeriv (counterexResponse α₁) '' Set.Ioi 0) :=
  ⟨2 * |α₁| + 2, fun _ ⟨_, hx, hy⟩ ↦
    hy ▸ (le_abs_self _).trans (abs_semiLogDeriv_counterexResponse_le α₁ hx)⟩

/-- Lower bound `(6 * α₁ + 8) / 25 ≤ posSharpness (counterexResponse α₁)` from evaluating
at `x = 1 / 2`. -/
theorem posSharpness_counterexResponse_ge_half (α₁ : ℝ) :
    (6 * α₁ + 8) / 25 ≤ posSharpness (counterexResponse α₁) :=
  le_posSharpness (bddAbove_semiLogDeriv_counterexResponse α₁) (by norm_num : (0 : ℝ) < 1 / 2)
    (semiLogDeriv_counterexResponse_half α₁).ge

/-- Lower bound `|(6 * α₁ + 8) / 25| ≤ absSharpness (counterexResponse α₁)` from evaluating
at `x = 1 / 2`. -/
theorem absSharpness_counterexResponse_ge_half (α₁ : ℝ) :
    |(6 * α₁ + 8) / 25| ≤ absSharpness (counterexResponse α₁) :=
  le_absSharpness (bddAbove_abs_semiLogDeriv_counterexResponse α₁) (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [semiLogDeriv_counterexResponse_half])

private lemma tendsto_counterex_half_atTop :
    Tendsto (fun α₁ : ℝ ↦ (6 * α₁ + 8) / 25) atTop atTop := by
  rw [show (fun α₁ : ℝ ↦ (6 * α₁ + 8) / 25) = fun α₁ ↦ (6 / 25 : ℝ) * α₁ + 8 / 25 from by
    ext α₁; ring]
  exact (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6 / 25)).atTop_add
    tendsto_const_nhds

/-- Divergence `posSharpness (counterexResponse α₁) → ∞` as `α₁ → ∞`, showing that the
coefficient hypothesis `α i ≤ β i` cannot be omitted from the universal Hopfield barrier. -/
theorem tendsto_posSharpness_counterexResponse_atTop :
    Tendsto (fun α₁ : ℝ ↦ posSharpness (counterexResponse α₁)) atTop atTop :=
  tendsto_atTop_mono posSharpness_counterexResponse_ge_half tendsto_counterex_half_atTop

/-- Divergence `absSharpness (counterexResponse α₁) → ∞` as `α₁ → ∞`, showing that the
coefficient hypothesis `α i ≤ β i` cannot be omitted from the universal Hopfield barrier. -/
theorem tendsto_absSharpness_counterexResponse_atTop :
    Tendsto (fun α₁ : ℝ ↦ absSharpness (counterexResponse α₁)) atTop atTop :=
  tendsto_atTop_mono
    (fun α₁ ↦ (le_abs_self _).trans (absSharpness_counterexResponse_ge_half α₁))
    tendsto_counterex_half_atTop

/-- Counterexample witness at `α₁ = 2` whose positive sharpness strictly exceeds the degree-2
Hopfield barrier `1 / 2`. -/
theorem posSharpness_counterexResponse_two_gt_half :
    (1 / 2 : ℝ) < posSharpness (counterexResponse 2) := by
  have h := posSharpness_counterexResponse_ge_half 2; norm_num at h; linarith

/-- Counterexample witness at `α₁ = 2` whose absolute sharpness strictly exceeds the degree-2
Hopfield barrier `1 / 2`. -/
theorem absSharpness_counterexResponse_two_gt_half :
    (1 / 2 : ℝ) < absSharpness (counterexResponse 2) := by
  have h := absSharpness_counterexResponse_ge_half 2; norm_num at h; linarith

/-- Vertical normalization
`u(x) = (r(x) - m_{\alpha/\beta}) / (M_{\alpha/\beta} - m_{\alpha/\beta})`. -/
noncomputable def verticalNorm {n : ℕ} (α β : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  (rationalResponse α β x - coeffRatioMin α β) / (coeffRatioMax α β - coeffRatioMin α β)

/-- Definitional expansion of `Real.verticalNorm`. -/
theorem verticalNorm_def {n : ℕ} (α β : Fin (n + 1) → ℝ) (x : ℝ) :
    verticalNorm α β x =
      (rationalResponse α β x - coeffRatioMin α β) /
        (coeffRatioMax α β - coeffRatioMin α β) := rfl

/-- When `r = rationalResponse α β` is non-constant (`m_{\alpha/\beta} < M_{\alpha/\beta}`),
`verticalNorm α β` coincides on `(0, ∞)` with a `rationalResponse α' β'` satisfying
`0 ≤ α' i ≤ β' i` and `∃ i, β' i ≠ 0`. -/
theorem verticalNorm_eq_rationalResponse {n : ℕ} (α β : Fin (n + 1) → ℝ)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_ne : ∃ i, β i ≠ 0) (hαβ : ∀ i, β i = 0 → α i = 0)
    (hmM : coeffRatioMin α β < coeffRatioMax α β) :
    ∃ α' β' : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ α' i) ∧ (∀ i, α' i ≤ β' i) ∧ (∃ i, β' i ≠ 0) ∧
        ∀ x > 0, verticalNorm α β x = rationalResponse α' β' x := by
  let α' : Fin (n + 1) → ℝ := fun i ↦ α i - coeffRatioMin α β * β i
  let β' : Fin (n + 1) → ℝ := fun i ↦ (coeffRatioMax α β - coeffRatioMin α β) * β i
  have hmM_pos : 0 < coeffRatioMax α β - coeffRatioMin α β := sub_pos.mpr hmM
  refine ⟨α', β', fun i ↦ ?_, fun i ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hi : β i = 0
    · simp [α', hi, hαβ i hi]
    · exact sub_nonneg.mpr ((le_div_iff₀ (lt_of_le_of_ne (hβ_nn i) (Ne.symm hi))).1
        (coeffRatioMin_le hi))
  · by_cases hi : β i = 0
    · simp [α', β', hi, hαβ i hi]
    · have hM : α i ≤ coeffRatioMax α β * β i :=
        (div_le_iff₀ (lt_of_le_of_ne (hβ_nn i) (Ne.symm hi))).1 (le_coeffRatioMax hi)
      dsimp [α', β']; linarith
  · obtain ⟨i₀, hi₀⟩ := hβ_ne; exact ⟨i₀, mul_ne_zero hmM_pos.ne' hi₀⟩
  · have hD : (polyOfCoeffs β).eval x ≠ 0 := (eval_polyOfCoeffs_pos_of_pos hβ_nn hβ_ne hx).ne'
    have hA' : (polyOfCoeffs α').eval x =
        (polyOfCoeffs α).eval x - coeffRatioMin α β * (polyOfCoeffs β).eval x := by
      simp only [eval_polyOfCoeffs, α', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        mul_assoc]
    have hB' : (polyOfCoeffs β').eval x =
        (coeffRatioMax α β - coeffRatioMin α β) * (polyOfCoeffs β).eval x := by
      simp only [eval_polyOfCoeffs, β', mul_assoc, ← Finset.mul_sum]
    rw [verticalNorm_def, rationalResponse_def, rationalResponse_def, hA', hB']
    field_simp [hD, hmM_pos.ne']

/-- Semi-log derivative scaling `semiLogDeriv (verticalNorm α β) x =
semiLogDeriv (rationalResponse α β) x / (coeffRatioMax α β - coeffRatioMin α β)`. -/
theorem semiLogDeriv_verticalNorm {n : ℕ} (α β : Fin (n + 1) → ℝ) (x : ℝ) :
    semiLogDeriv (verticalNorm α β) x =
      semiLogDeriv (rationalResponse α β) x / (coeffRatioMax α β - coeffRatioMin α β) := by
  have hfn : verticalNorm α β = fun y ↦ (1 / (coeffRatioMax α β - coeffRatioMin α β)) *
      (rationalResponse α β y - coeffRatioMin α β) := by
    ext y; rw [verticalNorm_def]; ring
  rw [hfn, semiLogDeriv_const_mul, semiLogDeriv_def, semiLogDeriv_def, deriv_sub_const]; ring

end RemarksAndExamples

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness: the degree-4 Hill function `H_{1/10, 4}(x) = x^4 / ((1/10)^4 + x^4)`
has a rational representation satisfying `0 ≤ α i ≤ β i` and attains `posSharpness = 1`. -/
theorem posSharpness_hillFunction_one_tenth_four :
    (∃ α β : Fin 5 → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ β i) ∧ (∃ i, β i ≠ 0) ∧
        ∀ x, hillFunction (1 / 10) 4 x = rationalResponse α β x) ∧
      posSharpness (hillFunction (1 / 10) 4) = 1 := by
  refine ⟨hillFunction_eq_rationalResponse (by norm_num) (by norm_num), ?_⟩
  rw [posSharpness_hillFunction (by norm_num : (0 : ℝ) < 1 / 10) 4]; norm_num

/-- Non-vacuity witness: the degree-4 rational response
`r(x) = (x + 2 * x^4) / (1 + 2 * x + x^2 + x^3 + 2 * x^4)` satisfies `0 ≤ α i ≤ β i`
and `∃ i, β i ≠ 0`, is nontrivial (`18 / 49 ≤ absSharpness r`), and strictly obeys
`absSharpness r < 1`. -/
theorem exists_strict_nonHill_degFour_rationalResponse :
    ∃ α β : Fin 5 → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ β i) ∧ (∃ i, β i ≠ 0) ∧
      (∀ x, rationalResponse α β x =
        (x + 2 * x ^ 4) / (1 + 2 * x + x ^ 2 + x ^ 3 + 2 * x ^ 4)) ∧
      (18 / 49 : ℝ) ≤ absSharpness (rationalResponse α β) ∧
      absSharpness (rationalResponse α β) < 1 := by
  let α : Fin 5 → ℝ := ![0, 1, 0, 0, 2]
  let β : Fin 5 → ℝ := ![1, 2, 1, 1, 2]
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hα_le : ∀ i, α i ≤ β i := fun i ↦ by fin_cases i <;> norm_num [α, β]
  have hβ_ne : ∃ i, β i ≠ 0 := ⟨0, by simp [β]⟩
  obtain ⟨hβ_nn, hαβ⟩ := nonneg_and_imp_zero_of_le hα_nn hα_le
  have hr_eq : ∀ x, rationalResponse α β x =
      (x + 2 * x ^ 4) / (1 + 2 * x + x ^ 2 + x ^ 3 + 2 * x ^ 4) := fun x ↦ by
    rw [rationalResponse_def, eval_polyOfCoeffs, eval_polyOfCoeffs,
      Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [α, β]; norm_num
  have hsemi1 : semiLogDeriv (rationalResponse α β) 1 = 18 / 49 := by
    rw [semiLogDeriv_rationalResponse_eq_of_pos α β hβ_nn hβ_ne zero_lt_one,
      eval_polyOfCoeffs, eval_polyOfCoeffs,
      Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [α, β]; norm_num
  have hlow : (18 / 49 : ℝ) ≤ absSharpness (rationalResponse α β) :=
    le_absSharpness (bddAbove_abs_semiLogDeriv_rationalResponse α β hβ_nn hβ_ne hαβ) zero_lt_one
      (by rw [hsemi1, abs_of_nonneg (by norm_num)])
  have hle1 : absSharpness (rationalResponse α β) ≤ 1 := by
    simpa using absSharpness_rationalResponse_le α β hα_nn hα_le hβ_ne
  refine ⟨α, β, hα_nn, hα_le, hβ_ne, hr_eq, hlow, lt_of_le_of_ne hle1 fun heq ↦ ?_⟩
  obtain ⟨x, hx, hxeq⟩ :=
    exists_abs_semiLogDeriv_eq_absSharpness_of_pos hβ_nn hβ_ne hαβ (by linarith)
  rw [heq] at hxeq
  have hm0 : coeffRatioMin α β = 0 := le_antisymm
    ((coeffRatioMin_le (by simp [β] : β 0 ≠ 0)).trans (by simp [α, β]))
    (coeffRatioMin_nonneg_of_nonneg hα_nn hβ_nn)
  have hM1 : coeffRatioMax α β = 1 := le_antisymm
    (coeffRatioMax_le_one_of_le hβ_nn hα_le)
    ((by simp [α, β] : (1 : ℝ) = α 4 / β 4).trans_le (le_coeffRatioMax (by simp [β] : β 4 ≠ 0)))
  have hnc : ¬ (∃ c : ℝ, ∀ y > 0, rationalResponse α β y = c) :=
    (coeffRatioMin_eq_coeffRatioMax_iff α β hβ_nn hβ_ne hαβ).not.mp (by rw [hm0, hM1]; norm_num)
  have hxeq' : |semiLogDeriv (rationalResponse α β) x| =
      (coeffRatioMax α β - coeffRatioMin α β) * (4 : ℝ) / 4 := by
    rw [hxeq, hM1, hm0]; norm_num
  obtain ⟨hβ_mid, _, _⟩ := (exists_abs_semiLogDeriv_rationalResponse_eq_iff_of_not_const
    α β hβ_nn hβ_ne hαβ hnc).mp ⟨x, hx, hxeq'⟩
  have hβ1 := hβ_mid 1 (by decide) (by decide)
  simp [β] at hβ1

end NonVacuityWitnesses

end Papers.arxiv_2606_11426
