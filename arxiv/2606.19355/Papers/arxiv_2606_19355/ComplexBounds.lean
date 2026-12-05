module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of
Polynomials", arXiv:2606.19355v1, https://arxiv.org/abs/2606.19355v1. Original paper copyright (c)
2026 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound

import Mathlib.Tactic.Positivity

/-!
# Classical Cauchy and Montel Bounds for Complex Polynomials

Formalization of Section 1 of K. Mahesh Krishna, *Noncommutative Cauchy Bound and Noncommutative
Montel Bound for Roots of Polynomials* (`CAUCHY.tex`, `arXiv:2606.19355v1`), covering the six
classical root bounds over `ℂ[X]`:

* Theorem 1.1 (`Papers.arxiv_2606_19355.Complex.norm_lt_one_add_sup_of_monic_isRoot`): Cauchy upper
  bound for monic complex polynomials.
* Corollary 1.2 (`Papers.arxiv_2606_19355.Complex.norm_lt_one_add_sup_div_of_isRoot`): Cauchy upper
  bound for general nonzero-leading-coefficient complex polynomials, with both equivalent
  right-hand forms.
* Theorem 1.3 (`Papers.arxiv_2606_19355.Complex.cauchy_lower_bound_of_isRoot`): Cauchy lower bound
  when `a_0 ≠ 0` (generalizing Theorem 1.3 by omitting unused `a_n ≠ 0`), with all three equivalent
  right-hand expressions.
* Theorem 1.4 (`Papers.arxiv_2606_19355.Complex.norm_le_max_one_sum_of_monic_isRoot`): Montel upper
  bound for monic complex polynomials.
* Corollary 1.5 (`Papers.arxiv_2606_19355.Complex.norm_le_max_one_sum_div_of_isRoot`): Montel upper
  bound for general nonzero-leading-coefficient complex polynomials, with both equivalent
  right-hand forms.
* Theorem 1.6 (`Papers.arxiv_2606_19355.Complex.montel_lower_bound_of_isRoot`): Montel lower bound
  when `a_0 ≠ 0` (generalizing Theorem 1.6 by omitting unused `a_n ≠ 0`), with all three equivalent
  right-hand expressions.

## Main declarations

* `Papers.arxiv_2606_19355.Complex.norm_lt_one_add_sup_of_monic_isRoot`
* `Papers.arxiv_2606_19355.Complex.norm_lt_one_add_sup_div_of_isRoot`
* `Papers.arxiv_2606_19355.Complex.cauchy_lower_bound_of_isRoot`
* `Papers.arxiv_2606_19355.Complex.norm_le_max_one_sum_of_monic_isRoot`
* `Papers.arxiv_2606_19355.Complex.norm_le_max_one_sum_div_of_isRoot`
* `Papers.arxiv_2606_19355.Complex.montel_lower_bound_of_isRoot`

## Source correspondence

* `CAUCHY.tex` (`arXiv:2606.19355v1`), Section 1 (Theorems 1.1, 1.3, 1.4, 1.6; Corollaries 1.2,
  1.5).
-/

@[expose] public section

namespace Papers.arxiv_2606_19355

namespace Complex

open Finset Polynomial

open scoped NNReal

section Auxiliary

private lemma eval_eq_zero_of_isRoot_reverse {n : ℕ} (a : ℕ → ℂ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    ∑ j ∈ range (n + 1), a (n - j) * z⁻¹ ^ j = 0 := by
  have hmul : z⁻¹ ^ n * ∑ j ∈ range (n + 1), a j * z ^ j =
      ∑ j ∈ range (n + 1), a (n - j) * z⁻¹ ^ j := by
    rw [mul_sum, ← sum_range_reflect (fun j ↦ z⁻¹ ^ n * (a j * z ^ j)) (n + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j from by omega]
    calc
      z⁻¹ ^ n * (a (n - j) * z ^ (n - j)) = a (n - j) * (z⁻¹ ^ n * z ^ (n - j)) := by ring
      _ = a (n - j) * (z⁻¹ ^ (j + (n - j)) * z ^ (n - j)) := by rw [Nat.add_sub_cancel' hjn]
      _ = a (n - j) * (z⁻¹ ^ j * (z⁻¹ ^ (n - j) * z ^ (n - j))) := by rw [pow_add]; ring
      _ = a (n - j) * (z⁻¹ ^ j * 1) := by
        rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
      _ = a (n - j) * z⁻¹ ^ j := by rw [mul_one]
  simpa [hz] using hmul.symm

private lemma div_sup_range_nnnorm {n : ℕ} (f : ℕ → ℂ) (c : ℂ) :
    (((range n).sup fun j ↦ ‖f j / c‖₊ : ℝ≥0) : ℝ) =
      (((range n).sup fun j ↦ ‖f j‖₊ : ℝ≥0) : ℝ) / ‖c‖ := by
  by_cases hc : c = 0
  · subst hc
    have hsup : (range n).sup (fun j ↦ ‖f j / (0 : ℂ)‖₊) = 0 := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) bot_le
      simp
    rw [hsup, NNReal.coe_zero, norm_zero, div_zero]
  · have hdiv : (range n).sup (fun j ↦ ‖f j / c‖₊) =
        ((range n).sup fun j ↦ ‖f j‖₊) / ‖c‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun j hj ↦ ?_
        rw [nnNorm_div]
        have hle : ‖f j‖₊ ≤ (range n).sup fun k ↦ ‖f k‖₊ := Finset.le_sup (f := fun k ↦ ‖f k‖₊) hj
        exact div_le_div_of_nonneg_right hle (by positivity)
      · rw [div_le_iff₀ (nnNorm_pos.mpr hc)]
        refine Finset.sup_le fun j hj ↦ ?_
        have hle : ‖f j / c‖₊ ≤ (range n).sup (fun k ↦ ‖f k / c‖₊) :=
          Finset.le_sup (f := fun k ↦ ‖f k / c‖₊) hj
        rw [nnNorm_div, div_le_iff₀ (nnNorm_pos.mpr hc)] at hle
        exact hle
    rw [hdiv, NNReal.coe_div, coe_nnNorm]

private lemma root_ne_zero_of_const_ne_zero {n : ℕ} (a : ℕ → ℂ) (ha0 : a 0 ≠ 0) {z : ℂ}
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) : z ≠ 0 := by
  intro h0
  subst h0
  rcases eq_or_ne n 0 with rfl | hn
  · rw [range_one, sum_singleton, pow_zero, mul_one] at hz
    exact ha0 hz
  · rw [sum_range_succ'] at hz
    have hsum : ∑ x ∈ range n, a (x + 1) * (0 : ℂ) ^ (x + 1) = 0 :=
      sum_eq_zero fun x _ ↦ by simp [zero_pow (Nat.succ_ne_zero x)]
    rw [hsum, zero_add, pow_zero, mul_one] at hz
    exact ha0 hz

private lemma sum_div_eq_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    (∑ j ∈ s, f j) / c = ∑ j ∈ s, f j / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

private lemma monic_reverse_of_root {n : ℕ} (a : ℕ → ℂ) (ha0 : a 0 ≠ 0) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    (∑ j ∈ range n, (a (n - j) / a 0) * z⁻¹ ^ j) + z⁻¹ ^ n = 0 := by
  have hrev := eval_eq_zero_of_isRoot_reverse a hz0 hz
  rw [sum_range_succ, Nat.sub_self] at hrev
  have hdiv := congrArg (· / a 0) hrev
  simp only [zero_div, add_div] at hdiv
  rw [sum_div_eq_sum_div, mul_div_right_comm, div_self ha0, one_mul] at hdiv
  convert hdiv using 2
  refine sum_congr rfl fun j _ ↦ ?_
  ring

private lemma monic_normalized_of_root {n : ℕ} (a : ℕ → ℂ) (han : a n ≠ 0) {z : ℂ}
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    (∑ j ∈ range n, (a j / a n) * z ^ j) + z ^ n = 0 := by
  rw [sum_range_succ] at hz
  have hdiv := congrArg (· / a n) hz
  simp only [zero_div, add_div] at hdiv
  rw [sum_div_eq_sum_div, mul_div_right_comm, div_self han, one_mul] at hdiv
  convert hdiv using 2
  refine sum_congr rfl fun j _ ↦ ?_
  ring

end Auxiliary

section CauchyBounds

/-- **Cauchy upper bound (monic case, Theorem 1.1).**
If `p(z) = a₀ + a₁ z + ⋯ + a_{n-1} z^{n-1} + z^n ∈ ℂ[z]` and `p(z) = 0`, then
`‖z‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_j‖`. -/
theorem norm_lt_one_add_sup_of_monic_isRoot {n : ℕ} (a : ℕ → ℂ) {z : ℂ}
    (hz : (∑ j ∈ range n, a j * z ^ j) + z ^ n = 0) :
    ‖z‖ < 1 + (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  let p : ℂ[X] := (∑ j ∈ range n, C (a j) * X ^ j) + X ^ n
  have hcoeff : ∀ k : ℕ, p.coeff k =
      (if k < n then a k else 0) + (if k = n then 1 else 0) := by
    intro k
    simp only [p, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
    congr 1
    · by_cases hk : k < n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [hjk.symm]
        · intro hk_not
          exact absurd (mem_range.mpr hk) hk_not
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        refine sum_eq_zero fun j hj ↦ ?_
        have hjk : k ≠ j := fun h ↦ hk (h ▸ mem_range.mp hj)
        simp [hjk]
  have hdeg_le : p.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp [hcoeff k, show ¬ k < n by omega, show k ≠ n by omega]
  have hcoeff_n : p.coeff n = 1 := by simp [hcoeff n]
  have hp_ne : p ≠ 0 := by
    intro hp0
    have := congrArg (fun q : ℂ[X] ↦ q.coeff n) hp0
    simp [hcoeff_n] at this
  have hnatDeg : p.natDegree = n :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by simp [hcoeff_n]))
  have hlc : p.leadingCoeff = 1 := by rw [leadingCoeff, hnatDeg, hcoeff_n]
  have hroot : p.IsRoot z := by
    rw [IsRoot.def]
    simpa [p, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using hz
  have hcb := hroot.norm_lt_cauchyBound hp_ne
  have hcb_eq : p.cauchyBound = ((range n).sup fun j ↦ ‖a j‖₊) + 1 := by
    rw [cauchyBound, hnatDeg, hlc, nnNorm_one, div_one]
    congr 1
    refine Finset.sup_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := mem_range.mp hj
    simp [hcoeff j, hj_lt, hj_lt.ne]
  rw [hcb_eq] at hcb
  have hreal : (‖z‖₊ : ℝ) < ↑(((range n).sup fun j ↦ ‖a j‖₊) + 1) := NNReal.coe_lt_coe.mpr hcb
  simpa [add_comm] using hreal

/-- **Cauchy upper bound (general leading coefficient, Corollary 1.2).**
If `p(z) = a₀ + a₁ z + ⋯ + a_n z^n ∈ ℂ[z]` with `a_n ≠ 0` and `p(z) = 0`, then
`‖z‖ < 1 + max_{0 ≤ j ≤ n-1} ‖a_j / a_n‖ = 1 + (max_{0 ≤ j ≤ n-1} ‖a_j‖) / ‖a_n‖`. -/
theorem norm_lt_one_add_sup_div_of_isRoot {n : ℕ} (a : ℕ → ℂ) (han : a n ≠ 0) {z : ℂ}
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    ‖z‖ < 1 + (((range n).sup fun j ↦ ‖a j / a n‖₊ : ℝ≥0) : ℝ) ∧
      1 + (((range n).sup fun j ↦ ‖a j / a n‖₊ : ℝ≥0) : ℝ) =
        1 + (1 / ‖a n‖) * (((range n).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  have hmonic := monic_normalized_of_root a han hz
  refine ⟨norm_lt_one_add_sup_of_monic_isRoot (fun j ↦ a j / a n) hmonic, ?_⟩
  rw [div_sup_range_nnnorm, one_div, inv_mul_eq_div]

/-- **Cauchy lower bound (Theorem 1.3).**
If `p(z) = a₀ + a₁ z + ⋯ + a_n z^n ∈ ℂ[z]` with `a₀ ≠ 0` and `p(z) = 0` (generalizing Theorem 1.3
by omitting the unused hypothesis `a_n ≠ 0`), then
`‖z‖ > 1 / (1 + max_{1 ≤ j ≤ n} ‖a_j / a₀‖)`, together with the equalities with
`1 / (1 + (max_{1 ≤ j ≤ n} ‖a_j‖) / ‖a₀‖)` and `‖a₀‖ / (‖a₀‖ + max_{1 ≤ j ≤ n} ‖a_j‖)`. -/
theorem cauchy_lower_bound_of_isRoot {n : ℕ} (a : ℕ → ℂ) (ha0 : a 0 ≠ 0)
    {z : ℂ} (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j / a 0‖₊ : ℝ≥0) : ℝ)) < ‖z‖ ∧
      1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j / a 0‖₊ : ℝ≥0) : ℝ)) =
        1 / (1 + (1 / ‖a 0‖) * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) ∧
      1 / (1 + (1 / ‖a 0‖) * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) =
        ‖a 0‖ / (‖a 0‖ + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) := by
  have hz0 : z ≠ 0 := root_ne_zero_of_const_ne_zero a ha0 hz
  have hp_rev := monic_reverse_of_root a ha0 hz0 hz
  have hup := norm_lt_one_add_sup_of_monic_isRoot (fun j ↦ a (n - j) / a 0) hp_rev
  have hsup_eq : (((range n).sup fun j ↦ ‖a (n - j) / a 0‖₊ : ℝ≥0) : ℝ) =
      (((Ico 1 (n + 1)).sup fun j ↦ ‖a j / a 0‖₊ : ℝ≥0) : ℝ) := by
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      exact Finset.le_sup (f := fun k ↦ ‖a k / a 0‖₊) (mem_Ico.mpr ⟨by omega, by omega⟩)
    · refine Finset.sup_le fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := mem_Ico.mp hk
      have hmem : n - k ∈ range n := mem_range.mpr (by omega)
      have hkn_sub : n - (n - k) = k := by omega
      simpa [hkn_sub] using Finset.le_sup (f := fun j ↦ ‖a (n - j) / a 0‖₊) hmem
  have hsup_a_eq : (((range n).sup fun j ↦ ‖a (n - j)‖₊ : ℝ≥0) : ℝ) =
      (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      exact Finset.le_sup (f := fun k ↦ ‖a k‖₊) (mem_Ico.mpr ⟨by omega, by omega⟩)
    · refine Finset.sup_le fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := mem_Ico.mp hk
      have hmem : n - k ∈ range n := mem_range.mpr (by omega)
      have hkn_sub : n - (n - k) = k := by omega
      simpa [hkn_sub] using Finset.le_sup (f := fun j ↦ ‖a (n - j)‖₊) hmem
  rw [hsup_eq, norm_inv] at hup
  have hpos_z : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hinv_lt : 1 / (1 + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j / a 0‖₊ : ℝ≥0) : ℝ)) < ‖z‖ := by
    rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hpos_z, one_div]
    exact hup
  have heq1 : (((Ico 1 (n + 1)).sup fun j ↦ ‖a j / a 0‖₊ : ℝ≥0) : ℝ) =
      (1 / ‖a 0‖) * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
    rw [← hsup_eq, ← hsup_a_eq, div_sup_range_nnnorm, one_div, inv_mul_eq_div]
  have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0
  have heq2 : 1 / (1 + (1 / ‖a 0‖) * (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) =
      ‖a 0‖ / (‖a 0‖ + (((Ico 1 (n + 1)).sup fun j ↦ ‖a j‖₊ : ℝ≥0) : ℝ)) := by
    field_simp [ha0_pos.ne']
  exact ⟨hinv_lt, by rw [heq1], heq2⟩

end CauchyBounds

section MontelBounds

/-- **Montel upper bound (monic case, Theorem 1.4).**
If `p(z) = a₀ + a₁ z + ⋯ + a_{n-1} z^{n-1} + z^n ∈ ℂ[z]` and `p(z) = 0`, then
`‖z‖ ≤ max 1 (∑ j ∈ range n, ‖a_j‖)`. -/
theorem norm_le_max_one_sum_of_monic_isRoot {n : ℕ} (a : ℕ → ℂ) {z : ℂ}
    (hz : (∑ j ∈ range n, a j * z ^ j) + z ^ n = 0) :
    ‖z‖ ≤ max 1 (∑ j ∈ range n, ‖a j‖) := by
  by_cases hz1 : ‖z‖ ≤ 1
  · exact hz1.trans (le_max_left _ _)
  have hz_gt : 1 < ‖z‖ := lt_of_not_ge hz1
  have hn : n ≠ 0 := by
    rintro rfl
    rw [range_zero, sum_empty, zero_add, pow_zero] at hz
    exact one_ne_zero hz
  have hzn_eq : z ^ n = -∑ j ∈ range n, a j * z ^ j := eq_neg_of_add_eq_zero_right hz
  have hbound : ‖z‖ ^ n ≤ ‖z‖ ^ (n - 1) * ∑ j ∈ range n, ‖a j‖ := by
    calc
      ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖∑ j ∈ range n, a j * z ^ j‖ := by rw [hzn_eq, norm_neg]
      _ ≤ ∑ j ∈ range n, ‖a j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ range n, ‖a j‖ * ‖z‖ ^ j := by
        refine sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ range n, ‖a j‖ * ‖z‖ ^ (n - 1) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ n - 1 := Nat.le_sub_one_of_lt (mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz_gt.le hj_le) (norm_nonneg _)
      _ = ‖z‖ ^ (n - 1) * ∑ j ∈ range n, ‖a j‖ := by rw [← sum_mul, mul_comm]
  have hpow_pos : 0 < ‖z‖ ^ (n - 1) := pow_pos (zero_lt_one.trans hz_gt) (n - 1)
  have hpow_eq : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)), pow_succ]
  rw [hpow_eq] at hbound
  exact (le_of_mul_le_mul_left hbound hpow_pos).trans (le_max_right _ _)

/-- **Montel upper bound (general leading coefficient, Corollary 1.5).**
If `p(z) = a₀ + a₁ z + ⋯ + a_n z^n ∈ ℂ[z]` with `a_n ≠ 0` and `p(z) = 0`, then
`‖z‖ ≤ max 1 (∑ j ∈ range n, ‖a_j / a_n‖) = max 1 ((1 / ‖a_n‖) * ∑ j ∈ range n, ‖a_j‖)`. -/
theorem norm_le_max_one_sum_div_of_isRoot {n : ℕ} (a : ℕ → ℂ) (han : a n ≠ 0) {z : ℂ}
    (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    ‖z‖ ≤ max 1 (∑ j ∈ range n, ‖a j / a n‖) ∧
      max 1 (∑ j ∈ range n, ‖a j / a n‖) =
        max 1 ((1 / ‖a n‖) * ∑ j ∈ range n, ‖a j‖) := by
  have hmonic := monic_normalized_of_root a han hz
  refine ⟨norm_le_max_one_sum_of_monic_isRoot (fun j ↦ a j / a n) hmonic, ?_⟩
  congr 1
  rw [one_div, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [norm_div, div_eq_inv_mul]

/-- **Montel lower bound (Theorem 1.6).**
If `p(z) = a₀ + a₁ z + ⋯ + a_n z^n ∈ ℂ[z]` with `a₀ ≠ 0` and `p(z) = 0` (generalizing Theorem 1.6
by omitting the unused hypothesis `a_n ≠ 0`), then
`‖z‖ ≥ 1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a_j / a₀‖)`, together with the equalities with
`1 / max 1 ((1 / ‖a₀‖) * ∑ j ∈ Ico 1 (n + 1), ‖a_j‖)` and
`‖a₀‖ / max ‖a₀‖ (∑ j ∈ Ico 1 (n + 1), ‖a_j‖)`. -/
theorem montel_lower_bound_of_isRoot {n : ℕ} (a : ℕ → ℂ) (ha0 : a 0 ≠ 0)
    {z : ℂ} (hz : ∑ j ∈ range (n + 1), a j * z ^ j = 0) :
    1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a j / a 0‖) ≤ ‖z‖ ∧
      1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a j / a 0‖) =
        1 / max 1 ((1 / ‖a 0‖) * ∑ j ∈ Ico 1 (n + 1), ‖a j‖) ∧
      1 / max 1 ((1 / ‖a 0‖) * ∑ j ∈ Ico 1 (n + 1), ‖a j‖) =
        ‖a 0‖ / max ‖a 0‖ (∑ j ∈ Ico 1 (n + 1), ‖a j‖) := by
  have hz0 : z ≠ 0 := root_ne_zero_of_const_ne_zero a ha0 hz
  have hrev := monic_reverse_of_root a ha0 hz0 hz
  have hup := norm_le_max_one_sum_of_monic_isRoot (fun j ↦ a (n - j) / a 0) hrev
  have hsum_eq : ∑ j ∈ range n, ‖a (n - j) / a 0‖ =
      ∑ j ∈ Ico 1 (n + 1), ‖a j / a 0‖ := by
    rw [← sum_range_reflect (fun j ↦ ‖a (n - j) / a 0‖) n]
    have hbij : ∑ j ∈ range n, ‖a (n - (n - 1 - j)) / a 0‖ =
        ∑ j ∈ range n, ‖a (j + 1) / a 0‖ := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      rw [show n - (n - 1 - j) = j + 1 from by omega]
    rw [hbij, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ ↦ by rw [add_comm]
  rw [hsum_eq, norm_inv] at hup
  have hpos_z : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hpos_max : 0 < max 1 (∑ j ∈ Ico 1 (n + 1), ‖a j / a 0‖) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv_le : 1 / max 1 (∑ j ∈ Ico 1 (n + 1), ‖a j / a 0‖) ≤ ‖z‖ := by
    rw [div_le_iff₀ hpos_max, ← div_le_iff₀' hpos_z, one_div]
    exact hup
  have heq1 : ∑ j ∈ Ico 1 (n + 1), ‖a j / a 0‖ =
      (1 / ‖a 0‖) * ∑ j ∈ Ico 1 (n + 1), ‖a j‖ := by
    rw [one_div, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [norm_div, div_eq_inv_mul]
  have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0
  have heq2 : 1 / max 1 ((1 / ‖a 0‖) * ∑ j ∈ Ico 1 (n + 1), ‖a j‖) =
      ‖a 0‖ / max ‖a 0‖ (∑ j ∈ Ico 1 (n + 1), ‖a j‖) := by
    have hmax_mul : ‖a 0‖ * max 1 ((1 / ‖a 0‖) * ∑ j ∈ Ico 1 (n + 1), ‖a j‖) =
        max ‖a 0‖ (∑ j ∈ Ico 1 (n + 1), ‖a j‖) := by
      rw [mul_max_of_nonneg _ _ ha0_pos.le, mul_one, ← mul_assoc,
        mul_one_div_cancel ha0_pos.ne', one_mul]
    rw [← hmax_mul, div_mul_cancel_left₀ ha0_pos.ne', one_div]
  exact ⟨hinv_le, by rw [heq1], heq2⟩

end MontelBounds

end Complex

end Papers.arxiv_2606_19355
