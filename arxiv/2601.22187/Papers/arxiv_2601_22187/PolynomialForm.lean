module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A root finding method with
   arbitrary order of convergence", arXiv:2601.22187 (v2), https://arxiv.org/abs/2601.22187.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2601_22187.Convergence

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Polynomial Expansion, Termination Criterion, and Worked Examples (Section 3)

Formalizes the polynomial representation, index-shifted iteration, termination criterion, low-order
explicit polynomials (`P ∈ {1, 2, 3, 4}`), and the two worked computational examples from
Section 3:

1. `baseFun_pow_eq_sum` and `fixedPointFun_eq_sum`: binomial expansion and term-by-term integration
   `F(x) = ∑_{k=0}^P c_k * x ^ (k * M + 1)`.
2. `fixedPointFun_eq_eval_fixedPointPoly`, `natDegree_fixedPointPoly`, `support_fixedPointPoly`,
   and `card_support_fixedPointPoly`: equivalence with `Polynomial.eval x (fixedPointPoly a M P)`
   of degree `P * M + 1` with `P + 1` nonzero terms.
3. `shiftedFixedPointSeq`, `exists_step_diff_lt`, and `exists_first_step_diff_lt`: index-shifted
   iteration `y_n = F(y_{n-1})` (`n ≥ 1`) and existence of a least index `n ≥ 1` satisfying
   `|x_n - x_{n-1}| < ε`.
4. `fixedPointFun_one`, `fixedPointFun_two`, `fixedPointFun_three`, `fixedPointFun_four`: explicit
   closed-form fixed-point polynomials for quadratic, cubic, quartic, and quintic convergence.
5. `example1_fixedPointFun`, `example1_step_one`, `example1_converges`,
   `example2_fixedPointFun`, `example2_converges`, `example2_german_converges`,
   `example2_million_digits`, `example2_german_million_digits`, and
   `example2_english_step_one_diff_gt`: explicit polynomial formulas, verified convergence,
   9-iteration `< 10 ^ (-1000000)` bounds (with stopping diff bounds) and step-1 check for
   `a = 10, M = 3, P = 1` (`x₀ = 2`) and `a = 2, M = 2, P = 3` (English `x₀ = 1.414213562373`
   and German `x₀ = 1.414213562373095`).

## Main declarations

- `Papers.arxiv_2601_22187.baseFun_pow_eq_sum`
- `Papers.arxiv_2601_22187.fixedPointFun_eq_sum`
- `Papers.arxiv_2601_22187.fixedPointFun_eq_eval_fixedPointPoly`
- `Papers.arxiv_2601_22187.polyCoeff_ne_zero`
- `Papers.arxiv_2601_22187.natDegree_fixedPointPoly`
- `Papers.arxiv_2601_22187.support_fixedPointPoly`
- `Papers.arxiv_2601_22187.card_support_fixedPointPoly`
- `Papers.arxiv_2601_22187.shiftedFixedPointSeq`
- `Papers.arxiv_2601_22187.exists_step_diff_lt`
- `Papers.arxiv_2601_22187.exists_first_step_diff_lt`
- `Papers.arxiv_2601_22187.fixedPointFun_one`
- `Papers.arxiv_2601_22187.fixedPointFun_two`
- `Papers.arxiv_2601_22187.fixedPointFun_three`
- `Papers.arxiv_2601_22187.fixedPointFun_four`
- `Papers.arxiv_2601_22187.fixedPointFun_one_source_counterexample`
- `Papers.arxiv_2601_22187.fixedPointFun_abstract_sum_counterexample`
- `Papers.arxiv_2601_22187.example1_converges`
- `Papers.arxiv_2601_22187.example2_converges`
- `Papers.arxiv_2601_22187.example2_german_converges`
- `Papers.arxiv_2601_22187.example2_million_digits`
- `Papers.arxiv_2601_22187.example2_german_million_digits`
- `Papers.arxiv_2601_22187.example2_english_step_one_diff_gt`

## Source correspondence

- `fp_rootfinding_by_integral.tex` (Section 3.1, Section 3.2,
  and Section 3.3 Examples 1 and 2, plus Abstract sum comparison).

## Formalization notes

- Abstract (`fp_rootfinding_by_integral.tex`, lines 38, 47, and 782):
  the displayed polynomial sum omits the normalization prefactor `∏_{ℓ=1}^P (1 + 1 / (ℓ * M))`
  (present in Section 3.2, lines 584 and 1299); formalized in `fixedPointFun_eq_sum` with
  counterexample `fixedPointFun_abstract_sum_counterexample` (see `README.md`).
- Section 3.1 (`fp_rootfinding_by_integral.tex`, lines 511 and 1232):
  for `P = 1`, the source displays `(1 + 1 / M) * (x - x^{M+1} / (a * M))` instead of
  `(1 + 1 / M) * (x - x^{M+1} / ((M + 1) * a))`; formalized in `fixedPointFun_one` with a
  concrete counterexample in `fixedPointFun_one_source_counterexample` (see `README.md`).
- Section 3.3 (`fp_rootfinding_by_integral.tex`, lines 690, 704, and
  708, `arXiv:2601.22187v2`): English Example 2 describes `x₀ = 1.414213562373` as 16 digits
  (lines 690 and 704, whereas German lines 1395 and 1408 use the 16-digit `1.414213562373095`) and
  reproduces the German step-1 difference `≈ 4.88 × 10⁻¹⁷` at line 708, whereas
  `x₀ = 1.414213562373` satisfies `|x₁ - x₀| > 10⁻¹⁴` (`example2_english_step_one_diff_gt`); both
  starting values reach `< 10⁻¹⁰⁰⁰⁰⁰⁰` error by step 9 (`example2_million_digits` and
  `example2_german_million_digits`).
-/

@[expose] public section

namespace Papers.arxiv_2601_22187

open scoped Topology Nat
open Finset Filter intervalIntegral Set

/-- Binomial expansion `(1 - t ^ M / a) ^ P = ∑_{k=0}^P ((-1)^k / a^k) * C(P, k) * t^(k * M)`. -/
theorem baseFun_pow_eq_sum (a : ℝ) (M P : ℕ) (t : ℝ) :
    baseFun a M t ^ P =
      ∑ k ∈ Finset.range (P + 1),
        ((-1 : ℝ) ^ k / a ^ k) * (Nat.choose P k : ℝ) * t ^ (k * M) := by
  rw [baseFun_def, sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : (-(t ^ M / a)) ^ k = ((-1 : ℝ) ^ k / a ^ k) * t ^ (k * M) := by
    rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul, mul_comm M k]
    ring
  rw [hneg, one_pow, mul_one]
  ring

private lemma integral_range_sum_pow (a : ℝ) (M P : ℕ) (x : ℝ) (N : ℕ) :
    (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ k / a ^ k) * (Nat.choose P k : ℝ) * t ^ (k * M)) =
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / a ^ k) * (Nat.choose P k : ℝ) *
          (x ^ (k * M + 1) / ((k * M + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add, ih, intervalIntegral.integral_const_mul, integral_pow]
    · simp
    · exact Continuous.intervalIntegrable (by fun_prop) 0 x
    · exact Continuous.intervalIntegrable (by fun_prop) 0 x

/-- Term-by-term definite integral of `(1 - t ^ M / a) ^ P` over `0..x`. -/
theorem integral_baseFun_pow_eq_sum (a : ℝ) (M P : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, baseFun a M t ^ P) =
      ∑ k ∈ Finset.range (P + 1),
        ((-1 : ℝ) ^ k / a ^ k) * (Nat.choose P k : ℝ) *
          (x ^ (k * M + 1) / ((k * M + 1 : ℕ) : ℝ)) := by
  simp_rw [baseFun_pow_eq_sum]
  exact integral_range_sum_pow a M P x (P + 1)

/-- Explicit monomial sum representation `F(x) = ∑_{k=0}^P c_k * x ^ (k * M + 1)`. -/
theorem fixedPointFun_eq_sum (a : ℝ) (M P : ℕ) (x : ℝ) :
    fixedPointFun a M P x =
      ∑ k ∈ Finset.range (P + 1), polyCoeff a M P k * x ^ (k * M + 1) := by
  rw [fixedPointFun_def, integral_baseFun_pow_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyCoeff_def]
  ring

/-- Counterexample on `a = 10 > 0`, `M = 3 ≥ 1`, `P = 1`, `x = 2` showing that omitting the
normalization prefactor `∏_{ℓ=1}^P (1 + 1 / (ℓ * M))` in the Abstract's sum formula yields
`8 / 5` rather than `fixedPointFun 10 3 1 2 = 32 / 15`. -/
theorem fixedPointFun_abstract_sum_counterexample :
    fixedPointFun 10 3 1 2 ≠
      ∑ k ∈ Finset.range (1 + 1),
        ((-1 : ℝ) ^ k / (10 : ℝ) ^ k) * (Nat.choose 1 k : ℝ) *
          ((2 : ℝ) ^ (k * 3 + 1) / ((k * 3 + 1 : ℕ) : ℝ)) := by
  rw [fixedPointFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [polyCoeff_def, normFactor_succ, normFactor_zero_right, Nat.choose_zero_right,
    Nat.choose_self]
  norm_num

private lemma eval_range_poly (a : ℝ) (M P : ℕ) (x : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, polyCoeff a M P k * x ^ (k * M + 1)) =
      Polynomial.eval x (∑ k ∈ Finset.range N,
        Polynomial.C (polyCoeff a M P k) * Polynomial.X ^ (k * M + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
    simp

/-- Evaluation of `fixedPointPoly a M P` at `x` equals `fixedPointFun a M P x`. -/
theorem fixedPointFun_eq_eval_fixedPointPoly (a : ℝ) (M P : ℕ) (x : ℝ) :
    fixedPointFun a M P x = Polynomial.eval x (fixedPointPoly a M P) := by
  rw [fixedPointFun_eq_sum, fixedPointPoly_def]
  exact eval_range_poly a M P x (P + 1)

/-- The leading coefficient `polyCoeff a M P P` is nonzero when `a ≠ 0` and `0 < M`. -/
lemma polyCoeff_top_ne_zero {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    polyCoeff a M P P ≠ 0 := by
  rw [polyCoeff_def, Nat.choose_self, Nat.cast_one, mul_one]
  have hnorm : normFactor M P ≠ 0 := normFactor_ne_zero hM P
  have hnum : (-1 : ℝ) ^ P / a ^ P ≠ 0 :=
    div_ne_zero (pow_ne_zero P (by norm_num : (-1 : ℝ) ≠ 0)) (pow_ne_zero P ha)
  have hden : ((P * M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact div_ne_zero (mul_ne_zero hnorm hnum) hden

/-- Every monomial coefficient `polyCoeff a M P k` (`k ≤ P`) is nonzero when `a ≠ 0` and
`0 < M`. -/
lemma polyCoeff_ne_zero {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) {P k : ℕ} (hk : k ≤ P) :
    polyCoeff a M P k ≠ 0 := by
  rw [polyCoeff_def]
  have hnorm : normFactor M P ≠ 0 := normFactor_ne_zero hM P
  have hnum : (-1 : ℝ) ^ k / a ^ k ≠ 0 :=
    div_ne_zero (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) (pow_ne_zero k ha)
  have hchoose : (Nat.choose P k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hden : ((k * M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hnorm hnum) hchoose) hden

private lemma coeff_range_poly_of_gt (c : ℕ → ℝ) (M N d : ℕ)
    (hd : ∀ k < N, k * M + 1 < d) :
    (∑ k ∈ Finset.range N,
      Polynomial.C (c k) * Polynomial.X ^ (k * M + 1)).coeff d = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    have hltN : N * M + 1 < d := hd N (Nat.lt_succ_self N)
    have hne : d ≠ N * M + 1 := by omega
    simp only [hne, ↓reduceIte, mul_zero, add_zero]
    exact ih (fun k hk ↦ hd k (Nat.lt_succ_of_lt hk))

/-- When `a ≠ 0` and `0 < M`, `fixedPointPoly a M P` has degree `P * M + 1`. -/
theorem natDegree_fixedPointPoly {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    (fixedPointPoly a M P).natDegree = P * M + 1 := by
  have hcoeff : (fixedPointPoly a M P).coeff (P * M + 1) = polyCoeff a M P P := by
    rw [fixedPointPoly_def, Finset.sum_range_succ, Polynomial.coeff_add,
      coeff_range_poly_of_gt (polyCoeff a M P) M P (P * M + 1)]
    · simp
    · intro k hk
      have hlt : k * M < P * M := Nat.mul_lt_mul_of_pos_right hk hM
      omega
  have htop_ne : (fixedPointPoly a M P).coeff (P * M + 1) ≠ 0 := by
    rw [hcoeff]
    exact polyCoeff_top_ne_zero ha hM P
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero htop_ne)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [fixedPointPoly_def]
  refine coeff_range_poly_of_gt (polyCoeff a M P) M (P + 1) d fun k hk ↦ ?_
  have hk_le : k ≤ P := Nat.lt_succ_iff.mp hk
  have hle : k * M + 1 ≤ P * M + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right M hk_le) 1
  omega

private lemma coeff_range_poly (c : ℕ → ℝ) (M N d : ℕ) :
    (∑ k ∈ Finset.range N, Polynomial.C (c k) * Polynomial.X ^ (k * M + 1)).coeff d =
      ∑ k ∈ Finset.range N, if d = k * M + 1 then c k else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih,
      Polynomial.coeff_C_mul_X_pow]

/-- When `a ≠ 0` and `0 < M`, the support of `fixedPointPoly a M P` consists of the exponents
`k * M + 1` for `0 ≤ k ≤ P`. -/
theorem support_fixedPointPoly {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    (fixedPointPoly a M P).support = (Finset.range (P + 1)).image (fun k ↦ k * M + 1) := by
  ext d
  rw [Polynomial.mem_support_iff, Finset.mem_image, fixedPointPoly_def, coeff_range_poly]
  constructor
  · intro hd
    by_contra! hnone
    have hzero : (∑ k ∈ Finset.range (P + 1),
        if d = k * M + 1 then polyCoeff a M P k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : d ≠ k * M + 1 := (hnone k hk).symm
      simp [hne]
    exact hd hzero
  · rintro ⟨k, hk, rfl⟩
    have hk_le : k ≤ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp only [↓reduceIte]
      exact polyCoeff_ne_zero ha hM hk_le
    · intro j _ hjk
      have hne : k * M + 1 ≠ j * M + 1 := fun heq ↦
        hjk (mul_right_cancel₀ hM.ne' (Nat.succ.inj heq)).symm
      simp only [hne, ↓reduceIte]

/-- When `a ≠ 0` and `0 < M`, `fixedPointPoly a M P` has `P + 1` nonzero terms. -/
theorem card_support_fixedPointPoly {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    (fixedPointPoly a M P).support.card = P + 1 := by
  rw [support_fixedPointPoly ha hM P, Finset.card_image_of_injective, Finset.card_range]
  intro j k hjk
  exact mul_right_cancel₀ hM.ne' (Nat.succ.inj hjk)

/-- Index-shifted iteration `y_0 = x_0`, `y_n = ∑_{k=0}^P c_k * y_{n-1} ^ (k * M + 1)` for
`n ≥ 1`. -/
noncomputable def shiftedFixedPointSeq (a : ℝ) (M P : ℕ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    ∑ k ∈ Finset.range (P + 1),
      polyCoeff a M P k * shiftedFixedPointSeq a M P x₀ n ^ (k * M + 1)

/-- The index-shifted sequence `shiftedFixedPointSeq` coincides with `fixedPointSeq` at every
step. -/
theorem shiftedFixedPointSeq_eq_fixedPointSeq (a : ℝ) (M P : ℕ) (x₀ : ℝ) (n : ℕ) :
    shiftedFixedPointSeq a M P x₀ n = fixedPointSeq a M P x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shiftedFixedPointSeq, ih, fixedPointSeq_succ, fixedPointFun_eq_sum]

/-- Whenever `fixedPointSeq a M P x₀` converges to `r`, for any stopping tolerance `ε > 0` there
exists `n ≥ 1` such that `|x_n - x_{n-1}| < ε`. -/
theorem exists_step_diff_lt {a r ε : ℝ} (hε : 0 < ε) {M P : ℕ} {x₀ : ℝ}
    (htend : Tendsto (fixedPointSeq a M P x₀) atTop (𝓝 r)) :
    ∃ n : ℕ, 1 ≤ n ∧ |fixedPointSeq a M P x₀ n - fixedPointSeq a M P x₀ (n - 1)| < ε := by
  have hcauchy : CauchySeq (fixedPointSeq a M P x₀) := htend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy ε hε
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  simpa [Real.dist_eq] using hN (N + 1) (Nat.le_succ N) N le_rfl

/-- Whenever `fixedPointSeq a M P x₀` converges to `r`, for any stopping tolerance `ε > 0` there
exists a least index `n ≥ 1` such that `|x_n - x_{n-1}| < ε`. -/
theorem exists_first_step_diff_lt {a r ε : ℝ} (hε : 0 < ε) {M P : ℕ} {x₀ : ℝ}
    (htend : Tendsto (fixedPointSeq a M P x₀) atTop (𝓝 r)) :
    ∃ n : ℕ, 1 ≤ n ∧ |fixedPointSeq a M P x₀ n - fixedPointSeq a M P x₀ (n - 1)| < ε ∧
      ∀ k : ℕ, 1 ≤ k → k < n →
        ε ≤ |fixedPointSeq a M P x₀ k - fixedPointSeq a M P x₀ (k - 1)| := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧
      |fixedPointSeq a M P x₀ n - fixedPointSeq a M P x₀ (n - 1)| < ε :=
    exists_step_diff_lt hε htend
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk1 hk_lt ↦ ?_⟩
  by_contra! hlt
  exact Nat.find_min hex hk_lt ⟨hk1, hlt⟩

/-- Explicit quadratic (`P = 1`) polynomial formula
`F_{a,M,1}(x) = (1 + 1 / M) * (x - x^{M+1} / ((M + 1) * a))`. -/
theorem fixedPointFun_one {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    fixedPointFun a M 1 x =
      (1 + 1 / (M : ℝ)) * (x - x ^ (M + 1) / (((M : ℝ) + 1) * a)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  rw [fixedPointFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [polyCoeff_def, normFactor_succ, normFactor_zero_right, Nat.choose_zero_right,
    Nat.choose_self, zero_mul, zero_add, one_mul, pow_zero, div_one, pow_succ]
  push_cast
  field_simp
  ring

/-- Counterexample on `a = 10 > 0`, `M = 3 ≥ 1`, `x = 2` showing that
`fixedPointFun 10 3 1 2 = 32 / 15` differs from
`(1 + 1 / 3) * (2 - 2 ^ 4 / (10 * 3)) = 88 / 45`. -/
theorem fixedPointFun_one_source_counterexample :
    fixedPointFun 10 3 1 2 ≠
      (1 + 1 / (3 : ℝ)) * (2 - (2 : ℝ) ^ (3 + 1) / (10 * (3 : ℝ))) := by
  rw [fixedPointFun_one (by norm_num) (by decide)]
  norm_num

/-- Explicit cubic (`P = 2`) fixed-point polynomial formula. -/
theorem fixedPointFun_two {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    fixedPointFun a M 2 x =
      (1 + 1 / (M : ℝ)) * (1 + 1 / (2 * (M : ℝ))) *
        (x - 2 * x ^ (M + 1) / (((M : ℝ) + 1) * a) +
          x ^ (2 * M + 1) / ((2 * (M : ℝ) + 1) * a ^ 2)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  have h2M1_ne : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  rw [fixedPointFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, polyCoeff_def,
    normFactor_succ, normFactor_zero_right]
  have hc0 : Nat.choose 2 0 = 1 := rfl
  have hc1 : Nat.choose 2 1 = 2 := rfl
  have hc2 : Nat.choose 2 2 = 1 := rfl
  rw [hc0, hc1, hc2]
  push_cast
  field_simp
  ring

/-- Explicit quartic (`P = 3`) fixed-point polynomial formula. -/
theorem fixedPointFun_three {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    fixedPointFun a M 3 x =
      (1 + 1 / (M : ℝ)) * (1 + 1 / (2 * (M : ℝ))) * (1 + 1 / (3 * (M : ℝ))) *
        (x - 3 * x ^ (M + 1) / (((M : ℝ) + 1) * a) +
          3 * x ^ (2 * M + 1) / ((2 * (M : ℝ) + 1) * a ^ 2) -
          x ^ (3 * M + 1) / ((3 * (M : ℝ) + 1) * a ^ 3)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  have h2M1_ne : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  have h3M1_ne : 3 * (M : ℝ) + 1 ≠ 0 := by positivity
  rw [fixedPointFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, polyCoeff_def,
    normFactor_succ, normFactor_zero_right]
  have hc0 : Nat.choose 3 0 = 1 := rfl
  have hc1 : Nat.choose 3 1 = 3 := rfl
  have hc2 : Nat.choose 3 2 = 3 := rfl
  have hc3 : Nat.choose 3 3 = 1 := rfl
  rw [hc0, hc1, hc2, hc3]
  push_cast
  field_simp
  ring

/-- Explicit quintic (`P = 4`) fixed-point polynomial formula. -/
theorem fixedPointFun_four {a : ℝ} (ha : a ≠ 0) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    fixedPointFun a M 4 x =
      (1 + 1 / (M : ℝ)) * (1 + 1 / (2 * (M : ℝ))) * (1 + 1 / (3 * (M : ℝ))) *
        (1 + 1 / (4 * (M : ℝ))) *
        (x - 4 * x ^ (M + 1) / (((M : ℝ) + 1) * a) +
          6 * x ^ (2 * M + 1) / ((2 * (M : ℝ) + 1) * a ^ 2) -
          4 * x ^ (3 * M + 1) / ((3 * (M : ℝ) + 1) * a ^ 3) +
          x ^ (4 * M + 1) / ((4 * (M : ℝ) + 1) * a ^ 4)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  have h2M1_ne : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  have h3M1_ne : 3 * (M : ℝ) + 1 ≠ 0 := by positivity
  have h4M1_ne : 4 * (M : ℝ) + 1 ≠ 0 := by positivity
  rw [fixedPointFun_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, polyCoeff_def,
    normFactor_succ, normFactor_zero_right]
  have hc0 : Nat.choose 4 0 = 1 := rfl
  have hc1 : Nat.choose 4 1 = 4 := rfl
  have hc2 : Nat.choose 4 2 = 6 := rfl
  have hc3 : Nat.choose 4 3 = 4 := rfl
  have hc4 : Nat.choose 4 4 = 1 := rfl
  rw [hc0, hc1, hc2, hc3, hc4]
  push_cast
  field_simp
  ring

/-- For `a = 10`, `M = 3`, `P = 1`, the fixed-point polynomial is
`F(x) = (4 / 3) * x - (1 / 30) * x ^ 4`. -/
theorem example1_fixedPointFun (x : ℝ) :
    fixedPointFun 10 3 1 x = (4 / 3 : ℝ) * x - (1 / 30 : ℝ) * x ^ 4 := by
  rw [fixedPointFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [polyCoeff_def, normFactor_succ, normFactor_zero_right, Nat.choose_zero_right,
    Nat.choose_self]
  push_cast
  ring

/-- Starting from `x₀ = 2` for `a = 10, M = 3, P = 1`, `x₁ = 32 / 15` and
`|x₁ - x₀| = 2 / 15`. -/
theorem example1_step_one :
    fixedPointSeq 10 3 1 2 1 = 32 / 15 ∧
      |fixedPointSeq 10 3 1 2 1 - fixedPointSeq 10 3 1 2 0| = 2 / 15 := by
  simp only [fixedPointSeq_succ, fixedPointSeq_zero, example1_fixedPointFun]
  norm_num

/-- The closed interval `[2, 9 / 4]` is an invariant contraction basin containing `10 ^ (1 / 3)`
and `x₀ = 2`, so `fixedPointSeq 10 3 1 2` converges to `10 ^ (1 / 3)` with order `2`. -/
theorem example1_converges :
    Tendsto (fixedPointSeq 10 3 1 2) atTop (𝓝 ((10 : ℝ) ^ ((1 : ℝ) / 3))) ∧
      Tendsto (fun n ↦ (fixedPointSeq 10 3 1 2 (n + 1) - (10 : ℝ) ^ ((1 : ℝ) / 3)) /
        (fixedPointSeq 10 3 1 2 n - (10 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)
        atTop (𝓝 (asymptoticErrorConst 10 3 1)) := by
  set r : ℝ := (10 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_pow : r ^ 3 = 10 := rpow_inv_nat_pow (by norm_num) (by decide)
  have hr_mem : r ∈ Icc (2 : ℝ) (9 / 4) := by
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hpow : r ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ hlt hr_pos.le (by decide)
      linarith
    · by_contra! hgt
      have hpow : (9 / 4 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
  have hx₀_ne : (2 : ℝ) ≠ r := by
    intro heq
    have hpow : (2 : ℝ) ^ 3 = r ^ 3 := congrArg (· ^ 3) heq
    linarith
  have hderiv_ex1 : ∀ y : ℝ, deriv (fixedPointFun 10 3 1) y = (4 / 3 : ℝ) * (1 - y ^ 3 / 10) := by
    intro y
    rw [deriv_fixedPointFun]
    dsimp only
    rw [normFactor_succ, normFactor_zero_right, baseFun_def, pow_one]
    push_cast
    ring
  have hlip : ∀ x ∈ Icc (2 : ℝ) (9 / 4), |deriv (fixedPointFun 10 3 1) x| ≤ (1 / 3 : ℝ) := by
    intro x hx
    rw [hderiv_ex1]
    have hx3_lo : (2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx.1 3
    have hx3_hi : x ^ 3 ≤ (9 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 3
    rw [abs_le]
    constructor <;> linarith
  have hmaps : MapsTo (fixedPointFun 10 3 1) (Icc (2 : ℝ) (9 / 4)) (Icc (2 : ℝ) (9 / 4)) := by
    intro x hx
    have hF_diff : Differentiable ℝ (fixedPointFun 10 3 1) :=
      (contDiff_fixedPointFun 10 3 1).differentiable (by simp)
    have hmv : ‖fixedPointFun 10 3 1 x - fixedPointFun 10 3 1 r‖ ≤ ((1 / 3 : ℝ)) * ‖x - r‖ :=
      (convex_Icc (2 : ℝ) (9 / 4)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ hF_diff y)
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using hlip y hy)
        hr_mem hx
    have hfr : fixedPointFun 10 3 1 r = r := fixedPointFun_root (by norm_num) (by decide) 1
    rw [hfr, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hr1 : 21 / 10 ≤ r := by
      by_contra! hlt
      have hpow : r ^ 3 < (21 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hr_pos.le (by decide)
      linarith
    have hr2 : r ≤ 54 / 25 := by
      by_contra! hgt
      have hpow : (54 / 25 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
    have hxr : |x - r| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hFx : |fixedPointFun 10 3 1 x - r| ≤ 1 / 12 := by linarith
    rw [abs_le] at hFx
    exact ⟨by linarith [hFx.1], by linarith [hFx.2]⟩
  have hderiv2 : ∀ x ∈ Icc (2 : ℝ) (9 / 4), iteratedDeriv 2 (fixedPointFun 10 3 1) x ≠ 0 := by
    intro x hx
    have h1 : iteratedDeriv 2 (fixedPointFun 10 3 1) x =
        deriv (deriv (fixedPointFun 10 3 1)) x := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hfn : deriv (fixedPointFun 10 3 1) = fun y : ℝ ↦ (4 / 3 : ℝ) - (2 / 15 : ℝ) * y ^ 3 := by
      ext y
      rw [hderiv_ex1]
      ring
    rw [h1, hfn]
    have hhas : HasDerivAt (fun y : ℝ ↦ (4 / 3 : ℝ) - (2 / 15 : ℝ) * y ^ 3)
        (-(2 / 15 : ℝ) * ((3 : ℕ) * x ^ (3 - 1))) x := by
      simpa using ((hasDerivAt_pow 3 x).const_mul (2 / 15 : ℝ)).const_sub (4 / 3 : ℝ)
    rw [hhas.deriv]
    push_cast
    have hx1 : 2 ≤ x := hx.1
    nlinarith
  obtain ⟨ht1, _, ht2⟩ := tendsto_order_of_convergence (a := 10) (M := 3) (by norm_num) (by decide)
    1 (by norm_num) (by norm_num) hr_mem hmaps hlip hderiv2 ⟨le_rfl, by norm_num⟩ hx₀_ne
  exact ⟨ht1, ht2⟩

/-- For `a = 2`, `M = 2`, `P = 3`, the fixed-point polynomial is
`F(x) = (35 / 16) * x - (35 / 32) * x ^ 3 + (21 / 64) * x ^ 5 - (5 / 128) * x ^ 7`. -/
theorem example2_fixedPointFun (x : ℝ) :
    fixedPointFun 2 2 3 x =
      (35 / 16 : ℝ) * x - (35 / 32 : ℝ) * x ^ 3 +
        (21 / 64 : ℝ) * x ^ 5 - (5 / 128 : ℝ) * x ^ 7 := by
  rw [fixedPointFun_three (by norm_num) (by decide)]
  norm_num
  ring

private lemma example2_root_between {lo hi : ℝ} (hhi0 : 0 ≤ hi) (hlo : lo ^ 2 < 2)
    (hhi : 2 < hi ^ 2) :
    lo < (2 : ℝ) ^ ((1 : ℝ) / 2) ∧ (2 : ℝ) ^ ((1 : ℝ) / 2) < hi := by
  have hr_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hr_pow : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := rpow_inv_nat_pow (by norm_num) (by decide)
  exact ⟨by by_contra! h; exact absurd (pow_le_pow_left₀ hr_pos.le h 2) (by linarith),
    by by_contra! h; exact absurd (pow_le_pow_left₀ hhi0 h 2) (by linarith)⟩

private lemma example2_root_mem : (2 : ℝ) ^ ((1 : ℝ) / 2) ∈ Icc (7 / 5 : ℝ) (3 / 2) :=
  let h := example2_root_between (lo := 7 / 5) (hi :=
    3 / 2) (by norm_num) (by norm_num) (by norm_num)
  ⟨h.1.le, h.2.le⟩

private lemma example2_lip :
    ∀ x ∈ Icc (7 / 5 : ℝ) (3 / 2), |deriv (fixedPointFun 2 2 3) x| ≤ (1 / 100 : ℝ) := by
  intro x hx
  have hderiv_eq : deriv (fixedPointFun 2 2 3) x = (35 / 16 : ℝ) * (1 - x ^ 2 / 2) ^ 3 := by
    rw [deriv_fixedPointFun]; dsimp only
    rw [normFactor_succ, normFactor_succ, normFactor_succ, normFactor_zero_right, baseFun_def]
    push_cast; ring
  rw [hderiv_eq]
  have hx_sq1 : (7 / 5 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx.1 2
  have hx_sq2 : x ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
  have hm : Monotone (fun u : ℝ ↦ u ^ 3) := (by decide : Odd 3).strictMono_pow.monotone
  rw [abs_le]
  constructor <;>
    linarith [hm (show -(1 / 8 : ℝ) ≤ 1 - x ^ 2 / 2 by linarith),
      hm (show 1 - x ^ 2 / 2 ≤ 1 / 50 by linarith)]

private lemma example2_mapsTo :
    MapsTo (fixedPointFun 2 2 3) (Icc (7 / 5 : ℝ) (3 / 2)) (Icc (7 / 5 : ℝ) (3 / 2)) := by
  intro x hx; set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hF_diff : Differentiable ℝ (fixedPointFun 2 2 3) :=
    (contDiff_fixedPointFun 2 2 3).differentiable (by simp)
  have hmv : ‖fixedPointFun 2 2 3 x - fixedPointFun 2 2 3 r‖ ≤ (1 / 100 : ℝ) * ‖x - r‖ :=
    (convex_Icc (7 / 5 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hF_diff y)
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using example2_lip y hy) example2_root_mem hx
  have hfr : fixedPointFun 2 2 3 r = r := fixedPointFun_root (by norm_num) (by decide) 3
  rw [hfr, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hrb := example2_root_between (lo := 141 / 100) (hi := 71 / 50)
    (by norm_num) (by norm_num) (by norm_num)
  have hxr : |x - r| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hrb.1, hrb.2]
  have hFx : |fixedPointFun 2 2 3 x - r| ≤ 1 / 1000 := by linarith
  rw [abs_le] at hFx
  exact ⟨by linarith [hFx.1, hrb.1], by linarith [hFx.2, hrb.2]⟩

private lemma example2_iteratedDeriv4 (x : ℝ) :
    iteratedDeriv 4 (fixedPointFun 2 2 3) x = (315 / 8 : ℝ) * x - (525 / 16 : ℝ) * x ^ 3 := by
  have hd1 : deriv (fixedPointFun 2 2 3) = fun y : ℝ ↦ (35 / 16 : ℝ) -
      (105 / 32 : ℝ) * y ^ 2 + (105 / 64 : ℝ) * y ^ 4 - (35 / 128 : ℝ) * y ^ 6 := by
    rw [deriv_fixedPointFun]; ext y
    rw [normFactor_succ, normFactor_succ, normFactor_succ, normFactor_zero_right, baseFun_def]
    push_cast; ring
  have hd2 : deriv (deriv (fixedPointFun 2 2 3)) = fun y : ℝ ↦
      -(105 / 16 : ℝ) * y + (105 / 16 : ℝ) * y ^ 3 - (105 / 64 : ℝ) * y ^ 5 := by
    rw [hd1]; ext y
    have h := (((hasDerivAt_pow 2 y).const_mul (105 / 32 : ℝ)).const_sub (35 / 16 : ℝ)).add
      ((hasDerivAt_pow 4 y).const_mul (105 / 64 : ℝ)) |>.sub
      ((hasDerivAt_pow 6 y).const_mul (35 / 128 : ℝ))
    rw [show deriv (fun z : ℝ ↦ (35 / 16 : ℝ) - (105 / 32 : ℝ) * z ^ 2 +
      (105 / 64 : ℝ) * z ^ 4 - (35 / 128 : ℝ) * z ^ 6) y = _ from h.deriv]
    simp only [Nat.cast_ofNat]; ring
  have hd3 : deriv (deriv (deriv (fixedPointFun 2 2 3))) = fun y : ℝ ↦
      -(105 / 16 : ℝ) + (315 / 16 : ℝ) * y ^ 2 - (525 / 64 : ℝ) * y ^ 4 := by
    rw [hd2]; ext y
    have h := (((hasDerivAt_id y).const_mul (-(105 / 16 : ℝ))).add
      ((hasDerivAt_pow 3 y).const_mul (105 / 16 : ℝ))).sub
      ((hasDerivAt_pow 5 y).const_mul (105 / 64 : ℝ))
    rw [show deriv (fun z : ℝ ↦ -(105 / 16 : ℝ) * z + (105 / 16 : ℝ) * z ^ 3 -
      (105 / 64 : ℝ) * z ^ 5) y = _ from h.deriv]
    simp only [Nat.cast_ofNat, mul_one]; ring
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hd3]
  have h := (((hasDerivAt_pow 2 x).const_mul (315 / 16 : ℝ)).const_add (-(105 / 16 : ℝ))).sub
    ((hasDerivAt_pow 4 x).const_mul (525 / 64 : ℝ))
  rw [show deriv (fun z : ℝ ↦ -(105 / 16 : ℝ) + (315 / 16 : ℝ) * z ^ 2 -
    (525 / 64 : ℝ) * z ^ 4) x = _ from h.deriv]
  simp only [Nat.cast_ofNat]; ring

private lemma example2_iteratedDeriv4_ne_zero :
    ∀ x ∈ Icc (7 / 5 : ℝ) (3 / 2), iteratedDeriv 4 (fixedPointFun 2 2 3) x ≠ 0 := by
  intro x hx; rw [example2_iteratedDeriv4]
  have hsq : (7 / 5 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx.1 2
  have hneg := mul_neg_of_pos_of_neg (by linarith [hx.1])
    (by linarith : 315 / 8 - 525 / 16 * x ^ 2 < 0)
  linarith [show (315 / 8 : ℝ) * x - (525 / 16 : ℝ) * x ^ 3 =
    x * (315 / 8 - 525 / 16 * x ^ 2) by ring]

private theorem example2_converges_of_mem {x₀ : ℝ} (hx₀_mem : x₀ ∈ Icc (7 / 5 : ℝ) (3 / 2))
    (hx₀_ne : x₀ ≠ (2 : ℝ) ^ ((1 : ℝ) / 2)) :
    Tendsto (fixedPointSeq 2 2 3 x₀) atTop (𝓝 ((2 : ℝ) ^ ((1 : ℝ) / 2))) ∧
      Tendsto (fun n ↦
          (fixedPointSeq 2 2 3 x₀ (n + 1) - (2 : ℝ) ^ ((1 : ℝ) / 2)) /
          (fixedPointSeq 2 2 3 x₀ n - (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 4)
        atTop (𝓝 (asymptoticErrorConst 2 2 3)) := by
  obtain ⟨ht1, _, ht2⟩ := tendsto_order_of_convergence (a := 2) (M := 2) (by norm_num) (by decide)
    3 (by norm_num) (by norm_num) example2_root_mem example2_mapsTo example2_lip
    example2_iteratedDeriv4_ne_zero hx₀_mem hx₀_ne
  exact ⟨ht1, ht2⟩

private lemma example2_ne_root {q : ℝ} (hq : q ^ 2 ≠ 2) : q ≠ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
  fun heq ↦ hq (by rw [heq]; exact rpow_inv_nat_pow (M := 2) (by norm_num) (by decide))

/-- The closed interval `[7 / 5, 3 / 2]` is an invariant contraction basin containing `2 ^ (1 / 2)`
and the English Example 2 starting value `x₀ = 1414213562373 / 10 ^ 12`, so
`fixedPointSeq 2 2 3 x₀` converges to `2 ^ (1 / 2)` with order `4`. -/
theorem example2_converges :
    Tendsto (fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12)) atTop
        (𝓝 ((2 : ℝ) ^ ((1 : ℝ) / 2))) ∧
      Tendsto (fun n ↦
          (fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12) (n + 1) - (2 : ℝ) ^ ((1 : ℝ) / 2)) /
          (fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12) n - (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 4)
        atTop (𝓝 (asymptoticErrorConst 2 2 3)) :=
  example2_converges_of_mem ⟨by norm_num, by norm_num⟩ (example2_ne_root (by norm_num))

/-- Convergence with order `4` for the German Example 2 starting value
`x₀ = 1414213562373095 / 10 ^ 15` (`fp_rootfinding_by_integral.tex`, lines 1395 and 1408). -/
theorem example2_german_converges :
    Tendsto (fixedPointSeq 2 2 3 (1414213562373095 / 10 ^ 15)) atTop
        (𝓝 ((2 : ℝ) ^ ((1 : ℝ) / 2))) ∧
      Tendsto (fun n ↦
          (fixedPointSeq 2 2 3 (1414213562373095 / 10 ^ 15) (n + 1) - (2 : ℝ) ^ ((1 : ℝ) / 2)) /
          (fixedPointSeq 2 2 3 (1414213562373095 / 10 ^ 15) n - (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 4)
        atTop (𝓝 (asymptoticErrorConst 2 2 3)) :=
  example2_converges_of_mem ⟨by norm_num, by norm_num⟩ (example2_ne_root (by norm_num))

private lemma example2_step_error_le {x : ℝ} (hx : x ∈ Icc (7 / 5 : ℝ) (3 / 2)) :
    |fixedPointFun 2 2 3 x - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤
      3 * |x - (2 : ℝ) ^ ((1 : ℝ) / 2)| ^ 4 := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  by_cases hxr : x = r
  · subst hxr
    rw [show fixedPointFun 2 2 3 r = r from fixedPointFun_root (by norm_num) (by decide) 3,
      sub_self, abs_zero]; positivity
  obtain ⟨ξ, hξ_mem, hrem⟩ :=
    fixedPointFun_sub_root_eq_taylor (a := 2) (by norm_num) (M := 2) (by decide) 3 hxr
  have hξ_Icc : ξ ∈ Icc (7 / 5 : ℝ) (3 / 2) :=
    uIcc_subset_Icc example2_root_mem hx (Ioo_subset_Icc_self hξ_mem)
  have hderiv_bd : |iteratedDeriv 4 (fixedPointFun 2 2 3) ξ| ≤ 72 := by
    rw [example2_iteratedDeriv4, abs_le]; constructor <;> linarith [hξ_Icc.1, hξ_Icc.2,
      pow_le_pow_left₀ (by norm_num) hξ_Icc.1 3,
      pow_le_pow_left₀ (by linarith [hξ_Icc.1]) hξ_Icc.2 3]
  rw [show fixedPointFun 2 2 3 x - r =
      iteratedDeriv 4 (fixedPointFun 2 2 3) ξ * (x - r) ^ 4 / ((4 : ℕ).factorial : ℝ) from hrem,
    abs_div, abs_mul, abs_pow, show |((4 : ℕ).factorial : ℝ)| = 24 by norm_num]
  exact (show |iteratedDeriv 4 (fixedPointFun 2 2 3) ξ| * |x - r| ^ 4 / 24 ≤
    72 * |x - r| ^ 4 / 24 by gcongr).trans_eq (by ring)

private lemma example2_seq_mem {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (7 / 5 : ℝ) (3 / 2)) (n : ℕ) :
    fixedPointSeq 2 2 3 x₀ n ∈ Icc (7 / 5 : ℝ) (3 / 2) := by
  induction n with
  | zero => exact hx₀
  | succ n ih => rw [fixedPointSeq_succ]; exact example2_mapsTo ih

private lemma example2_scaled_err_le_pow {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (7 / 5 : ℝ) (3 / 2))
    {c : ℝ} (m n : ℕ) (hc : 3 * |fixedPointSeq 2 2 3 x₀ m - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ c) :
    3 * |fixedPointSeq 2 2 3 x₀ (m + n) - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ c ^ (4 ^ n) := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have hstep := example2_step_error_le (example2_seq_mem hx₀ (m + n))
    rw [← fixedPointSeq_succ] at hstep
    have hmul : 3 * |fixedPointSeq 2 2 3 x₀ (m + (n + 1)) - r| ≤
        (3 * |fixedPointSeq 2 2 3 x₀ (m + n) - r|) ^ 4 := by
      rw [show m + (n + 1) = m + n + 1 by omega]
      calc 3 * |fixedPointSeq 2 2 3 x₀ (m + n + 1) - r|
          ≤ 3 * (3 * |fixedPointSeq 2 2 3 x₀ (m + n) - r| ^ 4) := by linarith
        _ ≤ 81 * |fixedPointSeq 2 2 3 x₀ (m + n) - r| ^ 4 := by
          linarith [show 0 ≤ |fixedPointSeq 2 2 3 x₀ (m + n) - r| ^ 4 by positivity]
        _ = (3 * |fixedPointSeq 2 2 3 x₀ (m + n) - r|) ^ 4 := by ring
    exact (hmul.trans (pow_le_pow_left₀ (by positivity) ih 4)).trans_eq
      (by rw [← pow_mul, pow_succ])

private lemma example2_err_lt_half_million {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (7 / 5 : ℝ) (3 / 2))
    {d m n : ℕ}
    (hc : 3 * |fixedPointSeq 2 2 3 x₀ m - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 1 / (10 : ℝ) ^ d)
    (hk : 1000001 ≤ d * 4 ^ n) :
    |fixedPointSeq 2 2 3 x₀ (m + n) - (2 : ℝ) ^ ((1 : ℝ) / 2)| <
      (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 1000000) := by
  have hb := example2_scaled_err_le_pow hx₀ m n hc
  rw [div_pow, one_pow, ← pow_mul] at hb
  have h3 : |fixedPointSeq 2 2 3 x₀ (m + n) - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤
      3 * |fixedPointSeq 2 2 3 x₀ (m + n) - (2 : ℝ) ^ ((1 : ℝ) / 2)| :=
    le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  have hle : (1 : ℝ) / (10 : ℝ) ^ (d * 4 ^ n) ≤ 1 / (10 : ℝ) ^ (1000000 + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hstep : ∀ k : ℕ, (1 : ℝ) / (10 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ k) :=
    fun k ↦ (show (1 : ℝ) / (10 : ℝ) ^ (k + 1) = (1 / 10 : ℝ) * (1 / (10 : ℝ) ^ k) by
      rw [pow_succ]; ring) ▸ mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact ((h3.trans hb).trans hle).trans_lt (hstep 1000000)

private lemma abs_sub_lt_of_half {a b r T : ℝ} (ha : |a - r| < (1 / 2 : ℝ) * T)
    (hb : |b - r| < (1 / 2 : ℝ) * T) : |a - b| < T := by
  have hsum := add_lt_add ha hb
  rw [← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] at hsum
  rw [show a - b = (a - r) - (b - r) by ring]
  exact (abs_sub _ _).trans_lt hsum

private lemma example2_english_x₀_bounds :
    (1414213562373 / 10 ^ 12 : ℝ) ∈ Icc (7 / 5 : ℝ) (3 / 2) ∧
      9 * ((1 : ℝ) / 10 ^ 14) < (2 : ℝ) ^ ((1 : ℝ) / 2) - 1414213562373 / 10 ^ 12 ∧
      |(1414213562373 / 10 ^ 12 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 2)| < 1 / (10 : ℝ) ^ 13 := by
  set x₀ : ℝ := 1414213562373 / 10 ^ 12
  have hr_bd := example2_root_between (lo := 141421356237309 / 10 ^ 14)
    (hi := 14142135623731 / 10 ^ 13) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num [x₀], by norm_num [x₀]⟩, by linarith [hr_bd.1,
    show (141421356237309 / 10 ^ 14 : ℝ) - x₀ = 9 * ((1 : ℝ) / 10 ^ 14) by norm_num [x₀]], ?_⟩
  rw [abs_lt]; constructor <;> linarith [hr_bd.1, hr_bd.2,
    show (14142135623731 / 10 ^ 13 : ℝ) - x₀ = 1 / 10 ^ 13 by norm_num [x₀],
    show x₀ < 141421356237309 / 10 ^ 14 by norm_num [x₀]]

/-- Nine iterations from the English Example 2 starting value `x₀ = 1414213562373 / 10 ^ 12`
reach accuracy `< 10 ^ (-1000000)` to `2 ^ (1 / 2)`, with step-10 stopping difference
`|x₁₀ - x₉| < 10 ^ (-1000000)` (`fp_rootfinding_by_integral.tex`, lines 690–742). -/
theorem example2_million_digits :
    |fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12) 9 - (2 : ℝ) ^ ((1 : ℝ) / 2)| <
        1 / (10 : ℝ) ^ 1000000 ∧
      |fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12) 10 -
        fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12) 9| <
        1 / (10 : ℝ) ^ 1000000 := by
  set x₀ : ℝ := 1414213562373 / 10 ^ 12
  obtain ⟨hx₀_mem, _, hdiff₀⟩ := example2_english_x₀_bounds
  have hc : 3 * |fixedPointSeq 2 2 3 x₀ 0 - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [fixedPointSeq_zero]
    change 3 * |(1414213562373 / 10 ^ 12 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 1 / (10 : ℝ) ^ 12
    linarith [show (3 : ℝ) * (1 / 10 ^ 13) ≤ 1 / 10 ^ 12 by norm_num]
  have h9 := example2_err_lt_half_million hx₀_mem hc (by decide : 1000001 ≤ 12 * 4 ^ 9)
  have h10 := example2_err_lt_half_million hx₀_mem hc (by decide : 1000001 ≤ 12 * 4 ^ 10)
  rw [zero_add] at h9 h10
  exact ⟨h9.trans (mul_lt_of_lt_one_left (by positivity) (by norm_num)),
    abs_sub_lt_of_half h10 h9⟩

/-- Nine iterations from the German Example 2 starting value `x₀ = 1414213562373095 / 10 ^ 15`
achieve both `< 10 ^ (-1000000)` error to `2 ^ (1 / 2)` and stopping difference
`|x₉ - x₈| < 10 ^ (-1000000)` (`fp_rootfinding_by_integral.tex`, lines 1395–1448). -/
theorem example2_german_million_digits :
    |fixedPointSeq 2 2 3 (1414213562373095 / 10 ^ 15) 9 - (2 : ℝ) ^ ((1 : ℝ) / 2)| <
        1 / (10 : ℝ) ^ 1000000 ∧
      |fixedPointSeq 2 2 3 (1414213562373095 / 10 ^ 15) 9 -
        fixedPointSeq 2 2 3 (1414213562373095 / 10 ^ 15) 8| <
        1 / (10 : ℝ) ^ 1000000 := by
  set x₀ : ℝ := 1414213562373095 / 10 ^ 15
  have hx₀_mem : x₀ ∈ Icc (7 / 5 : ℝ) (3 / 2) := ⟨by norm_num [x₀], by norm_num [x₀]⟩
  have hr_bd := example2_root_between (lo := x₀) (hi := 141421356237309505 / 10 ^ 17)
    (by norm_num) (by norm_num [x₀]) (by norm_num)
  have hdiff₀ : |x₀ - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 5 / (10 : ℝ) ^ 17 := by
    rw [abs_le]; constructor <;> linarith [hr_bd.1, hr_bd.2,
      show (141421356237309505 / 10 ^ 17 : ℝ) - x₀ = 5 / 10 ^ 17 by norm_num [x₀]]
  have hc : 3 * |fixedPointSeq 2 2 3 x₀ 1 - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ 1 / (10 : ℝ) ^ 63 := by
    rw [fixedPointSeq_succ, fixedPointSeq_zero]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hdiff₀ 4, example2_step_error_le hx₀_mem,
      show 3 * (3 * (5 / (10 : ℝ) ^ 17) ^ 4) ≤ 1 / (10 : ℝ) ^ 63 by norm_num]
  have h8 := example2_err_lt_half_million hx₀_mem hc (by decide : 1000001 ≤ 63 * 4 ^ 7)
  have h9 := example2_err_lt_half_million hx₀_mem hc (by decide : 1000001 ≤ 63 * 4 ^ 8)
  exact ⟨h9.trans (mul_lt_of_lt_one_left (by positivity) (by norm_num)),
    abs_sub_lt_of_half h9 h8⟩

/-- With the English Example 2 starting value `x₀ = 1414213562373 / 10 ^ 12` (lines 690 and 704),
the step-1 difference satisfies `|x₁ - x₀| > 10 ^ (-14)`, contrasting with the copy-pasted
German table entry `4.88... × 10 ^ (-17)` on line 708. -/
theorem example2_english_step_one_diff_gt :
    (1 : ℝ) / 10 ^ 14 <
      |fixedPointSeq 2 2 3 (1414213562373 / 10 ^ 12) 1 - 1414213562373 / 10 ^ 12| := by
  set x₀ : ℝ := 1414213562373 / 10 ^ 12
  set eps : ℝ := (1 : ℝ) / 10 ^ 14
  obtain ⟨hx₀_mem, hrx₀, hdiff₀⟩ := example2_english_x₀_bounds
  have hrx₀' : 9 * eps < (2 : ℝ) ^ ((1 : ℝ) / 2) - x₀ := hrx₀
  have hx₁_small : |fixedPointSeq 2 2 3 x₀ 1 - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ eps := by
    rw [fixedPointSeq_succ, fixedPointSeq_zero]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hdiff₀.le 4, example2_step_error_le hx₀_mem,
      show 3 * (1 / (10 : ℝ) ^ 13) ^ 4 ≤ eps by norm_num [eps]]
  have htri : |(2 : ℝ) ^ ((1 : ℝ) / 2) - x₀| -
      |fixedPointSeq 2 2 3 x₀ 1 - (2 : ℝ) ^ ((1 : ℝ) / 2)| ≤ |fixedPointSeq 2 2 3 x₀ 1 - x₀| := by
    have h := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ ((1 : ℝ) / 2) - x₀)
      ((2 : ℝ) ^ ((1 : ℝ) / 2) - fixedPointSeq 2 2 3 x₀ 1)
    rw [sub_sub_sub_cancel_left] at h; nth_rw 2 [abs_sub_comm] at h; exact h
  have h1 : 9 * eps - eps < (2 : ℝ) ^ ((1 : ℝ) / 2) - x₀ -
      |fixedPointSeq 2 2 3 x₀ 1 - (2 : ℝ) ^ ((1 : ℝ) / 2)| :=
    (sub_lt_sub_right hrx₀' _).trans_le (sub_le_sub_left hx₁_small _)
  exact (by linarith [show 0 < eps by positivity] : eps < 9 * eps - eps).trans
    (h1.trans_le ((sub_le_sub_right (le_abs_self _) _).trans htri))

end Papers.arxiv_2601_22187
