module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17197.Defs
public import Papers.arxiv_2608_17197.CircleMeasure
public import Papers.arxiv_2608_17197.BoundedCoeffs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Zero-Density Counterexample and Refutations for Sections 5 and 6

Constructs the explicit block-series counterexample
$$f(z) = \sum_{m=1}^\infty \left(\frac{3}{2}\right)^m z^{10 m^3} (1 - z)^{2m}$$
disproving both Lemma 5.3 (`\label{zdLem}`, `main.tex:285-286`) and the literal Section 6 main
theorem (`main.tex:298-299`) of `arXiv:2608.17197` under all standing hypotheses using only
standard Lean axioms:

* Block index `zdBlock`, offset `zdOffset`, exponents `zdN`, and coefficients `zdA`, together
  with `_def` and `@[simp]` `_apply` lemmas.
* Standing properties `zdN_strictMono`, `zdN_pos`, `zdA_ne_zero`, `zdA_hasUnitDiscConvergence`,
  and the block-sum identity `zd_seriesEval_eq_tsum_blocks`.
* Unbounded coefficients `zdA_unbounded` and zero-density exponents `zdN_hasZeroDensity`.
* Uniform arc bound yielding `zd_isWeakRegularPoint_one : IsWeakRegularPoint zdA zdN 1`.
* Failure of global weak regularity `zd_not_forall_isWeakRegularPoint` and formal Case-2
  refutations `zdLem_refuted` and `mainTheorem_literal_refuted`.

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 5 (`\label{GapSec}`, `main.tex:285-286`): `zdLem_refuted`.
  * Section 6 (`\label{ThmSec}`, `main.tex:298-299`): `mainTheorem_literal_refuted`.

## Formalization Notes

See `README.md#formalization-notes` for details on the Case-2 refutations of `\label{zdLem}`
and the literal Section 6 `Theorem`.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology Real

noncomputable section

/-! ### Block-series definitions and indexing lemmas -/

/-- Block index `m = Nat.sqrt (k + 1) ≥ 1` of the `k`-th term in the block counterexample. -/
def zdBlock (k : ℕ) : ℕ :=
  Nat.sqrt (k + 1)

/-- Definitional unfolding of `zdBlock`. -/
theorem zdBlock_def (k : ℕ) : zdBlock k = Nat.sqrt (k + 1) := by
  rw [zdBlock]

/-- Pointwise evaluation formula for `zdBlock`. -/
@[simp]
theorem zdBlock_apply (k : ℕ) : zdBlock k = Nat.sqrt (k + 1) := by
  rw [zdBlock]

/-- Within-block offset `j = (k + 1) - (zdBlock k) ^ 2` of the `k`-th term. -/
def zdOffset (k : ℕ) : ℕ :=
  (k + 1) - (zdBlock k) ^ 2

/-- Definitional unfolding of `zdOffset`. -/
theorem zdOffset_def (k : ℕ) : zdOffset k = (k + 1) - (zdBlock k) ^ 2 := by
  rw [zdOffset]

/-- Pointwise evaluation formula for `zdOffset` in `simp`-normal form. -/
@[simp]
theorem zdOffset_apply (k : ℕ) : zdOffset k = (k + 1) - (Nat.sqrt (k + 1)) ^ 2 := by
  rw [zdOffset, zdBlock_def]

/-- Exponent `zdN k = 10 * (zdBlock k) ^ 3 + zdOffset k` of the `k`-th term. -/
def zdN (k : ℕ) : ℕ :=
  10 * (zdBlock k) ^ 3 + zdOffset k

/-- Definitional unfolding of `zdN`. -/
theorem zdN_def (k : ℕ) : zdN k = 10 * (zdBlock k) ^ 3 + zdOffset k := by
  rw [zdN]

/-- Pointwise evaluation formula for `zdN` in `simp`-normal form. -/
@[simp]
theorem zdN_apply (k : ℕ) :
    zdN k = 10 * (Nat.sqrt (k + 1)) ^ 3 + ((k + 1) - (Nat.sqrt (k + 1)) ^ 2) := by
  rw [zdN, zdBlock_def, zdOffset_apply]

/-- Coefficient `zdA k = (3 / 2) ^ m * (-1) ^ j * choose (2 * m) j` of the `k`-th term. -/
def zdA (k : ℕ) : ℂ :=
  ((3 / 2 : ℂ) ^ zdBlock k) * ((-1 : ℂ) ^ zdOffset k) *
    ((Nat.choose (2 * zdBlock k) (zdOffset k) : ℕ) : ℂ)

/-- Definitional unfolding of `zdA`. -/
theorem zdA_def (k : ℕ) :
    zdA k =
      ((3 / 2 : ℂ) ^ zdBlock k) * ((-1 : ℂ) ^ zdOffset k) *
        ((Nat.choose (2 * zdBlock k) (zdOffset k) : ℕ) : ℂ) := by
  rw [zdA]

/-- Pointwise evaluation formula for `zdA` in `simp`-normal form. -/
@[simp]
theorem zdA_apply (k : ℕ) :
    zdA k =
      ((3 / 2 : ℂ) ^ Nat.sqrt (k + 1)) * ((-1 : ℂ) ^ ((k + 1) - (Nat.sqrt (k + 1)) ^ 2)) *
        ((Nat.choose (2 * Nat.sqrt (k + 1)) ((k + 1) - (Nat.sqrt (k + 1)) ^ 2) : ℕ) : ℂ) := by
  rw [zdA, zdBlock_def, zdOffset_apply]

private theorem zdBlock_pos (k : ℕ) : 1 ≤ zdBlock k := by
  rw [zdBlock_def]
  exact Nat.sqrt_pos.mpr (Nat.succ_pos k)

private theorem sq_zdBlock_le (k : ℕ) : (zdBlock k) ^ 2 ≤ k + 1 := by
  rw [zdBlock_def, sq]
  exact Nat.sqrt_le (k + 1)

private theorem lt_sq_zdBlock_succ (k : ℕ) : k + 1 < (zdBlock k + 1) ^ 2 := by
  rw [zdBlock_def, sq]
  exact Nat.lt_succ_sqrt (k + 1)

private theorem zdOffset_le (k : ℕ) : zdOffset k ≤ 2 * zdBlock k := by
  have hle : (zdBlock k) ^ 2 ≤ k + 1 := sq_zdBlock_le k
  have hlt : k + 1 < (zdBlock k + 1) ^ 2 := lt_sq_zdBlock_succ k
  have hsq : (zdBlock k + 1) ^ 2 = (zdBlock k) ^ 2 + 2 * zdBlock k + 1 := by ring
  rw [zdOffset_def]
  omega

private theorem sq_zdBlock_add_zdOffset (k : ℕ) : (zdBlock k) ^ 2 + zdOffset k = k + 1 := by
  rw [zdOffset_def]
  exact Nat.add_sub_of_le (sq_zdBlock_le k)

private def zdIndex (m j : ℕ) : ℕ :=
  (m + 1) ^ 2 + j - 1

private theorem zdIndex_add_one (m j : ℕ) : zdIndex m j + 1 = (m + 1) ^ 2 + j := by
  have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
  dsimp only [zdIndex]
  omega

private theorem zdBlock_zdIndex {m j : ℕ} (hj : j ≤ 2 * (m + 1)) :
    zdBlock (zdIndex m j) = m + 1 := by
  rw [zdBlock_def, zdIndex_add_one]
  set s := Nat.sqrt ((m + 1) ^ 2 + j)
  have hs_le : s * s ≤ (m + 1) ^ 2 + j := Nat.sqrt_le ((m + 1) ^ 2 + j)
  have hs_lt : (m + 1) ^ 2 + j < (s + 1) * (s + 1) := Nat.lt_succ_sqrt ((m + 1) ^ 2 + j)
  have hupper : (m + 1) ^ 2 + j < (m + 2) * (m + 2) := by nlinarith
  have hge : m + 1 ≤ s := by
    by_contra hlt
    push Not at hlt
    have hs1 : s + 1 ≤ m + 1 := hlt
    have hmul : (s + 1) * (s + 1) ≤ (m + 1) ^ 2 := by nlinarith
    omega
  have hle : s ≤ m + 1 := by
    by_contra hgt
    push Not at hgt
    have hm2 : m + 2 ≤ s := hgt
    have hmul : (m + 2) * (m + 2) ≤ s * s := by nlinarith
    omega
  exact le_antisymm hle hge

private theorem zdOffset_zdIndex {m j : ℕ} (hj : j ≤ 2 * (m + 1)) :
    zdOffset (zdIndex m j) = j := by
  rw [zdOffset_def, zdBlock_zdIndex hj, zdIndex_add_one]
  omega

private theorem zdN_zdIndex {m j : ℕ} (hj : j ≤ 2 * (m + 1)) :
    zdN (zdIndex m j) = 10 * (m + 1) ^ 3 + j := by
  rw [zdN_def, zdBlock_zdIndex hj, zdOffset_zdIndex hj]

private theorem zdA_zdIndex {m j : ℕ} (hj : j ≤ 2 * (m + 1)) :
    zdA (zdIndex m j) =
      ((3 / 2 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ j) *
        ((Nat.choose (2 * (m + 1)) j : ℕ) : ℂ) := by
  rw [zdA_def, zdBlock_zdIndex hj, zdOffset_zdIndex hj]

/-! ### Standing properties: monotonicity, positivity, and nonvanishing -/

/-- The exponent sequence `zdN` is strictly increasing. -/
theorem zdN_strictMono : StrictMono zdN := by
  intro k₁ k₂ hk
  have hm : zdBlock k₁ ≤ zdBlock k₂ := by
    rw [zdBlock_def, zdBlock_def]
    exact Nat.sqrt_le_sqrt (Nat.succ_le_succ hk.le)
  rw [zdN_def, zdN_def]
  rcases hm.eq_or_lt with hm_eq | hm_lt
  · have h1 := sq_zdBlock_add_zdOffset k₁
    have h2 := sq_zdBlock_add_zdOffset k₂
    rw [hm_eq] at h1 ⊢
    have hoff : zdOffset k₁ < zdOffset k₂ := by omega
    omega
  · have hm1 : zdBlock k₁ + 1 ≤ zdBlock k₂ := hm_lt
    have hoff : zdOffset k₁ ≤ 2 * zdBlock k₁ := zdOffset_le k₁
    have hstep : 10 * (zdBlock k₁) ^ 3 + 2 * zdBlock k₁ < 10 * (zdBlock k₁ + 1) ^ 3 := by
      nlinarith
    have hpow : (zdBlock k₁ + 1) ^ 3 ≤ (zdBlock k₂) ^ 3 := Nat.pow_le_pow_left hm1 3
    omega

/-- Every exponent `zdN k` is strictly positive. -/
theorem zdN_pos (k : ℕ) : 0 < zdN k := by
  rw [zdN_def]
  have h1 : 1 ≤ zdBlock k := zdBlock_pos k
  have h2 : 1 ≤ (zdBlock k) ^ 3 := Nat.one_le_pow 3 (zdBlock k) h1
  omega

/-- Every coefficient `zdA k` is nonzero. -/
theorem zdA_ne_zero (k : ℕ) : zdA k ≠ 0 := by
  rw [zdA_def]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (by norm_num)
  · exact Nat.cast_ne_zero.mpr (Nat.choose_pos (zdOffset_le k)).ne'

/-! ### Block summation, unit-disc convergence, and evaluation identity -/

private theorem sum_range_block_eq {E : Type*} [AddCommMonoid E] (g : ℕ → E) (M : ℕ) :
    (∑ k ∈ Finset.range ((M + 1) ^ 2 - 1), g k) =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range (2 * (m + 1) + 1), g (zdIndex m j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
    have hsq : (M + 1 + 1) ^ 2 = (M + 1) ^ 2 + (2 * (M + 1) + 1) := by ring
    have hlen : (M + 1 + 1) ^ 2 - 1 = ((M + 1) ^ 2 - 1) + (2 * (M + 1) + 1) := by omega
    rw [hlen, Finset.sum_range_add, ih]
    have hcongr_sum :
        (∑ j ∈ Finset.range (2 * (M + 1) + 1), g ((M + 1) ^ 2 - 1 + j)) =
          ∑ j ∈ Finset.range (2 * (M + 1) + 1), g (zdIndex M j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [zdIndex]
      rw [show (M + 1) ^ 2 - 1 + j = (M + 1) ^ 2 + j - 1 by omega]
    rw [hcongr_sum]
    conv_rhs => rw [Finset.sum_range_succ]

private theorem sum_block_eq (m : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (2 * (m + 1) + 1),
        zdA (zdIndex m j) * z ^ zdN (zdIndex m j)) =
      (3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3) * (1 - z) ^ (2 * (m + 1)) := by
  have hcongr :
      (∑ j ∈ Finset.range (2 * (m + 1) + 1),
          zdA (zdIndex m j) * z ^ zdN (zdIndex m j)) =
        ∑ j ∈ Finset.range (2 * (m + 1) + 1),
          ((3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3)) *
            ((-z) ^ j * (1 : ℂ) ^ (2 * (m + 1) - j) *
              ((Nat.choose (2 * (m + 1)) j : ℕ) : ℂ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zdA_zdIndex hj_le, zdN_zdIndex hj_le, pow_add, one_pow, mul_one, neg_eq_neg_one_mul,
      mul_pow]
    ring
  rw [hcongr, ← Finset.mul_sum, ← add_pow (-z) (1 : ℂ) (2 * (m + 1))]
  rw [show -z + (1 : ℂ) = 1 - z by ring]

private theorem sum_norm_block_le (m : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (2 * (m + 1) + 1),
        ‖zdA (zdIndex m j) * z ^ zdN (zdIndex m j)‖) ≤
      (3 / 2 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) * (1 + ‖z‖) ^ (2 * (m + 1)) := by
  have hcongr :
      (∑ j ∈ Finset.range (2 * (m + 1) + 1),
          ‖zdA (zdIndex m j) * z ^ zdN (zdIndex m j)‖) =
        ∑ j ∈ Finset.range (2 * (m + 1) + 1),
          ((3 / 2 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3)) *
            (‖z‖ ^ j * (1 : ℝ) ^ (2 * (m + 1) - j) *
              ((Nat.choose (2 * (m + 1)) j : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zdA_zdIndex hj_le, zdN_zdIndex hj_le, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow, Complex.norm_natCast, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
      show ‖(-1 : ℂ)‖ = (1 : ℝ) by norm_num, one_pow, mul_one, pow_add, one_pow, mul_one]
    ring
  rw [hcongr, ← Finset.mul_sum, ← add_pow ‖z‖ (1 : ℝ) (2 * (m + 1)), add_comm ‖z‖ 1]

private theorem summable_six_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ (6 : ℝ) ^ (m + 1) * r ^ (10 * (m + 1) ^ 3) := by
  have htend : Tendsto (fun m : ℕ ↦ (6 : ℝ) * r ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (6 : ℝ)
  have hev : ∀ᶠ m : ℕ in atTop, (6 : ℝ) * r ^ m < 1 / 2 :=
    (tendsto_order.1 htend).2 (1 / 2) (by norm_num)
  rw [← Nat.cofinite_eq_atTop] at hev
  have hgeom0 : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) := by
    simpa [pow_succ] using hgeom0.mul_right (1 / 2 : ℝ)
  refine Summable.of_norm_bounded_eventually hgeom ?_
  filter_upwards [hev] with m hm
  have hnn : 0 ≤ (6 : ℝ) ^ (m + 1) * r ^ (10 * (m + 1) ^ 3) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hexp : m ≤ 10 * (m + 1) ^ 2 := by nlinarith
  have hpow_r : r ^ (10 * (m + 1) ^ 2) ≤ r ^ m := pow_le_pow_of_le_one hr0 hr1.le hexp
  have hbase_nn : 0 ≤ (6 : ℝ) * r ^ (10 * (m + 1) ^ 2) := by positivity
  have hbase_le : (6 : ℝ) * r ^ (10 * (m + 1) ^ 2) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hpow_r (by norm_num)).trans hm.le
  have hpow_eq : (6 : ℝ) ^ (m + 1) * r ^ (10 * (m + 1) ^ 3) =
      ((6 : ℝ) * r ^ (10 * (m + 1) ^ 2)) ^ (m + 1) := by
    rw [mul_pow, ← pow_mul, show 10 * (m + 1) ^ 2 * (m + 1) = 10 * (m + 1) ^ 3 by ring]
  rw [hpow_eq]
  exact pow_le_pow_left₀ hbase_nn hbase_le (m + 1)

private theorem zdA_norm_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ ‖zdA k * z ^ zdN k‖ := by
  have hsum6 : Summable fun m : ℕ ↦ (6 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) :=
    summable_six_mul_pow (norm_nonneg z) hz
  refine summable_of_sum_range_le (c := ∑' m : ℕ, (6 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3))
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
  let M : ℕ := Nat.sqrt (N + 1)
  have hN_lt : N + 1 < (M + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt (N + 1)
  have hN_le : N ≤ (M + 1) ^ 2 - 1 := by omega
  have hsub : Finset.range N ⊆ Finset.range ((M + 1) ^ 2 - 1) :=
    Finset.range_mono hN_le
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans ?_
  rw [sum_range_block_eq]
  have hblock : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * (m + 1) + 1),
          ‖zdA (zdIndex m j) * z ^ zdN (zdIndex m j)‖) ≤
        (6 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) := fun m ↦ by
    refine (sum_norm_block_le m z).trans ?_
    have h1z : (1 + ‖z‖) ^ (2 * (m + 1)) ≤ (4 : ℝ) ^ (m + 1) := by
      rw [pow_mul]
      have hsq : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
      exact pow_le_pow_left₀ (by positivity) hsq (m + 1)
    have hmul : (3 / 2 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) * (1 + ‖z‖) ^ (2 * (m + 1)) ≤
        (3 / 2 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) * (4 : ℝ) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left h1z (by positivity)
    refine hmul.trans_eq ?_
    rw [mul_right_comm, ← mul_pow]
    norm_num
  exact (Finset.sum_le_sum fun m _ ↦ hblock m).trans
    (hsum6.sum_le_tsum (Finset.range M) fun m _ ↦ by positivity)

/-- The counterexample power series converges on the open unit disc. -/
theorem zdA_hasUnitDiscConvergence : HasUnitDiscConvergence zdA zdN :=
  hasUnitDiscConvergence_iff.mpr fun _ hz ↦ (zdA_norm_summable hz).of_norm

/-- On the open unit disc, `seriesEval zdA zdN z` equals the block series
`∑' m : ℕ, (3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3) * (1 - z) ^ (2 * (m + 1))`. -/
theorem zd_seriesEval_eq_tsum_blocks {z : ℂ} (hz : ‖z‖ < 1) :
    seriesEval zdA zdN z =
      ∑' m : ℕ, (3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3) * (1 - z) ^ (2 * (m + 1)) := by
  let B : ℕ → ℂ := fun m ↦
    (3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3) * (1 - z) ^ (2 * (m + 1))
  have hsum_k : Summable fun k : ℕ ↦ zdA k * z ^ zdN k :=
    (hasUnitDiscConvergence_def zdA zdN).mp zdA_hasUnitDiscConvergence z hz
  have hsum6 : Summable fun m : ℕ ↦ (6 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) :=
    summable_six_mul_pow (norm_nonneg z) hz
  have hsum_B : Summable B := by
    refine Summable.of_norm_bounded hsum6 fun m ↦ ?_
    dsimp only [B]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
    have h1z : ‖1 - z‖ ≤ 2 := by
      have htri : ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      rw [norm_one] at htri
      linarith
    have hpow : ‖1 - z‖ ^ (2 * (m + 1)) ≤ (4 : ℝ) ^ (m + 1) := by
      rw [pow_mul]
      have hsq : ‖1 - z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - z)]
      exact pow_le_pow_left₀ (by positivity) hsq (m + 1)
    have hmul :
        (3 / 2 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) * ‖1 - z‖ ^ (2 * (m + 1)) ≤
          (3 / 2 : ℝ) ^ (m + 1) * ‖z‖ ^ (10 * (m + 1) ^ 3) * (4 : ℝ) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    refine hmul.trans_eq ?_
    rw [mul_right_comm, ← mul_pow]
    norm_num
  have htend_N :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, zdA k * z ^ zdN k)
        atTop (𝓝 (seriesEval zdA zdN z)) := by
    rw [seriesEval_def]
    exact hsum_k.hasSum.tendsto_sum_nat
  have htend_idx : Tendsto (fun M : ℕ ↦ (M + 1) ^ 2 - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ ?_⟩
    have hle : m ≤ (m + 1) ^ 2 - 1 := by
      have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega
    exact hm.trans hle
  have htend_sub :
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, B m) atTop (𝓝 (seriesEval zdA zdN z)) := by
    have hcomp := htend_N.comp htend_idx
    have heq : (fun M : ℕ ↦ ∑ k ∈ Finset.range ((M + 1) ^ 2 - 1), zdA k * z ^ zdN k) =
        fun M : ℕ ↦ ∑ m ∈ Finset.range M, B m := by
      ext M
      rw [sum_range_block_eq]
      exact Finset.sum_congr rfl fun m _ ↦ sum_block_eq m z
    rwa [Function.comp_def, heq] at hcomp
  exact tendsto_nhds_unique htend_sub hsum_B.hasSum.tendsto_sum_nat

/-! ### Unbounded coefficients and zero-density exponents -/

/-- The coefficients `zdA` are unbounded along the block heads `k = (m + 1) ^ 2 - 1`. -/
theorem zdA_unbounded : ¬ BddAbove (Set.range fun k : ℕ ↦ ‖zdA k‖) := by
  rintro ⟨C, hC⟩
  have htend : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend (C + 1)).exists
  have hmem : ‖zdA (zdIndex m 0)‖ ≤ C := hC ⟨zdIndex m 0, rfl⟩
  have hval : ‖zdA (zdIndex m 0)‖ = (3 / 2 : ℝ) ^ (m + 1) := by
    rw [zdA_zdIndex (Nat.zero_le _), pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
      mul_one, norm_pow, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
  linarith only [hm, hmem, hval]

/-- The exponent sequence `zdN` has zero density: `(k + 1) / zdN k → 0`. -/
theorem zdN_hasZeroDensity : HasZeroDensity zdN := by
  rw [hasZeroDensity_def]
  have hblock_top : Tendsto (fun k : ℕ ↦ (zdBlock k : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun M ↦ ?_)
    refine ⟨M ^ 2, fun k hk ↦ ?_⟩
    rw [zdBlock_def]
    by_contra hlt
    push Not at hlt
    have hlt' : Nat.sqrt (k + 1) + 1 ≤ M := hlt
    have hsqrt := Nat.lt_succ_sqrt (k + 1)
    rw [Nat.succ_eq_add_one] at hsqrt
    have hsq : (Nat.sqrt (k + 1) + 1) * (Nat.sqrt (k + 1) + 1) ≤ M ^ 2 := by nlinarith
    omega
  have hdom : Tendsto (fun k : ℕ ↦ (2 / 5 : ℝ) / (zdBlock k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hblock_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun k ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
  have hm1 : 1 ≤ zdBlock k := zdBlock_pos k
  have hm_pos : (0 : ℝ) < (zdBlock k : ℝ) := by exact_mod_cast hm1
  have hlt_sq : k + 1 < (zdBlock k + 1) ^ 2 := lt_sq_zdBlock_succ k
  have hle_4sq : k + 1 ≤ 4 * (zdBlock k) ^ 2 := by
    have h1 : zdBlock k + 1 ≤ 2 * zdBlock k := by omega
    have h2 : (zdBlock k + 1) ^ 2 ≤ (2 * zdBlock k) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hzdN_ge : 10 * (zdBlock k) ^ 3 ≤ zdN k := by
    rw [zdN_def]
    exact Nat.le_add_right _ _
  have hzdN_pos : (0 : ℝ) < (zdN k : ℝ) := by exact_mod_cast zdN_pos k
  have hk_real : ((k + 1 : ℕ) : ℝ) ≤ 4 * (zdBlock k : ℝ) ^ 2 := by exact_mod_cast hle_4sq
  have hn_real : 10 * (zdBlock k : ℝ) ^ 3 ≤ (zdN k : ℝ) := by exact_mod_cast hzdN_ge
  calc ((k + 1 : ℕ) : ℝ) / (zdN k : ℝ)
      ≤ (4 * (zdBlock k : ℝ) ^ 2) / (zdN k : ℝ) :=
        div_le_div_of_nonneg_right hk_real hzdN_pos.le
    _ ≤ (4 * (zdBlock k : ℝ) ^ 2) / (10 * (zdBlock k : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn_real
    _ = (2 / 5 : ℝ) / (zdBlock k : ℝ) := by
        have hm_ne : (zdBlock k : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm_ne]
        ring

/-! ### Weak regularity at `1` and formal refutations -/

private theorem pow_five_mul_one_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 5 * (1 - r) ≤ 1 / 4 := by
  by_cases hr34 : r ≤ 3 / 4
  · have hpow : r ^ 5 ≤ (3 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ hr0 hr34 5
    have hnum : (3 / 4 : ℝ) ^ 5 ≤ 1 / 4 := by norm_num
    nlinarith [pow_nonneg hr0 5]
  · push Not at hr34
    have hpow : r ^ 5 ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith [pow_nonneg hr0 5]

private theorem norm_one_sub_circleExp_le (θ : ℝ) :
    ‖1 - (Circle.exp θ : ℂ)‖ ≤ |θ| := by
  rw [norm_sub_rev, norm_circleExp_sub_one]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith only [hsin]

private theorem norm_seriesEval_zd_le_three_fifths {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hθ : |θ| < 1 / 4) :
    ‖seriesEval zdA zdN ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤ 3 / 5 := by
  let z : ℂ := (r : ℂ) * (Circle.exp θ : ℂ)
  have hz_norm : ‖z‖ = r := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hz : ‖z‖ < 1 := by rwa [hz_norm]
  rw [zd_seriesEval_eq_tsum_blocks hz]
  have hr5_le : r ^ 5 * ‖1 - z‖ ≤ 1 / 2 := by
    have hdecomp : 1 - z = (1 - (r : ℂ)) + (r : ℂ) * (1 - (Circle.exp θ : ℂ)) := by
      dsimp only [z]
      ring
    have htri : ‖1 - z‖ ≤ (1 - r) + r * ‖1 - (Circle.exp θ : ℂ)‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      have h1r : ‖1 - (r : ℂ)‖ = 1 - r := by
        rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
      rw [h1r, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hpow6 : r ^ 6 ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have h6_le : r ^ 6 * ‖1 - (Circle.exp θ : ℂ)‖ ≤ 1 / 4 := by
      have h1 : ‖1 - (Circle.exp θ : ℂ)‖ ≤ 1 / 4 := (norm_one_sub_circleExp_le θ).trans hθ.le
      nlinarith [pow_nonneg hr0.le 6, norm_nonneg (1 - (Circle.exp θ : ℂ))]
    have h5_le : r ^ 5 * (1 - r) ≤ 1 / 4 := pow_five_mul_one_sub_le hr0.le hr1.le
    have hmul := mul_le_mul_of_nonneg_left htri (pow_nonneg hr0.le 5)
    have hr56 : r ^ 5 * ((1 - r) + r * ‖1 - (Circle.exp θ : ℂ)‖) =
        r ^ 5 * (1 - r) + r ^ 6 * ‖1 - (Circle.exp θ : ℂ)‖ := by ring
    linarith only [hmul, hr56, h5_le, h6_le]
  have hbase : (3 / 2 : ℝ) * (r ^ 10 * ‖1 - z‖ ^ 2) ≤ 3 / 8 := by
    have hsq : (r ^ 5 * ‖1 - z‖) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr5_le 2
    have hsq_eq : (r ^ 5 * ‖1 - z‖) ^ 2 = r ^ 10 * ‖1 - z‖ ^ 2 := by ring
    linarith only [hsq, hsq_eq]
  have hterm : ∀ m : ℕ,
      ‖(3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3) * (1 - z) ^ (2 * (m + 1))‖ ≤
        (3 / 8 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hz_norm,
      show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
    have hm1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hexp : 10 * (m + 1) ≤ 10 * (m + 1) ^ 3 := by nlinarith
    have hpow_r : r ^ (10 * (m + 1) ^ 3) ≤ r ^ (10 * (m + 1)) :=
      pow_le_pow_of_le_one hr0.le hr1.le hexp
    have hpow_r' : r ^ (10 * (m + 1) ^ 3) ≤ (r ^ 10) ^ (m + 1) := by
      rwa [← pow_mul]
    have h1z_pow : ‖1 - z‖ ^ (2 * (m + 1)) = (‖1 - z‖ ^ 2) ^ (m + 1) := by
      rw [pow_mul]
    rw [h1z_pow]
    have hmul :
        (3 / 2 : ℝ) ^ (m + 1) * r ^ (10 * (m + 1) ^ 3) * (‖1 - z‖ ^ 2) ^ (m + 1) ≤
          (3 / 2 : ℝ) ^ (m + 1) * (r ^ 10) ^ (m + 1) * (‖1 - z‖ ^ 2) ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r' (by positivity))
        (by positivity)
    have hprod_eq :
        (3 / 2 : ℝ) ^ (m + 1) * (r ^ 10) ^ (m + 1) * (‖1 - z‖ ^ 2) ^ (m + 1) =
          ((3 / 2 : ℝ) * (r ^ 10 * ‖1 - z‖ ^ 2)) ^ (m + 1) := by
      rw [mul_assoc, ← mul_pow, ← mul_pow]
    exact hmul.trans (hprod_eq ▸ pow_le_pow_left₀ (by positivity) hbase (m + 1))
  have hsum38 : Summable fun m : ℕ ↦ (3 / 8 : ℝ) ^ (m + 1) := by
    have hgeom0 : Summable fun m : ℕ ↦ (3 / 8 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ] using hgeom0.mul_right (3 / 8 : ℝ)
  have hsum_norm : Summable fun m : ℕ ↦
      ‖(3 / 2 : ℂ) ^ (m + 1) * z ^ (10 * (m + 1) ^ 3) * (1 - z) ^ (2 * (m + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum38
  have htsum_eq : ∑' m : ℕ, (3 / 8 : ℝ) ^ (m + 1) = 3 / 5 := by
    have hgeom : ∑' m : ℕ, (3 / 8 : ℝ) ^ m = (1 - (3 / 8 : ℝ))⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    simp_rw [pow_succ']
    rw [tsum_mul_left, hgeom]
    norm_num
  exact (norm_tsum_le_tsum_norm hsum_norm).trans ((hsum_norm.tsum_le_tsum hterm hsum38).trans_eq
    htsum_eq)

/-- `1 : Circle` is a weak regular point of the counterexample series `seriesEval zdA zdN`. -/
theorem zd_isWeakRegularPoint_one : IsWeakRegularPoint zdA zdN 1 := by
  rw [isWeakRegularPoint_iff]
  let ε : ℝ := 2 * Real.sin (1 / 8)
  have hε : 0 < ε :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi]))
  refine ⟨ε, hε, 3 / 5, fun r hr0 hr1 ↦ ?_⟩
  have hcont : Continuous fun w : Circle ↦ ‖seriesEval zdA zdN ((r : ℂ) * (w : ℂ))‖ := by
    refine ((continuousOn_seriesEval zdN_strictMono zdA_hasUnitDiscConvergence).comp_continuous
      (continuous_const.mul continuous_subtype_val) fun w ↦ ?_).norm
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(r : ℂ) * (w : ℂ)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      show ‖(w : ℂ)‖ = 1 from Circle.norm_coe w, mul_one]
    exact hr1
  have hint : Integrable (fun w : Circle ↦ ‖seriesEval zdA zdN ((r : ℂ) * (w : ℂ))‖)
      (TauCeti.haarProb Circle) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have harc_eq : circleArc (1 : Circle) ε = Circle.centeredArc (1 / 4) := by
    rw [circleArc_def, Circle.coe_one]
    have h14_pos : (0 : ℝ) < 1 / 4 := by norm_num
    have h14_pi : (1 / 4 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have h_eq := circleArc_one_eq_centeredArc h14_pos h14_pi
    rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at h_eq
    exact h_eq
  have hbd : ∀ w ∈ circleArc (1 : Circle) ε,
      ‖seriesEval zdA zdN ((r : ℂ) * (w : ℂ))‖ ≤ 3 / 5 := fun w hw ↦ by
    rw [harc_eq, Circle.mem_centeredArc (by linarith [Real.two_le_pi])] at hw
    have hle := norm_seriesEval_zd_le_three_fifths hr0 hr1 hw
    rwa [Circle.exp_arg] at hle
  refine (MeasureTheory.setIntegral_mono_on hint.integrableOn
    (integrable_const (3 / 5 : ℝ)).integrableOn
    (isOpen_circleArc 1 ε).measurableSet hbd).trans ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  have hmeas_le : (TauCeti.haarProb Circle).real (circleArc (1 : Circle) ε) ≤ 1 :=
    measureReal_le_one
  nlinarith only [hmeas_le]

/-- Not every point on `Circle` is a weak regular point of `seriesEval zdA zdN`. -/
theorem zd_not_forall_isWeakRegularPoint : ¬ ∀ w : Circle, IsWeakRegularPoint zdA zdN w :=
  fun hall ↦ zdA_unbounded
    (bddAbove_norm_coeff_of_forall_isWeakRegularPoint zdN_strictMono
      zdA_hasUnitDiscConvergence hall)

/-- Formal Case-2 refutation of Lemma 5.3 (`\label{zdLem}`, `main.tex:285-286`) under all
standing hypotheses. -/
theorem zdLem_refuted :
    ¬ (∀ (a : ℕ → ℂ) (n : ℕ → ℕ),
      StrictMono n → (∀ k, 0 < n k) → HasUnitDiscConvergence a n → (∀ k, a k ≠ 0) →
      HasZeroDensity n → IsWeakRegularPoint a n 1 →
      ∀ w : Circle, IsWeakRegularPoint a n w) :=
  fun h ↦ zd_not_forall_isWeakRegularPoint
    (h zdA zdN zdN_strictMono zdN_pos zdA_hasUnitDiscConvergence zdA_ne_zero
      zdN_hasZeroDensity zd_isWeakRegularPoint_one)

/-- Formal Case-2 refutation of the literal Section 6 main theorem (`main.tex:298-299`) under all
standing hypotheses. -/
theorem mainTheorem_literal_refuted :
    ¬ (∀ (a : ℕ → ℂ) (n : ℕ → ℕ),
      StrictMono n → (∀ k, 0 < n k) → HasUnitDiscConvergence a n → (∀ k, a k ≠ 0) →
      (HasZeroHarmonicDensity n ∨ HasZeroDensity n) →
      ¬ BddAbove (Set.range fun k : ℕ ↦ ‖a k‖) →
      HasStrongNaturalBoundary a n) :=
  fun h ↦ (hasStrongNaturalBoundary_def zdA zdN).mp
    (h zdA zdN zdN_strictMono zdN_pos zdA_hasUnitDiscConvergence zdA_ne_zero
      (Or.inr zdN_hasZeroDensity) zdA_unbounded) 1 zd_isWeakRegularPoint_one

end

end Papers.arxiv_2608_17197
