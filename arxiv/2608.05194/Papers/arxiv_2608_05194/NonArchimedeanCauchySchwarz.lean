module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean
   Cauchy-Schwarz Angle-Length and Chebyshev Arithmetic Mean Inequalities", arXiv:2608.05194
   (v1), https://arxiv.org/abs/2608.05194. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05194.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Non-Archimedean Cauchy-Schwarz Angle-Length Inequalities

This module formalizes the finite and infinite non-Archimedean Cauchy-Schwarz angle-length
inequalities and their reverse forms over non-Archimedean valued fields.

## Main declarations

- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_finite_left`: finite non-Archimedean
  Cauchy-Schwarz upper bound on `‖∑ j, a j * b j‖ ^ 2`.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_finite_right`: entrywise maximum bound
  on `max (‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖) (maxPairNormSq n a b)`.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_finite`: two-step finite
  non-Archimedean Cauchy-Schwarz angle-length inequality.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_reverse_finite`: finite reverse
  non-Archimedean Cauchy-Schwarz inequality bounding `‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖`.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_infinite`: infinite series version of
  the non-Archimedean Cauchy-Schwarz angle-length inequality for null sequences.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_reverse_infinite`: infinite series
  reverse non-Archimedean Cauchy-Schwarz inequality for null sequences.

## Source correspondence

- `CHEBYSHEV.tex` (arXiv:2608.05194v1):
  - Section 2, Theorem `\label{NACS}` (lines 258-280):
    `nonarchimedean_cauchy_schwarz_finite`, `nonarchimedean_cauchy_schwarz_finite_left`,
    `nonarchimedean_cauchy_schwarz_finite_right`.
  - Section 2, Theorem (lines 281-298): `nonarchimedean_cauchy_schwarz_reverse_finite`.
  - Section 2, Theorem (lines 300-309): `nonarchimedean_cauchy_schwarz_infinite`.
  - Section 2, Theorem (lines 310-319): `nonarchimedean_cauchy_schwarz_reverse_infinite`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter

open scoped Topology

namespace Papers.arxiv_2608_05194

section UltrametricHelpers

private lemma norm_sub_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.isNonarchimedean_norm x (-y)).trans_eq (by simp [norm_neg])

private lemma norm_finset_sum_le {ι K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.isNonarchimedean_norm (f a) (∑ i ∈ s, f i)).trans ?_
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sum_strictOrder_det_sq_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (n : ℕ) (a b : Fin n → K) :
    ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ ≤ maxPairNormSq n a b := by
  refine norm_finset_sum_le (strictOrderPairs n) _ (maxPairNormSq_nonneg n a b) fun p hp ↦ ?_
  rw [norm_pow]
  exact norm_det_sq_le_maxPairNormSq a b (mem_strictOrderPairs.mp hp)

end UltrametricHelpers

section FiniteCauchySchwarz

/-- First inequality of Theorem `NACS`: for `a, b : Fin n → K` over a non-Archimedean valued
field `K`,
`‖∑ j, a j * b j‖ ^ 2 ≤ max (‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖) (maxPairNormSq n a b)`. -/
theorem nonarchimedean_cauchy_schwarz_finite_left {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j * b j‖ ^ 2 ≤
      max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) := by
  have hlag : (∑ j : Fin n, a j * b j) ^ 2 =
      (∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) -
        ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 :=
    eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp (lagrange_identity n a b)).symm)
  calc ‖∑ j : Fin n, a j * b j‖ ^ 2
      = ‖(∑ j : Fin n, a j * b j) ^ 2‖ := (norm_pow _ 2).symm
    _ = ‖(∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) -
          ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [hlag]
    _ ≤ max ‖(∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2)‖
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ :=
        norm_sub_le_max _ _
    _ = max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖)
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [norm_mul]
    _ ≤ max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) :=
        max_le_max_left _ (norm_sum_strictOrder_det_sq_le n a b)

/-- Second inequality of Theorem `NACS`: the upper bound in the finite non-Archimedean
Cauchy-Schwarz inequality is bounded by `maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2`. -/
theorem nonarchimedean_cauchy_schwarz_finite_right {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) ≤
      maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2 := by
  refine max_le ?_ ?_
  · have ha : ‖∑ j : Fin n, a j ^ 2‖ ≤ maxEntryNorm n a ^ 2 := by
      refine norm_finset_sum_le Finset.univ _ (sq_nonneg _) fun j _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_maxEntryNorm n a j) 2
    have hb : ‖∑ k : Fin n, b k ^ 2‖ ≤ maxEntryNorm n b ^ 2 := by
      refine norm_finset_sum_le Finset.univ _ (sq_nonneg _) fun k _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_maxEntryNorm n b k) 2
    exact mul_le_mul ha hb (norm_nonneg _) (sq_nonneg _)
  · refine maxPairNormSq_le (by positivity) fun j k _ ↦ ?_
    have h1 : ‖a j * b k‖ ≤ maxEntryNorm n a * maxEntryNorm n b := by
      rw [norm_mul]
      exact mul_le_mul (norm_apply_le_maxEntryNorm n a j) (norm_apply_le_maxEntryNorm n b k)
        (norm_nonneg _) (maxEntryNorm_nonneg n a)
    have h2 : ‖a k * b j‖ ≤ maxEntryNorm n a * maxEntryNorm n b := by
      rw [norm_mul]
      exact mul_le_mul (norm_apply_le_maxEntryNorm n a k) (norm_apply_le_maxEntryNorm n b j)
        (norm_nonneg _) (maxEntryNorm_nonneg n a)
    have hdiff : ‖a j * b k - a k * b j‖ ≤ maxEntryNorm n a * maxEntryNorm n b :=
      (norm_sub_le_max _ _).trans (max_le h1 h2)
    calc ‖a j * b k - a k * b j‖ ^ 2
        ≤ (maxEntryNorm n a * maxEntryNorm n b) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      _ = maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2 := mul_pow _ _ 2

/-- **Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (finite form, Theorem `NACS`):
for `a, b : Fin n → K` over a non-Archimedean valued field `K`,
`‖∑ j, a j * b j‖ ^ 2 ≤ max (‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖) (maxPairNormSq n a b) ≤
  maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2`. -/
theorem nonarchimedean_cauchy_schwarz_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j * b j‖ ^ 2 ≤
        max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) ∧
      max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) ≤
        maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2 :=
  ⟨nonarchimedean_cauchy_schwarz_finite_left n a b,
    nonarchimedean_cauchy_schwarz_finite_right n a b⟩

/-- **Reverse Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (finite form):
for `a, b : Fin n → K` over a non-Archimedean valued field `K`,
`‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖ ≤ max (‖∑ j, a j * b j‖ ^ 2) (maxPairNormSq n a b)`. -/
theorem nonarchimedean_cauchy_schwarz_reverse_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖ ≤
      max (‖∑ j : Fin n, a j * b j‖ ^ 2) (maxPairNormSq n a b) := by
  have hlag : (∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) =
      (∑ j : Fin n, a j * b j) ^ 2 +
        ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 :=
    (sub_eq_iff_eq_add.mp (lagrange_identity n a b)).trans (add_comm _ _)
  calc ‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖
      = ‖(∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2)‖ := (norm_mul _ _).symm
    _ = ‖(∑ j : Fin n, a j * b j) ^ 2 +
          ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [hlag]
    _ ≤ max ‖(∑ j : Fin n, a j * b j) ^ 2‖
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ :=
        IsUltrametricDist.isNonarchimedean_norm _ _
    _ = max (‖∑ j : Fin n, a j * b j‖ ^ 2)
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [norm_pow]
    _ ≤ max (‖∑ j : Fin n, a j * b j‖ ^ 2) (maxPairNormSq n a b) :=
        max_le_max_left _ (norm_sum_strictOrder_det_sq_le n a b)

end FiniteCauchySchwarz

section InfiniteCauchySchwarz

private lemma summable_of_tendsto_atTop_zero {K : Type*} [NormedAddCommGroup K]
    [IsUltrametricDist K] [CompleteSpace K] {f : ℕ → K} (hf : Tendsto f atTop (𝓝 0)) :
    Summable f := by
  rw [← Nat.cofinite_eq_atTop] at hf
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf

private lemma tendsto_fin_sum_norm_sq {K : Type*} [NormedAddCommGroup K] {f : ℕ → K}
    (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ‖∑ j : Fin N, f j‖ ^ 2) atTop (𝓝 (‖∑' j : ℕ, f j‖ ^ 2)) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ j : Fin N, f j) atTop (𝓝 (∑' j : ℕ, f j)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hf.hasSum.tendsto_sum_nat
  exact (h1.norm).pow 2

private lemma tendsto_fin_sum_norm_mul {K : Type*} [NormedAddCommGroup K] {f g : ℕ → K}
    (hf : Summable f) (hg : Summable g) :
    Tendsto (fun N : ℕ ↦ ‖∑ j : Fin N, f j‖ * ‖∑ k : Fin N, g k‖) atTop
      (𝓝 (‖∑' j : ℕ, f j‖ * ‖∑' k : ℕ, g k‖)) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ j : Fin N, f j) atTop (𝓝 (∑' j : ℕ, f j)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hf.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ ↦ ∑ k : Fin N, g k) atTop (𝓝 (∑' k : ℕ, g k)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hg.hasSum.tendsto_sum_nat
  exact h1.norm.mul h2.norm

/-- **Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (infinite series form):
for null sequences `a, b : ℕ → K` in a complete non-Archimedean valued field `K`,
`‖∑' j, a j * b j‖ ^ 2 ≤ max (‖∑' j, a j ^ 2‖ * ‖∑' k, b k ^ 2‖) (iSupPairNormSq a b)`. -/
theorem nonarchimedean_cauchy_schwarz_infinite {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a b : ℕ → K)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, a j * b j‖ ^ 2 ≤
      max (‖∑' j : ℕ, a j ^ 2‖ * ‖∑' k : ℕ, b k ^ 2‖) (iSupPairNormSq a b) := by
  have hab_lim : Tendsto (fun j : ℕ ↦ a j * b j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul, mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp ha).mul (tendsto_zero_iff_norm_tendsto_zero.mp hb)
  have ha2_lim : Tendsto (fun j : ℕ ↦ a j ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_zero_iff_norm_tendsto_zero.mp ha).pow 2
  have hb2_lim : Tendsto (fun k : ℕ ↦ b k ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_zero_iff_norm_tendsto_zero.mp hb).pow 2
  have hab_sum : Summable (fun j : ℕ ↦ a j * b j) := summable_of_tendsto_atTop_zero hab_lim
  have ha2_sum : Summable (fun j : ℕ ↦ a j ^ 2) := summable_of_tendsto_atTop_zero ha2_lim
  have hb2_sum : Summable (fun k : ℕ ↦ b k ^ 2) := summable_of_tendsto_atTop_zero hb2_lim
  have hbdd := bddAbove_pairNormSq_of_tendsto_zero ha hb
  refine le_of_tendsto_of_tendsto (tendsto_fin_sum_norm_sq hab_sum)
    ((tendsto_fin_sum_norm_mul ha2_sum hb2_sum).max tendsto_const_nhds)
    (Eventually.of_forall fun N ↦ ?_)
  exact (nonarchimedean_cauchy_schwarz_finite_left N (fun j : Fin N ↦ a j)
    (fun j : Fin N ↦ b j)).trans
    (max_le_max_left _ (maxPairNormSq_le_iSupPairNormSq hbdd N))

/-- **Reverse Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (infinite series form):
for null sequences `a, b : ℕ → K` in a complete non-Archimedean valued field `K`,
`‖∑' j, a j ^ 2‖ * ‖∑' k, b k ^ 2‖ ≤ max (‖∑' j, a j * b j‖ ^ 2) (iSupPairNormSq a b)`. -/
theorem nonarchimedean_cauchy_schwarz_reverse_infinite {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a b : ℕ → K)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, a j ^ 2‖ * ‖∑' k : ℕ, b k ^ 2‖ ≤
      max (‖∑' j : ℕ, a j * b j‖ ^ 2) (iSupPairNormSq a b) := by
  have hab_lim : Tendsto (fun j : ℕ ↦ a j * b j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul, mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp ha).mul (tendsto_zero_iff_norm_tendsto_zero.mp hb)
  have ha2_lim : Tendsto (fun j : ℕ ↦ a j ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_zero_iff_norm_tendsto_zero.mp ha).pow 2
  have hb2_lim : Tendsto (fun k : ℕ ↦ b k ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_zero_iff_norm_tendsto_zero.mp hb).pow 2
  have hab_sum : Summable (fun j : ℕ ↦ a j * b j) := summable_of_tendsto_atTop_zero hab_lim
  have ha2_sum : Summable (fun j : ℕ ↦ a j ^ 2) := summable_of_tendsto_atTop_zero ha2_lim
  have hb2_sum : Summable (fun k : ℕ ↦ b k ^ 2) := summable_of_tendsto_atTop_zero hb2_lim
  have hbdd := bddAbove_pairNormSq_of_tendsto_zero ha hb
  refine le_of_tendsto_of_tendsto (tendsto_fin_sum_norm_mul ha2_sum hb2_sum)
    ((tendsto_fin_sum_norm_sq hab_sum).max tendsto_const_nhds)
    (Eventually.of_forall fun N ↦ ?_)
  exact (nonarchimedean_cauchy_schwarz_reverse_finite N (fun j : Fin N ↦ a j)
    (fun j : Fin N ↦ b j)).trans
    (max_le_max_left _ (maxPairNormSq_le_iSupPairNormSq hbdd N))

end InfiniteCauchySchwarz

end Papers.arxiv_2608_05194
