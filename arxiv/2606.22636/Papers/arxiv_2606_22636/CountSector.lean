module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.PathCoupling
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.GibbsAveraging

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Count Sector: One-Dimensional Sandwich Coupling and Bessel Spectral Gap

This module formalizes Section 5.2 (Lemmas 5.2 and 5.3) of Weibo Fu, Qian Qin, and Guanyang Wang,
*Spectral Gap for the Binary Fixed-Margin Swap Chain*, `arXiv:2606.22636`.

## Main Results

- `sandwichNorm`, `sandwichLaw`: normalized one-dimensional discrete convolution distribution
  `μ_s(t) ∝ u(t) v(s - t)` on `{0, ..., s}`.
- `sandwich_coupling` (Lemma 5.2): for positive log-concave sequences `u, v : ℕ → ℝ`, the laws
  `μ_s` and `μ_{s + 1}` admit a discrete quantile coupling supported on
  `{(a, b) | b = a ∨ b = a + 1}`.
- `Simplex3`, `besselWeight`, `besselDist`, `besselCoordProj`, `besselChain`: the three-coordinate
  simplex `Λ_N = {x ∈ ℕ³ : x₀ + x₁ + x₂ = N}`, the product Bessel distribution
  `π(x) ∝ ∏ i, (x_i! (x_i + δ_i)!)⁻¹`, the coordinate-resampling Gibbs projections `Q_i`, and
  their average `K = (Q_0 + Q_1 + Q_2) / 3`.
- `simplexDist`: the graph metric `d(x, y) = (1/2) ∑ i, |x_i - y_i|` on `Λ_N`.
- `besselChain_spectralGap_ge`, `besselChain_secondEigenvalueAbs_le`, `besselChain_l2Inner_le`
  (Lemma 5.3): path coupling via `sandwich_coupling` gives `gap(K) ≥ 1 / 3`,
  `secondEigenvalueAbs(K) ≤ 2 / 3`, and `⟪f, K f⟫_π ≤ (2 / 3) ⟪f, f⟫_π` for mean-zero `f`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

section SandwichCoupling

/-- Normalization constant `∑ t = 0..s, u t * v (s - t)` of the one-dimensional convolution
distribution at total `s`. -/
noncomputable def sandwichNorm (u v : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (s + 1), u t * v (s - t)

/-- Definitional equality for `sandwichNorm`. -/
theorem sandwichNorm_def (u v : ℕ → ℝ) (s : ℕ) :
    sandwichNorm u v s = ∑ t ∈ Finset.range (s + 1), u t * v (s - t) := by
  rfl

/-- The normalization constant `sandwichNorm u v s` is strictly positive for positive weights. -/
theorem sandwichNorm_pos {u v : ℕ → ℝ} (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (s : ℕ) :
    0 < sandwichNorm u v s := by
  rw [sandwichNorm_def]
  exact Finset.sum_pos (fun t _ ↦ mul_pos (hu t) (hv (s - t)))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos s)⟩

/-- Reversing the summation index swaps `u` and `v` in `sandwichNorm`. -/
theorem sandwichNorm_comm (u v : ℕ → ℝ) (s : ℕ) :
    sandwichNorm u v s = sandwichNorm v u s := by
  rw [sandwichNorm_def, sandwichNorm_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hsub : s + 1 - 1 - t = s - t := by omega
  have hsub2 : s - (s - t) = t := Nat.sub_sub_self hts
  rw [hsub, hsub2, mul_comm]

/-- Normalized one-dimensional convolution law `μ_s(t) = u(t) v(s - t) / Z_s` supported on
`{0, ..., s}` and extended by `0` for `t > s`. -/
noncomputable def sandwichLaw (u v : ℕ → ℝ) (s t : ℕ) : ℝ :=
  if t ≤ s then u t * v (s - t) / sandwichNorm u v s else 0

/-- Definitional equality for `sandwichLaw`. -/
theorem sandwichLaw_def (u v : ℕ → ℝ) (s : ℕ) :
    sandwichLaw u v s = fun t ↦ if t ≤ s then u t * v (s - t) / sandwichNorm u v s else 0 := by
  rfl

/-- Pointwise evaluation formula for `sandwichLaw`. -/
@[simp]
theorem sandwichLaw_apply (u v : ℕ → ℝ) (s t : ℕ) :
    sandwichLaw u v s t = if t ≤ s then u t * v (s - t) / sandwichNorm u v s else 0 := by
  rfl

/-- Every probability mass `sandwichLaw u v s t` is nonnegative for positive weights. -/
theorem sandwichLaw_nonneg {u v : ℕ → ℝ} (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (s t : ℕ) :
    0 ≤ sandwichLaw u v s t := by
  rw [sandwichLaw_apply]
  split_ifs
  · exact div_nonneg (mul_nonneg (hu t).le (hv (s - t)).le) (sandwichNorm_pos hu hv s).le
  · exact le_rfl

/-- `sandwichLaw u v s t` vanishes outside its support `{0, ..., s}`. -/
theorem sandwichLaw_eq_zero_of_gt (u v : ℕ → ℝ) {s t : ℕ} (ht : s < t) :
    sandwichLaw u v s t = 0 := by
  rw [sandwichLaw_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)

/-- The masses of `sandwichLaw u v s` sum to `1` over `{0, ..., s}`. -/
theorem sum_sandwichLaw {u v : ℕ → ℝ} (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (s : ℕ) :
    ∑ t ∈ Finset.range (s + 1), sandwichLaw u v s t = 1 := by
  have hsum :
      (∑ t ∈ Finset.range (s + 1), sandwichLaw u v s t) =
        (∑ t ∈ Finset.range (s + 1), u t * v (s - t)) / sandwichNorm u v s := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [sandwichLaw_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hts h)]
  rw [hsum, ← sandwichNorm_def, div_self (sandwichNorm_pos hu hv s).ne']

/-- Reversing the index swaps `u` and `v` in `sandwichLaw`. -/
theorem sandwichLaw_reflect (u v : ℕ → ℝ) {s t : ℕ} (ht : t ≤ s) :
    sandwichLaw u v s t = sandwichLaw v u s (s - t) := by
  rw [sandwichLaw_apply, sandwichLaw_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le s t) h),
    Nat.sub_sub_self ht, mul_comm, sandwichNorm_comm]

/-- Exclusive discrete cumulative distribution function `F^-(k) = ∑ t < k, μ t`. -/
noncomputable def discreteCdfPrev (μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, μ t

/-- Definitional equality for `discreteCdfPrev`. -/
theorem discreteCdfPrev_def (μ : ℕ → ℝ) :
    discreteCdfPrev μ = fun k ↦ ∑ t ∈ Finset.range k, μ t := by
  rfl

/-- Evaluation formula for `discreteCdfPrev`. -/
@[simp]
theorem discreteCdfPrev_apply (μ : ℕ → ℝ) (k : ℕ) :
    discreteCdfPrev μ k = ∑ t ∈ Finset.range k, μ t := by
  rfl

/-- Inclusive discrete cumulative distribution function `F(k) = ∑ t ≤ k, μ t`. -/
noncomputable def discreteCdf (μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (k + 1), μ t

/-- Definitional equality for `discreteCdf`. -/
theorem discreteCdf_def (μ : ℕ → ℝ) :
    discreteCdf μ = fun k ↦ ∑ t ∈ Finset.range (k + 1), μ t := by
  rfl

/-- Evaluation formula for `discreteCdf`. -/
@[simp]
theorem discreteCdf_apply (μ : ℕ → ℝ) (k : ℕ) :
    discreteCdf μ k = ∑ t ∈ Finset.range (k + 1), μ t := by
  rfl

private lemma discreteCdfPrev_mono {μ : ℕ → ℝ} (hμ : ∀ t, 0 ≤ μ t) :
    Monotone (discreteCdfPrev μ) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun t _ _ ↦ hμ t

private lemma discreteCdfPrev_sandwichLaw_eq_one {u v : ℕ → ℝ}
    (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) {s k : ℕ} (hk : s < k) :
    discreteCdfPrev (sandwichLaw u v s) k = 1 := by
  rw [discreteCdfPrev_apply, ← sum_sandwichLaw hu hv s]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hk)) fun t _ ht ↦ ?_
  exact sandwichLaw_eq_zero_of_gt u v (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using ht))

private lemma discreteCdfPrev_sandwichLaw_le_one {u v : ℕ → ℝ}
    (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (s k : ℕ) :
    discreteCdfPrev (sandwichLaw u v s) k ≤ 1 := by
  rcases le_or_gt k (s + 1) with hk | hk
  · calc
      discreteCdfPrev (sandwichLaw u v s) k
          ≤ discreteCdfPrev (sandwichLaw u v s) (s + 1) :=
            discreteCdfPrev_mono (sandwichLaw_nonneg hu hv s) hk
      _ = 1 := discreteCdfPrev_sandwichLaw_eq_one hu hv (Nat.lt_succ_self s)
  · rw [discreteCdfPrev_sandwichLaw_eq_one hu hv (Nat.lt_trans (Nat.lt_succ_self s) hk)]

/-- For a positive log-concave sequence `v`, the ratio `v (k + 1) / v k` is nonincreasing, written
in cleared-denominator form `v (b + 1) * v a ≤ v b * v (a + 1)` for `a ≤ b`. -/
theorem logConcave_cross_mul_le {v : ℕ → ℝ} (hv_pos : ∀ k, 0 < v k)
    (hv_lc : IsLogConcaveSeq v) {a b : ℕ} (hab : a ≤ b) :
    v (b + 1) * v a ≤ v b * v (a + 1) := by
  induction hab with
  | refl =>
    rw [mul_comm]
  | @step k hak ih =>
    have hstep : v k * v (k + 2) ≤ v (k + 1) ^ 2 :=
      (isLogConcaveSeq_iff_succ.mp hv_lc) k
    have hmul : v k * (v (k + 2) * v a) ≤ v k * (v (k + 1) * v (a + 1)) := by
      calc
        v k * (v (k + 2) * v a) = (v k * v (k + 2)) * v a := by ring
        _ ≤ v (k + 1) ^ 2 * v a := mul_le_mul_of_nonneg_right hstep (hv_pos a).le
        _ = v (k + 1) * (v (k + 1) * v a) := by ring
        _ ≤ v (k + 1) * (v k * v (a + 1)) := mul_le_mul_of_nonneg_left ih (hv_pos (k + 1)).le
        _ = v k * (v (k + 1) * v (a + 1)) := by ring
    exact le_of_mul_le_mul_left hmul (hv_pos k)

/-- Likelihood-ratio stochastic dominance `μ_s ⪯_st μ_{s + 1}` in CDF form:
`F_{s + 1}(k) ≤ F_s(k)` for every `k`. -/
theorem sandwichLaw_cdf_succ_le {u v : ℕ → ℝ} (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k)
    (hv_lc : IsLogConcaveSeq v) (s k : ℕ) :
    discreteCdf (sandwichLaw u v (s + 1)) k ≤ discreteCdf (sandwichLaw u v s) k := by
  by_cases hks : s ≤ k
  · have hrhs : discreteCdf (sandwichLaw u v s) k = 1 :=
      discreteCdfPrev_sandwichLaw_eq_one hu_pos hv_pos (Nat.lt_succ_of_le hks)
    rw [hrhs]
    exact discreteCdfPrev_sandwichLaw_le_one hu_pos hv_pos (s + 1) (k + 1)
  · have hlt : k < s := Nat.lt_of_not_ge hks
    have hZ0 : 0 < sandwichNorm u v s := sandwichNorm_pos hu_pos hv_pos s
    have hZ1 : 0 < sandwichNorm u v (s + 1) := sandwichNorm_pos hu_pos hv_pos (s + 1)
    let A : ℝ := ∑ t ∈ Finset.range (k + 1), u t * v (s + 1 - t)
    let B : ℝ := ∑ r ∈ Finset.Ico (k + 1) (s + 1), u r * v (s + 1 - r)
    let C : ℝ := u (s + 1) * v 0
    let A' : ℝ := ∑ t ∈ Finset.range (k + 1), u t * v (s - t)
    let B' : ℝ := ∑ r ∈ Finset.Ico (k + 1) (s + 1), u r * v (s - r)
    have hZ0_eq : sandwichNorm u v s = A' + B' := by
      rw [sandwichNorm_def, Finset.range_eq_Ico]
      dsimp only [A', B']
      rw [Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive (f := fun t ↦ u t * v (s - t)) (Nat.zero_le (k + 1))
        (Nat.succ_le_succ hlt.le)).symm
    have hZ1_eq : sandwichNorm u v (s + 1) = A + B + C := by
      rw [sandwichNorm_def, Finset.sum_range_succ, Nat.sub_self]
      have hsplit :
          (∑ t ∈ Finset.range (s + 1), u t * v (s + 1 - t)) = A + B := by
        rw [Finset.range_eq_Ico]
        dsimp only [A, B]
        rw [Finset.range_eq_Ico]
        exact (Finset.sum_Ico_consecutive (f := fun t ↦ u t * v (s + 1 - t)) (Nat.zero_le (k + 1))
          (Nat.succ_le_succ hlt.le)).symm
      rw [hsplit]
    have hF0 : discreteCdf (sandwichLaw u v s) k = A' / sandwichNorm u v s := by
      rw [discreteCdf_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hts : t ≤ s := by have := Finset.mem_range.mp ht; omega
      rw [sandwichLaw_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hts h)]
    have hF1 : discreteCdf (sandwichLaw u v (s + 1)) k = A / sandwichNorm u v (s + 1) := by
      rw [discreteCdf_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hts : t ≤ s + 1 := by have := Finset.mem_range.mp ht; omega
      rw [sandwichLaw_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hts h)]
    have hAB : A * B' ≤ A' * B := by
      dsimp only [A, B, A', B']
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have ht_le : t < k + 1 := Finset.mem_range.mp ht
      have hr_ge : k + 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
      have hsub_le : s - r ≤ s - t := by omega
      have hcross := logConcave_cross_mul_le hv_pos hv_lc hsub_le
      have h1 : s - t + 1 = s + 1 - t := by omega
      have h2 : s - r + 1 = s + 1 - r := by omega
      rw [h1, h2] at hcross
      have hu_nn : 0 ≤ u t * u r := mul_nonneg (hu_pos t).le (hu_pos r).le
      have hmul := mul_le_mul_of_nonneg_left hcross hu_nn
      linarith
    have hAC_nn : 0 ≤ A' * C := by
      refine mul_nonneg ?_ (mul_nonneg (hu_pos (s + 1)).le (hv_pos 0).le)
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hu_pos t).le (hv_pos (s - t)).le
    rw [hF1, hF0, div_le_div_iff₀ hZ1 hZ0, hZ0_eq, hZ1_eq]
    linarith

private lemma one_sub_discreteCdf_sandwichLaw {u v : ℕ → ℝ}
    (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k) {s k : ℕ} (hk : k < s) :
    1 - discreteCdf (sandwichLaw u v s) k = discreteCdf (sandwichLaw v u s) (s - k - 1) := by
  have hsplit :
      (∑ t ∈ Finset.range (k + 1), sandwichLaw u v s t) +
        ∑ r ∈ Finset.Ico (k + 1) (s + 1), sandwichLaw u v s r = 1 := by
    rw [← sum_sandwichLaw hu_pos hv_pos s, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive (f := sandwichLaw u v s) (Nat.zero_le (k + 1))
      (Nat.succ_le_succ hk.le)
  have htail :
      (∑ r ∈ Finset.Ico (k + 1) (s + 1), sandwichLaw u v s r) =
        discreteCdf (sandwichLaw v u s) (s - k - 1) := by
    rw [discreteCdf_apply]
    have hidx : s - k - 1 + 1 = s - k := by omega
    rw [hidx]
    refine Finset.sum_nbij (fun r ↦ s - r) ?_ ?_ ?_ ?_
    · intro r hr
      have hr1 := (Finset.mem_Ico.mp hr).1
      have hr2 := (Finset.mem_Ico.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_Ico.mp hr₁).2
      have h2 := (Finset.mem_Ico.mp hr₂).2
      omega
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      refine ⟨s - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega
    · intro r hr
      exact sandwichLaw_reflect u v (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2)
  rw [discreteCdf_apply]
  linarith

/-- Reverse stochastic dominance `μ_{s + 1} ⪯_st μ_s + 1` in CDF form:
`F_s(k) ≤ F_{s + 1}(k + 1)` for every `k`. -/
theorem sandwichLaw_cdf_le_succ_add_one {u v : ℕ → ℝ}
    (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k) (hu_lc : IsLogConcaveSeq u) (s k : ℕ) :
    discreteCdf (sandwichLaw u v s) k ≤ discreteCdf (sandwichLaw u v (s + 1)) (k + 1) := by
  by_cases hks : s ≤ k
  · have hrhs : discreteCdf (sandwichLaw u v (s + 1)) (k + 1) = 1 :=
      discreteCdfPrev_sandwichLaw_eq_one hu_pos hv_pos (by omega)
    rw [hrhs]
    exact discreteCdfPrev_sandwichLaw_le_one hu_pos hv_pos s (k + 1)
  · have hlt : k < s := Nat.lt_of_not_ge hks
    have h1 := one_sub_discreteCdf_sandwichLaw hu_pos hv_pos hlt
    have h2 := one_sub_discreteCdf_sandwichLaw hu_pos hv_pos (Nat.succ_lt_succ hlt)
    have hidx : s + 1 - (k + 1) - 1 = s - k - 1 := by omega
    rw [hidx] at h2
    have hdom := sandwichLaw_cdf_succ_le hv_pos hu_pos hu_lc s (s - k - 1)
    linarith

private lemma interval_overlap_eq_sub {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y) :
    max 0 (min y b - max x a) = min y (max x b) - min y (max x a) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma sum_interval_overlap {c : ℕ → ℝ} {M : ℕ} {x y : ℝ}
    (hmono : Monotone c) (hc0 : c 0 = 0) (hcM : c M = 1)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ∑ b ∈ Finset.range M, max 0 (min y (c (b + 1)) - max x (c b)) = y - x := by
  have hterm :
      (∑ b ∈ Finset.range M, max 0 (min y (c (b + 1)) - max x (c b))) =
        ∑ b ∈ Finset.range M, (min y (max x (c (b + 1))) - min y (max x (c b))) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact interval_overlap_eq_sub (hmono (Nat.le_succ b)) hxy
  rw [hterm, Finset.sum_range_sub (fun b ↦ min y (max x (c b))), hcM, hc0,
    max_eq_right (le_trans hxy hy1), min_eq_left hy1, max_eq_left hx0, min_eq_right hxy]

/-- **Lemma 5.2 (One-dimensional sandwich coupling).**
For positive log-concave sequences `u, v : ℕ → ℝ` and any `s : ℕ`, there exists a discrete
coupling `ν : ℕ → ℕ → ℝ` of `sandwichLaw u v s` and `sandwichLaw u v (s + 1)` supported
exclusively on pairs `(a, b)` satisfying `b = a ∨ b = a + 1`. -/
theorem sandwich_coupling {u v : ℕ → ℝ}
    (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k)
    (hu_lc : IsLogConcaveSeq u) (hv_lc : IsLogConcaveSeq v) (s : ℕ) :
    ∃ ν : ℕ → ℕ → ℝ,
      (∀ a b, 0 ≤ ν a b) ∧
      (∀ a, ∑ b ∈ Finset.range (s + 2), ν a b = sandwichLaw u v s a) ∧
      (∀ b, ∑ a ∈ Finset.range (s + 1), ν a b = sandwichLaw u v (s + 1) b) ∧
      (∀ a b, ν a b ≠ 0 → b = a ∨ b = a + 1) := by
  let F₀ : ℕ → ℝ := discreteCdfPrev (sandwichLaw u v s)
  let F₁ : ℕ → ℝ := discreteCdfPrev (sandwichLaw u v (s + 1))
  let ν : ℕ → ℕ → ℝ :=
    fun a b ↦ max 0 (min (F₀ (a + 1)) (F₁ (b + 1)) - max (F₀ a) (F₁ b))
  have hF₀_mono : Monotone F₀ := discreteCdfPrev_mono (sandwichLaw_nonneg hu_pos hv_pos s)
  have hF₁_mono : Monotone F₁ := discreteCdfPrev_mono (sandwichLaw_nonneg hu_pos hv_pos (s + 1))
  have hF₀_0 : F₀ 0 = 0 := by simp [F₀]
  have hF₁_0 : F₁ 0 = 0 := by simp [F₁]
  have hF₀_top : F₀ (s + 1) = 1 :=
    discreteCdfPrev_sandwichLaw_eq_one hu_pos hv_pos (Nat.lt_succ_self s)
  have hF₁_top : F₁ (s + 2) = 1 :=
    discreteCdfPrev_sandwichLaw_eq_one hu_pos hv_pos (Nat.lt_succ_self (s + 1))
  refine ⟨ν, fun a b ↦ le_max_left _ _, ?_, ?_, ?_⟩
  · intro a
    have h0 : 0 ≤ F₀ a := by rw [← hF₀_0]; exact hF₀_mono (Nat.zero_le a)
    have hle : F₀ a ≤ F₀ (a + 1) := hF₀_mono (Nat.le_succ a)
    have h1 : F₀ (a + 1) ≤ 1 := discreteCdfPrev_sandwichLaw_le_one hu_pos hv_pos s (a + 1)
    have hsum := sum_interval_overlap hF₁_mono hF₁_0 hF₁_top h0 hle h1
    have hdiff : F₀ (a + 1) - F₀ a = sandwichLaw u v s a := by
      simp [F₀, Finset.sum_range_succ]
    rw [hdiff] at hsum
    exact hsum
  · intro b
    have h0 : 0 ≤ F₁ b := by rw [← hF₁_0]; exact hF₁_mono (Nat.zero_le b)
    have hle : F₁ b ≤ F₁ (b + 1) := hF₁_mono (Nat.le_succ b)
    have h1 : F₁ (b + 1) ≤ 1 := discreteCdfPrev_sandwichLaw_le_one hu_pos hv_pos (s + 1) (b + 1)
    have hcomm :
        (∑ a ∈ Finset.range (s + 1), ν a b) =
          ∑ a ∈ Finset.range (s + 1),
            max 0 (min (F₁ (b + 1)) (F₀ (a + 1)) - max (F₁ b) (F₀ a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [ν, min_comm, max_comm]
    rw [hcomm]
    have hsum := sum_interval_overlap hF₀_mono hF₀_0 hF₀_top h0 hle h1
    have hdiff : F₁ (b + 1) - F₁ b = sandwichLaw u v (s + 1) b := by
      simp [F₁, Finset.sum_range_succ]
    rw [hdiff] at hsum
    exact hsum
  · intro a b hne
    have hpos : 0 < min (F₀ (a + 1)) (F₁ (b + 1)) - max (F₀ a) (F₁ b) := by
      by_contra hle
      push Not at hle
      exact hne (max_eq_left hle)
    have hlt1 : F₀ a < F₁ (b + 1) := lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le (sub_pos.mp hpos) (min_le_right _ _))
    have hlt2 : F₁ b < F₀ (a + 1) := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le (sub_pos.mp hpos) (min_le_left _ _))
    have hab : a ≤ b := by
      by_contra hba
      have hba' : b + 1 ≤ a := by omega
      have hdom : F₁ (b + 1) ≤ F₀ (b + 1) :=
        sandwichLaw_cdf_succ_le hu_pos hv_pos hv_lc s b
      linarith [hF₀_mono hba']
    have hba1 : b ≤ a + 1 := by
      by_contra hgt
      have hgt' : a + 2 ≤ b := by omega
      have hdom : F₀ (a + 1) ≤ F₁ (a + 2) :=
        sandwichLaw_cdf_le_succ_add_one hu_pos hv_pos hu_lc s a
      linarith [hF₁_mono hgt']
    omega

end SandwichCoupling

section BesselSector

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

/-- The three-coordinate discrete simplex `Λ_N = {x : Fin 3 → ℕ // x 0 + x 1 + x 2 = N}`. -/
abbrev Simplex3 (N : ℕ) : Type :=
  {x : Fin 3 → ℕ // x 0 + x 1 + x 2 = N}

/-- Explicit equivalence between `Simplex3 N` and the bounded subtype of `Fin 3 → Fin (N + 1)`. -/
def simplex3Equiv (N : ℕ) :
    Simplex3 N ≃ {x : Fin 3 → Fin (N + 1) // (x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) = N} where
  toFun x :=
    ⟨fun i ↦ ⟨x.1 i, by have h := x.2; rcases fin3_eq i with rfl | rfl | rfl <;> omega⟩, x.2⟩
  invFun y := ⟨fun i ↦ (y.1 i : ℕ), y.2⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl

/-- `Simplex3 N` is finite via `simplex3Equiv`. -/
scoped instance instFintypeSimplex3 (N : ℕ) : Fintype (Simplex3 N) :=
  Fintype.ofEquiv _ (simplex3Equiv N).symm

/-- The simplex `Λ_N` is nonempty for every `N : ℕ`. -/
theorem nonempty_simplex3 (N : ℕ) : Nonempty (Simplex3 N) :=
  ⟨⟨![N, 0, 0], by simp⟩⟩

/-- Coordinate Bessel weight `w_d(k) = (k! (k + d)!)⁻¹`. -/
noncomputable def besselCoordWeight (d k : ℕ) : ℝ :=
  (((k.factorial * (k + d).factorial : ℕ) : ℝ)⁻¹)

/-- Definitional equality for `besselCoordWeight`. -/
theorem besselCoordWeight_def (d : ℕ) :
    besselCoordWeight d = fun k ↦ (((k.factorial * (k + d).factorial : ℕ) : ℝ)⁻¹) := by
  rfl

/-- Evaluation formula for `besselCoordWeight`. -/
@[simp]
theorem besselCoordWeight_apply (d k : ℕ) :
    besselCoordWeight d k = (((k.factorial * (k + d).factorial : ℕ) : ℝ)⁻¹) := by
  rfl

/-- Every coordinate Bessel weight `besselCoordWeight d k` is strictly positive. -/
theorem besselCoordWeight_pos (d k : ℕ) : 0 < besselCoordWeight d k := by
  rw [besselCoordWeight_apply]
  positivity

/-- Log-concavity of the Bessel coordinate sequence `k ↦ (k! (k + d)!)⁻¹`. -/
theorem isLogConcaveSeq_besselCoordWeight (d : ℕ) :
    IsLogConcaveSeq (fun k ↦ (((k.factorial * (k + d).factorial : ℕ) : ℝ)⁻¹)) := by
  rw [isLogConcaveSeq_iff_succ]
  intro k
  have h1 : (0 : ℝ) < ((k.factorial * (k + d).factorial : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (((k + 2).factorial * (k + 2 + d).factorial : ℕ) : ℝ) := by positivity
  have h3 : (0 : ℝ) < (((k + 1).factorial * (k + 1 + d).factorial : ℕ) : ℝ) := by positivity
  rw [← mul_inv, inv_pow, inv_le_inv₀ (mul_pos h1 h2) (sq_pos_of_pos h3)]
  have hnat :
      ((k + 1).factorial * (k + 1 + d).factorial) ^ 2 ≤
        (k.factorial * (k + d).factorial) * ((k + 2).factorial * (k + 2 + d).factorial) := by
    have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hf2 : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    have hg1 : (k + 1 + d).factorial = (k + 1 + d) * (k + d).factorial := by
      rw [show k + 1 + d = (k + d) + 1 by omega, Nat.factorial_succ]
    have hg2 : (k + 2 + d).factorial = (k + 2 + d) * (k + 1 + d) * (k + d).factorial := by
      rw [show k + 2 + d = (k + d + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        show k + d + 1 = k + 1 + d by omega, mul_assoc]
    rw [hf1, hf2, hg1, hg2]
    have hcore : (k + 1) * (k + 1 + d) ≤ (k + 2) * (k + 2 + d) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul := Nat.mul_le_mul_left
      ((k.factorial * (k + d).factorial) ^ 2 * ((k + 1) * (k + 1 + d))) hcore
    calc
      ((k + 1) * k.factorial * ((k + 1 + d) * (k + d).factorial)) ^ 2
          = (k.factorial * (k + d).factorial) ^ 2 * ((k + 1) * (k + 1 + d)) *
              ((k + 1) * (k + 1 + d)) := by ring
      _ ≤ (k.factorial * (k + d).factorial) ^ 2 * ((k + 1) * (k + 1 + d)) *
            ((k + 2) * (k + 2 + d)) := hmul
      _ = k.factorial * (k + d).factorial *
            ((k + 2) * (k + 1) * k.factorial *
              ((k + 2 + d) * (k + 1 + d) * (k + d).factorial)) := by ring
  exact_mod_cast hnat

/-- Unnormalized Bessel product weight on `Simplex3 N`. -/
noncomputable def besselWeight {N : ℕ} (δ : Fin 3 → ℕ) (x : Simplex3 N) : ℝ :=
  ∏ i : Fin 3, (((x.1 i).factorial * (x.1 i + δ i).factorial : ℕ) : ℝ)⁻¹

/-- Definitional equality for `besselWeight`. -/
theorem besselWeight_def {N : ℕ} (δ : Fin 3 → ℕ) (x : Simplex3 N) :
    besselWeight δ x =
      ∏ i : Fin 3, (((x.1 i).factorial * (x.1 i + δ i).factorial : ℕ) : ℝ)⁻¹ := by
  rfl

/-- Every unnormalized weight `besselWeight δ x` is strictly positive. -/
theorem besselWeight_pos {N : ℕ} (δ : Fin 3 → ℕ) (x : Simplex3 N) :
    0 < besselWeight δ x := by
  rw [besselWeight_def]
  exact Finset.prod_pos fun i _ ↦ besselCoordWeight_pos (δ i) (x.1 i)

/-- Normalized product Bessel distribution `π` on `Simplex3 N`. -/
noncomputable def besselDist (N : ℕ) (δ : Fin 3 → ℕ) (x : Simplex3 N) : ℝ :=
  besselWeight δ x / ∑ y : Simplex3 N, besselWeight δ y

/-- Definitional equality for `besselDist`. -/
theorem besselDist_def (N : ℕ) (δ : Fin 3 → ℕ) :
    besselDist N δ = fun x ↦ besselWeight δ x / ∑ y : Simplex3 N, besselWeight δ y := by
  rfl

/-- Pointwise evaluation formula for `besselDist`. -/
@[simp]
theorem besselDist_apply (N : ℕ) (δ : Fin 3 → ℕ) (x : Simplex3 N) :
    besselDist N δ x = besselWeight δ x / ∑ y : Simplex3 N, besselWeight δ y := by
  rfl

private lemma sum_besselWeight_pos (N : ℕ) (δ : Fin 3 → ℕ) :
    0 < ∑ y : Simplex3 N, besselWeight δ y := by
  obtain ⟨x₀⟩ := nonempty_simplex3 N
  exact Finset.sum_pos (fun y _ ↦ besselWeight_pos δ y) ⟨x₀, Finset.mem_univ x₀⟩

/-- The product Bessel distribution `besselDist N δ` is strictly positive everywhere. -/
theorem besselDist_pos (N : ℕ) (δ : Fin 3 → ℕ) (x : Simplex3 N) :
    0 < besselDist N δ x := by
  rw [besselDist_apply]
  exact div_pos (besselWeight_pos δ x) (sum_besselWeight_pos N δ)

/-- `besselDist N δ` is a probability distribution on `Simplex3 N`. -/
theorem isProbDist_besselDist (N : ℕ) (δ : Fin 3 → ℕ) :
    IsProbDist (besselDist N δ) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ (besselDist_pos N δ x).le, ?_⟩
  simp only [besselDist_apply]
  rw [← Finset.sum_div, div_self (sum_besselWeight_pos N δ).ne']

/-- Coordinate-resampling Gibbs projection `Q_i f = E_π[f | X_i]` for coordinate `i : Fin 3`. -/
noncomputable def besselCoordProj (N : ℕ) (δ : Fin 3 → ℕ) (i : Fin 3) :
    Matrix (Simplex3 N) (Simplex3 N) ℝ :=
  ProbabilityTheory.gibbsKernel (besselDist N δ) (fun x : Simplex3 N ↦ x.1 i)

/-- Definitional equality for `besselCoordProj`. -/
theorem besselCoordProj_def (N : ℕ) (δ : Fin 3 → ℕ) (i : Fin 3) :
    besselCoordProj N δ i =
      ProbabilityTheory.gibbsKernel (besselDist N δ) (fun x : Simplex3 N ↦ x.1 i) := by
  rfl

/-- The random-scan Gibbs chain `K = (Q_0 + Q_1 + Q_2) / 3` on `Simplex3 N`. -/
noncomputable def besselChain (N : ℕ) (δ : Fin 3 → ℕ) : Matrix (Simplex3 N) (Simplex3 N) ℝ :=
  (1 / 3 : ℝ) • ∑ i : Fin 3, besselCoordProj N δ i

/-- Definitional equality for `besselChain`. -/
theorem besselChain_def (N : ℕ) (δ : Fin 3 → ℕ) :
    besselChain N δ = (1 / 3 : ℝ) • ∑ i : Fin 3, besselCoordProj N δ i := by
  rfl

/-- Each coordinate Gibbs projection `besselCoordProj N δ i` is row-stochastic. -/
theorem isStochasticMatrix_besselCoordProj (N : ℕ) (δ : Fin 3 → ℕ) (i : Fin 3) :
    IsStochasticMatrix (besselCoordProj N δ i) :=
  ProbabilityTheory.isStochasticMatrix_gibbsKernel (besselDist_pos N δ) _

/-- The averaged Gibbs chain `besselChain N δ` is row-stochastic. -/
theorem isStochasticMatrix_besselChain (N : ℕ) (δ : Fin 3 → ℕ) :
    IsStochasticMatrix (besselChain N δ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [besselChain_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact (isStochasticMatrix_besselCoordProj N δ i).nonneg x y
  · simp only [besselChain_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ i : Fin 3, ∑ y : Simplex3 N, besselCoordProj N δ i x y = 1 :=
      fun i ↦ (isStochasticMatrix_besselCoordProj N δ i).row_sum x
    simp [h1]

/-- The averaged Gibbs chain `besselChain N δ` is reversible with respect to `besselDist N δ`. -/
theorem isReversibleMeasure_besselChain (N : ℕ) (δ : Fin 3 → ℕ) :
    IsReversibleMeasure (besselChain N δ) (besselDist N δ) := by
  rw [isReversibleMeasure_iff]
  intro x y
  simp only [besselChain_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  calc
    besselDist N δ x * ((1 / 3 : ℝ) * ∑ i : Fin 3, besselCoordProj N δ i x y)
        = (1 / 3 : ℝ) * ∑ i : Fin 3, besselDist N δ x * besselCoordProj N δ i x y := by
          rw [← mul_assoc, mul_comm (besselDist N δ x) (1 / 3 : ℝ), mul_assoc, Finset.mul_sum]
    _ = (1 / 3 : ℝ) * ∑ i : Fin 3, besselDist N δ y * besselCoordProj N δ i y x := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (isReversibleMeasure_iff _ _).mp
            (ProbabilityTheory.isReversibleMeasure_gibbsKernel (besselDist N δ) _) x y
    _ = besselDist N δ y * ((1 / 3 : ℝ) * ∑ i : Fin 3, besselCoordProj N δ i y x) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 3 : ℝ) (besselDist N δ y), mul_assoc]

/-- Graph distance `d(x, y) = (1/2) ∑ i, |x_i - y_i|` on the simplex `Λ_N`. -/
def simplexDist {N : ℕ} (x y : Simplex3 N) : ℕ :=
  (∑ i : Fin 3, Int.natAbs ((x.1 i : ℤ) - (y.1 i : ℤ))) / 2

/-- Definitional equality for `simplexDist`. -/
theorem simplexDist_def {N : ℕ} (x y : Simplex3 N) :
    simplexDist x y = (∑ i : Fin 3, Int.natAbs ((x.1 i : ℤ) - (y.1 i : ℤ))) / 2 := by
  rfl

/-- Zero distance on the diagonal. -/
theorem simplexDist_self {N : ℕ} (x : Simplex3 N) : simplexDist x x = 0 := by
  simp [simplexDist_def]

/-- Symmetry of `simplexDist`. -/
theorem simplexDist_symm {N : ℕ} (x y : Simplex3 N) : simplexDist x y = simplexDist y x := by
  rw [simplexDist_def, simplexDist_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Distinct configurations in `Simplex3 N` have strictly positive graph distance. -/
theorem simplexDist_pos_of_ne {N : ℕ} {x y : Simplex3 N} (hxy : x ≠ y) :
    0 < simplexDist x y := by
  rw [simplexDist_def, Fin.sum_univ_three]
  have hx := x.2
  have hy := y.2
  have hne : ¬ (x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2) := by
    intro ⟨h0, h1, h2⟩
    apply hxy
    ext i
    rcases fin3_eq i with rfl | rfl | rfl <;> assumption
  omega

private def simplexStep {N : ℕ} (x : Simplex3 N) (a b : Fin 3) (hab : a ≠ b) (ha : 0 < x.1 a) :
    Simplex3 N :=
  ⟨fun i ↦ if i = a then x.1 a - 1 else if i = b then x.1 b + 1 else x.1 i, by
    have hx := x.2
    rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl <;>
      simp_all <;> omega⟩

/-- Geodesic step property of `simplexDist`: for `x ≠ y`, there is a neighbor `z` of `x`
strictly closer to `y` by `1`. -/
theorem simplexDist_step {N : ℕ} {x y : Simplex3 N} (hxy : x ≠ y) :
    ∃ z : Simplex3 N, simplexDist x z = 1 ∧ simplexDist z y + 1 = simplexDist x y := by
  have hx := x.2
  have hy := y.2
  have hne : ¬ (x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2) := by
    intro ⟨h0, h1, h2⟩
    apply hxy
    ext i
    rcases fin3_eq i with rfl | rfl | rfl <;> assumption
  have hex : ∃ a b : Fin 3, y.1 a < x.1 a ∧ x.1 b < y.1 b := by
    by_cases h0 : y.1 0 < x.1 0
    · by_cases h1 : x.1 1 < y.1 1
      · exact ⟨0, 1, h0, h1⟩
      · exact ⟨0, 2, h0, by omega⟩
    · by_cases h1 : y.1 1 < x.1 1
      · by_cases h0' : x.1 0 < y.1 0
        · exact ⟨1, 0, h1, h0'⟩
        · exact ⟨1, 2, h1, by omega⟩
      · by_cases h0' : x.1 0 < y.1 0
        · exact ⟨2, 0, by omega, h0'⟩
        · exact ⟨2, 1, by omega, by omega⟩
  obtain ⟨a, b, ha, hb⟩ := hex
  have hab : a ≠ b := by
    intro h
    subst h
    omega
  refine ⟨simplexStep x a b hab (by omega), ?_, ?_⟩
  · rw [simplexDist_def, Fin.sum_univ_three]
    rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl <;>
      simp_all [simplexStep] <;> omega
  · rw [simplexDist_def, simplexDist_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl <;>
      simp_all [simplexStep] <;> omega

private lemma int_triple_of_sum_zero_natAbs_div_two {d0 d1 d2 : ℤ}
    (hsum : d0 + d1 + d2 = 0)
    (habs : (d0.natAbs + d1.natAbs + d2.natAbs) / 2 = 1) :
    (d0 = 1 ∧ d1 = -1 ∧ d2 = 0) ∨ (d0 = 1 ∧ d1 = 0 ∧ d2 = -1) ∨
    (d0 = -1 ∧ d1 = 1 ∧ d2 = 0) ∨ (d0 = 0 ∧ d1 = 1 ∧ d2 = -1) ∨
    (d0 = -1 ∧ d1 = 0 ∧ d2 = 1) ∨ (d0 = 0 ∧ d1 = -1 ∧ d2 = 1) := by
  have hbound : d0.natAbs + d1.natAbs + d2.natAbs ≤ 3 := by omega
  have hpos : 2 ≤ d0.natAbs + d1.natAbs + d2.natAbs := by omega
  have hd0 : d0 = -1 ∨ d0 = 0 ∨ d0 = 1 := by omega
  have hd1 : d1 = -1 ∨ d1 = 0 ∨ d1 = 1 := by omega
  rcases hd0 with rfl | rfl | rfl <;> rcases hd1 with rfl | rfl | rfl <;> omega

/-- Adjacency characterization on `Simplex3 N`: `d(x, y) = 1` iff `y = x - e_a + e_b` for some
distinct coordinates `a ≠ b`. -/
theorem simplexDist_eq_one_iff {N : ℕ} {x y : Simplex3 N} :
    simplexDist x y = 1 ↔
      ∃ a b : Fin 3, a ≠ b ∧ x.1 a = y.1 a + 1 ∧ y.1 b = x.1 b + 1 ∧
        ∀ c, c ≠ a → c ≠ b → x.1 c = y.1 c := by
  constructor
  · intro h
    rw [simplexDist_def, Fin.sum_univ_three] at h
    have hx := x.2
    have hy := y.2
    have hsum :
        ((x.1 0 : ℤ) - y.1 0) + ((x.1 1 : ℤ) - y.1 1) + ((x.1 2 : ℤ) - y.1 2) = 0 := by
      omega
    rcases int_triple_of_sum_zero_natAbs_div_two hsum h with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨0, 1, by decide, by omega, by omega, fun c hc0 hc1 ↦ ?_⟩
      rcases fin3_eq c with rfl | rfl | rfl
      · exact absurd rfl hc0
      · exact absurd rfl hc1
      · omega
    · refine ⟨0, 2, by decide, by omega, by omega, fun c hc0 hc2 ↦ ?_⟩
      rcases fin3_eq c with rfl | rfl | rfl
      · exact absurd rfl hc0
      · omega
      · exact absurd rfl hc2
    · refine ⟨1, 0, by decide, by omega, by omega, fun c hc1 hc0 ↦ ?_⟩
      rcases fin3_eq c with rfl | rfl | rfl
      · exact absurd rfl hc0
      · exact absurd rfl hc1
      · omega
    · refine ⟨1, 2, by decide, by omega, by omega, fun c hc1 hc2 ↦ ?_⟩
      rcases fin3_eq c with rfl | rfl | rfl
      · omega
      · exact absurd rfl hc1
      · exact absurd rfl hc2
    · refine ⟨2, 0, by decide, by omega, by omega, fun c hc2 hc0 ↦ ?_⟩
      rcases fin3_eq c with rfl | rfl | rfl
      · exact absurd rfl hc0
      · omega
      · exact absurd rfl hc2
    · refine ⟨2, 1, by decide, by omega, by omega, fun c hc2 hc1 ↦ ?_⟩
      rcases fin3_eq c with rfl | rfl | rfl
      · omega
      · exact absurd rfl hc1
      · exact absurd rfl hc2
  · rintro ⟨a, b, hab, ha, hb, hc⟩
    rw [simplexDist_def, Fin.sum_univ_three]
    rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl
    · exact absurd rfl hab
    · have h2 := hc 2 (by decide) (by decide); omega
    · have h1 := hc 1 (by decide) (by decide); omega
    · have h2 := hc 2 (by decide) (by decide); omega
    · exact absurd rfl hab
    · have h0 := hc 0 (by decide) (by decide); omega
    · have h1 := hc 1 (by decide) (by decide); omega
    · have h0 := hc 0 (by decide) (by decide); omega
    · exact absurd rfl hab

private lemma fin3_sum_cyclic (f : Fin 3 → ℕ) (i : Fin 3) :
    f i + f (i + 1) + f (i + 2) = f 0 + f 1 + f 2 := by
  rcases fin3_eq i with rfl | rfl | rfl <;> simp <;> omega

private lemma fin3_prod_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∏ m : Fin 3, f m = f i * f (i + 1) * f (i + 2) := by
  rw [Fin.prod_univ_three]
  rcases fin3_eq i with rfl | rfl | rfl
  · rfl
  · change f 0 * f 1 * f 2 = f 1 * f 2 * f 0; ring
  · change f 0 * f 1 * f 2 = f 2 * f 0 * f 1; ring

private def mkSimplex3 {N : ℕ} (i : Fin 3) (r t : ℕ) (hrt : r + t ≤ N) : Simplex3 N :=
  ⟨fun m ↦ if m = i then r else if m = i + 1 then t else N - r - t, by
    rcases fin3_eq i with rfl | rfl | rfl <;> simp <;> omega⟩

private lemma mkSimplex3_apply_zero {N : ℕ} (i : Fin 3) (r t : ℕ) (hrt : r + t ≤ N) :
    (mkSimplex3 i r t hrt).1 i = r := by
  simp [mkSimplex3]

private lemma mkSimplex3_apply_one {N : ℕ} (i : Fin 3) (r t : ℕ) (hrt : r + t ≤ N) :
    (mkSimplex3 i r t hrt).1 (i + 1) = t := by
  have hne : i + 1 ≠ i := by rcases fin3_eq i with rfl | rfl | rfl <;> decide
  simp [mkSimplex3, hne]

private lemma sum_simplex3_slice {N : ℕ} (i : Fin 3) (r : ℕ) (hr : r ≤ N) (g : ℕ → ℝ) :
    (∑ z : Simplex3 N, if z.1 i = r then g (z.1 (i + 1)) else 0) =
      ∑ t ∈ Finset.range (N - r + 1), g t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun z ↦ z.1 (i + 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z hz
    have hzi : z.1 i = r := (Finset.mem_filter.mp hz).2
    have hsum := fin3_sum_cyclic z.1 i
    rw [z.2] at hsum
    exact Finset.mem_range.mpr (by omega)
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    have h1 : z₁.1 i = r := (Finset.mem_filter.mp hz₁).2
    have h2 : z₂.1 i = r := (Finset.mem_filter.mp hz₂).2
    have hs1 := fin3_sum_cyclic z₁.1 i
    have hs2 := fin3_sum_cyclic z₂.1 i
    rw [z₁.2] at hs1
    rw [z₂.2] at hs2
    ext m
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq m with rfl | rfl | rfl <;>
      simp_all <;> omega
  · intro t ht
    have ht' : t ≤ N - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    refine ⟨mkSimplex3 i r t (by omega), ?_, mkSimplex3_apply_one i r t (by omega)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkSimplex3_apply_zero i r t (by omega)⟩

private lemma besselCoordProj_apply_eq_sandwichLaw (N : ℕ) (δ : Fin 3 → ℕ) (i : Fin 3)
    (x z : Simplex3 N) :
    besselCoordProj N δ i x z =
      if z.1 i = x.1 i then
        sandwichLaw (besselCoordWeight (δ (i + 1))) (besselCoordWeight (δ (i + 2)))
          (N - x.1 i) (z.1 (i + 1))
      else 0 := by
  rw [besselCoordProj_def, ProbabilityTheory.gibbsKernel_apply]
  by_cases hzi : z.1 i = x.1 i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzi h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hzi h)]
    have hxsum := fin3_sum_cyclic x.1 i
    rw [x.2] at hxsum
    have hzsum := fin3_sum_cyclic z.1 i
    rw [z.2] at hzsum
    have hxi_le : x.1 i ≤ N := by omega
    have hzj_le : z.1 (i + 1) ≤ N - x.1 i := by omega
    have hzk : z.1 (i + 2) = N - x.1 i - z.1 (i + 1) := by omega
    have hZ_pos : 0 < ∑ y : Simplex3 N, besselWeight δ y := sum_besselWeight_pos N δ
    have hwi_pos : 0 < besselCoordWeight (δ i) (x.1 i) := besselCoordWeight_pos (δ i) (x.1 i)
    have hw_z :
        besselWeight δ z =
          besselCoordWeight (δ i) (x.1 i) *
            (besselCoordWeight (δ (i + 1)) (z.1 (i + 1)) *
              besselCoordWeight (δ (i + 2)) (N - x.1 i - z.1 (i + 1))) := by
      rw [besselWeight_def, fin3_prod_cyclic _ i, hzi, hzk]
      simp only [besselCoordWeight_apply]
      ring
    have hbm :
        ProbabilityTheory.blockMass (besselDist N δ) (fun w : Simplex3 N ↦ w.1 i) (x.1 i) =
          (besselCoordWeight (δ i) (x.1 i) *
            sandwichNorm (besselCoordWeight (δ (i + 1))) (besselCoordWeight (δ (i + 2)))
              (N - x.1 i)) / (∑ y : Simplex3 N, besselWeight δ y) := by
      rw [ProbabilityTheory.blockMass_def]
      have hpull :
          (∑ w : Simplex3 N, if w.1 i = x.1 i then besselDist N δ w else 0) =
            (∑ w : Simplex3 N, if w.1 i = x.1 i then besselWeight δ w else 0) /
              (∑ y : Simplex3 N, besselWeight δ y) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp [besselDist_apply]
      rw [hpull]
      congr 1
      let g : ℕ → ℝ := fun t ↦
        besselCoordWeight (δ i) (x.1 i) *
          (besselCoordWeight (δ (i + 1)) t *
            besselCoordWeight (δ (i + 2)) (N - x.1 i - t))
      have hfactor :
          (∑ w : Simplex3 N, if w.1 i = x.1 i then besselWeight δ w else 0) =
            ∑ w : Simplex3 N, if w.1 i = x.1 i then g (w.1 (i + 1)) else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs with hwi
        · have hwsum := fin3_sum_cyclic w.1 i
          rw [w.2] at hwsum
          have hwk : w.1 (i + 2) = N - x.1 i - w.1 (i + 1) := by omega
          rw [besselWeight_def, fin3_prod_cyclic _ i, hwi, hwk]
          simp only [g, besselCoordWeight_apply]
          ring
        · rfl
      rw [hfactor, sum_simplex3_slice i (x.1 i) hxi_le g]
      dsimp only [g]
      rw [← Finset.mul_sum, sandwichNorm_def]
    rw [besselDist_apply, hw_z, hbm, sandwichLaw_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hzj_le h)]
    have hS_pos :
        0 < sandwichNorm (besselCoordWeight (δ (i + 1))) (besselCoordWeight (δ (i + 2)))
          (N - x.1 i) :=
      sandwichNorm_pos (besselCoordWeight_pos (δ (i + 1))) (besselCoordWeight_pos (δ (i + 2))) _
    field_simp [hZ_pos.ne', hwi_pos.ne', hS_pos.ne']
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzi),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hzi)]

private lemma besselCoordProj_stepCoupling_of_succ (N : ℕ) (δ : Fin 3 → ℕ) (i : Fin 3)
    {x y : Simplex3 N} (hxy : x.1 i = y.1 i + 1) :
    ∃ μ : Simplex3 N → Simplex3 N → ℝ,
      IsStepCoupling (besselCoordProj N δ i) x y μ ∧
        ∑ a : Simplex3 N, ∑ b : Simplex3 N, μ a b * (simplexDist a b : ℝ) ≤ 1 := by
  let s := N - x.1 i
  have hxsum := fin3_sum_cyclic x.1 i
  rw [x.2] at hxsum
  have hxi_le : x.1 i ≤ N := by omega
  have hyi_le : y.1 i ≤ N := by omega
  have hs1 : N - y.1 i = s + 1 := by omega
  obtain ⟨ν, hν_nn, hν_right, hν_left, hν_supp⟩ :=
    sandwich_coupling (besselCoordWeight_pos (δ (i + 1))) (besselCoordWeight_pos (δ (i + 2)))
      (isLogConcaveSeq_besselCoordWeight (δ (i + 1)))
      (isLogConcaveSeq_besselCoordWeight (δ (i + 2))) s
  let μ : Simplex3 N → Simplex3 N → ℝ :=
    fun a b ↦ if a.1 i = x.1 i ∧ b.1 i = y.1 i then ν (a.1 (i + 1)) (b.1 (i + 1)) else 0
  have hμ : IsStepCoupling (besselCoordProj N δ i) x y μ := by
    rw [isStepCoupling_iff]
    refine ⟨fun a b ↦ by dsimp only [μ]; split_ifs <;> [exact hν_nn _ _; exact le_rfl],
      fun a ↦ ?_, fun b ↦ ?_⟩
    · rw [besselCoordProj_apply_eq_sandwichLaw N δ i x a]
      by_cases hai : a.1 i = x.1 i
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hai h)]
        have hsum :
            (∑ b : Simplex3 N, μ a b) =
              ∑ b : Simplex3 N, if b.1 i = y.1 i then ν (a.1 (i + 1)) (b.1 (i + 1)) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp [μ, hai]
        rw [hsum, sum_simplex3_slice i (y.1 i) hyi_le (fun t ↦ ν (a.1 (i + 1)) t), hs1]
        exact hν_right (a.1 (i + 1))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hai)]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [μ, hai]
    · rw [besselCoordProj_apply_eq_sandwichLaw N δ i y b]
      by_cases hbi : b.1 i = y.1 i
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbi h), hs1]
        have hsum :
            (∑ a : Simplex3 N, μ a b) =
              ∑ a : Simplex3 N, if a.1 i = x.1 i then ν (a.1 (i + 1)) (b.1 (i + 1)) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [μ, hbi]
        rw [hsum, sum_simplex3_slice i (x.1 i) hxi_le (fun t ↦ ν t (b.1 (i + 1)))]
        exact hν_left (b.1 (i + 1))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbi)]
        exact Finset.sum_eq_zero fun a _ ↦ by simp [μ, hbi]
  refine ⟨μ, hμ, ?_⟩
  have hle :
      (∑ a : Simplex3 N, ∑ b : Simplex3 N, μ a b * (simplexDist a b : ℝ)) ≤
        ∑ a : Simplex3 N, ∑ b : Simplex3 N, μ a b := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hzero : μ a b = 0
    · simp [hzero]
    · have hcond : a.1 i = x.1 i ∧ b.1 i = y.1 i := by
        by_contra h
        exact hzero (by simp [μ, h])
      have hν_ne : ν (a.1 (i + 1)) (b.1 (i + 1)) ≠ 0 := by
        simpa [μ, hcond] using hzero
      have hdist1 : simplexDist a b = 1 := by
        have h1 : a.1 i = b.1 i + 1 := by omega
        have hasum := fin3_sum_cyclic a.1 i
        have hbsum := fin3_sum_cyclic b.1 i
        rw [a.2] at hasum
        rw [b.2] at hbsum
        rcases hν_supp _ _ hν_ne with heq | hsucc
        · rw [simplexDist_eq_one_iff]
          refine ⟨i, i + 2, by rcases fin3_eq i with rfl | rfl | rfl <;> decide,
            h1, by omega, fun c hc1 hc2 ↦ ?_⟩
          have hc : c = i + 1 := by
            rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq c with rfl | rfl | rfl <;>
              first | rfl | exact absurd rfl hc1 | exact absurd rfl hc2
          rw [hc, heq]
        · rw [simplexDist_eq_one_iff]
          refine ⟨i, i + 1, by rcases fin3_eq i with rfl | rfl | rfl <;> decide,
            h1, hsucc, fun c hc1 hc2 ↦ ?_⟩
          have hc : c = i + 2 := by
            rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq c with rfl | rfl | rfl <;>
              first | rfl | exact absurd rfl hc1 | exact absurd rfl hc2
          rw [hc]
          omega
      rw [hdist1]
      simp
  have htot : (∑ a : Simplex3 N, ∑ b : Simplex3 N, μ a b) = 1 := by
    have hrow : ∀ a : Simplex3 N, ∑ b : Simplex3 N, μ a b = besselCoordProj N δ i x a :=
      hμ.sum_right
    simp_rw [hrow]
    exact (isStochasticMatrix_besselCoordProj N δ i).row_sum x
  linarith

private lemma besselChain_adj_coupling (N : ℕ) (δ : Fin 3 → ℕ)
    (x y : Simplex3 N) (hxy : simplexDist x y = 1) :
    ∃ μ : Simplex3 N → Simplex3 N → ℝ,
      IsStepCoupling (besselChain N δ) x y μ ∧
        ∑ a : Simplex3 N, ∑ b : Simplex3 N, μ a b * (simplexDist a b : ℝ) ≤ 2 / 3 := by
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀, hc₀⟩ := simplexDist_eq_one_iff.mp hxy
  have hcoord : ∀ i : Fin 3,
      ∃ μi : Simplex3 N → Simplex3 N → ℝ,
        IsStepCoupling (besselCoordProj N δ i) x y μi ∧
          ∑ a : Simplex3 N, ∑ b : Simplex3 N, μi a b * (simplexDist a b : ℝ) ≤
            if i ≠ a₀ ∧ i ≠ b₀ then (0 : ℝ) else 1 := by
    intro i
    by_cases hia : i = a₀
    · subst hia
      obtain ⟨μi, hμi, hdist⟩ := besselCoordProj_stepCoupling_of_succ N δ i ha₀
      exact ⟨μi, hμi, by simpa using hdist⟩
    · by_cases hib : i = b₀
      · subst hib
        obtain ⟨μi, hμi, hdist⟩ := besselCoordProj_stepCoupling_of_succ N δ i hb₀
        refine ⟨fun a b ↦ μi b a, hμi.symm, ?_⟩
        have hswap :
            (∑ a : Simplex3 N, ∑ b : Simplex3 N, μi b a * (simplexDist a b : ℝ)) =
              ∑ b : Simplex3 N, ∑ a : Simplex3 N, μi b a * (simplexDist b a : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [simplexDist_symm a b]
        rw [hswap]
        simpa [hia] using hdist
      · have heqi : x.1 i = y.1 i := hc₀ i hia hib
        have hrow : ∀ z : Simplex3 N, besselCoordProj N δ i x z = besselCoordProj N δ i y z := by
          intro z
          simp [besselCoordProj_def, ProbabilityTheory.gibbsKernel_apply, heqi]
        refine ⟨fun a b ↦ if a = b then besselCoordProj N δ i x a else 0,
          isStepCoupling_diag_of_row_eq
            (fun z ↦ (isStochasticMatrix_besselCoordProj N δ i).nonneg x z) hrow, ?_⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hia, hib⟩ h)]
        have hzero := sum_diag_mul_eq_zero (fun a ↦ besselCoordProj N δ i x a)
          (d := fun a b ↦ (simplexDist a b : ℝ)) (fun a ↦ by simp [simplexDist_self])
        linarith
  choose μi hμi hdisti using hcoord
  have hP : besselChain N δ = ∑ i : Fin 3, (1 / 3 : ℝ) • besselCoordProj N δ i := by
    rw [besselChain_def, Finset.smul_sum]
  obtain ⟨hcouple, hbound⟩ := isStepCoupling_convex_sum hP (fun _ ↦ by norm_num) hμi hdisti
  refine ⟨∑ i : Fin 3, (1 / 3 : ℝ) • μi i, hcouple, ?_⟩
  have hsum_κ :
      (∑ i : Fin 3, (1 / 3 : ℝ) * (if i ≠ a₀ ∧ i ≠ b₀ then (0 : ℝ) else 1)) = 2 / 3 := by
    rw [Fin.sum_univ_three]
    rcases fin3_eq a₀ with rfl | rfl | rfl <;> rcases fin3_eq b₀ with rfl | rfl | rfl
    · exact absurd rfl hab₀
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hab₀
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hab₀
  linarith

/-- **Lemma 5.3 (Scalar Bessel inequality — spectral gap).**
The averaged three-coordinate Gibbs chain `K = (Q_0 + Q_1 + Q_2) / 3` on `Λ_N` has spectral gap
at least `1 / 3`. -/
theorem besselChain_spectralGap_ge (N : ℕ) (δ : Fin 3 → ℕ) :
    (1 / 3 : ℝ) ≤ (besselChain N δ).spectralGap := by
  have hgap := one_sub_le_spectralGap_of_natPathCoupling
    (isStochasticMatrix_besselChain N δ) (isReversibleMeasure_besselChain N δ)
    (isProbDist_besselDist N δ) (besselDist_pos N δ)
    simplexDist_self simplexDist_pos_of_ne simplexDist_step (by norm_num)
    (besselChain_adj_coupling N δ)
  linarith

/-- **Lemma 5.3 (Scalar Bessel inequality — second eigenvalue modulus).**
Every nonconstant eigenvalue of `besselChain N δ` has absolute value at most `2 / 3`. -/
theorem besselChain_secondEigenvalueAbs_le (N : ℕ) (δ : Fin 3 → ℕ) :
    (besselChain N δ).secondEigenvalueAbs ≤ 2 / 3 :=
  secondEigenvalueAbs_le_of_natPathCoupling
    (isStochasticMatrix_besselChain N δ) (isReversibleMeasure_besselChain N δ)
    (isProbDist_besselDist N δ) (besselDist_pos N δ)
    simplexDist_self simplexDist_pos_of_ne simplexDist_step (by norm_num)
    (besselChain_adj_coupling N δ)

/-- **Lemma 5.3 (Scalar Bessel inequality — Dirichlet form).**
For any observable `f : Simplex3 N → ℝ`, `(1 / 3) * Var_π(f) ≤ ℰ_{K, π}(f)`. -/
theorem besselChain_dirichletEnergy_ge (N : ℕ) (δ : Fin 3 → ℕ) (f : Simplex3 N → ℝ) :
    (1 / 3 : ℝ) * l2Var (besselDist N δ) f ≤
      (besselChain N δ).dirichletEnergy (besselDist N δ) f := by
  have hpoinc := one_sub_mul_l2Var_le_dirichletEnergy_of_natPathCoupling
    (isStochasticMatrix_besselChain N δ) (isReversibleMeasure_besselChain N δ)
    (isProbDist_besselDist N δ) (besselDist_pos N δ)
    simplexDist_self simplexDist_pos_of_ne simplexDist_step (by norm_num)
    (besselChain_adj_coupling N δ) f
  linarith

/-- **Lemma 5.3 (Scalar Bessel inequality — quadratic form on mean-zero observables).**
For any `f : Simplex3 N → ℝ` with `E_π[f] = 0`,
`⟪f, K f⟫_π ≤ (2 / 3) * ⟪f, f⟫_π`. -/
theorem besselChain_l2Inner_le (N : ℕ) (δ : Fin 3 → ℕ) (f : Simplex3 N → ℝ)
    (h0 : ProbabilityTheory.l2Inner (besselDist N δ) f (fun _ ↦ 1) = 0) :
    ProbabilityTheory.l2Inner (besselDist N δ) f (besselChain N δ *ᵥ f) ≤
      (2 / 3 : ℝ) * ProbabilityTheory.l2Inner (besselDist N δ) f f := by
  have hpoinc := besselChain_dirichletEnergy_ge N δ f
  have hvar : l2Var (besselDist N δ) f = l2Inner (besselDist N δ) f f := by
    rw [l2Var_def, h0]
    ring
  have henergy :
      (besselChain N δ).dirichletEnergy (besselDist N δ) f =
        l2Inner (besselDist N δ) f f - l2Inner (besselDist N δ) f (besselChain N δ *ᵥ f) := by
    rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def, l2Inner_def, l2Inner_def, l2Inner_def]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

end BesselSector

end Papers.arxiv_2606_22636
