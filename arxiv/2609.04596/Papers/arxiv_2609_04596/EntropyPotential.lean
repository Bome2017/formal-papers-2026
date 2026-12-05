module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunghyeon Jo, "An Improved Upper Bound for
   Multicolour Ramsey Numbers", arXiv:2609.04596, https://arxiv.org/abs/2609.04596. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy, KL Divergence, and Potential Bounds for Multicolor Ramsey Numbers

This module formalizes the entropy functional, Kullback–Leibler divergence, imbalance potential,
and one-step regularisation estimates from Section 2 of Sunghyeon Jo,
"An Improved Upper Bound for Multicolour Ramsey Numbers" (`arXiv:2609.04596`), together with the
Erdős–Szekeres multinomial exponential bound.

## Main declarations

- `Papers.arxiv_2609_04596.ramseyEntropy`: the multinomial entropy functional
  `H(k) = (∑ i, k i) * log (∑ i, k i) - ∑ i, k i * log (k i)`, with homogeneity, positivity,
  and continuity properties (`ramseyEntropy_eq_sum_log_div`, `ramseyEntropy_homog`,
  `ramseyEntropy_pos_of_pos`, `ramseyEntropy_continuousOn`).
- `Papers.arxiv_2609_04596.minCoord`, `Papers.arxiv_2609_04596.maxCoord`,
  `Papers.arxiv_2609_04596.ramseyPotential`: minimum/maximum coordinate accessors and the
  imbalance potential `ψ(k) = max (2 * min_i k_i - max_i k_i) 0`.
- `Papers.arxiv_2609_04596.deltaEntropy`: relative-entropy increment `Δ_k(u)` expressed via
  `InformationTheory.discreteKLDiv`.
- `Papers.arxiv_2609_04596.erdosSzekeres_multinomial_exp_bound`: the multicolor Erdős–Szekeres
  upper bound `R(k) ≤ multinomial (k - 1) ≤ multinomial k ≤ exp (H(k))`.
- `Papers.arxiv_2609_04596.entropy_kl_identity`,
  `Papers.arxiv_2609_04596.entropy_kl_lower_bound`: exact KL decomposition of the entropy change
  and its quadratic lower bound.
- `Papers.arxiv_2609_04596.potential_step_bound`: one-step potential-change bound controlled by
  the coordinate sum and relative entropy `Δ_k(u)`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eq:entropy-def-intro}`: `ramseyEntropy`, `minCoord`, `maxCoord`, `ramseyPotential`.
- `\label{eq:ES}`: `erdosSzekeres_multinomial_exp_bound`.
- `\label{lem:entropy}`: `InformationTheory.discreteKLDiv`, `deltaEntropy`, `entropy_kl_identity`,
  `entropy_kl_lower_bound`.
- `\label{lem:potential}`: `potential_step_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Nat

namespace Papers.arxiv_2609_04596

/-! ### 1. Entropy Functional `H(k)` -/

section Entropy

/-- The logarithmic multinomial entropy functional
`H(k) = (∑ i, k i) * Real.log (∑ i, k i) - ∑ i, k i * Real.log (k i)` on `Fin r → ℝ`. -/
noncomputable def ramseyEntropy {r : ℕ} (k : Fin r → ℝ) : ℝ :=
  (∑ i, k i) * Real.log (∑ i, k i) - ∑ i, k i * Real.log (k i)

/-- Definitional unfolding of `ramseyEntropy`. -/
lemma ramseyEntropy_def {r : ℕ} (k : Fin r → ℝ) :
    ramseyEntropy k = (∑ i, k i) * Real.log (∑ i, k i) - ∑ i, k i * Real.log (k i) := by
  rfl

/-- On an empty index set `Fin 0`, `ramseyEntropy` vanishes. -/
@[simp, grind =]
lemma ramseyEntropy_zero (k : Fin 0 → ℝ) : ramseyEntropy k = 0 := by
  simp [ramseyEntropy_def]

/-- For a constant vector `fun _ : Fin r ↦ x`, `ramseyEntropy` equals `r * x * Real.log r`. -/
@[simp]
theorem ramseyEntropy_const {r : ℕ} (x : ℝ) :
    ramseyEntropy (fun _ : Fin r ↦ x) = (r : ℝ) * x * Real.log (r : ℝ) := by
  rw [ramseyEntropy_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
      rw [Real.log_mul hr_ne hx]
      ring

/-- Expresses `ramseyEntropy k` as `∑ i, k i * Real.log ((∑ j, k j) / k i)` when all coordinates
are strictly positive. -/
theorem ramseyEntropy_eq_sum_log_div {r : ℕ} {k : Fin r → ℝ} (hk : ∀ i, 0 < k i) :
    ramseyEntropy k = ∑ i, k i * Real.log ((∑ j, k j) / k i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hB_pos : 0 < ∑ j, k j :=
      Finset.sum_pos (fun j _ ↦ hk j) Finset.univ_nonempty
    rw [ramseyEntropy_def]
    calc
      (∑ i, k i) * Real.log (∑ i, k i) - ∑ i, k i * Real.log (k i)
          = ∑ i, k i * Real.log (∑ j, k j) - ∑ i, k i * Real.log (k i) := by
            rw [← Finset.sum_mul]
      _ = ∑ i, (k i * Real.log (∑ j, k j) - k i * Real.log (k i)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ i, k i * Real.log ((∑ j, k j) / k i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.log_div hB_pos.ne' (hk i).ne', mul_sub]

/-- Positive homogeneity of `ramseyEntropy`: `ramseyEntropy (c * ·) = c * ramseyEntropy`. -/
theorem ramseyEntropy_homog {r : ℕ} (c : ℝ) (k : Fin r → ℝ) :
    ramseyEntropy (fun i ↦ c * k i) = c * ramseyEntropy k := by
  rw [ramseyEntropy_def, ramseyEntropy_def, ← Finset.mul_sum]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hB :
        (c * ∑ i, k i) * Real.log (c * ∑ i, k i) =
          c * ((∑ i, k i) * Real.log (∑ i, k i)) + c * (∑ i, k i) * Real.log c := by
      rcases eq_or_ne (∑ i, k i) 0 with hsum | hsum
      · simp [hsum]
      · rw [Real.log_mul hc hsum]
        ring
    have hsum :
        ∑ i, (c * k i) * Real.log (c * k i) =
          c * ∑ i, k i * Real.log (k i) + c * (∑ i, k i) * Real.log c := by
      calc
        ∑ i, (c * k i) * Real.log (c * k i)
            = ∑ i, (c * (k i * Real.log (k i)) + c * k i * Real.log c) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rcases eq_or_ne (k i) 0 with hki | hki
              · simp [hki]
              · rw [Real.log_mul hc hki]
                ring
        _ = ∑ i, c * (k i * Real.log (k i)) + ∑ i, c * k i * Real.log c :=
              Finset.sum_add_distrib
        _ = c * ∑ i, k i * Real.log (k i) + c * (∑ i, k i) * Real.log c := by
              rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hB, hsum]
    ring

/-- Nonnegativity of `ramseyEntropy` for coordinatewise nonnegative vectors. -/
theorem ramseyEntropy_nonneg {r : ℕ} {k : Fin r → ℝ} (hk : ∀ i, 0 ≤ k i) :
    0 ≤ ramseyEntropy k := by
  rw [ramseyEntropy_def]
  have hB :
      (∑ i, k i) * Real.log (∑ i, k i) = ∑ i, k i * Real.log (∑ j, k j) := by
    rw [Finset.sum_mul]
  rw [hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases (hk i).eq_or_lt with hki0 | hki_pos
  · simp [← hki0]
  · have hle : k i ≤ ∑ j, k j :=
      Finset.single_le_sum (fun j _ ↦ hk j) (Finset.mem_univ i)
    have hlog : Real.log (k i) ≤ Real.log (∑ j, k j) :=
      Real.log_le_log hki_pos hle
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hlog (hk i))

/-- Strict positivity of `ramseyEntropy` for strictly positive vectors in dimension `r ≥ 2`. -/
theorem ramseyEntropy_pos_of_pos {r : ℕ} (hr : 2 ≤ r) {k : Fin r → ℝ} (hk : ∀ i, 0 < k i) :
    0 < ramseyEntropy k := by
  rw [ramseyEntropy_eq_sum_log_div hk]
  have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := exists_ne i
  have hlt : k i < ∑ l, k l := by
    have htwo : k i + k j ≤ ∑ l, k l := by
      have hsub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ (hk l).le
      simpa [Finset.sum_pair hj.symm] using hle
    linarith [hk j]
  have hdiv : 1 < (∑ l, k l) / k i := (one_lt_div (hk i)).mpr hlt
  exact mul_pos (hk i) (Real.log_pos hdiv)

/-- Global continuity of `ramseyEntropy` on `Fin r → ℝ`. -/
@[fun_prop]
theorem ramseyEntropy_continuous {r : ℕ} : Continuous (ramseyEntropy (r := r)) := by
  unfold ramseyEntropy
  have hsum : Continuous (fun k : Fin r → ℝ ↦ ∑ i, k i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  refine (Real.continuous_mul_log.comp hsum).sub ?_
  exact continuous_finsetSum Finset.univ fun i _ ↦
    Real.continuous_mul_log.comp (continuous_apply i)

/-- Continuity of `ramseyEntropy` on the positive orthant `{k : Fin r → ℝ | ∀ i, 0 < k i}`. -/
theorem ramseyEntropy_continuousOn {r : ℕ} :
    ContinuousOn (ramseyEntropy (r := r)) {k : Fin r → ℝ | ∀ i, 0 < k i} :=
  ramseyEntropy_continuous.continuousOn

end Entropy

/-! ### 2. Coordinate Extrema and Potential `ψ(k)` -/

section Potential

/-- The minimum coordinate `min_i k_i` of a vector `k : Fin r → ℝ` when `r ≠ 0`. -/
noncomputable def minCoord {r : ℕ} [NeZero r] (k : Fin r → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty k

/-- The maximum coordinate `max_i k_i` of a vector `k : Fin r → ℝ` when `r ≠ 0`. -/
noncomputable def maxCoord {r : ℕ} [NeZero r] (k : Fin r → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty k

/-- The imbalance potential `ψ(k) = max (2 * minCoord k - maxCoord k) 0`. -/
noncomputable def ramseyPotential {r : ℕ} [NeZero r] (k : Fin r → ℝ) : ℝ :=
  max (2 * minCoord k - maxCoord k) 0

/-- Definitional unfolding of `minCoord`. -/
lemma minCoord_def {r : ℕ} [NeZero r] (k : Fin r → ℝ) :
    minCoord k = Finset.univ.inf' Finset.univ_nonempty k := by
  rfl

/-- Definitional unfolding of `maxCoord`. -/
lemma maxCoord_def {r : ℕ} [NeZero r] (k : Fin r → ℝ) :
    maxCoord k = Finset.univ.sup' Finset.univ_nonempty k := by
  rfl

/-- Definitional unfolding of `ramseyPotential`. -/
lemma ramseyPotential_def {r : ℕ} [NeZero r] (k : Fin r → ℝ) :
    ramseyPotential k = max (2 * minCoord k - maxCoord k) 0 := by
  rfl

/-- Every coordinate is bounded below by `minCoord k`. -/
lemma minCoord_le {r : ℕ} [NeZero r] (k : Fin r → ℝ) (i : Fin r) : minCoord k ≤ k i :=
  Finset.inf'_le k (Finset.mem_univ i)

/-- The minimum `minCoord k` is attained at some coordinate `i : Fin r`. -/
lemma exists_minCoord_eq {r : ℕ} [NeZero r] (k : Fin r → ℝ) : ∃ i, k i = minCoord k := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty k
  exact ⟨i, hi.symm⟩

/-- Characterization of lower bounds on `minCoord k`. -/
lemma le_minCoord_iff {r : ℕ} [NeZero r] {k : Fin r → ℝ} {a : ℝ} :
    a ≤ minCoord k ↔ ∀ i, a ≤ k i := by
  simp [minCoord_def]

/-- Characterization of strict lower bounds on `minCoord k`. -/
lemma lt_minCoord_iff {r : ℕ} [NeZero r] {k : Fin r → ℝ} {a : ℝ} :
    a < minCoord k ↔ ∀ i, a < k i := by
  simp [minCoord_def]

/-- Every coordinate is bounded above by `maxCoord k`. -/
lemma le_maxCoord {r : ℕ} [NeZero r] (k : Fin r → ℝ) (i : Fin r) : k i ≤ maxCoord k :=
  Finset.le_sup' k (Finset.mem_univ i)

/-- The maximum `maxCoord k` is attained at some coordinate `i : Fin r`. -/
lemma exists_maxCoord_eq {r : ℕ} [NeZero r] (k : Fin r → ℝ) : ∃ i, k i = maxCoord k := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty k
  exact ⟨i, hi.symm⟩

/-- Characterization of upper bounds on `maxCoord k`. -/
lemma maxCoord_le_iff {r : ℕ} [NeZero r] {k : Fin r → ℝ} {a : ℝ} :
    maxCoord k ≤ a ↔ ∀ i, k i ≤ a := by
  simp [maxCoord_def]

/-- Characterization of strict upper bounds on `maxCoord k`. -/
lemma maxCoord_lt_iff {r : ℕ} [NeZero r] {k : Fin r → ℝ} {a : ℝ} :
    maxCoord k < a ↔ ∀ i, k i < a := by
  simp [maxCoord_def]

/-- `minCoord k ≤ maxCoord k`. -/
lemma minCoord_le_maxCoord {r : ℕ} [NeZero r] (k : Fin r → ℝ) :
    minCoord k ≤ maxCoord k := by
  obtain ⟨i, hi⟩ := exists_minCoord_eq k
  rw [← hi]
  exact le_maxCoord k i

/-- On a constant vector, `minCoord` returns the constant. -/
@[simp]
lemma minCoord_const {r : ℕ} [NeZero r] (c : ℝ) : minCoord (fun _ : Fin r ↦ c) = c := by
  rw [minCoord_def]
  exact Finset.inf'_const Finset.univ_nonempty c

/-- On a constant vector, `maxCoord` returns the constant. -/
@[simp]
lemma maxCoord_const {r : ℕ} [NeZero r] (c : ℝ) : maxCoord (fun _ : Fin r ↦ c) = c := by
  rw [maxCoord_def]
  exact Finset.sup'_const Finset.univ_nonempty c

/-- On a constant vector, `ramseyPotential` equals `max c 0`. -/
@[simp]
lemma ramseyPotential_const {r : ℕ} [NeZero r] (c : ℝ) :
    ramseyPotential (fun _ : Fin r ↦ c) = max c 0 := by
  rw [ramseyPotential_def, minCoord_const, maxCoord_const]
  ring_nf

/-- Nonnegativity of `ramseyPotential`. -/
@[simp]
lemma ramseyPotential_nonneg {r : ℕ} [NeZero r] (k : Fin r → ℝ) : 0 ≤ ramseyPotential k :=
  le_max_right _ _

/-- For coordinatewise nonnegative vectors, `ramseyPotential k ≤ minCoord k`. -/
lemma ramseyPotential_le_minCoord {r : ℕ} [NeZero r] {k : Fin r → ℝ} (hk : ∀ i, 0 ≤ k i) :
    ramseyPotential k ≤ minCoord k := by
  have hm : 0 ≤ minCoord k := le_minCoord_iff.mpr hk
  have hle : 2 * minCoord k - maxCoord k ≤ minCoord k := by
    linarith [minCoord_le_maxCoord k]
  exact max_le hle hm

/-- Strict positivity of `ramseyPotential k` implies `0 < 2 * minCoord k - maxCoord k`. -/
lemma two_mul_min_sub_max_pos_of_ramseyPotential_pos {r : ℕ} [NeZero r] {k : Fin r → ℝ}
    (hψ : 0 < ramseyPotential k) : 0 < 2 * minCoord k - maxCoord k := by
  rw [ramseyPotential_def] at hψ
  exact lt_max_iff.mp hψ |>.resolve_right (lt_irrefl 0)

/-- When `0 < ramseyPotential k`, `ramseyPotential k` equals `2 * minCoord k - maxCoord k`. -/
lemma ramseyPotential_eq_of_pos {r : ℕ} [NeZero r] {k : Fin r → ℝ}
    (hψ : 0 < ramseyPotential k) :
    ramseyPotential k = 2 * minCoord k - maxCoord k := by
  rw [ramseyPotential_def]
  exact max_eq_left (two_mul_min_sub_max_pos_of_ramseyPotential_pos hψ).le

/-- Positive homogeneity of `minCoord` under nonnegative scaling. -/
lemma minCoord_homog {r : ℕ} [NeZero r] {c : ℝ} (hc : 0 ≤ c) (k : Fin r → ℝ) :
    minCoord (fun i ↦ c * k i) = c * minCoord k := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_minCoord_eq k
    calc
      minCoord (fun j ↦ c * k j) ≤ c * k i := minCoord_le _ i
      _ = c * minCoord k := by rw [hi]
  · rw [le_minCoord_iff]
    exact fun i ↦ mul_le_mul_of_nonneg_left (minCoord_le k i) hc

/-- Positive homogeneity of `maxCoord` under nonnegative scaling. -/
lemma maxCoord_homog {r : ℕ} [NeZero r] {c : ℝ} (hc : 0 ≤ c) (k : Fin r → ℝ) :
    maxCoord (fun i ↦ c * k i) = c * maxCoord k := by
  apply le_antisymm
  · rw [maxCoord_le_iff]
    exact fun i ↦ mul_le_mul_of_nonneg_left (le_maxCoord k i) hc
  · obtain ⟨i, hi⟩ := exists_maxCoord_eq k
    calc
      c * maxCoord k = c * k i := by rw [hi]
      _ ≤ maxCoord (fun j ↦ c * k j) := le_maxCoord (fun j ↦ c * k j) i

/-- Positive homogeneity of `ramseyPotential` under nonnegative scaling. -/
lemma ramseyPotential_homog {r : ℕ} [NeZero r] {c : ℝ} (hc : 0 ≤ c) (k : Fin r → ℝ) :
    ramseyPotential (fun i ↦ c * k i) = c * ramseyPotential k := by
  rw [ramseyPotential_def, ramseyPotential_def, minCoord_homog hc, maxCoord_homog hc]
  rw [show 2 * (c * minCoord k) - c * maxCoord k = c * (2 * minCoord k - maxCoord k) by ring]
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

end Potential

/-! ### 3. Kullback–Leibler Divergence `D_KL` and `Δ_k(u)` -/

section KLDivergence

/-- Relative-entropy increment associated with removing `u` from `k`:
`Δ_k(u) = ((∑ i, k i) - (∑ i, u i)) * D_KL((k - u) / (B - U) || k / B)`. -/
noncomputable def deltaEntropy {r : ℕ} (k u : Fin r → ℝ) : ℝ :=
  ((∑ i, k i) - (∑ i, u i)) *
    InformationTheory.discreteKLDiv
      (fun i ↦ (k i - u i) / ((∑ j, k j) - (∑ j, u j)))
      (fun i ↦ k i / (∑ j, k j))

/-- Definitional unfolding of `deltaEntropy`. -/
lemma deltaEntropy_def {r : ℕ} (k u : Fin r → ℝ) :
    deltaEntropy k u =
      ((∑ i, k i) - (∑ i, u i)) *
        InformationTheory.discreteKLDiv
          (fun i ↦ (k i - u i) / ((∑ j, k j) - (∑ j, u j)))
          (fun i ↦ k i / (∑ j, k j)) := by
  rfl

/-- Removing the zero vector yields zero relative-entropy increment. -/
@[simp, grind =]
lemma deltaEntropy_zero {r : ℕ} (k : Fin r → ℝ) : deltaEntropy k 0 = 0 := by
  simp [deltaEntropy_def]

/-- Simplified sum formula for `deltaEntropy k u` when `∀ i, 0 < k i - u i`. -/
lemma deltaEntropy_eq_sum {r : ℕ} {k u : Fin r → ℝ} (hc : ∀ i, 0 < k i - u i) :
    deltaEntropy k u =
      ∑ i, (k i - u i) *
        Real.log (((k i - u i) / ((∑ j, k j) - (∑ j, u j))) / (k i / ∑ j, k j)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [deltaEntropy_def]
  · have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hC_pos : 0 < (∑ j, k j) - ∑ j, u j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
    rw [deltaEntropy_def, InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']

end KLDivergence

/-! ### 4. Erdős–Szekeres Multinomial Exponential Bound -/

section ErdosSzekeres

private lemma multinomial_le_update_add_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) {i : ι} (hi : i ∈ s) :
    Nat.multinomial s a ≤ Nat.multinomial s (Function.update a i (a i + 1)) := by
  let b : ι → ℕ := Function.update a i (a i + 1)
  have hprod_pos : 0 < ∏ j ∈ s, (b j)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_left ?_ hprod_pos
  have hprod_eq : ∏ j ∈ s, (b j)! = (a i + 1) * ∏ j ∈ s, (a j)! := by
    rw [← Finset.mul_prod_erase s (fun j ↦ (b j)!) hi,
      ← Finset.mul_prod_erase s (fun j ↦ (a j)!) hi]
    have hbi : (b i)! = (a i + 1) * (a i)! := by
      dsimp only [b]
      rw [Function.update_self, Nat.factorial_succ]
    have hrest : ∏ j ∈ s.erase i, (b j)! = ∏ j ∈ s.erase i, (a j)! := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      dsimp only [b]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hbi, hrest, mul_assoc]
  have hsum_eq : ∑ j ∈ s, b j = (∑ j ∈ s, a j) + 1 := by
    rw [← Finset.add_sum_erase s b hi, ← Finset.add_sum_erase s a hi]
    have hbi : b i = a i + 1 := by dsimp only [b]; rw [Function.update_self]
    have hrest : ∑ j ∈ s.erase i, b j = ∑ j ∈ s.erase i, a j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [b]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hbi, hrest]
    omega
  have hle_sum : a i + 1 ≤ (∑ j ∈ s, a j) + 1 :=
    Nat.add_le_add_right (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) 1
  calc
    (∏ j ∈ s, (b j)!) * Nat.multinomial s a
        = (a i + 1) * ((∏ j ∈ s, (a j)!) * Nat.multinomial s a) := by
          rw [hprod_eq, mul_assoc]
    _ = (a i + 1) * (∑ j ∈ s, a j)! := by rw [Nat.multinomial_spec]
    _ ≤ ((∑ j ∈ s, a j) + 1) * (∑ j ∈ s, a j)! := Nat.mul_le_mul_right _ hle_sum
    _ = (∑ j ∈ s, b j)! := by rw [hsum_eq, Nat.factorial_succ]
    _ = (∏ j ∈ s, (b j)!) * Nat.multinomial s b := (Nat.multinomial_spec s b).symm

private lemma multinomial_mono {ι : Type*} (s : Finset ι) {a b : ι → ℕ}
    (hab : ∀ i ∈ s, a i ≤ b i) : Nat.multinomial s a ≤ Nat.multinomial s b := by
  classical
  suffices haux : ∀ d : ℕ, ∀ a : ι → ℕ, (∀ i ∈ s, a i ≤ b i) → ∑ i ∈ s, (b i - a i) = d →
      Nat.multinomial s a ≤ Nat.multinomial s b from
    haux _ a hab rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a ha hd
    by_cases heq : ∀ i ∈ s, a i = b i
    · rw [Nat.multinomial_congr heq]
    · push Not at heq
      obtain ⟨i, hi, hne⟩ := heq
      have hlt : a i < b i := lt_of_le_of_ne (ha i hi) hne
      let a' : ι → ℕ := Function.update a i (a i + 1)
      have ha' : ∀ j ∈ s, a' j ≤ b j := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; dsimp only [a']; rw [Function.update_self]; omega
        · dsimp only [a']; rw [Function.update_of_ne hji]; exact ha j hj
      have hd' : ∑ j ∈ s, (b j - a' j) < d := by
        rw [← hd, ← Finset.add_sum_erase s (fun j ↦ b j - a' j) hi,
          ← Finset.add_sum_erase s (fun j ↦ b j - a j) hi]
        have hsum_er : ∑ j ∈ s.erase i, (b j - a' j) = ∑ j ∈ s.erase i, (b j - a j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [a']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hi_lt : b i - a' i < b i - a i := by
          dsimp only [a']; rw [Function.update_self]; omega
        omega
      exact (multinomial_le_update_add_one s a hi).trans (ih _ hd' a' ha' rfl)

/-- **Erdős–Szekeres multinomial and exponential Ramsey bound**: for `r ≥ 2` colors and positive
integer clique targets `k : Fin r → ℕ`,
`R(k) ≤ multinomial (k - 1) ≤ multinomial k ≤ exp (H(k))`. -/
theorem erdosSzekeres_multinomial_exp_bound {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) :
    SimpleGraph.multicolorCliqueRamsey k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1) ∧
      Nat.multinomial Finset.univ (fun i ↦ k i - 1) ≤ Nat.multinomial Finset.univ k ∧
      (Nat.multinomial Finset.univ k : ℝ) ≤ Real.exp (ramseyEntropy (fun i ↦ (k i : ℝ))) := by
  have hnt : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have h1 : SimpleGraph.multicolorCliqueRamsey k ≤
      Nat.multinomial Finset.univ (fun i ↦ k i - 1) :=
    SimpleGraph.multicolorCliqueRamsey_le_multinomial hk
  have h2 : Nat.multinomial Finset.univ (fun i ↦ k i - 1) ≤ Nat.multinomial Finset.univ k :=
    multinomial_mono Finset.univ fun i _ ↦ Nat.sub_le (k i) 1
  have h3 : (Nat.multinomial Finset.univ k : ℝ) ≤
      Real.exp (ramseyEntropy (fun i ↦ (k i : ℝ))) := by
    have hcs := PaperLib.Nat.choose_multinomial_le_exp (s := (Finset.univ : Finset (Fin r)))
      (a := k) (n := ∑ i : Fin r, k i) rfl
    have hk_pos : ∀ i : Fin r, (0 : ℝ) < (k i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hk i)
    have hexp_eq :
        ∑ i : Fin r, (k i : ℝ) * Real.log (((∑ j : Fin r, k j : ℕ) : ℝ) / (k i : ℝ)) =
          ramseyEntropy (fun i ↦ (k i : ℝ)) := by
      rw [ramseyEntropy_eq_sum_log_div hk_pos]
      push_cast
      rfl
    rwa [hexp_eq] at hcs
  exact ⟨h1, h2, h3⟩

end ErdosSzekeres

/-! ### 5. Relative-Entropy Identity and Lower Bound -/

section EntropyBounds

/-- Exact KL decomposition of the entropy change when reducing `k` by `u`. -/
theorem entropy_kl_identity {r : ℕ} (k u : Fin r → ℝ) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 < k i - u i) :
    ramseyEntropy k + ∑ i, u i * Real.log (k i / ∑ j, k j) -
        ramseyEntropy (fun i ↦ k i - u i) =
      deltaEntropy k u := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [deltaEntropy_def]
  · have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    set B : ℝ := ∑ i, k i
    set U : ℝ := ∑ i, u i
    set C : ℝ := ∑ i, (k i - u i)
    have hB_pos : 0 < B := Finset.sum_pos (fun i _ ↦ hk i) Finset.univ_nonempty
    have hC_pos : 0 < C := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
    have hC_eq : C = B - U := by dsimp only [C, B, U]; rw [Finset.sum_sub_distrib]
    have hU_term :
        ∑ i, u i * Real.log (k i / B) = ∑ i, u i * Real.log (k i) - U * Real.log B := by
      calc
        ∑ i, u i * Real.log (k i / B)
            = ∑ i, (u i * Real.log (k i) - u i * Real.log B) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.log_div (hk i).ne' hB_pos.ne', mul_sub]
        _ = ∑ i, u i * Real.log (k i) - ∑ i, u i * Real.log B := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ i, u i * Real.log (k i) - U * Real.log B := by rw [← Finset.sum_mul]
    have hcomb_log :
        -∑ i, k i * Real.log (k i) + ∑ i, u i * Real.log (k i) =
          -∑ i, (k i - u i) * Real.log (k i) := by
      have hsub : ∑ i, (k i - u i) * Real.log (k i) =
          ∑ i, k i * Real.log (k i) - ∑ i, u i * Real.log (k i) := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
      linarith
    have hdelta_eq :
        deltaEntropy k u =
          ∑ i, (k i - u i) * (Real.log (k i - u i) - Real.log C -
            (Real.log (k i) - Real.log B)) := by
      rw [deltaEntropy_eq_sum hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : (∑ j, k j) - ∑ j, u j = C := hC_eq.symm
      have hdiv1 : (k i - u i) / C ≠ 0 := div_ne_zero (hc i).ne' hC_pos.ne'
      have hdiv2 : k i / B ≠ 0 := div_ne_zero (hk i).ne' hB_pos.ne'
      rw [hsub]
      change (k i - u i) * Real.log (((k i - u i) / C) / (k i / B)) = _
      rw [Real.log_div hdiv1 hdiv2, Real.log_div (hc i).ne' hC_pos.ne',
        Real.log_div (hk i).ne' hB_pos.ne']
    have hdelta_expand :
        deltaEntropy k u =
          ∑ i, (k i - u i) * Real.log (k i - u i) - C * Real.log C -
            ∑ i, (k i - u i) * Real.log (k i) + C * Real.log B := by
      rw [hdelta_eq]
      calc
        ∑ i, (k i - u i) * (Real.log (k i - u i) - Real.log C -
            (Real.log (k i) - Real.log B))
            = ∑ i, ((k i - u i) * Real.log (k i - u i) - (k i - u i) * Real.log C -
                (k i - u i) * Real.log (k i) + (k i - u i) * Real.log B) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ i, (k i - u i) * Real.log (k i - u i) - ∑ i, (k i - u i) * Real.log C -
              ∑ i, (k i - u i) * Real.log (k i) + ∑ i, (k i - u i) * Real.log B := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ i, (k i - u i) * Real.log (k i - u i) - C * Real.log C -
              ∑ i, (k i - u i) * Real.log (k i) + C * Real.log B := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [ramseyEntropy_def, ramseyEntropy_def]
    change B * Real.log B - ∑ i, k i * Real.log (k i) + ∑ i, u i * Real.log (k i / B) -
        (C * Real.log C - ∑ i, (k i - u i) * Real.log (k i - u i)) = deltaEntropy k u
    rw [hU_term, hdelta_expand]
    have hB_split : B * Real.log B - U * Real.log B = C * Real.log B := by
      rw [hC_eq, sub_mul]
    linarith [hcomb_log, hB_split]

private lemma scalar_kl_lower_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) ^ 2 / (2 * max x y) ≤ x * Real.log (x / y) - x + y := by
  have hred :
      (x - y) ^ 2 / (2 * max x y) =
        y * ((x / y - 1) ^ 2 / (2 * max (x / y) 1)) := by
    have hmax : max x y = y * max (x / y) 1 := by
      rw [mul_max_of_nonneg _ _ hy.le, mul_one, mul_div_cancel₀ _ hy.ne']
    rw [hmax]
    have hne_max : max (x / y) 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    field_simp [hy.ne', hne_max]
  have hrhs :
      x * Real.log (x / y) - x + y = y * ((x / y) * Real.log (x / y) - (x / y) + 1) := by
    field_simp [hy.ne']
  rw [hred, hrhs]
  refine mul_le_mul_of_nonneg_left ?_ hy.le
  set s : ℝ := x / y
  have hs_pos : 0 < s := div_pos hx hy
  rcases le_total 1 s with hs1 | hs1
  · rw [max_eq_left hs1]
    set t : ℝ := s - 1
    have ht_nn : 0 ≤ t := sub_nonneg.mpr hs1
    have hlog : 2 * t / (t + 2) ≤ Real.log s := by
      simpa [t, add_comm, add_left_comm, add_assoc] using Real.le_log_one_add_of_nonneg ht_nn
    have halg : t ^ 2 / (2 * s) ≤ s * (2 * t / (t + 2)) - s + 1 := by
      have hs_add : t + 2 = s + 1 := by dsimp only [t]; ring
      rw [hs_add]
      have hs1_pos : 0 < s + 1 := by linarith
      have hmid : t ^ 2 / (s + 1) = s * (2 * t / (s + 1)) - s + 1 := by
        dsimp only [t]
        field_simp [hs1_pos.ne']
        ring
      rw [← hmid]
      gcongr
      linarith
    have hmul : s * (2 * t / (t + 2)) ≤ s * Real.log s :=
      mul_le_mul_of_nonneg_left hlog hs_pos.le
    linarith
  · rw [max_eq_right hs1]
    let g : ℝ → ℝ := fun u ↦ -(u * Real.log u) + (u - 1) + (u - 1) ^ 2 / 2
    have hg1 : g 1 = 0 := by simp [g]
    have hg_cont : ContinuousOn g (Set.Ioc 0 1) := by
      refine ((Real.continuous_mul_log.neg.add (continuous_id.sub continuous_const)).add
        (((continuous_id.sub continuous_const).pow 2).div_const 2)).continuousOn
    have hg_mono : MonotoneOn g (Set.Ioc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1) hg_cont
        (f' := fun u ↦ (u - 1) - Real.log u) ?_ ?_
      · intro u hu
        rw [interior_Ioc] at hu
        have hu_ne : u ≠ 0 := hu.1.ne'
        have hd1 : HasDerivAt (fun v ↦ -(v * Real.log v)) (-(Real.log u + 1)) u :=
          (Real.hasDerivAt_mul_log hu_ne).neg
        have hd2 : HasDerivAt (fun v : ℝ ↦ v - 1) 1 u := (hasDerivAt_id u).sub_const 1
        have hd3 : HasDerivAt (fun v : ℝ ↦ (v - 1) ^ 2 / 2) (u - 1) u := by
          have hpow := ((hasDerivAt_id u).sub_const 1).pow 2
          simpa [Nat.cast_ofNat] using hpow.div_const 2
        exact (((hd1.add hd2).add hd3).congr_deriv (by ring)).hasDerivWithinAt
      · intro u hu
        rw [interior_Ioc] at hu
        exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos hu.1)
    have hgs : g s ≤ g 1 := hg_mono ⟨hs_pos, hs1⟩ ⟨zero_lt_one, le_rfl⟩ hs1
    rw [hg1] at hgs
    dsimp only [g] at hgs
    linarith

/-- Quadratic lower bound on the relative-entropy increment `Δ_k(u)`. -/
theorem entropy_kl_lower_bound {r : ℕ} (k u : Fin r → ℝ) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 < k i - u i) :
    (1 / 2 : ℝ) * ∑ i, (u i - (k i / ∑ j, k j) * ∑ j, u j) ^ 2 / k i ≤ deltaEntropy k u := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [deltaEntropy_def]
  · have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    set B : ℝ := ∑ j, k j
    set U : ℝ := ∑ j, u j
    set C : ℝ := ∑ j, (k j - u j)
    have hB_pos : 0 < B := Finset.sum_pos (fun j _ ↦ hk j) Finset.univ_nonempty
    have hU_nn : 0 ≤ U := Finset.sum_nonneg fun j _ ↦ hu j
    have hC_pos : 0 < C := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
    have hC_eq : C = B - U := by dsimp only [C, B, U]; rw [Finset.sum_sub_distrib]
    let q : Fin r → ℝ := fun i ↦ k i / B
    let c : Fin r → ℝ := fun i ↦ k i - u i
    let y : Fin r → ℝ := fun i ↦ C * q i
    have hq_pos : ∀ i, 0 < q i := fun i ↦ div_pos (hk i) hB_pos
    have hy_pos : ∀ i, 0 < y i := fun i ↦ mul_pos hC_pos (hq_pos i)
    have hq_sum : ∑ i, q i = 1 := by
      simp_rw [q, ← Finset.sum_div]
      exact div_self hB_pos.ne'
    have hy_sum : ∑ i, y i = C := by
      simp_rw [y, ← Finset.mul_sum, hq_sum, mul_one]
    have hdelta_rew :
        deltaEntropy k u = ∑ i, (c i * Real.log (c i / y i) - c i + y i) := by
      have hzero : ∑ i, (-c i + y i) = 0 := by
        calc
          ∑ i, (-c i + y i) = ∑ i, (y i - c i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i, y i - ∑ i, c i := by rw [Finset.sum_sub_distrib]
          _ = C - C := by rw [hy_sum]
          _ = 0 := sub_self C
      calc
        deltaEntropy k u
            = ∑ i, c i * Real.log ((c i / C) / q i) := by
              have hsub : (∑ j, k j) - ∑ j, u j = C := hC_eq.symm
              simpa [c, q, B, hsub] using deltaEntropy_eq_sum hc
        _ = ∑ i, c i * Real.log (c i / y i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [y]
              rw [div_div, mul_comm C (q i)]
        _ = ∑ i, c i * Real.log (c i / y i) + ∑ i, (-c i + y i) := by rw [hzero, add_zero]
        _ = ∑ i, (c i * Real.log (c i / y i) - c i + y i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm_le : ∀ i, (u i - q i * U) ^ 2 / (2 * k i) ≤
        c i * Real.log (c i / y i) - c i + y i := fun i ↦ by
      have hdiff : c i - y i = -(u i - q i * U) := by
        have hBq : B * q i = k i := mul_div_cancel₀ (k i) hB_pos.ne'
        calc
          c i - y i = (k i - u i) - C * q i := rfl
          _ = (k i - u i) - (B - U) * q i := by rw [hC_eq]
          _ = k i - u i - (B * q i - U * q i) := by ring
          _ = -(u i - q i * U) := by rw [hBq]; ring
      have hsq : (u i - q i * U) ^ 2 = (c i - y i) ^ 2 := by rw [hdiff, neg_sq]
      have hmax_le : max (c i) (y i) ≤ k i := by
        refine max_le ?_ ?_
        · have := hu i; dsimp only [c]; linarith
        · calc
            y i = C * q i := rfl
            _ = (B - U) * q i := by rw [hC_eq]
            _ ≤ B * q i := mul_le_mul_of_nonneg_right (by linarith) (hq_pos i).le
            _ = k i := mul_div_cancel₀ (k i) hB_pos.ne'
      have hmax_pos : 0 < 2 * max (c i) (y i) :=
        mul_pos two_pos (lt_of_lt_of_le (hc i) (le_max_left _ _))
      have hstep : (u i - q i * U) ^ 2 / (2 * k i) ≤ (c i - y i) ^ 2 / (2 * max (c i) (y i)) := by
        rw [hsq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hmax_pos (mul_le_mul_of_nonneg_left hmax_le
          zero_le_two)
      exact hstep.trans (scalar_kl_lower_bound (hc i) (hy_pos i))
    calc
      (1 / 2 : ℝ) * ∑ i, (u i - q i * U) ^ 2 / k i
          = ∑ i, (u i - q i * U) ^ 2 / (2 * k i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ ≤ ∑ i, (c i * Real.log (c i / y i) - c i + y i) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = deltaEntropy k u := hdelta_rew.symm

/-- Nonnegativity of `deltaEntropy k u` when `k > 0`, `u ≥ 0`, and `k - u > 0`. -/
theorem deltaEntropy_nonneg {r : ℕ} {k u : Fin r → ℝ} (hk : ∀ i, 0 < k i)
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 < k i - u i) : 0 ≤ deltaEntropy k u := by
  have hsum : 0 ≤ (1 / 2 : ℝ) * ∑ i, (u i - (k i / ∑ j, k j) * ∑ j, u j) ^ 2 / k i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hk i).le)
  exact hsum.trans (entropy_kl_lower_bound k u hk hu hc)

end EntropyBounds

/-! ### 6. Potential One-Step Bound -/

section PotentialStep

private lemma sq_two_mul_sub_le {r : ℕ} {k z : Fin r → ℝ} (hk : ∀ i, 0 < k i) (j h : Fin r) :
    (2 * z j - z h) ^ 2 ≤ (4 * k j + k h) * ∑ i, z i ^ 2 / k i := by
  set S : ℝ := ∑ i, z i ^ 2 / k i
  have hterm_nn : ∀ i, 0 ≤ z i ^ 2 / k i := fun i ↦ div_nonneg (sq_nonneg _) (hk i).le
  by_cases hjh : j = h
  · subst hjh
    have hj_le : z j ^ 2 / k j ≤ S :=
      Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ j)
    have hid : (2 * z j - z j) ^ 2 = k j * (z j ^ 2 / k j) := by
      have hkj : k j ≠ 0 := (hk j).ne'
      field_simp [hkj]
      ring
    have hcoeff : k j ≤ 4 * k j + k j := by linarith [hk j]
    calc
      (2 * z j - z j) ^ 2 = k j * (z j ^ 2 / k j) := hid
      _ ≤ (4 * k j + k j) * (z j ^ 2 / k j) := mul_le_mul_of_nonneg_right hcoeff (hterm_nn j)
      _ ≤ (4 * k j + k j) * S := mul_le_mul_of_nonneg_left hj_le (by linarith [hk j])
  · have hpair_le : z j ^ 2 / k j + z h ^ 2 / k h ≤ S := by
      have hsub : ({j, h} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hterm_nn i
      simpa [Finset.sum_pair hjh] using hsum
    have hcs_pair : (2 * z j - z h) ^ 2 ≤ (4 * k j + k h) * (z j ^ 2 / k j + z h ^ 2 / k h) := by
      have hden_pos : 0 < k j * k h := mul_pos (hk j) (hk h)
      refine le_of_mul_le_mul_right ?_ hden_pos
      have hid :
          (4 * k j + k h) * (z j ^ 2 / k j + z h ^ 2 / k h) * (k j * k h) -
            (2 * z j - z h) ^ 2 * (k j * k h) = (k h * z j + 2 * k j * z h) ^ 2 := by
        field_simp [(hk j).ne', (hk h).ne']
        ring
      nlinarith [sq_nonneg (k h * z j + 2 * k j * z h)]
    exact hcs_pair.trans (mul_le_mul_of_nonneg_left hpair_le (by linarith [hk j, hk h]))

/-- One-step bound on the decrease of the imbalance potential `ramseyPotential` in terms of the
coordinate sum `∑ i, u i` and the relative-entropy increment `deltaEntropy k u`. -/
theorem potential_step_bound {r : ℕ} [NeZero r] {k u : Fin r → ℝ}
    (hk : ∀ i, 0 < k i) (hψ : 0 < ramseyPotential k) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ i, 0 < k i - u i) {Γ : ℝ} (hΓ : 0 < Γ) :
    Γ * (ramseyPotential k - ramseyPotential (fun i ↦ k i - u i)) ≤
      4 * Γ * (∑ i, u i) / (r : ℝ) + (1 / 2 : ℝ) * deltaEntropy k u +
        10 * Γ ^ 2 * minCoord k := by
  let c : Fin r → ℝ := fun i ↦ k i - u i
  obtain ⟨j, hj⟩ := exists_minCoord_eq c
  obtain ⟨h, hh⟩ := exists_maxCoord_eq c
  have hm_pos : 0 < minCoord k := lt_minCoord_iff.mpr hk
  have hM_lt : maxCoord k < 2 * minCoord k := by
    linarith [two_mul_min_sub_max_pos_of_ramseyPotential_pos hψ]
  have hpot_le : ramseyPotential k - ramseyPotential c ≤ 2 * u j - u h := by
    have hψk : ramseyPotential k = 2 * minCoord k - maxCoord k := ramseyPotential_eq_of_pos hψ
    have hψc : 2 * minCoord c - maxCoord c ≤ ramseyPotential c := le_max_left _ _
    have hkj : minCoord k ≤ k j := minCoord_le k j
    have hkh : k h ≤ maxCoord k := le_maxCoord k h
    have hcj : c j = minCoord c := hj
    have hch : c h = maxCoord c := hh
    dsimp only [c] at hcj hch
    linarith
  set B : ℝ := ∑ i, k i
  set U : ℝ := ∑ i, u i
  let q : Fin r → ℝ := fun i ↦ k i / B
  let z : Fin r → ℝ := fun i ↦ u i - q i * U
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hB_ge : (r : ℝ) * minCoord k ≤ B := by
    calc
      (r : ℝ) * minCoord k = ∑ _i : Fin r, minCoord k := by simp
      _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum fun i _ ↦ minCoord_le k i
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hr_pos hm_pos) hB_ge
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ hu i
  have hqj_le : q j ≤ 2 / (r : ℝ) := by
    have hkj_lt : k j < 2 * minCoord k := lt_of_le_of_lt (le_maxCoord k j) hM_lt
    calc
      q j = k j / B := rfl
      _ ≤ (2 * minCoord k) / ((r : ℝ) * minCoord k) :=
          div_le_div₀ (by positivity) hkj_lt.le (mul_pos hr_pos hm_pos) hB_ge
      _ = 2 / (r : ℝ) := by
          field_simp [hr_pos.ne', hm_pos.ne']
  have hqh_nn : 0 ≤ q h := div_nonneg (hk h).le hB_pos.le
  have hlin : 2 * u j - u h ≤ 4 * U / (r : ℝ) + |2 * z j - z h| := by
    have hdecomp : 2 * u j - u h = (2 * q j - q h) * U + (2 * z j - z h) := by
      dsimp only [z]; ring
    have hcoef : (2 * q j - q h) * U ≤ 4 * U / (r : ℝ) := by
      calc
        (2 * q j - q h) * U ≤ (2 * q j) * U :=
            mul_le_mul_of_nonneg_right (by linarith) hU_nn
        _ ≤ (2 * (2 / (r : ℝ))) * U :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqj_le zero_le_two) hU_nn
        _ = 4 * U / (r : ℝ) := by ring
    linarith [le_abs_self (2 * z j - z h)]
  have hkl_lower : (1 / 2 : ℝ) * ∑ i, z i ^ 2 / k i ≤ deltaEntropy k u :=
    entropy_kl_lower_bound k u hk hu hc
  have hcs : |2 * z j - z h| ^ 2 ≤ 20 * minCoord k * deltaEntropy k u := by
    rw [sq_abs]
    have hkj_le : k j ≤ 2 * minCoord k := ((le_maxCoord k j).trans_lt hM_lt).le
    have hkh_le : k h ≤ 2 * minCoord k := ((le_maxCoord k h).trans_lt hM_lt).le
    have hsum_nn : 0 ≤ ∑ i, z i ^ 2 / k i :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hk i).le
    calc
      (2 * z j - z h) ^ 2 ≤ (4 * k j + k h) * ∑ i, z i ^ 2 / k i := sq_two_mul_sub_le hk j h
      _ ≤ (10 * minCoord k) * ∑ i, z i ^ 2 / k i :=
          mul_le_mul_of_nonneg_right (by linarith) hsum_nn
      _ ≤ (10 * minCoord k) * (2 * deltaEntropy k u) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 20 * minCoord k * deltaEntropy k u := by ring
  have hquad : Γ * |2 * z j - z h| ≤ (1 / 2 : ℝ) * deltaEntropy k u + 10 * Γ ^ 2 * minCoord k := by
    have hsq_diff := sq_nonneg (|2 * z j - z h| - 20 * Γ * minCoord k)
    have hmul :
        40 * minCoord k * (Γ * |2 * z j - z h|) ≤
          40 * minCoord k * ((1 / 2 : ℝ) * deltaEntropy k u + 10 * Γ ^ 2 * minCoord k) := by
      linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  calc
    Γ * (ramseyPotential k - ramseyPotential c)
        ≤ Γ * (2 * u j - u h) := mul_le_mul_of_nonneg_left hpot_le hΓ.le
    _ ≤ Γ * (4 * U / (r : ℝ) + |2 * z j - z h|) := mul_le_mul_of_nonneg_left hlin hΓ.le
    _ = 4 * Γ * U / (r : ℝ) + Γ * |2 * z j - z h| := by ring
    _ ≤ 4 * Γ * U / (r : ℝ) + ((1 / 2 : ℝ) * deltaEntropy k u + 10 * Γ ^ 2 * minCoord k) :=
        add_le_add_right hquad _
    _ = 4 * Γ * U / (r : ℝ) + (1 / 2 : ℝ) * deltaEntropy k u + 10 * Γ ^ 2 * minCoord k := by ring

end PotentialStep

end Papers.arxiv_2609_04596
