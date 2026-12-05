module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scott's Truncated Quadratic Index Function (`arXiv:2608.24740v1`)

This module defines Scott's truncated quadratic function `scottPhi D x`, proves its basic
monotonicity, Lipschitz, supporting-tangent, and finite weighted Jensen inequalities (including
subpartition and density variants), and establishes the core algebraic index-increment inequality
for irregular triads from Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`), all under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2608_24740.scottPhi`, `Papers.arxiv_2608_24740.scottPhi_def`,
  `Papers.arxiv_2608_24740.scottPhi_of_le`, `Papers.arxiv_2608_24740.scottPhi_of_ge`,
  `Papers.arxiv_2608_24740.scottPhi_zero`, `Papers.arxiv_2608_24740.scottPhi_nonneg`,
  `Papers.arxiv_2608_24740.scottPhi_mono`, `Papers.arxiv_2608_24740.scottPhi_le_four_mul`,
  `Papers.arxiv_2608_24740.scottPhi_sub_le_lipschitz`: definition and basic analytic properties
  of Scott's truncated quadratic function.
- `Papers.arxiv_2608_24740.scottPhi_tangent_le`,
  `Papers.arxiv_2608_24740.scottPhi_jensen_weighted`,
  `Papers.arxiv_2608_24740.scottPhi_jensen_subpartition`,
  `Papers.arxiv_2608_24740.scottPhi_jensen_of_density`,
  `Papers.arxiv_2608_24740.scottPhi_jensen_subpartition_of_density`: supporting-tangent
  convexity and finite weighted Jensen inequalities for partitions, subpartitions, and sparse edge
  densities.
- `Papers.arxiv_2608_24740.scottPhi_irregular_boost`: algebraic index-increment inequality for
  an irregular triad of bounded density.

## Source correspondence

All references are to `sparse-removal.tex` (`arXiv:2608.24740v1`):

- Section `\label{app:regularity}`, lines 1608–1623 (`\phi(x)` definition and `4Dx` upper bound):
  `scottPhi`, `scottPhi_def`, `scottPhi_of_le`, `scottPhi_of_ge`, `scottPhi_zero`,
  `scottPhi_nonneg`, `scottPhi_le_four_mul`.
- Section `\label{app:regularity}`, lines 1995–2025 (`\label{eqn:indincA3}`, `\label{eqn:indincA4}`:
  subpartition Jensen step and `4D`-Lipschitz monotonicity bound): `scottPhi_mono`,
  `scottPhi_sub_le_lipschitz`, `scottPhi_jensen_subpartition`,
  `scottPhi_jensen_subpartition_of_density`.
- Section `\label{app:regularity}`, lines 2070–2122 (`\label{clm:indinc1}`,
  `\label{eqn:clmstep11}`: supporting tangent and single-triad irregularity increment):
  `scottPhi_tangent_le`, `scottPhi_jensen_weighted`, `scottPhi_jensen_of_density`,
  `scottPhi_irregular_boost`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2608_24740

/-- Scott's truncated quadratic function `\phi(x) = x^2` for `x \le 2D` and `4D(x - D)` for
`x \ge 2D`. -/
noncomputable def scottPhi (D x : ℝ) : ℝ :=
  if x ≤ 2 * D then x ^ 2 else 4 * D * (x - D)

/-- Unfolding equation for `scottPhi`. -/
lemma scottPhi_def (D x : ℝ) :
    scottPhi D x = if x ≤ 2 * D then x ^ 2 else 4 * D * (x - D) := by
  rfl

/-- Evaluation of `scottPhi D x` on the quadratic regime `x \le 2 * D`. -/
lemma scottPhi_of_le {D x : ℝ} (h : x ≤ 2 * D) : scottPhi D x = x ^ 2 := by
  simp [scottPhi_def, h]

/-- Evaluation of `scottPhi D x` on the linear regime `2 * D \le x`. -/
lemma scottPhi_of_ge {D x : ℝ} (h : 2 * D ≤ x) : scottPhi D x = 4 * D * (x - D) := by
  rw [scottPhi_def]
  split_ifs with hle
  · rw [le_antisymm hle h]
    ring
  · rfl

/-- At `x = 0`, `scottPhi D 0 = 0` whenever `0 \le D`. -/
@[simp]
lemma scottPhi_zero {D : ℝ} (hD : 0 ≤ D) : scottPhi D 0 = 0 := by
  rw [scottPhi_of_le (by linarith)]
  ring

/-- For `0 \le D` and `0 \le x`, `0 \le scottPhi D x`. -/
lemma scottPhi_nonneg {D x : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) : 0 ≤ scottPhi D x := by
  by_cases h : x ≤ 2 * D
  · rw [scottPhi_of_le h, sq]
    exact mul_nonneg hx hx
  · rw [scottPhi_of_ge (le_of_not_ge h)]
    exact mul_nonneg (by linarith) (by linarith [not_le.mp h])

/-- For `0 \le D`, `scottPhi D` is nondecreasing on `[0, \infty)`. -/
lemma scottPhi_mono {D x y : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hxy : x ≤ y) :
    scottPhi D x ≤ scottPhi D y := by
  by_cases hx2 : x ≤ 2 * D <;> by_cases hy2 : y ≤ 2 * D
  · rw [scottPhi_of_le hx2, scottPhi_of_le hy2]
    nlinarith
  · rw [scottPhi_of_le hx2, scottPhi_of_ge (le_of_not_ge hy2)]
    nlinarith [sq_nonneg (2 * D - x)]
  · exact absurd (le_trans hxy hy2) hx2
  · rw [scottPhi_of_ge (le_of_not_ge hx2), scottPhi_of_ge (le_of_not_ge hy2)]
    nlinarith

/-- For `0 \le D` and `0 \le x`, `scottPhi D x \le 4 * D * x`. -/
lemma scottPhi_le_four_mul {D x : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) :
    scottPhi D x ≤ 4 * D * x := by
  by_cases h : x ≤ 2 * D
  · rw [scottPhi_of_le h]
    nlinarith
  · rw [scottPhi_of_ge (le_of_not_ge h)]
    nlinarith

/-- Supporting-tangent lower bound for `scottPhi D` at `x \ge 0` and `y \ge 0` when `D \ge 0`. -/
lemma scottPhi_tangent_le {D x y : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    scottPhi D x + min (2 * x) (4 * D) * (y - x) ≤ scottPhi D y := by
  by_cases hx2 : x ≤ 2 * D
  · rw [min_eq_left (by linarith), scottPhi_of_le hx2]
    by_cases h2y : 2 * y ≤ x
    · have hle0 : x ^ 2 + 2 * x * (y - x) ≤ 0 := by
        calc x ^ 2 + 2 * x * (y - x) = x * (2 * y - x) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
      exact hle0.trans (scottPhi_nonneg hD hy)
    · by_cases hy2 : y ≤ 2 * D
      · rw [scottPhi_of_le hy2]
        nlinarith [sq_nonneg (y - x)]
      · rw [scottPhi_of_ge (le_of_not_ge hy2)]
        nlinarith [sq_nonneg (2 * D - x)]
  · have hxge : 2 * D ≤ x := le_of_not_ge hx2
    rw [min_eq_right (by linarith), scottPhi_of_ge hxge]
    by_cases hy2 : y ≤ 2 * D
    · rw [scottPhi_of_le hy2]
      nlinarith [sq_nonneg (y - 2 * D)]
    · rw [scottPhi_of_ge (le_of_not_ge hy2)]
      linarith

/-- For `0 \le D` and `0 \le x \le y`, `scottPhi D y - scottPhi D x \le 4 * D * (y - x)`. -/
lemma scottPhi_sub_le_lipschitz {D x y : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hxy : x ≤ y) :
    scottPhi D y - scottPhi D x ≤ 4 * D * (y - x) := by
  have ht := scottPhi_tangent_le hD (hx.trans hxy) hx
  have hm : min (2 * y) (4 * D) * (y - x) ≤ 4 * D * (y - x) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hxy)
  linarith

/-- Finite subpartition Jensen inequality for `scottPhi D` (`D \ge 0`), adjoining a residual
weight `K - \sum_{i \in s} w_i` with value `0`. -/
theorem scottPhi_jensen_subpartition {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {D K : ℝ}
    (hD : 0 ≤ D) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hK : ∑ i ∈ s, w i ≤ K) :
    scottPhi D ((∑ i ∈ s, w i * x i) / K) * K ≤ ∑ i ∈ s, scottPhi D (x i) * w i := by
  have hWnonneg : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hKnonneg : 0 ≤ K := hWnonneg.trans hK
  rcases eq_or_lt_of_le hKnonneg with rfl | hKpos
  · simpa using Finset.sum_nonneg fun i hi ↦
      mul_nonneg (scottPhi_nonneg hD (hx i hi)) (hw i hi)
  · let x₀ := (∑ i ∈ s, w i * x i) / K
    let m := min (2 * x₀) (4 * D)
    have hnum_nonneg : 0 ≤ ∑ i ∈ s, w i * x i :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)
    have hx₀ : 0 ≤ x₀ := div_nonneg hnum_nonneg hKpos.le
    have hsum :
        ∑ i ∈ s, (scottPhi D x₀ * w i + m * (w i * x i - w i * x₀)) ≤
          ∑ i ∈ s, scottPhi D (x i) * w i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have ht := mul_le_mul_of_nonneg_right (scottPhi_tangent_le hD hx₀ (hx i hi)) (hw i hi)
      linarith
    have h0 : (scottPhi D x₀ + m * (0 - x₀)) * (K - ∑ i ∈ s, w i) ≤ 0 := by
      have ht := mul_le_mul_of_nonneg_right (scottPhi_tangent_le hD hx₀ le_rfl) (sub_nonneg.mpr hK)
      rw [scottPhi_zero hD, zero_mul] at ht
      exact ht
    have hsum_eq :
        ∑ i ∈ s, (scottPhi D x₀ * w i + m * (w i * x i - w i * x₀)) =
          scottPhi D x₀ * (∑ i ∈ s, w i) +
            m * (∑ i ∈ s, w i * x i - (∑ i ∈ s, w i) * x₀) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
    have hKx₀ : K * x₀ = ∑ i ∈ s, w i * x i := mul_div_cancel₀ _ hKpos.ne'
    calc scottPhi D x₀ * K
        = (scottPhi D x₀ * (∑ i ∈ s, w i) +
            m * (∑ i ∈ s, w i * x i - (∑ i ∈ s, w i) * x₀)) +
          (scottPhi D x₀ + m * (0 - x₀)) * (K - ∑ i ∈ s, w i) := by
          rw [← hKx₀]
          ring
      _ ≤ (∑ i ∈ s, scottPhi D (x i) * w i) + 0 := add_le_add (hsum_eq ▸ hsum) h0
      _ = ∑ i ∈ s, scottPhi D (x i) * w i := add_zero _

/-- Finite weighted Jensen inequality for `scottPhi D` (`D \ge 0`) over nonnegative weights
`w` and values `x`. -/
theorem scottPhi_jensen_weighted {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    scottPhi D ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) * ∑ i ∈ s, w i ≤
      ∑ i ∈ s, scottPhi D (x i) * w i :=
  scottPhi_jensen_subpartition s w x hD hw hx le_rfl

private lemma sum_mul_div_div_eq {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (p : ℝ)
    (hzero : ∀ i ∈ s, w i = 0 → e i = 0) :
    ∑ i ∈ s, w i * ((e i / w i) / p) = (∑ i ∈ s, e i) / p := by
  have hterm : ∀ i ∈ s, w i * ((e i / w i) / p) = e i / p := by
    intro i hi
    by_cases hwi : w i = 0
    · simp [hwi, hzero i hi hwi]
    · rw [mul_div_assoc', mul_div_cancel₀ _ hwi]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]

/-- Finite subpartition Jensen inequality for `scottPhi D` (`D \ge 0`) expressed in terms of
sparse edge counts `e` and normalizing probability `p > 0` over weights `w` with sum at most
`K`. -/
theorem scottPhi_jensen_subpartition_of_density {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    {D p K : ℝ} (hD : 0 ≤ D) (hp : 0 < p) (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hzero : ∀ i ∈ s, w i = 0 → e i = 0) (hK : ∑ i ∈ s, w i ≤ K) :
    scottPhi D (((∑ i ∈ s, e i) / K) / p) * K ≤
      ∑ i ∈ s, scottPhi D ((e i / w i) / p) * w i := by
  have hx : ∀ i ∈ s, 0 ≤ (e i / w i) / p :=
    fun i hi ↦ div_nonneg (div_nonneg (he i hi) (hw i hi)) hp.le
  have h := scottPhi_jensen_subpartition s w (fun i ↦ (e i / w i) / p) hD hw hx hK
  rwa [sum_mul_div_div_eq s w e p hzero, div_right_comm] at h

/-- Finite weighted Jensen inequality for `scottPhi D` (`D \ge 0`) expressed in terms of sparse
edge counts `e` and normalizing probability `p > 0`. -/
theorem scottPhi_jensen_of_density {ι : Type*} (s : Finset ι) (w e : ι → ℝ) {D p : ℝ}
    (hD : 0 ≤ D) (hp : 0 < p) (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hzero : ∀ i ∈ s, w i = 0 → e i = 0) :
    scottPhi D (((∑ i ∈ s, e i) / ∑ i ∈ s, w i) / p) * ∑ i ∈ s, w i ≤
      ∑ i ∈ s, scottPhi D ((e i / w i) / p) * w i :=
  scottPhi_jensen_subpartition_of_density s w e hD hp hw he hzero le_rfl

/-- Algebraic index-increment inequality for `scottPhi`: if weights `w` on `s` sum to `1`, values
`x \ge 0` average to `x₀ \le \delta D` with `\delta \in (0, 1/4]` and `D = 48 / \delta^2`, and
some `i₀ \in s` has `w i₀ \ge \delta` and `|x i₀ - x₀| > \delta`, then the weighted `scottPhi`
sum exceeds `scottPhi D x₀` by at least `\delta^3`. -/
theorem scottPhi_irregular_boost {ι : Type*} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (w x : ι → ℝ) {D δ x₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hD : D = 48 / δ ^ 2)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hxavg : ∑ i ∈ s, w i * x i = x₀)
    (hx₀ : x₀ ≤ δ * D) (hw₀ : δ ≤ w i₀) (hdev : δ < |x i₀ - x₀|) :
    scottPhi D x₀ + δ ^ 3 ≤ ∑ i ∈ s, w i * scottPhi D (x i) := by
  have hDpos : 0 < D := by rw [hD]; positivity
  have hx₀nonneg : 0 ≤ x₀ := by
    rw [← hxavg]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)
  have hx₀le : x₀ ≤ 2 * D := by nlinarith
  have hphi₀ : scottPhi D x₀ = x₀ ^ 2 := scottPhi_of_le hx₀le
  let ρ : ℝ → ℝ := fun y ↦ scottPhi D y - scottPhi D x₀ - 2 * x₀ * (y - x₀)
  have hρ_nonneg : ∀ i ∈ s, 0 ≤ w i * ρ (x i) := by
    intro i hi
    have ht := scottPhi_tangent_le hDpos.le hx₀nonneg (hx i hi)
    rw [min_eq_left (by linarith)] at ht
    exact mul_nonneg (hw i hi) (by dsimp only [ρ]; linarith)
  have hρ₀ : δ ^ 2 ≤ ρ (x i₀) := by
    dsimp only [ρ]
    by_cases hxi₀ : x i₀ ≤ 2 * D
    · rw [scottPhi_of_le hxi₀, hphi₀]
      have hsq : δ ^ 2 < (x i₀ - x₀) ^ 2 := by
        calc δ ^ 2 < |x i₀ - x₀| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (x i₀ - x₀)]) hdev
          _ = (x i₀ - x₀) ^ 2 := sq_abs _
      linarith
    · rw [scottPhi_of_ge (le_of_not_ge hxi₀), hphi₀]
      have hDlb : 768 ≤ D := by
        rw [hD]
        have hδsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
        exact (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by linarith)
      have hgap : δ ≤ 2 * D - x₀ := by nlinarith
      have hsq : δ ^ 2 ≤ (2 * D - x₀) ^ 2 := by nlinarith
      nlinarith
  have hboost : δ ^ 3 ≤ ∑ i ∈ s, w i * ρ (x i) := by
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ w i₀ * ρ (x i₀) := mul_le_mul hw₀ hρ₀ (sq_nonneg δ) (hw i₀ hi₀)
      _ ≤ ∑ i ∈ s, w i * ρ (x i) := Finset.single_le_sum hρ_nonneg hi₀
  have hsum_ρ :
      ∑ i ∈ s, w i * ρ (x i) = (∑ i ∈ s, w i * scottPhi D (x i)) - scottPhi D x₀ := by
    have hlin : ∀ i ∈ s,
        w i * ρ (x i) =
          w i * scottPhi D (x i) - scottPhi D x₀ * w i -
            2 * x₀ * (w i * x i) + 2 * x₀ * x₀ * w i := by
      intro i _
      dsimp only [ρ]
      ring
    rw [Finset.sum_congr rfl hlin]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwsum, hxavg]
    ring
  linarith

end Papers.arxiv_2608_24740
