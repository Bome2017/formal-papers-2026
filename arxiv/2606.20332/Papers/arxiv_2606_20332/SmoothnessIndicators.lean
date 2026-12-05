

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from José Kuruc et al. (https://arxiv.org/abs/2606.20332); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2606.20332/README.md.
-/

public import PaperLib.Analysis.Calculus.SecondOrderTaylor
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
/-!
# Smoothness Indicators for Data-Dependent Shepard Approximation
Formalization of Section 4 (`\label{si_sec}`) and Properties P1–P2 of Section 2 (`lines 187–192`)
of Kuruc, Ruiz-Álvarez, Wang, and Yáñez, *Data dependent Shepard approximation through and
adaptive modification of the shape parameter* (`arXiv:2606.20332`,
`main_arxiv.tex`):
1. **1D uniform undivided second-difference indicator (`\eqref{ud1}`)**: affine annihilation,
   $C^2$ $O(h^4)$ bound (`Asymptotics.IsBigO`), $C^3$ sharp remainder, and P2 lower bound.
2. **2D uniform five-point Laplacian indicator (`\eqref{ud2}`)**: affine annihilation, $C^2$
   $O(h^4)$ bound against `euclideanLaplacian`, and P2 jump-sensitivity lower bound.
3. **$P_2$ bases, Vandermonde systems, normal equations, and Tikhonov damping**: 1D ($M = 3$) and
   2D ($M = 6$) local bases, polynomial exactness, square direct-solve uniqueness, minimum
   Euclidean norm via $(V V^T)\alpha = b, w = V^T \alpha$, and Tikhonov limit to `V.pinv`.
4. **Scattered smoothness indicator and uniform-grid recovery**: local fill scale, $O(h^4)$
   $C^2$ bounds, zero-sum P2 lower bounds, and exact recovery of 1D and 2D grid indicators.
## Main declarations
* `AdaptiveShepard.undividedSecondDiff1D`, `AdaptiveShepard.indicatorGrid1D`,
  `AdaptiveShepard.indicatorGrid1D_isBigO_of_contDiffAt`,
  `AdaptiveShepard.indicatorGrid1D_ge_of_partition`
* `AdaptiveShepard.basisVec2D`, `AdaptiveShepard.fivePointLaplacian2D`,
  `AdaptiveShepard.indicatorGrid2D`, `AdaptiveShepard.indicatorGrid2D_isBigO_of_contDiffAt`,
  `AdaptiveShepard.indicatorGrid2D_ge_of_partition`, `AdaptiveShepard.euclideanLaplacian`
* `AdaptiveShepard.monomialBasis1D`, `AdaptiveShepard.laplacianRHS1D`,
  `AdaptiveShepard.vandermonde1D`, `AdaptiveShepard.monomialBasis2D`,
  `AdaptiveShepard.laplacianRHS2D`, `AdaptiveShepard.vandermonde2D`
* `AdaptiveShepard.sum_weights_mul_basis_combination_eq`, `AdaptiveShepard.sum_sq_le_of_normal`,
  `AdaptiveShepard.transpose_mulVec_inv_gram_eq_tikhonovMatrix`,
  `AdaptiveShepard.tendsto_tikhonovWeights_nhdsWithin_zero`
* `AdaptiveShepard.localFillScale`, `AdaptiveShepard.scaledLaplacianOp`,
  `AdaptiveShepard.scatteredIndicator`, `AdaptiveShepard.scatteredIndicator_ge_of_partition`,
  `AdaptiveShepard.scatteredIndicator_isBigO_of_contDiffAt_2D`
* `AdaptiveShepard.uniformStencil1D`, `AdaptiveShepard.uniformWeights1D`,
  `AdaptiveShepard.scatteredIndicator_uniformStencil1D`, `AdaptiveShepard.uniformStencil2D`,
  `AdaptiveShepard.uniformWeights2D`, `AdaptiveShepard.scatteredIndicator_uniformStencil2D`
## Source correspondence
* Section 2, Properties P1–P2 (`lines 187–192`): `indicatorGrid1D_isBigO_of_contDiffAt`,
  `indicatorGrid1D_ge_of_partition`, `indicatorGrid2D_isBigO_of_contDiffAt`,
  `indicatorGrid2D_ge_of_partition`, `scatteredIndicator_isBigO_of_contDiffAt_1D`,
  `scatteredIndicator_isBigO_of_contDiffAt_2D`, `scatteredIndicator_ge_of_partition`.
* Section 4 (`\label{si_sec}`, `lines 498–548`, `\eqref{ud1}`–`\eqref{ud2}`):
  `undividedSecondDiff1D`, `indicatorGrid1D`, `fivePointLaplacian2D`, `indicatorGrid2D`,
  `euclideanLaplacian`, `monomialBasis1D`, `laplacianRHS1D`, `vandermonde1D`, `monomialBasis2D`,
  `laplacianRHS2D`, `vandermonde2D`, `localFillScale`, `scaledLaplacianOp`, `scatteredIndicator`,
  `uniformStencil1D`, `uniformWeights1D`, `uniformStencil2D`, `uniformWeights2D`, and the
  uniform-grid recovery theorems.

-/

@[expose] public section

open Filter Asymptotics
open scoped Topology Matrix NNReal

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

/-! ### Private analytic and finite-sum helpers -/

private lemma contDiffAt_two_eventually_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)

private lemma contDiffAt_two_diff_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma fderiv_two_finset_sum {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin M → ℝ) (p : Fin M → E → ℝ) {x₀ : E} (hp : ∀ l : Fin M, ContDiffAt ℝ 2 (p l) x₀) :
    fderiv ℝ (fderiv ℝ (fun x ↦ ∑ l : Fin M, c l * p l x)) x₀ =
      ∑ l : Fin M, c l • fderiv ℝ (fderiv ℝ (p l)) x₀ := by
  have hev : ∀ᶠ z in 𝓝 x₀, ∀ l : Fin M, DifferentiableAt ℝ (p l) z :=
    Filter.eventually_all.mpr fun l ↦ contDiffAt_two_eventually_diff (hp l)
  have hfun : (fun x ↦ ∑ l : Fin M, c l * p l x) = fun x ↦ ∑ l : Fin M, (c l • p l) x := by
    ext x; simp [smul_eq_mul]
  have hfg1 : fderiv ℝ (fun x ↦ ∑ l : Fin M, c l * p l x) =ᶠ[𝓝 x₀]
      fun z ↦ ∑ l : Fin M, c l • fderiv ℝ (p l) z := by
    filter_upwards [hev] with z hz
    rw [hfun, fderiv_fun_sum fun l _ ↦ (hz l).const_smul (c l)]
    exact Finset.sum_congr rfl fun l _ ↦ fderiv_const_smul (hz l) (c l)
  rw [hfg1.fderiv_eq]
  convert fderiv_fun_sum fun l _ ↦ (contDiffAt_two_diff_fderiv (hp l)).const_smul (c l) using 1
  exact Finset.sum_congr rfl fun l _ ↦
    (fderiv_const_smul (contDiffAt_two_diff_fderiv (hp l)) _).symm

private lemma abs_taylorRemainder2_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x v : E} {r M : ℝ} (hsub : Metric.closedBall x r ⊆ U) (hv : ‖v‖ ≤ r)
    (hM : ∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    |ContDiff.taylorRemainder2 f x v| ≤ (1 / 2 : ℝ) * M * ‖v‖ ^ 2 := by
  have hseg : segment ℝ x (x + v) ⊆ U := Set.Subset.trans ((convex_closedBall x r).segment_subset
    (Metric.mem_closedBall_self ((norm_nonneg v).trans hv))
    (by simpa [Metric.mem_closedBall, dist_self_add_left] using hv)) hsub
  have hM' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + t • v) - fderiv ℝ (fderiv ℝ f) x‖ ≤ M := fun t ht ↦
    hM (x + t • v) (by
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv)
  simpa only [Real.norm_eq_abs] using ContDiff.norm_taylorRemainder2_le_of_contDiffOn hU hf hseg hM'

private lemma contDiffAt_two_exists_closedBall_osc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∃ r > (0 : ℝ), ∃ U : Set E, IsOpen U ∧ ContDiffOn ℝ 2 f U ∧ Metric.closedBall x r ⊆ U ∧
      ∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ 1 := by
  rcases hf.contDiffOn le_rfl (by simp) with ⟨U₀, hU₀_nhds, hfU₀⟩
  rcases Metric.mem_nhds_iff.mp hU₀_nhds with ⟨r₁, hr₁, hr₁U⟩
  have hfB : ContDiffOn ℝ 2 f (Metric.ball x r₁) := hfU₀.mono hr₁U
  have hcont_on : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.ball x r₁) :=
    (hfB.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).continuousOn_fderiv_of_isOpen
      Metric.isOpen_ball le_rfl
  have hcont_at : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    (Metric.isOpen_ball.continuousOn_iff.mp hcont_on) (Metric.mem_ball_self hr₁)
  rcases Metric.mem_nhds_iff.mp
      (((tendsto_iff_norm_sub_tendsto_zero (f := fderiv ℝ (fderiv ℝ f))
        (a := 𝓝 x) (b := fderiv ℝ (fderiv ℝ f) x)).mp hcont_at.tendsto).eventually
        (gt_mem_nhds zero_lt_one)) with
    ⟨r₂, hr₂, hr₂d⟩
  refine ⟨min (r₁ / 2) (r₂ / 2), by positivity, Metric.ball x r₁, Metric.isOpen_ball, hfB, ?_, ?_⟩
  · intro z hz; rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  · intro z hz
    exact (hr₂d ((Metric.mem_closedBall.mp hz).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr₂)))).le

private lemma nhdsWithin_zero_pos_le (r : ℝ) (hr : 0 < r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ r := eventually_nhdsWithin_iff.mpr <|
  Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun h hh hy ↦
    ⟨Set.mem_Ioi.mp hy, le_of_lt (by simpa [Real.dist_eq, abs_of_pos (Set.mem_Ioi.mp hy)] using hh)⟩

private lemma abs_sum_mul_ge_of_sum_eq_zero {K : ℕ} {w g : Fin K → ℝ} (A : Finset (Fin K))
    (hw : ∑ j : Fin K, w j = 0) {cPos cNeg η : ℝ}
    (hpos : ∀ j ∈ A, |g j - cPos| ≤ η) (hneg : ∀ j ∉ A, |g j - cNeg| ≤ η) :
    |∑ j ∈ A, w j| * |cPos - cNeg| - (∑ j : Fin K, |w j|) * η ≤ |∑ j : Fin K, w j * g j| := by
  let c : Fin K → ℝ := fun j ↦ if j ∈ A then cPos else cNeg
  have hcompl : ∑ j ∈ Finset.univ \ A, w j = -∑ j ∈ A, w j := by
    have htot := Finset.sum_sdiff (Finset.subset_univ A) (f := w); rw [hw] at htot; linarith
  have hc_sum : ∑ j : Fin K, w j * c j = (∑ j ∈ A, w j) * (cPos - cNeg) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
    have hA : ∑ j ∈ A, w j * c j = (∑ j ∈ A, w j) * cPos := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by simp [c, hj]
    have hAc : ∑ j ∈ Finset.univ \ A, w j * c j = (∑ j ∈ Finset.univ \ A, w j) * cNeg := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [c, (Finset.mem_sdiff.mp hj).2]
    rw [hA, hAc, hcompl]; ring
  have herr : |∑ j : Fin K, w j * g j - (∑ j ∈ A, w j) * (cPos - cNeg)| ≤
      (∑ j : Fin K, |w j|) * η := by
    rw [← hc_sum]
    calc |∑ j : Fin K, w j * g j - ∑ j : Fin K, w j * c j|
        = |∑ j : Fin K, w j * (g j - c j)| := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg abs (Finset.sum_congr rfl fun j _ ↦ by ring)
      _ ≤ ∑ j : Fin K, |w j| * |g j - c j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ ≤ ∑ j : Fin K, |w j| * η := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by
            by_cases hj : j ∈ A
            · simpa [c, hj] using hpos j hj
            · simpa [c, hj] using hneg j hj)
          (abs_nonneg _)
      _ = (∑ j : Fin K, |w j|) * η := (Finset.sum_mul _ _ _).symm
  have hrev := abs_sub_abs_le_abs_sub ((∑ j ∈ A, w j) * (cPos - cNeg)) (∑ j : Fin K, w j * g j)
  rw [abs_sub_comm, abs_mul] at hrev; linarith

private lemma abs_sum_subset_ge_min_offcenter {k : ℕ} {w : Fin (k + 2) → ℝ}
    {A : Finset (Fin (k + 2))} (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hw0 : ∑ j : Fin (k + 2), w j = 0) (hw_nn : ∀ i : Fin (k + 1), 0 ≤ w i.succ)
    {wMin : ℝ} (hwMin : ∀ i : Fin (k + 1), wMin ≤ w i.succ) : wMin ≤ |∑ j ∈ A, w j| := by
  by_cases h0 : (0 : Fin (k + 2)) ∈ A
  · obtain ⟨j₀, hj₀⟩ := hAc
    have hj₀_ne : j₀ ≠ 0 := by rintro rfl; exact (Finset.mem_sdiff.mp hj₀).2 h0
    obtain ⟨i₀, rfl⟩ := Fin.exists_succ_eq.mpr hj₀_ne
    have hnn : ∀ j ∈ Finset.univ \ A, 0 ≤ w j := fun j hj ↦ by
      have hj_ne : j ≠ 0 := by rintro rfl; exact (Finset.mem_sdiff.mp hj).2 h0
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne
      exact hw_nn i
    have hcompl : ∑ j ∈ Finset.univ \ A, w j = -∑ j ∈ A, w j := by
      have htot := Finset.sum_sdiff (Finset.subset_univ A) (f := w); rw [hw0] at htot; linarith
    calc wMin ≤ w i₀.succ := hwMin i₀
      _ ≤ ∑ j ∈ Finset.univ \ A, w j := Finset.single_le_sum hnn hj₀
      _ = -∑ j ∈ A, w j := hcompl
      _ ≤ |∑ j ∈ A, w j| := (le_abs_self _).trans_eq (abs_neg _)
  · obtain ⟨j₀, hj₀⟩ := hA
    have hj₀_ne : j₀ ≠ 0 := by rintro rfl; exact h0 hj₀
    obtain ⟨i₀, rfl⟩ := Fin.exists_succ_eq.mpr hj₀_ne
    have hnn : ∀ j ∈ A, 0 ≤ w j := fun j hj ↦ by
      have hj_ne : j ≠ 0 := by rintro rfl; exact h0 hj
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne
      exact hw_nn i
    exact (hwMin i₀).trans ((Finset.single_le_sum hnn hj₀).trans (le_abs_self _))

/-! ### 1D uniform undivided second-difference indicator -/

/-- Undivided second-order central difference `f (x + h) - 2 * f x + f (x - h)` on `ℝ`. -/
def undividedSecondDiff1D (f : ℝ → ℝ) (x h : ℝ) : ℝ := f (x + h) - 2 * f x + f (x - h)

/-- Definitional formula for `AdaptiveShepard.undividedSecondDiff1D`. -/
theorem undividedSecondDiff1D_def (f : ℝ → ℝ) (x h : ℝ) :
    undividedSecondDiff1D f x h = f (x + h) - 2 * f x + f (x - h) := rfl

@[simp, grind =] theorem undividedSecondDiff1D_zero (f : ℝ → ℝ) (x : ℝ) :
    undividedSecondDiff1D f x 0 = 0 := by
  simp only [undividedSecondDiff1D_def, add_zero, sub_zero]; ring

@[simp] theorem undividedSecondDiff1D_const (c x h : ℝ) :
    undividedSecondDiff1D (fun _ : ℝ ↦ c) x h = 0 := by dsimp [undividedSecondDiff1D_def]; ring

/-- Affine functions `t ↦ a * t + b` are annihilated by `undividedSecondDiff1D`. -/
@[simp] theorem undividedSecondDiff1D_affine (a b x h : ℝ) :
    undividedSecondDiff1D (fun t : ℝ ↦ a * t + b) x h = 0 := by
  dsimp [undividedSecondDiff1D_def]; ring

/-- 1D grid smoothness indicator `(undividedSecondDiff1D f x h) ^ 2`. -/
def indicatorGrid1D (f : ℝ → ℝ) (x h : ℝ) : ℝ := (undividedSecondDiff1D f x h) ^ 2

/-- Definitional formula for `AdaptiveShepard.indicatorGrid1D`. -/
theorem indicatorGrid1D_def (f : ℝ → ℝ) (x h : ℝ) :
    indicatorGrid1D f x h = (undividedSecondDiff1D f x h) ^ 2 := rfl

@[simp] theorem indicatorGrid1D_nonneg (f : ℝ → ℝ) (x h : ℝ) :
    0 ≤ indicatorGrid1D f x h := sq_nonneg _

@[simp, grind =] theorem indicatorGrid1D_zero (f : ℝ → ℝ) (x : ℝ) : indicatorGrid1D f x 0 = 0 := by
  simp [indicatorGrid1D_def]

@[simp] theorem indicatorGrid1D_const (c x h : ℝ) : indicatorGrid1D (fun _ : ℝ ↦ c) x h = 0 := by
  simp [indicatorGrid1D_def]

/-- Affine functions `t ↦ a * t + b` have zero 1D grid smoothness indicator. -/
@[simp] theorem indicatorGrid1D_affine (a b x h : ℝ) :
    indicatorGrid1D (fun t : ℝ ↦ a * t + b) x h = 0 := by simp [indicatorGrid1D_def]

/-- Uniform 3-point stencil `![x₀, x₀ - h, x₀ + h]` in `ℝ`. -/
def uniformStencil1D (x₀ h : ℝ) : Fin 3 → ℝ := ![x₀, x₀ - h, x₀ + h]

/-- Definitional formula for `AdaptiveShepard.uniformStencil1D`. -/
theorem uniformStencil1D_def (x₀ h : ℝ) : uniformStencil1D x₀ h = ![x₀, x₀ - h, x₀ + h] := rfl

/-- Uniform 3-point Laplacian weights `![-2 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2]` in `ℝ`. -/
noncomputable def uniformWeights1D (h : ℝ) : Fin 3 → ℝ := ![-2 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2]

/-- Definitional formula for `AdaptiveShepard.uniformWeights1D`. -/
theorem uniformWeights1D_def (h : ℝ) :
    uniformWeights1D h = ![-2 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2] := rfl

/-- Exact second-order Taylor representation of `undividedSecondDiff1D`. -/
theorem undividedSecondDiff1D_eq_fderiv_two_add_taylorRemainder2 (f : ℝ → ℝ) (x h : ℝ) :
    undividedSecondDiff1D f x h =
      h ^ 2 * fderiv ℝ (fderiv ℝ f) x 1 1 +
        ContDiff.taylorRemainder2 f x h + ContDiff.taylorRemainder2 f x (-h) := by
  have hpos := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real f x h
  have hneg := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real f x (-h)
  rw [← sub_eq_add_neg] at hneg
  have hs (a : ℝ) : a • (1 : ℝ) = a := by simp
  have hbilin1 : fderiv ℝ (fderiv ℝ f) x h h = h ^ 2 * fderiv ℝ (fderiv ℝ f) x 1 1 := by
    calc fderiv ℝ (fderiv ℝ f) x h h
        = fderiv ℝ (fderiv ℝ f) x (h • (1 : ℝ)) (h • (1 : ℝ)) := by rw [hs]
      _ = h ^ 2 * fderiv ℝ (fderiv ℝ f) x 1 1 := by
          rw [map_smul, map_smul, smul_apply]; simp only [smul_eq_mul]; ring
  have hbilin2 : fderiv ℝ (fderiv ℝ f) x (-h) (-h) = fderiv ℝ (fderiv ℝ f) x h h := by simp
  rw [undividedSecondDiff1D_def, hpos, hneg, map_neg, hbilin2, hbilin1]; ring

/-- Explicit $C^2$ upper bound on `|undividedSecondDiff1D f x h|` over an open set `U`. -/
theorem abs_undividedSecondDiff1D_le_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x h M : ℝ} (hsub : Metric.closedBall x |h| ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall x |h|,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    |undividedSecondDiff1D f x h| ≤ (|fderiv ℝ (fderiv ℝ f) x 1 1| + M) * h ^ 2 := by
  rw [undividedSecondDiff1D_eq_fderiv_two_add_taylorRemainder2]
  have hr1 : |ContDiff.taylorRemainder2 f x h| ≤ (1 / 2 : ℝ) * M * h ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      abs_taylorRemainder2_le_of_closedBall hU hf hsub le_rfl hM
  have hr2 : |ContDiff.taylorRemainder2 f x (-h)| ≤ (1 / 2 : ℝ) * M * h ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_neg, sq_abs] using
      abs_taylorRemainder2_le_of_closedBall hU hf hsub (abs_neg h).le hM
  calc |h ^ 2 * fderiv ℝ (fderiv ℝ f) x 1 1 + ContDiff.taylorRemainder2 f x h +
          ContDiff.taylorRemainder2 f x (-h)|
      ≤ |h ^ 2 * fderiv ℝ (fderiv ℝ f) x 1 1| + |ContDiff.taylorRemainder2 f x h| +
          |ContDiff.taylorRemainder2 f x (-h)| := by grw [abs_add_le, abs_add_le]
    _ ≤ h ^ 2 * |fderiv ℝ (fderiv ℝ f) x 1 1| + (1 / 2 : ℝ) * M * h ^ 2 +
          (1 / 2 : ℝ) * M * h ^ 2 := by rw [abs_mul, abs_pow, sq_abs]; gcongr
    _ = (|fderiv ℝ (fderiv ℝ f) x 1 1| + M) * h ^ 2 := by ring

/-- Explicit $C^2$ $O(h^4)$ upper bound on `indicatorGrid1D f x h`. -/
theorem indicatorGrid1D_le_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x h M : ℝ} (hsub : Metric.closedBall x |h| ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall x |h|,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    indicatorGrid1D f x h ≤ (|fderiv ℝ (fderiv ℝ f) x 1 1| + M) ^ 2 * h ^ 4 := by
  have h1 := abs_undividedSecondDiff1D_le_of_contDiffOn hU hf hsub hM
  rw [indicatorGrid1D_def, ← sq_abs (undividedSecondDiff1D f x h)]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)

/-- Smooth-region $O(h^4)$ bound for $C^2$ `f` at `x`: `indicatorGrid1D f x =O[𝓝[>] 0] (· ^ 4)`. -/
theorem indicatorGrid1D_isBigO_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    indicatorGrid1D f x =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 4 := by
  obtain ⟨r, hr, U, hU, hfU, hsub, hM⟩ := contDiffAt_two_exists_closedBall_osc hf
  refine Asymptotics.IsBigO.of_bound ((|fderiv ℝ (fderiv ℝ f) x 1 1| + 1) ^ 2)
    ((nhdsWithin_zero_pos_le r hr).mono fun h ⟨hh0, hhr⟩ ↦ ?_)
  have hball : Metric.closedBall x |h| ⊆ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall ((abs_of_pos hh0).trans_le hhr)
  have hle := indicatorGrid1D_le_of_contDiffOn hU hfU (hball.trans hsub) fun z hz ↦ hM z (hball hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (indicatorGrid1D_nonneg f x h), norm_pow, Real.norm_eq_abs,
    abs_of_pos hh0]
  exact hle

/-- Sharp $C^3$ second-difference remainder estimate for `undividedSecondDiff1D`. -/
theorem abs_undividedSecondDiff1D_sub_fderiv_two_le_of_contDiff {u : ℝ → ℝ} {C₃ : ℝ}
    (hu : ContDiff ℝ 3 u) (hC₃ : ∀ z : ℝ, |deriv (deriv (deriv u)) z| ≤ C₃)
    (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    |undividedSecondDiff1D u x₀ h - h ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ 1 1| ≤
      (1 / 3 : ℝ) * C₃ * h ^ 3 := by
  have hd1 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hderiv2 (z : ℝ) : deriv (deriv u) z = fderiv ℝ (fderiv ℝ u) z 1 1 := by
    have hfd : fderiv ℝ (deriv u) z =
        (ContinuousLinearMap.apply ℝ ℝ 1).comp (fderiv ℝ (fderiv ℝ u) z) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp z (hd1 z).hasFDerivAt).fderiv
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hfd
  have hu2' : ContDiff ℝ 1 (deriv (deriv u)) :=
    ((hu.of_le (by norm_num) : ContDiff ℝ (2 + 1) u).deriv'.of_le
      (by norm_num) : ContDiff ℝ (1 + 1) (deriv u)).deriv'
  let M₃ : ℝ≥0 := ⟨C₃, (abs_nonneg _).trans (hC₃ 0)⟩
  have hLip_d2 : LipschitzWith M₃ (deriv (deriv u)) :=
    lipschitzWith_of_nnNorm_deriv_le (hu2'.differentiable one_ne_zero) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hC₃ z
  have hLip : LipschitzWith M₃ (fderiv ℝ (fderiv ℝ u)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hs (a : ℝ) : a • (1 : ℝ) = a := by simp
    have hvw (z : ℝ) : fderiv ℝ (fderiv ℝ u) z v w = (v * w) * deriv (deriv u) z := by
      calc fderiv ℝ (fderiv ℝ u) z v w
          = fderiv ℝ (fderiv ℝ u) z (v • (1 : ℝ)) (w • (1 : ℝ)) := by rw [hs v, hs w]
        _ = (v * w) * deriv (deriv u) z := by
            rw [map_smul, map_smul, smul_apply]; simp only [smul_eq_mul, ← hderiv2 z]; ring
    have hd_le := hLip_d2.dist_le_mul z₁ z₂
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs] at hd_le
    simp only [sub_apply, hvw, Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc |v| * |w| * |deriv (deriv u) z₁ - deriv (deriv u) z₂|
        ≤ |v| * |w| * (C₃ * |z₁ - z₂|) :=
          mul_le_mul_of_nonneg_left hd_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (C₃ * |z₁ - z₂| * |v|) * |w| := by ring
  have hM₃ : (M₃ : ℝ) = C₃ := rfl
  have hr1 : |ContDiff.taylorRemainder2 u x₀ h| ≤ (1 / 6 : ℝ) * C₃ * h ^ 3 := by
    simpa only [hM₃, Real.norm_eq_abs, abs_of_pos hh] using
      ContDiff.norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two
        (hu.of_le (by norm_num)) hLip x₀ h
  have hr2 : |ContDiff.taylorRemainder2 u x₀ (-h)| ≤ (1 / 6 : ℝ) * C₃ * h ^ 3 := by
    simpa only [hM₃, Real.norm_eq_abs, abs_neg, abs_of_pos hh] using
      ContDiff.norm_taylorRemainder2_le_sixth_of_lipschitzWith_fderiv_two
        (hu.of_le (by norm_num)) hLip x₀ (-h)
  rw [undividedSecondDiff1D_eq_fderiv_two_add_taylorRemainder2, add_assoc, add_sub_cancel_left]
  exact (abs_add_le _ _).trans (by linarith)

/-- Sharp $C^3$ $O(h^4)$ upper bound on `indicatorGrid1D`. -/
theorem indicatorGrid1D_le_of_contDiff_three {u : ℝ → ℝ} {C₃ : ℝ} (hu : ContDiff ℝ 3 u)
    (hC₃ : ∀ z : ℝ, |deriv (deriv (deriv u)) z| ≤ C₃) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    indicatorGrid1D u x₀ h ≤
      (|fderiv ℝ (fderiv ℝ u) x₀ 1 1| + (1 / 3 : ℝ) * C₃ * h) ^ 2 * h ^ 4 := by
  have hsub := abs_undividedSecondDiff1D_sub_fderiv_two_le_of_contDiff hu hC₃ x₀ hh
  have habs : |undividedSecondDiff1D u x₀ h| ≤
      (|fderiv ℝ (fderiv ℝ u) x₀ 1 1| + (1 / 3 : ℝ) * C₃ * h) * h ^ 2 := by
    have htri := abs_sub_abs_le_abs_sub (undividedSecondDiff1D u x₀ h)
      (h ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ 1 1)
    rw [abs_mul, abs_pow, sq_abs] at htri; linarith
  rw [indicatorGrid1D_def, ← sq_abs (undividedSecondDiff1D u x₀ h)]
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)

/-- Jump-sensitivity lower bound for `undividedSecondDiff1D`. -/
theorem abs_undividedSecondDiff1D_ge_of_partition {f : ℝ → ℝ} {x h cPos cNeg η : ℝ}
    {A : Finset (Fin 3)} (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hpos : ∀ i ∈ A, |f (uniformStencil1D x h i) - cPos| ≤ η)
    (hneg : ∀ i ∉ A, |f (uniformStencil1D x h i) - cNeg| ≤ η) :
    |cPos - cNeg| - 4 * η ≤ |undividedSecondDiff1D f x h| := by
  let w : Fin 3 → ℝ := ![-2, 1, 1]
  have hw0 : ∑ j : Fin 3, w j = 0 := by
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hA1 : 1 ≤ |∑ j ∈ A, w j| := abs_sum_subset_ge_min_offcenter hA hAc hw0
    (fun i ↦ by fin_cases i <;> simp [w]) (fun i ↦ by fin_cases i <;> simp [w])
  have hl1 : ∑ j : Fin 3, |w j| = 4 := by
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsum : ∑ j : Fin 3, w j * f (uniformStencil1D x h j) = undividedSecondDiff1D f x h := by
    simp only [w, uniformStencil1D_def, undividedSecondDiff1D_def, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hge := abs_sum_mul_ge_of_sum_eq_zero A hw0 hpos hneg
  rw [hl1, hsum] at hge; linarith [le_mul_of_one_le_left (abs_nonneg (cPos - cNeg)) hA1]

/-- Jump-sensitivity lower bound for `indicatorGrid1D` when `4 * η ≤ |cPos - cNeg|`. -/
theorem indicatorGrid1D_ge_of_partition {f : ℝ → ℝ} {x h cPos cNeg η : ℝ}
    {A : Finset (Fin 3)} (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hpos : ∀ i ∈ A, |f (uniformStencil1D x h i) - cPos| ≤ η)
    (hneg : ∀ i ∉ A, |f (uniformStencil1D x h i) - cNeg| ≤ η) (hη : 4 * η ≤ |cPos - cNeg|) :
    (|cPos - cNeg| - 4 * η) ^ 2 ≤ indicatorGrid1D f x h := by
  have h1 := abs_undividedSecondDiff1D_ge_of_partition hA hAc hpos hneg
  rw [indicatorGrid1D_def, ← sq_abs (undividedSecondDiff1D f x h)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hη) h1 2

/-! ### Coordinate Laplacian and 2D uniform five-point indicator -/

/-- Coordinate Laplacian `∑ k : Fin d, D²f(x)(e_k, e_k)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanLaplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d,
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin d) ℝ k)
      (EuclideanSpace.basisFun (Fin d) ℝ k)

/-- Definitional formula for `AdaptiveShepard.euclideanLaplacian`. -/
theorem euclideanLaplacian_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian f x =
      ∑ k : Fin d,
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin d) ℝ k)
          (EuclideanSpace.basisFun (Fin d) ℝ k) := rfl

@[simp] theorem euclideanLaplacian_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun _ ↦ c) x = 0 := by simp [euclideanLaplacian_def]

/-- Continuous affine functions have zero Euclidean Laplacian. -/
theorem euclideanLaplacian_affine {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : euclideanLaplacian (fun z ↦ L z + c) x = 0 := by
  have hfd : fderiv ℝ (fun z ↦ L z + c) = fun _ ↦ L :=
    funext fun z ↦ (L.hasFDerivAt.add_const c).fderiv
  simp [euclideanLaplacian_def, hfd]

/-- Additivity of `euclideanLaplacian` at a point where both functions are `C²`. -/
theorem euclideanLaplacian_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanLaplacian (fun z ↦ f z + g z) x =
      euclideanLaplacian f x + euclideanLaplacian g x := by
  have hfg1 : fderiv ℝ (fun z ↦ f z + g z) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [contDiffAt_two_eventually_diff hf, contDiffAt_two_eventually_diff hg] with
      z hfz hgz
    exact fderiv_fun_add hfz hgz
  have h2x : fderiv ℝ (fderiv ℝ (fun z ↦ f z + g z)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
    rw [hfg1.fderiv_eq, fderiv_fun_add (contDiffAt_two_diff_fderiv hf)
      (contDiffAt_two_diff_fderiv hg)]
  simp [euclideanLaplacian_def, h2x, Finset.sum_add_distrib]

/-- Scalar homogeneity of `euclideanLaplacian`. -/
theorem euclideanLaplacian_smul {d : ℕ} (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun z ↦ a * f z) x = a * euclideanLaplacian f x := by
  have h1 : fderiv ℝ (fun z ↦ a * f z) = a • fderiv ℝ f := fderiv_const_smul_field a
  have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ a * f z)) x = a • fderiv ℝ (fderiv ℝ f) x := by
    rw [h1]; exact congrFun (fderiv_const_smul_field (f := fderiv ℝ f) a) x
  simp [euclideanLaplacian_def, h2, Finset.mul_sum]

/-- `k`-th standard basis vector `EuclideanSpace.basisFun (Fin 2) ℝ k` of `ℝ²`. -/
noncomputable def basisVec2D (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ k

/-- Definitional formula for `AdaptiveShepard.basisVec2D`. -/
theorem basisVec2D_def (k : Fin 2) : basisVec2D k = EuclideanSpace.basisFun (Fin 2) ℝ k := rfl

private lemma basisVec2D_apply (k a : Fin 2) : basisVec2D k a = if a = k then 1 else 0 := by
  fin_cases k <;> fin_cases a <;> simp [basisVec2D_def, EuclideanSpace.basisFun_apply]

/-- Five-point discrete Laplacian on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fivePointLaplacian2D (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ :=
  f (x + h • basisVec2D 0) + f (x - h • basisVec2D 0) +
    f (x + h • basisVec2D 1) + f (x - h • basisVec2D 1) - 4 * f x

/-- Definitional formula for `AdaptiveShepard.fivePointLaplacian2D`. -/
theorem fivePointLaplacian2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : fivePointLaplacian2D f x h =
      f (x + h • basisVec2D 0) + f (x - h • basisVec2D 0) +
        f (x + h • basisVec2D 1) + f (x - h • basisVec2D 1) - 4 * f x := rfl

@[simp, grind =] theorem fivePointLaplacian2D_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : fivePointLaplacian2D f x 0 = 0 := by
  simp only [fivePointLaplacian2D_def, zero_smul, add_zero, sub_zero]; ring

@[simp] theorem fivePointLaplacian2D_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    fivePointLaplacian2D (fun _ ↦ c) x h = 0 := by dsimp [fivePointLaplacian2D_def]; ring

/-- Affine functions `z ↦ L z + c` on `ℝ²` are annihilated by `fivePointLaplacian2D`. -/
theorem fivePointLaplacian2D_affine (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : fivePointLaplacian2D (fun z ↦ L z + c) x h = 0 := by
  simp only [fivePointLaplacian2D_def, map_add, map_sub, map_smul, smul_eq_mul]; ring

/-- 2D grid smoothness indicator `(fivePointLaplacian2D f x h) ^ 2`. -/
noncomputable def indicatorGrid2D (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ := (fivePointLaplacian2D f x h) ^ 2

/-- Definitional formula for `AdaptiveShepard.indicatorGrid2D`. -/
theorem indicatorGrid2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    indicatorGrid2D f x h = (fivePointLaplacian2D f x h) ^ 2 := rfl

@[simp] theorem indicatorGrid2D_nonneg (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : 0 ≤ indicatorGrid2D f x h := sq_nonneg _

@[simp, grind =] theorem indicatorGrid2D_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : indicatorGrid2D f x 0 = 0 := by simp [indicatorGrid2D_def]

@[simp] theorem indicatorGrid2D_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    indicatorGrid2D (fun _ ↦ c) x h = 0 := by simp [indicatorGrid2D_def]

/-- Affine functions `z ↦ L z + c` on `ℝ²` have zero 2D grid smoothness indicator. -/
theorem indicatorGrid2D_affine (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : indicatorGrid2D (fun z ↦ L z + c) x h = 0 := by
  rw [indicatorGrid2D_def, fivePointLaplacian2D_affine, zero_pow two_ne_zero]

/-- Uniform 5-point stencil `![x₀, x₀ + h • e₀, x₀ - h • e₀, x₀ + h • e₁, x₀ - h • e₁]` in `ℝ²`. -/
noncomputable def uniformStencil2D (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![x₀, x₀ + h • basisVec2D 0, x₀ - h • basisVec2D 0,
    x₀ + h • basisVec2D 1, x₀ - h • basisVec2D 1]

/-- Definitional formula for `AdaptiveShepard.uniformStencil2D`. -/
theorem uniformStencil2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    uniformStencil2D x₀ h = ![x₀, x₀ + h • basisVec2D 0, x₀ - h • basisVec2D 0,
      x₀ + h • basisVec2D 1, x₀ - h • basisVec2D 1] := rfl

/-- Uniform 5-point Laplacian weights `![-4 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2]`.
-/
noncomputable def uniformWeights2D (h : ℝ) : Fin 5 → ℝ :=
  ![-4 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2]

/-- Definitional formula for `AdaptiveShepard.uniformWeights2D`. -/
theorem uniformWeights2D_def (h : ℝ) :
    uniformWeights2D h = ![-4 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2, 1 / h ^ 2] := rfl

/-- Exact second-order Taylor representation of `fivePointLaplacian2D` via `euclideanLaplacian`. -/
theorem fivePointLaplacian2D_eq_laplacian_add_taylorRemainder2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : fivePointLaplacian2D f x h =
      h ^ 2 * euclideanLaplacian f x + ContDiff.taylorRemainder2 f x (h • basisVec2D 0) +
        ContDiff.taylorRemainder2 f x (-(h • basisVec2D 0)) +
        ContDiff.taylorRemainder2 f x (h • basisVec2D 1) +
        ContDiff.taylorRemainder2 f x (-(h • basisVec2D 1)) := by
  have axis_id (k : Fin 2) : f (x + h • basisVec2D k) + f (x - h • basisVec2D k) - 2 * f x =
      h ^ 2 * fderiv ℝ (fderiv ℝ f) x (basisVec2D k) (basisVec2D k) +
        ContDiff.taylorRemainder2 f x (h • basisVec2D k) +
        ContDiff.taylorRemainder2 f x (-(h • basisVec2D k)) := by
    have hp := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real
      f x (h • basisVec2D k)
    have hn := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real
      f x (-(h • basisVec2D k))
    rw [← sub_eq_add_neg] at hn; rw [hp, hn]
    simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul]; ring
  rw [show fivePointLaplacian2D f x h =
    (f (x + h • basisVec2D 0) + f (x - h • basisVec2D 0) - 2 * f x) +
      (f (x + h • basisVec2D 1) + f (x - h • basisVec2D 1) - 2 * f x) by
    rw [fivePointLaplacian2D_def]; ring,
    axis_id 0, axis_id 1, euclideanLaplacian_def, Fin.sum_univ_two,
    ← basisVec2D_def 0, ← basisVec2D_def 1]
  ring

private lemma norm_pm_smul_basisVec2D (h : ℝ) (k : Fin 2) :
    ‖h • basisVec2D k‖ = |h| ∧ ‖-(h • basisVec2D k)‖ = |h| := by
  have hk : ‖basisVec2D k‖ = 1 :=
    basisVec2D_def k ▸ (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 k
  exact ⟨by rw [norm_smul, Real.norm_eq_abs, hk, mul_one],
    by rw [norm_neg, norm_smul, Real.norm_eq_abs, hk, mul_one]⟩

/-- Explicit $C^2$ upper bound on `|fivePointLaplacian2D f x h|` over an open set `U`. -/
theorem abs_fivePointLaplacian2D_le_of_contDiffOn {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x : EuclideanSpace ℝ (Fin 2)} {h M : ℝ} (hsub : Metric.closedBall x |h| ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall x |h|,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    |fivePointLaplacian2D f x h| ≤ (|euclideanLaplacian f x| + 2 * M) * h ^ 2 := by
  have hb (k : Fin 2) :
      |ContDiff.taylorRemainder2 f x (h • basisVec2D k)| ≤ (1 / 2 : ℝ) * M * h ^ 2 ∧
      |ContDiff.taylorRemainder2 f x (-(h • basisVec2D k))| ≤ (1 / 2 : ℝ) * M * h ^ 2 := by
    obtain ⟨hp, hn⟩ := norm_pm_smul_basisVec2D h k
    exact ⟨by simpa only [hp, sq_abs] using
        abs_taylorRemainder2_le_of_closedBall hU hf hsub hp.le hM,
      by simpa only [hn, sq_abs] using abs_taylorRemainder2_le_of_closedBall hU hf hsub hn.le hM⟩
  rw [fivePointLaplacian2D_eq_laplacian_add_taylorRemainder2]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (hb 1).2).trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) (hb 1).1) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) (hb 0).2) le_rfl) le_rfl).trans ?_
  rw [abs_mul, abs_pow, sq_abs]; linarith [(hb 0).1]

/-- Explicit $C^2$ $O(h^4)$ upper bound on `indicatorGrid2D f x h`. -/
theorem indicatorGrid2D_le_of_contDiffOn {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x : EuclideanSpace ℝ (Fin 2)} {h M : ℝ} (hsub : Metric.closedBall x |h| ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall x |h|,
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    indicatorGrid2D f x h ≤ (|euclideanLaplacian f x| + 2 * M) ^ 2 * h ^ 4 := by
  have h1 := abs_fivePointLaplacian2D_le_of_contDiffOn hU hf hsub hM
  rw [indicatorGrid2D_def, ← sq_abs (fivePointLaplacian2D f x h)]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)

/-- Smooth-region $O(h^4)$ bound for $C^2$ `f` at `x`: `indicatorGrid2D f x =O[𝓝[>] 0] (· ^ 4)`. -/
theorem indicatorGrid2D_isBigO_of_contDiffAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    indicatorGrid2D f x =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 4 := by
  obtain ⟨r, hr, U, hU, hfU, hsub, hM⟩ := contDiffAt_two_exists_closedBall_osc hf
  refine Asymptotics.IsBigO.of_bound ((|euclideanLaplacian f x| + 2) ^ 2)
    ((nhdsWithin_zero_pos_le r hr).mono fun h ⟨hh0, hhr⟩ ↦ ?_)
  have hball : Metric.closedBall x |h| ⊆ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall ((abs_of_pos hh0).trans_le hhr)
  have hle := indicatorGrid2D_le_of_contDiffOn hU hfU (hball.trans hsub) fun z hz ↦ hM z (hball hz)
  rw [mul_one] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (indicatorGrid2D_nonneg f x h), norm_pow, Real.norm_eq_abs,
    abs_of_pos hh0]
  exact hle

/-- Jump-sensitivity lower bound for `fivePointLaplacian2D` across any nonempty proper partition
`A` / `Aᶜ` of `uniformStencil2D x h`. -/
theorem abs_fivePointLaplacian2D_ge_of_partition {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {h cPos cNeg η : ℝ} {A : Finset (Fin 5)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hpos : ∀ i ∈ A, |f (uniformStencil2D x h i) - cPos| ≤ η)
    (hneg : ∀ i ∈ Aᶜ, |f (uniformStencil2D x h i) - cNeg| ≤ η) :
    |cPos - cNeg| - 8 * η ≤ |fivePointLaplacian2D f x h| := by
  let w : Fin 5 → ℝ := ![-4, 1, 1, 1, 1]
  have hw0 : ∑ j : Fin 5, w j = 0 := by
    simp only [w, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hAc' : (Finset.univ \ A).Nonempty := by simpa [Finset.compl_eq_univ_sdiff] using hAc
  have hA1 : 1 ≤ |∑ j ∈ A, w j| := abs_sum_subset_ge_min_offcenter hA hAc' hw0
    (fun i ↦ by fin_cases i <;> simp [w]) (fun i ↦ by fin_cases i <;> simp [w])
  have hl1 : ∑ j : Fin 5, |w j| = 8 := by
    simp only [w, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsum : ∑ j : Fin 5, w j * f (uniformStencil2D x h j) = fivePointLaplacian2D f x h := by
    simp only [w, uniformStencil2D_def, fivePointLaplacian2D_def, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.reduceSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hge := abs_sum_mul_ge_of_sum_eq_zero A hw0 hpos fun i hi ↦ hneg i (Finset.mem_compl.mpr hi)
  rw [hl1, hsum] at hge; linarith [le_mul_of_one_le_left (abs_nonneg (cPos - cNeg)) hA1]

/-- Jump-sensitivity lower bound for `indicatorGrid2D` when `8 * η ≤ |cPos - cNeg|`. -/
theorem indicatorGrid2D_ge_of_partition {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {h cPos cNeg η : ℝ} {A : Finset (Fin 5)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hpos : ∀ i ∈ A, |f (uniformStencil2D x h i) - cPos| ≤ η)
    (hneg : ∀ i ∈ Aᶜ, |f (uniformStencil2D x h i) - cNeg| ≤ η) (hη : 8 * η ≤ |cPos - cNeg|) :
    (|cPos - cNeg| - 8 * η) ^ 2 ≤ indicatorGrid2D f x h := by
  have h1 := abs_fivePointLaplacian2D_ge_of_partition hA hAc hpos hneg
  rw [indicatorGrid2D_def, ← sq_abs (fivePointLaplacian2D f x h)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hη) h1 2

/-! ### P₂ monomial bases, Vandermonde matrices, normal equations, and Tikhonov damping -/

/-- Centered 1D $P_2$ monomial basis `[1, x - x₀, (x - x₀) ^ 2]` around `x₀ : ℝ`. -/
def monomialBasis1D (x₀ : ℝ) (l : Fin 3) (x : ℝ) : ℝ := ![1, x - x₀, (x - x₀) ^ 2] l

/-- Definitional formula for `AdaptiveShepard.monomialBasis1D`. -/
theorem monomialBasis1D_def (x₀ : ℝ) (l : Fin 3) (x : ℝ) :
    monomialBasis1D x₀ l x = ![1, x - x₀, (x - x₀) ^ 2] l := rfl

/-- Exact Laplacian target vector `![0, 0, 2]` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def laplacianRHS1D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 2]

/-- Definitional formula for `AdaptiveShepard.laplacianRHS1D`. -/
theorem laplacianRHS1D_def : laplacianRHS1D = WithLp.toLp 2 (![0, 0, 2] : Fin 3 → ℝ) := rfl

/-- 1D $P_2$ Vandermonde matrix `V l j = monomialBasis1D x₀ l (stencil j)` of shape `3 × K`. -/
def vandermonde1D (x₀ : ℝ) {K : ℕ} (stencil : Fin K → ℝ) : Matrix (Fin 3) (Fin K) ℝ :=
  Matrix.of fun l j ↦ monomialBasis1D x₀ l (stencil j)

/-- Definitional formula for `AdaptiveShepard.vandermonde1D`. -/
theorem vandermonde1D_def (x₀ : ℝ) {K : ℕ} (stencil : Fin K → ℝ) :
    vandermonde1D x₀ stencil = Matrix.of fun l j ↦ monomialBasis1D x₀ l (stencil j) := rfl

private lemma contDiffAt_monomialBasis1D (x₀ : ℝ) (l : Fin 3) :
    ContDiffAt ℝ 2 (monomialBasis1D x₀ l) x₀ := by
  fin_cases l
  · exact contDiffAt_const
  · exact contDiffAt_id.sub contDiffAt_const
  · exact (contDiffAt_id.sub contDiffAt_const).pow 2

/-- Exact second derivative of `monomialBasis1D x₀ l` at `x₀` equals `laplacianRHS1D l`. -/
theorem fderiv_two_monomialBasis1D (x₀ : ℝ) (l : Fin 3) :
    fderiv ℝ (fderiv ℝ (monomialBasis1D x₀ l)) x₀ 1 1 = laplacianRHS1D l := by
  have hline (c₀ c₁ c₂ : ℝ)
      (h : ∀ t : ℝ, monomialBasis1D x₀ l (x₀ + t • (1 : ℝ)) = c₀ + c₁ * t + c₂ * t ^ 2) :
      fderiv ℝ (fderiv ℝ (monomialBasis1D x₀ l)) x₀ 1 1 = 2 * c₂ :=
    ContDiff.fderiv_two_eq_of_comp_line_quadratic (contDiffAt_monomialBasis1D x₀ l)
      (Filter.Eventually.of_forall h)
  fin_cases l
  · rw [hline 1 0 0 (fun t ↦ by simp [monomialBasis1D_def])]; simp [laplacianRHS1D_def]
  · rw [hline 0 1 0 (fun t ↦ by simp [monomialBasis1D_def])]; simp [laplacianRHS1D_def]
  · rw [hline 0 0 1 (fun t ↦ by simp [monomialBasis1D_def])]; simp [laplacianRHS1D_def]

/-- Centered 2D $P_2$ monomial basis `[1, Δx, Δy, Δx², Δx Δy, Δy²]` around `x₀ : ℝ²`. -/
noncomputable def monomialBasis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (l : Fin 6)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ![1, x 0 - x₀ 0, x 1 - x₀ 1, (x 0 - x₀ 0) ^ 2,
    (x 0 - x₀ 0) * (x 1 - x₀ 1), (x 1 - x₀ 1) ^ 2] l

/-- Definitional formula for `AdaptiveShepard.monomialBasis2D`. -/
theorem monomialBasis2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) (l : Fin 6)
    (x : EuclideanSpace ℝ (Fin 2)) :
    monomialBasis2D x₀ l x = ![1, x 0 - x₀ 0, x 1 - x₀ 1, (x 0 - x₀ 0) ^ 2,
      (x 0 - x₀ 0) * (x 1 - x₀ 1), (x 1 - x₀ 1) ^ 2] l := rfl

/-- Exact Laplacian target vector `![0, 0, 0, 2, 0, 2]` in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def laplacianRHS2D : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 2, 0, 2]

/-- Definitional formula for `AdaptiveShepard.laplacianRHS2D`. -/
theorem laplacianRHS2D_def : laplacianRHS2D = WithLp.toLp 2 (![0, 0, 0, 2, 0, 2] : Fin 6 → ℝ) := rfl

/-- 2D $P_2$ Vandermonde matrix `V l j = monomialBasis2D x₀ l (stencil j)` of shape `6 × K`. -/
noncomputable def vandermonde2D (x₀ : EuclideanSpace ℝ (Fin 2)) {K : ℕ}
    (stencil : Fin K → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 6) (Fin K) ℝ :=
  Matrix.of fun l j ↦ monomialBasis2D x₀ l (stencil j)

/-- Definitional formula for `AdaptiveShepard.vandermonde2D`. -/
theorem vandermonde2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) {K : ℕ}
    (stencil : Fin K → EuclideanSpace ℝ (Fin 2)) :
    vandermonde2D x₀ stencil = Matrix.of fun l j ↦ monomialBasis2D x₀ l (stencil j) := rfl

private lemma contDiffAt_monomialBasis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (l : Fin 6) :
    ContDiffAt ℝ 2 (monomialBasis2D x₀ l) x₀ := by
  have hc (a : Fin 2) : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x a - x₀ a) x₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt).sub contDiffAt_const
  fin_cases l
  · exact contDiffAt_const
  · exact hc 0
  · exact hc 1
  · exact (hc 0).pow 2
  · exact (hc 0).mul (hc 1)
  · exact (hc 1).pow 2

/-- Exact Euclidean Laplacian of `monomialBasis2D x₀ l` at `x₀` equals `laplacianRHS2D l`. -/
theorem euclideanLaplacian_monomialBasis2D (x₀ : EuclideanSpace ℝ (Fin 2)) (l : Fin 6) :
    euclideanLaplacian (monomialBasis2D x₀ l) x₀ = laplacianRHS2D l := by
  have haxis (k : Fin 2) (c₀ c₁ c₂ : ℝ)
      (hline : ∀ t : ℝ, monomialBasis2D x₀ l (x₀ + t • EuclideanSpace.basisFun (Fin 2) ℝ k) =
        c₀ + c₁ * t + c₂ * t ^ 2) :
      fderiv ℝ (fderiv ℝ (monomialBasis2D x₀ l)) x₀
        (EuclideanSpace.basisFun (Fin 2) ℝ k) (EuclideanSpace.basisFun (Fin 2) ℝ k) = 2 * c₂ :=
    ContDiff.fderiv_two_eq_of_comp_line_quadratic (contDiffAt_monomialBasis2D x₀ l)
      (Filter.Eventually.of_forall hline)
  rw [euclideanLaplacian_def, Fin.sum_univ_two]
  fin_cases l
  · rw [haxis 0 1 0 0 (fun t ↦ by simp [monomialBasis2D_def]),
      haxis 1 1 0 0 (fun t ↦ by simp [monomialBasis2D_def])]; simp [laplacianRHS2D_def]
  · rw [haxis 0 0 1 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply]),
      haxis 1 0 0 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply])]
    simp [laplacianRHS2D_def]
  · rw [haxis 0 0 0 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply]),
      haxis 1 0 1 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply])]
    simp [laplacianRHS2D_def]
  · rw [haxis 0 0 0 1 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply]),
      haxis 1 0 0 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply])]
    simp [laplacianRHS2D_def]
  · rw [haxis 0 0 0 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply]),
      haxis 1 0 0 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply])]
    simp [laplacianRHS2D_def]
  · rw [haxis 0 0 0 0 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply]),
      haxis 1 0 0 1 (fun t ↦ by simp [monomialBasis2D_def, EuclideanSpace.basisFun_apply])]
    simp [laplacianRHS2D_def]

/-- **General polynomial exactness**: for any basis `p`, stencil, and weights `w` solving
`V *ᵥ w = b`, `∑ j, w j * (∑ l, c l * p l (stencil j)) = ∑ l, c l * b l`. -/
theorem sum_weights_mul_basis_combination_eq {M K : ℕ} {E : Type*} (p : Fin M → E → ℝ)
    (stencil : Fin K → E) {V : Matrix (Fin M) (Fin K) ℝ}
    (hV : ∀ l j, V l j = p l (stencil j)) (b : Fin M → ℝ) (w : Fin K → ℝ)
    (hw : V *ᵥ w = b) (c : Fin M → ℝ) :
    ∑ j : Fin K, w j * (∑ l : Fin M, c l * p l (stencil j)) = ∑ l : Fin M, c l * b l := by
  calc ∑ j : Fin K, w j * (∑ l : Fin M, c l * p l (stencil j))
      = ∑ j : Fin K, ∑ l : Fin M, c l * (V l j * w j) := Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hV l j]; ring
    _ = ∑ l : Fin M, c l * (∑ j : Fin K, V l j * w j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ l : Fin M, c l * b l := Finset.sum_congr rfl fun l _ ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrArg (c l * ·) (congr_fun hw l)

/-- 1D $P_2$ polynomial exactness for `vandermonde1D x₀ stencil *ᵥ w = laplacianRHS1D.ofLp`. -/
theorem polynomial_exactness_1D (x₀ : ℝ) {K : ℕ} (stencil : Fin K → ℝ) (w : Fin K → ℝ)
    (hw : vandermonde1D x₀ stencil *ᵥ w = laplacianRHS1D.ofLp) (c : Fin 3 → ℝ) :
    ∑ j : Fin K, w j * (∑ l : Fin 3, c l * monomialBasis1D x₀ l (stencil j)) =
      fderiv ℝ (fderiv ℝ (fun x ↦ ∑ l : Fin 3, c l * monomialBasis1D x₀ l x)) x₀ 1 1 := by
  have h1 := sum_weights_mul_basis_combination_eq (monomialBasis1D x₀) stencil
    (fun _ _ ↦ rfl) laplacianRHS1D.ofLp w hw c
  have hfd := fderiv_two_finset_sum c (monomialBasis1D x₀) (contDiffAt_monomialBasis1D x₀)
  have hfd1 : fderiv ℝ (fderiv ℝ (fun x ↦ ∑ l : Fin 3, c l * monomialBasis1D x₀ l x)) x₀ 1 1 =
      ∑ l : Fin 3, c l * fderiv ℝ (fderiv ℝ (monomialBasis1D x₀ l)) x₀ 1 1 := by
    rw [hfd]; simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [h1, hfd1]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (c l * ·) (fderiv_two_monomialBasis1D x₀ l).symm

/-- 2D $P_2$ polynomial exactness for `vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp`. -/
theorem polynomial_exactness_2D (x₀ : EuclideanSpace ℝ (Fin 2)) {K : ℕ}
    (stencil : Fin K → EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (hw : vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp) (c : Fin 6 → ℝ) :
    ∑ j : Fin K, w j * (∑ l : Fin 6, c l * monomialBasis2D x₀ l (stencil j)) =
      euclideanLaplacian (fun x ↦ ∑ l : Fin 6, c l * monomialBasis2D x₀ l x) x₀ := by
  have h1 := sum_weights_mul_basis_combination_eq (monomialBasis2D x₀) stencil
    (fun _ _ ↦ rfl) laplacianRHS2D.ofLp w hw c
  have hfd := fderiv_two_finset_sum c (monomialBasis2D x₀) (contDiffAt_monomialBasis2D x₀)
  have hlap : euclideanLaplacian (fun x ↦ ∑ l : Fin 6, c l * monomialBasis2D x₀ l x) x₀ =
      ∑ l : Fin 6, c l * euclideanLaplacian (monomialBasis2D x₀ l) x₀ := by
    simp only [euclideanLaplacian_def, hfd, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1, hlap]
  exact Finset.sum_congr rfl fun l _ ↦
    congrArg (c l * ·) (euclideanLaplacian_monomialBasis2D x₀ l).symm

/-- Direct-solve uniqueness for square nonsingular Vandermonde systems (`IsUnit V.det`). -/
theorem mulVec_eq_iff_eq_nonsing_inv_mulVec {M : ℕ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : IsUnit V.det) (b w : Fin M → ℝ) : V *ᵥ w = b ↔ w = V⁻¹ *ᵥ b := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · calc w = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (V⁻¹ * V) *ᵥ w := by rw [Matrix.nonsing_inv_mul V hV]
      _ = V⁻¹ *ᵥ (V *ᵥ w) := (Matrix.mulVec_mulVec w V⁻¹ V).symm
      _ = V⁻¹ *ᵥ b := by rw [hw]
  · rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]

/-- Existence and uniqueness of `w` solving `V *ᵥ w = b` when `IsUnit V.det`. -/
theorem existsUnique_mulVec_eq_of_isUnit_det {M : ℕ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : IsUnit V.det) (b : Fin M → ℝ) : ∃! w : Fin M → ℝ, V *ᵥ w = b :=
  ⟨V⁻¹ *ᵥ b, (mulVec_eq_iff_eq_nonsing_inv_mulVec hV b _).mpr rfl,
    fun w hw ↦ (mulVec_eq_iff_eq_nonsing_inv_mulVec hV b w).mp hw⟩

/-! ### Normal equations, minimum norm, and Tikhonov regularization -/

/-- Pythagorean squared-norm decomposition for normal-equation weights `w = Vᵀ *ᵥ α` among all
solutions `V *ᵥ w' = b`. -/
theorem sum_sq_eq_add_sum_sq_sub_of_normal {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    {b α : Fin M → ℝ} {w' : Fin K → ℝ} (hα : (V * Vᵀ) *ᵥ α = b) (hw' : V *ᵥ w' = b) :
    ∑ j : Fin K, (w' j) ^ 2 =
      ∑ j : Fin K, ((Vᵀ *ᵥ α) j) ^ 2 + ∑ j : Fin K, (w' j - (Vᵀ *ᵥ α) j) ^ 2 := by
  let w := Vᵀ *ᵥ α
  have hw : V *ᵥ w = b := by rwa [Matrix.mulVec_mulVec]
  have horth : dotProduct w (w' - w) = 0 := by
    calc dotProduct (Vᵀ *ᵥ α) (w' - w)
        = dotProduct (α ᵥ* V) (w' - w) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct α (V *ᵥ (w' - w)) := (Matrix.dotProduct_mulVec α V (w' - w)).symm
      _ = dotProduct α (V *ᵥ w' - V *ᵥ w) := by rw [Matrix.mulVec_sub]
      _ = 0 := by rw [hw', hw, sub_self, dotProduct_zero]
  have hsq : dotProduct w' w' = dotProduct w w + dotProduct (w' - w) (w' - w) := by
    conv_lhs => rw [← add_sub_cancel w w']
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm (w' - w) w, horth]
    ring
  simpa only [dotProduct, ← sq, Pi.sub_apply] using hsq

/-- Minimum Euclidean norm property of normal-equation weights `w = Vᵀ *ᵥ α`. -/
theorem sum_sq_le_of_normal {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    {b α : Fin M → ℝ} {w' : Fin K → ℝ} (hα : (V * Vᵀ) *ᵥ α = b) (hw' : V *ᵥ w' = b) :
    ∑ j : Fin K, ((Vᵀ *ᵥ α) j) ^ 2 ≤ ∑ j : Fin K, (w' j) ^ 2 := by
  rw [sum_sq_eq_add_sum_sq_sub_of_normal V hα hw']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `b.ofLp` lies in the range of `V.mulVec`, `V.pinv.toEuclideanLin b` solves
`V *ᵥ w = b.ofLp`. -/
theorem mulVec_pinv_eq_of_exists_mulVec_eq {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    {b : EuclideanSpace ℝ (Fin M)} (hb : ∃ w₀ : Fin K → ℝ, V *ᵥ w₀ = b.ofLp) :
    V *ᵥ (V.pinv.toEuclideanLin b).ofLp = b.ofLp := by
  obtain ⟨w₀, hw₀⟩ := hb
  have hlin0 : V.toEuclideanLin (WithLp.toLp 2 w₀) = b :=
    (WithLp.ofLp_injective 2) (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw₀)
  have hproj : (V * V.pinv).toEuclideanLin b = b :=
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hlin0)).symm.trans hlin0
  have hpinv : V.toEuclideanLin (V.pinv.toEuclideanLin b) = b :=
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_pinv V b)).trans hproj
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hpinv

/-- Identification of normal-equation weights `Vᵀ *ᵥ α` with `V.pinv.toEuclideanLin b`. -/
theorem normal_sol_eq_pinv {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    {b : EuclideanSpace ℝ (Fin M)} {α : Fin M → ℝ} (hα : (V * Vᵀ) *ᵥ α = b.ofLp) :
    WithLp.toLp 2 (Vᵀ *ᵥ α) = V.pinv.toEuclideanLin b := by
  let w := Vᵀ *ᵥ α
  have hw : V *ᵥ w = b.ofLp := by rwa [Matrix.mulVec_mulVec]
  have hls : V.IsLeastSquaresSol b (WithLp.toLp 2 w) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq
      ((WithLp.ofLp_injective 2) (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw))
  have hmin : ‖WithLp.toLp 2 w‖ = ‖V.pinv.toEuclideanLin b‖ := by
    refine le_antisymm ?_ (Matrix.norm_pinv_toEuclideanLin_le hls)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp] using
      sum_sq_le_of_normal V hα (mulVec_pinv_eq_of_exists_mulVec_eq V ⟨w, hw⟩)
  exact (Matrix.norm_eq_norm_pinv_iff_eq hls).mp hmin

/-- Positive definiteness of the Tikhonov-regularized Gram matrix `V * Vᵀ + lam • 1` (`0 < lam`).
-/
theorem posDef_mul_transpose_add_smul_one {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : (V * Vᵀ + lam • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef := by
  convert Matrix.posDef_self_mul_conjTranspose_add_smul_one V hlam using 1
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Connection between Tikhonov-damped normal-equation weights and `Matrix.tikhonovMatrix`. -/
theorem transpose_mulVec_inv_gram_eq_tikhonovMatrix {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {lam : ℝ} (hlam : 0 < lam) :
    WithLp.toLp 2 (Vᵀ *ᵥ ((V * Vᵀ + lam • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ b.ofLp)) =
      (V.tikhonovMatrix lam).toEuclideanLin b := by
  have hpush := Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv V hlam
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpush
  apply (WithLp.ofLp_injective 2)
  simp only [WithLp.ofLp_toLp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hpush,
    Matrix.mulVec_mulVec, RCLike.ofReal_real_eq_id, id_eq]

/-- Zero-damping limit `lam → 0⁺` of the Tikhonov-regularized normal-equation weights to
`V.pinv.toEuclideanLin b`. -/
theorem tendsto_tikhonovWeights_nhdsWithin_zero {M K : ℕ} (V : Matrix (Fin M) (Fin K) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) :
    Tendsto (fun lam : ℝ ↦
        WithLp.toLp 2 (Vᵀ *ᵥ ((V * Vᵀ + lam • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ b.ofLp)))
      (𝓝[>] 0) (𝓝 (V.pinv.toEuclideanLin b)) := by
  have hev : (fun lam : ℝ ↦ WithLp.toLp 2
        (Vᵀ *ᵥ ((V * Vᵀ + lam • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ b.ofLp))) =ᶠ[𝓝[>] 0]
      fun lam : ℝ ↦ (V.tikhonovMatrix lam).toEuclideanLin b :=
    eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun lam hlam ↦
      transpose_mulVec_inv_gram_eq_tikhonovMatrix V b (Set.mem_Ioi.mp hlam)
  exact (Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero V b).congr' hev.symm

/-! ### Local fill scale, scattered smoothness indicator, and uniform-grid recovery -/

/-- Local fill scale `h_loc = (∑ i, ‖stencil i.succ - stencil 0‖) / (k + 1)` on stencils of
size `K = k + 2 ≥ 2`. -/
noncomputable def localFillScale {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) : ℝ :=
  (∑ i : Fin (k + 1), ‖stencil i.succ - stencil 0‖) / ((k : ℝ) + 1)

/-- Definitional formula for `AdaptiveShepard.localFillScale`. -/
theorem localFillScale_def {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) :
    localFillScale stencil = (∑ i : Fin (k + 1), ‖stencil i.succ - stencil 0‖) / ((k : ℝ) + 1) :=
  rfl

@[simp] theorem localFillScale_nonneg {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) : 0 ≤ localFillScale stencil :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

/-- Upper bound `localFillScale stencil ≤ R` when `stencil 0 = x₀` and `‖stencil j - x₀‖ ≤ R`. -/
theorem localFillScale_le_of_center_eq {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {stencil : Fin (k + 2) → E} {x₀ : E} {R : ℝ}
    (hx₀ : stencil 0 = x₀) (hdist : ∀ j : Fin (k + 2), ‖stencil j - x₀‖ ≤ R) :
    localFillScale stencil ≤ R := by
  rw [localFillScale_def, hx₀]
  have hsum : ∑ i : Fin (k + 1), ‖stencil i.succ - x₀‖ ≤ ((k : ℝ) + 1) * R :=
    (Finset.sum_le_sum fun i _ ↦ hdist i.succ).trans_eq
      (by simp [Finset.card_univ, Fintype.card_fin])
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)

/-- Universal upper bound `localFillScale stencil ≤ 2 * R` whenever `‖stencil j - x₀‖ ≤ R`. -/
theorem localFillScale_le_two_mul {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {stencil : Fin (k + 2) → E} {x₀ : E} {R : ℝ}
    (hdist : ∀ j : Fin (k + 2), ‖stencil j - x₀‖ ≤ R) : localFillScale stencil ≤ 2 * R := by
  rw [localFillScale_def]
  have hsum : ∑ i : Fin (k + 1), ‖stencil i.succ - stencil 0‖ ≤ ((k : ℝ) + 1) * (2 * R) := by
    calc ∑ i : Fin (k + 1), ‖stencil i.succ - stencil 0‖
        ≤ ∑ _i : Fin (k + 1), (2 * R) := Finset.sum_le_sum fun i _ ↦ by
          calc ‖stencil i.succ - stencil 0‖
              = ‖(stencil i.succ - x₀) - (stencil 0 - x₀)‖ := by rw [sub_sub_sub_cancel_right]
            _ ≤ ‖stencil i.succ - x₀‖ + ‖stencil 0 - x₀‖ := norm_sub_le _ _
            _ ≤ 2 * R := by linarith [hdist i.succ, hdist 0]
      _ = ((k : ℝ) + 1) * (2 * R) := by simp [Finset.card_univ, Fintype.card_fin]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)

/-- Scale-normalized discrete Laplacian `(localFillScale stencil) ^ 2 * ∑ j, w j * u (stencil j)`.
-/
noncomputable def scaledLaplacianOp {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) (w : Fin (k + 2) → ℝ) (u : E → ℝ) : ℝ :=
  (localFillScale stencil) ^ 2 * ∑ j : Fin (k + 2), w j * u (stencil j)

/-- Definitional formula for `AdaptiveShepard.scaledLaplacianOp`. -/
theorem scaledLaplacianOp_def {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) (w : Fin (k + 2) → ℝ) (u : E → ℝ) :
    scaledLaplacianOp stencil w u =
      (localFillScale stencil) ^ 2 * ∑ j : Fin (k + 2), w j * u (stencil j) := rfl

/-- Constant functions are annihilated by `scaledLaplacianOp` when `∑ j, w j = 0`. -/
theorem scaledLaplacianOp_const {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) {w : Fin (k + 2) → ℝ} (hw : ∑ j : Fin (k + 2), w j = 0)
    (c : ℝ) : scaledLaplacianOp stencil w (fun _ ↦ c) = 0 := by
  rw [scaledLaplacianOp_def, ← Finset.sum_mul, hw, zero_mul, mul_zero]

/-- Scattered-data smoothness indicator `(scaledLaplacianOp stencil w u) ^ 2`. -/
noncomputable def scatteredIndicator {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) (w : Fin (k + 2) → ℝ) (u : E → ℝ) : ℝ :=
  (scaledLaplacianOp stencil w u) ^ 2

/-- Definitional formula for `AdaptiveShepard.scatteredIndicator`. -/
theorem scatteredIndicator_def {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) (w : Fin (k + 2) → ℝ) (u : E → ℝ) :
    scatteredIndicator stencil w u = (scaledLaplacianOp stencil w u) ^ 2 := rfl

@[simp] theorem scatteredIndicator_nonneg {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) (w : Fin (k + 2) → ℝ) (u : E → ℝ) :
    0 ≤ scatteredIndicator stencil w u := sq_nonneg _

/-- Constant functions have zero scattered-data smoothness indicator when `∑ j, w j = 0`. -/
theorem scatteredIndicator_const {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (stencil : Fin (k + 2) → E) {w : Fin (k + 2) → ℝ} (hw : ∑ j : Fin (k + 2), w j = 0)
    (c : ℝ) : scatteredIndicator stencil w (fun _ ↦ c) = 0 := by
  rw [scatteredIndicator_def, scaledLaplacianOp_const stencil hw c, zero_pow two_ne_zero]

/-- Exact Taylor identity on `EuclideanSpace ℝ (Fin d)` for any $P_2$ moment-exact weights `w`. -/
theorem sum_weights_mul_eq_euclideanLaplacian_add_taylorRemainder2 {d K : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (stencil : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ)
    (hw0 : ∑ j : Fin K, w j = 0)
    (hw1 : ∀ a : Fin d, ∑ j : Fin K, w j * (stencil j a - x₀ a) = 0)
    (hw2 : ∀ a b : Fin d,
      ∑ j : Fin K, w j * (stencil j a - x₀ a) * (stencil j b - x₀ b) = if a = b then 2 else 0) :
    ∑ j : Fin K, w j * u (stencil j) =
      euclideanLaplacian u x₀ +
        ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hrep (v : EuclideanSpace ℝ (Fin d)) : v = ∑ a : Fin d, v a • e a := by
    simpa [e, EuclideanSpace.basisFun_repr] using (e.sum_repr v).symm
  have hterm (j : Fin K) : u (stencil j) = u x₀ +
      (∑ a : Fin d, (stencil j a - x₀ a) * fderiv ℝ u x₀ (e a)) +
      (1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d, (stencil j a - x₀ a) * (stencil j b - x₀ b) *
        fderiv ℝ (fderiv ℝ u) x₀ (e a) (e b)) +
      ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
    have ht := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real
      u x₀ (stencil j - x₀)
    rw [add_sub_cancel] at ht
    have hv1 : fderiv ℝ u x₀ (stencil j - x₀) =
        ∑ a : Fin d, (stencil j a - x₀ a) * fderiv ℝ u x₀ (e a) := by
      conv_lhs => rw [hrep (stencil j - x₀)]
      simp only [map_sum, map_smul, smul_eq_mul, PiLp.sub_apply]
    have hv2 : fderiv ℝ (fderiv ℝ u) x₀ (stencil j - x₀) (stencil j - x₀) =
        ∑ a : Fin d, ∑ b : Fin d, (stencil j a - x₀ a) * (stencil j b - x₀ b) *
          fderiv ℝ (fderiv ℝ u) x₀ (e a) (e b) := by
      conv_lhs => arg 1; rw [hrep (stencil j - x₀)]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs => arg 2; rw [hrep (stencil j - x₀)]
      simp only [map_sum, map_smul, smul_eq_mul, PiLp.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [ht, hv1, hv2]
  have hsum0 : ∑ j : Fin K, w j * u x₀ = 0 := by rw [← Finset.sum_mul, hw0, zero_mul]
  have hsum1 : ∑ j : Fin K, w j * (∑ a : Fin d, (stencil j a - x₀ a) * fderiv ℝ u x₀ (e a)) =
      0 := by
    calc ∑ j : Fin K, w j * (∑ a : Fin d, (stencil j a - x₀ a) * fderiv ℝ u x₀ (e a))
        = ∑ a : Fin d, (∑ j : Fin K, w j * (stencil j a - x₀ a)) * fderiv ℝ u x₀ (e a) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [hw1]
  have hsum2 : ∑ j : Fin K, w j * ((1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d,
      (stencil j a - x₀ a) * (stencil j b - x₀ b) *
        fderiv ℝ (fderiv ℝ u) x₀ (e a) (e b))) = euclideanLaplacian u x₀ := by
    calc ∑ j : Fin K, w j * ((1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d,
          (stencil j a - x₀ a) * (stencil j b - x₀ b) *
            fderiv ℝ (fderiv ℝ u) x₀ (e a) (e b)))
        = ∑ a : Fin d, ∑ b : Fin d,
            ((1 / 2 : ℝ) * (∑ j : Fin K, w j * (stencil j a - x₀ a) * (stencil j b - x₀ b))) *
              fderiv ℝ (fderiv ℝ u) x₀ (e a) (e b) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_; simp_rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = euclideanLaplacian u x₀ := by simp [euclideanLaplacian_def, e, hw2]
  calc ∑ j : Fin K, w j * u (stencil j)
      = (∑ j : Fin K, w j * u x₀) +
          (∑ j : Fin K, w j * (∑ a : Fin d, (stencil j a - x₀ a) * fderiv ℝ u x₀ (e a))) +
          (∑ j : Fin K, w j * ((1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d,
            (stencil j a - x₀ a) * (stencil j b - x₀ b) *
              fderiv ℝ (fderiv ℝ u) x₀ (e a) (e b)))) +
          ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]; ring
    _ = euclideanLaplacian u x₀ +
          ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
        rw [hsum0, hsum1, hsum2]; ring

private lemma moment_extract_2D {K : ℕ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {stencil : Fin K → EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hmom : vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp) :
    (∑ j : Fin K, w j = 0) ∧ (∀ a : Fin 2, ∑ j : Fin K, w j * (stencil j a - x₀ a) = 0) ∧
    (∀ a b : Fin 2,
      ∑ j : Fin K, w j * (stencil j a - x₀ a) * (stencil j b - x₀ b) = if a = b then 2 else 0) := by
  have hrow (l : Fin 6) : ∑ j : Fin K, monomialBasis2D x₀ l (stencil j) * w j = laplacianRHS2D l :=
    congr_fun hmom l
  refine ⟨by simpa [monomialBasis2D_def, laplacianRHS2D_def] using hrow 0, fun a ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a <;>
      [simpa [monomialBasis2D_def, laplacianRHS2D_def, mul_comm] using hrow 1;
       simpa [monomialBasis2D_def, laplacianRHS2D_def, mul_comm] using hrow 2]
  · fin_cases a <;> fin_cases b <;>
      [simpa [monomialBasis2D_def, laplacianRHS2D_def, sq, mul_assoc, mul_comm, mul_left_comm] using
         hrow 3;
       simpa [monomialBasis2D_def, laplacianRHS2D_def, mul_assoc, mul_comm, mul_left_comm] using
         hrow 4;
       simpa [monomialBasis2D_def, laplacianRHS2D_def, mul_assoc, mul_comm, mul_left_comm] using
         hrow 4;
       simpa [monomialBasis2D_def, laplacianRHS2D_def, sq, mul_assoc, mul_comm, mul_left_comm] using
         hrow 5]

/-- Exact Taylor identity on `ℝ²` for `vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp`. -/
theorem sum_weights_mul_eq_euclideanLaplacian_add_taylorRemainder2_2D {K : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (stencil : Fin K → EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (hmom : vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp) :
    ∑ j : Fin K, w j * u (stencil j) =
      euclideanLaplacian u x₀ +
        ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
  obtain ⟨hw0, hw1, hw2⟩ := moment_extract_2D hmom
  exact sum_weights_mul_eq_euclideanLaplacian_add_taylorRemainder2 u x₀ stencil w hw0 hw1 hw2

/-- Exact Taylor identity on `ℝ` for `vandermonde1D x₀ stencil *ᵥ w = laplacianRHS1D.ofLp`. -/
theorem sum_weights_mul_eq_fderiv_two_add_taylorRemainder2_1D {K : ℕ}
    (u : ℝ → ℝ) (x₀ : ℝ) (stencil : Fin K → ℝ) (w : Fin K → ℝ)
    (hmom : vandermonde1D x₀ stencil *ᵥ w = laplacianRHS1D.ofLp) :
    ∑ j : Fin K, w j * u (stencil j) =
      fderiv ℝ (fderiv ℝ u) x₀ 1 1 +
        ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
  have hrow (l : Fin 3) : ∑ j : Fin K, monomialBasis1D x₀ l (stencil j) * w j = laplacianRHS1D l :=
    congr_fun hmom l
  have hw0 : ∑ j : Fin K, w j = 0 := by simpa [monomialBasis1D_def, laplacianRHS1D_def] using hrow 0
  have hw1 : ∑ j : Fin K, w j * (stencil j - x₀) = 0 := by
    simpa [monomialBasis1D_def, laplacianRHS1D_def, mul_comm] using hrow 1
  have hw2 : ∑ j : Fin K, w j * (stencil j - x₀) ^ 2 = 2 := by
    simpa [monomialBasis1D_def, laplacianRHS1D_def, mul_comm] using hrow 2
  have hterm (j : Fin K) : u (stencil j) = u x₀ + (stencil j - x₀) * fderiv ℝ u x₀ 1 +
      (1 / 2 : ℝ) * (stencil j - x₀) ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ 1 1 +
      ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
    have ht := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real
      u x₀ (stencil j - x₀)
    rw [add_sub_cancel] at ht
    have hs (a : ℝ) : a • (1 : ℝ) = a := by simp
    have hv1 : fderiv ℝ u x₀ (stencil j - x₀) = (stencil j - x₀) * fderiv ℝ u x₀ 1 := by
      calc fderiv ℝ u x₀ (stencil j - x₀)
          = fderiv ℝ u x₀ ((stencil j - x₀) • (1 : ℝ)) := by rw [hs]
        _ = (stencil j - x₀) * fderiv ℝ u x₀ 1 := by rw [map_smul, smul_eq_mul]
    have hv2 : fderiv ℝ (fderiv ℝ u) x₀ (stencil j - x₀) (stencil j - x₀) =
        (stencil j - x₀) ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ 1 1 := by
      calc fderiv ℝ (fderiv ℝ u) x₀ (stencil j - x₀) (stencil j - x₀)
          = fderiv ℝ (fderiv ℝ u) x₀ ((stencil j - x₀) • (1 : ℝ))
              ((stencil j - x₀) • (1 : ℝ)) := by rw [hs]
        _ = (stencil j - x₀) ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ 1 1 := by
            rw [map_smul, map_smul, smul_apply]; simp only [smul_eq_mul]; ring
    rw [ht, hv1, hv2]; ring
  calc ∑ j : Fin K, w j * u (stencil j)
      = (∑ j : Fin K, w j) * u x₀ + (∑ j : Fin K, w j * (stencil j - x₀)) * fderiv ℝ u x₀ 1 +
          ((1 / 2 : ℝ) * ∑ j : Fin K, w j * (stencil j - x₀) ^ 2) * fderiv ℝ (fderiv ℝ u) x₀ 1 1 +
          ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]; ring
    _ = fderiv ℝ (fderiv ℝ u) x₀ 1 1 +
          ∑ j : Fin K, w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀) := by
        rw [hw0, hw1, hw2]; ring

private lemma scatteredIndicator_bound_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E → ℝ} {x₀ : E} {stencil : Fin (k + 2) → E} {w : Fin (k + 2) → ℝ}
    {L C_r C_w M h : ℝ} (hh : 0 < h) (hM_nn : 0 ≤ M)
    (hdist : ∀ j : Fin (k + 2), ‖stencil j - x₀‖ ≤ C_r * h)
    (hw : ∀ j : Fin (k + 2), |w j| ≤ C_w / h ^ 2)
    (hrem : ∀ j : Fin (k + 2),
      |ContDiff.taylorRemainder2 u x₀ (stencil j - x₀)| ≤ (1 / 2 : ℝ) * M * ‖stencil j - x₀‖ ^ 2)
    (hex : ∑ j : Fin (k + 2), w j * u (stencil j) =
      L + ∑ j : Fin (k + 2), w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀)) :
    scatteredIndicator stencil w u ≤
      16 * C_r ^ 4 * (|L| + ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M) ^ 2 * h ^ 4 := by
  have hCr_nn : 0 ≤ C_r := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hdist 0)) hh
  have hCw_nn : 0 ≤ C_w := ((div_nonneg_iff.mp ((abs_nonneg (w 0)).trans (hw 0))).elim (·.1)
    fun h2 ↦ False.elim ((sq_pos_of_pos hh).not_ge h2.2))
  have hfill : (localFillScale stencil) ^ 2 ≤ 4 * C_r ^ 2 * h ^ 2 :=
    (pow_le_pow_left₀ (localFillScale_nonneg _) (localFillScale_le_two_mul hdist) 2).trans_eq
      (by ring)
  have herr : |∑ j : Fin (k + 2), w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀)| ≤
      ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M := by
    calc |∑ j : Fin (k + 2), w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀)|
        ≤ ∑ j : Fin (k + 2), |w j * ContDiff.taylorRemainder2 u x₀ (stencil j - x₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (k + 2), (C_w / h ^ 2) * ((1 / 2 : ℝ) * M * (C_r * h) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
          exact mul_le_mul (hw j) ((hrem j).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hdist j) 2) (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hh.ne']
  have hsum_le : |∑ j : Fin (k + 2), w j * u (stencil j)| ≤
      |L| + ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M := by
    rw [hex]; exact (abs_add_le _ _).trans (by gcongr)
  have hop_le : |scaledLaplacianOp stencil w u| ≤
      4 * C_r ^ 2 * (|L| + ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M) * h ^ 2 := by
    rw [scaledLaplacianOp_def, abs_mul, abs_pow, sq_abs]
    exact (mul_le_mul hfill hsum_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [scatteredIndicator_def, ← sq_abs (scaledLaplacianOp stencil w u)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hop_le 2).trans_eq (by ring)

/-- Smooth-region $O(h^4)$ bound on `EuclideanSpace ℝ (Fin d)` for $C^2$ functions under $d$-D
$P_2$ moment exactness. -/
theorem scatteredIndicator_le_of_contDiffOn_euclidean {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x₀ : EuclideanSpace ℝ (Fin d)}
    {stencil : Fin (k + 2) → EuclideanSpace ℝ (Fin d)} {w : Fin (k + 2) → ℝ}
    {C_r C_w M h : ℝ} (hh : 0 < h) (hsub : Metric.closedBall x₀ (C_r * h) ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall x₀ (C_r * h),
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x₀‖ ≤ M)
    (hdist : ∀ j : Fin (k + 2), ‖stencil j - x₀‖ ≤ C_r * h)
    (hw : ∀ j : Fin (k + 2), |w j| ≤ C_w / h ^ 2)
    (hw0 : ∑ j : Fin (k + 2), w j = 0)
    (hw1 : ∀ a : Fin d, ∑ j : Fin (k + 2), w j * (stencil j a - x₀ a) = 0)
    (hw2 : ∀ a b : Fin d, ∑ j : Fin (k + 2),
      w j * (stencil j a - x₀ a) * (stencil j b - x₀ b) = if a = b then 2 else 0) :
    scatteredIndicator stencil w u ≤ 16 * C_r ^ 4 *
      (|euclideanLaplacian u x₀| + ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M) ^ 2 * h ^ 4 := by
  have hz := hM x₀ (Metric.mem_closedBall_self ((norm_nonneg _).trans (hdist 0)))
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ u) x₀ - fderiv ℝ (fderiv ℝ u) x₀)).trans hz
  exact scatteredIndicator_bound_core hh hM_nn hdist hw
    (fun j ↦ abs_taylorRemainder2_le_of_closedBall hU hu hsub (hdist j) hM)
    (sum_weights_mul_eq_euclideanLaplacian_add_taylorRemainder2 u x₀ stencil w hw0 hw1 hw2)

/-- Smooth-region $O(h^4)$ remainder bound on `EuclideanSpace ℝ (Fin 2)` for $C^2$ functions under
`vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp`. -/
theorem scatteredIndicator_le_of_contDiffOn_2D {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {stencil : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)} {w : Fin (k + 2) → ℝ}
    {C_r C_w M h : ℝ} (hh : 0 < h) (hsub : Metric.closedBall x₀ (C_r * h) ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall x₀ (C_r * h),
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x₀‖ ≤ M)
    (hdist : ∀ j : Fin (k + 2), ‖stencil j - x₀‖ ≤ C_r * h)
    (hw : ∀ j : Fin (k + 2), |w j| ≤ C_w / h ^ 2)
    (hmom : vandermonde2D x₀ stencil *ᵥ w = laplacianRHS2D.ofLp) :
    scatteredIndicator stencil w u ≤ 16 * C_r ^ 4 *
      (|euclideanLaplacian u x₀| + ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * M) ^ 2 * h ^ 4 := by
  obtain ⟨hw0, hw1, hw2⟩ := moment_extract_2D hmom
  exact scatteredIndicator_le_of_contDiffOn_euclidean hU hu hh hsub hM hdist hw hw0 hw1 hw2

private lemma scatteredIndicator_isBigO_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ 2 u x₀)
    (stencil : ℝ → Fin (k + 2) → E) (w : ℝ → Fin (k + 2) → ℝ) {L C_r C_w : ℝ}
    (hdist : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin (k + 2), ‖stencil h j - x₀‖ ≤ C_r * h)
    (hw : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin (k + 2), |w h j| ≤ C_w / h ^ 2)
    (hex : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∑ j : Fin (k + 2), w h j * u (stencil h j) =
      L + ∑ j : Fin (k + 2), w h j * ContDiff.taylorRemainder2 u x₀ (stencil h j - x₀)) :
    (fun h ↦ scatteredIndicator (stencil h) (w h) u) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 4 := by
  obtain ⟨r, hr, U, hU, hfU, hsub, hM⟩ := contDiffAt_two_exists_closedBall_osc hu
  let R : ℝ := max C_r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right C_r 1)
  refine Asymptotics.IsBigO.of_bound
    (16 * C_r ^ 4 * (|L| + ((k : ℝ) + 2) / 2 * C_w * C_r ^ 2 * 1) ^ 2) ?_
  filter_upwards [nhdsWithin_zero_pos_le (r / R) (div_pos hr hR), hdist, hw, hex] with
    h ⟨hh0, hhr⟩ hdh hwh hexh
  have hCr_le : C_r * h ≤ r := (mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le).trans
    ((mul_le_mul_of_nonneg_left hhr hR.le).trans_eq (mul_div_cancel₀ r hR.ne'))
  have hball : Metric.closedBall x₀ (C_r * h) ⊆ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall hCr_le
  have hsc := scatteredIndicator_bound_core hh0 zero_le_one hdh hwh
    (fun j ↦ abs_taylorRemainder2_le_of_closedBall hU hfU (hball.trans hsub) (hdh j)
      fun z hz ↦ hM z (hball hz)) hexh
  rw [Real.norm_eq_abs, abs_of_nonneg (scatteredIndicator_nonneg _ _ _), norm_pow, Real.norm_eq_abs,
    abs_of_pos hh0]
  exact hsc

/-- Smooth-region `O(h^4)` bound in 2D: `scatteredIndicator (stencil h) (w h) u =O (· ^ 4)`. -/
theorem scatteredIndicator_isBigO_of_contDiffAt_2D {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x₀) (stencil : ℝ → Fin (k + 2) → EuclideanSpace ℝ (Fin 2))
    (w : ℝ → Fin (k + 2) → ℝ) (C_r C_w : ℝ)
    (hmom : ∀ᶠ h in 𝓝[>] (0 : ℝ), vandermonde2D x₀ (stencil h) *ᵥ w h = laplacianRHS2D.ofLp)
    (hdist : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin (k + 2), ‖stencil h j - x₀‖ ≤ C_r * h)
    (hw : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin (k + 2), |w h j| ≤ C_w / h ^ 2) :
    (fun h ↦ scatteredIndicator (stencil h) (w h) u) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 4 :=
  scatteredIndicator_isBigO_core hu stencil w hdist hw
    (hmom.mono fun h hm ↦
      sum_weights_mul_eq_euclideanLaplacian_add_taylorRemainder2_2D u x₀ (stencil h) (w h) hm)

/-- Smooth-region `O(h^4)` bound in 1D: `scatteredIndicator (stencil h) (w h) u =O (· ^ 4)`. -/
theorem scatteredIndicator_isBigO_of_contDiffAt_1D {k : ℕ} {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u x₀) (stencil : ℝ → Fin (k + 2) → ℝ) (w : ℝ → Fin (k + 2) → ℝ)
    (C_r C_w : ℝ)
    (hmom : ∀ᶠ h in 𝓝[>] (0 : ℝ), vandermonde1D x₀ (stencil h) *ᵥ w h = laplacianRHS1D.ofLp)
    (hdist : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin (k + 2), ‖stencil h j - x₀‖ ≤ C_r * h)
    (hw : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : Fin (k + 2), |w h j| ≤ C_w / h ^ 2) :
    (fun h ↦ scatteredIndicator (stencil h) (w h) u) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 4 :=
  scatteredIndicator_isBigO_core hu stencil w hdist hw
    (hmom.mono fun h hm ↦
      sum_weights_mul_eq_fderiv_two_add_taylorRemainder2_1D u x₀ (stencil h) (w h) hm)

/-- Jump-sensitivity lower bound for `scaledLaplacianOp` with zero-sum weights. -/
theorem abs_scaledLaplacianOp_ge_of_partition {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {stencil : Fin (k + 2) → E} {w : Fin (k + 2) → ℝ} {u : E → ℝ} {cPos cNeg η : ℝ}
    (A : Finset (Fin (k + 2))) (hw0 : ∑ j : Fin (k + 2), w j = 0)
    (hpos : ∀ j ∈ A, |u (stencil j) - cPos| ≤ η) (hneg : ∀ j ∉ A, |u (stencil j) - cNeg| ≤ η) :
    (localFillScale stencil) ^ 2 *
        (|∑ j ∈ A, w j| * |cPos - cNeg| - (∑ j : Fin (k + 2), |w j|) * η) ≤
      |scaledLaplacianOp stencil w u| := by
  rw [scaledLaplacianOp_def, abs_mul, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left (abs_sum_mul_ge_of_sum_eq_zero A hw0 hpos hneg) (sq_nonneg _)

/-- Jump-sensitivity lower bound for `scatteredIndicator` with zero-sum weights. -/
theorem scatteredIndicator_ge_of_partition {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {stencil : Fin (k + 2) → E} {w : Fin (k + 2) → ℝ} {u : E → ℝ} {cPos cNeg η : ℝ}
    (A : Finset (Fin (k + 2))) (hw0 : ∑ j : Fin (k + 2), w j = 0)
    (hpos : ∀ j ∈ A, |u (stencil j) - cPos| ≤ η) (hneg : ∀ j ∉ A, |u (stencil j) - cNeg| ≤ η)
    (hη : (∑ j : Fin (k + 2), |w j|) * η ≤ |∑ j ∈ A, w j| * |cPos - cNeg|) :
    ((localFillScale stencil) ^ 2 *
        (|∑ j ∈ A, w j| * |cPos - cNeg| - (∑ j : Fin (k + 2), |w j|) * η)) ^ 2 ≤
      scatteredIndicator stencil w u := by
  have h1 := abs_scaledLaplacianOp_ge_of_partition A hw0 hpos hneg
  rw [scatteredIndicator_def, ← sq_abs (scaledLaplacianOp stencil w u)]
  exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hη)) h1 2

/-- Zero-sum jump-sensitivity lower bound for positive-neighbor stencils
(`0 ≤ w i.succ` and `wMin ≤ w i.succ`) across any nonempty proper partition `A` / `Aᶜ`. -/
theorem scatteredIndicator_ge_of_nonneg_offcenter_partition {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} {stencil : Fin (k + 2) → E} {w : Fin (k + 2) → ℝ} {u : E → ℝ}
    {cPos cNeg η wMin : ℝ} {A : Finset (Fin (k + 2))} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hw0 : ∑ j : Fin (k + 2), w j = 0) (hw_nn : ∀ i : Fin (k + 1), 0 ≤ w i.succ)
    (hwMin : ∀ i : Fin (k + 1), wMin ≤ w i.succ) (hpos : ∀ j ∈ A, |u (stencil j) - cPos| ≤ η)
    (hneg : ∀ j ∈ Aᶜ, |u (stencil j) - cNeg| ≤ η)
    (hη : (∑ j : Fin (k + 2), |w j|) * η ≤ wMin * |cPos - cNeg|) :
    ((localFillScale stencil) ^ 2 *
        (wMin * |cPos - cNeg| - (∑ j : Fin (k + 2), |w j|) * η)) ^ 2 ≤
      scatteredIndicator stencil w u := by
  have hAc' : (Finset.univ \ A).Nonempty := by simpa [Finset.compl_eq_univ_sdiff] using hAc
  have hwA : wMin ≤ |∑ j ∈ A, w j| := abs_sum_subset_ge_min_offcenter hA hAc' hw0 hw_nn hwMin
  have hη' : (∑ j : Fin (k + 2), |w j|) * η ≤ |∑ j ∈ A, w j| * |cPos - cNeg| :=
    hη.trans (mul_le_mul_of_nonneg_right hwA (abs_nonneg _))
  have hbase := scatteredIndicator_ge_of_partition A hw0 hpos
    (fun j hj ↦ hneg j (Finset.mem_compl.mpr hj)) hη'
  have hnn : 0 ≤ (localFillScale stencil) ^ 2 *
      (wMin * |cPos - cNeg| - (∑ j : Fin (k + 2), |w j|) * η) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hη)
  refine le_trans (pow_le_pow_left₀ hnn ?_ 2) hbase
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hwA (abs_nonneg _)) _) (sq_nonneg _)

/-! ### Uniform-grid recovery theorems -/

/-- Exact local fill scale `|h|` of `uniformStencil1D x₀ h`. -/
theorem localFillScale_uniformStencil1D (x₀ h : ℝ) :
    localFillScale (uniformStencil1D x₀ h) = |h| := by
  rw [localFillScale_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, uniformStencil1D_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_sub_cancel_left,
    add_sub_cancel_left, Real.norm_eq_abs, abs_neg]
  norm_num

/-- For `h ≠ 0`, `uniformWeights1D h` solves the 1D Vandermonde system on `uniformStencil1D`. -/
theorem vandermonde1D_uniformStencil1D_mulVec (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    vandermonde1D x₀ (uniformStencil1D x₀ h) *ᵥ uniformWeights1D h = laplacianRHS1D.ofLp := by
  ext l
  fin_cases l <;>
    simp only [vandermonde1D_def, monomialBasis1D_def, uniformStencil1D_def, uniformWeights1D_def,
      laplacianRHS1D_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [hh] <;> ring

/-- Uniqueness of the 1D uniform-stencil moment weights when `h ≠ 0`. -/
theorem eq_uniformWeights1D_of_vandermonde1D_mulVec (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (w : Fin 3 → ℝ) (hw : vandermonde1D x₀ (uniformStencil1D x₀ h) *ᵥ w = laplacianRHS1D.ofLp) :
    w = uniformWeights1D h := by
  have hdet : IsUnit (vandermonde1D x₀ (uniformStencil1D x₀ h)).det := by
    have hd : (vandermonde1D x₀ (uniformStencil1D x₀ h)).det = -2 * h ^ 3 := by
      simp only [vandermonde1D_def, monomialBasis1D_def, uniformStencil1D_def, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hd, isUnit_iff_ne_zero]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hh)
  exact ((mulVec_eq_iff_eq_nonsing_inv_mulVec hdet laplacianRHS1D.ofLp w).mp hw).trans
    ((mulVec_eq_iff_eq_nonsing_inv_mulVec hdet laplacianRHS1D.ofLp (uniformWeights1D h)).mp
      (vandermonde1D_uniformStencil1D_mulVec x₀ hh)).symm

/-- Normal-equations factorization `uniformWeights1D h = Vᵀ *ᵥ α₁` for `h ≠ 0`. -/
theorem uniformWeights1D_eq_transpose_mulVec (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    uniformWeights1D h =
      (vandermonde1D x₀ (uniformStencil1D x₀ h))ᵀ *ᵥ ![-2 / h ^ 2, 0, 3 / h ^ 4] := by
  ext j
  fin_cases j <;>
    simp only [vandermonde1D_def, monomialBasis1D_def, uniformStencil1D_def, uniformWeights1D_def,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [hh] <;> ring

/-- Recovery of `undividedSecondDiff1D` from `scaledLaplacianOp` on `uniformStencil1D` (`h ≠ 0`).
-/
theorem scaledLaplacianOp_uniformStencil1D (u : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    scaledLaplacianOp (uniformStencil1D x₀ h) (uniformWeights1D h) u =
      undividedSecondDiff1D u x₀ h := by
  rw [scaledLaplacianOp_def, localFillScale_uniformStencil1D, sq_abs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, uniformStencil1D_def,
    uniformWeights1D_def, undividedSecondDiff1D_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hh]; ring

/-- Recovery of `indicatorGrid1D` from `scatteredIndicator` on `uniformStencil1D` (`h ≠ 0`). -/
theorem scatteredIndicator_uniformStencil1D (u : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    scatteredIndicator (uniformStencil1D x₀ h) (uniformWeights1D h) u = indicatorGrid1D u x₀ h := by
  rw [scatteredIndicator_def, scaledLaplacianOp_uniformStencil1D u x₀ hh, indicatorGrid1D_def]

private lemma uniformStencil2D_sub_coord (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) (j : Fin 5)
    (a : Fin 2) :
    uniformStencil2D x₀ h j a - x₀ a = ![![0, 0], ![h, 0], ![-h, 0], ![0, h], ![0, -h]] j a := by
  fin_cases j <;> fin_cases a <;> simp [uniformStencil2D_def, basisVec2D_apply]

/-- Exact local fill scale `|h|` of `uniformStencil2D x₀ h`. -/
theorem localFillScale_uniformStencil2D (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    localFillScale (uniformStencil2D x₀ h) = |h| := by
  rw [localFillScale_def]
  have hp (k : Fin 2) : ‖x₀ + h • basisVec2D k - x₀‖ = |h| := by
    simpa [add_sub_cancel_left] using (norm_pm_smul_basisVec2D h k).1
  have hn (k : Fin 2) : ‖x₀ - h • basisVec2D k - x₀‖ = |h| := by
    simpa [sub_sub_cancel_left, norm_neg] using (norm_pm_smul_basisVec2D h k).1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, uniformStencil2D_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hp, hn]
  norm_num; ring

/-- For `h ≠ 0`, `uniformWeights2D h` solves the 2D Vandermonde system on `uniformStencil2D`. -/
theorem vandermonde2D_uniformStencil2D_mulVec (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ}
    (hh : h ≠ 0) :
    vandermonde2D x₀ (uniformStencil2D x₀ h) *ᵥ uniformWeights2D h = laplacianRHS2D.ofLp := by
  ext l
  simp only [vandermonde2D_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_five,
    monomialBasis2D_def, uniformStencil2D_sub_coord, uniformWeights2D_def, laplacianRHS2D_def]
  fin_cases l <;>
    simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [hh] <;> ring

/-- Uniqueness of the 2D uniform-stencil moment weights when `h ≠ 0` (even with `K = 5 < 6 = M`).
-/
theorem eq_uniformWeights2D_of_vandermonde2D_mulVec (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ}
    (hh : h ≠ 0) (w : Fin 5 → ℝ)
    (hw : vandermonde2D x₀ (uniformStencil2D x₀ h) *ᵥ w = laplacianRHS2D.ofLp) :
    w = uniformWeights2D h := by
  have hrow (l : Fin 6) :
      (vandermonde2D x₀ (uniformStencil2D x₀ h) *ᵥ w) l = laplacianRHS2D l := congr_fun hw l
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3; have h5 := hrow 5
  simp only [vandermonde2D_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_five,
    monomialBasis2D_def, uniformStencil2D_sub_coord, laplacianRHS2D_def, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
    zero_add, neg_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_sq]
    at h0 h1 h2 h3 h5
  have hw12 : w 1 = w 2 := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hh)
  have hw34 : w 3 = w 4 := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hh)
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hw1 : w 1 = 1 / h ^ 2 := by
    rw [hw12] at h3; rw [hw12]; exact (eq_div_iff hh2).mpr (by linarith)
  have hw2 : w 2 = 1 / h ^ 2 := hw12 ▸ hw1
  have hw3 : w 3 = 1 / h ^ 2 := by
    rw [hw34] at h5; rw [hw34]; exact (eq_div_iff hh2).mpr (by linarith)
  have hw4 : w 4 = 1 / h ^ 2 := hw34 ▸ hw3
  have hw0 : w 0 = -4 / h ^ 2 := by
    have hs : w 0 = -(w 1 + w 2 + w 3 + w 4) := by linarith
    rw [hs, hw1, hw2, hw3, hw4]; ring
  ext j; fin_cases j <;> simp [uniformWeights2D_def, hw0, hw1, hw2, hw3, hw4]

/-- Normal-equations factorization `uniformWeights2D h = Vᵀ *ᵥ α₂` for `h ≠ 0`. -/
theorem uniformWeights2D_eq_transpose_mulVec (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : h ≠ 0) :
    uniformWeights2D h =
      (vandermonde2D x₀ (uniformStencil2D x₀ h))ᵀ *ᵥ
        ![-4 / h ^ 2, 0, 0, 5 / h ^ 4, 0, 5 / h ^ 4] := by
  ext j
  simp only [vandermonde2D_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_six, monomialBasis2D_def, uniformStencil2D_sub_coord, uniformWeights2D_def]
  fin_cases j <;>
    simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [hh] <;> ring

/-- Recovery of `fivePointLaplacian2D` from `scaledLaplacianOp` on `uniformStencil2D` (`h ≠ 0`). -/
theorem scaledLaplacianOp_uniformStencil2D (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : h ≠ 0) :
    scaledLaplacianOp (uniformStencil2D x₀ h) (uniformWeights2D h) u =
      fivePointLaplacian2D u x₀ h := by
  rw [scaledLaplacianOp_def, localFillScale_uniformStencil2D, sq_abs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, uniformStencil2D_def,
    uniformWeights2D_def, fivePointLaplacian2D_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hh]; ring

/-- Recovery of `indicatorGrid2D` from `scatteredIndicator` on `uniformStencil2D` (`h ≠ 0`). -/
theorem scatteredIndicator_uniformStencil2D (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : h ≠ 0) :
    scatteredIndicator (uniformStencil2D x₀ h) (uniformWeights2D h) u =
      indicatorGrid2D u x₀ h := by
  rw [scatteredIndicator_def, scaledLaplacianOp_uniformStencil2D u x₀ hh, indicatorGrid2D_def]

end AdaptiveShepard

end Papers.arxiv_2606_20332
