module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Duprez, Vanessa Lleras, Alexei
   Lozinski, Vincent Vigon, Lisl Weynans, "phi-FD, a second order finite difference scheme for
   geometries defined by a level-set function: the Neumann case", arXiv:2609.28313,
   https://arxiv.org/abs/2609.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28313.Scheme
public import PaperLib.Analysis.Calculus.LevelSetHadamard
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Consistency Analysis of the $\varphi$-FD Neumann Scheme

Formalization of Section 3 of Duprez, Lleras, Lozinski, Vigon, and
Weynans (`arXiv:2609.28313`): $O(h^2)$ interior truncation consistency, $O(h)$ level-set bounds,
Hadamard quotient regularity of $p = F / \varphi$, discrete gradient / Neumann residual error
bounds, and $O(h^3)$ (non-isolated) / $O(h^2)$ (isolated) boundary consistency for both
homogeneous ($g = 0$) and inhomogeneous ($g \neq 0$) Neumann conditions.

## Source correspondence

* `phiFD_neumann.tex` (`\label{sec:consistency}`, lines 120–137).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Metric Set
open scoped Asymptotics ContDiff Gradient Laplacian NNReal Topology

namespace Papers.arxiv_2609_28313

/-! ### 0. Geometric Segment and Compactness Helpers -/

section Helpers

private lemma mem_segment_centered_of_mem_Icc {d : ℕ} {k : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (-h) h) :
    x + t • EuclideanSpace.single k 1 ∈
      segment ℝ (x - h • EuclideanSpace.single k 1) (x + h • EuclideanSpace.single k 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  refine ⟨(h - t) / (2 * h), (h + t) / (2 * h),
    div_nonneg (by linarith [ht.2]) (by linarith), div_nonneg (by linarith [ht.1]) (by linarith),
    by field_simp [hh.ne']; ring, ?_⟩
  have h1 : (h - t) / (2 * h) + (h + t) / (2 * h) = 1 := by field_simp [hh.ne']; ring
  have h2 : -((h - t) / (2 * h)) * h + (h + t) / (2 * h) * h = t := by field_simp [hh.ne']; ring
  calc ((h - t) / (2 * h)) • (x - h • e) + ((h + t) / (2 * h)) • (x + h • e)
      = ((h - t) / (2 * h) + (h + t) / (2 * h)) • x +
          (-((h - t) / (2 * h)) * h + (h + t) / (2 * h) * h) • e := by module
    _ = x + t • e := by rw [h1, h2, one_smul]

private lemma segment_centered_subset_closedBall {d : ℕ} (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {h r : ℝ} (hh : 0 < h) (hr : h ≤ r) :
    segment ℝ (x - h • EuclideanSpace.single k 1) (x + h • EuclideanSpace.single k 1) ⊆
      Metric.closedBall x r := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : x - h • e ∈ Metric.closedBall x r := by
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he,
      mul_one, Real.norm_eq_abs, abs_of_pos hh]
  have h2 : x + h • e ∈ Metric.closedBall x r := by
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_pos hh]
  exact (convex_closedBall x r).segment_subset h1 h2

private lemma segment_step_subset_closedBall {d : ℕ} (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ |s|) :
    segment ℝ x (x + s • EuclideanSpace.single k 1) ⊆ Metric.closedBall x |s| := by
  have he : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
  refine (convex_closedBall x |s|).segment_subset (Metric.mem_closedBall_self hs) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
    Real.norm_eq_abs]

private lemma exists_compact_cthickening_subset_open {E : Type*} [NormedAddCommGroup E]
    [LocallyCompactSpace E] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ δ > 0, ∃ K' : Set E, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧
      ∀ x ∈ K, Metric.closedBall x δ ⊆ K' := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ₂, hδ₂, hcomp⟩ := hK.exists_isCompact_cthickening
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Metric.cthickening (min δ₁ δ₂) K,
    hcomp.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) K),
    Metric.self_subset_cthickening K, (Metric.cthickening_mono (min_le_left _ _) K).trans hsub,
    fun x hx y hy ↦ Metric.mem_cthickening_of_dist_le y x _ K hx (Metric.mem_closedBall.mp hy)⟩

end Helpers

/-! ### 1. Interior $O(h^2)$ Consistency -/

section InteriorConsistency

/-- Along `r ↦ x + r • e`, the `n`-th 1D derivative equals `iteratedFDeriv ℝ n u` on `e`. -/
theorem iteratedDeriv_line_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : E → ℝ} {x e : E} {t : ℝ} (hu : ContDiffAt ℝ n u (x + t • e)) :
    iteratedDeriv n (fun r : ℝ ↦ u (x + r • e)) t =
      iteratedFDeriv ℝ n u (x + t • e) (fun _ ↦ e) := by
  induction n generalizing t with
  | zero => simp
  | succ m ih =>
      have hne : ((m + 1 : ℕ) : ℕ∞ω) ≠ ∞ := by simp
      have hcont : ContinuousAt (fun r : ℝ ↦ x + r • e) t :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hev_eq : iteratedDeriv m (fun r : ℝ ↦ u (x + r • e)) =ᶠ[𝓝 t]
          fun r : ℝ ↦ iteratedFDeriv ℝ m u (x + r • e) (fun _ ↦ e) := by
        filter_upwards [hcont.eventually (hu.eventually hne)] with r hr
        exact ih (hr.of_le (by exact_mod_cast Nat.le_succ m))
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m u) (x + t • e) :=
        hu.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
      have heval : HasFDerivAt (fun y : E ↦ iteratedFDeriv ℝ m u y (fun _ ↦ e))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ (fun _ ↦ e)).comp
            (fderiv ℝ (iteratedFDeriv ℝ m u) (x + t • e))) (x + t • e) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ (fun _ ↦ e)).hasFDerivAt.comp
          (x + t • e) hdiff.hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ ↦ x + r • e) e t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
      have hderiv := (heval.comp_hasDerivAt t hline).deriv
      change deriv (fun r : ℝ ↦ iteratedFDeriv ℝ m u (x + r • e) (fun _ ↦ e)) t = _ at hderiv
      rw [iteratedDeriv_succ, hev_eq.deriv_eq, hderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        iteratedFDeriv_succ_apply_left]
      rfl

/-- Fourth-order directional derivative bound along unit vector `e`. -/
theorem norm_iteratedDeriv_four_line_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x e : E} {t M₄ : ℝ} (he : ‖e‖ = 1) (hu : ContDiffAt ℝ 4 u (x + t • e))
    (hM : ‖iteratedFDeriv ℝ 4 u (x + t • e)‖ ≤ M₄) :
    ‖iteratedDeriv 4 (fun r : ℝ ↦ u (x + r • e)) t‖ ≤ M₄ := by
  rw [iteratedDeriv_line_eq_iteratedFDeriv (by exact_mod_cast hu : ContDiffAt ℝ (4 : ℕ) u _)]
  have hop := (iteratedFDeriv ℝ 4 u (x + t • e)).le_opNorm (fun _ : Fin 4 ↦ e)
  simp only [he, Finset.prod_const_one, mul_one] at hop
  exact hop.trans hM

/-- Two-dimensional Laplacian equals the sum of the two coordinate second derivatives. -/
theorem laplacian_eq_sum_iteratedDeriv_two {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x =
      ∑ k : Fin 2, iteratedDeriv 2 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) 0 := by
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (le_refl 2)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  have hu0 : ContDiffAt ℝ (2 : ℕ) u (x + (0 : ℝ) • EuclideanSpace.single k 1) := by
    simpa only [zero_smul, add_zero] using
      (by exact_mod_cast hu : ContDiffAt ℝ ((2 : ℕ) : ℕ∞ω) u x)
  rw [iteratedDeriv_line_eq_iteratedFDeriv hu0, zero_smul, add_zero, fderiv_clm_apply hdiff1
    (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]

/-- Segment-hypothesis $O(h^2)$ truncation bound for the 5-point discrete Laplacian. -/
theorem abs_discreteLaplacian_sub_laplacian_le {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α : Fin 2 → ℤ} {h M₄ : ℝ} (hh : 0 < h)
    (hu : ∀ k : Fin 2, ∀ y ∈ segment ℝ (gridPt h α - h • EuclideanSpace.single k 1)
      (gridPt h α + h • EuclideanSpace.single k 1), ContDiffAt ℝ 4 u y)
    (hM : ∀ k : Fin 2, ∀ y ∈ segment ℝ (gridPt h α - h • EuclideanSpace.single k 1)
      (gridPt h α + h • EuclideanSpace.single k 1), ‖iteratedFDeriv ℝ 4 u y‖ ≤ M₄) :
    |discreteLaplacian h (u ∘ gridPt h) α - Δ u (gridPt h α)| ≤ (M₄ / 6) * h ^ 2 := by
  let x := gridPt h α
  have hx_mem : ∀ k : Fin 2, x ∈ segment ℝ (x - h • EuclideanSpace.single k 1)
      (x + h • EuclideanSpace.single k 1) := fun k ↦ by
    simpa only [zero_smul, add_zero] using
      mem_segment_centered_of_mem_Icc (k := k) (x := x) (t := 0) hh ⟨by linarith, by linarith⟩
  rw [laplacian_eq_sum_iteratedDeriv_two ((hu 0 x (hx_mem 0)).of_le (by norm_num)),
    Fin.sum_univ_two, discreteLaplacian_apply]
  have hdir : ∀ k : Fin 2,
      |(u (gridPt h (α + unitDir k)) + u (gridPt h (α - unitDir k)) - 2 * u (gridPt h α)) /
          h ^ 2 - iteratedDeriv 2 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) 0| ≤
        (M₄ / 12) * h ^ 2 := fun k ↦ by
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k 1
    let f : ℝ → ℝ := fun t ↦ u (x + t • e)
    have hf_cd : ContDiffOn ℝ 4 f (Set.Icc (0 - h) (0 + h)) := by
      rw [zero_sub, zero_add]
      exact fun t ht ↦ ((hu k _ (mem_segment_centered_of_mem_Icc hh ht)).comp t
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt).contDiffWithinAt
    have hf_M : ∀ t ∈ Set.Icc (0 - h) (0 + h), |iteratedDeriv 4 f t| ≤ M₄ := fun t ht ↦ by
      rw [zero_sub, zero_add] at ht
      have hm := mem_segment_centered_of_mem_Icc (k := k) (x := x) hh ht
      rw [← Real.norm_eq_abs]
      exact norm_iteratedDeriv_four_line_le (by simp [e]) (hu k _ hm) (hM k _ hm)
    have h1d := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh hf_cd hf_M
    have hfp : f (0 + h) = u (gridPt h (α + unitDir k)) := by rw [zero_add, gridPt_add_unitDir]
    have hfm : f (0 - h) = u (gridPt h (α - unitDir k)) := by
      rw [zero_sub, gridPt_sub_unitDir]; dsimp only [f]; rw [neg_smul, ← sub_eq_add_neg]
    have hf0 : f 0 = u (gridPt h α) := by simp [f, x]
    rw [hfp, hfm, hf0] at h1d
    simpa only [add_sub_assoc, sub_add_eq_add_sub] using h1d
  have h0 := hdir 0; have h1 := hdir 1; rw [unitDir_zero] at h0; rw [unitDir_one] at h1
  set d0 := (u (gridPt h (α + unitDir0)) + u (gridPt h (α - unitDir0)) - 2 * u (gridPt h α)) /
    h ^ 2
  set d1 := (u (gridPt h (α + unitDir1)) + u (gridPt h (α - unitDir1)) - 2 * u (gridPt h α)) /
    h ^ 2
  set s0 := iteratedDeriv 2 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single 0 (1 : ℝ))) 0
  set s1 := iteratedDeriv 2 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single 1 (1 : ℝ))) 0
  change |(d0 + d1) - (s0 + s1)| ≤ (M₄ / 6) * h ^ 2
  rw [show (d0 + d1) - (s0 + s1) = (d0 - s0) + (d1 - s1) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))

/-- Open-set convenience corollary of `abs_discreteLaplacian_sub_laplacian_le`. -/
theorem abs_discreteLaplacian_sub_laplacian_le_of_contDiffOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U)
    {α : Fin 2 → ℤ} {h M₄ : ℝ} (hh : 0 < h) (hball : Metric.closedBall (gridPt h α) h ⊆ U)
    (hM : ∀ y ∈ Metric.closedBall (gridPt h α) h, ‖iteratedFDeriv ℝ 4 u y‖ ≤ M₄) :
    |discreteLaplacian h (u ∘ gridPt h) α - Δ u (gridPt h α)| ≤ (M₄ / 6) * h ^ 2 :=
  abs_discreteLaplacian_sub_laplacian_le hh
    (fun k _ hy ↦ hu.contDiffAt (hU.mem_nhds
      (hball (segment_centered_subset_closedBall k _ hh le_rfl hy))))
    (fun k _ hy ↦ hM _ (segment_centered_subset_closedBall k _ hh le_rfl hy))

/-- Segment-hypothesis $O(h^2)$ bound for the interior equation residual. -/
theorem abs_interiorEquationResidual_le {u f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : Fin 2 → ℤ}
    {h M₄ : ℝ} (hh : 0 < h)
    (hu : ∀ k : Fin 2, ∀ y ∈ segment ℝ (gridPt h α - h • EuclideanSpace.single k 1)
      (gridPt h α + h • EuclideanSpace.single k 1), ContDiffAt ℝ 4 u y)
    (hM : ∀ k : Fin 2, ∀ y ∈ segment ℝ (gridPt h α - h • EuclideanSpace.single k 1)
      (gridPt h α + h • EuclideanSpace.single k 1), ‖iteratedFDeriv ℝ 4 u y‖ ≤ M₄)
    (hpde : -Δ u (gridPt h α) + u (gridPt h α) = f (gridPt h α)) :
    |interiorEquationResidual h f (u ∘ gridPt h) α| ≤ (M₄ / 6) * h ^ 2 := by
  rw [interiorEquationResidual_apply, Function.comp_apply, ← hpde,
    show -discreteLaplacian h (u ∘ gridPt h) α + u (gridPt h α) -
      (-Δ u (gridPt h α) + u (gridPt h α)) =
      -(discreteLaplacian h (u ∘ gridPt h) α - Δ u (gridPt h α)) by ring, abs_neg]
  exact abs_discreteLaplacian_sub_laplacian_le hh hu hM

/-- Open-set $O(h^2)$ bound for the interior equation residual. -/
theorem abs_interiorEquationResidual_le_of_contDiffOn {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U)
    {α : Fin 2 → ℤ} {h M₄ : ℝ} (hh : 0 < h) (hball : Metric.closedBall (gridPt h α) h ⊆ U)
    (hM : ∀ y ∈ Metric.closedBall (gridPt h α) h, ‖iteratedFDeriv ℝ 4 u y‖ ≤ M₄)
    (hpde : -Δ u (gridPt h α) + u (gridPt h α) = f (gridPt h α)) :
    |interiorEquationResidual h f (u ∘ gridPt h) α| ≤ (M₄ / 6) * h ^ 2 :=
  abs_interiorEquationResidual_le hh
    (fun k _ hy ↦ hu.contDiffAt (hU.mem_nhds
      (hball (segment_centered_subset_closedBall k _ hh le_rfl hy))))
    (fun k _ hy ↦ hM _ (segment_centered_subset_closedBall k _ hh le_rfl hy)) hpde

/-- Uniform $O(h^2)$ interior equation residual bound over a compact subset `K ⊆ U`. -/
theorem interiorEquationResidual_uniform_of_compact {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U K : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ContDiffOn ℝ 4 u U) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α : Fin 2 → ℤ}, 0 < h → h ≤ hMax → gridPt h α ∈ K →
      (-Δ u (gridPt h α) + u (gridPt h α) = f (gridPt h α)) →
      |interiorEquationResidual h f (u ∘ gridPt h) α| ≤ C * h ^ 2 := by
  obtain ⟨δ, hδ, K', hK', _, hK'U, hball_sub⟩ := exists_compact_cthickening_subset_open hU hK hKU
  have hcont4 : ContinuousOn (iteratedFDeriv ℝ 4 u) K' := fun y hy ↦
    ((hu.contDiffAt (hU.mem_nhds (hK'U hy))).continuousAt_iteratedFDeriv
      (by norm_num)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hcont4
  refine ⟨δ, hδ, max M 0 / 6, div_nonneg (le_max_right M 0) (by norm_num), ?_⟩
  intro h α hh hhδ hαK hpde
  exact abs_interiorEquationResidual_le_of_contDiffOn hU hu hh
    ((Metric.closedBall_subset_closedBall hhδ).trans ((hball_sub _ hαK).trans hK'U))
    (fun y hy ↦ (hM y (hball_sub _ hαK (Metric.closedBall_subset_closedBall hhδ hy))).trans
      (le_max_left M 0)) hpde

/-- Asymptotic $O(h^2)$ consistency of the 5-point interior stencil at a fixed point `x ∈ U`. -/
theorem interiorEquationResidual_isBigO {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hu : ContDiffOn ℝ 4 u U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (hpde : -Δ u x + u x = f x) :
    (fun h : ℝ ↦ interiorEquationResidual h (fun y ↦ f (x + y))
      (fun α ↦ u (x + gridPt h α)) 0) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, K', _, _, hK'U, hball_sub⟩ := exists_compact_cthickening_subset_open hU
    isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u (y + x)
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f (y + x)
  have hu₀ : ContDiffOn ℝ 4 u₀ (Metric.ball 0 δ) :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy ↦ hK'U (hball_sub x rfl (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hy).le))
  have hpde₀ : -Δ u₀ 0 + u₀ 0 = f₀ 0 := by
    simpa [u₀, f₀, TauCeti.laplacian_comp_add_right u x] using hpde
  obtain ⟨hMax, hhMax, C, _, hbd⟩ := interiorEquationResidual_uniform_of_compact (f := f₀)
    Metric.isOpen_ball isCompact_singleton
    (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hδ)) hu₀
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.mem_of_superset (Ioc_mem_nhdsGT hhMax) fun h hh ↦ ?_⟩
  have h0 : interiorEquationResidual h (fun y ↦ f (x + y)) (fun α ↦ u (x + gridPt h α)) 0 =
      interiorEquationResidual h f₀ (u₀ ∘ gridPt h) 0 := by
    simp only [interiorEquationResidual_apply, discreteLaplacian_apply, Function.comp_apply,
      u₀, f₀]
    simp only [add_comm x]
  have hres := hbd (α := 0) hh.1 hh.2 (by simp) (by simpa only [gridPt_zero] using hpde₀)
  change |interiorEquationResidual h (fun y ↦ f (x + y)) (fun α ↦ u (x + gridPt h α)) 0| ≤
    C * |h ^ 2|
  rw [abs_of_pos (sq_pos_of_pos hh.1), h0]
  exact hres

end InteriorConsistency

/-! ### 2. Level-Set $O(h)$ Bounds via IVT + MVT -/

section LevelSetBounds

/-- Level-set $O(h)$ bound at any boundary node `α ∈ ∂Ω_h` by IVT + MVT. -/
theorem abs_phi_bdryOmega_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α δ : Fin 2 → ℤ} {h M₁ : ℝ}
    (hh : 0 < h) (hα : α ∈ bdryOmega φ h) (hδ : δ ∈ unitDirs) (hδin : α + δ ∈ omegaIn φ h)
    (hφ : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α + δ)),
      DifferentiableAt ℝ φ y ∧ ‖gradient φ y‖ ≤ M₁) :
    |φ (gridPt h α)| ≤ M₁ * h := by
  let x := gridPt h α; let y := gridPt h (α + δ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ x y := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hψ_cont : ContinuousOn (φ ∘ γ) (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    ((hφ _ (hγ_mem t ht)).1.continuousAt.comp
      ((((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousAt)).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((φ ∘ γ) 1) ((φ ∘ γ) 0) := by
    simpa [γ] using ⟨((mem_omegaIn_iff φ h).mp hδin).le, nonneg_of_mem_bdryOmega φ h hα⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont h0_mem
  have hmvt : |φ (γ t₀) - φ x| ≤ M₁ * ‖γ t₀ - x‖ := by
    refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hφ w hw).1) (fun w hw ↦ ?_) (left_mem_segment ℝ x y) (hγ_mem t₀ ht₀)
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact (hφ w hw).2
  have hxz_norm : ‖γ t₀ - x‖ ≤ h := by
    rw [show γ t₀ - x = t₀ • (y - x) by dsimp only [γ]; module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht₀.1, norm_gridPt_add_unitDir_sub hδ, abs_of_pos hh]
    exact mul_le_of_le_one_left hh.le ht₀.2
  have hφ_t₀ : φ (γ t₀) = 0 := ht₀_eq
  rw [hφ_t₀, zero_sub, abs_neg] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left hxz_norm
    ((norm_nonneg _).trans (hφ x (left_mem_segment ℝ x y)).2))

/-- Open-ball convenience corollary of `abs_phi_bdryOmega_le`. -/
theorem abs_phi_bdryOmega_le_of_contDiffOn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    {α : Fin 2 → ℤ} {h M₁ : ℝ} (hh : 0 < h) (hα : α ∈ bdryOmega φ h)
    (hball : Metric.closedBall (gridPt h α) h ⊆ U)
    (hM : ∀ y ∈ Metric.closedBall (gridPt h α) h, ‖gradient φ y‖ ≤ M₁) :
    |φ (gridPt h α)| ≤ M₁ * h := by
  obtain ⟨δ, hδ, hδin⟩ := ((mem_bdryOmega_iff φ h).mp hα).2
  have hseg : segment ℝ (gridPt h α) (gridPt h (α + δ)) ⊆ Metric.closedBall (gridPt h α) h :=
    (convex_closedBall _ h).segment_subset (Metric.mem_closedBall_self hh.le)
      (by rw [Metric.mem_closedBall, dist_eq_norm, norm_gridPt_add_unitDir_sub hδ, abs_of_pos hh])
  exact abs_phi_bdryOmega_le hh hα hδ hδin fun y hy ↦
    ⟨(hφ.contDiffAt (hU.mem_nhds (hball (hseg hy)))).differentiableAt one_ne_zero, hM y (hseg hy)⟩

/-- Level-set $O(h)$ bound at any coupled interior node `α₀ α` with `‖x_α - x_{α₀}‖ ≤ C₀ h`. -/
theorem abs_phi_coupled_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α δ : Fin 2 → ℤ} {h C₀ M₁ : ℝ}
    (hh : 0 < h) (hα : α ∈ bdryOmega φ h) (hδ : δ ∈ unitDirs) (hδin : α + δ ∈ omegaIn φ h)
    (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hφ₁ : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α + δ)),
      DifferentiableAt ℝ φ y ∧ ‖gradient φ y‖ ≤ M₁)
    (hφ₂ : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α₀ α)),
      DifferentiableAt ℝ φ y ∧ ‖gradient φ y‖ ≤ M₁) :
    |φ (gridPt h (α₀ α))| ≤ M₁ * (C₀ + 1) * h := by
  have hbdry := abs_phi_bdryOmega_le hh hα hδ hδin hφ₁
  have hmvt : |φ (gridPt h (α₀ α)) - φ (gridPt h α)| ≤
      M₁ * ‖gridPt h (α₀ α) - gridPt h α‖ := by
    refine (convex_segment (gridPt h α) (gridPt h (α₀ α))).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hφ₂ w hw).1) (fun w hw ↦ ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact (hφ₂ w hw).2
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hφ₂ _ (left_mem_segment ℝ _ _)).2
  rw [norm_sub_rev] at hmvt
  have hdiff := hmvt.trans (mul_le_mul_of_nonneg_left hdist hM₁_nn)
  calc |φ (gridPt h (α₀ α))| = |(φ (gridPt h (α₀ α)) - φ (gridPt h α)) + φ (gridPt h α)| := by
        congr 1; ring
    _ ≤ |φ (gridPt h (α₀ α)) - φ (gridPt h α)| + |φ (gridPt h α)| := abs_add_le _ _
    _ ≤ M₁ * (C₀ * h) + M₁ * h := add_le_add hdiff hbdry
    _ = M₁ * (C₀ + 1) * h := by ring

/-- Open-set convenience corollary of `abs_phi_coupled_le`. -/
theorem abs_phi_coupled_le_of_contDiffOn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ} {h C₀ M₁ : ℝ} (hh : 0 < h)
    (hα : α ∈ bdryOmega φ h) (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hball : Metric.closedBall (gridPt h α) h ⊆ U)
    (hseg : segment ℝ (gridPt h α) (gridPt h (α₀ α)) ⊆ U)
    (hM : ∀ y ∈ Metric.closedBall (gridPt h α) h ∪ segment ℝ (gridPt h α) (gridPt h (α₀ α)),
      ‖gradient φ y‖ ≤ M₁) :
    |φ (gridPt h (α₀ α))| ≤ M₁ * (C₀ + 1) * h := by
  obtain ⟨δ, hδ, hδin⟩ := ((mem_bdryOmega_iff φ h).mp hα).2
  have hseg₁ : segment ℝ (gridPt h α) (gridPt h (α + δ)) ⊆ Metric.closedBall (gridPt h α) h :=
    (convex_closedBall _ h).segment_subset (Metric.mem_closedBall_self hh.le)
      (by rw [Metric.mem_closedBall, dist_eq_norm, norm_gridPt_add_unitDir_sub hδ, abs_of_pos hh])
  exact abs_phi_coupled_le hh hα hδ hδin hdist
    (fun y hy ↦ ⟨(hφ.contDiffAt (hU.mem_nhds (hball (hseg₁ hy)))).differentiableAt one_ne_zero,
      hM y (Or.inl (hseg₁ hy))⟩)
    (fun y hy ↦ ⟨(hφ.contDiffAt (hU.mem_nhds (hseg hy))).differentiableAt one_ne_zero,
      hM y (Or.inr hy)⟩)

end LevelSetBounds

/-! ### 3. Hadamard Quotient Regularity for `F = continuousNeumannResidual φ u g` -/

section HadamardQuotient

private lemma contDiffOn_gradient_of_three {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) :
    ContDiffOn ℝ 2 (gradient f) U :=
  hU.contDiffOn_iff.mpr fun _ hx ↦ (hf.contDiffAt (hU.mem_nhds hx)).gradient_right (by norm_num)

/-- $C^2$ regularity of `continuousNeumannResidual φ u g` assuming `∇ φ x ≠ 0` on `U`. -/
theorem contDiffOn_continuousNeumannResidual
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    (hg : ContDiffOn ℝ 2 g U) (hgrad : ∀ x ∈ U, gradient φ x ≠ 0) :
    ContDiffOn ℝ 2 (continuousNeumannResidual φ u g) U := by
  rw [continuousNeumannResidual_def]
  exact ((contDiffOn_gradient_of_three hU hu).inner ℝ (contDiffOn_gradient_of_three hU hφ)).sub
    (hg.mul ((contDiffOn_gradient_of_three hU hφ).norm ℝ hgrad))

/-- $C^2$ regularity of the homogeneous continuous Neumann residual (`g = 0`). -/
theorem contDiffOn_continuousNeumannResidual_zero_rhs
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U) :
    ContDiffOn ℝ 2 (continuousNeumannResidual φ u 0) U := by
  rw [funext (continuousNeumannResidual_zero_rhs φ u)]
  exact (contDiffOn_gradient_of_three hU hu).inner ℝ (contDiffOn_gradient_of_three hU hφ)

private lemma lipschitzOnWith_sub_real {E : Type*} [PseudoMetricSpace E] {Lf Lg : ℝ≥0}
    {f g : E → ℝ} {t : Set E} (hf : LipschitzOnWith Lf f t) (hg : LipschitzOnWith Lg g t) :
    LipschitzOnWith (Lf + Lg) (fun x ↦ f x - g x) t := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  have hfxy := hf.dist_le_mul x hx y hy; have hgxy := hg.dist_le_mul x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add] at hfxy hgxy ⊢
  calc |(f x - g x) - (f y - g y)| = |(f x - f y) - (g x - g y)| := by congr 1; ring
    _ ≤ |f x - f y| + |g x - g y| := abs_sub _ _
    _ ≤ ((Lf : ℝ) + Lg) * dist x y := by nlinarith

private lemma lipschitzOnWith_mul_real {E : Type*} [PseudoMetricSpace E] {Lf Lg Mf Mg : ℝ≥0}
    {f g : E → ℝ} {t : Set E} (hf : LipschitzOnWith Lf f t) (hg : LipschitzOnWith Lg g t)
    (hMf : ∀ x ∈ t, |f x| ≤ Mf) (hMg : ∀ x ∈ t, |g x| ≤ Mg) :
    LipschitzOnWith (Lf * Mg + Mf * Lg) (fun x ↦ f x * g x) t := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  have hfxy := hf.dist_le_mul x hx y hy; have hgxy := hg.dist_le_mul x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul] at hfxy hgxy ⊢
  calc |f x * g x - f y * g y| = |(f x - f y) * g x + f y * (g x - g y)| := by congr 1; ring
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa only [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ (Lf * dist x y) * Mg + Mf * (Lg * dist x y) := by
        gcongr
        · exact hMg x hx
        · exact hMf y hy
    _ = ((Lf : ℝ) * Mg + Mf * Lg) * dist x y := by ring

private lemma exists_lip_bd_contDiffAt_real {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 1 f x) :
    ∃ L M : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith L f t ∧ ∀ y ∈ t, |f y| ≤ M := by
  obtain ⟨L, t₀, ht₀, hL⟩ := hf.exists_lipschitzOnWith
  refine ⟨L, ⟨|f x| + 1, by positivity⟩, t₀ ∩ f ⁻¹' Metric.ball (f x) 1,
    inter_mem ht₀ (hf.continuousAt (Metric.ball_mem_nhds _ one_pos)),
    hL.mono Set.inter_subset_left, fun y hy ↦ ?_⟩
  have hy1 : |f y - f x| < 1 := by simpa [Real.dist_eq] using hy.2
  calc |f y| = |(f y - f x) + f x| := by congr 1; ring
    _ ≤ |f y - f x| + |f x| := abs_add_le _ _
    _ ≤ |f x| + 1 := by linarith

private lemma locallyLipschitzOn_quotient_of_ne_zero
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    (hg : ContDiffOn ℝ 2 g U) :
    LocallyLipschitzOn {x ∈ U | φ x ≠ 0}
      (Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g)) := by
  let V₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ U | φ x ≠ 0}
  have hV₂_open : IsOpen V₂ := isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.inter_mem
    (hU.mem_nhds hx.1) ((hφ.continuousOn.continuousAt (hU.mem_nhds hx.1)).eventually_ne hx.2)
  intro x hx
  have hU_x := hU.mem_nhds hx.1
  have hgφ_cd : ContDiffAt ℝ 1 (gradient φ) x :=
    ((hφ.contDiffAt hU_x).gradient_right (m := 2) (by norm_num)).of_le (by norm_num)
  have hgu_cd : ContDiffAt ℝ 1 (gradient u) x :=
    ((hu.contDiffAt hU_x).gradient_right (m := 2) (by norm_num)).of_le (by norm_num)
  obtain ⟨L₁, M₁, t₁, ht₁, hL₁, hM₁⟩ :=
    exists_lip_bd_contDiffAt_real (((hφ.contDiffAt hU_x).of_le (by norm_num)).inv hx.2)
  obtain ⟨L₂, M₂, t₂, ht₂, hL₂, hM₂⟩ := exists_lip_bd_contDiffAt_real (hgu_cd.inner ℝ hgφ_cd)
  obtain ⟨L₃, M₃, t₃, ht₃, hL₃, hM₃⟩ :=
    exists_lip_bd_contDiffAt_real ((hg.contDiffAt hU_x).of_le (by norm_num))
  obtain ⟨L₄, t₄, ht₄, hL₄⟩ := hgφ_cd.exists_lipschitzOnWith
  let M₄ : ℝ≥0 := ⟨‖gradient φ x‖ + 1, by positivity⟩
  let t₅ := (gradient φ) ⁻¹' Metric.ball (gradient φ x) 1
  let t := t₁ ∩ t₂ ∩ t₃ ∩ t₄ ∩ t₅ ∩ V₂
  have ht_nhds : t ∈ 𝓝[V₂] x := nhdsWithin_le_nhds (inter_mem (inter_mem (inter_mem
    (inter_mem (inter_mem ht₁ ht₂) ht₃) ht₄)
    (hgφ_cd.continuousAt (Metric.ball_mem_nhds _ one_pos))) (hV₂_open.mem_nhds hx))
  have hL_norm : LipschitzOnWith L₄ (fun y ↦ ‖gradient φ y‖) t :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ by
      have hbd := hL₄.dist_le_mul y hy.1.1.2 z hz.1.1.2
      simp only [dist_eq_norm, Real.norm_eq_abs] at hbd ⊢
      exact (abs_norm_sub_norm_le _ _).trans hbd
  have hM₄ : ∀ y ∈ t, |‖gradient φ y‖| ≤ (M₄ : ℝ) := fun y hy ↦ by
    have hy1 : dist (gradient φ y) (gradient φ x) < 1 := hy.1.2
    rw [dist_eq_norm] at hy1
    rw [abs_norm]
    calc ‖gradient φ y‖ = ‖(gradient φ y - gradient φ x) + gradient φ x‖ := by congr 1; abel
      _ ≤ ‖gradient φ y - gradient φ x‖ + ‖gradient φ x‖ := norm_add_le _ _
      _ ≤ ‖gradient φ x‖ + 1 := by linarith
      _ = (M₄ : ℝ) := rfl
  have hL_F : LipschitzOnWith (L₂ + (L₃ * M₄ + M₃ * L₄)) (continuousNeumannResidual φ u g) t := by
    rw [funext (continuousNeumannResidual_apply φ u g)]
    exact lipschitzOnWith_sub_real (hL₂.mono (s := t) fun _ hy ↦ hy.1.1.1.1.2)
      (lipschitzOnWith_mul_real (hL₃.mono (s := t) fun _ hy ↦ hy.1.1.1.2) hL_norm
        (fun _ hy ↦ hM₃ _ hy.1.1.1.2) hM₄)
  have hM_F : ∀ y ∈ t, |continuousNeumannResidual φ u g y| ≤ (M₂ + M₃ * M₄ : ℝ≥0) := fun y hy ↦ by
    rw [continuousNeumannResidual_apply]
    calc |⟪gradient u y, gradient φ y⟫_ℝ - g y * ‖gradient φ y‖|
        ≤ |⟪gradient u y, gradient φ y⟫_ℝ| + |g y * ‖gradient φ y‖| := abs_sub _ _
      _ = |⟪gradient u y, gradient φ y⟫_ℝ| + |g y| * |‖gradient φ y‖| := by rw [abs_mul]
      _ ≤ (M₂ : ℝ) + (M₃ : ℝ) * (M₄ : ℝ) := add_le_add (hM₂ y hy.1.1.1.1.2)
          (mul_le_mul (hM₃ y hy.1.1.1.2) (hM₄ y hy) (abs_nonneg _) M₃.coe_nonneg)
      _ = ((M₂ + M₃ * M₄ : ℝ≥0) : ℝ) := by push_cast; ring
  have hL_quot := lipschitzOnWith_mul_real (hL₁.mono (s := t) fun _ hy ↦ hy.1.1.1.1.1) hL_F
    (fun _ hy ↦ hM₁ _ hy.1.1.1.1.1) hM_F
  refine ⟨L₁ * (M₂ + M₃ * M₄) + M₁ * (L₂ + (L₃ * M₄ + M₃ * L₄)), t, ht_nhds, fun y hy z hz ↦ ?_⟩
  rw [Analysis.levelSetQuotient_of_ne_zero _ hy.2.2,
    Analysis.levelSetQuotient_of_ne_zero _ hz.2.2, smul_eq_mul, smul_eq_mul]
  exact hL_quot hy hz

/-- Global Hadamard factorization and compact Lipschitz regularity of
`p = Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g)` for general `g`. -/
theorem exists_lipschitz_continuousNeumannResidual_quotient
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0) :
    let p := Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g)
    (∀ x ∈ U, φ x * p x = continuousNeumannResidual φ u g x) ∧
      ∃ L_p : ℝ, 0 ≤ L_p ∧ ∀ x ∈ K, ∀ y ∈ K, |p x - p y| ≤ L_p * ‖x - y‖ := by
  dsimp only
  let p := Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g)
  refine ⟨fun x hx ↦ Analysis.mul_levelSetQuotient_eq (hNeumann x hx), ?_⟩
  let V₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ U | gradient φ x ≠ 0}
  let V₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ U | φ x ≠ 0}
  have hV₁_open : IsOpen V₁ := isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.inter_mem
    (hU.mem_nhds hx.1) (((contDiffOn_gradient_of_three hU hφ).continuousOn.continuousAt
      (hU.mem_nhds hx.1)).eventually_ne hx.2)
  have hV₂_open : IsOpen V₂ := isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.inter_mem
    (hU.mem_nhds hx.1) ((hφ.continuousOn.continuousAt (hU.mem_nhds hx.1)).eventually_ne hx.2)
  have hV₁U : V₁ ⊆ U := fun _ hx ↦ hx.1
  have hp_V₁ : LocallyLipschitzOn V₁ p := Analysis.locallyLipschitzOn_levelSetQuotient hV₁_open
    ((hφ.mono hV₁U).of_le (by norm_num))
    (contDiffOn_continuousNeumannResidual hV₁_open (hφ.mono hV₁U) (hu.mono hV₁U) (hg.mono hV₁U)
      fun _ hx ↦ hx.2)
    (fun x hx ↦ hgrad x hx.1) (fun x hx ↦ hNeumann x hx.1)
  have hp_V₂ := locallyLipschitzOn_quotient_of_ne_zero hU hφ hu hg
  have hp_K : LocallyLipschitzOn K p := fun x hxK ↦ by
    have hxU := hKU hxK
    by_cases hx0 : φ x = 0
    · have hxg : gradient φ x ≠ 0 := by
        rw [ne_eq, TauCeti.gradient_eq_zero_iff]; exact hgrad x hxU hx0
      obtain ⟨L, t, ht, hLt⟩ := hp_V₁ ⟨hxU, hxg⟩
      rw [hV₁_open.nhdsWithin_eq ⟨hxU, hxg⟩] at ht
      exact ⟨L, t, nhdsWithin_le_nhds ht, hLt⟩
    · obtain ⟨L, t, ht, hLt⟩ := hp_V₂ ⟨hxU, hx0⟩
      rw [hV₂_open.nhdsWithin_eq ⟨hxU, hx0⟩] at ht
      exact ⟨L, t, nhdsWithin_le_nhds ht, hLt⟩
  obtain ⟨L, hL⟩ := hp_K.exists_lipschitzOnWith_of_compact hK
  refine ⟨L, L.coe_nonneg, fun x hx y hy ↦ ?_⟩
  simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using hL.dist_le_mul x hx y hy

/-- Homogeneous (`g = 0`) specialization of
`exists_lipschitz_continuousNeumannResidual_quotient`. -/
theorem exists_lipschitz_continuousNeumannResidual_quotient_zero_rhs
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u 0 x = 0)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0) :
    let p := Analysis.levelSetQuotient φ (continuousNeumannResidual φ u 0)
    (∀ x ∈ U, φ x * p x = continuousNeumannResidual φ u 0 x) ∧
      ∃ L_p : ℝ, 0 ≤ L_p ∧ ∀ x ∈ K, ∀ y ∈ K, |p x - p y| ≤ L_p * ‖x - y‖ :=
  exists_lipschitz_continuousNeumannResidual_quotient hU hK hKU hφ hu contDiffOn_const
    hNeumann hgrad

end HadamardQuotient

/-! ### 4. Discrete Gradient and Discrete Neumann Residual Error Bounds -/

section DiscreteGradBounds

private lemma norm_fderiv_fderiv_le_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : E → ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ w) y‖ ≤ ‖iteratedFDeriv ℝ 2 w y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg v)) fun u ↦ ?_
  have h2 : fderiv ℝ (fderiv ℝ w) y v u = iteratedFDeriv ℝ 2 w y (![v, u] : Fin 2 → E) := by
    simp [iteratedFDeriv_two_apply]
  rw [h2]
  have hop := (iteratedFDeriv ℝ 2 w y).le_opNorm (![v, u] : Fin 2 → E)
  simpa [Fin.prod_univ_two, mul_assoc] using hop

private lemma norm_gradient_sub_gradient_le_of_segment
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U) {x y : EuclideanSpace ℝ (Fin 2)} {M₂ : ℝ}
    (hseg : segment ℝ x y ⊆ U) (hM₂ : ∀ z ∈ segment ℝ x y, ‖iteratedFDeriv ℝ 2 w z‖ ≤ M₂) :
    ‖gradient w y - gradient w x‖ ≤ M₂ * ‖y - x‖ := by
  have hmvt : ‖fderiv ℝ w y - fderiv ℝ w x‖ ≤ M₂ * ‖y - x‖ :=
    (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz ↦ ((hw.contDiffAt (hU.mem_nhds (hseg hz))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun z hz ↦ (norm_fderiv_fderiv_le_iteratedFDeriv_two w z).trans (hM₂ z hz))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hnorm_eq : ‖gradient w y - gradient w x‖ = ‖fderiv ℝ w y - fderiv ℝ w x‖ := by
    rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map, map_sub,
      toDual_gradient, toDual_gradient]
  rwa [hnorm_eq]

private lemma abs_discretePartial_sub_gradient_le_of_mem_omegaIn
    {φ w : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    {h M₃ : ℝ} {k : Fin 2} {α : Fin 2 → ℤ} (hh : 0 < h) (hα : α ∈ omegaIn φ h)
    (hball : Metric.closedBall (gridPt h α) h ⊆ U)
    (hM₃ : ∀ y ∈ Metric.closedBall (gridPt h α) h, ‖iteratedFDeriv ℝ 3 w y‖ ≤ M₃) :
    |discretePartial (omegaH φ h) α₀ h k (w ∘ gridPt h) α - gradient w (gridPt h α) k| ≤
      (M₃ / 6) * h ^ 2 := by
  rw [discretePartial_comp_gridPt_centered w (mem_omegaH_add_unitDir_of_mem_omegaIn φ h hα k)
    (mem_omegaH_sub_unitDir_of_mem_omegaIn φ h hα k)]
  have hseg := segment_centered_subset_closedBall k (gridPt h α) hh le_rfl
  exact NumericalAnalysis.abs_dirCenteredFirstDiff_sub_gradient_le_of_contDiffOn k hU hw hh
    (hseg.trans hball) (fun y hy ↦ hM₃ y (hseg hy))

/-- Coordinate-wise $O(h^2)$ truncation error for `discretePartial` at a non-isolated node. -/
theorem abs_discretePartial_sub_gradient_le_of_not_isolated
    {φ w : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U) {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h M₃ : ℝ} {k : Fin 2} {α : Fin 2 → ℤ} (hh : 0 < h)
    (hNotIso : ¬ IsBoundaryIsolatedDir (omegaH φ h) k α)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hM₃ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h), ‖iteratedFDeriv ℝ 3 w y‖ ≤ M₃) :
    |discretePartial (omegaH φ h) α₀ h k (w ∘ gridPt h) α - gradient w (gridPt h α) k| ≤
      (M₃ / 3) * h ^ 2 := by
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ _ (Metric.mem_closedBall_self (by linarith)))
  rcases discretePartial_cases (omegaH φ h) k α with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_comp_gridPt_centered w hp hm]
    have hseg := segment_centered_subset_closedBall k (gridPt h α) hh (by linarith : h ≤ 2 * h)
    exact (NumericalAnalysis.abs_dirCenteredFirstDiff_sub_gradient_le_of_contDiffOn k hU hw hh
      (hseg.trans hball) (fun y hy ↦ hM₃ y (hseg hy))).trans (by nlinarith [sq_nonneg h])
  · rw [discretePartial_comp_gridPt_forward w hp hp2 hm]
    have hseg : segment ℝ (gridPt h α) (gridPt h α + (2 * h) • EuclideanSpace.single k 1) ⊆
        Metric.closedBall (gridPt h α) (2 * h) := by
      simpa [abs_of_pos (by linarith : 0 < 2 * h)] using
        segment_step_subset_closedBall k (gridPt h α) (s := 2 * h) (abs_nonneg _)
    exact NumericalAnalysis.abs_dirForwardSecondOrderDiff_sub_gradient_le_of_contDiffOn k hU hw
      hh.ne' (hseg.trans hball) (fun y hy ↦ hM₃ y (hseg hy))
  · rw [discretePartial_comp_gridPt_backward w hm hm2 hp]
    have hseg : segment ℝ (gridPt h α) (gridPt h α - (2 * h) • EuclideanSpace.single k 1) ⊆
        Metric.closedBall (gridPt h α) (2 * h) := by
      simpa [sub_eq_add_neg, neg_smul, abs_neg, abs_of_pos (by linarith : 0 < 2 * h)] using
        segment_step_subset_closedBall k (gridPt h α) (s := -(2 * h)) (abs_nonneg _)
    exact NumericalAnalysis.abs_dirBackwardSecondOrderDiff_sub_gradient_le_of_contDiffOn k hU hw
      hh.ne' (hseg.trans hball) (fun y hy ↦ hM₃ y (hseg hy))
  · exact absurd hIso hNotIso

private lemma norm_euclideanTwo_le_of_coord_le {v : EuclideanSpace ℝ (Fin 2)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ k : Fin 2, |v k| ≤ B) : ‖v‖ ≤ Real.sqrt 2 * B := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin 2, ‖v k‖ ^ 2) ≤ 2 * B ^ 2 := by
    calc (∑ k : Fin 2, ‖v k‖ ^ 2)
        ≤ ∑ _k : Fin 2, B ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
      _ = 2 * B ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin 2, ‖v k‖ ^ 2) ≤ Real.sqrt (2 * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 2 * B := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hB]

private lemma norm_discreteGrad_sub_gradient_le_of_mem_omegaIn
    {φ w : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    {h M₃ : ℝ} {α : Fin 2 → ℤ} (hh : 0 < h) (hα : α ∈ omegaIn φ h)
    (hball : Metric.closedBall (gridPt h α) h ⊆ U)
    (hM₃ : ∀ y ∈ Metric.closedBall (gridPt h α) h, ‖iteratedFDeriv ℝ 3 w y‖ ≤ M₃) :
    ‖discreteGrad (omegaH φ h) α₀ h (w ∘ gridPt h) α - gradient w (gridPt h α)‖ ≤
      (Real.sqrt 2 * M₃ / 6) * h ^ 2 := by
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ _ (Metric.mem_closedBall_self hh.le))
  refine (norm_euclideanTwo_le_of_coord_le (B := (M₃ / 6) * h ^ 2) (by positivity) fun k ↦ ?_
    ).trans_eq (by ring)
  rw [PiLp.sub_apply, discreteGrad_apply]
  exact abs_discretePartial_sub_gradient_le_of_mem_omegaIn hU hw α₀ hh hα hball hM₃

/-- Euclidean $O(h^2)$ discrete gradient error bound at any non-boundary-isolated node `α`. -/
theorem norm_discreteGrad_sub_gradient_le_of_not_isolated
    {φ w : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U) {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h M₃ : ℝ} {α : Fin 2 → ℤ} (hh : 0 < h) (hNotIso : ¬ IsBoundaryIsolated (omegaH φ h) α)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hM₃ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h), ‖iteratedFDeriv ℝ 3 w y‖ ≤ M₃) :
    ‖discreteGrad (omegaH φ h) α₀ h (w ∘ gridPt h) α - gradient w (gridPt h α)‖ ≤
      (Real.sqrt 2 * M₃ / 3) * h ^ 2 := by
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ _ (Metric.mem_closedBall_self (by linarith)))
  refine (norm_euclideanTwo_le_of_coord_le (B := (M₃ / 3) * h ^ 2) (by positivity) fun k ↦ ?_
    ).trans_eq (by ring)
  rw [PiLp.sub_apply, discreteGrad_apply]
  exact abs_discretePartial_sub_gradient_le_of_not_isolated (α₀ := α₀) hU hw hh
    (fun hk ↦ hNotIso ((isBoundaryIsolated_iff _ _).mpr ⟨k, hk⟩)) hball hM₃

/-- Euclidean $O(h)$ discrete gradient error bound at a general (possibly isolated) node `α`. -/
theorem norm_discreteGrad_sub_gradient_le_of_isolated
    {φ w : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U) {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h C₀ M₂ M₃ : ℝ} {α : Fin 2 → ℤ} (hh : 0 < h)
    (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hball₀ : Metric.closedBall (gridPt h (α₀ α)) h ⊆ U)
    (hseg : segment ℝ (gridPt h α) (gridPt h (α₀ α)) ⊆ U)
    (hM₂ : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖iteratedFDeriv ℝ 2 w y‖ ≤ M₂)
    (hM₃ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 w y‖ ≤ M₃) :
    ‖discreteGrad (omegaH φ h) α₀ h (w ∘ gridPt h) α - gradient w (gridPt h α)‖ ≤
      Real.sqrt 2 * ((M₃ / 3) * h ^ 2 + M₂ * C₀ * h) := by
  have hM₃_nn : 0 ≤ M₃ :=
    (norm_nonneg _).trans (hM₃ _ (Or.inl (Metric.mem_closedBall_self (by linarith))))
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ (left_mem_segment ℝ _ _))
  have hC₀_nn : 0 ≤ C₀ := by
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos hlt hh, norm_nonneg (gridPt h α - gridPt h (α₀ α))]
  refine norm_euclideanTwo_le_of_coord_le (by positivity) fun k ↦ ?_
  rw [PiLp.sub_apply, discreteGrad_apply]
  classical
  by_cases hIso : IsBoundaryIsolatedDir (omegaH φ h) k α
  · rw [discretePartial_comp_gridPt_isolated w hIso]
    have hseg_k := segment_centered_subset_closedBall k (gridPt h (α₀ α)) hh le_rfl
    have hc := NumericalAnalysis.abs_dirCenteredFirstDiff_sub_gradient_le_of_contDiffOn
      (M₃ := M₃) k hU hw hh (hseg_k.trans hball₀) (fun y hy ↦ hM₃ y (Or.inr (hseg_k hy)))
    have herr₁ : |NumericalAnalysis.dirCenteredFirstDiff k h w (gridPt h (α₀ α)) -
        gradient w (gridPt h (α₀ α)) k| ≤ (M₃ / 3) * h ^ 2 :=
      hc.trans (by nlinarith [sq_nonneg h])
    have herr₂_vec : ‖gradient w (gridPt h (α₀ α)) - gradient w (gridPt h α)‖ ≤ M₂ * C₀ * h :=
      calc ‖gradient w (gridPt h (α₀ α)) - gradient w (gridPt h α)‖
          ≤ M₂ * ‖gridPt h (α₀ α) - gridPt h α‖ :=
            norm_gradient_sub_gradient_le_of_segment hU hw hseg hM₂
        _ = M₂ * ‖gridPt h α - gridPt h (α₀ α)‖ := by rw [norm_sub_rev]
        _ ≤ M₂ * (C₀ * h) := mul_le_mul_of_nonneg_left hdist hM₂_nn
        _ = M₂ * C₀ * h := by ring
    have herr₂ : |gradient w (gridPt h (α₀ α)) k - gradient w (gridPt h α) k| ≤ M₂ * C₀ * h := by
      have hk := PiLp.norm_apply_le (gradient w (gridPt h (α₀ α)) - gradient w (gridPt h α)) k
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hk
      exact hk.trans herr₂_vec
    rw [show NumericalAnalysis.dirCenteredFirstDiff k h w (gridPt h (α₀ α)) -
          gradient w (gridPt h α) k =
        (NumericalAnalysis.dirCenteredFirstDiff k h w (gridPt h (α₀ α)) -
          gradient w (gridPt h (α₀ α)) k) +
        (gradient w (gridPt h (α₀ α)) k - gradient w (gridPt h α) k) by ring]
    exact (abs_add_le _ _).trans (add_le_add herr₁ herr₂)
  · exact (abs_discretePartial_sub_gradient_le_of_not_isolated (α₀ := α₀) hU hw hh hIso hball
      (fun y hy ↦ hM₃ y (Or.inl hy))).trans (le_add_of_nonneg_right (by positivity))

/-- Algebraic error decomposition for the discrete Neumann residual `F_{h,β} - F(x_β)`. -/
theorem abs_discreteNeumannResidual_sub_le
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h : ℝ} {β : Fin 2 → ℤ} {δu δφ M₁φ M₁u M₀g : ℝ}
    (hδu : ‖discreteGrad (omegaH φ h) α₀ h (u ∘ gridPt h) β - gradient u (gridPt h β)‖ ≤ δu)
    (hδφ : ‖discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) β - gradient φ (gridPt h β)‖ ≤ δφ)
    (hM₁φ : ‖gradient φ (gridPt h β)‖ ≤ M₁φ) (hM₁u : ‖gradient u (gridPt h β)‖ ≤ M₁u)
    (hM₀g : |g (gridPt h β)| ≤ M₀g) :
    |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) β -
        continuousNeumannResidual φ u g (gridPt h β)| ≤ δu * (M₁φ + δφ) + (M₁u + M₀g) * δφ := by
  let du := discreteGrad (omegaH φ h) α₀ h (u ∘ gridPt h) β
  let dφ := discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) β
  let gu := gradient u (gridPt h β); let gφ := gradient φ (gridPt h β)
  have hδu_nn : 0 ≤ δu := (norm_nonneg _).trans hδu
  have hδφ_nn : 0 ≤ δφ := (norm_nonneg _).trans hδφ
  have hM₁u_nn : 0 ≤ M₁u := (norm_nonneg _).trans hM₁u
  have hM₀g_nn : 0 ≤ M₀g := (abs_nonneg _).trans hM₀g
  have hdφ_norm : ‖dφ‖ ≤ M₁φ + δφ := by
    calc ‖dφ‖ = ‖(dφ - gφ) + gφ‖ := by congr 1; abel
      _ ≤ ‖dφ - gφ‖ + ‖gφ‖ := norm_add_le _ _
      _ ≤ M₁φ + δφ := by linarith
  have hsplit : discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) β -
      continuousNeumannResidual φ u g (gridPt h β) =
      (⟪du - gu, dφ⟫_ℝ + ⟪gu, dφ - gφ⟫_ℝ) - g (gridPt h β) * (‖dφ‖ - ‖gφ‖) := by
    rw [discreteNeumannResidual_apply, discreteBoundaryData_apply,
      continuousNeumannResidual_apply, inner_sub_left, inner_sub_right]
    change (⟪du, dφ⟫_ℝ - g (gridPt h β) * ‖dφ‖) - (⟪gu, gφ⟫_ℝ - g (gridPt h β) * ‖gφ‖) =
      ((⟪du, dφ⟫_ℝ - ⟪gu, dφ⟫_ℝ) + (⟪gu, dφ⟫_ℝ - ⟪gu, gφ⟫_ℝ)) - g (gridPt h β) * (‖dφ‖ - ‖gφ‖)
    ring
  rw [hsplit]
  have h1 := (abs_real_inner_le_norm (du - gu) dφ).trans
    (mul_le_mul hδu hdφ_norm (norm_nonneg _) hδu_nn)
  have h2 := (abs_real_inner_le_norm gu (dφ - gφ)).trans
    (mul_le_mul hM₁u hδφ (norm_nonneg _) hM₁u_nn)
  have h3 : |g (gridPt h β) * (‖dφ‖ - ‖gφ‖)| ≤ M₀g * δφ := by
    rw [abs_mul]; exact mul_le_mul hM₀g ((abs_norm_sub_norm_le dφ gφ).trans hδφ)
      (abs_nonneg _) hM₀g_nn
  exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)))

private lemma abs_discreteNeumannResidual_sub_le_of_mem_omegaIn
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) {h M₁φ M₁u M₃φ M₃u M₀g : ℝ} {β : Fin 2 → ℤ}
    (hh : 0 < h) (hβ : β ∈ omegaIn φ h) (hball : Metric.closedBall (gridPt h β) h ⊆ U)
    (hM₁φ : ‖gradient φ (gridPt h β)‖ ≤ M₁φ) (hM₁u : ‖gradient u (gridPt h β)‖ ≤ M₁u)
    (hM₀g : |g (gridPt h β)| ≤ M₀g)
    (hM₃φ : ∀ y ∈ Metric.closedBall (gridPt h β) h, ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M₃φ)
    (hM₃u : ∀ y ∈ Metric.closedBall (gridPt h β) h, ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃u) :
    |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) β -
        continuousNeumannResidual φ u g (gridPt h β)| ≤
      (Real.sqrt 2 / 6) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 2 +
        (1 / 18 : ℝ) * M₃u * M₃φ * h ^ 4 := by
  have hres := abs_discreteNeumannResidual_sub_le
    (norm_discreteGrad_sub_gradient_le_of_mem_omegaIn hU hu α₀ hh hβ hball hM₃u)
    (norm_discreteGrad_sub_gradient_le_of_mem_omegaIn hU hφ α₀ hh hβ hball hM₃φ) hM₁φ hM₁u hM₀g
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine hres.trans_eq ?_
  calc (Real.sqrt 2 * M₃u / 6) * h ^ 2 * (M₁φ + (Real.sqrt 2 * M₃φ / 6) * h ^ 2) +
        (M₁u + M₀g) * ((Real.sqrt 2 * M₃φ / 6) * h ^ 2)
      = (Real.sqrt 2 / 6) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 2 +
          ((Real.sqrt 2 * Real.sqrt 2) / 36) * M₃u * M₃φ * h ^ 4 := by ring
    _ = _ := by rw [hsq2]; norm_num

/-- Explicit $O(h^2)$ discrete Neumann residual bound at any non-boundary-isolated node `α`. -/
theorem abs_discreteNeumannResidual_sub_le_of_not_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h M₁φ M₁u M₃φ M₃u M₀g : ℝ} {α : Fin 2 → ℤ}
    (hh : 0 < h) (hNotIso : ¬ IsBoundaryIsolated (omegaH φ h) α)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hM₁φ : ‖gradient φ (gridPt h α)‖ ≤ M₁φ) (hM₁u : ‖gradient u (gridPt h α)‖ ≤ M₁u)
    (hM₀g : |g (gridPt h α)| ≤ M₀g)
    (hM₃φ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h), ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M₃φ)
    (hM₃u : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h), ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃u) :
    |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) α -
        continuousNeumannResidual φ u g (gridPt h α)| ≤
      (Real.sqrt 2 / 3) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 2 +
        (2 / 9 : ℝ) * M₃u * M₃φ * h ^ 4 := by
  have hres := abs_discreteNeumannResidual_sub_le
    (norm_discreteGrad_sub_gradient_le_of_not_isolated (α₀ := α₀) hU hu hh hNotIso hball hM₃u)
    (norm_discreteGrad_sub_gradient_le_of_not_isolated (α₀ := α₀) hU hφ hh hNotIso hball hM₃φ)
    hM₁φ hM₁u hM₀g
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine hres.trans_eq ?_
  calc (Real.sqrt 2 * M₃u / 3) * h ^ 2 * (M₁φ + (Real.sqrt 2 * M₃φ / 3) * h ^ 2) +
        (M₁u + M₀g) * ((Real.sqrt 2 * M₃φ / 3) * h ^ 2)
      = (Real.sqrt 2 / 3) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 2 +
          ((Real.sqrt 2 * Real.sqrt 2) / 9) * M₃u * M₃φ * h ^ 4 := by ring
    _ = _ := by rw [hsq2]

/-- Explicit $O(h)$ discrete Neumann residual bound at a general (possibly isolated) node `α`. -/
theorem abs_discreteNeumannResidual_sub_le_of_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h C₀ M₁φ M₁u M₂φ M₂u M₃φ M₃u M₀g : ℝ} {α : Fin 2 → ℤ}
    (hh : 0 < h) (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hball₀ : Metric.closedBall (gridPt h (α₀ α)) h ⊆ U)
    (hseg : segment ℝ (gridPt h α) (gridPt h (α₀ α)) ⊆ U)
    (hM₁φ : ‖gradient φ (gridPt h α)‖ ≤ M₁φ) (hM₁u : ‖gradient u (gridPt h α)‖ ≤ M₁u)
    (hM₀g : |g (gridPt h α)| ≤ M₀g)
    (hM₂φ : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M₂φ)
    (hM₂u : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖iteratedFDeriv ℝ 2 u y‖ ≤ M₂u)
    (hM₃φ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M₃φ)
    (hM₃u : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃u) :
    |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) α -
        continuousNeumannResidual φ u g (gridPt h α)| ≤
      h * (Real.sqrt 2 * ((M₃u / 3) * h + M₂u * C₀) *
          (M₁φ + Real.sqrt 2 * ((M₃φ / 3) * h ^ 2 + M₂φ * C₀ * h)) +
        (M₁u + M₀g) * (Real.sqrt 2 * ((M₃φ / 3) * h + M₂φ * C₀))) :=
  (abs_discreteNeumannResidual_sub_le
    (norm_discreteGrad_sub_gradient_le_of_isolated (φ := φ) hU hu hh hdist hball hball₀ hseg
      hM₂u hM₃u)
    (norm_discreteGrad_sub_gradient_le_of_isolated (φ := φ) hU hφ hh hdist hball hball₀ hseg
      hM₂φ hM₃φ)
    hM₁φ hM₁u hM₀g).trans_eq (by ring)

end DiscreteGradBounds

/-! ### 5. Main Boundary Consistency Theorems ($O(h^3)$ Non-Isolated, $O(h^2)$ Isolated) -/

section BoundaryConsistency

private lemma abs_boundaryEquationResidual_le_of_residual_bounds
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)}
    {h C₀ M₁φ L_p E₀ Eα : ℝ} {α : Fin 2 → ℤ} (hh : 0 < h) (hα : α ∈ bdryOmega φ h)
    (hα₀ : α₀ α ∈ omegaIn φ h) (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hball_h : Metric.closedBall (gridPt h α) h ⊆ U) (hα₀U : gridPt h (α₀ α) ∈ U)
    (hseg : segment ℝ (gridPt h α) (gridPt h (α₀ α)) ⊆ U)
    (hαK : gridPt h α ∈ K) (hα₀K : gridPt h (α₀ α) ∈ K)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    (hLip : ∀ x ∈ K, ∀ y ∈ K,
      |Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g) x -
        Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g) y| ≤ L_p * ‖x - y‖)
    (hM₁φ : ∀ y ∈ Metric.closedBall (gridPt h α) h ∪ segment ℝ (gridPt h α) (gridPt h (α₀ α)),
      ‖gradient φ y‖ ≤ M₁φ)
    (hE₀ : |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) (α₀ α) -
      continuousNeumannResidual φ u g (gridPt h (α₀ α))| ≤ E₀)
    (hEα : |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) α -
      continuousNeumannResidual φ u g (gridPt h α)| ≤ Eα) :
    |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤
      (M₁φ * h) * E₀ + (M₁φ * (C₀ + 1) * h) * Eα + M₁φ ^ 2 * (C₀ + 1) * L_p * C₀ * h ^ 3 := by
  let p := Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g)
  have hF_x := Analysis.mul_levelSetQuotient_eq (f := continuousNeumannResidual φ u g)
    (hNeumann (gridPt h α) (hball_h (Metric.mem_closedBall_self hh.le)))
  have hF_x₀ := Analysis.mul_levelSetQuotient_eq (f := continuousNeumannResidual φ u g)
    (hNeumann (gridPt h (α₀ α)) hα₀U)
  rw [show boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α =
      (φ (gridPt h α) * (discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) (α₀ α) -
          continuousNeumannResidual φ u g (gridPt h (α₀ α))) -
      φ (gridPt h (α₀ α)) * (discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) α -
          continuousNeumannResidual φ u g (gridPt h α))) +
      φ (gridPt h α) * φ (gridPt h (α₀ α)) * (p (gridPt h (α₀ α)) - p (gridPt h α)) by
    rw [boundaryEquationResidual_apply, ← hF_x, ← hF_x₀]; ring]
  have hφ_x := abs_phi_bdryOmega_le_of_contDiffOn hU (hφ.of_le (by norm_num)) hh hα hball_h
    fun y hy ↦ hM₁φ y (Or.inl hy)
  have hφ_x₀ := abs_phi_coupled_le_of_contDiffOn hU (hφ.of_le (by norm_num)) hh hα hdist hball_h
    hseg hM₁φ
  have hM₁φ_nn : 0 ≤ M₁φ :=
    (norm_nonneg _).trans (hM₁φ _ (Or.inl (Metric.mem_closedBall_self hh.le)))
  have hC₀_nn : 0 ≤ C₀ := by
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos hlt hh, norm_nonneg (gridPt h α - gridPt h (α₀ α))]
  have hL_nn : 0 ≤ L_p := by
    by_contra hlt; push Not at hlt
    have hne : gridPt h (α₀ α) ≠ gridPt h α := fun heq ↦ by
      have h1 : φ (gridPt h (α₀ α)) < 0 := (mem_omegaIn_iff φ h).mp hα₀
      have h2 := nonneg_of_mem_bdryOmega φ h hα; rw [heq] at h1; linarith
    have hpos : 0 < ‖gridPt h (α₀ α) - gridPt h α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith [hLip _ hα₀K _ hαK, abs_nonneg (p (gridPt h (α₀ α)) - p (gridPt h α))]
  have hp_diff : |p (gridPt h (α₀ α)) - p (gridPt h α)| ≤ L_p * (C₀ * h) :=
    (hLip _ hα₀K _ hαK).trans (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hdist hL_nn)
  have ht1 : |φ (gridPt h α) *
      (discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) (α₀ α) -
        continuousNeumannResidual φ u g (gridPt h (α₀ α)))| ≤ (M₁φ * h) * E₀ := by
    rw [abs_mul]; exact mul_le_mul hφ_x hE₀ (abs_nonneg _) (by positivity)
  have ht2 : |φ (gridPt h (α₀ α)) *
      (discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) α -
        continuousNeumannResidual φ u g (gridPt h α))| ≤ (M₁φ * (C₀ + 1) * h) * Eα := by
    rw [abs_mul]; exact mul_le_mul hφ_x₀ hEα (abs_nonneg _) (by positivity)
  have ht3 : |φ (gridPt h α) * φ (gridPt h (α₀ α)) * (p (gridPt h (α₀ α)) - p (gridPt h α))| ≤
      (M₁φ * h) * (M₁φ * (C₀ + 1) * h) * (L_p * (C₀ * h)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hφ_x hφ_x₀ (abs_nonneg _) (by positivity)) hp_diff
      (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)

/-- Explicit polynomial $O(h^3)$ boundary consistency bound at a non-isolated node `α ∈ ∂Ω_h`. -/
theorem abs_boundaryEquationResidual_le_of_not_isolated_explicit
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h C₀ M₁φ M₁u M₃φ M₃u M₀g L_p : ℝ} {α : Fin 2 → ℤ}
    (hh : 0 < h) (hα : α ∈ bdryOmega φ h) (hNotIso : ¬ IsBoundaryIsolated (omegaH φ h) α)
    (hα₀ : α₀ α ∈ omegaIn φ h) (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hball₀ : Metric.closedBall (gridPt h (α₀ α)) h ⊆ U)
    (hseg : segment ℝ (gridPt h α) (gridPt h (α₀ α)) ⊆ U)
    (hαK : gridPt h α ∈ K) (hα₀K : gridPt h (α₀ α) ∈ K)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    (hLip : ∀ x ∈ K, ∀ y ∈ K,
      |Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g) x -
        Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g) y| ≤ L_p * ‖x - y‖)
    (hM₁φ : ∀ y ∈ Metric.closedBall (gridPt h α) h ∪ Metric.closedBall (gridPt h (α₀ α)) h ∪
      segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖gradient φ y‖ ≤ M₁φ)
    (hM₁u : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))),
      ‖gradient u y‖ ≤ M₁u)
    (hM₀g : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))), |g y| ≤ M₀g)
    (hM₃φ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M₃φ)
    (hM₃u : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃u) :
    |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤
      (M₁φ * (C₀ + 2) * ((Real.sqrt 2 / 3) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ)) +
          M₁φ ^ 2 * (C₀ + 1) * L_p * C₀) * h ^ 3 +
        M₁φ * (C₀ + 2) * (2 / 9 : ℝ) * M₃u * M₃φ * h ^ 5 := by
  have hball_h : Metric.closedBall (gridPt h α) h ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  have hM₁u_nn : 0 ≤ M₁u := (norm_nonneg _).trans (hM₁u _ (Or.inl rfl))
  have hM₀g_nn : 0 ≤ M₀g := (abs_nonneg _).trans (hM₀g _ (Or.inl rfl))
  have hM₁φ_nn : 0 ≤ M₁φ :=
    (norm_nonneg _).trans (hM₁φ _ (Or.inl (Or.inl (Metric.mem_closedBall_self hh.le))))
  have hM₃φ_nn : 0 ≤ M₃φ :=
    (norm_nonneg _).trans (hM₃φ _ (Or.inl (Metric.mem_closedBall_self (by linarith))))
  have hM₃u_nn : 0 ≤ M₃u :=
    (norm_nonneg _).trans (hM₃u _ (Or.inl (Metric.mem_closedBall_self (by linarith))))
  have hE₀ : |discreteNeumannResidual (omegaH φ h) α₀ h φ g (u ∘ gridPt h) (α₀ α) -
        continuousNeumannResidual φ u g (gridPt h (α₀ α))| ≤
      (Real.sqrt 2 / 3) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 2 +
        (2 / 9 : ℝ) * M₃u * M₃φ * h ^ 4 := by
    refine (abs_discreteNeumannResidual_sub_le_of_mem_omegaIn hU hφ hu α₀ hh hα₀ hball₀
      (hM₁φ _ (Or.inl (Or.inr (Metric.mem_closedBall_self hh.le)))) (hM₁u _ (Or.inr rfl))
      (hM₀g _ (Or.inr rfl)) (fun y hy ↦ hM₃φ y (Or.inr hy))
      (fun y hy ↦ hM₃u y (Or.inr hy))).trans ?_
    have hp1 : 0 ≤ (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 2 := by positivity
    have hp2 : 0 ≤ M₃u * M₃φ * h ^ 4 := by positivity
    nlinarith [Real.sqrt_nonneg 2]
  have hEα := abs_discreteNeumannResidual_sub_le_of_not_isolated (α₀ := α₀) hU hφ hu hh hNotIso
    hball (hM₁φ _ (Or.inl (Or.inl (Metric.mem_closedBall_self hh.le)))) (hM₁u _ (Or.inl rfl))
    (hM₀g _ (Or.inl rfl)) (fun y hy ↦ hM₃φ y (Or.inl hy)) (fun y hy ↦ hM₃u y (Or.inl hy))
  refine (abs_boundaryEquationResidual_le_of_residual_bounds hU hφ hh hα hα₀ hdist hball_h
    (hball₀ (Metric.mem_closedBall_self hh.le)) hseg hαK hα₀K hNeumann hLip
    (fun y hy ↦ hy.elim (fun h1 ↦ hM₁φ y (Or.inl (Or.inl h1))) (fun h2 ↦ hM₁φ y (Or.inr h2)))
    hE₀ hEα).trans_eq (by ring)

/-- Explicit polynomial $O(h^2)$ boundary consistency bound at a general
(possibly isolated) node. -/
theorem abs_boundaryEquationResidual_le_of_isolated_explicit
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 3 φ U) (hu : ContDiffOn ℝ 3 u U)
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h C₀ M₁φ M₁u M₂φ M₂u M₃φ M₃u M₀g L_p : ℝ} {α : Fin 2 → ℤ}
    (hh : 0 < h) (hα : α ∈ bdryOmega φ h) (hα₀ : α₀ α ∈ omegaIn φ h)
    (hdist : ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h)
    (hball : Metric.closedBall (gridPt h α) (2 * h) ⊆ U)
    (hball₀ : Metric.closedBall (gridPt h (α₀ α)) h ⊆ U)
    (hseg : segment ℝ (gridPt h α) (gridPt h (α₀ α)) ⊆ U)
    (hαK : gridPt h α ∈ K) (hα₀K : gridPt h (α₀ α) ∈ K)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    (hLip : ∀ x ∈ K, ∀ y ∈ K,
      |Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g) x -
        Analysis.levelSetQuotient φ (continuousNeumannResidual φ u g) y| ≤ L_p * ‖x - y‖)
    (hM₁φ : ∀ y ∈ Metric.closedBall (gridPt h α) h ∪ Metric.closedBall (gridPt h (α₀ α)) h ∪
      segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖gradient φ y‖ ≤ M₁φ)
    (hM₁u : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))),
      ‖gradient u y‖ ≤ M₁u)
    (hM₀g : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))), |g y| ≤ M₀g)
    (hM₂φ : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M₂φ)
    (hM₂u : ∀ y ∈ segment ℝ (gridPt h α) (gridPt h (α₀ α)), ‖iteratedFDeriv ℝ 2 u y‖ ≤ M₂u)
    (hM₃φ : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M₃φ)
    (hM₃u : ∀ y ∈ Metric.closedBall (gridPt h α) (2 * h) ∪ Metric.closedBall (gridPt h (α₀ α)) h,
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃u) :
    |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤
      M₁φ * (Real.sqrt 2 / 6 * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 3 +
          (1 / 18 : ℝ) * M₃u * M₃φ * h ^ 5) +
        M₁φ * (C₀ + 1) * h ^ 2 *
          (Real.sqrt 2 * ((M₃u / 3) * h + M₂u * C₀) *
              (M₁φ + Real.sqrt 2 * ((M₃φ / 3) * h ^ 2 + M₂φ * C₀ * h)) +
            (M₁u + M₀g) * (Real.sqrt 2 * ((M₃φ / 3) * h + M₂φ * C₀))) +
        M₁φ ^ 2 * (C₀ + 1) * L_p * C₀ * h ^ 3 := by
  have hball_h : Metric.closedBall (gridPt h α) h ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  have hE₀ := abs_discreteNeumannResidual_sub_le_of_mem_omegaIn hU hφ hu α₀ hh hα₀ hball₀
    (hM₁φ _ (Or.inl (Or.inr (Metric.mem_closedBall_self hh.le)))) (hM₁u _ (Or.inr rfl))
    (hM₀g _ (Or.inr rfl)) (fun y hy ↦ hM₃φ y (Or.inr hy)) (fun y hy ↦ hM₃u y (Or.inr hy))
  have hEα := abs_discreteNeumannResidual_sub_le_of_isolated hU hφ hu hh hdist hball hball₀
    hseg (hM₁φ _ (Or.inl (Or.inl (Metric.mem_closedBall_self hh.le)))) (hM₁u _ (Or.inl rfl))
    (hM₀g _ (Or.inl rfl)) hM₂φ hM₂u hM₃φ hM₃u
  refine (abs_boundaryEquationResidual_le_of_residual_bounds hU hφ hh hα hα₀ hdist hball_h
    (hball₀ (Metric.mem_closedBall_self hh.le)) hseg hαK hα₀K hNeumann hLip
    (fun y hy ↦ hy.elim (fun h1 ↦ hM₁φ y (Or.inl (Or.inl h1))) (fun h2 ↦ hM₁φ y (Or.inr h2)))
    hE₀ hEα).trans_eq (by ring)

private lemma stencil_sets_subset_thickening {C₀ δ h : ℝ} {x x₀ : EuclideanSpace ℝ (Fin 2)}
    {K' : Set (EuclideanSpace ℝ (Fin 2))} (hh : 0 < h)
    (hMax : h ≤ δ / (max C₀ 1 + 2)) (hdist : ‖x - x₀‖ ≤ C₀ * h)
    (hball_x : Metric.closedBall x δ ⊆ K') :
    Metric.closedBall x (2 * h) ⊆ K' ∧ Metric.closedBall x₀ h ⊆ K' ∧ segment ℝ x x₀ ⊆ K' := by
  have hpos : (0 : ℝ) < max C₀ 1 + 2 := by positivity
  have hmul : (max C₀ 1 + 2) * h ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hpos).mp hMax
  have h2h : 2 * h ≤ δ := (by nlinarith [le_max_right C₀ 1] : 2 * h ≤ _).trans hmul
  have hC1h : (C₀ + 1) * h ≤ δ := (by nlinarith [le_max_left C₀ 1] : (C₀ + 1) * h ≤ _).trans hmul
  refine ⟨(Metric.closedBall_subset_closedBall h2h).trans hball_x, fun y hy ↦ hball_x ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y - x‖ = ‖(y - x₀) + (x₀ - x)‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x₀ - x‖ := norm_add_le _ _
      _ = ‖y - x₀‖ + ‖x - x₀‖ := by rw [norm_sub_rev x₀ x]
      _ ≤ h + C₀ * h := add_le_add hy hdist
      _ ≤ δ := by linarith
  · refine ((convex_closedBall x δ).segment_subset
      (Metric.mem_closedBall_self (by linarith)) ?_).trans hball_x
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hdist.trans (by nlinarith)

private lemma boundaryEquationResidual_bounds_both
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    (∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ},
      0 < h → h ≤ hMax → α ∈ bdryOmega φ h → ¬ IsBoundaryIsolated (omegaH φ h) α →
      α₀ α ∈ omegaIn φ h → gridPt h α ∈ K → ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h →
      |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤ C * h ^ 3) ∧
    (∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ},
      0 < h → h ≤ hMax → α ∈ bdryOmega φ h → α₀ α ∈ omegaIn φ h → gridPt h α ∈ K →
      ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h →
      |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤ C * h ^ 2) := by
  obtain ⟨δ, hδ, K', hK', _, hK'U, hball_sub⟩ := exists_compact_cthickening_subset_open hU hK hKU
  have hct2 : ∀ {w : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffOn ℝ 3 w U →
      ContinuousOn (iteratedFDeriv ℝ 2 w) K' := fun hw y hy ↦
    ((hw.contDiffAt (hU.mem_nhds (hK'U hy))).continuousAt_iteratedFDeriv
      (by norm_num)).continuousWithinAt
  have hct3 : ∀ {w : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffOn ℝ 3 w U →
      ContinuousOn (iteratedFDeriv ℝ 3 w) K' := fun hw y hy ↦
    ((hw.contDiffAt (hU.mem_nhds (hK'U hy))).continuousAt_iteratedFDeriv
      (by norm_num)).continuousWithinAt
  obtain ⟨c1φ, hc1φ⟩ := hK'.exists_bound_of_continuousOn
    ((contDiffOn_gradient_of_three hU hφ).continuousOn.mono hK'U)
  obtain ⟨c1u, hc1u⟩ := hK'.exists_bound_of_continuousOn
    ((contDiffOn_gradient_of_three hU hu).continuousOn.mono hK'U)
  obtain ⟨c2φ, hc2φ⟩ := hK'.exists_bound_of_continuousOn (hct2 hφ)
  obtain ⟨c2u, hc2u⟩ := hK'.exists_bound_of_continuousOn (hct2 hu)
  obtain ⟨c3φ, hc3φ⟩ := hK'.exists_bound_of_continuousOn (hct3 hφ)
  obtain ⟨c3u, hc3u⟩ := hK'.exists_bound_of_continuousOn (hct3 hu)
  obtain ⟨c0g, hc0g⟩ := hK'.exists_bound_of_continuousOn (hg.continuousOn.mono hK'U)
  set M₁φ := max c1φ 0; set M₁u := max c1u 0; set M₂φ := max c2φ 0; set M₂u := max c2u 0
  set M₃φ := max c3φ 0; set M₃u := max c3u 0; set M₀g := max c0g 0
  have hM₁φ : ∀ y ∈ K', ‖gradient φ y‖ ≤ M₁φ := fun y hy ↦ (hc1φ y hy).trans (le_max_left _ _)
  have hM₁u : ∀ y ∈ K', ‖gradient u y‖ ≤ M₁u := fun y hy ↦ (hc1u y hy).trans (le_max_left _ _)
  have hM₂φ : ∀ y ∈ K', ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M₂φ :=
    fun y hy ↦ (hc2φ y hy).trans (le_max_left _ _)
  have hM₂u : ∀ y ∈ K', ‖iteratedFDeriv ℝ 2 u y‖ ≤ M₂u :=
    fun y hy ↦ (hc2u y hy).trans (le_max_left _ _)
  have hM₃φ : ∀ y ∈ K', ‖iteratedFDeriv ℝ 3 φ y‖ ≤ M₃φ :=
    fun y hy ↦ (hc3φ y hy).trans (le_max_left _ _)
  have hM₃u : ∀ y ∈ K', ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃u :=
    fun y hy ↦ (hc3u y hy).trans (le_max_left _ _)
  have hM₀g : ∀ y ∈ K', |g y| ≤ M₀g := fun y hy ↦ by
    simpa only [Real.norm_eq_abs] using (hc0g y hy).trans (le_max_left _ _)
  obtain ⟨-, L_p, hLp_nn, hLip⟩ :=
    exists_lipschitz_continuousNeumannResidual_quotient hU hK' hK'U hφ hu hg hNeumann hgrad
  set hMax : ℝ := δ / (max C₀ 1 + 2)
  have hhMax : 0 < hMax := div_pos hδ (by positivity)
  set A₃ : ℝ := M₁φ * (C₀ + 2) * ((Real.sqrt 2 / 3) * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ)) +
    M₁φ ^ 2 * (C₀ + 1) * L_p * C₀
  set A₅ : ℝ := M₁φ * (C₀ + 2) * (2 / 9 : ℝ) * M₃u * M₃φ
  set C₂ : ℝ := M₁φ * (Real.sqrt 2 / 6 * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * hMax +
      (1 / 18 : ℝ) * M₃u * M₃φ * hMax ^ 3) +
    M₁φ * (C₀ + 1) * (Real.sqrt 2 * ((M₃u / 3) * hMax + M₂u * C₀) *
        (M₁φ + Real.sqrt 2 * ((M₃φ / 3) * hMax ^ 2 + M₂φ * C₀ * hMax)) +
      (M₁u + M₀g) * (Real.sqrt 2 * ((M₃φ / 3) * hMax + M₂φ * C₀))) +
    M₁φ ^ 2 * (C₀ + 1) * L_p * C₀ * hMax
  have h1φ_nn : 0 ≤ M₁φ := le_max_right _ _; have h1u_nn : 0 ≤ M₁u := le_max_right _ _
  have h2φ_nn : 0 ≤ M₂φ := le_max_right _ _; have h2u_nn : 0 ≤ M₂u := le_max_right _ _
  have h3φ_nn : 0 ≤ M₃φ := le_max_right _ _; have h3u_nn : 0 ≤ M₃u := le_max_right _ _
  have h0g_nn : 0 ≤ M₀g := le_max_right _ _
  refine ⟨⟨hMax, hhMax, A₃ + A₅ * hMax ^ 2, by positivity, ?_⟩,
    ⟨hMax, hhMax, C₂, by positivity, ?_⟩⟩
  · intro h α₀ α hh hhMax' hα hNotIso hα₀ hαK hdist
    obtain ⟨hb1, hb2, hseg⟩ :=
      stencil_sets_subset_thickening hh hhMax' hdist (hball_sub _ hαK)
    have hsub1 := Set.union_subset (Set.union_subset
      ((Metric.closedBall_subset_closedBall (show h ≤ 2 * h by linarith)).trans hb1) hb2) hseg
    have h1u_loc : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))),
        ‖gradient u y‖ ≤ M₁u := fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact hM₁u _ (hb1 (Metric.mem_closedBall_self (by linarith)))
      · exact hM₁u _ (hb2 (Metric.mem_closedBall_self hh.le))
    have h0g_loc : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))),
        |g y| ≤ M₀g := fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact hM₀g _ (hb1 (Metric.mem_closedBall_self (by linarith)))
      · exact hM₀g _ (hb2 (Metric.mem_closedBall_self hh.le))
    have hpoly := abs_boundaryEquationResidual_le_of_not_isolated_explicit hU hφ hu hh hα hNotIso
      hα₀ hdist (hb1.trans hK'U) (hb2.trans hK'U) (hseg.trans hK'U)
      (hb1 (Metric.mem_closedBall_self (by linarith))) (hb2 (Metric.mem_closedBall_self hh.le))
      hNeumann hLip (fun y hy ↦ hM₁φ y (hsub1 hy)) h1u_loc h0g_loc
      (fun y hy ↦ hy.elim (fun h1 ↦ hM₃φ y (hb1 h1)) (fun h2 ↦ hM₃φ y (hb2 h2)))
      (fun y hy ↦ hy.elim (fun h1 ↦ hM₃u y (hb1 h1)) (fun h2 ↦ hM₃u y (hb2 h2)))
    have hh2 : h ^ 2 ≤ hMax ^ 2 := pow_le_pow_left₀ hh.le hhMax' 2
    calc |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤ A₃ * h ^ 3 + A₅ * h ^ 5 := hpoly
      _ = (A₃ + A₅ * h ^ 2) * h ^ 3 := by ring
      _ ≤ (A₃ + A₅ * hMax ^ 2) * h ^ 3 := by gcongr
  · intro h α₀ α hh hhMax' hα hα₀ hαK hdist
    obtain ⟨hb1, hb2, hseg⟩ :=
      stencil_sets_subset_thickening hh hhMax' hdist (hball_sub _ hαK)
    have hsub1 := Set.union_subset (Set.union_subset
      ((Metric.closedBall_subset_closedBall (show h ≤ 2 * h by linarith)).trans hb1) hb2) hseg
    have h1u_loc : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))),
        ‖gradient u y‖ ≤ M₁u := fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact hM₁u _ (hb1 (Metric.mem_closedBall_self (by linarith)))
      · exact hM₁u _ (hb2 (Metric.mem_closedBall_self hh.le))
    have h0g_loc : ∀ y ∈ ({gridPt h α, gridPt h (α₀ α)} : Set (EuclideanSpace ℝ (Fin 2))),
        |g y| ≤ M₀g := fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact hM₀g _ (hb1 (Metric.mem_closedBall_self (by linarith)))
      · exact hM₀g _ (hb2 (Metric.mem_closedBall_self hh.le))
    have hpoly := abs_boundaryEquationResidual_le_of_isolated_explicit hU hφ hu hh hα hα₀ hdist
      (hb1.trans hK'U) (hb2.trans hK'U) (hseg.trans hK'U)
      (hb1 (Metric.mem_closedBall_self (by linarith))) (hb2 (Metric.mem_closedBall_self hh.le))
      hNeumann hLip (fun y hy ↦ hM₁φ y (hsub1 hy)) h1u_loc h0g_loc
      (fun y hy ↦ hM₂φ y (hseg hy)) (fun y hy ↦ hM₂u y (hseg hy))
      (fun y hy ↦ hy.elim (fun h1 ↦ hM₃φ y (hb1 h1)) (fun h2 ↦ hM₃φ y (hb2 h2)))
      (fun y hy ↦ hy.elim (fun h1 ↦ hM₃u y (hb1 h1)) (fun h2 ↦ hM₃u y (hb2 h2)))
    have hh2 : h ^ 2 ≤ hMax ^ 2 := pow_le_pow_left₀ hh.le hhMax' 2
    have hh3 : h ^ 3 ≤ hMax ^ 3 := pow_le_pow_left₀ hh.le hhMax' 3
    have hfac :
        M₁φ * (Real.sqrt 2 / 6 * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h ^ 3 +
            (1 / 18 : ℝ) * M₃u * M₃φ * h ^ 5) +
          M₁φ * (C₀ + 1) * h ^ 2 * (Real.sqrt 2 * ((M₃u / 3) * h + M₂u * C₀) *
              (M₁φ + Real.sqrt 2 * ((M₃φ / 3) * h ^ 2 + M₂φ * C₀ * h)) +
            (M₁u + M₀g) * (Real.sqrt 2 * ((M₃φ / 3) * h + M₂φ * C₀))) +
          M₁φ ^ 2 * (C₀ + 1) * L_p * C₀ * h ^ 3 =
        (M₁φ * (Real.sqrt 2 / 6 * (M₃u * M₁φ + (M₁u + M₀g) * M₃φ) * h +
            (1 / 18 : ℝ) * M₃u * M₃φ * h ^ 3) +
          M₁φ * (C₀ + 1) * (Real.sqrt 2 * ((M₃u / 3) * h + M₂u * C₀) *
              (M₁φ + Real.sqrt 2 * ((M₃φ / 3) * h ^ 2 + M₂φ * C₀ * h)) +
            (M₁u + M₀g) * (Real.sqrt 2 * ((M₃φ / 3) * h + M₂φ * C₀))) +
          M₁φ ^ 2 * (C₀ + 1) * L_p * C₀ * h) * h ^ 2 := by ring
    refine hpoly.trans (hfac ▸ ?_)
    dsimp only [C₂]
    gcongr

/-- **Main $O(h^3)$ boundary consistency theorem (non-isolated nodes, general `g`)**. -/
theorem abs_boundaryEquationResidual_le_of_not_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ},
      0 < h → h ≤ hMax → α ∈ bdryOmega φ h → ¬ IsBoundaryIsolated (omegaH φ h) α →
      α₀ α ∈ omegaIn φ h → gridPt h α ∈ K → ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h →
      |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤ C * h ^ 3 :=
  (boundaryEquationResidual_bounds_both hU hK hKU hφ hu hg hgrad hNeumann hC₀).1

/-- Homogeneous (`g = 0`) $O(h^3)$ boundary consistency theorem at non-isolated nodes. -/
theorem abs_boundaryEquationResidual_le_of_not_isolated_zero_rhs
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u 0 x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ},
      0 < h → h ≤ hMax → α ∈ bdryOmega φ h → ¬ IsBoundaryIsolated (omegaH φ h) α →
      α₀ α ∈ omegaIn φ h → gridPt h α ∈ K → ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h →
      |boundaryEquationResidual φ 0 α₀ h (u ∘ gridPt h) α| ≤ C * h ^ 3 :=
  abs_boundaryEquationResidual_le_of_not_isolated hU hK hKU hφ hu contDiffOn_const
    hgrad hNeumann hC₀

/-- **Main $O(h^2)$ boundary consistency theorem (general / boundary-isolated nodes)**. -/
theorem abs_boundaryEquationResidual_le_of_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ},
      0 < h → h ≤ hMax → α ∈ bdryOmega φ h → α₀ α ∈ omegaIn φ h → gridPt h α ∈ K →
      ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h →
      |boundaryEquationResidual φ g α₀ h (u ∘ gridPt h) α| ≤ C * h ^ 2 :=
  (boundaryEquationResidual_bounds_both hU hK hKU hφ hu hg hgrad hNeumann hC₀).2

/-- Homogeneous (`g = 0`) $O(h^2)$ boundary consistency theorem at general nodes. -/
theorem abs_boundaryEquationResidual_le_of_isolated_zero_rhs
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u 0 x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : Fin 2 → ℤ},
      0 < h → h ≤ hMax → α ∈ bdryOmega φ h → α₀ α ∈ omegaIn φ h → gridPt h α ∈ K →
      ‖gridPt h α - gridPt h (α₀ α)‖ ≤ C₀ * h →
      |boundaryEquationResidual φ 0 α₀ h (u ∘ gridPt h) α| ≤ C * h ^ 2 :=
  abs_boundaryEquationResidual_le_of_isolated hU hK hKU hφ hu contDiffOn_const hgrad hNeumann hC₀

private lemma nearestGridNode_mem_and_dist_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ}
    {α : Fin 2 → ℤ} (hh : 0 < h) (hα : α ∈ bdryOmega φ h) :
    nearestGridNode (omegaIn φ h) α ∈ omegaIn φ h ∧
      ‖gridPt h α - gridPt h (nearestGridNode (omegaIn φ h) α)‖ ≤ 1 * h := by
  obtain ⟨δ, hδ, hδin⟩ := ((mem_bdryOmega_iff φ h).mp hα).2
  refine ⟨nearestGridNode_mem (omegaIn_nonempty_of_mem_bdryOmega φ h hα) α, ?_⟩
  calc ‖gridPt h α - gridPt h (nearestGridNode (omegaIn φ h) α)‖
      ≤ ‖gridPt h α - gridPt h (α + δ)‖ := norm_gridPt_sub_nearestGridNode_le hh α hδin
    _ = ‖gridPt h (α + δ) - gridPt h α‖ := norm_sub_rev _ _
    _ = 1 * h := by rw [norm_gridPt_add_unitDir_sub hδ, abs_of_pos hh, one_mul]

/-- $O(h^3)$ boundary consistency corollary for `α₀ = nearestGridNode (omegaIn φ h)`. -/
theorem abs_boundaryEquationResidual_nearestGridNode_le_of_not_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α : Fin 2 → ℤ}, 0 < h → h ≤ hMax →
      α ∈ bdryOmega φ h → ¬ IsBoundaryIsolated (omegaH φ h) α → gridPt h α ∈ K →
      |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) α| ≤
        C * h ^ 3 := by
  obtain ⟨hMax, hhMax, C, hC, hbd⟩ := abs_boundaryEquationResidual_le_of_not_isolated
    hU hK hKU hφ hu hg hgrad hNeumann zero_le_one
  refine ⟨hMax, hhMax, C, hC, fun hh hhMax' hα hNotIso hαK ↦ ?_⟩
  obtain ⟨hmem, hdist⟩ := nearestGridNode_mem_and_dist_le hh hα
  exact hbd hh hhMax' hα hNotIso hmem hαK hdist

/-- $O(h^2)$ boundary consistency corollary for `α₀ = nearestGridNode (omegaIn φ h)`. -/
theorem abs_boundaryEquationResidual_nearestGridNode_le_of_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0) :
    ∃ hMax > 0, ∃ C ≥ 0, ∀ {h : ℝ} {α : Fin 2 → ℤ}, 0 < h → h ≤ hMax →
      α ∈ bdryOmega φ h → gridPt h α ∈ K →
      |boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) α| ≤
        C * h ^ 2 := by
  obtain ⟨hMax, hhMax, C, hC, hbd⟩ := abs_boundaryEquationResidual_le_of_isolated
    hU hK hKU hφ hu hg hgrad hNeumann zero_le_one
  refine ⟨hMax, hhMax, C, hC, fun hh hhMax' hα hαK ↦ ?_⟩
  obtain ⟨hmem, hdist⟩ := nearestGridNode_mem_and_dist_le hh hα
  exact hbd hh hhMax' hα hmem hαK hdist

/-- Asymptotic $O(h^3)$ boundary consistency at non-isolated nodes as `h → 0⁺`. -/
theorem boundaryEquationResidual_isBigO_of_not_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {α₀ : ℝ → (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : ℝ → Fin 2 → ℤ}
    (hα : ∀ᶠ h in 𝓝[>] 0, α h ∈ bdryOmega φ h ∧ ¬ IsBoundaryIsolated (omegaH φ h) (α h) ∧
      α₀ h (α h) ∈ omegaIn φ h ∧ gridPt h (α h) ∈ K ∧
      ‖gridPt h (α h) - gridPt h (α₀ h (α h))‖ ≤ C₀ * h) :
    (fun h : ℝ ↦ boundaryEquationResidual φ g (α₀ h) h (u ∘ gridPt h) (α h)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 3) := by
  obtain ⟨hMax, hhMax, C, _, hbd⟩ := abs_boundaryEquationResidual_le_of_not_isolated
    hU hK hKU hφ hu hg hgrad hNeumann hC₀
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hhMax, hα] with h hh ⟨h1, h2, h3, h4, h5⟩
  change |boundaryEquationResidual φ g (α₀ h) h (u ∘ gridPt h) (α h)| ≤ C * |h ^ 3|
  rw [abs_of_pos (pow_pos hh.1 3)]; exact hbd hh.1 hh.2 h1 h2 h3 h4 h5

/-- Homogeneous (`g = 0`) asymptotic $O(h^3)$ boundary consistency at non-isolated nodes. -/
theorem boundaryEquationResidual_zero_rhs_isBigO_of_not_isolated
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u 0 x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {α₀ : ℝ → (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : ℝ → Fin 2 → ℤ}
    (hα : ∀ᶠ h in 𝓝[>] 0, α h ∈ bdryOmega φ h ∧ ¬ IsBoundaryIsolated (omegaH φ h) (α h) ∧
      α₀ h (α h) ∈ omegaIn φ h ∧ gridPt h (α h) ∈ K ∧
      ‖gridPt h (α h) - gridPt h (α₀ h (α h))‖ ≤ C₀ * h) :
    (fun h : ℝ ↦ boundaryEquationResidual φ 0 (α₀ h) h (u ∘ gridPt h) (α h)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 3) :=
  boundaryEquationResidual_isBigO_of_not_isolated hU hK hKU hφ hu contDiffOn_const
    hgrad hNeumann hC₀ hα

/-- Asymptotic $O(h^2)$ boundary consistency at general (possibly isolated) nodes as `h → 0⁺`. -/
theorem boundaryEquationResidual_isBigO_of_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {α₀ : ℝ → (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : ℝ → Fin 2 → ℤ}
    (hα : ∀ᶠ h in 𝓝[>] 0, α h ∈ bdryOmega φ h ∧ α₀ h (α h) ∈ omegaIn φ h ∧
      gridPt h (α h) ∈ K ∧ ‖gridPt h (α h) - gridPt h (α₀ h (α h))‖ ≤ C₀ * h) :
    (fun h : ℝ ↦ boundaryEquationResidual φ g (α₀ h) h (u ∘ gridPt h) (α h)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 2) := by
  obtain ⟨hMax, hhMax, C, _, hbd⟩ := abs_boundaryEquationResidual_le_of_isolated
    hU hK hKU hφ hu hg hgrad hNeumann hC₀
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hhMax, hα] with h hh ⟨h1, h2, h3, h4⟩
  change |boundaryEquationResidual φ g (α₀ h) h (u ∘ gridPt h) (α h)| ≤ C * |h ^ 2|
  rw [abs_of_pos (sq_pos_of_pos hh.1)]; exact hbd hh.1 hh.2 h1 h2 h3 h4

/-- Homogeneous (`g = 0`) asymptotic $O(h^2)$ boundary consistency at general nodes. -/
theorem boundaryEquationResidual_zero_rhs_isBigO_of_isolated
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u 0 x = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {α₀ : ℝ → (Fin 2 → ℤ) → (Fin 2 → ℤ)} {α : ℝ → Fin 2 → ℤ}
    (hα : ∀ᶠ h in 𝓝[>] 0, α h ∈ bdryOmega φ h ∧ α₀ h (α h) ∈ omegaIn φ h ∧
      gridPt h (α h) ∈ K ∧ ‖gridPt h (α h) - gridPt h (α₀ h (α h))‖ ≤ C₀ * h) :
    (fun h : ℝ ↦ boundaryEquationResidual φ 0 (α₀ h) h (u ∘ gridPt h) (α h)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 2) :=
  boundaryEquationResidual_isBigO_of_isolated hU hK hKU hφ hu contDiffOn_const
    hgrad hNeumann hC₀ hα

/-- Asymptotic $O(h^3)$ boundary consistency for `nearestGridNode` at non-isolated nodes. -/
theorem boundaryEquationResidual_nearestGridNode_isBigO_of_not_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {α : ℝ → Fin 2 → ℤ}
    (hα : ∀ᶠ h in 𝓝[>] 0, α h ∈ bdryOmega φ h ∧ ¬ IsBoundaryIsolated (omegaH φ h) (α h) ∧
      gridPt h (α h) ∈ K) :
    (fun h : ℝ ↦
      boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) (α h))
        =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  refine boundaryEquationResidual_isBigO_of_not_isolated hU hK hKU hφ hu hg hgrad hNeumann
    zero_le_one ?_
  filter_upwards [eventually_mem_nhdsWithin, hα] with h hh ⟨h1, h2, h3⟩
  obtain ⟨hmem, hdist⟩ := nearestGridNode_mem_and_dist_le hh h1
  exact ⟨h1, h2, hmem, h3, hdist⟩

/-- Asymptotic $O(h^2)$ boundary consistency for `nearestGridNode` at general nodes. -/
theorem boundaryEquationResidual_nearestGridNode_isBigO_of_isolated
    {φ u g : EuclideanSpace ℝ (Fin 2) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hφ : ContDiffOn ℝ 3 φ U)
    (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g U)
    (hgrad : ∀ x ∈ U, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hNeumann : ∀ x ∈ U, φ x = 0 → continuousNeumannResidual φ u g x = 0)
    {α : ℝ → Fin 2 → ℤ}
    (hα : ∀ᶠ h in 𝓝[>] 0, α h ∈ bdryOmega φ h ∧ gridPt h (α h) ∈ K) :
    (fun h : ℝ ↦
      boundaryEquationResidual φ g (nearestGridNode (omegaIn φ h)) h (u ∘ gridPt h) (α h))
        =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  refine boundaryEquationResidual_isBigO_of_isolated hU hK hKU hφ hu hg hgrad hNeumann
    zero_le_one ?_
  filter_upwards [eventually_mem_nhdsWithin, hα] with h hh ⟨h1, h2⟩
  obtain ⟨hmem, hdist⟩ := nearestGridNode_mem_and_dist_le hh h1
  exact ⟨h1, hmem, h2, hdist⟩

end BoundaryConsistency

end Papers.arxiv_2609_28313
