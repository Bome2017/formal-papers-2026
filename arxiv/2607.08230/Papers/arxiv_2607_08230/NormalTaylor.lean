module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08230.NormalCoords

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Uniform Normal-Coordinate Taylor Expansions

This module establishes the uniform normal-coordinate Taylor expansions across all base points
$x \in \mathcal{M}$ and all orthonormal bases $b$ of $T_x\mathcal{M}$ on a smooth compact
boundaryless Riemannian manifold:

* `exists_uniform_geodesicIntegral_taylor`: order-$3$ normal-coordinate Taylor expansion
  $F_x^\alpha(u) = \alpha_x(b^{-1} u) + A_{x,b}(u) + O(\|u\|^3)$ of the short-range geodesic
  integral with $2$-homogeneous continuous quadratic part $A_{x,b}$ and uniform constants.
* `exists_uniform_normalJacobian_bound`: uniform quadratic normal-coordinate bound
  $|J_{x,b}(u) - 1| \le C \|u\|^2$ on the Riemannian volume Jacobian.
* `exists_uniform_density_taylor` and `exists_uniform_density_mul_normalJacobian_taylor`: uniform
  order-$2$ normal-coordinate Taylor expansions for $C^2$ sampling densities $\pi$ and their
  Jacobian-weighted products $(\pi \circ \exp_x) \cdot J_x$.

## Source correspondence

Formalized from `arXiv:2607.08230v1`, `circular-convergence.tex` (lines 107–126, 222–230).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_08230

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Parametric Multivariate Taylor Remainder Bounds -/

section MultivariateTaylor

private theorem abs_sqrt_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.sqrt x - 1| ≤ |x - 1| := by
  have h1 : (Real.sqrt x - 1) * (Real.sqrt x + 1) = x - 1 := by
    nlinarith [Real.sq_sqrt hx]
  have h2 : 1 ≤ Real.sqrt x + 1 := by linarith [Real.sqrt_nonneg x]
  have habs : |Real.sqrt x + 1| = Real.sqrt x + 1 := abs_of_pos (by linarith)
  calc |Real.sqrt x - 1|
      ≤ |Real.sqrt x - 1| * (Real.sqrt x + 1) := le_mul_of_one_le_right (abs_nonneg _) h2
    _ = |Real.sqrt x - 1| * |Real.sqrt x + 1| := by rw [habs]
    _ = |x - 1| := by rw [← abs_mul, h1]

private theorem norm_iteratedFDeriv_apply_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : ℕ) (f : W → ℝ) (x y : W) :
    ‖iteratedFDeriv ℝ k f x (fun _ ↦ y)‖ ≤ ‖iteratedFDeriv ℝ k f x‖ * ‖y‖ ^ k := by
  calc ‖iteratedFDeriv ℝ k f x (fun _ ↦ y)‖
      ≤ ‖iteratedFDeriv ℝ k f x‖ * ∏ _ : Fin k, ‖y‖ :=
        (iteratedFDeriv ℝ k f x).le_opNorm (fun _ ↦ y)
    _ = ‖iteratedFDeriv ℝ k f x‖ * ‖y‖ ^ k := by simp

private theorem taylor_order2_prod_bound {E₁ V₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] {U : Set E₁} (hU : IsOpen U) {K : Set E₁} (hK : IsCompact K)
    (hKU : K ⊆ U) {r₀ : ℝ} (hr₀ : 0 < r₀) {H : E₁ × V₁ → ℝ}
    (hH : ContDiffOn ℝ 2 H (U ×ˢ Metric.ball 0 (2 * r₀))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ u : V₁, ‖u‖ ≤ r₀ →
      |H (p, u) - H (p, 0) - fderiv ℝ H (p, 0) (0, u)| ≤ C * ‖u‖ ^ 2 := by
  let Ω : Set (E₁ × V₁) := U ×ˢ Metric.ball 0 (2 * r₀)
  have hΩ : IsOpen Ω := hU.prod Metric.isOpen_ball
  let K₂ : Set (E₁ × V₁) := K ×ˢ Metric.closedBall 0 r₀
  have hK₂_comp : IsCompact K₂ := hK.prod (isCompact_closedBall 0 r₀)
  have hK₂_sub : K₂ ⊆ Ω := prod_mono hKU (closedBall_subset_ball (by linarith))
  have hcont2 : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 2 H z‖) K₂ :=
    continuous_norm.comp_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hH hΩ le_rfl).mono hK₂_sub)
  obtain ⟨M₂, hM₂⟩ := hK₂_comp.exists_bound_of_continuousOn hcont2
  refine ⟨max M₂ 0, le_max_right _ _, fun p hp u hu ↦ ?_⟩
  let x₀ : E₁ × V₁ := (p, 0)
  let y₀ : E₁ × V₁ := (0, u)
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y₀ ∈ K₂ := by
    intro t ht
    refine ⟨by simpa [x₀, y₀] using hp, ?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖(0 : V₁) + t • u‖ ≤ r₀
    rw [zero_add, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖u‖ ≤ 1 * r₀ := mul_le_mul ht.2 hu (norm_nonneg u) zero_le_one
      _ = r₀ := one_mul r₀
  have hseg_diff : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ((1 : ℕ) + 1) H (x₀ + t • y₀) :=
    fun t ht ↦ hH.contDiffAt (hΩ.mem_nhds (hK₂_sub (hseg_mem t ht)))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := x₀) (y := y₀) hseg_diff
  have hxy : x₀ + y₀ = (p, u) := by simp [x₀, y₀]
  rw [hxy, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at htay
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    Nat.factorial_one, iteratedFDeriv_one_apply, pow_one, Nat.reduceAdd, smul_eq_mul] at htay
  have hrem : H (p, u) - H (p, 0) - fderiv ℝ H (p, 0) (0, u) =
      ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 H (x₀ + t • y₀) (fun _ ↦ y₀) := by
    dsimp only [x₀, y₀] at htay
    linarith
  rw [hrem]
  have hy_norm : ‖y₀‖ = ‖u‖ := by simp [y₀, Prod.norm_mk]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := max M₂ 0 * ‖u‖ ^ 2)
    (f := fun t ↦ (1 - t) * iteratedFDeriv ℝ 2 H (x₀ + t • y₀) (fun _ ↦ y₀)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht'.2])]
      have h1t : 1 - t ≤ 1 := by linarith [ht'.1]
      have hbd_z : ‖iteratedFDeriv ℝ 2 H (x₀ + t • y₀)‖ ≤ max M₂ 0 := by
        have h := hM₂ _ (hseg_mem t ht')
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_max_left _ _)
      have hop := norm_iteratedFDeriv_apply_le 2 H (x₀ + t • y₀) y₀
      rw [hy_norm] at hop
      calc (1 - t) * ‖iteratedFDeriv ℝ 2 H (x₀ + t • y₀) (fun _ ↦ y₀)‖
          ≤ 1 * (‖iteratedFDeriv ℝ 2 H (x₀ + t • y₀)‖ * ‖u‖ ^ 2) :=
            mul_le_mul h1t hop (norm_nonneg _) zero_le_one
        _ ≤ max M₂ 0 * ‖u‖ ^ 2 := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right hbd_z (sq_nonneg _)
  simpa [Real.norm_eq_abs] using hint

private theorem taylor_order3_parametric_bound {E₁ V₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] {U : Set E₁} (hU : IsOpen U) {K : Set E₁} (hK : IsCompact K)
    (hKU : K ⊆ U) {r₀ : ℝ} (hr₀ : 0 < r₀) {g : ℝ × (E₁ × V₁) → ℝ}
    (hg : ContDiffOn ℝ ∞ g (univ ×ˢ (U ×ˢ Metric.ball 0 (2 * r₀))))
    (hg0 : ∀ s : ℝ, ∀ p ∈ K, g (s, (p, 0)) = 0) {L : E₁ → V₁ → ℝ}
    (hg1 : ∀ s : ℝ, ∀ p ∈ K, ∀ u : V₁, HasDerivAt (fun t : ℝ ↦ g (s, (p, t • u))) (L p u) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∃ A : V₁ → ℝ,
      (∀ (t : ℝ) (u : V₁), A (t • u) = t ^ 2 * A u) ∧
      Continuous A ∧
      (∀ u : V₁, ‖u‖ ≤ r₀ → |A u| ≤ C * ‖u‖ ^ 2) ∧
      (∀ u : V₁, ‖u‖ ≤ r₀ →
        |(∫ s in (0 : ℝ)..1, g (s, (p, u))) - L p u - A u| ≤ C * ‖u‖ ^ 3) := by
  let Ω : Set (ℝ × (E₁ × V₁)) := univ ×ˢ (U ×ˢ Metric.ball 0 (2 * r₀))
  have hΩ : IsOpen Ω := isOpen_univ.prod (hU.prod Metric.isOpen_ball)
  let K₃ : Set (ℝ × (E₁ × V₁)) := Icc (0 : ℝ) 1 ×ˢ (K ×ˢ Metric.closedBall 0 r₀)
  have hK₃_comp : IsCompact K₃ := isCompact_Icc.prod (hK.prod (isCompact_closedBall 0 r₀))
  have hK₃_sub : K₃ ⊆ Ω :=
    prod_mono (subset_univ _) (prod_mono hKU (closedBall_subset_ball (by linarith)))
  have hcont2 : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 2 g z‖) K₃ :=
    continuous_norm.comp_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hg hΩ (by simp)).mono hK₃_sub)
  have hcont3 : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 3 g z‖) K₃ :=
    continuous_norm.comp_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hg hΩ (by simp)).mono hK₃_sub)
  obtain ⟨M₂, hM₂⟩ := hK₃_comp.exists_bound_of_continuousOn hcont2
  obtain ⟨M₃, hM₃⟩ := hK₃_comp.exists_bound_of_continuousOn hcont3
  let C : ℝ := max (max M₂ M₃) 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hM₂_le : M₂ ≤ C := (le_max_left M₂ M₃).trans (le_max_left _ _)
  have hM₃_le : M₃ ≤ C := (le_max_right M₂ M₃).trans (le_max_left _ _)
  refine ⟨C, hC_nonneg, fun p hp ↦ ?_⟩
  let y_vec (u : V₁) : ℝ × (E₁ × V₁) := (0, (0, u))
  have hy_norm (u : V₁) : ‖y_vec u‖ = ‖u‖ := by simp [y_vec, Prod.norm_mk]
  let q₂ (s : ℝ) (u : V₁) : ℝ :=
    (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g (s, (p, 0)) (fun _ ↦ y_vec u)
  have hcont_f2 : Continuous (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ g) (s, (p, 0))) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hz : (s, (p, (0 : V₁))) ∈ Ω :=
      ⟨mem_univ s, hKU hp, mem_ball_zero_iff.mpr (by simp; linarith)⟩
    have hd2 : ContDiffAt ℝ 2 g (s, (p, 0)) := (hg.contDiffAt (hΩ.mem_nhds hz)).of_le (by simp)
    have hd1 : ContDiffAt ℝ 1 (fderiv ℝ g) (s, (p, 0)) := hd2.fderiv_right le_rfl
    have hd0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ g)) (s, (p, 0)) := hd1.fderiv_right le_rfl
    have hmap : Continuous (fun s' : ℝ ↦ (s', (p, (0 : V₁)))) :=
      continuous_id.prodMk continuous_const
    exact ContinuousAt.comp (f := fun s' : ℝ ↦ (s', (p, (0 : V₁)))) hd0.continuousAt
      hmap.continuousAt
  have hq₂_joint : Continuous (Function.uncurry fun (u : V₁) (s : ℝ) ↦ q₂ s u) := by
    have hfun : (Function.uncurry fun (u : V₁) (s : ℝ) ↦ q₂ s u) =
        fun z : V₁ × ℝ ↦
          (2 : ℝ)⁻¹ * ((fderiv ℝ (fderiv ℝ g) (z.2, (p, 0)) (y_vec z.1)) (y_vec z.1)) := by
      funext ⟨u, s⟩
      simp [q₂, iteratedFDeriv_two_apply]
    rw [hfun]
    have hy_cont : Continuous (fun z : V₁ × ℝ ↦ y_vec z.1) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_fst)
    exact continuous_const.mul
      (((hcont_f2.comp continuous_snd).clm_apply hy_cont).clm_apply hy_cont)
  let A (u : V₁) : ℝ := ∫ s in (0 : ℝ)..1, q₂ s u
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro t u
    dsimp only [A, q₂]
    have hsmul_s : ∀ s : ℝ,
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g (s, (p, 0)) (fun _ ↦ y_vec (t • u)) =
          t ^ 2 * ((2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 g (s, (p, 0)) (fun _ ↦ y_vec u)) := by
      intro s
      have hy_smul : (fun _ : Fin 2 ↦ y_vec (t • u)) = fun _ : Fin 2 ↦ t • y_vec u := by
        funext _; ext <;> simp [y_vec]
      rw [hy_smul, (iteratedFDeriv ℝ 2 g (s, (p, 0))).map_smul_univ]
      simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul]
      ring
    simp_rw [hsmul_s, intervalIntegral.integral_const_mul]
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hq₂_joint 0 1
  · intro u _hu
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C * ‖u‖ ^ 2) (f := fun s ↦ q₂ s u) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
        have hmem0 : (s, (p, (0 : V₁))) ∈ K₃ := ⟨hs', hp, mem_closedBall_self hr₀.le⟩
        have hbd : ‖iteratedFDeriv ℝ 2 g (s, (p, 0))‖ ≤ C := by
          have h := hM₂ _ hmem0
          rw [Real.norm_of_nonneg (norm_nonneg _)] at h
          exact h.trans hM₂_le
        have hop := norm_iteratedFDeriv_apply_le 2 g (s, (p, 0)) (y_vec u)
        rw [hy_norm] at hop
        rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        calc (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ 2 g (s, (p, 0)) (fun _ ↦ y_vec u)‖
            ≤ 1 * (‖iteratedFDeriv ℝ 2 g (s, (p, 0))‖ * ‖u‖ ^ 2) :=
              mul_le_mul (by norm_num) hop (norm_nonneg _) zero_le_one
          _ ≤ C * ‖u‖ ^ 2 := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    simpa [Real.norm_eq_abs, A] using hint
  · intro u hu
    have hfderiv1 : ∀ s : ℝ, fderiv ℝ g (s, (p, 0)) (y_vec u) = L p u := by
      intro s
      have hz : (s, (p, (0 : V₁))) ∈ Ω :=
        ⟨mem_univ s, hKU hp, mem_ball_zero_iff.mpr (by simp; linarith)⟩
      let c (t : ℝ) : ℝ × (E₁ × V₁) := (s, (p, 0)) + t • y_vec u
      have hc0 : c 0 = (s, (p, 0)) := by simp [c]
      have hg_diff : DifferentiableAt ℝ g (c 0) := by
        rw [hc0]
        exact (hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have hc_deriv : HasDerivAt c (y_vec u) 0 := by
        simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (y_vec u)).const_add (s, (p, 0))
      have hcomp : HasDerivAt (fun t ↦ g (c t)) (fderiv ℝ g (s, (p, 0)) (y_vec u)) 0 := by
        have h := hg_diff.hasFDerivAt.comp_hasDerivAt 0 hc_deriv
        rwa [hc0] at h
      have hc_eq : (fun t : ℝ ↦ g (c t)) = fun t : ℝ ↦ g (s, (p, t • u)) := by
        funext t; simp [c, y_vec]
      rw [hc_eq] at hcomp
      exact hcomp.unique (hg1 s p hp u)
    have hg_cont_s : Continuous (fun s : ℝ ↦ g (s, (p, u))) := by
      rw [continuous_iff_continuousAt]
      intro s
      have hz : (s, (p, u)) ∈ Ω :=
        ⟨mem_univ s, hKU hp, mem_ball_zero_iff.mpr (by linarith)⟩
      have hmap : Continuous (fun s' : ℝ ↦ (s', (p, u))) :=
        continuous_id.prodMk continuous_const
      exact ContinuousAt.comp (f := fun s' : ℝ ↦ (s', (p, u)))
        (hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt hmap.continuousAt
    have hq₂_cont_s : Continuous (fun s : ℝ ↦ q₂ s u) :=
      hq₂_joint.comp (continuous_const.prodMk continuous_id)
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ g (s, (p, u))) volume 0 1 :=
      hg_cont_s.intervalIntegrable 0 1
    have hint_L : IntervalIntegrable (fun _ : ℝ ↦ L p u) volume 0 1 := intervalIntegrable_const
    have hint_q : IntervalIntegrable (fun s : ℝ ↦ q₂ s u) volume 0 1 :=
      hq₂_cont_s.intervalIntegrable 0 1
    have hsub_int : (∫ s in (0 : ℝ)..1, g (s, (p, u))) - L p u - A u =
        ∫ s in (0 : ℝ)..1, (g (s, (p, u)) - L p u - q₂ s u) := by
      have hL1 : L p u = ∫ _s in (0 : ℝ)..1, L p u := by simp
      dsimp only [A]
      conv_lhs => rw [hL1]
      rw [← intervalIntegral.integral_sub hint_g hint_L,
        ← intervalIntegral.integral_sub (hint_g.sub hint_L) hint_q]
    rw [hsub_int]
    have hint_rem := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C * ‖u‖ ^ 3) (f := fun s ↦ g (s, (p, u)) - L p u - q₂ s u) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
        let x_s : ℝ × (E₁ × V₁) := (s, (p, 0))
        have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, x_s + t • y_vec u ∈ K₃ := by
          intro t ht
          refine ⟨by simpa [x_s, y_vec] using hs', by simpa [x_s, y_vec] using hp, ?_⟩
          rw [mem_closedBall_zero_iff]
          change ‖(0 : V₁) + t • u‖ ≤ r₀
          rw [zero_add, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖u‖ ≤ 1 * r₀ := mul_le_mul ht.2 hu (norm_nonneg u) zero_le_one
            _ = r₀ := one_mul r₀
        have hseg_diff : ∀ t ∈ Icc (0 : ℝ) 1,
            ContDiffAt ℝ ((2 : ℕ) + 1) g (x_s + t • y_vec u) :=
          fun t ht ↦ (hg.contDiffAt (hΩ.mem_nhds (hK₃_sub (hseg_mem t ht)))).of_le (by simp)
        have htay :=
          map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (x := x_s) (y := y_vec u) hseg_diff
        have hxy : x_s + y_vec u = (s, (p, u)) := by simp [x_s, y_vec]
        rw [hxy, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton] at htay
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
          Nat.factorial_one, iteratedFDeriv_one_apply, Nat.factorial_two, Nat.cast_ofNat,
          Nat.reduceAdd, smul_eq_mul] at htay
        have hrem_s : g (s, (p, u)) - L p u - q₂ s u =
            (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
              (1 - t) ^ 2 * iteratedFDeriv ℝ 3 g (x_s + t • y_vec u) (fun _ ↦ y_vec u) := by
          dsimp only [x_s, q₂] at htay ⊢
          rw [hg0 s p hp, hfderiv1 s] at htay
          linarith
        rw [hrem_s, norm_mul, Real.norm_of_nonneg (by norm_num)]
        have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := C * ‖u‖ ^ 3)
          (f := fun t ↦ (1 - t) ^ 2 * iteratedFDeriv ℝ 3 g (x_s + t • y_vec u) (fun _ ↦ y_vec u))
          fun t ht ↦ by
            rw [uIoc_of_le zero_le_one] at ht
            have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
            have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht'.1, ht'.2]
            have hbd_z : ‖iteratedFDeriv ℝ 3 g (x_s + t • y_vec u)‖ ≤ C := by
              have h := hM₃ _ (hseg_mem t ht')
              rw [Real.norm_of_nonneg (norm_nonneg _)] at h
              exact h.trans hM₃_le
            have hop := norm_iteratedFDeriv_apply_le 3 g (x_s + t • y_vec u) (y_vec u)
            rw [hy_norm] at hop
            calc (1 - t) ^ 2 * ‖iteratedFDeriv ℝ 3 g (x_s + t • y_vec u) (fun _ ↦ y_vec u)‖
                ≤ 1 * (‖iteratedFDeriv ℝ 3 g (x_s + t • y_vec u)‖ * ‖u‖ ^ 3) :=
                  mul_le_mul h1t hop (norm_nonneg _) zero_le_one
              _ ≤ C * ‖u‖ ^ 3 := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_right hbd_z (pow_nonneg (norm_nonneg u) 3)
        simp only [sub_zero, abs_one, mul_one] at hinner
        calc (2 : ℝ)⁻¹ *
              ‖∫ t in (0 : ℝ)..1,
                (1 - t) ^ 2 * iteratedFDeriv ℝ 3 g (x_s + t • y_vec u) (fun _ ↦ y_vec u)‖
            ≤ 1 * (C * ‖u‖ ^ 3) :=
              mul_le_mul (by norm_num) hinner (norm_nonneg _) zero_le_one
          _ = C * ‖u‖ ^ 3 := one_mul _
    simpa [Real.norm_eq_abs] using hint_rem

end MultivariateTaylor

/-! ### 2. Local Orthonormal Frame Patches and Compact Subcover Gluing -/

section LocalFramePatch

section PatchStruct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

private structure LocalNormalPatch (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x₀ : M) where
  nbhd : Set M
  isOpen_nbhd : IsOpen nbhd
  mem_nbhd : x₀ ∈ nbhd
  chartOpen : Set E
  isOpen_chartOpen : IsOpen chartOpen
  chartCompact : Set E
  isCompact_chartCompact : IsCompact chartCompact
  chartCompact_subset : chartCompact ⊆ chartOpen
  toChart : M → E
  fromChart : E → M
  toChart_mem : ∀ q ∈ nbhd, toChart q ∈ chartCompact
  fromChart_toChart : ∀ q ∈ nbhd, fromChart (toChart q) = q
  frameBasis : (q : M) → OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I q)
  bundleMap : E × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → TangentBundle I M
  contMDiffOn_bundleMap :
    ContMDiffOn 𝓘(ℝ, E × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I.tangent ∞ bundleMap
      (chartOpen ×ˢ univ)
  bundleMap_eq :
    ∀ p ∈ chartOpen, ∀ u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      bundleMap (p, u) = ⟨fromChart p, (frameBasis (fromChart p)).repr.symm u⟩

end PatchStruct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem exists_uniform_of_local {P : ℝ → M → Prop}
    (hmono : ∀ {C₁ C₂ : ℝ}, C₁ ≤ C₂ → ∀ {x : M}, P C₁ x → P C₂ x)
    (hloc : ∀ x₀ : M, ∃ N : Set M, IsOpen N ∧ x₀ ∈ N ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ N, P C x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, P C x := by
  classical
  choose N hN_open hx_mem C hC_nonneg hP_N using hloc
  obtain ⟨S, _, hS_cov⟩ :=
    isCompact_univ.elim_nhds_subcover N (fun x _ ↦ (hN_open x).mem_nhds (hx_mem x))
  refine ⟨∑ x₀ ∈ S, C x₀, Finset.sum_nonneg (fun x₀ _ ↦ hC_nonneg x₀), fun x ↦ ?_⟩
  obtain ⟨x₀, hx₀S, hx_in⟩ := mem_iUnion₂.mp (hS_cov (mem_univ x))
  exact hmono (Finset.single_le_sum (fun y _ ↦ hC_nonneg y) hx₀S) (hP_N x₀ x hx_in)

private theorem nonempty_localNormalPatch (x₀ : M) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M) :
    Nonempty (LocalNormalPatch I M x₀) := by
  classical
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  have hr₀_lt : ENNReal.ofReal r₀ < TauCeti.Manifold.injectivityRadius I M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr₀_inj
  have hU₀ := isNormalDomain_ball_of_lt_injectivityRadius x₀ hr₀ hr₀_lt
  let U₀ : Set (TangentSpace I x₀) := Metric.ball 0 r₀
  let W₀ : Set M := TauCeti.Manifold.riemannianExp I M x₀ '' U₀
  have hW₀_open : IsOpen W₀ := hU₀.isOpen_image
  have hx₀_W₀ : x₀ ∈ W₀ := hU₀.self_mem_image
  let b₀ : OrthonormalBasis (Fin d) ℝ (TangentSpace I x₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x₀)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) x₀)).symm
  let frame₀ := TauCeti.Manifold.normalOrthonormalFrame I M x₀ U₀ b₀
  have hnhds : W₀ ∩ (extChartAt I x₀).source ∈ 𝓝 x₀ :=
    (hW₀_open.inter (isOpen_extChartAt_source x₀)).mem_nhds ⟨hx₀_W₀, mem_extChartAt_source x₀⟩
  obtain ⟨ε, hε_pos, hcb_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  let N₀ : Set M := Metric.ball x₀ ε
  let K_chart : Set E := extChartAt I x₀ '' Metric.closedBall x₀ ε
  let U_chart : Set E := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W₀
  have hU_open : IsOpen U_chart :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hW₀_open
  have hcb_src : Metric.closedBall x₀ ε ⊆ (extChartAt I x₀).source :=
    hcb_sub.trans inter_subset_right
  have hK_comp : IsCompact K_chart :=
    Metric.isClosed_closedBall.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono hcb_src)
  have hKU : K_chart ⊆ U_chart := by
    rintro _ ⟨q, hq_cb, rfl⟩
    obtain ⟨hq_W₀, hq_src⟩ := hcb_sub hq_cb
    refine ⟨(extChartAt I x₀).map_source hq_src, ?_⟩
    change (extChartAt I x₀).symm (extChartAt I x₀ q) ∈ W₀
    rwa [(extChartAt I x₀).left_inv hq_src]
  let e_basis (q : M) : OrthonormalBasis (Fin d) ℝ (TangentSpace I q) :=
    if hq : q ∈ W₀ then
      let hortho := hU₀.orthonormal_normalOrthonormalFrame b₀ hq
      let hli := hortho.linearIndependent
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace I q) := by
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace]
      (Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge).toOrthonormalBasis
        (by simpa [Module.Basis.coe_mk] using hortho)
    else
      (stdOrthonormalBasis ℝ (TangentSpace I q)).reindex
        (finCongr (TauCeti.finrank_tangentSpace (I := I) q)).symm
  let ψ : E → M := (extChartAt I x₀).symm
  let Ξ₀ : E × V → TangentBundle I M :=
    fun z ↦ Bundle.TotalSpace.mk' E (ψ z.1) (∑ i : Fin d, z.2 i • frame₀ i (ψ z.1))
  have hΞ₀_smooth : ContMDiffOn 𝓘(ℝ, E × V) I.tangent ∞ Ξ₀ (U_chart ×ˢ univ) := by
    have hfst : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, E) ∞ (Prod.fst : E × V → E) :=
      (ContinuousLinearMap.fst ℝ E V).contDiff.contMDiff
    have hbase : ContMDiffOn 𝓘(ℝ, E × V) I ∞ (fun z : E × V ↦ ψ z.1) (U_chart ×ˢ univ) :=
      ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left).comp hfst.contMDiffOn
        (fun z hz ↦ hz.1)
    refine ContMDiffOn.sum_sectionAlong (IX := 𝓘(ℝ, E × V)) (IB := I) (F := E) (n := ∞)
      Finset.univ (fun i z ↦ z.2 i • frame₀ i (ψ z.1)) hbase (fun i _ ↦ ?_)
    have hcoord : ContMDiffOn 𝓘(ℝ, E × V) 𝓘(ℝ, ℝ) ∞ (fun z : E × V ↦ z.2 i) (U_chart ×ˢ univ) :=
      (((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.snd ℝ E V)).contDiff.contMDiff).contMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, E × V) I.tangent ∞
        (fun z : E × V ↦ Bundle.TotalSpace.mk' E (ψ z.1) (frame₀ i (ψ z.1))) (U_chart ×ˢ univ) :=
      (hU₀.contMDiffOn_normalOrthonormalFrame b₀ i).comp hbase (fun z hz ↦ hz.1.2)
    exact hcoord.smul_totalSpace hsec
  have hΞ₀_eq : ∀ p ∈ U_chart, ∀ u : V, Ξ₀ (p, u) = ⟨ψ p, (e_basis (ψ p)).repr.symm u⟩ := by
    intro p hp u
    have hq : ψ p ∈ W₀ := hp.2
    have hcoe : (e_basis (ψ p) : Fin d → TangentSpace I (ψ p)) = fun i ↦ frame₀ i (ψ p) := by
      simp only [e_basis, hq, ↓reduceDIte, Module.Basis.coe_toOrthonormalBasis,
        Module.Basis.coe_mk]
      rfl
    have hsum : (e_basis (ψ p)).repr.symm u = ∑ i : Fin d, u i • frame₀ i (ψ p) := by
      have h1 := (e_basis (ψ p)).sum_repr ((e_basis (ψ p)).repr.symm u)
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      simpa [hcoe] using h1.symm
    exact congrArg (Bundle.TotalSpace.mk' E (ψ p)) hsum.symm
  exact ⟨{
    nbhd := N₀
    isOpen_nbhd := Metric.isOpen_ball
    mem_nbhd := Metric.mem_ball_self hε_pos
    chartOpen := U_chart
    isOpen_chartOpen := hU_open
    chartCompact := K_chart
    isCompact_chartCompact := hK_comp
    chartCompact_subset := hKU
    toChart := extChartAt I x₀
    fromChart := ψ
    toChart_mem := fun q hq ↦ mem_image_of_mem _ (Metric.ball_subset_closedBall hq)
    fromChart_toChart := fun q hq ↦
      (extChartAt I x₀).left_inv (hcb_src (Metric.ball_subset_closedBall hq))
    frameBasis := e_basis
    bundleMap := Ξ₀
    contMDiffOn_bundleMap := hΞ₀_smooth
    bundleMap_eq := hΞ₀_eq
  }⟩

omit [IsRiemannianManifold I M] in
private theorem contMDiff_riemannianExp_tangentBundle_of_compact :
    ContMDiff I.tangent I ∞
      (fun z : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M z.proj z.2) := by
  rw [← contMDiffOn_univ]
  have huniv : {z : TangentBundle I M | z.2 ∈ TauCeti.Manifold.expDomain I M z.proj} = univ :=
    eq_univ_of_forall fun z ↦ by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace]
  rw [← huniv]
  exact TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle

/-! ### 3. Uniform Taylor Expansions of Geodesic Integrals, Jacobians, and Densities -/

omit [CompactSpace M] [IsRiemannianManifold I M] in
private theorem geodesicIntegrand_zero_fst (α : TauCeti.SmoothForm I M ℝ 1) (q : M)
    (v : TangentSpace I q) :
    geodesicIntegrand I α (0, ⟨q, v⟩) = α.1 q ![v] := by
  rw [geodesicIntegrand_def]
  dsimp only
  have hvel : mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q)
      ((0 : ℝ) • v) v = v := by
    have h1 := TauCeti.Manifold.curveVelocity_riemannianExp_smul (I := I) (M := M)
      (p := q) (v := v) (t := (0 : ℝ)) (by simp)
    exact h1.symm.trans (TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero q v)
  have hmf : (fun _ : Fin 1 ↦
      mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q)
        ((0 : ℝ) • v) v) = ![v] := by
    funext i
    rw [Fin.eq_zero i, Matrix.cons_val_zero]
    exact hvel
  rw [hmf, zero_smul, TauCeti.Manifold.riemannianExp_zero]

omit [ModelWithCorners.Boundaryless I] [CompactSpace M] [IsRiemannianManifold I M] in
private theorem geodesicIntegrand_smul_snd (α : TauCeti.SmoothForm I M ℝ 1) (s t : ℝ) (q : M)
    (v : TangentSpace I q) :
    geodesicIntegrand I α (s, ⟨q, t • v⟩) = t * geodesicIntegrand I α (s * t, ⟨q, v⟩) := by
  rw [geodesicIntegrand_def, geodesicIntegrand_def]
  dsimp only
  have hsv : s • (t • v) = (s * t) • v := smul_smul s t v
  rw [hsv]
  have hmf : (fun _ : Fin 1 ↦
      mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q)
        ((s * t) • v) (t • v)) =
      fun _ : Fin 1 ↦ t • mfderiv 𝓘(ℝ, TangentSpace I q) I
        (TauCeti.Manifold.riemannianExp I M q) ((s * t) • v) v :=
    funext fun _ ↦ (mfderiv 𝓘(ℝ, TangentSpace I q) I
      (TauCeti.Manifold.riemannianExp I M q) ((s * t) • v)).map_smul t v
  rw [hmf]
  simpa [Fin.prod_univ_one] using
    (α.1 (TauCeti.Manifold.riemannianExp I M q ((s * t) • v))).map_smul_univ
      (fun _ : Fin 1 ↦ t)
      (fun _ : Fin 1 ↦ mfderiv 𝓘(ℝ, TangentSpace I q) I
        (TauCeti.Manifold.riemannianExp I M q) ((s * t) • v) v)

/-- Uniform order-$3$ normal-coordinate Taylor expansion of `geodesicIntegral I α x (normalExp ...)`
across all `x : M` and all orthonormal bases `b` of `TangentSpace I x`
(`circular-convergence.tex`, lines 107–120). -/
theorem exists_uniform_geodesicIntegral_taylor (α : TauCeti.SmoothForm I M ℝ 1) {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      ∃ A : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
        (∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          A (t • u) = t ^ 2 * A u) ∧
        Continuous A ∧
        (∀ u, ‖u‖ ≤ r₀ → |A u| ≤ C * ‖u‖ ^ 2) ∧
        (∀ u, ‖u‖ ≤ r₀ →
          |geodesicIntegral I α x (normalExp I x b u) - α.1 x ![b.repr.symm u] - A u| ≤
            C * ‖u‖ ^ 3) := by
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  have hr₀_lt : ENNReal.ofReal r₀ < TauCeti.Manifold.injectivityRadius I M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr₀_inj
  refine exists_uniform_of_local
    (P := fun C x ↦ ∀ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x),
      ∃ A : V → ℝ, (∀ t u, A (t • u) = t ^ 2 * A u) ∧ Continuous A ∧
        (∀ u, ‖u‖ ≤ r₀ → |A u| ≤ C * ‖u‖ ^ 2) ∧
        (∀ u, ‖u‖ ≤ r₀ →
          |geodesicIntegral I α x (normalExp I x b u) - α.1 x ![b.repr.symm u] - A u| ≤
            C * ‖u‖ ^ 3))
    (fun {C₁ C₂} hle {x} hx b ↦ by
      obtain ⟨A, hhom, hcont, hbd2, hbd3⟩ := hx b
      exact ⟨A, hhom, hcont,
        fun u hu ↦ (hbd2 u hu).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),
        fun u hu ↦ (hbd3 u hu).trans
          (mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg u) 3))⟩)
    (fun x₀ ↦ ?_)
  obtain ⟨P⟩ := nonempty_localNormalPatch (I := I) (M := M) x₀ hr₀ hr₀_inj
  let g : ℝ × (E × V) → ℝ := fun w ↦ geodesicIntegrand I α (w.1, P.bundleMap w.2)
  have hg_smooth : ContDiffOn ℝ ∞ g (univ ×ˢ (P.chartOpen ×ˢ Metric.ball 0 (2 * r₀))) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hfst : ContMDiff 𝓘(ℝ, ℝ × (E × V)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × (E × V) → ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ (E × V)).contDiff.contMDiff
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × (E × V)) 𝓘(ℝ, E × V) ∞ (Prod.snd : ℝ × (E × V) → E × V) :=
      (ContinuousLinearMap.snd ℝ ℝ (E × V)).contDiff.contMDiff
    have hmaps : MapsTo (Prod.snd : ℝ × (E × V) → E × V)
        (univ ×ˢ (P.chartOpen ×ˢ Metric.ball 0 (2 * r₀))) (P.chartOpen ×ˢ univ) :=
      fun _ hw ↦ ⟨hw.2.1, mem_univ _⟩
    exact (contMDiff_geodesicIntegrand α).comp_contMDiffOn
      (hfst.contMDiffOn.prodMk
        (P.contMDiffOn_bundleMap.comp hsnd.contMDiffOn hmaps.subset_preimage))
  have hg0 : ∀ s : ℝ, ∀ p ∈ P.chartCompact, g (s, (p, 0)) = 0 := by
    intro s p hp
    have hp_open : p ∈ P.chartOpen := P.chartCompact_subset hp
    dsimp only [g]
    rw [P.bundleMap_eq p hp_open 0, map_zero]
    have h0 := geodesicIntegrand_smul_snd α s 0 (P.fromChart p) 0
    simpa using h0
  let L₀ (p : E) (u : V) : ℝ :=
    α.1 (P.fromChart p) ![(P.frameBasis (P.fromChart p)).repr.symm u]
  have hg1 : ∀ s : ℝ, ∀ p ∈ P.chartCompact, ∀ u : V,
      HasDerivAt (fun t : ℝ ↦ g (s, (p, t • u))) (L₀ p u) 0 := by
    intro s p hp u
    have hp_open : p ∈ P.chartOpen := P.chartCompact_subset hp
    let q : M := P.fromChart p
    let v : TangentSpace I q := (P.frameBasis q).repr.symm u
    have hfun : (fun t : ℝ ↦ g (s, (p, t • u))) =
        fun t : ℝ ↦ t * geodesicIntegrand I α (s * t, ⟨q, v⟩) := by
      funext t
      dsimp only [g]
      rw [P.bundleMap_eq p hp_open (t • u), map_smul]
      exact geodesicIntegrand_smul_snd α s t q v
    rw [hfun]
    let φ (t : ℝ) : ℝ := geodesicIntegrand I α (s * t, ⟨q, v⟩)
    have hφ_diff : DifferentiableAt ℝ φ 0 := by
      have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I.tangent) ∞
          (fun t : ℝ ↦ (s * t, (⟨q, v⟩ : TangentBundle I M))) :=
        ((contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const
      exact (((contMDiff_geodesicIntegrand α).comp hcurve).contDiff.differentiable
        (by simp)).differentiableAt
    have hprod := (hasDerivAt_id (0 : ℝ)).fun_mul hφ_diff.hasDerivAt
    simpa [φ, L₀, q, v, geodesicIntegrand_zero_fst] using hprod
  obtain ⟨C₀, hC₀_nonneg, hC₀_tay⟩ := taylor_order3_parametric_bound
    P.isOpen_chartOpen P.isCompact_chartCompact P.chartCompact_subset hr₀ hg_smooth hg0 hg1
  refine ⟨P.nbhd, P.isOpen_nbhd, P.mem_nbhd, C₀, hC₀_nonneg, fun x hx b ↦ ?_⟩
  have hp_mem : P.toChart x ∈ P.chartCompact := P.toChart_mem x hx
  have hfrom : P.fromChart (P.toChart x) = x := P.fromChart_toChart x hx
  obtain ⟨A_eq, hA_hom, hA_cont, hA_bd2, hA_bd3⟩ := hC₀_tay (P.toChart x) hp_mem
  let O_x : V ≃ₗᵢ[ℝ] V := b.repr.symm.trans
    ((LinearIsometryEquiv.refl ℝ (TangentSpace I x)).trans
      (by rw [← hfrom]; exact (P.frameBasis (P.fromChart (P.toChart x))).repr))
  let A (u : V) : ℝ := A_eq (O_x u)
  refine ⟨A, ?_, hA_cont.comp O_x.continuous, ?_, ?_⟩
  · intro t u
    simp [A, map_smul, hA_hom]
  · intro u hu
    have hOu : ‖O_x u‖ ≤ r₀ := by rwa [O_x.norm_map]
    simpa [A, O_x.norm_map] using hA_bd2 (O_x u) hOu
  · intro u hu
    have hOu : ‖O_x u‖ ≤ r₀ := by rwa [O_x.norm_map]
    have hbd := hA_bd3 (O_x u) hOu
    rw [O_x.norm_map] at hbd
    have hp_open : P.toChart x ∈ P.chartOpen := P.chartCompact_subset hp_mem
    have hint_eq : (∫ s in (0 : ℝ)..1, g (s, (P.toChart x, O_x u))) =
        geodesicIntegral I α x (normalExp I x b u) := by
      have hbun_x : ∀ s : ℝ, g (s, (P.toChart x, O_x u)) =
          geodesicIntegrand I α (s, ⟨x, b.repr.symm u⟩) := by
        intro s
        dsimp only [g]
        rw [P.bundleMap_eq (P.toChart x) hp_open (O_x u)]
        congr 1
        dsimp only [O_x]
        generalize P.fromChart (P.toChart x) = q at hfrom ⊢
        subst hfrom
        simp
      simp_rw [hbun_x]
      have hv_inj : b.repr.symm u ∈ injBall I M x := by
        rw [mem_injBall, ← ofReal_norm, b.repr.symm.norm_map]
        exact (ENNReal.ofReal_le_ofReal hu).trans_lt hr₀_lt
      rw [normalExp_apply, geodesicIntegral_riemannianExp α hv_inj]
      simp only [geodesicIntegrand_def]
    have hL_eq : L₀ (P.toChart x) (O_x u) = α.1 x ![b.repr.symm u] := by
      dsimp only [L₀, O_x]
      generalize P.fromChart (P.toChart x) = q at hfrom ⊢
      subst hfrom
      simp
    rwa [hint_eq, hL_eq] at hbd

omit [FiniteDimensional ℝ E] [ModelWithCorners.Boundaryless I] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem tangent_inner_congr {x y : M} (hxy : x = y)
    {u₁ v₁ : TangentSpace I x} {u₂ v₂ : TangentSpace I y}
    (hu : (u₁ : E) = (u₂ : E)) (hv : (v₁ : E) = (v₂ : E)) :
    ⟪u₁, v₁⟫ = ⟪u₂, v₂⟫ := by
  subst hxy
  exact congrArg₂ (inner ℝ) hu hv

omit [IsRiemannianManifold I M] in
private theorem normalJacobian_congr (x : M)
    (b₁ b₂ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    {u₁ u₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (h : b₁.repr.symm u₁ = b₂.repr.symm u₂) :
    normalJacobian I x b₁ u₁ = normalJacobian I x b₂ u₂ := by
  rw [normalJacobian_eq_normDet, normalJacobian_eq_normDet]
  exact congrArg (fun v ↦ LinearMap.normDet (U := TangentSpace I x)
    (mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) v).toLinearMap) h

/-- Uniform quadratic normal-coordinate bound on `normalJacobian` across all `x : M` and all
orthonormal bases `b` of `TangentSpace I x` (`circular-convergence.tex`, lines 121–125 and 222). -/
theorem exists_uniform_normalJacobian_bound {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      ∀ u, ‖u‖ ≤ r₀ → |normalJacobian I x b u - 1| ≤ C * ‖u‖ ^ 2 := by
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  let eb := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  refine exists_uniform_of_local
    (P := fun C x ↦ ∀ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x),
      ∀ u, ‖u‖ ≤ r₀ → |normalJacobian I x b u - 1| ≤ C * ‖u‖ ^ 2)
    (fun {C₁ C₂} hle {x} hx b u hu ↦
      (hx b u hu).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)))
    (fun x₀ ↦ ?_)
  obtain ⟨P⟩ := nonempty_localNormalPatch (I := I) (M := M) x₀ hr₀ hr₀_inj
  let E_map : E × V → M :=
    fun z ↦ TauCeti.Manifold.riemannianExp I M (P.bundleMap z).proj (P.bundleMap z).2
  have hΩ_open : IsOpen (P.chartOpen ×ˢ (univ : Set V)) := P.isOpen_chartOpen.prod isOpen_univ
  have hE_smooth : ContMDiffOn 𝓘(ℝ, E × V) I ∞ E_map (P.chartOpen ×ˢ univ) :=
    (contMDiff_riemannianExp_tangentBundle_of_compact (I := I) (M := M)).comp_contMDiffOn
      P.contMDiffOn_bundleMap
  let G_entry (i j : Fin d) (z : E × V) : ℝ :=
    ⟪mfderiv 𝓘(ℝ, E × V) I E_map z (0, eb i), mfderiv 𝓘(ℝ, E × V) I E_map z (0, eb j)⟫
  have hG_smooth : ∀ i j : Fin d, ContDiffOn ℝ ∞ (G_entry i j) (P.chartOpen ×ˢ univ) :=
    fun i j ↦ hE_smooth.contDiffOn_inner_mfderiv (m := ∞) (by simp) hΩ_open (0, eb i) (0, eb j)
  let detG (z : E × V) : ℝ :=
    ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, G_entry (σ i) i z
  have hdet_smooth : ContDiffOn ℝ 2 detG (P.chartOpen ×ˢ Metric.ball 0 (2 * r₀)) := by
    have hdet_inf : ContDiffOn ℝ ∞ detG (P.chartOpen ×ˢ univ) :=
      ContDiffOn.sum fun σ _ ↦
        contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hG_smooth (σ i) i)
    exact (hdet_inf.mono (prod_mono Subset.rfl (subset_univ _))).of_le (by simp)
  have hslice_G : ∀ p ∈ P.chartOpen, ∀ (u : V) (i j : Fin d),
      G_entry i j (p, u) =
        ⟪mfderiv 𝓘(ℝ, V) I (normalExp I (P.fromChart p) (P.frameBasis (P.fromChart p))) u (eb i),
          mfderiv 𝓘(ℝ, V) I (normalExp I (P.fromChart p) (P.frameBasis (P.fromChart p))) u
            (eb j)⟫ := by
    intro p hp u i j
    let q : M := P.fromChart p
    let e_q := P.frameBasis q
    let ι_p : V → E × V := fun w ↦ (p, w)
    have hcomp_eq : normalExp I q e_q = E_map ∘ ι_p := by
      funext w
      dsimp only [Function.comp_apply, E_map, ι_p]
      rw [P.bundleMap_eq p hp w, normalExp_apply]
    have hι_diff : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E × V) ι_p u (ContinuousLinearMap.inr ℝ E V) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr
        ((hasFDerivAt_const p u).prodMk (hasFDerivAt_id u))
    have hE_at : MDifferentiableAt 𝓘(ℝ, E × V) I E_map (p, u) :=
      (hE_smooth.contMDiffAt (hΩ_open.mem_nhds ⟨hp, mem_univ u⟩)).mdifferentiableAt (by simp)
    have hmf_eq : ∀ v : V,
        mfderiv 𝓘(ℝ, V) I (normalExp I q e_q) u v = mfderiv 𝓘(ℝ, E × V) I E_map (p, u) (0, v) := by
      intro v
      rw [hcomp_eq]
      have hc := (hE_at.hasMFDerivAt.comp u hι_diff).mfderiv
      exact congrArg (fun L ↦ L v) hc
    exact tangent_inner_congr (congrFun hcomp_eq u).symm (hmf_eq (eb i)).symm (hmf_eq (eb j)).symm
  have hdet_eq_gram : ∀ p ∈ P.chartOpen, ∀ u : V,
      detG (p, u) = (Matrix.gram ℝ (fun i : Fin d ↦
        mfderiv 𝓘(ℝ, V) I (normalExp I (P.fromChart p) (P.frameBasis (P.fromChart p))) u
          (eb i))).det := by
    intro p hp u
    rw [Matrix.det_apply]
    dsimp only [detG]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.gram_apply, hslice_G p hp u (σ i) i]
  have hG_pb : ∀ p ∈ P.chartOpen, ∀ (u : V) (i j : Fin d),
      G_entry i j (p, u) =
        TauCeti.Manifold.riemannianExpPullbackMetric I M (P.fromChart p)
          ((P.frameBasis (P.fromChart p)).repr.symm u)
          ((P.frameBasis (P.fromChart p)) i) ((P.frameBasis (P.fromChart p)) j) := by
    intro p hp u i j
    let q : M := P.fromChart p
    let e_q := P.frameBasis q
    rw [hslice_G p hp u i j]
    let A : V ≃L[ℝ] TangentSpace I q := e_q.repr.symm.toContinuousLinearEquiv
    have hA_diff : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, TangentSpace I q) A u A.toContinuousLinearMap :=
      hasMFDerivAt_iff_hasFDerivAt.mpr A.toContinuousLinearMap.hasFDerivAt
    have hexp_smooth : ContMDiff 𝓘(ℝ, TangentSpace I q) I ∞
        (TauCeti.Manifold.riemannianExp I M q) := by
      rw [← contMDiffOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_compactSpace (I := I) q]
      exact TauCeti.Manifold.contMDiffOn_riemannianExp q
    have hexp_at : MDifferentiableAt 𝓘(ℝ, TangentSpace I q) I
        (TauCeti.Manifold.riemannianExp I M q) (A u) :=
      hexp_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hmf_A : ∀ k : Fin d,
        mfderiv 𝓘(ℝ, V) I (normalExp I q e_q) u (eb k) =
          mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q)
            (e_q.repr.symm u) (e_q k) := by
      intro k
      rw [normalExp_def]
      change mfderiv 𝓘(ℝ, V) I (TauCeti.Manifold.riemannianExp I M q ∘ A) u (eb k) = _
      have hc := (hexp_at.hasMFDerivAt.comp u hA_diff).mfderiv
      have happ : mfderiv 𝓘(ℝ, V) I (TauCeti.Manifold.riemannianExp I M q ∘ A) u (eb k) =
          mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q)
            (A u) (A (eb k)) :=
        congrArg (fun L ↦ L (eb k)) hc
      have hAk : e_q.repr.symm (eb k) = e_q k := by
        apply e_q.repr.injective
        rw [e_q.repr.apply_symm_apply]
        ext n
        rw [e_q.repr_apply_apply]
        simp [eb, EuclideanSpace.basisFun_apply, orthonormal_iff_ite.mp e_q.orthonormal, eq_comm]
      exact happ.trans (congrArg
        (mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q) (e_q.repr.symm u))
        hAk)
    change _ = TauCeti.Manifold.riemannianExpPullbackMetric I M q (e_q.repr.symm u) (e_q i) (e_q j)
    rw [TauCeti.Manifold.riemannianExpPullbackMetric_apply]
    exact tangent_inner_congr (normalExp_apply I q e_q u) (hmf_A i) (hmf_A j)
  have hdet0 : ∀ p ∈ P.chartCompact, detG (p, 0) = 1 := by
    intro p hp
    have hp_open : p ∈ P.chartOpen := P.chartCompact_subset hp
    rw [hdet_eq_gram p hp_open 0]
    have hjac0 := normalJacobian_zero (I := I) (P.fromChart p) (P.frameBasis (P.fromChart p))
    rw [normalJacobian_def, TauCeti.riemannianJacobian_eq_sqrt_det_gram] at hjac0
    have hnn : 0 ≤ (Matrix.gram ℝ (fun i : Fin d ↦
        mfderiv 𝓘(ℝ, V) I (normalExp I (P.fromChart p) (P.frameBasis (P.fromChart p))) 0
          (eb i))).det :=
      (Matrix.posSemidef_gram ℝ _).det_nonneg
    have hsq := congrArg (· ^ 2) hjac0
    rw [Real.sq_sqrt hnn, one_pow] at hsq
    exact hsq
  have hfderiv_det0 : ∀ p ∈ P.chartCompact, ∀ u : V, fderiv ℝ detG (p, 0) (0, u) = 0 := by
    intro p hp u
    have hp_open : p ∈ P.chartOpen := P.chartCompact_subset hp
    let q : M := P.fromChart p
    let e_q := P.frameBasis q
    have hG_deriv0 :
        ∀ i j : Fin d, HasFDerivAt (fun w : V ↦ G_entry i j (p, w)) (0 : V →L[ℝ] ℝ) 0 := by
      intro i j
      have hfn : (fun w : V ↦ G_entry i j (p, w)) =
          fun w : V ↦ TauCeti.Manifold.riemannianExpPullbackMetric I M q (e_q.repr.symm w)
            (e_q i) (e_q j) :=
        funext fun w ↦ hG_pb p hp_open w i j
      rw [hfn]
      have hpb :=
        (TauCeti.Manifold.contDiffAt_riemannianExpPullbackMetric (I := I) q).differentiableAt
          (by simp)
      let eval_ij : (TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (e_q j)).comp
          (ContinuousLinearMap.apply ℝ (TangentSpace I q →L[ℝ] ℝ) (e_q i))
      let A : V →L[ℝ] TangentSpace I q :=
        e_q.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hpb0 : HasFDerivAt (TauCeti.Manifold.riemannianExpPullbackMetric I M q)
          (0 : TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) (A 0) := by
        rw [map_zero, ← TauCeti.Manifold.fderiv_riemannianExpPullbackMetric_zero (I := I) q]
        exact hpb.hasFDerivAt
      have hcomp := (eval_ij.hasFDerivAt.comp (A 0) hpb0).comp 0 A.hasFDerivAt
      simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at hcomp
      exact hcomp
    have hslice_det0 : HasFDerivAt (fun w : V ↦ detG (p, w)) (0 : V →L[ℝ] ℝ) 0 := by
      have hsum : HasFDerivAt
          (fun w : V ↦ ∑ σ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, G_entry (σ i) i (p, w))
          (∑ _σ : Equiv.Perm (Fin d), (0 : V →L[ℝ] ℝ)) 0 := by
        refine HasFDerivAt.fun_sum fun σ _ ↦ ?_
        have hprod : ∀ s : Finset (Fin d),
            HasFDerivAt (fun w : V ↦ ∏ i ∈ s, G_entry (σ i) i (p, w)) (0 : V →L[ℝ] ℝ) 0 :=
          fun s ↦ Finset.induction_on s
            (by simpa using hasFDerivAt_const (1 : ℝ) (0 : V))
            (fun a s ha ih ↦ by
              simpa [Finset.prod_insert ha] using (hG_deriv0 (σ a) a).fun_mul ih)
        simpa using (hprod Finset.univ).const_mul (((Equiv.Perm.sign σ : ℤ) : ℝ))
      simpa [detG] using hsum
    have hdet_diff : DifferentiableAt ℝ detG (p, 0) :=
      (hdet_smooth.contDiffAt ((P.isOpen_chartOpen.prod Metric.isOpen_ball).mem_nhds
        ⟨hp_open, mem_ball_zero_iff.mpr (by simp; linarith)⟩)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun w : V ↦ (p, w)) (ContinuousLinearMap.inr ℝ E V) 0 :=
      (hasFDerivAt_const p (0 : V)).prodMk (hasFDerivAt_id (0 : V))
    have hcomp2 := hdet_diff.hasFDerivAt.comp 0 hinr
    have heq_clm := hcomp2.unique hslice_det0
    exact congrArg (fun L ↦ L u) heq_clm
  obtain ⟨C₀, hC₀_nonneg, hC₀_tay⟩ := taylor_order2_prod_bound
    P.isOpen_chartOpen P.isCompact_chartCompact P.chartCompact_subset hr₀ hdet_smooth
  refine ⟨P.nbhd, P.isOpen_nbhd, P.mem_nbhd, C₀, hC₀_nonneg, fun x hx b u hu ↦ ?_⟩
  have hp_mem : P.toChart x ∈ P.chartCompact := P.toChart_mem x hx
  have hp_open : P.toChart x ∈ P.chartOpen := P.chartCompact_subset hp_mem
  have hfrom : P.fromChart (P.toChart x) = x := P.fromChart_toChart x hx
  let O_x : V ≃ₗᵢ[ℝ] V := b.repr.symm.trans
    ((LinearIsometryEquiv.refl ℝ (TangentSpace I x)).trans
      (by rw [← hfrom]; exact (P.frameBasis (P.fromChart (P.toChart x))).repr))
  have hOu : ‖O_x u‖ ≤ r₀ := by rwa [O_x.norm_map]
  have hbd := hC₀_tay (P.toChart x) hp_mem (O_x u) hOu
  rw [hdet0 (P.toChart x) hp_mem, hfderiv_det0 (P.toChart x) hp_mem (O_x u), sub_zero,
    O_x.norm_map] at hbd
  have hjac_eq : normalJacobian I x b u = Real.sqrt (detG (P.toChart x, O_x u)) := by
    rw [hdet_eq_gram (P.toChart x) hp_open (O_x u),
      ← TauCeti.riemannianJacobian_eq_sqrt_det_gram, ← normalJacobian_def]
    dsimp only [O_x]
    generalize P.fromChart (P.toChart x) = q at hfrom ⊢
    subst hfrom
    refine normalJacobian_congr q b (P.frameBasis q) ?_
    simp
  have hdet_nn : 0 ≤ detG (P.toChart x, O_x u) := by
    rw [hdet_eq_gram (P.toChart x) hp_open (O_x u)]
    exact (Matrix.posSemidef_gram ℝ _).det_nonneg
  rw [hjac_eq]
  exact (abs_sqrt_sub_one_le hdet_nn).trans hbd

/-- Uniform order-$2$ normal-coordinate Taylor expansion of a $C^2$ function
$\pi \colon M \to \mathbb{R}$ across all `x : M` and all orthonormal bases `b` of
`TangentSpace I x` (`circular-convergence.tex`, lines 222–229). -/
theorem exists_uniform_density_taylor {«π» : M → ℝ} (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ,
        ∀ u, ‖u‖ ≤ r₀ → |«π» (normalExp I x b u) - «π» x - L u| ≤ C * ‖u‖ ^ 2 := by
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  refine exists_uniform_of_local
    (P := fun C x ↦ ∀ b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x),
      ∃ L : V →L[ℝ] ℝ, ∀ u, ‖u‖ ≤ r₀ → |«π» (normalExp I x b u) - «π» x - L u| ≤ C * ‖u‖ ^ 2)
    (fun {C₁ C₂} hle {x} hx b ↦ by
      obtain ⟨L, hL⟩ := hx b
      exact ⟨L, fun u hu ↦ (hL u hu).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩)
    (fun x₀ ↦ ?_)
  obtain ⟨P⟩ := nonempty_localNormalPatch (I := I) (M := M) x₀ hr₀ hr₀_inj
  let E_map : E × V → M :=
    fun z ↦ TauCeti.Manifold.riemannianExp I M (P.bundleMap z).proj (P.bundleMap z).2
  have hE_smooth : ContMDiffOn 𝓘(ℝ, E × V) I 2 E_map (P.chartOpen ×ˢ Metric.ball 0 (2 * r₀)) :=
    (((contMDiff_riemannianExp_tangentBundle_of_compact (I := I) (M := M)).comp_contMDiffOn
      P.contMDiffOn_bundleMap).mono
      (prod_mono Subset.rfl (subset_univ _))).of_le (by simp)
  let H_pi : E × V → ℝ := fun z ↦ «π» (E_map z)
  have hH_smooth : ContDiffOn ℝ 2 H_pi (P.chartOpen ×ˢ Metric.ball 0 (2 * r₀)) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hπ.comp_contMDiffOn hE_smooth
  obtain ⟨C₀, hC₀_nonneg, hC₀_tay⟩ := taylor_order2_prod_bound
    P.isOpen_chartOpen P.isCompact_chartCompact P.chartCompact_subset hr₀ hH_smooth
  refine ⟨P.nbhd, P.isOpen_nbhd, P.mem_nbhd, C₀, hC₀_nonneg, fun x hx b ↦ ?_⟩
  have hp_mem : P.toChart x ∈ P.chartCompact := P.toChart_mem x hx
  have hp_open : P.toChart x ∈ P.chartOpen := P.chartCompact_subset hp_mem
  have hfrom : P.fromChart (P.toChart x) = x := P.fromChart_toChart x hx
  let O_x : V ≃ₗᵢ[ℝ] V := b.repr.symm.trans
    ((LinearIsometryEquiv.refl ℝ (TangentSpace I x)).trans
      (by rw [← hfrom]; exact (P.frameBasis (P.fromChart (P.toChart x))).repr))
  let L_eq : V →L[ℝ] ℝ :=
    (fderiv ℝ H_pi (P.toChart x, 0)).comp (ContinuousLinearMap.inr ℝ E V)
  let L : V →L[ℝ] ℝ := L_eq.comp O_x.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨L, fun u hu ↦ ?_⟩
  have hOu : ‖O_x u‖ ≤ r₀ := by rwa [O_x.norm_map]
  have hbd := hC₀_tay (P.toChart x) hp_mem (O_x u) hOu
  rw [O_x.norm_map] at hbd
  have hH0 : H_pi (P.toChart x, 0) = «π» x := by
    dsimp only [H_pi, E_map]
    rw [P.bundleMap_eq (P.toChart x) hp_open 0, map_zero]
    dsimp only
    rw [TauCeti.Manifold.riemannianExp_zero, hfrom]
  have hHu : H_pi (P.toChart x, O_x u) = «π» (normalExp I x b u) := by
    dsimp only [H_pi, E_map]
    rw [P.bundleMap_eq (P.toChart x) hp_open (O_x u), normalExp_apply]
    congr 1
    dsimp only [O_x]
    generalize P.fromChart (P.toChart x) = q at hfrom ⊢
    subst hfrom
    simp
  have hLu : fderiv ℝ H_pi (P.toChart x, 0) (0, O_x u) = L u := rfl
  rwa [hHu, hH0, hLu] at hbd

/-- Uniform order-$2$ normal-coordinate Taylor expansion of the Jacobian-weighted density
`u ↦ π (normalExp I x b u) * normalJacobian I x b u` (`circular-convergence.tex`,
eq. (224)–(229)). -/
theorem exists_uniform_density_mul_normalJacobian_taylor {«π» : M → ℝ}
    (hπ : ContMDiff I 𝓘(ℝ, ℝ) 2 «π») {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal (2 * r₀) < TauCeti.Manifold.injectivityRadius I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M)
      (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      ∃ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ,
        ∀ u, ‖u‖ ≤ r₀ →
          |«π» (normalExp I x b u) * normalJacobian I x b u - «π» x - L u| ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_density_taylor (I := I) hπ hr₀ hr₀_inj
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_uniform_normalJacobian_bound (I := I) (M := M) hr₀ hr₀_inj
  obtain ⟨M_pi, hM_pi⟩ := isCompact_univ.exists_bound_of_continuousOn hπ.continuous.continuousOn
  let B_pi : ℝ := max M_pi 0
  have hB_nn : 0 ≤ B_pi := le_max_right _ _
  refine ⟨C₁ + B_pi * C₂, add_nonneg hC₁_nn (mul_nonneg hB_nn hC₂_nn), fun x b ↦ ?_⟩
  obtain ⟨L, hL⟩ := hC₁ x b
  refine ⟨L, fun u hu ↦ ?_⟩
  have hπ_bd : |«π» (normalExp I x b u)| ≤ B_pi := by
    have h := hM_pi (normalExp I x b u) (mem_univ _)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hsplit : «π» (normalExp I x b u) * normalJacobian I x b u - «π» x - L u =
      («π» (normalExp I x b u) - «π» x - L u) +
        «π» (normalExp I x b u) * (normalJacobian I x b u - 1) := by ring
  rw [hsplit]
  calc |(«π» (normalExp I x b u) - «π» x - L u) +
          «π» (normalExp I x b u) * (normalJacobian I x b u - 1)|
      ≤ |«π» (normalExp I x b u) - «π» x - L u| +
          |«π» (normalExp I x b u)| * |normalJacobian I x b u - 1| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ C₁ * ‖u‖ ^ 2 + B_pi * (C₂ * ‖u‖ ^ 2) :=
        add_le_add (hL u hu) (mul_le_mul hπ_bd (hC₂ x b u hu) (abs_nonneg _) hB_nn)
    _ = (C₁ + B_pi * C₂) * ‖u‖ ^ 2 := by ring

end LocalFramePatch

end Papers.arxiv_2607_08230
