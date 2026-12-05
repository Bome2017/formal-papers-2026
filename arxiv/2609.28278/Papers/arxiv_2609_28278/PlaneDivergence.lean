module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.SurfaceVariation

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Plane Divergence Theorem, Smooth Immersion Regularity, and Covariant Green Identity

Two-dimensional divergence theorem on `Plane2`, `C^k` regularity helpers for the induced metric,
area density, unit normal, second fundamental form, and mean curvature, and covariant Green's
identity for `immersionLaplaceBeltrami` (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Plane divergence theorem**: `integral_div_plane2_eq_zero`.
- **Smoothness and regularity helpers**: `contDiffOn_inv_immersionMetric`,
  `contDiffOn_areaDensity`, `contDiffOn_unitNormal`, `contDiffOn_secondFundMatrix`,
  `continuousOn_twoMeanCurvature`, `contDiffOn_twoMeanCurvature`, `contDiff_normalVec`,
  `hasCompactSupport_normalVec`, `tsupport_normalVec_subset`.
- **Covariant Green's identity**: `integral_laplaceBeltrami_mul_eq_of_tsupport_subset`,
  `integral_laplaceBeltrami_eq_zero_of_tsupport_subset`.

## Source correspondence

- Section 2.1 (`\label{sec:variation}`, lines 100–135): divergence form of `Δ_g` and integration
  by parts `\int_U f Δ_g η dA = \int_U (Δ_g f) η dA`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Topology

/-! ### Plane divergence theorem -/

private noncomputable def prodToPlane2 (p : ℝ × ℝ) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

private noncomputable def prodToPlane2CLM : ℝ × ℝ →L[ℝ] Plane2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planeBasisVec 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planeBasisVec 1)

private lemma prodToPlane2_eq_clm (p : ℝ × ℝ) : prodToPlane2 p = prodToPlane2CLM p := by
  ext i
  fin_cases i <;> simp [prodToPlane2, prodToPlane2CLM]

private noncomputable def prodToPlane2ME : ℝ × ℝ ≃ᵐ Plane2 :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToPlane2_eq_me (p : ℝ × ℝ) : prodToPlane2 p = prodToPlane2ME p := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_prodToPlane2ME :
    MeasurePreserving prodToPlane2ME volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma prodToPlane2CLM_basis :
    prodToPlane2CLM (1, 0) = planeBasisVec 0 ∧ prodToPlane2CLM (0, 1) = planeBasisVec 1 := by
  constructor <;> simp [prodToPlane2CLM]

private lemma norm_le_prodToPlane2 (p : ℝ × ℝ) :
    |p.1| ≤ ‖prodToPlane2 p‖ ∧ |p.2| ≤ ‖prodToPlane2 p‖ := by
  refine ⟨?_, ?_⟩
  · have h0 := PiLp.norm_apply_le (prodToPlane2 p) 0
    simpa [prodToPlane2, Real.norm_eq_abs] using h0
  · have h1 := PiLp.norm_apply_le (prodToPlane2 p) 1
    simpa [prodToPlane2, Real.norm_eq_abs] using h1

/-- Two-dimensional divergence theorem on `Plane2` for `C¹` compactly supported vector fields
`(F₀, F₁)`: `∫ (∂₀ F₀ + ∂₁ F₁) = 0`. -/
theorem integral_div_plane2_eq_zero {F₀ F₁ : Plane2 → ℝ}
    (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁)
    (hc₀ : HasCompactSupport F₀) (hc₁ : HasCompactSupport F₁) :
    ∫ x : Plane2, (fderiv ℝ F₀ x (planeBasisVec 0) + fderiv ℝ F₁ x (planeBasisVec 1)) = 0 := by
  have hU := hc₀.isCompact.union hc₁.isCompact
  obtain ⟨R, hR⟩ := hU.isBounded.subset_ball (0 : Plane2)
  have hRpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  set M : ℝ := max R 1
  have hsub : tsupport F₀ ∪ tsupport F₁ ⊆ Metric.ball (0 : Plane2) M :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let f : ℝ × ℝ → ℝ := fun p ↦ F₀ (prodToPlane2 p)
  let g : ℝ × ℝ → ℝ := fun p ↦ F₁ (prodToPlane2 p)
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ F₀ (prodToPlane2 p)).comp prodToPlane2CLM
  let g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ F₁ (prodToPlane2 p)).comp prodToPlane2CLM
  have hf_diff : ∀ p : ℝ × ℝ, HasFDerivAt f (f' p) p := fun p ↦ by
    have h1 := ((hF₀.differentiable one_ne_zero (prodToPlane2CLM p)).hasFDerivAt).comp p
      prodToPlane2CLM.hasFDerivAt
    have hfun : f = F₀ ∘ prodToPlane2CLM := funext fun q ↦ by simp [f, prodToPlane2_eq_clm]
    have hf' : f' p = (fderiv ℝ F₀ (prodToPlane2CLM p)).comp prodToPlane2CLM := by
      simp [f', prodToPlane2_eq_clm]
    rw [hfun, hf']
    exact h1
  have hg_diff : ∀ p : ℝ × ℝ, HasFDerivAt g (g' p) p := fun p ↦ by
    have h1 := ((hF₁.differentiable one_ne_zero (prodToPlane2CLM p)).hasFDerivAt).comp p
      prodToPlane2CLM.hasFDerivAt
    have hfun : g = F₁ ∘ prodToPlane2CLM := funext fun q ↦ by simp [g, prodToPlane2_eq_clm]
    have hg' : g' p = (fderiv ℝ F₁ (prodToPlane2CLM p)).comp prodToPlane2CLM := by
      simp [g', prodToPlane2_eq_clm]
    rw [hfun, hg']
    exact h1
  have hdiv_eval : ∀ p : ℝ × ℝ,
      f' p (1, 0) + g' p (0, 1) =
        fderiv ℝ F₀ (prodToPlane2 p) (planeBasisVec 0) +
          fderiv ℝ F₁ (prodToPlane2 p) (planeBasisVec 1) := fun p ↦ by
    simp [f', g', prodToPlane2CLM_basis]
  have hdiv_cont : Continuous (fun p : ℝ × ℝ ↦ f' p (1, 0) + g' p (0, 1)) := by
    have hp : Continuous prodToPlane2 := by
      have heq : prodToPlane2 = prodToPlane2CLM := funext prodToPlane2_eq_clm
      rw [heq]; exact prodToPlane2CLM.continuous
    have hcF₀ : Continuous (fderiv ℝ F₀) := hF₀.continuous_fderiv one_ne_zero
    have hcF₁ : Continuous (fderiv ℝ F₁) := hF₁.continuous_fderiv one_ne_zero
    exact ((hcF₀.comp hp).clm_apply continuous_const).add
      ((hcF₁.comp hp).clm_apply continuous_const)
  have hpc : Continuous prodToPlane2 := by
    have heq : prodToPlane2 = prodToPlane2CLM := funext prodToPlane2_eq_clm
    rw [heq]; exact prodToPlane2CLM.continuous
  have hle : -M ≤ M := by linarith
  have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ f' p (1, 0) + g' p (0, 1))
      (uIcc (-M) M ×ˢ uIcc (-M) M) volume := by
    rw [uIcc_of_le hle]
    exact hdiv_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hbox := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt f g f' g' (-M) (-M) M M
    (hF₀.continuous.comp hpc).continuousOn (hF₁.continuous.comp hpc).continuousOn
    (fun p _ ↦ hf_diff p) (fun p _ ↦ hg_diff p) hint_box
  have hf_bdry : ∀ s : ℝ, ∀ y : ℝ, |s| = M → f (s, y) = 0 := fun s y hs ↦ by
    have hnorm : M ≤ ‖prodToPlane2 (s, y)‖ := by
      rw [← hs]; exact (norm_le_prodToPlane2 (s, y)).1
    have hnot : prodToPlane2 (s, y) ∉ tsupport F₀ := fun hmem ↦ by
      have hb := hsub (Or.inl hmem)
      rw [Metric.mem_ball, dist_zero_right] at hb
      linarith
    exact image_eq_zero_of_notMem_tsupport (f := F₀) hnot
  have hg_bdry : ∀ x s : ℝ, |s| = M → g (x, s) = 0 := fun x s hs ↦ by
    have hnorm : M ≤ ‖prodToPlane2 (x, s)‖ := by
      rw [← hs]; exact (norm_le_prodToPlane2 (x, s)).2
    have hnot : prodToPlane2 (x, s) ∉ tsupport F₁ := fun hmem ↦ by
      have hb := hsub (Or.inr hmem)
      rw [Metric.mem_ball, dist_zero_right] at hb
      linarith
    exact image_eq_zero_of_notMem_tsupport (f := F₁) hnot
  have hzero_box :
      (∫ x in (-M)..M, ∫ y in (-M)..M, f' (x, y) (1, 0) + g' (x, y) (0, 1)) = 0 := by
    rw [hbox]
    have ig1 : (∫ x in (-M)..M, g (x, M)) = 0 := by
      rw [intervalIntegral.integral_congr fun x _ ↦ hg_bdry x M (abs_of_pos hRpos),
        intervalIntegral.integral_zero]
    have ig2 : (∫ x in (-M)..M, g (x, -M)) = 0 := by
      have hg2 : ∀ x ∈ Set.uIcc (-M) M, g (x, -M) = 0 := fun x _ ↦
        hg_bdry x (-M) (by rw [abs_neg, abs_of_pos hRpos])
      rw [intervalIntegral.integral_congr hg2, intervalIntegral.integral_zero]
    have if1 : (∫ y in (-M)..M, f (M, y)) = 0 := by
      rw [intervalIntegral.integral_congr fun y _ ↦ hf_bdry M y (abs_of_pos hRpos),
        intervalIntegral.integral_zero]
    have if2 : (∫ y in (-M)..M, f (-M, y)) = 0 := by
      have hf2 : ∀ y ∈ Set.uIcc (-M) M, f (-M, y) = 0 := fun y _ ↦
        hf_bdry (-M) y (by rw [abs_neg, abs_of_pos hRpos])
      rw [intervalIntegral.integral_congr hf2, intervalIntegral.integral_zero]
    rw [ig1, ig2, if1, if2]
    ring
  have hsupp_div : ∀ x : Plane2, x ∉ Metric.ball (0 : Plane2) M →
      fderiv ℝ F₀ x (planeBasisVec 0) + fderiv ℝ F₁ x (planeBasisVec 1) = 0 := by
    intro x hx
    have h0 : F₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hx (hsub (Or.inl hm)))
    have h1 : F₁ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hx (hsub (Or.inr hm)))
    simp [h0.fderiv_eq, h1.fderiv_eq]
  have hsupp_box : ∀ p : ℝ × ℝ, p ∉ Icc (-M) M ×ˢ Icc (-M) M →
      f' p (1, 0) + g' p (0, 1) = 0 := by
    intro p hp
    rw [hdiv_eval]
    refine hsupp_div (prodToPlane2 p) fun hmem ↦ hp ?_
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hle_p := norm_le_prodToPlane2 p
    exact ⟨abs_le.mp (hle_p.1.trans hmem.le), abs_le.mp (hle_p.2.trans hmem.le)⟩
  have hplane_eq :
      ∫ x : Plane2, (fderiv ℝ F₀ x (planeBasisVec 0) + fderiv ℝ F₁ x (planeBasisVec 1)) =
        ∫ p : ℝ × ℝ, (f' p (1, 0) + g' p (0, 1)) := by
    rw [← volume_preserving_prodToPlane2ME.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← prodToPlane2_eq_me, hdiv_eval]
  rw [hplane_eq]
  have hset_eq :
      ∫ p : ℝ × ℝ, (f' p (1, 0) + g' p (0, 1)) =
        ∫ p in Icc (-M) M ×ˢ Icc (-M) M, (f' p (1, 0) + g' p (0, 1)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ hsupp_box p hp).symm
  rw [hset_eq, Measure.volume_eq_prod, setIntegral_prod _
    (hdiv_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  have hinterval :
      (∫ x in Icc (-M) M, ∫ y in Icc (-M) M, f' (x, y) (1, 0) + g' (x, y) (0, 1)) =
        ∫ x in (-M)..M, ∫ y in (-M)..M, f' (x, y) (1, 0) + g' (x, y) (0, 1) := by
    simp only [intervalIntegral.integral_of_le hle,
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  rw [hinterval, hzero_box]

/-! ### Smoothness and regularity of immersion geometric quantities -/

private lemma contDiffAt_space3Cross_plane {u v : Plane2 → Space3} {x : Plane2}
    {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ space3Cross (u y) (v y)) x := by
  have hcomp : ∀ (f : Plane2 → Space3) (hf : ContDiffAt ℝ n f x) (c : Fin 3),
      ContDiffAt ℝ n (fun y ↦ f y c) x := by
    intro f hf c
    let hproj : Space3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    have hfun : (fun y ↦ f y c) = fun y ↦ hproj (f y) := rfl
    rw [hfun]
    exact hproj.contDiff.contDiffAt.comp x hf
  have hc : (fun y ↦ space3Cross (u y) (v y)) = fun y ↦
      ((u y 1 * v y 2 - u y 2 * v y 1) • space3Vec 1 0 0 +
        (u y 2 * v y 0 - u y 0 * v y 2) • space3Vec 0 1 0) +
        (u y 0 * v y 1 - u y 1 * v y 0) • space3Vec 0 0 1 := by
    ext y i
    fin_cases i <;> simp [space3Cross_def]
  rw [hc]
  exact (((((hcomp u hu 1).mul (hcomp v hv 2)).sub ((hcomp u hu 2).mul (hcomp v hv 1))).smul
      contDiffAt_const).add
    ((((hcomp u hu 2).mul (hcomp v hv 0)).sub ((hcomp u hu 0).mul (hcomp v hv 2))).smul
      contDiffAt_const)).add
    ((((hcomp u hu 0).mul (hcomp v hv 1)).sub ((hcomp u hu 1).mul (hcomp v hv 0))).smul
      contDiffAt_const)

/-- `C^1` regularity on an open set `U` of the inverse metric `(g(x))⁻¹`. -/
theorem contDiffOn_inv_immersionMetric {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hdet : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun y ↦ (immersionMetric X y)⁻¹ i j) U := by
  intro i j x hx
  have hXat : ContDiffAt ℝ 2 X x := hX.contDiffAt (hU.mem_nhds hx)
  have hfX : ContDiffAt ℝ 1 (fderiv ℝ X) x := hXat.fderiv_right (by norm_num)
  have hg : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun y ↦ immersionMetric X y a b) x := fun a b ↦ by
    have hfn : (fun y ↦ immersionMetric X y a b) =
        fun y ↦ inner ℝ (fderiv ℝ X y (planeBasisVec a)) (fderiv ℝ X y (planeBasisVec b)) :=
      funext fun y ↦ immersionMetric_apply X y a b
    rw [hfn]
    exact (hfX.clm_apply contDiffAt_const).inner ℝ (hfX.clm_apply contDiffAt_const)
  have hdet_cd : ContDiffAt ℝ 1 (fun y ↦ (immersionMetric X y).det) x := by
    have hd : (fun y ↦ (immersionMetric X y).det) =
        fun y ↦ immersionMetric X y 0 0 * immersionMetric X y 1 1 -
          immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
      funext fun y ↦ Matrix.det_fin_two (immersionMetric X y)
    rw [hd]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hdet0 : (immersionMetric X x).det ≠ 0 :=
    ((det_immersionMetric_pos_iff X x).mpr (hdet x hx)).ne'
  have hev_det : ∀ᶠ y in 𝓝 x, (immersionMetric X y).det ≠ 0 :=
    (hdet_cd.continuousAt).eventually_ne hdet0
  have hev_eq : (fun y ↦ (immersionMetric X y)⁻¹ i j) =ᶠ[𝓝 x]
      fun y ↦ (immersionMetric X y).det⁻¹ *
        (!![immersionMetric X y 1 1, -immersionMetric X y 0 1;
          -immersionMetric X y 1 0, immersionMetric X y 0 0] i j) := by
    filter_upwards [hev_det] with y _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply,
      smul_eq_mul]
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev_eq).contDiffWithinAt
  refine (hdet_cd.inv hdet0).mul ?_
  fin_cases i <;> fin_cases j
  · exact hg 1 1
  · exact (hg 0 1).neg
  · exact (hg 1 0).neg
  · exact hg 0 0

/-- `C^n` regularity of `areaDensity X` on an open nondegenerate domain `U`. -/
theorem contDiffOn_areaDensity {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ (n + 1) X U)
    (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContDiffOn ℝ n (areaDensity X) U := by
  intro x hxU
  have hXat : ContDiffAt ℝ (n + 1) X x := hX.contDiffAt (hU.mem_nhds hxU)
  have hf : ContDiffAt ℝ n (fderiv ℝ X) x := hXat.fderiv_right (by simp)
  have hg : ∀ i j : Fin 2, ContDiffAt ℝ n (fun y ↦ immersionMetric X y i j) x := fun i j ↦ by
    have hmi : (fun y ↦ immersionMetric X y i j) =
        fun y ↦ inner ℝ (fderiv ℝ X y (planeBasisVec i)) (fderiv ℝ X y (planeBasisVec j)) :=
      funext fun y ↦ immersionMetric_apply X y i j
    rw [hmi]
    exact (hf.clm_apply contDiffAt_const).inner ℝ (hf.clm_apply contDiffAt_const)
  have hd : (fun y ↦ (immersionMetric X y).det) =
      fun y ↦ immersionMetric X y 0 0 * immersionMetric X y 1 1 -
        immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
    funext fun y ↦ Matrix.det_fin_two (immersionMetric X y)
  have hdet : ContDiffAt ℝ n (fun y ↦ (immersionMetric X y).det) x := by
    rw [hd]; exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hsqrt : ContDiffAt ℝ n (fun y ↦ Real.sqrt (immersionMetric X y).det) x :=
    hdet.sqrt ((det_immersionMetric_pos_iff X x).mpr (hx x hxU)).ne'
  have hfun : areaDensity X = fun y ↦ Real.sqrt (immersionMetric X y).det :=
    funext (areaDensity_eq_sqrt_det X)
  rw [hfun]
  exact hsqrt.contDiffWithinAt

/-- `C^n` regularity of `unitNormal X` on an open nondegenerate domain `U`. -/
theorem contDiffOn_unitNormal {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ (n + 1) X U)
    (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContDiffOn ℝ n (unitNormal X) U := by
  intro x hxU
  have hXat : ContDiffAt ℝ (n + 1) X x := hX.contDiffAt (hU.mem_nhds hxU)
  have hf : ContDiffAt ℝ n (fderiv ℝ X) x := hXat.fderiv_right (by simp)
  have hρ := (contDiffOn_areaDensity hU hX hx).contDiffAt (hU.mem_nhds hxU)
  have hfun : unitNormal X = fun y ↦ (areaDensity X y)⁻¹ •
      space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1)) :=
    funext (unitNormal_def X)
  rw [hfun]
  exact ((hρ.inv (hx x hxU)).smul
    (contDiffAt_space3Cross_plane (hf.clm_apply contDiffAt_const)
      (hf.clm_apply contDiffAt_const))).contDiffWithinAt

/-- `C^2` regularity of `secondFundMatrix X` for a `C^4` immersion on `U`. -/
theorem contDiffOn_secondFundMatrix {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 4 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ secondFundMatrix X y i j) U := by
  intro i j x hxU
  have hyU := hU.mem_nhds hxU
  have hX3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) X U := by
    have hle : ((2 : WithTop ℕ∞) + 1) ≤ 4 := by norm_num
    exact hX.of_le hle
  have hn := (contDiffOn_unitNormal hU hX3 hx).contDiffAt hyU
  have hf2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) y
      (planeBasisVec i)) x := by
    have hXat := hX.contDiffAt hyU
    have h1 : ContDiffAt ℝ 3 (fderiv ℝ X) x := hXat.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 3 (fun z ↦ fderiv ℝ X z (planeBasisVec j)) x :=
      h1.clm_apply contDiffAt_const
    have h3 : ContDiffAt ℝ 2 (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j))) x :=
      h2.fderiv_right (by norm_num)
    exact h3.clm_apply contDiffAt_const
  have hfun : (fun y ↦ secondFundMatrix X y i j) = fun y ↦
      inner ℝ (unitNormal X y)
        (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) y (planeBasisVec i)) :=
    funext fun y ↦ secondFundMatrix_apply X y i j
  rw [hfun]
  exact (hn.inner ℝ hf2).contDiffWithinAt

/-- Continuity of `twoMeanCurvature X` on `U` for a `C^2` immersion on `U`. -/
theorem continuousOn_twoMeanCurvature {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContinuousOn (twoMeanCurvature X) U := by
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hn := (contDiffOn_unitNormal hU hX_sum hx).continuousOn
  have hginv := fun i j ↦ (contDiffOn_inv_immersionMetric hU hX hx i j).continuousOn
  have hh : ∀ i j : Fin 2, ContinuousOn (fun y ↦ secondFundMatrix X y i j) U := by
    intro i j x hxU
    have hyU := hU.mem_nhds hxU
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ X) x := (hX.contDiffAt hyU).fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ X z (planeBasisVec j)) x :=
      h1.clm_apply contDiffAt_const
    have h3 : ContDiffAt ℝ 0 (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j))) x :=
      h2.fderiv_right (by norm_num)
    have hfun : (fun y ↦ secondFundMatrix X y i j) = fun y ↦
        inner ℝ (unitNormal X y)
          (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) y (planeBasisVec i)) :=
      funext fun y ↦ secondFundMatrix_apply X y i j
    rw [hfun]
    exact (hn x hxU).inner (h3.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hfun : twoMeanCurvature X = fun y ↦
      ∑ i : Fin 2, ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * secondFundMatrix X y j i := by
    ext y
    simp only [twoMeanCurvature_def, shapeMatrix_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
  rw [hfun]
  simp_rw [Fin.sum_univ_two]
  exact (((hginv 0 0).mul (hh 0 0)).add ((hginv 0 1).mul (hh 1 0))).add
    (((hginv 1 0).mul (hh 0 1)).add ((hginv 1 1).mul (hh 1 1)))

/-- `C^2` regularity of `twoMeanCurvature X` for a `C^4` immersion on `U`. -/
theorem contDiffOn_twoMeanCurvature {X : Plane2 → Space3} {U : Set Plane2}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 4 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0) :
    ContDiffOn ℝ 2 (twoMeanCurvature X) U := by
  have hX2 : ContDiffOn ℝ 2 X U := hX.of_le (by norm_num)
  have hginv_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ (immersionMetric X y)⁻¹ i j) U := by
    intro i j x hxU
    have hyU := hU.mem_nhds hxU
    have hf : ContDiffAt ℝ 2 (fderiv ℝ X) x := (hX.contDiffAt hyU).fderiv_right (by norm_num)
    have hg : ∀ a b : Fin 2, ContDiffAt ℝ 2 (fun y ↦ immersionMetric X y a b) x := fun a b ↦ by
      have hmi : (fun y ↦ immersionMetric X y a b) =
          fun y ↦ inner ℝ (fderiv ℝ X y (planeBasisVec a)) (fderiv ℝ X y (planeBasisVec b)) :=
        funext fun y ↦ immersionMetric_apply X y a b
      rw [hmi]
      exact (hf.clm_apply contDiffAt_const).inner ℝ (hf.clm_apply contDiffAt_const)
    have hd : (fun y ↦ (immersionMetric X y).det) = fun y ↦
        immersionMetric X y 0 0 * immersionMetric X y 1 1 -
          immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
      funext fun y ↦ Matrix.det_fin_two (immersionMetric X y)
    have hdet_cd : ContDiffAt ℝ 2 (fun y ↦ (immersionMetric X y).det) x := by
      rw [hd]; exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
    have hdet0 : (immersionMetric X x).det ≠ 0 :=
      ((det_immersionMetric_pos_iff X x).mpr (hx x hxU)).ne'
    have hev_det : ∀ᶠ y in 𝓝 x, (immersionMetric X y).det ≠ 0 :=
      hdet_cd.continuousAt.eventually_ne hdet0
    have hev_eq : (fun y ↦ (immersionMetric X y)⁻¹ i j) =ᶠ[𝓝 x]
        fun y ↦ (immersionMetric X y).det⁻¹ *
          (!![immersionMetric X y 1 1, -immersionMetric X y 0 1;
            -immersionMetric X y 1 0, immersionMetric X y 0 0] i j) := by
      filter_upwards [hev_det] with y _
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply,
        smul_eq_mul]
    refine (ContDiffAt.congr_of_eventuallyEq ?_ hev_eq).contDiffWithinAt
    refine (hdet_cd.inv hdet0).mul ?_
    fin_cases i <;> fin_cases j
    · exact hg 1 1
    · exact (hg 0 1).neg
    · exact (hg 1 0).neg
    · exact hg 0 0
  have hh_cd := contDiffOn_secondFundMatrix hU hX hx
  have hfun : twoMeanCurvature X = fun y ↦
      ∑ i : Fin 2, ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * secondFundMatrix X y j i := by
    ext y
    simp only [twoMeanCurvature_def, shapeMatrix_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
  rw [hfun]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hginv_cd i j).mul (hh_cd j i)

/-- Global `C^n` regularity of the normal variation field `y ↦ η y • unitNormal X y`. -/
theorem contDiff_normalVec {U : Set Plane2} (hU : IsOpen U) {X : Plane2 → Space3}
    {n : WithTop ℕ∞} (hX : ContDiffOn ℝ (n + 1) X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ n η) (hsupp : tsupport η ⊆ U) :
    ContDiff ℝ n (fun y ↦ η y • unitNormal X y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hyU : y ∈ U
  · have hn := (contDiffOn_unitNormal hU hX hx).contDiffAt (hU.mem_nhds hyU)
    exact hη.contDiffAt.smul hn
  · have hy_not : y ∉ tsupport η := fun hm ↦ hyU (hsupp hm)
    have hη0 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_not
    have hev : (fun z ↦ η z • unitNormal X z) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hη0] with z hz
      simp [hz]
    exact (contDiffAt_const (c := (0 : Space3))).congr_of_eventuallyEq hev

/-- Compact support of `y ↦ η y • unitNormal X y` from compact support of `η`. -/
theorem hasCompactSupport_normalVec {X : Plane2 → Space3} {η : Plane2 → ℝ}
    (hc : HasCompactSupport η) :
    HasCompactSupport (fun y ↦ η y • unitNormal X y) :=
  HasCompactSupport.of_support_subset_isCompact hc.isCompact fun y hy ↦ by
    by_contra hnot
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])

/-- Support containment `tsupport (η • n) ⊆ tsupport η`. -/
theorem tsupport_normalVec_subset (X : Plane2 → Space3) (η : Plane2 → ℝ) :
    tsupport (fun y ↦ η y • unitNormal X y) ⊆ tsupport η :=
  closure_mono fun y hy ↦ by
    by_contra hnot
    exact hy (by simp [Function.notMem_support.mp hnot])

/-! ### Covariant Green's identity -/

/-- Covariant Green's identity (symmetric integration by parts) on `U`:
`∫_U f Δ_g η dA = ∫_U (Δ_g f) η dA` whenever `tsupport η ⊆ U`. -/
theorem integral_laplaceBeltrami_mul_eq_of_tsupport_subset {U : Set Plane2} (hU : IsOpen U)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {f η : Plane2 → ℝ} (hf : ContDiffOn ℝ 2 f U) (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ U) :
    ∫ x in U, f x * immersionLaplaceBeltrami X η x * areaDensity X x =
      ∫ x in U, immersionLaplaceBeltrami X f x * η x * areaDensity X x := by
  classical
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  let flux : Fin 2 → Plane2 → ℝ := fun i y ↦
    if y ∈ U then
      areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
        (f y * fderiv ℝ η y (planeBasisVec j) - η y * fderiv ℝ f y (planeBasisVec j))
    else 0
  have hflux_zero : ∀ i : Fin 2, ∀ y ∉ tsupport η, flux i y = 0 := by
    intro i y hy
    by_cases hyU : y ∈ U
    · have hη0 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      dsimp only [flux]
      split_ifs
      rw [hη0.eq_of_nhds, hη0.fderiv_eq]
      simp
    · dsimp only [flux]
      split_ifs
      rfl
  have hflux_supp : ∀ i : Fin 2, HasCompactSupport (flux i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact hc.isCompact fun y hy ↦ by
      by_contra hnot
      exact hy (hflux_zero i y hnot)
  have hflux_cd : ∀ i : Fin 2, ContDiff ℝ 1 (flux i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · have hev : flux i =ᶠ[𝓝 y] fun z ↦
          areaDensity X z * ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j *
            (f z * fderiv ℝ η z (planeBasisVec j) - η z * fderiv ℝ f z (planeBasisVec j)) := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        dsimp only [flux]
        split_ifs
        rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hρ := (contDiffOn_areaDensity hU hX_sum hx).contDiffAt (hU.mem_nhds hyU)
      have hginv := fun j ↦ (contDiffOn_inv_immersionMetric hU hX hx i j).contDiffAt
        (hU.mem_nhds hyU)
      have hf1 : ContDiffAt ℝ 1 f y := (hf.contDiffAt (hU.mem_nhds hyU)).of_le (by norm_num)
      have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
        (hf.contDiffAt (hU.mem_nhds hyU)).fderiv_right (by norm_num)
      have hη1 : ContDiffAt ℝ 1 η y := hη.contDiffAt.of_le (by norm_num)
      have hdη : ContDiffAt ℝ 1 (fderiv ℝ η) y := hη.contDiffAt.fderiv_right (by norm_num)
      exact hρ.mul (ContDiffAt.sum fun j _ ↦ (hginv j).mul
        ((hf1.mul (hdη.clm_apply contDiffAt_const)).sub
          (hη1.mul (hdf.clm_apply contDiffAt_const))))
    · have hy_not : y ∉ tsupport η := fun hm ↦ hyU (hsupp hm)
      have hev : flux i =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy_not] with z hz
        exact hflux_zero i z hz
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hdiv0 := integral_div_plane2_eq_zero (hflux_cd 0) (hflux_cd 1) (hflux_supp 0) (hflux_supp 1)
  have hcomp_out : ∀ y ∉ U, fderiv ℝ (flux 0) y (planeBasisVec 0) +
      fderiv ℝ (flux 1) y (planeBasisVec 1) = 0 := by
    intro y hy
    have hy_not : y ∉ tsupport η := fun hm ↦ hy (hsupp hm)
    have h0 : flux 0 =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy_not] with z hz
      exact hflux_zero 0 z hz
    have h1 : flux 1 =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy_not] with z hz
      exact hflux_zero 1 z hz
    simp [h0.fderiv_eq, h1.fderiv_eq]
  have hdiv_U :
      ∫ y in U, (fderiv ℝ (flux 0) y (planeBasisVec 0) +
        fderiv ℝ (flux 1) y (planeBasisVec 1)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_out, hdiv0]
  have hid_on_U : EqOn (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
      fderiv ℝ (flux 1) y (planeBasisVec 1))
      (fun y ↦ f y * immersionLaplaceBeltrami X η y * areaDensity X y -
        immersionLaplaceBeltrami X f y * η y * areaDensity X y) U := by
    intro y hy
    dsimp only
    have hρy := hx y hy
    let Aη : Fin 2 → Plane2 → ℝ := fun i z ↦
      areaDensity X z * ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j * fderiv ℝ η z (planeBasisVec j)
    let Af : Fin 2 → Plane2 → ℝ := fun i z ↦
      areaDensity X z * ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j * fderiv ℝ f z (planeBasisVec j)
    have hAη_cd : ∀ i : Fin 2, DifferentiableAt ℝ (Aη i) y := fun i ↦ by
      have hρcd := (contDiffOn_areaDensity hU hX_sum hx).contDiffAt (hU.mem_nhds hy)
      have hρ := hρcd.differentiableAt one_ne_zero
      have hginv := fun j ↦ ((contDiffOn_inv_immersionMetric hU hX hx i j).contDiffAt
        (hU.mem_nhds hy)).differentiableAt one_ne_zero
      have hdη_cd : ContDiffAt ℝ 1 (fderiv ℝ η) y := hη.contDiffAt.fderiv_right (by norm_num)
      have hdη := hdη_cd.differentiableAt one_ne_zero
      have hsum : DifferentiableAt ℝ
          (fun z ↦ ∑ j : Fin 2,
            (immersionMetric X z)⁻¹ i j * fderiv ℝ η z (planeBasisVec j)) y := by
        have h01 : (fun z ↦ ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j *
            fderiv ℝ η z (planeBasisVec j)) =
            ((fun z ↦ (immersionMetric X z)⁻¹ i 0) * fun z ↦ fderiv ℝ η z (planeBasisVec 0)) +
            ((fun z ↦ (immersionMetric X z)⁻¹ i 1) * fun z ↦ fderiv ℝ η z (planeBasisVec 1)) := by
          ext z; simp [Fin.sum_univ_two]
        rw [h01]
        exact ((hginv 0).mul (hdη.clm_apply (differentiableAt_const _))).add
          ((hginv 1).mul (hdη.clm_apply (differentiableAt_const _)))
      exact hρ.mul hsum
    have hAf_cd : ∀ i : Fin 2, DifferentiableAt ℝ (Af i) y := fun i ↦ by
      have hρcd := (contDiffOn_areaDensity hU hX_sum hx).contDiffAt (hU.mem_nhds hy)
      have hρ := hρcd.differentiableAt one_ne_zero
      have hginv := fun j ↦ ((contDiffOn_inv_immersionMetric hU hX hx i j).contDiffAt
        (hU.mem_nhds hy)).differentiableAt one_ne_zero
      have hdf_cd : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
        (hf.contDiffAt (hU.mem_nhds hy)).fderiv_right (by norm_num)
      have hdf := hdf_cd.differentiableAt one_ne_zero
      have hsum : DifferentiableAt ℝ
          (fun z ↦ ∑ j : Fin 2,
            (immersionMetric X z)⁻¹ i j * fderiv ℝ f z (planeBasisVec j)) y := by
        have h01 : (fun z ↦ ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j *
            fderiv ℝ f z (planeBasisVec j)) =
            ((fun z ↦ (immersionMetric X z)⁻¹ i 0) * fun z ↦ fderiv ℝ f z (planeBasisVec 0)) +
            ((fun z ↦ (immersionMetric X z)⁻¹ i 1) * fun z ↦ fderiv ℝ f z (planeBasisVec 1)) := by
          ext z; simp [Fin.sum_univ_two]
        rw [h01]
        exact ((hginv 0).mul (hdf.clm_apply (differentiableAt_const _))).add
          ((hginv 1).mul (hdf.clm_apply (differentiableAt_const _)))
      exact hρ.mul hsum
    have hf_diff : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hη_diff : DifferentiableAt ℝ η y := hη.contDiffAt.differentiableAt (by norm_num)
    have hflux_term : ∀ i : Fin 2,
        fderiv ℝ (flux i) y (planeBasisVec i) =
          (fderiv ℝ f y (planeBasisVec i) * Aη i y + f y * fderiv ℝ (Aη i) y (planeBasisVec i)) -
          (fderiv ℝ η y (planeBasisVec i) * Af i y +
            η y * fderiv ℝ (Af i) y (planeBasisVec i)) := by
      intro i
      have hev : flux i =ᶠ[𝓝 y] f * Aη i - η * Af i := by
        filter_upwards [hU.mem_nhds hy] with z hz
        dsimp only [flux, Pi.sub_apply, Pi.mul_apply, Aη, Af]
        split_ifs
        simp only [Fin.sum_univ_two]
        ring
      have hfd := ((hf_diff.hasFDerivAt.mul (hAη_cd i).hasFDerivAt).sub
        (hη_diff.hasFDerivAt.mul (hAf_cd i).hasFDerivAt)).fderiv
      rw [hev.fderiv_eq, hfd]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hflux_term 0, hflux_term 1, immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
    have hsym_inv : (immersionMetric X y)⁻¹ 1 0 = (immersionMetric X y)⁻¹ 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
        (immersionMetric_symm X y).inv.eq
    have hcross_cancel :
        (fderiv ℝ f y (planeBasisVec 0) * Aη 0 y + fderiv ℝ f y (planeBasisVec 1) * Aη 1 y) -
          (fderiv ℝ η y (planeBasisVec 0) * Af 0 y + fderiv ℝ η y (planeBasisVec 1) * Af 1 y) =
          0 := by
      simp only [Aη, Af, Fin.sum_univ_two, hsym_inv]
      ring
    have hsum_lap :
        f y * (fderiv ℝ (Aη 0) y (planeBasisVec 0) + fderiv ℝ (Aη 1) y (planeBasisVec 1)) -
          η y * (fderiv ℝ (Af 0) y (planeBasisVec 0) + fderiv ℝ (Af 1) y (planeBasisVec 1)) =
        f y * ((areaDensity X y)⁻¹ *
            ∑ i : Fin 2, fderiv ℝ (Aη i) y (planeBasisVec i)) * areaDensity X y -
          ((areaDensity X y)⁻¹ *
            ∑ i : Fin 2, fderiv ℝ (Af i) y (planeBasisVec i)) * η y * areaDensity X y := by
      simp only [Fin.sum_univ_two]
      field_simp [hρy]
    linarith
  have hint_diff :
      IntegrableOn (fun y ↦ f y * immersionLaplaceBeltrami X η y * areaDensity X y -
        immersionLaplaceBeltrami X f y * η y * areaDensity X y) U := by
    have heq : EqOn (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
        fderiv ℝ (flux 1) y (planeBasisVec 1))
        (fun y ↦ f y * immersionLaplaceBeltrami X η y * areaDensity X y -
          immersionLaplaceBeltrami X f y * η y * areaDensity X y) U := hid_on_U
    have hint_div : IntegrableOn (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
        fderiv ℝ (flux 1) y (planeBasisVec 1)) U := by
      have hcdiv : Continuous (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
          fderiv ℝ (flux 1) y (planeBasisVec 1)) :=
        (((hflux_cd 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
          (((hflux_cd 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hsupp_div : HasCompactSupport (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
          fderiv ℝ (flux 1) y (planeBasisVec 1)) :=
        (((hflux_supp 0).fderiv ℝ).comp_left
            (g := fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec 0)) rfl).add
          (((hflux_supp 1).fderiv ℝ).comp_left
            (g := fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec 1)) rfl)
      exact (hcdiv.integrable_of_hasCompactSupport hsupp_div).integrableOn
    exact hint_div.congr_fun heq hU.measurableSet
  have h2 : IntegrableOn (fun y ↦ immersionLaplaceBeltrami X f y * η y * areaDensity X y) U := by
    have hlap_cont : ContinuousOn (immersionLaplaceBeltrami X f) U := by
      intro y hy
      have hyU := hU.mem_nhds hy
      have hρ_cd : ContDiffAt ℝ 1 (areaDensity X) y :=
        (contDiffOn_areaDensity hU hX_sum hx).contDiffAt hyU
      have hginv_cd : ∀ i j : Fin 2, ContDiffAt ℝ 1 (fun z ↦ (immersionMetric X z)⁻¹ i j) y :=
        fun i j ↦ (contDiffOn_inv_immersionMetric hU hX hx i j).contDiffAt hyU
      have hdf_cd : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
        (hf.contDiffAt hyU).fderiv_right (by norm_num)
      have hterm_cont : ∀ i : Fin 2, ContinuousAt
          (fun z ↦ fderiv ℝ (fun w ↦ areaDensity X w *
            ∑ j : Fin 2, (immersionMetric X w)⁻¹ i j * fderiv ℝ f w (planeBasisVec j)) z
            (planeBasisVec i)) y := by
        intro i
        have hG_cd : ContDiffAt ℝ 1 (fun w ↦ areaDensity X w *
            ∑ j : Fin 2, (immersionMetric X w)⁻¹ i j * fderiv ℝ f w (planeBasisVec j)) y :=
          hρ_cd.mul (ContDiffAt.sum fun j _ ↦
            (hginv_cd i j).mul (hdf_cd.clm_apply contDiffAt_const))
        have hG_fd : ContDiffAt ℝ 0 (fderiv ℝ (fun w ↦ areaDensity X w *
            ∑ j : Fin 2, (immersionMetric X w)⁻¹ i j * fderiv ℝ f w (planeBasisVec j))) y :=
          hG_cd.fderiv_right (by norm_num)
        exact hG_fd.continuousAt.clm_apply continuousAt_const
      have hρ_inv : ContinuousAt (fun z ↦ (areaDensity X z)⁻¹) y :=
        (hρ_cd.continuousAt).inv₀ (hx y hy)
      have hlap_fun : immersionLaplaceBeltrami X f = fun z ↦ (areaDensity X z)⁻¹ *
          (fderiv ℝ (fun w ↦ areaDensity X w *
            ∑ j : Fin 2, (immersionMetric X w)⁻¹ 0 j * fderiv ℝ f w (planeBasisVec j)) z
            (planeBasisVec 0) +
          fderiv ℝ (fun w ↦ areaDensity X w *
            ∑ j : Fin 2, (immersionMetric X w)⁻¹ 1 j * fderiv ℝ f w (planeBasisVec j)) z
            (planeBasisVec 1)) := by
        ext z
        simp only [immersionLaplaceBeltrami_def, Fin.sum_univ_two]
      rw [hlap_fun]
      exact (hρ_inv.mul ((hterm_cont 0).add (hterm_cont 1))).continuousWithinAt
    have hc2 : ContinuousOn
        (fun y ↦ immersionLaplaceBeltrami X f y * η y * areaDensity X y) U :=
      (hlap_cont.mul hη.continuous.continuousOn).mul
        ((contDiffOn_areaDensity hU hX_sum hx).continuousOn)
    have hK : IntegrableOn
        (fun y ↦ immersionLaplaceBeltrami X f y * η y * areaDensity X y) (tsupport η) :=
      (hc2.mono hsupp).integrableOn_compact hc.isCompact
    have hcompl : IntegrableOn
        (fun y ↦ immersionLaplaceBeltrami X f y * η y * areaDensity X y) (U \ tsupport η) := by
      refine (integrableOn_zero).congr_fun ?_ (hU.sdiff (isClosed_tsupport η)).measurableSet
      intro y hy
      exact Eq.symm (by simp [image_eq_zero_of_notMem_tsupport hy.2])
    have hunion : tsupport η ∪ (U \ tsupport η) = U := union_sdiff_cancel hsupp
    rw [← hunion]
    exact hK.union hcompl
  have h1 : IntegrableOn (fun y ↦ f y * immersionLaplaceBeltrami X η y * areaDensity X y) U :=
    (hint_diff.add h2).congr_fun (fun y _ ↦ by dsimp only [Pi.add_apply]; ring) hU.measurableSet
  have heq_int :
      ∫ y in U, (f y * immersionLaplaceBeltrami X η y * areaDensity X y -
        immersionLaplaceBeltrami X f y * η y * areaDensity X y) = 0 := by
    rw [← hdiv_U]
    exact setIntegral_congr_fun hU.measurableSet fun y hy ↦ (hid_on_U hy).symm
  rw [integral_sub h1 h2] at heq_int
  exact sub_eq_zero.mp heq_int

/-- Divergence theorem for the scalar Laplace--Beltrami operator: `∫_U Δ_g η dA = 0` whenever
`tsupport η ⊆ U`. -/
theorem integral_laplaceBeltrami_eq_zero_of_tsupport_subset {U : Set Plane2} (hU : IsOpen U)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ U) :
    ∫ x in U, immersionLaplaceBeltrami X η x * areaDensity X x = 0 := by
  have hgr := integral_laplaceBeltrami_mul_eq_of_tsupport_subset hU hX hx
    (f := fun _ ↦ (1 : ℝ)) contDiffOn_const hη hc hsupp
  have h1 : (fun x ↦ (1 : ℝ) * immersionLaplaceBeltrami X η x * areaDensity X x) =
      fun x ↦ immersionLaplaceBeltrami X η x * areaDensity X x := by
    ext x; ring
  have h0 : ∀ x : Plane2, immersionLaplaceBeltrami X (fun _ ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [immersionLaplaceBeltrami_def]
  simpa [h1, h0] using hgr

end Papers.arxiv_2609_28278
