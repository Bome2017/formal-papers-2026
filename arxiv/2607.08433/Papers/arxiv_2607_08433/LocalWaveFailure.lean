/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.LocalWave

/-!
# Failure of Naive Zero-Extension of Local Wave Eigenmodes

This module formalizes Section 2 (`sec:shortcomings`, `\eqref{eq:weak_eigen}`, lines 157--196) of
`arXiv:2607.08433`: extending the first Dirichlet eigenfunction
`\phi_1(x, y) = \sin(\pi l^{-1}(x - x_0)) \sin(\pi c l^{-1}(y - y_0))` on
`\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c) \subseteq S \subseteq \Omega` by zero to
`v \in W^{1,2}_0(\Omega)` yields a nonzero function in `W^{1,2}_0(\Omega)`, yet `v` fails to
solve `\mathcal{A} v = \lambda \mathcal{L} v` globally on `\Omega` because the boundary flux
along `\partial \Sigma_l` does not vanish against general test functions
`\psi \in W^{1,2}_0(\Omega)`.

## Main declarations

* `Papers.arxiv_2607_08433.zeroExtLocalWaveMode_not_weak_eigenfunction`: existence of a nonzero
  local mode `u \in W^{1,2}_0(\Sigma_l)` whose zero-extension `v \in W^{1,2}_0(\Omega)` fails the
  global weak eigenvalue equation `\mathcal{A} v = \lambda \mathcal{L} v`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Section 2 (`sec:shortcomings`, `\eqref{eq:weak_eigen}`, lines 157--196).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Real Topology

attribute [local irreducible] laplacianOp

private lemma inner_euclideanSpace_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  ring

private lemma zeroExtLocalWaveMode_sub_smul_laplacianOp_eq
    {Ω S rectL : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ lam x₀ y₀ l c : ℝ}
    (hS : S ≤ Ω)
    (hκ₁_eq : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_eq : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    (hrect : rectL ≤ S)
    (v ψ : TauCeti.W1p0 volume Ω 2)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hg0 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ g p 0)
      (rectL : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (hg1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ g p 1)
      (rectL : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (hv_grad : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator
        fun p ↦ !₂[localWaveModeDx x₀ y₀ l c 1 p, localWaveModeDy x₀ y₀ l c 1 p])
    (hψ_grad : TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (S : Set (EuclideanSpace ℝ (Fin 2))).indicator g) :
    anisotropicOp hcoeff v ψ - lam * laplacianOp hΩ v ψ =
      ∫ p in rectL,
        ((k₁ - lam) * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
          (k₂ - lam) * localWaveModeDy x₀ y₀ l c 1 p * g p 1) := by
  have ha : anisotropicOp hcoeff v ψ =
      ∫ p in rectL,
        (k₁ * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
          k₂ * localWaveModeDy x₀ y₀ l c 1 p * g p 1) := by
    refine (anisotropicOp_apply_eq_setIntegral hcoeff v ψ).trans ?_
    have hae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        κ₁ p * (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 0 *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) +
        κ₂ p * (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 1 *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator fun p ↦
          k₁ * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
          k₂ * localWaveModeDy x₀ y₀ l c 1 p * g p 1 := by
      filter_upwards [hv_grad, hψ_grad] with p hvp hψp
      by_cases hmem : p ∈ (rectL : Set (EuclideanSpace ℝ (Fin 2)))
      · have hmemS : p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          SetLike.coe_subset_coe.mpr hrect hmem
        have hv0 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 0 =
            localWaveModeDx x₀ y₀ l c 1 p := by
          rw [hvp, indicator_of_mem hmem]; rfl
        have hv1 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 1 =
            localWaveModeDy x₀ y₀ l c 1 p := by
          rw [hvp, indicator_of_mem hmem]; rfl
        have hψ0 : TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 = g p 0 := by
          rw [hψp, indicator_of_mem hmemS]
        have hψ1 : TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1 = g p 1 := by
          rw [hψp, indicator_of_mem hmemS]
        have hind :
            (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun p ↦
              k₁ * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
              k₂ * localWaveModeDy x₀ y₀ l c 1 p * g p 1) p =
            k₁ * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
            k₂ * localWaveModeDy x₀ y₀ l c 1 p * g p 1 :=
          indicator_of_mem hmem _
        rw [hv0, hv1, hψ0, hψ1, hind, hκ₁_eq p hmemS, hκ₂_eq p hmemS]
        ring
      · have hv0 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 0 = 0 := by
          rw [hvp, indicator_of_notMem hmem]; rfl
        have hv1 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 1 = 0 := by
          rw [hvp, indicator_of_notMem hmem]; rfl
        have hind :
            (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun p ↦
              k₁ * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
              k₂ * localWaveModeDy x₀ y₀ l c 1 p * g p 1) p = 0 :=
          indicator_of_notMem hmem _
        rw [hv0, hv1, hind]
        ring
    rw [integral_congr_ae hae,
      integral_indicator rectL.isOpen.measurableSet,
      Measure.restrict_restrict rectL.isOpen.measurableSet,
      inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (hrect.trans hS))]
  have hl : laplacianOp hΩ v ψ =
      ∫ p in rectL,
        (localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
          localWaveModeDy x₀ y₀ l c 1 p * g p 1) := by
    refine (laplacianOp_apply_eq_setIntegral hΩ v ψ).trans ?_
    have hae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator fun p ↦
          localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
          localWaveModeDy x₀ y₀ l c 1 p * g p 1 := by
      filter_upwards [hv_grad, hψ_grad] with p hvp hψp
      refine (inner_euclideanSpace_fin2 _ _).trans ?_
      by_cases hmem : p ∈ (rectL : Set (EuclideanSpace ℝ (Fin 2)))
      · have hmemS : p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          SetLike.coe_subset_coe.mpr hrect hmem
        have hv0 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 0 =
            localWaveModeDx x₀ y₀ l c 1 p := by
          rw [hvp, indicator_of_mem hmem]; rfl
        have hv1 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 1 =
            localWaveModeDy x₀ y₀ l c 1 p := by
          rw [hvp, indicator_of_mem hmem]; rfl
        have hψ0 : TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 = g p 0 := by
          rw [hψp, indicator_of_mem hmemS]
        have hψ1 : TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1 = g p 1 := by
          rw [hψp, indicator_of_mem hmemS]
        have hind :
            (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun p ↦
              localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
              localWaveModeDy x₀ y₀ l c 1 p * g p 1) p =
            localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
            localWaveModeDy x₀ y₀ l c 1 p * g p 1 :=
          indicator_of_mem hmem _
        exact (congrArg₂ (· + ·)
          (congrArg₂ (· * ·) hv0 hψ0)
          (congrArg₂ (· * ·) hv1 hψ1)).trans hind.symm
      · have hv0 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 0 = 0 := by
          rw [hvp, indicator_of_notMem hmem]; rfl
        have hv1 : TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) p 1 = 0 := by
          rw [hvp, indicator_of_notMem hmem]; rfl
        have hind :
            (rectL : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun p ↦
              localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
              localWaveModeDy x₀ y₀ l c 1 p * g p 1) p = 0 :=
          indicator_of_notMem hmem _
        have hzero :
            (0 : ℝ) * TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
              (0 : ℝ) * TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1 = 0 := by
          ring
        exact ((congrArg₂ (· + ·)
          (congrArg (· * TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) hv0)
          (congrArg (· * TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1) hv1)).trans
          hzero).trans hind.symm
    refine (integral_congr_ae hae).trans ?_
    rw [integral_indicator rectL.isOpen.measurableSet,
      Measure.restrict_restrict rectL.isOpen.measurableSet,
      inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (hrect.trans hS))]
  refine (congrArg₂ (· - lam * ·) ha hl).trans ?_
  rw [← integral_const_mul]
  have hdx_cont : Continuous (localWaveModeDx x₀ y₀ l c 1) := by
    rw [show localWaveModeDx x₀ y₀ l c 1 = fun p ↦
      ((1 : ℕ) * π / l) * Real.cos ((1 : ℕ) * π * (p 0 - x₀) / l) *
        Real.sin ((1 : ℕ) * π * c * (p 1 - y₀) / l) from
      funext fun p ↦ localWaveModeDx_def x₀ y₀ l c 1 p]
    fun_prop
  have hdy_cont : Continuous (localWaveModeDy x₀ y₀ l c 1) := by
    rw [show localWaveModeDy x₀ y₀ l c 1 = fun p ↦
      ((1 : ℕ) * π * c / l) * Real.sin ((1 : ℕ) * π * (p 0 - x₀) / l) *
        Real.cos ((1 : ℕ) * π * c * (p 1 - y₀) / l) from
      funext fun p ↦ localWaveModeDy_def x₀ y₀ l c 1 p]
    fun_prop
  have hdx_lp : MemLp (localWaveModeDx x₀ y₀ l c 1) ⊤
      (volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_top_of_bound hdx_cont.aestronglyMeasurable
      (‖1 * π / l‖) (Filter.Eventually.of_forall fun p ↦ by
        rw [localWaveModeDx_def, Real.norm_eq_abs, abs_mul, abs_mul]
        simp only [Nat.cast_one]
        calc |1 * π / l| * |Real.cos _| * |Real.sin _|
            ≤ |1 * π / l| * 1 * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = ‖1 * π / l‖ := by rw [mul_one, mul_one, Real.norm_eq_abs])
  have hdy_lp : MemLp (localWaveModeDy x₀ y₀ l c 1) ⊤
      (volume.restrict (rectL : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_top_of_bound hdy_cont.aestronglyMeasurable
      (‖1 * π * c / l‖) (Filter.Eventually.of_forall fun p ↦ by
        rw [localWaveModeDy_def, Real.norm_eq_abs, abs_mul, abs_mul]
        simp only [Nat.cast_one]
        calc |1 * π * c / l| * |Real.sin _| * |Real.cos _|
            ≤ |1 * π * c / l| * 1 * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = ‖1 * π * c / l‖ := by rw [mul_one, mul_one, Real.norm_eq_abs])
  have hint1 : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        k₁ * localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
        k₂ * localWaveModeDy x₀ y₀ l c 1 p * g p 1)
      (rectL : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((hdx_lp.const_mul k₁).integrable_mul (memLp_one_iff_integrable.mpr hg0)).add
      ((hdy_lp.const_mul k₂).integrable_mul (memLp_one_iff_integrable.mpr hg1))
  have hint2 : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        lam * (localWaveModeDx x₀ y₀ l c 1 p * g p 0 +
          localWaveModeDy x₀ y₀ l c 1 p * g p 1))
      (rectL : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((hdx_lp.integrable_mul (memLp_one_iff_integrable.mpr hg0)).add
      (hdy_lp.integrable_mul (memLp_one_iff_integrable.mpr hg1))).const_mul lam
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  ring

/-- **Global failure of zero-extended local wave modes (`\eqref{eq:weak_eigen}`)**:
if `K = \mathrm{diag}(k_1, k_2)` on an open subdomain `S \le \Omega`, `k_1 < \lambda < k_2`, and
`\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c) \le S` with bottom midpoint
`(x_0 + l/2, y_0) \in S`, then there exists a nonzero local mode `u_1 \in W^{1,2}_0(\Sigma_l)`
whose zero extension `v \in W^{1,2}_0(\Omega)` fails `\mathcal{A} v = \lambda \mathcal{L} v`. -/
theorem zeroExtLocalWaveMode_not_weak_eigenfunction
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ lam x₀ y₀ l : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) (hl : 0 < l)
    (hS : S ≤ Ω)
    (hκ₁_eq : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_eq : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    (hrect : localRect x₀ y₀ l (waveSpeed k₁ k₂ lam) ≤ S)
    (hmid : (!₂[x₀ + l / 2, y₀] : EuclideanSpace ℝ (Fin 2)) ∈
      (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ u : TauCeti.W1p0 volume (localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) 2,
      u ≠ 0 ∧
      ∃ ψ : TauCeti.W1p0 volume Ω 2,
        anisotropicOp hcoeff (zeroExtH10 (hrect.trans hS) u) ψ ≠
          lam * laplacianOp hΩ (zeroExtH10 (hrect.trans hS) u) ψ := by
  have hex_u := exists_nonzero_localWaveMode_zeroExt_grad hS hl (waveSpeed_pos h₁ h₂) hrect
  have hex_φ := exists_w1p0_localWaveMode_flux_ne_zero_gradFun h₁ h₂ hl hrect hmid
  rcases hex_u with ⟨u, hu_ne, hv_grad⟩
  rcases hex_φ with ⟨φ, hflux⟩
  refine ⟨u, hu_ne, zeroExtH10 hS φ, fun heq ↦ ?_⟩
  have hdiff := zeroExtLocalWaveMode_sub_smul_laplacianOp_eq
    (rectL := localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) (lam := lam)
    hΩ hcoeff hS hκ₁_eq hκ₂_eq hrect
    (zeroExtH10 (hrect.trans hS) u) (zeroExtH10 hS φ)
    (w1p0GradFun φ)
    (integrableOn_w1p0_gradient_component hrect
      (isBounded_localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) φ 0)
    (integrableOn_w1p0_gradient_component hrect
      (isBounded_localRect x₀ y₀ l (waveSpeed k₁ k₂ lam)) φ 1)
    hv_grad
    (gradient_zeroExtH10_w1p0GradFun_ae hS φ)
  exact hflux (hdiff.symm.trans (sub_eq_zero.mpr heq))

end Papers.arxiv_2607_08433
