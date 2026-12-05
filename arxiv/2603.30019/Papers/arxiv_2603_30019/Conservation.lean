module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30019.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral

/-!
# Divergence Identities, Potential Stationarity, and Energy Conservation

This module formalizes the remaining derivations in Section 2 of Sebastian Reich,
*"A McKean--Pontrygin maximum principle for entropic-regularized optimal transport"*
(`arXiv:2603.30019`, lines 134--173):

## Main declarations

- `spatialDiv_relabelingFlux` and `naturalRelabeling_satisfies_constraint`: divergence expansion
  of the relabeling flux `ρ(x) (β(x) + Σ ∇_x log ρ(x))` and verification that the natural
  choice `β(x) = -Σ ∇_x log ρ(x)` satisfies constraint (13b) identically.
- `integral_inner_grad_eq_div` and `integral_frobenius_hessian_eq_div`: integration-by-parts
  identities (equations (14)--(15)) transferring spatial derivatives from `ψ` onto `ρ`.
- `hasDerivAt_hamiltonian_psi` and `hamiltonian_stationary_psi_pointwise`: directional
  derivative of `hamiltonian` with respect to `ψ` and equivalence of stationarity with the
  relabeling-flux constraint `∇_x · (ρ (β + Σ ∇_x log ρ)) = 0` (equation (13b)).
- `hamiltonian_eq_energyFunctional`, `hasDerivAt_hamiltonian_along_trajectory`, and
  `energyFunctional_const`: coincidence of `ℋ` and `ℰ` along the constraint manifold and
  conservation of the energy functional `ℰ` along trajectories (equation (18)).

## Source correspondence

- Equation (13b): `hasDerivAt_hamiltonian_psi`, `hamiltonian_stationary_psi_pointwise`.
- Equations (14)--(15): `integral_frobenius_hessian_eq_div`, `integral_inner_grad_eq_div`.
- Equation (17): `naturalRelabeling_satisfies_constraint`.
- Equation (18): `hamiltonian_eq_energyFunctional`, `energyFunctional_const`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped InnerProductSpace Gradient Interval

section Helpers

variable {d : ℕ}

private noncomputable def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private noncomputable def matVecCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L
    (Matrix.toLin' A).toContinuousLinearMap ∘L
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private theorem matVecCLM_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVecCLM A v = matVec A v := by
  ext i
  simp [matVecCLM, matVec_apply, Matrix.mulVec, dotProduct]

private theorem matVec_smul_right (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVec A (c • v) = c • matVec A v := by
  ext i
  simp only [matVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem spatialDiv_congr_of_eventuallyEq
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : v =ᶠ[𝓝 x] w) :
    spatialDiv v x = spatialDiv w x := by
  simp only [spatialDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ v y i) =ᶠ[𝓝 x] (fun y ↦ w y i) :=
    h.mono fun y hy ↦ congr_fun (congr_arg _ hy) i
  rw [hi.fderiv_eq]

private theorem spatialDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [spatialDiv_def]

private theorem spatialHessian_eq_zero_of_eventuallyEq_zero
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : f =ᶠ[𝓝 x] 0) : spatialHessian f x = 0 := by
  obtain ⟨U, hU_mem, hU_open, hxU⟩ := eventually_nhds_iff.mp h
  have hev_df : fderiv ℝ f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU_open.mem_nhds hxU] with y hyU
    have hy : f =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hyU) hU_mem
    simpa using (hy.fderiv_eq : fderiv ℝ f y = fderiv ℝ 0 y)
  have hfd2 : fderiv ℝ (fderiv ℝ f) x = 0 :=
    ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x).congr_of_eventuallyEq
      hev_df).fderiv
  ext i j
  simp [spatialHessian_apply, hfd2]

private theorem differentiableAt_spatialGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    DifferentiableAt ℝ (spatialGrad f) x := by
  have hpi : DifferentiableAt ℝ
      (fun y (i : Fin d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x := by
    rw [differentiableAt_pi]
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp x hf
  have heq : spatialGrad f = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun y (i : Fin d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    ext y i
    exact spatialGrad_apply f y i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp x hpi

private theorem continuous_spatialGrad_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (spatialGrad f) := by
  have hpi : Continuous (fun y (i : Fin d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) := by
    rw [continuous_pi_iff]
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have heq : spatialGrad f = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun y (i : Fin d) ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    ext y i
    exact spatialGrad_apply f y i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi

private theorem spatialGrad_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y + g y) x = spatialGrad f x + spatialGrad g x := by
  ext i
  have hsum : (fun y ↦ f y + g y) = f + g := rfl
  simp only [spatialGrad_apply, PiLp.add_apply, hsum, fderiv_add hf hg, add_apply]

private theorem spatialGrad_smul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    spatialGrad (fun y ↦ c * f y) x = c • spatialGrad f x := by
  ext i
  have hsm : (fun y ↦ c * f y) = c • f := rfl
  simp only [spatialGrad_apply, PiLp.smul_apply, hsm, fderiv_const_smul hf, smul_apply, smul_eq_mul]

private theorem spatialHessian_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    spatialHessian (fun y ↦ f y + g y) x = spatialHessian f x + spatialHessian g x := by
  ext i j
  simp only [spatialHessian_apply, Matrix.add_apply]
  have hf_df : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_df : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun z ↦ f z + g z) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y huy hvy
    exact fderiv_fun_add (huy.differentiableAt (by norm_num)) (hvy.differentiableAt (by norm_num))
  have hfd_eq :
      fderiv ℝ (fderiv ℝ fun y ↦ f y + g y) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y + fderiv ℝ g y) x := hev.fderiv_eq
  rw [hfd_eq, fderiv_fun_add hf_df hg_df, add_apply, add_apply]

private theorem spatialHessian_smul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    spatialHessian (fun y ↦ c * f y) x = c • spatialHessian f x := by
  ext i j
  simp only [spatialHessian_apply, Matrix.smul_apply, smul_eq_mul]
  have hf_df : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun z ↦ c * f z) =ᶠ[𝓝 x] fun y ↦ c • fderiv ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y huy ↦
      fderiv_const_mul (huy.differentiableAt (by norm_num)) c
  have hfd_eq :
      fderiv ℝ (fderiv ℝ fun y ↦ c * f y) x =
      fderiv ℝ (fun y ↦ c • fderiv ℝ f y) x := hev.fderiv_eq
  simp only [hfd_eq, fderiv_fun_const_smul hf_df c, smul_apply, smul_eq_mul]

private theorem integral_spatialDiv_eq_zero
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    ∫ x, spatialDiv v x = 0 := by
  let f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun x i ↦ v x i
  have hf : ContDiff ℝ 1 f := contDiff_pi.mpr fun i ↦ (coordCLM d i).contDiff.comp hv
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hc fun x hx ↦ ?_
    by_contra hnot
    have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    funext i
    simp [f, hv0]
  have hdiv := (TauCeti.PDE.integral_divergence_euclideanSpace_eq_zero hf hfc).2
  have heq : (fun x ↦ spatialDiv v x) =
      fun x ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) := by
    ext x
    rw [spatialDiv_def]
  rw [heq]
  exact hdiv

private theorem continuous_sum_fin {α : Type*} [TopologicalSpace α]
    {f : Fin d → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin d, f i x) := by
  have h : ∀ t : Finset (Fin d), Continuous (fun x ↦ ∑ i ∈ t, f i x) := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := (hf a).add ih
      simpa only [Finset.sum_cons] using hadd
  exact h Finset.univ

private theorem continuous_spatialDiv {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 1 v) : Continuous (spatialDiv v) := by
  have heq : spatialDiv v =
      fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1) := by
    ext x
    rw [spatialDiv_def]
  rw [heq]
  refine continuous_sum_fin fun i ↦ ?_
  have hci : ContDiff ℝ 1 (fun y ↦ v y i) := (coordCLM d i).contDiff.comp hv
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    (hci.continuous_fderiv one_ne_zero)

end Helpers

section RelabelingAndIBP

variable {d : ℕ}

/-- Divergence expansion of the relabeling flux `ρ(x)(β(x) + Σ ∇_x log ρ(x))` (equation (13b)):
at points where `ρ(x) > 0`,
`∇_x · (ρ (β + Σ ∇_x log ρ)) = ∇_x · (ρ β) + ∇_x · (Σ ∇_x ρ)`. -/
theorem spatialDiv_relabelingFlux
    {S : Matrix (Fin d) (Fin d) ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 2 ρ x) (hpos : 0 < ρ x) (hβ : DifferentiableAt ℝ β x) :
    spatialDiv (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x =
      spatialDiv (fun y ↦ ρ y • β y) x + spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x := by
  have hρ_diff : DifferentiableAt ℝ ρ x := hρ.differentiableAt (by norm_num)
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < ρ y :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hρ_diff.continuousAt hpos
  have hev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ρ y :=
    (hρ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_log : (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) =ᶠ[𝓝 x]
      fun y ↦ matVec S (spatialGrad ρ y) := by
    filter_upwards [hev_pos, hev_diff] with y hy_pos hy_diff
    rw [← matVec_smul_right, smul_spatialGrad_log hy_diff hy_pos]
  have hdiff_grad : DifferentiableAt ℝ (fun y ↦ matVec S (spatialGrad ρ y)) x := by
    have hfun : (fun y ↦ matVec S (spatialGrad ρ y)) = matVecCLM S ∘ spatialGrad ρ := by
      funext y
      exact (matVecCLM_apply S (spatialGrad ρ y)).symm
    rw [hfun]
    exact (matVecCLM S).differentiableAt.comp x
      (differentiableAt_spatialGrad
        ((hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hdiff_log : DifferentiableAt ℝ
      (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) x :=
    hdiff_grad.congr_of_eventuallyEq hev_log
  have hdiff_ρβ : DifferentiableAt ℝ (fun y ↦ ρ y • β y) x := hρ_diff.smul hβ
  have hsplit : (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) =
      fun y ↦ ρ y • β y + ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y) := by
    funext y
    exact smul_add (ρ y) (β y) _
  rw [hsplit, spatialDiv_add hdiff_ρβ hdiff_log,
    spatialDiv_congr_of_eventuallyEq hev_log]

/-- Natural choice of relabeling velocity `β(x) = -Σ ∇_x log ρ(x)` (equation (17)):
satisfies `β(x) + Σ ∇_x log ρ(x) = 0` pointwise and hence solves constraint (13b) identically. -/
theorem naturalRelabeling_satisfies_constraint
    (S : Matrix (Fin d) (Fin d) ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    let β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ -matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x)
    (∀ x, β x + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) x) = 0) ∧
    (∀ x, spatialDiv
      (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x = 0) := by
  intro β
  refine ⟨fun x ↦ neg_add_cancel _, fun x ↦ ?_⟩
  have hzero : (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) =
      fun _ ↦ 0 := by
    ext y
    simp [β]
  rw [hzero, spatialDiv_zero]

/-- Integration-by-parts identity (equation (15)): for `(X)_* ρ₀ = ρ dx` with `ρ ≥ 0` `C¹`,
`β` `C¹`, and `ψ` `C¹` with compact support,
`∫ ⟨β(X(a)), ∇_x ψ(X(a))⟩ dρ₀(a) = -∫ (∇_x · (ρ β))(x) ψ(x) dx`. -/
theorem integral_inner_grad_eq_div
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : AEMeasurable X ρ₀)
    (hlaw : HasPushforwardLaw X ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ : ContDiff ℝ 1 ρ) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hβ : ContDiff ℝ 1 β)
    (hψ : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) :
    (∫ a, inner ℝ (β (X a)) (spatialGrad ψ (X a)) ∂ρ₀) =
      -∫ x, spatialDiv (fun y ↦ ρ y • β y) x * ψ x := by
  have hcont_lhs : Continuous (fun x ↦ inner ℝ (β x) (spatialGrad ψ x)) :=
    hβ.continuous.inner (continuous_spatialGrad_of_contDiff hψ)
  rw [hlaw.integral_comp hX hcont_lhs.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hρ_nonneg _)]
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ψ x • (ρ x • β x)
  have hv_cd : ContDiff ℝ 1 v := hψ.smul (hρ.smul hβ)
  have hv_cs : HasCompactSupport v := hψ_cs.smul_right
  have hdiv_eq : ∀ x, spatialDiv v x =
      inner ℝ (spatialGrad ψ x) (ρ x • β x) + ψ x * spatialDiv (fun y ↦ ρ y • β y) x :=
    fun x ↦ spatialDiv_smul (hψ.differentiable one_ne_zero x)
      ((hρ.differentiable one_ne_zero x).smul (hβ.differentiable one_ne_zero x))
  have hint_a : Integrable (fun x ↦ inner ℝ (spatialGrad ψ x) (ρ x • β x)) := by
    have hcs : HasCompactSupport (fun x ↦ inner ℝ (spatialGrad ψ x) (ρ x • β x)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hg0 : spatialGrad ψ x = 0 := by
        ext i
        simp [spatialGrad_apply, hev.fderiv_eq]
      simp [hg0] at hx
    exact ((continuous_spatialGrad_of_contDiff hψ).inner
      (hρ.continuous.smul hβ.continuous)).integrable_of_hasCompactSupport hcs
  have hdiv_cont : Continuous (fun x ↦ spatialDiv (fun y ↦ ρ y • β y) x) :=
    continuous_spatialDiv (hρ.smul hβ)
  have hint_b : Integrable (fun x ↦ ψ x * spatialDiv (fun y ↦ ρ y • β y) x) :=
    (hψ.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hψ_cs.mul_right
  have h0 : ∫ x, spatialDiv v x = 0 := integral_spatialDiv_eq_zero hv_cd hv_cs
  simp_rw [hdiv_eq] at h0
  rw [integral_add hint_a hint_b] at h0
  have hcongr_l : (∫ x, ρ x • inner ℝ (β x) (spatialGrad ψ x)) =
      ∫ x, inner ℝ (spatialGrad ψ x) (ρ x • β x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, inner_smul_right, real_inner_comm]
  have hcongr_r : (∫ x, spatialDiv (fun y ↦ ρ y • β y) x * ψ x) =
      ∫ x, ψ x * spatialDiv (fun y ↦ ρ y • β y) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hcongr_l, hcongr_r]
  linarith

/-- Integration-by-parts identity (equations (14a)--(14b)): for symmetric `S`, `(X)_* ρ₀ = ρ dx`
with `ρ > 0` `C²`, and `ψ` `C²` with compact support,
`∫ S : D_x² ψ(X(a)) dρ₀(a) = ∫ (∇_x · (ρ S ∇_x log ρ))(x) ψ(x) dx`. -/
theorem integral_frobenius_hessian_eq_div
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : AEMeasurable X ρ₀)
    (hlaw : HasPushforwardLaw X ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < ρ x)
    (hψ : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) :
    (∫ a, frobeniusInner S (spatialHessian ψ (X a)) ∂ρ₀) =
      ∫ x, spatialDiv (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) x *
        ψ x := by
  have hψ_f1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hρ_f1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) (by norm_num)
  have hcont_hess : Continuous (fun x ↦ frobeniusInner S (spatialHessian ψ x)) := by
    have heq : (fun x ↦ frobeniusInner S (spatialHessian ψ x)) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          S i j * fderiv ℝ (fderiv ℝ ψ) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      ext x
      simp only [frobeniusInner_apply, spatialHessian_apply]
    rw [heq]
    refine continuous_sum_fin fun i ↦
      continuous_sum_fin fun j ↦ ?_
    refine continuous_const.mul ?_
    have h1 : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j (1 : ℝ))) :=
      (hψ_f1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact h1.clm_apply continuous_const
  rw [hlaw.integral_comp hX hcont_hess.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpos _).le]
  have hstep1 : (∫ x, ρ x • frobeniusInner S (spatialHessian ψ x)) =
      -∫ x, inner ℝ (matVec S (spatialGrad ρ x)) (spatialGrad ψ x) := by
    let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ ρ x • matVec S (spatialGrad ψ x)
    have hgradψ_cd : ContDiff ℝ 1 (spatialGrad ψ) := by
      have heq : spatialGrad ψ = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
          fun y (i : Fin d) ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
        ext y i
        exact spatialGrad_apply ψ y i
      rw [heq]
      refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp hψ_f1
    have hSgradψ_cd : ContDiff ℝ 1 (fun y ↦ matVec S (spatialGrad ψ y)) := by
      have hfun : (fun y ↦ matVec S (spatialGrad ψ y)) = matVecCLM S ∘ spatialGrad ψ := by
        funext y
        exact (matVecCLM_apply S (spatialGrad ψ y)).symm
      rw [hfun]
      exact (matVecCLM S).contDiff.comp hgradψ_cd
    have hw_cd : ContDiff ℝ 1 w := (hρ.of_le (by norm_num)).smul hSgradψ_cd
    have hw_cs : HasCompactSupport w := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hg0 : spatialGrad ψ x = 0 := by
        ext i
        simp [spatialGrad_apply, hev.fderiv_eq]
      have hS0 : matVec S 0 = 0 := by
        rw [← matVecCLM_apply]
        exact map_zero _
      rw [Function.mem_support] at hx
      dsimp only [w] at hx
      rw [hg0, hS0] at hx
      simp at hx
    have hdiv_w : ∀ x, spatialDiv w x =
        inner ℝ (spatialGrad ρ x) (matVec S (spatialGrad ψ x)) +
          ρ x * frobeniusInner S (spatialHessian ψ x) := by
      intro x
      have h1 := spatialDiv_smul (hρ.differentiable (by norm_num) x)
        (hSgradψ_cd.differentiable one_ne_zero x)
      have h2 : spatialDiv (fun y ↦ matVec S (spatialGrad ψ y)) x =
          frobeniusInner S (spatialHessian ψ x) := by
        simp only [spatialDiv_def, frobeniusInner_apply, spatialHessian_apply]
        have hcomp : ∀ i : Fin d,
            fderiv ℝ (fun y ↦ matVec S (spatialGrad ψ y) i) x (EuclideanSpace.single i 1) =
              ∑ j : Fin d, S i j * fderiv ℝ (fderiv ℝ ψ) x
                (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
          intro i
          have hfn : (fun y ↦ matVec S (spatialGrad ψ y) i) =
              ∑ j : Fin d, S i j • fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1) := by
            ext y
            simp [matVec_apply, spatialGrad_apply, smul_eq_mul]
          have hd_term : ∀ j ∈ (Finset.univ : Finset (Fin d)),
              DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x := fun j _ ↦
            (hψ_f1.differentiable one_ne_zero x).clm_apply (differentiableAt_const _)
          rw [hfn, fderiv_sum (fun j hj ↦ (hd_term j hj).const_smul (S i j)), sum_apply]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [fderiv_const_smul (hd_term j hj), smul_apply, smul_eq_mul]
          congr 1
          have hev_j : HasFDerivAt (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j (1 : ℝ)))
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
                (fderiv ℝ (fderiv ℝ ψ) x)) x :=
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
              (hψ_f1.differentiable one_ne_zero x).hasFDerivAt
          rw [hev_j.fderiv]
          simpa [Matrix.transpose_apply, spatialHessian_apply] using
            congr_fun (congr_fun (spatialHessian_isSymm (hψ.contDiffAt (x := x))) i) j
        simp_rw [hcomp]
      dsimp [w]
      rw [h1, h2]
    have hsupp_w :
        HasCompactSupport (fun x ↦ inner ℝ (spatialGrad ρ x) (matVec S (spatialGrad ψ x))) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hg0 : spatialGrad ψ x = 0 := by
        ext i
        simp [spatialGrad_apply, hev.fderiv_eq]
      have hS0 : matVec S 0 = 0 := by
        rw [← matVecCLM_apply]
        exact map_zero _
      rw [Function.mem_support] at hx
      rw [hg0, hS0] at hx
      simp at hx
    have hsupp_b : HasCompactSupport (fun x ↦ ρ x * frobeniusInner S (spatialHessian ψ x)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hh0 : spatialHessian ψ x = 0 := spatialHessian_eq_zero_of_eventuallyEq_zero hev
      rw [Function.mem_support] at hx
      rw [hh0] at hx
      simp at hx
    have hint_1 : Integrable (fun x ↦ inner ℝ (spatialGrad ρ x) (matVec S (spatialGrad ψ x))) :=
      ((continuous_spatialGrad_of_contDiff (hρ.of_le (by norm_num))).inner
        hSgradψ_cd.continuous).integrable_of_hasCompactSupport hsupp_w
    have hint_2 : Integrable (fun x ↦ ρ x * frobeniusInner S (spatialHessian ψ x)) :=
      (hρ.continuous.mul hcont_hess).integrable_of_hasCompactSupport hsupp_b
    have h0 := integral_spatialDiv_eq_zero hw_cd hw_cs
    simp_rw [hdiv_w] at h0
    rw [integral_add hint_1 hint_2] at h0
    have hsym : (∫ x, inner ℝ (spatialGrad ρ x) (matVec S (spatialGrad ψ x))) =
        ∫ x, inner ℝ (matVec S (spatialGrad ρ x)) (spatialGrad ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply]
      have hl : ∑ i : Fin d, (∑ j : Fin d, S i j * spatialGrad ψ x j) * spatialGrad ρ x i =
          ∑ i : Fin d, ∑ j : Fin d, S i j * (spatialGrad ψ x j * spatialGrad ρ x i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hr : ∑ i : Fin d, spatialGrad ψ x i * ∑ j : Fin d, S i j * spatialGrad ρ x j =
          ∑ i : Fin d, ∑ j : Fin d, S i j * (spatialGrad ψ x i * spatialGrad ρ x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hl, hr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hSij : S j i = S i j := by
        have := congr_fun (congr_fun hS j) i
        simpa [Matrix.transpose_apply] using this.symm
      rw [hSij]
    have hsmul_eq : (∫ x, ρ x • frobeniusInner S (spatialHessian ψ x)) =
        ∫ x, ρ x * frobeniusInner S (spatialHessian ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    rw [hsym] at h0
    rw [hsmul_eq]
    linarith
  have hgradρ_cd : ContDiff ℝ 1 (spatialGrad ρ) := by
    have heq : spatialGrad ρ = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun y (i : Fin d) ↦ fderiv ℝ ρ y (EuclideanSpace.single i 1) := by
      ext y i
      exact spatialGrad_apply ρ y i
    rw [heq]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp hρ_f1
  have hSgradρ_cd : ContDiff ℝ 1 (fun y ↦ matVec S (spatialGrad ρ y)) := by
    have hfun : (fun y ↦ matVec S (spatialGrad ρ y)) = matVecCLM S ∘ spatialGrad ρ := by
      funext y
      exact (matVecCLM_apply S (spatialGrad ρ y)).symm
    rw [hfun]
    exact (matVecCLM S).contDiff.comp hgradρ_cd
  let u_vec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ψ x • matVec S (spatialGrad ρ x)
  have hu_cd : ContDiff ℝ 1 u_vec := (hψ.of_le (by norm_num)).smul hSgradρ_cd
  have hu_cs : HasCompactSupport u_vec := hψ_cs.smul_right
  have hdiv_u : ∀ x, spatialDiv u_vec x =
      inner ℝ (spatialGrad ψ x) (matVec S (spatialGrad ρ x)) +
        ψ x * spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x :=
    fun x ↦ spatialDiv_smul (hψ.differentiable (by norm_num) x)
      (hSgradρ_cd.differentiable one_ne_zero x)
  have hint_u1 : Integrable (fun x ↦ inner ℝ (spatialGrad ψ x) (matVec S (spatialGrad ρ x))) := by
    have hcs :
        HasCompactSupport (fun x ↦ inner ℝ (spatialGrad ψ x) (matVec S (spatialGrad ρ x))) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hg0 : spatialGrad ψ x = 0 := by
        ext i
        simp [spatialGrad_apply, hev.fderiv_eq]
      simp [hg0] at hx
    exact ((continuous_spatialGrad_of_contDiff (hψ.of_le (by norm_num))).inner
      hSgradρ_cd.continuous).integrable_of_hasCompactSupport hcs
  have hdiv_S_cont : Continuous (fun x ↦ spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x) :=
    continuous_spatialDiv hSgradρ_cd
  have hint_u2 : Integrable (fun x ↦ ψ x * spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x) :=
    (hψ.continuous.mul hdiv_S_cont).integrable_of_hasCompactSupport hψ_cs.mul_right
  have h0_u := integral_spatialDiv_eq_zero hu_cd hu_cs
  have hfun_u : (fun x ↦ spatialDiv u_vec x) =
      (fun x ↦ inner ℝ (spatialGrad ψ x) (matVec S (spatialGrad ρ x))) +
        fun x ↦ ψ x * spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x := funext hdiv_u
  have hint_u_sum :
      (∫ x, ((fun y ↦ inner ℝ (spatialGrad ψ y) (matVec S (spatialGrad ρ y))) +
        fun y ↦ ψ y * spatialDiv (fun z ↦ matVec S (spatialGrad ρ z)) y) x) =
      (∫ x, inner ℝ (spatialGrad ψ x) (matVec S (spatialGrad ρ x))) +
      ∫ x, ψ x * spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x := integral_add hint_u1 hint_u2
  rw [hfun_u, hint_u_sum] at h0_u
  have hlog_eq : (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) =
      fun y ↦ matVec S (spatialGrad ρ y) := by
    ext y
    rw [← matVec_smul_right, smul_spatialGrad_log (hρ.differentiable (by norm_num) y) (hpos y)]
  rw [hlog_eq]
  have hcongr1 : (∫ x, inner ℝ (matVec S (spatialGrad ρ x)) (spatialGrad ψ x)) =
      ∫ x, inner ℝ (spatialGrad ψ x) (matVec S (spatialGrad ρ x)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hcongr2 : (∫ x, spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x * ψ x) =
      ∫ x, ψ x * spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hstep1, hcongr1, hcongr2]
  linarith

/-- Directional derivative of `hamiltonian` with respect to the scalar potential `ψ` along
compactly supported `C²` variations `δψ` (equation (13b)). -/
theorem hasDerivAt_hamiltonian_psi
    {R S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X P U β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ ψ δψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : AEMeasurable X ρ₀)
    (hlaw : HasPushforwardLaw X ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < ρ x)
    (hβ : ContDiff ℝ 1 β)
    (hψ : ContDiff ℝ 2 ψ) (hδψ : ContDiff ℝ 2 δψ) (hδψ_cs : HasCompactSupport δψ)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hint₁ : Integrable (fun a ↦
      frobeniusInner S (spatialHessian δψ (X a)) -
        inner ℝ (β (X a)) (spatialGrad δψ (X a))) ρ₀) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P U β (fun x ↦ ψ x + ε * δψ x))
      (∫ x, spatialDiv
        (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x *
          δψ x) 0 := by
  have hexp : ∀ ε : ℝ,
      hamiltonian R S ρ₀ X P U β (fun x ↦ ψ x + ε * δψ x) =
        hamiltonian R S ρ₀ X P U β ψ +
          ε * ∫ a, (frobeniusInner S (spatialHessian δψ (X a)) -
            inner ℝ (β (X a)) (spatialGrad δψ (X a))) ∂ρ₀ := by
    intro ε
    rw [hamiltonian_def, hamiltonian_def, ← integral_const_mul,
      ← integral_add hint₀ (hint₁.const_mul ε)]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [spatialHessian_add (hψ.contDiffAt) (contDiffAt_const.mul hδψ.contDiffAt),
      spatialHessian_smul ε hδψ.contDiffAt,
      spatialGrad_add (hψ.differentiable (by norm_num) _)
        ((hδψ.differentiable (by norm_num) _).const_mul ε),
      spatialGrad_smul ε (hδψ.differentiable (by norm_num) _),
      frobeniusInner_add_right, frobeniusInner_smul_right,
      sub_add_eq_sub_sub, inner_sub_right, inner_smul_right]
    ring
  have hibp_sum : (∫ a, (frobeniusInner S (spatialHessian δψ (X a)) -
      inner ℝ (β (X a)) (spatialGrad δψ (X a))) ∂ρ₀) =
      ∫ x, spatialDiv
        (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x *
          δψ x := by
    have hint_h : Integrable (fun a ↦ frobeniusInner S (spatialHessian δψ (X a))) ρ₀ := by
      have hcont_h : Continuous (fun x ↦ frobeniusInner S (spatialHessian δψ x)) := by
        have heq : (fun x ↦ frobeniusInner S (spatialHessian δψ x)) =
            fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
              S i j * fderiv ℝ (fderiv ℝ δψ) x (EuclideanSpace.single j 1)
                (EuclideanSpace.single i 1) := by
          ext x
          simp only [frobeniusInner_apply, spatialHessian_apply]
        rw [heq]
        refine continuous_sum_fin fun i ↦
          continuous_sum_fin fun j ↦ ?_
        refine continuous_const.mul ?_
        have h2_fderiv : Continuous (fderiv ℝ (fderiv ℝ δψ)) :=
          (hδψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
        have h2 : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ δψ) x
            (EuclideanSpace.single j (1 : ℝ))) :=
          h2_fderiv.clm_apply continuous_const
        exact h2.clm_apply continuous_const
      have hint_w : Integrable (fun x ↦ frobeniusInner S (spatialHessian δψ x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) := by
        rw [integrable_withDensity_iff hρ.continuous.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (hpos _).le]
        have hcs : HasCompactSupport (fun x ↦ frobeniusInner S (spatialHessian δψ x) * ρ x) := by
          refine HasCompactSupport.of_support_subset_isCompact hδψ_cs fun x hx ↦ ?_
          by_contra hnot
          have hev : δψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hh0 : spatialHessian δψ x = 0 := spatialHessian_eq_zero_of_eventuallyEq_zero hev
          rw [Function.mem_support] at hx
          rw [hh0] at hx
          simp at hx
        exact (hcont_h.mul hρ.continuous).integrable_of_hasCompactSupport hcs
      have hlaw_eq : Measure.map X ρ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) :=
        (hasPushforwardLaw_iff _ _ _).mp hlaw
      rw [← hlaw_eq] at hint_w
      exact hint_w.comp_aemeasurable hX
    have hint_g : Integrable (fun a ↦ inner ℝ (β (X a)) (spatialGrad δψ (X a))) ρ₀ := by
      convert hint_h.sub hint₁ using 1
      ext a
      dsimp only [Pi.sub_apply]
      ring
    rw [integral_sub hint_h hint_g,
      integral_frobenius_hessian_eq_div hS hX hlaw hρ hpos hδψ hδψ_cs,
      integral_inner_grad_eq_div hX hlaw (hρ.of_le (by norm_num)) (fun x ↦ (hpos x).le) hβ
        (hδψ.of_le (by norm_num)) hδψ_cs]
    have hlog_eq : (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) =
        fun y ↦ matVec S (spatialGrad ρ y) := by
      ext y
      rw [← matVec_smul_right, smul_spatialGrad_log (hρ.differentiable (by norm_num) y) (hpos y)]
    have hdiv_flux : ∀ x,
        spatialDiv (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x *
          δψ x =
        spatialDiv (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) x * δψ x +
          spatialDiv (fun y ↦ ρ y • β y) x * δψ x := by
      intro x
      rw [spatialDiv_relabelingFlux hρ.contDiffAt (hpos x) (hβ.differentiable one_ne_zero x),
        hlog_eq]
      ring
    have hint_f1 : Integrable
        (fun x ↦ spatialDiv (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) x *
          δψ x) := by
      rw [hlog_eq]
      have hgradρ_cd : ContDiff ℝ 1 (spatialGrad ρ) := by
        have heq : spatialGrad ρ = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
            fun y (i : Fin d) ↦ fderiv ℝ ρ y (EuclideanSpace.single i 1) := by
          ext y i
          exact spatialGrad_apply ρ y i
        rw [heq]
        refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
          (hρ.fderiv_right (m := 1) (by norm_num))
      have hSgradρ_cd : ContDiff ℝ 1 (fun y ↦ matVec S (spatialGrad ρ y)) := by
        have hfun : (fun y ↦ matVec S (spatialGrad ρ y)) = matVecCLM S ∘ spatialGrad ρ := by
          funext y
          exact (matVecCLM_apply S (spatialGrad ρ y)).symm
        rw [hfun]
        exact (matVecCLM S).contDiff.comp hgradρ_cd
      have hdiv_cont : Continuous (fun x ↦ spatialDiv (fun y ↦ matVec S (spatialGrad ρ y)) x) :=
        continuous_spatialDiv hSgradρ_cd
      exact (hdiv_cont.mul hδψ.continuous).integrable_of_hasCompactSupport hδψ_cs.mul_left
    have hint_f2 : Integrable (fun x ↦ spatialDiv (fun y ↦ ρ y • β y) x * δψ x) :=
      ((continuous_spatialDiv ((hρ.of_le (by norm_num)).smul hβ)).mul
        hδψ.continuous).integrable_of_hasCompactSupport hδψ_cs.mul_left
    have hfun_sum :
        (fun x ↦ spatialDiv
          (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x *
            δψ x) =
        (fun x ↦ spatialDiv (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) x *
          δψ x) +
        fun x ↦ spatialDiv (fun y ↦ ρ y • β y) x * δψ x := funext hdiv_flux
    have hint_sum :
        (∫ x, ((fun y ↦ spatialDiv
          (fun z ↦ ρ z • matVec S (spatialGrad (fun w ↦ Real.log (ρ w)) z)) y * δψ y) +
          fun y ↦ spatialDiv (fun z ↦ ρ z • β z) y * δψ y) x) =
        (∫ x, spatialDiv
          (fun y ↦ ρ y • matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y)) x * δψ x) +
        ∫ x, spatialDiv (fun y ↦ ρ y • β y) x * δψ x := integral_add hint_f1 hint_f2
    rw [hfun_sum, hint_sum]
    ring
  have hfun_eps :
      (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P U β (fun x ↦ ψ x + ε * δψ x)) =
      fun ε : ℝ ↦ hamiltonian R S ρ₀ X P U β ψ +
        ε * ∫ x, spatialDiv
          (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x *
            δψ x :=
    funext fun ε ↦ by rw [hexp, hibp_sum]
  rw [hfun_eps]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
    (hamiltonian R S ρ₀ X P U β ψ)

/-- Stationarity of `hamiltonian` with respect to smooth compactly supported perturbations `δψ`
is equivalent to the relabeling-flux constraint `∇_x · (ρ (β + Σ ∇_x log ρ)) = 0`
(equation (13b)). -/
theorem hamiltonian_stationary_psi_pointwise
    {R S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X P U β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : AEMeasurable X ρ₀)
    (hlaw : HasPushforwardLaw X ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < ρ x)
    (hβ : ContDiff ℝ 1 β) (hψ : ContDiff ℝ 2 ψ)
    (hint₀ : Integrable (fun a ↦
      inner ℝ (P a) (U a) + frobeniusInner S (spatialHessian ψ (X a)) -
        (1 / 2 : ℝ) * weightedNormSq R (U a) +
        inner ℝ (β (X a)) (P a - spatialGrad ψ (X a))) ρ₀)
    (hstat : ∀ δψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 δψ → HasCompactSupport δψ →
      Integrable (fun a ↦
        frobeniusInner S (spatialHessian δψ (X a)) -
          inner ℝ (β (X a)) (spatialGrad δψ (X a))) ρ₀ →
      deriv (fun ε : ℝ ↦ hamiltonian R S ρ₀ X P U β (fun x ↦ ψ x + ε * δψ x)) 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv
      (fun y ↦ ρ y • (β y + matVec S (spatialGrad (fun z ↦ Real.log (ρ z)) y))) x = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    spatialDiv (fun z ↦ ρ z • (β z + matVec S (spatialGrad (fun w ↦ Real.log (ρ w)) z))) y
  have hg_cont : Continuous g := by
    have hfun : g = fun y ↦
        spatialDiv (fun z ↦ ρ z • β z) y + spatialDiv (fun z ↦ matVec S (spatialGrad ρ z)) y :=
      funext fun y ↦ spatialDiv_relabelingFlux hρ.contDiffAt (hpos y)
        (hβ.differentiable one_ne_zero y)
    rw [hfun]
    have hc1 : Continuous (fun y ↦ spatialDiv (fun z ↦ ρ z • β z) y) :=
      continuous_spatialDiv ((hρ.of_le (by norm_num)).smul hβ)
    have hc2 : Continuous (fun y ↦ spatialDiv (fun z ↦ matVec S (spatialGrad ρ z)) y) := by
      have hgradρ_cd : ContDiff ℝ 1 (spatialGrad ρ) := by
        have heq : spatialGrad ρ = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
            fun z (i : Fin d) ↦ fderiv ℝ ρ z (EuclideanSpace.single i 1) := by
          ext z i
          exact spatialGrad_apply ρ z i
        rw [heq]
        refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
          (hρ.fderiv_right (m := 1) (by norm_num))
      have hSgradρ_cd : ContDiff ℝ 1 (fun z ↦ matVec S (spatialGrad ρ z)) := by
        have hfn : (fun z ↦ matVec S (spatialGrad ρ z)) = matVecCLM S ∘ spatialGrad ρ := by
          funext z
          exact (matVecCLM_apply S (spatialGrad ρ z)).symm
        rw [hfn]
        exact (matVecCLM S).contDiff.comp hgradρ_cd
      exact continuous_spatialDiv hSgradρ_cd
    exact hc1.add hc2
  by_contra hne
  have hpos_sq : 0 < g x * g x := mul_self_pos.mpr hne
  have hcont_mul : ContinuousAt (fun y ↦ g y * g x) x :=
    (hg_cont.mul continuous_const).continuousAt
  have hev_ball : ∀ᶠ y in 𝓝 x, (0 : ℝ) < g y * g x :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hcont_mul hpos_sq
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hev_ball
  let b : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let δψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ b y * g x
  have hδψ_cd : ContDiff ℝ 2 δψ :=
    ((b.contDiff (n := 2)).of_le (by norm_num)).mul contDiff_const
  have hδψ_cs : HasCompactSupport δψ := b.hasCompactSupport.mul_right
  have hint_δψ : Integrable (fun a ↦
      frobeniusInner S (spatialHessian δψ (X a)) -
        inner ℝ (β (X a)) (spatialGrad δψ (X a))) ρ₀ := by
    have hcont_test : Continuous (fun y ↦
        frobeniusInner S (spatialHessian δψ y) - inner ℝ (β y) (spatialGrad δψ y)) := by
      refine Continuous.sub ?_ (hβ.continuous.inner (continuous_spatialGrad_of_contDiff
        (hδψ_cd.of_le (by norm_num))))
      have heq : (fun y ↦ frobeniusInner S (spatialHessian δψ y)) =
          fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
            S i j * fderiv ℝ (fderiv ℝ δψ) y (EuclideanSpace.single j 1)
              (EuclideanSpace.single i 1) := by
        ext y
        simp only [frobeniusInner_apply, spatialHessian_apply]
      rw [heq]
      refine continuous_sum_fin fun i ↦
        continuous_sum_fin fun j ↦ ?_
      refine continuous_const.mul ?_
      have h2_fderiv : Continuous (fderiv ℝ (fderiv ℝ δψ)) :=
        (hδψ_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
      have h2 : Continuous (fun y ↦ fderiv ℝ (fderiv ℝ δψ) y
          (EuclideanSpace.single j (1 : ℝ))) :=
        h2_fderiv.clm_apply continuous_const
      exact h2.clm_apply continuous_const
    have hcs_test : HasCompactSupport (fun y ↦
        frobeniusInner S (spatialHessian δψ y) - inner ℝ (β y) (spatialGrad δψ y)) := by
      refine HasCompactSupport.of_support_subset_isCompact hδψ_cs fun y hy ↦ ?_
      by_contra hnot
      have hev : δψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hg0 : spatialGrad δψ y = 0 := by
        ext i
        simp [spatialGrad_apply, hev.fderiv_eq]
      have hh0 : spatialHessian δψ y = 0 := spatialHessian_eq_zero_of_eventuallyEq_zero hev
      rw [Function.mem_support] at hy
      rw [hh0, hg0] at hy
      simp at hy
    have hint_w : Integrable (fun y ↦
        frobeniusInner S (spatialHessian δψ y) - inner ℝ (β y) (spatialGrad δψ y))
        (volume.withDensity fun y ↦ ENNReal.ofReal (ρ y)) := by
      rw [integrable_withDensity_iff hρ.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (hpos _).le]
      exact (hcont_test.mul hρ.continuous).integrable_of_hasCompactSupport hcs_test.mul_right
    have hlaw_eq : Measure.map X ρ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) :=
      (hasPushforwardLaw_iff _ _ _).mp hlaw
    rw [← hlaw_eq] at hint_w
    exact hint_w.comp_aemeasurable hX
  have h0 := hstat δψ hδψ_cd hδψ_cs hint_δψ
  rw [(hasDerivAt_hamiltonian_psi hS hX hlaw hρ hpos hβ hψ hδψ_cd hδψ_cs hint₀ hint_δψ).deriv] at h0
  have hnonneg : 0 ≤ fun y ↦ g y * δψ y := by
    intro y
    dsimp [δψ]
    have h1 : g y * (b y * g x) = b y * (g y * g x) := by ring
    rw [h1]
    by_cases hy : y ∈ Metric.ball x r
    · exact mul_nonneg (b.nonneg' y) (hr_ball hy).le
    · have hby : b y = 0 := Function.notMem_support.mp (by rwa [b.support_eq])
      simp [hby]
  have hint_pos : 0 < ∫ y, g y * δψ y := by
    have hint_int : Integrable (fun y ↦ g y * δψ y) :=
      (hg_cont.mul hδψ_cd.continuous).integrable_of_hasCompactSupport hδψ_cs.mul_left
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg) hint_int]
    have hsub : Metric.ball x r ⊆ Function.support (fun y ↦ g y * δψ y) := by
      intro y hy
      have hpos_y : 0 < g y * δψ y := by
        dsimp [δψ]
        have h1 : g y * (b y * g x) = b y * (g y * g x) := by ring
        rw [h1]
        exact mul_pos (b.pos_of_mem_ball hy) (hr_ball hy)
      exact Function.mem_support.mpr hpos_y.ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume x hr_pos) (measure_mono hsub)
  linarith

end RelabelingAndIBP

section EnergyConservation

variable {d : ℕ}

/-- Coincidence of the Hamiltonian and energy functional on the constraint manifold (equation (18)):
when `P = ∇_x ψ(X)` (equation (13a)) and `P = R⁻¹ U` (equation (13c)),
`ℋ(X, P, U, β, ψ) = ℰ(X, U, ψ)`. -/
theorem hamiltonian_eq_energyFunctional
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h11a : ∀ a, P a = spatialGrad ψ (X a))
    (h11c : ∀ a, P a = matVec R⁻¹ (U a)) :
    hamiltonian R S ρ₀ X P U β ψ = energyFunctional R S ρ₀ X U ψ := by
  rw [hamiltonian_def, energyFunctional_def]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  have hPU : inner ℝ (P a) (U a) = weightedNormSq R (U a) := by
    rw [h11c a, weightedNormSq_eq_inner, real_inner_comm]
  rw [hPU, h11a a, sub_self, inner_zero_right, add_zero]
  ring

/-- Conservation of the Hamiltonian along trajectories where its time derivative vanishes
on `[0, T]` (equation (18)). -/
theorem hamiltonian_const_of_hasDerivAt_zero
    {T : ℝ} (hT : 0 ≤ T)
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ hamiltonian R S ρ₀ (X s) (P s) (U s) (β s) (ψ s)) 0 t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    hamiltonian R S ρ₀ (X t) (P t) (U t) (β t) (ψ t) =
      hamiltonian R S ρ₀ (X 0) (P 0) (U 0) (β 0) (ψ 0) := by
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le (C := (0 : ℝ))
    (fun s hs ↦ (hderiv s hs).differentiableAt)
    (fun s hs ↦ by simp [(hderiv s hs).deriv])
    (convex_Icc (0 : ℝ) T) (Set.left_mem_Icc.mpr hT) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Conservation of the energy functional `ℰ` along trajectories of the McKean--Pontryagin
system (equation (18)): combining `hamiltonian_eq_energyFunctional` at `t` and `0` with
conservation of the Hamiltonian yields `ℰ(X_t, U_t, ψ_t) = ℰ(X_0, U_0, ψ_0)`. -/
theorem energyFunctional_const
    {T : ℝ} (hT : 0 ≤ T)
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (X P U β : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h11a : ∀ t ∈ Set.Icc 0 T, ∀ a, P t a = spatialGrad (ψ t) (X t a))
    (h11c : ∀ t ∈ Set.Icc 0 T, ∀ a, P t a = matVec R⁻¹ (U t a))
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ hamiltonian R S ρ₀ (X s) (P s) (U s) (β s) (ψ s)) 0 t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    energyFunctional R S ρ₀ (X t) (U t) (ψ t) =
      energyFunctional R S ρ₀ (X 0) (U 0) (ψ 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
  rw [← hamiltonian_eq_energyFunctional R S ρ₀ (X t) (P t) (U t) (β t) (ψ t)
      (h11a t ht) (h11c t ht),
    ← hamiltonian_eq_energyFunctional R S ρ₀ (X 0) (P 0) (U 0) (β 0) (ψ 0)
      (h11a 0 h0) (h11c 0 h0)]
  exact hamiltonian_const_of_hasDerivAt_zero hT R S ρ₀ X P U β ψ hderiv ht

/-- Vanishing of the time derivative of the Hamiltonian along a solution of the
McKean--Pontryagin equations (12a)--(12b) and constraints (13a)--(13c) (equation (18)). -/
theorem hasDerivAt_hamiltonian_along_trajectory
    {R S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {X Xdot P Pdot U Udot β βdot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ ψ dtψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ}
    (hX_meas : AEMeasurable (X t) ρ₀)
    (hlaw : HasPushforwardLaw (X t) ρ₀ (volume.withDensity fun x ↦ ENNReal.ofReal (ρ t x)))
    (hρ : ContDiff ℝ 2 (ρ t)) (hpos : ∀ x, 0 < ρ t x)
    (hβ : ContDiff ℝ 1 (β t))
    (hdtψ : ContDiff ℝ 2 (dtψ t)) (hdtψ_cs : HasCompactSupport (dtψ t))
    (h10a : ∀ a, Xdot t a = U t a + β t (X t a))
    (h10b : ∀ a, -Pdot t a =
      spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
        matVec (spatialHessian (ψ t) (X t a)) (β t (X t a)))
    (h11a : ∀ a, P t a = spatialGrad (ψ t) (X t a))
    (h11b : ∀ x, spatialDiv
      (fun y ↦ ρ t y • (β t y + matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y))) x = 0)
    (h11c : ∀ a, P t a = matVec R⁻¹ (U t a))
    (hint_hess : Integrable (fun a ↦ frobeniusInner S (spatialHessian (dtψ t) (X t a))) ρ₀)
    (hint_grad : Integrable (fun a ↦ inner ℝ (β t (X t a)) (spatialGrad (dtψ t) (X t a))) ρ₀)
    (hchain : HasDerivAt (fun s ↦ hamiltonian R S ρ₀ (X s) (P s) (U s) (β s) (ψ s))
      (∫ a, (inner ℝ (Pdot t a) (U t a + β t (X t a)) +
        inner ℝ (P t a - matVec R⁻¹ (U t a)) (Udot t a) +
        inner ℝ (P t a - spatialGrad (ψ t) (X t a)) (βdot t a) +
        inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (Xdot t a) +
        (frobeniusInner S (spatialHessian (dtψ t) (X t a)) -
          inner ℝ (β t (X t a)) (spatialGrad (dtψ t) (X t a)))) ∂ρ₀) t) :
    HasDerivAt (fun s ↦ hamiltonian R S ρ₀ (X s) (P s) (U s) (β s) (ψ s)) 0 t := by
  have hzero_val : (∫ a, (inner ℝ (Pdot t a) (U t a + β t (X t a)) +
      inner ℝ (P t a - matVec R⁻¹ (U t a)) (Udot t a) +
      inner ℝ (P t a - spatialGrad (ψ t) (X t a)) (βdot t a) +
      inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
        matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (Xdot t a) +
      (frobeniusInner S (spatialHessian (dtψ t) (X t a)) -
        inner ℝ (β t (X t a)) (spatialGrad (dtψ t) (X t a)))) ∂ρ₀) = 0 := by
    have hsimp : (fun a ↦ inner ℝ (Pdot t a) (U t a + β t (X t a)) +
        inner ℝ (P t a - matVec R⁻¹ (U t a)) (Udot t a) +
        inner ℝ (P t a - spatialGrad (ψ t) (X t a)) (βdot t a) +
        inner ℝ (spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
          matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))) (Xdot t a) +
        (frobeniusInner S (spatialHessian (dtψ t) (X t a)) -
          inner ℝ (β t (X t a)) (spatialGrad (dtψ t) (X t a)))) =
        fun a ↦ frobeniusInner S (spatialHessian (dtψ t) (X t a)) -
          inner ℝ (β t (X t a)) (spatialGrad (dtψ t) (X t a)) := by
      ext a
      have hP1 : P t a - matVec R⁻¹ (U t a) = 0 := sub_eq_zero.mpr (h11c a)
      have hP2 : P t a - spatialGrad (ψ t) (X t a) = 0 := sub_eq_zero.mpr (h11a a)
      rw [hP1, hP2, ← h10a a, ← h10b a, inner_zero_left, inner_zero_left, inner_neg_left]
      ring
    rw [hsimp, integral_sub hint_hess hint_grad,
      integral_frobenius_hessian_eq_div hS hX_meas hlaw hρ hpos hdtψ hdtψ_cs,
      integral_inner_grad_eq_div hX_meas hlaw (hρ.of_le (by norm_num)) (fun x ↦ (hpos x).le) hβ
        (hdtψ.of_le (by norm_num)) hdtψ_cs]
    have hdiv_zero : ∀ x,
        spatialDiv (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) x *
          dtψ t x -
        -(spatialDiv (fun y ↦ ρ t y • β t y) x * dtψ t x) = 0 := by
      intro x
      have hflux := spatialDiv_relabelingFlux (S := S) hρ.contDiffAt (hpos x)
        (hβ.differentiable one_ne_zero x)
      have h11b_x := h11b x
      rw [hflux] at h11b_x
      have hsum0 : (spatialDiv (fun y ↦ ρ t y • β t y) x +
          spatialDiv (fun y ↦ matVec S (spatialGrad (ρ t) y)) x) * dtψ t x = 0 := by
        rw [h11b_x, zero_mul]
      have hlog_eq : (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) =
          fun y ↦ matVec S (spatialGrad (ρ t) y) := by
        ext y
        rw [← matVec_smul_right, smul_spatialGrad_log (hρ.differentiable (by norm_num) y) (hpos y)]
      rw [hlog_eq]
      linarith
    have heq0 : (∫ x, spatialDiv
        (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) x * dtψ t x) -
        -(∫ x, spatialDiv (fun y ↦ ρ t y • β t y) x * dtψ t x) =
        ∫ x, (spatialDiv
          (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) x * dtψ t x -
          -(spatialDiv (fun y ↦ ρ t y • β t y) x * dtψ t x)) := by
      have h1 : Integrable (fun x ↦ spatialDiv
          (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) x * dtψ t x) := by
        have hlog_eq : (fun y ↦ ρ t y • matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y)) =
            fun y ↦ matVec S (spatialGrad (ρ t) y) := by
          ext y
          rw [← matVec_smul_right,
            smul_spatialGrad_log (hρ.differentiable (by norm_num) y) (hpos y)]
        rw [hlog_eq]
        have hgradρ_cd : ContDiff ℝ 1 (spatialGrad (ρ t)) := by
          have heq : spatialGrad (ρ t) = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
              fun y (i : Fin d) ↦ fderiv ℝ (ρ t) y (EuclideanSpace.single i 1) := by
            ext y i
            exact spatialGrad_apply (ρ t) y i
          rw [heq]
          refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
            (hρ.fderiv_right (m := 1) (by norm_num))
        have hSgradρ_cd : ContDiff ℝ 1 (fun y ↦ matVec S (spatialGrad (ρ t) y)) := by
          have hfun : (fun y ↦ matVec S (spatialGrad (ρ t) y)) =
              matVecCLM S ∘ spatialGrad (ρ t) := by
            funext y
            exact (matVecCLM_apply S (spatialGrad (ρ t) y)).symm
          rw [hfun]
          exact (matVecCLM S).contDiff.comp hgradρ_cd
        exact ((continuous_spatialDiv hSgradρ_cd).mul
          hdtψ.continuous).integrable_of_hasCompactSupport hdtψ_cs.mul_left
      have h2 : Integrable (fun x ↦ spatialDiv (fun y ↦ ρ t y • β t y) x * dtψ t x) :=
        ((continuous_spatialDiv ((hρ.of_le (by norm_num)).smul hβ)).mul
          hdtψ.continuous).integrable_of_hasCompactSupport hdtψ_cs.mul_left
      rw [← integral_neg]
      exact (integral_sub h1 h2.neg).symm
    rw [heq0]
    simp_rw [hdiv_zero]
    simp
  rwa [hzero_val] at hchain

end EnergyConservation

end Papers.arxiv_2603_30019
