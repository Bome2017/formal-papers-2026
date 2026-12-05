module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_12256.AlgebraicStructure
public import Papers.arxiv_2606_12256.ContinuumModel
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Continuum Energy Evolution and Strong Phase Conservation

Energy-dissipation evolution laws (`lem: alternative energy evolution`, Lemma 3.2, and
Appendix A.1) and strong phase volume and mass conservation (Section 2.2 of `arXiv:2606.12256`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_12256

open TauCeti.PDE (directionalConvection divVec)

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)

section ContinuumHierHelpers
variable {N d : ℕ}

private theorem diff_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Fin d → ℝ} {x : E} (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (F y)) x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp x (differentiableAt_pi.mpr hF)

private theorem diff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Euc d} {x : E} (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ F y i) x :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).differentiableAt.comp x hF

private theorem grad_apply {f : Euc d → ℝ} {x : Euc d} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

private theorem diff_grad {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (gradient u) x :=
  (hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private theorem cd_space {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : ContDiffAt ℝ 2 (u t) x :=
  hu.comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem diff_time {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : DifferentiableAt ℝ (fun s ↦ u s x) t :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (hu.differentiableAt (by simp))).differentiableAt

private theorem diff_totalDensity (ρ : Fin N → ℝ) {φ : Fin N → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    DifferentiableAt ℝ (fun y ↦ totalDensity ρ (fun α ↦ φ α y)) x := by
  simp_rw [totalDensity_apply]; exact DifferentiableAt.fun_sum fun α _ ↦ (hφ α).const_mul (ρ α)

private theorem divVec_zero_field (x : Euc d) : divVec (0 : Euc d → Euc d) x = 0 := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]; simp

private theorem inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (u : E) :
    ⟪gradient f x, u⟫_ℝ = fderiv ℝ f x u := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv]

private theorem divVec_add_fun {F G : Euc d → Euc d} {x : Euc d} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    divVec (fun y ↦ F y + G y) x = divVec F x + divVec G x :=
  TauCeti.PDE.divVec_add hF hG

private theorem divVec_const_smul_fun {c : ℝ} {F : Euc d → Euc d} {x : Euc d}
    (hF : DifferentiableAt ℝ F x) : divVec (fun y ↦ c • F y) x = c * divVec F x := by
  rw [TauCeti.PDE.divVec_smul_fun (differentiableAt_const c) hF,
    show gradient (fun _ : Euc d ↦ c) x = 0 by simp, inner_zero_left, zero_add]

private theorem diff_partialPsiGrad_comp {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ}
    {φ : Fin N → Euc d → ℝ} {x : Euc d}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ x, fun γ ↦ gradient (φ γ) x))
    (hφ : ∀ γ, ContDiffAt ℝ 2 (φ γ) x) (α : Fin N) :
    DifferentiableAt ℝ
      (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α) x := by
  have hpq : DifferentiableAt ℝ (fun y ↦ (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y)) x :=
    (differentiableAt_pi.mpr fun γ ↦ (hφ γ).differentiableAt (by simp)).prodMk
      (differentiableAt_pi.mpr fun γ ↦ diff_grad (hφ γ))
  have hfd_psi := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hnhd : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (Function.uncurry ψ) (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y) := by
    filter_upwards [hpq.continuousAt.preimage_mem_nhds (hψ.eventually (by simp))] with y hy
    change ContDiffAt ℝ 2 (Function.uncurry ψ) _ at hy
    exact hy.differentiableAt (by norm_num)
  refine diff_toLp fun j ↦ ?_
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : Fin N → ℝ),
    ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Euc d) α (EuclideanSpace.single j (1 : ℝ)))
  have heq : (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α j) =ᶠ[𝓝 x]
      fun y ↦ ev (fderiv ℝ (Function.uncurry ψ) (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y)) := by
    filter_upwards [hnhd] with y hy
    have hq : fderiv ℝ (fun q ↦ ψ (fun γ ↦ φ γ y) q) (fun γ ↦ gradient (φ γ) y) =
        (fderiv ℝ (Function.uncurry ψ) (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y)).comp
          ((0 : (Fin N → Euc d) →L[ℝ] (Fin N → ℝ)).prod (ContinuousLinearMap.id ℝ _)) :=
      (hy.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv
    have hin : partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α j =
        ⟪partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α,
          EuclideanSpace.single j 1⟫_ℝ := by rw [EuclideanSpace.inner_single_right]; simp
    rw [hin, inner_partialPsiGrad_left, hq]; rfl
  exact (ev.hasFDerivAt.comp x
    (hfd_psi.hasFDerivAt.comp x hpq.hasFDerivAt)).differentiableAt.congr_of_eventuallyEq heq

private theorem hd_totalDensity (ρ : Fin N → ℝ) {φ : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hφ : ∀ α, DifferentiableAt ℝ (fun s ↦ φ α s x) t) :
    HasDerivAt (fun s ↦ totalDensity ρ (fun α ↦ φ α s x))
      (∑ α, ρ α * deriv (fun s ↦ φ α s x) t) t := by
  rw [funext fun s ↦ totalDensity_apply ρ (fun α ↦ φ α s x)]
  exact HasDerivAt.fun_sum fun α _ ↦ ((hφ α).hasDerivAt).const_mul (ρ α)

private theorem div_totalDensity_smul_v (ρ : Fin N → ℝ) {v : Euc d → Euc d}
    {φ : Fin N → Euc d → ℝ} {x : Euc d} (hv : DifferentiableAt ℝ v x)
    (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) x =
      ∑ α, ρ α * divVec (fun y ↦ φ α y • v y) x := by
  rw [show (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) =
      fun y ↦ ∑ α, (ρ α) • (φ α y • v y) by ext y i; simp [totalDensity_apply, Finset.sum_mul,
        mul_assoc],
    TauCeti.PDE.divVec_sum Finset.univ (F := fun α y ↦ (ρ α) • (φ α y • v y))
      (fun α _ ↦ ((hφ α).smul hv).const_smul (ρ α))]
  exact Finset.sum_congr rfl fun α _ ↦ divVec_const_smul_fun ((hφ α).smul hv)

private theorem diff_phaseDiffusiveFlux (m : Fin N → Fin N → ℝ) {φ g : Fin N → Euc d → ℝ}
    {x : Euc d} (hφ : ∀ γ, DifferentiableAt ℝ (φ γ) x) (hg : ∀ β, ContDiffAt ℝ 2 (g β) x)
    (α : Fin N) : DifferentiableAt ℝ (phaseDiffusiveFlux m φ g α) x := by
  have hmob : ∀ β, DifferentiableAt ℝ (fun y ↦ mobilityMatrix m (fun γ ↦ φ γ y) α β) x :=
    fun β ↦ by
      by_cases hαβ : α = β
      · subst hαβ; simp_rw [mobilityMatrix_self]
        exact (hφ α).mul (DifferentiableAt.fun_sum (u := Finset.univ.erase α)
          fun γ _ ↦ (hφ γ).const_mul (m α γ))
      · simp_rw [mobilityMatrix_ne m _ hαβ]; exact ((hφ α).const_mul (-m α β)).mul (hφ β)
  rw [funext (phaseDiffusiveFlux_apply m φ g α)]
  exact (DifferentiableAt.fun_sum (u := Finset.univ) fun β _ ↦ (hmob β).smul (diff_grad (hg β))).neg

end ContinuumHierHelpers

/-! ### 3. Energy and dissipation evolution laws -/

section EnergyDissipation
variable {N d : ℕ}

/-- Continuum kinetic energy density `(1 / 2) * totalDensity ρ φ * ‖v‖ ^ 2`. -/
def kineticDensity (ρ : Fin N → ℝ) (v : Euc d) (φ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * totalDensity ρ φ * ‖v‖ ^ 2
theorem kineticDensity_def :
    kineticDensity (N := N) (d := d) = fun ρ v φ ↦ (1 / 2 : ℝ) * totalDensity ρ φ * ‖v‖ ^ 2 := by
  rfl
@[simp] theorem kineticDensity_apply (ρ : Fin N → ℝ) (v : Euc d) (φ : Fin N → ℝ) :
    kineticDensity ρ v φ = (1 / 2 : ℝ) * totalDensity ρ φ * ‖v‖ ^ 2 := by rfl

/-- Continuum gravitational potential energy density `totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ`. -/
def gravDensity (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec x : Euc d) (φ : Fin N → ℝ) : ℝ :=
  totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ
theorem gravDensity_def : gravDensity (N := N) (d := d) =
    fun ρ gGrav jVec x φ ↦ totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ := by rfl
@[simp] theorem gravDensity_apply (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec x : Euc d) (φ : Fin N → ℝ) :
    gravDensity ρ gGrav jVec x φ = totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ := by rfl

/-- Pointwise continuum total energy density `K + G + Ψ` at `(t, x)`. -/
def energyDensity (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ)
    (t : ℝ) (x : Euc d) : ℝ :=
  kineticDensity ρ (v t x) (fun α ↦ φ α t x) + gravDensity ρ gGrav jVec x (fun α ↦ φ α t x) +
    ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x)
theorem energyDensity_def : energyDensity (N := N) (d := d) = fun ρ gGrav jVec ψ v φ t x ↦
    kineticDensity ρ (v t x) (fun α ↦ φ α t x) + gravDensity ρ gGrav jVec x (fun α ↦ φ α t x) +
      ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) := by rfl
@[simp] theorem energyDensity_apply (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ)
    (t : ℝ) (x : Euc d) : energyDensity ρ gGrav jVec ψ v φ t x =
      kineticDensity ρ (v t x) (fun α ↦ φ α t x) + gravDensity ρ gGrav jVec x (fun α ↦ φ α t x) +
        ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) := by rfl

/-- Total continuum energy functional `∫ x in Ω, energyDensity ... t x`. -/
def totalEnergy (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (Ω : Set (Euc d)) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : ℝ := ∫ x in Ω, energyDensity ρ gGrav jVec ψ v φ t x
theorem totalEnergy_def : totalEnergy (N := N) (d := d) =
    fun ρ gGrav jVec ψ Ω v φ t ↦ ∫ x in Ω, energyDensity ρ gGrav jVec ψ v φ t x := by rfl
@[simp] theorem totalEnergy_apply (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (Ω : Set (Euc d)) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) :
    totalEnergy ρ gGrav jVec ψ Ω v φ t = ∫ x in Ω, energyDensity ρ gGrav jVec ψ v φ t x := by rfl

/-- Pointwise viscous plus diffusive dissipation density at `(t, x)`. -/
def dissipationDensity (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (v : ℝ → Euc d → Euc d)
    (φ g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  2 * ν * frobeniusInner (devSymmGrad (jacobianMatrix (v t) x))
      (devSymmGrad (jacobianMatrix (v t) x)) +
    ν * (barLam + 2 / (d : ℝ)) * (divVec (v t) x) ^ 2 +
    ∑ α, ∑ β, mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (g α t) x, gradient (g β t) x⟫_ℝ
theorem dissipationDensity_def : dissipationDensity (N := N) (d := d) = fun ν barLam m v φ g t x ↦
    2 * ν * frobeniusInner (devSymmGrad (jacobianMatrix (v t) x))
        (devSymmGrad (jacobianMatrix (v t) x)) +
      ν * (barLam + 2 / (d : ℝ)) * (divVec (v t) x) ^ 2 + ∑ α, ∑ β,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (g α t) x, gradient (g β t) x⟫_ℝ := by
  rfl
@[simp] theorem dissipationDensity_apply (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    dissipationDensity ν barLam m v φ g t x =
      2 * ν * frobeniusInner (devSymmGrad (jacobianMatrix (v t) x))
          (devSymmGrad (jacobianMatrix (v t) x)) +
        ν * (barLam + 2 / (d : ℝ)) * (divVec (v t) x) ^ 2 + ∑ α, ∑ β,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (g α t) x, gradient (g β t) x⟫_ℝ :=
  by rfl

/-- Continuum viscous plus diffusive dissipation rate functional. -/
def dissipationRate (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (Ω : Set (Euc d))
    (v : ℝ → Euc d → Euc d) (φ g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, dissipationDensity ν barLam m v φ g t x
theorem dissipationRate_def : dissipationRate (N := N) (d := d) =
    fun ν barLam m Ω v φ g t ↦ ∫ x in Ω, dissipationDensity ν barLam m v φ g t x := by rfl
@[simp] theorem dissipationRate_apply (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (Ω : Set (Euc d))
    (v : ℝ → Euc d → Euc d) (φ g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) :
    dissipationRate ν barLam m Ω v φ g t =
      ∫ x in Ω, dissipationDensity ν barLam m v φ g t x := by rfl

/-- Nonnegativity of the continuum dissipation rate on measurable domains. -/
theorem dissipationRate_nonneg {ν barLam : ℝ} (hν : 0 ≤ ν) (hbar : -(2 / (d : ℝ)) ≤ barLam)
    {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β)
    {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω) (v : ℝ → Euc d → Euc d)
    {φ : Fin N → ℝ → Euc d → ℝ} (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (hφ : ∀ x ∈ Ω, ∀ α, 0 ≤ φ α t x) : 0 ≤ dissipationRate ν barLam m Ω v φ g t := by
  rw [dissipationRate_apply]
  refine setIntegral_nonneg hΩ fun x hx ↦ add_nonneg (add_nonneg ?_ ?_) ?_
  · refine mul_nonneg (mul_nonneg zero_le_two hν) ?_; rw [frobeniusInner_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  · exact mul_nonneg (mul_nonneg hν (by linarith)) (sq_nonneg _)
  · exact mobilityQuadratic_nonneg hm hm_nonneg (hφ x hx) _

/-- Spatial energy-flux vector field of the conservative `(v, φ, λ, μ)` formulation. -/
def sys2EnergyFluxVec (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (gGrav : ℝ)
    (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : Euc d :=
  (kineticDensity ρ (v t x) (fun α ↦ φ α t x) + ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) +
      gravDensity ρ gGrav jVec x (fun α ↦ φ α t x)) • v t x -
    stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) x)) (v t x) +
    vecTransposeMulTensor (kortewegTensor ψ (fun α ↦ φ α t) (fun α ↦ μ α t) x) (v t x) +
    lam t x • v t x + (∑ α, chemPotG ρ μ lam α t x •
      phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α x) -
    ∑ α, materialDeriv v (φ α) t x •
      partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α
theorem sys2EnergyFluxVec_def : sys2EnergyFluxVec (N := N) (d := d) =
    fun ρ ν barLam m gGrav jVec ψ v φ lam μ t x ↦
      (kineticDensity ρ (v t x) (fun α ↦ φ α t x) +
          ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) +
          gravDensity ρ gGrav jVec x (fun α ↦ φ α t x)) • v t x -
        stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) x)) (v t x) +
        vecTransposeMulTensor (kortewegTensor ψ (fun α ↦ φ α t) (fun α ↦ μ α t) x) (v t x) +
        lam t x • v t x + (∑ α, chemPotG ρ μ lam α t x •
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α x) -
        ∑ α, materialDeriv v (φ α) t x •
          partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α := by rfl
@[simp] theorem sys2EnergyFluxVec_apply (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t x =
      (kineticDensity ρ (v t x) (fun α ↦ φ α t x) +
          ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) +
          gravDensity ρ gGrav jVec x (fun α ↦ φ α t x)) • v t x -
        stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) x)) (v t x) +
        vecTransposeMulTensor (kortewegTensor ψ (fun α ↦ φ α t) (fun α ↦ μ α t) x) (v t x) +
        lam t x • v t x + (∑ α, chemPotG ρ μ lam α t x •
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α x) -
        ∑ α, materialDeriv v (φ α) t x •
          partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α := by rfl

/-- Boundary power contribution for the `(v, φ, λ, μ)` formulation with outward unit normal
`-∇ρDom` on `∂Ω`. -/
def sys2BoundaryFlux (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (gGrav : ℝ)
    (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (Ω : Set (Euc d)) (ρDom : Euc d → ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ⟪sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t x, gradient ρDom x⟫_ℝ
    ∂(TauCeti.PDE.surfaceMeasure Ω)
theorem sys2BoundaryFlux_def : sys2BoundaryFlux (N := N) (d := d) =
    fun ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam μ t ↦
      ∫ x, ⟪sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t x, gradient ρDom x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl
@[simp] theorem sys2BoundaryFlux_apply (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (Ω : Set (Euc d))
    (ρDom : Euc d → ℝ) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : sys2BoundaryFlux ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam
      μ t = ∫ x, ⟪sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t x, gradient ρDom x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl

/-- Spatial energy-flux vector field of the alternative `(v, φ, λ, g)` formulation. -/
def sys3EnergyFluxVec (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (gGrav : ℝ)
    (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : Euc d :=
  (kineticDensity ρ (v t x) (fun α ↦ φ α t x) + ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) +
      gravDensity ρ gGrav jVec x (fun α ↦ φ α t x)) • v t x -
    stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) x)) (v t x) +
    vecTransposeMulTensor (modifiedKortewegTensor ρ ψ (fun α ↦ φ α t) (fun α ↦ g α t) x) (v t x) +
    ((1 - ∑ β, φ β t x) * lam t x) • v t x +
    (∑ α, g α t x • phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α x) -
    ∑ α, materialDeriv v (φ α) t x •
      partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α
theorem sys3EnergyFluxVec_def : sys3EnergyFluxVec (N := N) (d := d) =
    fun ρ ν barLam m gGrav jVec ψ v φ lam g t x ↦
      (kineticDensity ρ (v t x) (fun α ↦ φ α t x) +
          ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) +
          gravDensity ρ gGrav jVec x (fun α ↦ φ α t x)) • v t x -
        stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) x)) (v t x) +
        vecTransposeMulTensor
          (modifiedKortewegTensor ρ ψ (fun α ↦ φ α t) (fun α ↦ g α t) x) (v t x) +
        ((1 - ∑ β, φ β t x) * lam t x) • v t x +
        (∑ α, g α t x • phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α x) -
        ∑ α, materialDeriv v (φ α) t x •
          partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α := by rfl
@[simp] theorem sys3EnergyFluxVec_apply (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t x =
      (kineticDensity ρ (v t x) (fun α ↦ φ α t x) +
          ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x) +
          gravDensity ρ gGrav jVec x (fun α ↦ φ α t x)) • v t x -
        stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) x)) (v t x) +
        vecTransposeMulTensor
          (modifiedKortewegTensor ρ ψ (fun α ↦ φ α t) (fun α ↦ g α t) x) (v t x) +
        ((1 - ∑ β, φ β t x) * lam t x) • v t x +
        (∑ α, g α t x • phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α x) -
        ∑ α, materialDeriv v (φ α) t x •
          partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α := by rfl

/-- Boundary power contribution for the `(v, φ, λ, g)` formulation with outward unit normal
`-∇ρDom` on `∂Ω`. -/
def sys3BoundaryFlux (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (gGrav : ℝ)
    (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (Ω : Set (Euc d)) (ρDom : Euc d → ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ⟪sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t x, gradient ρDom x⟫_ℝ
    ∂(TauCeti.PDE.surfaceMeasure Ω)
theorem sys3BoundaryFlux_def : sys3BoundaryFlux (N := N) (d := d) =
    fun ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam g t ↦
      ∫ x, ⟪sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t x, gradient ρDom x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl
@[simp] theorem sys3BoundaryFlux_apply (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (Ω : Set (Euc d))
    (ρDom : Euc d → ℝ) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : sys3BoundaryFlux ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam
      g t = ∫ x, ⟪sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t x, gradient ρDom x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by rfl

private theorem divVec_sub_fun {F G : Euc d → Euc d} {x : Euc d} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : divVec (fun y ↦ F y - G y) x = divVec F x - divVec G x := by
  have hn : divVec (fun y ↦ -G y) x = -divVec G x := by
    rw [show (fun y ↦ -G y) = fun y ↦ (-1 : ℝ) • G y by ext; simp, divVec_const_smul_fun hG]; ring
  rw [show (fun y ↦ F y - G y) = fun y ↦ F y + (-G y) by ext; simp [sub_eq_add_neg],
    TauCeti.PDE.divVec_add (F := F) (G := fun y ↦ -G y) hF hG.neg, hn, sub_eq_add_neg]

private theorem divVec_sum_smul {ι : Type*} [Fintype ι] (f : ι → Euc d → ℝ)
    (F : ι → Euc d → Euc d) {x : Euc d} (hf : ∀ α, DifferentiableAt ℝ (f α) x)
    (hF : ∀ α, DifferentiableAt ℝ (F α) x) :
    divVec (fun y ↦ ∑ α, f α y • F α y) x =
      (∑ α, ⟪gradient (f α) x, F α x⟫_ℝ) + ∑ α, f α x * divVec (F α) x := by
  rw [TauCeti.PDE.divVec_sum Finset.univ (F := fun α y ↦ f α y • F α y)
      fun α _ ↦ (hf α).smul (hF α),
    Finset.sum_congr rfl fun α _ ↦ TauCeti.PDE.divVec_smul_fun (hf α) (hF α),
    Finset.sum_add_distrib]

private theorem diff_time_deriv_spatial {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u s y) t) x :=
  (hu.differentiableAt_timeFDeriv).congr_of_eventuallyEq
    ((hu.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv)

private theorem hd_gradient_comm {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    HasDerivAt (fun s ↦ gradient (u s) x) (gradient (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  let dualInv := (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap
  have hnhd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (Function.uncurry u) (s, x) :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      ((hu.eventually (by simp)).mono fun p (hp : ContDiffAt ℝ 2 (Function.uncurry u) p) ↦
        hp.differentiableAt (by norm_num))
  have hev : (fun s ↦ dualInv (spatialFDeriv (𝕜 := ℝ) (Function.uncurry u) x s)) =ᶠ[𝓝 t]
      fun s ↦ gradient (u s) x := by
    filter_upwards [hnhd] with s hs
    rw [← fderiv_timeSlice (𝕜 := ℝ) hs]; rfl
  rw [← show dualInv (fderiv ℝ (timeFDeriv (Function.uncurry u) t) x) =
      gradient (fun y ↦ deriv (fun s ↦ u s y) t) x by
    rw [← ((hu.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv).fderiv_eq]; rfl]
  exact (dualInv.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_spatialFDeriv (F := Function.uncurry u) (by simpa using hu))).congr_of_eventuallyEq
    hev.symm

private theorem hd_energy_integrand (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hφ_tx : ∀ α, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ)
      (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) :
    HasDerivAt (fun s ↦ kineticDensity ρ (v s x) (fun α ↦ φ α s x) +
        gravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
        ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x))
      (((1 / 2 : ℝ) * deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t * ‖v t x‖ ^ 2 +
          totalDensity ρ (fun α ↦ φ α t x) * ⟪v t x, deriv (fun s ↦ v s x) t⟫_ℝ) +
        (gGrav * ⟪jVec, x⟫_ℝ * ∑ α, ρ α * deriv (fun s ↦ φ α s x) t) +
        (∑ α, partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α *
            deriv (fun s ↦ φ α s x) t +
          ∑ α, ⟪partialPsiGrad ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α,
            gradient (fun y ↦ deriv (fun s ↦ φ α s y) t) x⟫_ℝ)) t := by
  have hφ_t := fun α ↦ diff_time (hφ_tx α); have hr := hd_totalDensity ρ hφ_t
  have hnorm : HasDerivAt (fun s ↦ ‖v s x‖ ^ 2) (2 * ⟪v t x, deriv (fun s ↦ v s x) t⟫_ℝ) t := by
    rw [funext fun s ↦ (real_inner_self_eq_norm_sq (v s x)).symm]
    convert hv_t.hasDerivAt.inner ℝ hv_t.hasDerivAt using 1
    rw [real_inner_comm (deriv (fun s ↦ v s x) t) (v t x)]; ring
  have hK : HasDerivAt (fun s ↦ kineticDensity ρ (v s x) (fun α ↦ φ α s x))
      ((1 / 2 : ℝ) * deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t * ‖v t x‖ ^ 2 +
        totalDensity ρ (fun α ↦ φ α t x) * ⟪v t x, deriv (fun s ↦ v s x) t⟫_ℝ) t := by
    simp_rw [kineticDensity_apply]
    convert ((hr.const_mul (1 / 2 : ℝ)).mul hnorm) using 1; rw [hr.deriv]; ring
  have hG : HasDerivAt (fun s ↦ gravDensity ρ gGrav jVec x (fun α ↦ φ α s x))
      (gGrav * ⟪jVec, x⟫_ℝ * ∑ α, ρ α * deriv (fun s ↦ φ α s x) t) t := by
    rw [show (fun s ↦ gravDensity ρ gGrav jVec x (fun α ↦ φ α s x)) =
      fun s ↦ (gGrav * ⟪jVec, x⟫_ℝ) * totalDensity ρ (fun α ↦ φ α s x) by
        ext s; simp only [gravDensity_apply]; ring]
    exact hr.const_mul (gGrav * ⟪jVec, x⟫_ℝ)
  have hc := hψ.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_pi.mpr fun γ ↦ (hφ_t γ).hasDerivAt).prodMk
      (hasDerivAt_pi.mpr fun γ ↦ hd_gradient_comm (hφ_tx γ)))
  rw [fderiv_uncurry_psi_apply hψ] at hc; exact (hK.add hG).add hc

private theorem inner_dirConv_self {v : Euc d → Euc d} {x : Euc d} (hv : DifferentiableAt ℝ v x) :
    ⟪v x, directionalConvection v v x⟫_ℝ = (1 / 2 : ℝ) * ⟪gradient (fun y ↦ ‖v y‖ ^ 2) x, v x⟫_ℝ :=
  by
    have hnorm : HasFDerivAt (fun y ↦ ‖v y‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ (Euc d) (v x)).comp (fderiv ℝ v x)) x := by
      rw [funext fun y ↦ (real_inner_self_eq_norm_sq (v y)).symm]
      refine (hv.hasFDerivAt.inner ℝ hv.hasFDerivAt).congr_fderiv ?_
      ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rw [real_inner_comm (fderiv ℝ v x w) (v x)]; ring
    rw [inner_grad hnorm.differentiableAt, hnorm.fderiv]
    simp [TauCeti.PDE.directionalConvection_apply]

private theorem diff_viscousStress_entry (ν barLam : ℝ) {v : Euc d → Euc d} {x : Euc d}
    (hv : ContDiffAt ℝ 2 v x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ viscousStress ν barLam (jacobianMatrix v y) i j) x := by
  have hjac : ∀ a b, DifferentiableAt ℝ (fun y ↦ jacobianMatrix v y a b) x := fun a b ↦ by
    have hfd_v := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hev : (fun y ↦ jacobianMatrix v y a b) =ᶠ[𝓝 x]
        fun y ↦ (fderiv ℝ v y (EuclideanSpace.single b 1)) a := by
      filter_upwards [hv.eventually (by simp)] with y hy
      rw [jacobianMatrix_apply,
        show (fun z ↦ v z a) = (EuclideanSpace.proj a : Euc d →L[ℝ] ℝ) ∘ v from rfl,
        ((EuclideanSpace.proj a : Euc d →L[ℝ] ℝ).hasFDerivAt.comp y
          ((hy : ContDiffAt ℝ 2 v y).differentiableAt (by simp)).hasFDerivAt).fderiv]; rfl
    exact ((EuclideanSpace.proj a : Euc d →L[ℝ] ℝ).differentiableAt.comp x
      ((ContinuousLinearMap.apply ℝ (Euc d) (EuclideanSpace.single b (1 : ℝ))).differentiableAt
        |>.comp x hfd_v)).congr_of_eventuallyEq hev
  simp_rw [viscousStress_apply]
  exact ((hjac i j).add (hjac j i) |>.add
    ((DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ hjac k k).mul_const _
      |>.const_mul barLam)).const_mul ν

private theorem divVec_kinetic_smul_v (ρ : Fin N → ℝ) {v : Euc d → Euc d} {φ : Fin N → Euc d → ℝ}
    {x : Euc d} (hv : DifferentiableAt ℝ v x) (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    divVec (fun y ↦ kineticDensity ρ (v y) (fun α ↦ φ α y) • v y) x =
      (1 / 2 : ℝ) * ‖v x‖ ^ 2 * divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) x +
        totalDensity ρ (fun α ↦ φ α x) * ⟪v x, directionalConvection v v x⟫_ℝ := by
  have hr_d := diff_totalDensity ρ hφ
  have hnorm_d : DifferentiableAt ℝ (fun y ↦ ‖v y‖ ^ 2) x := by
    rw [funext fun y ↦ (real_inner_self_eq_norm_sq (v y)).symm]; exact hv.inner ℝ hv
  have hK_d : DifferentiableAt ℝ (fun y ↦ kineticDensity ρ (v y) (fun α ↦ φ α y)) x := by
    simp_rw [kineticDensity_apply]; exact (hr_d.const_mul (1 / 2 : ℝ)).mul hnorm_d
  have hfdK : HasFDerivAt (fun y ↦ kineticDensity ρ (v y) (fun α ↦ φ α y))
      (((1 / 2 : ℝ) • fderiv ℝ (fun y ↦ totalDensity ρ (fun α ↦ φ α y)) x).smulRight (‖v x‖ ^ 2) +
        (fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) x).smulRight ((1 / 2 : ℝ) * totalDensity ρ (fun α ↦ φ α x)))
      x := by
    simp_rw [kineticDensity_apply]
    convert ((hr_d.hasFDerivAt.const_mul (1 / 2 : ℝ)).mul hnorm_d.hasFDerivAt) using 1
    ext w; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  rw [TauCeti.PDE.divVec_smul_fun hK_d hv, ← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.mp hK_d.hasGradientAt).fderiv, hfdK.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [(hasGradientAt_iff_hasFDerivAt.mp hr_d.hasGradientAt).fderiv,
    (hasGradientAt_iff_hasFDerivAt.mp hnorm_d.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_dirConv_self hv, TauCeti.PDE.divVec_smul_fun hr_d hv, kineticDensity_apply]; ring

private theorem divVec_grav_smul_v (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) {v : Euc d → Euc d}
    {φ : Fin N → Euc d → ℝ} {x : Euc d} (hv : DifferentiableAt ℝ v x)
    (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    divVec (fun y ↦ gravDensity ρ gGrav jVec y (fun α ↦ φ α y) • v y) x =
      -⟪v x, totalDensity ρ (fun α ↦ φ α x) • gravBodyForce gGrav jVec⟫_ℝ +
        ∑ α, (gGrav * ⟪jVec, x⟫_ℝ * ρ α) * divVec (fun y ↦ φ α y • v y) x := by
  have hr_d := diff_totalDensity ρ hφ
  have hj_d : DifferentiableAt ℝ (fun y ↦ gGrav * ⟪jVec, y⟫_ℝ) x :=
    (InnerProductSpace.toDual ℝ (Euc d) jVec).differentiableAt.const_mul gGrav
  have hj_gr : gradient (fun y ↦ gGrav * ⟪jVec, y⟫_ℝ) x = gGrav • jVec := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [map_smul]; exact (InnerProductSpace.toDual ℝ (Euc d) jVec).hasFDerivAt.const_mul gGrav
  rw [show (fun y ↦ gravDensity ρ gGrav jVec y (fun α ↦ φ α y) • v y) =
      fun y ↦ (gGrav * ⟪jVec, y⟫_ℝ) • (totalDensity ρ (fun α ↦ φ α y) • v y) by
        ext y i; simp [gravDensity_apply]; ring,
    TauCeti.PDE.divVec_smul_fun (F := fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y)
      hj_d (hr_d.smul hv), div_totalDensity_smul_v ρ hv hφ, hj_gr, gravBodyForce_apply, smul_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm (v x) jVec,
    Finset.mul_sum]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun α _ ↦ by ring

private theorem vecTransposeMulTensor_korteweg_coord {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ}
    (s : Euc d → ℝ) (φ : Fin N → Euc d → ℝ) (v : Euc d → Euc d) (y : Euc d) (j : Fin d) :
    vecTransposeMulTensor ((s y - ψ (fun α ↦ φ α y) (fun α ↦ gradient (φ α) y)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ α, vecOuter (gradient (φ α) y)
          (partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α)) (v y) j =
      (s y - ψ (fun α ↦ φ α y) (fun α ↦ gradient (φ α) y)) * v y j +
        ∑ α, ⟪v y, gradient (φ α) y⟫_ℝ *
          partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α j := by
  simp only [vecTransposeMulTensor_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, vecOuter_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1; · rw [Finset.sum_eq_single j] <;> simp +contextual [mul_comm]
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc, mul_comm]

/-- Exact pointwise weighted energy-balance identity for the `(v, φ, λ, μ)` system with weights
`v`, `-(1 / 2) ‖v‖ ^ 2 ρ_α + μ_α + g y ρ_α`, `λ`, and `-∂_t φ_α`. -/
theorem sys2_weighted_energy_identity {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0) (ν barLam : ℝ)
    {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {μ : Fin N → ℝ → Euc d → ℝ} {t : ℝ}
    {x : Euc d} (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) t) (hv_x : ContDiffAt ℝ 2 (v t) x)
    (hφ_tx : ∀ α, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x))
    (hlam_x : ContDiffAt ℝ 2 (lam t) x) (hμ_x : ∀ α, ContDiffAt ℝ 2 (μ α t) x)
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ)
      (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) :
    ⟪v t x, sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ t x⟫_ℝ +
      (∑ α : Fin N, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
        sys2MassResidual ρ m v φ lam μ α t x) +
      lam t x * sys2DivResidual ρ m v φ lam μ t x +
      (∑ α : Fin N, (-deriv (fun s ↦ φ α s x) t) * sys2ChemResidual ψ φ μ α t x) =
      deriv (fun s ↦ kineticDensity ρ (v s x) (fun α ↦ φ α s x) +
          gravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
          ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x)) t +
        divVec (sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t) x +
        frobeniusInner (viscousStress ν barLam (jacobianMatrix (v t) x))
          (jacobianMatrix (v t) x) -
        ∑ α : Fin N, ⟪gradient (chemPotG ρ μ lam α t) x,
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α x⟫_ℝ := by
  let g_t := fun β ↦ chemPotG ρ μ lam β t
  let J_t := fun α ↦ phaseDiffusiveFlux m (fun γ ↦ φ γ t) g_t α
  let p_t := fun α y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α
  have hv_d := hv_x.differentiableAt (by simp); have hlam_d := hlam_x.differentiableAt (by simp)
  have hμ_d := fun α ↦ (hμ_x α).differentiableAt (by simp)
  have hφ_cdx := fun α ↦ cd_space (hφ_tx α)
  have hφ_x := fun α ↦ (hφ_cdx α).differentiableAt (by simp)
  have hφ_t := fun α ↦ diff_time (hφ_tx α); have hdt_x := fun α ↦ diff_time_deriv_spatial (hφ_tx α)
  have hg_cd : ∀ β, ContDiffAt ℝ 2 (g_t β) x := fun β ↦ by
    dsimp only [g_t]; rw [funext fun y ↦ chemPotG_apply ρ μ lam β t y]
    exact contDiffAt_const.mul ((hμ_x β).add hlam_x)
  have hg_d := fun β ↦ (hg_cd β).differentiableAt (by simp)
  have hJ_d := diff_phaseDiffusiveFlux m hφ_x hg_cd
  have hp_d := diff_partialPsiGrad_comp hψ hφ_cdx
  have hr_d := diff_totalDensity ρ hφ_x
  have hK_d : DifferentiableAt ℝ (fun y ↦ kineticDensity ρ (v t y) (fun α ↦ φ α t y)) x := by
    simp_rw [kineticDensity_apply]
    have hn : DifferentiableAt ℝ (fun y ↦ ‖v t y‖ ^ 2) x := by
      rw [funext fun y ↦ (real_inner_self_eq_norm_sq (v t y)).symm]; exact hv_d.inner ℝ hv_d
    exact (hr_d.const_mul (1 / 2 : ℝ)).mul hn
  have hG_d : DifferentiableAt ℝ (fun y ↦ gravDensity ρ gGrav jVec y (fun α ↦ φ α t y)) x := by
    simp_rw [gravDensity_apply]
    exact (hr_d.mul_const gGrav).mul (InnerProductSpace.toDual ℝ (Euc d) jVec).differentiableAt
  have hS_d := diff_viscousStress_entry ν barLam hv_x
  let K_t := fun y ↦ kineticDensity ρ (v t y) (fun α ↦ φ α t y) • v t y
  let G_t := fun y ↦ gravDensity ρ gGrav jVec y (fun α ↦ φ α t y) • v t y
  let S_t := fun y ↦ stressVecMul (viscousStress ν barLam (jacobianMatrix (v t) y)) (v t y)
  let M_t := fun y ↦ ∑ α, μ α t y • (fun z ↦ φ α t z • v t z) y
  let L_t := fun y ↦ lam t y • v t y
  let GJ_t := fun y ↦ ∑ α, g_t α y • J_t α y
  let DP_t := fun y ↦ ∑ α, deriv (fun s ↦ φ α s y) t • p_t α y
  have hdK : DifferentiableAt ℝ K_t x := hK_d.fun_smul hv_d
  have hdG : DifferentiableAt ℝ G_t x := hG_d.fun_smul hv_d
  have hd1 : DifferentiableAt ℝ (fun y ↦ K_t y + G_t y) x := hdK.add hdG
  have hd2 : DifferentiableAt ℝ S_t x := by
    rw [show S_t = fun y ↦ WithLp.toLp 2 fun i ↦
        ∑ j : Fin d, viscousStress ν barLam (jacobianMatrix (v t) y) i j * v t y j from
      funext fun y ↦ by ext i; simp [S_t]]
    exact diff_toLp fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ (hS_d i j).mul (diff_coord hv_d j)
  have hd3 : DifferentiableAt ℝ M_t x :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun α _ ↦ (hμ_d α).fun_smul ((hφ_x α).fun_smul hv_d)
  have hd4 : DifferentiableAt ℝ L_t x := hlam_d.fun_smul hv_d
  have hd5 : DifferentiableAt ℝ GJ_t x :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun α _ ↦ (hg_d α).fun_smul (hJ_d α)
  have hd6 : DifferentiableAt ℝ DP_t x :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun α _ ↦ (hdt_x α).fun_smul (hp_d α)
  have hsimp : sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t =
      fun y ↦ (((((K_t y + G_t y) - S_t y) + M_t y) + L_t y) + GJ_t y) - DP_t y := by
    ext y j
    simp only [sys2EnergyFluxVec_apply, kortewegTensor_def, K_t, G_t, S_t, M_t, L_t, GJ_t, DP_t,
      g_t, J_t, p_t, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      materialDeriv_apply]
    rw [vecTransposeMulTensor_korteweg_coord (fun y ↦ ∑ α, φ α t y * μ α t y) (fun α ↦ φ α t)
      (v t) y j, show ∑ α, μ α t y * (φ α t y * v t y j) = (∑ α, φ α t y * μ α t y) * v t y j by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring]
    simp only [add_mul, Finset.sum_add_distrib]; ring
  have hdiv_flux : divVec (sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t) x =
      (divVec K_t x + divVec G_t x) - divVec S_t x + divVec M_t x + divVec L_t x +
        divVec GJ_t x - divVec DP_t x := by
    have hd12 : DifferentiableAt ℝ (fun y ↦ (K_t y + G_t y) - S_t y) x := hd1.sub hd2
    have hd123 : DifferentiableAt ℝ (fun y ↦ ((K_t y + G_t y) - S_t y) + M_t y) x := hd12.add hd3
    have hd1234 : DifferentiableAt ℝ (fun y ↦ (((K_t y + G_t y) - S_t y) + M_t y) + L_t y) x :=
      hd123.add hd4
    have hd12345 :
        DifferentiableAt ℝ (fun y ↦ ((((K_t y + G_t y) - S_t y) + M_t y) + L_t y) + GJ_t y) x :=
      hd1234.add hd5
    rw [hsimp, divVec_sub_fun hd12345 hd6, divVec_add_fun hd1234 hd5, divVec_add_fun hd123 hd4,
      divVec_add_fun hd12 hd3, divVec_sub_fun hd1 hd2, divVec_add_fun hdK hdG]
  have hdiv_M := divVec_sum_smul (fun α y ↦ μ α t y) (fun α z ↦ φ α t z • v t z) hμ_d
    fun α ↦ (hφ_x α).smul hv_d
  have hdiv_M2 : ∑ α, ⟪gradient (μ α t) x, φ α t x • v t x⟫_ℝ =
      ∑ α, φ α t x * ⟪v t x, gradient (μ α t) x⟫_ℝ :=
    Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_smul_right, real_inner_comm]
  have hdiv_gJ := divVec_sum_smul g_t J_t hg_d hJ_d
  have hdiv_dtp := divVec_sum_smul (fun α y ↦ deriv (fun s ↦ φ α s y) t) p_t hdt_x hp_d
  have hdiv_dtp2 : ∑ α, ⟪gradient (fun y ↦ deriv (fun s ↦ φ α s y) t) x, p_t α x⟫_ℝ =
      ∑ α, ⟪p_t α x, gradient (fun y ↦ deriv (fun s ↦ φ α s y) t) x⟫_ℝ :=
    Finset.sum_congr rfl fun α _ ↦ real_inner_comm _ _
  have hr := hd_totalDensity ρ hφ_t
  have hmom_kin : ⟪v t x, deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x) • v s x) t +
      divMatrix (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • vecOuter (v t y) (v t y)) x⟫_ℝ =
      deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t * ‖v t x‖ ^ 2 +
        totalDensity ρ (fun α ↦ φ α t x) * ⟪v t x, deriv (fun s ↦ v s x) t⟫_ℝ +
        divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x * ‖v t x‖ ^ 2 +
        totalDensity ρ (fun α ↦ φ α t x) * ⟪v t x, directionalConvection (v t) (v t) x⟫_ℝ := by
    rw [(hr.fun_smul hv_t.hasDerivAt).deriv, ← hr.deriv,
      divMatrix_smul_vecOuter hr_d hv_d hv_d, inner_add_right, inner_add_right, inner_add_right]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hJ_sum0 := sum_div_diffusiveFlux_eq_zero hm hφ_x hg_cd
  have hJ_cancel : (∑ α, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
        ((ρ α)⁻¹ * divVec (J_t α) x)) + lam t x * ∑ α, (ρ α)⁻¹ * divVec (J_t α) x =
      ∑ α, g_t α x * divVec (J_t α) x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsp : ∀ α, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
        ((ρ α)⁻¹ * divVec (J_t α) x) + lam t x * ((ρ α)⁻¹ * divVec (J_t α) x) =
        (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 + gGrav * ⟪jVec, x⟫_ℝ) * divVec (J_t α) x +
          g_t α x * divVec (J_t α) x := fun α ↦ by
      dsimp only [g_t]; rw [chemPotG_apply]
      calc _ = ((-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 + gGrav * ⟪jVec, x⟫_ℝ) * (ρ α * (ρ α)⁻¹) +
            (ρ α)⁻¹ * (μ α t x + lam t x)) * divVec (J_t α) x := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hρ α)]; ring
    simp only [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ * (∑ α, divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) g_t α) x) + _ = _
    rw [hJ_sum0, mul_zero, zero_add]
  have hmass_expand :
      (∑ α, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
        sys2MassResidual ρ m v φ lam μ α t x) + lam t x * sys2DivResidual ρ m v φ lam μ t x +
      (∑ α, (-deriv (fun s ↦ φ α s x) t) * sys2ChemResidual ψ φ μ α t x) =
      -(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * (deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t +
          divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x) +
        gGrav * ⟪jVec, x⟫_ℝ * (∑ α, ρ α * deriv (fun s ↦ φ α s x) t) +
        (∑ α, (gGrav * ⟪jVec, x⟫_ℝ * ρ α) * divVec (fun y ↦ φ α t y • v t y) x) +
        (∑ α, μ α t x * divVec (fun y ↦ φ α t y • v t y) x) +
        (∑ α, partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α *
          deriv (fun s ↦ φ α s x) t) - (∑ α, deriv (fun s ↦ φ α s x) t * divVec (p_t α) x) +
        lam t x * divVec (v t) x + ∑ α, g_t α x * divVec (J_t α) x := by
    simp only [sys2MassResidual_apply, sys2DivResidual_apply, sys2ChemResidual_apply,
      mul_add, Finset.sum_add_distrib]
    change _ + _ + ∑ α, _ * ((ρ α)⁻¹ * divVec (J_t α) x) +
      (lam t x * _ + lam t x * ∑ α, (ρ α)⁻¹ * divVec (J_t α) x) +
      (∑ α, -deriv (fun s ↦ φ α s x) t * (μ α t x - _) +
        ∑ α, -deriv (fun s ↦ φ α s x) t * divVec (p_t α) x) = _
    have h1 : ∑ α, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
          deriv (fun s ↦ φ α s x) t + ∑ α, -deriv (fun s ↦ φ α s x) t *
          (μ α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α) =
        -(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t +
        gGrav * ⟪jVec, x⟫_ℝ * (∑ α, ρ α * deriv (fun s ↦ φ α s x) t) +
        ∑ α, partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α *
          deriv (fun s ↦ φ α s x) t := by
      rw [hr.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    have h2 : ∑ α, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
          divVec (fun y ↦ φ α t y • v t y) x =
        -(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x +
          (∑ α, (gGrav * ⟪jVec, x⟫_ℝ * ρ α) * divVec (fun y ↦ φ α t y • v t y) x) +
          ∑ α, μ α t x * divVec (fun y ↦ φ α t y • v t y) x := by
      rw [div_totalDensity_smul_v ρ hv_d hφ_x, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    have h3 : ∑ α, -deriv (fun s ↦ φ α s x) t * divVec (p_t α) x =
        -∑ α, deriv (fun s ↦ φ α s x) t * divVec (p_t α) x := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    linarith
  have hdE := (hd_energy_integrand ρ gGrav jVec hv_t hφ_tx (hψ.differentiableAt (by simp))).deriv
  have hdiv_Kv := divVec_kinetic_smul_v ρ hv_d hφ_x
  have hdiv_Gv := divVec_grav_smul_v ρ gGrav jVec hv_d hφ_x
  have hdiv_Sv := divVec_stressVecMul_of_symm
    (fun y ↦ viscousStress_transpose_eq ν barLam (jacobianMatrix (v t) y)) hS_d hv_d
  have hdiv_lamv : divVec L_t x = ⟪v t x, gradient (lam t) x⟫_ℝ + lam t x * divVec (v t) x := by
    rw [TauCeti.PDE.divVec_smul_fun hlam_d hv_d, real_inner_comm]
  have hmom_in : ⟪v t x, sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ t x⟫_ℝ =
      ⟪v t x, deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x) • v s x) t +
        divMatrix (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • vecOuter (v t y) (v t y)) x⟫_ℝ +
      (∑ α, φ α t x * ⟪v t x, gradient (μ α t) x⟫_ℝ) + ⟪v t x, gradient (lam t) x⟫_ℝ -
      ⟪v t x, divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x⟫_ℝ -
      ⟪v t x, totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec⟫_ℝ := by
    rw [sys2MomResidual_apply]; simp only [inner_sub_right, inner_add_right, inner_sum,
      real_inner_smul_right]
  dsimp only [K_t, G_t, S_t, M_t, L_t, GJ_t, DP_t, g_t, J_t, p_t] at *; linarith

private theorem chemPotG_mul_sub (ρ : Fin N → ℝ) (hρ : ∀ α, ρ α ≠ 0) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) :
    chemPotG ρ (fun α s y ↦ ρ α * g α s y - lam s y) lam = g := by
  ext α s y; simp [chemPotG_apply, ← mul_assoc, inv_mul_cancel₀ (hρ α)]

private theorem sys2EnergyFluxVec_mul_sub (ρ : Fin N → ℝ) (hρ : ∀ α, ρ α ≠ 0) (ν barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) :
    sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam (fun α s y ↦ ρ α * g α s y - lam s y) =
      sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g := by
  ext t y j
  have hk := vecTransposeMulTensor_korteweg_coord (ψ := ψ)
    (fun z ↦ ∑ α, φ α t z * (ρ α * g α t z - lam t z)) (fun α ↦ φ α t) (v t) y j
  have hmk := vecTransposeMulTensor_korteweg_coord (ψ := ψ)
    (fun z ↦ ∑ α, g α t z * partialDensity ρ (fun γ ↦ φ γ t z) α) (fun α ↦ φ α t) (v t) y j
  simp only [sys2EnergyFluxVec_apply, sys3EnergyFluxVec_apply, chemPotG_mul_sub ρ hρ lam g,
    kortewegTensor_def, modifiedKortewegTensor_def, WithLp.ofLp_sub, WithLp.ofLp_add,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul] at hk hmk ⊢
  rw [hk, hmk, show ∑ α, φ α t y * (ρ α * g α t y - lam t y) =
      (∑ α, g α t y * partialDensity ρ (fun γ ↦ φ γ t y) α) - (∑ β, φ β t y) * lam t y by
    simp only [partialDensity_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring]
  ring

/-- Exact pointwise weighted energy-balance identity for the alternative `(v, φ, λ, g)` system
with weights `v`, `g_α ρ_α + g y ρ_α - λ`, `λ`, and `-∂_t φ_α`. -/
theorem sys3_weighted_energy_identity {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0) (ν barLam : ℝ)
    {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {v : ℝ → Euc d → Euc d}
    {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {g : Fin N → ℝ → Euc d → ℝ} {t : ℝ}
    {x : Euc d} (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) t) (hv_x : ContDiffAt ℝ 2 (v t) x)
    (hφ_tx : ∀ α, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x))
    (hlam_x : ContDiffAt ℝ 2 (lam t) x) (hg_x : ∀ α, ContDiffAt ℝ 2 (g α t) x)
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ)
      (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) :
    ⟪v t x, sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x⟫_ℝ +
      (∑ α : Fin N, (g α t x * ρ α + gGrav * ⟪jVec, x⟫_ℝ * ρ α - lam t x) *
        sys3MassResidual ρ m v φ g α t x) +
      lam t x * sys3DivResidual ρ m v φ g t x +
      (∑ α : Fin N, (-deriv (fun s ↦ φ α s x) t) * sys3ChemResidual ρ ψ φ lam g α t x) =
      deriv (fun s ↦ kineticDensity ρ (v s x) (fun α ↦ φ α s x) +
          gravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
          ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x)) t +
        divVec (sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t) x +
        frobeniusInner (viscousStress ν barLam (jacobianMatrix (v t) x))
          (jacobianMatrix (v t) x) -
        ∑ α : Fin N, ⟪gradient (g α t) x,
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α x⟫_ℝ := by
  let μ_eq : Fin N → ℝ → Euc d → ℝ := fun α s y ↦ ρ α * g α s y - lam s y
  have hcg := chemPotG_mul_sub ρ hρ lam g
  have hμ_x : ∀ α, ContDiffAt ℝ 2 (μ_eq α t) x :=
    fun α ↦ (contDiffAt_const.mul (hg_x α)).sub hlam_x
  have hsys2 := sys2_weighted_energy_identity (μ := μ_eq) hρ ν barLam hm gGrav jVec hv_t hv_x
    hφ_tx hlam_x hμ_x hψ
  have halt := alternative_momentum_identity hρ ν barLam hm gGrav jVec (μ := μ_eq) hv_t
    (hv_x.differentiableAt (by simp)) (fun α ↦ diff_time (hφ_tx α))
    (fun α ↦ (cd_space (hφ_tx α)).differentiableAt (by simp)) hlam_x hμ_x
  rw [hcg] at halt hsys2
  have hmom_in : ⟪v t x, sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x⟫_ℝ =
      ⟪v t x, sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ_eq t x⟫_ℝ -
        (1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ∑ α, ρ α * sys2MassResidual ρ m v φ lam μ_eq α t x := by
    have ha := congrArg (fun w ↦ ⟪v t x, w⟫_ℝ) halt
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at ha
    rw [← ha]; ring
  simp_rw [hmom_in, show ∀ α, sys3MassResidual ρ m v φ g α t x =
      sys2MassResidual ρ m v φ lam μ_eq α t x from fun α ↦ by simp [μ_eq, hcg],
    show sys3DivResidual ρ m v φ g t x = sys2DivResidual ρ m v φ lam μ_eq t x by simp [μ_eq, hcg],
    show ∀ α, sys3ChemResidual ρ ψ φ lam g α t x = sys2ChemResidual ψ φ μ_eq α t x from
      fun α ↦ by simp [μ_eq]; ring]
  rw [show sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t =
      sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ_eq t from
      funext fun y ↦ (congr_fun (congr_fun
        (sys2EnergyFluxVec_mul_sub ρ hρ ν barLam m gGrav jVec ψ v φ lam g) t) y).symm]
  have hs : ∑ α, (g α t x * ρ α + gGrav * ⟪jVec, x⟫_ℝ * ρ α - lam t x) *
        sys2MassResidual ρ m v φ lam μ_eq α t x -
      1 / 2 * ‖v t x‖ ^ 2 * ∑ α, ρ α * sys2MassResidual ρ m v φ lam μ_eq α t x =
      ∑ α, (-(1 / 2 : ℝ) * ‖v t x‖ ^ 2 * ρ α + μ_eq α t x + gGrav * ⟪jVec, x⟫_ℝ * ρ α) *
        sys2MassResidual ρ m v φ lam μ_eq α t x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by dsimp only [μ_eq]; ring
  linarith

private theorem hd_setIntegral_of_cd {Ω : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {F : ℝ → Euc d → ℝ} {t : ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    HasDerivAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, deriv (fun s ↦ F s x) t) t := by
  have hvol_lt : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  let F' : ℝ → Euc d → ℝ := fun s x ↦ fderiv ℝ (Function.uncurry F) (s, x) (1, 0)
  have hF'_c : Continuous (Function.uncurry F') :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc d))).continuous).comp
      (hF.continuous_fderiv (by simp))
  have hF_d : ∀ s x, HasDerivAt (fun r ↦ F r x) (F' s x) s := fun s x ↦
    TauCeti.hasDerivAt_parameterCurve_uncurry (hF.differentiable (by simp) (s, x))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩ.isCompact_closure : IsCompact
    (Icc (t - 1) (t + 1) ×ˢ closure Ω)).exists_bound_of_continuousOn hF'_c.continuousOn
  have hInt : IntegrableOn (F t) Ω volume :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_of_subset_isCompact hΩ.isCompact_closure hΩ.isOpen.measurableSet
      subset_closure hvol_lt.ne
  have h_bd : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Ioo (t - 1) (t + 1), ‖F' s x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx s hs
    exact hC (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol_lt]⟩
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := t)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) hInt
    (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    h_bd (integrable_const C) (Eventually.of_forall fun x s _ ↦ hF_d s x)).2
  convert hres using 1
  exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ (hF_d t x).deriv

private theorem local_diss_eq (hd : 0 < d) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    {v : Euc d → Euc d} {φ g : Fin N → Euc d → ℝ} {x : Euc d} (hv : DifferentiableAt ℝ v x) :
    frobeniusInner (viscousStress ν barLam (jacobianMatrix v x)) (jacobianMatrix v x) -
      (∑ α, ⟪gradient (g α) x, phaseDiffusiveFlux m φ g α x⟫_ℝ) =
      2 * ν * frobeniusInner (devSymmGrad (jacobianMatrix v x))
          (devSymmGrad (jacobianMatrix v x)) +
        ν * (barLam + 2 / (d : ℝ)) * (divVec v x) ^ 2 +
        ∑ α, ∑ β, mobilityMatrix m (fun γ ↦ φ γ x) α β * ⟪gradient (g α) x, gradient (g β) x⟫_ℝ :=
  by
    rw [frobeniusInner_viscousStress_eq hd ν barLam, trace_jacobianMatrix hv, sub_eq_add_neg]
    congr 1; simp_rw [phaseDiffusiveFlux_apply, inner_neg_right, Finset.sum_neg_distrib, neg_neg,
      inner_sum, real_inner_smul_right]

/-- Continuum energy-dissipation evolution law for strong solutions of the `(v, φ, λ, μ)` system
on a smooth bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`). -/
theorem lem_sys2_energy_evolution (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0)
    (ν barLam : ℝ) {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {μ : Fin N → ℝ → Euc d → ℝ} (hsol : SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ)
    (hE_cd : ContDiff ℝ 1 (Function.uncurry (energyDensity ρ gGrav jVec ψ v φ)))
    (hFlux_cd : ContDiff ℝ 1 (sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t))
    (hDiss_cont : ContinuousOn
      (dissipationDensity ν barLam m v φ (chemPotG ρ μ lam) t) (closure Ω)) :
    deriv (totalEnergy ρ gGrav jVec ψ Ω v φ) t =
      -dissipationRate ν barLam m Ω v φ (chemPotG ρ μ lam) t +
        sys2BoundaryFlux ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam μ t := by
  have hvlt : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  let divF := divVec (sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t)
  let diss := dissipationDensity ν barLam m v φ (chemPotG ρ μ lam) t
  have hIdv : IntegrableOn divF Ω volume := (TauCeti.PDE.continuous_divVec hFlux_cd).continuousOn
    |>.integrableOn_of_subset_isCompact hΩ.isCompact_closure hΩ.isOpen.measurableSet
    subset_closure hvlt
  have hIds : IntegrableOn diss Ω volume := hDiss_cont.integrableOn_of_subset_isCompact
    hΩ.isCompact_closure hΩ.isOpen.measurableSet subset_closure hvlt
  have hpt : ∀ x ∈ Ω, deriv (fun s ↦ energyDensity ρ gGrav jVec ψ v φ s x) t = -diss x - divF x :=
    fun x hx ↦ by
      rcases (solvesStrongSys2_iff ..).mp hsol with
        ⟨hv_t, hv_x, hφ_tx, hlam_x, hμ_x, hψ, hmom, hmass, hdiv, hchem⟩
      have hid := sys2_weighted_energy_identity hρ ν barLam hm gGrav jVec (hv_t t ht x hx)
        (hv_x t ht x hx) (fun α ↦ hφ_tx α t ht x hx) (hlam_x t ht x hx)
        (fun α ↦ hμ_x α t ht x hx) (hψ t ht x hx)
      simp only [hmom t ht x hx, inner_zero_right, hmass _ t ht x hx, mul_zero,
        Finset.sum_const_zero, hdiv t ht x hx, hchem _ t ht x hx, add_zero] at hid
      have hloc := local_diss_eq (by omega) ν barLam m (φ := fun γ ↦ φ γ t)
        (g := fun β ↦ chemPotG ρ μ lam β t) ((hv_x t ht x hx).differentiableAt (by simp))
      dsimp only [diss, divF] at *
      rw [show (fun s ↦ energyDensity ρ gGrav jVec ψ v φ s x) = fun s ↦
          kineticDensity ρ (v s x) (fun α ↦ φ α s x) + gravDensity ρ gGrav jVec x
            (fun α ↦ φ α s x) + ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x) from
          funext fun s ↦ energyDensity_apply .., dissipationDensity_apply]; linarith
  rw [funext fun s ↦ totalEnergy_apply ρ gGrav jVec ψ Ω v φ s,
    (hd_setIntegral_of_cd hΩ hE_cd (t := t)).deriv,
    setIntegral_congr_fun hΩ.isOpen.measurableSet hpt,
    integral_sub (f := fun x ↦ -diss x) (g := divF) hIds.neg hIdv, integral_neg diss,
    show ∫ x in Ω, divF x = _ from TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρDom_cd hρDom_pos
      hρDom_zero hρDom_norm hFlux_cd, dissipationRate_apply, sys2BoundaryFlux_apply]; ring

/-- Energy dissipation inequality `d/dt E(t) ≤ 0` for strong solutions of the `(v, φ, λ, μ)`
system under vanishing boundary energy flux and physical dissipation parameters. -/
theorem lem_sys2_energy_nonincreasing (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0)
    {ν barLam : ℝ} (hν : 0 ≤ ν) (hbar : -(2 / (d : ℝ)) ≤ barLam) {m : Fin N → Fin N → ℝ}
    (hm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {μ : Fin N → ℝ → Euc d → ℝ} (hsol : SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ)
    (hφ_nonneg : ∀ x ∈ Ω, ∀ α, 0 ≤ φ α t x)
    (hE_cd : ContDiff ℝ 1 (Function.uncurry (energyDensity ρ gGrav jVec ψ v φ)))
    (hFlux_cd : ContDiff ℝ 1 (sys2EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam μ t))
    (hDiss_cont : ContinuousOn
      (dissipationDensity ν barLam m v φ (chemPotG ρ μ lam) t) (closure Ω))
    (hbc : sys2BoundaryFlux ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam μ t = 0) :
    deriv (totalEnergy ρ gGrav jVec ψ Ω v φ) t ≤ 0 := by
  rw [lem_sys2_energy_evolution hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm hρ ν barLam hm
    gGrav jVec ht hsol hE_cd hFlux_cd hDiss_cont, hbc, add_zero]
  linarith [dissipationRate_nonneg hν hbar hm hm_nonneg hΩ.isOpen.measurableSet v
    (chemPotG ρ μ lam) t hφ_nonneg]

/-- Continuum energy-dissipation evolution law for strong solutions of the alternative
`(v, φ, λ, g)` system on a smooth bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`). -/
theorem lem_sys3_energy_evolution (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0)
    (ν barLam : ℝ) {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {g : Fin N → ℝ → Euc d → ℝ} (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g)
    (hE_cd : ContDiff ℝ 1 (Function.uncurry (energyDensity ρ gGrav jVec ψ v φ)))
    (hFlux_cd : ContDiff ℝ 1 (sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t))
    (hDiss_cont : ContinuousOn (dissipationDensity ν barLam m v φ g t) (closure Ω)) :
    deriv (totalEnergy ρ gGrav jVec ψ Ω v φ) t = -dissipationRate ν barLam m Ω v φ g t +
      sys3BoundaryFlux ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam g t := by
  let μ_eq : Fin N → ℝ → Euc d → ℝ := fun α s y ↦ ρ α * g α s y - lam s y
  have hcg := chemPotG_mul_sub ρ hρ lam g
  have hfl := sys2EnergyFluxVec_mul_sub ρ hρ ν barLam m gGrav jVec ψ v φ lam g
  have h2 := lem_sys2_energy_evolution hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm hρ ν barLam
    hm gGrav jVec ht ((solvesStrongSys2_iff_solvesStrongSys3 hΩ.isOpen hρ ν barLam hm gGrav jVec
      ψ I v φ lam μ_eq g fun α s _ y _ ↦ by rw [← hcg]).mpr hsol)
    hE_cd (by rw [hfl]; exact hFlux_cd) (by rw [hcg]; exact hDiss_cont)
  rwa [hcg, sys2BoundaryFlux_apply, hfl, ← sys3BoundaryFlux_apply] at h2

/-- Energy dissipation inequality `d/dt E(t) ≤ 0` for strong solutions of the alternative
`(v, φ, λ, g)` system under vanishing boundary energy flux and physical dissipation parameters. -/
theorem lem_sys3_energy_nonincreasing (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0)
    {ν barLam : ℝ} (hν : 0 ≤ ν) (hbar : -(2 / (d : ℝ)) ≤ barLam) {m : Fin N → Fin N → ℝ}
    (hm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β) (gGrav : ℝ) (jVec : Euc d)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {g : Fin N → ℝ → Euc d → ℝ} (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g)
    (hφ_nonneg : ∀ x ∈ Ω, ∀ α, 0 ≤ φ α t x)
    (hE_cd : ContDiff ℝ 1 (Function.uncurry (energyDensity ρ gGrav jVec ψ v φ)))
    (hFlux_cd : ContDiff ℝ 1 (sys3EnergyFluxVec ρ ν barLam m gGrav jVec ψ v φ lam g t))
    (hDiss_cont : ContinuousOn (dissipationDensity ν barLam m v φ g t) (closure Ω))
    (hbc : sys3BoundaryFlux ρ ν barLam m gGrav jVec ψ Ω ρDom v φ lam g t = 0) :
    deriv (totalEnergy ρ gGrav jVec ψ Ω v φ) t ≤ 0 := by
  rw [lem_sys3_energy_evolution hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm hρ ν barLam hm
    gGrav jVec ht hsol hE_cd hFlux_cd hDiss_cont, hbc, add_zero]
  linarith [dissipationRate_nonneg hν hbar hm hm_nonneg hΩ.isOpen.measurableSet v g t hφ_nonneg]

end EnergyDissipation

/-! ### 4. Strong phase volume and mass conservation (Section 2.2) -/

section PhaseConservation
variable {N d : ℕ}

private theorem contDiff_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {ι : Type*} (s : Finset ι)
    {f : ι → E → F} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (0 : F))
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem cd_phaseDiffusiveFlux (m : Fin N → Fin N → ℝ) {φ : Fin N → Euc d → ℝ}
    {g : Fin N → Euc d → ℝ} (hφ : ∀ γ, ContDiff ℝ 1 (φ γ)) (hg : ∀ β, ContDiff ℝ 2 (g β))
    (α : Fin N) : ContDiff ℝ 1 (phaseDiffusiveFlux m φ g α) := by
  have hmob : ∀ β, ContDiff ℝ 1 (fun y ↦ mobilityMatrix m (fun γ ↦ φ γ y) α β) := fun β ↦ by
    simp only [mobilityMatrix_apply]
    by_cases hαβ : α = β <;> simp only [hαβ, ↓reduceIte]
    · exact (hφ β).mul (contDiff_sum _ fun γ _ ↦ (contDiff_const (c := m β γ)).mul (hφ γ))
    · exact ((contDiff_const (c := -m α β)).mul (hφ α)).mul (hφ β)
  rw [funext (phaseDiffusiveFlux_apply m φ g α)]
  exact (contDiff_sum Finset.univ fun β _ ↦
    (hmob β).smul ((hg β).gradient_right (m := 1) (by norm_num))).neg

private theorem phase_volume_conservation_of_massResidual (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) (ρ : Fin N → ℝ)
    (m : Fin N → Fin N → ℝ) {v : ℝ → Euc d → Euc d} {φ g : Fin N → ℝ → Euc d → ℝ} {t : ℝ}
    (α : Fin N) (hv_reg : ContDiff ℝ 1 (v t))
    (hφ_tx : ContDiff ℝ 1 (Function.uncurry (φ α))) (hφ_reg : ∀ γ, ContDiff ℝ 1 (φ γ t))
    (hg_reg : ∀ β, ContDiff ℝ 2 (g β t))
    (hbc_v : ∀ x ∈ frontier Ω, ⟪v t x, gradient ρDom x⟫_ℝ = 0)
    (hbc_chem : ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
        ⟪gradient (g β t) x, gradient ρDom x⟫_ℝ = 0)
    (hmass : ∀ x ∈ Ω, sys3MassResidual ρ m v φ g α t x = 0) :
    deriv (fun s ↦ ∫ x in Ω, φ α s x) t = 0 := by
  let F : Euc d → Euc d := fun y ↦
    φ α t y • v t y + (ρ α)⁻¹ • phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α y
  have hF1 : ContDiff ℝ 1 (fun y ↦ φ α t y • v t y) := (hφ_reg α).smul hv_reg
  have hF2 : ContDiff ℝ 1 (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) :=
    cd_phaseDiffusiveFlux m hφ_reg hg_reg α
  have hF_cd : ContDiff ℝ 1 F := hF1.add ((contDiff_const (c := (ρ α)⁻¹)).smul hF2)
  have hsurf : (∫ x, ⟪F x, gradient ρDom x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    change ⟪φ α t x • v t x +
        (ρ α)⁻¹ • phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α x,
      gradient ρDom x⟫_ℝ = 0
    rw [inner_add_left, real_inner_smul_left, hbc_v x hx, mul_zero, zero_add,
      real_inner_smul_left, phaseDiffusiveFlux_apply, inner_neg_left, sum_inner]
    simp_rw [real_inner_smul_left, hbc_chem x hx, neg_zero, mul_zero]
  have hgg : (∫ x in Ω, divVec F x) = 0 := by
    rw [TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm hF_cd,
      hsurf, neg_zero]
  have hpt : ∀ x ∈ Ω, deriv (fun s ↦ φ α s x) t = -divVec F x := fun x hx ↦ by
    have hm := hmass x hx; rw [sys3MassResidual_apply] at hm
    have hdivF : divVec F x = divVec (fun y ↦ φ α t y • v t y) x +
        (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x := by
      dsimp only [F]
      rw [divVec_add_fun (F := fun y ↦ φ α t y • v t y)
          (G := fun y ↦ (ρ α)⁻¹ • phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α y)
          (hF1.differentiable (by simp) x) ((hF2.differentiable (by simp) x).const_smul (ρ α)⁻¹),
        divVec_const_smul_fun (hF2.differentiable (by simp) x)]
    linarith
  rw [(hd_setIntegral_of_cd hΩ hφ_tx (t := t)).deriv,
    setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, integral_neg, hgg, neg_zero]

/-- Strong phase volume conservation `(d/dt) ∫_Ω φ_α(t) = 0` for smooth solutions of the
alternative `(v, φ, λ, g)` system under zero normal velocity and diffusive fluxes on `∂Ω`. -/
theorem lem_sys3_phase_volume_conservation (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) (ρ : Fin N → ℝ) (ν barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {g : Fin N → ℝ → Euc d → ℝ} (α : Fin N)
    (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g)
    (hv_reg : ContDiff ℝ 1 (v t)) (hφ_tx : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_reg : ∀ γ, ContDiff ℝ 1 (φ γ t)) (hg_reg : ∀ β, ContDiff ℝ 2 (g β t))
    (hbc_v : ∀ x ∈ frontier Ω, ⟪v t x, gradient ρDom x⟫_ℝ = 0)
    (hbc_chem : ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
        ⟪gradient (g β t) x, gradient ρDom x⟫_ℝ = 0) :
    deriv (fun s ↦ ∫ x in Ω, φ α s x) t = 0 := by
  rcases (solvesStrongSys3_iff ..).mp hsol with ⟨_, _, _, _, _, _, _, hmass, _, _⟩
  exact phase_volume_conservation_of_massResidual hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm
    ρ m α hv_reg hφ_tx hφ_reg hg_reg hbc_v hbc_chem (fun x hx ↦ hmass α t ht x hx)

/-- Strong phase mass conservation `(d/dt) ∫_Ω ρ_α φ_α(t) = 0` for smooth solutions of the
alternative `(v, φ, λ, g)` system under zero normal velocity and diffusive fluxes on `∂Ω`. -/
theorem lem_sys3_phase_mass_conservation (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) (ρ : Fin N → ℝ) (ν barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {g : Fin N → ℝ → Euc d → ℝ} (α : Fin N)
    (hsol : SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g)
    (hv_reg : ContDiff ℝ 1 (v t)) (hφ_tx : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_reg : ∀ γ, ContDiff ℝ 1 (φ γ t)) (hg_reg : ∀ β, ContDiff ℝ 2 (g β t))
    (hbc_v : ∀ x ∈ frontier Ω, ⟪v t x, gradient ρDom x⟫_ℝ = 0)
    (hbc_chem : ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
        ⟪gradient (g β t) x, gradient ρDom x⟫_ℝ = 0) :
    deriv (fun s ↦ ∫ x in Ω, partialDensity ρ (fun β ↦ φ β s x) α) t = 0 := by
  simp_rw [partialDensity_apply, integral_const_mul, deriv_const_mul_field]
  rw [lem_sys3_phase_volume_conservation hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm ρ ν barLam
    m gGrav jVec ψ ht α hsol hv_reg hφ_tx hφ_reg hg_reg hbc_v hbc_chem, mul_zero]

/-- Strong phase volume conservation `(d/dt) ∫_Ω φ_α(t) = 0` for smooth solutions of the
conservative `(v, φ, λ, μ)` system under zero normal velocity and diffusive fluxes on `∂Ω`. -/
theorem lem_sys2_phase_volume_conservation (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) (ρ : Fin N → ℝ) (ν barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {μ : Fin N → ℝ → Euc d → ℝ} (α : Fin N)
    (hsol : SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ)
    (hv_reg : ContDiff ℝ 1 (v t)) (hφ_tx : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_reg : ∀ γ, ContDiff ℝ 1 (φ γ t)) (hlam_reg : ContDiff ℝ 2 (lam t))
    (hμ_reg : ∀ β, ContDiff ℝ 2 (μ β t))
    (hbc_v : ∀ x ∈ frontier Ω, ⟪v t x, gradient ρDom x⟫_ℝ = 0)
    (hbc_chem : ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
        ⟪gradient (chemPotG ρ μ lam β t) x, gradient ρDom x⟫_ℝ = 0) :
    deriv (fun s ↦ ∫ x in Ω, φ α s x) t = 0 := by
  rcases (solvesStrongSys2_iff ..).mp hsol with ⟨_, _, _, _, _, _, _, hmass, _, _⟩
  have hg_reg : ∀ β, ContDiff ℝ 2 (chemPotG ρ μ lam β t) := fun β ↦ by
    rw [funext fun y ↦ chemPotG_apply ρ μ lam β t y]
    exact contDiff_const.mul ((hμ_reg β).add hlam_reg)
  exact phase_volume_conservation_of_massResidual hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm
    ρ m α hv_reg hφ_tx hφ_reg hg_reg hbc_v hbc_chem (fun x hx ↦ by
      have hm := hmass α t ht x hx
      rw [sys2MassResidual_apply] at hm
      rwa [sys3MassResidual_apply])

/-- Strong phase mass conservation `(d/dt) ∫_Ω ρ_α φ_α(t) = 0` for smooth solutions of the
conservative `(v, φ, λ, μ)` system under zero normal velocity and diffusive fluxes on `∂Ω`. -/
theorem lem_sys2_phase_mass_conservation (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρDom : Euc d → ℝ} (hρDom_cd : ContDiff ℝ ∞ ρDom)
    (hρDom_pos : ∀ x ∈ Ω, 0 < ρDom x) (hρDom_zero : ∀ x ∈ frontier Ω, ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier Ω, ‖gradient ρDom x‖ = 1) (ρ : Fin N → ℝ) (ν barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ}
    {lam : ℝ → Euc d → ℝ} {μ : Fin N → ℝ → Euc d → ℝ} (α : Fin N)
    (hsol : SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ)
    (hv_reg : ContDiff ℝ 1 (v t)) (hφ_tx : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hφ_reg : ∀ γ, ContDiff ℝ 1 (φ γ t)) (hlam_reg : ContDiff ℝ 2 (lam t))
    (hμ_reg : ∀ β, ContDiff ℝ 2 (μ β t))
    (hbc_v : ∀ x ∈ frontier Ω, ⟪v t x, gradient ρDom x⟫_ℝ = 0)
    (hbc_chem : ∀ x ∈ frontier Ω,
      ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
        ⟪gradient (chemPotG ρ μ lam β t) x, gradient ρDom x⟫_ℝ = 0) :
    deriv (fun s ↦ ∫ x in Ω, partialDensity ρ (fun β ↦ φ β s x) α) t = 0 := by
  simp_rw [partialDensity_apply, integral_const_mul, deriv_const_mul_field]
  rw [lem_sys2_phase_volume_conservation hd hΩ hρDom_cd hρDom_pos hρDom_zero hρDom_norm ρ ν barLam
    m gGrav jVec ψ ht α hsol hv_reg hφ_tx hφ_reg hlam_reg hμ_reg hbc_v hbc_chem, mul_zero]

end PhaseConservation

end Papers.arxiv_2606_12256
