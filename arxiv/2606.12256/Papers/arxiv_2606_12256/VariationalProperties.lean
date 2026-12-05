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
public import Papers.arxiv_2606_12256.DiscreteSpaces
public import Papers.arxiv_2606_12256.VariationalForm
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structure-Preserving Properties of the Variational NSCH Formulation

Conservation of phase volume and phase mass, and exact energy-dissipation evolution laws
(`lem:variational_TC`, Lemma 3.3 of `arXiv:2606.12256`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_12256

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)

section VariationalPropHelpers
variable {d : ℕ}

private theorem inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (u : E) :
    ⟪gradient f x, u⟫_ℝ = fderiv ℝ f x u := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv]

private theorem int_bdd {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private theorem int_add {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    (∫ x in Ω, f x + g x) = (∫ x in Ω, f x) + ∫ x in Ω, g x :=
  integral_add (int_bdd hbdd hf) (int_bdd hbdd hg)

private theorem int_sub {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    (∫ x in Ω, f x - g x) = (∫ x in Ω, f x) - ∫ x in Ω, g x :=
  integral_sub (int_bdd hbdd hf) (int_bdd hbdd hg)

private theorem int_sum {ι : Type*} (s : Finset ι) {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {f : ι → Euc d → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (closure Ω)) :
    (∫ x in Ω, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in Ω, f i x :=
  integral_finsetSum s fun i hi ↦ int_bdd hbdd (hf i hi)

private theorem contDiff_coord {n : ℕ∞} {a : Euc d → Euc d} (ha : ContDiff ℝ n a) (i : Fin d) :
    ContDiff ℝ n (fun y ↦ a y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ha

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

private theorem grad_linear_comb {c : ℝ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ c * f y - g y) x = c • gradient f x - gradient g x := by
  have h1 : (fun y ↦ c * f y) = c • f := rfl
  rw [show (fun y ↦ c * f y - g y) = (fun y ↦ c * f y) - g from rfl,
    TauCeti.gradient_sub (hf.const_mul c) hg, h1, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial]

end VariationalPropHelpers

/-! ### 3. Structure-preserving properties of smooth variational solutions -/

section StructurePreservation
variable {d N : ℕ}

/-- Pointwise kinetic energy density `K(v, φ) = (1 / 2) ρ(φ) ‖v‖²`. -/
def varKineticDensity (ρ : Fin N → ℝ) (v : Euc d) (φ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * totalDensity ρ φ * ‖v‖ ^ 2
theorem varKineticDensity_def (ρ : Fin N → ℝ) :
    varKineticDensity (d := d) ρ = fun v φ ↦ (1 / 2 : ℝ) * totalDensity ρ φ * ‖v‖ ^ 2 := by
  rfl
@[simp] theorem varKineticDensity_apply (ρ : Fin N → ℝ) (v : Euc d) (φ : Fin N → ℝ) :
    varKineticDensity ρ v φ = (1 / 2 : ℝ) * totalDensity ρ φ * ‖v‖ ^ 2 := by rfl

/-- Pointwise gravitational potential energy density `G(φ)(x) = ρ(φ) g ⟨j, x⟩`. -/
def varGravDensity (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec x : Euc d) (φ : Fin N → ℝ) : ℝ :=
  totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ
theorem varGravDensity_def (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d) :
    varGravDensity ρ gGrav jVec = fun x φ ↦ totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ := by rfl
@[simp] theorem varGravDensity_apply (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec x : Euc d)
    (φ : Fin N → ℝ) :
    varGravDensity ρ gGrav jVec x φ = totalDensity ρ φ * gGrav * ⟪jVec, x⟫_ℝ := by rfl

/-- Total mixture energy `ℰ(v(t), φ(t)) = ∫_Ω (K + G + Ψ(φ, ∇φ))` at time `t`. -/
def varTotalEnergy (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, (varKineticDensity ρ (v t x) (fun α ↦ φ α t x) +
    varGravDensity ρ gGrav jVec x (fun α ↦ φ α t x) +
    Ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x))
theorem varTotalEnergy_def (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) : varTotalEnergy Ω ρ gGrav jVec Ψ v φ = fun t ↦
      ∫ x in Ω, (varKineticDensity ρ (v t x) (fun α ↦ φ α t x) +
        varGravDensity ρ gGrav jVec x (fun α ↦ φ α t x) +
        Ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x)) := by rfl
@[simp] theorem varTotalEnergy_apply (Ω : Set (Euc d)) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    (Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : varTotalEnergy Ω ρ gGrav jVec Ψ v φ t =
      ∫ x in Ω, (varKineticDensity ρ (v t x) (fun α ↦ φ α t x) +
        varGravDensity ρ gGrav jVec x (fun α ↦ φ α t x) +
        Ψ (fun α ↦ φ α t x) (fun α ↦ gradient (φ α t) x)) := by rfl

/-- Total viscous and diffusive dissipation rate `𝒟(v(t), g(t))` at time `t`. -/
def varDissipationRate (Ω : Set (Euc d)) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ gPot : Fin N → ℝ → Euc d → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, (frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
      (spatialVelGrad (v t) x) +
    ∑ α : Fin N, ∑ β : Fin N,
      mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ)
theorem varDissipationRate_def (Ω : Set (Euc d)) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ gPot : Fin N → ℝ → Euc d → ℝ) :
    varDissipationRate Ω ν barLam m v φ gPot = fun t ↦
      ∫ x in Ω, (frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
          (spatialVelGrad (v t) x) +
        ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) := by rfl
@[simp] theorem varDissipationRate_apply (Ω : Set (Euc d)) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ gPot : Fin N → ℝ → Euc d → ℝ) (t : ℝ) :
    varDissipationRate Ω ν barLam m v φ gPot t =
      ∫ x in Ω, (frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
          (spatialVelGrad (v t) x) +
        ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) := by rfl

/-- Decomposition of `varDissipationRate` into deviatoric strain, volumetric divergence, and
diffusive mobility quadratic form. -/
theorem varDissipationRate_eq_dev_div {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hd : 0 < d) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    {v : ℝ → Euc d → Euc d} {t : ℝ} (hv : ∀ x ∈ Ω, DifferentiableAt ℝ (v t) x)
    (φ gPot : Fin N → ℝ → Euc d → ℝ) :
    varDissipationRate Ω ν barLam m v φ gPot t =
      ∫ x in Ω, (2 * ν *
          frobeniusInner (devSymmGrad (spatialVelGrad (v t) x))
            (devSymmGrad (spatialVelGrad (v t) x)) +
        ν * (barLam + 2 / (d : ℝ)) * (TauCeti.PDE.divVec (v t) x) ^ 2 +
        ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) := by
  rw [varDissipationRate_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  rw [frobeniusInner_viscousStress_eq hd ν barLam (spatialVelGrad (v t) x),
    trace_spatialVelGrad (hv x hx)]

/-- Non-negativity of `varDissipationRate` under `0 < d`, `0 ≤ ν`, `-(2 / d) ≤ barLam`, symmetric
non-negative `m`, and non-negative phase fractions on `Ω`. -/
theorem varDissipationRate_nonneg {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hd : 0 < d) {ν barLam : ℝ} (hν : 0 ≤ ν) (hlam : -(2 / (d : ℝ)) ≤ barLam)
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β)
    (v : ℝ → Euc d → Euc d) {φ : Fin N → ℝ → Euc d → ℝ} {t : ℝ}
    (hφ_nonneg : ∀ (α : Fin N), ∀ x ∈ Ω, 0 ≤ φ α t x) (gPot : Fin N → ℝ → Euc d → ℝ) :
    0 ≤ varDissipationRate Ω ν barLam m v φ gPot t := by
  rw [varDissipationRate_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  exact add_nonneg (frobeniusInner_viscousStress_nonneg hd hν hlam _)
    (mobilityQuadratic_nonneg hm_symm hm_nonneg (fun α ↦ hφ_nonneg α x hx) _)

private theorem gradient_inner_left (jVec x : Euc d) :
    gradient (fun y ↦ ⟪jVec, y⟫_ℝ) x = jVec :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (((InnerProductSpace.toDual ℝ (Euc d)) jVec).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        (InnerProductSpace.toDual_apply_apply (x := jVec) (y := y)).symm))).gradient

private theorem grad_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (x : E) : gradient (fun _ : E ↦ c) x = 0 := by
  exact (hasGradientAt_const x c).gradient

private theorem hasDerivAt_time_c1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (s : ℝ) (x : E) :
    HasDerivAt (fun r ↦ f r x) (fderiv ℝ (Function.uncurry f) (s, x) (1, 0)) s := by
  change HasDerivAt (Function.uncurry f ∘ fun r ↦ (r, x)) _ s
  exact ((hf.differentiable (by simp) (s, x)).hasFDerivAt.comp s
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))).hasDerivAt

private theorem hasDerivAt_int_bdd {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (t : ℝ) {F F' : ℝ → Euc d → ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF'_cont : Continuous (Function.uncurry F'))
    (hderiv : ∀ s x, HasDerivAt (fun r ↦ F r x) (F' s x) s) :
    HasDerivAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, F' t x) t := by
  rcases ((isCompact_closedBall t 1).prod hbdd.isCompact_closure).exists_bound_of_continuousOn
      hF'_cont.continuousOn with ⟨C, hC⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hbdd.measure_lt_top⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (int_bdd hbdd (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hΩ_meas] with x hx s hs
        exact hC (s, x) ⟨Metric.ball_subset_closedBall hs, subset_closure hx⟩)
    (integrable_const C)
    (by filter_upwards [ae_restrict_mem hΩ_meas] with x _ s _ using hderiv s x)).2

private theorem var_phase_vol_cons_int_of_one {Ω : Set (Euc d)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} {α : Fin N} (hphase1 : VarPhaseEq Ω ρ m v φ gPot t α (fun _ ↦ 1)) :
    (∫ x in Ω, deriv (fun s ↦ φ α s x) t) = 0 := by
  have h := varPhaseEq_iff.mp hphase1
  simp_rw [grad_const (1 : ℝ), mul_one, inner_zero_right, mul_zero, integral_zero,
    Finset.sum_const_zero] at h
  linarith

private theorem var_phase_vol_cons_of_one {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {α : Fin N}
    (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hphase1 : VarPhaseEq Ω ρ m v φ gPot t α (fun _ ↦ 1)) :
    deriv (fun s ↦ ∫ x in Ω, φ α s x) t = 0 := by
  have hF_diff : ∀ s x, HasDerivAt (fun r ↦ φ α r x)
      (fderiv ℝ (Function.uncurry (φ α)) (s, x) (1, 0)) s :=
    fun s x ↦ hasDerivAt_time_c1 hφ_t s x
  have hd_cont : Continuous (Function.uncurry fun s x ↦ deriv (fun r ↦ φ α r x) s) := by
    have heq : (Function.uncurry fun s x ↦ deriv (fun r ↦ φ α r x) s) =
        fun p ↦ fderiv ℝ (Function.uncurry (φ α)) p (1, 0) :=
      funext fun ⟨s, x⟩ ↦ (hF_diff s x).deriv
    rw [heq]; exact (hφ_t.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder := hasDerivAt_int_bdd hΩ_meas hbdd t hφ_t.continuous hd_cont
    (fun s x ↦ by rw [(hF_diff s x).deriv]; exact hF_diff s x)
  rw [hder.deriv, var_phase_vol_cons_int_of_one hphase1]

/-- Integrated phase volume conservation `∫_Ω ∂_t φ_α(t) = 0` obtained by testing `VarPhaseEq`
against `ψ_α = 1`. -/
theorem lem_variational_phase_volume_conservation_int {Ω : Set (Euc d)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} (α : Fin N) (hphase : ∀ ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ) :
    (∫ x in Ω, deriv (fun s ↦ φ α s x) t) = 0 :=
  var_phase_vol_cons_int_of_one (hphase (fun _ ↦ 1) (contDiff_const (c := (1 : ℝ))))

/-- Phase volume conservation `(d/dt) ∫_Ω φ_α(t) = 0` for smooth solutions of `VarPhaseEq`. -/
theorem lem_variational_phase_volume_conservation {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} (α : Fin N)
    (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hphase : ∀ ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ) :
    deriv (fun s ↦ ∫ x in Ω, φ α s x) t = 0 :=
  var_phase_vol_cons_of_one hΩ_meas hbdd hφ_t (hphase (fun _ ↦ 1) (contDiff_const (c := (1 : ℝ))))

/-- Integrated phase mass conservation `∫_Ω ∂_t \tilde ρ_α(t) = 0` from `VarPhaseEq`. -/
theorem lem_variational_phase_mass_conservation_int {Ω : Set (Euc d)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} (α : Fin N) (hphase : ∀ ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ) :
    (∫ x in Ω, deriv (fun s ↦ partialDensity ρ (fun β ↦ φ β s x) α) t) = 0 := by
  simp_rw [partialDensity_apply, deriv_const_mul_field]
  rw [integral_const_mul, lem_variational_phase_volume_conservation_int α hphase, mul_zero]

/-- Phase mass conservation `(d/dt) ∫_Ω \tilde ρ_α(t) = 0` for smooth solutions of `VarPhaseEq`.
-/
theorem lem_variational_phase_mass_conservation {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {t : ℝ} (α : Fin N)
    (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hphase : ∀ ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ) :
    deriv (fun s ↦ ∫ x in Ω, partialDensity ρ (fun β ↦ φ β s x) α) t = 0 := by
  simp_rw [partialDensity_apply, integral_const_mul, deriv_const_mul_field]
  rw [lem_variational_phase_volume_conservation hΩ_meas hbdd α hφ_t hphase, mul_zero]

/-- Periodic integrated phase volume conservation `∫_{(0,L)^d} ∂_t φ_α(t) = 0` from periodic
`VarPhaseEq` (BC (A)). -/
theorem lem_periodic_variational_phase_volume_conservation_int {L : ℝ} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} (α : Fin N)
    (hphase : ∀ ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
      VarPhaseEq (periodicBox d L) ρ m v φ gPot t α ψ) :
    (∫ x in periodicBox d L, deriv (fun s ↦ φ α s x) t) = 0 :=
  var_phase_vol_cons_int_of_one
    (hphase (fun _ ↦ 1) (contDiff_const (c := (1 : ℝ))) (boxPeriodic_iff.mpr fun _ _ ↦ rfl))

/-- Periodic phase volume conservation `(d/dt) ∫_{(0,L)^d} φ_α(t) = 0` for smooth periodic
solutions of `VarPhaseEq` (BC (A)). -/
theorem lem_periodic_variational_phase_volume_conservation {L : ℝ} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} (α : Fin N) (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hphase : ∀ ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
      VarPhaseEq (periodicBox d L) ρ m v φ gPot t α ψ) :
    deriv (fun s ↦ ∫ x in periodicBox d L, φ α s x) t = 0 :=
  var_phase_vol_cons_of_one (isOpen_periodicBox d L).measurableSet (isBounded_periodicBox d L) hφ_t
    (hphase (fun _ ↦ 1) (contDiff_const (c := (1 : ℝ))) (boxPeriodic_iff.mpr fun _ _ ↦ rfl))

/-- Periodic integrated phase mass conservation `∫_{(0,L)^d} ∂_t \tilde ρ_α(t) = 0` (BC (A)). -/
theorem lem_periodic_variational_phase_mass_conservation_int {L : ℝ} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} (α : Fin N)
    (hphase : ∀ ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
      VarPhaseEq (periodicBox d L) ρ m v φ gPot t α ψ) :
    (∫ x in periodicBox d L, deriv (fun s ↦ partialDensity ρ (fun β ↦ φ β s x) α) t) = 0 := by
  simp_rw [partialDensity_apply, deriv_const_mul_field]
  rw [integral_const_mul, lem_periodic_variational_phase_volume_conservation_int α hphase, mul_zero]

/-- Periodic phase mass conservation `(d/dt) ∫_{(0,L)^d} \tilde ρ_α(t) = 0` (BC (A)). -/
theorem lem_periodic_variational_phase_mass_conservation {L : ℝ} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ}
    {t : ℝ} (α : Fin N) (hφ_t : ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hphase : ∀ ψ, ContDiff ℝ 1 ψ → BoxPeriodic L ψ →
      VarPhaseEq (periodicBox d L) ρ m v φ gPot t α ψ) :
    deriv (fun s ↦ ∫ x in periodicBox d L, partialDensity ρ (fun β ↦ φ β s x) α) t = 0 := by
  simp_rw [partialDensity_apply, integral_const_mul, deriv_const_mul_field]
  rw [lem_periodic_variational_phase_volume_conservation α hφ_t hphase, mul_zero]

private theorem cd_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : ℝ → Euc d → F} (hf : ContDiff ℝ n (Function.uncurry f)) (s : ℝ) :
    ContDiff ℝ n (f s) :=
  hf.comp ((contDiff_const (c := s)).prodMk contDiff_id)

private theorem cd_deriv_time {f : ℝ → Euc d → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (t : ℝ) : ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ f s x) t) := by
  have heq : (fun x ↦ deriv (fun s ↦ f s x) t) =
      fun x ↦ fderiv ℝ (Function.uncurry f) (t, x) (1, 0) :=
    funext fun x ↦ (hasDerivAt_time_c1 (hf.of_le (by norm_num)) t x).deriv
  rw [heq]
  exact ((hf.fderiv_right (m := 1) (by norm_num)).comp
    ((contDiff_const (c := t)).prodMk contDiff_id)).clm_apply
    (contDiff_const (c := ((1 : ℝ), (0 : Euc d))))

private theorem cd_uncurry_grad {f : ℝ → Euc d → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun s x ↦ gradient (f s) x) := by
  have hF1 : ContDiff ℝ 1 (Function.uncurry f) := hf.of_le (by norm_num)
  have hdF : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) := hf.fderiv_right (m := 1) (by norm_num)
  have heq : (Function.uncurry fun s x ↦ gradient (f s) x) =
      fun p ↦ ∑ i : Fin d, fderiv ℝ (Function.uncurry f) p (0, EuclideanSpace.single i (1 : ℝ)) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext ⟨s, x⟩ k
    have hfx : HasFDerivAt (f s) ((fderiv ℝ (Function.uncurry f) (s, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Euc d))) x :=
      (hF1.differentiable (by simp) (s, x)).hasFDerivAt.comp x
        (((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)).congr_fderiv (by ext u <;> rfl))
    have hsum_k : (∑ i : Fin d, fderiv ℝ (Function.uncurry f) (s, x)
          (0, EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)).ofLp k =
        fderiv ℝ (Function.uncurry f) (s, x) (0, EuclideanSpace.single k (1 : ℝ)) := by
      simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    have hinner : ⟪gradient (f s) x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
        (gradient (f s) x).ofLp k := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    dsimp only [Function.uncurry]
    rw [hsum_k, ← hinner, inner_grad hfx.differentiableAt, hfx.fderiv]; rfl
  rw [heq]
  exact contDiff_sum Finset.univ fun i _ ↦
    (hdF.clm_apply (contDiff_const (c := ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))).smul
      (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))

private theorem grad_schwarz_time {f : ℝ → Euc d → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (t : ℝ) (x : Euc d) :
    gradient (fun y ↦ deriv (fun s ↦ f s y) t) x = deriv (fun s ↦ gradient (f s) x) t := by
  let F := Function.uncurry f
  have hF1 : ContDiff ℝ 1 F := hf.of_le (by norm_num)
  have hdF : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (m := 1) (by norm_num)
  have hd_eq : ∀ s y, deriv (fun r ↦ f r y) s = fderiv ℝ F (s, y) (1, 0) :=
    fun s y ↦ (hasDerivAt_time_c1 hF1 s y).deriv
  have hg_inner : ∀ s y (u : Euc d), ⟪gradient (f s) y, u⟫_ℝ = fderiv ℝ F (s, y) (0, u) :=
    fun s y u ↦ by
      have hfx : HasFDerivAt (f s)
          ((fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc d))) y :=
        (hF1.differentiable (by simp) (s, y)).hasFDerivAt.comp y
          (((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).congr_fderiv (by ext v <;> rfl))
      rw [inner_grad hfx.differentiableAt, hfx.fderiv]; rfl
  have hg_diff : DifferentiableAt ℝ (fun s ↦ gradient (f s) x) t :=
    ((cd_uncurry_grad hf).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      (by simp) t
  refine ext_inner_right ℝ fun u ↦ ?_
  have hlhs : ⟪gradient (fun y ↦ deriv (fun s ↦ f s y) t) x, u⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, u) (1, 0) := by
    have hinr : HasFDerivAt (fun y : Euc d ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Euc d)) x :=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).congr_fderiv (by ext v <;> rfl)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc d))).hasFDerivAt.comp x
      ((hdF.differentiable (by simp) (t, x)).hasFDerivAt.comp x hinr)
    have hcongr := hclm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hd_eq t y)
    rw [inner_grad hcongr.differentiableAt, hcongr.fderiv]; rfl
  have hrhs : ⟪deriv (fun s ↦ gradient (f s) x) t, u⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, u) := by
    have h1 : ⟪deriv (fun s ↦ gradient (f s) x) t, u⟫_ℝ =
        deriv (fun s ↦ ⟪gradient (f s) x, u⟫_ℝ) t := by
      have hd := (hg_diff.hasDerivAt.inner ℝ (hasDerivAt_const t u)).deriv
      simp only [inner_zero_right, zero_add] at hd; exact hd.symm
    have hcongr := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_time_c1 (f := fun s y ↦ fderiv ℝ F (s, y)) hdF t x)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hg_inner s x u)
    rw [h1, hcongr.deriv]; rfl
  rw [hlhs, hrhs]
  exact ((hf.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp)).eq (0, u) (1, 0)

private theorem fderiv_uncurry_Psi {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ}
    {p : Fin N → ℝ} {q : Fin N → Euc d} (hΨ : DifferentiableAt ℝ (Function.uncurry Ψ) (p, q))
    (dp : Fin N → ℝ) (dq : Fin N → Euc d) :
    fderiv ℝ (Function.uncurry Ψ) (p, q) (dp, dq) =
      (∑ α : Fin N, partialPhiPsi Ψ p q α * dp α) +
        ∑ α : Fin N, ⟪partialGradPsi Ψ p q α, dq α⟫_ℝ := by
  have hdecomp : (dp, dq) = (∑ α : Fin N, dp α • (Pi.single α (1 : ℝ), (0 : Fin N → Euc d))) +
      ∑ α : Fin N, ((0 : Fin N → ℝ), Pi.single α (dq α)) := by
    refine Prod.ext (by ext α; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
      (by ext α i; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])
  have hphi : ∀ α : Fin N, fderiv ℝ (Function.uncurry Ψ) (p, q) (Pi.single α (1 : ℝ), 0) =
      partialPhiPsi Ψ p q α := fun α ↦ by
    have hf : HasFDerivAt (fun p' ↦ (p', q))
        ((ContinuousLinearMap.id ℝ (Fin N → ℝ)).prod (0 : (Fin N → ℝ) →L[ℝ] (Fin N → Euc d))) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const q p)
    have hcomp := (hΨ.hasFDerivAt.comp p hf).fderiv
    rw [partialPhiPsi_apply]
    exact (DFunLike.congr_fun hcomp (Pi.single α 1)).symm
  have hgrad : ∀ α : Fin N, fderiv ℝ (Function.uncurry Ψ) (p, q) (0, Pi.single α (dq α)) =
      ⟪partialGradPsi Ψ p q α, dq α⟫_ℝ := fun α ↦ by
    have hu : ∀ β : Fin N, HasFDerivAt (fun w : Euc d ↦ Function.update q α w β)
        (if β = α then ContinuousLinearMap.id ℝ (Euc d) else 0) (q α) := fun β ↦ by
      by_cases hβα : β = α
      · subst hβα
        have hs : (fun w ↦ Function.update q β w β) = fun w ↦ w :=
          funext fun w ↦ Function.update_self β w q
        rw [hs]; simp only [↓reduceIte]; exact hasFDerivAt_id (q β)
      · have hconst : (fun w ↦ Function.update q α w β) = fun _ ↦ q β :=
          funext fun w ↦ Function.update_of_ne hβα w q
        rw [hconst]; simpa [hβα] using hasFDerivAt_const (q β) (q α)
    have hg₂ : HasFDerivAt (fun w : Euc d ↦ (p, Function.update q α w))
        ((0 : Euc d →L[ℝ] (Fin N → ℝ)).prod
          (ContinuousLinearMap.pi fun β ↦ if β = α then ContinuousLinearMap.id ℝ (Euc d) else 0))
        (q α) := (hasFDerivAt_const p (q α)).prodMk (hasFDerivAt_pi.mpr hu)
    have hΨ_at : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ) (p, q))
        (p, Function.update q α (q α)) := by rw [Function.update_eq_self]; exact hΨ.hasFDerivAt
    have hcomp := HasFDerivAt.comp (f := fun w : Euc d ↦ (p, Function.update q α w))
      (g := Function.uncurry Ψ) (q α) hΨ_at hg₂
    change fderiv ℝ (Function.uncurry Ψ) (p, q) (0, Pi.single α (dq α)) =
      ⟪partialGradPsi Ψ p q α, dq α⟫_ℝ
    rw [partialGradPsi_apply]
    change _ = ⟪gradient (Function.uncurry Ψ ∘ fun w ↦ (p, Function.update q α w)) (q α), dq α⟫_ℝ
    rw [inner_grad hcomp.differentiableAt, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
    congr 2; ext β i
    by_cases hβα : β = α
    · subst hβα; simp
    · simp [hβα]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum, map_sum]; congr 1
  · exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, hphi α, mul_comm]
  · exact Finset.sum_congr rfl fun α _ ↦ hgrad α

private theorem hasDerivAt_kinetic_int {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (ρ : Fin N → ℝ) {v : ℝ → Euc d → Euc d}
    {φ : Fin N → ℝ → Euc d → ℝ} (t : ℝ) (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α))) :
    HasDerivAt (fun s ↦ ∫ x in Ω, varKineticDensity ρ (v s x) (fun α ↦ φ α s x))
      (∫ x in Ω, ⟪(1 / 2 : ℝ) • deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t, v t x⟫_ℝ) t := by
  let r : ℝ → Euc d → ℝ := fun s x ↦ totalDensity ρ (fun α ↦ φ α s x)
  have hr_t : ContDiff ℝ 1 (Function.uncurry r) := by
    have heq : Function.uncurry r = fun p ↦ ∑ α : Fin N, ρ α * Function.uncurry (φ α) p :=
      funext fun ⟨s, x⟩ ↦ totalDensity_apply ρ _
    rw [heq]; exact contDiff_sum Finset.univ fun α _ ↦ (contDiff_const (c := ρ α)).mul (hφ_t α)
  let K' : ℝ → Euc d → ℝ := fun s x ↦
    ⟪(1 / 2 : ℝ) • deriv (fun q ↦ r q x) s • v s x + r s x • deriv (fun q ↦ v q x) s, v s x⟫_ℝ
  have hK_deriv : ∀ s x, HasDerivAt (fun q ↦ varKineticDensity ρ (v q x) (fun α ↦ φ α q x))
      (K' s x) s := fun s x ↦ by
    have hdr := hasDerivAt_time_c1 hr_t s x
    have hdv := hasDerivAt_time_c1 hv_t s x
    have hkeq : (fun q ↦ varKineticDensity ρ (v q x) (fun α ↦ φ α q x)) =
        fun q ↦ ((1 / 2 : ℝ) * r q x) * ⟪v q x, v q x⟫_ℝ :=
      funext fun q ↦ by simp only [varKineticDensity_apply, real_inner_self_eq_norm_sq, r]
    rw [hkeq]
    refine ((hdr.const_mul (1 / 2 : ℝ)).mul (hdv.inner ℝ hdv)).congr_deriv ?_
    simp only [K', hdr.deriv, hdv.deriv, inner_add_left, real_inner_smul_left,
      real_inner_comm (v s x)]; ring
  have hK'_cont : Continuous (Function.uncurry K') := by
    have heq : Function.uncurry K' = fun p ↦
        ⟪(1 / 2 : ℝ) • fderiv ℝ (Function.uncurry r) p (1, 0) • Function.uncurry v p +
          Function.uncurry r p • fderiv ℝ (Function.uncurry v) p (1, 0),
          Function.uncurry v p⟫_ℝ := funext fun ⟨s, x⟩ ↦ by
      simp only [Function.uncurry, K', (hasDerivAt_time_c1 hr_t s x).deriv,
        (hasDerivAt_time_c1 hv_t s x).deriv]
    rw [heq]
    have h1 : Continuous (fun p ↦ fderiv ℝ (Function.uncurry r) p (1, 0) • Function.uncurry v p) :=
      ((hr_t.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((1 : ℝ), (0 : Euc d))))).smul hv_t.continuous
    have h0 : Continuous
        (fun p ↦ (1 / 2 : ℝ) • (fderiv ℝ (Function.uncurry r) p (1, 0) • Function.uncurry v p)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul h1
    have h2 : Continuous (fun p ↦ Function.uncurry r p • fderiv ℝ (Function.uncurry v) p (1, 0)) :=
      hr_t.continuous.smul ((hv_t.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((1 : ℝ), (0 : Euc d)))))
    exact (h0.add h2).inner hv_t.continuous
  have hK_cont : Continuous (Function.uncurry fun s x ↦
      varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) := by
    have heq : (Function.uncurry fun s x ↦ varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) =
        fun p ↦ (1 / 2 : ℝ) * Function.uncurry r p * ‖Function.uncurry v p‖ ^ 2 :=
      funext fun ⟨s, x⟩ ↦ rfl
    rw [heq]; exact (continuous_const.mul hr_t.continuous).mul (hv_t.continuous.norm.pow 2)
  exact hasDerivAt_int_bdd hΩ_meas hbdd t hK_cont hK'_cont hK_deriv

private theorem hasDerivAt_grav_psi_int {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : Euc d)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {φ : Fin N → ℝ → Euc d → ℝ} (t : ℝ)
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α))) :
    HasDerivAt (fun s ↦ ∫ x in Ω, (varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
        Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x)))
      ((∑ α : Fin N, ∫ x in Ω, deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) +
        (∑ α : Fin N, ∫ x in Ω,
          partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α *
            deriv (fun s ↦ φ α s x) t) +
        (∑ α : Fin N, ∫ x in Ω,
          ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
            deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ)) t := by
  have hφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)) :=
    fun α ↦ (hφ_t α).of_le (by norm_num)
  have hdtφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ φ α s x) t) :=
    fun α ↦ cd_deriv_time (hφ_t α) t
  have hgφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry fun s x ↦ gradient (φ α s) x) :=
    fun α ↦ cd_uncurry_grad (hφ_t α)
  let GP : ℝ → Euc d → ℝ := fun s x ↦
    varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
      Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x)
  let GP' : ℝ → Euc d → ℝ := fun s x ↦
    (∑ α : Fin N, deriv (fun r ↦ φ α r x) s * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) +
      ((∑ α : Fin N, partialPhiPsi Ψ (fun β ↦ φ β s x) (fun β ↦ gradient (φ β s) x) α *
          deriv (fun r ↦ φ α r x) s) +
        ∑ α : Fin N, ⟪partialGradPsi Ψ (fun β ↦ φ β s x) (fun β ↦ gradient (φ β s) x) α,
          deriv (fun r ↦ gradient (φ α r) x) s⟫_ℝ)
  have hdφ_has : ∀ α s x, HasDerivAt (fun r ↦ φ α r x)
      (fderiv ℝ (Function.uncurry (φ α)) (s, x) (1, 0)) s :=
    fun α s x ↦ hasDerivAt_time_c1 (hφ_c1 α) s x
  have hdgφ_has : ∀ α s x, HasDerivAt (fun r ↦ gradient (φ α r) x)
      (fderiv ℝ (Function.uncurry fun q y ↦ gradient (φ α q) y) (s, x) (1, 0)) s :=
    fun α s x ↦ hasDerivAt_time_c1 (hgφ_c1 α) s x
  have hst_c : Continuous (fun p : ℝ × Euc d ↦
      (fun α ↦ φ α p.1 p.2, fun α ↦ gradient (φ α p.1) p.2)) :=
    (continuous_pi fun α ↦ (hφ_c1 α).continuous).prodMk
      (continuous_pi fun α ↦ (hgφ_c1 α).continuous)
  have hGP_cont : Continuous (Function.uncurry GP) := by
    have heq : Function.uncurry GP = fun p ↦ (∑ α : Fin N, ρ α * Function.uncurry (φ α) p) *
        gGrav * ⟪jVec, p.2⟫_ℝ +
        Function.uncurry Ψ (fun α ↦ φ α p.1 p.2, fun α ↦ gradient (φ α p.1) p.2) :=
      funext fun ⟨s, x⟩ ↦ by simp [GP, varGravDensity_apply, totalDensity_apply]
    rw [heq]
    have hsum_c : Continuous (fun p : ℝ × Euc d ↦
        ∑ α : Fin N, ρ α * Function.uncurry (φ α) p) := by
      have hm : ∀ α, Continuous (fun p : ℝ × Euc d ↦ ρ α * Function.uncurry (φ α) p) :=
        fun α ↦ continuous_const.mul (hφ_c1 α).continuous
      fun_prop
    exact ((hsum_c.mul continuous_const).mul (continuous_const.inner continuous_snd)).add
      (hΨ_reg.continuous.comp hst_c)
  have hGP'_eq : Function.uncurry GP' = fun p ↦
      (∑ α : Fin N, fderiv ℝ (Function.uncurry (φ α)) p (1, 0) * (ρ α * gGrav * ⟪jVec, p.2⟫_ℝ)) +
        fderiv ℝ (Function.uncurry Ψ) (fun α ↦ φ α p.1 p.2, fun α ↦ gradient (φ α p.1) p.2)
          (fun α ↦ fderiv ℝ (Function.uncurry (φ α)) p (1, 0),
            fun α ↦ fderiv ℝ (Function.uncurry fun q y ↦ gradient (φ α q) y) p (1, 0)) := by
    ext ⟨s, x⟩; simp only [Function.uncurry, GP', (hdφ_has _ s x).deriv, (hdgφ_has _ s x).deriv]
    rw [fderiv_uncurry_Psi (hΨ_reg.differentiable (by simp) _)]
  have hGP'_cont : Continuous (Function.uncurry GP') := by
    rw [hGP'_eq]
    have hd1 : ∀ α : Fin N, Continuous (fun p ↦ fderiv ℝ (Function.uncurry (φ α)) p (1, 0)) :=
      fun α ↦ ((hφ_c1 α).continuous_fderiv (by simp)).clm_apply continuous_const
    have hd2 : ∀ α : Fin N, Continuous
        (fun p ↦ fderiv ℝ (Function.uncurry fun q y ↦ gradient (φ α q) y) p (1, 0)) :=
      fun α ↦ ((hgφ_c1 α).continuous_fderiv (by simp)).clm_apply continuous_const
    have hsum_c : Continuous (fun p : ℝ × Euc d ↦
        ∑ α : Fin N, fderiv ℝ (Function.uncurry (φ α)) p (1, 0) *
          (ρ α * gGrav * ⟪jVec, p.2⟫_ℝ)) := by
      have hm : ∀ α : Fin N, Continuous (fun p : ℝ × Euc d ↦
          fderiv ℝ (Function.uncurry (φ α)) p (1, 0) * (ρ α * gGrav * ⟪jVec, p.2⟫_ℝ)) :=
        fun α ↦ (hd1 α).mul (continuous_const.mul (continuous_const.inner continuous_snd))
      fun_prop
    exact hsum_c.add (((hΨ_reg.continuous_fderiv (by simp)).comp hst_c).clm_apply
      ((continuous_pi hd1).prodMk (continuous_pi hd2)))
  have hGP_deriv : ∀ s x, HasDerivAt (fun r ↦ GP r x) (GP' s x) s := fun s x ↦ by
    have hG_has : HasDerivAt (fun r ↦ varGravDensity ρ gGrav jVec x (fun α ↦ φ α r x))
        (∑ α : Fin N, deriv (fun r ↦ φ α r x) s * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) s := by
      have hge : (fun r ↦ varGravDensity ρ gGrav jVec x (fun α ↦ φ α r x)) =
          fun r ↦ ∑ α : Fin N, φ α r x * (ρ α * gGrav * ⟪jVec, x⟫_ℝ) := funext fun r ↦ by
        simp only [varGravDensity_apply, totalDensity_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hge]
      exact (HasDerivAt.fun_sum fun α _ ↦ (hdφ_has α s x).mul_const _).congr_deriv
        (Finset.sum_congr rfl fun α _ ↦ by rw [(hdφ_has α s x).deriv])
    let Dp := ContinuousLinearMap.pi fun α ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (fun r ↦ φ α r x) s)
    let Dq := ContinuousLinearMap.pi fun α ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (fun r ↦ gradient (φ α r) x) s)
    have hp_f : HasFDerivAt (fun r : ℝ ↦ (fun α ↦ φ α r x)) Dp s :=
      hasFDerivAt_pi.mpr fun α ↦ by
        rw [(hdφ_has α s x).deriv]; exact (hdφ_has α s x).hasFDerivAt
    have hq_f : HasFDerivAt (fun r : ℝ ↦ (fun α ↦ gradient (φ α r) x)) Dq s :=
      hasFDerivAt_pi.mpr fun α ↦ by
        rw [(hdgφ_has α s x).deriv]; exact (hdgφ_has α s x).hasFDerivAt
    have hΨ_d := hΨ_reg.differentiable (by simp) (fun α ↦ φ α s x, fun α ↦ gradient (φ α s) x)
    have hd_eq : (fderiv ℝ (Function.uncurry Ψ)
          (fun α ↦ φ α s x, fun α ↦ gradient (φ α s) x) ∘L (Dp.prod Dq)) (1 : ℝ) =
        (∑ α : Fin N, partialPhiPsi Ψ (fun β ↦ φ β s x) (fun β ↦ gradient (φ β s) x) α *
          deriv (fun r ↦ φ α r x) s) +
        ∑ α : Fin N, ⟪partialGradPsi Ψ (fun β ↦ φ β s x) (fun β ↦ gradient (φ β s) x) α,
          deriv (fun r ↦ gradient (φ α r) x) s⟫_ℝ := by
      change fderiv ℝ (Function.uncurry Ψ) (fun α ↦ φ α s x, fun α ↦ gradient (φ α s) x)
        (Dp 1, Dq 1) = _
      rw [fderiv_uncurry_Psi hΨ_d]; simp [Dp, Dq]
    have hP_has : HasDerivAt (fun r ↦ Ψ (fun α ↦ φ α r x) (fun α ↦ gradient (φ α r) x))
        ((∑ α : Fin N, partialPhiPsi Ψ (fun β ↦ φ β s x) (fun β ↦ gradient (φ β s) x) α *
          deriv (fun r ↦ φ α r x) s) +
        ∑ α : Fin N, ⟪partialGradPsi Ψ (fun β ↦ φ β s x) (fun β ↦ gradient (φ β s) x) α,
          deriv (fun r ↦ gradient (φ α r) x) s⟫_ℝ) s := by
      change HasDerivAt (Function.uncurry Ψ ∘
        fun r ↦ (fun α ↦ φ α r x, fun α ↦ gradient (φ α r) x)) _ s
      exact ((hΨ_d.hasFDerivAt.comp s (hp_f.prodMk hq_f)).hasDerivAt).congr_deriv hd_eq
    exact hG_has.add hP_has
  have hc_g : ∀ α : Fin N, Continuous
      (fun x ↦ deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) :=
    fun α ↦ (hdtφ_c1 α).continuous.mul (continuous_const.mul (continuous_const.inner continuous_id))
  have hc_p : ∀ α : Fin N, Continuous (fun x ↦
      partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α *
        deriv (fun s ↦ φ α s x) t) := fun α ↦ by
    have hp_eq : (fun x ↦ partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α) =
        fun x ↦ fderiv ℝ (Function.uncurry Ψ) (fun β ↦ φ β t x, fun β ↦ gradient (φ β t) x)
          (Pi.single α (1 : ℝ), 0) := funext fun x ↦ by
      have hfd := fderiv_uncurry_Psi (hΨ_reg.differentiable (by simp)
        (fun β ↦ φ β t x, fun β ↦ gradient (φ β t) x)) (Pi.single α (1 : ℝ)) 0
      simp only [Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, add_zero,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hfd
      exact hfd.symm
    have hpc : Continuous
        (fun x ↦ partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α) := by
      rw [hp_eq]
      exact ((hΨ_reg.continuous_fderiv (by simp)).comp
        (hst_c.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const
    exact hpc.mul (hdtφ_c1 α).continuous
  have hc_q : ∀ α : Fin N, Continuous (fun x ↦
      ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
        deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ) := fun α ↦ by
    have hdtg_c : Continuous (fun x ↦ deriv (fun s ↦ gradient (φ α s) x) t) := by
      rw [show (fun x ↦ deriv (fun s ↦ gradient (φ α s) x) t) =
          fun x ↦ gradient (fun y ↦ deriv (fun s ↦ φ α s y) t) x from
          funext fun x ↦ (grad_schwarz_time (hφ_t α) t x).symm]
      exact (hdtφ_c1 α).continuous_gradient (by simp)
    have hq_eq : (fun x ↦ ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
          deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ) = fun x ↦ fderiv ℝ (Function.uncurry Ψ)
          (fun β ↦ φ β t x, fun β ↦ gradient (φ β t) x)
          (0, Pi.single α (deriv (fun s ↦ gradient (φ α s) x) t)) := funext fun x ↦ by
      have hfd := fderiv_uncurry_Psi (hΨ_reg.differentiable (by simp)
        (fun β ↦ φ β t x, fun β ↦ gradient (φ β t) x)) 0
        (Pi.single α (deriv (fun s ↦ gradient (φ α s) x) t))
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hfd
      rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα])
        (fun h ↦ absurd (Finset.mem_univ α) h)] at hfd
      simpa using hfd.symm
    rw [hq_eq]
    exact ((hΨ_reg.continuous_fderiv (by simp)).comp
      (hst_c.comp (continuous_const.prodMk continuous_id))).clm_apply
      (continuous_const.prodMk (continuous_pi fun β ↦ by
        by_cases hβα : β = α
        · subst hβα; simpa [Pi.single_eq_same] using hdtg_c
        · simpa [Pi.single_eq_of_ne hβα] using continuous_const))
  have hc_gs : Continuous (fun x ↦
      ∑ α : Fin N, deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) := by fun_prop
  have hc_ps : Continuous (fun x ↦ ∑ α : Fin N, partialPhiPsi Ψ
      (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α * deriv (fun s ↦ φ α s x) t) := by
    fun_prop
  have hc_qs : Continuous (fun x ↦ ∑ α : Fin N,
      ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
        deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ) := by fun_prop
  refine (hasDerivAt_int_bdd hΩ_meas hbdd t hGP_cont hGP'_cont hGP_deriv).congr_deriv ?_
  dsimp only [GP']
  rw [int_add hbdd (f := fun x ↦ ∑ α : Fin N, deriv (fun s ↦ φ α s x) t *
          (ρ α * gGrav * ⟪jVec, x⟫_ℝ))
        (g := fun x ↦ (∑ α : Fin N, partialPhiPsi Ψ (fun β ↦ φ β t x)
            (fun β ↦ gradient (φ β t) x) α * deriv (fun s ↦ φ α s x) t) +
          ∑ α : Fin N, ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
            deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ)
        hc_gs.continuousOn (hc_ps.add hc_qs).continuousOn,
    int_add hbdd (f := fun x ↦ ∑ α : Fin N, partialPhiPsi Ψ (fun β ↦ φ β t x)
          (fun β ↦ gradient (φ β t) x) α * deriv (fun s ↦ φ α s x) t)
        (g := fun x ↦ ∑ α : Fin N, ⟪partialGradPsi Ψ (fun β ↦ φ β t x)
          (fun β ↦ gradient (φ β t) x) α, deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ)
        hc_ps.continuousOn hc_qs.continuousOn,
    int_sum Finset.univ hbdd (fun α _ ↦ (hc_g α).continuousOn),
    int_sum Finset.univ hbdd (fun α _ ↦ (hc_p α).continuousOn),
    int_sum Finset.univ hbdd (fun α _ ↦ (hc_q α).continuousOn), add_assoc]

private theorem var_energy_step_momentum_core {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d}
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hmom_v : VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t (v t)) :
    deriv (fun s ↦ ∫ x in Ω, varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) t +
      (∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
          (spatialVelGrad (v t) x)) -
      (∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x) +
      (∑ α : Fin N, ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) +
      (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ) = 0 := by
  have heq_mom := varMomentumEq_iff.mp hmom_v
  rw [cSkw_self, add_zero] at heq_mom
  rw [(hasDerivAt_kinetic_int hΩ_meas hbdd ρ t hv_t hφ_t).deriv]
  exact heq_mom

/-- Momentum contribution to the variational energy balance (`w = v(t)`): the skew convective term
vanishes identically by `cSkw_self`, leaving the kinetic energy derivative, viscous dissipation,
pressure-divergence, chemical-potential advection, and gravity power terms. -/
theorem var_energy_step_momentum {Ω Γ₁ Γ₂ : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {nVec : Euc d → Euc d}
    {ρ : Fin N → ℝ} {ν barLam gGrav : ℝ} {jVec : Euc d} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)))
    (hv_bc : MixedVelocityBC Ω Γ₁ Γ₂ nVec (v t))
    (hmom : ∀ w, ContDiff ℝ 1 w → MixedVelocityBC Ω Γ₁ Γ₂ nVec w →
      VarMomentumEq Ω ρ ν barLam gGrav jVec v φ lam gPot t w) :
    deriv (fun s ↦ ∫ x in Ω, varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) t +
      (∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
          (spatialVelGrad (v t) x)) -
      (∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x) +
      (∑ α : Fin N, ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) +
      (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ) = 0 :=
  var_energy_step_momentum_core hΩ_meas hbdd hv_t hφ_t (hmom (v t) (cd_slice hv_t t) hv_bc)

private theorem cont_mobilityMatrix (m : Fin N → Fin N → ℝ) {φ : Fin N → Euc d → ℝ}
    (hφ : ∀ α, Continuous (φ α)) (α β : Fin N) :
    Continuous (fun x ↦ mobilityMatrix m (fun γ ↦ φ γ x) α β) := by
  simp only [mobilityMatrix_apply]
  by_cases hαβ : α = β <;> simp only [hαβ, ↓reduceIte] <;> fun_prop

private theorem var_energy_step_phase_chem_core {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0) {gGrav : ℝ}
    {jVec : Euc d} {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_c0 : Continuous (v t)) (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hphase_test : ∀ α : Fin N, VarPhaseEq Ω ρ m v φ gPot t α
      (fun y ↦ (ρ α * gPot α t y - lam t y) + (ρ α * gGrav) * ⟪jVec, y⟫_ℝ))
    (hchem_test : ∀ α : Fin N,
      VarChemEq Ω ρ Ψ φ lam gPot t α (fun x ↦ -deriv (fun s ↦ φ α s x) t)) :
    deriv (fun s ↦ ∫ x in Ω, (varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
        Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x))) t -
      (∑ α : Fin N, ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) -
      (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ) +
      (∫ x in Ω, ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) -
      (∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) = 0 := by
  have hφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)) :=
    fun α ↦ (hφ_t α).of_le (by norm_num)
  have hφ_x : ∀ α : Fin N, Continuous (φ α t) := fun α ↦ (cd_slice (hφ_c1 α) t).continuous
  have hdtφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (fun x ↦ deriv (fun s ↦ φ α s x) t) :=
    fun α ↦ cd_deriv_time (hφ_t α) t
  have hg_gc : ∀ α : Fin N, Continuous (gradient (gPot α t)) :=
    fun α ↦ (hg_reg α).continuous_gradient (by simp)
  have hl_gc : Continuous (gradient (lam t)) := hlam_reg.continuous_gradient (by simp)
  have hM_c := cont_mobilityMatrix m hφ_x
  let ψTest : Fin N → Euc d → ℝ :=
    fun α y ↦ (ρ α * gPot α t y - lam t y) + (ρ α * gGrav) * ⟪jVec, y⟫_ℝ
  have hgrad_glam : ∀ α x, gradient (fun y ↦ ρ α * gPot α t y - lam t y) x =
      ρ α • gradient (gPot α t) x - gradient (lam t) x := fun α x ↦
    grad_linear_comb ((hg_reg α).differentiable (by simp) x) (hlam_reg.differentiable (by simp) x)
  have hgrad_ψ : ∀ α x, gradient (ψTest α) x =
      gradient (fun y ↦ ρ α * gPot α t y - lam t y) x + (ρ α * gGrav) • jVec := fun α x ↦ by
    have hd1 : DifferentiableAt ℝ (fun y ↦ ρ α * gPot α t y - lam t y) x :=
      (((hg_reg α).differentiable (by simp) x).const_mul (ρ α)).fun_sub
        (hlam_reg.differentiable (by simp) x)
    have hd2 : DifferentiableAt ℝ (fun y ↦ (ρ α * gGrav) * ⟪jVec, y⟫_ℝ) x :=
      (((InnerProductSpace.toDual ℝ (Euc d)) jVec).differentiableAt (x := x)).const_mul _
    rw [show ψTest α = (fun y ↦ ρ α * gPot α t y - lam t y) +
        (fun y ↦ (ρ α * gGrav) * ⟪jVec, y⟫_ℝ) from rfl,
      TauCeti.gradient_add hd1 hd2,
      show (fun y ↦ (ρ α * gGrav) * ⟪jVec, y⟫_ℝ) = (ρ α * gGrav) • fun y ↦ ⟪jVec, y⟫_ℝ from rfl,
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, gradient_inner_left]
  have hsum_α : ∀ α : Fin N,
      (∫ x in Ω, deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) +
        (∫ x in Ω, ⟪partialGradPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α,
            deriv (fun s ↦ gradient (φ α s) x) t⟫_ℝ) +
        (∫ x in Ω, partialPhiPsi Ψ (fun β ↦ φ β t x) (fun β ↦ gradient (φ β t) x) α *
            deriv (fun s ↦ φ α s x) t) -
        (∫ x in Ω, φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) -
        (∫ x in Ω, ρ α * φ α t x * gGrav * ⟪jVec, v t x⟫_ℝ) +
        (∑ β : Fin N, ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) +
        (gGrav * ∑ β : Fin N, ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, jVec⟫_ℝ) -
        (∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) = 0 := fun α ↦ by
    have hp := varPhaseEq_iff.mp (hphase_test α)
    have hc := varChemEq_iff.mp (hchem_test α)
    have hc_g : ∀ x, gradient (fun y ↦ -deriv (fun s ↦ φ α s y) t) x =
        -deriv (fun s ↦ gradient (φ α s) x) t := fun x ↦ by
      rw [show (fun y ↦ -deriv (fun s ↦ φ α s y) t) = -fun y ↦ deriv (fun s ↦ φ α s y) t from rfl,
        TauCeti.gradient_neg, grad_schwarz_time (hφ_t α)]
    simp_rw [hc_g, inner_neg_right, mul_neg, integral_neg] at hc
    have hp1 : (∫ x in Ω, deriv (fun s ↦ φ α s x) t * ψTest α x) =
        ((∫ x in Ω, ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t) -
          (∫ x in Ω, lam t x * deriv (fun s ↦ φ α s x) t)) +
          ∫ x in Ω, deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ) := by
      have hca : IntegrableOn (fun x ↦ ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t) Ω :=
        int_bdd hbdd (((continuous_const.mul (hg_reg α).continuous).mul
          (hdtφ_c1 α).continuous).continuousOn)
      have hcb : IntegrableOn (fun x ↦ lam t x * deriv (fun s ↦ φ α s x) t) Ω :=
        int_bdd hbdd (hlam_reg.continuous.mul (hdtφ_c1 α).continuous).continuousOn
      have hcc : IntegrableOn (fun x ↦ deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) Ω :=
        int_bdd hbdd ((hdtφ_c1 α).continuous.mul
          (continuous_const.mul (continuous_const.inner continuous_id))).continuousOn
      have heq1 : (∫ x in Ω, deriv (fun s ↦ φ α s x) t * ψTest α x) =
          ∫ x in Ω, (ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t -
            lam t x * deriv (fun s ↦ φ α s x) t) +
            deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ) :=
        setIntegral_congr_fun hΩ_meas fun x _ ↦ by dsimp only [ψTest]; ring
      have ha1 : (∫ x in Ω, (ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t -
            lam t x * deriv (fun s ↦ φ α s x) t) +
            deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ)) =
          (∫ x in Ω, ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t -
            lam t x * deriv (fun s ↦ φ α s x) t) +
          ∫ x in Ω, deriv (fun s ↦ φ α s x) t * (ρ α * gGrav * ⟪jVec, x⟫_ℝ) :=
        integral_add (hca.sub hcb) hcc
      have hs1 : (∫ x in Ω, ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t -
            lam t x * deriv (fun s ↦ φ α s x) t) =
          (∫ x in Ω, ρ α * gPot α t x * deriv (fun s ↦ φ α s x) t) -
          ∫ x in Ω, lam t x * deriv (fun s ↦ φ α s x) t :=
        integral_sub hca hcb
      rw [heq1, ha1, hs1]
    have hp2 : (∫ x in Ω, φ α t x * ⟪v t x, gradient (ψTest α) x⟫_ℝ) =
        (∫ x in Ω, φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) +
          ∫ x in Ω, ρ α * φ α t x * gGrav * ⟪jVec, v t x⟫_ℝ := by
      have hglc : Continuous (gradient (fun y ↦ ρ α * gPot α t y - lam t y)) := by
        rw [funext (hgrad_glam α)]; exact ((continuous_const (y := ρ α)).smul (hg_gc α)).sub hl_gc
      have hca : IntegrableOn (fun x ↦
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) Ω :=
        int_bdd hbdd ((hφ_x α).mul (hglc.inner hv_c0)).continuousOn
      have hcb : IntegrableOn (fun x ↦ ρ α * φ α t x * gGrav * ⟪jVec, v t x⟫_ℝ) Ω :=
        int_bdd hbdd (((continuous_const.mul (hφ_x α)).mul continuous_const).mul
          (continuous_const.inner hv_c0)).continuousOn
      have heq2 : (∫ x in Ω, φ α t x * ⟪v t x, gradient (ψTest α) x⟫_ℝ) =
          ∫ x in Ω, φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ +
            ρ α * φ α t x * gGrav * ⟪jVec, v t x⟫_ℝ :=
        setIntegral_congr_fun hΩ_meas fun x _ ↦ by
          rw [hgrad_ψ α x, inner_add_right, real_inner_smul_right,
            real_inner_comm (gradient (fun y ↦ ρ α * gPot α t y - lam t y) x) (v t x),
            real_inner_comm jVec (v t x)]; ring
      rw [heq2, integral_add hca hcb]
    have hp3 : (ρ α)⁻¹ * (∑ β : Fin N, ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient (ψTest α) x⟫_ℝ) =
        (∑ β : Fin N, ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) +
          (gGrav * ∑ β : Fin N, ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, jVec⟫_ℝ) -
          (∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hc1 : IntegrableOn (fun x ↦ ρ α * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ)) Ω :=
        int_bdd hbdd
          (continuous_const.mul ((hM_c α β).mul ((hg_gc α).inner (hg_gc β)))).continuousOn
      have hc2 : IntegrableOn (fun x ↦ (ρ α * gGrav) * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot β t) x, jVec⟫_ℝ)) Ω :=
        int_bdd hbdd (continuous_const.mul ((hM_c α β).mul
          ((hg_gc β).inner continuous_const))).continuousOn
      have hc3 : IntegrableOn (fun x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) Ω :=
        int_bdd hbdd ((hM_c α β).mul ((hg_gc β).inner hl_gc)).continuousOn
      have heq3 : (∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (ψTest α) x⟫_ℝ) =
          ∫ x in Ω, (ρ α * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) +
            (ρ α * gGrav) * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot β t) x, jVec⟫_ℝ)) -
            mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ :=
        setIntegral_congr_fun hΩ_meas fun x _ ↦ by
          rw [hgrad_ψ α x, hgrad_glam α x, inner_add_right, inner_sub_right,
            real_inner_smul_right, real_inner_smul_right,
            real_inner_comm (gradient (gPot α t) x) (gradient (gPot β t) x)]; ring
      have hsub3 : (∫ x in Ω, (ρ α * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) +
            (ρ α * gGrav) * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot β t) x, jVec⟫_ℝ)) -
            mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) =
          (∫ x in Ω, ρ α * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) +
            (ρ α * gGrav) * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot β t) x, jVec⟫_ℝ)) -
          ∫ x in Ω, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ :=
        integral_sub (hc1.add hc2) hc3
      have hadd3 : (∫ x in Ω, ρ α * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) +
            (ρ α * gGrav) * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot β t) x, jVec⟫_ℝ)) =
          (∫ x in Ω, ρ α * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
              ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ)) +
          ∫ x in Ω, (ρ α * gGrav) * (mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, jVec⟫_ℝ) :=
        integral_add hc1 hc2
      rw [heq3, hsub3, hadd3, integral_const_mul, integral_const_mul, mul_sub, mul_add,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hρ_ne α), one_mul,
        ← mul_assoc (ρ α)⁻¹ (ρ α) gGrav, inv_mul_cancel₀ (hρ_ne α), one_mul]
    rw [hp1, hp2, hp3] at hp; linarith
  have htot := Finset.sum_eq_zero (s := Finset.univ) fun α _ ↦ hsum_α α
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at htot
  have hmob_j : (∑ α : Fin N, gGrav * ∑ β : Fin N, ∫ x in Ω,
      mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, jVec⟫_ℝ) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hβ0 : ∀ β : Fin N, (∑ α : Fin N, ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, jVec⟫_ℝ) = 0 :=
      fun β ↦ by
        rw [← int_sum Finset.univ hbdd (f := fun α x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, jVec⟫_ℝ)
          (fun α _ ↦ ((hM_c α β).mul ((hg_gc β).inner continuous_const)).continuousOn)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
        rw [← Finset.sum_mul, sum_mobilityMatrix_col hm_symm _ β, zero_mul]
    simp_rw [hβ0, Finset.sum_const_zero, mul_zero]
  have hmob_quad : (∑ α : Fin N, ∑ β : Fin N, ∫ x in Ω,
      mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) =
      ∫ x in Ω, ∑ α : Fin N, ∑ β : Fin N,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ := by
    symm
    have hci : ∀ α : Fin N, Continuous (fun x ↦ ∑ β : Fin N,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) := fun α ↦ by
      have hβ : ∀ β : Fin N, Continuous (fun x ↦ mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) :=
        fun β ↦ (hM_c α β).mul ((hg_gc α).inner (hg_gc β))
      fun_prop
    rw [int_sum Finset.univ hbdd (f := fun α x ↦ ∑ β : Fin N, mobilityMatrix m
        (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ)
        (fun α _ ↦ (hci α).continuousOn)]
    exact Finset.sum_congr rfl fun α _ ↦ int_sum Finset.univ hbdd (f := fun β x ↦
      mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ)
      (fun β _ ↦ ((hM_c α β).mul ((hg_gc α).inner (hg_gc β))).continuousOn)
  have hgrav_adv : (∑ α : Fin N, ∫ x in Ω, ρ α * φ α t x * gGrav * ⟪jVec, v t x⟫_ℝ) =
      ∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ := by
    rw [← int_sum Finset.univ hbdd (f := fun α x ↦ ρ α * φ α t x * gGrav * ⟪jVec, v t x⟫_ℝ)
      (fun α _ ↦ (((continuous_const.mul (hφ_x α)).mul continuous_const).mul
        (continuous_const.inner hv_c0)).continuousOn)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [totalDensity_apply, Finset.sum_mul])
  rw [(hasDerivAt_grav_psi_int hΩ_meas hbdd ρ gGrav jVec hΨ_reg t hφ_t).deriv]
  linarith [htot, hmob_j, hmob_quad, hgrav_adv]

/-- Phase and chemical-potential contribution to the variational energy balance, testing
`ψ_α = ρ_α g_α + ρ_α g ⟨j, x⟩ - λ` and `ξ_α = -∂_t φ_α` and summing over `α`. -/
theorem var_energy_step_phase_chem {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0) {gGrav : ℝ}
    {jVec : Euc d} {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_c0 : Continuous (v t)) (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hphase : ∀ α ψ, ContDiff ℝ 1 ψ → VarPhaseEq Ω ρ m v φ gPot t α ψ)
    (hchem : ∀ α ξ, ContDiff ℝ 1 ξ → VarChemEq Ω ρ Ψ φ lam gPot t α ξ) :
    deriv (fun s ↦ ∫ x in Ω, (varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
        Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x))) t -
      (∑ α : Fin N, ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) -
      (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ) +
      (∫ x in Ω, ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) -
      (∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) = 0 :=
  var_energy_step_phase_chem_core hΩ_meas hbdd hρ_ne hm_symm hΨ_reg hv_c0 hφ_t hlam_reg hg_reg
    (fun α ↦ hphase α _ ((((contDiff_const (c := ρ α)).mul (hg_reg α)).sub hlam_reg).add
      ((contDiff_const (c := ρ α * gGrav)).mul ((contDiff_const (c := jVec)).inner ℝ contDiff_id))))
    (fun α ↦ hchem α _ (cd_deriv_time (hφ_t α) t).neg)

private theorem var_energy_step_div_core {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    (hvol_pos : 0 < volume Ω) {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_c1 : ContDiff ℝ 1 (v t)) (hlam_reg : ContDiff ℝ 1 (lam t))
    (hdiv_int_zero : (∫ x in Ω, TauCeti.PDE.divVec (v t) x) = 0)
    (hdiv_test : (∫ x in Ω, lam t x - (volume.real Ω)⁻¹ * ∫ z in Ω, lam t z) = 0 →
      VarDivEq Ω ρ m v φ gPot t (fun x ↦ lam t x - (volume.real Ω)⁻¹ * ∫ z in Ω, lam t z)) :
    (∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x) +
      ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ = 0 := by
  let cMean : ℝ := (volume.real Ω)⁻¹ * ∫ z in Ω, lam t z
  let q : Euc d → ℝ := fun x ↦ lam t x - cMean
  have hvol_ne : volume.real Ω ≠ 0 := (ENNReal.toReal_pos hvol_pos.ne' hbdd.measure_lt_top.ne).ne'
  have hq_mean : (∫ x in Ω, q x) = 0 := by
    rw [show (∫ x in Ω, q x) = ∫ x in Ω, (lam t x - cMean) from rfl,
      int_sub hbdd hlam_reg.continuous.continuousOn continuousOn_const, setIntegral_const,
      smul_eq_mul]
    dsimp only [cMean]; rw [← mul_assoc, mul_inv_cancel₀ hvol_ne, one_mul, sub_self]
  have h : (∫ x in Ω, TauCeti.PDE.divVec (v t) x * q x) +
      ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β * ⟪gradient (gPot β t) x, gradient q x⟫_ℝ = 0 :=
    varDivEq_iff.mp (hdiv_test hq_mean)
  have hgrad_q : ∀ x, gradient q x = gradient (lam t) x := fun x ↦ by
    rw [show q = (fun y ↦ lam t y) - fun _ ↦ cMean from rfl,
      TauCeti.gradient_sub (hlam_reg.differentiable (by simp) x) (differentiableAt_const cMean),
      grad_const, sub_zero]
  have hdiv_q : (∫ x in Ω, TauCeti.PDE.divVec (v t) x * q x) =
      ∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x := by
    have hdv := TauCeti.PDE.continuous_divVec hv_c1
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ show TauCeti.PDE.divVec (v t) x * q x =
        lam t x * TauCeti.PDE.divVec (v t) x - cMean * TauCeti.PDE.divVec (v t) x by
        dsimp only [q]; ring),
      int_sub hbdd (f := fun x ↦ lam t x * TauCeti.PDE.divVec (v t) x)
        (g := fun x ↦ cMean * TauCeti.PDE.divVec (v t) x)
        (hlam_reg.continuous.mul hdv).continuousOn (continuous_const.mul hdv).continuousOn,
      integral_const_mul, hdiv_int_zero, mul_zero, sub_zero]
  simp_rw [hgrad_q] at h; rw [hdiv_q] at h; exact h

/-- Divergence equation contribution to the variational energy balance (`q = λ(t) - \bar λ(t)`),
using `∫_Ω divVec (v t) = 0` and `∇\bar λ = 0`. -/
theorem var_energy_step_div {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    (hvol_pos : 0 < volume Ω) {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ} {v : ℝ → Euc d → Euc d}
    {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_c1 : ContDiff ℝ 1 (v t)) (hlam_reg : ContDiff ℝ 1 (lam t))
    (hdiv_int_zero : (∫ x in Ω, TauCeti.PDE.divVec (v t) x) = 0)
    (hdiv : ∀ q, ContDiff ℝ 1 q → (∫ x in Ω, q x) = 0 → VarDivEq Ω ρ m v φ gPot t q) :
    (∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x) +
      ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ = 0 :=
  var_energy_step_div_core hbdd hvol_pos hv_c1 hlam_reg hdiv_int_zero
    (hdiv _ (hlam_reg.sub (contDiff_const)))

private theorem lem_variational_energy_dissipation_core {Ω : Set (Euc d)}
    (hΩ_meas : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) {ρ : Fin N → ℝ}
    {ν barLam gGrav : ℝ} {jVec : Euc d} {m : Fin N → Fin N → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hstep1 : deriv (fun s ↦ ∫ x in Ω, varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) t +
      (∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
          (spatialVelGrad (v t) x)) -
      (∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x) +
      (∑ α : Fin N, ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) +
      (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ) = 0)
    (hstep2 : deriv (fun s ↦ ∫ x in Ω, (varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
        Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x))) t -
      (∑ α : Fin N, ∫ x in Ω,
          φ α t x * ⟪gradient (fun y ↦ ρ α * gPot α t y - lam t y) x, v t x⟫_ℝ) -
      (∫ x in Ω, totalDensity ρ (fun α ↦ φ α t x) * gGrav * ⟪jVec, v t x⟫_ℝ) +
      (∫ x in Ω, ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) -
      (∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
          mobilityMatrix m (fun γ ↦ φ γ t x) α β *
            ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ) = 0)
    (hstep3 : (∫ x in Ω, lam t x * TauCeti.PDE.divVec (v t) x) +
      ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * ∫ x in Ω,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot β t) x, gradient (lam t) x⟫_ℝ = 0) :
    deriv (varTotalEnergy Ω ρ gGrav jVec Ψ v φ) t =
      -varDissipationRate Ω ν barLam m v φ gPot t := by
  have hv_c1 := cd_slice hv_t t
  have hφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)) :=
    fun α ↦ (hφ_t α).of_le (by norm_num)
  have hE_split : varTotalEnergy Ω ρ gGrav jVec Ψ v φ = fun s ↦
      (∫ x in Ω, varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) +
        ∫ x in Ω, (varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x) +
          Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x)) := by
    ext s; rw [varTotalEnergy_apply]
    have hφs : ∀ α : Fin N, Continuous (φ α s) := fun α ↦ (cd_slice (hφ_c1 α) s).continuous
    have hgφs : ∀ α : Fin N, Continuous (gradient (φ α s)) :=
      fun α ↦ (cd_slice (cd_uncurry_grad (hφ_t α)) s).continuous
    have hcK : Continuous (fun x ↦ varKineticDensity ρ (v s x) (fun α ↦ φ α s x)) := by
      simp only [varKineticDensity_apply, totalDensity_apply]
      have hvs := (cd_slice hv_t s).continuous; fun_prop
    have hcG : Continuous (fun x ↦ varGravDensity ρ gGrav jVec x (fun α ↦ φ α s x)) := by
      simp only [varGravDensity_apply, totalDensity_apply]; fun_prop
    have hcP : Continuous (fun x ↦ Ψ (fun α ↦ φ α s x) (fun α ↦ gradient (φ α s) x)) :=
      hΨ_reg.continuous.comp ((continuous_pi hφs).prodMk (continuous_pi hgφs))
    simp_rw [add_assoc]; exact int_add hbdd hcK.continuousOn (hcG.add hcP).continuousOn
  have hD_split : varDissipationRate Ω ν barLam m v φ gPot t =
      (∫ x in Ω, frobeniusInner (viscousStress ν barLam (spatialVelGrad (v t) x))
        (spatialVelGrad (v t) x)) +
      (∫ x in Ω, ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) := by
    rw [varDissipationRate_apply]
    have hvp : ∀ i j : Fin d, Continuous (fun x ↦ spatialVelGrad (v t) x i j) := fun i j ↦ by
      simp only [spatialVelGrad_apply]
      exact ((contDiff_coord hv_c1 i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hS : ∀ i j : Fin d,
        Continuous (fun x ↦ viscousStress ν barLam (spatialVelGrad (v t) x) i j) := fun i j ↦ by
      simp only [viscousStress_apply, Matrix.trace, Matrix.diag]; fun_prop
    have hc_visc : Continuous (fun x ↦ frobeniusInner
        (viscousStress ν barLam (spatialVelGrad (v t) x)) (spatialVelGrad (v t) x)) := by
      simp only [frobeniusInner_apply]; fun_prop
    have hgg : ∀ α : Fin N, Continuous (gradient (gPot α t)) :=
      fun α ↦ (hg_reg α).continuous_gradient (by simp)
    have hMc := cont_mobilityMatrix m (fun α ↦ (cd_slice (hφ_c1 α) t).continuous)
    have hc_mob : Continuous (fun x ↦ ∑ α : Fin N, ∑ β : Fin N,
        mobilityMatrix m (fun γ ↦ φ γ t x) α β *
          ⟪gradient (gPot α t) x, gradient (gPot β t) x⟫_ℝ) := by
      fun_prop
    exact int_add hbdd hc_visc.continuousOn hc_mob.continuousOn
  rw [hE_split, deriv_fun_add (hasDerivAt_kinetic_int hΩ_meas hbdd ρ t hv_t hφ_c1).differentiableAt
    (hasDerivAt_grav_psi_int hΩ_meas hbdd ρ gGrav jVec hΨ_reg t hφ_t).differentiableAt, hD_split]
  linarith [hstep1, hstep2, hstep3]

/-- **Variational Energy Dissipation Law** (BCs (B)--(D)): for any smooth solution of
`SolvesVariationalNSCH` on a bounded measurable domain `Ω` of positive measure with net zero
velocity flux `∫_Ω divVec (v t) = 0` (discharged automatically on smooth bounded domains by
`lem_variational_energy_dissipation_smoothDomain`; see `lem_periodic_variational_energy_dissipation`
for BC (A) on `(0, L)^d`), `(d/dt) ℰ(v(t), φ(t)) = -𝒟(v(t), g(t))`. -/
theorem lem_variational_energy_dissipation {Ω Γ₁ Γ₂ : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hvol_pos : 0 < volume Ω) {nVec : Euc d → Euc d}
    {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0) {ν barLam gGrav : ℝ} {jVec : Euc d}
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hv_bc : MixedVelocityBC Ω Γ₁ Γ₂ nVec (v t))
    (hdiv_int_zero : (∫ x in Ω, TauCeti.PDE.divVec (v t) x) = 0)
    (hsol : SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    deriv (varTotalEnergy Ω ρ gGrav jVec Ψ v φ) t =
      -varDissipationRate Ω ν barLam m v φ gPot t := by
  obtain ⟨hmom, hphase, hdiv, hchem⟩ := solvesVariationalNSCH_iff.mp hsol
  have hv_c1 := cd_slice hv_t t
  have hφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)) :=
    fun α ↦ (hφ_t α).of_le (by norm_num)
  exact lem_variational_energy_dissipation_core hΩ_meas hbdd hΨ_reg hv_t hφ_t hg_reg
    (var_energy_step_momentum hΩ_meas hbdd hv_t hφ_c1 hv_bc hmom)
    (var_energy_step_phase_chem hΩ_meas hbdd hρ_ne hm_symm hΨ_reg hv_c1.continuous hφ_t hlam_reg
      hg_reg hphase hchem)
    (var_energy_step_div hbdd hvol_pos hv_c1 hlam_reg hdiv_int_zero hdiv)

/-- Energy dissipation inequality `(d/dt) ℰ(v(t), φ(t)) ≤ 0` for physically admissible parameters
(`0 < d`, `0 ≤ ν`, `-(2 / d) ≤ barLam`, symmetric non-negative `m`, and `0 ≤ φ_α` on `Ω`). -/
theorem lem_variational_energy_dissipation_nonpos {Ω Γ₁ Γ₂ : Set (Euc d)}
    (hΩ_meas : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) (hvol_pos : 0 < volume Ω)
    (hd : 0 < d) {nVec : Euc d → Euc d} {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0)
    {ν barLam gGrav : ℝ} (hν : 0 ≤ ν) (hbar : -(2 / (d : ℝ)) ≤ barLam) {jVec : Euc d}
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hφ_nonneg : ∀ (α : Fin N), ∀ x ∈ Ω, 0 ≤ φ α t x)
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hv_bc : MixedVelocityBC Ω Γ₁ Γ₂ nVec (v t))
    (hdiv_int_zero : (∫ x in Ω, TauCeti.PDE.divVec (v t) x) = 0)
    (hsol : SolvesVariationalNSCH Ω Γ₁ Γ₂ nVec ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    deriv (varTotalEnergy Ω ρ gGrav jVec Ψ v φ) t ≤ 0 := by
  rw [lem_variational_energy_dissipation hΩ_meas hbdd hvol_pos hρ_ne hm_symm hΨ_reg
    hv_t hφ_t hlam_reg hg_reg hv_bc hdiv_int_zero hsol]
  linarith [varDissipationRate_nonneg hΩ_meas hd hν hbar hm_symm hm_nonneg v hφ_nonneg gPot]

/-- Smooth-domain specialization of `lem_variational_energy_dissipation` (`d ≥ 2`), automatically
discharging `0 < volume Ω` and `∫_Ω divVec (v t) = 0` from `IsSmoothBoundedDomain Ω`, nonemptiness,
and `MixedVelocityBC`. -/
theorem lem_variational_energy_dissipation_smoothDomain (hd : 2 ≤ d)
    {Ω Γ₁ Γ₂ : Set (Euc d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {ρDef : Euc d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρDef) (hρ_pos : ∀ x ∈ Ω, 0 < ρDef x)
    (hρ_zero : ∀ x ∈ frontier Ω, ρDef x = 0) (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρDef x‖ = 1)
    {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0) {ν barLam gGrav : ℝ} {jVec : Euc d}
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hv_bc : MixedVelocityBC Ω Γ₁ Γ₂ (gradient ρDef) (v t))
    (hsol : SolvesVariationalNSCH Ω Γ₁ Γ₂ (gradient ρDef)
      ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    deriv (varTotalEnergy Ω ρ gGrav jVec Ψ v φ) t =
      -varDissipationRate Ω ν barLam m v φ gPot t := by
  have hdiv_zero : (∫ x in Ω, TauCeti.PDE.divVec (v t) x) = 0 := by
    rw [TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm (cd_slice hv_t t)]
    have h0 : (∫ x, ⟪v t x, gradient ρDef x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      exact hv_bc.zeroNormalFlux x hx
    rw [h0, neg_zero]
  exact lem_variational_energy_dissipation hΩ.isOpen.measurableSet hΩ.isBounded
    (hΩ.isOpen.measure_pos volume hΩ_ne) hρ_ne hm_symm hΨ_reg hv_t hφ_t hlam_reg hg_reg
    hv_bc hdiv_zero hsol

/-- **Periodic Variational Energy Dissipation Law** (BC (A) on `(0, L)^d`, `0 < L`): for any
smooth `L`-periodic solution of `SolvesPeriodicVariationalNSCH` with vanishing gravitational forcing
(`g • j = 0`, ensuring `L`-periodic gravitational potential density as in Section 5.1),
`(d/dt) ℰ(v(t), φ(t)) = -𝒟(v(t), g(t))`. -/
theorem lem_periodic_variational_energy_dissipation {L : ℝ} (hL : 0 < L)
    {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0) {ν barLam gGrav : ℝ} {jVec : Euc d}
    (hg_zero : gGrav • jVec = 0)
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v)) (hv_per : BoxPeriodic L (v t))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hφ_per : ∀ α : Fin N, ∀ s, BoxPeriodic L (φ α s))
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hlam_per : BoxPeriodic L (lam t))
    (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hg_per : ∀ α : Fin N, BoxPeriodic L (gPot α t))
    (hsol : SolvesPeriodicVariationalNSCH d L ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    deriv (varTotalEnergy (periodicBox d L) ρ gGrav jVec Ψ v φ) t =
      -varDissipationRate (periodicBox d L) ν barLam m v φ gPot t := by
  let Ω := periodicBox d L
  have hΩ_meas : MeasurableSet Ω := (isOpen_periodicBox d L).measurableSet
  have hbdd : Bornology.IsBounded Ω := isBounded_periodicBox d L
  have hvol_pos : 0 < volume Ω := (isOpen_periodicBox d L).measure_pos volume
    ⟨WithLp.toLp 2 fun _ ↦ L / 2, mem_periodicBox_iff.mpr fun _ ↦ ⟨half_pos hL, half_lt_self hL⟩⟩
  obtain ⟨hmom, hphase, hdiv, hchem⟩ := solvesPeriodicVariationalNSCH_iff.mp hsol
  have hv_c1 := cd_slice hv_t t
  have hφ_c1 : ∀ α : Fin N, ContDiff ℝ 1 (Function.uncurry (φ α)) :=
    fun α ↦ (hφ_t α).of_le (by norm_num)
  have hgj : ∀ y : Euc d, gGrav * ⟪jVec, y⟫_ℝ = 0 := fun y ↦ by
    rw [← real_inner_smul_left, hg_zero, inner_zero_left]
  have hphase_test : ∀ α : Fin N, VarPhaseEq Ω ρ m v φ gPot t α
      (fun y ↦ (ρ α * gPot α t y - lam t y) + (ρ α * gGrav) * ⟪jVec, y⟫_ℝ) := fun α ↦ by
    have heq : (fun y ↦ (ρ α * gPot α t y - lam t y) + (ρ α * gGrav) * ⟪jVec, y⟫_ℝ) =
        fun y ↦ ρ α * gPot α t y - lam t y :=
      funext fun y ↦ by rw [mul_assoc, hgj y, mul_zero, add_zero]
    rw [heq]
    exact hphase α _ (((contDiff_const (c := ρ α)).mul (hg_reg α)).sub hlam_reg)
      (boxPeriodic_iff.mpr fun k x ↦ by
        simp only [boxPeriodic_iff.mp (hg_per α) k x, boxPeriodic_iff.mp hlam_per k x])
  have hchem_test : ∀ α : Fin N,
      VarChemEq Ω ρ Ψ φ lam gPot t α (fun x ↦ -deriv (fun s ↦ φ α s x) t) := fun α ↦
    hchem α _ (cd_deriv_time (hφ_t α) t).neg (boxPeriodic_iff.mpr fun k x ↦ by
      have heq : (fun s ↦ φ α s (x + EuclideanSpace.single k L)) = fun s ↦ φ α s x :=
        funext fun s ↦ boxPeriodic_iff.mp (hφ_per α s) k x
      simp only [heq])
  have hdiv_zero := integral_divVec_periodicBox_eq_zero hL hv_c1 hv_per
  exact lem_variational_energy_dissipation_core hΩ_meas hbdd hΨ_reg hv_t hφ_t hg_reg
    (var_energy_step_momentum_core hΩ_meas hbdd hv_t hφ_c1 (hmom (v t) hv_c1 hv_per))
    (var_energy_step_phase_chem_core hΩ_meas hbdd hρ_ne hm_symm hΨ_reg hv_c1.continuous hφ_t
      hlam_reg hg_reg hphase_test hchem_test)
    (var_energy_step_div_core hbdd hvol_pos hv_c1 hlam_reg hdiv_zero fun hmean ↦
      hdiv _ (hlam_reg.sub contDiff_const)
        (boxPeriodic_iff.mpr fun k x ↦ by simp only [boxPeriodic_iff.mp hlam_per k x]) hmean)

/-- Periodic energy dissipation inequality `(d/dt) ℰ(v(t), φ(t)) ≤ 0` on `(0, L)^d` (BC (A))
for physically admissible parameters (`0 < d`, `0 ≤ ν`, `-(2 / d) ≤ barLam`, symmetric non-negative
`m`, `0 ≤ φ_α`, and `g • j = 0`). -/
theorem lem_periodic_variational_energy_dissipation_nonpos {L : ℝ} (hL : 0 < L) (hd : 0 < d)
    {ρ : Fin N → ℝ} (hρ_ne : ∀ α : Fin N, ρ α ≠ 0) {ν barLam gGrav : ℝ} (hν : 0 ≤ ν)
    (hbar : -(2 / (d : ℝ)) ≤ barLam) {jVec : Euc d} (hg_zero : gGrav • jVec = 0)
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β)
    {Ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} (hΨ_reg : ContDiff ℝ 1 (Function.uncurry Ψ))
    {v : ℝ → Euc d → Euc d} {φ gPot : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ} {t : ℝ}
    (hv_t : ContDiff ℝ 1 (Function.uncurry v)) (hv_per : BoxPeriodic L (v t))
    (hφ_t : ∀ α : Fin N, ContDiff ℝ 2 (Function.uncurry (φ α)))
    (hφ_per : ∀ α : Fin N, ∀ s, BoxPeriodic L (φ α s))
    (hφ_nonneg : ∀ (α : Fin N), ∀ x ∈ periodicBox d L, 0 ≤ φ α t x)
    (hlam_reg : ContDiff ℝ 1 (lam t)) (hlam_per : BoxPeriodic L (lam t))
    (hg_reg : ∀ α : Fin N, ContDiff ℝ 1 (gPot α t))
    (hg_per : ∀ α : Fin N, BoxPeriodic L (gPot α t))
    (hsol : SolvesPeriodicVariationalNSCH d L ρ ν barLam gGrav jVec m Ψ v φ lam gPot t) :
    deriv (varTotalEnergy (periodicBox d L) ρ gGrav jVec Ψ v φ) t ≤ 0 := by
  rw [lem_periodic_variational_energy_dissipation hL hρ_ne hg_zero hm_symm hΨ_reg hv_t hv_per hφ_t
    hφ_per hlam_reg hlam_per hg_reg hg_per hsol]
  linarith [varDissipationRate_nonneg (isOpen_periodicBox d L).measurableSet hd hν hbar hm_symm
    hm_nonneg v hφ_nonneg gPot]

end StructurePreservation

end Papers.arxiv_2606_12256
