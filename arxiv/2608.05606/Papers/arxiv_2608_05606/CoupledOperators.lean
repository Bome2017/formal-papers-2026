module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.MQSSubsystem
public import Papers.arxiv_2608_05606.WeakSolution

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Coupled Observation/Input Operators, VoC Equivalence, and Basic Input--Output Estimates

Formalizes Section 5 (`sec:solvability_analysis`, lines 2251–2682) of
`paper_weak.tex` (`arXiv:2608.05606`) under standard Lean axioms.

## Main declarations

* `diskCurrentObsL`, `diskInputL`, `emCurrentObsL`, `emInputL_apply_eq_inner_winding`,
  `BrakeInputs.shift`: disk/electromagnet current observations, disk duality input map,
  impressed-current bridge, and time-shifted inputs (`eq:disk_current_observation`,
  `eq:disk_input_operator`).
* `CoupledVoCSolution`, `reconstructDiskCurr`, `reconstructElec`, `CoupledVoCSolution.restrict`,
  `CoupledVoCSolution.concat`: integrated variation-of-constants system
  (`eq:coupled_voc_fixed_point`) and reconstruction (`eq:weak_solution_reconstruction`).
* `weakSolution_to_voc`, `voc_to_weakSolution`, `weak_solution_voc_equivalence`: **Proposition
  `prop:weak_solution_voc_equivalence`** establishing equivalence between weak solutions and
  solutions of the coupled variation-of-constants system.
* `mqsCont`, `homogeneousMQSSol`, `forcedDiskMQSSol`, `forcedEmMQSSol`,
  `homogeneous_diskCurrent_estimate`, `forced_disk_l2_estimate`, `forced_em_l2_estimate`,
  `forced_input_output_estimates`, `forced_disk_linfty_estimate`, `forced_em_linfty_estimate`,
  `basic_input_output_estimates`: **Lemma `lem:basic_input_output_estimates`** with explicit
  horizon-independent constants.

Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open TauCeti.Semigroups (StronglyContinuousSemigroup ContractionSemigroup)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal
open scoped RealInnerProductSpace Topology

/-! ### 1. Coupling Observation/Input Operators and Time-Shifted Inputs -/
section CouplingOperators
variable {m : ℕ} (b : EddyCurrentBrake m)

private lemma norm_currentL_le_sqrt_mqsForm (B : FiniteDissipationSpace b) :
    ‖FiniteDissipationSpace.currentL b B‖ ≤ Real.sqrt (mqsForm b B B) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mqsForm_self_eq, FiniteDissipationSpace.outputL_norm_sq_eq]
  linarith [sq_nonneg ‖FiniteDissipationSpace.bdryFieldL b B‖]

/-- Disk current observation map $\mathcal C_{\mathrm d} : V_B \toL Y_{\mathrm d}$
(`eq:disk_current_observation`). -/
def diskCurrentObsL : FiniteDissipationSpace b →L[ℝ] L2On b.geom.disk :=
  (lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp).comp
    ((lpRestrictL b.geom.disk_subset_conducting).comp (FiniteDissipationSpace.currentL b))

/-- Evaluation formula for `diskCurrentObsL`. -/
theorem diskCurrentObsL_apply (B : FiniteDissipationSpace b) :
    diskCurrentObsL b B =
      lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.disk_subset_conducting (FiniteDissipationSpace.currentL b B)) := by
  rfl

/-- Bound $\|\mathcal C_{\mathrm d} B\|_{Y_{\mathrm d}} \le c \|(K B)_1\|_{L^2}$. -/
theorem exists_diskCurrentObsL_current_bound :
    ∃ c > 0, ∀ B : FiniteDissipationSpace b,
      ‖diskCurrentObsL b B‖ ≤ c * ‖FiniteDissipationSpace.currentL b B‖ := by
  let M := lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
  refine ⟨‖M‖ + 1, by linarith [norm_nonneg M], fun B ↦ ?_⟩
  rw [diskCurrentObsL_apply]
  have h1 := M.le_opNorm
    (lpRestrictL b.geom.disk_subset_conducting (FiniteDissipationSpace.currentL b B))
  have h2 := mul_le_mul_of_nonneg_left
    (norm_lpRestrictL_le b.geom.disk_subset_conducting (FiniteDissipationSpace.currentL b B))
    (norm_nonneg M)
  nlinarith [norm_nonneg (FiniteDissipationSpace.currentL b B)]

/-- Form-energy bound
$\|\mathcal C_{\mathrm d} B\|_{Y_{\mathrm d}} \le c\,\mathfrak a(B, B)^{1/2}$. -/
theorem exists_diskCurrentObsL_form_bound :
    ∃ c > 0, ∀ B : FiniteDissipationSpace b,
      ‖diskCurrentObsL b B‖ ≤ c * Real.sqrt (mqsForm b B B) := by
  obtain ⟨c, hc, hbd⟩ := exists_diskCurrentObsL_current_bound b
  exact ⟨c, hc, fun B ↦ (hbd B).trans <|
    mul_le_mul_of_nonneg_left (norm_currentL_le_sqrt_mqsForm b B) hc.le⟩

/-- Disk input operator $\mathcal B_{\mathrm d} : Y_{\mathrm d} \toL V_B'$
(`eq:disk_input_operator`). -/
def diskInputL : L2On b.geom.disk →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b) :=
  ((ContinuousLinearMap.compL ℝ (FiniteDissipationSpace b) (L2On b.geom.disk) ℝ).flip
    (diskCurrentObsL b)).comp
      (InnerProductSpace.toDual ℝ (L2On b.geom.disk)).toLinearIsometry.toContinuousLinearMap

/-- Evaluation formula $\langle \mathcal B_{\mathrm d} u, C \rangle_{V_B', V_B} =
\langle u, \mathcal C_{\mathrm d} C \rangle_{Y_{\mathrm d}}$. -/
theorem diskInputL_apply (u : L2On b.geom.disk) (C : FiniteDissipationSpace b) :
    diskInputL b u C = ⟪u, diskCurrentObsL b C⟫_ℝ := by simp [diskInputL]

/-- Form-energy bound $|\langle \mathcal B_{\mathrm d} u, C \rangle_{V_B', V_B}| \le
c \|u\|_{Y_{\mathrm d}} \mathfrak a(C, C)^{1/2}$. -/
theorem exists_diskInputL_form_bound :
    ∃ c > 0, ∀ (u : L2On b.geom.disk) (C : FiniteDissipationSpace b),
      |diskInputL b u C| ≤ c * ‖u‖ * Real.sqrt (mqsForm b C C) := by
  obtain ⟨c, hc, hbd⟩ := exists_diskCurrentObsL_form_bound b
  refine ⟨c, hc, fun u C ↦ ?_⟩
  rw [diskInputL_apply]
  linarith [abs_real_inner_le_norm u (diskCurrentObsL b C),
    mul_le_mul_of_nonneg_left (hbd C) (norm_nonneg u)]

/-- Electromagnet current observation map $\mathcal C_{\mathrm{em}} : V_B \toL
L^2(\Omega_{\mathrm{em}}; \mathbb{R}^3)$. -/
def emCurrentObsL : FiniteDissipationSpace b →L[ℝ] L2On b.geom.electromagnet :=
  (lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp).comp
    ((lpRestrictL b.geom.electromagnet_subset_conducting).comp
      (FiniteDissipationSpace.currentL b))

/-- Evaluation formula for `emCurrentObsL`. -/
theorem emCurrentObsL_apply (B : FiniteDissipationSpace b) :
    emCurrentObsL b B =
      lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting
          (FiniteDissipationSpace.currentL b B)) := by rfl

/-- Bridge identity expressing `emInputL` via `windingApplyL` and `emConductivity^{-1/2}`. -/
theorem emInputL_apply_eq_inner_winding (ι : EuclideanSpace ℝ (Fin m))
    (C : FiniteDissipationSpace b) :
    emInputL b ι C =
      ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
          (windingApplyL b ι),
        lpRestrictL b.geom.electromagnet_subset_conducting
          (FiniteDissipationSpace.currentL b C)⟫_ℝ := by
  rw [emInputL_apply_eq_integral, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpMulMatrixL_apply_ae
      b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
      (windingApplyL b ι), windingApplyL_apply_ae b ι,
    lpRestrictL_apply_ae b.geom.electromagnet_subset_conducting
      (FiniteDissipationSpace.currentL b C),
    ae_restrict_mem b.geom.measurableSet_electromagnet] with ξ h1 h2 h3 hmem
  rw [h1, h2, h3, b.conductivityInvSqrt_apply_of_mem_electromagnet hmem]

/-- Form-energy bound $|\langle \mathcal B_{\mathrm{em}} \iota, C \rangle_{V_B', V_B}| \le
c \|\iota\| \mathfrak a(C, C)^{1/2}$. -/
theorem exists_emInputL_mqsForm_bound :
    ∃ c > 0, ∀ (ι : EuclideanSpace ℝ (Fin m)) (C : FiniteDissipationSpace b),
      |emInputL b ι C| ≤ c * ‖ι‖ * Real.sqrt (mqsForm b C C) := by
  obtain ⟨c, hc, hbd⟩ := exists_emInputL_form_bound b
  exact ⟨c, hc, fun ι C ↦ (hbd ι C).trans <|
    mul_le_mul_of_nonneg_left (norm_currentL_le_sqrt_mqsForm b C)
      (mul_nonneg hc.le (norm_nonneg ι))⟩

private lemma measurePreserving_add_Ioo (t₀ T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t₀ + t) (volume.restrict (Ioo 0 T))
      (volume.restrict (Ioo t₀ (t₀ + T))) := by
  have hpre : (fun t : ℝ ↦ t₀ + t) ⁻¹' Ioo t₀ (t₀ + T) = Ioo 0 T := by
    ext t; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
    (s := Ioo t₀ (t₀ + T)) measurableSet_Ioo

/-- Time-shifted external inputs $t \mapsto (i(t_0 + t), M_{\mathrm{ext}}(t_0 + t))$. -/
def BrakeInputs.shift {m : ℕ} (inp : BrakeInputs m) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) : BrakeInputs m where
  coilCurrent := fun t ↦ inp.coilCurrent (t₀ + t)
  coilCurrent_locL2 := fun T hT ↦
    ((inp.coilCurrent_locL2 (t₀ + T) (by linarith)).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_left ht₀) le_rfl)).comp_measurePreserving
      (measurePreserving_add_Ioo t₀ T)
  externalTorque := fun t ↦ inp.externalTorque (t₀ + t)
  externalTorque_locL1 := fun T hT ↦ memLp_one_iff_integrable.mp <|
    (memLp_one_iff_integrable.mpr ((inp.externalTorque_locL1 (t₀ + T) (by linarith)).mono_set
      (Ioo_subset_Ioo_left ht₀))).comp_measurePreserving (measurePreserving_add_Ioo t₀ T)

@[simp] lemma BrakeInputs.shift_coilCurrent {m : ℕ} (inp : BrakeInputs m) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (t : ℝ) : (inp.shift t₀ ht₀).coilCurrent t = inp.coilCurrent (t₀ + t) := by rfl
@[simp] lemma BrakeInputs.shift_externalTorque {m : ℕ} (inp : BrakeInputs m) (t₀ : ℝ)
    (ht₀ : 0 ≤ t₀) (t : ℝ) :
    (inp.shift t₀ ht₀).externalTorque t = inp.externalTorque (t₀ + t) := by rfl
end CouplingOperators

/-! ### 2. Integrated Variation-of-Constants System and Reconstruction Maps -/
section VoCAndReconstruction

/-- Integrated variation-of-constants solution on $[0, \delta]$ (`eq:coupled_voc_fixed_point`,
lines 2356–2396). -/
structure CoupledVoCSolution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (L₀ : ℝ) where
  /-- $L^2(0, \delta; V_B)$ finite-dissipation magnetic representative. -/
  magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))
  /-- Continuous $C([0, \delta]; X_B)$ magnetic trajectory. -/
  magCont : C(Icc 0 δ, MagneticEnergySpace b)
  /-- Almost-everywhere compatibility between `magVal` and `magCont`. -/
  mag_compat :
    (fun τ ↦ FiniteDissipationSpace.fieldL b (magVal τ)) =ᵐ[volume.restrict (Ioo 0 δ)]
      fun τ ↦ magCont (Set.projIcc 0 δ hδ.le τ)
  /-- Continuous $C([0, \delta]; \mathbb{R})$ angular momentum trajectory. -/
  angMom : C(Icc 0 δ, ℝ)
  /-- Variation-of-constants identity in $V_B'$ for the magnetic state. -/
  voc_mag : ∀ t : Icc 0 δ,
    FiniteDissipationSpace.gelfandEmbedL b (magCont t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (emInputL b (inp.coilCurrent τ) +
            diskInputL b (diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le τ))
              (magCont (Set.projIcc 0 δ hδ.le τ))))
  /-- Integrated angular momentum identity (`eq:coupled_voc_fixed_point_L`). -/
  voc_angMom : ∀ t : Icc 0 δ,
    angMom t =
      L₀ +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (magCont (Set.projIcc 0 δ hδ.le τ)) (diskCurrentObsL b (magVal τ))) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ

namespace CoupledVoCSolution
variable {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {δ : ℝ} {hδ : 0 < δ}
  {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
/-- Magnetic initial condition $B(0) = B_0$ for a `CoupledVoCSolution`. -/
theorem mag_init (sol : CoupledVoCSolution b inp hδ B₀ L₀) :
    sol.magCont ⟨0, left_mem_Icc.mpr hδ.le⟩ = B₀ := by
  have h := sol.voc_mag ⟨0, left_mem_Icc.mpr hδ.le⟩
  simp only [StronglyContinuousSemigroup.realOperator_zero_apply, intervalIntegral.integral_same,
    add_zero] at h
  exact FiniteDissipationSpace.gelfandEmbedL_injective b h
/-- Angular momentum initial condition $L(0) = L_0$ for a `CoupledVoCSolution`. -/
theorem angMom_init (sol : CoupledVoCSolution b inp hδ B₀ L₀) :
    sol.angMom ⟨0, left_mem_Icc.mpr hδ.le⟩ = L₀ := by
  simpa using sol.voc_angMom ⟨0, left_mem_Icc.mpr hδ.le⟩
/-- Uniqueness of `magVal` from `(magCont, angMom)`. -/
theorem ext_cont {s₁ s₂ : CoupledVoCSolution b inp hδ B₀ L₀}
    (hB : s₁.magCont = s₂.magCont) (hL : s₁.angMom = s₂.angMom) : s₁ = s₂ := by
  have hval : s₁.magVal = s₂.magVal := Lp.ext <| by
    filter_upwards [s₁.mag_compat, s₂.mag_compat] with _ h1 h2
    exact FiniteDissipationSpace.fieldL_injective b (by rw [h1, h2, hB])
  cases s₁; cases s₂; simp only at hB hL hval; subst hB; subst hL; subst hval; rfl
end CoupledVoCSolution

/-- Reconstructed disk current density $J_{\mathrm d}(t) := \mathcal C_{\mathrm d} B(t)$
(`eq:weak_solution_reconstruction`). -/
def reconstructDiskCurr {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) :
    Lp (L2On b.geom.disk) 2 (volume.restrict (Ioo 0 δ)) := (diskCurrentObsL b).compLp magVal
/-- Almost-everywhere evaluation formula for `reconstructDiskCurr`. -/
theorem reconstructDiskCurr_apply_ae {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) :
    (reconstructDiskCurr b magVal : ℝ → L2On b.geom.disk) =ᵐ[volume.restrict (Ioo 0 δ)]
      fun t ↦ diskCurrentObsL b (magVal t) := (diskCurrentObsL b).coeFn_compLp magVal

section ReconstructElecSec
variable {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ)
  (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)))
  (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ))
private lemma memLp_diskVelocityCross_comp :
    MemLp (fun t : ℝ ↦ diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
      (magCont (Set.projIcc 0 δ hδ.le t))) 2 (volume.restrict (Ioo 0 δ)) :=
  (Continuous.continuousOn
    (((diskVelocityCrossL b).continuous.comp
      (angMom.continuous.comp continuous_projIcc)).clm_apply
      (magCont.continuous.comp continuous_projIcc)) |>.memLp_top_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top
private lemma memLp_reconstructElec_fun :
    MemLp (fun t ↦
      lpExtendZeroL b.geom.measurableSet_electromagnet b.geom.electromagnet_subset_conducting
        (lpMulMatrixL b.emConductivity_posDef.memLp_inv
          (emCurrentObsL b (magVal t) - windingApplyL b (inp.coilCurrent t))) +
      lpExtendZeroL b.geom.measurableSet_disk b.geom.disk_subset_conducting
        (lpMulMatrixL b.diskConductivity_posDef.memLp_inv (diskCurrentObsL b (magVal t)) -
          diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
            (magCont (Set.projIcc 0 δ hδ.le t)))) 2 (volume.restrict (Ioo 0 δ)) :=
  ((lpExtendZeroL b.geom.measurableSet_electromagnet
      b.geom.electromagnet_subset_conducting).comp_memLp' <|
    (lpMulMatrixL b.emConductivity_posDef.memLp_inv).comp_memLp' <|
      ((emCurrentObsL b).comp_memLp' (Lp.memLp magVal)).sub
        ((windingApplyL b).comp_memLp' (inp.coilCurrent_locL2 δ hδ))).add
  ((lpExtendZeroL b.geom.measurableSet_disk b.geom.disk_subset_conducting).comp_memLp' <|
    ((lpMulMatrixL b.diskConductivity_posDef.memLp_inv).comp_memLp'
      ((diskCurrentObsL b).comp_memLp' (Lp.memLp magVal))).sub
      (memLp_diskVelocityCross_comp b hδ magCont angMom))
/-- Reconstructed electric field $E \in L^2(0, \delta; L^2(\Omega_{\mathrm c}; \mathbb{R}^3))$
(`eq:weak_solution_reconstruction`). -/
def reconstructElec : Lp (L2On b.geom.conducting) 2 (volume.restrict (Ioo 0 δ)) :=
  (memLp_reconstructElec_fun b inp hδ magVal magCont angMom).toLp _
private lemma lpRestrictL_disjoint_extendZero {s₁ s₂ t : Set Euclid3} (hs₂ : MeasurableSet s₂)
    (hs₁t : s₁ ⊆ t) (hs₂t : s₂ ⊆ t) (hdisj : Disjoint s₁ s₂) (u : L2On s₂) :
    lpRestrictL hs₁t (lpExtendZeroL hs₂ hs₂t u) = 0 := by
  have hsub : s₁ ⊆ t \ s₂ := fun _ hx ↦ ⟨hs₁t hx, Set.disjoint_left.mp hdisj hx⟩
  exact (lpRestrictL_eq_zero_iff_ae_zero _ _).mpr <|
    ae_mono (Measure.restrict_mono hsub le_rfl) (lpExtendZeroL_ae_zero_sdiff hs₂ hs₂t u)
/-- Almost-everywhere restriction of `reconstructElec` to $\Omega_{\mathrm{em}}$. -/
theorem reconstructElec_restrict_em_ae :
    ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      lpRestrictL b.geom.electromagnet_subset_conducting
          (reconstructElec b inp hδ magVal magCont angMom t) =
        lpMulMatrixL b.emConductivity_posDef.memLp_inv
          (emCurrentObsL b (magVal t) - windingApplyL b (inp.coilCurrent t)) := by
  filter_upwards [(memLp_reconstructElec_fun b inp hδ magVal magCont angMom).coeFn_toLp] with t ht
  change lpRestrictL b.geom.electromagnet_subset_conducting
      ((memLp_reconstructElec_fun b inp hδ magVal magCont angMom).toLp _ t) = _
  rw [ht, map_add, lpRestrictL_lpExtendZeroL,
    lpRestrictL_disjoint_extendZero b.geom.measurableSet_disk
      b.geom.electromagnet_subset_conducting b.geom.disk_subset_conducting
      b.geom.disjoint_disk_electromagnet.symm, add_zero]
/-- Almost-everywhere restriction of `reconstructElec` to $\Omega_{\mathrm d}$. -/
theorem reconstructElec_restrict_disk_ae :
    ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      lpRestrictL b.geom.disk_subset_conducting
          (reconstructElec b inp hδ magVal magCont angMom t) =
        lpMulMatrixL b.diskConductivity_posDef.memLp_inv (diskCurrentObsL b (magVal t)) -
          diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
            (magCont (Set.projIcc 0 δ hδ.le t)) := by
  filter_upwards [(memLp_reconstructElec_fun b inp hδ magVal magCont angMom).coeFn_toLp] with t ht
  change lpRestrictL b.geom.disk_subset_conducting
      ((memLp_reconstructElec_fun b inp hδ magVal magCont angMom).toLp _ t) = _
  rw [ht, map_add,
    lpRestrictL_disjoint_extendZero b.geom.measurableSet_electromagnet
      b.geom.disk_subset_conducting b.geom.electromagnet_subset_conducting
      b.geom.disjoint_disk_electromagnet, zero_add, lpRestrictL_lpExtendZeroL]
end ReconstructElecSec

private abbrev coupledForcing {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ}
    (hδ : 0 < δ) (B : C(Icc 0 δ, MagneticEnergySpace b)) (L : C(Icc 0 δ, ℝ)) (τ : ℝ) :
    StrongDual ℝ (FiniteDissipationSpace b) :=
  emInputL b (inp.coilCurrent τ) + diskInputL b
    (diskVelocityCrossL b (L (Set.projIcc 0 δ hδ.le τ)) (B (Set.projIcc 0 δ hδ.le τ)))
private abbrev torqueIntegrand {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (B : C(Icc 0 δ, MagneticEnergySpace b))
    (v : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) (τ : ℝ) : ℝ :=
  torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (diskCurrentObsL b (v τ))
end VoCAndReconstruction

/-! ### 3. Equivalence of Weak Solutions and VoC System (`prop:weak_solution_voc_equivalence`) -/
section WeakSolutionVoCEquivalence

private lemma intervalIntegrable_Ioo_mono {f : ℝ → ℝ} {a b c d : ℝ} (h : IntegrableOn f (Ioo a b))
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr (h.mono_set (Ioo_subset_Ioo hac hdb))
private lemma lpMulMatrixL_mul_inv {D : Set Euclid3} {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : UniformPosDefField D M) (u : L2On D) :
    lpMulMatrixL hM.memLp (lpMulMatrixL hM.memLp_inv u) = u := by
  rw [← lpMulMatrixEquiv_symm_apply hM, ← lpMulMatrixEquiv_apply hM]
  exact (lpMulMatrixEquiv hM).apply_symm_apply u
private lemma lpMulMatrixL_inv_mul {D : Set Euclid3} {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : UniformPosDefField D M) (u : L2On D) :
    lpMulMatrixL hM.memLp_inv (lpMulMatrixL hM.memLp u) = u := by
  rw [← lpMulMatrixEquiv_apply hM, ← lpMulMatrixEquiv_symm_apply hM]
  exact (lpMulMatrixEquiv hM).symm_apply_apply u
private lemma lpRestrictL_condSqrt_sub {m : ℕ} (b : EddyCurrentBrake m) {s : Set Euclid3}
    (hs : s ⊆ b.geom.conducting) (M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hM : MemLp M ∞ (volume.restrict s))
    (hae : ∀ᵐ ξ ∂volume.restrict s, b.conductivitySqrt ξ = M ξ) (u : L2On b.geom.conducting) :
    lpRestrictL hs (lpMulMatrixL b.conductivitySqrt_posDef.memLp u) =
      lpMulMatrixL hM (lpRestrictL hs u) := Lp.ext <| by
  filter_upwards [lpRestrictL_apply_ae hs _,
    ae_mono (Measure.restrict_mono hs le_rfl)
      (lpMulMatrixL_apply_ae b.conductivitySqrt_posDef.memLp u),
    lpMulMatrixL_apply_ae hM _, lpRestrictL_apply_ae hs u, hae] with _ h1 h2 h3 h4 heq
  rw [h1, h2, h3, h4, heq]
private lemma lpMulMatrixL_invSqrt_mul_self_eq {D : Set Euclid3}
    {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hM : UniformPosDefField D M) (u : L2On D) :
    lpMulMatrixL hM.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
      (lpMulMatrixL hM.memLp u) = lpMulMatrixL hM.uniformPosDefField_sqrt.memLp u := Lp.ext <| by
  filter_upwards [lpMulMatrixL_apply_ae hM.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp _,
    lpMulMatrixL_apply_ae hM.memLp u, lpMulMatrixL_apply_ae hM.uniformPosDefField_sqrt.memLp u,
    hM.matrixPosDef_ae, hM.sqrt_mul_sqrt_ae] with ξ h1 h2 h3 hpd hsq
  set S : Matrix (Fin 3) (Fin 3) ℝ := symmPosDefSqrt (M ξ)
  have hS_inv : S⁻¹ * M ξ = S := by
    rw [← hsq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (symmPosDefSqrt_posDef hpd).isUnit), Matrix.one_mul]
  rw [h1, h2, h3, ← matAct_mul, hS_inv]

private lemma pointwise_faraday_iff_mqsForm {m : ℕ} (b : EddyCurrentBrake m)
    (td : StrongDual ℝ (FiniteDissipationSpace b)) (u : FiniteDissipationSpace b)
    (E : L2On b.geom.conducting) (ι : EuclideanSpace ℝ (Fin m)) (vD : L2On b.geom.disk)
    (hem : emCurrentObsL b u =
      lpMulMatrixL b.emConductivity_posDef.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting E) + windingApplyL b ι)
    (hdisk : diskCurrentObsL b u =
      lpMulMatrixL b.diskConductivity_posDef.memLp
        (lpRestrictL b.geom.disk_subset_conducting E + vD)) :
    (∀ C : FiniteDissipationSpace b,
      td C +
        ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp E, FiniteDissipationSpace.currentL b C⟫_ℝ +
        ⟪FiniteDissipationSpace.bdryFieldL b u, FiniteDissipationSpace.bdryFieldL b C⟫_ℝ = 0) ↔
    td + mqsFormOpL b u = emInputL b ι + diskInputL b vD := by
  let rE := lpRestrictL b.geom.electromagnet_subset_conducting
  let rD := lpRestrictL b.geom.disk_subset_conducting
  have hem' := congrArg (lpMulMatrixL
    b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp) hem
  rw [emCurrentObsL_apply, lpMulMatrixL_inv_mul b.emConductivity_posDef.uniformPosDefField_sqrt,
    map_add, lpMulMatrixL_invSqrt_mul_self_eq b.emConductivity_posDef] at hem'
  have hdisk' := congrArg (lpMulMatrixL
    b.diskConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp) hdisk
  rw [diskCurrentObsL_apply,
    lpMulMatrixL_inv_mul b.diskConductivity_posDef.uniformPosDefField_sqrt,
    lpMulMatrixL_invSqrt_mul_self_eq b.diskConductivity_posDef, map_add] at hdisk'
  have hr_d := lpRestrictL_condSqrt_sub b b.geom.disk_subset_conducting _
    b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
    ((ae_restrict_mem b.geom.measurableSet_disk).mono fun _ h ↦
      b.conductivitySqrt_apply_of_mem_disk h) E
  have hr_em := lpRestrictL_condSqrt_sub b b.geom.electromagnet_subset_conducting _
    b.emConductivity_posDef.uniformPosDefField_sqrt.memLp
    ((ae_restrict_mem b.geom.measurableSet_electromagnet).mono fun _ h ↦
      b.conductivitySqrt_apply_of_mem_electromagnet h) E
  rw [ContinuousLinearMap.ext_iff]; refine forall_congr' fun C ↦ ?_
  have hsplit_E := inner_conducting_eq_add b.geom
    (lpMulMatrixL b.conductivitySqrt_posDef.memLp E) (FiniteDissipationSpace.currentL b C)
  rw [hr_d, hr_em] at hsplit_E
  have hsplit_u := inner_conducting_eq_add b.geom
    (FiniteDissipationSpace.currentL b u) (FiniteDissipationSpace.currentL b C)
  have hform := (mqsFormOpL_apply b u C).trans (mqsForm_eq_add b u C)
  have h1 : ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp (rE E),
        rE (FiniteDissipationSpace.currentL b C)⟫_ℝ =
      ⟪rE (FiniteDissipationSpace.currentL b u), rE (FiniteDissipationSpace.currentL b C)⟫_ℝ -
        emInputL b ι C := by
    rw [eq_sub_of_add_eq hem'.symm, inner_sub_left]
    exact congrArg (_ - ·) (emInputL_apply_eq_inner_winding b ι C).symm
  have h2 : ⟪lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp (rD E),
        rD (FiniteDissipationSpace.currentL b C)⟫_ℝ =
      ⟪rD (FiniteDissipationSpace.currentL b u), rD (FiniteDissipationSpace.currentL b C)⟫_ℝ -
        diskInputL b vD C := by
    rw [eq_sub_of_add_eq hdisk'.symm, inner_sub_left]
    exact congrArg (_ - ·)
      ((lpMulMatrixL_symm_inner b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
        b.diskConductivity_posDef.sqrt_isSymm_ae vD _).trans (diskInputL_apply b vD C).symm)
  simp only [add_apply]; constructor <;> intro h <;> linarith

private lemma memLp_coupled_forcing {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    MemLp (coupledForcing b inp hδ magCont angMom) 2 (volume.restrict (Ioo 0 δ)) :=
  ((emInputL b).comp_memLp' (inp.coilCurrent_locL2 δ hδ)).add
    ((diskInputL b).comp_memLp' (memLp_diskVelocityCross_comp b hδ magCont angMom))

private lemma integrableOn_torque_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)))
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) :
    IntegrableOn (torqueIntegrand b hδ magCont magVal) (Ioo 0 δ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨c_T, hc_T, hbd⟩ := exists_torqueMap_bound b
  let gB : ℝ → MagneticEnergySpace b := fun τ ↦ magCont (Set.projIcc 0 δ hδ.le τ)
  have hgB : Continuous gB := magCont.continuous.comp continuous_projIcc
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgB.continuousOn
  have hJd := (diskCurrentObsL b).comp_memLp' (Lp.memLp magVal)
  refine ((hJd.integrable one_le_two).norm.const_mul (c_T * max MB 0)).mono'
    ((((torqueMap b).continuous.comp continuous_fst).clm_apply
      continuous_snd).comp_aestronglyMeasurable
      (hgB.aestronglyMeasurable.prodMk hJd.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [Real.norm_eq_abs]
  exact (hbd _ _).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hMB τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)) hc_T.le)
    (norm_nonneg _)

private lemma pointwise_disk_constraint {m : ℕ} (b : EddyCurrentBrake m)
    {j : L2On b.geom.disk} {e : L2On b.geom.conducting} {u₁ u₂ : FiniteDissipationSpace b}
    {B : MagneticEnergySpace b} {L : ℝ} (hJ : j = diskCurrentObsL b u₁)
    (hd : diskCurrentObsL b u₁ = lpMulMatrixL b.diskConductivity_posDef.memLp
      (lpRestrictL b.geom.disk_subset_conducting e + diskVelocityCrossL b L B))
    (hv : u₁ = u₂) (hc : FiniteDissipationSpace.fieldL b u₂ = B) :
    j = lpMulMatrixL b.diskConductivity_posDef.memLp
      (lpRestrictL b.geom.disk_subset_conducting e +
        diskVelocityCrossL b L (FiniteDissipationSpace.fieldL b u₁)) := by
  subst hv; rw [hJ, hd, hc]
private lemma pointwise_angMom_balance {m : ℕ} (b : EddyCurrentBrake m)
    {j : L2On b.geom.disk} {u₁ u₂ : FiniteDissipationSpace b}
    {B : MagneticEnergySpace b} {M : ℝ} (hJ : j = diskCurrentObsL b u₁) (hv : u₁ = u₂)
    (hc : FiniteDissipationSpace.fieldL b u₂ = B) :
    torqueMap b B (diskCurrentObsL b u₂) + M =
      torqueMap b (FiniteDissipationSpace.fieldL b u₁) j + M := by subst hv; rw [hJ, hc]

section WeakSolutionEquivTheorems
variable {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {δ : ℝ} {hδ : 0 < δ}
  {B₀ : MagneticEnergySpace b} {L₀ : ℝ}

private lemma weakSolution_value_ae_magCont (sol : WeakSolution b inp hδ B₀ L₀) :
    (fun τ ↦ FiniteDissipationSpace.fieldL b (EvolutionSpace.value sol.mag τ)) =ᵐ[
      volume.restrict (Ioo 0 δ)] fun τ ↦ sol.magCont (Set.projIcc 0 δ hδ.le τ) :=
  (EvolutionSpace.value_ae_eq_toContinuousMap hδ sol.mag).trans <| Eventually.of_forall fun τ ↦
    congrArg (fun g : C(Icc 0 δ, MagneticEnergySpace b) ↦ g (Set.projIcc 0 δ hδ.le τ))
      sol.magCont_def.symm

/-- Disk current density of any `WeakSolution` equals `reconstructDiskCurr`. -/
theorem weakSolution_diskCurr_eq_reconstruct (sol : WeakSolution b inp hδ B₀ L₀) :
    sol.diskCurr = reconstructDiskCurr b (EvolutionSpace.value sol.mag) := Lp.ext <| by
  filter_upwards [sol.disk_current_eq,
    reconstructDiskCurr_apply_ae b (EvolutionSpace.value sol.mag)] with _ h1 h2
  rw [h1, h2, diskCurrentObsL_apply]

/-- Electric field of any `WeakSolution` equals `reconstructElec`. -/
theorem weakSolution_elec_eq_reconstruct (sol : WeakSolution b inp hδ B₀ L₀) :
    sol.elec =
      reconstructElec b inp hδ (EvolutionSpace.value sol.mag) sol.magCont sol.angMom := by
  let gMag := sol.magCont
  apply Lp.ext
  filter_upwards [sol.em_constraint, sol.disk_current_eq, sol.disk_constraint,
    weakSolution_value_ae_magCont sol,
    reconstructElec_restrict_em_ae b inp hδ (EvolutionSpace.value sol.mag) gMag sol.angMom,
    reconstructElec_restrict_disk_ae b inp hδ (EvolutionSpace.value sol.mag) gMag sol.angMom]
    with t hem hjd hdisk hc hrec_em hrec_d
  refine sub_eq_zero.mp (eq_zero_of_restrict_disk_electromagnet b.geom ?_ ?_)
  · rw [map_sub, hrec_d]
    have hd := congrArg (lpMulMatrixL b.diskConductivity_posDef.memLp_inv)
      (show lpMulMatrixL b.diskConductivity_posDef.memLp
          (lpRestrictL b.geom.disk_subset_conducting (sol.elec t) +
            diskVelocityCrossL b (sol.angMom (Set.projIcc 0 δ hδ.le t))
              (gMag (Set.projIcc 0 δ hδ.le t))) =
        diskCurrentObsL b (EvolutionSpace.value sol.mag t) by
          rw [← hc, ← hdisk, hjd, diskCurrentObsL_apply])
    rw [lpMulMatrixL_inv_mul b.diskConductivity_posDef] at hd; rw [eq_sub_of_add_eq hd, sub_self]
  · rw [map_sub, hrec_em]
    have he := congrArg (lpMulMatrixL b.emConductivity_posDef.memLp_inv)
      (eq_sub_of_add_eq hem.symm)
    rw [lpMulMatrixL_inv_mul b.emConductivity_posDef] at he
    rw [he, ← emCurrentObsL_apply, sub_self]

private lemma weakSolution_voc_mag (sol : WeakSolution b inp hδ B₀ L₀) (t : Icc 0 δ) :
    FiniteDissipationSpace.gelfandEmbedL b (sol.magCont t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (coupledForcing b inp hδ sol.magCont sol.angMom τ) := by
  have heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      EvolutionSpace.timeDeriv sol.mag τ + mqsFormOpL b (EvolutionSpace.value sol.mag τ) =
        coupledForcing b inp hδ sol.magCont sol.angMom τ := by
    filter_upwards [sol.faraday_law, sol.em_constraint, sol.disk_current_eq, sol.disk_constraint,
      weakSolution_value_ae_magCont sol] with τ hfar hem hjd hdisk hc
    refine (pointwise_faraday_iff_mqsForm b _ (EvolutionSpace.value sol.mag τ) (sol.elec τ)
      (inp.coilCurrent τ) _ hem ?_).mp hfar
    rw [diskCurrentObsL_apply, ← hjd, hdisk, hc]
  exact (congrArg (fun g : C(Icc 0 δ, MagneticEnergySpace b) ↦
      FiniteDissipationSpace.gelfandEmbedL b (g t)) sol.magCont_def).trans
    (inhomogeneous_mqs_voc b hδ (memLp_coupled_forcing b inp hδ sol.magCont sol.angMom)
      heq sol.mag_init t)

private lemma weakSolution_voc_angMom (sol : WeakSolution b inp hδ B₀ L₀) (t : Icc 0 δ) :
    sol.angMom t =
      L₀ + (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueIntegrand b hδ sol.magCont (EvolutionSpace.value sol.mag) τ) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ := by
  rw [sol.angMom_eq_integral t, add_assoc, ← intervalIntegral.integral_add
    (intervalIntegrable_Ioo_mono (integrableOn_torque_comp b hδ
      (EvolutionSpace.value sol.mag) sol.magCont) le_rfl t.2.1 t.2.2)
    (intervalIntegrable_Ioo_mono (inp.externalTorque_locL1 δ hδ) le_rfl t.2.1 t.2.2)]
  congr 1
  rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo <| (ae_restrict_iff' measurableSet_Ioo).mp <|
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl) ?_
  filter_upwards [sol.angMom_balance, sol.disk_current_eq, weakSolution_value_ae_magCont sol]
    with _ hbal hjd hc
  rw [hbal, hc, hjd, ← diskCurrentObsL_apply]

/-- Forward direction of **Proposition `prop:weak_solution_voc_equivalence`** (`paper_weak.tex`,
lines 2427–2484). -/
def weakSolution_to_voc (sol : WeakSolution b inp hδ B₀ L₀) :
    CoupledVoCSolution b inp hδ B₀ L₀ where
  magVal := EvolutionSpace.value sol.mag
  magCont := sol.magCont
  mag_compat := weakSolution_value_ae_magCont sol
  angMom := sol.angMom
  voc_mag := weakSolution_voc_mag sol
  voc_angMom := weakSolution_voc_angMom sol

/-- Component equalities for `weakSolution_to_voc`. -/
theorem weakSolution_to_voc_components (sol : WeakSolution b inp hδ B₀ L₀) :
    (weakSolution_to_voc sol).magVal = EvolutionSpace.value sol.mag ∧
    (weakSolution_to_voc sol).magCont = sol.magCont ∧
    (weakSolution_to_voc sol).angMom = sol.angMom ∧
    sol.diskCurr = reconstructDiskCurr b (EvolutionSpace.value sol.mag) ∧
    sol.elec = reconstructElec b inp hδ (EvolutionSpace.value sol.mag) sol.magCont sol.angMom :=
  ⟨rfl, rfl, rfl, weakSolution_diskCurr_eq_reconstruct sol, weakSolution_elec_eq_reconstruct sol⟩

private lemma voc_to_weakSolution_exists (sol : CoupledVoCSolution b inp hδ B₀ L₀) :
    ∃ w : WeakSolution b inp hδ B₀ L₀,
      EvolutionSpace.value w.mag = sol.magVal ∧ w.magCont = sol.magCont ∧ w.angMom = sol.angMom ∧
      w.diskCurr = reconstructDiskCurr b sol.magVal ∧
      w.elec = reconstructElec b inp hδ sol.magVal sol.magCont sol.angMom := by
  have hf_mem := memLp_coupled_forcing b inp hδ sol.magCont sol.angMom
  obtain ⟨u, ⟨heq, hu₀⟩, _⟩ := existsUnique_inhomogeneous_mqs b hδ B₀ hf_mem
  let gU : C(Icc 0 δ, MagneticEnergySpace b) := EvolutionSpace.toContinuousMap hδ u
  have hgU : gU = sol.magCont := ContinuousMap.ext fun t ↦
    FiniteDissipationSpace.gelfandEmbedL_injective b
      ((inhomogeneous_mqs_voc b hδ hf_mem heq hu₀ t).trans (sol.voc_mag t).symm)
  have hu_val : EvolutionSpace.value u = sol.magVal := Lp.ext <| by
    filter_upwards [EvolutionSpace.value_ae_eq_toContinuousMap hδ u, sol.mag_compat] with τ h1 h2
    have h1' : FiniteDissipationSpace.fieldL b (EvolutionSpace.value u τ) =
        gU (Set.projIcc 0 δ hδ.le τ) := h1
    exact FiniteDissipationSpace.fieldL_injective b (by rw [h1', hgU, h2])
  let E := reconstructElec b inp hδ sol.magVal sol.magCont sol.angMom
  let Jd := reconstructDiskCurr b sol.magVal
  have hu_ae : (EvolutionSpace.value u : ℝ → FiniteDissipationSpace b) =ᵐ[
      volume.restrict (Ioo 0 δ)] sol.magVal := by rw [hu_val]
  have hem_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      emCurrentObsL b (EvolutionSpace.value u t) =
        lpMulMatrixL b.emConductivity_posDef.memLp
          (lpRestrictL b.geom.electromagnet_subset_conducting (E t)) +
        windingApplyL b (inp.coilCurrent t) := by
    filter_upwards [reconstructElec_restrict_em_ae b inp hδ sol.magVal sol.magCont sol.angMom,
      hu_ae] with _ hE hv
    rw [hv, hE, lpMulMatrixL_mul_inv b.emConductivity_posDef, sub_add_cancel]
  have hjd_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      Jd t = diskCurrentObsL b (EvolutionSpace.value u t) := by
    filter_upwards [reconstructDiskCurr_apply_ae b sol.magVal, hu_ae] with _ hJ hv; rw [hJ, hv]
  have hdisk_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      diskCurrentObsL b (EvolutionSpace.value u t) =
        lpMulMatrixL b.diskConductivity_posDef.memLp
          (lpRestrictL b.geom.disk_subset_conducting (E t) +
            diskVelocityCrossL b (sol.angMom (Set.projIcc 0 δ hδ.le t))
              (sol.magCont (Set.projIcc 0 δ hδ.le t))) := by
    filter_upwards [reconstructElec_restrict_disk_ae b inp hδ sol.magVal sol.magCont sol.angMom,
      hu_ae] with _ hE hv
    rw [hv, hE, sub_add_cancel, lpMulMatrixL_mul_inv b.diskConductivity_posDef]
  have hT_int := integrableOn_torque_comp b hδ sol.magVal sol.magCont
  have hM_int := inp.externalTorque_locL1 δ hδ
  let w : WeakSolution b inp hδ B₀ L₀ :=
    { mag := u, angMom := sol.angMom
      angMomDeriv := fun τ ↦ torqueIntegrand b hδ sol.magCont sol.magVal τ + inp.externalTorque τ
      angMomDeriv_integrable := hT_int.add hM_int
      angMom_eq_integral := fun t ↦ by
        rw [intervalIntegral.integral_add
            (intervalIntegrable_Ioo_mono hT_int le_rfl t.2.1 t.2.2)
            (intervalIntegrable_Ioo_mono hM_int le_rfl t.2.1 t.2.2),
          ← add_assoc, sol.voc_angMom t]
      elec := E, diskCurr := Jd, mag_init := hu₀
      faraday_law := by
        filter_upwards [heq, hem_ae, hdisk_ae] with t ht hem hd
        exact (pointwise_faraday_iff_mqsForm b _ _ (E t) (inp.coilCurrent t) _ hem hd).mpr ht
      em_constraint := hem_ae, disk_current_eq := hjd_ae
      disk_constraint := by
        filter_upwards [hjd_ae, hdisk_ae, sol.mag_compat, hu_ae] with _ hJ hd hc hv
        exact pointwise_disk_constraint b hJ hd hv hc
      angMom_balance := by
        filter_upwards [hjd_ae, sol.mag_compat, hu_ae] with _ hJ hc hv
        exact pointwise_angMom_balance b hJ hv hc }
  exact ⟨w, hu_val, (WeakSolution.magCont_def w).trans hgU, rfl, rfl, rfl⟩

/-- Converse direction of **Proposition `prop:weak_solution_voc_equivalence`** (`paper_weak.tex`,
lines 2485–2522). -/
def voc_to_weakSolution (sol : CoupledVoCSolution b inp hδ B₀ L₀) :
    WeakSolution b inp hδ B₀ L₀ := Classical.choose (voc_to_weakSolution_exists sol)
/-- Exact reconstruction component equalities for `voc_to_weakSolution`. -/
theorem voc_to_weakSolution_components (sol : CoupledVoCSolution b inp hδ B₀ L₀) :
    EvolutionSpace.value (voc_to_weakSolution sol).mag = sol.magVal ∧
    (voc_to_weakSolution sol).magCont = sol.magCont ∧
    (voc_to_weakSolution sol).angMom = sol.angMom ∧
    (voc_to_weakSolution sol).diskCurr = reconstructDiskCurr b sol.magVal ∧
    (voc_to_weakSolution sol).elec =
      reconstructElec b inp hδ sol.magVal sol.magCont sol.angMom :=
  Classical.choose_spec (voc_to_weakSolution_exists sol)
end WeakSolutionEquivTheorems

/-- **Proposition `prop:weak_solution_voc_equivalence`** (`paper_weak.tex`, lines 2427–2522):
a compatible pair `(B, L)` with reconstructed `(E, J_d)` yields a `WeakSolution` on `[0, δ]`
iff `(B, L)` satisfies the coupled variation-of-constants system `eq:coupled_voc_fixed_point`. -/
theorem weak_solution_voc_equivalence {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (L₀ : ℝ)
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)))
    (magCont : C(Icc 0 δ, MagneticEnergySpace b))
    (hcompat :
      (fun τ ↦ FiniteDissipationSpace.fieldL b (magVal τ)) =ᵐ[volume.restrict (Ioo 0 δ)]
        fun τ ↦ magCont (Set.projIcc 0 δ hδ.le τ))
    (angMom : C(Icc 0 δ, ℝ)) :
    (∃ w : WeakSolution b inp hδ B₀ L₀,
      EvolutionSpace.value w.mag = magVal ∧ w.magCont = magCont ∧ w.angMom = angMom ∧
      w.diskCurr = reconstructDiskCurr b magVal ∧
      w.elec = reconstructElec b inp hδ magVal magCont angMom) ↔
    ((∀ t : Icc 0 δ,
      FiniteDissipationSpace.gelfandEmbedL b (magCont t) =
        FiniteDissipationSpace.gelfandEmbedL b
          ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
        ∫ τ in (0 : ℝ)..(t : ℝ),
          (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
            (emInputL b (inp.coilCurrent τ) +
              diskInputL b (diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le τ))
                (magCont (Set.projIcc 0 δ hδ.le τ))))) ∧
    (∀ t : Icc 0 δ,
      angMom t =
        L₀ +
        (∫ τ in (0 : ℝ)..(t : ℝ),
          torqueMap b (magCont (Set.projIcc 0 δ hδ.le τ)) (diskCurrentObsL b (magVal τ))) +
        ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ)) := by
  constructor
  · rintro ⟨w, hval, hB, hL, -, -⟩
    let s := weakSolution_to_voc w
    have hsv : s.magVal = magVal := hval
    have hsB : s.magCont = magCont := hB
    have hsL : s.angMom = angMom := hL
    exact ⟨fun t ↦ by simpa only [hsB, hsL] using s.voc_mag t,
      fun t ↦ by simpa only [hsv, hsB, hsL] using s.voc_angMom t⟩
  · rintro ⟨hvocB, hvocL⟩
    exact voc_to_weakSolution_exists ⟨magVal, magCont, hcompat, angMom, hvocB, hvocL⟩
end WeakSolutionVoCEquivalence

/-! ### 4. Canonical MQS Response Operators and Basic Input--Output Estimates -/
section BasicInputOutputEstimates

/-- Continuous $C([0, \delta]; X_B)$ representative of an MQS `EvolutionSpace` element,
wrapping `EvolutionSpace.toContinuousMap` as a plain function. -/
def mqsCont {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ) :
    C(Icc 0 δ, MagneticEnergySpace b) := EvolutionSpace.toContinuousMap hδ u
/-- Definitional bridge `mqsCont b hδ u = EvolutionSpace.toContinuousMap hδ u`. -/
theorem mqsCont_def {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ) :
    mqsCont b hδ u = EvolutionSpace.toContinuousMap hδ u := by rfl

private lemma ev_toCont_sub_aux {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) (u₁ u₂ : EvolutionSpace ι 0 T) (g₁ g₂ : C(Icc 0 T, H))
    (h1 : (fun τ ↦ ι (EvolutionSpace.value u₁ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₁ (Set.projIcc 0 T hT.le τ))
    (h2 : (fun τ ↦ ι (EvolutionSpace.value u₂ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₂ (Set.projIcc 0 T hT.le τ)) :
    EvolutionSpace.toContinuousMap hT (u₁ - u₂) = g₁ - g₂ := by
  refine (EvolutionSpace.toContinuousMap_eq_iff hT (u₁ - u₂) (g₁ - g₂)).mpr ?_
  rw [EvolutionSpace.value_sub]
  filter_upwards [h1, h2, Lp.coeFn_sub (EvolutionSpace.value u₁) (EvolutionSpace.value u₂)]
    with _ ht1 ht2 hv
  rw [hv, Pi.sub_apply, map_sub, ht1, ht2, ContinuousMap.sub_apply]
private lemma memLp_zero_dual {m : ℕ} (b : EddyCurrentBrake m) (δ : ℝ) :
    MemLp (fun _ : ℝ ↦ (0 : StrongDual ℝ (FiniteDissipationSpace b))) 2
      (volume.restrict (Ioo 0 δ)) := MemLp.zero
private lemma comp_memLp_fun {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure ℝ} (L : U →L[ℝ] V) {v : ℝ → U}
    (hv : MemLp v 2 μ) : MemLp (fun τ ↦ L (v τ)) 2 μ := L.comp_memLp' hv

section ResponseOperators
variable {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)

/-- Homogeneous MQS solution $t \mapsto T(t) B_0$ in `EvolutionSpace` on $(0, \delta)$. -/
def homogeneousMQSSol (B₀ : MagneticEnergySpace b) :
    EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ :=
  Classical.choose (existsUnique_inhomogeneous_mqs b hδ B₀ (memLp_zero_dual b δ))
/-- `homogeneousMQSSol` satisfies $\dot B + \mathcal A B = 0$ a.e. on $(0, \delta)$. -/
theorem homogeneousMQSSol_eq (B₀ : MagneticEnergySpace b) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      EvolutionSpace.timeDeriv (homogeneousMQSSol b hδ B₀) τ +
        mqsFormOpL b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀) τ) = 0 :=
  (Classical.choose_spec (existsUnique_inhomogeneous_mqs b hδ B₀ (memLp_zero_dual b δ))).1.1
/-- Initial condition for `homogeneousMQSSol`. -/
theorem homogeneousMQSSol_init (B₀ : MagneticEnergySpace b) :
    EvolutionSpace.toContinuousMap hδ (homogeneousMQSSol b hδ B₀) ⟨0, left_mem_Icc.mpr hδ.le⟩ =
      B₀ :=
  (Classical.choose_spec (existsUnique_inhomogeneous_mqs b hδ B₀ (memLp_zero_dual b δ))).1.2
/-- Continuous representative of `homogeneousMQSSol`: $B(t) = T(t) B_0$. -/
theorem homogeneousMQSSol_toContinuousMap (B₀ : MagneticEnergySpace b) (t : Icc 0 δ) :
    EvolutionSpace.toContinuousMap hδ (homogeneousMQSSol b hδ B₀) t =
      (mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀ :=
  FiniteDissipationSpace.gelfandEmbedL_injective b <|
    (inhomogeneous_mqs_voc b hδ (memLp_zero_dual b δ)
      (homogeneousMQSSol_eq b hδ B₀) (homogeneousMQSSol_init b hδ B₀) t).trans
      (by simp only [map_zero, intervalIntegral.integral_zero, add_zero])

section ForcedHelpers
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (Bop : U →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b))

private def forcedMQSSol {v : ℝ → U} (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ :=
  Classical.choose (existsUnique_inhomogeneous_mqs b hδ 0 (comp_memLp_fun Bop hv))
private lemma forcedMQSSol_eq {v : ℝ → U} (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      EvolutionSpace.timeDeriv (forcedMQSSol b hδ Bop hv) τ +
        mqsFormOpL b (EvolutionSpace.value (forcedMQSSol b hδ Bop hv) τ) = Bop (v τ) :=
  (Classical.choose_spec (existsUnique_inhomogeneous_mqs b hδ 0 (comp_memLp_fun Bop hv))).1.1
private lemma forcedMQSSol_init {v : ℝ → U} (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    EvolutionSpace.toContinuousMap hδ (forcedMQSSol b hδ Bop hv)
      ⟨0, left_mem_Icc.mpr hδ.le⟩ = 0 :=
  (Classical.choose_spec (existsUnique_inhomogeneous_mqs b hδ 0 (comp_memLp_fun Bop hv))).1.2
private lemma forcedMQSSol_voc {v : ℝ → U} (hv : MemLp v 2 (volume.restrict (Ioo 0 δ)))
    (t : Icc 0 δ) :
    FiniteDissipationSpace.gelfandEmbedL b
        (EvolutionSpace.toContinuousMap hδ (forcedMQSSol b hδ Bop hv) t) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (Bop (v τ)) :=
  (inhomogeneous_mqs_voc b hδ (comp_memLp_fun Bop hv)
    (forcedMQSSol_eq b hδ Bop hv) (forcedMQSSol_init b hδ Bop hv) t).trans
    (by simp only [map_zero, zero_add])
private lemma forcedMQSSol_sub {v₁ v₂ : ℝ → U} (hv₁ : MemLp v₁ 2 (volume.restrict (Ioo 0 δ)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioo 0 δ))) :
    forcedMQSSol b hδ Bop hv₁ - forcedMQSSol b hδ Bop hv₂ =
      forcedMQSSol b hδ Bop (hv₁.sub hv₂) := by
  let u₁ := forcedMQSSol b hδ Bop hv₁; let u₂ := forcedMQSSol b hδ Bop hv₂
  have heq_sub : ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      EvolutionSpace.timeDeriv (u₁ - u₂) τ + mqsFormOpL b (EvolutionSpace.value (u₁ - u₂) τ) =
        Bop ((v₁ - v₂) τ) := by
    rw [EvolutionSpace.timeDeriv_sub, EvolutionSpace.value_sub]
    filter_upwards [forcedMQSSol_eq b hδ Bop hv₁, forcedMQSSol_eq b hδ Bop hv₂,
      Lp.coeFn_sub (EvolutionSpace.timeDeriv u₁) (EvolutionSpace.timeDeriv u₂),
      Lp.coeFn_sub (EvolutionSpace.value u₁) (EvolutionSpace.value u₂)] with τ h1 h2 hd hv
    rw [hd, hv, Pi.sub_apply, Pi.sub_apply, map_sub, Pi.sub_apply, map_sub, ← h1, ← h2]; abel
  have hu_sub : EvolutionSpace.toContinuousMap hδ (u₁ - u₂) ⟨0, left_mem_Icc.mpr hδ.le⟩ = 0 :=
    (congrArg (fun g : C(Icc 0 δ, MagneticEnergySpace b) ↦ g ⟨0, left_mem_Icc.mpr hδ.le⟩)
      (ev_toCont_sub_aux hδ u₁ u₂ (EvolutionSpace.toContinuousMap hδ u₁)
        (EvolutionSpace.toContinuousMap hδ u₂) (EvolutionSpace.value_ae_eq_toContinuousMap hδ u₁)
        (EvolutionSpace.value_ae_eq_toContinuousMap hδ u₂))).trans (by
        rw [ContinuousMap.sub_apply, forcedMQSSol_init b hδ Bop hv₁,
          forcedMQSSol_init b hδ Bop hv₂, sub_self])
  exact (Classical.choose_spec
    (existsUnique_inhomogeneous_mqs b hδ 0 (comp_memLp_fun Bop (hv₁.sub hv₂)))).2
    (u₁ - u₂) ⟨heq_sub, hu_sub⟩
end ForcedHelpers

/-- Zero-initial-data MQS response to a disk input $v \in L^2(0, \delta; Y_{\mathrm d})$. -/
def forcedDiskMQSSol {v : ℝ → L2On b.geom.disk} (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ := forcedMQSSol b hδ (diskInputL b) hv
/-- Evolution equation for `forcedDiskMQSSol`. -/
theorem forcedDiskMQSSol_eq {v : ℝ → L2On b.geom.disk}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      EvolutionSpace.timeDeriv (forcedDiskMQSSol b hδ hv) τ +
        mqsFormOpL b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv) τ) =
        diskInputL b (v τ) := forcedMQSSol_eq b hδ (diskInputL b) hv
/-- Zero initial condition for `forcedDiskMQSSol`. -/
theorem forcedDiskMQSSol_init {v : ℝ → L2On b.geom.disk}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    EvolutionSpace.toContinuousMap hδ (forcedDiskMQSSol b hδ hv) ⟨0, left_mem_Icc.mpr hδ.le⟩ =
      0 := forcedMQSSol_init b hδ (diskInputL b) hv
/-- Variation-of-constants representation of `forcedDiskMQSSol`. -/
theorem forcedDiskMQSSol_voc {v : ℝ → L2On b.geom.disk}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) (t : Icc 0 δ) :
    FiniteDissipationSpace.gelfandEmbedL b
        (EvolutionSpace.toContinuousMap hδ (forcedDiskMQSSol b hδ hv) t) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (diskInputL b (v τ)) := forcedMQSSol_voc b hδ (diskInputL b) hv t
/-- Linearity under subtraction for `forcedDiskMQSSol`. -/
theorem forcedDiskMQSSol_sub {v₁ v₂ : ℝ → L2On b.geom.disk}
    (hv₁ : MemLp v₁ 2 (volume.restrict (Ioo 0 δ)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioo 0 δ))) :
    forcedDiskMQSSol b hδ hv₁ - forcedDiskMQSSol b hδ hv₂ =
      forcedDiskMQSSol b hδ (hv₁.sub hv₂) := forcedMQSSol_sub b hδ (diskInputL b) hv₁ hv₂

/-- Zero-initial-data MQS response to a coil current $v \in L^2(0, \delta; \mathbb{R}^m)$. -/
def forcedEmMQSSol {v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ := forcedMQSSol b hδ (emInputL b) hv
/-- Evolution equation for `forcedEmMQSSol`. -/
theorem forcedEmMQSSol_eq {v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      EvolutionSpace.timeDeriv (forcedEmMQSSol b hδ hv) τ +
        mqsFormOpL b (EvolutionSpace.value (forcedEmMQSSol b hδ hv) τ) =
        emInputL b (v τ) := forcedMQSSol_eq b hδ (emInputL b) hv
/-- Zero initial condition for `forcedEmMQSSol`. -/
theorem forcedEmMQSSol_init {v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    EvolutionSpace.toContinuousMap hδ (forcedEmMQSSol b hδ hv) ⟨0, left_mem_Icc.mpr hδ.le⟩ = 0 :=
  forcedMQSSol_init b hδ (emInputL b) hv
/-- Variation-of-constants representation of `forcedEmMQSSol`. -/
theorem forcedEmMQSSol_voc {v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) (t : Icc 0 δ) :
    FiniteDissipationSpace.gelfandEmbedL b
        (EvolutionSpace.toContinuousMap hδ (forcedEmMQSSol b hδ hv) t) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (emInputL b (v τ)) := forcedMQSSol_voc b hδ (emInputL b) hv t
/-- Linearity under subtraction for `forcedEmMQSSol`. -/
theorem forcedEmMQSSol_sub {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hv₁ : MemLp v₁ 2 (volume.restrict (Ioo 0 δ)))
    (hv₂ : MemLp v₂ 2 (volume.restrict (Ioo 0 δ))) :
    forcedEmMQSSol b hδ hv₁ - forcedEmMQSSol b hδ hv₂ =
      forcedEmMQSSol b hδ (hv₁.sub hv₂) := forcedMQSSol_sub b hδ (emInputL b) hv₁ hv₂
end ResponseOperators

private lemma integrable_mqsForm_value {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ) :
    Integrable (fun τ ↦ mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ))
      (volume.restrict (Ioo 0 δ)) := by
  have hout := (FiniteDissipationSpace.outputL b).comp_memLp' (Lp.memLp (EvolutionSpace.value u))
  exact ((memLp_two_iff_integrable_sq_norm hout.aestronglyMeasurable).mp hout).congr
    (Eventually.of_forall fun _ ↦ (mqsForm_self_eq b _).symm)
private lemma diskCurr_norm_sq_le_of_form_bound {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (hδ : 0 < δ) {c_obs : ℝ} (hc_obs : 0 < c_obs)
    (hobs : ∀ C : FiniteDissipationSpace b,
      ‖diskCurrentObsL b C‖ ≤ c_obs * Real.sqrt (mqsForm b C C))
    (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ) :
    ‖reconstructDiskCurr b (EvolutionSpace.value u)‖ ^ 2 ≤
      c_obs ^ 2 * ∫ τ in (0 : ℝ)..δ,
        mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ) := by
  rw [lp_norm_sq_eq_integral, intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
    ((integrable_mqsForm_value b u).const_mul (c_obs ^ 2)) ?_
  filter_upwards [reconstructDiskCurr_apply_ae b (EvolutionSpace.value u)] with τ hτ
  rw [hτ]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_obs.le (Real.sqrt_nonneg _))).mpr
    (hobs (EvolutionSpace.value u τ))
  rwa [mul_pow, Real.sq_sqrt (mqsForm_self_nonneg b _)] at hsq
private lemma forced_energy_algebra {m : ℕ} (b : EddyCurrentBrake m) {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Bop : U →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b))
    {c_in c_obs : ℝ} (hc_in : 0 < c_in) (hc_obs : 0 < c_obs)
    (hin : ∀ (u : U) (C : FiniteDissipationSpace b),
      |Bop u C| ≤ c_in * ‖u‖ * Real.sqrt (mqsForm b C C))
    (hobs : ∀ C : FiniteDissipationSpace b,
      ‖diskCurrentObsL b C‖ ≤ c_obs * Real.sqrt (mqsForm b C C))
    {δ : ℝ} (hδ : 0 < δ) {v : ℝ → U} (hv : MemLp v 2 (volume.restrict (Ioo 0 δ)))
    (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ)
    (g : C(Icc 0 δ, MagneticEnergySpace b))
    (hE : ∀ t : Icc 0 δ, ‖g t‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..(t : ℝ),
        mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ) =
      2 * ∫ τ in (0 : ℝ)..(t : ℝ), Bop (v τ) (EvolutionSpace.value u τ)) :
    ‖g‖ + ‖reconstructDiskCurr b (EvolutionSpace.value u)‖ ≤
      (c_in * (1 + c_obs)) * ‖hv.toLp v‖ := by
  let F : ℝ → ℝ := fun τ ↦ mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ)
  have hform_int : Integrable F (volume.restrict (Ioo 0 δ)) := integrable_mqsForm_value b u
  have hv_sq_int : Integrable (fun τ ↦ ‖v τ‖ ^ 2) (volume.restrict (Ioo 0 δ)) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hpair_int := (comp_memLp_fun Bop hv).integrable_apply (Lp.memLp (EvolutionSpace.value u))
  have hcore (t : Icc 0 δ) :
      ‖g t‖ ^ 2 + (∫ τ in (0 : ℝ)..(t : ℝ), F τ) ≤ c_in ^ 2 * ‖hv.toLp v‖ ^ 2 := by
    have hEt := hE t
    have hsub : volume.restrict (Ioo (0 : ℝ) t.1) ≤ volume.restrict (Ioo 0 δ) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl
    have hyoung : 2 * ∫ τ in (0 : ℝ)..(t : ℝ), Bop (v τ) (EvolutionSpace.value u τ) ≤
        (∫ τ in (0 : ℝ)..(t : ℝ), F τ) + c_in ^ 2 * ∫ τ in (0 : ℝ)..(t : ℝ), ‖v τ‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
        intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (hform_int.mono_measure hsub)
          ((hv_sq_int.mono_measure hsub).const_mul _)]
      refine integral_mono_ae ((hpair_int.mono_measure hsub).const_mul 2)
        ((hform_int.mono_measure hsub).add ((hv_sq_int.mono_measure hsub).const_mul _))
        (Eventually.of_forall fun τ ↦ ?_)
      have h1 := (le_abs_self _).trans (hin (v τ) (EvolutionSpace.value u τ))
      have hsq := Real.sq_sqrt (mqsForm_self_nonneg b (EvolutionSpace.value u τ))
      nlinarith [sq_nonneg (Real.sqrt (F τ) - c_in * ‖v τ‖)]
    have hv_le : ∫ τ in (0 : ℝ)..(t : ℝ), ‖v τ‖ ^ 2 ≤ ‖hv.toLp v‖ ^ 2 := by
      rw [memLp_toLp_norm_sq_eq_integral hv, intervalIntegral.integral_of_le t.2.1,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hv_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
    nlinarith [sq_nonneg c_in]
  have hC : ‖g‖ ≤ c_in * ‖hv.toLp v‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg hc_in.le (norm_nonneg _))).mpr fun t ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_in.le (norm_nonneg _))).mp <| by
        have h0 := intervalIntegral.integral_nonneg (μ := volume) t.2.1 fun τ _ ↦
          mqsForm_self_nonneg b (EvolutionSpace.value u τ)
        rw [mul_pow]; linarith [hcore t]
  have hJ : ‖reconstructDiskCurr b (EvolutionSpace.value u)‖ ≤ c_obs * c_in * ‖hv.toLp v‖ := by
    let hδ' : Icc 0 δ := ⟨δ, right_mem_Icc.mpr hδ.le⟩
    have hδ_bound : ∫ τ in (0 : ℝ)..δ,
        mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ) ≤
        c_in ^ 2 * ‖hv.toLp v‖ ^ 2 := by
      have hc0 := hcore hδ'
      dsimp only [F] at hc0
      linarith [sq_nonneg ‖g hδ'‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <|
      (diskCurr_norm_sq_le_of_form_bound b hδ hc_obs hobs u).trans <|
      (mul_le_mul_of_nonneg_left hδ_bound (sq_nonneg c_obs)).trans_eq (by ring)
  linarith

/-- $L^2(0, \delta)$ norm bound by $\sqrt{\delta}$ times the $L^\infty(0, \delta)$ norm. -/
theorem lp_norm_le_sqrt_mul_linfty {U : Type*} [NormedAddCommGroup U] {δ : ℝ} (hδ : 0 < δ)
    {v : ℝ → U} (hv_inf : MemLp v ∞ (volume.restrict (Ioo 0 δ)))
    (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    ‖hv2.toLp v‖ ≤ Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [memLp_toLp_norm_sq_eq_integral hv2, mul_pow, Real.sq_sqrt hδ.le]
  have hae : ∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
      ‖v τ‖ ^ 2 ≤ (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal ^ 2 := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume.restrict (Ioo 0 δ))] with τ hτ
    have hτ' : ‖v τ‖ₑ ≤ eLpNorm v ∞ (volume.restrict (Ioo 0 δ)) := by
      rw [eLpNorm_exponent_top hv_inf.aestronglyMeasurable]; exact hτ
    exact (sq_le_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mpr <| by
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hv_inf.eLpNorm_lt_top.ne hτ'
  exact (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hv2.aestronglyMeasurable).mp hv2)
    (integrable_const _) hae).trans_eq <| by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hδ.le]
private lemma mul_lp_le_mul_sqrt_linfty {U : Type*} [NormedAddCommGroup U] {c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 < δ) {v : ℝ → U} (hv_inf : MemLp v ∞ (volume.restrict (Ioo 0 δ)))
    (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
    c * ‖hv2.toLp v‖ ≤ c * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal := by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lp_norm_le_sqrt_mul_linfty hδ hv_inf hv2) hc
private lemma homogeneous_energy_algebra {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (B₀ : MagneticEnergySpace b) {c_obs : ℝ} (hc_obs : 0 < c_obs)
    (hobs : ∀ C : FiniteDissipationSpace b,
      ‖diskCurrentObsL b C‖ ≤ c_obs * Real.sqrt (mqsForm b C C))
    (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ)
    (g : C(Icc 0 δ, MagneticEnergySpace b))
    (hE : ∀ t : Icc 0 δ, ‖g t‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..(t : ℝ),
        mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ) = ‖B₀‖ ^ 2) :
    ‖g‖ ≤ ‖B₀‖ ∧ ‖reconstructDiskCurr b (EvolutionSpace.value u)‖ ≤ c_obs * ‖B₀‖ := by
  refine ⟨(ContinuousMap.norm_le _ (norm_nonneg B₀)).mpr fun t ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have h0 := intervalIntegral.integral_nonneg (μ := volume) t.2.1 fun τ _ ↦
          mqsForm_self_nonneg b (EvolutionSpace.value u τ)
        linarith [hE t],
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_obs.le (norm_nonneg _))).mp <| by
      have h0 := intervalIntegral.integral_nonneg (μ := volume) hδ.le fun τ _ ↦
        mqsForm_self_nonneg b (EvolutionSpace.value u τ)
      let hδ' : Icc 0 δ := ⟨δ, right_mem_Icc.mpr hδ.le⟩
      rw [mul_pow]
      exact (diskCurr_norm_sq_le_of_form_bound b hδ hc_obs hobs u).trans <|
        mul_le_mul_of_nonneg_left (by linarith [hE hδ', h0, sq_nonneg ‖g hδ'‖]) (sq_nonneg _)⟩

/-- Homogeneous part of **Lemma `lem:basic_input_output_estimates`** (`paper_weak.tex`,
lines 2536–2545) with a horizon-independent constant $c > 0$. -/
theorem homogeneous_diskCurrent_estimate {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b),
      ‖EvolutionSpace.toContinuousMap hδ (homogeneousMQSSol b hδ B₀)‖ ≤ ‖B₀‖ ∧
      ‖reconstructDiskCurr b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀))‖ ≤ c * ‖B₀‖ := by
  obtain ⟨c_obs, hc_obs, hobs⟩ := exists_diskCurrentObsL_form_bound b
  refine ⟨c_obs, hc_obs, fun {δ} hδ B₀ ↦
    homogeneous_energy_algebra b hδ B₀ hc_obs hobs (homogeneousMQSSol b hδ B₀)
      (EvolutionSpace.toContinuousMap hδ (homogeneousMQSSol b hδ B₀)) fun t ↦
      (inhomogeneous_mqs_energy_identity b hδ (memLp_zero_dual b δ)
        (homogeneousMQSSol_eq b hδ B₀) (homogeneousMQSSol_init b hδ B₀) t).trans
        (by simp only [zero_apply, intervalIntegral.integral_zero, mul_zero, add_zero])⟩

private lemma forced_channel_energy_bound {m : ℕ} (b : EddyCurrentBrake m) {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Bop : U →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b))
    (hBop : ∃ c > 0, ∀ (u : U) (C : FiniteDissipationSpace b),
      |Bop u C| ≤ c * ‖u‖ * Real.sqrt (mqsForm b C C)) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → U) (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖mqsCont b hδ (forcedMQSSol b hδ Bop hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedMQSSol b hδ Bop hv))‖ ≤
        c * ‖hv.toLp v‖ := by
  obtain ⟨c_obs, hc_obs, hobs⟩ := exists_diskCurrentObsL_form_bound b
  obtain ⟨c_in, hc_in, hin⟩ := hBop
  refine ⟨c_in * (1 + c_obs), by positivity, fun {δ} hδ v hv ↦
    forced_energy_algebra b Bop hc_in hc_obs hin hobs hδ hv (forcedMQSSol b hδ Bop hv)
      (mqsCont b hδ (forcedMQSSol b hδ Bop hv)) fun t ↦
      (inhomogeneous_mqs_energy_identity b hδ (comp_memLp_fun Bop hv)
        (forcedMQSSol_eq b hδ Bop hv) (forcedMQSSol_init b hδ Bop hv) t).trans
        (by rw [norm_zero, zero_pow two_ne_zero, zero_add])⟩

/-- Horizon-independent $L^2$ input--output estimate for the disk channel. -/
theorem forced_disk_l2_estimate {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → L2On b.geom.disk)
      (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖EvolutionSpace.toContinuousMap hδ (forcedDiskMQSSol b hδ hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv))‖ ≤
        c * ‖hv.toLp v‖ :=
  forced_channel_energy_bound b (diskInputL b) (exists_diskInputL_form_bound b)
/-- Horizon-independent $L^2$ input--output estimate for the electromagnet channel. -/
theorem forced_em_l2_estimate {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → EuclideanSpace ℝ (Fin m))
      (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖EvolutionSpace.toContinuousMap hδ (forcedEmMQSSol b hδ hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv))‖ ≤
        c * ‖hv.toLp v‖ :=
  forced_channel_energy_bound b (emInputL b) (exists_emInputL_mqsForm_bound b)
/-- Forced $L^2$ input--output part of **Lemma `lem:basic_input_output_estimates`**
(`paper_weak.tex`, lines 2546–2569) with a uniform constant across both channels (`mqsCont`). -/
theorem forced_input_output_estimates {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0,
      (∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → L2On b.geom.disk)
        (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
        ‖mqsCont b hδ (forcedDiskMQSSol b hδ hv)‖ +
          ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv))‖ ≤
          c * ‖hv.toLp v‖) ∧
      (∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → EuclideanSpace ℝ (Fin m))
        (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
        ‖mqsCont b hδ (forcedEmMQSSol b hδ hv)‖ +
          ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv))‖ ≤
          c * ‖hv.toLp v‖) := by
  obtain ⟨c₁, hc₁, h1⟩ :=
    forced_channel_energy_bound b (diskInputL b) (exists_diskInputL_form_bound b)
  obtain ⟨c₂, _, h2⟩ :=
    forced_channel_energy_bound b (emInputL b) (exists_emInputL_mqsForm_bound b)
  exact ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _),
    fun hδ v hv ↦ (h1 hδ v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun hδ v hv ↦ (h2 hδ v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
/-- Horizon-independent $L^\infty$ input--output estimate for the disk channel. -/
theorem forced_disk_linfty_estimate {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → L2On b.geom.disk),
      MemLp v ∞ (volume.restrict (Ioo 0 δ)) →
      ∀ (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖EvolutionSpace.toContinuousMap hδ (forcedDiskMQSSol b hδ hv2)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv2))‖ ≤
        c * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal := by
  obtain ⟨c, hc, h⟩ := forced_channel_energy_bound b (diskInputL b) (exists_diskInputL_form_bound b)
  exact ⟨c, hc, fun hδ _ hv_inf hv2 ↦ (h hδ _ hv2).trans
    (mul_lp_le_mul_sqrt_linfty hc.le hδ hv_inf hv2)⟩
/-- Horizon-independent $L^\infty$ input--output estimate for the electromagnet channel. -/
theorem forced_em_linfty_estimate {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ) (v : ℝ → EuclideanSpace ℝ (Fin m)),
      MemLp v ∞ (volume.restrict (Ioo 0 δ)) →
      ∀ (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖EvolutionSpace.toContinuousMap hδ (forcedEmMQSSol b hδ hv2)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv2))‖ ≤
        c * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal := by
  obtain ⟨c, hc, h⟩ := forced_channel_energy_bound b (emInputL b) (exists_emInputL_mqsForm_bound b)
  exact ⟨c, hc, fun hδ _ hv_inf hv2 ↦ (h hδ _ hv2).trans
    (mul_lp_le_mul_sqrt_linfty hc.le hδ hv_inf hv2)⟩

/-- **Lemma `lem:basic_input_output_estimates`** (`paper_weak.tex`, lines 2525–2682): unified
horizon-independent homogeneous, $L^2$-forced, and $L^\infty$-forced input--output estimates
stated via `mqsCont` (equals `EvolutionSpace.toContinuousMap` by `mqsCont_def`). -/
theorem basic_input_output_estimates {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c > 0, ∀ {δ : ℝ} (hδ : 0 < δ),
      (∀ B₀ : MagneticEnergySpace b,
        ‖mqsCont b hδ (homogeneousMQSSol b hδ B₀)‖ ≤ ‖B₀‖ ∧
        ‖reconstructDiskCurr b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀))‖ ≤ c * ‖B₀‖) ∧
      (∀ (v : ℝ → L2On b.geom.disk) (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
        ‖mqsCont b hδ (forcedDiskMQSSol b hδ hv)‖ +
          ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv))‖ ≤
          c * ‖hv.toLp v‖) ∧
      (∀ (v : ℝ → EuclideanSpace ℝ (Fin m)) (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
        ‖mqsCont b hδ (forcedEmMQSSol b hδ hv)‖ +
          ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv))‖ ≤
          c * ‖hv.toLp v‖) ∧
      (∀ (v : ℝ → L2On b.geom.disk), MemLp v ∞ (volume.restrict (Ioo 0 δ)) →
        ∀ (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))),
        ‖mqsCont b hδ (forcedDiskMQSSol b hδ hv2)‖ +
          ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv2))‖ ≤
          c * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal) ∧
      (∀ (v : ℝ → EuclideanSpace ℝ (Fin m)), MemLp v ∞ (volume.restrict (Ioo 0 δ)) →
        ∀ (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))),
        ‖mqsCont b hδ (forcedEmMQSSol b hδ hv2)‖ +
          ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv2))‖ ≤
          c * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal) := by
  obtain ⟨c₁, hc₁, hhom⟩ := homogeneous_diskCurrent_estimate b
  obtain ⟨c₂, _, hdisk, hem⟩ := forced_input_output_estimates b
  let c := max c₁ c₂; have hc : 0 < c := lt_of_lt_of_le hc₁ (le_max_left c₁ c₂)
  have hL2d {δ : ℝ} (hδ : 0 < δ) (v : ℝ → L2On b.geom.disk)
      (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
      ‖mqsCont b hδ (forcedDiskMQSSol b hδ hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv))‖ ≤
        c * ‖hv.toLp v‖ :=
    (hdisk hδ v hv).trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (norm_nonneg _))
  have hL2e {δ : ℝ} (hδ : 0 < δ) (v : ℝ → EuclideanSpace ℝ (Fin m))
      (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))) :
      ‖mqsCont b hδ (forcedEmMQSSol b hδ hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv))‖ ≤
        c * ‖hv.toLp v‖ :=
    (hem hδ v hv).trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (norm_nonneg _))
  exact ⟨c, hc, fun hδ ↦ ⟨fun B₀ ↦ ⟨(hhom hδ B₀).1, (hhom hδ B₀).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (norm_nonneg _))⟩,
    hL2d hδ, hL2e hδ,
    fun v hv_inf hv2 ↦ (hL2d hδ v hv2).trans (mul_lp_le_mul_sqrt_linfty hc.le hδ hv_inf hv2),
    fun v hv_inf hv2 ↦ (hL2e hδ v hv2).trans (mul_lp_le_mul_sqrt_linfty hc.le hδ hv_inf hv2)⟩⟩
end BasicInputOutputEstimates

end Papers.arxiv_2608_05606
end
