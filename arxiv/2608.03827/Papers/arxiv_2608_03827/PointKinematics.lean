module

/- Source paper attribution (adapted work):
Title: Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective
of Classical Mechanics and Mathematics
Authors: Robledo Maks Miranda Sette (Roblêdo Mak's Miranda Sette)
Source: arXiv:2608.03827, https://arxiv.org/abs/2608.03827
Copyright: Copyright (c) 2026 Robledo Maks Miranda Sette
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Point-Particle Teleportation Kinematics and Momentum Compatibility

This module formalizes Section 2, Definitions 3.1–3.2, Remark 3.3, Definition 3.6, Corollary 3.7,
and Remark 3.9 of Roblêdo Mak's Miranda Sette's paper *Mechanical Implications of the Teleportation
of Rigid Extended Bodies from the Perspective of Classical Mechanics and Mathematics*
(`arXiv:2608.03827`).

## Main declarations

- `Papers.arxiv_2608_03827.linearMomentum`, `Papers.arxiv_2608_03827.kineticEnergy`,
  `Papers.arxiv_2608_03827.intervalIntegral_force_eq_sub_linearMomentum`: linear momentum, kinetic
  energy, and the impulse–momentum theorem for smooth motion.
- `Papers.arxiv_2608_03827.avgForce`, `Papers.arxiv_2608_03827.smul_avgForce_eq_impulse`,
  `Papers.arxiv_2608_03827.tendsto_norm_avgForce_atTop`: impulsive interaction average-force
  divergence as `Δt → 0⁺`.
- `Papers.arxiv_2608_03827.IsTeleportationTrajectory`, `Papers.arxiv_2608_03827.leftPosLim`,
  `Papers.arxiv_2608_03827.rightPosLim`, `Papers.arxiv_2608_03827.leftVelLim`,
  `Papers.arxiv_2608_03827.rightVelLim`, `Papers.arxiv_2608_03827.posJump`,
  `Papers.arxiv_2608_03827.velJump`, `Papers.arxiv_2608_03827.TeleportsAt`,
  `Papers.arxiv_2608_03827.IsMomentumCompatible`: punctured-interval `C²` trajectories with finite
  one-sided position and velocity limits, teleportation displacement, and momentum compatibility.
- `Papers.arxiv_2608_03827.isTeleportationTrajectory_of_branches`: two-branch trajectory
  constructor.
- `Papers.arxiv_2608_03827.contDiffOn_one_update_of_posJump_eq_zero_of_velJump_eq_zero`,
  `Papers.arxiv_2608_03827.exists_c1_not_c2_of_posJump_eq_zero_of_velJump_eq_zero`: recovery of
  `C¹` ordinary motion when both position and velocity jumps vanish (plus `C²` non-recovery
  witness).
- `Papers.arxiv_2608_03827.impulse_eq_zero_iff_isMomentumCompatible`,
  `Papers.arxiv_2608_03827.kineticEnergy_reversal_eq`: momentum compatibility and energy
  preservation under velocity reversal.

## Source correspondence

Anchored to `Teleportation_RBEF.tex`:
- `\label{sec:background}`, `\label{subsec:impulsive}` (Section 2): `linearMomentum`,
  `kineticEnergy`, `intervalIntegral_force_eq_sub_linearMomentum`, `avgForce`,
  `smul_avgForce_eq_impulse`, `tendsto_norm_avgForce_atTop`.
- `\label{sec:model}`, `\label{def:teleport}` (Section 3):
  `IsTeleportationTrajectory`, `leftPosLim`, `rightPosLim`, `leftVelLim`, `rightVelLim`,
  `posJump`, `velJump`, `TeleportsAt`, `isTeleportationTrajectory_of_branches`,
  `contDiffOn_one_update_of_posJump_eq_zero_of_velJump_eq_zero`,
  `exists_c1_not_c2_of_posJump_eq_zero_of_velJump_eq_zero`.
- `\label{def:admissible}`, `\label{rem:energy}`:
  `IsMomentumCompatible`, `impulse_eq_zero_iff_isMomentumCompatible`,
  `kineticEnergy_reversal_eq`.

## Formalization Notes

None in the declarations of this module; see `Papers/arxiv_2608_03827/ImpulseMeasure.lean` and
`README.md#formalization-notes` for Theorem `\label{thm:impulse}`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2608_03827

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Classical Mechanics and Impulsive Interactions (Section 2) -/

/-- Linear momentum `p = m v` of a particle of mass `m` and velocity `v : ℝ³`. -/
def linearMomentum (m : ℝ) (v : ℝ³) : ℝ³ := m • v

/-- Definitional unfolding of `linearMomentum`. -/
theorem linearMomentum_def (m : ℝ) (v : ℝ³) : linearMomentum m v = m • v := rfl

@[simp, grind =]
theorem linearMomentum_zero_vel (m : ℝ) : linearMomentum m 0 = 0 := by simp [linearMomentum]

@[simp, grind =]
theorem linearMomentum_sub (m : ℝ) (v₁ v₂ : ℝ³) :
    linearMomentum m v₁ - linearMomentum m v₂ = linearMomentum m (v₁ - v₂) := by
  simp [linearMomentum, smul_sub]

/-- Kinetic energy `E_k = (1/2) m ‖v‖²` of a particle of mass `m` and velocity `v : ℝ³`. -/
def kineticEnergy (m : ℝ) (v : ℝ³) : ℝ := (1 / 2 : ℝ) * m * ‖v‖ ^ 2

/-- Definitional unfolding of `kineticEnergy`. -/
theorem kineticEnergy_def (m : ℝ) (v : ℝ³) :
    kineticEnergy m v = (1 / 2 : ℝ) * m * ‖v‖ ^ 2 := rfl

@[simp, grind =]
theorem kineticEnergy_neg_vel (m : ℝ) (v : ℝ³) : kineticEnergy m (-v) = kineticEnergy m v := by
  simp [kineticEnergy]

/-- Impulse–momentum theorem: integrating `F(t) = m a(t)` over
`[t₁, t₂]` recovers `p(t₂) - p(t₁)`. -/
theorem intervalIntegral_force_eq_sub_linearMomentum {v a : ℝ → ℝ³} {t₁ t₂ m : ℝ}
    (hv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt v (a t) t)
    (ha : ContinuousOn a (Set.uIcc t₁ t₂)) :
    ∫ t in t₁..t₂, m • a t = linearMomentum m (v t₂) - linearMomentum m (v t₁) := by
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun s ↦ linearMomentum m (v s)) (m • a t) t :=
    fun t ht ↦ (hv t ht).const_smul m
  have hint : IntervalIntegrable (fun t ↦ m • a t) volume t₁ t₂ :=
    (ha.const_smul m).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Average force `F_avg = (m / Δt) Δv` required to impart velocity jump `Δv` over duration `Δt`. -/
def avgForce (m : ℝ) (Δv : ℝ³) (Δt : ℝ) : ℝ³ := (m / Δt) • Δv

/-- Definitional unfolding of `avgForce`. -/
theorem avgForce_def (m : ℝ) (Δv : ℝ³) (Δt : ℝ) : avgForce m Δv Δt = (m / Δt) • Δv := rfl

/-- Over any nonzero duration `Δt`, `Δt • F_avg = m • Δv`. -/
theorem smul_avgForce_eq_impulse {m : ℝ} {Δv : ℝ³} {Δt : ℝ} (hΔt : Δt ≠ 0) :
    Δt • avgForce m Δv Δt = m • Δv := by
  rw [avgForce_def, smul_smul, mul_div_cancel₀ _ hΔt]

/-- As `Δt → 0⁺` with fixed `m > 0` and `Δv ≠ 0`, `‖F_avg‖ → ∞`. -/
theorem tendsto_norm_avgForce_atTop {m : ℝ} {Δv : ℝ³} (hm : 0 < m) (hΔv : Δv ≠ 0) :
    Tendsto (fun Δt ↦ ‖avgForce m Δv Δt‖) (𝓝[>] 0) atTop := by
  have hpos : 0 < m * ‖Δv‖ := mul_pos hm (norm_pos_iff.mpr hΔv)
  have heq : (fun Δt ↦ ‖avgForce m Δv Δt‖) =ᶠ[𝓝[>] 0] fun Δt ↦ (m * ‖Δv‖) * Δt⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
    rw [avgForce_def, norm_smul, Real.norm_of_nonneg (div_nonneg hm.le hΔt.le), div_eq_mul_inv,
      mul_assoc, mul_comm Δt⁻¹ ‖Δv‖, ← mul_assoc]
  refine (Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero).congr' heq.symm

/-! ### Trajectories with a Teleportation Instant (Definitions 3.1–3.2, 3.6) -/

/-- A trajectory with teleportation instant `t₀` on a nonempty open interval `I ⊂ ℝ`: `γ` is
`C²` on `I \ {t₀}` with finite one-sided position and velocity
limits at `t₀`. -/
def IsTeleportationTrajectory (I : Set ℝ) (t₀ : ℝ) (γ : ℝ → ℝ³) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ t₀ ∈ I ∧ ContDiffOn ℝ 2 γ (I \ {t₀}) ∧
    (∃ P_left, Tendsto γ (𝓝[<] t₀) (𝓝 P_left)) ∧
    (∃ P_right, Tendsto γ (𝓝[>] t₀) (𝓝 P_right)) ∧
    (∃ v_left, Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 v_left)) ∧
    (∃ v_right, Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 v_right))

/-- Definitional unfolding of `IsTeleportationTrajectory`. -/
theorem isTeleportationTrajectory_def (I : Set ℝ) (t₀ : ℝ) (γ : ℝ → ℝ³) :
    IsTeleportationTrajectory I t₀ γ =
      (IsOpen I ∧ I.OrdConnected ∧ t₀ ∈ I ∧ ContDiffOn ℝ 2 γ (I \ {t₀}) ∧
        (∃ P_left, Tendsto γ (𝓝[<] t₀) (𝓝 P_left)) ∧
        (∃ P_right, Tendsto γ (𝓝[>] t₀) (𝓝 P_right)) ∧
        (∃ v_left, Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 v_left)) ∧
        (∃ v_right, Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 v_right))) := rfl

/-- Left one-sided position limit `P₋ = lim_{t → t₀⁻} γ(t)`. -/
def leftPosLim (γ : ℝ → ℝ³) (t₀ : ℝ) : ℝ³ := Filter.limUnder (𝓝[<] t₀) γ

/-- Right one-sided position limit `P₊ = lim_{t → t₀⁺} γ(t)`. -/
def rightPosLim (γ : ℝ → ℝ³) (t₀ : ℝ) : ℝ³ := Filter.limUnder (𝓝[>] t₀) γ

/-- Left one-sided velocity limit `v₋ = lim_{t → t₀⁻} deriv γ(t)`. -/
def leftVelLim (γ : ℝ → ℝ³) (t₀ : ℝ) : ℝ³ := Filter.limUnder (𝓝[<] t₀) (deriv γ)

/-- Right one-sided velocity limit `v₊ = lim_{t → t₀⁺} deriv γ(t)`. -/
def rightVelLim (γ : ℝ → ℝ³) (t₀ : ℝ) : ℝ³ := Filter.limUnder (𝓝[>] t₀) (deriv γ)

theorem leftPosLim_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    leftPosLim γ t₀ = Filter.limUnder (𝓝[<] t₀) γ := rfl

theorem rightPosLim_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    rightPosLim γ t₀ = Filter.limUnder (𝓝[>] t₀) γ := rfl

theorem leftVelLim_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    leftVelLim γ t₀ = Filter.limUnder (𝓝[<] t₀) (deriv γ) := rfl

theorem rightVelLim_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    rightVelLim γ t₀ = Filter.limUnder (𝓝[>] t₀) (deriv γ) := rfl

theorem leftPosLim_eq_of_tendsto {γ : ℝ → ℝ³} {t₀ : ℝ} {P_left : ℝ³}
    (h : Tendsto γ (𝓝[<] t₀) (𝓝 P_left)) : leftPosLim γ t₀ = P_left :=
  h.limUnder_eq

theorem rightPosLim_eq_of_tendsto {γ : ℝ → ℝ³} {t₀ : ℝ} {P_right : ℝ³}
    (h : Tendsto γ (𝓝[>] t₀) (𝓝 P_right)) : rightPosLim γ t₀ = P_right :=
  h.limUnder_eq

theorem leftVelLim_eq_of_tendsto {γ : ℝ → ℝ³} {t₀ : ℝ} {v_left : ℝ³}
    (h : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 v_left)) : leftVelLim γ t₀ = v_left :=
  h.limUnder_eq

theorem rightVelLim_eq_of_tendsto {γ : ℝ → ℝ³} {t₀ : ℝ} {v_right : ℝ³}
    (h : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 v_right)) : rightVelLim γ t₀ = v_right :=
  h.limUnder_eq

theorem tendsto_leftPosLim {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) :
    Tendsto γ (𝓝[<] t₀) (𝓝 (leftPosLim γ t₀)) := by
  obtain ⟨P_left, hP⟩ := hγ.2.2.2.2.1
  rwa [leftPosLim_eq_of_tendsto hP]

theorem tendsto_rightPosLim {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) :
    Tendsto γ (𝓝[>] t₀) (𝓝 (rightPosLim γ t₀)) := by
  obtain ⟨P_right, hP⟩ := hγ.2.2.2.2.2.1
  rwa [rightPosLim_eq_of_tendsto hP]

theorem tendsto_leftVelLim {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) :
    Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 (leftVelLim γ t₀)) := by
  obtain ⟨v_left, hv⟩ := hγ.2.2.2.2.2.2.1
  rwa [leftVelLim_eq_of_tendsto hv]

theorem tendsto_rightVelLim {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) :
    Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 (rightVelLim γ t₀)) := by
  obtain ⟨v_right, hv⟩ := hγ.2.2.2.2.2.2.2
  rwa [rightVelLim_eq_of_tendsto hv]

/-- Teleportation position displacement `Δ = P₊ - P₋`. -/
def posJump (γ : ℝ → ℝ³) (t₀ : ℝ) : ℝ³ := rightPosLim γ t₀ - leftPosLim γ t₀

/-- Velocity jump `Δv = v₊ - v₋` at `t₀`. -/
def velJump (γ : ℝ → ℝ³) (t₀ : ℝ) : ℝ³ := rightVelLim γ t₀ - leftVelLim γ t₀

theorem posJump_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    posJump γ t₀ = rightPosLim γ t₀ - leftPosLim γ t₀ := rfl

theorem velJump_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    velJump γ t₀ = rightVelLim γ t₀ - leftVelLim γ t₀ := rfl

/-- The particle teleports at `t₀` if `γ` is a teleportation trajectory with `P₊ ≠ P₋`. -/
def TeleportsAt (I : Set ℝ) (t₀ : ℝ) (γ : ℝ → ℝ³) : Prop :=
  IsTeleportationTrajectory I t₀ γ ∧ rightPosLim γ t₀ ≠ leftPosLim γ t₀

theorem teleportsAt_def (I : Set ℝ) (t₀ : ℝ) (γ : ℝ → ℝ³) :
    TeleportsAt I t₀ γ =
      (IsTeleportationTrajectory I t₀ γ ∧ rightPosLim γ t₀ ≠ leftPosLim γ t₀) := rfl

@[simp, grind =]
theorem teleportsAt_iff_posJump_ne_zero {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³} :
    TeleportsAt I t₀ γ ↔ IsTeleportationTrajectory I t₀ γ ∧ posJump γ t₀ ≠ 0 := by
  simp [TeleportsAt, posJump, sub_ne_zero]

/-- A teleportation event at `t₀` is momentum-compatible when `Δv = v₊ - v₋ = 0`. -/
def IsMomentumCompatible (γ : ℝ → ℝ³) (t₀ : ℝ) : Prop := velJump γ t₀ = 0

theorem isMomentumCompatible_def (γ : ℝ → ℝ³) (t₀ : ℝ) :
    IsMomentumCompatible γ t₀ = (velJump γ t₀ = 0) := rfl

@[simp, grind =]
theorem isMomentumCompatible_iff_rightVelLim_eq_leftVelLim (γ : ℝ → ℝ³) (t₀ : ℝ) :
    IsMomentumCompatible γ t₀ ↔ rightVelLim γ t₀ = leftVelLim γ t₀ := by
  simp [IsMomentumCompatible, velJump, sub_eq_zero]

/-- Constructor for two-branch piecewise trajectories `if t < t₀ then γ_left t else γ_right t`. -/
theorem isTeleportationTrajectory_of_branches {I : Set ℝ} {t₀ : ℝ} {γ_left γ_right : ℝ → ℝ³}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hγ_left : ContDiffOn ℝ 2 γ_left I) (hγ_right : ContDiffOn ℝ 2 γ_right I) :
    let γ := fun t ↦ if t < t₀ then γ_left t else γ_right t
    IsTeleportationTrajectory I t₀ γ ∧
      leftPosLim γ t₀ = γ_left t₀ ∧ rightPosLim γ t₀ = γ_right t₀ ∧
      leftVelLim γ t₀ = deriv γ_left t₀ ∧ rightVelLim γ t₀ = deriv γ_right t₀ := by
  intro γ
  have hI_nhd : I ∈ 𝓝 t₀ := hI_open.mem_nhds ht₀
  have hcont_left : ContinuousAt γ_left t₀ :=
    (hγ_left.continuousOn.continuousWithinAt ht₀).continuousAt hI_nhd
  have hcont_right : ContinuousAt γ_right t₀ :=
    (hγ_right.continuousOn.continuousWithinAt ht₀).continuousAt hI_nhd
  have hc1_left : ContinuousAt (deriv γ_left) t₀ :=
    ((hγ_left.continuousOn_deriv_of_isOpen hI_open (by norm_num)).continuousWithinAt
      ht₀).continuousAt hI_nhd
  have hc1_right : ContinuousAt (deriv γ_right) t₀ :=
    ((hγ_right.continuousOn_deriv_of_isOpen hI_open (by norm_num)).continuousWithinAt
      ht₀).continuousAt hI_nhd
  have h_cd : ContDiffOn ℝ 2 γ (I \ {t₀}) := by
    intro t ht
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · have hmem : I ∩ Iio t₀ ∈ 𝓝 t := (hI_open.inter isOpen_Iio).mem_nhds ⟨ht.1, hlt⟩
      have heq : γ =ᶠ[𝓝 t] γ_left :=
        Filter.eventually_of_mem hmem fun s hs ↦ ite_eq_left hs.2
      exact ((hγ_left.contDiffAt (hI_open.mem_nhds ht.1)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · have hmem : I ∩ Ioi t₀ ∈ 𝓝 t := (hI_open.inter isOpen_Ioi).mem_nhds ⟨ht.1, hgt⟩
      have heq : γ =ᶠ[𝓝 t] γ_right :=
        Filter.eventually_of_mem hmem fun s hs ↦ ite_eq_right (not_lt.mpr hs.2.le)
      exact ((hγ_right.contDiffAt (hI_open.mem_nhds ht.1)).congr_of_eventuallyEq
        heq).contDiffWithinAt
  have hP_left : Tendsto γ (𝓝[<] t₀) (𝓝 (γ_left t₀)) := by
    refine hcont_left.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
    exact (ite_eq_left ht).symm
  have hP_right : Tendsto γ (𝓝[>] t₀) (𝓝 (γ_right t₀)) := by
    refine hcont_right.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
    exact (ite_eq_right (not_lt.mpr ht.le)).symm
  have hv_left : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 (deriv γ_left t₀)) := by
    refine hc1_left.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
    have hnhd : Iio t₀ ∈ 𝓝 t := isOpen_Iio.mem_nhds ht
    have heq : γ =ᶠ[𝓝 t] γ_left := Filter.eventually_of_mem hnhd fun s hs ↦ ite_eq_left hs
    exact heq.deriv_eq.symm
  have hv_right : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 (deriv γ_right t₀)) := by
    refine hc1_right.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
    have hnhd : Ioi t₀ ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have heq : γ =ᶠ[𝓝 t] γ_right := Filter.eventually_of_mem hnhd fun s (hs : t₀ < s) ↦
      ite_eq_right (not_lt.mpr hs.le)
    exact heq.deriv_eq.symm
  exact ⟨⟨hI_open, hI_ord, ht₀, h_cd, ⟨_, hP_left⟩, ⟨_, hP_right⟩,
      ⟨_, hv_left⟩, ⟨_, hv_right⟩⟩,
    leftPosLim_eq_of_tendsto hP_left, rightPosLim_eq_of_tendsto hP_right,
    leftVelLim_eq_of_tendsto hv_left, rightVelLim_eq_of_tendsto hv_right⟩

/-! ### Recovery of Ordinary $C^1$ Motion (Remark 3.3) -/

private lemma hasDerivAt_of_punctured_tendsto {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³} {P v : ℝ³}
    (hI_open : IsOpen I) (ht₀ : t₀ ∈ I)
    (hdiff : ∀ t ∈ I \ {t₀}, HasDerivAt γ (deriv γ t) t)
    (hP_left : Tendsto γ (𝓝[<] t₀) (𝓝 P)) (hP_right : Tendsto γ (𝓝[>] t₀) (𝓝 P))
    (hv_left : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 v))
    (hv_right : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 v)) :
    HasDerivAt (Function.update γ t₀ P) v t₀ := by
  let g := Function.update γ t₀ P
  have hg_cont : ContinuousAt g t₀ := by
    have h_lt : Tendsto g (𝓝[<] t₀) (𝓝 P) := by
      refine hP_left.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < t₀)
      exact (Function.update_of_ne ht.ne P γ).symm
    have h_gt : Tendsto g (𝓝[>] t₀) (𝓝 P) := by
      refine hP_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      exact (Function.update_of_ne ht.ne' P γ).symm
    have h_ne : Tendsto g (𝓝[≠] t₀) (𝓝 P) := by
      rw [← nhdsLT_sup_nhdsGT]
      exact h_lt.sup h_gt
    have h_nhds : Tendsto g (𝓝 t₀) (𝓝 P) := by
      rw [← nhdsNE_sup_pure, tendsto_sup]
      exact ⟨h_ne, by simpa [g] using tendsto_pure_nhds g t₀⟩
    simpa [ContinuousAt, g] using h_nhds
  rw [hasDerivAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hv_ne : Tendsto (deriv γ) (𝓝[≠] t₀) (𝓝 v) := by
    rw [← nhdsLT_sup_nhdsGT]
    exact hv_left.sup hv_right
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.mp hI_open t₀ ht₀
  have hv_bd : ∀ᶠ t in 𝓝[≠] t₀, ‖deriv γ t - v‖ ≤ ε / 2 :=
    (Metric.tendsto_nhds.mp hv_ne (ε / 2) (half_pos hε)).mono fun t ht ↦ ht.le
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hv_bd
  obtain ⟨δ₂, hδ₂, hbd⟩ := hv_bd
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  rcases eq_or_ne t t₀ with rfl | hne
  · simpa using hε
  have hdist : dist t t₀ < δ₁ ∧ dist t t₀ < δ₂ :=
    ⟨ht.trans_le (min_le_left _ _), ht.trans_le (min_le_right _ _)⟩
  have hdiff_g : ∀ s ∈ I \ {t₀}, HasDerivAt g (deriv γ s) s := by
    intro s hs
    have hnhd : ({t₀}ᶜ : Set ℝ) ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds hs.2
    have heq : g =ᶠ[𝓝 s] γ := Filter.eventually_of_mem hnhd fun u hu ↦
      Function.update_of_ne hu P γ
    exact (hdiff s hs).congr_of_eventuallyEq heq
  let h : ℝ → ℝ³ := fun s ↦ g s - s • v
  have hh_diff : ∀ s, s ∈ I \ {t₀} → HasDerivAt h (deriv γ s - v) s := fun s hs ↦ by
    have h1 := (hdiff_g s hs).sub ((hasDerivAt_id s).smul_const v)
    rw [one_smul] at h1
    exact h1
  have hh_cont : ContinuousAt h t₀ := hg_cont.sub (continuousAt_id.smul continuousAt_const)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcc_sub : Icc t t₀ ⊆ I := fun s hs ↦ hsub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ht_lo : -(dist t t₀) ≤ t - t₀ := neg_le_of_abs_le (Real.dist_eq t t₀ ▸ le_rfl)
      constructor <;> linarith [hs.1, hs.2, hdist.1]
    have hcont_on : ContinuousOn h (Icc t t₀) := fun s hs ↦ by
      rcases eq_or_ne s t₀ with rfl | hsne
      · exact hh_cont.continuousWithinAt
      · exact (hh_diff s ⟨hcc_sub hs, hsne⟩).continuousAt.continuousWithinAt
    have hd_on : DifferentiableOn ℝ h (Ioo t t₀) := fun s hs ↦
      ((hh_diff s ⟨hcc_sub (Ioo_subset_Icc_self hs),
        hs.2.ne⟩).differentiableAt).differentiableWithinAt
    have hnorm_bd : ∀ᵐ s, s ∈ Ioo t t₀ → ‖deriv h s‖ ≤ ε / 2 :=
      Eventually.of_forall fun s hs ↦ by
        rw [(hh_diff s ⟨hcc_sub (Ioo_subset_Icc_self hs), hs.2.ne⟩).deriv]
        refine hbd ?_ hs.2.ne
        rw [Real.dist_eq, abs_lt]
        have ht_lo : -(dist t t₀) ≤ t - t₀ := neg_le_of_abs_le (Real.dist_eq t t₀ ▸ le_rfl)
        constructor <;> linarith [hs.1, hs.2, hdist.2]
    have hmvt := norm_sub_le_integral_of_norm_deriv_le_of_le hlt.le hcont_on hd_on hnorm_bd
      intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₀ - t)] at hmvt
    have h1 : h t₀ - h t = -(g t - g t₀ - (t - t₀) • v) := by
      simp only [h, sub_smul]; abel
    rw [h1, norm_neg] at hmvt
    have hnorm_eq : ‖g t - g t₀ - (t - t₀) • v‖ ≤ ‖t - t₀‖ * (ε / 2) := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), mul_comm]
      exact hmvt
    have hdiv : ‖t - t₀‖⁻¹ * ‖g t - g t₀ - (t - t₀) • v‖ ≤ ε / 2 := by
      have hpos : 0 < ‖t - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (inv_mul_le_iff₀ hpos).mpr hnorm_eq
    simpa [g, Real.dist_eq, dist_eq_norm, smul_sub, smul_smul, norm_smul] using
      hdiv.trans_lt (half_lt_self hε)
  · have hcc_sub : Icc t₀ t ⊆ I := fun s hs ↦ hsub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ht_hi : t - t₀ ≤ dist t t₀ := le_abs_self (t - t₀) |>.trans (Real.dist_eq t t₀ ▸ le_rfl)
      constructor <;> linarith [hs.1, hs.2, hdist.1]
    have hcont_on : ContinuousOn h (Icc t₀ t) := fun s hs ↦ by
      rcases eq_or_ne s t₀ with rfl | hsne
      · exact hh_cont.continuousWithinAt
      · exact (hh_diff s ⟨hcc_sub hs, hsne⟩).continuousAt.continuousWithinAt
    have hd_on : DifferentiableOn ℝ h (Ioo t₀ t) := fun s hs ↦
      ((hh_diff s ⟨hcc_sub (Ioo_subset_Icc_self hs),
        hs.1.ne'⟩).differentiableAt).differentiableWithinAt
    have hnorm_bd : ∀ᵐ s, s ∈ Ioo t₀ t → ‖deriv h s‖ ≤ ε / 2 :=
      Eventually.of_forall fun s hs ↦ by
        rw [(hh_diff s ⟨hcc_sub (Ioo_subset_Icc_self hs), hs.1.ne'⟩).deriv]
        refine hbd ?_ hs.1.ne'
        rw [Real.dist_eq, abs_lt]
        have ht_hi : t - t₀ ≤ dist t t₀ :=
          le_abs_self (t - t₀) |>.trans (Real.dist_eq t t₀ ▸ le_rfl)
        constructor <;> linarith [hs.1, hs.2, hdist.2]
    have hmvt := norm_sub_le_integral_of_norm_deriv_le_of_le hgt.le hcont_on hd_on hnorm_bd
      intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)] at hmvt
    have h1 : h t - h t₀ = g t - g t₀ - (t - t₀) • v := by
      simp only [h, sub_smul]; abel
    rw [h1] at hmvt
    have hnorm_eq : ‖g t - g t₀ - (t - t₀) • v‖ ≤ ‖t - t₀‖ * (ε / 2) := by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt), mul_comm]
      exact hmvt
    have hdiv : ‖t - t₀‖⁻¹ * ‖g t - g t₀ - (t - t₀) • v‖ ≤ ε / 2 := by
      have hpos : 0 < ‖t - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (inv_mul_le_iff₀ hpos).mpr hnorm_eq
    simpa [g, Real.dist_eq, dist_eq_norm, smul_sub, smul_smul, norm_smul] using
      hdiv.trans_lt (half_lt_self hε)

/-- Recovery of ordinary `C¹` motion (Remark 3.3): if `posJump γ t₀ = 0` and `velJump γ t₀ = 0`,
extending `γ` at `t₀` by `leftPosLim γ t₀` produces a `C¹` curve on `I`. -/
theorem contDiffOn_one_update_of_posJump_eq_zero_of_velJump_eq_zero
    {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³} (hγ : IsTeleportationTrajectory I t₀ γ)
    (hpos : posJump γ t₀ = 0) (hvel : velJump γ t₀ = 0) :
    ContDiffOn ℝ 1 (Function.update γ t₀ (leftPosLim γ t₀)) I := by
  have ⟨hI_open, _, ht₀, hcd, _, _, _, _⟩ := hγ
  have hP_eq : rightPosLim γ t₀ = leftPosLim γ t₀ := sub_eq_zero.mp hpos
  have hv_eq : rightVelLim γ t₀ = leftVelLim γ t₀ := sub_eq_zero.mp hvel
  have hP_left := tendsto_leftPosLim hγ
  have hP_right := hP_eq ▸ tendsto_rightPosLim hγ
  have hv_left := tendsto_leftVelLim hγ
  have hv_right := hv_eq ▸ tendsto_rightVelLim hγ
  let g := Function.update γ t₀ (leftPosLim γ t₀)
  have hdiff_ne : ∀ t ∈ I \ {t₀}, HasDerivAt γ (deriv γ t) t := by
    intro t ht
    have hopen : IsOpen (I \ {t₀}) := hI_open.sdiff isClosed_singleton
    exact ((hcd.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hg_t₀ : HasDerivAt g (leftVelLim γ t₀) t₀ :=
    hasDerivAt_of_punctured_tendsto hI_open ht₀ hdiff_ne hP_left hP_right hv_left hv_right
  have hg_diff : ∀ t ∈ I, HasDerivAt g (deriv g t) t := by
    intro t ht
    rcases eq_or_ne t t₀ with ht_eq | hne
    · rw [ht_eq, hg_t₀.deriv]; exact ht_eq ▸ hg_t₀
    · have hnhd : ({t₀}ᶜ : Set ℝ) ∈ 𝓝 t := isOpen_compl_singleton.mem_nhds hne
      have heq : g =ᶠ[𝓝 t] γ := Filter.eventually_of_mem hnhd fun u hu ↦
        Function.update_of_ne hu _ γ
      have hd := (hdiff_ne t ⟨ht, hne⟩).congr_of_eventuallyEq heq
      rw [hd.deriv]; exact hd
  have hcont_deriv : ContinuousOn (deriv g) I := by
    intro t ht
    rcases eq_or_ne t t₀ with ht_eq | hne
    · rw [ContinuousWithinAt, ht_eq, hg_t₀.deriv]
      have h_ne : Tendsto (deriv g) (𝓝[≠] t₀) (𝓝 (leftVelLim γ t₀)) := by
        rw [← nhdsLT_sup_nhdsGT]
        have hlt : Tendsto (deriv g) (𝓝[<] t₀) (𝓝 (leftVelLim γ t₀)) := by
          refine hv_left.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < t₀)
          have heq : g =ᶠ[𝓝 s] γ := Filter.eventually_of_mem
            (isOpen_compl_singleton.mem_nhds hs.ne) fun u hu ↦ Function.update_of_ne hu _ γ
          exact heq.deriv_eq.symm
        have hgt : Tendsto (deriv g) (𝓝[>] t₀) (𝓝 (leftVelLim γ t₀)) := by
          refine hv_right.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : t₀ < s)
          have heq : g =ᶠ[𝓝 s] γ := Filter.eventually_of_mem
            (isOpen_compl_singleton.mem_nhds hs.ne') fun u hu ↦ Function.update_of_ne hu _ γ
          exact heq.deriv_eq.symm
        exact hlt.sup hgt
      have h_nhds : Tendsto (deriv g) (𝓝 t₀) (𝓝 (leftVelLim γ t₀)) := by
        rw [← nhdsNE_sup_pure, tendsto_sup]
        exact ⟨h_ne, by simpa [hg_t₀.deriv] using tendsto_pure_nhds (deriv g) t₀⟩
      exact h_nhds.mono_left nhdsWithin_le_nhds
    · have hopen : IsOpen (I \ {t₀}) := hI_open.sdiff isClosed_singleton
      have hc1 : ContinuousOn (deriv γ) (I \ {t₀}) :=
        hcd.continuousOn_deriv_of_isOpen hopen (by norm_num)
      have hc_at : ContinuousAt (deriv γ) t :=
        (hc1.continuousWithinAt ⟨ht, hne⟩).continuousAt (hopen.mem_nhds ⟨ht, hne⟩)
      have heq : deriv g =ᶠ[𝓝 t] deriv γ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hne] with s hs
        have h' : g =ᶠ[𝓝 s] γ := Filter.eventually_of_mem
          (isOpen_compl_singleton.mem_nhds hs) fun u hu ↦ Function.update_of_ne hu _ γ
        exact h'.deriv_eq
      exact (hc_at.congr_of_eventuallyEq heq).continuousWithinAt
  rw [contDiffOn_one_iff_derivWithin hI_open.uniqueDiffOn]
  refine ⟨fun t ht ↦ (hg_diff t ht).differentiableAt.differentiableWithinAt,
    hcont_deriv.congr fun t ht ↦ derivWithin_of_isOpen hI_open ht⟩

/-- Sharpness witness for Remark 3.3: a piecewise trajectory with zero position jump and zero
velocity jump is `C¹` on `ℝ`, yet need not be `C²` across `t₀`. -/
theorem exists_c1_not_c2_of_posJump_eq_zero_of_velJump_eq_zero :
    ∃ γ : ℝ → ℝ³, IsTeleportationTrajectory Set.univ 0 γ ∧ posJump γ 0 = 0 ∧
      velJump γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧ ¬ ContDiff ℝ 2 γ := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 (1 : ℝ)
  let γ₁ : ℝ → ℝ³ := fun _ ↦ 0
  let γ₂ : ℝ → ℝ³ := fun t ↦ (t ^ 2) • e₀
  let γ : ℝ → ℝ³ := fun t ↦ if t < 0 then γ₁ t else γ₂ t
  have h1 : ContDiffOn ℝ 2 γ₁ Set.univ := contDiff_const.contDiffOn
  have h2 : ContDiffOn ℝ 2 γ₂ Set.univ :=
    ((contDiff_id.pow 2).smul contDiff_const).contDiffOn
  obtain ⟨hT, hP_left, hP_right, hv_left, hv_right⟩ :=
    isTeleportationTrajectory_of_branches isOpen_univ ordConnected_univ (mem_univ 0) h1 h2
  have hpos : posJump γ 0 = 0 := by
    rw [posJump_def, hP_left, hP_right]; simp [γ₁, γ₂]
  have hvel : velJump γ 0 = 0 := by
    have hd1 : deriv γ₁ 0 = 0 := by simp [γ₁]
    have hd2 : deriv γ₂ 0 = 0 := by
      have : HasDerivAt γ₂ ((2 * (0 : ℝ)) • e₀) 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).smul_const e₀)
      simpa using this.deriv
    rw [velJump_def, hv_left, hv_right, hd1, hd2, sub_self]
  have hupd : Function.update γ 0 (leftPosLim γ 0) = γ := by
    ext t
    rcases eq_or_ne t 0 with rfl | hne
    · simp [γ, γ₂, hP_left, γ₁]
    · simp [Function.update_of_ne hne]
  have hc1 : ContDiff ℝ 1 γ := by
    rw [← contDiffOn_univ, ← hupd]
    exact contDiffOn_one_update_of_posJump_eq_zero_of_velJump_eq_zero hT hpos hvel
  have hnc2 : ¬ ContDiff ℝ 2 γ := by
    intro hc2
    have hcd1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hc2).2.2
    have hcont : ContinuousAt (deriv (deriv γ)) 0 :=
      (contDiff_one_iff_deriv.mp hcd1).2.continuousAt
    have hlt : Tendsto (deriv (deriv γ)) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have heq' : deriv γ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ³) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
        have hs' : γ =ᶠ[𝓝 s] γ₁ := Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs)
          fun u hu ↦ ite_eq_left hu
        rw [hs'.deriv_eq]; simp [γ₁]
      rw [heq'.deriv_eq]; simp
    have hgt : Tendsto (deriv (deriv γ)) (𝓝[>] 0) (𝓝 ((2 : ℝ) • e₀)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have heq : deriv γ =ᶠ[𝓝 t] fun s : ℝ ↦ (2 * s) • e₀ := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        have hγ : γ =ᶠ[𝓝 s] γ₂ := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs)
          fun u (hu : 0 < u) ↦ ite_eq_right (not_lt.mpr hu.le)
        rw [hγ.deriv_eq]
        have h2d : HasDerivAt γ₂ ((2 * s) • e₀) s := by
          simpa using ((hasDerivAt_pow 2 s).smul_const e₀)
        exact h2d.deriv
      rw [heq.deriv_eq]
      have h2' : HasDerivAt (fun s : ℝ ↦ (2 * s) • e₀) ((2 : ℝ) • e₀) t := by
        simpa using (((hasDerivAt_id t).const_mul 2).smul_const e₀)
      exact h2'.deriv.symm
    have h01 : deriv (deriv γ) 0 = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlt
    have h02 : deriv (deriv γ) 0 = (2 : ℝ) • e₀ :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hgt
    have heq0 : (0 : ℝ³) = (2 : ℝ) • e₀ := h01.symm.trans h02
    have hcoord := congr_arg (fun v : ℝ³ ↦ v 0) heq0
    simp [e₀] at hcoord
  exact ⟨γ, hT, hpos, hvel, hc1, hnc2⟩

/-! ### Momentum Compatibility and Energy Remark (Corollary 3.7, Remark 3.9) -/

/-- Momentum-compatibility condition: for `m ≠ 0`, the net impulse
`m • Δv` vanishes if and only if `γ` is momentum-compatible (`Δv = 0`). -/
theorem impulse_eq_zero_iff_isMomentumCompatible {m : ℝ} {γ : ℝ → ℝ³} {t₀ : ℝ} (hm : m ≠ 0) :
    m • velJump γ t₀ = 0 ↔ IsMomentumCompatible γ t₀ := by
  simp [IsMomentumCompatible, hm]

/-- Energy preservation vs maximal momentum jump under velocity reversal:
if `v₊ = -v₋`, kinetic energy change vanishes while `‖p₊ - p₋‖ = 2 |m| ‖v₋‖`. -/
theorem kineticEnergy_reversal_eq {m : ℝ} {v_left v_right : ℝ³} (hrev : v_right = -v_left) :
    kineticEnergy m v_right - kineticEnergy m v_left = 0 ∧
      ‖linearMomentum m v_right - linearMomentum m v_left‖ = 2 * |m| * ‖v_left‖ := by
  subst hrev
  refine ⟨by simp, ?_⟩
  have hsub : linearMomentum m (-v_left) - linearMomentum m v_left = (-2 * m) • v_left := by
    simp only [linearMomentum]
    module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_assoc]

end

end Papers.arxiv_2608_03827
