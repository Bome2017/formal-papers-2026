module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.SinkhornContraction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Relative Schrödinger Coupling, Regularity, Temporal Lipschitzness, and Uniform Tilting Bounds

This module formalizes in Lean with standard Lean axioms the uniqueness, KL optimality, uniform
`L^∞` and spatial Lipschitz bounds, temporal `L^∞` Lipschitz regularity, and Rademacher
time-derivative bounds for the continuous Sinkhorn potential pair `(relPotPhi, relPotPsi)` from
Appendix F.1 of `arXiv:2605.11944`.

## Main declarations

- `Papers.«arxiv-2605.11944».eotCouplingDensity`,
  `Papers.«arxiv-2605.11944».eotPositiveCoupling`,
  `Papers.«arxiv-2605.11944».relPotPhi_relPotPsi_unique`,
  `Papers.«arxiv-2605.11944».exactCouplingMeasure`,
  `Papers.«arxiv-2605.11944».exactCouplingMeasure_minimizes_klDiv`.
- `Papers.«arxiv-2605.11944».relPotSupBound`, `Papers.«arxiv-2605.11944».relPotLipBound`,
  `Papers.«arxiv-2605.11944».phi_psi_regularity`.
- `Papers.«arxiv-2605.11944».relPotTimeLipConst`,
  `Papers.«arxiv-2605.11944».relPotTimeLipBound`,
  `Papers.«arxiv-2605.11944».pot_lip_time_linfty`,
  `Papers.«arxiv-2605.11944».ab_uniform_linfty`.

## Source correspondence

- `main.tex`: Appendix F.1 (`\label{lem:phi_psi_regularity}`,
  `\eqref{eq:phipsi_sinkhorn}`, `\label{prop:pot_Lip_time_Linfty}`,
  `\label{prop:ab_uniform_Linfty}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11944

private lemma zero_mem_Icc01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

private lemma projCarrier_eq_self_rel {d : ℕ} (Ω : CompactStateSpace d) {x : Euclid d}
    (hx : x ∈ Ω.carrier) : (projCarrier Ω x : Euclid d) = x := by
  have hspec := (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex Ω.nonempty Ω.isCompact.isComplete Ω.convex x)).2
  have hle : (⨅ w : Ω.carrier, ‖x - w‖) ≤ 0 := by
    have : Nonempty Ω.carrier := Ω.nonempty.to_subtype
    exact (ciInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨x, hx⟩).trans_eq (by simp)
  have h0 : ‖x - (projCarrier Ω x : Euclid d)‖ = 0 :=
    le_antisymm (hspec.trans_le hle) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-! ### 1. EOT coupling density, uniqueness, and dynamic KL optimality -/

/-- Joint EOT coupling density `π_t(x, y) = π'(x, y) exp(φ_t(x) + ψ_t(y))`. -/
def eotCouplingDensity {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (z : Euclid d × Euclid d) :
    ℝ :=
  A.ref.π0Density z * Real.exp (relPotPhi A t z.1 + relPotPsi A t z.2)

/-- Unapplied unfolding identity for `eotCouplingDensity`. -/
theorem eotCouplingDensity_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    eotCouplingDensity A t = fun z ↦
      A.ref.π0Density z * Real.exp (relPotPhi A t z.1 + relPotPsi A t z.2) := by rfl

/-- Evaluation formula for `eotCouplingDensity`. -/
@[simp] theorem eotCouplingDensity_apply {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    (z : Euclid d × Euclid d) :
    eotCouplingDensity A t z =
      A.ref.π0Density z * Real.exp (relPotPhi A t z.1 + relPotPsi A t z.2) := by rfl

/-- First marginalization identity `∫ y in Ω.carrier, π_t(x, y) = μ_t(x)` on `Ω.carrier`. -/
theorem eotCouplingDensity_marginal_fst {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ A.Ω.carrier) :
    ∫ y in A.Ω.carrier, eotCouplingDensity A t (x, y) = μDensity A t x := by
  have hI : 0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) :=
    integral_pos_of_continuousOn_pos A.Ω
      ((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp (continuous_relPotPsi A t)).continuousOn)
      fun y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
  have hmul : ∫ y in A.Ω.carrier, eotCouplingDensity A t (x, y) =
      Real.exp (relPotPhi A t x) *
        ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun A.Ω.measurableSet fun y _ ↦ by
      rw [eotCouplingDensity_apply, Real.exp_add]; ring
  rw [hmul, relPotPhi_sinkhorn A ht hx, Real.exp_sub, Real.exp_log hI, ← μDensity_def]
  exact div_mul_cancel₀ _ hI.ne'

/-- Second marginalization identity `∫ x in Ω.carrier, π_t(x, y) = ν_t(y)` on `Ω.carrier`. -/
theorem eotCouplingDensity_marginal_snd {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    ∫ x in A.Ω.carrier, eotCouplingDensity A t (x, y) = νDensity A t y := by
  have hI : 0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) :=
    integral_pos_of_continuousOn_pos A.Ω
      ((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp (continuous_relPotPhi A t)).continuousOn)
      fun x hx ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
  have hmul : ∫ x in A.Ω.carrier, eotCouplingDensity A t (x, y) =
      Real.exp (relPotPsi A t y) *
        ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by
      rw [eotCouplingDensity_apply, Real.exp_add]; ring
  rw [hmul, relPotPsi_sinkhorn A ht hy, Real.exp_sub, Real.exp_log hI, ← νDensity_def]
  exact div_mul_cancel₀ _ hI.ne'

/-- Canonical `PositiveCouplingOn A.Ω` induced by `eotCouplingDensity A t` for `t ∈ [0, 1]`. -/
def eotPositiveCoupling {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : PositiveCouplingOn A.Ω where
  π := eotCouplingDensity A t
  μ := μDensity A t
  ν := νDensity A t
  π_cont := A.ref.continuousOn_π0.mul (Real.continuous_exp.comp_continuousOn
    ((continuous_relPotPhi A t).comp continuous_fst |>.add
      ((continuous_relPotPsi A t).comp continuous_snd)).continuousOn)
  μ_cont := (contDiff_one_μDensity A ht).continuous.continuousOn
  ν_cont := (contDiff_one_νDensity A ht).continuous.continuousOn
  π_pos := fun x hx y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
  μ_pos := fun x _ ↦ μDensity_pos A t x
  ν_pos := fun y _ ↦ νDensity_pos A t y
  marginal_fst := fun _ hx ↦ eotCouplingDensity_marginal_fst A ht hx
  marginal_snd := fun _ hy ↦ eotCouplingDensity_marginal_snd A ht hy
  μ_mass_one := μDensity_mass_one A ht

/-- Projection of `(eotPositiveCoupling A ht).π`. -/
@[simp] theorem eotPositiveCoupling_π {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (eotPositiveCoupling A ht).π = eotCouplingDensity A t := by rfl

/-- Projection of `(eotPositiveCoupling A ht).μ`. -/
@[simp] theorem eotPositiveCoupling_μ {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (eotPositiveCoupling A ht).μ = μDensity A t := by rfl

/-- Projection of `(eotPositiveCoupling A ht).ν`. -/
@[simp] theorem eotPositiveCoupling_ν {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (eotPositiveCoupling A ht).ν = νDensity A t := by rfl

/-- **Uniqueness of relative dual potentials** (`prop:pot_Lip_time_Linfty`): any continuous pair
`(φ, ψ)` on `A.Ω.carrier` whose tilt `π' * exp(φ + ψ)` has marginals `(μ_t, ν_t)` and obeys the
gauge `∫ exp(ψ) ν_t = 1` agrees with `(relPotPhi A t, relPotPsi A t)` on `A.Ω.carrier`. -/
theorem relPotPhi_relPotPsi_unique {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {φ ψ : Euclid d → ℝ}
    (hφ_cont : ContinuousOn φ A.Ω.carrier) (hψ_cont : ContinuousOn ψ A.Ω.carrier)
    (hmarg_x : ∀ x ∈ A.Ω.carrier,
      ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x + ψ y) = μDensity A t x)
    (hmarg_y : ∀ y ∈ A.Ω.carrier,
      ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x + ψ y) = νDensity A t y)
    (hgauge : ∫ y in A.Ω.carrier, Real.exp (ψ y) * νDensity A t y = 1) :
    (∀ x ∈ A.Ω.carrier, φ x = relPotPhi A t x) ∧
      (∀ y ∈ A.Ω.carrier, ψ y = relPotPsi A t y) := by
  have hφ_sink : ∀ x ∈ A.Ω.carrier, φ x = sinkhornStepA A t ψ x := fun x hx ↦ by
    have hI : 0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ y) :=
      integral_pos_of_continuousOn_pos A.Ω
        ((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp_continuousOn hψ_cont))
        fun y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
    have hmul : Real.exp (φ x) * ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ y) =
        μDensity A t x := by
      rw [← hmarg_x x hx, ← integral_const_mul]
      exact setIntegral_congr_fun A.Ω.measurableSet fun y _ ↦ by rw [Real.exp_add]; ring
    have hexp : Real.exp (φ x) =
        μDensity A t x / ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (ψ y) :=
      eq_div_of_mul_eq hI.ne' hmul
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_div (μDensity_pos A t x).ne' hI.ne', μDensity_def, Real.log_exp]
      at hlog
    rw [sinkhornStepA_def, clamp01_eq_self ht, projCarrier_eq_self_rel A.Ω hx, hlog]
    congr 2; exact setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by
      rw [projCarrier_eq_self_rel A.Ω hy]
  have hψ_sink : ∀ y ∈ A.Ω.carrier, ψ y = sinkhornOp A t ψ y := fun y hy ↦ by
    have hI : 0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x) :=
      integral_pos_of_continuousOn_pos A.Ω
        ((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp_continuousOn hφ_cont))
        fun x hx ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
    have hmul : Real.exp (ψ y) * ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x) =
        νDensity A t y := by
      rw [← hmarg_y y hy, ← integral_const_mul]
      exact setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by rw [Real.exp_add]; ring
    have hexp : Real.exp (ψ y) =
        νDensity A t y / ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (φ x) :=
      eq_div_of_mul_eq hI.ne' hmul
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_div (νDensity_pos A t y).ne' hI.ne', νDensity_def, Real.log_exp]
      at hlog
    rw [sinkhornOp_def, sinkhornStepB_def, clamp01_eq_self ht, projCarrier_eq_self_rel A.Ω hy, hlog]
    congr 2; exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by
      rw [projCarrier_eq_self_rel A.Ω hx, hφ_sink x hx]
  have hψt_sink : ∀ y ∈ A.Ω.carrier, relPotPsi A t y = sinkhornOp A t (relPotPsi A t) y :=
    fun y hy ↦ by
      have h := relPotPsi_sinkhornOp_eq A t hy
      rwa [clamp01_eq_self ht] at h
  have hosc_con := oscOn_sinkhornOp_contraction A t hψ_cont (continuous_relPotPsi A t).continuousOn
  have hosc_eq : oscOn A.Ω.carrier (fun y ↦ sinkhornOp A t ψ y - sinkhornOp A t (relPotPsi A t) y) =
      oscOn A.Ω.carrier (ψ - relPotPsi A t) :=
    oscOn_congr A.Ω fun y hy ↦ by dsimp only [Pi.sub_apply]; rw [hψ_sink y hy, hψt_sink y hy]
  rw [hosc_eq] at hosc_con
  have hρ1 : sinkhornContractRate A.ref.C_OT < 1 := sinkhornContractRate_lt_one A.ref.hC_OT_nonneg
  have hosc0 : oscOn A.Ω.carrier (ψ - relPotPsi A t) ≤ 0 := by nlinarith
  have hsup := supNormOn_sub_le_oscOn_of_gauge_eq_one A.Ω (δ := 0)
    (contDiff_one_νDensity A ht).continuous.continuousOn
    (contDiff_one_νDensity A ht).continuous.continuousOn
    (fun y _ ↦ νDensity_pos A t y) (fun y _ ↦ νDensity_pos A t y)
    hψ_cont (continuous_relPotPsi A t).continuousOn (fun y _ ↦ by simp)
    hgauge (relPotPsi_gauge A ht)
  have hsup0 : supNormOn A.Ω.carrier (ψ - relPotPsi A t) = 0 :=
    le_antisymm (hsup.trans (by linarith)) (supNormOn_nonneg _ _)
  have hψ_eq : ∀ y ∈ A.Ω.carrier, ψ y = relPotPsi A t y := fun y hy ↦ by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      (hψ_cont.sub (continuous_relPotPsi A t).continuousOn) hy
    rw [hsup0, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero] at h
    exact h
  refine ⟨fun x hx ↦ ?_, hψ_eq⟩
  rw [hφ_sink x hx, relPotPhi_sinkhorn A ht hx, sinkhornStepA_def, clamp01_eq_self ht,
    projCarrier_eq_self_rel A.Ω hx]
  congr 2; exact setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by
    rw [projCarrier_eq_self_rel A.Ω hy, hψ_eq y hy]

/-- At `t = 0`, `relPotPhi A 0 x = 0` for all `x : Euclid d`. -/
@[simp] theorem relPotPhi_zero {d : ℕ} (A : TransferAssumptions d) (x : Euclid d) :
    relPotPhi A 0 x = 0 := by
  have hu := relPotPhi_relPotPsi_unique A zero_mem_Icc01 (φ := 0) (ψ := 0)
    continuousOn_const continuousOn_const
    (fun z hz ↦ by simp [μDensity_zero A hz, A.ref.marginal_fst z hz])
    (fun y hy ↦ by simp [νDensity_zero A hy, A.ref.marginal_snd y hy])
    (by
      have heq : ∫ y in A.Ω.carrier, Real.exp ((0 : Euclid d → ℝ) y) * νDensity A 0 y =
          ∫ y in A.Ω.carrier, A.ref.ν0Density y :=
        setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by
          simp only [Pi.zero_apply, Real.exp_zero, one_mul, νDensity_zero A hy]
      rw [heq, A.ref.ν0_mass_one])
  rw [← relPotPhi_projCarrier A 0 x]
  exact (hu.1 _ (projCarrier A.Ω x).2).symm

/-- At `t = 0`, `relPotPsi A 0 y = 0` for all `y : Euclid d`. -/
@[simp] theorem relPotPsi_zero {d : ℕ} (A : TransferAssumptions d) (y : Euclid d) :
    relPotPsi A 0 y = 0 := by
  have hu := relPotPhi_relPotPsi_unique A zero_mem_Icc01 (φ := 0) (ψ := 0)
    continuousOn_const continuousOn_const
    (fun z hz ↦ by simp [μDensity_zero A hz, A.ref.marginal_fst z hz])
    (fun y hy ↦ by simp [νDensity_zero A hy, A.ref.marginal_snd y hy])
    (by
      have heq : ∫ y in A.Ω.carrier, Real.exp ((0 : Euclid d → ℝ) y) * νDensity A 0 y =
          ∫ y in A.Ω.carrier, A.ref.ν0Density y :=
        setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ by
          simp only [Pi.zero_apply, Real.exp_zero, one_mul, νDensity_zero A hy]
      rw [heq, A.ref.ν0_mass_one])
  rw [← relPotPsi_projCarrier A 0 y]
  exact (hu.2 _ (projCarrier A.Ω y).2).symm

/-- Exact continuous-time EOT coupling measure `π_t = π'(x, y) exp(φ_t(x) + ψ_t(y)) (vol × vol)`.
-/
def exactCouplingMeasure {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    Measure (Euclid d × Euclid d) :=
  (A.Ω.vol.prod A.Ω.vol).withDensity fun z ↦ ENNReal.ofReal (eotCouplingDensity A t z)

/-- Unfolding identity for `exactCouplingMeasure`. -/
theorem exactCouplingMeasure_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    exactCouplingMeasure A t =
      (A.Ω.vol.prod A.Ω.vol).withDensity fun z ↦ ENNReal.ofReal (eotCouplingDensity A t z) := by
  rfl

private lemma π0Measure_eq {d : ℕ} (A : TransferAssumptions d) :
    A.ref.π0Measure =
      (A.Ω.vol.prod A.Ω.vol).withDensity fun z ↦ ENNReal.ofReal (A.ref.π0Density z) := by rfl

/-- `exactCouplingMeasure A t` equals `A.ref.π0Measure.withDensity (exp (φ_t + ψ_t))`. -/
theorem exactCouplingMeasure_eq_withDensity {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    exactCouplingMeasure A t =
      A.ref.π0Measure.withDensity
        fun z ↦ ENNReal.ofReal (Real.exp (relPotPhi A t z.1 + relPotPsi A t z.2)) := by
  have hm : Measurable fun z : Euclid d × Euclid d ↦
      Real.exp (relPotPhi A t z.1 + relPotPsi A t z.2) :=
    (Real.continuous_exp.comp (((continuous_relPotPhi A t).comp continuous_fst).add
      ((continuous_relPotPsi A t).comp continuous_snd))).measurable
  rw [exactCouplingMeasure_def, π0Measure_eq A,
    ← withDensity_mul (A.Ω.vol.prod A.Ω.vol) A.ref.π0_measurable.ennreal_ofReal hm.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  rw [CompactStateSpace.vol_def, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (A.Ω.measurableSet.prod A.Ω.measurableSet)] with z hz
  simp only [Pi.mul_apply, eotCouplingDensity_apply]
  exact ENNReal.ofReal_mul (A.ref.π0_pos z.1 hz.1 z.2 hz.2).le

private lemma lintegral_slice_ofReal_eq {d : ℕ} (Ω : CompactStateSpace d) {g : Euclid d → ℝ}
    (hg : Measurable g) (hpos : ∀ z ∈ Ω.carrier, 0 < g z) {B : ℝ}
    (hB : ∀ z ∈ Ω.carrier, g z ≤ B) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂Ω.vol = ENNReal.ofReal (∫ z in Ω.carrier, g z) := by
  have hint : Integrable g Ω.vol := by
    refine Integrable.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem Ω.measurableSet] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (hpos z hz)]; exact hB z hz
  have hnn : 0 ≤ᵐ[Ω.vol] g := by
    filter_upwards [ae_restrict_mem Ω.measurableSet] with z hz using (hpos z hz).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]; rfl

/-- `exactCouplingMeasure A t` is a coupling (`TauCeti.IsCoupling`) of `μMeasure A t` and
`νMeasure A t` for every `t ∈ [0, 1]`. -/
theorem isCoupling_exactCouplingMeasure {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsCoupling (exactCouplingMeasure A t) (μMeasure A t) (νMeasure A t) := by
  have hmeas_pot : Measurable fun z : Euclid d × Euclid d ↦
      Real.exp (relPotPhi A t z.1 + relPotPsi A t z.2) :=
    (Real.continuous_exp.comp (((continuous_relPotPhi A t).comp continuous_fst).add
      ((continuous_relPotPsi A t).comp continuous_snd))).measurable
  have hf_meas : Measurable fun z : Euclid d × Euclid d ↦
      ENNReal.ofReal (eotCouplingDensity A t z) :=
    (A.ref.π0_measurable.mul hmeas_pot).ennreal_ofReal
  obtain ⟨Mφ, hMφ⟩ := A.Ω.isCompact.exists_bound_of_continuousOn
    (continuous_relPotPhi A t).continuousOn
  obtain ⟨Mψ, hMψ⟩ := A.Ω.isCompact.exists_bound_of_continuousOn
    (continuous_relPotPsi A t).continuousOn
  have hB : ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      eotCouplingDensity A t (x, y) ≤ Real.exp A.ref.C_OT * Real.exp (Mφ + Mψ) :=
    fun x hx y hy ↦ by
      rw [eotCouplingDensity_apply]
      have hφx : relPotPhi A t x ≤ Mφ := by
        simpa [Real.norm_eq_abs] using (le_abs_self _).trans (by
          rw [← Real.norm_eq_abs]; exact hMφ x hx)
      have hψy : relPotPsi A t y ≤ Mψ := by
        simpa [Real.norm_eq_abs] using (le_abs_self _).trans (by
          rw [← Real.norm_eq_abs]; exact hMψ y hy)
      exact mul_le_mul (A.ref.exp_neg_le_π0_and_le_exp hx hy).2
        (Real.exp_le_exp.mpr (add_le_add hφx hψy)) (Real.exp_pos _).le (Real.exp_pos _).le
  refine TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod
    (fun s hs ↦ ?_) (fun u hu ↦ ?_)
  · rw [exactCouplingMeasure_def, μMeasure_def, withDensity_apply _ (hs.prod MeasurableSet.univ),
      withDensity_apply _ hs, setLIntegral_prod _ hf_meas.aemeasurable.restrict]
    simp_rw [Measure.restrict_univ]; refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [ae_restrict_mem A.Ω.measurableSet] with x hx _
    have hm : Measurable fun y ↦ eotCouplingDensity A t (x, y) :=
      (A.ref.π0_measurable.comp (Measurable.prodMk measurable_const measurable_id)).mul
        (hmeas_pot.comp (Measurable.prodMk measurable_const measurable_id))
    rw [lintegral_slice_ofReal_eq A.Ω hm
      (fun y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _))
      (fun y hy ↦ hB x hx y hy), eotCouplingDensity_marginal_fst A ht hx]
  · rw [exactCouplingMeasure_def, νMeasure_def, withDensity_apply _ (MeasurableSet.univ.prod hu),
      withDensity_apply _ hu, setLIntegral_prod_symm _ hf_meas.aemeasurable.restrict]
    simp_rw [Measure.restrict_univ]; refine setLIntegral_congr_fun_ae hu ?_
    filter_upwards [ae_restrict_mem A.Ω.measurableSet] with y hy _
    have hm : Measurable fun x ↦ eotCouplingDensity A t (x, y) :=
      (A.ref.π0_measurable.comp (Measurable.prodMk measurable_id measurable_const)).mul
        (hmeas_pot.comp (Measurable.prodMk measurable_id measurable_const))
    rw [lintegral_slice_ofReal_eq A.Ω hm
      (fun x hx ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _))
      (fun x hx ↦ hB x hx y hy), eotCouplingDensity_marginal_snd A ht hy]

/-- `exactCouplingMeasure A t` is a probability measure for every `t ∈ [0, 1]`. -/
theorem isProbabilityMeasure_exactCouplingMeasure {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (exactCouplingMeasure A t) := by
  have := isProbabilityMeasure_μMeasure A ht
  have := isProbabilityMeasure_νMeasure A ht
  exact (isCoupling_exactCouplingMeasure A ht).isProbabilityMeasure

/-- `exactCouplingMeasure A t` assigns zero measure outside `A.Ω.carrier ×ˢ A.Ω.carrier`. -/
theorem exactCouplingMeasure_compl_eq_zero {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    exactCouplingMeasure A t (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0 := by
  rw [exactCouplingMeasure_def, CompactStateSpace.vol_def, Measure.prod_restrict,
    withDensity_apply _ (A.Ω.measurableSet.prod A.Ω.measurableSet).compl,
    Measure.restrict_restrict (A.Ω.measurableSet.prod A.Ω.measurableSet).compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- At `t = 0`, `exactCouplingMeasure A 0 = A.ref.π0Measure`. -/
@[simp] theorem exactCouplingMeasure_zero {d : ℕ} (A : TransferAssumptions d) :
    exactCouplingMeasure A 0 = A.ref.π0Measure := by
  rw [exactCouplingMeasure_eq_withDensity]
  simp only [relPotPhi_zero, relPotPsi_zero, add_zero, Real.exp_zero, ENNReal.ofReal_one]
  exact MeasureTheory.withDensity_one

/-- **Dynamic Schrödinger / KL optimality of `exactCouplingMeasure A t`**: for every `t ∈ [0, 1]`,
`exactCouplingMeasure A t` uniquely minimizes `klDiv · A.ref.π0Measure` among all couplings of
`(μMeasure A t, νMeasure A t)`. -/
theorem exactCouplingMeasure_minimizes_klDiv {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (exactCouplingMeasure A t) A.ref.π0Measure =
        TauCeti.schroedingerValue A.ref.π0Measure (μMeasure A t) (νMeasure A t) ∧
      ∀ γ : Measure (Euclid d × Euclid d),
        TauCeti.IsCoupling γ (μMeasure A t) (νMeasure A t) →
        klDiv γ A.ref.π0Measure =
          TauCeti.schroedingerValue A.ref.π0Measure (μMeasure A t) (νMeasure A t) →
        γ = exactCouplingMeasure A t := by
  have := isProbabilityMeasure_μMeasure A ht
  have := isProbabilityMeasure_νMeasure A ht
  have hφ_int : Integrable (relPotPhi A t) (μMeasure A t) := by
    obtain ⟨M, hM⟩ := A.Ω.isCompact.exists_bound_of_continuousOn
      (continuous_relPotPhi A t).continuousOn
    refine Integrable.of_bound (continuous_relPotPhi A t).aestronglyMeasurable M ?_
    have hsupp : μMeasure A t A.Ω.carrierᶜ = 0 := by
      rw [μMeasure_def, CompactStateSpace.vol_def, withDensity_apply _ A.Ω.measurableSet.compl,
        Measure.restrict_restrict A.Ω.measurableSet.compl, compl_inter_self, Measure.restrict_empty,
        lintegral_zero_measure]
    exact (ae_iff.mpr hsupp).mono fun x hx ↦ hM x hx
  have hψ_int : Integrable (relPotPsi A t) (νMeasure A t) := by
    obtain ⟨M, hM⟩ := A.Ω.isCompact.exists_bound_of_continuousOn
      (continuous_relPotPsi A t).continuousOn
    refine Integrable.of_bound (continuous_relPotPsi A t).aestronglyMeasurable M ?_
    have hsupp : νMeasure A t A.Ω.carrierᶜ = 0 := by
      rw [νMeasure_def, CompactStateSpace.vol_def, withDensity_apply _ A.Ω.measurableSet.compl,
        Measure.restrict_restrict A.Ω.measurableSet.compl, compl_inter_self, Measure.restrict_empty,
        lintegral_zero_measure]
    exact (ae_iff.mpr hsupp).mono fun y hy ↦ hM y hy
  exact isCoupling_tilt_minimizes_klDiv (isCoupling_exactCouplingMeasure A ht)
    (exactCouplingMeasure_eq_withDensity A t) (continuous_relPotPhi A t).measurable
    (continuous_relPotPsi A t).measurable hφ_int hψ_int

/-! ### 2. Uniform `L^∞`, spatial Lipschitz, temporal Lipschitz, and Rademacher bounds -/

/-- Explicit uniform `L^∞` bound constant `6(C_μν + C_uv) + 5 C_OT` for `(φ_t, ψ_t)` on
`A.Ω.carrier`. -/
def relPotSupBound {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  6 * (A.ref.C_μν + A.vel.C_uv) + 5 * A.ref.C_OT

/-- Unfolding identity for `relPotSupBound`. -/
theorem relPotSupBound_def {d : ℕ} (A : TransferAssumptions d) :
    relPotSupBound A = 6 * (A.ref.C_μν + A.vel.C_uv) + 5 * A.ref.C_OT := by rfl

/-- Nonnegativity of `relPotSupBound A`. -/
theorem relPotSupBound_nonneg {d : ℕ} (A : TransferAssumptions d) : 0 ≤ relPotSupBound A := by
  rw [relPotSupBound_def]
  have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; have := A.ref.hC_OT_nonneg
  positivity

/-- Uniform spatial Lipschitz constant `scoreBound A + C_OT` for `φ_t` and `ψ_t`. -/
def relPotLipBound {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  scoreBound A + A.ref.C_OT

/-- Unfolding identity for `relPotLipBound`. -/
theorem relPotLipBound_def {d : ℕ} (A : TransferAssumptions d) :
    relPotLipBound A = scoreBound A + A.ref.C_OT := by rfl

/-- Nonnegativity of `relPotLipBound A`. -/
theorem relPotLipBound_nonneg {d : ℕ} (A : TransferAssumptions d) : 0 ≤ relPotLipBound A :=
  add_nonneg (scoreBound_nonneg A) A.ref.hC_OT_nonneg

private lemma abs_log_vol_le {d : ℕ} (A : TransferAssumptions d) :
    |Real.log (A.Ω.vol.real Set.univ)| ≤ A.ref.C_μν + A.vel.C_uv := by
  have hmass := νDensity_mass_one A zero_mem_Icc01
  have hV_eq : A.Ω.vol.real Set.univ = volume.real A.Ω.carrier := by
    simp [CompactStateSpace.vol_def, Measure.real]
  have hlo : cνMin A * A.Ω.vol.real Set.univ ≤ 1 := by
    calc cνMin A * A.Ω.vol.real Set.univ
        = ∫ _y in A.Ω.carrier, cνMin A := by rw [setIntegral_const, smul_eq_mul, hV_eq, mul_comm]
      _ ≤ ∫ y in A.Ω.carrier, νDensity A 0 y := setIntegral_mono_on
          (integrableOn_const A.Ω.volume_lt_top.ne)
          ((contDiff_one_νDensity A zero_mem_Icc01).continuous.continuousOn.integrableOn_compact
            A.Ω.isCompact) A.Ω.measurableSet fun y hy ↦ (density_bounds A zero_mem_Icc01 hy).2.2.1
      _ = 1 := hmass
  have hhi : 1 ≤ cνMax A * A.Ω.vol.real Set.univ := by
    calc (1 : ℝ) = ∫ y in A.Ω.carrier, νDensity A 0 y := hmass.symm
      _ ≤ ∫ _y in A.Ω.carrier, cνMax A := setIntegral_mono_on
          ((contDiff_one_νDensity A zero_mem_Icc01).continuous.continuousOn.integrableOn_compact
            A.Ω.isCompact) (integrableOn_const A.Ω.volume_lt_top.ne)
          A.Ω.measurableSet fun y hy ↦ (density_bounds A zero_mem_Icc01 hy).2.2.2
      _ = cνMax A * A.Ω.vol.real Set.univ := by
          rw [setIntegral_const, smul_eq_mul, hV_eq, mul_comm]
  have hV_pos : 0 < A.Ω.vol.real Set.univ := A.Ω.vol_univ_pos
  have h1 : A.Ω.vol.real Set.univ ≤ Real.exp (A.ref.C_μν + A.vel.C_uv) := by
    calc A.Ω.vol.real Set.univ ≤ 1 / cνMin A := by
          rw [le_div_iff₀ (cνMin_pos A)]; linarith
      _ = Real.exp (A.ref.C_μν + A.vel.C_uv) := by
          rw [one_div, cνMin_def, Real.exp_neg, inv_inv]
  have h2 : Real.exp (-(A.ref.C_μν + A.vel.C_uv)) ≤ A.Ω.vol.real Set.univ := by
    calc Real.exp (-(A.ref.C_μν + A.vel.C_uv)) = 1 / cνMax A := by
          rw [one_div, cνMax_def, Real.exp_neg]
      _ ≤ A.Ω.vol.real Set.univ := by
          rw [div_le_iff₀ (cνMax_pos A)]; linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
  · simpa only [Real.log_exp] using Real.log_le_log hV_pos h1

/-- **Uniform `L^∞` and spatial Lipschitz regularity of relative potentials**
(`lem:phi_psi_regularity`): for every `t ∈ [0, 1]`:
- `supNormOn A.Ω.carrier (relPotPhi A t) + supNormOn A.Ω.carrier (relPotPsi A t) ≤
    relPotSupBound A`,
- `relPotPhi A t` and `relPotPsi A t` are globally `(relPotLipBound A)`-Lipschitz (and hence have
  `lipConstOn A.Ω.carrier ≤ relPotLipBound A`). -/
theorem phi_psi_regularity {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    supNormOn A.Ω.carrier (relPotPhi A t) + supNormOn A.Ω.carrier (relPotPsi A t) ≤
        relPotSupBound A ∧
      LipschitzWith (Real.toNNReal (relPotLipBound A)) (relPotPhi A t) ∧
      LipschitzWith (Real.toNNReal (relPotLipBound A)) (relPotPsi A t) ∧
      lipConstOn A.Ω.carrier (relPotPhi A t) ≤ relPotLipBound A ∧
      lipConstOn A.Ω.carrier (relPotPsi A t) ≤ relPotLipBound A := by
  have hφ_cont : ContinuousOn (relPotPhi A t) A.Ω.carrier :=
    (continuous_relPotPhi A t).continuousOn
  have hψ_cont : ContinuousOn (relPotPsi A t) A.Ω.carrier :=
    (continuous_relPotPsi A t).continuousOn
  have hV_pos : 0 < A.Ω.vol.real Set.univ := A.Ω.vol_univ_pos
  have hV_eq : A.Ω.vol.real Set.univ = volume.real A.Ω.carrier := by
    simp [CompactStateSpace.vol_def, Measure.real]
  have hosc_ψ : oscOn A.Ω.carrier (relPotPsi A t) ≤
      2 * (A.ref.C_μν + A.vel.C_uv) + 2 * A.ref.C_OT := by
    refine oscOn_le_of_forall_sub_le A.Ω hψ_cont fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [relPotPsi_sinkhorn A ht hy₁, relPotPsi_sinkhorn A ht hy₂]
    have hlogν := abs_sub_le_iff.mp ((abs_sub _ _).trans (add_le_add
      (abs_logνDensity_le A ht hy₁) (abs_logνDensity_le A ht hy₂)))
    have hI_pos (y : Euclid d) (hy : y ∈ A.Ω.carrier) :
        0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) :=
      integral_pos_of_continuousOn_pos A.Ω
        ((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp_continuousOn hφ_cont))
        fun x hx ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
    have hI_ratio :
        ∫ x in A.Ω.carrier, A.ref.π0Density (x, y₂) * Real.exp (relPotPhi A t x) ≤
          Real.exp (2 * A.ref.C_OT) *
            ∫ x in A.Ω.carrier, A.ref.π0Density (x, y₁) * Real.exp (relPotPhi A t x) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy₂⟩).mul (Real.continuous_exp.comp_continuousOn
            hφ_cont)).integrableOn_compact A.Ω.isCompact)
        ((((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy₁⟩).mul (Real.continuous_exp.comp_continuousOn
            hφ_cont)).integrableOn_compact A.Ω.isCompact).const_mul _)
        A.Ω.measurableSet fun x hx ↦ ?_
      have hb2 := (A.ref.exp_neg_le_π0_and_le_exp hx hy₂).2
      have hb1 := (A.ref.exp_neg_le_π0_and_le_exp hx hy₁).1
      calc A.ref.π0Density (x, y₂) * Real.exp (relPotPhi A t x)
          ≤ Real.exp A.ref.C_OT * Real.exp (relPotPhi A t x) :=
            mul_le_mul_of_nonneg_right hb2 (Real.exp_pos _).le
        _ = (Real.exp (2 * A.ref.C_OT) * Real.exp (-A.ref.C_OT)) * Real.exp (relPotPhi A t x) := by
            rw [← Real.exp_add (2 * A.ref.C_OT) (-A.ref.C_OT)]
            congr 2; ring
        _ = Real.exp (2 * A.ref.C_OT) * (Real.exp (-A.ref.C_OT) * Real.exp (relPotPhi A t x)) := by
            ring
        _ ≤ Real.exp (2 * A.ref.C_OT) * (A.ref.π0Density (x, y₁) * Real.exp (relPotPhi A t x)) := by
            gcongr
    have hlog_I := Real.log_le_log (hI_pos y₂ hy₂) hI_ratio
    rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos y₁ hy₁).ne', Real.log_exp] at hlog_I
    linarith [hlogν.1]
  have hν_cont : ContinuousOn (νDensity A t) A.Ω.carrier :=
    (contDiff_one_νDensity A ht).continuous.continuousOn
  have hsup_ψ : supNormOn A.Ω.carrier (relPotPsi A t) ≤
      2 * (A.ref.C_μν + A.vel.C_uv) + 2 * A.ref.C_OT := by
    have h0 := supNormOn_sub_le_oscOn_of_gauge_eq_one A.Ω (δ := 0) hν_cont hν_cont
      (fun y _ ↦ νDensity_pos A t y) (fun y _ ↦ νDensity_pos A t y)
      hψ_cont (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) A.Ω.carrier)
      (fun y _ ↦ by simp) (relPotPsi_gauge A ht)
      (by simp only [Real.exp_zero, one_mul, νDensity_mass_one A ht])
    have hsub0 : relPotPsi A t - (fun _ ↦ (0 : ℝ)) = relPotPsi A t := sub_zero _
    rw [hsub0, zero_add] at h0
    exact h0.trans hosc_ψ
  have hMψ : ∀ y ∈ A.Ω.carrier, |relPotPsi A t y| ≤
      2 * (A.ref.C_μν + A.vel.C_uv) + 2 * A.ref.C_OT := fun y hy ↦ by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hψ_cont hy
    rw [Real.norm_eq_abs] at h; exact h.trans hsup_ψ
  have hsup_φ : supNormOn A.Ω.carrier (relPotPhi A t) ≤
      4 * (A.ref.C_μν + A.vel.C_uv) + 3 * A.ref.C_OT := by
    have hC0 : 0 ≤ 4 * (A.ref.C_μν + A.vel.C_uv) + 3 * A.ref.C_OT := by
      have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; have := A.ref.hC_OT_nonneg
      positivity
    refine supNormOn_le_of_forall_le hC0 fun x hx ↦ ?_
    rw [Real.norm_eq_abs, relPotPhi_sinkhorn A ht hx]
    set Sψ := 2 * (A.ref.C_μν + A.vel.C_uv) + 2 * A.ref.C_OT
    have hI_pos : 0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) :=
      integral_pos_of_continuousOn_pos A.Ω
        ((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp_continuousOn hψ_cont))
        fun y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
    have hI_lo : Real.exp (-A.ref.C_OT - Sψ) * A.Ω.vol.real Set.univ ≤
        ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) := by
      rw [hV_eq, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const A.Ω.volume_lt_top.ne)
        (((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩).mul
          (Real.continuous_exp.comp_continuousOn hψ_cont)).integrableOn_compact
          A.Ω.isCompact) A.Ω.measurableSet fun y hy ↦ ?_
      rw [sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul (A.ref.exp_neg_le_π0_and_le_exp hx hy).1
        (Real.exp_le_exp.mpr (abs_le.mp (hMψ y hy)).1) (Real.exp_pos _).le
        (A.ref.π0_pos x hx y hy).le
    have hI_hi : ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) ≤
        Real.exp (A.ref.C_OT + Sψ) * A.Ω.vol.real Set.univ := by
      rw [hV_eq, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on
        (((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩).mul
          (Real.continuous_exp.comp_continuousOn hψ_cont)).integrableOn_compact
          A.Ω.isCompact) (integrableOn_const A.Ω.volume_lt_top.ne) A.Ω.measurableSet
        fun y hy ↦ ?_
      rw [Real.exp_add]
      exact mul_le_mul (A.ref.exp_neg_le_π0_and_le_exp hx hy).2
        (Real.exp_le_exp.mpr (abs_le.mp (hMψ y hy)).2) (Real.exp_pos _).le (Real.exp_pos _).le
    have hlog_I : |Real.log (∫ y in A.Ω.carrier,
          A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y))| ≤
        A.ref.C_OT + Sψ + (A.ref.C_μν + A.vel.C_uv) := by
      have hV := abs_le.mp (abs_log_vol_le A)
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hV_pos) hI_lo
        rw [Real.log_mul (Real.exp_pos _).ne' hV_pos.ne', Real.log_exp] at h1
        linarith [hV.1]
      · have h2 := Real.log_le_log hI_pos hI_hi
        rw [Real.log_mul (Real.exp_pos _).ne' hV_pos.ne', Real.log_exp] at h2
        linarith [hV.2]
    exact (abs_sub _ _).trans ((add_le_add (abs_logμDensity_le A ht hx) hlog_I).trans_eq (by ring))
  have hsup_tot : supNormOn A.Ω.carrier (relPotPhi A t) +
      supNormOn A.Ω.carrier (relPotPsi A t) ≤ relPotSupBound A := by
    rw [relPotSupBound_def]; linarith
  have hlip_φ_on : ∀ x₁ ∈ A.Ω.carrier, ∀ x₂ ∈ A.Ω.carrier,
      |relPotPhi A t x₁ - relPotPhi A t x₂| ≤ relPotLipBound A * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ ↦ by
    rw [relPotPhi_sinkhorn A ht hx₁, relPotPhi_sinkhorn A ht hx₂]
    have hI_pos (x : Euclid d) (hx : x ∈ A.Ω.carrier) :
        0 < ∫ y in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPsi A t y) :=
      integral_pos_of_continuousOn_pos A.Ω
        ((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp_continuousOn hψ_cont))
        fun y hy ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
    have hlog_π (u v : Euclid d) (hu : u ∈ A.Ω.carrier) (hv : v ∈ A.Ω.carrier) :
        ∫ y in A.Ω.carrier, A.ref.π0Density (u, y) * Real.exp (relPotPsi A t y) ≤
          Real.exp (A.ref.C_OT * ‖u - v‖) *
            ∫ y in A.Ω.carrier, A.ref.π0Density (v, y) * Real.exp (relPotPsi A t y) := by
      have hdist_uv : ∀ y ∈ A.Ω.carrier, |Real.log (A.ref.π0Density (u, y)) -
          Real.log (A.ref.π0Density (v, y))| ≤ A.ref.C_OT * ‖u - v‖ := fun y hy ↦ by
        have h := A.ref.abs_log_π0_sub_le (z₁ := (u, y)) (z₂ := (v, y)) ⟨hu, hy⟩ ⟨hv, hy⟩
        rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm] at h
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hu, hy⟩).mul (Real.continuous_exp.comp_continuousOn
            hψ_cont)).integrableOn_compact A.Ω.isCompact)
        ((((A.ref.continuousOn_π0.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hy ↦ ⟨hv, hy⟩).mul (Real.continuous_exp.comp_continuousOn
            hψ_cont)).integrableOn_compact A.Ω.isCompact).const_mul _)
        A.Ω.measurableSet fun y hy ↦ ?_
      have hle := (abs_le.mp (hdist_uv y hy)).2
      have hexp : A.ref.π0Density (u, y) ≤
          Real.exp (A.ref.C_OT * ‖u - v‖) * A.ref.π0Density (v, y) := by
        have hlog : Real.log (A.ref.π0Density (u, y)) ≤
            Real.log (Real.exp (A.ref.C_OT * ‖u - v‖) * A.ref.π0Density (v, y)) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (A.ref.π0_pos v hv y hy).ne', Real.log_exp]
          linarith
        exact (Real.log_le_log_iff (A.ref.π0_pos u hu y hy)
          (mul_pos (Real.exp_pos _) (A.ref.π0_pos v hv y hy))).mp hlog
      calc A.ref.π0Density (u, y) * Real.exp (relPotPsi A t y)
          ≤ (Real.exp (A.ref.C_OT * ‖u - v‖) * A.ref.π0Density (v, y)) *
              Real.exp (relPotPsi A t y) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp (A.ref.C_OT * ‖u - v‖) *
              (A.ref.π0Density (v, y) * Real.exp (relPotPsi A t y)) := by ring
    have hlog_diff :
        |Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x₁, y) * Real.exp (relPotPsi A t y)) -
          Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x₂, y) * Real.exp (relPotPsi A t y))| ≤
        A.ref.C_OT * ‖x₁ - x₂‖ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h := Real.log_le_log (hI_pos x₂ hx₂) (hlog_π x₂ x₁ hx₂ hx₁)
        rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos x₁ hx₁).ne', Real.log_exp, norm_sub_rev] at h
        linarith
      · have h := Real.log_le_log (hI_pos x₁ hx₁) (hlog_π x₁ x₂ hx₁ hx₂)
        rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos x₂ hx₂).ne', Real.log_exp] at h
        linarith
    have hsub : (logμDensity A t x₁ -
          Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x₁, y) * Real.exp (relPotPsi A t y))) -
        (logμDensity A t x₂ -
          Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x₂, y) * Real.exp (relPotPsi A t y))) =
        (logμDensity A t x₁ - logμDensity A t x₂) -
          (Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x₁, y) * Real.exp (relPotPsi A t y)) -
            Real.log (∫ y in A.Ω.carrier, A.ref.π0Density (x₂, y) *
              Real.exp (relPotPsi A t y))) := by ring
    rw [hsub, relPotLipBound_def]
    exact (abs_sub _ _).trans ((add_le_add (abs_logμDensity_sub_le A ht hx₁ hx₂) hlog_diff).trans_eq
      (by ring))
  have hlip_ψ_on : ∀ y₁ ∈ A.Ω.carrier, ∀ y₂ ∈ A.Ω.carrier,
      |relPotPsi A t y₁ - relPotPsi A t y₂| ≤ relPotLipBound A * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    rw [relPotPsi_sinkhorn A ht hy₁, relPotPsi_sinkhorn A ht hy₂]
    have hI_pos (y : Euclid d) (hy : y ∈ A.Ω.carrier) :
        0 < ∫ x in A.Ω.carrier, A.ref.π0Density (x, y) * Real.exp (relPotPhi A t x) :=
      integral_pos_of_continuousOn_pos A.Ω
        ((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hy⟩).mul (Real.continuous_exp.comp_continuousOn hφ_cont))
        fun x hx ↦ mul_pos (A.ref.π0_pos x hx y hy) (Real.exp_pos _)
    have hlog_π (u v : Euclid d) (hu : u ∈ A.Ω.carrier) (hv : v ∈ A.Ω.carrier) :
        ∫ x in A.Ω.carrier, A.ref.π0Density (x, u) * Real.exp (relPotPhi A t x) ≤
          Real.exp (A.ref.C_OT * ‖u - v‖) *
            ∫ x in A.Ω.carrier, A.ref.π0Density (x, v) * Real.exp (relPotPhi A t x) := by
      have hdist_uv : ∀ x ∈ A.Ω.carrier, |Real.log (A.ref.π0Density (x, u)) -
          Real.log (A.ref.π0Density (x, v))| ≤ A.ref.C_OT * ‖u - v‖ := fun x hx ↦ by
        have h := A.ref.abs_log_π0_sub_le (z₁ := (x, u)) (z₂ := (x, v)) ⟨hx, hu⟩ ⟨hx, hv⟩
        rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hu⟩).mul (Real.continuous_exp.comp_continuousOn
            hφ_cont)).integrableOn_compact A.Ω.isCompact)
        ((((A.ref.continuousOn_π0.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hx ↦ ⟨hx, hv⟩).mul (Real.continuous_exp.comp_continuousOn
            hφ_cont)).integrableOn_compact A.Ω.isCompact).const_mul _)
        A.Ω.measurableSet fun x hx ↦ ?_
      have hle := (abs_le.mp (hdist_uv x hx)).2
      have hexp : A.ref.π0Density (x, u) ≤
          Real.exp (A.ref.C_OT * ‖u - v‖) * A.ref.π0Density (x, v) := by
        have hlog : Real.log (A.ref.π0Density (x, u)) ≤
            Real.log (Real.exp (A.ref.C_OT * ‖u - v‖) * A.ref.π0Density (x, v)) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (A.ref.π0_pos x hx v hv).ne', Real.log_exp]
          linarith
        exact (Real.log_le_log_iff (A.ref.π0_pos x hx u hu)
          (mul_pos (Real.exp_pos _) (A.ref.π0_pos x hx v hv))).mp hlog
      calc A.ref.π0Density (x, u) * Real.exp (relPotPhi A t x)
          ≤ (Real.exp (A.ref.C_OT * ‖u - v‖) * A.ref.π0Density (x, v)) *
              Real.exp (relPotPhi A t x) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp (A.ref.C_OT * ‖u - v‖) *
              (A.ref.π0Density (x, v) * Real.exp (relPotPhi A t x)) := by ring
    have hlog_diff :
        |Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y₁) * Real.exp (relPotPhi A t x)) -
          Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y₂) * Real.exp (relPotPhi A t x))| ≤
        A.ref.C_OT * ‖y₁ - y₂‖ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h := Real.log_le_log (hI_pos y₂ hy₂) (hlog_π y₂ y₁ hy₂ hy₁)
        rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos y₁ hy₁).ne', Real.log_exp, norm_sub_rev] at h
        linarith
      · have h := Real.log_le_log (hI_pos y₁ hy₁) (hlog_π y₁ y₂ hy₁ hy₂)
        rw [Real.log_mul (Real.exp_pos _).ne' (hI_pos y₂ hy₂).ne', Real.log_exp] at h
        linarith
    have hsub : (logνDensity A t y₁ -
          Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y₁) * Real.exp (relPotPhi A t x))) -
        (logνDensity A t y₂ -
          Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y₂) * Real.exp (relPotPhi A t x))) =
        (logνDensity A t y₁ - logνDensity A t y₂) -
          (Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y₁) * Real.exp (relPotPhi A t x)) -
            Real.log (∫ x in A.Ω.carrier, A.ref.π0Density (x, y₂) *
              Real.exp (relPotPhi A t x))) := by ring
    rw [hsub, relPotLipBound_def]
    exact (abs_sub _ _).trans ((add_le_add (abs_logνDensity_sub_le A ht hy₁ hy₂) hlog_diff).trans_eq
      (by ring))
  have hL0 := relPotLipBound_nonneg A
  have hproj_lip := lipschitzWith_projCarrier A.Ω
  have hlip_φ : LipschitzWith (Real.toNNReal (relPotLipBound A)) (relPotPhi A t) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq, ← relPotPhi_projCarrier A t x₁,
      ← relPotPhi_projCarrier A t x₂]
    refine (hlip_φ_on _ (projCarrier A.Ω x₁).2 _ (projCarrier A.Ω x₂).2).trans
      (mul_le_mul_of_nonneg_left ?_ hL0)
    simpa [dist_eq_norm] using hproj_lip.dist_le_mul x₁ x₂
  have hlip_ψ : LipschitzWith (Real.toNNReal (relPotLipBound A)) (relPotPsi A t) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq, ← relPotPsi_projCarrier A t y₁,
      ← relPotPsi_projCarrier A t y₂]
    refine (hlip_ψ_on _ (projCarrier A.Ω y₁).2 _ (projCarrier A.Ω y₂).2).trans
      (mul_le_mul_of_nonneg_left ?_ hL0)
    simpa [dist_eq_norm] using hproj_lip.dist_le_mul y₁ y₂
  refine ⟨hsup_tot, hlip_φ, hlip_ψ, ?_, ?_⟩
  · exact (bddAbove_and_lipConstOn_le hL0 fun x₁ hx₁ x₂ hx₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hlip_φ_on x₁ hx₁ x₂ hx₂).2
  · exact (bddAbove_and_lipConstOn_le hL0 fun y₁ hy₁ y₂ hy₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hlip_ψ_on y₁ hy₁ y₂ hy₂).2

/-- Explicit temporal Lipschitz constant for relative potentials, depending **exclusively** on
`(C_OT, C_uv, C_μν)`. Defined as `2 * L_single` so each individual potential has constant
`relPotTimeLipConst / 2` and their sum has constant `relPotTimeLipConst`. -/
def relPotTimeLipConst (C_OT C_uv C_μν : ℝ) : ℝ :=
  let scoreB := (C_μν + C_uv) * Real.exp C_uv
  let forceB := C_uv * (1 + scoreB)
  let logTimeB := 2 * forceB
  let ρ := sinkhornContractRate C_OT
  2 * (2 * forceB + 2 * logTimeB / (1 - ρ))

/-- Unfolding identity for `relPotTimeLipConst`. -/
theorem relPotTimeLipConst_def (C_OT C_uv C_μν : ℝ) :
    relPotTimeLipConst C_OT C_uv C_μν =
      2 * (2 * (C_uv * (1 + (C_μν + C_uv) * Real.exp C_uv)) +
        2 * (2 * (C_uv * (1 + (C_μν + C_uv) * Real.exp C_uv))) /
          (1 - sinkhornContractRate C_OT)) := by rfl

/-- Temporal Lipschitz bound constant `relPotTimeLipBound A` depending only on `C_OT, C_uv, C_μν`.
-/
def relPotTimeLipBound {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  relPotTimeLipConst A.ref.C_OT A.vel.C_uv A.ref.C_μν

/-- Explicit dependence of `relPotTimeLipBound A` solely on `C_OT, C_uv, C_μν`. -/
theorem relPotTimeLipBound_def {d : ℕ} (A : TransferAssumptions d) :
    relPotTimeLipBound A = relPotTimeLipConst A.ref.C_OT A.vel.C_uv A.ref.C_μν := by rfl

/-- Nonnegativity of `relPotTimeLipBound A`. -/
theorem relPotTimeLipBound_nonneg {d : ℕ} (A : TransferAssumptions d) :
    0 ≤ relPotTimeLipBound A := by
  rw [relPotTimeLipBound_def, relPotTimeLipConst_def]
  have h1 : 0 ≤ A.ref.C_μν := A.ref.hC_μν_nonneg
  have h2 : 0 ≤ A.vel.C_uv := A.vel.hC_uv_nonneg
  have hρ : sinkhornContractRate A.ref.C_OT < 1 := sinkhornContractRate_lt_one A.ref.hC_OT_nonneg
  have h1ρ : 0 < 1 - sinkhornContractRate A.ref.C_OT := sub_pos.mpr hρ
  positivity

/-- **Time-Lipschitz regularity of relative potentials** (`prop:pot_Lip_time_Linfty`): for all
`r, t ∈ [0, 1]` (and all `r, t : ℝ` under `[0, 1]` clamping):
- `supNormOn A.Ω.carrier (relPotPhi A r - relPotPhi A t) ≤ (relPotTimeLipBound A / 2) * |r - t|`,
- `supNormOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) ≤ (relPotTimeLipBound A / 2) * |r - t|`,
- `supNormOn A.Ω.carrier (relPotPhi A r - relPotPhi A t) +
    supNormOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) ≤ relPotTimeLipBound A * |r - t|`. -/
theorem pot_lip_time_linfty {d : ℕ} (A : TransferAssumptions d) (r t : ℝ) :
    supNormOn A.Ω.carrier (fun x ↦ relPotPhi A r x - relPotPhi A t x) ≤
        (relPotTimeLipBound A / 2) * |r - t| ∧
      supNormOn A.Ω.carrier (fun y ↦ relPotPsi A r y - relPotPsi A t y) ≤
        (relPotTimeLipBound A / 2) * |r - t| ∧
      supNormOn A.Ω.carrier (fun x ↦ relPotPhi A r x - relPotPhi A t x) +
        supNormOn A.Ω.carrier (fun y ↦ relPotPsi A r y - relPotPsi A t y) ≤
          relPotTimeLipBound A * |r - t| := by
  set ρ := sinkhornContractRate A.ref.C_OT
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (sinkhornContractRate_lt_one A.ref.hC_OT_nonneg)
  set r₀ := clamp01 r; set t₀ := clamp01 t
  have hr₀ : r₀ ∈ Icc (0 : ℝ) 1 := clamp01_mem r
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := clamp01_mem t
  have hrt_le : |r₀ - t₀| ≤ |r - t| := abs_clamp01_sub_le r t
  have hψr_cont : ContinuousOn (relPotPsi A r) A.Ω.carrier :=
    (continuous_relPotPsi A r).continuousOn
  have hψt_cont : ContinuousOn (relPotPsi A t) A.Ω.carrier :=
    (continuous_relPotPsi A t).continuousOn
  have hψr_sink : ∀ y ∈ A.Ω.carrier, relPotPsi A r y = sinkhornOp A r₀ (relPotPsi A r) y :=
    fun y hy ↦ by
      have h := relPotPsi_sinkhornOp_eq A r hy
      rwa [show clamp01 r = r₀ from rfl] at h
  have hψt_sink : ∀ y ∈ A.Ω.carrier, relPotPsi A t y = sinkhornOp A t₀ (relPotPsi A t) y :=
    fun y hy ↦ by
      have h := relPotPsi_sinkhornOp_eq A t hy
      rwa [show clamp01 t = t₀ from rfl] at h
  have hosc_split : oscOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) ≤
      oscOn A.Ω.carrier (fun y ↦ sinkhornOp A r₀ (relPotPsi A r) y -
        sinkhornOp A r₀ (relPotPsi A t) y) +
      oscOn A.Ω.carrier (fun y ↦ sinkhornOp A r₀ (relPotPsi A t) y -
        sinkhornOp A t₀ (relPotPsi A t) y) := by
    have hcon : ∀ y ∈ A.Ω.carrier, (relPotPsi A r - relPotPsi A t) y =
        (sinkhornOp A r₀ (relPotPsi A r) y - sinkhornOp A r₀ (relPotPsi A t) y) +
        (sinkhornOp A r₀ (relPotPsi A t) y - sinkhornOp A t₀ (relPotPsi A t) y) := fun y hy ↦ by
      dsimp only [Pi.sub_apply]; rw [hψr_sink y hy, hψt_sink y hy]; ring
    rw [oscOn_congr A.Ω hcon]
    exact oscOn_add_le A.Ω
      ((continuous_sinkhornOp A r₀ hψr_cont).sub (continuous_sinkhornOp A r₀ hψt_cont)).continuousOn
      ((continuous_sinkhornOp A r₀ hψt_cont).sub (continuous_sinkhornOp A t₀ hψt_cont)).continuousOn
  have hosc_1 := oscOn_sinkhornOp_contraction A r₀ hψr_cont hψt_cont
  have hosc_2 : oscOn A.Ω.carrier (fun y ↦ sinkhornOp A r₀ (relPotPsi A t) y -
        sinkhornOp A t₀ (relPotPsi A t) y) ≤ 2 * logTimeLipConst A * |r₀ - t₀| := by
    have hle := oscOn_le_two_mul_supNormOn A.Ω
      ((continuous_sinkhornOp A r₀ hψt_cont).sub (continuous_sinkhornOp A t₀ hψt_cont)).continuousOn
    have hpert := supNormOn_sinkhornOp_time_sub_le A r₀ t₀ hψt_cont
    rw [clamp01_eq_self hr₀, clamp01_eq_self ht₀] at hpert
    exact hle.trans ((mul_le_mul_of_nonneg_left hpert zero_le_two).trans_eq (by ring))
  have hosc_ψ : oscOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) ≤
      (2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| := by
    have hcomb : (1 - ρ) * oscOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) ≤
        2 * logTimeLipConst A * |r₀ - t₀| := by linarith
    exact (le_div_iff₀' h1ρ).mpr hcomb |>.trans_eq (by ring)
  have hlog_μ : supNormOn A.Ω.carrier (fun x ↦ logμDensity A r₀ x - logμDensity A t₀ x) ≤
      forcingSupBound A * |r₀ - t₀| := by
    refine supNormOn_le_of_forall_le (mul_nonneg (forcingSupBound_nonneg A) (abs_nonneg _))
      fun x hx ↦ ?_
    rw [Real.norm_eq_abs]
    have hnorm : ∀ r' t' : ℝ, r' ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
        |logμDensity A r' x - logμDensity A t' x| ≤ forcingSupBound A * |r' - t'| :=
      fun r' t' hr' ht' ↦ by
        simpa [Real.norm_eq_abs] using
          (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun s hs ↦ (hasDerivWithinAt_logμDensity A hs x).hasFDerivWithinAt)
          (fun s hs ↦ (ContinuousLinearMap.opNorm_le_bound _ (forcingSupBound_nonneg A) fun u ↦ by
            simpa [Real.norm_eq_abs, abs_mul, mul_comm] using
              mul_le_mul_of_nonneg_right (abs_forcing_le A hs hx).1 (abs_nonneg u))) ht' hr'
    exact hnorm r₀ t₀ hr₀ ht₀
  have hlog_ν : supNormOn A.Ω.carrier (fun y ↦ logνDensity A r₀ y - logνDensity A t₀ y) ≤
      forcingSupBound A * |r₀ - t₀| := by
    refine supNormOn_le_of_forall_le (mul_nonneg (forcingSupBound_nonneg A) (abs_nonneg _))
      fun y hy ↦ ?_
    rw [Real.norm_eq_abs]
    have hnorm : ∀ r' t' : ℝ, r' ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
        |logνDensity A r' y - logνDensity A t' y| ≤ forcingSupBound A * |r' - t'| :=
      fun r' t' hr' ht' ↦ by
        simpa [Real.norm_eq_abs] using
          (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun s hs ↦ (hasDerivWithinAt_logνDensity A hs y).hasFDerivWithinAt)
          (fun s hs ↦ (ContinuousLinearMap.opNorm_le_bound _ (forcingSupBound_nonneg A) fun u ↦ by
            simpa [Real.norm_eq_abs, abs_mul, mul_comm] using
              mul_le_mul_of_nonneg_right (abs_forcing_le A hs hy).2 (abs_nonneg u))) ht' hr'
    exact hnorm r₀ t₀ hr₀ ht₀
  have hsup_ψ₀ : supNormOn A.Ω.carrier (fun y ↦ relPotPsi A r y - relPotPsi A t y) ≤
      (forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| := by
    have hνr_cont : ContinuousOn (νDensity A r₀) A.Ω.carrier :=
      (contDiff_one_νDensity A hr₀).continuous.continuousOn
    have hνt_cont : ContinuousOn (νDensity A t₀) A.Ω.carrier :=
      (contDiff_one_νDensity A ht₀).continuous.continuousOn
    have hdiff_ν : ∀ y ∈ A.Ω.carrier,
        |Real.log (νDensity A r₀ y) - Real.log (νDensity A t₀ y)| ≤
          forcingSupBound A * |r₀ - t₀| := fun y hy ↦ by
      rw [νDensity_def, νDensity_def, Real.log_exp, Real.log_exp]
      have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        (((contDiff_one_logνDensity A hr₀).continuous.sub
          (contDiff_one_logνDensity A ht₀).continuous).continuousOn) hy
      rw [Real.norm_eq_abs] at h
      exact h.trans hlog_ν
    have hg1 : ∫ y in A.Ω.carrier, Real.exp (relPotPsi A r y) * νDensity A r₀ y = 1 := by
      rw [relPotPsi_clamp A r]; exact relPotPsi_gauge A hr₀
    have hg2 : ∫ y in A.Ω.carrier, Real.exp (relPotPsi A t y) * νDensity A t₀ y = 1 := by
      rw [relPotPsi_clamp A t]; exact relPotPsi_gauge A ht₀
    have hgauge := supNormOn_sub_le_oscOn_of_gauge_eq_one A.Ω hνr_cont hνt_cont
      (fun y _ ↦ νDensity_pos A r₀ y) (fun y _ ↦ νDensity_pos A t₀ y) hψr_cont hψt_cont
      hdiff_ν hg1 hg2
    calc supNormOn A.Ω.carrier (fun y ↦ relPotPsi A r y - relPotPsi A t y)
        ≤ forcingSupBound A * |r₀ - t₀| + oscOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) :=
          hgauge
      _ ≤ forcingSupBound A * |r₀ - t₀| + (2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| :=
          add_le_add le_rfl hosc_ψ
      _ = (forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| := by ring
  have hsup_φ₀ : supNormOn A.Ω.carrier (fun x ↦ relPotPhi A r x - relPotPhi A t x) ≤
      (2 * forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| := by
    have hA := supNormOn_sinkhornStepA_sub_le A r₀ t₀ hψr_cont hψt_cont
    rw [clamp01_eq_self hr₀, clamp01_eq_self ht₀] at hA
    have hφ_eq : supNormOn A.Ω.carrier (fun x ↦ relPotPhi A r x - relPotPhi A t x) =
        supNormOn A.Ω.carrier (fun x ↦ sinkhornStepA A r₀ (relPotPsi A r) x -
          sinkhornStepA A t₀ (relPotPsi A t) x) := by
      simp_rw [relPotPhi_def]; rfl
    rw [hφ_eq]
    calc _ ≤ supNormOn A.Ω.carrier (fun x ↦ logμDensity A r₀ x - logμDensity A t₀ x) +
            supNormOn A.Ω.carrier (relPotPsi A r - relPotPsi A t) := hA
      _ ≤ forcingSupBound A * |r₀ - t₀| +
            (forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| :=
          add_le_add hlog_μ hsup_ψ₀
      _ = (2 * forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| := by ring
  have hhalf_eq : relPotTimeLipBound A / 2 =
      2 * forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ) := by
    rw [relPotTimeLipBound_def, relPotTimeLipConst_def, forcingSupBound_def, scoreBound_def,
      logTimeLipConst_def, forcingSupBound_def, scoreBound_def]
    dsimp only [ρ]; ring
  have hle_φ : supNormOn A.Ω.carrier (fun x ↦ relPotPhi A r x - relPotPhi A t x) ≤
      (relPotTimeLipBound A / 2) * |r - t| := by
    rw [hhalf_eq]
    refine hsup_φ₀.trans (mul_le_mul_of_nonneg_left hrt_le ?_)
    have := forcingSupBound_nonneg A; have := logTimeLipConst_nonneg A; positivity
  have hle_ψ : supNormOn A.Ω.carrier (fun y ↦ relPotPsi A r y - relPotPsi A t y) ≤
      (relPotTimeLipBound A / 2) * |r - t| := by
    rw [hhalf_eq]
    refine hsup_ψ₀.trans ?_
    calc (forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀|
        ≤ (2 * forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r₀ - t₀| :=
          mul_le_mul_of_nonneg_right (by linarith [forcingSupBound_nonneg A]) (abs_nonneg _)
      _ ≤ (2 * forcingSupBound A + 2 * logTimeLipConst A / (1 - ρ)) * |r - t| :=
          mul_le_mul_of_nonneg_left hrt_le (by
            have := forcingSupBound_nonneg A; have := logTimeLipConst_nonneg A; positivity)
  have hsum : supNormOn A.Ω.carrier (fun x ↦ relPotPhi A r x - relPotPhi A t x) +
      supNormOn A.Ω.carrier (fun y ↦ relPotPsi A r y - relPotPsi A t y) ≤
      relPotTimeLipBound A * |r - t| := by linarith
  exact ⟨hle_φ, hle_ψ, hsum⟩

/-- Global time-Lipschitzness of `s ↦ relPotPhi A s x` with constant `relPotTimeLipBound A / 2`. -/
theorem lipschitzWith_relPotPhi_time {d : ℕ} (A : TransferAssumptions d) (x : Euclid d) :
    LipschitzWith (Real.toNNReal (relPotTimeLipBound A / 2)) (fun s ↦ relPotPhi A s x) := by
  have hL0 : 0 ≤ relPotTimeLipBound A / 2 := div_nonneg (relPotTimeLipBound_nonneg A) zero_le_two
  refine LipschitzWith.of_dist_le_mul fun r t ↦ ?_
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq, ← relPotPhi_projCarrier A r x,
    ← relPotPhi_projCarrier A t x]
  set p := (projCarrier A.Ω x : Euclid d)
  have hp : p ∈ A.Ω.carrier := (projCarrier A.Ω x).2
  have hnm := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
    ((continuous_relPotPhi A r).sub (continuous_relPotPhi A t)).continuousOn hp
  rw [Real.norm_eq_abs] at hnm
  exact hnm.trans (pot_lip_time_linfty A r t).1

/-- Global time-Lipschitzness of `s ↦ relPotPsi A s y` with constant `relPotTimeLipBound A / 2`. -/
theorem lipschitzWith_relPotPsi_time {d : ℕ} (A : TransferAssumptions d) (y : Euclid d) :
    LipschitzWith (Real.toNNReal (relPotTimeLipBound A / 2)) (fun s ↦ relPotPsi A s y) := by
  have hL0 : 0 ≤ relPotTimeLipBound A / 2 := div_nonneg (relPotTimeLipBound_nonneg A) zero_le_two
  refine LipschitzWith.of_dist_le_mul fun r t ↦ ?_
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq, ← relPotPsi_projCarrier A r y,
    ← relPotPsi_projCarrier A t y]
  set p := (projCarrier A.Ω y : Euclid d)
  have hp : p ∈ A.Ω.carrier := (projCarrier A.Ω y).2
  have hnm := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
    ((continuous_relPotPsi A r).sub (continuous_relPotPsi A t)).continuousOn hp
  rw [Real.norm_eq_abs] at hnm
  exact hnm.trans (pot_lip_time_linfty A r t).2.1

/-- **Uniform `L^∞` boundedness of infinitesimal tilting rates via Rademacher's theorem**
(`prop:ab_uniform_Linfty`): for every `x, y ∈ A.Ω.carrier`, the time-derivatives
`a_t(x) := deriv (fun s ↦ relPotPhi A s x) t` and `b_t(y) := deriv (fun s ↦ relPotPsi A s y) t`
exist for Lebesgue-a.e. `t ∈ [0, 1]` and are uniformly bounded by
`‖a_t‖_∞ + ‖b_t‖_∞ ≤ relPotTimeLipBound A` (depending only on `C_OT, C_uv, C_μν`). -/
theorem ab_uniform_linfty {d : ℕ} (A : TransferAssumptions d) :
    let a := fun t x ↦ deriv (fun s ↦ relPotPhi A s x) t
    let b := fun t y ↦ deriv (fun s ↦ relPotPsi A s y) t
    let C_ab := relPotTimeLipBound A
    (∀ x ∈ A.Ω.carrier, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      DifferentiableAt ℝ (fun s ↦ relPotPhi A s x) t) ∧
    (∀ y ∈ A.Ω.carrier, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      DifferentiableAt ℝ (fun s ↦ relPotPsi A s y) t) ∧
    (∀ t : ℝ, supNormOn A.Ω.carrier (a t) ≤ C_ab / 2 ∧
      supNormOn A.Ω.carrier (b t) ≤ C_ab / 2) ∧
    ∀ t : ℝ,
      supNormOn (A.Ω.carrier ×ˢ A.Ω.carrier) (fun z ↦ a t z.1 + b t z.2) ≤
        supNormOn A.Ω.carrier (a t) + supNormOn A.Ω.carrier (b t) ∧
      supNormOn A.Ω.carrier (a t) + supNormOn A.Ω.carrier (b t) ≤ C_ab := by
  intro a b C_ab
  have hC0 : 0 ≤ C_ab := relPotTimeLipBound_nonneg A
  have hC0_half : 0 ≤ C_ab / 2 := div_nonneg hC0 zero_le_two
  have ha_lip (x : Euclid d) (t : ℝ) : |a t x| ≤ C_ab / 2 := by
    have hl := lipschitzWith_relPotPhi_time A x
    have hbound : ∀ᶠ s in 𝓝 t, ‖relPotPhi A s x - relPotPhi A t x‖ ≤ (C_ab / 2) * ‖s - t‖ :=
      Eventually.of_forall fun s ↦ by
        have h := hl.dist_le_mul s t
        rw [Real.coe_toNNReal _ hC0_half, Real.dist_eq, Real.dist_eq] at h
        simpa only [Real.norm_eq_abs] using h
    simpa [a, Real.norm_eq_abs] using norm_deriv_le_of_lip' hC0_half hbound
  have hb_lip (y : Euclid d) (t : ℝ) : |b t y| ≤ C_ab / 2 := by
    have hl := lipschitzWith_relPotPsi_time A y
    have hbound : ∀ᶠ s in 𝓝 t, ‖relPotPsi A s y - relPotPsi A t y‖ ≤ (C_ab / 2) * ‖s - t‖ :=
      Eventually.of_forall fun s ↦ by
        have h := hl.dist_le_mul s t
        rw [Real.coe_toNNReal _ hC0_half, Real.dist_eq, Real.dist_eq] at h
        simpa only [Real.norm_eq_abs] using h
    simpa [b, Real.norm_eq_abs] using norm_deriv_le_of_lip' hC0_half hbound
  refine ⟨fun x _ ↦ ae_restrict_of_ae (lipschitzWith_relPotPhi_time A x).ae_differentiableAt,
    fun y _ ↦ ae_restrict_of_ae (lipschitzWith_relPotPsi_time A y).ae_differentiableAt,
    fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · exact supNormOn_le_of_forall_le hC0_half fun x _ ↦ by
      simpa [Real.norm_eq_abs] using ha_lip x t
  · exact supNormOn_le_of_forall_le hC0_half fun y _ ↦ by
      simpa [Real.norm_eq_abs] using hb_lip y t
  · have hbdd_a : BddAbove ((fun x ↦ ‖a t x‖) '' A.Ω.carrier) :=
      ⟨C_ab / 2, fun _ ⟨x, _, h⟩ ↦ h ▸ by simpa [Real.norm_eq_abs] using ha_lip x t⟩
    have hbdd_b : BddAbove ((fun y ↦ ‖b t y‖) '' A.Ω.carrier) :=
      ⟨C_ab / 2, fun _ ⟨y, _, h⟩ ↦ h ▸ by simpa [Real.norm_eq_abs] using hb_lip y t⟩
    refine supNormOn_le_of_forall_le (add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _))
      fun z hz ↦ ?_
    rw [Real.norm_eq_abs]
    have ha_le : |a t z.1| ≤ supNormOn A.Ω.carrier (a t) := by
      rw [supNormOn_def]
      simpa [Real.norm_eq_abs] using le_csSup hbdd_a ⟨z.1, hz.1, rfl⟩
    have hb_le : |b t z.2| ≤ supNormOn A.Ω.carrier (b t) := by
      rw [supNormOn_def]
      simpa [Real.norm_eq_abs] using le_csSup hbdd_b ⟨z.2, hz.2, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add ha_le hb_le)
  · have ha_le : supNormOn A.Ω.carrier (a t) ≤ C_ab / 2 :=
      supNormOn_le_of_forall_le hC0_half fun x _ ↦ by
        simpa [Real.norm_eq_abs] using ha_lip x t
    have hb_le : supNormOn A.Ω.carrier (b t) ≤ C_ab / 2 :=
      supNormOn_le_of_forall_le hC0_half fun y _ ↦ by
        simpa [Real.norm_eq_abs] using hb_lip y t
    linarith

end Papers.arxiv_2605_11944
