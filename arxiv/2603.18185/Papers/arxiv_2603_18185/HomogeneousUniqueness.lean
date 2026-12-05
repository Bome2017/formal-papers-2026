/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2603_18185.Model

public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Contraction-Mapping Uniqueness for Spatially Homogeneous Stationary States

Formalization of Lemma `lem:uniqueness-homog` (Section 2.3.1 of Bertoli, Goddard, and Pavliotis,
`arXiv:2603.18185v1`): for sufficiently large diffusion `Γ`, the homogeneous self-consistency
operator `T` on the closed space `ProbDensity ⊂ L¹(𝕋)` of probability densities is a contraction and
admits a unique fixed point.

## Main declarations

* `Papers.«arxiv-2603.18185».ProbDensity`, `isClosed_probDensity`, `isComplete_probDensity`:
  the complete metric space of nonnegative unit-mass densities in `L¹(AddCircle (2π))`.
* `Papers.«arxiv-2603.18185».selfConsistFun`, `selfConsistMap`, `selfConsistMap_mem_probDensity`:
  normalized self-consistency operator `T` mapping `L¹` into `ProbDensity`.
* `Papers.«arxiv-2603.18185».norm_selfConsistMap_sub_le`: uniform `C₂ Γ⁻¹` Lipschitz bound for
  `Γ ≥ 1`.
* `Papers.«arxiv-2603.18185».contractingWith_selfConsistMap`,
  `existsUnique_selfConsistMap`, `nonvacuity_existsUnique_selfConsistMap`: contraction-mapping
  statement, Banach fixed-point existence and uniqueness for `Γ > Γ₀` (`lem:uniqueness-homog`),
  and concrete non-vacuity witness at `(F, h, γ, κ, n) = (1, 1, 1, 1, 1)`.

## Source correspondence

* `main_draft.tex` (lines 233–257), `arXiv:2603.18185v1`.

## Formalization notes

None for Lemma `lem:uniqueness-homog`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosUniq : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Closed space `𝓟` of probability densities on `AddCircle (2 * π)` (`lem:uniqueness-homog`). -/
def ProbDensity : Set (Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) :=
  {ρ | (∀ᵐ θ, 0 ≤ ρ θ) ∧ ∫ θ : AddCircle (2 * π), ρ θ = 1}

theorem probDensity_mem_iff {ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))} :
    ρ ∈ ProbDensity ↔ (∀ᵐ θ, 0 ≤ ρ θ) ∧ ∫ θ : AddCircle (2 * π), ρ θ = 1 := Iff.rfl

theorem norm_lp_one_eq_integral_abs
    (f : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) :
    ‖f‖ = ∫ θ : AddCircle (2 * π), |f θ| := by
  rw [L1.norm_eq_integral_norm]
  simp only [Real.norm_eq_abs]

private theorem continuous_integral_lp_one :
    Continuous (fun f : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) ↦
      ∫ θ : AddCircle (2 * π), f θ) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (L1.integrable_coeFn g) (L1.integrable_coeFn f)]
  have hle : |∫ θ : AddCircle (2 * π), g θ - f θ| ≤ ‖g - f‖ := by
    calc |∫ θ : AddCircle (2 * π), g θ - f θ|
        ≤ ∫ θ : AddCircle (2 * π), |g θ - f θ| := abs_integral_le_integral_abs
      _ = ∫ θ : AddCircle (2 * π), |(g - f : Lp ℝ 1 _) θ| :=
          integral_congr_ae ((Lp.coeFn_sub g f).mono fun θ h ↦ by
            dsimp only; rw [h, Pi.sub_apply])
      _ = ‖g - f‖ := (norm_lp_one_eq_integral_abs _).symm
  exact hle.trans_lt (by simpa [dist_eq_norm] using hg)

/-- `ProbDensity` is a closed subset of the complete space `L¹(AddCircle (2π))`, hence complete. -/
theorem isClosed_probDensity : IsClosed ProbDensity := by
  have hnonneg : {f : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) | ∀ᵐ θ, 0 ≤ f θ} =
      (fun f : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) ↦
        ‖f‖ - ∫ θ : AddCircle (2 * π), f θ) ⁻¹' {0} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sub_eq_zero,
      norm_lp_one_eq_integral_abs]
    have hint : Integrable (fun θ : AddCircle (2 * π) ↦ |f θ| - f θ) :=
      (L1.integrable_coeFn f).abs.sub (L1.integrable_coeFn f)
    have hint_iff := integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun θ ↦ sub_nonneg.mpr (le_abs_self (f θ))) hint
    rw [integral_sub (L1.integrable_coeFn f).abs (L1.integrable_coeFn f), sub_eq_zero] at hint_iff
    rw [hint_iff]
    refine ⟨fun h ↦ h.mono fun θ hθ ↦ ?_, fun h ↦ h.mono fun θ hθ ↦ ?_⟩
    · change |f θ| - f θ = 0
      rw [abs_of_nonneg hθ, sub_self]
    · change |f θ| - f θ = 0 at hθ
      have heq : f θ = |f θ| := (sub_eq_zero.mp hθ).symm
      exact heq ▸ abs_nonneg (f θ)
  have h1 : IsClosed {f : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) | ∀ᵐ θ, 0 ≤ f θ} :=
    hnonneg ▸ isClosed_singleton.preimage (continuous_norm.sub continuous_integral_lp_one)
  have h2 : IsClosed {f : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) |
      ∫ θ : AddCircle (2 * π), f θ = 1} :=
    isClosed_singleton.preimage continuous_integral_lp_one
  exact h1.inter h2

theorem isComplete_probDensity : IsComplete ProbDensity :=
  isClosed_probDensity.isComplete

theorem periodic_inv_Z_mul_kernel (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) (Z : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ Z⁻¹ * selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) θ)
      (2 * π) := fun θ ↦ by
  dsimp only
  rw [periodic_selfConsistKernel F h γ κ Γ n a r_c r_s θ]

/-- Normalized fixed-point operator `T : L¹ → C(𝕋)` associated with `eq:self-consist-homog`. -/
def selfConsistFun (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) (ρ : AddCircle (2 * π) → ℝ) :
    C(AddCircle (2 * π), ℝ) :=
  let r_c : ℕ → ℝ := fun k ↦ cosMoment k ρ
  let r_s : ℕ → ℝ := fun k ↦ sinMoment k ρ
  let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  ⟨(periodic_inv_Z_mul_kernel F h γ κ Γ n a r_c r_s Z).lift,
    continuous_coinduced_dom.mpr <| by
      change Continuous fun θ : ℝ ↦
        (periodic_inv_Z_mul_kernel F h γ κ Γ n a r_c r_s Z).lift (θ : AddCircle (2 * π))
      simp_rw [Function.Periodic.lift_coe]
      exact (continuous_selfConsistKernel F h γ κ Γ n a r_c r_s).const_mul Z⁻¹⟩

@[simp]
theorem selfConsistFun_coe (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) (ρ : AddCircle (2 * π) → ℝ)
    (θ : ℝ) :
    selfConsistFun F h γ κ Γ n a ρ (θ : AddCircle (2 * π)) =
      (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel Γ (homogPotential F h γ κ n a (fun k ↦ cosMoment k ρ)
            (fun k ↦ sinMoment k ρ)) φ)⁻¹ *
        selfConsistKernel Γ (homogPotential F h γ κ n a (fun k ↦ cosMoment k ρ)
          (fun k ↦ sinMoment k ρ)) θ :=
  (periodic_inv_Z_mul_kernel F h γ κ Γ n a (fun k ↦ cosMoment k ρ)
    (fun k ↦ sinMoment k ρ) _).lift_coe θ

/-- Self-consistency operator `T` on `L¹(AddCircle (2π))` (`lem:uniqueness-homog`). -/
def selfConsistMap (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) :
    Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) :=
  ContinuousMap.toLp 1 volume ℝ (selfConsistFun F h γ κ Γ n a ρ)

theorem selfConsistMap_def (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) :
    selfConsistMap F h γ κ Γ n a ρ =
      ContinuousMap.toLp 1 volume ℝ (selfConsistFun F h γ κ Γ n a ρ) := rfl

theorem selfConsistMap_mem_probDensity (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) :
    selfConsistMap F h γ κ Γ n a ρ ∈ ProbDensity := by
  let r_c : ℕ → ℝ := fun k ↦ cosMoment k ρ
  let r_s : ℕ → ℝ := fun k ↦ sinMoment k ρ
  let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  have hK_cont : Continuous K := continuous_selfConsistKernel F h γ κ Γ n a r_c r_s
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    hK_cont.continuousOn (fun φ _ ↦ (selfConsistKernel_pos F h γ κ Γ n a r_c r_s φ).le)
    ⟨0, left_mem_Icc.mpr (by linarith [Real.pi_pos]),
      selfConsistKernel_pos F h γ κ Γ n a r_c r_s 0⟩
  have hcoe := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
    (selfConsistFun F h γ κ Γ n a ρ)
  rw [probDensity_mem_iff]
  refine ⟨hcoe.mono fun θ hθ ↦ ?_, ?_⟩
  · rw [selfConsistMap_def, hθ]
    induction θ using QuotientAddGroup.induction_on with | H x =>
    rw [selfConsistFun_coe]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (selfConsistKernel_pos F h γ κ Γ n a r_c r_s x).le
  · rw [selfConsistMap_def, integral_congr_ae hcoe,
      ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
    simp_rw [selfConsistFun_coe, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hZ_pos.ne'

private theorem abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hab
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
    have hdiff : Real.exp a - Real.exp b = -Real.exp c * (b - a) := by linarith
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (Real.exp_pos c), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hb)) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hba
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [eq_div_iff (sub_ne_zero.mpr hba.ne')] at hslope
    have hdiff : Real.exp a - Real.exp b = Real.exp c * (a - b) := by linarith
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans ha)) (abs_nonneg _)

theorem abs_cosMoment_le_one {ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))}
    (hρ : ρ ∈ ProbDensity) (k : ℤ) : |cosMoment k ρ| ≤ 1 := by
  rw [cosMoment_def]
  calc |∫ θ : AddCircle (2 * π), circleCos k θ * ρ θ|
      ≤ ∫ θ : AddCircle (2 * π), |circleCos k θ * ρ θ| := abs_integral_le_integral_abs
    _ ≤ ∫ θ : AddCircle (2 * π), 1 * ρ θ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((L1.integrable_coeFn ρ).const_mul 1) (hρ.1.mono fun θ hθ ↦ ?_)
        dsimp only; rw [abs_mul, abs_of_nonneg hθ]
        exact mul_le_mul_of_nonneg_right (abs_circleCos_le_one k θ) hθ
    _ = 1 := by rw [integral_const_mul, hρ.2, mul_one]

theorem abs_sinMoment_le_one {ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))}
    (hρ : ρ ∈ ProbDensity) (k : ℤ) : |sinMoment k ρ| ≤ 1 := by
  rw [sinMoment_def]
  calc |∫ θ : AddCircle (2 * π), circleSin k θ * ρ θ|
      ≤ ∫ θ : AddCircle (2 * π), |circleSin k θ * ρ θ| := abs_integral_le_integral_abs
    _ ≤ ∫ θ : AddCircle (2 * π), 1 * ρ θ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((L1.integrable_coeFn ρ).const_mul 1) (hρ.1.mono fun θ hθ ↦ ?_)
        dsimp only; rw [abs_mul, abs_of_nonneg hθ]
        exact mul_le_mul_of_nonneg_right (abs_circleSin_le_one k θ) hθ
    _ = 1 := by rw [integral_const_mul, hρ.2, mul_one]

theorem abs_cosMoment_sub_le (ρ ρ' : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))
    (k : ℤ) : |cosMoment k ρ - cosMoment k ρ'| ≤ ‖ρ - ρ'‖ := by
  have hle : ∀ θ : AddCircle (2 * π), ‖circleCos k θ‖ ≤ (1 : ℝ) := fun θ ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleCos_le_one k θ
  have hint1 : Integrable (fun θ : AddCircle (2 * π) ↦ circleCos k θ * ρ θ) :=
    (L1.integrable_coeFn ρ).bdd_mul (circleCos k).continuous.aestronglyMeasurable
      (Eventually.of_forall hle)
  have hint2 : Integrable (fun θ : AddCircle (2 * π) ↦ circleCos k θ * ρ' θ) :=
    (L1.integrable_coeFn ρ').bdd_mul (circleCos k).continuous.aestronglyMeasurable
      (Eventually.of_forall hle)
  rw [cosMoment_def, cosMoment_def, ← integral_sub hint1 hint2]
  calc |∫ θ : AddCircle (2 * π), circleCos k θ * ρ θ - circleCos k θ * ρ' θ|
      ≤ ∫ θ : AddCircle (2 * π), |circleCos k θ * ρ θ - circleCos k θ * ρ' θ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ θ : AddCircle (2 * π), |(ρ - ρ' : Lp ℝ 1 _) θ| := by
        refine integral_mono_ae (hint1.sub hint2).abs (L1.integrable_coeFn (ρ - ρ')).abs ?_
        filter_upwards [Lp.coeFn_sub ρ ρ'] with θ hθ
        rw [hθ, Pi.sub_apply, ← mul_sub, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_circleCos_le_one k θ)
    _ = ‖ρ - ρ'‖ := (norm_lp_one_eq_integral_abs _).symm

theorem abs_sinMoment_sub_le (ρ ρ' : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))
    (k : ℤ) : |sinMoment k ρ - sinMoment k ρ'| ≤ ‖ρ - ρ'‖ := by
  have hle : ∀ θ : AddCircle (2 * π), ‖circleSin k θ‖ ≤ (1 : ℝ) := fun θ ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleSin_le_one k θ
  have hint1 : Integrable (fun θ : AddCircle (2 * π) ↦ circleSin k θ * ρ θ) :=
    (L1.integrable_coeFn ρ).bdd_mul (circleSin k).continuous.aestronglyMeasurable
      (Eventually.of_forall hle)
  have hint2 : Integrable (fun θ : AddCircle (2 * π) ↦ circleSin k θ * ρ' θ) :=
    (L1.integrable_coeFn ρ').bdd_mul (circleSin k).continuous.aestronglyMeasurable
      (Eventually.of_forall hle)
  rw [sinMoment_def, sinMoment_def, ← integral_sub hint1 hint2]
  calc |∫ θ : AddCircle (2 * π), circleSin k θ * ρ θ - circleSin k θ * ρ' θ|
      ≤ ∫ θ : AddCircle (2 * π), |circleSin k θ * ρ θ - circleSin k θ * ρ' θ| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ θ : AddCircle (2 * π), |(ρ - ρ' : Lp ℝ 1 _) θ| := by
        refine integral_mono_ae (hint1.sub hint2).abs (L1.integrable_coeFn (ρ - ρ')).abs ?_
        filter_upwards [Lp.coeFn_sub ρ ρ'] with θ hθ
        rw [hθ, Pi.sub_apply, ← mul_sub, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_circleSin_le_one k θ)
    _ = ‖ρ - ρ'‖ := (norm_lp_one_eq_integral_abs _).symm

theorem selfConsistKernel_eq_shift (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) θ =
      ∫ t in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ *
        (homogPotential F h γ κ n a r_c r_s (θ + t) -
          homogPotential F h γ κ n a r_c r_s θ)) := by
  let U := homogPotential F h γ κ n a r_c r_s
  rw [selfConsistKernel_def]
  have hsub : (∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * U φ)) =
      ∫ t in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U (θ + t)) := by
    have h := intervalIntegral.integral_comp_add_left (fun φ ↦ Real.exp (Γ⁻¹ * U φ)) θ
      (a := 0) (b := 2 * π)
    simpa [add_zero] using h.symm
  rw [hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Uniform Lipschitz constant bound for the self-consistency map `T` on `ProbDensity` for all
`Γ ≥ 1`, giving contraction when `Γ > max 1 (2 * C₂)` (`lem:uniqueness-homog`). -/
theorem norm_selfConsistMap_sub_le (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Γ : ℝ}, 1 ≤ Γ →
      ∀ ρ ∈ ProbDensity, ∀ ρ' ∈ ProbDensity,
        ‖selfConsistMap F h γ κ Γ n a ρ - selfConsistMap F h γ κ Γ n a ρ'‖ ≤
          C₂ * Γ⁻¹ * ‖ρ - ρ'‖ := by
  let Ma : ℝ := ∑ k ∈ Finset.Icc 1 n, |a k|
  let M₀ : ℝ := |F| * (2 * π) + 2 * |h| + 4 * |γ * κ| * Ma
  let L_K : ℝ := 8 * π * |γ * κ| * Ma * Real.exp M₀
  let C₂ : ℝ := (Real.exp M₀ + Real.exp (3 * M₀)) * L_K
  have hMa : 0 ≤ Ma := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₀ : 0 ≤ M₀ := by positivity
  have hL_K : 0 ≤ L_K := by positivity
  refine ⟨C₂, by positivity, fun {Γ} hΓ ρ hρ ρ' hρ' ↦ ?_⟩
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ
  have hΓ_ge : Γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓ
  let U₁ := homogPotential F h γ κ n a (fun k ↦ cosMoment k ρ) (fun k ↦ sinMoment k ρ)
  let U₂ := homogPotential F h γ κ n a (fun k ↦ cosMoment k ρ') (fun k ↦ sinMoment k ρ')
  let K₁ := selfConsistKernel Γ U₁
  let K₂ := selfConsistKernel Γ U₂
  let Z₁ := ∫ φ in (0 : ℝ)..(2 * π), K₁ φ
  let Z₂ := ∫ φ in (0 : ℝ)..(2 * π), K₂ φ
  have hU_diff_bound : ∀ {σ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))}
      (hσ : σ ∈ ProbDensity) (θ t : ℝ), t ∈ Set.uIcc 0 (2 * π) →
      |homogPotential F h γ κ n a (fun k ↦ cosMoment k σ) (fun k ↦ sinMoment k σ) (θ + t) -
        homogPotential F h γ κ n a (fun k ↦ cosMoment k σ) (fun k ↦ sinMoment k σ) θ| ≤ M₀ := by
    intro σ hσ θ t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [homogPotential_def]
    have hF_t : |-F * (θ + t) - -F * θ| ≤ |F| * (2 * π) := by
      rw [show -F * (θ + t) - -F * θ = -F * t by ring, abs_mul, abs_neg, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    have hh_t : |-(h * Real.cos (θ + t)) - -(h * Real.cos θ)| ≤ 2 * |h| := by
      rw [show -(h * Real.cos (θ + t)) - -(h * Real.cos θ) =
        h * (Real.cos θ - Real.cos (θ + t)) by ring, abs_mul]
      calc |h| * |Real.cos θ - Real.cos (θ + t)|
          ≤ |h| * (|Real.cos θ| + |Real.cos (θ + t)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ |h| * (1 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
              (abs_nonneg _)
        _ = 2 * |h| := by ring
    have hsum_t : |-(γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (cosMoment k σ * Real.cos (k * (θ + t)) +
          sinMoment k σ * Real.sin (k * (θ + t)))) -
        -(γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (cosMoment k σ * Real.cos (k * θ) +
          sinMoment k σ * Real.sin (k * θ)))| ≤ 4 * |γ * κ| * Ma := by
      rw [show ∀ x y : ℝ, -(γ * κ * x) - -(γ * κ * y) = -(γ * κ) * (x - y) from
        fun _ _ ↦ by ring, abs_mul, abs_neg, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.Icc 1 n, |a k * (cosMoment k σ * Real.cos (k * (θ + t)) +
            sinMoment k σ * Real.sin (k * (θ + t))) -
          a k * (cosMoment k σ * Real.cos (k * θ) +
            sinMoment k σ * Real.sin (k * θ))| ≤ 4 * |a k| := fun k _ ↦ by
        rw [← mul_sub, abs_mul, mul_comm (4 : ℝ) |a k|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : |cosMoment k σ * Real.cos (k * (θ + t))| ≤ 1 := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (abs_cosMoment_le_one hσ k)
            (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        have h2 : |sinMoment k σ * Real.sin (k * (θ + t))| ≤ 1 := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (abs_sinMoment_le_one hσ k)
            (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        have h3 : |cosMoment k σ * Real.cos (k * θ)| ≤ 1 := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (abs_cosMoment_le_one hσ k)
            (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        have h4 : |sinMoment k σ * Real.sin (k * θ)| ≤ 1 := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (abs_sinMoment_le_one hσ k)
            (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        have hsum1 := (abs_add_le (cosMoment k σ * Real.cos (k * (θ + t)))
          (sinMoment k σ * Real.sin (k * (θ + t)))).trans (add_le_add h1 h2)
        have hsum2 := (abs_add_le (cosMoment k σ * Real.cos (k * θ))
          (sinMoment k σ * Real.sin (k * θ))).trans (add_le_add h3 h4)
        linarith [(abs_sub _ _).trans (add_le_add hsum1 hsum2)]
      calc |γ * κ| * |∑ k ∈ Finset.Icc 1 n, (a k * (cosMoment k σ * Real.cos (k * (θ + t)) +
            sinMoment k σ * Real.sin (k * (θ + t))) -
            a k * (cosMoment k σ * Real.cos (k * θ) + sinMoment k σ * Real.sin (k * θ)))|
          ≤ |γ * κ| * ∑ k ∈ Finset.Icc 1 n, 4 * |a k| :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (abs_nonneg _)
        _ = 4 * |γ * κ| * Ma := by
            rw [← Finset.mul_sum]; dsimp only [Ma]; ring
    have hsplit : ∀ A B C A' B' C' : ℝ, (A - B - C) - (A' - B' - C') =
        (A - A') + (-B - -B') + (-C - -C') := fun _ _ _ _ _ _ ↦ by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hF_t hh_t)) hsum_t)
  have hU_lip : ∀ θ : ℝ, |U₁ θ - U₂ θ| ≤ 2 * |γ * κ| * Ma * ‖ρ - ρ'‖ := fun θ ↦ by
    dsimp only [U₁, U₂]
    simp only [homogPotential_def]
    have hdiff : ∀ (X Y₁ Y₂ : ℝ),
        (X - γ * κ * Y₁) - (X - γ * κ * Y₂) = -(γ * κ) * (Y₁ - Y₂) := fun _ _ _ ↦ by ring
    rw [hdiff, ← Finset.sum_sub_distrib,
      show (∑ k ∈ Finset.Icc 1 n, (a k * (cosMoment k ρ * Real.cos (k * θ) +
            sinMoment k ρ * Real.sin (k * θ)) -
          a k * (cosMoment k ρ' * Real.cos (k * θ) +
            sinMoment k ρ' * Real.sin (k * θ)))) =
        ∑ k ∈ Finset.Icc 1 n, a k *
          ((cosMoment k ρ - cosMoment k ρ') * Real.cos (k * θ) +
            (sinMoment k ρ - sinMoment k ρ') * Real.sin (k * θ)) from
        Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [abs_mul, abs_neg]
    have hsum : |∑ k ∈ Finset.Icc 1 n, a k *
          ((cosMoment k ρ - cosMoment k ρ') * Real.cos (k * θ) +
            (sinMoment k ρ - sinMoment k ρ') * Real.sin (k * θ))| ≤
        2 * Ma * ‖ρ - ρ'‖ := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 n, |a k *
            ((cosMoment k ρ - cosMoment k ρ') * Real.cos (k * θ) +
              (sinMoment k ρ - sinMoment k ρ') * Real.sin (k * θ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * |a k| * ‖ρ - ρ'‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          calc |a k| * |(cosMoment k ρ - cosMoment k ρ') * Real.cos (k * θ) +
                (sinMoment k ρ - sinMoment k ρ') * Real.sin (k * θ)|
              ≤ |a k| * (|(cosMoment k ρ - cosMoment k ρ') * Real.cos (k * θ)| +
                  |(sinMoment k ρ - sinMoment k ρ') * Real.sin (k * θ)|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
            _ ≤ |a k| * (‖ρ - ρ'‖ * 1 + ‖ρ - ρ'‖ * 1) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (abs_nonneg _) <;>
                · rw [abs_mul]
                  exact mul_le_mul (by first | exact abs_cosMoment_sub_le ρ ρ' k |
                    exact abs_sinMoment_sub_le ρ ρ' k)
                    (by first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _)
                    (abs_nonneg _) (norm_nonneg _)
            _ = 2 * |a k| * ‖ρ - ρ'‖ := by ring
        _ = 2 * Ma * ‖ρ - ρ'‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc |γ * κ| * _ ≤ |γ * κ| * (2 * Ma * ‖ρ - ρ'‖) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = 2 * |γ * κ| * Ma * ‖ρ - ρ'‖ := by ring
  have hK_diff : ∀ θ : ℝ, |K₁ θ - K₂ θ| ≤ L_K * Γ⁻¹ * ‖ρ - ρ'‖ := fun θ ↦ by
    dsimp only [K₁, K₂]
    rw [selfConsistKernel_eq_shift, selfConsistKernel_eq_shift]
    have hcont₁ : Continuous (fun t : ℝ ↦ Real.exp (Γ⁻¹ * (U₁ (θ + t) - U₁ θ))) := by
      dsimp only [U₁]; simp only [homogPotential_def]; fun_prop
    have hcont₂ : Continuous (fun t : ℝ ↦ Real.exp (Γ⁻¹ * (U₂ (θ + t) - U₂ θ))) := by
      dsimp only [U₂]; simp only [homogPotential_def]; fun_prop
    rw [← intervalIntegral.integral_sub (hcont₁.intervalIntegrable 0 (2 * π))
      (hcont₂.intervalIntegrable 0 (2 * π))]
    have habs : |∫ t in (0 : ℝ)..(2 * π), (Real.exp (Γ⁻¹ * (U₁ (θ + t) - U₁ θ)) -
          Real.exp (Γ⁻¹ * (U₂ (θ + t) - U₂ θ)))| ≤
        ∫ _ in (0 : ℝ)..(2 * π), (4 * |γ * κ| * Ma * Real.exp M₀ * Γ⁻¹ * ‖ρ - ρ'‖) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((hcont₁.sub hcont₂).abs.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
        fun t ht ↦ ?_
      have htu : t ∈ Set.uIcc 0 (2 * π) := Set.Icc_subset_uIcc ht
      have h1 : Γ⁻¹ * (U₁ (θ + t) - U₁ θ) ≤ M₀ := by
        calc Γ⁻¹ * (U₁ (θ + t) - U₁ θ) ≤ |Γ⁻¹ * (U₁ (θ + t) - U₁ θ)| := le_abs_self _
          _ = Γ⁻¹ * |U₁ (θ + t) - U₁ θ| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
          _ ≤ 1 * M₀ := mul_le_mul hΓ_ge (hU_diff_bound hρ θ t htu) (abs_nonneg _) zero_le_one
          _ = M₀ := one_mul M₀
      have h2 : Γ⁻¹ * (U₂ (θ + t) - U₂ θ) ≤ M₀ := by
        calc Γ⁻¹ * (U₂ (θ + t) - U₂ θ) ≤ |Γ⁻¹ * (U₂ (θ + t) - U₂ θ)| := le_abs_self _
          _ = Γ⁻¹ * |U₂ (θ + t) - U₂ θ| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
          _ ≤ 1 * M₀ := mul_le_mul hΓ_ge (hU_diff_bound hρ' θ t htu) (abs_nonneg _) zero_le_one
          _ = M₀ := one_mul M₀
      refine (abs_exp_sub_exp_le h1 h2).trans ?_
      rw [show Γ⁻¹ * (U₁ (θ + t) - U₁ θ) - Γ⁻¹ * (U₂ (θ + t) - U₂ θ) =
        Γ⁻¹ * ((U₁ (θ + t) - U₂ (θ + t)) - (U₁ θ - U₂ θ)) by ring,
        abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
      have hd : |(U₁ (θ + t) - U₂ (θ + t)) - (U₁ θ - U₂ θ)| ≤ 4 * |γ * κ| * Ma * ‖ρ - ρ'‖ := by
        calc _ ≤ |U₁ (θ + t) - U₂ (θ + t)| + |U₁ θ - U₂ θ| := abs_sub _ _
          _ ≤ 2 * |γ * κ| * Ma * ‖ρ - ρ'‖ + 2 * |γ * κ| * Ma * ‖ρ - ρ'‖ :=
              add_le_add (hU_lip (θ + t)) (hU_lip θ)
          _ = 4 * |γ * κ| * Ma * ‖ρ - ρ'‖ := by ring
      calc Real.exp M₀ * (Γ⁻¹ * |(U₁ (θ + t) - U₂ (θ + t)) - (U₁ θ - U₂ θ)|)
          ≤ Real.exp M₀ * (Γ⁻¹ * (4 * |γ * κ| * Ma * ‖ρ - ρ'‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (inv_pos.mpr hΓ_pos).le)
              (Real.exp_pos _).le
        _ = 4 * |γ * κ| * Ma * Real.exp M₀ * Γ⁻¹ * ‖ρ - ρ'‖ := by ring
    refine habs.trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [L_K]
    ring
  have hK_bound : ∀ {σ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))}
      (hσ : σ ∈ ProbDensity) (θ : ℝ),
      2 * π * Real.exp (-M₀) ≤
        selfConsistKernel Γ (homogPotential F h γ κ n a (fun k ↦ cosMoment k σ)
          (fun k ↦ sinMoment k σ)) θ ∧
      selfConsistKernel Γ (homogPotential F h γ κ n a (fun k ↦ cosMoment k σ)
          (fun k ↦ sinMoment k σ)) θ ≤
        2 * π * Real.exp M₀ := by
    intro σ hσ θ
    rw [selfConsistKernel_eq_shift]
    have hc : Continuous (fun t : ℝ ↦ Real.exp (Γ⁻¹ *
        (homogPotential F h γ κ n a (fun k ↦ cosMoment k σ) (fun k ↦ sinMoment k σ) (θ + t) -
          homogPotential F h γ κ n a (fun k ↦ cosMoment k σ) (fun k ↦ sinMoment k σ) θ))) := by
      simp only [homogPotential_def]
      fun_prop
    constructor
    · calc 2 * π * Real.exp (-M₀) = ∫ _ in (0 : ℝ)..(2 * π), Real.exp (-M₀) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ _ := by
            refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              intervalIntegrable_const (hc.intervalIntegrable 0 (2 * π)) fun t ht ↦ ?_
            have htu : t ∈ Set.uIcc 0 (2 * π) := Set.Icc_subset_uIcc ht
            refine Real.exp_le_exp.mpr ?_
            have hbd : |Γ⁻¹ * (homogPotential F h γ κ n a (fun k ↦ cosMoment k σ)
                (fun k ↦ sinMoment k σ) (θ + t) -
                homogPotential F h γ κ n a (fun k ↦ cosMoment k σ)
                (fun k ↦ sinMoment k σ) θ)| ≤ M₀ := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
              exact (mul_le_mul hΓ_ge (hU_diff_bound hσ θ t htu) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul M₀)
            exact (abs_le.mp hbd).1
    · calc _ ≤ ∫ _ in (0 : ℝ)..(2 * π), Real.exp M₀ := by
            refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              (hc.intervalIntegrable 0 (2 * π)) intervalIntegrable_const fun t ht ↦ ?_
            have htu : t ∈ Set.uIcc 0 (2 * π) := Set.Icc_subset_uIcc ht
            refine Real.exp_le_exp.mpr ?_
            have hbd : |Γ⁻¹ * (homogPotential F h γ κ n a (fun k ↦ cosMoment k σ)
                (fun k ↦ sinMoment k σ) (θ + t) -
                homogPotential F h γ κ n a (fun k ↦ cosMoment k σ)
                (fun k ↦ sinMoment k σ) θ)| ≤ M₀ := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
              exact (mul_le_mul hΓ_ge (hU_diff_bound hσ θ t htu) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul M₀)
            exact (abs_le.mp hbd).2
        _ = 2 * π * Real.exp M₀ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hK₁_cont : Continuous K₁ := continuous_selfConsistKernel F h γ κ Γ n a _ _
  have hK₂_cont : Continuous K₂ := continuous_selfConsistKernel F h γ κ Γ n a _ _
  have hZ₁_lo : (2 * π) ^ 2 * Real.exp (-M₀) ≤ Z₁ := by
    calc (2 * π) ^ 2 * Real.exp (-M₀) = ∫ _ in (0 : ℝ)..(2 * π), 2 * π * Real.exp (-M₀) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ Z₁ := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          intervalIntegrable_const (hK₁_cont.intervalIntegrable 0 (2 * π))
          fun θ _ ↦ (hK_bound hρ θ).1
  have hZ₂_lo : (2 * π) ^ 2 * Real.exp (-M₀) ≤ Z₂ := by
    calc (2 * π) ^ 2 * Real.exp (-M₀) = ∫ _ in (0 : ℝ)..(2 * π), 2 * π * Real.exp (-M₀) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ Z₂ := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          intervalIntegrable_const (hK₂_cont.intervalIntegrable 0 (2 * π))
          fun θ _ ↦ (hK_bound hρ' θ).1
  have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le (by positivity) hZ₁_lo
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le (by positivity) hZ₂_lo
  have hZ_diff : |Z₁ - Z₂| ≤ 2 * π * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
    rw [show Z₁ - Z₂ = ∫ θ in (0 : ℝ)..(2 * π), (K₁ θ - K₂ θ) from
      (intervalIntegral.integral_sub (hK₁_cont.intervalIntegrable 0 (2 * π))
        (hK₂_cont.intervalIntegrable 0 (2 * π))).symm]
    calc |∫ θ in (0 : ℝ)..(2 * π), (K₁ θ - K₂ θ)|
        ≤ ∫ θ in (0 : ℝ)..(2 * π), |K₁ θ - K₂ θ| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), L_K * Γ⁻¹ * ‖ρ - ρ'‖ :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            ((hK₁_cont.sub hK₂_cont).abs.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
            fun θ _ ↦ hK_diff θ
      _ = 2 * π * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2pi_gt_one : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  have h2pi_inv_le : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_gt_one
  have hpt : ∀ θ : ℝ, |Z₁⁻¹ * K₁ θ - Z₂⁻¹ * K₂ θ| ≤
      (2 * π)⁻¹ * C₂ * Γ⁻¹ * ‖ρ - ρ'‖ := fun θ ↦ by
    have hsplit : Z₁⁻¹ * K₁ θ - Z₂⁻¹ * K₂ θ =
        Z₁⁻¹ * (K₁ θ - K₂ θ) + K₂ θ * (Z₁⁻¹ - Z₂⁻¹) := by ring
    rw [hsplit]
    have hinv1 : Z₁⁻¹ ≤ ((2 * π) ^ 2)⁻¹ * Real.exp M₀ := by
      rw [inv_le_iff_one_le_mul₀ hZ₁_pos]
      calc 1 = ((2 * π) ^ 2)⁻¹ * Real.exp M₀ * ((2 * π) ^ 2 * Real.exp (-M₀)) := by
            rw [Real.exp_neg]; field_simp [Real.two_pi_pos.ne']
        _ ≤ ((2 * π) ^ 2)⁻¹ * Real.exp M₀ * Z₁ := by gcongr
    have hinv2 : Z₂⁻¹ ≤ ((2 * π) ^ 2)⁻¹ * Real.exp M₀ := by
      rw [inv_le_iff_one_le_mul₀ hZ₂_pos]
      calc 1 = ((2 * π) ^ 2)⁻¹ * Real.exp M₀ * ((2 * π) ^ 2 * Real.exp (-M₀)) := by
            rw [Real.exp_neg]; field_simp [Real.two_pi_pos.ne']
        _ ≤ ((2 * π) ^ 2)⁻¹ * Real.exp M₀ * Z₂ := by gcongr
    have ht1 : |Z₁⁻¹ * (K₁ θ - K₂ θ)| ≤
        (2 * π)⁻¹ * Real.exp M₀ * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hZ₁_pos)]
      calc Z₁⁻¹ * |K₁ θ - K₂ θ|
          ≤ (((2 * π) ^ 2)⁻¹ * Real.exp M₀) * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) :=
            mul_le_mul hinv1 (hK_diff θ) (abs_nonneg _) (by positivity)
        _ ≤ (2 * π)⁻¹ * Real.exp M₀ * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
            have hsq : ((2 * π) ^ 2)⁻¹ ≤ (2 * π)⁻¹ :=
              inv_anti₀ Real.two_pi_pos (by nlinarith [Real.two_le_pi])
            gcongr
    have ht2 : |K₂ θ * (Z₁⁻¹ - Z₂⁻¹)| ≤
        (2 * π)⁻¹ * Real.exp (3 * M₀) * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
      have hK₂_pos : 0 < K₂ θ := lt_of_lt_of_le (by positivity) (hK_bound hρ' θ).1
      rw [abs_mul, abs_of_pos hK₂_pos,
        show Z₁⁻¹ - Z₂⁻¹ = (Z₂ - Z₁) / (Z₁ * Z₂) by field_simp [hZ₁_pos.ne', hZ₂_pos.ne'],
        abs_div, abs_of_pos (mul_pos hZ₁_pos hZ₂_pos), abs_sub_comm]
      calc K₂ θ * (|Z₁ - Z₂| / (Z₁ * Z₂))
          = K₂ θ * Z₁⁻¹ * Z₂⁻¹ * |Z₁ - Z₂| := by ring
        _ ≤ (2 * π * Real.exp M₀) * (((2 * π) ^ 2)⁻¹ * Real.exp M₀) *
              (((2 * π) ^ 2)⁻¹ * Real.exp M₀) * (2 * π * (L_K * Γ⁻¹ * ‖ρ - ρ'‖)) := by
            gcongr
            exact (hK_bound hρ' θ).2
        _ = (2 * π)⁻¹ * (2 * π)⁻¹ * Real.exp (3 * M₀) * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
            have h3 : Real.exp (3 * M₀) = Real.exp M₀ * Real.exp M₀ * Real.exp M₀ := by
              rw [show (3 * M₀ : ℝ) = M₀ + M₀ + M₀ by ring, Real.exp_add, Real.exp_add]
            rw [h3]
            have h2pi_ne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
            calc (2 * π * Real.exp M₀) * (((2 * π) ^ 2)⁻¹ * Real.exp M₀) *
                  (((2 * π) ^ 2)⁻¹ * Real.exp M₀) * (2 * π * (L_K * Γ⁻¹ * ‖ρ - ρ'‖))
                = ((2 * π) * (2 * π)⁻¹) * ((2 * π) * (2 * π)⁻¹) *
                    ((2 * π)⁻¹ * (2 * π)⁻¹ * (Real.exp M₀ * Real.exp M₀ * Real.exp M₀) *
                    (L_K * Γ⁻¹ * ‖ρ - ρ'‖)) := by ring
              _ = _ := by rw [mul_inv_cancel₀ h2pi_ne]; ring
        _ ≤ (2 * π)⁻¹ * Real.exp (3 * M₀) * (L_K * Γ⁻¹ * ‖ρ - ρ'‖) := by
            have hm : (2 * π)⁻¹ * (2 * π)⁻¹ ≤ (2 * π)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h2pi_inv_le (inv_nonneg.mpr Real.two_pi_pos.le)
            rw [mul_one] at hm
            gcongr
    refine (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq ?_)
    dsimp only [C₂]
    ring
  rw [norm_lp_one_eq_integral_abs]
  have hsub_ae := (Lp.coeFn_sub (selfConsistMap F h γ κ Γ n a ρ)
    (selfConsistMap F h γ κ Γ n a ρ')).trans
    ((ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
      (selfConsistFun F h γ κ Γ n a ρ)).sub
      (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
        (selfConsistFun F h γ κ Γ n a ρ')))
  have hsub_abs_ae :
      (fun θ : AddCircle (2 * π) ↦
        |(selfConsistMap F h γ κ Γ n a ρ - selfConsistMap F h γ κ Γ n a ρ') θ|) =ᵐ[volume]
      fun θ ↦
        |selfConsistFun F h γ κ Γ n a ρ θ - selfConsistFun F h γ κ Γ n a ρ' θ| :=
    hsub_ae.mono fun _ h ↦ by dsimp only; rw [h]; rfl
  rw [integral_congr_ae hsub_abs_ae, ← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp_rw [zero_add]
  calc ∫ θ in (0 : ℝ)..(2 * π),
        |selfConsistFun F h γ κ Γ n a ρ (θ : AddCircle (2 * π)) -
          selfConsistFun F h γ κ Γ n a ρ' (θ : AddCircle (2 * π))|
      = ∫ θ in (0 : ℝ)..(2 * π), |Z₁⁻¹ * K₁ θ - Z₂⁻¹ * K₂ θ| := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [selfConsistFun_coe, selfConsistFun_coe]
    _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (2 * π)⁻¹ * C₂ * Γ⁻¹ * ‖ρ - ρ'‖ :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (((hK₁_cont.const_mul Z₁⁻¹).sub
            (hK₂_cont.const_mul Z₂⁻¹)).abs.intervalIntegrable 0 (2 * π))
          intervalIntegrable_const fun θ _ ↦ hpt θ
    _ = C₂ * Γ⁻¹ * ‖ρ - ρ'‖ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          ← mul_assoc (2 * π), ← mul_assoc (2 * π), ← mul_assoc (2 * π),
          mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Contraction property of the self-consistency map `T` on `ProbDensity` for sufficiently large
diffusion `Γ` (`lem:uniqueness-homog`). -/
theorem contractingWith_selfConsistMap (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃ K : NNReal, K < 1 ∧
      ContractingWith K
        (fun ρ : ProbDensity ↦
          ⟨selfConsistMap F h γ κ Γ n a ρ.1,
            selfConsistMap_mem_probDensity F h γ κ Γ n a ρ.1⟩) := by
  obtain ⟨C₂, hC₂_nonneg, hLip⟩ := norm_selfConsistMap_sub_le F h γ κ n a
  refine ⟨max (1 : ℝ) (2 * C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Γ hΓ ↦ ?_⟩
  have hΓ_ge_one : 1 ≤ Γ := ((le_max_left _ _).trans_lt hΓ).le
  have hΓ_gt_twoC : 2 * C₂ < Γ := (le_max_right _ _).trans_lt hΓ
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ_ge_one
  let K : NNReal := ⟨C₂ * Γ⁻¹, by positivity⟩
  have hK_lt : K < 1 := by
    change C₂ * Γ⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hΓ_pos]
    linarith
  refine ⟨K, hK_lt, hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  change ‖selfConsistMap F h γ κ Γ n a x.1 - selfConsistMap F h γ κ Γ n a y.1‖ ≤
    (C₂ * Γ⁻¹) * ‖x.1 - y.1‖
  exact hLip hΓ_ge_one x.1 x.2 y.1 y.2

/-- Uniqueness and existence of the spatially homogeneous stationary state for sufficiently large
diffusion `Γ` (`lem:uniqueness-homog`). -/
theorem existsUnique_selfConsistMap (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρ : ProbDensity,
      selfConsistMap F h γ κ Γ n a ρ.1 = ρ.1 := by
  obtain ⟨Γ₀, hΓ₀, hcontr⟩ := contractingWith_selfConsistMap F h γ κ n a
  refine ⟨Γ₀, hΓ₀, fun Γ hΓ ↦ ?_⟩
  obtain ⟨K, _, hΦ_contr⟩ := hcontr Γ hΓ
  have hcomp : CompleteSpace ProbDensity := isComplete_probDensity.completeSpace_coe
  let ρ_unif : ProbDensity :=
    ⟨ContinuousMap.toLp 1 volume ℝ (ContinuousMap.const _ uniformDensity),
      ⟨(ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ)
          (volume : Measure (AddCircle (2 * π))) _).mono
        fun _ h ↦ by rw [h]; exact (inv_pos.mpr Real.two_pi_pos).le,
      by rw [integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ)
           (volume : Measure (AddCircle (2 * π))) _),
           ← AddCircle.intervalIntegral_preimage (2 * π) 0]
         simp [uniformDensity_def]
         field_simp [Real.pi_ne_zero]⟩⟩
  have hne : Nonempty ProbDensity := ⟨ρ_unif⟩
  exact ⟨hΦ_contr.fixedPoint _, congrArg Subtype.val hΦ_contr.fixedPoint_isFixedPt,
    fun y hy ↦ hΦ_contr.fixedPoint_unique (Subtype.ext hy)⟩

/-- Non-vacuity witness instantiating `contractingWith_selfConsistMap` and
`existsUnique_selfConsistMap` at `(F, h, γ, κ, n) = (1, 1, 1, 1, 1)` with `a ≡ 1`. -/
theorem nonvacuity_existsUnique_selfConsistMap :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀,
      (∃ K : NNReal, K < 1 ∧
        ContractingWith K
          (fun ρ : ProbDensity ↦
            ⟨selfConsistMap 1 1 1 1 Γ 1 (fun _ ↦ 1) ρ.1,
              selfConsistMap_mem_probDensity 1 1 1 1 Γ 1 (fun _ ↦ 1) ρ.1⟩)) ∧
      (∃! ρ : ProbDensity,
        selfConsistMap 1 1 1 1 Γ 1 (fun _ ↦ 1) ρ.1 = ρ.1) := by
  obtain ⟨Γ₁, hΓ₁, hcontr⟩ := contractingWith_selfConsistMap 1 1 1 1 1 (fun _ ↦ 1)
  obtain ⟨Γ₂, hΓ₂, huniq⟩ := existsUnique_selfConsistMap 1 1 1 1 1 (fun _ ↦ 1)
  exact ⟨max Γ₁ Γ₂, lt_of_lt_of_le hΓ₁ (le_max_left _ _), fun Γ hΓ ↦
    ⟨hcontr Γ ((le_max_left _ _).trans_lt hΓ), huniq Γ ((le_max_right _ _).trans_lt hΓ)⟩⟩

end Papers.arxiv_2603_18185


