module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, Sue Ann Campbell,
   "Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the
   Transport Equation", arXiv:2605.14319 (v1), https://arxiv.org/abs/2605.14319v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Core Definitions and Probability Integral Transform for Integrate-and-Fire Transport

This module defines the excitation-driven regime, single-neuron oscillation rate, asynchronous
steady-state voltage density, probability integral transform (phase map), inverse phase map, and
unit-interval fractional wraparound for one-dimensional integrate-and-fire neuron populations.

## Main declarations

- `Papers.arxiv_2605_14319.IsExcitationDriven`: positivity condition `0 < F v + I` across
  `[vReset, vThr]`.
- `Papers.arxiv_2605_14319.oscillationRate`: single-neuron oscillation frequency `Ω(I)`.
- `Papers.arxiv_2605_14319.asynchronousDensity`: normalized asynchronous stationary voltage
  density `ρ^v_{AS}(v)`.
- `Papers.arxiv_2605_14319.phaseTransform`: probability integral transform `g(v)` mapping
  `[vReset, vThr]` onto `[0, 1]`.
- `Papers.arxiv_2605_14319.invPhaseTransform`: inverse phase map `g⁻¹(u)` mapping `[0, 1]`
  onto `[vReset, vThr]`.
- `Papers.arxiv_2605_14319.modOne`: unit-interval wraparound `x - ⌊x⌋`.

## Source correspondence

- `main.tex` (`arXiv:2605.14319v1`): Background and Derivation of
  the Transport Mean Field Equations (equations around `\label{asy1}`, and
  periodic wraparound `mod(x, 1) = x - ⌊x⌋`).

## Formalization Notes

None in this module; formula discrepancies in the closed-form LIF, QIF, and inverse-flux
expressions are documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2605_14319

open MeasureTheory Set intervalIntegral Topology

@[expose] public section

/-- A one-dimensional integrate-and-fire neuron with subthreshold drift `F`, reset voltage
`vReset`, threshold voltage `vThr`, and total input current `I` operates in the excitation-driven
regime when `0 < F v + I` for every voltage `v ∈ [vReset, vThr]`. -/
def IsExcitationDriven (F : ℝ → ℝ) (vReset vThr I : ℝ) : Prop :=
  ∀ v ∈ Icc vReset vThr, 0 < F v + I

@[simp]
theorem isExcitationDriven_iff {F : ℝ → ℝ} {vReset vThr I : ℝ} :
    IsExcitationDriven F vReset vThr I ↔ ∀ v ∈ Icc vReset vThr, 0 < F v + I :=
  Iff.rfl

/-- Instantaneous single-neuron oscillation frequency `Ω(I)` for subthreshold drift `F` on
`[vReset, vThr]`, defined as `(∫_{vReset}^{vThr} (F(v') + I)⁻¹ dv')⁻¹` in the excitation-driven
regime and `0` otherwise. -/
noncomputable def oscillationRate (F : ℝ → ℝ) (vReset vThr I : ℝ) : ℝ :=
  by
    classical
    exact if IsExcitationDriven F vReset vThr I then
      (∫ v' in vReset..vThr, (F v' + I)⁻¹)⁻¹
    else 0

theorem oscillationRate_def (F : ℝ → ℝ) (vReset vThr I : ℝ) :
    oscillationRate F vReset vThr I =
      by
        classical
        exact if IsExcitationDriven F vReset vThr I then
          (∫ v' in vReset..vThr, (F v' + I)⁻¹)⁻¹
        else 0 :=
  rfl

theorem oscillationRate_of_isExcitationDriven {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hex : IsExcitationDriven F vReset vThr I) :
    oscillationRate F vReset vThr I = (∫ v' in vReset..vThr, (F v' + I)⁻¹)⁻¹ := by
  classical
  rw [oscillationRate]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hex h)

theorem oscillationRate_of_not_isExcitationDriven {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hex : ¬ IsExcitationDriven F vReset vThr I) :
    oscillationRate F vReset vThr I = 0 := by
  classical
  rw [oscillationRate]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hex)

/-- Asynchronous stationary voltage density `ρ^v_{AS}(v) = Ω(I) / (F(v) + I)`. -/
noncomputable def asynchronousDensity (F : ℝ → ℝ) (vReset vThr I v : ℝ) : ℝ :=
  oscillationRate F vReset vThr I / (F v + I)

theorem asynchronousDensity_def (F : ℝ → ℝ) (vReset vThr I v : ℝ) :
    asynchronousDensity F vReset vThr I v = oscillationRate F vReset vThr I / (F v + I) :=
  rfl

/-- Probability integral transform (phase map)
`g(v) = Ω(I) * ∫_{vReset}^{v} (F(v') + I)⁻¹ dv'`. -/
noncomputable def phaseTransform (F : ℝ → ℝ) (vReset vThr I v : ℝ) : ℝ :=
  oscillationRate F vReset vThr I * ∫ v' in vReset..v, (F v' + I)⁻¹

theorem phaseTransform_def (F : ℝ → ℝ) (vReset vThr I v : ℝ) :
    phaseTransform F vReset vThr I v =
      oscillationRate F vReset vThr I * ∫ v' in vReset..v, (F v' + I)⁻¹ :=
  rfl

/-- Inverse phase map `g⁻¹ : ℝ → ℝ` sending a phase `u ∈ [0, 1]` to the unique voltage
`v ∈ [vReset, vThr]` with `phaseTransform F vReset vThr I v = u`. -/
noncomputable def invPhaseTransform (F : ℝ → ℝ) (vReset vThr I u : ℝ) : ℝ :=
  Function.invFunOn (phaseTransform F vReset vThr I) (Icc vReset vThr) u

theorem invPhaseTransform_def (F : ℝ → ℝ) (vReset vThr I u : ℝ) :
    invPhaseTransform F vReset vThr I u =
      Function.invFunOn (phaseTransform F vReset vThr I) (Icc vReset vThr) u :=
  rfl

/-- Unit-interval periodic wraparound `mod(x, 1) = x - ⌊x⌋`. -/
noncomputable def modOne (x : ℝ) : ℝ :=
  Int.fract x

theorem modOne_def (x : ℝ) : modOne x = Int.fract x :=
  rfl

theorem modOne_eq_sub_floor (x : ℝ) : modOne x = x - ⌊x⌋ :=
  rfl

theorem modOne_nonneg (x : ℝ) : 0 ≤ modOne x :=
  Int.fract_nonneg x

theorem modOne_lt_one (x : ℝ) : modOne x < 1 :=
  Int.fract_lt_one x

theorem modOne_mem_Ico (x : ℝ) : modOne x ∈ Ico (0 : ℝ) 1 :=
  ⟨modOne_nonneg x, modOne_lt_one x⟩

@[simp]
theorem modOne_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : modOne x = x :=
  Int.fract_eq_self.mpr ⟨hx0, hx1⟩

theorem modOne_zero : modOne 0 = 0 :=
  Int.fract_zero

@[simp]
theorem modOne_one : modOne 1 = 0 :=
  Int.fract_one

@[simp]
theorem modOne_add_int (x : ℝ) (z : ℤ) : modOne (x + z) = modOne x :=
  Int.fract_add_intCast x z

@[simp]
theorem modOne_sub_int (x : ℝ) (z : ℤ) : modOne (x - z) = modOne x :=
  Int.fract_sub_intCast x z

@[simp]
theorem modOne_one_sub (x : ℝ) : modOne (1 - x) = modOne (-x) := by
  have h : (1 : ℝ) - x = -x + ((1 : ℤ) : ℝ) := by ring
  rw [h, modOne_add_int]

theorem modOne_neg_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    modOne (-x) = 1 - x := by
  rw [← modOne_one_sub, modOne_eq_self (by linarith) (by linarith)]

private lemma inv_drift_continuousOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    ContinuousOn (fun v' ↦ (F v' + I)⁻¹) (Icc vReset vThr) :=
  (hF.add continuousOn_const).inv₀ (fun v hv ↦ (hex v hv).ne')

private lemma inv_drift_intervalIntegrable {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset ≤ vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    IntervalIntegrable (fun v' ↦ (F v' + I)⁻¹) volume vReset vThr :=
  (inv_drift_continuousOn hF hex).intervalIntegrable_of_Icc hv

private lemma inv_drift_intervalIntegrable_sub {F : ℝ → ℝ} {vReset vThr I a b : ℝ}
    (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (ha : a ∈ Icc vReset vThr) (hb : b ∈ Icc vReset vThr) :
    IntervalIntegrable (fun v' ↦ (F v' + I)⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Icc vReset vThr := uIcc_subset_Icc ha hb
  exact ((inv_drift_continuousOn hF hex).mono hsub).intervalIntegrable

/-- In the excitation-driven regime with `vReset < vThr`, the oscillation rate `Ω(I)` is
strictly positive. -/
theorem oscillationRate_pos {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    0 < oscillationRate F vReset vThr I := by
  rw [oscillationRate_of_isExcitationDriven hex, inv_pos]
  exact integral_pos hv (inv_drift_continuousOn hF hex)
    (fun v hmem ↦ inv_nonneg.mpr (hex v (Ioc_subset_Icc_self hmem)).le)
    ⟨vReset, left_mem_Icc.mpr hv.le, inv_pos.mpr (hex vReset (left_mem_Icc.mpr hv.le))⟩

/-- In the excitation-driven regime, the asynchronous density is strictly positive on
`[vReset, vThr]`. -/
theorem asynchronousDensity_pos {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Icc vReset vThr) :
    0 < asynchronousDensity F vReset vThr I v :=
  div_pos (oscillationRate_pos hv hF hex) (hex v hv_mem)

/-- The asynchronous stationary density integrates to `1` over `[vReset, vThr]`. -/
theorem integral_asynchronousDensity {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    (∫ v in vReset..vThr, asynchronousDensity F vReset vThr I v) = 1 := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hΩ_eq := oscillationRate_of_isExcitationDriven hex
  have hint_pos : 0 < ∫ v' in vReset..vThr, (F v' + I)⁻¹ := by
    rw [← inv_pos, ← hΩ_eq]
    exact hΩ_pos
  simp only [asynchronousDensity, div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, hΩ_eq]
  exact inv_mul_cancel₀ hint_pos.ne'

/-- The asynchronous flux `(F(v) + I) * ρ^v_{AS}(v)` equals the constant oscillation rate `Ω(I)`. -/
theorem asynchronousFlux_eq_oscillationRate {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Icc vReset vThr) :
    (F v + I) * asynchronousDensity F vReset vThr I v = oscillationRate F vReset vThr I := by
  simp only [asynchronousDensity]
  exact mul_div_cancel₀ _ (hex v hv_mem).ne'

@[simp]
theorem phaseTransform_left (F : ℝ → ℝ) (vReset vThr I : ℝ) :
    phaseTransform F vReset vThr I vReset = 0 := by
  simp [phaseTransform]

theorem phaseTransform_right {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    phaseTransform F vReset vThr I vThr = 1 := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hΩ_eq := oscillationRate_of_isExcitationDriven hex
  have hint_pos : 0 < ∫ v' in vReset..vThr, (F v' + I)⁻¹ := by
    rw [← inv_pos, ← hΩ_eq]
    exact hΩ_pos
  rw [phaseTransform, hΩ_eq]
  exact inv_mul_cancel₀ hint_pos.ne'

/-- Derivative of the probability integral transform `g(v)` on `(vReset, vThr)`:
`g'(v) = Ω(I) / (F(v) + I)`. -/
theorem hasDerivAt_phaseTransform {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Ioo vReset vThr) :
    HasDerivAt (phaseTransform F vReset vThr I)
      (oscillationRate F vReset vThr I / (F v + I)) v := by
  have hcont : ContinuousOn (fun v' ↦ (F v' + I)⁻¹) (Icc vReset vThr) :=
    inv_drift_continuousOn hF hex
  have hint : IntervalIntegrable (fun v' ↦ (F v' + I)⁻¹) volume vReset v :=
    inv_drift_intervalIntegrable_sub hF hex (left_mem_Icc.mpr hv.le) (Ioo_subset_Icc_self hv_mem)
  have hmeas : StronglyMeasurableAtFilter (fun v' ↦ (F v' + I)⁻¹) (𝓝 v) volume :=
    (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv_mem
  have hcat : ContinuousAt (fun v' ↦ (F v' + I)⁻¹) v :=
    hcont.continuousAt (Icc_mem_nhds hv_mem.1 hv_mem.2)
  have hderiv := integral_hasDerivAt_right hint hmeas hcat
  have hmul := hderiv.const_mul (oscillationRate F vReset vThr I)
  rw [div_eq_mul_inv]
  exact hmul

/-- The probability integral transform `g` is continuous on `[vReset, vThr]`. -/
theorem phaseTransform_continuousOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset ≤ vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    ContinuousOn (phaseTransform F vReset vThr I) (Icc vReset vThr) := by
  have hint := inv_drift_intervalIntegrable hv hF hex
  have hcont : ContinuousOn (fun v ↦ ∫ v' in vReset..v, (F v' + I)⁻¹) (uIcc vReset vThr) :=
    continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hv] at hcont
  exact continuousOn_const.mul hcont

/-- The probability integral transform `g` is strictly increasing on `[vReset, vThr]`. -/
theorem phaseTransform_strictMonoOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    StrictMonoOn (phaseTransform F vReset vThr I) (Icc vReset vThr) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc vReset vThr)
    (phaseTransform_continuousOn hv.le hF hex) ?_
  intro v hv_int
  rw [interior_Icc] at hv_int
  rw [(hasDerivAt_phaseTransform hv hF hex hv_int).deriv]
  exact div_pos (oscillationRate_pos hv hF hex) (hex v (Ioo_subset_Icc_self hv_int))

/-- `g` maps `[vReset, vThr]` into `[0, 1]`. -/
theorem phaseTransform_mem_Icc {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Icc vReset vThr) :
    phaseTransform F vReset vThr I v ∈ Icc (0 : ℝ) 1 := by
  have hmono := (phaseTransform_strictMonoOn hv hF hex).monotoneOn
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = phaseTransform F vReset vThr I vReset :=
          (phaseTransform_left F vReset vThr I).symm
      _ ≤ phaseTransform F vReset vThr I v := hmono (left_mem_Icc.mpr hv.le) hv_mem hv_mem.1
  · calc phaseTransform F vReset vThr I v ≤ phaseTransform F vReset vThr I vThr :=
          hmono hv_mem (right_mem_Icc.mpr hv.le) hv_mem.2
      _ = 1 := phaseTransform_right hv hF hex

/-- Surjectivity of `g` from `[vReset, vThr]` onto `[0, 1]`. -/
theorem phaseTransform_surjOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    SurjOn (phaseTransform F vReset vThr I) (Icc vReset vThr) (Icc (0 : ℝ) 1) := by
  have hIVT := intermediate_value_Icc hv.le (phaseTransform_continuousOn hv.le hF hex)
  rwa [phaseTransform_left, phaseTransform_right hv hF hex] at hIVT

/-- Bijectivity of `g` from `[vReset, vThr]` onto `[0, 1]`. -/
theorem phaseTransform_bijOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    BijOn (phaseTransform F vReset vThr I) (Icc vReset vThr) (Icc (0 : ℝ) 1) :=
  ⟨fun _ hv_mem ↦ phaseTransform_mem_Icc hv hF hex hv_mem,
   (phaseTransform_strictMonoOn hv hF hex).injOn,
   phaseTransform_surjOn hv hF hex⟩

theorem invPhaseTransform_mem_Icc {F : ℝ → ℝ} {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hu : u ∈ Icc (0 : ℝ) 1) :
    invPhaseTransform F vReset vThr I u ∈ Icc vReset vThr := by
  obtain ⟨v, hv_mem, hgv⟩ := phaseTransform_surjOn hv hF hex hu
  exact Function.invFunOn_mem ⟨v, hv_mem, hgv⟩

theorem phaseTransform_invPhaseTransform {F : ℝ → ℝ} {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hu : u ∈ Icc (0 : ℝ) 1) :
    phaseTransform F vReset vThr I (invPhaseTransform F vReset vThr I u) = u := by
  obtain ⟨v, hv_mem, hgv⟩ := phaseTransform_surjOn hv hF hex hu
  exact Function.invFunOn_eq ⟨v, hv_mem, hgv⟩

theorem invPhaseTransform_phaseTransform {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Icc vReset vThr) :
    invPhaseTransform F vReset vThr I (phaseTransform F vReset vThr I v) = v := by
  have hinj := (phaseTransform_strictMonoOn hv hF hex).injOn
  have hmem := invPhaseTransform_mem_Icc hv hF hex (phaseTransform_mem_Icc hv hF hex hv_mem)
  exact hinj hmem hv_mem
    (phaseTransform_invPhaseTransform hv hF hex (phaseTransform_mem_Icc hv hF hex hv_mem))

theorem invPhaseTransform_zero {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    invPhaseTransform F vReset vThr I 0 = vReset := by
  rw [← phaseTransform_left F vReset vThr I]
  exact invPhaseTransform_phaseTransform hv hF hex (left_mem_Icc.mpr hv.le)

theorem invPhaseTransform_one {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    invPhaseTransform F vReset vThr I 1 = vThr := by
  rw [← phaseTransform_right hv hF hex]
  exact invPhaseTransform_phaseTransform hv hF hex (right_mem_Icc.mpr hv.le)

/-- The inverse phase map `g⁻¹` is strictly increasing on `[0, 1]`. -/
theorem invPhaseTransform_strictMonoOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    StrictMonoOn (invPhaseTransform F vReset vThr I) (Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hmono := phaseTransform_strictMonoOn hv hF hex
  have hv₁ := invPhaseTransform_mem_Icc hv hF hex hu₁
  have hv₂ := invPhaseTransform_mem_Icc hv hF hex hu₂
  by_contra hle
  push Not at hle
  have hge : phaseTransform F vReset vThr I (invPhaseTransform F vReset vThr I u₂) ≤
      phaseTransform F vReset vThr I (invPhaseTransform F vReset vThr I u₁) :=
    hmono.monotoneOn hv₂ hv₁ hle
  rw [phaseTransform_invPhaseTransform hv hF hex hu₁,
    phaseTransform_invPhaseTransform hv hF hex hu₂] at hge
  linarith

/-- `g⁻¹` maps `(0, 1)` into `(vReset, vThr)`. -/
theorem invPhaseTransform_mem_Ioo {F : ℝ → ℝ} {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hu : u ∈ Ioo (0 : ℝ) 1) :
    invPhaseTransform F vReset vThr I u ∈ Ioo vReset vThr := by
  have hmono := invPhaseTransform_strictMonoOn hv hF hex
  refine ⟨?_, ?_⟩
  · calc vReset = invPhaseTransform F vReset vThr I 0 := (invPhaseTransform_zero hv hF hex).symm
      _ < invPhaseTransform F vReset vThr I u :=
        hmono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hu) hu.1
  · calc invPhaseTransform F vReset vThr I u < invPhaseTransform F vReset vThr I 1 :=
        hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr zero_le_one) hu.2
      _ = vThr := invPhaseTransform_one hv hF hex

/-- The inverse phase map `g⁻¹` is continuous on `[0, 1]`. -/
theorem invPhaseTransform_continuousOn {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    ContinuousOn (invPhaseTransform F vReset vThr I) (Icc (0 : ℝ) 1) := by
  have hcomp : IsCompact (Icc vReset vThr) := isCompact_Icc
  have hbij := phaseTransform_bijOn hv hF hex
  have hcont := phaseTransform_continuousOn hv.le hF hex
  have hinv : ContinuousOn (invPhaseTransform F vReset vThr I)
      (phaseTransform F vReset vThr I '' Icc vReset vThr) :=
    hcont.continuousOn_invFunOn_image_of_isCompact hcomp Subset.rfl hbij.injOn (by simp)
  rwa [hbij.image_eq] at hinv

/-- Derivative of the inverse phase map `g⁻¹` on `(0, 1)`:
`(g⁻¹)'(u) = (F(g⁻¹(u)) + I) / Ω(I)`. -/
theorem hasDerivAt_invPhaseTransform {F : ℝ → ℝ} {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (invPhaseTransform F vReset vThr I)
      ((F (invPhaseTransform F vReset vThr I u) + I) / oscillationRate F vReset vThr I) u := by
  have hv_int := invPhaseTransform_mem_Ioo hv hF hex hu
  have hv_mem := Ioo_subset_Icc_self hv_int
  have hcont_at : ContinuousAt (invPhaseTransform F vReset vThr I) u :=
    (invPhaseTransform_continuousOn hv hF hex).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hf_deriv := hasDerivAt_phaseTransform hv hF hex hv_int
  have hf'_ne :
      oscillationRate F vReset vThr I / (F (invPhaseTransform F vReset vThr I u) + I) ≠ 0 :=
    div_ne_zero (oscillationRate_pos hv hF hex).ne' (hex _ hv_mem).ne'
  have hfg : ∀ᶠ y in nhds u,
      phaseTransform F vReset vThr I (invPhaseTransform F vReset vThr I y) = y := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy
    exact phaseTransform_invPhaseTransform hv hF hex hy
  have hinv := HasDerivAt.of_local_left_inverse hcont_at hf_deriv hf'_ne hfg
  rwa [inv_div] at hinv

end

end Papers.arxiv_2605_14319
