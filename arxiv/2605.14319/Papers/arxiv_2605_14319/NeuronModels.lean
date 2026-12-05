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

public import Papers.arxiv_2605_14319.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Form Phase Maps and Firing Rates for LIF and QIF Neurons

This module specializes the general transport mean-field formulas from
`Papers.arxiv_2605_14319.Basic` to the leaky integrate-and-fire (`F(v) = -v`) and quadratic
integrate-and-fire (`F(v) = v^2`) neuron models under constant input current `I`.

## Main declarations

- `Papers.arxiv_2605_14319.lifDrift`, `lifOscillationRate`, `lifPhaseTransform`,
  `lifInvPhaseTransform`, `lifBoundaryCharacteristic`, `lifFiringRate`: closed-form LIF
  expressions and proofs that they agree with the integral and inverse-function definitions.
- `Papers.arxiv_2605_14319.qifDrift`, `qifOscillationRate`, `qifPhaseTransform`,
  `qifInvPhaseTransform`, `qifBoundaryCharacteristic`, `qifFiringRate`: closed-form QIF
  expressions and proofs that they agree with the integral and inverse-function definitions.

## Source correspondence

- `main.tex` (`arXiv:2605.14319v1`): Single, Uncoupled Population
  with Constant Input (LIF and QIF probability integral transforms, inverse phase transforms,
  boundary characteristics, and firing-rate fluctuations).

## Formalization Notes

The closed-form LIF inverse phase map and oscillation rate and the QIF boundary characteristic
and oscillation rate incorporate the sign and reciprocal corrections documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2605_14319

open MeasureTheory Set intervalIntegral

@[expose] public section

/-! ### Leaky Integrate-and-Fire (LIF) Model -/

/-- Subthreshold drift `F(v) = -v` for the leaky integrate-and-fire (LIF) neuron. -/
def lifDrift (v : ℝ) : ℝ :=
  -v

theorem lifDrift_def : lifDrift = fun v ↦ -v :=
  rfl

@[simp]
theorem lifDrift_apply (v : ℝ) : lifDrift v = -v :=
  rfl

/-- For `vReset ≤ vThr`, the LIF neuron operates in the excitation-driven regime if and only if
`vThr < I`. -/
theorem isExcitationDriven_lif_iff {vReset vThr I : ℝ} (hv : vReset ≤ vThr) :
    IsExcitationDriven lifDrift vReset vThr I ↔ vThr < I := by
  rw [isExcitationDriven_iff]
  refine ⟨fun hex ↦ ?_, fun hI v hv_mem ↦ ?_⟩
  · have hthr := hex vThr (right_mem_Icc.mpr hv)
    simp only [lifDrift_apply] at hthr
    linarith
  · simp only [lifDrift_apply]
    linarith [hv_mem.2]

/-- Closed-form LIF oscillation rate `Ω_{LIF}(I) = (log(-vReset + I) - log(-vThr + I))⁻¹`. -/
noncomputable def lifOscillationRate (vReset vThr I : ℝ) : ℝ :=
  (Real.log (-vReset + I) - Real.log (-vThr + I))⁻¹

theorem lifOscillationRate_def (vReset vThr I : ℝ) :
    lifOscillationRate vReset vThr I = (Real.log (-vReset + I) - Real.log (-vThr + I))⁻¹ :=
  rfl

/-- Closed-form LIF probability integral transform
`g_{LIF}(v) = Ω_{LIF}(I) * (log(-vReset + I) - log(-v + I))`. -/
noncomputable def lifPhaseTransform (vReset vThr I v : ℝ) : ℝ :=
  lifOscillationRate vReset vThr I * (Real.log (-vReset + I) - Real.log (-v + I))

theorem lifPhaseTransform_def (vReset vThr I v : ℝ) :
    lifPhaseTransform vReset vThr I v =
      lifOscillationRate vReset vThr I * (Real.log (-vReset + I) - Real.log (-v + I)) :=
  rfl

/-- Closed-form LIF inverse phase transform
`g_{LIF}⁻¹(u) = I - exp(-u / Ω_{LIF}(I)) * (-vReset + I)`. -/
noncomputable def lifInvPhaseTransform (vReset vThr I u : ℝ) : ℝ :=
  I - Real.exp (-u / lifOscillationRate vReset vThr I) * (-vReset + I)

theorem lifInvPhaseTransform_def (vReset vThr I u : ℝ) :
    lifInvPhaseTransform vReset vThr I u =
      I - Real.exp (-u / lifOscillationRate vReset vThr I) * (-vReset + I) :=
  rfl

/-- Closed-form LIF boundary characteristic
`\tilde{v}_{LIF}(t) = g_{LIF}⁻¹(mod(-Ω_{LIF}(I) * t, 1))`. -/
noncomputable def lifBoundaryCharacteristic (vReset vThr I t : ℝ) : ℝ :=
  lifInvPhaseTransform vReset vThr I (modOne (-lifOscillationRate vReset vThr I * t))

theorem lifBoundaryCharacteristic_def (vReset vThr I t : ℝ) :
    lifBoundaryCharacteristic vReset vThr I t =
      lifInvPhaseTransform vReset vThr I (modOne (-lifOscillationRate vReset vThr I * t)) :=
  rfl

/-- Closed-form LIF firing rate
`ν_{LIF}(t) = ρ₀(\tilde{v}_{LIF}(t)) * (-\tilde{v}_{LIF}(t) + I)`. -/
noncomputable def lifFiringRate (ρ₀ : ℝ → ℝ) (vReset vThr I t : ℝ) : ℝ :=
  ρ₀ (lifBoundaryCharacteristic vReset vThr I t) *
    (-lifBoundaryCharacteristic vReset vThr I t + I)

theorem lifFiringRate_def (ρ₀ : ℝ → ℝ) (vReset vThr I t : ℝ) :
    lifFiringRate ρ₀ vReset vThr I t =
      ρ₀ (lifBoundaryCharacteristic vReset vThr I t) *
        (-lifBoundaryCharacteristic vReset vThr I t + I) :=
  rfl

/-- Positivity of the closed-form LIF oscillation rate when `vReset < vThr < I`. -/
theorem lifOscillationRate_pos {vReset vThr I : ℝ} (hv : vReset < vThr) (hI : vThr < I) :
    0 < lifOscillationRate vReset vThr I := by
  rw [lifOscillationRate_def, inv_pos]
  have hlog : Real.log (-vThr + I) < Real.log (-vReset + I) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

private lemma lif_integral_eq {vReset v I : ℝ} (hv : vReset ≤ v) (hI : v < I) :
    (∫ v' in vReset..v, (lifDrift v' + I)⁻¹) = Real.log (-vReset + I) - Real.log (-v + I) := by
  have hderiv : ∀ v' ∈ uIcc vReset v,
      HasDerivAt (fun x ↦ -Real.log (-x + I)) ((lifDrift v' + I)⁻¹) v' := by
    intro v' hv'
    rw [uIcc_of_le hv] at hv'
    have hpos : 0 < -v' + I := by linarith [hv'.2]
    have h1 : HasDerivAt (fun x ↦ -x + I) (-1 + 0) v' :=
      (hasDerivAt_id v').neg.add (hasDerivAt_const v' I)
    have h2 := (h1.log hpos.ne').neg
    convert h2 using 1
    simp only [lifDrift_apply]
    field_simp [hpos.ne']
    ring
  have hint : IntervalIntegrable (fun v' ↦ (lifDrift v' + I)⁻¹) volume vReset v := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hv]
    refine (continuous_neg.add continuous_const).continuousOn.inv₀ fun v' hv' ↦ ?_
    simp only [Pi.add_apply]
    linarith [hv'.2]
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The general oscillation rate specialized to `F(v) = -v` equals `lifOscillationRate`. -/
theorem oscillationRate_lif {vReset vThr I : ℝ} (hv : vReset < vThr) (hI : vThr < I) :
    oscillationRate lifDrift vReset vThr I = lifOscillationRate vReset vThr I := by
  have hex := (isExcitationDriven_lif_iff hv.le).mpr hI
  rw [oscillationRate_of_isExcitationDriven hex, lifOscillationRate_def,
    lif_integral_eq hv.le hI]

/-- The general probability integral transform specialized to `F(v) = -v` agrees with
`lifPhaseTransform` on `[vReset, vThr]`. -/
theorem phaseTransform_lif {vReset vThr I v : ℝ} (hv : vReset < vThr) (hI : vThr < I)
    (hv_mem : v ∈ Icc vReset vThr) :
    phaseTransform lifDrift vReset vThr I v = lifPhaseTransform vReset vThr I v := by
  rw [phaseTransform_def, oscillationRate_lif hv hI, lifPhaseTransform_def,
    lif_integral_eq hv_mem.1 (lt_of_le_of_lt hv_mem.2 hI)]

/-- Right-inverse identity `g_{LIF}(g_{LIF}⁻¹(u)) = u` for all `u : ℝ` when
`vReset < vThr < I`. -/
@[simp]
theorem lifPhaseTransform_lifInvPhaseTransform {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hI : vThr < I) (u : ℝ) :
    lifPhaseTransform vReset vThr I (lifInvPhaseTransform vReset vThr I u) = u := by
  have hΩ_ne : lifOscillationRate vReset vThr I ≠ 0 := (lifOscillationRate_pos hv hI).ne'
  have hpos_reset : 0 < -vReset + I := by linarith
  have hsub : -(lifInvPhaseTransform vReset vThr I u) + I =
      Real.exp (-u / lifOscillationRate vReset vThr I) * (-vReset + I) := by
    rw [lifInvPhaseTransform_def]
    ring
  rw [lifPhaseTransform_def, hsub,
    Real.log_mul (Real.exp_ne_zero _) hpos_reset.ne', Real.log_exp]
  have hdiff : Real.log (-vReset + I) -
      (-u / lifOscillationRate vReset vThr I + Real.log (-vReset + I)) =
      u / lifOscillationRate vReset vThr I := by ring
  rw [hdiff, mul_div_cancel₀ _ hΩ_ne]

/-- Left-inverse identity `g_{LIF}⁻¹(g_{LIF}(v)) = v` for `v < I` when `vReset < vThr < I`. -/
@[simp]
theorem lifInvPhaseTransform_lifPhaseTransform {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hI : vThr < I) (hvI : v < I) :
    lifInvPhaseTransform vReset vThr I (lifPhaseTransform vReset vThr I v) = v := by
  have hΩ_ne : lifOscillationRate vReset vThr I ≠ 0 := (lifOscillationRate_pos hv hI).ne'
  have hpos_reset : 0 < -vReset + I := by linarith
  have hpos_v : 0 < -v + I := by linarith
  have harg : -(lifPhaseTransform vReset vThr I v) / lifOscillationRate vReset vThr I =
      Real.log (-v + I) - Real.log (-vReset + I) := by
    rw [lifPhaseTransform_def]
    field_simp [hΩ_ne]
    ring
  rw [lifInvPhaseTransform_def, harg, Real.exp_sub, Real.exp_log hpos_v, Real.exp_log hpos_reset,
    div_mul_cancel₀ _ hpos_reset.ne']
  ring

private lemma lifInvPhaseTransform_mem_Icc {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hI : vThr < I) (hu : u ∈ Icc (0 : ℝ) 1) :
    lifInvPhaseTransform vReset vThr I u ∈ Icc vReset vThr := by
  have hΩ_pos : 0 < lifOscillationRate vReset vThr I := lifOscillationRate_pos hv hI
  have hpos_reset : 0 < -vReset + I := by linarith
  have hpos_thr : 0 < -vThr + I := by linarith
  have hexp_hi : Real.exp (-u / lifOscillationRate vReset vThr I) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) hΩ_pos.le
  have hexp_lo : (-vThr + I) / (-vReset + I) ≤
      Real.exp (-u / lifOscillationRate vReset vThr I) := by
    have hlog_eq : (-vThr + I) / (-vReset + I) =
        Real.exp (-1 / lifOscillationRate vReset vThr I) := by
      rw [lifOscillationRate_def, neg_div, one_div, inv_inv]
      have hsub : -(Real.log (-vReset + I) - Real.log (-vThr + I)) =
          Real.log (-vThr + I) - Real.log (-vReset + I) := by ring
      rw [hsub, Real.exp_sub, Real.exp_log hpos_thr, Real.exp_log hpos_reset]
    rw [hlog_eq, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg hu.2) hΩ_pos.le
  rw [lifInvPhaseTransform_def]
  refine ⟨?_, ?_⟩
  · have hmul : Real.exp (-u / lifOscillationRate vReset vThr I) * (-vReset + I) ≤
        1 * (-vReset + I) := mul_le_mul_of_nonneg_right hexp_hi hpos_reset.le
    linarith
  · have hmul : (-vThr + I) / (-vReset + I) * (-vReset + I) ≤
        Real.exp (-u / lifOscillationRate vReset vThr I) * (-vReset + I) :=
      mul_le_mul_of_nonneg_right hexp_lo hpos_reset.le
    rw [div_mul_cancel₀ _ hpos_reset.ne'] at hmul
    linarith

/-- The general inverse phase transform specialized to `F(v) = -v` agrees with
`lifInvPhaseTransform` on `[0, 1]`. -/
theorem invPhaseTransform_lif {vReset vThr I u : ℝ} (hv : vReset < vThr) (hI : vThr < I)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    invPhaseTransform lifDrift vReset vThr I u = lifInvPhaseTransform vReset vThr I u := by
  have hex := (isExcitationDriven_lif_iff hv.le).mpr hI
  have hmem := lifInvPhaseTransform_mem_Icc hv hI hu
  have hlinv :=
    invPhaseTransform_phaseTransform (F := lifDrift) hv continuous_neg.continuousOn hex hmem
  rwa [phaseTransform_lif hv hI hmem, lifPhaseTransform_lifInvPhaseTransform hv hI u] at hlinv

/-- Equivalence of `lifBoundaryCharacteristic` with the general boundary characteristic
`g⁻¹(mod(-Ω(I) * t, 1))`. -/
theorem lifBoundaryCharacteristic_eq {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hI : vThr < I) :
    lifBoundaryCharacteristic vReset vThr I t =
      invPhaseTransform lifDrift vReset vThr I
        (modOne (-oscillationRate lifDrift vReset vThr I * t)) := by
  rw [lifBoundaryCharacteristic_def, oscillationRate_lif hv hI]
  exact (invPhaseTransform_lif hv hI (Set.Ico_subset_Icc_self (modOne_mem_Ico _))).symm

/-- Equivalence of `lifFiringRate` with the general firing-rate formula. -/
theorem lifFiringRate_eq (ρ₀ : ℝ → ℝ) {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hI : vThr < I) :
    lifFiringRate ρ₀ vReset vThr I t =
      ρ₀ (invPhaseTransform lifDrift vReset vThr I
          (modOne (-oscillationRate lifDrift vReset vThr I * t))) *
        (lifDrift (invPhaseTransform lifDrift vReset vThr I
          (modOne (-oscillationRate lifDrift vReset vThr I * t))) + I) := by
  rw [lifFiringRate_def, lifBoundaryCharacteristic_eq hv hI, lifDrift_apply]

/-! ### Quadratic Integrate-and-Fire (QIF) Model -/

/-- Subthreshold drift `F(v) = v^2` for the quadratic integrate-and-fire (QIF) neuron. -/
def qifDrift (v : ℝ) : ℝ :=
  v ^ 2

theorem qifDrift_def : qifDrift = fun v ↦ v ^ 2 :=
  rfl

@[simp]
theorem qifDrift_apply (v : ℝ) : qifDrift v = v ^ 2 :=
  rfl

/-- For any positive total input current `0 < I`, the QIF neuron operates in the
excitation-driven regime on every interval `[vReset, vThr]`. -/
theorem isExcitationDriven_qif_of_pos {vReset vThr I : ℝ} (hI : 0 < I) :
    IsExcitationDriven qifDrift vReset vThr I := by
  intro v _
  simp only [qifDrift_apply]
  positivity

/-- Closed-form QIF oscillation rate
`Ω_{QIF}(I) = √I / (arctan(vThr / √I) - arctan(vReset / √I))`. -/
noncomputable def qifOscillationRate (vReset vThr I : ℝ) : ℝ :=
  Real.sqrt I / (Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I))

theorem qifOscillationRate_def (vReset vThr I : ℝ) :
    qifOscillationRate vReset vThr I =
      Real.sqrt I / (Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) :=
  rfl

/-- Closed-form QIF probability integral transform
`g_{QIF}(v) = Ω_{QIF}(I) * ((arctan(v / √I) - arctan(vReset / √I)) / √I)`. -/
noncomputable def qifPhaseTransform (vReset vThr I v : ℝ) : ℝ :=
  qifOscillationRate vReset vThr I *
    ((Real.arctan (v / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) / Real.sqrt I)

theorem qifPhaseTransform_def (vReset vThr I v : ℝ) :
    qifPhaseTransform vReset vThr I v =
      qifOscillationRate vReset vThr I *
        ((Real.arctan (v / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) / Real.sqrt I) :=
  rfl

/-- Closed-form QIF inverse phase transform
`g_{QIF}⁻¹(u) = √I * tan(u * √I / Ω_{QIF}(I) + arctan(vReset / √I))`. -/
noncomputable def qifInvPhaseTransform (vReset vThr I u : ℝ) : ℝ :=
  Real.sqrt I *
    Real.tan (u * Real.sqrt I / qifOscillationRate vReset vThr I +
      Real.arctan (vReset / Real.sqrt I))

theorem qifInvPhaseTransform_def (vReset vThr I u : ℝ) :
    qifInvPhaseTransform vReset vThr I u =
      Real.sqrt I *
        Real.tan (u * Real.sqrt I / qifOscillationRate vReset vThr I +
          Real.arctan (vReset / Real.sqrt I)) :=
  rfl

/-- Closed-form QIF boundary characteristic
`\tilde{v}_{QIF}(t) = g_{QIF}⁻¹(mod(-Ω_{QIF}(I) * t, 1))`. -/
noncomputable def qifBoundaryCharacteristic (vReset vThr I t : ℝ) : ℝ :=
  qifInvPhaseTransform vReset vThr I (modOne (-qifOscillationRate vReset vThr I * t))

theorem qifBoundaryCharacteristic_def (vReset vThr I t : ℝ) :
    qifBoundaryCharacteristic vReset vThr I t =
      qifInvPhaseTransform vReset vThr I (modOne (-qifOscillationRate vReset vThr I * t)) :=
  rfl

/-- Closed-form QIF firing rate
`ν_{QIF}(t) = ρ₀(\tilde{v}_{QIF}(t)) * (\tilde{v}_{QIF}(t)^2 + I)`. -/
noncomputable def qifFiringRate (ρ₀ : ℝ → ℝ) (vReset vThr I t : ℝ) : ℝ :=
  ρ₀ (qifBoundaryCharacteristic vReset vThr I t) *
    (qifBoundaryCharacteristic vReset vThr I t ^ 2 + I)

theorem qifFiringRate_def (ρ₀ : ℝ → ℝ) (vReset vThr I t : ℝ) :
    qifFiringRate ρ₀ vReset vThr I t =
      ρ₀ (qifBoundaryCharacteristic vReset vThr I t) *
        (qifBoundaryCharacteristic vReset vThr I t ^ 2 + I) :=
  rfl

/-- Positivity of the closed-form QIF oscillation rate when `vReset < vThr` and `0 < I`. -/
theorem qifOscillationRate_pos {vReset vThr I : ℝ} (hv : vReset < vThr) (hI : 0 < I) :
    0 < qifOscillationRate vReset vThr I := by
  have hs : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have harctan : Real.arctan (vReset / Real.sqrt I) < Real.arctan (vThr / Real.sqrt I) :=
    Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right hv hs)
  rw [qifOscillationRate_def]
  exact div_pos hs (sub_pos.mpr harctan)

private lemma qif_integral_eq {vReset v I : ℝ} (hI : 0 < I) :
    (∫ v' in vReset..v, (qifDrift v' + I)⁻¹) =
      (Real.arctan (v / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) / Real.sqrt I := by
  set s := Real.sqrt I
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  have hsq : s ^ 2 = I := Real.sq_sqrt hI.le
  have hderiv : ∀ v' ∈ uIcc vReset v,
      HasDerivAt (fun x ↦ Real.arctan (x / s) / s) ((qifDrift v' + I)⁻¹) v' := by
    intro v' _
    have h1 : HasDerivAt (fun x ↦ x / s) (1 / s) v' := (hasDerivAt_id v').div_const s
    have hcomp : HasDerivAt (fun x ↦ Real.arctan (x / s)) (1 / (1 + (v' / s) ^ 2) * (1 / s)) v' :=
      HasDerivAt.comp (h₂ := Real.arctan) v' (Real.hasDerivAt_arctan (v' / s)) h1
    have h2 : HasDerivAt (fun x ↦ Real.arctan (x / s) / s)
        ((1 / (1 + (v' / s) ^ 2) * (1 / s)) / s) v' :=
      hcomp.div_const s
    convert h2 using 1
    simp only [qifDrift_apply]
    have hpos1 : v' ^ 2 + I ≠ 0 := by positivity
    have hpos2 : s ^ 2 + v' ^ 2 ≠ 0 := by positivity
    rw [← hsq] at hpos1 ⊢
    field_simp [hs_ne, hpos1, hpos2]
    ring
  have hint : IntervalIntegrable (fun v' ↦ (qifDrift v' + I)⁻¹) volume vReset v := by
    refine Continuous.intervalIntegrable ?_ vReset v
    refine ((continuous_pow 2).add continuous_const).inv₀ fun v' ↦ ?_
    simp only [Pi.add_apply]
    positivity
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- The general oscillation rate specialized to `F(v) = v^2` equals `qifOscillationRate`. -/
theorem oscillationRate_qif {vReset vThr I : ℝ} (_hv : vReset < vThr) (hI : 0 < I) :
    oscillationRate qifDrift vReset vThr I = qifOscillationRate vReset vThr I := by
  have hex := isExcitationDriven_qif_of_pos (vReset := vReset) (vThr := vThr) hI
  rw [oscillationRate_of_isExcitationDriven hex, qifOscillationRate_def,
    qif_integral_eq hI, inv_div]

/-- The general probability integral transform specialized to `F(v) = v^2` agrees with
`qifPhaseTransform` on `[vReset, vThr]`. -/
theorem phaseTransform_qif {vReset vThr I v : ℝ} (hv : vReset < vThr) (hI : 0 < I)
    (_hv_mem : v ∈ Icc vReset vThr) :
    phaseTransform qifDrift vReset vThr I v = qifPhaseTransform vReset vThr I v := by
  rw [phaseTransform_def, oscillationRate_qif hv hI, qifPhaseTransform_def, qif_integral_eq hI]

private lemma qif_angle_eq {vReset vThr I : ℝ} (hv : vReset < vThr) (hI : 0 < I) (u : ℝ) :
    u * Real.sqrt I / qifOscillationRate vReset vThr I + Real.arctan (vReset / Real.sqrt I) =
      (1 - u) * Real.arctan (vReset / Real.sqrt I) + u * Real.arctan (vThr / Real.sqrt I) := by
  have hs : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have harctan : Real.arctan (vReset / Real.sqrt I) < Real.arctan (vThr / Real.sqrt I) :=
    Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right hv hs)
  have hsub_ne : Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I) ≠ 0 :=
    (sub_pos.mpr harctan).ne'
  rw [qifOscillationRate_def]
  field_simp [hs.ne', hsub_ne]
  ring

private lemma qif_angle_mem_Ioo {vReset vThr I u : ℝ} (hv : vReset < vThr) (hI : 0 < I)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    u * Real.sqrt I / qifOscillationRate vReset vThr I + Real.arctan (vReset / Real.sqrt I) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [qif_angle_eq hv hI u]
  set a := Real.arctan (vReset / Real.sqrt I)
  set b := Real.arctan (vThr / Real.sqrt I)
  have ha_lo : -(Real.pi / 2) < a := Real.neg_pi_div_two_lt_arctan _
  have ha_hi : a < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hb_lo : -(Real.pi / 2) < b := Real.neg_pi_div_two_lt_arctan _
  have hb_hi : b < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  rcases eq_or_lt_of_le hu.1 with rfl | hu0_pos
  · simp [ha_lo, ha_hi]
  · have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    refine ⟨?_, ?_⟩
    · have h1 : (1 - u) * (-(Real.pi / 2)) ≤ (1 - u) * a :=
        mul_le_mul_of_nonneg_left ha_lo.le hu1
      have h2 : u * (-(Real.pi / 2)) < u * b :=
        mul_lt_mul_of_pos_left hb_lo hu0_pos
      linarith
    · have h1 : (1 - u) * a ≤ (1 - u) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left ha_hi.le hu1
      have h2 : u * b < u * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left hb_hi hu0_pos
      linarith

/-- Right-inverse identity `g_{QIF}(g_{QIF}⁻¹(u)) = u` for `u ∈ [0, 1]` when `vReset < vThr` and
`0 < I`. -/
@[simp]
theorem qifPhaseTransform_qifInvPhaseTransform {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hI : 0 < I) (hu : u ∈ Icc (0 : ℝ) 1) :
    qifPhaseTransform vReset vThr I (qifInvPhaseTransform vReset vThr I u) = u := by
  have hs : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have harctan : Real.arctan (vReset / Real.sqrt I) < Real.arctan (vThr / Real.sqrt I) :=
    Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right hv hs)
  have hsub_ne : Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I) ≠ 0 :=
    (sub_pos.mpr harctan).ne'
  have hang := qif_angle_mem_Ioo hv hI hu
  rw [qifPhaseTransform_def, qifInvPhaseTransform_def,
    mul_div_cancel_left₀ _ hs.ne', Real.arctan_tan hang.1 hang.2, add_sub_cancel_right,
    qifOscillationRate_def]
  field_simp [hs.ne', hsub_ne]

private lemma qifInvPhaseTransform_mem_Icc {vReset vThr I u : ℝ}
    (hv : vReset < vThr) (hI : 0 < I) (hu : u ∈ Icc (0 : ℝ) 1) :
    qifInvPhaseTransform vReset vThr I u ∈ Icc vReset vThr := by
  have hs : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  set a := Real.arctan (vReset / Real.sqrt I)
  set b := Real.arctan (vThr / Real.sqrt I)
  set θ := u * Real.sqrt I / qifOscillationRate vReset vThr I + a
  have hab : a ≤ b := (Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right hv hs)).le
  have hθ_eq : θ = (1 - u) * a + u * b := qif_angle_eq hv hI u
  have ha_θ : a ≤ θ := by
    rw [hθ_eq]
    nlinarith [hu.1]
  have hθ_b : θ ≤ b := by
    rw [hθ_eq]
    nlinarith [hu.2]
  have ha_mem : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hb_mem : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := qif_angle_mem_Ioo hv hI hu
  have htan_lo : vReset / Real.sqrt I ≤ Real.tan θ := by
    calc vReset / Real.sqrt I = Real.tan a := (Real.tan_arctan _).symm
      _ ≤ Real.tan θ := Real.strictMonoOn_tan.monotoneOn ha_mem hθ_mem ha_θ
  have htan_hi : Real.tan θ ≤ vThr / Real.sqrt I := by
    calc Real.tan θ ≤ Real.tan b := Real.strictMonoOn_tan.monotoneOn hθ_mem hb_mem hθ_b
      _ = vThr / Real.sqrt I := Real.tan_arctan _
  rw [qifInvPhaseTransform_def]
  refine ⟨?_, ?_⟩
  · calc vReset = Real.sqrt I * (vReset / Real.sqrt I) := (mul_div_cancel₀ _ hs.ne').symm
      _ ≤ Real.sqrt I * Real.tan θ := mul_le_mul_of_nonneg_left htan_lo hs.le
  · calc Real.sqrt I * Real.tan θ ≤ Real.sqrt I * (vThr / Real.sqrt I) :=
        mul_le_mul_of_nonneg_left htan_hi hs.le
      _ = vThr := mul_div_cancel₀ _ hs.ne'

/-- The general inverse phase transform specialized to `F(v) = v^2` agrees with
`qifInvPhaseTransform` on `[0, 1]`. -/
theorem invPhaseTransform_qif {vReset vThr I u : ℝ} (hv : vReset < vThr) (hI : 0 < I)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    invPhaseTransform qifDrift vReset vThr I u = qifInvPhaseTransform vReset vThr I u := by
  have hex := isExcitationDriven_qif_of_pos (vReset := vReset) (vThr := vThr) hI
  have hcont : ContinuousOn qifDrift (Icc vReset vThr) := (continuous_pow 2).continuousOn
  have hmem := qifInvPhaseTransform_mem_Icc hv hI hu
  have hlinv := invPhaseTransform_phaseTransform hv hcont hex hmem
  rwa [phaseTransform_qif hv hI hmem, qifPhaseTransform_qifInvPhaseTransform hv hI hu] at hlinv

/-- Equivalence of `qifBoundaryCharacteristic` with the general boundary characteristic
`g⁻¹(mod(-Ω(I) * t, 1))`. -/
theorem qifBoundaryCharacteristic_eq {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hI : 0 < I) :
    qifBoundaryCharacteristic vReset vThr I t =
      invPhaseTransform qifDrift vReset vThr I
        (modOne (-oscillationRate qifDrift vReset vThr I * t)) := by
  rw [qifBoundaryCharacteristic_def, oscillationRate_qif hv hI]
  exact (invPhaseTransform_qif hv hI (Set.Ico_subset_Icc_self (modOne_mem_Ico _))).symm

/-- Equivalence of `qifFiringRate` with the general firing-rate formula. -/
theorem qifFiringRate_eq (ρ₀ : ℝ → ℝ) {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hI : 0 < I) :
    qifFiringRate ρ₀ vReset vThr I t =
      ρ₀ (invPhaseTransform qifDrift vReset vThr I
          (modOne (-oscillationRate qifDrift vReset vThr I * t))) *
        (qifDrift (invPhaseTransform qifDrift vReset vThr I
          (modOne (-oscillationRate qifDrift vReset vThr I * t))) + I) := by
  rw [qifFiringRate_def, qifBoundaryCharacteristic_eq hv hI, qifDrift_apply]

end

end Papers.arxiv_2605_14319
