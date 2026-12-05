module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia-Maria Daia, "Complex-Time
   Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering",
   arXiv:2608.21435 (v1), https://arxiv.org/abs/2608.21435v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2608_21435.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Transmission Delay in Non-Hermitian Scattering (`arXiv:2608.21435v1`)

This module formalizes Section 7 of Iulia-Maria Daia,
*Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian
Scattering* (`arXiv:2608.21435v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `complexTransmissionDelay`, `complexTransmissionDelay_eq_neg_I_mul_logDeriv`,
  `hasDerivAt_clog_transmissionDelay`, `complexTransmissionDelay_eq_complexTime`,
  `complexTransmissionDelay_arg_eq_zero_iff`, `complexTransmissionDelay_arg_fourthQuadrant_iff`,
  `complexTransmissionDelay_arg_pureImaginary_iff`: complex transmission delay
  `τ_T(ω) = -i (S₂₁'(ω) / S₂₁(ω))`, principal-branch agreement with `-i (d/dω) ln S₂₁(ω)` on
  `Complex.slitPlane`, decomposition into `complexTime`, and phase-angle `Complex.arg` regimes.
* `polarScatteringS21`, `complexTransmissionDelay_polar`, `complexTransmissionDelay_polar_re`,
  `complexTransmissionDelay_polar_im`, `complexTransmissionDelay_polar_im_eq_neg_deriv_log`,
  `complexTransmissionDelay_polar_im_eq_zero_iff`: polar decomposition `S₂₁(ω) = T(ω) e^{i φ(ω)}`
  into Wigner-Smith phase delay `φ'(ω)` and logarithmic attenuation `-T'(ω) / T(ω)`.
* `fanoResonanceS21`, `resonanceScatteringS21`, `complexTransmissionDelay_fanoResonance`,
  `complexTransmissionDelay_resonance`, `tendsto_complexTransmissionDelay_fanoResonance_atTop`,
  `tendsto_complexTransmissionDelay_fanoResonance_atBot`,
  `complexTransmissionDelay_resonance_lossless`,
  `complexTransmissionDelay_resonance_fourthQuadrant`,
  `complexTransmissionDelay_fanoResonance_peak`,
  `exists_fanoResonance_pureImaginary_suspension`,
  `microwaveResonance_three_regimes_nonvacuous`: closed rational delay formulas and the three
  kinematic regimes instantiated around `ω₀ = 5.26` GHz.

## Source correspondence

* Section 7 (`\label{Sec:empirical}`, lines 1197–1224, unnumbered equations for
  `τ_T = -i (∂/∂ω) ln S₂₁(ω)`, `τ_T = Re[τ_T] + i Im[τ_T]`, and `dτ = dt + i dκ`):
  `complexTransmissionDelay` through `complexTransmissionDelay_polar_im_ne_zero`.
* Section 7 (`\label{Sec:empirical}`, lines 1225–1253, Figure `\ref{fig:Giov}`, and enumerated
  kinematic regimes 1–3 near `5.26` GHz): `fanoResonanceS21` through
  `microwaveResonance_three_regimes_nonvacuous`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2608_21435

open Complex Filter

/-! ### Complex Transmission Time Delay and Complex-Time Identification -/

/-- Complex transmission time delay `τ_T(ω) = -i (S₂₁'(ω) / S₂₁(ω))` associated with the
off-diagonal transmission element `S₂₁ : ℝ → ℂ` of a two-port scattering matrix. -/
noncomputable def complexTransmissionDelay (S₂₁ : ℝ → ℂ) (ω : ℝ) : ℂ :=
  -I * (deriv S₂₁ ω / S₂₁ ω)

theorem complexTransmissionDelay_def (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    complexTransmissionDelay S₂₁ ω = -I * (deriv S₂₁ ω / S₂₁ ω) := by rfl

/-- Representation of `complexTransmissionDelay` via `-i · logDeriv S₂₁ ω`. -/
theorem complexTransmissionDelay_eq_neg_I_mul_logDeriv (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    complexTransmissionDelay S₂₁ ω = -I * logDeriv S₂₁ ω := by
  rw [complexTransmissionDelay_def, logDeriv_apply]

/-- Evaluation of `complexTransmissionDelay` from an explicit real derivative `S₂₁'`. -/
theorem complexTransmissionDelay_of_hasDerivAt {S₂₁ : ℝ → ℂ} {S₂₁' : ℂ} {ω : ℝ}
    (hD : HasDerivAt S₂₁ S₂₁' ω) :
    complexTransmissionDelay S₂₁ ω = -I * (S₂₁' / S₂₁ ω) := by
  rw [complexTransmissionDelay_def, hD.deriv]

/-- On `Complex.slitPlane`, `-i (d/dω) ln S₂₁(ω)` is differentiable and agrees with the
branch-cut-free logarithmic ratio `complexTransmissionDelay S₂₁ ω = -i (S₂₁' / S₂₁(ω))`. -/
theorem hasDerivAt_clog_transmissionDelay {S₂₁ : ℝ → ℂ} {S₂₁' : ℂ} {ω : ℝ}
    (hS : S₂₁ ω ∈ Complex.slitPlane) (hD : HasDerivAt S₂₁ S₂₁' ω) :
    HasDerivAt (fun u ↦ Complex.log (S₂₁ u)) (S₂₁' / S₂₁ ω) ω ∧
      -I * deriv (fun u ↦ Complex.log (S₂₁ u)) ω = complexTransmissionDelay S₂₁ ω ∧
      complexTransmissionDelay S₂₁ ω = -I * (S₂₁' / S₂₁ ω) := by
  have hlog : HasDerivAt (fun u ↦ Complex.log (S₂₁ u)) (S₂₁' / S₂₁ ω) ω := hD.clog_real hS
  have hτ := complexTransmissionDelay_of_hasDerivAt hD
  exact ⟨hlog, by rw [hlog.deriv, hτ], hτ⟩

/-- Identification of `τ_T(ω)` with `complexTime dt dκ` (`dt = Re[τ_T(ω)]`, `dκ = Im[τ_T(ω)]`). -/
theorem complexTransmissionDelay_eq_complexTime (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    complexTransmissionDelay S₂₁ ω =
      complexTime (complexTransmissionDelay S₂₁ ω).re (complexTransmissionDelay S₂₁ ω).im := by
  apply Complex.ext <;> simp

/-- Explicit decomposition `τ_T(ω) = Re[τ_T(ω)] + Im[τ_T(ω)] · i`. -/
theorem complexTransmissionDelay_re_add_im (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    complexTransmissionDelay S₂₁ ω =
      ((complexTransmissionDelay S₂₁ ω).re : ℂ) +
        ((complexTransmissionDelay S₂₁ ω).im : ℂ) * I := by
  nth_rw 1 [complexTransmissionDelay_eq_complexTime]; exact complexTime_eq_add_mul_I _ _

/-- When `Re[τ_T(ω)] = 0`, real thermodynamical delay is suspended and `τ_T(ω)` reduces to
`i · Im[τ_T(ω)]`. -/
theorem complexTransmissionDelay_eq_I_mul_im_of_re_eq_zero {S₂₁ : ℝ → ℂ} {ω : ℝ}
    (hre : (complexTransmissionDelay S₂₁ ω).re = 0) :
    complexTransmissionDelay S₂₁ ω = I * ((complexTransmissionDelay S₂₁ ω).im : ℂ) := by
  rw [complexTransmissionDelay_re_add_im, hre]; simp [mul_comm]

/-- Classical phase-angle characterization (`θ = 0`): `arg τ_T(ω) = 0` iff `Re[τ_T(ω)] ≥ 0` and
`Im[τ_T(ω)] = 0`. -/
theorem complexTransmissionDelay_arg_eq_zero_iff (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    (complexTransmissionDelay S₂₁ ω).arg = 0 ↔
      0 ≤ (complexTransmissionDelay S₂₁ ω).re ∧ (complexTransmissionDelay S₂₁ ω).im = 0 :=
  Complex.arg_eq_zero_iff

/-- Fourth-quadrant phase-transition characterization (`-π / 2 < θ < 0`): `arg τ_T(ω)` lies
strictly in `(-π / 2, 0)` iff `Re[τ_T(ω)] > 0` (`dt > 0`) and `Im[τ_T(ω)] < 0` (`dκ < 0`). -/
theorem complexTransmissionDelay_arg_fourthQuadrant_iff (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    -(Real.pi / 2) < (complexTransmissionDelay S₂₁ ω).arg ∧
        (complexTransmissionDelay S₂₁ ω).arg < 0 ↔
      0 < (complexTransmissionDelay S₂₁ ω).re ∧ (complexTransmissionDelay S₂₁ ω).im < 0 := by
  rw [Complex.neg_pi_div_two_lt_arg_iff, Complex.arg_neg_iff]
  exact ⟨fun ⟨h, hn⟩ ↦ ⟨h.resolve_right (not_le.mpr hn), hn⟩, fun ⟨hp, hn⟩ ↦ ⟨Or.inl hp, hn⟩⟩

/-- Orthogonal pure-imaginary characterization (`θ = ±π / 2`): `arg τ_T(ω) = π / 2` iff
`Re[τ_T(ω)] = 0` and `Im[τ_T(ω)] > 0`, while `arg τ_T(ω) = -π / 2` iff `Re[τ_T(ω)] = 0` and
`Im[τ_T(ω)] < 0`. -/
theorem complexTransmissionDelay_arg_pureImaginary_iff (S₂₁ : ℝ → ℂ) (ω : ℝ) :
    ((complexTransmissionDelay S₂₁ ω).arg = Real.pi / 2 ↔
        (complexTransmissionDelay S₂₁ ω).re = 0 ∧ 0 < (complexTransmissionDelay S₂₁ ω).im) ∧
      ((complexTransmissionDelay S₂₁ ω).arg = -(Real.pi / 2) ↔
        (complexTransmissionDelay S₂₁ ω).re = 0 ∧ (complexTransmissionDelay S₂₁ ω).im < 0) :=
  ⟨Complex.arg_eq_pi_div_two_iff, Complex.arg_eq_neg_pi_div_two_iff⟩

/-- Polar correspondence with `complexTime`: when `τ_T(ω) = r e^{i θ}` with `r > 0` and
`-π / 2 < θ < 0`, `Re[τ_T(ω)] > 0` and `Im[τ_T(ω)] < 0`. -/
theorem complexTransmissionDelay_fourthQuadrant_polar {S₂₁ : ℝ → ℂ} {ω r θ : ℝ}
    (hpolar : complexTransmissionDelay S₂₁ ω = (r : ℂ) * Complex.exp ((θ : ℂ) * I))
    (hr : 0 < r) (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) :
    0 < (complexTransmissionDelay S₂₁ ω).re ∧ (complexTransmissionDelay S₂₁ ω).im < 0 := by
  rw [hpolar, ← complexTime_polar]; simp only [complexTime_re, complexTime_im]
  exact ⟨fourthQuadrant_time_pos hr hθ₁ hθ₂, fourthQuadrant_kappa_neg hr hθ₁ hθ₂⟩

/-! ### Amplitude-Phase Polar Decomposition of `S₂₁(ω) = T(ω) e^{i φ(ω)}` -/

/-- Polar transmission profile `S₂₁(ω) = T(ω) e^{i φ(ω)}` with real modulus `T` and phase `φ`. -/
noncomputable def polarScatteringS21 (T φ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  (T ω : ℂ) * Complex.exp (I * (φ ω : ℂ))

theorem polarScatteringS21_def (T φ : ℝ → ℝ) (ω : ℝ) :
    polarScatteringS21 T φ ω = (T ω : ℂ) * Complex.exp (I * (φ ω : ℂ)) := by rfl

/-- `polarScatteringS21 T φ ω` is nonzero whenever `T(ω) ≠ 0`. -/
theorem polarScatteringS21_ne_zero {T φ : ℝ → ℝ} {ω : ℝ} (hT : T ω ≠ 0) :
    polarScatteringS21 T φ ω ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hT) (Complex.exp_ne_zero _)

/-- For nonnegative transmission modulus `T(ω) ≥ 0`, `‖polarScatteringS21 T φ ω‖ = T(ω)`. -/
@[simp]
theorem norm_polarScatteringS21_of_nonneg {T φ : ℝ → ℝ} {ω : ℝ} (hT : 0 ≤ T ω) :
    ‖polarScatteringS21 T φ ω‖ = T ω := by
  rw [polarScatteringS21_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT, mul_comm I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Frequency derivative of `polarScatteringS21 T φ` at `ω`. -/
theorem hasDerivAt_polarScatteringS21 {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    HasDerivAt (polarScatteringS21 T φ)
      (((T' : ℂ) + (T ω : ℂ) * (I * (φ' : ℂ))) * Complex.exp (I * (φ ω : ℂ))) ω :=
  (hT.ofReal_comp.mul (hφ.ofReal_comp.const_mul I).cexp).congr_deriv (by ring)

/-- Polar decomposition `τ_T(ω) = φ'(ω) - i (T'(ω) / T(ω))` for `T(ω) ≠ 0`. -/
theorem complexTransmissionDelay_polar {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT_ne : T ω ≠ 0) (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    complexTransmissionDelay (polarScatteringS21 T φ) ω =
      (φ' : ℂ) - I * ((T' / T ω : ℝ) : ℂ) := by
  rw [complexTransmissionDelay_of_hasDerivAt (hasDerivAt_polarScatteringS21 hT hφ),
    polarScatteringS21_def, mul_div_mul_right _ _ (Complex.exp_ne_zero _), add_div,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hT_ne)]
  push_cast; linear_combination (-(φ' : ℂ)) * I_sq

/-- Real component `Re[τ_T(ω)] = φ'(ω)` (standard Wigner-Smith phase delay). -/
theorem complexTransmissionDelay_polar_re {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT_ne : T ω ≠ 0) (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    (complexTransmissionDelay (polarScatteringS21 T φ) ω).re = φ' := by
  rw [complexTransmissionDelay_polar hT_ne hT hφ]; simp

/-- Imaginary component `Im[τ_T(ω)] = -(T'(ω) / T(ω))` (amplitude attenuation rate). -/
theorem complexTransmissionDelay_polar_im {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT_ne : T ω ≠ 0) (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    (complexTransmissionDelay (polarScatteringS21 T φ) ω).im = -(T' / T ω) := by
  rw [complexTransmissionDelay_polar hT_ne hT hφ]; simp

/-- For `T(ω) > 0`, `Im[τ_T(ω)] = -(d/dω) ln T(ω)`. -/
theorem complexTransmissionDelay_polar_im_eq_neg_deriv_log {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT_pos : 0 < T ω) (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    (complexTransmissionDelay (polarScatteringS21 T φ) ω).im =
      -deriv (fun u ↦ Real.log (T u)) ω := by
  rw [complexTransmissionDelay_polar_im hT_pos.ne' hT hφ, (hT.log hT_pos.ne').deriv]

/-- For `T(ω) ≠ 0`, `Im[τ_T(ω)] = 0` holds if and only if `T'(ω) = 0`. -/
theorem complexTransmissionDelay_polar_im_eq_zero_iff {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT_ne : T ω ≠ 0) (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    (complexTransmissionDelay (polarScatteringS21 T φ) ω).im = 0 ↔ T' = 0 := by
  rw [complexTransmissionDelay_polar_im hT_ne hT hφ, neg_eq_zero, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hT_ne, Or.inl⟩

/-- Unitary / constant-modulus scattering (`T'(ω) = 0`, `T(ω) ≠ 0`) has `Im[τ_T(ω)] = 0`. -/
theorem complexTransmissionDelay_polar_im_eq_zero {T φ : ℝ → ℝ} {φ' ω : ℝ}
    (hT_ne : T ω ≠ 0) (hT : HasDerivAt T 0 ω) (hφ : HasDerivAt φ φ' ω) :
    (complexTransmissionDelay (polarScatteringS21 T φ) ω).im = 0 :=
  (complexTransmissionDelay_polar_im_eq_zero_iff hT_ne hT hφ).mpr rfl

/-- Non-unitary frequency-dependent attenuation (`T'(ω) ≠ 0`, `T(ω) ≠ 0`) produces
`Im[τ_T(ω)] ≠ 0`. -/
theorem complexTransmissionDelay_polar_im_ne_zero {T φ : ℝ → ℝ} {T' φ' ω : ℝ}
    (hT_ne : T ω ≠ 0) (hT'_ne : T' ≠ 0) (hT : HasDerivAt T T' ω) (hφ : HasDerivAt φ φ' ω) :
    (complexTransmissionDelay (polarScatteringS21 T φ) ω).im ≠ 0 :=
  mt (complexTransmissionDelay_polar_im_eq_zero_iff hT_ne hT hφ).mp hT'_ne

/-! ### Non-Hermitian Zero-Pole Resonance Model and Three Kinematic Regimes -/

private def resonanceLinearFactor (ω_c γ ω : ℝ) : ℂ := (γ : ℂ) + I * ((ω - ω_c : ℝ) : ℂ)

private lemma hasDerivAt_resonanceLinearFactor (ω_c γ ω : ℝ) :
    HasDerivAt (resonanceLinearFactor ω_c γ) I ω :=
  ((hasDerivAt_const ω (γ : ℂ)).add
    (((hasDerivAt_id ω).sub_const ω_c).ofReal_comp.const_mul I)).congr_deriv (by simp)

private lemma resonanceLinearFactor_ne_zero_of_re {ω_c γ : ℝ} (hγ : γ ≠ 0) (ω : ℝ) :
    resonanceLinearFactor ω_c γ ω ≠ 0 := fun h ↦
  hγ (by simpa [resonanceLinearFactor] using congrArg Complex.re h)

private lemma resonanceLinearFactor_ne_zero_of_im {ω_c γ ω : ℝ} (hω : ω ≠ ω_c) :
    resonanceLinearFactor ω_c γ ω ≠ 0 := fun h ↦
  hω (sub_eq_zero.mp (by simpa [resonanceLinearFactor] using congrArg Complex.im h))

private lemma inv_resonanceLinearFactor_re (ω_c γ ω : ℝ) :
    (1 / resonanceLinearFactor ω_c γ ω).re = γ / (γ ^ 2 + (ω - ω_c) ^ 2) := by
  simp [resonanceLinearFactor, Complex.inv_re, Complex.normSq_apply, sq]

private lemma inv_resonanceLinearFactor_im (ω_c γ ω : ℝ) :
    (1 / resonanceLinearFactor ω_c γ ω).im = -(ω - ω_c) / (γ ^ 2 + (ω - ω_c) ^ 2) := by
  simp [resonanceLinearFactor, Complex.inv_im, Complex.normSq_apply, sq]

private lemma tendsto_inv_resonanceLinearFactor_atTop (ω_c γ : ℝ) :
    Tendsto (fun ω : ℝ ↦ 1 / resonanceLinearFactor ω_c γ ω) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-ω_c) tendsto_id))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop ω_c] with ω hω
  have hpos : 0 < ω - ω_c := sub_pos.mpr hω
  rw [one_div, norm_inv]; exact inv_anti₀ hpos (by
    simpa [resonanceLinearFactor, abs_of_pos hpos] using
      Complex.abs_im_le_norm (resonanceLinearFactor ω_c γ ω))

private lemma tendsto_inv_resonanceLinearFactor_atBot (ω_c γ : ℝ) :
    Tendsto (fun ω : ℝ ↦ 1 / resonanceLinearFactor ω_c γ ω) atBot (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsub : Tendsto (fun ω : ℝ ↦ ω_c - ω) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot ω_c tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hsub) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_lt_atBot ω_c] with ω hω
  have hpos : 0 < ω_c - ω := sub_pos.mpr hω
  have hle := Complex.abs_im_le_norm (resonanceLinearFactor ω_c γ ω)
  have habs : |(resonanceLinearFactor ω_c γ ω).im| = ω_c - ω := by
    simp [resonanceLinearFactor, abs_sub_comm, abs_of_pos hpos]
  have him : ω_c - ω ≤ ‖resonanceLinearFactor ω_c γ ω‖ := habs ▸ hle
  rw [one_div, norm_inv]; exact inv_anti₀ hpos him

/-- Two-parameter non-Hermitian zero-pole (Fano / microwave-graph) scattering profile
`S₂₁(ω) = (γ_a + i (ω - ω₁)) / (γ_r + i (ω - ω₀))`. -/
noncomputable def fanoResonanceS21 (ω₁ ω₀ γ_a γ_r ω : ℝ) : ℂ :=
  ((γ_a : ℂ) + I * ((ω - ω₁ : ℝ) : ℂ)) / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ))

theorem fanoResonanceS21_def (ω₁ ω₀ γ_a γ_r ω : ℝ) :
    fanoResonanceS21 ω₁ ω₀ γ_a γ_r ω =
      ((γ_a : ℂ) + I * ((ω - ω₁ : ℝ) : ℂ)) / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) := by rfl

/-- Symmetric single-pole non-Hermitian scattering profile
`S₂₁(ω) = (γ_a + i (ω - ω₀)) / (γ_r + i (ω - ω₀))` centered at `ω₀`. -/
noncomputable def resonanceScatteringS21 (ω₀ γ_a γ_r ω : ℝ) : ℂ :=
  ((γ_a : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ))

theorem resonanceScatteringS21_def (ω₀ γ_a γ_r ω : ℝ) :
    resonanceScatteringS21 ω₀ γ_a γ_r ω =
      ((γ_a : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) := by rfl

/-- `resonanceScatteringS21` is the concentric specialization `ω₁ = ω₀` of `fanoResonanceS21`. -/
theorem resonanceScatteringS21_eq_fanoResonanceS21 (ω₀ γ_a γ_r : ℝ) :
    resonanceScatteringS21 ω₀ γ_a γ_r = fanoResonanceS21 ω₀ ω₀ γ_a γ_r := by rfl

/-- Closed rational formula for `complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω`
wherever the zero and pole factors are nonzero. -/
theorem complexTransmissionDelay_fanoResonance_of_ne_zero {ω₁ ω₀ γ_a γ_r ω : ℝ}
    (ha : (γ_a : ℂ) + I * ((ω - ω₁ : ℝ) : ℂ) ≠ 0)
    (hr : (γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ) ≠ 0) :
    complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω =
      1 / ((γ_a : ℂ) + I * ((ω - ω₁ : ℝ) : ℂ)) -
        1 / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) := by
  have hfun : fanoResonanceS21 ω₁ ω₀ γ_a γ_r =
      resonanceLinearFactor ω₁ γ_a / resonanceLinearFactor ω₀ γ_r := by ext; rfl
  have hda := hasDerivAt_resonanceLinearFactor ω₁ γ_a ω
  have hdr := hasDerivAt_resonanceLinearFactor ω₀ γ_r ω
  rw [complexTransmissionDelay_eq_neg_I_mul_logDeriv, hfun,
    logDeriv_div ω ha hr hda.differentiableAt hdr.differentiableAt,
    logDeriv_apply, logDeriv_apply, hda.deriv, hdr.deriv]
  simp only [resonanceLinearFactor, div_eq_mul_inv]
  linear_combination (-(((γ_a : ℂ) + I * ((ω - ω₁ : ℝ) : ℂ))⁻¹ -
    ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ))⁻¹)) * I_sq

/-- Closed rational formula for `complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω`
for all `ω : ℝ` when `γ_a ≠ 0` and `γ_r ≠ 0`. -/
theorem complexTransmissionDelay_fanoResonance (ω₁ ω₀ : ℝ) {γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω =
      1 / ((γ_a : ℂ) + I * ((ω - ω₁ : ℝ) : ℂ)) -
        1 / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) :=
  complexTransmissionDelay_fanoResonance_of_ne_zero
    (resonanceLinearFactor_ne_zero_of_re hγa ω) (resonanceLinearFactor_ne_zero_of_re hγr ω)

/-- Real transmission delay `Re[τ_T(ω)]` of `fanoResonanceS21` as a difference of Lorentzians. -/
theorem complexTransmissionDelay_fanoResonance_re (ω₁ ω₀ : ℝ) {γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω).re =
      γ_a / (γ_a ^ 2 + (ω - ω₁) ^ 2) - γ_r / (γ_r ^ 2 + (ω - ω₀) ^ 2) := by
  rw [complexTransmissionDelay_fanoResonance ω₁ ω₀ hγa hγr ω, Complex.sub_re]
  exact congrArg₂ Sub.sub (inv_resonanceLinearFactor_re ω₁ γ_a ω)
    (inv_resonanceLinearFactor_re ω₀ γ_r ω)

/-- Imaginary transmission delay `Im[τ_T(ω)]` of `fanoResonanceS21`. -/
theorem complexTransmissionDelay_fanoResonance_im (ω₁ ω₀ : ℝ) {γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω).im =
      -(ω - ω₁) / (γ_a ^ 2 + (ω - ω₁) ^ 2) + (ω - ω₀) / (γ_r ^ 2 + (ω - ω₀) ^ 2) := by
  rw [complexTransmissionDelay_fanoResonance ω₁ ω₀ hγa hγr ω, Complex.sub_im]
  have h₁ := inv_resonanceLinearFactor_im ω₁ γ_a ω
  have h₀ := inv_resonanceLinearFactor_im ω₀ γ_r ω
  simp only [resonanceLinearFactor] at h₁ h₀; rw [h₁, h₀]; ring

/-- Closed rational formula for the symmetric single-pole transmission delay. -/
theorem complexTransmissionDelay_resonance (ω₀ : ℝ) {γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω =
      1 / ((γ_a : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) -
        1 / ((γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)) :=
  complexTransmissionDelay_fanoResonance ω₀ ω₀ hγa hγr ω

/-- Real part `Re[τ_T(ω)]` for the symmetric single-pole resonance model. -/
theorem complexTransmissionDelay_resonance_re (ω₀ : ℝ) {γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).re =
      γ_a / (γ_a ^ 2 + (ω - ω₀) ^ 2) - γ_r / (γ_r ^ 2 + (ω - ω₀) ^ 2) :=
  complexTransmissionDelay_fanoResonance_re ω₀ ω₀ hγa hγr ω

private lemma resonance_re_factored {ω₀ γ_a γ_r : ℝ} (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).re =
      (γ_a - γ_r) * ((ω - ω₀) ^ 2 - γ_a * γ_r) /
        ((γ_a ^ 2 + (ω - ω₀) ^ 2) * (γ_r ^ 2 + (ω - ω₀) ^ 2)) := by
  rw [complexTransmissionDelay_resonance_re ω₀ hγa hγr ω]
  have ha : 0 < γ_a ^ 2 + (ω - ω₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγa) (sq_nonneg _)
  have hr : 0 < γ_r ^ 2 + (ω - ω₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγr) (sq_nonneg _)
  field_simp [ha.ne', hr.ne']; ring

/-- Imaginary part `Im[τ_T(ω)]` for the symmetric single-pole resonance model in factored form. -/
theorem complexTransmissionDelay_resonance_im (ω₀ : ℝ) {γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (ω : ℝ) :
    (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).im =
      (ω - ω₀) * (γ_a ^ 2 - γ_r ^ 2) /
        ((γ_a ^ 2 + (ω - ω₀) ^ 2) * (γ_r ^ 2 + (ω - ω₀) ^ 2)) := by
  rw [resonanceScatteringS21_eq_fanoResonanceS21,
    complexTransmissionDelay_fanoResonance_im ω₀ ω₀ hγa hγr ω]
  have ha : 0 < γ_a ^ 2 + (ω - ω₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγa) (sq_nonneg _)
  have hr : 0 < γ_r ^ 2 + (ω - ω₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγr) (sq_nonneg _)
  field_simp [ha.ne', hr.ne']; ring

/-- Off-resonance high-frequency limit (`ω → +∞`): `complexTransmissionDelay` of
`fanoResonanceS21` decays to zero. -/
theorem tendsto_complexTransmissionDelay_fanoResonance_atTop (ω₁ ω₀ γ_a γ_r : ℝ) :
    Tendsto (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r)) atTop (nhds 0) := by
  have hlim : Tendsto (fun ω : ℝ ↦
      1 / resonanceLinearFactor ω₁ γ_a ω - 1 / resonanceLinearFactor ω₀ γ_r ω)
      atTop (nhds 0) := by
    simpa using (tendsto_inv_resonanceLinearFactor_atTop ω₁ γ_a).sub
      (tendsto_inv_resonanceLinearFactor_atTop ω₀ γ_r)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max ω₁ ω₀)] with ω hω
  exact (complexTransmissionDelay_fanoResonance_of_ne_zero
    (resonanceLinearFactor_ne_zero_of_im (lt_of_le_of_lt (le_max_left ω₁ ω₀) hω).ne')
    (resonanceLinearFactor_ne_zero_of_im (lt_of_le_of_lt (le_max_right ω₁ ω₀) hω).ne')).symm

/-- Off-resonance low-frequency limit (`ω → -∞`): `complexTransmissionDelay` of
`fanoResonanceS21` decays to zero. -/
theorem tendsto_complexTransmissionDelay_fanoResonance_atBot (ω₁ ω₀ γ_a γ_r : ℝ) :
    Tendsto (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r)) atBot (nhds 0) := by
  have hlim : Tendsto (fun ω : ℝ ↦
      1 / resonanceLinearFactor ω₁ γ_a ω - 1 / resonanceLinearFactor ω₀ γ_r ω)
      atBot (nhds 0) := by
    simpa using (tendsto_inv_resonanceLinearFactor_atBot ω₁ γ_a).sub
      (tendsto_inv_resonanceLinearFactor_atBot ω₀ γ_r)
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (min ω₁ ω₀)] with ω hω
  exact (complexTransmissionDelay_fanoResonance_of_ne_zero
    (resonanceLinearFactor_ne_zero_of_im (lt_of_lt_of_le hω (min_le_left ω₁ ω₀)).ne)
    (resonanceLinearFactor_ne_zero_of_im (lt_of_lt_of_le hω (min_le_right ω₁ ω₀)).ne)).symm

/-- Off-resonance high-frequency limit (`ω → +∞`) for `resonanceScatteringS21`. -/
theorem tendsto_complexTransmissionDelay_resonance_atTop (ω₀ γ_a γ_r : ℝ) :
    Tendsto (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r)) atTop (nhds 0) :=
  tendsto_complexTransmissionDelay_fanoResonance_atTop ω₀ ω₀ γ_a γ_r

/-- In a lossless all-pass single-pole channel (`γ_a = -γ_r`, `γ_r ≠ 0`), `‖S₂₁(ω)‖ = 1`. -/
theorem norm_resonanceScatteringS21_lossless {ω₀ γ_r : ℝ} (hγr : γ_r ≠ 0) (ω : ℝ) :
    ‖resonanceScatteringS21 ω₀ (-γ_r) γ_r ω‖ = 1 := by
  rw [resonanceScatteringS21_def, norm_div]
  have hsq : ‖((-γ_r : ℝ) : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)‖ ^ 2 =
      ‖(γ_r : ℂ) + I * ((ω - ω₀ : ℝ) : ℂ)‖ ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
  exact div_self (norm_ne_zero_iff.mpr (resonanceLinearFactor_ne_zero_of_re hγr ω))

/-- Classical lossless scattering regime (`θ = 0`): for `γ_a = -γ_r` with causal pole width
`γ_r < 0`, `Im[τ_T(ω)] = 0` (`dκ = 0`), `Re[τ_T(ω)] > 0` (`dt > 0`), and `arg τ_T(ω) = 0`. -/
theorem complexTransmissionDelay_resonance_lossless {ω₀ γ_r : ℝ} (hγr : γ_r < 0) (ω : ℝ) :
    (complexTransmissionDelay (resonanceScatteringS21 ω₀ (-γ_r) γ_r) ω).im = 0 ∧
      0 < (complexTransmissionDelay (resonanceScatteringS21 ω₀ (-γ_r) γ_r) ω).re ∧
      (complexTransmissionDelay (resonanceScatteringS21 ω₀ (-γ_r) γ_r) ω).arg = 0 := by
  have hne : γ_r ≠ 0 := hγr.ne
  have hane : -γ_r ≠ 0 := neg_ne_zero.mpr hne
  have him : (complexTransmissionDelay (resonanceScatteringS21 ω₀ (-γ_r) γ_r) ω).im = 0 := by
    rw [complexTransmissionDelay_resonance_im ω₀ hane hne ω]; simp
  have hre : 0 < (complexTransmissionDelay (resonanceScatteringS21 ω₀ (-γ_r) γ_r) ω).re := by
    rw [complexTransmissionDelay_resonance_re ω₀ hane hne ω]
    have hden : 0 < γ_r ^ 2 + (ω - ω₀) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _)
    have heq : (-γ_r) / ((-γ_r) ^ 2 + (ω - ω₀) ^ 2) - γ_r / (γ_r ^ 2 + (ω - ω₀) ^ 2) =
        (-2 * γ_r) / (γ_r ^ 2 + (ω - ω₀) ^ 2) := by ring
    rw [heq]; exact div_pos (by linarith) hden
  exact ⟨him, hre, (complexTransmissionDelay_arg_eq_zero_iff _ _).mpr ⟨hre.le, him⟩⟩

/-- Near-resonance hybrid complex-time regime: for detuned `ω ≠ ω₀` with `γ_a ^ 2 ≠ γ_r ^ 2`,
`γ_a ≠ γ_r`, and `(ω - ω₀) ^ 2 ≠ γ_a * γ_r`, both `Re[τ_T(ω)]` and `Im[τ_T(ω)]` are nonzero. -/
theorem complexTransmissionDelay_resonance_hybrid_ne_zero {ω₀ γ_a γ_r ω : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (hω : ω ≠ ω₀)
    (habs : γ_a ^ 2 ≠ γ_r ^ 2) (hdiff : γ_a ≠ γ_r) (hdet : (ω - ω₀) ^ 2 ≠ γ_a * γ_r) :
    (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).re ≠ 0 ∧
      (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).im ≠ 0 := by
  have hden : ((γ_a ^ 2 + (ω - ω₀) ^ 2) * (γ_r ^ 2 + (ω - ω₀) ^ 2)) ≠ 0 :=
    mul_ne_zero (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγa) (sq_nonneg _)).ne'
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγr) (sq_nonneg _)).ne'
  rw [resonance_re_factored hγa hγr ω, complexTransmissionDelay_resonance_im ω₀ hγa hγr ω]
  exact ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hdiff) (sub_ne_zero.mpr hdet)) hden,
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hω) (sub_ne_zero.mpr habs)) hden⟩

/-- Near-resonance fourth-quadrant phase-transition regime (`-π / 2 < θ < 0`): for
`γ_r < γ_a < 0` on the high-frequency flank `ω > ω₀` with `γ_a * γ_r < (ω - ω₀) ^ 2`,
`Re[τ_T(ω)] > 0` (`dt > 0`) and `Im[τ_T(ω)] < 0` (`dκ < 0`) hold simultaneously. -/
theorem complexTransmissionDelay_resonance_fourthQuadrant {ω₀ γ_a γ_r ω : ℝ}
    (hγr : γ_r < γ_a) (hγa : γ_a < 0) (hω : ω₀ < ω) (hflank : γ_a * γ_r < (ω - ω₀) ^ 2) :
    0 < (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).re ∧
      (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω).im < 0 := by
  have ha_ne : γ_a ≠ 0 := hγa.ne
  have hr_ne : γ_r ≠ 0 := (hγr.trans hγa).ne
  have hden : 0 < (γ_a ^ 2 + (ω - ω₀) ^ 2) * (γ_r ^ 2 + (ω - ω₀) ^ 2) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha_ne) (sq_nonneg _))
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr_ne) (sq_nonneg _))
  rw [resonance_re_factored ha_ne hr_ne ω, complexTransmissionDelay_resonance_im ω₀ ha_ne hr_ne ω]
  exact ⟨div_pos (mul_pos (sub_pos.mpr hγr) (sub_pos.mpr hflank)) hden,
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hω) (by nlinarith)) hden⟩

/-- At concentric resonance `ω = ω₀`, whenever `1 / γ_a < 1 / γ_r`, the real transmission delay
reverses to a strictly negative value `Re[τ_T(ω₀)] = 1 / γ_a - 1 / γ_r < 0`. -/
theorem complexTransmissionDelay_resonance_center_re_neg {ω₀ γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (hrev : 1 / γ_a < 1 / γ_r) :
    (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω₀).re =
        1 / γ_a - 1 / γ_r ∧
      (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω₀).re < 0 := by
  have hval : (complexTransmissionDelay (resonanceScatteringS21 ω₀ γ_a γ_r) ω₀).re =
      1 / γ_a - 1 / γ_r := by
    rw [complexTransmissionDelay_resonance_re ω₀ hγa hγr ω₀]; field_simp [hγa, hγr]; ring
  exact ⟨hval, hval ▸ sub_neg.mpr hrev⟩

/-- At exact pole resonance `ω = ω₀` of an asymmetric Fano profile (`ω₀ < ω₁`), whenever
`γ_a / (γ_a^2 + (ω₀ - ω₁)^2) < 1 / γ_r`, `Re[τ_T(ω₀)] < 0` (negative real reversal) and
`Im[τ_T(ω₀)] > 0` (positive imaginary peak) occur simultaneously. -/
theorem complexTransmissionDelay_fanoResonance_peak {ω₁ ω₀ γ_a γ_r : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (hsplit : ω₀ < ω₁)
    (hrev : γ_a / (γ_a ^ 2 + (ω₀ - ω₁) ^ 2) < 1 / γ_r) :
    (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω₀).re < 0 ∧
      0 < (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω₀).im := by
  constructor
  · rw [complexTransmissionDelay_fanoResonance_re ω₁ ω₀ hγa hγr ω₀]
    have hr_simp : γ_r / (γ_r ^ 2 + (ω₀ - ω₀) ^ 2) = 1 / γ_r := by field_simp [hγr]; ring
    rw [hr_simp]; exact sub_neg.mpr hrev
  · rw [complexTransmissionDelay_fanoResonance_im ω₁ ω₀ hγa hγr ω₀]
    have ha_pos : 0 < γ_a ^ 2 + (ω₀ - ω₁) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγa) (sq_nonneg _)
    have him_simp : -(ω₀ - ω₁) / (γ_a ^ 2 + (ω₀ - ω₁) ^ 2) +
        (ω₀ - ω₀) / (γ_r ^ 2 + (ω₀ - ω₀) ^ 2) =
        (ω₁ - ω₀) / (γ_a ^ 2 + (ω₀ - ω₁) ^ 2) := by ring
    rw [him_simp]; exact div_pos (sub_pos.mpr hsplit) ha_pos

/-- Continuous transition into real-time suspension (`dt = 0`): if `Re[τ_T]` changes sign across
`[ω_low, ω_high]`, there exists `ω_* ∈ [ω_low, ω_high]` with `Re[τ_T(ω_*)] = 0` and purely
imaginary complex transmission delay `i · Im[τ_T(ω_*)]`. -/
theorem exists_fanoResonance_pureImaginary_suspension {ω₁ ω₀ γ_a γ_r ω_low ω_high : ℝ}
    (hγa : γ_a ≠ 0) (hγr : γ_r ≠ 0) (hle : ω_low ≤ ω_high)
    (hlow : 0 ≤ (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω_low).re)
    (hhigh : (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω_high).re ≤ 0) :
    ∃ ω_star ∈ Set.Icc ω_low ω_high,
      (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω_star).re = 0 ∧
        complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω_star =
          I * ((complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω_star).im : ℂ) := by
  have hcont : ContinuousOn
      (fun ω ↦ (complexTransmissionDelay (fanoResonanceS21 ω₁ ω₀ γ_a γ_r) ω).re)
      (Set.Icc ω_low ω_high) := by
    rw [funext (complexTransmissionDelay_fanoResonance_re ω₁ ω₀ hγa hγr)]
    exact Continuous.continuousOn ((continuous_const.div (by fun_prop) fun _ ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγa) (sq_nonneg _)).ne').sub
      (continuous_const.div (by fun_prop) fun _ ↦
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγr) (sq_nonneg _)).ne'))
  obtain ⟨ω_star, hmem, hzero⟩ := intermediate_value_Icc' hle hcont ⟨hhigh, hlow⟩
  exact ⟨ω_star, hmem, hzero, complexTransmissionDelay_eq_I_mul_im_of_re_eq_zero hzero⟩

/-- Joint non-vacuity of the three microwave scattering regimes on a single physical zero-pole
profile centered at `ω₀ = 5.26` GHz (`ω₁ = 5.265` GHz, `γ_a = -0.01`, `γ_r = -0.05`):
(1) off-resonance asymptotic decay `τ_T(ω) → 0` at `±∞`,
(2) fourth-quadrant hybrid complex-time delay (`Re[τ_T] > 0`, `Im[τ_T] < 0`,
`-π / 2 < arg τ_T < 0`) at `ω = 5.4` GHz,
(3) sharp negative real reversal (`Re[τ_T] < 0`) and positive imaginary peak (`Im[τ_T] > 0`) at
`ω = 5.26` GHz, and an exact suspension point `ω_* ∈ [5.24, 5.26]` with `Re[τ_T(ω_*)] = 0` and
`Im[τ_T(ω_*)] > 0`. -/
theorem microwaveResonance_three_regimes_nonvacuous :
    let S₂₁ := fanoResonanceS21 (5265 / 1000) (526 / 100) (-1 / 100) (-5 / 100)
    Tendsto (complexTransmissionDelay S₂₁) atTop (nhds 0) ∧
      Tendsto (complexTransmissionDelay S₂₁) atBot (nhds 0) ∧
      (0 < (complexTransmissionDelay S₂₁ (54 / 10)).re ∧
        (complexTransmissionDelay S₂₁ (54 / 10)).im < 0 ∧
        -(Real.pi / 2) < (complexTransmissionDelay S₂₁ (54 / 10)).arg ∧
        (complexTransmissionDelay S₂₁ (54 / 10)).arg < 0) ∧
      ((complexTransmissionDelay S₂₁ (526 / 100)).re < 0 ∧
        0 < (complexTransmissionDelay S₂₁ (526 / 100)).im) ∧
      ∃ ω_star ∈ Set.Icc (524 / 100 : ℝ) (526 / 100),
        (complexTransmissionDelay S₂₁ ω_star).re = 0 ∧
          0 < (complexTransmissionDelay S₂₁ ω_star).im := by
  intro S₂₁
  have hγa : (-1 / 100 : ℝ) ≠ 0 := by norm_num
  have hγr : (-5 / 100 : ℝ) ≠ 0 := by norm_num
  have h54_re : 0 < (complexTransmissionDelay S₂₁ (54 / 10)).re := by
    rw [complexTransmissionDelay_fanoResonance_re _ _ hγa hγr]; norm_num
  have h54_im : (complexTransmissionDelay S₂₁ (54 / 10)).im < 0 := by
    rw [complexTransmissionDelay_fanoResonance_im _ _ hγa hγr]; norm_num
  refine ⟨tendsto_complexTransmissionDelay_fanoResonance_atTop _ _ _ _,
    tendsto_complexTransmissionDelay_fanoResonance_atBot _ _ _ _,
    ⟨h54_re, h54_im, (complexTransmissionDelay_arg_fourthQuadrant_iff _ _).mpr ⟨h54_re, h54_im⟩⟩,
    complexTransmissionDelay_fanoResonance_peak hγa hγr (by norm_num) (by norm_num), ?_⟩
  have hlow : 0 ≤ (complexTransmissionDelay S₂₁ (524 / 100)).re := by
    rw [complexTransmissionDelay_fanoResonance_re _ _ hγa hγr]; norm_num
  have hhigh : (complexTransmissionDelay S₂₁ (526 / 100)).re ≤ 0 := by
    rw [complexTransmissionDelay_fanoResonance_re _ _ hγa hγr]; norm_num
  obtain ⟨ω_star, hmem, hre_zero, _⟩ :=
    exists_fanoResonance_pureImaginary_suspension hγa hγr (by norm_num) hlow hhigh
  refine ⟨ω_star, hmem, hre_zero, ?_⟩
  have hre_eq := complexTransmissionDelay_fanoResonance_re
    (5265 / 1000) (526 / 100) hγa hγr ω_star
  rw [hre_zero] at hre_eq
  rw [complexTransmissionDelay_fanoResonance_im (5265 / 1000) (526 / 100) hγa hγr ω_star]
  have hr_pos : 0 < (-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2 := by positivity
  have hrel : 1 / ((-1 / 100 : ℝ) ^ 2 + (ω_star - 5265 / 1000) ^ 2) =
      5 / ((-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2) := by linear_combination 100 * hre_eq
  have hrew : -(ω_star - 5265 / 1000) / ((-1 / 100 : ℝ) ^ 2 + (ω_star - 5265 / 1000) ^ 2) +
      (ω_star - 526 / 100) / ((-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2) =
      -(ω_star - 5265 / 1000) * (1 / ((-1 / 100 : ℝ) ^ 2 + (ω_star - 5265 / 1000) ^ 2)) +
        (ω_star - 526 / 100) / ((-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2) := by ring
  rw [hrew, hrel]
  have hcomb : -(ω_star - 5265 / 1000) *
      (5 / ((-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2)) +
      (ω_star - 526 / 100) / ((-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2) =
      (-5 * (ω_star - 5265 / 1000) + (ω_star - 526 / 100)) /
        ((-5 / 100 : ℝ) ^ 2 + (ω_star - 526 / 100) ^ 2) := by ring
  rw [hcomb]; exact div_pos (by linarith [hmem.2]) hr_pos

end Papers.arxiv_2608_21435
