module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqas Khalid, Chiew Foong Kwong, David
   Chieng, Qianyu Liu, "Beam Squint and Aperture--Bandwidth Limitations in Wideband RIS-Assisted
   THz Links", arXiv:2609.14037 (v1), https://arxiv.org/abs/2609.14037v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Range

/-!
# Wideband RIS-Assisted THz System Model (`arXiv:2609.14037`, Section II & Array Factors)

System, channel, array-factor, and first-null bandwidth definitions and deterministic properties
for Waqas Khalid, Chiew Foong Kwong, David Chieng, and Qianyu Liu, *Beam Squint and
Aperture--Bandwidth Limitations in Wideband RIS-Assisted THz Links* (`arXiv:2609.14037v1`), proved
under standard Lean axioms.

## Main declarations

- Subcarrier frequencies (`eq:subcarrier_frequency`):
  `Papers.arxiv_2609_14037.centerSubcarrierIdx`,
  `Papers.arxiv_2609_14037.subcarrierFreq`,
  `Papers.arxiv_2609_14037.subcarrierFreq_centerSubcarrierIdx`,
  `Papers.arxiv_2609_14037.subcarrierFreq_sub_center`,
  `Papers.arxiv_2609_14037.bandEdge_lower_subcarrierFreq_abs`,
  `Papers.arxiv_2609_14037.bandEdge_upper_subcarrierFreq_abs`.
- Cascaded THz path gain (`eq:thz_path_gain`):
  `Papers.arxiv_2609_14037.thzPathGain`,
  `Papers.arxiv_2609_14037.norm_thzPathGain`.
- Beam-squint phase progression (`eq:beam_squint_phase`):
  `Papers.arxiv_2609_14037.beamSquintPhase`,
  `Papers.arxiv_2609_14037.beamSquintPhase_center`,
  `Papers.arxiv_2609_14037.beamSquintPhase_eq_zero_of_sin_add_eq_zero`.
- Frequency-dependent finite-aperture array factors (`eq:array_factor`):
  `Papers.arxiv_2609_14037.arrayFactor`,
  `Papers.arxiv_2609_14037.arrayFactor_zero_phase`,
  `Papers.arxiv_2609_14037.arrayFactor_eq_natCast_of_sin_half_eq_zero`,
  `Papers.arxiv_2609_14037.arrayFactor_eq_closed_form`,
  `Papers.arxiv_2609_14037.norm_arrayFactor_le`,
  `Papers.arxiv_2609_14037.norm_arrayFactor_sq_le`,
  `Papers.arxiv_2609_14037.arrayFactor_eq_zero_of_first_null`.
- Effective channel, normalized power, SNR, and wideband ergodic rate (`eq:effective_channel`,
  `eq:snr_definition`, `eq:wideband_rate`):
  `Papers.arxiv_2609_14037.normalizedChannelSum`,
  `Papers.arxiv_2609_14037.effectiveChannel`,
  `Papers.arxiv_2609_14037.normalizedChannelPower`,
  `Papers.arxiv_2609_14037.preCombiningSNR`,
  `Papers.arxiv_2609_14037.subcarrierSNR`,
  `Papers.arxiv_2609_14037.widebandErgodicRate`.
- First-null bandwidth (`eq:first_null_bandwidth`):
  `Papers.arxiv_2609_14037.firstNullBandwidth`,
  `Papers.arxiv_2609_14037.firstNullBandwidth_pos`,
  `Papers.arxiv_2609_14037.bandEdge_firstNull_iff`,
  `Papers.arxiv_2609_14037.firstNullBandwidth_strictAnti_in_elements`.

## Source correspondence

* `conference_101719.tex` (`arXiv:2609.14037v1`):
  Section II (`\label{sec:system_model}`, lines 121–273), Section III-A array factors
  (`\label{eq:array_factor}`, lines 318–336), and Section III-B aperture--bandwidth implication
  (`\label{eq:first_null_bandwidth}`, lines 496–515).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14037

open Complex Finset MeasureTheory Real

/-! ### Subcarrier Frequencies (`eq:subcarrier_frequency`) -/

section SubcarrierFrequencies

/-- Center subcarrier index $k_{\mathrm{c}} = (K - 1) / 2$ for a $K$-subcarrier OFDM system. -/
def centerSubcarrierIdx (K : ℕ) : ℕ := (K - 1) / 2

/-- Definitional formula for `centerSubcarrierIdx`. -/
theorem centerSubcarrierIdx_def (K : ℕ) :
    centerSubcarrierIdx K = (K - 1) / 2 := by
  unfold centerSubcarrierIdx
  rfl

/-- Evaluation lemma for `centerSubcarrierIdx` at odd $K = 2m + 1$. -/
@[simp] theorem centerSubcarrierIdx_two_mul_add_one (m : ℕ) :
    centerSubcarrierIdx (2 * m + 1) = m := by
  rw [centerSubcarrierIdx_def]
  omega

/-- Frequency $f_k = f_{\mathrm{c}} + (k - (K - 1) / 2)\Delta f$ of subcarrier $k$. -/
noncomputable def subcarrierFreq (fc df : ℝ) (K : ℕ) (k : ℕ) : ℝ :=
  fc + ((k : ℝ) - ((K : ℝ) - 1) / 2) * df

/-- Definitional formula for `subcarrierFreq`. -/
theorem subcarrierFreq_def (fc df : ℝ) (K k : ℕ) :
    subcarrierFreq fc df K k = fc + ((k : ℝ) - ((K : ℝ) - 1) / 2) * df := by
  unfold subcarrierFreq
  rfl

/-- Evaluation lemma for `subcarrierFreq` at the center subcarrier when $K$ is odd. -/
@[simp] theorem subcarrierFreq_centerSubcarrierIdx (fc df : ℝ) {K : ℕ} (hK : Odd K) :
    subcarrierFreq fc df K (centerSubcarrierIdx K) = fc := by
  rcases hK with ⟨m, rfl⟩
  rw [subcarrierFreq_def, centerSubcarrierIdx_two_mul_add_one]
  push_cast
  ring

/-- Frequency offset $f_k - f_{\mathrm{c}} = (k - (K - 1) / 2)\Delta f$ relative to the center
frequency. -/
theorem subcarrierFreq_sub_center (fc df : ℝ) (K k : ℕ) :
    subcarrierFreq fc df K k - fc = ((k : ℝ) - ((K : ℝ) - 1) / 2) * df := by
  rw [subcarrierFreq_def]
  ring

/-- Symmetry of the frequency offset at the lower band edge $k = 0$ and upper band edge
$k = K - 1$. -/
theorem bandEdge_subcarrierFreq_abs (fc : ℝ) {df : ℝ} (hdf : 0 ≤ df) {K : ℕ} (hK : 1 ≤ K) :
    |subcarrierFreq fc df K 0 - fc| = ((K : ℝ) * df) / 2 - df / 2 ∧
      |subcarrierFreq fc df K (K - 1) - fc| = ((K : ℝ) * df) / 2 - df / 2 := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hnonneg : 0 ≤ ((K : ℝ) - 1) / 2 * df := by
    apply mul_nonneg
    · linarith
    · exact hdf
  have hlower : subcarrierFreq fc df K 0 - fc = -(((K : ℝ) - 1) / 2 * df) := by
    rw [subcarrierFreq_sub_center]
    push_cast
    ring
  have hupper : subcarrierFreq fc df K (K - 1) - fc = ((K : ℝ) - 1) / 2 * df := by
    rw [subcarrierFreq_sub_center, Nat.cast_sub hK]
    push_cast
    ring
  have hval : ((K : ℝ) - 1) / 2 * df = ((K : ℝ) * df) / 2 - df / 2 := by ring
  constructor
  · rw [hlower, abs_neg, abs_of_nonneg hnonneg, hval]
  · rw [hupper, abs_of_nonneg hnonneg, hval]

/-- Absolute frequency offset $|f_0 - f_{\mathrm{c}}| = (K \Delta f)/2 - \Delta f/2$ at the lower
band edge $k = 0$ for $1 \le K$ and $0 \le \Delta f$. -/
theorem bandEdge_lower_subcarrierFreq_abs (fc : ℝ) {df : ℝ} (hdf : 0 ≤ df) {K : ℕ} (hK : 1 ≤ K) :
    |subcarrierFreq fc df K 0 - fc| = ((K : ℝ) * df) / 2 - df / 2 :=
  (bandEdge_subcarrierFreq_abs fc hdf hK).1

/-- Absolute frequency offset $|f_{K-1} - f_{\mathrm{c}}| = (K \Delta f)/2 - \Delta f/2$ at the
upper band edge $k = K - 1$ for $1 \le K$ and $0 \le \Delta f$. -/
theorem bandEdge_upper_subcarrierFreq_abs (fc : ℝ) {df : ℝ} (hdf : 0 ≤ df) {K : ℕ} (hK : 1 ≤ K) :
    |subcarrierFreq fc df K (K - 1) - fc| = ((K : ℝ) * df) / 2 - df / 2 :=
  (bandEdge_subcarrierFreq_abs fc hdf hK).2

end SubcarrierFrequencies

/-! ### Cascaded THz Path Gain (`eq:thz_path_gain`) -/

section ThzPathGain

/-- Deterministic cascaded THz amplitude coefficient
$\beta_k = \eta_k \left(\frac{c}{4\pi f_k d_1}\right) \left(\frac{c}{4\pi f_k d_2}\right)
\exp\left[-\frac{\kappa_{\mathrm{abs}}(f_k)(d_1 + d_2)}{2}\right]$. -/
noncomputable def thzPathGain (eta : ℂ) (c f d1 d2 kappaAbs : ℝ) : ℂ :=
  eta * (((c / (4 * Real.pi * f * d1)) * (c / (4 * Real.pi * f * d2)) *
    Real.exp (-(kappaAbs * (d1 + d2) / 2)) : ℝ) : ℂ)

/-- Definitional formula for `thzPathGain`. -/
theorem thzPathGain_def (eta : ℂ) (c f d1 d2 kappaAbs : ℝ) :
    thzPathGain eta c f d1 d2 kappaAbs =
      eta * (((c / (4 * Real.pi * f * d1)) * (c / (4 * Real.pi * f * d2)) *
        Real.exp (-(kappaAbs * (d1 + d2) / 2)) : ℝ) : ℂ) := by
  unfold thzPathGain
  rfl

/-- Norm of the deterministic cascaded THz amplitude coefficient for nonnegative physical
parameters $c, f, d_1, d_2 \ge 0$. -/
theorem norm_thzPathGain (eta : ℂ) {c f d1 d2 : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2) (kappaAbs : ℝ) :
    ‖thzPathGain eta c f d1 d2 kappaAbs‖ =
      ‖eta‖ * (c / (4 * Real.pi * f * d1)) * (c / (4 * Real.pi * f * d2)) *
        Real.exp (-(kappaAbs * (d1 + d2) / 2)) := by
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have h1 : 0 ≤ c / (4 * Real.pi * f * d1) := by positivity
  have h2 : 0 ≤ c / (4 * Real.pi * f * d2) := by positivity
  have hexp : 0 ≤ Real.exp (-(kappaAbs * (d1 + d2) / 2)) := (Real.exp_pos _).le
  have hprod : 0 ≤ (c / (4 * Real.pi * f * d1)) * (c / (4 * Real.pi * f * d2)) *
      Real.exp (-(kappaAbs * (d1 + d2) / 2)) := by positivity
  rw [thzPathGain_def, Complex.norm_mul, Complex.norm_of_nonneg hprod]
  ring

end ThzPathGain

/-! ### Beam-Squint Phase Progression (`eq:beam_squint_phase`) -/

section BeamSquintPhase

/-- Frequency-dependent beam-squint phase progression
$\nu_k = \frac{2\pi (f - f_{\mathrm{c}}) d_{\mathrm{R}}}{c}
(\sin \vartheta_1 + \sin \vartheta_2)$. -/
noncomputable def beamSquintPhase (f fc dR c theta1 theta2 : ℝ) : ℝ :=
  (2 * Real.pi * (f - fc) * dR / c) * (Real.sin theta1 + Real.sin theta2)

/-- Definitional formula for `beamSquintPhase`. -/
theorem beamSquintPhase_def (f fc dR c theta1 theta2 : ℝ) :
    beamSquintPhase f fc dR c theta1 theta2 =
      (2 * Real.pi * (f - fc) * dR / c) * (Real.sin theta1 + Real.sin theta2) := by
  unfold beamSquintPhase
  rfl

/-- At the center frequency $f = f_{\mathrm{c}}$, the beam-squint phase progression vanishes. -/
@[simp] theorem beamSquintPhase_center (fc dR c theta1 theta2 : ℝ) :
    beamSquintPhase fc fc dR c theta1 theta2 = 0 := by
  simp [beamSquintPhase_def]

/-- When $\sin\vartheta_1 + \sin\vartheta_2 = 0$, the beam-squint phase progression vanishes at
every frequency. -/
theorem beamSquintPhase_eq_zero_of_sin_add_eq_zero (f fc dR c : ℝ) {theta1 theta2 : ℝ}
    (h : Real.sin theta1 + Real.sin theta2 = 0) :
    beamSquintPhase f fc dR c theta1 theta2 = 0 := by
  rw [beamSquintPhase_def, h, mul_zero]

end BeamSquintPhase

/-! ### Frequency-Dependent Finite-Aperture Array Factors (`eq:array_factor`) -/

section ArrayFactor

/-- Finite-aperture array factor $D_{\ell,k} = \sum_{n=0}^{N-1} e^{j \ell n \nu}$. -/
noncomputable def arrayFactor (ell N : ℕ) (nu : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ))

/-- Definitional formula for `arrayFactor`. -/
theorem arrayFactor_def (ell N : ℕ) (nu : ℝ) :
    arrayFactor ell N nu =
      ∑ n ∈ Finset.range N, Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ)) := by
  unfold arrayFactor
  rfl

/-- At zero elements $N = 0$, the array factor vanishes. -/
@[simp] theorem arrayFactor_zero (ell : ℕ) (nu : ℝ) : arrayFactor ell 0 nu = 0 := by
  rw [arrayFactor_def, Finset.range_zero, Finset.sum_empty]

/-- For a single element $N = 1$, the array factor is identically $1$ (no inter-element phase
progression). -/
@[simp] theorem arrayFactor_one (ell : ℕ) (nu : ℝ) : arrayFactor ell 1 nu = 1 := by
  rw [arrayFactor_def, Finset.range_one, Finset.sum_singleton]
  simp

/-- At zero phase progression $\nu = 0$, the array factor equals $N$. -/
@[simp] theorem arrayFactor_zero_phase (ell N : ℕ) : arrayFactor ell N 0 = (N : ℂ) := by
  simp [arrayFactor_def]

private theorem complex_exp_I_mul_nat_eq_pow (ell : ℕ) (nu : ℝ) (n : ℕ) :
    Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ)) =
      (Complex.exp (Complex.I * (ell : ℂ) * (nu : ℂ))) ^ n := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private theorem complex_exp_I_mul_eq_one_of_sin_half_eq_zero {x : ℝ}
    (hsin : Real.sin (x / 2) = 0) :
    Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  have hx : x = (m : ℝ) * (2 * Real.pi) := by linarith
  rw [Complex.exp_eq_one_iff]
  refine ⟨m, ?_⟩
  rw [hx]
  push_cast
  ring

/-- Continuity / removable-singularity evaluation: when $\sin(\ell \nu / 2) = 0$ (i.e.
$\ell \nu = 2 \pi m$ for $m \in \mathbb{Z}$), $D_{\ell}(\nu) = N$. -/
theorem arrayFactor_eq_natCast_of_sin_half_eq_zero (ell N : ℕ) {nu : ℝ}
    (hsin : Real.sin ((ell : ℝ) * nu / 2) = 0) :
    arrayFactor ell N nu = (N : ℂ) := by
  rw [arrayFactor_def]
  have h1 : Complex.exp (Complex.I * ((ell : ℝ) * nu : ℝ)) = 1 :=
    complex_exp_I_mul_eq_one_of_sin_half_eq_zero hsin
  have h2 : Complex.exp (Complex.I * (ell : ℂ) * (nu : ℂ)) = 1 := by
    simpa [mul_assoc] using h1
  calc
    ∑ n ∈ Finset.range N, Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ))
      = ∑ n ∈ Finset.range N, (Complex.exp (Complex.I * (ell : ℂ) * (nu : ℂ))) ^ n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        exact complex_exp_I_mul_nat_eq_pow ell nu n
    _ = ∑ _n ∈ Finset.range N, (1 : ℂ) := by simp [h2]
    _ = (N : ℂ) := by simp

private theorem complex_exp_sub_one_eq_two_mul_I_mul_exp_half_mul_sin (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - 1 =
      2 * Complex.I * Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
        ((Real.sin (x / 2) : ℝ) : ℂ) := by
  have hexp_pos :
      Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) =
        (Real.cos (x / 2) : ℂ) + (Real.sin (x / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hexp_neg :
      Complex.exp (-(Complex.I * ((x / 2 : ℝ) : ℂ))) =
        (Real.cos (x / 2) : ℂ) - (Real.sin (x / 2) : ℂ) * Complex.I := by
    have h := Complex.exp_ofReal_mul_I (-(x / 2))
    rw [Real.cos_neg, Real.sin_neg] at h
    have harg : ((-(x / 2) : ℝ) : ℂ) * Complex.I = -(Complex.I * ((x / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg] at h
    rw [h]
    push_cast
    ring
  have hsplit : Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmul :
      Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((x / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    Complex.exp (Complex.I * (x : ℂ)) - 1
      = Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) -
            Complex.exp (-(Complex.I * ((x / 2 : ℝ) : ℂ)))) := by
        rw [mul_sub, hsplit, hmul]
    _ = Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
          (((Real.cos (x / 2) : ℂ) + (Real.sin (x / 2) : ℂ) * Complex.I) -
            ((Real.cos (x / 2) : ℂ) - (Real.sin (x / 2) : ℂ) * Complex.I)) := by
        rw [hexp_pos, hexp_neg]
    _ = 2 * Complex.I * Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
          ((Real.sin (x / 2) : ℝ) : ℂ) := by
        ring

/-- Closed-form Dirichlet-kernel representation of `arrayFactor` when $\sin(\ell \nu / 2) \ne 0$:
$D_{\ell}(\nu) = e^{j \ell (N - 1) \nu / 2} \frac{\sin(N \ell \nu / 2)}{\sin(\ell \nu / 2)}$. -/
theorem arrayFactor_eq_closed_form (ell N : ℕ) {nu : ℝ}
    (hsin : Real.sin ((ell : ℝ) * nu / 2) ≠ 0) :
    arrayFactor ell N nu =
      Complex.exp (Complex.I * (ell : ℂ) * ((N : ℂ) - 1) * (nu : ℂ) / 2) *
        ((Real.sin ((N : ℝ) * (ell : ℝ) * nu / 2) / Real.sin ((ell : ℝ) * nu / 2) : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (Complex.I * (ell : ℂ) * (nu : ℂ))
  have hz_eq : arrayFactor ell N nu = ∑ n ∈ Finset.range N, z ^ n := by
    rw [arrayFactor_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact complex_exp_I_mul_nat_eq_pow ell nu n
  have hgeom : (∑ n ∈ Finset.range N, z ^ n) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hz_sub :
      z - 1 = 2 * Complex.I * Complex.exp (Complex.I * (((ell : ℝ) * nu / 2 : ℝ) : ℂ)) *
        ((Real.sin ((ell : ℝ) * nu / 2) : ℝ) : ℂ) := by
    have h := complex_exp_sub_one_eq_two_mul_I_mul_exp_half_mul_sin ((ell : ℝ) * nu)
    simpa [z, mul_assoc] using h
  have hz_pow :
      z ^ N - 1 =
        2 * Complex.I * Complex.exp (Complex.I * (((N : ℝ) * (ell : ℝ) * nu / 2 : ℝ) : ℂ)) *
          ((Real.sin ((N : ℝ) * (ell : ℝ) * nu / 2) : ℝ) : ℂ) := by
    have hz_pow_eq : z ^ N = Complex.exp (Complex.I * (((N : ℝ) * (ell : ℝ) * nu : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hz_pow_eq]
    have h := complex_exp_sub_one_eq_two_mul_I_mul_exp_half_mul_sin ((N : ℝ) * (ell : ℝ) * nu)
    simpa [mul_assoc] using h
  have hsin_c : ((Real.sin ((ell : ℝ) * nu / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin
  have hI_ne : (2 : ℂ) * Complex.I ≠ 0 := by simp
  have hexp_ne : Complex.exp (Complex.I * (((ell : ℝ) * nu / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hz_sub_ne : z - 1 ≠ 0 := by
    rw [hz_sub]
    exact mul_ne_zero (mul_ne_zero hI_ne hexp_ne) hsin_c
  have hdiv : arrayFactor ell N nu = (z ^ N - 1) / (z - 1) := by
    rw [hz_eq]
    exact eq_div_of_mul_eq hz_sub_ne hgeom
  rw [hdiv, hz_pow, hz_sub]
  have h_exp_ratio :
      Complex.exp (Complex.I * (((N : ℝ) * (ell : ℝ) * nu / 2 : ℝ) : ℂ)) /
          Complex.exp (Complex.I * (((ell : ℝ) * nu / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ell : ℂ) * ((N : ℂ) - 1) * (nu : ℂ) / 2) := by
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have h_num_cast :
      (2 * Complex.I * Complex.exp (Complex.I * (((N : ℝ) * (ell : ℝ) * nu / 2 : ℝ) : ℂ)) *
            (Real.sin ((N : ℝ) * (ell : ℝ) * nu / 2) : ℂ)) /
          (2 * Complex.I * Complex.exp (Complex.I * (((ell : ℝ) * nu / 2 : ℝ) : ℂ)) *
            (Real.sin ((ell : ℝ) * nu / 2) : ℂ)) =
        (Complex.exp (Complex.I * (((N : ℝ) * (ell : ℝ) * nu / 2 : ℝ) : ℂ)) /
            Complex.exp (Complex.I * (((ell : ℝ) * nu / 2 : ℝ) : ℂ))) *
          ((Real.sin ((N : ℝ) * (ell : ℝ) * nu / 2) : ℂ) /
            (Real.sin ((ell : ℝ) * nu / 2) : ℂ)) := by
    field_simp [hI_ne, hexp_ne, hsin_c]
  rw [h_num_cast, h_exp_ratio, Complex.ofReal_div]

/-- Triangle-inequality upper bound $\|D_{\ell}(\nu)\| \le N$. -/
theorem norm_arrayFactor_le (ell N : ℕ) (nu : ℝ) :
    ‖arrayFactor ell N nu‖ ≤ (N : ℝ) := by
  rw [arrayFactor_def]
  have hterm : ∀ n ∈ Finset.range N,
      ‖Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ))‖ = 1 := by
    intro n _
    have hre : (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  calc
    ‖∑ n ∈ Finset.range N, Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ))‖
      ≤ ∑ n ∈ Finset.range N,
          ‖Complex.exp (Complex.I * (ell : ℂ) * (n : ℂ) * (nu : ℂ))‖ :=
        norm_sum_le (Finset.range N) _
    _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl hterm
    _ = (N : ℝ) := by simp

/-- Squared magnitude upper bound $\|D_{\ell}(\nu)\|^2 \le N^2$. -/
theorem norm_arrayFactor_sq_le (ell N : ℕ) (nu : ℝ) :
    ‖arrayFactor ell N nu‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
  have hnorm : ‖arrayFactor ell N nu‖ ≤ (N : ℝ) := norm_arrayFactor_le ell N nu
  have hnonneg : 0 ≤ ‖arrayFactor ell N nu‖ := norm_nonneg _
  nlinarith

private theorem real_sin_div_ne_zero_of_abs_eq_two_pi_div {N : ℕ} (hN2 : 2 ≤ N) {nu : ℝ}
    (hnu : |nu| = 2 * Real.pi / (N : ℝ)) :
    Real.sin ((1 : ℝ) * nu / 2) ≠ 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hhalf_abs : |nu / 2| = Real.pi / (N : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hnu]
    ring
  have hhalf_pos : 0 < |nu / 2| := by
    rw [hhalf_abs]
    exact div_pos Real.pi_pos hN_pos
  have hhalf_lt_pi : |nu / 2| < Real.pi := by
    rw [hhalf_abs]
    rw [div_lt_iff₀ hN_pos]
    nlinarith [Real.pi_pos]
  rw [one_mul, ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt]
  · intro h0
    rw [h0, abs_zero] at hhalf_pos
    exact lt_irrefl 0 hhalf_pos
  · exact (abs_lt.mp hhalf_lt_pi).1
  · exact (abs_lt.mp hhalf_lt_pi).2

/-- First null of the fundamental array factor $D_1(\nu)$: for $N \ge 2$, whenever
$|\nu| = 2\pi / N$, we have $D_1(\nu) = 0$. -/
theorem arrayFactor_eq_zero_of_first_null {N : ℕ} (hN : 2 ≤ N) {nu : ℝ}
    (hnu : |nu| = 2 * Real.pi / (N : ℝ)) :
    arrayFactor 1 N nu = 0 := by
  have hsin_ne : Real.sin (((1 : ℕ) : ℝ) * nu / 2) ≠ 0 := by
    simpa using real_sin_div_ne_zero_of_abs_eq_two_pi_div hN hnu
  rw [arrayFactor_eq_closed_form 1 N hsin_ne]
  have hN_ne : (N : ℝ) ≠ 0 := by
    have hpos : 0 < N := by omega
    exact_mod_cast hpos.ne'
  have hnum_sin : Real.sin ((N : ℝ) * ((1 : ℕ) : ℝ) * nu / 2) = 0 := by
    have hnonneg : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity
    rcases abs_eq hnonneg |>.mp hnu with hpos | hneg
    · rw [hpos, Nat.cast_one]
      have harg : (N : ℝ) * 1 * (2 * Real.pi / (N : ℝ)) / 2 = Real.pi := by
        field_simp [hN_ne]
      rw [harg, Real.sin_pi]
    · rw [hneg, Nat.cast_one]
      have harg : (N : ℝ) * 1 * (-(2 * Real.pi / (N : ℝ))) / 2 = -Real.pi := by
        field_simp [hN_ne]
      rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hnum_sin, zero_div, Complex.ofReal_zero, mul_zero]

end ArrayFactor

/-! ### Effective Channel, Normalized Power, SNR, and Wideband Ergodic Rate -/

section EffectiveChannelAndRate

/-- Normalized complex channel sum $S_k = \sum_{n=0}^{N-1} X_n e^{j(n\nu + \varepsilon_n)}$. -/
noncomputable def normalizedChannelSum (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, (X n : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * (nu : ℂ) + (eps n : ℂ)))

/-- Definitional formula for `normalizedChannelSum`. -/
theorem normalizedChannelSum_def (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) :
    normalizedChannelSum N X eps nu =
      ∑ n ∈ Finset.range N,
        (X n : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * (nu : ℂ) + (eps n : ℂ))) := by
  unfold normalizedChannelSum
  rfl

/-- At zero elements $N = 0$, the normalized channel sum vanishes. -/
@[simp] theorem normalizedChannelSum_zero (X eps : ℕ → ℝ) (nu : ℝ) :
    normalizedChannelSum 0 X eps nu = 0 := by
  rw [normalizedChannelSum_def, Finset.range_zero, Finset.sum_empty]

/-- Effective RIS-assisted channel $H_k = \beta_k S_k$. -/
noncomputable def effectiveChannel (beta : ℂ) (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) : ℂ :=
  beta * normalizedChannelSum N X eps nu

/-- Definitional formula for `effectiveChannel`. -/
theorem effectiveChannel_def (beta : ℂ) (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) :
    effectiveChannel beta N X eps nu = beta * normalizedChannelSum N X eps nu := by
  unfold effectiveChannel
  rfl

/-- Normalized channel power $Z_k = |S_k|^2$. -/
noncomputable def normalizedChannelPower (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) : ℝ :=
  ‖normalizedChannelSum N X eps nu‖ ^ 2

/-- Definitional formula for `normalizedChannelPower`. -/
theorem normalizedChannelPower_def (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) :
    normalizedChannelPower N X eps nu = ‖normalizedChannelSum N X eps nu‖ ^ 2 := by
  unfold normalizedChannelPower
  rfl

/-- Nonnegativity of `normalizedChannelPower`. -/
theorem normalizedChannelPower_nonneg (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) :
    0 ≤ normalizedChannelPower N X eps nu := by
  rw [normalizedChannelPower_def]
  positivity

/-- Factorization $\|H_k\|^2 = \|\beta_k\|^2 Z_k$ for the effective channel power. -/
theorem normSq_effectiveChannel (beta : ℂ) (N : ℕ) (X eps : ℕ → ℝ) (nu : ℝ) :
    ‖effectiveChannel beta N X eps nu‖ ^ 2 =
      ‖beta‖ ^ 2 * normalizedChannelPower N X eps nu := by
  rw [effectiveChannel_def, normalizedChannelPower_def, Complex.norm_mul, mul_pow]

/-- Pre-combining SNR $\rho_k = \frac{p_k |\beta_k|^2}{\sigma_k^2}$. -/
noncomputable def preCombiningSNR (p : ℝ) (beta : ℂ) (sigmaSq : ℝ) : ℝ :=
  p * ‖beta‖ ^ 2 / sigmaSq

/-- Definitional formula for `preCombiningSNR`. -/
theorem preCombiningSNR_def (p : ℝ) (beta : ℂ) (sigmaSq : ℝ) :
    preCombiningSNR p beta sigmaSq = p * ‖beta‖ ^ 2 / sigmaSq := by
  unfold preCombiningSNR
  rfl

/-- Instantaneous subcarrier SNR $\gamma_k = \rho_k Z_k$. -/
noncomputable def subcarrierSNR (rho Z : ℝ) : ℝ := rho * Z

/-- Definitional formula for `subcarrierSNR`. -/
theorem subcarrierSNR_def (rho Z : ℝ) : subcarrierSNR rho Z = rho * Z := by
  unfold subcarrierSNR
  rfl

/-- Wideband ergodic rate $\overline{R} = \frac{1}{K} \sum_{k=0}^{K-1}
\mathbb{E}[\log_2(1 + \rho_k Z_k)]$. -/
noncomputable def widebandErgodicRate {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (K : ℕ) (rho : ℕ → ℝ) (Z : ℕ → Ω → ℝ) : ℝ :=
  ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, Real.log (1 + rho k * Z k ω) / Real.log 2 ∂P

/-- Definitional formula for `widebandErgodicRate`. -/
theorem widebandErgodicRate_def {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (K : ℕ) (rho : ℕ → ℝ) (Z : ℕ → Ω → ℝ) :
    widebandErgodicRate P K rho Z =
      ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, Real.log (1 + rho k * Z k ω) / Real.log 2 ∂P := by
  unfold widebandErgodicRate
  rfl

end EffectiveChannelAndRate

/-! ### First-Null Bandwidth (`eq:first_null_bandwidth`) -/

section FirstNullBandwidth

/-- First-null bandwidth $W_{\mathrm{null}} = \frac{2c}{N d_{\mathrm{R}}
|\sin\vartheta_1 + \sin\vartheta_2|}$. -/
noncomputable def firstNullBandwidth (c : ℝ) (N : ℕ) (dR theta1 theta2 : ℝ) : ℝ :=
  (2 * c) / ((N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2|)

/-- Definitional formula for `firstNullBandwidth`. -/
theorem firstNullBandwidth_def (c : ℝ) (N : ℕ) (dR theta1 theta2 : ℝ) :
    firstNullBandwidth c N dR theta1 theta2 =
      (2 * c) / ((N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2|) := by
  unfold firstNullBandwidth
  rfl

/-- Positivity of the first-null bandwidth under positive physical parameters and non-vanishing
angular sum $\sin\vartheta_1 + \sin\vartheta_2 \ne 0$. -/
theorem firstNullBandwidth_pos {c dR theta1 theta2 : ℝ} {N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hdR : 0 < dR) (hsin : Real.sin theta1 + Real.sin theta2 ≠ 0) :
    0 < firstNullBandwidth c N dR theta1 theta2 := by
  rw [firstNullBandwidth_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have habs_pos : 0 < |Real.sin theta1 + Real.sin theta2| := abs_pos.mpr hsin
  positivity

/-- Band-edge first-null equivalence: at $|f_k - f_{\mathrm{c}}| = W / 2$ (with $W \ge 0$), the
first-null condition $N |\nu_k| / 2 = \pi$ holds if and only if
$W = W_{\mathrm{null}}$. -/
theorem bandEdge_firstNull_iff {c W dR theta1 theta2 : ℝ} {N : ℕ} (hc : 0 < c) (hW : 0 ≤ W)
    (hN : 0 < N) (hdR : 0 < dR) (hsin : Real.sin theta1 + Real.sin theta2 ≠ 0) :
    (N : ℝ) * |(2 * Real.pi * (W / 2) * dR / c) * (Real.sin theta1 + Real.sin theta2)| / 2 =
        Real.pi ↔
      W = firstNullBandwidth c N dR theta1 theta2 := by
  rw [firstNullBandwidth_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have habs_pos : 0 < |Real.sin theta1 + Real.sin theta2| := abs_pos.mpr hsin
  have hpref_nonneg : 0 ≤ 2 * Real.pi * (W / 2) * dR / c := by positivity
  have habs_eq :
      |(2 * Real.pi * (W / 2) * dR / c) * (Real.sin theta1 + Real.sin theta2)| =
        (2 * Real.pi * (W / 2) * dR / c) * |Real.sin theta1 + Real.sin theta2| := by
    rw [abs_mul, abs_of_nonneg hpref_nonneg]
  rw [habs_eq]
  have hden_ne : (N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2| ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have h_eq :
      (N : ℝ) * ((2 * Real.pi * (W / 2) * dR / c) * |Real.sin theta1 + Real.sin theta2|) / 2 =
        Real.pi * (W * ((N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2|)) / (2 * c) := by
    ring
  rw [h_eq]
  constructor
  · intro h
    have h1 : W * ((N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2|) = 2 * c := by
      have h2 : Real.pi * (W * ((N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2|)) =
          Real.pi * (2 * c) := by
        have h' : Real.pi * (W * ((N : ℝ) * dR * |Real.sin theta1 + Real.sin theta2|)) / (2 * c) *
            (2 * c) = Real.pi * (2 * c) := by
          rw [h, mul_comm]
        rwa [div_mul_cancel₀ _ (by positivity)] at h'
      exact mul_left_cancel₀ hpi_ne h2
    exact eq_div_of_mul_eq hden_ne h1
  · intro h
    rw [h]
    rw [div_mul_cancel₀ _ hden_ne]
    field_simp [hc_ne]

/-- Strict antitonicity of the first-null bandwidth in the number of RIS elements $N$:
increasing the RIS aperture shrinks the supported bandwidth. -/
theorem firstNullBandwidth_strictAnti_in_elements {c dR theta1 theta2 : ℝ} {N1 N2 : ℕ}
    (hc : 0 < c) (hN1 : 0 < N1) (hN12 : N1 < N2) (hdR : 0 < dR)
    (hsin : Real.sin theta1 + Real.sin theta2 ≠ 0) :
    firstNullBandwidth c N2 dR theta1 theta2 < firstNullBandwidth c N1 dR theta1 theta2 := by
  rw [firstNullBandwidth_def, firstNullBandwidth_def]
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast hN1
  have hN12_real : (N1 : ℝ) < (N2 : ℝ) := by exact_mod_cast hN12
  have habs_pos : 0 < |Real.sin theta1 + Real.sin theta2| := abs_pos.mpr hsin
  have hden1_pos : 0 < (N1 : ℝ) * dR * |Real.sin theta1 + Real.sin theta2| := by positivity
  have hden_lt :
      (N1 : ℝ) * dR * |Real.sin theta1 + Real.sin theta2| <
        (N2 : ℝ) * dR * |Real.sin theta1 + Real.sin theta2| := by
    nlinarith [mul_pos hdR habs_pos]
  exact div_lt_div_of_pos_left (by positivity) hden1_pos hden_lt

end FirstNullBandwidth

end Papers.arxiv_2609_14037
