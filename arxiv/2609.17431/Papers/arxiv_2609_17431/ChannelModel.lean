module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Ziheng Wang, Stijn Mast,
   Harald Haas, Iman Tavakkolnia, "Analytical Channel Modeling and Stability Aware Optimization
   of Optical Inter Satellite Links", arXiv:2609.17431 (v1), https://arxiv.org/abs/2609.17431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Probability.Distributions.Hoyt
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.NoncentralChi.Basic
public import TauCeti.Probability.Distributions.NoncentralChi.PDF
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution

/-!
# OISL Physical Channel Model and Pointing Error Statistics

Formalizes Section II of Safi, Wang, Mast, Haas, and Tavakkolnia (`arXiv:2609.17431v1`),
establishing the deterministic link-budget components, the Klein--Degnan truncated Gaussian
far-field intensity pattern, the two-dimensional Airy diffraction receiver coupling efficiency
over a circular detector disk (including rotational invariance), the Rayleigh radial pointing-jitter
law derived from orthogonal i.i.d. zero-mean Gaussian angular jitter components, the validity
exceedance probability, and the anisotropic (Hoyt) and biased (Rician) radial extensions.

## Main declarations

- `apertureArea`, `uniformPeakGain`, `fspl`, `beamDivergence`, `apertureOfDivergence`:
  aperture geometry, uniform-aperture reference gain, free-space path loss, and truncation scaling.
- `kleinDegnanFFIP`, `txTaperEfficiency`, `txNormLoss`:
  Klein--Degnan Fraunhofer diffraction integral and its on-axis taper efficiency `< 1`.
- `airyKernel`, `airyPattern`, `rxCouplingEfficiency`, `rxNormLoss`,
  `rxCouplingEfficiency_rotate`, `rxCouplingEfficiency_radial`:
  2D Airy focal-plane pattern, integrability over `ℝ × ℝ`, circular-disk detector coupling `< 1`,
  and rotational invariance.
- `peakChannelGain`, `instChannelGain`:
  deterministic peak channel gain and instantaneous end-to-end channel gain.
- `hasLaw_radial_rayleighMeasure`, `validityExceedanceProb`:
  derivation of the Rayleigh pointing-jitter law from 2D i.i.d. Gaussian angular jitter and the
  tail probability bound `P(Θ > β * θ_ref) = exp (-2 * β ^ 2 * φ)`.
- `anisotropyRatio`, `hasLaw_anisotropicRadial_hoyt`,
  `hasLaw_anisotropicRadial_eq_rayleigh_of_anisotropyRatio_one`, `ricianKFactor`,
  `hasLaw_noncentralRadialSq`, `hasLaw_ricianRadial`, `ricianPDFReal_eq_besselI`,
  `ricianMeasure_zero_eq_rayleighMeasure`, `biasDegradedPeakGain`:
  anisotropic Hoyt and biased Rician radial pointing-jitter laws with their Rayleigh limits.

## Source correspondence

Corresponds to `sec:sysmodel` (Eqs. (1)--(8), `eq:ffip`, `eq:coupling`, `pointing-pdf1`,
`eq:Gch`, `sec:rayleigh_extensions`) and `eq:prob_invalid` of `OISL_Model_revised.tex`.

## Formalization Notes

None in Section II.
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

/-! ### Transmitter, Path Loss, and Receiver Geometry -/

/-- Circular aperture area `A = π * (D / 2) ^ 2` for diameter `D`. -/
def apertureArea (D : ℝ) : ℝ :=
  Real.pi * (D / 2) ^ 2

theorem apertureArea_def (D : ℝ) :
    apertureArea D = Real.pi * (D / 2) ^ 2 := by rfl

/-- Uniform-aperture reference peak on-axis gain `G₀ = 4 * π * A / λ ^ 2`. -/
def uniformPeakGain (D lam : ℝ) : ℝ :=
  4 * Real.pi * apertureArea D / lam ^ 2

theorem uniformPeakGain_def (D lam : ℝ) :
    uniformPeakGain D lam = 4 * Real.pi * apertureArea D / lam ^ 2 := by rfl

/-- Equivalent diameter-to-wavelength formula `G₀ = (π * D / λ) ^ 2`. -/
theorem uniformPeakGain_eq (D lam : ℝ) :
    uniformPeakGain D lam = (Real.pi * D / lam) ^ 2 := by
  rw [uniformPeakGain_def, apertureArea_def]
  ring

theorem uniformPeakGain_pos {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    0 < uniformPeakGain D lam := by
  rw [uniformPeakGain_eq]
  exact sq_pos_of_pos (div_pos (mul_pos Real.pi_pos hD) hlam)

/-- Free-space path loss `L_s(z) = (λ / (4 * π * z)) ^ 2`. -/
def fspl (lam z : ℝ) : ℝ :=
  (lam / (4 * Real.pi * z)) ^ 2

theorem fspl_def (lam z : ℝ) :
    fspl lam z = (lam / (4 * Real.pi * z)) ^ 2 := by rfl

theorem fspl_pos {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    0 < fspl lam z := by
  rw [fspl_def]
  exact sq_pos_of_pos (div_pos hlam (mul_pos (by positivity) hz))

/-- Polynomial fit for the optimal truncation ratio `α₀(γ_o)`. -/
def optTruncRatioApprox (γ₀ : ℝ) : ℝ :=
  1.12 - 1.30 * γ₀ ^ 2 + 2.12 * γ₀ ^ 4

theorem optTruncRatioApprox_def (γ₀ : ℝ) :
    optTruncRatioApprox γ₀ = 1.12 - 1.30 * γ₀ ^ 2 + 2.12 * γ₀ ^ 4 := by rfl

/-- Polynomial fit for the truncation divergence factor `f_trunc(γ_o)`. -/
def truncFactorApprox (γ₀ : ℝ) : ℝ :=
  1.48 - 2.64 * γ₀ ^ 2 + 2.84 * γ₀ ^ 3

theorem truncFactorApprox_def (γ₀ : ℝ) :
    truncFactorApprox γ₀ = 1.48 - 2.64 * γ₀ ^ 2 + 2.84 * γ₀ ^ 3 := by rfl

/-- Far-field `1/e^2` half-angle beam divergence `θ_div = (2 * λ / (π * D_tx)) * f_trunc`. -/
def beamDivergence (lam D_tx f_trunc : ℝ) : ℝ :=
  2 * lam / (Real.pi * D_tx) * f_trunc

theorem beamDivergence_def (lam D_tx f_trunc : ℝ) :
    beamDivergence lam D_tx f_trunc = 2 * lam / (Real.pi * D_tx) * f_trunc := by rfl

/-- Transmit aperture diameter `D_tx(θ_div) = (2 * f_trunc / π) * (λ / θ_div)`. -/
def apertureOfDivergence (lam θ_div f_trunc : ℝ) : ℝ :=
  2 * f_trunc / Real.pi * (lam / θ_div)

theorem apertureOfDivergence_def (lam θ_div f_trunc : ℝ) :
    apertureOfDivergence lam θ_div f_trunc = 2 * f_trunc / Real.pi * (lam / θ_div) := by rfl

theorem apertureOfDivergence_beamDivergence {lam D_tx f_trunc : ℝ}
    (hlam : lam ≠ 0) (hD : D_tx ≠ 0) (hf : f_trunc ≠ 0) :
    apertureOfDivergence lam (beamDivergence lam D_tx f_trunc) f_trunc = D_tx := by
  rw [apertureOfDivergence_def, beamDivergence_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem uniformPeakGain_ofDivergence_eq {lam θ_div f_trunc : ℝ}
    (hlam : lam ≠ 0) (hθ : θ_div ≠ 0) :
    uniformPeakGain (apertureOfDivergence lam θ_div f_trunc) lam =
      (2 * f_trunc / θ_div) ^ 2 := by
  rw [uniformPeakGain_eq, apertureOfDivergence_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1
  field_simp [hlam, hθ, hpi]

/-! ### Klein--Degnan Transmitter Efficiency Factor -/

/-- Klein--Degnan transmitter efficiency factor (far-field intensity pattern):
`L_tx(θ_tx) = 2 * α₀ ^ 2 * (∫ u in γ₀^2..1, exp (-α₀ ^ 2 * u) * J₀(X * √u)) ^ 2`
where `X = (π * D_tx / λ) * sin θ_tx`. -/
def kleinDegnanFFIP (α₀ γ₀ D_tx lam θ_tx : ℝ) : ℝ :=
  let X := Real.pi * D_tx / lam * Real.sin θ_tx
  2 * α₀ ^ 2 * (∫ u in (γ₀ ^ 2)..1, Real.exp (-α₀ ^ 2 * u) * Real.besselJ 0 (X * √u)) ^ 2

theorem kleinDegnanFFIP_def (α₀ γ₀ D_tx lam θ_tx : ℝ) :
    kleinDegnanFFIP α₀ γ₀ D_tx lam θ_tx =
      2 * α₀ ^ 2 * (∫ u in (γ₀ ^ 2)..1,
        Real.exp (-α₀ ^ 2 * u) * Real.besselJ 0
          ((Real.pi * D_tx / lam * Real.sin θ_tx) * √u)) ^ 2 := by rfl

/-- Transmitter taper efficiency `η_T = L_tx(0)`. -/
def txTaperEfficiency (α₀ γ₀ D_tx lam : ℝ) : ℝ :=
  kleinDegnanFFIP α₀ γ₀ D_tx lam 0

theorem txTaperEfficiency_def (α₀ γ₀ D_tx lam : ℝ) :
    txTaperEfficiency α₀ γ₀ D_tx lam = kleinDegnanFFIP α₀ γ₀ D_tx lam 0 := by rfl

/-- Normalized stochastic transmitter pointing loss `L̃_tx(θ_tx) = L_tx(θ_tx) / L_tx(0)`. -/
def txNormLoss (α₀ γ₀ D_tx lam θ_tx : ℝ) : ℝ :=
  kleinDegnanFFIP α₀ γ₀ D_tx lam θ_tx / txTaperEfficiency α₀ γ₀ D_tx lam

theorem txNormLoss_def (α₀ γ₀ D_tx lam θ_tx : ℝ) :
    txNormLoss α₀ γ₀ D_tx lam θ_tx =
      kleinDegnanFFIP α₀ γ₀ D_tx lam θ_tx / txTaperEfficiency α₀ γ₀ D_tx lam := by rfl

theorem kleinDegnanFFIP_nonneg (α₀ γ₀ D_tx lam θ_tx : ℝ) :
    0 ≤ kleinDegnanFFIP α₀ γ₀ D_tx lam θ_tx := by
  rw [kleinDegnanFFIP_def]
  positivity

theorem intervalIntegrable_kleinDegnanIntegrand (α₀ γ₀ D_tx lam θ_tx : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦
      Real.exp (-α₀ ^ 2 * u) *
        Real.besselJ 0 ((Real.pi * D_tx / lam * Real.sin θ_tx) * √u))
      volume (γ₀ ^ 2) 1 := by
  refine Continuous.intervalIntegrable ?_ _ _
  have hb : Continuous (fun x : ℝ ↦ Real.besselJ (0 : ℝ) x) := by
    simpa using Real.continuous_besselJ_natCast 0
  have h1 : Continuous (fun u : ℝ ↦ Real.exp (-α₀ ^ 2 * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun u : ℝ ↦
      Real.besselJ 0 ((Real.pi * D_tx / lam * Real.sin θ_tx) * √u)) :=
    hb.comp (continuous_const.mul Real.continuous_sqrt)
  exact h1.mul h2

/-- Exact closed-form on-axis Klein--Degnan taper efficiency:
`L_tx(0) = 2 * (exp (-α₀^2 * γ₀^2) - exp (-α₀^2))^2 / α₀^2`. -/
theorem kleinDegnanFFIP_zero {α₀ : ℝ} (hα : α₀ ≠ 0) (γ₀ D_tx lam : ℝ) :
    kleinDegnanFFIP α₀ γ₀ D_tx lam 0 =
      2 * (Real.exp (-α₀ ^ 2 * γ₀ ^ 2) - Real.exp (-α₀ ^ 2)) ^ 2 / α₀ ^ 2 := by
  rw [kleinDegnanFFIP_def]
  simp only [Real.sin_zero, mul_zero, zero_mul, Real.besselJ_zero_zero, mul_one]
  have ha2 : -α₀ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hα)
  have hint :
      (∫ u in (γ₀ ^ 2)..1, Real.exp (-α₀ ^ 2 * u)) =
        (Real.exp (-α₀ ^ 2 * 1) - Real.exp (-α₀ ^ 2 * γ₀ ^ 2)) / (-α₀ ^ 2) :=
    TauCeti.integral_exp_mul ha2
  rw [hint]
  have h1 : (Real.exp (-α₀ ^ 2 * 1) - Real.exp (-α₀ ^ 2 * γ₀ ^ 2)) / (-α₀ ^ 2) =
      (Real.exp (-α₀ ^ 2 * γ₀ ^ 2) - Real.exp (-α₀ ^ 2)) / α₀ ^ 2 := by
    rw [mul_one]
    ring
  rw [h1]
  have hα2 : α₀ ^ 2 ≠ 0 := pow_ne_zero 2 hα
  field_simp [hα2]

/-- Unobscured (`γ₀ = 0`) on-axis taper efficiency: `2 * (1 - exp (-α₀ ^ 2)) ^ 2 / α₀ ^ 2`. -/
theorem kleinDegnanFFIP_zero_unobscured {α₀ : ℝ} (hα : α₀ ≠ 0) (D_tx lam : ℝ) :
    kleinDegnanFFIP α₀ 0 D_tx lam 0 = 2 * (1 - Real.exp (-α₀ ^ 2)) ^ 2 / α₀ ^ 2 := by
  rw [kleinDegnanFFIP_zero hα]
  simp

private lemma two_mul_one_sub_exp_neg_sq_lt {t : ℝ} (ht : 0 < t) :
    2 * (1 - Real.exp (-t)) ^ 2 < t := by
  let f : ℝ → ℝ := fun u ↦ u - 2 * (1 - Real.exp (-u)) ^ 2
  have hf_deriv : ∀ u : ℝ, HasDerivAt f ((1 - 2 * Real.exp (-u)) ^ 2) u := by
    intro u
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u :=
      ((hasDerivAt_const u 1).sub hexp).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - Real.exp (-x)) ^ 2)
        (2 * (2 * (1 - Real.exp (-u)) ^ 1 * Real.exp (-u))) u :=
      (h2.pow 2).const_mul 2
    exact ((hasDerivAt_id u).sub h3).congr_deriv (by ring)
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hf_deriv u).differentiableAt) ?_
    intro u
    rw [(hf_deriv u).deriv]
    exact sq_nonneg _
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv0 : HasDerivAt f 1 0 := by
    have h := hf_deriv 0
    simp only [neg_zero, Real.exp_zero, mul_one] at h
    norm_num at h
    exact h
  have htend : Tendsto (fun u : ℝ ↦ u⁻¹ * (f u - f 0)) (𝓝[>] 0) (𝓝 1) := by
    have hs := hderiv0.tendsto_slope_zero_right
    refine hs.congr (fun u ↦ ?_)
    simp only [zero_add, smul_eq_mul]
  have hev : ∀ᶠ u in 𝓝[>] 0, 0 < u⁻¹ * (f u - f 0) :=
    htend.eventually (lt_mem_nhds one_pos)
  have hev_lt : ∀ᶠ u in 𝓝[>] 0, u < t :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)
  have hev_pos : ∀ᶠ u in 𝓝[>] 0, (0 : ℝ) < u := self_mem_nhdsWithin
  obtain ⟨δ, hδ_lt, hδ_pos, hδ_slope⟩ := (hev_lt.and (hev_pos.and hev)).exists
  rw [hf0, sub_zero] at hδ_slope
  have hfδ_pos : 0 < f δ := by
    have hmul := mul_pos hδ_pos hδ_slope
    simpa [mul_inv_cancel_left₀ hδ_pos.ne'] using hmul
  have hft : 0 < f t := lt_of_lt_of_le hfδ_pos (hf_mono hδ_lt.le)
  exact sub_pos.mp hft

/-- Positivity of the on-axis Klein--Degnan taper efficiency for `α₀ > 0` and `γ₀ ∈ [0, 1)`. -/
theorem kleinDegnanFFIP_zero_pos {α₀ γ₀ : ℝ} (hα : 0 < α₀) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1)
    (D_tx lam : ℝ) : 0 < kleinDegnanFFIP α₀ γ₀ D_tx lam 0 := by
  rw [kleinDegnanFFIP_zero hα.ne']
  have hsq_lt : γ₀ ^ 2 < 1 := by nlinarith
  have hexp_lt : Real.exp (-α₀ ^ 2) < Real.exp (-α₀ ^ 2 * γ₀ ^ 2) := by
    refine Real.exp_lt_exp.mpr ?_
    nlinarith [sq_pos_of_pos hα]
  have hdiff : 0 < Real.exp (-α₀ ^ 2 * γ₀ ^ 2) - Real.exp (-α₀ ^ 2) := sub_pos.mpr hexp_lt
  positivity

/-- Strict sub-unity bound on the on-axis Klein--Degnan taper efficiency for finite `α₀ > 0`
and `γ₀ ∈ [0, 1)`. -/
theorem kleinDegnanFFIP_zero_lt_one {α₀ γ₀ : ℝ} (hα : 0 < α₀) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1)
    (D_tx lam : ℝ) : kleinDegnanFFIP α₀ γ₀ D_tx lam 0 < 1 := by
  rw [kleinDegnanFFIP_zero hα.ne']
  have hγ_sq_nonneg : 0 ≤ γ₀ ^ 2 := sq_nonneg γ₀
  have hexp_le : Real.exp (-α₀ ^ 2 * γ₀ ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith [sq_nonneg α₀]
  have hexp_lt : Real.exp (-α₀ ^ 2) < Real.exp (-α₀ ^ 2 * γ₀ ^ 2) := by
    refine Real.exp_lt_exp.mpr ?_
    have hsq_lt : γ₀ ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos hα]
  have hdiff_nonneg : 0 ≤ Real.exp (-α₀ ^ 2 * γ₀ ^ 2) - Real.exp (-α₀ ^ 2) :=
    sub_nonneg.mpr hexp_lt.le
  have hdiff_le : Real.exp (-α₀ ^ 2 * γ₀ ^ 2) - Real.exp (-α₀ ^ 2) ≤ 1 - Real.exp (-α₀ ^ 2) :=
    sub_le_sub_right hexp_le _
  have hnum_le : 2 * (Real.exp (-α₀ ^ 2 * γ₀ ^ 2) - Real.exp (-α₀ ^ 2)) ^ 2 ≤
      2 * (1 - Real.exp (-α₀ ^ 2)) ^ 2 := by
    gcongr
  have hlt : 2 * (1 - Real.exp (-α₀ ^ 2)) ^ 2 < α₀ ^ 2 :=
    two_mul_one_sub_exp_neg_sq_lt (sq_pos_of_pos hα)
  exact (div_lt_one (sq_pos_of_pos hα)).mpr (lt_of_le_of_lt hnum_le hlt)

/-- Normalized transmitter loss equals `1` at zero boresight error. -/
theorem txNormLoss_zero {α₀ γ₀ : ℝ} (hα : 0 < α₀) (hγ₀ : 0 ≤ γ₀) (hγ₁ : γ₀ < 1)
    (D_tx lam : ℝ) : txNormLoss α₀ γ₀ D_tx lam 0 = 1 := by
  rw [txNormLoss_def, txTaperEfficiency_def]
  exact div_self (kleinDegnanFFIP_zero_pos hα hγ₀ hγ₁ D_tx lam).ne'

/-! ### Receiver Airy Diffraction Pattern and Coupling Efficiency -/

/-- Normalized 1D Airy intensity kernel `(2 * J₁(x) / x) ^ 2` extended continuously by `1`
at `x = 0`. -/
def airyKernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else (2 * Real.besselJ 1 x / x) ^ 2

theorem airyKernel_def (x : ℝ) :
    airyKernel x = if x = 0 then 1 else (2 * Real.besselJ 1 x / x) ^ 2 := by rfl

theorem airyKernel_zero : airyKernel 0 = 1 := by
  simp [airyKernel_def]

theorem airyKernel_nonneg (x : ℝ) : 0 ≤ airyKernel x := by
  rw [airyKernel_def]
  split_ifs <;> positivity

theorem airyKernel_even : Function.Even airyKernel := by
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [airyKernel_def]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [airyKernel_def, hnx, hx, ↓reduceIte]
    have hodd : Real.besselJ (1 : ℕ) (-x) = -Real.besselJ (1 : ℕ) x := by
      simpa using Real.odd_besselJ_one x
    have hodd' : Real.besselJ 1 (-x) = -Real.besselJ 1 x := by
      simpa using hodd
    rw [hodd']
    ring

theorem continuous_airyKernel : Continuous airyKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have htend_pos : Tendsto (fun t : ℝ ↦ t ^ (-1 : ℝ) * Real.besselJ 1 t)
        (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) + 1))⁻¹)) :=
      Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero 1
    have hval : ((2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) + 1))⁻¹ = 2⁻¹ := by
      norm_num
    rw [hval] at htend_pos
    have htend_pos2 : Tendsto (fun t : ℝ ↦ 2 * Real.besselJ 1 t / t) (𝓝[>] 0) (𝓝 1) := by
      have hmul := (tendsto_const_nhds (x := (2 : ℝ))).mul htend_pos
      have hmul' : Tendsto (fun t : ℝ ↦ 2 * (t ^ (-1 : ℝ) * Real.besselJ 1 t))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using hmul
      refine hmul'.congr' ?_
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      dsimp only
      rw [Real.rpow_neg_one]
      ring
    have htend_sq_pos : Tendsto airyKernel (𝓝[>] 0) (𝓝 1) := by
      have hsq := htend_pos2.pow 2
      simp only [one_pow] at hsq
      refine hsq.congr' ?_
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      simp [airyKernel_def, (ne_of_gt ht)]
    have htend_neg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [neg_zero] using
          (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun _ ht ↦ neg_pos.mpr ht
    have htend_sq_neg : Tendsto airyKernel (𝓝[<] 0) (𝓝 1) :=
      (htend_sq_pos.comp htend_neg).congr fun t ↦ airyKernel_even t
    have hnhds_ne : Tendsto airyKernel (𝓝[≠] 0) (𝓝 1) := by
      rw [← nhdsLT_sup_nhdsGT]
      exact htend_sq_neg.sup htend_sq_pos
    rw [← continuousWithinAt_compl_self]
    simpa [ContinuousWithinAt, airyKernel_zero] using hnhds_ne
  · have hcont_b : Continuous (fun t : ℝ ↦ Real.besselJ (1 : ℝ) t) := by
      simpa using Real.continuous_besselJ_natCast 1
    have hcont_fn : ContinuousAt (fun t : ℝ ↦ (2 * Real.besselJ 1 t / t) ^ 2) x :=
      (((continuousAt_const.mul hcont_b.continuousAt).div continuousAt_id hx).pow 2)
    refine hcont_fn.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp [airyKernel_def, ht]

/-- Two-dimensional Airy focal-plane irradiance pattern `P_Airy(r) = airyKernel (a_Airy * ‖r‖₂)`. -/
def airyPattern (a_Airy : ℝ) (r : ℝ × ℝ) : ℝ :=
  airyKernel (a_Airy * √(r.1 ^ 2 + r.2 ^ 2))

theorem airyPattern_def (a_Airy : ℝ) (r : ℝ × ℝ) :
    airyPattern a_Airy r = airyKernel (a_Airy * √(r.1 ^ 2 + r.2 ^ 2)) := by rfl

theorem airyPattern_nonneg (a_Airy : ℝ) (r : ℝ × ℝ) : 0 ≤ airyPattern a_Airy r :=
  airyKernel_nonneg _

theorem continuous_airyPattern (a_Airy : ℝ) : Continuous (airyPattern a_Airy) := by
  refine continuous_airyKernel.comp (continuous_const.mul ?_)
  exact Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

private lemma integrable_mul_airyKernel_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ρ : ℝ ↦ ρ * airyKernel (a * ρ)) (Ioi 0) volume := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * airyKernel (a * ρ)) :=
    continuous_id.mul (continuous_airyKernel.comp (continuous_const.mul continuous_id))
  let R : ℝ := a⁻¹
  have hR : 0 < R := inv_pos.mpr ha
  have hloc : IntegrableOn (fun ρ : ℝ ↦ ρ * airyKernel (a * ρ)) (Ioc 0 R) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨C, _hC_pos, hC⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all 1
  have htail_bound : IntegrableOn (fun ρ : ℝ ↦ (4 * C ^ 2 / a ^ 3) * ρ ^ (-2 : ℝ))
      (Ioi R) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul _
  have htail : IntegrableOn (fun ρ : ℝ ↦ ρ * airyKernel (a * ρ)) (Ioi R) volume := by
    refine htail_bound.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ_gt : R < ρ := hρ
    have haρ_ge : 1 ≤ a * ρ := by
      calc (1 : ℝ) = a * R := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ a * ρ := by gcongr
    have haρ_pos : 0 < a * ρ := lt_of_lt_of_le one_pos haρ_ge
    have hρ_pos : 0 < ρ := lt_trans hR hρ_gt
    have hJ : |Real.besselJ 1 (a * ρ)| ≤ C * (a * ρ) ^ (-(1 / 2 : ℝ)) := hC (a * ρ) haρ_ge
    have hJsq : (Real.besselJ 1 (a * ρ)) ^ 2 ≤ C ^ 2 * (a * ρ)⁻¹ := by
      have h1 : (Real.besselJ 1 (a * ρ)) ^ 2 = |Real.besselJ 1 (a * ρ)| ^ 2 := (sq_abs _).symm
      rw [h1]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hJ 2
      have h3 : (C * (a * ρ) ^ (-(1 / 2 : ℝ))) ^ 2 = C ^ 2 * (a * ρ)⁻¹ := by
        rw [mul_pow, ← Real.rpow_natCast ((a * ρ) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul haρ_pos.le]
        norm_num [Real.rpow_neg_one]
      exact h3 ▸ h2
    rw [Real.norm_of_nonneg (mul_nonneg hρ_pos.le (airyKernel_nonneg _))]
    simp only [airyKernel_def, haρ_pos.ne', ↓reduceIte]
    have hcalc : ρ * (2 * Real.besselJ 1 (a * ρ) / (a * ρ)) ^ 2 =
        4 / (a ^ 2 * ρ) * (Real.besselJ 1 (a * ρ)) ^ 2 := by
      field_simp [ha.ne', hρ_pos.ne']
      ring
    rw [hcalc]
    calc 4 / (a ^ 2 * ρ) * (Real.besselJ 1 (a * ρ)) ^ 2
        ≤ 4 / (a ^ 2 * ρ) * (C ^ 2 * (a * ρ)⁻¹) := by gcongr
      _ = (4 * C ^ 2 / a ^ 3) * ρ ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hρ_pos.le, Real.rpow_two]
          field_simp [ha.ne', hρ_pos.ne']
  have hunion : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR.le).symm
  rw [hunion]
  exact hloc.union htail

/-- Total 2D Airy focal-plane power is finite (`Integrable (airyPattern a_Airy)` on `ℝ × ℝ`). -/
theorem integrable_airyPattern {a_Airy : ℝ} (ha : 0 < a_Airy) :
    Integrable (airyPattern a_Airy) := by
  have hcont : Continuous (airyPattern a_Airy) := continuous_airyPattern a_Airy
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlint :
      (∫⁻ p : ℝ × ℝ, ‖airyPattern a_Airy p‖ₑ) =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖airyPattern a_Airy (polarCoord.symm p)‖ₑ :=
    (lintegral_comp_polarCoord_symm (fun p ↦ ‖airyPattern a_Airy p‖ₑ)).symm
  rw [hlint]
  have h1 : IntegrableOn (fun ρ : ℝ ↦ ρ * airyKernel (a_Airy * ρ)) (Ioi 0) volume :=
    integrable_mul_airyKernel_Ioi ha
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (p.1 * airyKernel (a_Airy * p.1)) * 1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    h1.mul_prod h2
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
  have hfin : (∫⁻ p in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      ‖p.1 * airyKernel (a_Airy * p.1)‖ₑ) < ⊤ := by
    have hfi := hprod.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfi
    simpa [mul_one] using hfi
  have heq :
      (∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖airyPattern a_Airy (polarCoord.symm p)‖ₑ) =
        ∫⁻ p in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, ‖p.1 * airyKernel (a_Airy * p.1)‖ₑ := by
    have htarget : polarCoord.target = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi := by
      exact Complex.polarCoord_target
    rw [htarget]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    rcases hp with ⟨hp1, _⟩
    have hp1_pos : 0 < p.1 := hp1
    have hid : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    have hpatt : airyPattern a_Airy (polarCoord.symm p) = airyKernel (a_Airy * p.1) := by
      simp only [airyPattern_def, polarCoord_symm_apply]
      congr 2
      rw [hid, Real.sqrt_sq hp1_pos.le]
    dsimp only
    rw [hpatt, smul_eq_mul, Real.eNorm_of_nonneg (airyKernel_nonneg _),
      Real.eNorm_of_nonneg (mul_nonneg hp1_pos.le (airyKernel_nonneg _)),
      ENNReal.ofReal_mul hp1_pos.le]
  rw [heq]
  exact hfin

/-- Total 2D Airy focal-plane power is strictly positive. -/
theorem integral_airyPattern_pos {a_Airy : ℝ} (ha : 0 < a_Airy) :
    0 < ∫ r : ℝ × ℝ, airyPattern a_Airy r := by
  have hint := integrable_airyPattern ha
  have hcont := continuous_airyPattern a_Airy
  have hpos0 : 0 < airyPattern a_Airy (0, 0) := by
    simp [airyPattern_def, airyKernel_zero]
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (airyPattern_nonneg a_Airy) hpos0.ne'

/-- Receiver coupling efficiency `L_rx(θ_rx)` over the circular detector disk
`{r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2}` of radius `r_d` with focal length `f` and
angular misalignment vector `θ_rx : ℝ × ℝ` (Eq. (6) `eq:coupling`). -/
def rxCouplingEfficiency (a_Airy r_d f : ℝ) (θ_rx : ℝ × ℝ) : ℝ :=
  (∫ r in {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2}, airyPattern a_Airy (r - f • θ_rx)) /
    ∫ r : ℝ × ℝ, airyPattern a_Airy r

theorem rxCouplingEfficiency_def (a_Airy r_d f : ℝ) (θ_rx : ℝ × ℝ) :
    rxCouplingEfficiency a_Airy r_d f θ_rx =
      (∫ r in {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2}, airyPattern a_Airy (r - f • θ_rx)) /
        ∫ r : ℝ × ℝ, airyPattern a_Airy r := by rfl

/-- Receiver on-axis coupling efficiency `η_R = L_rx(0)`. -/
def rxOnAxisEfficiency (a_Airy r_d f : ℝ) : ℝ :=
  rxCouplingEfficiency a_Airy r_d f (0, 0)

theorem rxOnAxisEfficiency_def (a_Airy r_d f : ℝ) :
    rxOnAxisEfficiency a_Airy r_d f = rxCouplingEfficiency a_Airy r_d f (0, 0) := by rfl

/-- Normalized stochastic receiver coupling loss `L̃_rx(θ_rx) = L_rx(θ_rx) / L_rx(0)`. -/
def rxNormLoss (a_Airy r_d f : ℝ) (θ_rx : ℝ × ℝ) : ℝ :=
  rxCouplingEfficiency a_Airy r_d f θ_rx / rxOnAxisEfficiency a_Airy r_d f

theorem rxNormLoss_def (a_Airy r_d f : ℝ) (θ_rx : ℝ × ℝ) :
    rxNormLoss a_Airy r_d f θ_rx =
      rxCouplingEfficiency a_Airy r_d f θ_rx / rxOnAxisEfficiency a_Airy r_d f := by rfl

private lemma isClosed_detectorDisk (r_d : ℝ) :
    IsClosed {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2} :=
  isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

theorem rxCouplingEfficiency_zero_pos {a_Airy r_d : ℝ} (ha : 0 < a_Airy) (hr : 0 < r_d) (f : ℝ) :
    0 < rxCouplingEfficiency a_Airy r_d f (0, 0) := by
  rw [rxCouplingEfficiency_def]
  have hden : 0 < ∫ r : ℝ × ℝ, airyPattern a_Airy r := integral_airyPattern_pos ha
  have hnum : 0 < ∫ r in {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2},
      airyPattern a_Airy (r - f • (0, 0)) := by
    have hzero : (fun r : ℝ × ℝ ↦ airyPattern a_Airy (r - f • (0, 0))) = airyPattern a_Airy := by
      ext r
      congr 1
      ext <;> simp
    rw [hzero]
    have hint : IntegrableOn (airyPattern a_Airy)
        {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2} :=
      (integrable_airyPattern ha).integrableOn
    have hcont : Continuous (airyPattern a_Airy) := continuous_airyPattern a_Airy
    have hsub : Metric.ball (0 : ℝ × ℝ) (r_d / 2) ⊆
        {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2} := by
      intro r hr'
      rw [Metric.mem_ball, dist_zero_right] at hr'
      have h1 : |r.1| < r_d / 2 := (Real.norm_eq_abs r.1 ▸ norm_fst_le r).trans_lt hr'
      have h2 : |r.2| < r_d / 2 := (Real.norm_eq_abs r.2 ▸ norm_snd_le r).trans_lt hr'
      change r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2
      nlinarith [sq_abs r.1, sq_abs r.2, abs_nonneg r.1, abs_nonneg r.2]
    have hball_pos : 0 < ∫ r in Metric.ball (0 : ℝ × ℝ) (r_d / 2), airyPattern a_Airy r := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun r ↦ airyPattern_nonneg a_Airy r) (hint.mono_set hsub)]
      refine (hcont.isOpen_support.inter Metric.isOpen_ball).measure_pos volume ⟨0, ?_, ?_⟩
      · simp [airyPattern_def, airyKernel_zero]
      · exact Metric.mem_ball_self (half_pos hr)
    exact lt_of_lt_of_le hball_pos (setIntegral_mono_set hint
      (ae_of_all _ (airyPattern_nonneg a_Airy)) hsub.eventuallySubset)
  exact div_pos hnum hden

theorem rxCouplingEfficiency_le_one {a_Airy : ℝ} (ha : 0 < a_Airy) (r_d f : ℝ) (θ_rx : ℝ × ℝ) :
    rxCouplingEfficiency a_Airy r_d f θ_rx ≤ 1 := by
  rw [rxCouplingEfficiency_def]
  have hden : 0 < ∫ r : ℝ × ℝ, airyPattern a_Airy r := integral_airyPattern_pos ha
  refine (div_le_one hden).mpr ?_
  have hint : Integrable (fun r : ℝ × ℝ ↦ airyPattern a_Airy (r - f • θ_rx)) :=
    (integrable_airyPattern ha).comp_sub_right (f • θ_rx)
  have hsub : (∫ r in {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2},
        airyPattern a_Airy (r - f • θ_rx)) ≤
      ∫ r : ℝ × ℝ, airyPattern a_Airy (r - f • θ_rx) :=
    setIntegral_le_integral hint (ae_of_all _ fun r ↦ airyPattern_nonneg a_Airy _)
  simpa [integral_sub_right_eq_self] using hsub

/-- On-axis Airy coupling efficiency into a finite-radius detector is strictly less than `1`. -/
theorem rxCouplingEfficiency_zero_lt_one {a_Airy r_d : ℝ} (ha : 0 < a_Airy) (hr : 0 < r_d)
    (f : ℝ) : rxCouplingEfficiency a_Airy r_d f (0, 0) < 1 := by
  rw [rxCouplingEfficiency_def]
  have hzero : (fun r : ℝ × ℝ ↦ airyPattern a_Airy (r - f • (0, 0))) = airyPattern a_Airy := by
    ext r
    congr 1
    ext <;> simp
  rw [hzero]
  have hint : Integrable (airyPattern a_Airy) := integrable_airyPattern ha
  have hden : 0 < ∫ r : ℝ × ℝ, airyPattern a_Airy r := integral_airyPattern_pos ha
  refine (div_lt_one hden).mpr ?_
  have hsplit : (∫ r in {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2}, airyPattern a_Airy r) +
      (∫ r in ({r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2})ᶜ, airyPattern a_Airy r) =
      ∫ r : ℝ × ℝ, airyPattern a_Airy r :=
    integral_add_compl (isClosed_detectorDisk r_d).measurableSet hint
  have hJ1_pos : 0 < Real.besselJ 1 1 :=
    (Real.besselJ_pos_and_deriv_pos_of_le_sqrt one_pos one_pos (by norm_num)).1
  have hAnalytic : AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.besselJ (1 : ℝ) x) univ := by
    intro x _
    simpa using Real.analyticAt_besselJ_natCast 1 x
  have hnot_all_zero : ∃ x : ℝ, a_Airy * r_d < x ∧ Real.besselJ 1 x ≠ 0 := by
    by_contra hvan
    push Not at hvan
    have hev : (fun x : ℝ ↦ Real.besselJ (1 : ℝ) x) =ᶠ[𝓝 (a_Airy * r_d + 1)] 0 := by
      have hmem : Ioi (a_Airy * r_d) ∈ 𝓝 (a_Airy * r_d + 1) :=
        isOpen_Ioi.mem_nhds (lt_add_one (a_Airy * r_d))
      refine Filter.eventually_of_mem hmem ?_
      intro x hx
      exact hvan x hx
    have hzero := hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ _) hev (mem_univ 1)
    exact hJ1_pos.ne' hzero
  obtain ⟨x₀, hx₀_gt, hx₀_ne⟩ := hnot_all_zero
  let p₀ : ℝ × ℝ := (x₀ / a_Airy, 0)
  have hx₀_pos : 0 < x₀ := lt_trans (mul_pos ha hr) hx₀_gt
  have hp₀_mem : p₀ ∈ ({r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2})ᶜ := by
    rw [mem_compl_iff, mem_ofPred_eq, not_le]
    have hrad_gt : r_d < x₀ / a_Airy := (lt_div_iff₀ ha).mpr (by linarith)
    calc r_d ^ 2 < (x₀ / a_Airy) ^ 2 := pow_lt_pow_left₀ hrad_gt hr.le two_ne_zero
      _ = p₀.1 ^ 2 + p₀.2 ^ 2 := by simp [p₀]
  have hp₀_pos : airyPattern a_Airy p₀ ≠ 0 := by
    have hrad : √(p₀.1 ^ 2 + p₀.2 ^ 2) = x₀ / a_Airy := by
      simp only [p₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq (div_pos hx₀_pos ha).le
    rw [airyPattern_def, hrad, mul_div_cancel₀ _ ha.ne']
    simp only [airyKernel_def, hx₀_pos.ne', ↓reduceIte]
    exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero two_ne_zero hx₀_ne) hx₀_pos.ne')
  have hcompl_pos : 0 <
      ∫ r in ({r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2})ᶜ, airyPattern a_Airy r := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun r ↦ airyPattern_nonneg a_Airy r) hint.integrableOn]
    refine ((continuous_airyPattern a_Airy).isOpen_support.inter
      (isClosed_detectorDisk r_d).isOpen_compl).measure_pos volume ⟨p₀, hp₀_pos, hp₀_mem⟩
  linarith

theorem rxNormLoss_zero {a_Airy r_d : ℝ} (ha : 0 < a_Airy) (hr : 0 < r_d) (f : ℝ) :
    rxNormLoss a_Airy r_d f (0, 0) = 1 := by
  rw [rxNormLoss_def, rxOnAxisEfficiency_def]
  exact div_self (rxCouplingEfficiency_zero_pos ha hr f).ne'

private noncomputable def planeRot (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos α * p.1 - Real.sin α * p.2, Real.sin α * p.1 + Real.cos α * p.2)

private lemma planeRot_normSq (α : ℝ) (p : ℝ × ℝ) :
    (planeRot α p).1 ^ 2 + (planeRot α p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp only [planeRot]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.cos_sq_add_sin_sq α

private lemma planeRot_leftInverse (α : ℝ) : Function.LeftInverse (planeRot (-α)) (planeRot α) := by
  intro p
  ext <;> simp only [planeRot, Real.cos_neg, Real.sin_neg]
  · linear_combination p.1 * Real.cos_sq_add_sin_sq α
  · linear_combination p.2 * Real.cos_sq_add_sin_sq α

private lemma measurePreserving_planeRot (α : ℝ) :
    MeasurePreserving (planeRot α) volume volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos α else -Real.sin α)
    else (if j = 0 then Real.sin α else Real.cos α)
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' A
  have hdet : LinearMap.det f = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    simp only [A, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    linear_combination Real.cos_sq_add_sin_sq α
  have hmap : Measure.map f volume = volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (hdet ▸ one_ne_zero),
      hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  have hf_mp : MeasurePreserving f volume volume :=
    ⟨f.continuous_of_finiteDimensional.measurable, hmap⟩
  have hv := MeasureTheory.volume_preserving_finTwoArrow ℝ
  refine (hv.comp (hf_mp.comp hv.symm)).congr (by unfold planeRot; fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  ext
  · simp [f, A, planeRot, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [f, A, planeRot, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Rotational invariance of circular-disk Airy coupling: rotating the angular misalignment vector
`θ_rx` leaves `rxCouplingEfficiency` unchanged. -/
theorem rxCouplingEfficiency_rotate (a_Airy r_d f α : ℝ) (θ_rx : ℝ × ℝ) :
    rxCouplingEfficiency a_Airy r_d f
      (Real.cos α * θ_rx.1 - Real.sin α * θ_rx.2,
        Real.sin α * θ_rx.1 + Real.cos α * θ_rx.2) =
      rxCouplingEfficiency a_Airy r_d f θ_rx := by
  rw [rxCouplingEfficiency_def, rxCouplingEfficiency_def]
  congr 1
  have hm1 : Measurable (planeRot α) := by unfold planeRot; fun_prop
  have hm2 : Measurable (planeRot (-α)) := by unfold planeRot; fun_prop
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    ⟨⟨planeRot α, planeRot (-α), planeRot_leftInverse α, fun p ↦ by
      simpa using planeRot_leftInverse (-α) p⟩, hm1, hm2⟩
  have he_mp : MeasurePreserving e volume volume := measurePreserving_planeRot α
  let D : Set (ℝ × ℝ) := {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ≤ r_d ^ 2}
  have hpre : e ⁻¹' D = D := by ext r; simp [D, e, planeRot_normSq]
  have hint := he_mp.setIntegral_preimage_emb e.measurableEmbedding
    (fun r : ℝ × ℝ ↦ airyPattern a_Airy (r - f • planeRot α θ_rx)) D
  rw [hpre] at hint
  change (∫ r in D, airyPattern a_Airy (r - f • planeRot α θ_rx)) = _
  rw [← hint]
  refine setIntegral_congr_fun (isClosed_detectorDisk r_d).measurableSet fun r _ ↦ ?_
  have hlin : planeRot α r - f • planeRot α θ_rx = planeRot α (r - f • θ_rx) := by
    ext <;> simp [planeRot] <;> ring
  change airyPattern a_Airy (planeRot α r - f • planeRot α θ_rx) =
    airyPattern a_Airy (r - f • θ_rx)
  rw [hlin, airyPattern_def, airyPattern_def, planeRot_normSq]

/-- Radial reduction of circular-disk Airy coupling: `rxCouplingEfficiency` depends solely on
the radial pointing error magnitude `√(θ_rx.1 ^ 2 + θ_rx.2 ^ 2)`. -/
theorem rxCouplingEfficiency_radial (a_Airy r_d f : ℝ) (θ_rx : ℝ × ℝ) :
    rxCouplingEfficiency a_Airy r_d f θ_rx =
      rxCouplingEfficiency a_Airy r_d f (√(θ_rx.1 ^ 2 + θ_rx.2 ^ 2), 0) := by
  by_cases h0 : θ_rx = (0, 0)
  · subst h0; simp
  · let z : ℂ := θ_rx.1 + θ_rx.2 * Complex.I
    have hz : z ≠ 0 := fun hz0 ↦ h0 (Prod.ext
      (by simpa [z] using congrArg Complex.re hz0) (by simpa [z] using congrArg Complex.im hz0))
    have hnorm : ‖z‖ = √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2) := by
      simp [z, Complex.norm_def, Complex.normSq_apply, ← sq]
    have hnorm_pos : 0 < √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2) := hnorm ▸ norm_pos_iff.mpr hz
    have hcos : Real.cos (-z.arg) = θ_rx.1 / √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2) := by
      rw [Real.cos_neg, Complex.cos_arg hz, hnorm]; simp [z]
    have hsin : Real.sin (-z.arg) = -(θ_rx.2 / √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2)) := by
      rw [Real.sin_neg, Complex.sin_arg, hnorm]; simp [z]
    have hrot := rxCouplingEfficiency_rotate a_Airy r_d f (-z.arg) θ_rx
    rw [hcos, hsin] at hrot
    have hpt : (θ_rx.1 / √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2) * θ_rx.1 -
          -(θ_rx.2 / √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2)) * θ_rx.2,
          -(θ_rx.2 / √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2)) * θ_rx.1 +
            θ_rx.1 / √(θ_rx.1 ^ 2 + θ_rx.2 ^ 2) * θ_rx.2) =
        (√(θ_rx.1 ^ 2 + θ_rx.2 ^ 2), 0) := by
      ext
      · field_simp [hnorm_pos.ne']
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        ring
      · ring
    rw [hpt] at hrot
    exact hrot.symm

/-- Radial reduction of normalized receiver coupling loss `rxNormLoss`. -/
theorem rxNormLoss_radial (a_Airy r_d f : ℝ) (θ_rx : ℝ × ℝ) :
    rxNormLoss a_Airy r_d f θ_rx =
      rxNormLoss a_Airy r_d f (√(θ_rx.1 ^ 2 + θ_rx.2 ^ 2), 0) := by
  rw [rxNormLoss_def, rxNormLoss_def, rxCouplingEfficiency_radial]

/-! ### Peak and Instantaneous Channel Gain -/

/-- Deterministic peak channel gain
`G_peak = η_tx * η_rx * η_opt * η_T * η_R * G_tx0 * L_s * G_rx0`. -/
def peakChannelGain (η_tx η_rx η_opt η_T η_R G_tx0 L_s G_rx0 : ℝ) : ℝ :=
  η_tx * η_rx * η_opt * η_T * η_R * G_tx0 * L_s * G_rx0

theorem peakChannelGain_def (η_tx η_rx η_opt η_T η_R G_tx0 L_s G_rx0 : ℝ) :
    peakChannelGain η_tx η_rx η_opt η_T η_R G_tx0 L_s G_rx0 =
      η_tx * η_rx * η_opt * η_T * η_R * G_tx0 * L_s * G_rx0 := by rfl

/-- Instantaneous channel gain `G_ch = G_peak * L̃_tx * L̃_rx` (Eq. (8) / Eq. (14)). -/
def instChannelGain (G_peak L_tx_norm L_rx_norm : ℝ) : ℝ :=
  G_peak * L_tx_norm * L_rx_norm

theorem instChannelGain_def (G_peak L_tx_norm L_rx_norm : ℝ) :
    instChannelGain G_peak L_tx_norm L_rx_norm = G_peak * L_tx_norm * L_rx_norm := by rfl

theorem instChannelGain_full_eq
    (η_tx η_rx η_opt η_T η_R G_tx0 L_s G_rx0 L_tx_norm L_rx_norm : ℝ) :
    η_tx * η_rx * η_opt * (G_tx0 * η_T * L_tx_norm) * L_s * (G_rx0 * η_R * L_rx_norm) =
      instChannelGain (peakChannelGain η_tx η_rx η_opt η_T η_R G_tx0 L_s G_rx0)
        L_tx_norm L_rx_norm := by
  rw [instChannelGain_def, peakChannelGain_def]
  ring

/-! ### Rayleigh Radial Pointing Jitter from 2D i.i.d. Gaussian Errors -/

/-- Orthogonal i.i.d. zero-mean Gaussian angular jitter components `X, Y ~ N(0, σ^2)` induce a
radial pointing error `Θ = √(X^2 + Y^2)` distributed according to `rayleighMeasure σ`. -/
theorem hasLaw_radial_rayleighMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P)
    (hY : HasLaw Y (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦ √(X ω ^ 2 + Y ω ^ 2)) (rayleighMeasure σ) P := by
  let X' : Ω → ℝ := fun ω ↦ X ω / σ
  let Y' : Ω → ℝ := fun ω ↦ Y ω / σ
  have hv_pos : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have hv_div : NNReal.mk (σ ^ 2) (sq_nonneg σ) / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 :=
    div_self hv_pos
  have hX' : HasLaw X' (gaussianReal 0 1) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x / σ).aemeasurable).fun_comp hX
    rwa [gaussianReal_map_div_const, zero_div, hv_div] at h1
  have hY' : HasLaw Y' (gaussianReal 0 1) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x / σ).aemeasurable).fun_comp hY
    rwa [gaussianReal_map_div_const, zero_div, hv_div] at h1
  have hXY' : IndepFun X' Y' P :=
    hXY.comp (measurable_id.div_const σ) (measurable_id.div_const σ)
  have hXsq : HasLaw (fun ω ↦ X' ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).fun_comp hX'
    rwa [TauCeti.Probability.gaussianReal_map_sq] at h1
  have hYsq : HasLaw (fun ω ↦ Y' ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).fun_comp hY'
    rwa [TauCeti.Probability.gaussianReal_map_sq] at h1
  have hXYsq : IndepFun (fun ω ↦ X' ω ^ 2) (fun ω ↦ Y' ω ^ 2) P :=
    hXY'.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hpair : HasLaw (fun ω ↦ (X' ω ^ 2, Y' ω ^ 2))
      ((TauCeti.Probability.chiSquaredMeasure 1).prod
        (TauCeti.Probability.chiSquaredMeasure 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hXsq hYsq).mp hXYsq
  have hsum : HasLaw (fun ω ↦ X' ω ^ 2 + Y' ω ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 2) P := by
    have hadd := (hasLaw_map (by
      fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2).aemeasurable).fun_comp hpair
    have hconv : ((TauCeti.Probability.chiSquaredMeasure 1).prod
        (TauCeti.Probability.chiSquaredMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
        TauCeti.Probability.chiSquaredMeasure 2 := by
      simpa [Measure.conv, one_add_one_eq_two] using
        TauCeti.Probability.chiSquaredMeasure_conv_chiSquaredMeasure (k := 1) (l := 1)
          zero_le_one zero_le_one
    rwa [hconv] at hadd
  have hchi := TauCeti.Probability.hasLaw_chiMeasure_of_hasLaw_chiSquaredMeasure hσ hsum
  rw [rayleighMeasure_eq_chiMeasure hσ]
  refine hchi.congr ?_
  filter_upwards with ω
  have hsq : σ ^ 2 * (X' ω ^ 2 + Y' ω ^ 2) = X ω ^ 2 + Y ω ^ 2 := by
    simp only [X', Y']
    field_simp [hσ.ne']
  calc √(X ω ^ 2 + Y ω ^ 2)
      = √(σ ^ 2 * (X' ω ^ 2 + Y' ω ^ 2)) := by rw [hsq]
    _ = √(σ ^ 2) * √(X' ω ^ 2 + Y' ω ^ 2) := Real.sqrt_mul (sq_nonneg σ) _
    _ = σ * √(X' ω ^ 2 + Y' ω ^ 2) := by rw [Real.sqrt_sq hσ.le]

/-- Exact Rayleigh density formula (Eq. (7)):
`f_Θ(θ) = (θ / σ^2) * exp (-θ^2 / (2 * σ^2))` for `θ > 0`, `σ > 0`. -/
theorem rayleighPDFReal_eq_paper {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) :
    rayleighPDFReal σ θ = (θ / σ ^ 2) * Real.exp (-θ ^ 2 / (2 * σ ^ 2)) :=
  rayleighPDFReal_of_pos hσ hθ

/-- Operational validity tail probability bound (Eqs. (48)--(49)):
for `Θ ~ Rayleigh(σ)` and `φ = θ_ref ^ 2 / (4 * σ ^ 2)`,
`P(Θ > β * θ_ref) = exp (-2 * β ^ 2 * φ)`. -/
theorem validityExceedanceProb {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ β θ_ref : ℝ} (hσ : 0 < σ) (hβ : 0 ≤ β)
    (href : 0 ≤ θ_ref) (hΘ : HasLaw Θ (rayleighMeasure σ) P) :
    P.real {ω | β * θ_ref < Θ ω} =
      Real.exp (-2 * β ^ 2 * (θ_ref ^ 2 / (4 * σ ^ 2))) := by
  rw [hΘ.measureReal_eq measurableSet_Ioi]
  change (rayleighMeasure σ).real (Ioi (β * θ_ref)) = _
  rw [measureReal_Ioi_rayleighMeasure hσ (mul_nonneg hβ href)]
  congr 1
  field_simp [hσ.ne']
  ring

/-! ### Extensions Beyond the Canonical Rayleigh Model (Section II-F) -/

/-- Anisotropy parameter `q = min(σ_x, σ_y) / max(σ_x, σ_y)` for orthogonal jitter scales. -/
def anisotropyRatio (σ_x σ_y : ℝ) : ℝ :=
  min σ_x σ_y / max σ_x σ_y

theorem anisotropyRatio_def (σ_x σ_y : ℝ) :
    anisotropyRatio σ_x σ_y = min σ_x σ_y / max σ_x σ_y := by rfl

theorem anisotropyRatio_pos {σ_x σ_y : ℝ} (hx : 0 < σ_x) (hy : 0 < σ_y) :
    0 < anisotropyRatio σ_x σ_y :=
  div_pos (lt_min hx hy) (lt_max_of_lt_left hx)

theorem anisotropyRatio_le_one {σ_x σ_y : ℝ} (hx : 0 < σ_x) :
    anisotropyRatio σ_x σ_y ≤ 1 :=
  (div_le_one (lt_max_of_lt_left hx)).mpr min_le_max

theorem anisotropyRatio_eq_one_iff {σ_x σ_y : ℝ} (hx : 0 < σ_x) :
    anisotropyRatio σ_x σ_y = 1 ↔ σ_x = σ_y := by
  rw [anisotropyRatio_def, div_eq_one_iff_eq (lt_max_of_lt_left hx).ne']
  constructor
  · intro h
    rcases le_total σ_x σ_y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy] at h; exact h
    · rw [min_eq_right hyx, max_eq_left hyx] at h; exact h.symm
  · rintro rfl; simp

/-- Geometric-mean equivalent Rayleigh scale `σ_eq = √(σ_x * σ_y)`. -/
def equivIsotropicScale (σ_x σ_y : ℝ) : ℝ :=
  √(σ_x * σ_y)

theorem equivIsotropicScale_def (σ_x σ_y : ℝ) :
    equivIsotropicScale σ_x σ_y = √(σ_x * σ_y) := by rfl

theorem equivIsotropicScale_self {σ : ℝ} (hσ : 0 ≤ σ) :
    equivIsotropicScale σ σ = σ := by
  rw [equivIsotropicScale_def, ← sq, Real.sqrt_sq hσ]

/-- Trig-parameter linkage for anisotropic Gaussian jitter: the Hoyt angle `φ = arctan (σ_y / σ_x)`
satisfies `sin (2 * φ) = 2 * q / (1 + q ^ 2)` where `q = anisotropyRatio σ_x σ_y`. -/
theorem sin_two_mul_arctan_anisotropy {σ_x σ_y : ℝ} (hx : 0 < σ_x) (hy : 0 < σ_y) :
    Real.sin (2 * Real.arctan (σ_y / σ_x)) =
      2 * anisotropyRatio σ_x σ_y / (1 + anisotropyRatio σ_x σ_y ^ 2) := by
  have htrig : Real.sin (2 * Real.arctan (σ_y / σ_x)) =
      2 * (σ_y / σ_x) / (1 + (σ_y / σ_x) ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < 1 + (σ_y / σ_x) ^ 2 := by positivity
    calc 2 * (σ_y / σ_x / √(1 + (σ_y / σ_x) ^ 2)) * (1 / √(1 + (σ_y / σ_x) ^ 2))
        = 2 * (σ_y / σ_x) / (√(1 + (σ_y / σ_x) ^ 2) * √(1 + (σ_y / σ_x) ^ 2)) := by ring
      _ = 2 * (σ_y / σ_x) / (1 + (σ_y / σ_x) ^ 2) := by rw [Real.mul_self_sqrt hpos.le]
  rw [htrig, anisotropyRatio_def]
  rcases le_total σ_x σ_y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    field_simp [hx.ne', hy.ne']
    ring
  · rw [min_eq_right hyx, max_eq_left hyx]

/-- Anisotropic zero-mean Gaussian angular jitters `X ~ N(0, σ_x^2)` and `Y ~ N(0, σ_y^2)` induce
a scaled canonical Hoyt (Nakagami-`q`) radial pointing-error law (`Section II-F.1`). -/
theorem hasLaw_anisotropicRadial_hoyt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {σ_x σ_y : ℝ} (hx : 0 < σ_x)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 (NNReal.mk (σ_x ^ 2) (sq_nonneg σ_x))) P)
    (hY : HasLaw Y (gaussianReal 0 (NNReal.mk (σ_y ^ 2) (sq_nonneg σ_y))) P) :
    HasLaw (fun ω ↦ √(X ω ^ 2 + Y ω ^ 2))
      ((hoytMeasure (Real.arctan (σ_y / σ_x))).map (fun r ↦ √(σ_x ^ 2 + σ_y ^ 2) * r)) P := by
  let r_tot : ℝ := √(σ_x ^ 2 + σ_y ^ 2)
  let φ : ℝ := Real.arctan (σ_y / σ_x)
  have hsum_pos : 0 < σ_x ^ 2 + σ_y ^ 2 := by positivity
  have hr_pos : 0 < r_tot := Real.sqrt_pos.mpr hsum_pos
  have hr_sq : r_tot ^ 2 = σ_x ^ 2 + σ_y ^ 2 := Real.sq_sqrt hsum_pos.le
  have h1t : 1 + (σ_y / σ_x) ^ 2 = r_tot ^ 2 / σ_x ^ 2 := by
    rw [hr_sq]; field_simp [hx.ne']
  have hsqrt_t : √(1 + (σ_y / σ_x) ^ 2) = r_tot / σ_x := by
    rw [h1t, Real.sqrt_div (sq_nonneg r_tot), Real.sqrt_sq hr_pos.le, Real.sqrt_sq hx.le]
  have hcos_sq : NNReal.mk (σ_x ^ 2) (sq_nonneg σ_x) / NNReal.mk (r_tot ^ 2) (sq_nonneg r_tot) =
      ⟨Real.cos φ ^ 2, sq_nonneg _⟩ := by
    ext; change σ_x ^ 2 / r_tot ^ 2 = Real.cos (Real.arctan (σ_y / σ_x)) ^ 2
    rw [Real.cos_arctan, hsqrt_t, one_div_div, div_pow]
  have hsin_sq : NNReal.mk (σ_y ^ 2) (sq_nonneg σ_y) / NNReal.mk (r_tot ^ 2) (sq_nonneg r_tot) =
      ⟨Real.sin φ ^ 2, sq_nonneg _⟩ := by
    ext; change σ_y ^ 2 / r_tot ^ 2 = Real.sin (Real.arctan (σ_y / σ_x)) ^ 2
    rw [Real.sin_arctan, hsqrt_t, div_pow, div_pow]
    field_simp [hx.ne', hr_pos.ne']
  have hX' : HasLaw (fun ω ↦ X ω / r_tot) (gaussianReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩) P := by
    have hm : Measurable (fun x : ℝ ↦ x / r_tot) := by fun_prop
    have h1 := (hasLaw_map hm.aemeasurable).fun_comp hX
    rwa [gaussianReal_map_div_const, zero_div, hcos_sq] at h1
  have hY' : HasLaw (fun ω ↦ Y ω / r_tot) (gaussianReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩) P := by
    have hm : Measurable (fun x : ℝ ↦ x / r_tot) := by fun_prop
    have h1 := (hasLaw_map hm.aemeasurable).fun_comp hY
    rwa [gaussianReal_map_div_const, zero_div, hsin_sq] at h1
  have hXY' : IndepFun (fun ω ↦ X ω / r_tot) (fun ω ↦ Y ω / r_tot) P :=
    hXY.comp (measurable_id.div_const r_tot) (measurable_id.div_const r_tot)
  have hpair : HasLaw (fun ω ↦ (X ω / r_tot, Y ω / r_tot))
      ((gaussianReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩).prod
        (gaussianReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX' hY').mp hXY'
  have hrad : HasLaw (fun ω ↦ √((X ω / r_tot) ^ 2 + (Y ω / r_tot) ^ 2)) (hoytMeasure φ) P := by
    rw [hoytMeasure_def]
    have hm : Measurable (fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
    exact (hasLaw_map hm.aemeasurable).fun_comp hpair
  have hm_scale : Measurable (fun r : ℝ ↦ r_tot * r) := by fun_prop
  have hscaled := (hasLaw_map hm_scale.aemeasurable).fun_comp hrad
  refine hscaled.congr (ae_of_all _ fun ω ↦ ?_)
  have hsq : r_tot ^ 2 * ((X ω / r_tot) ^ 2 + (Y ω / r_tot) ^ 2) = X ω ^ 2 + Y ω ^ 2 := by
    field_simp [hr_pos.ne']
  calc √(X ω ^ 2 + Y ω ^ 2)
      = √(r_tot ^ 2 * ((X ω / r_tot) ^ 2 + (Y ω / r_tot) ^ 2)) := by rw [hsq]
    _ = √(r_tot ^ 2) * √((X ω / r_tot) ^ 2 + (Y ω / r_tot) ^ 2) :=
        Real.sqrt_mul (sq_nonneg r_tot) _
    _ = r_tot * √((X ω / r_tot) ^ 2 + (Y ω / r_tot) ^ 2) := by rw [Real.sqrt_sq hr_pos.le]

/-- At `φ = π / 4` (anisotropy `q = 1`), `hoytPDFReal` equals `rayleighPDFReal (1 / √2)`. -/
theorem hoytPDFReal_pi_div_four_eq_rayleighPDFReal (x : ℝ) :
    hoytPDFReal (Real.pi / 4) x = rayleighPDFReal (1 / √2) x := by
  rw [hoytPDFReal_pi_div_four, rayleighPDFReal_def]
  have hs_pos : (0 : ℝ) < 1 / √2 := by positivity
  simp only [hs_pos, true_and]
  split_ifs with hx
  · have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    rw [hsq]; ring_nf
  · rfl

/-- At `φ = π / 4`, the scaled Hoyt law `(hoytMeasure (π / 4)).map (r ↦ √2 * σ * r)` coincides
with `rayleighMeasure σ` (`q = 1` recovery of Rayleigh). -/
theorem hoytMeasure_pi_div_four_map_eq_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    (hoytMeasure (Real.pi / 4)).map (fun r ↦ √2 * σ * r) = rayleighMeasure σ := by
  have hsin : Real.sin (2 * (Real.pi / 4)) ≠ 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact one_ne_zero
  have h_base : hoytMeasure (Real.pi / 4) = rayleighMeasure (1 / √2) := by
    rw [hoytMeasure_eq_withDensity hsin, rayleighMeasure_def]
    congr 1; ext x
    rw [hoytPDF_eq_ofReal, rayleighPDF_eq_ofReal, hoytPDFReal_pi_div_four_eq_rayleighPDFReal]
  rw [h_base, rayleighMeasure_map_const_mul (by positivity : 0 < √2 * σ) (1 / √2)]
  congr 1; field_simp

/-- When `anisotropyRatio σ_x σ_y = 1`, the scaled Hoyt radial law reduces exactly to
`rayleighMeasure σ_x` (with `equivIsotropicScale σ_x σ_y = σ_x`). -/
theorem hasLaw_anisotropicRadial_eq_rayleigh_of_anisotropyRatio_one {σ_x σ_y : ℝ}
    (hx : 0 < σ_x) (hq : anisotropyRatio σ_x σ_y = 1) :
    (hoytMeasure (Real.arctan (σ_y / σ_x))).map (fun r ↦ √(σ_x ^ 2 + σ_y ^ 2) * r) =
        rayleighMeasure σ_x ∧
      equivIsotropicScale σ_x σ_y = σ_x := by
  have heq : σ_x = σ_y := (anisotropyRatio_eq_one_iff hx).mp hq
  subst heq
  refine ⟨?_, equivIsotropicScale_self hx.le⟩
  rw [div_self hx.ne', Real.arctan_one]
  have hrad : √(σ_x ^ 2 + σ_x ^ 2) = √2 * σ_x := by
    rw [← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq hx.le]
  simpa [hrad] using hoytMeasure_pi_div_four_map_eq_rayleighMeasure hx

/-- Rician `K`-factor `K = μ_b ^ 2 / (2 * σ ^ 2)` for residual boresight bias `μ_b`. -/
def ricianKFactor (μ_b σ : ℝ) : ℝ :=
  μ_b ^ 2 / (2 * σ ^ 2)

theorem ricianKFactor_def (μ_b σ : ℝ) :
    ricianKFactor μ_b σ = μ_b ^ 2 / (2 * σ ^ 2) := by rfl

theorem ricianKFactor_eq_zero_iff {μ_b σ : ℝ} (hσ : σ ≠ 0) :
    ricianKFactor μ_b σ = 0 ↔ μ_b = 0 := by
  rw [ricianKFactor_def, div_eq_zero_iff]
  simp [hσ]

/-- Relation between normalized noncentrality `δ = μ_b / σ` and Rician `K`-factor:
`δ ^ 2 / 2 = ricianKFactor μ_b σ`. -/
theorem ricianNoncentrality_sq_div_two {μ_b σ : ℝ} (hμ : 0 ≤ μ_b) (hσ : 0 < σ) :
    ((Real.toNNReal μ_b / Real.toNNReal σ : NNReal) : ℝ) ^ 2 / 2 = ricianKFactor μ_b σ := by
  simp only [NNReal.coe_div, Real.coe_toNNReal _ hμ, Real.coe_toNNReal _ hσ.le, ricianKFactor_def]
  ring

/-- When orthogonal jitter components have residual means `μ₁, μ₂` and equal variance `σ^2`,
the normalized squared radial misalignment `(X₁ / σ)^2 + (X₂ / σ)^2` follows a noncentral
chi-squared distribution with `2` degrees of freedom and noncentrality
`λ = (μ₁ / σ)^2 + (μ₂ / σ)^2`. -/
theorem hasLaw_noncentralRadialSq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {μ₁ μ₂ σ : ℝ} (hσ : 0 < σ) (hX : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P)
    (hX₂ : HasLaw X₂ (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦ (X₁ ω / σ) ^ 2 + (X₂ ω / σ) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 2
        (NNReal.mk ((μ₁ / σ) ^ 2 + (μ₂ / σ) ^ 2) (add_nonneg (sq_nonneg _) (sq_nonneg _)))) P := by
  have hv_pos : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have hv_div : NNReal.mk (σ ^ 2) (sq_nonneg σ) / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 :=
    div_self hv_pos
  have hX₁' : HasLaw (fun ω ↦ X₁ ω / σ) (gaussianReal (μ₁ / σ) 1) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x / σ).aemeasurable).fun_comp hX₁
    rwa [gaussianReal_map_div_const, hv_div] at h1
  have hX₂' : HasLaw (fun ω ↦ X₂ ω / σ) (gaussianReal (μ₂ / σ) 1) P := by
    have h2 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x / σ).aemeasurable).fun_comp hX₂
    rwa [gaussianReal_map_div_const, hv_div] at h2
  have hsq₁ : HasLaw (fun ω ↦ (X₁ ω / σ) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1
        (NNReal.mk ((μ₁ / σ) ^ 2) (sq_nonneg _))) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).fun_comp hX₁'
    rw [TauCeti.Probability.gaussianReal_map_sq_noncentral] at h1
    have hnn : ‖μ₁ / σ‖₊ ^ 2 = NNReal.mk ((μ₁ / σ) ^ 2) (sq_nonneg _) := by
      ext; simp [coe_nnNorm, ← abs_div, sq_abs]
    rwa [hnn] at h1
  have hsq₂ : HasLaw (fun ω ↦ (X₂ ω / σ) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1
        (NNReal.mk ((μ₂ / σ) ^ 2) (sq_nonneg _))) P := by
    have h2 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).fun_comp hX₂'
    rw [TauCeti.Probability.gaussianReal_map_sq_noncentral] at h2
    have hnn : ‖μ₂ / σ‖₊ ^ 2 = NNReal.mk ((μ₂ / σ) ^ 2) (sq_nonneg _) := by
      ext; simp [coe_nnNorm, ← abs_div, sq_abs]
    rwa [hnn] at h2
  have hsq_indep : IndepFun (fun ω ↦ (X₁ ω / σ) ^ 2) (fun ω ↦ (X₂ ω / σ) ^ 2) P :=
    hX.comp (measurable_id.div_const σ |>.pow_const 2)
      (measurable_id.div_const σ |>.pow_const 2)
  have hadd := hsq_indep.hasLaw_add_noncentralChiSquaredMeasure hsq₁ hsq₂ zero_le_one zero_le_one
  have hsum_nn :
      NNReal.mk ((μ₁ / σ) ^ 2) (sq_nonneg _) + NNReal.mk ((μ₂ / σ) ^ 2) (sq_nonneg _) =
        NNReal.mk ((μ₁ / σ) ^ 2 + (μ₂ / σ) ^ 2) (add_nonneg (sq_nonneg _) (sq_nonneg _)) := by
    ext; rfl
  rw [one_add_one_eq_two, hsum_nn] at hadd
  exact hadd

/-- Rician radial pointing-error law (`Section II-F.2`): for independent `X₁ ~ N(μ₁, σ^2)` and
`X₂ ~ N(μ₂, σ^2)` with bias magnitude `μ_b = √(μ₁ ^ 2 + μ₂ ^ 2)`, the radial misalignment
`√(X₁ ^ 2 + X₂ ^ 2)` follows `TauCeti.Probability.noncentralChiMeasure 2 (μ_b / σ) σ`. -/
theorem hasLaw_ricianRadial {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {μ₁ μ₂ σ : ℝ} (hσ : 0 < σ) (hX : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P)
    (hX₂ : HasLaw X₂ (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦ √(X₁ ω ^ 2 + X₂ ω ^ 2))
      (TauCeti.Probability.noncentralChiMeasure 2
        (Real.toNNReal √(μ₁ ^ 2 + μ₂ ^ 2) / Real.toNNReal σ) σ) P := by
  let δ : NNReal := Real.toNNReal √(μ₁ ^ 2 + μ₂ ^ 2) / Real.toNNReal σ
  have hδ_sq : δ ^ 2 =
      NNReal.mk ((μ₁ / σ) ^ 2 + (μ₂ / σ) ^ 2) (add_nonneg (sq_nonneg _) (sq_nonneg _)) := by
    ext
    simp only [δ, NNReal.coe_pow, NNReal.coe_div,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal _ hσ.le, NNReal.coe_mk]
    rw [div_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    ring
  have hsq := hasLaw_noncentralRadialSq hσ hX hX₁ hX₂
  rw [← hδ_sq] at hsq
  have hchi := TauCeti.Probability.hasLaw_noncentralChiMeasure_of_hasLaw_noncentralChiSquaredMeasure
    hσ hsq
  refine hchi.congr (ae_of_all _ fun ω ↦ ?_)
  have hpow : σ ^ 2 * ((X₁ ω / σ) ^ 2 + (X₂ ω / σ) ^ 2) = X₁ ω ^ 2 + X₂ ω ^ 2 := by
    field_simp [hσ.ne']
  calc √(X₁ ω ^ 2 + X₂ ω ^ 2)
      = √(σ ^ 2 * ((X₁ ω / σ) ^ 2 + (X₂ ω / σ) ^ 2)) := by rw [hpow]
    _ = √(σ ^ 2) * √((X₁ ω / σ) ^ 2 + (X₂ ω / σ) ^ 2) := Real.sqrt_mul (sq_nonneg σ) _
    _ = σ * √((X₁ ω / σ) ^ 2 + (X₂ ω / σ) ^ 2) := by rw [Real.sqrt_sq hσ.le]

/-- Explicit Rice Bessel-`I₀` density of `noncentralChiMeasure 2 (μ_b / σ) σ` for `θ > 0`. -/
theorem ricianPDFReal_eq_besselI {μ_b σ θ : ℝ} (hμ : 0 ≤ μ_b) (hσ : 0 < σ) (hθ : 0 < θ) :
    TauCeti.Probability.noncentralChiPDFReal 2 (Real.toNNReal μ_b / Real.toNNReal σ) σ θ =
      θ / σ ^ 2 * Real.exp (-(θ ^ 2 + μ_b ^ 2) / (2 * σ ^ 2)) *
        Real.besselI 0 (θ * μ_b / σ ^ 2) := by
  have h := TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI
    (Real.toNNReal μ_b) hσ hθ
  simpa [Real.coe_toNNReal μ_b hμ] using h

/-- At `K = 0` (`μ_b = 0`), the canonical Rice distribution collapses to `rayleighMeasure σ`. -/
theorem ricianMeasure_zero_eq_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    TauCeti.Probability.noncentralChiMeasure 2 0 σ = rayleighMeasure σ := by
  rw [TauCeti.Probability.noncentralChiMeasure_zero_noncentrality, rayleighMeasure_eq_chiMeasure hσ]

/-- At `K = 0` (`μ_b = 0`), the Rice PDF reduces identically to `rayleighPDFReal σ`. -/
theorem ricianPDFReal_zero_eq_rayleighPDFReal (σ θ : ℝ) :
    TauCeti.Probability.noncentralChiPDFReal 2 0 σ θ = rayleighPDFReal σ θ := by
  rw [TauCeti.Probability.noncentralChiPDFReal_zero_noncentrality, rayleighPDFReal_eq_chiPDFReal]

/-- Deterministic-bias degraded peak channel gain `G_peak' = G_peak * exp (-G_p * μ_b ^ 2)`. -/
def biasDegradedPeakGain (G_peak G_p μ_b : ℝ) : ℝ :=
  G_peak * Real.exp (-G_p * μ_b ^ 2)

theorem biasDegradedPeakGain_def (G_peak G_p μ_b : ℝ) :
    biasDegradedPeakGain G_peak G_p μ_b = G_peak * Real.exp (-G_p * μ_b ^ 2) := by rfl

theorem biasDegradedPeakGain_zero (G_peak G_p : ℝ) :
    biasDegradedPeakGain G_peak G_p 0 = G_peak := by
  simp [biasDegradedPeakGain_def]

/-- Bias absorption identity: deterministic boresight attenuation `exp (-G_p * μ_b ^ 2)` merges
into the degraded peak gain `G_peak' = biasDegradedPeakGain G_peak G_p μ_b` in `instChannelGain`. -/
theorem biasDegradedPeakGain_instChannelGain (G_peak G_p μ_b L_tx L_rx : ℝ) :
    instChannelGain G_peak (Real.exp (-G_p * μ_b ^ 2) * L_tx) L_rx =
      instChannelGain (biasDegradedPeakGain G_peak G_p μ_b) L_tx L_rx := by
  rw [instChannelGain_def, instChannelGain_def, biasDegradedPeakGain_def]
  ring

end

end

end Papers.arxiv_2609_17431
