module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang,
"Capacity of Uniform Noise Channels Under Average Input Power Constraints",
arXiv:2607.14352 (v1), https://arxiv.org/abs/2607.14352.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.HeatFlow
public import PaperLib.Probability.Cdf.Basic
public import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import TauCeti.Probability.Distributions.DiscreteGaussian.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Definitions and Foundational Lemmas for Uniform Noise Channels Under Average Power Constraints

This module formalizes the foundational objects and elementary identities for the additive uniform
noise channel $Y = X + Z_v$ with $Z_v \sim \mathrm{Unif}([-v, v))$ under an average input power
constraint $\mathbb{E}[X^2] \le u$:

1. **Uniform noise density on $[-v, v)$ and channel output density formula**:
   the density `uniformNoisePDF` of $Z_v \sim \mathrm{Unif}([-v, v))$, its almost-everywhere
   identification with `TauCeti.Probability.uniformPDFReal (-v) v` and measure bridge to
   `TauCeti.Probability.uniformMeasure (-v) v`, its probability density structure, second moment
   $v^2 / 3$, differential entropy $\log(2v)$, and the finite-difference output density operator
   `channelOutputPDFOfCDF`.
2. **Lattice periodization $\mathsf{P}_{\Lambda_v}$ and modulo-$2v\mathbb{Z}$ decomposition**:
   the periodization operator `latticePeriodize` over $\Lambda_v = 2v\mathbb{Z}$, the integer
   quotient `periodicQuotient`, and the canonical residue `periodicResidue` ($[y]_v \in [-v, v)$),
   together with existence and uniqueness of the decomposition $y = s + 2kv$ with
   $(s, k) \in [-v, v) \times \mathbb{Z}$.
3. **Gaussian lattice series $\Theta_{\lambda, v}$, $\Omega_{\lambda, v}$, discrete Gaussian PMF
   $p_{k, \lambda}(s)$, and second-moment function $Q_v(\lambda)$**:
   `uniformChannelTheta`, `uniformChannelOmega`, `uniformChannelLatticePMF`, and `uniformChannelQ`,
   together with their exact bridges to `Real.gaussianLatticeSum` and
   `TauCeti.Probability.discreteGaussianWeightReal`, summability of polynomially weighted terms,
   positivity, $2v$-periodicity, evenness, and smoothness.
4. **Capacity-achieving output density $g_{\lambda, v}$, input CDF $F_\lambda$, input density $f_X$,
   and channel capacity $C(u, v)$**:
   `optimalOutputPDF`, `optimalInputCDF`, `optimalInputPDF`, and `uniformChannelCapacity`.

## Main declarations

- `Papers.«arxiv-2607.14352».uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».uniformNoisePDF_ae_eq_uniformPDFReal`,
  `Papers.«arxiv-2607.14352».withDensity_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».isProbabilityDensity_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».hasFiniteSecondMoment_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».shannonDiffEntropy_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF`.
- `Papers.«arxiv-2607.14352».latticePeriodize`, `Papers.«arxiv-2607.14352».periodicQuotient`,
  `Papers.«arxiv-2607.14352».periodicResidue`,
  `Papers.«arxiv-2607.14352».periodicResidue_mem_Ico`,
  `Papers.«arxiv-2607.14352».eq_periodicResidue_and_periodicQuotient_of_mem_Ico`,
  `Papers.«arxiv-2607.14352».existsUnique_mem_Ico_add_two_mul`,
  `Papers.«arxiv-2607.14352».existsUnique_sub_eq_add_two_mul`.
- `Papers.«arxiv-2607.14352».uniformChannelTheta`, `Papers.«arxiv-2607.14352».uniformChannelOmega`,
  `Papers.«arxiv-2607.14352».uniformChannelLatticePMF`,
  `Papers.«arxiv-2607.14352».uniformChannelQ`,
  `Papers.«arxiv-2607.14352».uniformChannelTheta_eq_gaussianLatticeSum`,
  `Papers.«arxiv-2607.14352».uniformChannelLatticePMF_eq_discreteGaussianWeightReal`,
  `Papers.«arxiv-2607.14352».hasSum_uniformChannelLatticePMF`,
  `Papers.«arxiv-2607.14352».contDiff_uniformChannelTheta_right`.
- `Papers.«arxiv-2607.14352».optimalOutputPDF`, `Papers.«arxiv-2607.14352».optimalInputCDF`,
  `Papers.«arxiv-2607.14352».optimalInputPDF`, `Papers.«arxiv-2607.14352».uniformChannelCapacity`.

## Source correspondence

- `main.tex`, `\label{eqn:channel}` and `\label{eqn:cap}`:
  `uniformNoisePDF`, `uniformChannelCapacity`.
- `main.tex`, `\label{lem:Y}` and `\label{eqn:fY}`:
  `channelOutputPDFOfCDF`, `latticePeriodize`, `periodicQuotient`, `periodicResidue`,
  `densitySecondMoment_uniformNoisePDF`, `shannonDiffEntropy_uniformNoisePDF`.
- `main.tex`, `\label{eqn:Theta}`, `\label{eqn:Q}`, `\label{eqn:pk}`,
  and `\label{eqn:QQ}`:
  `uniformChannelTheta`, `uniformChannelOmega`, `uniformChannelLatticePMF`, `uniformChannelQ`.
- `main.tex`, `\label{eqn:g}`, `\label{eqn:Flambda}`, and
  `\label{eqn:fX}`:
  `optimalOutputPDF`, `optimalInputCDF`, `optimalInputPDF`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Uniform Noise Density on `[-v, v)` and Channel Output Helper -/

section UniformNoise

/-- Probability density function of the uniform noise $Z_v \sim \mathrm{Unif}([-v, v))$, taking the
value $(2v)^{-1}$ on $[-v, v)$ and $0$ outside. -/
noncomputable def uniformNoisePDF (v z : ℝ) : ℝ :=
  if z ∈ Set.Ico (-v) v then (2 * v)⁻¹ else 0

/-- Structural unfolding of `Papers.«arxiv-2607.14352».uniformNoisePDF`. -/
theorem uniformNoisePDF_def (v z : ℝ) :
    uniformNoisePDF v z = if z ∈ Set.Ico (-v) v then (2 * v)⁻¹ else 0 := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».uniformNoisePDF`. -/
@[simp, grind =]
theorem uniformNoisePDF_apply (v z : ℝ) :
    uniformNoisePDF v z = if z ∈ Set.Ico (-v) v then (2 * v)⁻¹ else 0 := by rfl

/-- On $[-v, v)$, `uniformNoisePDF v` takes the value $(2v)^{-1}$. -/
theorem uniformNoisePDF_of_mem {v z : ℝ} (hz : z ∈ Set.Ico (-v) v) :
    uniformNoisePDF v z = (2 * v)⁻¹ := by
  simp [hz]

/-- Outside $[-v, v)$, `uniformNoisePDF v` vanishes. -/
theorem uniformNoisePDF_of_notMem {v z : ℝ} (hz : z ∉ Set.Ico (-v) v) :
    uniformNoisePDF v z = 0 := by
  simp [hz]

/-- Rewrite of `uniformNoisePDF v` as the indicator of `Set.Ico (-v) v` with constant value
`(2 * v)⁻¹`. -/
theorem uniformNoisePDF_eq_indicator (v : ℝ) :
    uniformNoisePDF v = (Set.Ico (-v) v).indicator (fun _ ↦ (2 * v)⁻¹) := by
  ext z
  simp [Set.indicator_apply]

/-- Measurability of `uniformNoisePDF v`. -/
theorem measurable_uniformNoisePDF (v : ℝ) : Measurable (uniformNoisePDF v) := by
  rw [uniformNoisePDF_eq_indicator]
  exact measurable_const.indicator measurableSet_Ico

/-- For $v \ge 0$, `uniformNoisePDF v` is everywhere nonnegative. -/
theorem uniformNoisePDF_nonneg {v : ℝ} (hv : 0 ≤ v) (z : ℝ) : 0 ≤ uniformNoisePDF v z := by
  rw [uniformNoisePDF_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Symmetry of `uniformNoisePDF v` on the open interval $(-v, v)$. -/
theorem uniformNoisePDF_neg_eq_of_mem_Ioo {v z : ℝ} (hz : z ∈ Set.Ioo (-v) v) :
    uniformNoisePDF v (-z) = uniformNoisePDF v z := by
  have hz1 : z ∈ Set.Ico (-v) v := ⟨hz.1.le, hz.2⟩
  have hz2 : -z ∈ Set.Ico (-v) v := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [uniformNoisePDF_of_mem hz1, uniformNoisePDF_of_mem hz2]

/-- `uniformNoisePDF v` agrees almost everywhere with `TauCeti.Probability.uniformPDFReal (-v) v`
with respect to Lebesgue measure. -/
theorem uniformNoisePDF_ae_eq_uniformPDFReal (v : ℝ) :
    uniformNoisePDF v =ᵐ[volume] TauCeti.Probability.uniformPDFReal (-v) v := by
  have hae (a : ℝ) : ∀ᵐ z : ℝ ∂volume, z ≠ a :=
    compl_mem_ae_iff.mpr (measure_singleton a)
  filter_upwards [hae (-v), hae v] with z hz1 hz2
  have hmem : z ∈ Set.Ico (-v) v ↔ z ∈ Set.Ioc (-v) v := by
    simp only [Set.mem_Ico, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hz1), h2.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.le, lt_of_le_of_ne h2 hz2⟩⟩
  have h2v : v - -v = 2 * v := by ring
  by_cases hz : z ∈ Set.Ico (-v) v
  · rw [uniformNoisePDF_of_mem hz, TauCeti.Probability.uniformPDFReal_of_mem (hmem.mp hz), h2v]
  · rw [uniformNoisePDF_of_notMem hz,
      TauCeti.Probability.uniformPDFReal_of_notMem (hmem.not.mp hz)]

/-- The Lebesgue measure weighted by `uniformNoisePDF v` coincides with
`TauCeti.Probability.uniformMeasure (-v) v`. -/
theorem withDensity_uniformNoisePDF (v : ℝ) :
    volume.withDensity (fun z ↦ ENNReal.ofReal (uniformNoisePDF v z)) =
      TauCeti.Probability.uniformMeasure (-v) v := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [uniformNoisePDF_ae_eq_uniformPDFReal v] with z hz
  rw [hz, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]

/-- Integrability of `uniformNoisePDF v` with respect to Lebesgue measure for every
$v \in \mathbb{R}$. -/
theorem integrable_uniformNoisePDF (v : ℝ) : Integrable (uniformNoisePDF v) volume := by
  rw [uniformNoisePDF_eq_indicator]
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico

/-- Total Lebesgue integral $\int \mathrm{uniformNoisePDF}_v(z)\,dz = 1$ for $v > 0$. -/
theorem integral_uniformNoisePDF {v : ℝ} (hv : 0 < v) : ∫ z, uniformNoisePDF v z = 1 := by
  rw [uniformNoisePDF_eq_indicator, integral_indicator measurableSet_Ico, setIntegral_const,
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    show v - -v = 2 * v by ring, mul_inv_cancel₀ (by positivity)]

/-- For $v > 0$, `uniformNoisePDF v` is a Lebesgue probability density on $\mathbb{R}$. -/
theorem isProbabilityDensity_uniformNoisePDF {v : ℝ} (hv : 0 < v) :
    IsProbabilityDensity (uniformNoisePDF v) :=
  ⟨uniformNoisePDF_nonneg hv.le, integrable_uniformNoisePDF v, integral_uniformNoisePDF hv⟩

/-- For $v > 0$, `uniformNoisePDF v` has a finite second moment. -/
theorem hasFiniteSecondMoment_uniformNoisePDF {v : ℝ} (hv : 0 < v) :
    HasFiniteSecondMoment (uniformNoisePDF v) := by
  refine ⟨isProbabilityDensity_uniformNoisePDF hv, ?_⟩
  have hrew : (fun z : ℝ ↦ ‖z‖ ^ 2 * uniformNoisePDF v z) =
      (Set.Ico (-v) v).indicator (fun z : ℝ ↦ z ^ 2 * (2 * v)⁻¹) := by
    ext z
    simp [Set.indicator_apply]
  rw [hrew]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ico
  exact ((continuous_pow 2).mul continuous_const).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

/-- The second moment of `uniformNoisePDF v` for $v > 0$ equals $v^2 / 3$. -/
theorem densitySecondMoment_uniformNoisePDF {v : ℝ} (hv : 0 < v) :
    densitySecondMoment (uniformNoisePDF v) = v ^ 2 / 3 := by
  rw [densitySecondMoment_def]
  have hrew : (fun z : ℝ ↦ ‖z‖ ^ 2 * uniformNoisePDF v z) =
      (Set.Ico (-v) v).indicator (fun z : ℝ ↦ z ^ 2 * (2 * v)⁻¹) := by
    ext z
    simp [Set.indicator_apply]
  rw [hrew, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -v ≤ v),
    intervalIntegral.integral_mul_const, integral_pow]
  field_simp [hv.ne']
  ring

/-- Integrability of $z \mapsto f_{Z_v}(z) \log f_{Z_v}(z)$ over $\mathbb{R}$ for every
$v \in \mathbb{R}$. -/
theorem integrable_mul_log_uniformNoisePDF (v : ℝ) :
    Integrable (fun z ↦ uniformNoisePDF v z * Real.log (uniformNoisePDF v z)) volume := by
  have hrew : (fun z ↦ uniformNoisePDF v z * Real.log (uniformNoisePDF v z)) =
      (Set.Ico (-v) v).indicator (fun _ ↦ (2 * v)⁻¹ * Real.log ((2 * v)⁻¹)) := by
    ext z
    by_cases hz : z ∈ Set.Ico (-v) v
    · simp [hz]
    · simp [hz]
  rw [hrew]
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico

/-- The Shannon differential entropy of `uniformNoisePDF v` for $v > 0$ is $\log(2v)$. -/
theorem shannonDiffEntropy_uniformNoisePDF {v : ℝ} (hv : 0 < v) :
    shannonDiffEntropy (uniformNoisePDF v) = Real.log (2 * v) := by
  rw [shannonDiffEntropy_def]
  have hrew : (fun z ↦ uniformNoisePDF v z * Real.log (uniformNoisePDF v z)) =
      (Set.Ico (-v) v).indicator (fun _ ↦ (2 * v)⁻¹ * Real.log ((2 * v)⁻¹)) := by
    ext z
    by_cases hz : z ∈ Set.Ico (-v) v
    · simp [hz]
    · simp [hz]
  rw [hrew, integral_indicator measurableSet_Ico, setIntegral_const, Measure.real,
    Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    show v - -v = 2 * v by ring, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    Real.log_inv, neg_neg]

/-- Output density formula $(2v)^{-1} (F(y + v) - F(y - v))$ for an input distribution with
cumulative distribution function $F$ transmitted across the additive uniform noise channel on
$[-v, v)$. -/
noncomputable def channelOutputPDFOfCDF (v : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * v)⁻¹ * (F (y + v) - F (y - v))

/-- Structural unfolding of `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF`. -/
theorem channelOutputPDFOfCDF_def (v : ℝ) (F : ℝ → ℝ) (y : ℝ) :
    channelOutputPDFOfCDF v F y = (2 * v)⁻¹ * (F (y + v) - F (y - v)) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF`. -/
@[simp, grind =]
theorem channelOutputPDFOfCDF_apply (v : ℝ) (F : ℝ → ℝ) (y : ℝ) :
    channelOutputPDFOfCDF v F y = (2 * v)⁻¹ * (F (y + v) - F (y - v)) := by rfl

end UniformNoise

/-! ### 2. Lattice Periodization $\mathsf{P}_{\Lambda_v}$ and Residue $[y]_v \in [-v, v)$ -/

section LatticePeriodization

/-- Periodization $\mathsf{P}_{\Lambda_v} f(s) = \sum_{k \in \mathbb{Z}} f(s + 2kv)$ of a real
function $f$ with respect to the scaled integer lattice $\Lambda_v = 2v\mathbb{Z}$. -/
noncomputable def latticePeriodize (v : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℤ, f (s + 2 * (k : ℝ) * v)

/-- Structural unfolding of `Papers.«arxiv-2607.14352».latticePeriodize`. -/
theorem latticePeriodize_def (v : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    latticePeriodize v f s = ∑' k : ℤ, f (s + 2 * (k : ℝ) * v) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».latticePeriodize`. -/
@[simp, grind =]
theorem latticePeriodize_apply (v : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    latticePeriodize v f s = ∑' k : ℤ, f (s + 2 * (k : ℝ) * v) := by rfl

/-- Lattice invariance of `latticePeriodize v f` under translation by $2mv$ for
$m \in \mathbb{Z}$. -/
theorem latticePeriodize_add_two_mul (v : ℝ) (f : ℝ → ℝ) (s : ℝ) (m : ℤ) :
    latticePeriodize v f (s + 2 * (m : ℝ) * v) = latticePeriodize v f s := by
  rw [latticePeriodize_def]
  conv_rhs => rw [latticePeriodize_def, ← (Equiv.addRight m).tsum_eq]
  congr 1
  funext k
  simp only [Equiv.coe_addRight, Int.cast_add]
  ring_nf

/-- Integer lattice quotient $K = \lfloor (y + v) / (2v) \rfloor$ associated with
modulo-$2v\mathbb{Z}$ reduction into $[-v, v)$. -/
noncomputable def periodicQuotient (v y : ℝ) : ℤ :=
  ⌊(y + v) / (2 * v)⌋

/-- Structural unfolding of `Papers.«arxiv-2607.14352».periodicQuotient`. -/
theorem periodicQuotient_def (v y : ℝ) :
    periodicQuotient v y = ⌊(y + v) / (2 * v)⌋ := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».periodicQuotient`. -/
theorem periodicQuotient_apply (v y : ℝ) :
    periodicQuotient v y = ⌊(y + v) / (2 * v)⌋ := by rfl

/-- Canonical residue $[y]_v = y - 2 \lfloor (y + v) / (2v) \rfloor v \in [-v, v)$ of
$y \in \mathbb{R}$ modulo the lattice $\Lambda_v = 2v\mathbb{Z}$. -/
noncomputable def periodicResidue (v y : ℝ) : ℝ :=
  y - 2 * (periodicQuotient v y : ℝ) * v

/-- Structural unfolding of `Papers.«arxiv-2607.14352».periodicResidue`. -/
theorem periodicResidue_def (v y : ℝ) :
    periodicResidue v y = y - 2 * (periodicQuotient v y : ℝ) * v := by rfl

/-- Reconstruction identity $[y]_v + 2 K v = y$ for any $v, y \in \mathbb{R}$. -/
theorem periodicResidue_add_two_mul_quotient (v y : ℝ) :
    periodicResidue v y + 2 * (periodicQuotient v y : ℝ) * v = y := by
  rw [periodicResidue_def]
  ring

/-- For $v > 0$, the modulo-$2v\mathbb{Z}$ residue $[y]_v$ lies in $[-v, v)$. -/
theorem periodicResidue_mem_Ico {v : ℝ} (hv : 0 < v) (y : ℝ) :
    periodicResidue v y ∈ Set.Ico (-v) v := by
  have h2v : 0 < 2 * v := by positivity
  have hle : (periodicQuotient v y : ℝ) * (2 * v) ≤ y + v :=
    (le_div_iff₀ h2v).mp (Int.floor_le ((y + v) / (2 * v)))
  have hlt : y + v < ((periodicQuotient v y : ℝ) + 1) * (2 * v) :=
    (div_lt_iff₀ h2v).mp (Int.lt_floor_add_one ((y + v) / (2 * v)))
  rw [periodicResidue_def, Set.mem_Ico]
  constructor <;> linarith

/-- For $v > 0$, the modulo-$2v\mathbb{Z}$ residue satisfies $|[y]_v| \le v$. -/
theorem periodicResidue_abs_le {v : ℝ} (hv : 0 < v) (y : ℝ) :
    |periodicResidue v y| ≤ v := by
  have hm := periodicResidue_mem_Ico hv y
  exact abs_le.mpr ⟨hm.1, hm.2.le⟩

/-- If $s \in [-v, v)$ and $y = s + 2kv$ with $v > 0$ and $k \in \mathbb{Z}$, then $[y]_v = s$ and
the integer quotient equals $k$. -/
theorem eq_periodicResidue_and_periodicQuotient_of_mem_Ico {v y s : ℝ} {k : ℤ} (hv : 0 < v)
    (hs : s ∈ Set.Ico (-v) v) (hy : y = s + 2 * (k : ℝ) * v) :
    periodicResidue v y = s ∧ periodicQuotient v y = k := by
  have h2v : 0 < 2 * v := by positivity
  have hq : periodicQuotient v y = k := by
    rw [periodicQuotient_def, hy,
      show (s + 2 * (k : ℝ) * v + v) / (2 * v) = (s + v) / (2 * v) + (k : ℝ) by
        field_simp [h2v.ne']; ring,
      Int.floor_add_intCast]
    have h0 : 0 ≤ (s + v) / (2 * v) := div_nonneg (by linarith [hs.1]) h2v.le
    have h1 : (s + v) / (2 * v) < 1 := (div_lt_one h2v).mpr (by linarith [hs.2])
    have hf : ⌊(s + v) / (2 * v)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    omega
  refine ⟨?_, hq⟩
  rw [periodicResidue_def, hq, hy]
  ring

/-- For $v > 0$ and $y \in \mathbb{R}$, there exists a unique pair
$(s, k) \in [-v, v) \times \mathbb{Z}$ such that $y = s + 2kv$. -/
theorem existsUnique_mem_Ico_add_two_mul {v : ℝ} (hv : 0 < v) (y : ℝ) :
    ∃! p : ℝ × ℤ, p.1 ∈ Set.Ico (-v) v ∧ y = p.1 + 2 * (p.2 : ℝ) * v := by
  refine ⟨(periodicResidue v y, periodicQuotient v y),
    ⟨periodicResidue_mem_Ico hv y, (periodicResidue_add_two_mul_quotient v y).symm⟩, ?_⟩
  rintro ⟨s, k⟩ ⟨hs, hy⟩
  obtain ⟨hrs, hqk⟩ := eq_periodicResidue_and_periodicQuotient_of_mem_Ico hv hs hy
  exact Prod.ext hrs.symm hqk.symm

/-- For $v > 0$ and $x \in \mathbb{R}$, there exists a unique pair
$(s, K) \in [-v, v) \times \mathbb{Z}$ such that $x - v = s + 2Kv$. -/
theorem existsUnique_sub_eq_add_two_mul {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∃! p : ℝ × ℤ, p.1 ∈ Set.Ico (-v) v ∧ x - v = p.1 + 2 * (p.2 : ℝ) * v :=
  existsUnique_mem_Ico_add_two_mul hv (x - v)

/-- The shifted quotient `periodicQuotient v (x - v)` simplifies to $\lfloor x / (2v) \rfloor$. -/
theorem periodicQuotient_sub_self {v : ℝ} (hv : 0 < v) (x : ℝ) :
    periodicQuotient v (x - v) = ⌊x / (2 * v)⌋ := by
  have h := (eq_periodicResidue_and_periodicQuotient_of_mem_Ico hv
    (periodicResidue_mem_Ico hv (x - v))
    (periodicResidue_add_two_mul_quotient v (x - v)).symm).2
  conv_rhs at h => rw [periodicQuotient_def, sub_add_cancel]
  exact h

/-- On $[-v, v)$, the residue operator `periodicResidue v` is the identity. -/
@[simp, grind =]
theorem periodicResidue_of_mem_Ico {v s : ℝ} (hv : 0 < v) (hs : s ∈ Set.Ico (-v) v) :
    periodicResidue v s = s :=
  (eq_periodicResidue_and_periodicQuotient_of_mem_Ico (k := 0) hv hs (by simp)).1

/-- On $[-v, v)$, the quotient operator `periodicQuotient v` vanishes. -/
@[simp, grind =]
theorem periodicQuotient_of_mem_Ico {v s : ℝ} (hv : 0 < v) (hs : s ∈ Set.Ico (-v) v) :
    periodicQuotient v s = 0 :=
  (eq_periodicResidue_and_periodicQuotient_of_mem_Ico (k := 0) hv hs (by simp)).2

/-- Periodicity of `periodicResidue v` under translation by $2kv$ ($k \in \mathbb{Z}$, $v > 0$). -/
@[simp, grind =]
theorem periodicResidue_add_two_mul {v : ℝ} (hv : 0 < v) (y : ℝ) (k : ℤ) :
    periodicResidue v (y + 2 * (k : ℝ) * v) = periodicResidue v y := by
  refine (eq_periodicResidue_and_periodicQuotient_of_mem_Ico
    (k := periodicQuotient v y + k) hv (periodicResidue_mem_Ico hv y) ?_).1
  have h := periodicResidue_add_two_mul_quotient v y
  push_cast
  linarith

/-- Equivariance of `periodicQuotient v` under translation by $2kv$ ($k \in \mathbb{Z}$,
$v > 0$). -/
@[simp, grind =]
theorem periodicQuotient_add_two_mul {v : ℝ} (hv : 0 < v) (y : ℝ) (k : ℤ) :
    periodicQuotient v (y + 2 * (k : ℝ) * v) = periodicQuotient v y + k := by
  refine (eq_periodicResidue_and_periodicQuotient_of_mem_Ico
    (k := periodicQuotient v y + k) hv (periodicResidue_mem_Ico hv y) ?_).2
  have h := periodicResidue_add_two_mul_quotient v y
  push_cast
  linarith

end LatticePeriodization

/-! ### 3. Gaussian Lattice Series $\Theta_{\lambda, v}$, $\Omega_{\lambda, v}$, PMF, and $Q_v$ -/

section GaussianLatticeSeries

/-- Periodized Gaussian theta series
$\Theta_{\lambda, v}(s) = \sum_{k \in \mathbb{Z}} \exp(-\lambda (s + 2kv)^2)$. -/
noncomputable def uniformChannelTheta (lam v s : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)

/-- Structural unfolding of `Papers.«arxiv-2607.14352».uniformChannelTheta`. -/
theorem uniformChannelTheta_def (lam v s : ℝ) :
    uniformChannelTheta lam v s = ∑' k : ℤ, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».uniformChannelTheta`. -/
theorem uniformChannelTheta_apply (lam v s : ℝ) :
    uniformChannelTheta lam v s = ∑' k : ℤ, Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by rfl

/-- Quadratic-weighted Gaussian lattice series
$\Omega_{\lambda, v}(s) = \sum_{k \in \mathbb{Z}} (s + 2kv)^2 \exp(-\lambda (s + 2kv)^2)$. -/
noncomputable def uniformChannelOmega (lam v s : ℝ) : ℝ :=
  ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 2 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)

/-- Structural unfolding of `Papers.«arxiv-2607.14352».uniformChannelOmega`. -/
theorem uniformChannelOmega_def (lam v s : ℝ) :
    uniformChannelOmega lam v s =
      ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 2 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».uniformChannelOmega`. -/
theorem uniformChannelOmega_apply (lam v s : ℝ) :
    uniformChannelOmega lam v s =
      ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 2 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by rfl

/-- Shifted-lattice discrete Gaussian probability mass function
$p_{k, \lambda}(s) = \exp(-\lambda (s + 2kv)^2) / \Theta_{\lambda, v}(s)$ on $\mathbb{Z}$. -/
noncomputable def uniformChannelLatticePMF (lam v s : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) / uniformChannelTheta lam v s

/-- Structural unfolding of `Papers.«arxiv-2607.14352».uniformChannelLatticePMF`. -/
theorem uniformChannelLatticePMF_def (lam v s : ℝ) (k : ℤ) :
    uniformChannelLatticePMF lam v s k =
      Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) / uniformChannelTheta lam v s := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».uniformChannelLatticePMF`. -/
@[simp, grind =]
theorem uniformChannelLatticePMF_apply (lam v s : ℝ) (k : ℤ) :
    uniformChannelLatticePMF lam v s k =
      Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) / uniformChannelTheta lam v s := by rfl

/-- Average output second-moment function
$Q_v(\lambda) = (2v)^{-1} \int_{(-v, v]}
\frac{\Omega_{\lambda, v}(s)}{\Theta_{\lambda, v}(s)}\,ds$. -/
noncomputable def uniformChannelQ (v lam : ℝ) : ℝ :=
  (2 * v)⁻¹ * ∫ s in Set.Ioc (-v) v, uniformChannelOmega lam v s / uniformChannelTheta lam v s

/-- Structural unfolding of `Papers.«arxiv-2607.14352».uniformChannelQ`. -/
theorem uniformChannelQ_def (v lam : ℝ) :
    uniformChannelQ v lam =
      (2 * v)⁻¹ * ∫ s in Set.Ioc (-v) v,
        uniformChannelOmega lam v s / uniformChannelTheta lam v s := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».uniformChannelQ`. -/
@[simp, grind =]
theorem uniformChannelQ_apply (v lam : ℝ) :
    uniformChannelQ v lam =
      (2 * v)⁻¹ * ∫ s in Set.Ioc (-v) v,
        uniformChannelOmega lam v s / uniformChannelTheta lam v s := by rfl

/-- Exact algebraic bridge between the exponent $-\lambda(s + 2kv)^2$ and the discrete Gaussian
exponent $-(k - c)^2 / (2\sigma^2)$ with center $c = -s / (2v)$ and width
$\sigma = 1 / (2v\sqrt{2\lambda})$. -/
theorem neg_mul_add_two_mul_sq_eq_neg_sub_sq_div {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) (k : ℤ) :
    -lam * (s + 2 * (k : ℝ) * v) ^ 2 =
      -((k : ℝ) - (-s / (2 * v))) ^ 2 / (2 * (1 / (2 * v * Real.sqrt (2 * lam))) ^ 2) := by
  have h2lam : 0 < 2 * lam := by positivity
  have hv_ne : v ≠ 0 := hv.ne'
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h2lam.le]
  field_simp
  ring

/-- Bridge from `uniformChannelTheta` to `Real.gaussianLatticeSum` with center $-s / (2v)$ and
width $1 / (2v\sqrt{2\lambda})$. -/
theorem uniformChannelTheta_eq_gaussianLatticeSum {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    uniformChannelTheta lam v s =
      Real.gaussianLatticeSum (-s / (2 * v)) (1 / (2 * v * Real.sqrt (2 * lam))) := by
  rw [uniformChannelTheta_def, Real.gaussianLatticeSum_def]
  congr 1
  funext k
  rw [neg_mul_add_two_mul_sq_eq_neg_sub_sq_div hlam hv s k]

/-- Symmetric bridge from `uniformChannelTheta` to `Real.gaussianLatticeSum` with center
$s / (2v)$ and width $1 / (2v\sqrt{2\lambda})$. -/
theorem uniformChannelTheta_eq_gaussianLatticeSum' {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    uniformChannelTheta lam v s =
      Real.gaussianLatticeSum (s / (2 * v)) (1 / (2 * v * Real.sqrt (2 * lam))) := by
  rw [uniformChannelTheta_eq_gaussianLatticeSum hlam hv s, neg_div,
    Real.gaussianLatticeSum_neg_left]

/-- For $\lambda > 0$ and $v > 0$, the Gaussian lattice series defining `uniformChannelTheta` is
summable. -/
theorem summable_uniformChannelTheta_term {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) := by
  have hσ : (1 / (2 * v * Real.sqrt (2 * lam)) : ℝ) ≠ 0 := by positivity
  refine (Real.hasSum_gaussianLatticeSum (-s / (2 * v)) hσ).summable.congr fun k ↦ ?_
  rw [neg_mul_add_two_mul_sq_eq_neg_sub_sq_div hlam hv s k]

/-- For $\lambda > 0$, $v > 0$, and any $m \in \mathbb{N}$, the polynomially weighted Gaussian
lattice terms $k \mapsto (s + 2kv)^m \exp(-\lambda(s + 2kv)^2)$ are summable over $\mathbb{Z}$. -/
theorem summable_pow_mul_uniformChannelTheta_term {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) (m : ℕ) :
    Summable (fun k : ℤ ↦
      (s + 2 * (k : ℝ) * v) ^ m * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) := by
  have hσ : (1 / (2 * v * Real.sqrt (2 * lam)) : ℝ) ≠ 0 := by positivity
  have hterm : (fun k : ℤ ↦
      (s + 2 * (k : ℝ) * v) ^ m * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) =
      fun k : ℤ ↦ ∑ i ∈ Finset.range (m + 1),
        ((m.choose i : ℝ) * s ^ (m - i) * (2 * v) ^ i) *
          ((k : ℝ) ^ i * Real.exp (-((k : ℝ) - (-s / (2 * v))) ^ 2 /
            (2 * (1 / (2 * v * Real.sqrt (2 * lam))) ^ 2))) := by
    funext k
    rw [neg_mul_add_two_mul_sq_eq_neg_sub_sq_div hlam hv s k, add_comm s, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm]
  exact summable_sum fun i _ ↦
    (Real.summable_pow_mul_exp_neg_sub_sq i (-s / (2 * v)) hσ).mul_left _

/-- For $\lambda > 0$ and $v > 0$, the quadratic-weighted series defining `uniformChannelOmega` is
summable. -/
theorem summable_uniformChannelOmega_term {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    Summable (fun k : ℤ ↦
      (s + 2 * (k : ℝ) * v) ^ 2 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) :=
  summable_pow_mul_uniformChannelTheta_term hlam hv s 2

/-- Every single lattice term $\exp(-\lambda(s + 2kv)^2)$ is bounded above by
$\Theta_{\lambda, v}(s)$ when $\lambda > 0$ and $v > 0$. -/
theorem exp_neg_mul_sq_le_uniformChannelTheta {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) (k : ℤ) :
    Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) ≤ uniformChannelTheta lam v s :=
  (summable_uniformChannelTheta_term hlam hv s).le_tsum k fun _ _ ↦ (Real.exp_pos _).le

/-- The $k = 0$ term bound $\exp(-\lambda s^2) \le \Theta_{\lambda, v}(s)$ for $\lambda > 0$ and
$v > 0$. -/
theorem exp_neg_mul_sq_le_uniformChannelTheta_zero {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    Real.exp (-lam * s ^ 2) ≤ uniformChannelTheta lam v s := by
  simpa using exp_neg_mul_sq_le_uniformChannelTheta hlam hv s 0

/-- Strict positivity of $\Theta_{\lambda, v}(s)$ for $\lambda > 0$ and $v > 0$. -/
theorem uniformChannelTheta_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    0 < uniformChannelTheta lam v s :=
  (Real.exp_pos (-lam * s ^ 2)).trans_le (exp_neg_mul_sq_le_uniformChannelTheta_zero hlam hv s)

/-- Nonnegativity of $\Theta_{\lambda, v}(s)$ for all $\lambda, v, s \in \mathbb{R}$. -/
theorem uniformChannelTheta_nonneg (lam v s : ℝ) : 0 ≤ uniformChannelTheta lam v s :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- $2v$-periodicity of $\Theta_{\lambda, v}$ under integer shifts $s \mapsto s + 2kv$. -/
theorem uniformChannelTheta_add_two_mul (lam v s : ℝ) (k : ℤ) :
    uniformChannelTheta lam v (s + 2 * (k : ℝ) * v) = uniformChannelTheta lam v s :=
  latticePeriodize_add_two_mul v (fun x ↦ Real.exp (-lam * x ^ 2)) s k

/-- Evaluating $\Theta_{\lambda, v}$ at the canonical residue $[y]_v$ agrees with
$\Theta_{\lambda, v}(y)$. -/
@[simp, grind =]
theorem uniformChannelTheta_periodicResidue (lam v y : ℝ) :
    uniformChannelTheta lam v (periodicResidue v y) = uniformChannelTheta lam v y := by
  conv_rhs => rw [← periodicResidue_add_two_mul_quotient v y]
  exact (uniformChannelTheta_add_two_mul lam v (periodicResidue v y) (periodicQuotient v y)).symm

/-- Even symmetry $\Theta_{\lambda, v}(-s) = \Theta_{\lambda, v}(s)$. -/
theorem uniformChannelTheta_neg (lam v s : ℝ) :
    uniformChannelTheta lam v (-s) = uniformChannelTheta lam v s := by
  rw [uniformChannelTheta_def, uniformChannelTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext k
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring_nf

/-- Nonnegativity of $\Omega_{\lambda, v}(s)$ for all $\lambda, v, s \in \mathbb{R}$. -/
theorem uniformChannelOmega_nonneg (lam v s : ℝ) : 0 ≤ uniformChannelOmega lam v s :=
  tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- $2v$-periodicity of $\Omega_{\lambda, v}$ under integer shifts $s \mapsto s + 2kv$. -/
theorem uniformChannelOmega_add_two_mul (lam v s : ℝ) (k : ℤ) :
    uniformChannelOmega lam v (s + 2 * (k : ℝ) * v) = uniformChannelOmega lam v s :=
  latticePeriodize_add_two_mul v (fun x ↦ x ^ 2 * Real.exp (-lam * x ^ 2)) s k

/-- Evaluating $\Omega_{\lambda, v}$ at the canonical residue $[y]_v$ agrees with
$\Omega_{\lambda, v}(y)$. -/
@[simp, grind =]
theorem uniformChannelOmega_periodicResidue (lam v y : ℝ) :
    uniformChannelOmega lam v (periodicResidue v y) = uniformChannelOmega lam v y := by
  conv_rhs => rw [← periodicResidue_add_two_mul_quotient v y]
  exact (uniformChannelOmega_add_two_mul lam v (periodicResidue v y) (periodicQuotient v y)).symm

/-- Even symmetry $\Omega_{\lambda, v}(-s) = \Omega_{\lambda, v}(s)$. -/
theorem uniformChannelOmega_neg (lam v s : ℝ) :
    uniformChannelOmega lam v (-s) = uniformChannelOmega lam v s := by
  rw [uniformChannelOmega_def, uniformChannelOmega_def, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext k
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring_nf

/-- Strict positivity of each discrete Gaussian lattice weight $p_{k, \lambda}(s)$ for
$\lambda > 0$ and $v > 0$. -/
theorem uniformChannelLatticePMF_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) (k : ℤ) :
    0 < uniformChannelLatticePMF lam v s k :=
  div_pos (Real.exp_pos _) (uniformChannelTheta_pos hlam hv s)

/-- Nonnegativity of each discrete Gaussian lattice weight $p_{k, \lambda}(s)$ for
$\lambda > 0$ and $v > 0$. -/
theorem uniformChannelLatticePMF_nonneg {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) (k : ℤ) :
    0 ≤ uniformChannelLatticePMF lam v s k :=
  (uniformChannelLatticePMF_pos hlam hv s k).le

/-- The discrete Gaussian lattice weights $p_{k, \lambda}(s)$ sum to $1$ over $k \in \mathbb{Z}$
for $\lambda > 0$ and $v > 0$. -/
theorem hasSum_uniformChannelLatticePMF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    HasSum (uniformChannelLatticePMF lam v s) 1 := by
  have h := (summable_uniformChannelTheta_term hlam hv s).hasSum.div_const
    (uniformChannelTheta lam v s)
  rwa [← uniformChannelTheta_def, div_self (uniformChannelTheta_pos hlam hv s).ne'] at h

/-- Summability of `uniformChannelLatticePMF lam v s` for $\lambda > 0$ and $v > 0$. -/
theorem summable_uniformChannelLatticePMF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    Summable (uniformChannelLatticePMF lam v s) :=
  (hasSum_uniformChannelLatticePMF hlam hv s).summable

/-- Total sum $\sum_{k \in \mathbb{Z}} p_{k, \lambda}(s) = 1$ for $\lambda > 0$ and $v > 0$. -/
theorem tsum_uniformChannelLatticePMF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    ∑' k : ℤ, uniformChannelLatticePMF lam v s k = 1 :=
  (hasSum_uniformChannelLatticePMF hlam hv s).tsum_eq

/-- Exact bridge from `uniformChannelLatticePMF` to
`TauCeti.Probability.discreteGaussianWeightReal` with center $-s / (2v)$ and width
$1 / (2v\sqrt{2\lambda})$. -/
theorem uniformChannelLatticePMF_eq_discreteGaussianWeightReal {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (s : ℝ) (k : ℤ) :
    uniformChannelLatticePMF lam v s k =
      TauCeti.Probability.discreteGaussianWeightReal (-s / (2 * v))
        (1 / (2 * v * Real.sqrt (2 * lam))) k := by
  rw [uniformChannelLatticePMF_def, TauCeti.Probability.discreteGaussianWeightReal_def,
    uniformChannelTheta_eq_gaussianLatticeSum hlam hv s,
    neg_mul_add_two_mul_sq_eq_neg_sub_sq_div hlam hv s k]

/-- Smoothness ($C^n$) of $s \mapsto \Theta_{\lambda, v}(s)$ for $\lambda > 0$ and $v > 0$. -/
theorem contDiff_uniformChannelTheta_right {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (uniformChannelTheta lam v) := by
  have hfun : uniformChannelTheta lam v =
      fun s : ℝ ↦ Real.gaussianLatticeSum (-s / (2 * v)) (1 / (2 * v * Real.sqrt (2 * lam))) :=
    funext (uniformChannelTheta_eq_gaussianLatticeSum hlam hv)
  rw [hfun]
  exact (Real.contDiff_gaussianLatticeSum (1 / (2 * v * Real.sqrt (2 * lam)))).comp
    (contDiff_id.neg.div_const (2 * v))

/-- Continuity of $s \mapsto \Theta_{\lambda, v}(s)$ for $\lambda > 0$ and $v > 0$. -/
theorem continuous_uniformChannelTheta_right {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (uniformChannelTheta lam v) :=
  (contDiff_uniformChannelTheta_right hlam hv (n := 0)).continuous

end GaussianLatticeSeries

/-! ### 4. Candidate Optimal Output Density, Input CDF, Input Density, and Capacity -/

section OptimalDistributionsAndCapacity

/-- Capacity-achieving output probability density function
$g_{\lambda, v}(y) = \frac{\exp(-\lambda y^2)}{2v \Theta_{\lambda, v}([y]_v)}$. -/
noncomputable def optimalOutputPDF (lam v y : ℝ) : ℝ :=
  Real.exp (-lam * y ^ 2) / (2 * v * uniformChannelTheta lam v (periodicResidue v y))

/-- Structural unfolding of `Papers.«arxiv-2607.14352».optimalOutputPDF`. -/
theorem optimalOutputPDF_def (lam v y : ℝ) :
    optimalOutputPDF lam v y =
      Real.exp (-lam * y ^ 2) / (2 * v * uniformChannelTheta lam v (periodicResidue v y)) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».optimalOutputPDF`. -/
@[simp, grind =]
theorem optimalOutputPDF_apply (lam v y : ℝ) :
    optimalOutputPDF lam v y =
      Real.exp (-lam * y ^ 2) / (2 * v * uniformChannelTheta lam v (periodicResidue v y)) := by rfl

/-- By $2v$-periodicity of $\Theta_{\lambda, v}$, the residue $[y]_v$ in the denominator of
`optimalOutputPDF` can be replaced by $y$. -/
theorem optimalOutputPDF_eq_div_theta (lam v y : ℝ) :
    optimalOutputPDF lam v y =
      Real.exp (-lam * y ^ 2) / (2 * v * uniformChannelTheta lam v y) := by
  rw [optimalOutputPDF_def, uniformChannelTheta_periodicResidue]

/-- Strict positivity of `optimalOutputPDF lam v y` for $\lambda > 0$ and $v > 0$. -/
theorem optimalOutputPDF_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (y : ℝ) :
    0 < optimalOutputPDF lam v y := by
  rw [optimalOutputPDF_def]
  exact div_pos (Real.exp_pos _)
    (mul_pos (mul_pos two_pos hv) (uniformChannelTheta_pos hlam hv (periodicResidue v y)))

/-- Nonnegativity of `optimalOutputPDF lam v y` for $\lambda > 0$ and $v > 0$. -/
theorem optimalOutputPDF_nonneg {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (y : ℝ) :
    0 ≤ optimalOutputPDF lam v y :=
  (optimalOutputPDF_pos hlam hv y).le

/-- Capacity-achieving input cumulative distribution function
$F_\lambda(x) = 2v \sum_{j = 0}^\infty g_{\lambda, v}(x - v - 2jv)$. -/
noncomputable def optimalInputCDF (lam v x : ℝ) : ℝ :=
  2 * v * ∑' j : ℕ, optimalOutputPDF lam v (x - v - 2 * (j : ℝ) * v)

/-- Structural unfolding of `Papers.«arxiv-2607.14352».optimalInputCDF`. -/
theorem optimalInputCDF_def (lam v x : ℝ) :
    optimalInputCDF lam v x =
      2 * v * ∑' j : ℕ, optimalOutputPDF lam v (x - v - 2 * (j : ℝ) * v) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».optimalInputCDF`. -/
@[simp, grind =]
theorem optimalInputCDF_apply (lam v x : ℝ) :
    optimalInputCDF lam v x =
      2 * v * ∑' j : ℕ, optimalOutputPDF lam v (x - v - 2 * (j : ℝ) * v) := by rfl

/-- Capacity-achieving input probability density function
$f_X(x) = \frac{4\lambda v}{\Theta_{\lambda, v}(s)^2} \sum_{k \le K, j > K} (j - k)
\exp(-\lambda [(s + 2kv)^2 + (s + 2jv)^2])$, where $s = [x - v]_v \in [-v, v)$ and
$K = \lfloor x / (2v) \rfloor \in \mathbb{Z}$ satisfy $x - v = s + 2Kv$. -/
noncomputable def optimalInputPDF (lam v x : ℝ) : ℝ :=
  let s := periodicResidue v (x - v)
  let K := periodicQuotient v (x - v)
  (4 * lam * v / (uniformChannelTheta lam v s) ^ 2) *
    ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2},
      ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
        Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 + (s + 2 * (p.1.2 : ℝ) * v) ^ 2))

/-- Structural unfolding of `Papers.«arxiv-2607.14352».optimalInputPDF`. -/
theorem optimalInputPDF_def (lam v x : ℝ) :
    optimalInputPDF lam v x =
      let s := periodicResidue v (x - v)
      let K := periodicQuotient v (x - v)
      (4 * lam * v / (uniformChannelTheta lam v s) ^ 2) *
        ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2},
          ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
            Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
              (s + 2 * (p.1.2 : ℝ) * v) ^ 2)) := by rfl

/-- Evaluation of `Papers.«arxiv-2607.14352».optimalInputPDF`. -/
@[simp, grind =]
theorem optimalInputPDF_apply (lam v x : ℝ) :
    optimalInputPDF lam v x =
      let s := periodicResidue v (x - v)
      let K := periodicQuotient v (x - v)
      (4 * lam * v / (uniformChannelTheta lam v s) ^ 2) *
        ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2},
          ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
            Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
              (s + 2 * (p.1.2 : ℝ) * v) ^ 2)) := by rfl

/-- Capacity $C(u, v) = \sup_{f_X : \mathbb{E}[X^2] \le u} (h(f_X \star f_{Z_v}) - h(f_{Z_v}))$ of
the additive uniform noise channel $Y = X + Z_v$ with $Z_v \sim \mathrm{Unif}([-v, v))$ under
average input power constraint $u$. -/
noncomputable def uniformChannelCapacity (u v : ℝ) : ℝ :=
  sSup { R : ℝ | ∃ f_X : ℝ → ℝ, HasFiniteSecondMoment f_X ∧ densitySecondMoment f_X ≤ u ∧
    R = shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) -
      shannonDiffEntropy (uniformNoisePDF v) }

/-- Structural unfolding of `Papers.«arxiv-2607.14352».uniformChannelCapacity`. -/
theorem uniformChannelCapacity_def (u v : ℝ) :
    uniformChannelCapacity u v =
      sSup { R : ℝ | ∃ f_X : ℝ → ℝ, HasFiniteSecondMoment f_X ∧ densitySecondMoment f_X ≤ u ∧
        R = shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) -
          shannonDiffEntropy (uniformNoisePDF v) } := by rfl

end OptimalDistributionsAndCapacity

end Papers.arxiv_2607_14352
end
