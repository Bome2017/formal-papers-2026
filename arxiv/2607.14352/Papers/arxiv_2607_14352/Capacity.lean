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

public import Papers.arxiv_2607_14352.EntropyMaximization
public import Papers.arxiv_2607_14352.InputDistribution
public import Papers.arxiv_2607_14352.MomentAsymptotics
public import Papers.arxiv_2607_14352.OutputChannel

/-!
# Capacity and Capacity-Achieving Distributions of Additive Uniform Noise Channels

This module proves the main theorem (`\label{thm:cap}`, Items 1–3) of Yihan Zhang,
*Capacity of Uniform Noise Channels Under Average Input Power Constraints* (`arXiv:2607.14352v1`),
characterizing the capacity and the unique capacity-achieving input and output distributions of the
scalar additive uniform noise channel $Y = X + Z_v$ with $Z_v \sim \mathrm{Unif}([-v, v))$ under an
average input power constraint $\mathbb{E}[X^2] \le u$ ($u, v > 0$):

1. **Input deconvolution and telescoping CDF uniqueness**:
   right-continuity of `channelOutputPDFOfCDF v F` for any cumulative distribution function `F`,
   pointwise upgrade of a.e. equality `channelOutputPDFOfCDF v F =ᵐ[volume] optimalOutputPDF lam v`,
   the finite-difference telescoping identity
   $F(x) - F(x - 2Nv) = 2v \sum_{k=0}^{N-1} f_Y(x - v - 2kv)$, uniqueness of the input CDF
   $F = F_\lambda$, uniqueness of the input probability measure
   $\mu_X = \mathrm{volume}.\mathrm{withDensity}(f_X)$, and a.e. uniqueness of the input density
   $f_X$.
2. **Second moment and channel pushforward of `optimalInputPDF` (`\label{itm:thm3}`)**:
   finite second moment of `optimalInputPDF lam v` with value $Q_v(\lambda) - v^2 / 3$, exact
   saturation $\mathbb{E}[X^2] = u$ at $\lambda = \lambda(u, v)$, and the random-variable channel
   pushforward $X + Z_v \sim g_{\lambda, v}$ for independent $X \sim f_X$ and
   $Z_v \sim \mathrm{Unif}([-v, v))$.
3. **Channel capacity formula, SNR scale invariance, and uniqueness of capacity-achieving input
   and output distributions (`\label{thm:cap}`, `\label{itm:thm1}`, `\label{itm:thm2}`,
   `\label{itm:thm3}`)**:
   the sharp mutual information upper bound across all power-constrained input densities and across
   all power-constrained input probability measures, attainment by `optimalInputPDF`, the explicit
   capacity formula
   $C(u, v) = \lambda (u + v^2 / 3) + (2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda, v}(s)\,ds$,
   measure-level capacity supremum `uniformChannelCapacity_eq_sSup_measure`, SNR scale invariance
   $C(c^2 u, c v) = C(u, v)$, uniqueness of the capacity-achieving output density $g_{\lambda, v}$,
   and uniqueness and absolute continuity of the capacity-achieving input distribution with density
   $f_X$.

## Main declarations

- `Papers.«arxiv-2607.14352».continuousWithinAt_Ici_channelOutputPDFOfCDF`,
  `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF_eq_optimalOutputPDF_of_ae_eq`,
  `Papers.«arxiv-2607.14352».sub_apply_two_mul_nat_eq_sum_channelOutputPDFOfCDF`,
  `Papers.«arxiv-2607.14352».eq_optimalInputCDF_of_channelOutputPDFOfCDF_eq`,
  `Papers.«arxiv-2607.14352».eq_optimalInputCDF_of_channelOutputPDFOfCDF_ae_eq`,
  `Papers.«arxiv-2607.14352».withDensity_optimalInputPDF_of_cdf_eq`,
  `Papers.«arxiv-2607.14352».ae_eq_optimalInputPDF_of_densityConv_ae_eq`,
  `Papers.«arxiv-2607.14352».densityConv_uniformNoisePDF_ae_eq_optimalOutputPDF_iff`.
- `Papers.«arxiv-2607.14352».hasFiniteSecondMoment_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».hasFiniteSecondMoment_optimalInputPDF_optimalLambda`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_optimalInputPDF_optimalLambda`,
  `Papers.«arxiv-2607.14352».hasLaw_add_optimalInputPDF_uniformMeasure`,
  `Papers.«arxiv-2607.14352».integral_sq_optimalInputPDF_optimalLambda`.
- `Papers.«arxiv-2607.14352».shannonDiffEntropy_densityConv_uniformNoisePDF_le`,
  `Papers.«arxiv-2607.14352».shannonDiffEntropy_densityConv_uniformNoisePDF_eq_iff`,
  `Papers.«arxiv-2607.14352».mutualInfo_densityConv_uniformNoisePDF_le`,
  `Papers.«arxiv-2607.14352».mutualInfo_optimalInputPDF_uniformNoisePDF`,
  `Papers.«arxiv-2607.14352».isGreatest_uniformChannelCapacity_set`,
  `Papers.«arxiv-2607.14352».uniformChannelCapacity_eq`,
  `Papers.«arxiv-2607.14352».uniformChannelCapacity_eq_shannonDiffEntropy_sub`,
  `Papers.«arxiv-2607.14352».mutualInfo_eq_uniformChannelCapacity_iff_output_ae_eq`,
  `Papers.«arxiv-2607.14352».mutualInfo_eq_uniformChannelCapacity_iff_input_ae_eq`,
  `Papers.«arxiv-2607.14352».mutualInfo_measure_le_uniformChannelCapacity`,
  `Papers.«arxiv-2607.14352».mutualInfo_measure_eq_uniformChannelCapacity_iff`,
  `Papers.«arxiv-2607.14352».uniformChannelCapacity_eq_sSup_measure`,
  `Papers.«arxiv-2607.14352».uniformChannelCapacity_mul_sq`.

## Source correspondence

- `main.tex`, `\label{thm:cap}`, `\label{itm:thm1}`,
  `\label{itm:thm2}`, `\label{itm:thm3}`, Section 2 SNR scale invariance, and `\label{eqn:fY=g}`:
  all declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Input Deconvolution and Telescoping Uniqueness -/

section InputDeconvolution

private lemma eq_of_ae_eq_of_continuousWithinAt_Ici {g₁ g₂ : ℝ → ℝ} (hae : g₁ =ᵐ[volume] g₂)
    (y : ℝ) (hc₁ : ContinuousWithinAt g₁ (Set.Ici y) y)
    (hc₂ : ContinuousWithinAt g₂ (Set.Ici y) y) :
    g₁ y = g₂ y := by
  have hN : volume {t : ℝ | g₁ t ≠ g₂ t} = 0 := ae_iff.mp hae
  have hex (n : ℕ) : ∃ t ∈ Set.Ioo y (y + 1 / ((n : ℝ) + 1)), g₁ t = g₂ t := by
    by_contra hno
    push Not at hno
    have hsub : Set.Ioo y (y + 1 / ((n : ℝ) + 1)) ⊆ {t : ℝ | g₁ t ≠ g₂ t} :=
      fun t ht ↦ hno t ht
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hvol : volume (Set.Ioo y (y + 1 / ((n : ℝ) + 1))) ≠ 0 := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
    exact hvol (measure_mono_null hsub hN)
  choose u hu_mem hu_eq using hex
  have hu_tend : Tendsto u atTop (𝓝[≥] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hu_mem n).1.le⟩
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn_pos, ← div_lt_iff₀' hε]
      have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hu_mem n).1)]
    exact (sub_lt_iff_lt_add'.mpr (hu_mem n).2).trans hinv_lt
  have h1 : Tendsto (g₁ ∘ u) atTop (𝓝 (g₁ y)) := hc₁.tendsto.comp hu_tend
  have h2 : Tendsto (g₁ ∘ u) atTop (𝓝 (g₂ y)) :=
    (hc₂.tendsto.comp hu_tend).congr fun n ↦ (hu_eq n).symm
  exact tendsto_nhds_unique h1 h2

/-- For any real $v$ and cumulative distribution function $F$, `channelOutputPDFOfCDF v F` is
right-continuous at every $y \in \mathbb{R}$. -/
theorem continuousWithinAt_Ici_channelOutputPDFOfCDF (v : ℝ) {F : ℝ → ℝ}
    (hF : ProbabilityTheory.IsCdf F) (y : ℝ) :
    ContinuousWithinAt (channelOutputPDFOfCDF v F) (Set.Ici y) y := by
  have hadd : ContinuousWithinAt (F ∘ fun t : ℝ ↦ t + v) (Set.Ici y) y :=
    ContinuousWithinAt.comp (hF.continuousWithinAt_Ici (y + v))
      (continuous_id.add continuous_const).continuousWithinAt
      (fun t (ht : y ≤ t) ↦ (show y + v ≤ t + v by linarith))
  have hsub : ContinuousWithinAt (F ∘ fun t : ℝ ↦ t - v) (Set.Ici y) y :=
    ContinuousWithinAt.comp (hF.continuousWithinAt_Ici (y - v))
      (continuous_id.sub continuous_const).continuousWithinAt
      (fun t (ht : y ≤ t) ↦ (show y - v ≤ t - v by linarith))
  have hfun : channelOutputPDFOfCDF v F = fun t : ℝ ↦ (2 * v)⁻¹ * (F (t + v) - F (t - v)) :=
    funext (channelOutputPDFOfCDF_def v F)
  rw [hfun]
  exact continuousWithinAt_const.mul (hadd.sub hsub)

/-- If $F$ is a cumulative distribution function and `channelOutputPDFOfCDF v F` agrees with
`optimalOutputPDF lam v` Lebesgue-almost everywhere ($\lambda, v > 0$), then they agree everywhere
on $\mathbb{R}$. -/
theorem channelOutputPDFOfCDF_eq_optimalOutputPDF_of_ae_eq {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hae : channelOutputPDFOfCDF v F =ᵐ[volume] optimalOutputPDF lam v) (y : ℝ) :
    channelOutputPDFOfCDF v F y = optimalOutputPDF lam v y :=
  eq_of_ae_eq_of_continuousWithinAt_Ici hae y
    (continuousWithinAt_Ici_channelOutputPDFOfCDF v hF y)
    (continuous_optimalOutputPDF hlam hv).continuousAt.continuousWithinAt

/-- Finite-difference telescoping identity for `channelOutputPDFOfCDF v F`: for $v \ne 0$,
$x \in \mathbb{R}$, and $N \in \mathbb{N}$,
$F(x) - F(x - 2Nv) = 2v \sum_{k=0}^{N-1} \mathrm{channelOutputPDFOfCDF}_v(F)(x - v - 2kv)$. -/
theorem sub_apply_two_mul_nat_eq_sum_channelOutputPDFOfCDF {v : ℝ} (hv : v ≠ 0) (F : ℝ → ℝ)
    (x : ℝ) (N : ℕ) :
    F x - F (x - 2 * (N : ℝ) * v) =
      2 * v * ∑ k ∈ Finset.range N, channelOutputPDFOfCDF v F (x - v - 2 * (k : ℝ) * v) := by
  have hterm (k : ℕ) :
      2 * v * channelOutputPDFOfCDF v F (x - v - 2 * (k : ℝ) * v) =
        F (x - 2 * (k : ℝ) * v) - F (x - 2 * ((k + 1 : ℕ) : ℝ) * v) := by
    rw [channelOutputPDFOfCDF_def, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hv),
      one_mul]
    push_cast
    congr 1 <;> ring_nf
  rw [Finset.mul_sum]
  simp_rw [hterm]
  have htel := Finset.sum_range_sub' (fun k : ℕ ↦ F (x - 2 * (k : ℝ) * v)) N
  simpa using htel.symm

/-- Deconvolution uniqueness at the CDF level: if $F$ is a cumulative distribution function and
$\mathrm{channelOutputPDFOfCDF}_v(F)(y) = g_{\lambda, v}(y)$ for all $y \in \mathbb{R}$
($\lambda, v > 0$), then $F = F_\lambda$. -/
theorem eq_optimalInputCDF_of_channelOutputPDFOfCDF_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (heq : ∀ y : ℝ, channelOutputPDFOfCDF v F y = optimalOutputPDF lam v y) :
    F = optimalInputCDF lam v := by
  funext x
  have hLHS : Tendsto (fun N : ℕ ↦ F x - F (x - 2 * (N : ℝ) * v)) atTop (𝓝 (F x)) := by
    have hshift : Tendsto (fun N : ℕ ↦ x - 2 * (N : ℝ) * v) atTop atBot := by
      have h1 : Tendsto (fun N : ℕ ↦ -((N : ℝ) * (2 * v))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
      have h2 : Tendsto (fun N : ℕ ↦ x + -((N : ℝ) * (2 * v))) atTop atBot :=
        tendsto_atBot_add_const_left _ x h1
      exact h2.congr fun N ↦ by ring
    have hsub : Tendsto (fun N : ℕ ↦ F x - F (x - 2 * (N : ℝ) * v)) atTop (𝓝 (F x - 0)) :=
      tendsto_const_nhds.sub (hF.tendsto_atBot.comp hshift)
    rwa [sub_zero] at hsub
  have hRHS :
      Tendsto (fun N : ℕ ↦
        2 * v * ∑ k ∈ Finset.range N, channelOutputPDFOfCDF v F (x - v - 2 * (k : ℝ) * v))
        atTop (𝓝 (optimalInputCDF lam v x)) := by
    simp_rw [heq]
    rw [optimalInputCDF_def]
    exact ((summable_optimalOutputPDF_shift hlam hv x).hasSum.tendsto_sum_nat).const_mul (2 * v)
  have hfun :
      (fun N : ℕ ↦ F x - F (x - 2 * (N : ℝ) * v)) =
        fun N : ℕ ↦
          2 * v * ∑ k ∈ Finset.range N, channelOutputPDFOfCDF v F (x - v - 2 * (k : ℝ) * v) :=
    funext (sub_apply_two_mul_nat_eq_sum_channelOutputPDFOfCDF hv.ne' F x)
  rw [hfun] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Deconvolution uniqueness under a.e. output equality: if $F$ is a cumulative distribution
function and `channelOutputPDFOfCDF v F =ᵐ[volume] optimalOutputPDF lam v` ($\lambda, v > 0$), then
$F = F_\lambda$. -/
theorem eq_optimalInputCDF_of_channelOutputPDFOfCDF_ae_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hae : channelOutputPDFOfCDF v F =ᵐ[volume] optimalOutputPDF lam v) :
    F = optimalInputCDF lam v :=
  eq_optimalInputCDF_of_channelOutputPDFOfCDF_eq hlam hv hF
    (channelOutputPDFOfCDF_eq_optimalOutputPDF_of_ae_eq hlam hv hF hae)

/-- If a real probability measure $\mu_X$ has cumulative distribution function
`optimalInputCDF lam v` ($\lambda, v > 0$), then $\mu_X$ coincides with the Lebesgue measure
weighted by `optimalInputPDF lam v`. -/
theorem withDensity_optimalInputPDF_of_cdf_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X]
    (hcdf : (ProbabilityTheory.cdf μ_X : ℝ → ℝ) = optimalInputCDF lam v) :
    μ_X = volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF lam v x)) := by
  let μ_opt := volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF lam v x))
  have hprob : IsProbabilityMeasure μ_opt :=
    (isProbabilityDensity_optimalInputPDF hlam hv).isProbabilityMeasure_withDensity
  have hst : ProbabilityTheory.cdf μ_X = ProbabilityTheory.cdf μ_opt := by
    ext x
    rw [congrFun hcdf x, cdf_withDensity_optimalInputPDF hlam hv x]
  change μ_X = μ_opt
  rw [← ProbabilityTheory.measure_cdf μ_X, ← ProbabilityTheory.measure_cdf μ_opt, hst]

/-- Deconvolution uniqueness for input densities: if $f_X$ is a Lebesgue probability density and
$f_X \star f_{Z_v} =ᵐ[\mathrm{volume}] g_{\lambda, v}$ ($\lambda, v > 0$), then
$f_X =ᵐ[\mathrm{volume}] \mathrm{optimalInputPDF}(\lambda, v)$. -/
theorem ae_eq_optimalInputPDF_of_densityConv_ae_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X)
    (hae : densityConv f_X (uniformNoisePDF v) =ᵐ[volume] optimalOutputPDF lam v) :
    f_X =ᵐ[volume] optimalInputPDF lam v := by
  let μ_X := volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x))
  let μ_opt := volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF lam v x))
  have hprob_X : IsProbabilityMeasure μ_X := hf.isProbabilityMeasure_withDensity
  have hcdf_conv :
      channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) =ᵐ[volume] optimalOutputPDF lam v := by
    have hfun : densityConv f_X (uniformNoisePDF v) =
        channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) :=
      funext (densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf hv hf)
    rwa [← hfun]
  have hcdf_eq : (ProbabilityTheory.cdf μ_X : ℝ → ℝ) = optimalInputCDF lam v :=
    eq_optimalInputCDF_of_channelOutputPDFOfCDF_ae_eq hlam hv
      (ProbabilityTheory.isCdf_cdf μ_X) hcdf_conv
  have hμ_eq : μ_X = μ_opt := withDensity_optimalInputPDF_of_cdf_eq hlam hv μ_X hcdf_eq
  have hopt := isProbabilityDensity_optimalInputPDF hlam hv
  have hlt_top : (∫⁻ x, ENNReal.ofReal (f_X x) ∂volume) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
      hf.integral_eq_one]
    exact ENNReal.ofReal_ne_top
  have hae_ennreal :
      (fun x : ℝ ↦ ENNReal.ofReal (f_X x)) =ᵐ[volume]
        fun x : ℝ ↦ ENNReal.ofReal (optimalInputPDF lam v x) :=
    (withDensity_eq_iff hf.integrable.1.aemeasurable.ennreal_ofReal
      hopt.integrable.1.aemeasurable.ennreal_ofReal hlt_top).mp hμ_eq
  filter_upwards [hae_ennreal] with x hx
  have hto := congrArg ENNReal.toReal hx
  rwa [ENNReal.toReal_ofReal (hf.nonneg x), ENNReal.toReal_ofReal (hopt.nonneg x)] at hto

/-- Equivalence between a.e. output density optimality and a.e. input density optimality for any
Lebesgue probability density $f_X$ ($\lambda, v > 0$). -/
theorem densityConv_uniformNoisePDF_ae_eq_optimalOutputPDF_iff {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) {f_X : ℝ → ℝ} (hf : IsProbabilityDensity f_X) :
    densityConv f_X (uniformNoisePDF v) =ᵐ[volume] optimalOutputPDF lam v ↔
      f_X =ᵐ[volume] optimalInputPDF lam v := by
  refine ⟨ae_eq_optimalInputPDF_of_densityConv_ae_eq hlam hv hf, fun hae ↦ ?_⟩
  have hopt := isProbabilityDensity_optimalInputPDF hlam hv
  have hμ_eq :
      volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF lam v x)) :=
    withDensity_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  refine Eventually.of_forall fun y ↦ ?_
  rw [densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf hv hf, hμ_eq,
    ← densityConv_uniformNoisePDF_eq_channelOutputPDFOfCDF_cdf hv hopt,
    densityConv_optimalInputPDF_uniformNoisePDF hlam hv y]

end InputDeconvolution

/-! ### 2. Second Moment and Channel Pushforward of `optimalInputPDF` (`\label{itm:thm3}`) -/

section OptimalInputMomentAndChannel

/-- For $\lambda > 0$ and $v > 0$, `optimalInputPDF lam v` has a finite second moment. -/
theorem hasFiniteSecondMoment_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    HasFiniteSecondMoment (optimalInputPDF lam v) := by
  have hconv :
      HasFiniteSecondMoment (densityConv (optimalInputPDF lam v) (uniformNoisePDF v)) := by
    rw [funext (densityConv_optimalInputPDF_uniformNoisePDF hlam hv)]
    exact hasFiniteSecondMoment_optimalOutputPDF hlam hv
  exact hasFiniteSecondMoment_of_densityConv_uniformNoisePDF hv
    (isProbabilityDensity_optimalInputPDF hlam hv) hconv

/-- For $\lambda > 0$ and $v > 0$, the second moment of `optimalInputPDF lam v` equals
$Q_v(\lambda) - v^2 / 3$. -/
theorem densitySecondMoment_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    densitySecondMoment (optimalInputPDF lam v) = uniformChannelQ v lam - v ^ 2 / 3 := by
  have hconv :
      HasFiniteSecondMoment (densityConv (optimalInputPDF lam v) (uniformNoisePDF v)) := by
    rw [funext (densityConv_optimalInputPDF_uniformNoisePDF hlam hv)]
    exact hasFiniteSecondMoment_optimalOutputPDF hlam hv
  rw [densitySecondMoment_of_densityConv_uniformNoisePDF hv
      (isProbabilityDensity_optimalInputPDF hlam hv) hconv,
    funext (densityConv_optimalInputPDF_uniformNoisePDF hlam hv),
    densitySecondMoment_optimalOutputPDF hlam hv]

/-- For $u > 0$ and $v > 0$, `optimalInputPDF (optimalLambda u v) v` has a finite second moment. -/
theorem hasFiniteSecondMoment_optimalInputPDF_optimalLambda {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    HasFiniteSecondMoment (optimalInputPDF (optimalLambda u v) v) :=
  hasFiniteSecondMoment_optimalInputPDF (optimalLambda_pos hu hv) hv

/-- At $\lambda = \lambda(u, v)$ ($u, v > 0$), the optimal input density saturates the average
power constraint: $\mathbb{E}_{f_X}[X^2] = u$ (`\label{itm:thm3}`). -/
theorem densitySecondMoment_optimalInputPDF_optimalLambda {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    densitySecondMoment (optimalInputPDF (optimalLambda u v) v) = u := by
  rw [densitySecondMoment_optimalInputPDF (optimalLambda_pos hu hv) hv,
    uniformChannelQ_optimalLambda hu hv, add_sub_cancel_right]

/-- Random-variable channel pushforward (`\label{itm:thm3}`): if $X \sim f_X$ (i.e. $X$ has law
weighted by `optimalInputPDF lam v`) and $Z \sim \mathrm{Unif}([-v, v))$ are independent under $P$
($\lambda, v > 0$), then $X + Z$ has law weighted by `optimalOutputPDF lam v`. -/
theorem hasLaw_add_optimalInputPDF_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF lam v x))) P)
    (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure (-v) v) P)
    (hXZ : IndepFun X Z P) :
    HasLaw (X + Z) (volume.withDensity (fun y ↦ ENNReal.ofReal (optimalOutputPDF lam v y))) P := by
  let μ_X := volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF lam v x))
  have hprob_X : IsProbabilityMeasure μ_X :=
    (isProbabilityDensity_optimalInputPDF hlam hv).isProbabilityMeasure_withDensity
  have hlaw := hasLaw_add_uniformMeasure hv hX hZ hXZ
  have hfun :
      channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X) = optimalOutputPDF lam v := by
    funext y
    rw [show (ProbabilityTheory.cdf μ_X : ℝ → ℝ) = optimalInputCDF lam v from
      funext (cdf_withDensity_optimalInputPDF hlam hv),
      channelOutputPDFOfCDF_optimalInputCDF hlam hv y]
  rwa [hfun] at hlaw

/-- Random-variable second moment identity (`\label{itm:thm3}`): if $X$ has law weighted by
`optimalInputPDF (optimalLambda u v) v` ($u, v > 0$), then $\mathbb{E}[X^2] = u$. -/
theorem integral_sq_optimalInputPDF_optimalLambda {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hX : HasLaw X
      (volume.withDensity (fun x ↦ ENNReal.ofReal (optimalInputPDF (optimalLambda u v) v x))) P) :
    ∫ ω, (X ω) ^ 2 ∂P = u := by
  have hlam : 0 < optimalLambda u v := optimalLambda_pos hu hv
  have hopt := isProbabilityDensity_optimalInputPDF hlam hv
  rw [show (∫ ω, (X ω) ^ 2 ∂P) = P[(fun x : ℝ ↦ x ^ 2) ∘ X] from rfl,
    hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      hopt.integrable.1.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew :
      (fun x : ℝ ↦ (ENNReal.ofReal (optimalInputPDF (optimalLambda u v) v x)).toReal • x ^ 2) =
        fun x : ℝ ↦ ‖x‖ ^ 2 * optimalInputPDF (optimalLambda u v) v x := by
    funext x
    rw [ENNReal.toReal_ofReal (hopt.nonneg x), smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_comm]
  rw [hrew, ← densitySecondMoment_def, densitySecondMoment_optimalInputPDF_optimalLambda hu hv]

end OptimalInputMomentAndChannel

/-! ### 3. Main Capacity Theorem (`\label{thm:cap}`, Items 1–3) -/

section MainCapacityTheorem

/-- For any input density $f_X$ satisfying `HasFiniteSecondMoment f_X` and
$\mathbb{E}_{f_X}[X^2] \le u$ ($u, v > 0$), the output differential entropy satisfies
$h(f_X \star f_{Z_v}) \le h(g_{\lambda(u, v), v})$. -/
theorem shannonDiffEntropy_densityConv_uniformNoisePDF_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) (hmom : densitySecondMoment f_X ≤ u) :
    shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) ≤
      shannonDiffEntropy (optimalOutputPDF (optimalLambda u v) v) := by
  have hlam : 0 < optimalLambda u v := optimalLambda_pos hu hv
  have hconv_fin : HasFiniteSecondMoment (densityConv f_X (uniformNoisePDF v)) :=
    hasFiniteSecondMoment_densityConv_uniformNoisePDF hv hf
  have hconv_mom :
      densitySecondMoment (densityConv f_X (uniformNoisePDF v)) ≤ u + v ^ 2 / 3 := by
    rw [densitySecondMoment_densityConv_uniformNoisePDF hv hf]
    linarith
  have hconv_per :
      ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)),
        latticePeriodize v (densityConv f_X (uniformNoisePDF v)) s = (2 * v)⁻¹ :=
    ae_of_all _ (latticePeriodize_densityConv_uniformNoisePDF hv hf.1)
  exact shannonDiffEntropy_le_optimalOutputPDF hlam hv (uniformChannelQ_optimalLambda hu hv)
    hconv_fin hconv_mom hconv_per

/-- Output entropy optimality characterization (`\label{itm:thm1}`): for any input density $f_X$
with `HasFiniteSecondMoment f_X` and $\mathbb{E}_{f_X}[X^2] \le u$ ($u, v > 0$),
$h(f_X \star f_{Z_v}) = h(g_{\lambda(u, v), v})$ if and only if
$f_X \star f_{Z_v} =ᵐ[\mathrm{volume}] g_{\lambda(u, v), v}$. -/
theorem shannonDiffEntropy_densityConv_uniformNoisePDF_eq_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) (hmom : densitySecondMoment f_X ≤ u) :
    shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) =
        shannonDiffEntropy (optimalOutputPDF (optimalLambda u v) v) ↔
      densityConv f_X (uniformNoisePDF v) =ᵐ[volume]
        optimalOutputPDF (optimalLambda u v) v := by
  have hlam : 0 < optimalLambda u v := optimalLambda_pos hu hv
  have hconv_fin : HasFiniteSecondMoment (densityConv f_X (uniformNoisePDF v)) :=
    hasFiniteSecondMoment_densityConv_uniformNoisePDF hv hf
  have hconv_mom :
      densitySecondMoment (densityConv f_X (uniformNoisePDF v)) ≤ u + v ^ 2 / 3 := by
    rw [densitySecondMoment_densityConv_uniformNoisePDF hv hf]
    linarith
  have hconv_per :
      ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)),
        latticePeriodize v (densityConv f_X (uniformNoisePDF v)) s = (2 * v)⁻¹ :=
    ae_of_all _ (latticePeriodize_densityConv_uniformNoisePDF hv hf.1)
  exact shannonDiffEntropy_eq_optimalOutputPDF_iff hlam hv (uniformChannelQ_optimalLambda hu hv)
    hconv_fin hconv_mom hconv_per

/-- Mutual information upper bound across all feasible input densities ($u, v > 0$):
$h(f_X \star f_{Z_v}) - h(f_{Z_v}) \le \lambda(u, v) (u + v^2 / 3) +
(2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda(u, v), v}(s)\,ds$. -/
theorem mutualInfo_densityConv_uniformNoisePDF_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) (hmom : densitySecondMoment f_X ≤ u) :
    shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) -
        shannonDiffEntropy (uniformNoisePDF v) ≤
      optimalLambda u v * (u + v ^ 2 / 3) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v,
          Real.log (uniformChannelTheta (optimalLambda u v) v s) := by
  have hle := shannonDiffEntropy_densityConv_uniformNoisePDF_le hu hv hf hmom
  have hopt := shannonDiffEntropy_optimalOutputPDF_of_eq (optimalLambda_pos hu hv) hv
    (uniformChannelQ_optimalLambda hu hv)
  have hnoise := shannonDiffEntropy_uniformNoisePDF hv
  linarith

/-- Exact mutual information attained by `optimalInputPDF (optimalLambda u v) v` ($u, v > 0$):
$h(f_X \star f_{Z_v}) - h(f_{Z_v}) = \lambda(u, v) (u + v^2 / 3) +
(2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda(u, v), v}(s)\,ds$. -/
theorem mutualInfo_optimalInputPDF_uniformNoisePDF {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    shannonDiffEntropy
        (densityConv (optimalInputPDF (optimalLambda u v) v) (uniformNoisePDF v)) -
        shannonDiffEntropy (uniformNoisePDF v) =
      optimalLambda u v * (u + v ^ 2 / 3) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v,
          Real.log (uniformChannelTheta (optimalLambda u v) v s) := by
  have hlam : 0 < optimalLambda u v := optimalLambda_pos hu hv
  rw [funext (densityConv_optimalInputPDF_uniformNoisePDF hlam hv),
    shannonDiffEntropy_optimalOutputPDF_of_eq hlam hv (uniformChannelQ_optimalLambda hu hv),
    shannonDiffEntropy_uniformNoisePDF hv]
  ring

/-- The capacity value $\lambda(u, v) (u + v^2 / 3) +
(2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda(u, v), v}(s)\,ds$ is the greatest element of the set
of achievable mutual information rates under $\mathbb{E}[X^2] \le u$ ($u, v > 0$). -/
theorem isGreatest_uniformChannelCapacity_set {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IsGreatest
      { R : ℝ | ∃ f_X : ℝ → ℝ, HasFiniteSecondMoment f_X ∧ densitySecondMoment f_X ≤ u ∧
        R = shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) -
          shannonDiffEntropy (uniformNoisePDF v) }
      (optimalLambda u v * (u + v ^ 2 / 3) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v,
          Real.log (uniformChannelTheta (optimalLambda u v) v s)) := by
  refine ⟨⟨optimalInputPDF (optimalLambda u v) v,
    hasFiniteSecondMoment_optimalInputPDF_optimalLambda hu hv,
    (densitySecondMoment_optimalInputPDF_optimalLambda hu hv).le,
    (mutualInfo_optimalInputPDF_uniformNoisePDF hu hv).symm⟩, ?_⟩
  rintro R ⟨f_X, hf, hmom, rfl⟩
  exact mutualInfo_densityConv_uniformNoisePDF_le hu hv hf hmom

/-- Explicit channel capacity formula (`\label{thm:cap}`, `\label{itm:thm2}`): for $u > 0$ and
$v > 0$,
$C(u, v) = \lambda(u, v) (u + v^2 / 3) +
(2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda(u, v), v}(s)\,ds$. -/
theorem uniformChannelCapacity_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    uniformChannelCapacity u v =
      optimalLambda u v * (u + v ^ 2 / 3) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v,
          Real.log (uniformChannelTheta (optimalLambda u v) v s) := by
  rw [uniformChannelCapacity_def]
  exact (isGreatest_uniformChannelCapacity_set hu hv).csSup_eq

/-- Channel capacity expressed as the difference between the optimal output differential entropy and
the uniform noise differential entropy ($u, v > 0$). -/
theorem uniformChannelCapacity_eq_shannonDiffEntropy_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    uniformChannelCapacity u v =
      shannonDiffEntropy (optimalOutputPDF (optimalLambda u v) v) -
        shannonDiffEntropy (uniformNoisePDF v) := by
  rw [uniformChannelCapacity_eq hu hv,
    shannonDiffEntropy_optimalOutputPDF_of_eq (optimalLambda_pos hu hv) hv
      (uniformChannelQ_optimalLambda hu hv),
    shannonDiffEntropy_uniformNoisePDF hv]
  ring

/-- Uniqueness of the capacity-achieving output density (`\label{thm:cap}`, `\label{itm:thm1}`):
for any feasible input density $f_X$ with `HasFiniteSecondMoment f_X` and
$\mathbb{E}_{f_X}[X^2] \le u$ ($u, v > 0$), $f_X$ achieves `uniformChannelCapacity u v` if and only
if its output density $f_X \star f_{Z_v}$ agrees a.e. with
`optimalOutputPDF (optimalLambda u v) v`. -/
theorem mutualInfo_eq_uniformChannelCapacity_iff_output_ae_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) (hmom : densitySecondMoment f_X ≤ u) :
    shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) -
        shannonDiffEntropy (uniformNoisePDF v) = uniformChannelCapacity u v ↔
      densityConv f_X (uniformNoisePDF v) =ᵐ[volume]
        optimalOutputPDF (optimalLambda u v) v := by
  rw [uniformChannelCapacity_eq_shannonDiffEntropy_sub hu hv, sub_left_inj]
  exact shannonDiffEntropy_densityConv_uniformNoisePDF_eq_iff hu hv hf hmom

/-- Uniqueness of the capacity-achieving input density (`\label{thm:cap}`, `\label{itm:thm3}`):
for any feasible input density $f_X$ with `HasFiniteSecondMoment f_X` and
$\mathbb{E}_{f_X}[X^2] \le u$ ($u, v > 0$), $f_X$ achieves `uniformChannelCapacity u v` if and only
if $f_X$ agrees a.e. with `optimalInputPDF (optimalLambda u v) v`. -/
theorem mutualInfo_eq_uniformChannelCapacity_iff_input_ae_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {f_X : ℝ → ℝ} (hf : HasFiniteSecondMoment f_X) (hmom : densitySecondMoment f_X ≤ u) :
    shannonDiffEntropy (densityConv f_X (uniformNoisePDF v)) -
        shannonDiffEntropy (uniformNoisePDF v) = uniformChannelCapacity u v ↔
      f_X =ᵐ[volume] optimalInputPDF (optimalLambda u v) v := by
  rw [mutualInfo_eq_uniformChannelCapacity_iff_output_ae_eq hu hv hf hmom]
  exact densityConv_uniformNoisePDF_ae_eq_optimalOutputPDF_iff (optimalLambda_pos hu hv) hv hf.1

/-- Measure-level mutual information upper bound (`\label{thm:cap}`): for any real probability
measure $\mu_X$ with finite second moment (`MemLp id 2 μ_X`) and $\int x^2\,d\mu_X \le u$
($u, v > 0$), the mutual information of its channel output density
`channelOutputPDFOfCDF v (cdf μ_X)` is at most `uniformChannelCapacity u v`. -/
theorem mutualInfo_measure_le_uniformChannelCapacity {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X] (hμ : MemLp (id : ℝ → ℝ) 2 μ_X)
    (hmom : ∫ x : ℝ, x ^ 2 ∂μ_X ≤ u) :
    shannonDiffEntropy (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) -
        shannonDiffEntropy (uniformNoisePDF v) ≤
      uniformChannelCapacity u v := by
  have hlam : 0 < optimalLambda u v := optimalLambda_pos hu hv
  obtain ⟨hf_Y, hmom_Y⟩ := densitySecondMoment_channelOutputPDFOfCDF hv μ_X hμ
  have hle_Y :
      densitySecondMoment (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) ≤
        u + v ^ 2 / 3 := by
    linarith
  have hper_Y :
      ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)),
        latticePeriodize v (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) s =
          (2 * v)⁻¹ :=
    ae_of_all _ (latticePeriodize_channelOutputPDFOfCDF hv (ProbabilityTheory.isCdf_cdf μ_X))
  have hent_le := shannonDiffEntropy_le_optimalOutputPDF hlam hv
    (uniformChannelQ_optimalLambda hu hv) hf_Y hle_Y hper_Y
  rw [uniformChannelCapacity_eq_shannonDiffEntropy_sub hu hv]
  linarith

/-- Measure-level uniqueness and absolute continuity of the capacity-achieving input distribution
(`\label{thm:cap}`, `\label{itm:thm3}`): for any real probability measure $\mu_X$ with
`MemLp id 2 μ_X` and $\int x^2\,d\mu_X \le u$ ($u, v > 0$), $\mu_X$ achieves
`uniformChannelCapacity u v` if and only if $\mu_X$ is the absolutely continuous measure with
Lebesgue density `optimalInputPDF (optimalLambda u v) v`. -/
theorem mutualInfo_measure_eq_uniformChannelCapacity_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X] (hμ : MemLp (id : ℝ → ℝ) 2 μ_X)
    (hmom : ∫ x : ℝ, x ^ 2 ∂μ_X ≤ u) :
    shannonDiffEntropy (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) -
        shannonDiffEntropy (uniformNoisePDF v) = uniformChannelCapacity u v ↔
      μ_X = volume.withDensity
        (fun x ↦ ENNReal.ofReal (optimalInputPDF (optimalLambda u v) v x)) := by
  have hlam : 0 < optimalLambda u v := optimalLambda_pos hu hv
  obtain ⟨hf_Y, hmom_Y⟩ := densitySecondMoment_channelOutputPDFOfCDF hv μ_X hμ
  have hle_Y :
      densitySecondMoment (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) ≤
        u + v ^ 2 / 3 := by
    linarith
  have hper_Y :
      ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)),
        latticePeriodize v (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) s =
          (2 * v)⁻¹ :=
    ae_of_all _ (latticePeriodize_channelOutputPDFOfCDF hv (ProbabilityTheory.isCdf_cdf μ_X))
  rw [uniformChannelCapacity_eq_shannonDiffEntropy_sub hu hv, sub_left_inj,
    shannonDiffEntropy_eq_optimalOutputPDF_iff hlam hv
      (uniformChannelQ_optimalLambda hu hv) hf_Y hle_Y hper_Y]
  refine ⟨fun hae ↦ ?_, fun hμ_eq ↦ ?_⟩
  · have hcdf_eq := eq_optimalInputCDF_of_channelOutputPDFOfCDF_ae_eq hlam hv
      (ProbabilityTheory.isCdf_cdf μ_X) hae
    exact withDensity_optimalInputPDF_of_cdf_eq hlam hv μ_X hcdf_eq
  · refine Eventually.of_forall fun y ↦ ?_
    rw [hμ_eq,
      show (ProbabilityTheory.cdf
        (volume.withDensity
          (fun x ↦ ENNReal.ofReal (optimalInputPDF (optimalLambda u v) v x))) : ℝ → ℝ) =
        optimalInputCDF (optimalLambda u v) v from
          funext (cdf_withDensity_optimalInputPDF hlam hv),
      channelOutputPDFOfCDF_optimalInputCDF hlam hv y]

/-- Measure-level channel capacity supremum (`\label{eqn:cap}`, `\label{thm:cap}`): for $u > 0$
and $v > 0$, `uniformChannelCapacity u v` equals the supremum of mutual information over all
probability measures $\mu_X$ on $\mathbb{R}$ with finite second moment (`MemLp id 2 μ_X`) and
$\int x^2\,d\mu_X \le u$. -/
theorem uniformChannelCapacity_eq_sSup_measure {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    uniformChannelCapacity u v =
      sSup { R : ℝ | ∃ (μ_X : Measure ℝ), ∃ (_ : IsProbabilityMeasure μ_X),
        MemLp (id : ℝ → ℝ) 2 μ_X ∧ ∫ x : ℝ, x ^ 2 ∂μ_X ≤ u ∧
        R = shannonDiffEntropy (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_X)) -
          shannonDiffEntropy (uniformNoisePDF v) } := by
  have hopt_fin := hasFiniteSecondMoment_optimalInputPDF_optimalLambda hu hv
  let μ_opt := volume.withDensity
    (fun x ↦ ENNReal.ofReal (optimalInputPDF (optimalLambda u v) v x))
  have hprob : IsProbabilityMeasure μ_opt := hopt_fin.1.isProbabilityMeasure_withDensity
  have hmemLp : MemLp (id : ℝ → ℝ) 2 μ_opt := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    have hsmul : Integrable
        (fun x : ℝ ↦ Real.toNNReal (optimalInputPDF (optimalLambda u v) v x) • (x ^ 2))
        volume := by
      refine hopt_fin.2.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hopt_fin.1.nonneg x), smul_eq_mul,
        Real.norm_eq_abs, sq_abs, mul_comm]
    exact (integrable_withDensity_iff_integrable_smul₀
      hopt_fin.1.integrable.1.aemeasurable.real_toNNReal).mpr hsmul
  have hmom : ∫ x : ℝ, x ^ 2 ∂μ_opt = u := by
    have hlaw : HasLaw (id : ℝ → ℝ) μ_opt μ_opt := ⟨aemeasurable_id, Measure.map_id⟩
    exact integral_sq_optimalInputPDF_optimalLambda hu hv hlaw
  have hval :
      shannonDiffEntropy (channelOutputPDFOfCDF v (ProbabilityTheory.cdf μ_opt)) -
          shannonDiffEntropy (uniformNoisePDF v) = uniformChannelCapacity u v :=
    (mutualInfo_measure_eq_uniformChannelCapacity_iff hu hv μ_opt hmemLp hmom.le).mpr rfl
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨⟨μ_opt, hprob, hmemLp, hmom.le, hval.symm⟩, ?_⟩
  rintro R ⟨μ_X, hprob_X, hμ, hmom_X, rfl⟩
  exact mutualInfo_measure_le_uniformChannelCapacity hu hv μ_X hμ hmom_X

private lemma uniformChannelTheta_scale {c : ℝ} (hc : c ≠ 0) (lam v s : ℝ) :
    uniformChannelTheta (lam / c ^ 2) (c * v) (c * s) = uniformChannelTheta lam v s := by
  rw [uniformChannelTheta_def, uniformChannelTheta_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  field_simp [hc]

private lemma uniformChannelOmega_scale {c : ℝ} (hc : c ≠ 0) (lam v s : ℝ) :
    uniformChannelOmega (lam / c ^ 2) (c * v) (c * s) = c ^ 2 * uniformChannelOmega lam v s := by
  rw [uniformChannelOmega_def, uniformChannelOmega_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hexp :
      -(lam / c ^ 2) * (c * s + 2 * (k : ℝ) * (c * v)) ^ 2 =
        -lam * (s + 2 * (k : ℝ) * v) ^ 2 := by
    field_simp [hc]
  rw [hexp]
  ring

private lemma uniformChannelQ_scale {c v lam : ℝ} (hc : 0 < c) (hv : 0 < v) :
    uniformChannelQ (c * v) (lam / c ^ 2) = c ^ 2 * uniformChannelQ v lam := by
  rw [uniformChannelQ_def, uniformChannelQ_def,
    ← intervalIntegral.integral_of_le (by nlinarith : -(c * v) ≤ c * v),
    ← intervalIntegral.integral_of_le (by linarith : -v ≤ v)]
  have hch :
      ∫ s in (-(c * v))..(c * v),
          uniformChannelOmega (lam / c ^ 2) (c * v) s /
            uniformChannelTheta (lam / c ^ 2) (c * v) s =
        c * ∫ s in (-v)..v,
          uniformChannelOmega (lam / c ^ 2) (c * v) (c * s) /
            uniformChannelTheta (lam / c ^ 2) (c * v) (c * s) := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ uniformChannelOmega (lam / c ^ 2) (c * v) t /
        uniformChannelTheta (lam / c ^ 2) (c * v) t)
      (a := -v) (b := v) (c := c) hc.ne'
    rw [mul_neg, smul_eq_mul] at h
    have h' := congrArg (c * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h'
    exact h'.symm
  rw [hch]
  have hcongr :
      (∫ s in (-v)..v,
        uniformChannelOmega (lam / c ^ 2) (c * v) (c * s) /
          uniformChannelTheta (lam / c ^ 2) (c * v) (c * s)) =
        c ^ 2 * ∫ s in (-v)..v, uniformChannelOmega lam v s / uniformChannelTheta lam v s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [uniformChannelOmega_scale hc.ne', uniformChannelTheta_scale hc.ne', mul_div_assoc]
  rw [hcongr]
  field_simp [hc.ne', hv.ne']

private lemma optimalLambda_mul_sq {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    optimalLambda (c ^ 2 * u) (c * v) = optimalLambda u v / c ^ 2 := by
  have hlam : 0 < optimalLambda u v / c ^ 2 :=
    div_pos (optimalLambda_pos hu hv) (sq_pos_of_pos hc)
  have hQ : uniformChannelQ (c * v) (optimalLambda u v / c ^ 2) =
      c ^ 2 * u + (c * v) ^ 2 / 3 := by
    rw [uniformChannelQ_scale hc hv, uniformChannelQ_optimalLambda hu hv]
    ring
  exact (eq_optimalLambda_of_uniformChannelQ_eq (mul_pos (sq_pos_of_pos hc) hu)
    (mul_pos hc hv) hlam hQ).symm

/-- Signal-to-noise ratio (SNR) scale invariance (Section 2): for $c, u, v > 0$,
$C(c^2 u, c v) = C(u, v)$, so the capacity depends on $(u, v)$ only through the signal-to-noise
ratio $u / v^2$. -/
theorem uniformChannelCapacity_mul_sq {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    uniformChannelCapacity (c ^ 2 * u) (c * v) = uniformChannelCapacity u v := by
  rw [uniformChannelCapacity_eq (mul_pos (sq_pos_of_pos hc) hu) (mul_pos hc hv),
    uniformChannelCapacity_eq hu hv, optimalLambda_mul_sq hc hu hv]
  have hterm1 :
      optimalLambda u v / c ^ 2 * (c ^ 2 * u + (c * v) ^ 2 / 3) =
        optimalLambda u v * (u + v ^ 2 / 3) := by
    field_simp [hc.ne']
  have hterm2 :
      (2 * (c * v))⁻¹ * ∫ s in Set.Ico (-(c * v)) (c * v),
          Real.log (uniformChannelTheta (optimalLambda u v / c ^ 2) (c * v) s) =
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v,
          Real.log (uniformChannelTheta (optimalLambda u v) v s) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith : -(c * v) ≤ c * v),
      ← intervalIntegral.integral_of_le (by linarith : -v ≤ v)]
    have hch :
        ∫ s in (-(c * v))..(c * v),
            Real.log (uniformChannelTheta (optimalLambda u v / c ^ 2) (c * v) s) =
          c * ∫ s in (-v)..v,
            Real.log (uniformChannelTheta (optimalLambda u v / c ^ 2) (c * v) (c * s)) := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ Real.log (uniformChannelTheta (optimalLambda u v / c ^ 2) (c * v) t))
        (a := -v) (b := v) (c := c) hc.ne'
      rw [mul_neg, smul_eq_mul] at h
      have h' := congrArg (c * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h'
      exact h'.symm
    rw [hch]
    have hcongr :
        (∫ s in (-v)..v,
          Real.log (uniformChannelTheta (optimalLambda u v / c ^ 2) (c * v) (c * s))) =
          ∫ s in (-v)..v, Real.log (uniformChannelTheta (optimalLambda u v) v s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [uniformChannelTheta_scale hc.ne']
    rw [hcongr]
    field_simp [hc.ne', hv.ne']
  rw [hterm1, hterm2]

end MainCapacityTheorem

end Papers.arxiv_2607_14352
end
