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

public import Papers.arxiv_2607_14352.Defs

/-!
# Capacity-Achieving Input CDF and Density for Uniform Noise Channels

This module formalizes the regularity, cumulative distribution function, density identification,
and channel pushforward properties of the candidate optimal input distribution `(F_λ, f_X)` for the
additive uniform noise channel `Y = X + Z_v` with `Z_v ~ Unif([-v, v))` (`λ > 0`, `v > 0`):

1. **Summability and discrete Gaussian CDF representation of `optimalInputCDF`**:
   summability of `j ↦ optimalOutputPDF lam v (x - v - 2 * j * v)`, the global quotient formula
   `optimalInputCDF lam v x = (∑' j : ℕ, exp (-λ (x - v - 2jv)^2)) / Θ_{λ, v}(x - v)`, the
   lower-tail discrete Gaussian lattice PMF sum `∑_{k ≤ K} p_{k, λ}(s)`, and the bridge to
   `TauCeti.Probability.discreteGaussianMeasure`.
2. **Channel pushforward identity**:
   `channelOutputPDFOfCDF v (optimalInputCDF lam v) y = optimalOutputPDF lam v y` and the finite-
   difference form `(2v)⁻¹ (F_λ(y + v) - F_λ(y - v)) = g_{λ, v}(y)`.
3. **Global differentiability and derivative formula `F_λ'(x) = f_X(x)`**:
   termwise differentiation of the numerator and denominator series in `F_λ = N / D`, quotient rule
   simplification via antisymmetric cancellation on `k, j ≤ K` to `HasDerivAt F_λ (f_X x) x` for
   every `x : ℝ`, continuity of `F_λ` and `f_X`, strict positivity of `f_X`, and strict
   monotonicity of `F_λ`.
4. **Limits at `±∞`, `ProbabilityTheory.IsCdf`, density identification, and convolution**:
   asymptotic limits `0` at `-∞` and `1` at `+∞` via sandwiching against lattice translates
   `v + 2Kv` and discrete Gaussian CDF limits, `ProbabilityTheory.IsCdf (optimalInputCDF lam v)`,
   integrability and unit integral of `optimalInputPDF lam v`, `IsProbabilityDensity`, the
   Fundamental Theorem of Calculus `F_λ(x) = ∫ t in Iic x, f_X(t)`, identification with
   `ProbabilityTheory.cdf (volume.withDensity (ofReal ∘ f_X))`, and the convolution identity
   `densityConv f_X (uniformNoisePDF v) = optimalOutputPDF lam v`.

## Main declarations

- `Papers.«arxiv-2607.14352».summable_optimalOutputPDF_shift`,
  `Papers.«arxiv-2607.14352».optimalInputCDF_eq_div_theta`,
  `Papers.«arxiv-2607.14352».optimalInputCDF_eq_tsum_le`,
  `Papers.«arxiv-2607.14352».optimalInputCDF_eq_discreteGaussianMeasure_real_Iic`,
  `Papers.«arxiv-2607.14352».optimalInputCDF_pos`,
  `Papers.«arxiv-2607.14352».optimalInputCDF_lt_one`.
- `Papers.«arxiv-2607.14352».channelOutputPDFOfCDF_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».sub_optimalInputCDF_eq_two_mul_optimalOutputPDF`.
- `Papers.«arxiv-2607.14352».hasDerivAt_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».deriv_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».continuous_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».continuous_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».optimalInputPDF_pos`,
  `Papers.«arxiv-2607.14352».optimalInputPDF_nonneg`,
  `Papers.«arxiv-2607.14352».strictMono_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».monotone_optimalInputCDF`.
- `Papers.«arxiv-2607.14352».tendsto_optimalInputCDF_atBot`,
  `Papers.«arxiv-2607.14352».tendsto_optimalInputCDF_atTop`,
  `Papers.«arxiv-2607.14352».isCdf_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».integrable_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».integral_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».isProbabilityDensity_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».optimalInputCDF_eq_setIntegral_Iic`,
  `Papers.«arxiv-2607.14352».cdf_withDensity_optimalInputPDF`,
  `Papers.«arxiv-2607.14352».measure_optimalInputCDF_eq_withDensity`,
  `Papers.«arxiv-2607.14352».absolutelyContinuous_measure_optimalInputCDF`,
  `Papers.«arxiv-2607.14352».densityConv_optimalInputPDF_uniformNoisePDF`.

## Source correspondence

- `main.tex`, `\label{lem:Flam}`, `\label{eqn:Flambda}`,
  `\label{eqn:fX}`, `\label{eqn:Flam}`, and `\label{eqn:deriv}`: all declarations in this
  module.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Summability and Discrete Gaussian Representations of `optimalInputCDF` -/

section SeriesAndRepresentations

private def natEquivIntLe (K : ℤ) : ℕ ≃ {k : ℤ // k ≤ K} where
  toFun j := ⟨K - (j : ℤ), by omega⟩
  invFun k := (K - k.1).toNat
  left_inv j := by simp
  right_inv k := by
    ext
    dsimp only
    have hk : k.1 ≤ K := k.2
    omega

private lemma natEquivIntLe_apply (K : ℤ) (j : ℕ) :
    (natEquivIntLe K j).1 = K - (j : ℤ) := rfl

private lemma summable_exp_neg_mul_shift {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    Summable (fun j : ℕ ↦ Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2)) := by
  have hinj : Function.Injective (fun j : ℕ ↦ -(j : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (neg_injective h)
  refine ((summable_uniformChannelTheta_term hlam hv (x - v)).comp_injective hinj).congr
    fun j ↦ ?_
  simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast]
  ring_nf

/-- For $\lambda > 0$, $v > 0$, and $x \in \mathbb{R}$, the shifted series
$j \mapsto g_{\lambda, v}(x - v - 2jv)$ over $j \in \mathbb{N}$ is summable. -/
theorem summable_optimalOutputPDF_shift {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    Summable (fun j : ℕ ↦ optimalOutputPDF lam v (x - v - 2 * (j : ℝ) * v)) := by
  have harith (j : ℕ) :
      x - v - 2 * (j : ℝ) * v = (x - v) + 2 * ((-(j : ℤ) : ℤ) : ℝ) * v := by
    push_cast
    ring
  have hrew : (fun j : ℕ ↦ optimalOutputPDF lam v (x - v - 2 * (j : ℝ) * v)) =
      fun j : ℕ ↦ Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2) /
        (2 * v * uniformChannelTheta lam v (x - v)) := by
    funext j
    rw [optimalOutputPDF_eq_div_theta, harith j, uniformChannelTheta_add_two_mul, ← harith j]
  rw [hrew]
  exact (summable_exp_neg_mul_shift hlam hv x).div_const _

/-- Global quotient representation
$F_\lambda(x) = \bigl(\sum_{j=0}^\infty \exp(-\lambda (x - v - 2jv)^2)\bigr) /
  \Theta_{\lambda, v}(x - v)$
valid for every $x \in \mathbb{R}$ when $\lambda > 0$ and $v > 0$. -/
theorem optimalInputCDF_eq_div_theta {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    optimalInputCDF lam v x =
      (∑' j : ℕ, Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2)) /
        uniformChannelTheta lam v (x - v) := by
  have h2v : 2 * v ≠ 0 := by positivity
  have htheta : uniformChannelTheta lam v (x - v) ≠ 0 :=
    (uniformChannelTheta_pos hlam hv (x - v)).ne'
  have harith (j : ℕ) :
      x - v - 2 * (j : ℝ) * v = (x - v) + 2 * ((-(j : ℤ) : ℤ) : ℝ) * v := by
    push_cast
    ring
  have hrew : (fun j : ℕ ↦ optimalOutputPDF lam v (x - v - 2 * (j : ℝ) * v)) =
      fun j : ℕ ↦ Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2) /
        (2 * v * uniformChannelTheta lam v (x - v)) := by
    funext j
    rw [optimalOutputPDF_eq_div_theta, harith j, uniformChannelTheta_add_two_mul, ← harith j]
  rw [optimalInputCDF_def, hrew, tsum_div_const]
  field_simp [h2v, htheta]

/-- Whenever $x - v = s + 2Kv$ with $K \in \mathbb{Z}$, $\lambda > 0$, and $v > 0$, the input
cumulative distribution function satisfies $F_\lambda(x) = \sum_{k \le K} p_{k, \lambda}(s)$. -/
theorem optimalInputCDF_eq_tsum_le {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) {x s : ℝ} {K : ℤ}
    (hx : x - v = s + 2 * (K : ℝ) * v) :
    optimalInputCDF lam v x = ∑' k : {k : ℤ // k ≤ K}, uniformChannelLatticePMF lam v s k.1 := by
  rw [optimalInputCDF_eq_div_theta hlam hv x, hx, uniformChannelTheta_add_two_mul, ← tsum_div_const]
  have hterm : (fun j : ℕ ↦
      Real.exp (-lam * (s + 2 * (K : ℝ) * v - 2 * (j : ℝ) * v) ^ 2) /
        uniformChannelTheta lam v s) =
      fun j : ℕ ↦ uniformChannelLatticePMF lam v s (natEquivIntLe K j).1 := by
    funext j
    rw [uniformChannelLatticePMF_def, natEquivIntLe_apply]
    congr 3
    push_cast
    ring
  rw [hterm]
  exact (natEquivIntLe K).tsum_eq (fun k : {k : ℤ // k ≤ K} ↦ uniformChannelLatticePMF lam v s k.1)

/-- Bridge from `optimalInputCDF` to the discrete Gaussian measure on $\mathbb{Z}$: whenever
$x - v = s + 2Kv$ with $K \in \mathbb{Z}$, $\lambda > 0$, and $v > 0$, $F_\lambda(x)$ equals the
cumulative mass on $(-\infty, K]$ of `TauCeti.Probability.discreteGaussianMeasure` with center
$-s / (2v)$ and width $1 / (2v\sqrt{2\lambda})$. -/
theorem optimalInputCDF_eq_discreteGaussianMeasure_real_Iic {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) {x s : ℝ} {K : ℤ} (hx : x - v = s + 2 * (K : ℝ) * v) :
    optimalInputCDF lam v x =
      (TauCeti.Probability.discreteGaussianMeasure (-s / (2 * v))
        (1 / (2 * v * Real.sqrt (2 * lam)))).real (Set.Iic K) := by
  have hσ : 0 < 1 / (2 * v * Real.sqrt (2 * lam)) := by positivity
  rw [optimalInputCDF_eq_tsum_le hlam hv hx,
    TauCeti.Probability.discreteGaussianMeasure_real_Iic (-s / (2 * v)) hσ K]
  change ∑' k : Set.Iic K, uniformChannelLatticePMF lam v s k.1 = _
  rw [tsum_subtype (Set.Iic K) (uniformChannelLatticePMF lam v s)]
  refine tsum_congr fun n ↦ ?_
  simp only [Set.indicator_apply, Set.mem_Iic]
  split_ifs with hn
  · rw [uniformChannelLatticePMF_eq_discreteGaussianWeightReal hlam hv s n,
      TauCeti.Probability.discreteGaussianWeightReal_def]
  · rfl

/-- Strict positivity $0 < F_\lambda(x)$ for $\lambda > 0$, $v > 0$, and $x \in \mathbb{R}$. -/
theorem optimalInputCDF_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    0 < optimalInputCDF lam v x := by
  have hσ : 0 < 1 / (2 * v * Real.sqrt (2 * lam)) := by positivity
  rw [optimalInputCDF_eq_discreteGaussianMeasure_real_Iic hlam hv
    (periodicResidue_add_two_mul_quotient v (x - v)).symm]
  exact TauCeti.Probability.discreteGaussianMeasure_real_Iic_pos _ hσ _

/-- Strict upper bound $F_\lambda(x) < 1$ for $\lambda > 0$, $v > 0$, and $x \in \mathbb{R}$. -/
theorem optimalInputCDF_lt_one {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    optimalInputCDF lam v x < 1 := by
  have hσ : 0 < 1 / (2 * v * Real.sqrt (2 * lam)) := by positivity
  rw [optimalInputCDF_eq_discreteGaussianMeasure_real_Iic hlam hv
    (periodicResidue_add_two_mul_quotient v (x - v)).symm]
  exact TauCeti.Probability.discreteGaussianMeasure_real_Iic_lt_one _ hσ _

end SeriesAndRepresentations

/-! ### 2. Channel Pushforward Identity -/

section PushforwardIdentity

/-- Finite-difference pushforward identity
$(2v)^{-1} (F_\lambda(y + v) - F_\lambda(y - v)) = g_{\lambda, v}(y)$ for $\lambda > 0$, $v > 0$,
and $y \in \mathbb{R}$. -/
theorem sub_optimalInputCDF_eq_two_mul_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (y : ℝ) :
    (2 * v)⁻¹ * (optimalInputCDF lam v (y + v) - optimalInputCDF lam v (y - v)) =
      optimalOutputPDF lam v y := by
  let f : ℕ → ℝ := fun j ↦ optimalOutputPDF lam v (y - 2 * (j : ℝ) * v)
  have hf_sum : Summable f := by
    simpa only [f, add_sub_cancel_right] using summable_optimalOutputPDF_shift hlam hv (y + v)
  have hplus : optimalInputCDF lam v (y + v) = 2 * v * ∑' j : ℕ, f j := by
    rw [optimalInputCDF_def]
    congr 1
    refine tsum_congr fun j ↦ ?_
    dsimp only [f]
    ring_nf
  have hminus : optimalInputCDF lam v (y - v) = 2 * v * ∑' j : ℕ, f (j + 1) := by
    rw [optimalInputCDF_def]
    congr 1
    refine tsum_congr fun j ↦ ?_
    dsimp only [f]
    push_cast
    ring_nf
  have hsplit : ∑' j : ℕ, f j = f 0 + ∑' j : ℕ, f (j + 1) := hf_sum.tsum_eq_zero_add
  have hf0 : f 0 = optimalOutputPDF lam v y := by simp [f]
  rw [hplus, hminus, hsplit, hf0]
  have hv_ne : v ≠ 0 := hv.ne'
  field_simp [hv_ne]
  ring

/-- The channel output density operator applied to `optimalInputCDF lam v` recovers
`optimalOutputPDF lam v` for $\lambda > 0$ and $v > 0$. -/
theorem channelOutputPDFOfCDF_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (y : ℝ) :
    channelOutputPDFOfCDF v (optimalInputCDF lam v) y = optimalOutputPDF lam v y := by
  rw [channelOutputPDFOfCDF_def]
  exact sub_optimalInputCDF_eq_two_mul_optimalOutputPDF hlam hv y

end PushforwardIdentity

/-! ### 3. Differentiability of `F_λ` and Derivative Formula `F_λ'(x) = f_X(x)` -/

section DifferentiabilityAndDerivative

private noncomputable def numTerm (lam v : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2)

private noncomputable def numDerivTerm (lam v : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  -2 * lam * (x - v - 2 * (j : ℝ) * v) * Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2)

private noncomputable def numSeries (lam v x : ℝ) : ℝ :=
  ∑' j : ℕ, numTerm lam v j x

private noncomputable def numDerivSeries (lam v x : ℝ) : ℝ :=
  ∑' j : ℕ, numDerivTerm lam v j x

private noncomputable def denDerivSeries (lam v x : ℝ) : ℝ :=
  ∑' m : ℤ,
    -2 * lam * (x - v + 2 * (m : ℝ) * v) * Real.exp (-lam * (x - v + 2 * (m : ℝ) * v) ^ 2)

private noncomputable def numDerivBound (lam v x₀ : ℝ) (j : ℕ) : ℝ :=
  2 * lam * Real.exp lam *
    (2 * Real.exp (-(lam / 2) * (x₀ - v - 2 * (j : ℝ) * v) ^ 2) +
      (x₀ - v - 2 * (j : ℝ) * v) ^ 2 *
        Real.exp (-(lam / 2) * (x₀ - v - 2 * (j : ℝ) * v) ^ 2))

private lemma summable_numDerivBound {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    Summable (numDerivBound lam v x₀) := by
  have hinj : Function.Injective (fun j : ℕ ↦ -(j : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (neg_injective h)
  have h0 : Summable (fun j : ℕ ↦
      Real.exp (-(lam / 2) * (x₀ - v - 2 * (j : ℝ) * v) ^ 2)) := by
    refine ((summable_uniformChannelTheta_term (half_pos hlam) hv (x₀ - v)).comp_injective
      hinj).congr fun j ↦ ?_
    simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast]
    ring_nf
  have h2 : Summable (fun j : ℕ ↦
      (x₀ - v - 2 * (j : ℝ) * v) ^ 2 *
        Real.exp (-(lam / 2) * (x₀ - v - 2 * (j : ℝ) * v) ^ 2)) := by
    refine ((summable_uniformChannelOmega_term (half_pos hlam) hv (x₀ - v)).comp_injective
      hinj).congr fun j ↦ ?_
    simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast]
    ring_nf
  exact ((h0.mul_left 2).add h2).mul_left (2 * lam * Real.exp lam)

private lemma norm_numDerivTerm_le {lam v : ℝ} (hlam : 0 < lam) (x₀ : ℝ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (x₀ - 1) (x₀ + 1)) :
    ‖numDerivTerm lam v j x‖ ≤ numDerivBound lam v x₀ j := by
  have hxx : |x₀ - x| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set a : ℝ := x - v - 2 * (j : ℝ) * v
  set a₀ : ℝ := x₀ - v - 2 * (j : ℝ) * v
  have ha_sub : a = a₀ + (x - x₀) := by dsimp only [a, a₀]; ring
  have ha_abs : |a| ≤ 2 + a₀ ^ 2 := by
    have h1 : |a| ≤ |a₀| + |x - x₀| := by rw [ha_sub]; exact abs_add_le _ _
    have h2 : |x - x₀| < 1 := by rwa [abs_sub_comm]
    have h3 : |a₀| ≤ 1 + a₀ ^ 2 := by
      nlinarith [sq_abs a₀, sq_nonneg (|a₀| - 1), abs_nonneg a₀]
    linarith
  have hexp_le : Real.exp (-lam * a ^ 2) ≤ Real.exp lam * Real.exp (-(lam / 2) * a₀ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsq : a₀ ^ 2 ≤ 2 * a ^ 2 + 2 := by
      have ha₀ : a₀ = a + (x₀ - x) := by dsimp only [a, a₀]; ring
      have hx2 : (x₀ - x) ^ 2 ≤ 1 := by
        nlinarith [abs_lt.mp hxx]
      nlinarith [sq_nonneg (a - (x₀ - x)), ha₀]
    nlinarith
  rw [numDerivTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos two_pos, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
  calc 2 * lam * |a| * Real.exp (-lam * a ^ 2)
      ≤ 2 * lam * (2 + a₀ ^ 2) * (Real.exp lam * Real.exp (-(lam / 2) * a₀ ^ 2)) := by
        gcongr
    _ = numDerivBound lam v x₀ j := by
        rw [numDerivBound]
        ring

private lemma hasDerivAt_numDerivTerm (lam v : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (numTerm lam v j) (numDerivTerm lam v j x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - v - 2 * (j : ℝ) * v) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const v).sub_const (2 * (j : ℝ) * v)
  have h2 := ((h1.fun_pow 2).const_mul (-lam)).exp
  refine h2.congr_deriv ?_
  rw [numDerivTerm]
  simp only [Nat.cast_ofNat, mul_one]
  ring

private lemma hasDerivAt_numSeries {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    HasDerivAt (numSeries lam v) (numDerivSeries lam v x₀) x₀ := by
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected (summable_numDerivBound hlam hv x₀)
    isOpen_Ioo isPreconnected_Ioo (fun j x _ ↦ hasDerivAt_numDerivTerm lam v j x)
    (fun j x hx ↦ norm_numDerivTerm_le hlam x₀ j hx) hx₀
    (summable_exp_neg_mul_shift hlam hv x₀) hx₀

private lemma continuous_numDerivSeries {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (numDerivSeries lam v) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hcont : ContinuousOn (numDerivSeries lam v) (Set.Ioo (x₀ - 1) (x₀ + 1)) := by
    refine continuousOn_tsum (fun j ↦ ?_) (summable_numDerivBound hlam hv x₀)
      (fun j x hx ↦ norm_numDerivTerm_le hlam x₀ j hx)
    have hfun : numDerivTerm lam v j = fun x : ℝ ↦
        -2 * lam * (x - v - 2 * (j : ℝ) * v) *
          Real.exp (-lam * (x - v - 2 * (j : ℝ) * v) ^ 2) := rfl
    rw [hfun]
    exact Continuous.continuousOn (by fun_prop)
  exact hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

private lemma hasDerivAt_theta_sub {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun y ↦ uniformChannelTheta lam v (y - v)) (denDerivSeries lam v x) x := by
  let σ : ℝ := 1 / (2 * v * Real.sqrt (2 * lam))
  have h2lam : 0 < 2 * lam := by positivity
  have hv_ne : v ≠ 0 := hv.ne'
  have hφ : HasDerivAt (fun y : ℝ ↦ -(y - v) / (2 * v)) (-1 / (2 * v)) x := by
    have h := (((hasDerivAt_id x).sub_const v).neg).div_const (2 * v)
    refine h.congr_deriv ?_
    ring
  have hG := HasDerivAt.comp x (Real.hasDerivAt_gaussianLatticeSum (-(x - v) / (2 * v)) σ) hφ
  rw [Function.comp_def] at hG
  have hfun : (fun y : ℝ ↦ uniformChannelTheta lam v (y - v)) =
      fun y : ℝ ↦ Real.gaussianLatticeSum (-(y - v) / (2 * v)) σ :=
    funext fun y ↦ uniformChannelTheta_eq_gaussianLatticeSum hlam hv (y - v)
  rw [hfun]
  refine hG.congr_deriv ?_
  rw [← tsum_mul_right, denDerivSeries]
  refine tsum_congr fun m ↦ ?_
  rw [← neg_mul_add_two_mul_sq_eq_neg_sub_sq_div hlam hv (x - v) m]
  dsimp only [σ]
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h2lam.le]
  field_simp [hv_ne, h2lam.ne']
  ring

private lemma continuous_denDerivSeries {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (denDerivSeries lam v) := by
  have heq : denDerivSeries lam v = deriv (fun y ↦ uniformChannelTheta lam v (y - v)) :=
    funext fun x ↦ (hasDerivAt_theta_sub hlam hv x).deriv.symm
  rw [heq]
  have hcd : ContDiff ℝ 1 (fun y : ℝ ↦ uniformChannelTheta lam v (y - v)) :=
    (contDiff_uniformChannelTheta_right hlam hv).comp (contDiff_id.sub contDiff_const)
  exact hcd.continuous_deriv_one

private def splitProdEquiv (K : ℤ) :
    {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} ⊕ {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ≃
      {k : ℤ // k ≤ K} × ℤ where
  toFun
    | Sum.inl p => (⟨p.1.1, p.2.1⟩, p.1.2)
    | Sum.inr p => (⟨p.1.1, p.2.1⟩, p.1.2)
  invFun q :=
    if h : q.2 ≤ K then Sum.inl ⟨(q.1.1, q.2), q.1.2, h⟩
    else Sum.inr ⟨(q.1.1, q.2), q.1.2, not_le.mp h⟩
  left_inv
    | Sum.inl p => by simp [p.2.2]
    | Sum.inr p => by simp [not_le_of_gt p.2.2]
  right_inv q := by
    dsimp only
    split_ifs <;> rfl

private lemma summable_lattice_weighted_norm {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    Summable (fun j : ℤ ↦
      ‖(s + 2 * (j : ℝ) * v) * Real.exp (-lam * (s + 2 * (j : ℝ) * v) ^ 2)‖) := by
  refine ((summable_uniformChannelTheta_term hlam hv s).add
    (summable_uniformChannelOmega_term hlam hv s)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
  set aj : ℝ := s + 2 * (j : ℝ) * v
  set wj : ℝ := Real.exp (-lam * aj ^ 2)
  have hw_nn : 0 ≤ wj := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  have ha_le : |aj| ≤ 1 + aj ^ 2 := by
    nlinarith [sq_abs aj, sq_nonneg (|aj| - 1), abs_nonneg aj]
  calc |aj| * wj ≤ (1 + aj ^ 2) * wj := mul_le_mul_of_nonneg_right ha_le hw_nn
    _ = wj + aj ^ 2 * wj := by ring

private lemma tsum_antisymm_le_eq_zero (lam v s : ℝ) (K : ℤ) :
    (∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K},
      -2 * lam * ((s + 2 * (p.1.1 : ℝ) * v) - (s + 2 * (p.1.2 : ℝ) * v)) *
        (Real.exp (-lam * (s + 2 * (p.1.1 : ℝ) * v) ^ 2) *
          Real.exp (-lam * (s + 2 * (p.1.2 : ℝ) * v) ^ 2))) = 0 := by
  let eSwap : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} ≃ {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let S : ℝ := ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K},
    -2 * lam * ((s + 2 * (p.1.1 : ℝ) * v) - (s + 2 * (p.1.2 : ℝ) * v)) *
      (Real.exp (-lam * (s + 2 * (p.1.1 : ℝ) * v) ^ 2) *
        Real.exp (-lam * (s + 2 * (p.1.2 : ℝ) * v) ^ 2))
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← eSwap.tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun p ↦ ?_
    simp only [eSwap, Equiv.coe_fn_mk]
    ring
  linarith

private lemma mul_sub_mul_factor (c A B C D : ℝ) :
    (c * A) * B - C * (c * D) = c * (A * B - C * D) := by
  ring

private lemma mul_div_sq_eq (c T D : ℝ) : (c * T) / D ^ 2 = (c / D ^ 2) * T := by
  ring

private lemma tsum_split_prod_le {K : ℤ} {G : ℤ → ℤ → ℝ}
    (hG : Summable (fun q : {k : ℤ // k ≤ K} × ℤ ↦ G q.1.1 q.2)) :
    (∑' q : {k : ℤ // k ≤ K} × ℤ, G q.1.1 q.2) =
      (∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K}, G p.1.1 p.1.2) +
        (∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2}, G p.1.1 p.1.2) ∧
    Summable (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦ G p.1.1 p.1.2) := by
  have hsum_eq :
      Summable (Sum.elim
        (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} ↦ G p.1.1 p.1.2)
        (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦ G p.1.1 p.1.2)) := by
    refine ((splitProdEquiv K).summable_iff.mpr hG).congr ?_
    rintro (p | p) <;> rfl
  have h_inl : Summable (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} ↦ G p.1.1 p.1.2) :=
    hsum_eq.comp_injective Sum.inl_injective
  have h_inr : Summable (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦ G p.1.1 p.1.2) :=
    hsum_eq.comp_injective Sum.inr_injective
  refine ⟨?_, h_inr⟩
  rw [← (splitProdEquiv K).tsum_eq]
  have hcongr :
      (fun x : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} ⊕ {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦
        G (splitProdEquiv K x).1.1 (splitProdEquiv K x).2) =
      Sum.elim
        (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K} ↦ G p.1.1 p.1.2)
        (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦ G p.1.1 p.1.2) := by
    funext x
    rcases x with p | p <;> rfl
  rw [hcongr]
  exact Summable.tsum_sum h_inl h_inr

private lemma numSeries_eq_tsum_le {lam v x s : ℝ} {K : ℤ}
    (hx : x - v = s + 2 * (K : ℝ) * v) :
    numSeries lam v x =
      ∑' k : {k : ℤ // k ≤ K}, Real.exp (-lam * (s + 2 * (k.1 : ℝ) * v) ^ 2) := by
  rw [numSeries]
  have hterm : (fun j : ℕ ↦ numTerm lam v j x) =
      fun j : ℕ ↦ Real.exp (-lam * (s + 2 * ((natEquivIntLe K j).1 : ℝ) * v) ^ 2) := by
    funext j
    rw [numTerm, natEquivIntLe_apply, hx]
    congr 2
    push_cast
    ring
  rw [hterm]
  exact (natEquivIntLe K).tsum_eq
    (fun k : {k : ℤ // k ≤ K} ↦ Real.exp (-lam * (s + 2 * (k.1 : ℝ) * v) ^ 2))

private lemma numDerivSeries_eq_tsum_le {lam v x s : ℝ} {K : ℤ}
    (hx : x - v = s + 2 * (K : ℝ) * v) :
    numDerivSeries lam v x =
      (-2 * lam) *
        ∑' k : {k : ℤ // k ≤ K},
          (s + 2 * (k.1 : ℝ) * v) * Real.exp (-lam * (s + 2 * (k.1 : ℝ) * v) ^ 2) := by
  rw [numDerivSeries, ← tsum_mul_left]
  have hterm : (fun j : ℕ ↦ numDerivTerm lam v j x) =
      fun j : ℕ ↦
        (-2 * lam) * ((s + 2 * ((natEquivIntLe K j).1 : ℝ) * v) *
          Real.exp (-lam * (s + 2 * ((natEquivIntLe K j).1 : ℝ) * v) ^ 2)) := by
    funext j
    rw [numDerivTerm, natEquivIntLe_apply, hx]
    have harith : (s + 2 * (K : ℝ) * v - 2 * (j : ℝ) * v) =
        s + 2 * ((K - (j : ℤ) : ℤ) : ℝ) * v := by
      push_cast
      ring
    rw [harith]
    ring
  rw [hterm]
  exact (natEquivIntLe K).tsum_eq (fun k : {k : ℤ // k ≤ K} ↦
    (-2 * lam) * ((s + 2 * (k.1 : ℝ) * v) * Real.exp (-lam * (s + 2 * (k.1 : ℝ) * v) ^ 2)))

private lemma denDerivSeries_eq_tsum {lam v x s : ℝ} {K : ℤ}
    (hx : x - v = s + 2 * (K : ℝ) * v) :
    denDerivSeries lam v x =
      (-2 * lam) *
        ∑' j : ℤ, (s + 2 * (j : ℝ) * v) * Real.exp (-lam * (s + 2 * (j : ℝ) * v) ^ 2) := by
  rw [denDerivSeries, ← tsum_mul_left]
  have hterm : (fun m : ℤ ↦
      -2 * lam * (x - v + 2 * (m : ℝ) * v) * Real.exp (-lam * (x - v + 2 * (m : ℝ) * v) ^ 2)) =
      fun m : ℤ ↦ (-2 * lam) * ((s + 2 * ((m + K : ℤ) : ℝ) * v) *
        Real.exp (-lam * (s + 2 * ((m + K : ℤ) : ℝ) * v) ^ 2)) := by
    funext m
    rw [hx]
    have harith : s + 2 * (K : ℝ) * v + 2 * (m : ℝ) * v =
        s + 2 * ((m + K : ℤ) : ℝ) * v := by
      push_cast
      ring
    rw [harith]
    ring
  rw [hterm]
  exact (Equiv.addRight K).tsum_eq (fun j : ℤ ↦
    (-2 * lam) * ((s + 2 * (j : ℝ) * v) * Real.exp (-lam * (s + 2 * (j : ℝ) * v) ^ 2)))

private lemma summable_split_and_quotient_of_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {x s : ℝ} {K : ℤ} (hx : x - v = s + 2 * (K : ℝ) * v) :
    (numDerivSeries lam v x * uniformChannelTheta lam v (x - v) -
        numSeries lam v x * denDerivSeries lam v x) /
        uniformChannelTheta lam v (x - v) ^ 2 =
      (4 * lam * v / (uniformChannelTheta lam v s) ^ 2) *
        ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2},
          ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
            Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
              (s + 2 * (p.1.2 : ℝ) * v) ^ 2)) ∧
    Summable (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦
      ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
        Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
          (s + 2 * (p.1.2 : ℝ) * v) ^ 2))) := by
  let a : ℤ → ℝ := fun k ↦ s + 2 * (k : ℝ) * v
  let w : ℤ → ℝ := fun k ↦ Real.exp (-lam * (a k) ^ 2)
  have hw_norm : Summable (fun j : ℤ ↦ ‖w j‖) :=
    (summable_uniformChannelTheta_term hlam hv s).congr fun j ↦
      (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have haw_norm : Summable (fun j : ℤ ↦ ‖a j * w j‖) :=
    summable_lattice_weighted_norm hlam hv s
  have hw_sub_norm : Summable (fun k : {k : ℤ // k ≤ K} ↦ ‖w k.1‖) := hw_norm.subtype _
  have haw_sub_norm : Summable (fun k : {k : ℤ // k ≤ K} ↦ ‖a k.1 * w k.1‖) :=
    haw_norm.subtype _
  have hprod1 : ((∑' k : {k : ℤ // k ≤ K}, a k.1 * w k.1) * ∑' j : ℤ, w j) =
      ∑' q : {k : ℤ // k ≤ K} × ℤ, (a q.1.1 * w q.1.1) * w q.2 :=
    tsum_mul_tsum_of_summable_norm haw_sub_norm hw_norm
  have hprod2 : ((∑' k : {k : ℤ // k ≤ K}, w k.1) * ∑' j : ℤ, a j * w j) =
      ∑' q : {k : ℤ // k ≤ K} × ℤ, w q.1.1 * (a q.2 * w q.2) :=
    tsum_mul_tsum_of_summable_norm hw_sub_norm haw_norm
  have hs1 : Summable (fun q : {k : ℤ // k ≤ K} × ℤ ↦ (a q.1.1 * w q.1.1) * w q.2) :=
    summable_mul_of_summable_norm haw_sub_norm hw_norm
  have hs2 : Summable (fun q : {k : ℤ // k ≤ K} × ℤ ↦ w q.1.1 * (a q.2 * w q.2)) :=
    summable_mul_of_summable_norm hw_sub_norm haw_norm
  let G : ℤ → ℤ → ℝ := fun k j ↦
    -2 * lam * ((s + 2 * (k : ℝ) * v) - (s + 2 * (j : ℝ) * v)) *
      (Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) *
        Real.exp (-lam * (s + 2 * (j : ℝ) * v) ^ 2))
  have hG_sum : Summable (fun q : {k : ℤ // k ≤ K} × ℤ ↦ G q.1.1 q.2) := by
    refine ((hs1.sub hs2).mul_left (-2 * lam)).congr fun q ↦ ?_
    dsimp only [G, a, w]
    ring
  obtain ⟨hsplit_eq, hG_inr⟩ := tsum_split_prod_le hG_sum
  have hD : uniformChannelTheta lam v (x - v) = uniformChannelTheta lam v s := by
    rw [hx, uniformChannelTheta_add_two_mul]
  have hnum_eq :
      numDerivSeries lam v x * uniformChannelTheta lam v (x - v) -
          numSeries lam v x * denDerivSeries lam v x =
        ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2}, G p.1.1 p.1.2 := by
    rw [numSeries_eq_tsum_le hx, numDerivSeries_eq_tsum_le hx,
      denDerivSeries_eq_tsum hx, hD, uniformChannelTheta_def, mul_sub_mul_factor]
    change (-2 * lam) *
        (((∑' k : {k : ℤ // k ≤ K}, a k.1 * w k.1) * ∑' j : ℤ, w j) -
          ((∑' k : {k : ℤ // k ≤ K}, w k.1) * ∑' j : ℤ, a j * w j)) = _
    rw [hprod1, hprod2, ← hs1.tsum_sub hs2, ← tsum_mul_left]
    have hcongr :
        (∑' q : {k : ℤ // k ≤ K} × ℤ,
          (-2 * lam) * ((a q.1.1 * w q.1.1) * w q.2 - w q.1.1 * (a q.2 * w q.2))) =
          ∑' q : {k : ℤ // k ≤ K} × ℤ, G q.1.1 q.2 := by
      refine tsum_congr fun q ↦ ?_
      dsimp only [G, a, w]
      ring
    rw [hcongr, hsplit_eq]
    have hzero : (∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ p.2 ≤ K}, G p.1.1 p.1.2) = 0 :=
      tsum_antisymm_le_eq_zero lam v s K
    rw [hzero, zero_add]
  have hG_inr_eq : (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦ G p.1.1 p.1.2) =
      fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦
        (4 * lam * v) * (((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
          Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
            (s + 2 * (p.1.2 : ℝ) * v) ^ 2))) := by
    funext p
    dsimp only [G]
    rw [← Real.exp_add]
    have hdiff : (s + 2 * (p.1.1 : ℝ) * v) - (s + 2 * (p.1.2 : ℝ) * v) =
        -2 * v * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) := by ring
    have hexp : -lam * (s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
        -lam * (s + 2 * (p.1.2 : ℝ) * v) ^ 2 =
        -lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 + (s + 2 * (p.1.2 : ℝ) * v) ^ 2) := by ring
    rw [hdiff, hexp]
    ring
  have h_inr_sum :
      Summable (fun p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} ↦
        ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
          Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
            (s + 2 * (p.1.2 : ℝ) * v) ^ 2))) := by
    rw [hG_inr_eq] at hG_inr
    have hinv := hG_inr.mul_left (4 * lam * v)⁻¹
    refine hinv.congr fun p ↦ ?_
    have h4 : 4 * lam * v ≠ 0 := by positivity
    field_simp [h4]
  refine ⟨?_, h_inr_sum⟩
  rw [hnum_eq, hG_inr_eq, tsum_mul_left, hD, mul_div_sq_eq]

private lemma summable_split_and_quotient_eq_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (x : ℝ) :
    (numDerivSeries lam v x * uniformChannelTheta lam v (x - v) -
        numSeries lam v x * denDerivSeries lam v x) /
        uniformChannelTheta lam v (x - v) ^ 2 =
      optimalInputPDF lam v x ∧
    Summable (fun p : {p : ℤ × ℤ //
        p.1 ≤ periodicQuotient v (x - v) ∧ periodicQuotient v (x - v) < p.2} ↦
      ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
        Real.exp (-lam * ((periodicResidue v (x - v) + 2 * (p.1.1 : ℝ) * v) ^ 2 +
          (periodicResidue v (x - v) + 2 * (p.1.2 : ℝ) * v) ^ 2))) := by
  have hx := (periodicResidue_add_two_mul_quotient v (x - v)).symm
  have hres := summable_split_and_quotient_of_eq hlam hv hx
  refine ⟨?_, hres.2⟩
  rw [hres.1, optimalInputPDF_def]

/-- Global differentiability of `optimalInputCDF lam v` with derivative `optimalInputPDF lam v x`
at every $x \in \mathbb{R}$ when $\lambda > 0$ and $v > 0$. -/
theorem hasDerivAt_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (optimalInputCDF lam v) (optimalInputPDF lam v x) x := by
  have hfun : optimalInputCDF lam v =
      fun y ↦ numSeries lam v y / uniformChannelTheta lam v (y - v) :=
    funext fun y ↦ optimalInputCDF_eq_div_theta hlam hv y
  rw [hfun]
  have hdiv := (hasDerivAt_numSeries hlam hv x).div (hasDerivAt_theta_sub hlam hv x)
    (uniformChannelTheta_pos hlam hv (x - v)).ne'
  rwa [(summable_split_and_quotient_eq_optimalInputPDF hlam hv x).1] at hdiv

/-- Exact derivative identity $F_\lambda'(x) = f_X(x)$ for all $\lambda > 0$, $v > 0$, and
$x \in \mathbb{R}$. -/
theorem deriv_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    deriv (optimalInputCDF lam v) x = optimalInputPDF lam v x :=
  (hasDerivAt_optimalInputCDF hlam hv x).deriv

/-- Global continuity of `optimalInputCDF lam v` for $\lambda > 0$ and $v > 0$. -/
theorem continuous_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (optimalInputCDF lam v) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_optimalInputCDF hlam hv x).continuousAt

/-- Global continuity of `optimalInputPDF lam v` for $\lambda > 0$ and $v > 0$. -/
theorem continuous_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (optimalInputPDF lam v) := by
  have heq : optimalInputPDF lam v = fun x : ℝ ↦
      (numDerivSeries lam v x * uniformChannelTheta lam v (x - v) -
          numSeries lam v x * denDerivSeries lam v x) /
        uniformChannelTheta lam v (x - v) ^ 2 :=
    funext fun x ↦ (summable_split_and_quotient_eq_optimalInputPDF hlam hv x).1.symm
  rw [heq]
  have hN : Continuous (numSeries lam v) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_numSeries hlam hv x).continuousAt
  have hD : Continuous (fun x : ℝ ↦ uniformChannelTheta lam v (x - v)) :=
    (continuous_uniformChannelTheta_right hlam hv).comp (continuous_id.sub continuous_const)
  refine ((continuous_numDerivSeries hlam hv).mul hD |>.sub
    (hN.mul (continuous_denDerivSeries hlam hv))).div (hD.pow 2) fun x ↦ ?_
  exact pow_ne_zero 2 (uniformChannelTheta_pos hlam hv (x - v)).ne'

/-- Strict positivity $0 < f_X(x)$ for $\lambda > 0$, $v > 0$, and $x \in \mathbb{R}$. -/
theorem optimalInputPDF_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    0 < optimalInputPDF lam v x := by
  set s := periodicResidue v (x - v)
  set K := periodicQuotient v (x - v)
  have hsum := (summable_split_and_quotient_eq_optimalInputPDF hlam hv x).2
  let p₀ : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2} := ⟨(K, K + 1), le_rfl, lt_add_one K⟩
  have htsum_pos :
      0 < ∑' p : {p : ℤ × ℤ // p.1 ≤ K ∧ K < p.2},
        ((p.1.2 : ℝ) - (p.1.1 : ℝ)) *
          Real.exp (-lam * ((s + 2 * (p.1.1 : ℝ) * v) ^ 2 +
            (s + 2 * (p.1.2 : ℝ) * v) ^ 2)) := by
    refine hsum.tsum_pos (fun p ↦ ?_) p₀ ?_
    · have hle : p.1.1 ≤ p.1.2 := p.2.1.trans p.2.2.le
      have hdiff : (0 : ℝ) ≤ (p.1.2 : ℝ) - (p.1.1 : ℝ) := by
        exact_mod_cast Int.sub_nonneg.mpr hle
      exact mul_nonneg hdiff (Real.exp_pos _).le
    · have hlt : (0 : ℝ) < (p₀.1.2 : ℝ) - (p₀.1.1 : ℝ) := by
        dsimp only [p₀]
        push_cast
        linarith
      exact mul_pos hlt (Real.exp_pos _)
  rw [optimalInputPDF_def]
  have htheta : 0 < uniformChannelTheta lam v s := uniformChannelTheta_pos hlam hv s
  exact mul_pos (by positivity) htsum_pos

/-- Nonnegativity $0 \le f_X(x)$ for $\lambda > 0$, $v > 0$, and $x \in \mathbb{R}$. -/
theorem optimalInputPDF_nonneg {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    0 ≤ optimalInputPDF lam v x :=
  (optimalInputPDF_pos hlam hv x).le

/-- Strict monotonicity of `optimalInputCDF lam v` on $\mathbb{R}$ for $\lambda > 0$ and
$v > 0$. -/
theorem strictMono_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    StrictMono (optimalInputCDF lam v) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_optimalInputCDF hlam hv) (optimalInputPDF_pos hlam hv)

/-- Monotonicity of `optimalInputCDF lam v` on $\mathbb{R}$ for $\lambda > 0$ and $v > 0$. -/
theorem monotone_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Monotone (optimalInputCDF lam v) :=
  (strictMono_optimalInputCDF hlam hv).monotone

end DifferentiabilityAndDerivative

/-! ### 4. Limits at `±∞`, `IsCdf`, Density Identification, and Convolution -/

section LimitsCdfAndDensity

private lemma optimalInputCDF_lattice_eq_cdf {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (K : ℤ) :
    optimalInputCDF lam v (v + 2 * (K : ℝ) * v) =
      ProbabilityTheory.cdf
        ((TauCeti.Probability.discreteGaussianMeasure 0
          (1 / (2 * v * Real.sqrt (2 * lam)))).map (Int.cast : ℤ → ℝ)) (K : ℝ) := by
  have hσ : 0 < 1 / (2 * v * Real.sqrt (2 * lam)) := by positivity
  have hx : (v + 2 * (K : ℝ) * v) - v = 0 + 2 * (K : ℝ) * v := by ring
  rw [optimalInputCDF_eq_discreteGaussianMeasure_real_Iic hlam hv hx, neg_zero, zero_div,
    TauCeti.Probability.cdf_map_intCast_discreteGaussianMeasure 0 hσ (K : ℝ), Int.floor_intCast,
    TauCeti.Probability.discreteGaussianMeasure_real_Iic 0 hσ K]

/-- Lower asymptotic limit $\lim_{x \to -\infty} F_\lambda(x) = 0$ for $\lambda > 0$ and
$v > 0$. -/
theorem tendsto_optimalInputCDF_atBot {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Filter.Tendsto (optimalInputCDF lam v) Filter.atBot (𝓝 0) := by
  let μ : Measure ℝ :=
    (TauCeti.Probability.discreteGaussianMeasure 0
      (1 / (2 * v * Real.sqrt (2 * lam)))).map (Int.cast : ℤ → ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atBot.mpr ?_
  obtain ⟨B, hB⟩ := eventually_atBot.mp ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually
    (gt_mem_nhds hε))
  let K : ℤ := ⌊B⌋
  refine ⟨v + 2 * (K : ℝ) * v, fun x hx ↦ ?_⟩
  have hK_le : (K : ℝ) ≤ B := Int.floor_le B
  have hmono : optimalInputCDF lam v x ≤ optimalInputCDF lam v (v + 2 * (K : ℝ) * v) :=
    monotone_optimalInputCDF hlam hv hx
  have hlattice : optimalInputCDF lam v (v + 2 * (K : ℝ) * v) = ProbabilityTheory.cdf μ (K : ℝ) :=
    optimalInputCDF_lattice_eq_cdf hlam hv K
  have hpos : 0 < optimalInputCDF lam v x := optimalInputCDF_pos hlam hv x
  have hlt : optimalInputCDF lam v x < ε := by
    calc optimalInputCDF lam v x
        ≤ ProbabilityTheory.cdf μ (K : ℝ) := hlattice ▸ hmono
      _ < ε := hB (K : ℝ) hK_le
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact hlt

/-- Upper asymptotic limit $\lim_{x \to +\infty} F_\lambda(x) = 1$ for $\lambda > 0$ and
$v > 0$. -/
theorem tendsto_optimalInputCDF_atTop {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Filter.Tendsto (optimalInputCDF lam v) Filter.atTop (𝓝 1) := by
  let μ : Measure ℝ :=
    (TauCeti.Probability.discreteGaussianMeasure 0
      (1 / (2 * v * Real.sqrt (2 * lam)))).map (Int.cast : ℤ → ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atTop.mpr ?_
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually
    (lt_mem_nhds (sub_lt_self 1 hε)))
  let K : ℤ := ⌈T⌉
  refine ⟨v + 2 * (K : ℝ) * v, fun x hx ↦ ?_⟩
  have hT_le : T ≤ (K : ℝ) := Int.le_ceil T
  have hmono : optimalInputCDF lam v (v + 2 * (K : ℝ) * v) ≤ optimalInputCDF lam v x :=
    monotone_optimalInputCDF hlam hv hx
  have hlattice : optimalInputCDF lam v (v + 2 * (K : ℝ) * v) = ProbabilityTheory.cdf μ (K : ℝ) :=
    optimalInputCDF_lattice_eq_cdf hlam hv K
  have hlt_one : optimalInputCDF lam v x < 1 := optimalInputCDF_lt_one hlam hv x
  have hgt : 1 - ε < optimalInputCDF lam v x := by
    calc 1 - ε < ProbabilityTheory.cdf μ (K : ℝ) := hT (K : ℝ) hT_le
      _ ≤ optimalInputCDF lam v x := hlattice ▸ hmono
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_one), neg_sub]
  linarith

/-- For $\lambda > 0$ and $v > 0$, `optimalInputCDF lam v` is a cumulative distribution function
in the sense of `ProbabilityTheory.IsCdf`. -/
theorem isCdf_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    ProbabilityTheory.IsCdf (optimalInputCDF lam v) :=
  ProbabilityTheory.isCdf_iff.mpr
    ⟨monotone_optimalInputCDF hlam hv,
      fun _ ↦ (continuous_optimalInputCDF hlam hv).continuousAt.continuousWithinAt,
      tendsto_optimalInputCDF_atBot hlam hv,
      tendsto_optimalInputCDF_atTop hlam hv⟩

/-- Global Lebesgue integrability of `optimalInputPDF lam v` on $\mathbb{R}$ for $\lambda > 0$ and
$v > 0$. -/
theorem integrable_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Integrable (optimalInputPDF lam v) volume := by
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop)
    (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ)) 1
    (fun n ↦ (continuous_optimalInputPDF hlam hv).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n ↦ ?_)
  have hnorm : (fun x : ℝ ↦ ‖optimalInputPDF lam v x‖) = optimalInputPDF lam v :=
    funext fun x ↦ Real.norm_of_nonneg (optimalInputPDF_nonneg hlam hv x)
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_optimalInputCDF hlam hv x)
    ((continuous_optimalInputPDF hlam hv).intervalIntegrable _ _)]
  have h1 := (optimalInputCDF_lt_one hlam hv (n : ℝ)).le
  have h0 := (optimalInputCDF_pos hlam hv (-(n : ℝ))).le
  linarith

/-- Total Lebesgue integral $\int_{\mathbb{R}} f_X(x)\,dx = 1$ for $\lambda > 0$ and $v > 0$. -/
theorem integral_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    ∫ x : ℝ, optimalInputPDF lam v x = 1 := by
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (hasDerivAt_optimalInputCDF hlam hv) (integrable_optimalInputPDF hlam hv)
    (tendsto_optimalInputCDF_atBot hlam hv) (tendsto_optimalInputCDF_atTop hlam hv)
  simpa using h

/-- For $\lambda > 0$ and $v > 0$, `optimalInputPDF lam v` is a Lebesgue probability density on
$\mathbb{R}$. -/
theorem isProbabilityDensity_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    IsProbabilityDensity (optimalInputPDF lam v) :=
  ⟨optimalInputPDF_nonneg hlam hv, integrable_optimalInputPDF hlam hv,
    integral_optimalInputPDF hlam hv⟩

/-- Fundamental Theorem of Calculus representation
$F_\lambda(x) = \int_{(-\infty, x]} f_X(t)\,dt$ for all $\lambda > 0$, $v > 0$, and
$x \in \mathbb{R}$. -/
theorem optimalInputCDF_eq_setIntegral_Iic {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    optimalInputCDF lam v x = ∫ t in Set.Iic x, optimalInputPDF lam v t := by
  have h := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun t _ ↦ hasDerivAt_optimalInputCDF hlam hv t)
    (integrable_optimalInputPDF hlam hv).integrableOn
    (tendsto_optimalInputCDF_atBot hlam hv)
  simpa using h.symm

/-- The cumulative distribution function of the Lebesgue measure weighted by `optimalInputPDF lam v`
coincides pointwise with `optimalInputCDF lam v`. -/
theorem cdf_withDensity_optimalInputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    ProbabilityTheory.cdf
        (volume.withDensity (fun t ↦ ENNReal.ofReal (optimalInputPDF lam v t))) x =
      optimalInputCDF lam v x := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (optimalInputPDF lam v t))) :=
    (isProbabilityDensity_optimalInputPDF hlam hv).isProbabilityMeasure_withDensity
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_optimalInputPDF hlam hv).integrableOn
      (ae_of_all _ (optimalInputPDF_nonneg hlam hv)),
    ENNReal.toReal_ofReal (integral_nonneg (optimalInputPDF_nonneg hlam hv)),
    ← optimalInputCDF_eq_setIntegral_Iic hlam hv x]

/-- The Stieltjes probability measure of `optimalInputCDF lam v` coincides with Lebesgue measure
weighted by `optimalInputPDF lam v` ($\lambda, v > 0$). -/
theorem measure_optimalInputCDF_eq_withDensity {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    (isCdf_optimalInputCDF hlam hv).toStieltjesFunction.measure =
      volume.withDensity (fun t ↦ ENNReal.ofReal (optimalInputPDF lam v t)) := by
  let μ_F := (isCdf_optimalInputCDF hlam hv).toStieltjesFunction.measure
  let μ_opt := volume.withDensity (fun t ↦ ENNReal.ofReal (optimalInputPDF lam v t))
  have hprob_F : IsProbabilityMeasure μ_F :=
    (isCdf_optimalInputCDF hlam hv).isProbabilityMeasure_measure
  have hprob_opt : IsProbabilityMeasure μ_opt :=
    (isProbabilityDensity_optimalInputPDF hlam hv).isProbabilityMeasure_withDensity
  have hcdf_eq : ProbabilityTheory.cdf μ_F = ProbabilityTheory.cdf μ_opt := by
    ext x
    rw [show ProbabilityTheory.cdf μ_F x = optimalInputCDF lam v x from
        congrFun (isCdf_optimalInputCDF hlam hv).cdf_measure x,
      cdf_withDensity_optimalInputPDF hlam hv x]
  change μ_F = μ_opt
  rw [← ProbabilityTheory.measure_cdf μ_F, ← ProbabilityTheory.measure_cdf μ_opt, hcdf_eq]

/-- Absolute continuity of the distribution associated with `optimalInputCDF lam v` with respect to
Lebesgue measure ($\lambda, v > 0$, `\label{lem:Flam}`). -/
theorem absolutelyContinuous_measure_optimalInputCDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    (isCdf_optimalInputCDF hlam hv).toStieltjesFunction.measure ≪ volume := by
  rw [measure_optimalInputCDF_eq_withDensity hlam hv]
  exact withDensity_absolutelyContinuous volume _

/-- Convolution of `optimalInputPDF lam v` with `uniformNoisePDF v` equals `optimalOutputPDF lam v`
everywhere on $\mathbb{R}$ for $\lambda > 0$ and $v > 0$. -/
theorem densityConv_optimalInputPDF_uniformNoisePDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (y : ℝ) :
    densityConv (optimalInputPDF lam v) (uniformNoisePDF v) y = optimalOutputPDF lam v y := by
  rw [densityConv_def]
  have hind : (fun t : ℝ ↦ optimalInputPDF lam v t * uniformNoisePDF v (y - t)) =
      (Set.Ioc (y - v) (y + v)).indicator (fun t : ℝ ↦ (2 * v)⁻¹ * optimalInputPDF lam v t) := by
    funext t
    have hmem : y - t ∈ Set.Ico (-v) v ↔ t ∈ Set.Ioc (y - v) (y + v) := by
      simp only [Set.mem_Ico, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases ht : t ∈ Set.Ioc (y - v) (y + v)
    · rw [Set.indicator_of_mem ht, uniformNoisePDF_of_mem (hmem.mpr ht)]
      ring
    · rw [Set.indicator_of_notMem ht, uniformNoisePDF_of_notMem (mt hmem.mp ht), mul_zero]
  rw [hind, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le (by linarith : y - v ≤ y + v),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_optimalInputCDF hlam hv t)
      ((continuous_optimalInputPDF hlam hv).intervalIntegrable _ _)]
  exact sub_optimalInputCDF_eq_two_mul_optimalOutputPDF hlam hv y

end LimitsCdfAndDensity

end Papers.arxiv_2607_14352
end
