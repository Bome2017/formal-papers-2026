module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.SaksHenstock
public import Papers.arxiv_2610_37346.OscillatingPremeasure
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import TauCeti.Probability.Distributions.Tilted

/-!
# The Black–Scholes Formula as a Cylindrical Henstock–Kurzweil Integral

Formalization of Section 10 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman Premeasures:
The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"* (`arXiv:2610.37346v1`),
deriving the European call pricing formula as a cylindrical Henstock–Kurzweil integral with respect
to `gaussianCylindricalPremeasure H` on canonical `TauCeti.BlackScholes` and
`ProbabilityTheory.gaussianReal` carriers.

## Main declarations

- `Papers.arxiv_2610_37346.bsTerminalSpot_expectation`,
  `Papers.arxiv_2610_37346.bsDiscountedSpot_martingale`: risk-neutral forward expectation
  `𝔼^ℚ[S_T] = S₀ exp(r T)` and discounted martingale identity.
- `Papers.arxiv_2610_37346.bsCallPayoff`, `Papers.arxiv_2610_37346.bsCallFunctional`,
  `Papers.arxiv_2610_37346.blackScholes_HKIntegrable_box`,
  `Papers.arxiv_2610_37346.blackScholes_mode_consistency`: cylindrical European call payoff on
  path space `H`, arbitrary-division HK integrability on bounded boxes, and mode-collapse invariance
  from `m ≥ 1` path modes to the terminal mode.
- `Papers.arxiv_2610_37346.bsLogPriceMean`, `Papers.arxiv_2610_37346.bsLogPriceVar`,
  `Papers.arxiv_2610_37346.bsLogPriceDensity`, `Papers.arxiv_2610_37346.bsLogPriceDensity_eq`,
  `Papers.arxiv_2610_37346.bsPrice_eq_logPrice_integral`: terminal log-price Gaussian law,
  explicit log-price density `ρ(x)`, and integral representation of the call price.
- `Papers.arxiv_2610_37346.stdNormalCDF_eq_integral`,
  `Papers.arxiv_2610_37346.stdNormalCDF_add_neg`,
  `Papers.arxiv_2610_37346.bsPrice_eq_two_tails`,
  `Papers.arxiv_2610_37346.bsSecondTail_eval`,
  `Papers.arxiv_2610_37346.bsExp_mul_logPriceDensity`,
  `Papers.arxiv_2610_37346.bsFirstTail_eval`,
  `Papers.arxiv_2610_37346.bsLogPrice_integral_eq_callPrice`: standard normal CDF density and
  symmetry `N(u) + N(-u) = 1`, splitting at `d = log(K / S₀)` into two Gaussian tails, completing
  the square, and assembling the Black–Scholes call formula.
- `Papers.arxiv_2610_37346.blackScholes_hkIntegral_formula`,
  `Papers.arxiv_2610_37346.blackScholes_formula_expanded`,
  `Papers.arxiv_2610_37346.witness_blackScholes_euclidean`: cylindrical HK path-integral
  convergence to `TauCeti.BlackScholes.callPrice`, expanded closed form, and intended-domain
  witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Section 10):
- `\label{eq:bs-model}`: `bsTerminalSpot_expectation`, `bsDiscountedSpot_martingale`.
- `\label{eq:bs-price}`, `\label{eq:bs-price-HK}`: `bsCallPayoff`, `bsCallFunctional`,
  `blackScholes_HKIntegrable_box`, `blackScholes_mode_consistency`.
- `\label{eq:bs-xT}`, `\label{eq:bs-integral}`: `bsLogPriceMean`,
  `bsLogPriceVar`, `bsLogPriceDensity`, `bsLogPriceDensity_eq`, `map_logPrice_gaussianReal`,
  `bsPrice_eq_logPrice_integral`.
- `\label{eq:bs-split}`, `\label{eq:bs-N}`: `bsPrice_eq_two_tails`, `stdNormalCDF_eq_integral`,
  `stdNormalCDF_add_neg`.
- `\label{eq:bs-d2}`, `\label{eq:bs-secondvalue}`: `bsSecondTail_eval`.
- `\label{eq:bs-d1}`, `\label{eq:bs-firstvalue}`: `bsExp_mul_logPriceDensity`, `bsFirstTail_eval`.
- `\label{eq:bs-formula}`: `bsLogPrice_integral_eq_callPrice`, `blackScholes_hkIntegral_formula`,
  `blackScholes_formula_expanded`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoxIntegral Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_37346

section SetupAndHKRepresentation

/-- Forward expectation of the risk-neutral geometric Brownian terminal spot:
for `0 ≤ T`, `𝔼^ℚ[S_T] = S₀ exp(r T)`. -/
theorem bsTerminalSpot_expectation (S₀ r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z, TauCeti.BlackScholes.terminalSpot S₀ r σ T z ∂(gaussianReal 0 1) =
      S₀ * Real.exp (r * T) := by
  rw [← MeasureTheory.setIntegral_univ, TauCeti.BlackScholes.setIntegral_terminalSpot S₀ r σ hT,
    probReal_univ, mul_one]

/-- Martingale property of the discounted stock price under the risk-neutral drift `r - σ² / 2`:
`exp(-r T) 𝔼^ℚ[S_T] = S₀` for `0 ≤ T`. -/
theorem bsDiscountedSpot_martingale (S₀ r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    TauCeti.BlackScholes.riskNeutralPrice id S₀ r σ T = S₀ :=
  TauCeti.BlackScholes.riskNeutralPrice_id S₀ r σ hT

/-- Discounted European call payoff `exp(-r T) (S_T(z) - K)⁺` in terms of the standardized
terminal Brownian coordinate `z = W_T / √T`. -/
def bsCallPayoff (S₀ r σ K T z : ℝ) : ℝ :=
  Real.exp (-r * T) * (TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K)⁺

/-- Definitional unfolding of `bsCallPayoff`. -/
theorem bsCallPayoff_def (S₀ r σ K T z : ℝ) :
    bsCallPayoff S₀ r σ K T z =
      Real.exp (-r * T) * (TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K)⁺ :=
  by rfl

@[fun_prop]
theorem continuous_bsCallPayoff (S₀ r σ K T : ℝ) :
    Continuous (bsCallPayoff S₀ r σ K T) := by
  have hspot : Continuous (TauCeti.BlackScholes.terminalSpot S₀ r σ T) := by
    rw [funext (TauCeti.BlackScholes.terminalSpot_def S₀ r σ T)]
    fun_prop
  rw [show bsCallPayoff S₀ r σ K T =
      fun z ↦ Real.exp (-r * T) * max (TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K) 0
    from funext fun z ↦ by rw [bsCallPayoff_def, posPart_def]]
  exact continuous_const.mul ((hspot.sub continuous_const).max continuous_const)

/-- Cylindrical European call payoff functional on path space `H`, depending on the path `φ`
only through its normalized terminal coordinate `⟪e₀, φ⟫`. -/
def bsCallFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S₀ r σ K T : ℝ) (e : Fin 1 → H) (φ : H) : ℂ :=
  ((bsCallPayoff S₀ r σ K T (HilbertCylinder.coords e φ 0) : ℝ) : ℂ)

/-- Definitional unfolding of `bsCallFunctional`. -/
theorem bsCallFunctional_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S₀ r σ K T : ℝ) (e : Fin 1 → H) (φ : H) :
    bsCallFunctional S₀ r σ K T e φ =
      ((bsCallPayoff S₀ r σ K T (HilbertCylinder.coords e φ 0) : ℝ) : ℂ) :=
  by rfl

/-- On every bounded one-dimensional box `I`, `bsCallFunctional` is Henstock–Kurzweil integrable
over `cylOfBox e I` along arbitrary cylindrical divisions with respect to
`gaussianCylindricalPremeasure H`. -/
theorem blackScholes_HKIntegrable_box {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] (S₀ r σ K T : ℝ)
    {e : Fin 1 → H} (he : Orthonormal ℝ e) (I : Box (Fin 1)) :
    HKIntegrableArbWith e (gaussianCylindricalPremeasure H) (bsCallFunctional S₀ r σ K T e) I
      (∫ y in (I : Set (Fin 1 → ℝ)), ((bsCallPayoff S₀ r σ K T (y 0) : ℝ) : ℂ)
        ∂(coordGaussian e)) := by
  have hf : Continuous (fun y : Fin 1 → ℝ ↦ ((bsCallPayoff S₀ r σ K T (y 0) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_bsCallPayoff S₀ r σ K T).comp (continuous_apply 0))
  rw [funext (bsCallFunctional_def S₀ r σ K T e)]
  exact HKIntegrable_arbitrary_division he I hf

/-- Mode-collapse invariance across `V_1 ≤ V_m`: evaluating the cylindrical Black–Scholes integral
using `m ≥ 1` path modes reduces to the one-mode terminal coordinate integral. -/
theorem blackScholes_mode_consistency {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] (S₀ r σ K T : ℝ)
    {m : ℕ} (h : 1 ≤ m) (E : Fin m → H) (I₀ : Box (Fin 1)) :
    ∫ y in (I₀ : Set (Fin 1 → ℝ)), ((bsCallPayoff S₀ r σ K T (y 0) : ℝ) : ℂ)
        ∂(coordGaussian (fun i : Fin 1 ↦ E (Fin.castLE h i))) =
      ∫ z in {w : Fin m → ℝ | (fun i : Fin 1 ↦ w (Fin.castLE h i)) ∈ (I₀ : Set (Fin 1 → ℝ))},
        ((bsCallPayoff S₀ r σ K T (z (Fin.castLE h 0)) : ℝ) : ℂ) ∂(coordGaussian E) := by
  have hf : Continuous (fun y : Fin 1 → ℝ ↦ ((bsCallPayoff S₀ r σ K T (y 0) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_bsCallPayoff S₀ r σ K T).comp (continuous_apply 0))
  exact hkIntegral_consistency_Vn_Vm h I₀ hf

/-- For a single unit vector `e : Fin 1 → H`, `coordGaussian e` coincides with the product measure
`Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1)`. -/
theorem coordGaussian_finOne_eq_pi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] {e : Fin 1 → H} (he : Orthonormal ℝ e) :
    coordGaussian e = Measure.pi (fun _ : Fin 1 ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  rw [coordGaussian_eq_stdGaussian he, stdGaussianOnPi_def,
    TauCeti.Probability.pi_gaussianReal_eq_withDensity, volume_pi]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [stdGaussianDensity_def]
  congr 1
  exact (TauCeti.Probability.prod_gaussianPDFReal_zero_one (ι := Fin 1) y).symm

end SetupAndHKRepresentation

section LogPriceAndTwoTails

/-- Mean `m = (r - σ² / 2) T` of the terminal log-price `x_T = log(S_T / S₀)`. -/
def bsLogPriceMean (r σ T : ℝ) : ℝ :=
  (r - σ ^ 2 / 2) * T

/-- Definitional unfolding of `bsLogPriceMean`. -/
theorem bsLogPriceMean_def (r σ T : ℝ) :
    bsLogPriceMean r σ T = (r - σ ^ 2 / 2) * T :=
  by rfl

/-- Variance `σ² T` of the terminal log-price `x_T = log(S_T / S₀)` as a nonnegative real. -/
def bsLogPriceVar (σ T : ℝ) : ℝ≥0 :=
  (σ ^ 2 * T).toNNReal

/-- Definitional unfolding of `bsLogPriceVar`. -/
theorem bsLogPriceVar_def (σ T : ℝ) :
    bsLogPriceVar σ T = (σ ^ 2 * T).toNNReal :=
  by rfl

@[simp]
theorem coe_bsLogPriceVar (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ((bsLogPriceVar σ T : ℝ≥0) : ℝ) = σ ^ 2 * T := by
  rw [bsLogPriceVar_def, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hT)]

/-- For `σ > 0` and `T > 0`, the log-price variance `bsLogPriceVar σ T` is nonzero. -/
theorem bsLogPriceVar_ne_zero {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    bsLogPriceVar σ T ≠ 0 := by
  intro h
  have hc : ((bsLogPriceVar σ T : ℝ≥0) : ℝ) = 0 := by simp [h]
  rw [coe_bsLogPriceVar σ hT.le] at hc
  have hpos : 0 < σ ^ 2 * T := by positivity
  linarith

/-- Gaussian density `ρ(x)` of the terminal log-price `x_T = (r - σ² / 2) T + σ W_T`. -/
def bsLogPriceDensity (r σ T x : ℝ) : ℝ :=
  gaussianPDFReal (bsLogPriceMean r σ T) (bsLogPriceVar σ T) x

/-- Definitional unfolding of `bsLogPriceDensity`. -/
theorem bsLogPriceDensity_def (r σ T x : ℝ) :
    bsLogPriceDensity r σ T x =
      gaussianPDFReal (bsLogPriceMean r σ T) (bsLogPriceVar σ T) x :=
  by rfl

/-- Explicit formula `(1 / (σ √(2π T))) exp(-(x - m)² / (2 σ² T))` for `bsLogPriceDensity`. -/
theorem bsLogPriceDensity_eq (r : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    bsLogPriceDensity r σ T x =
      (1 / (σ * Real.sqrt (2 * Real.pi * T))) *
        Real.exp (-(x - bsLogPriceMean r σ T) ^ 2 / (2 * σ ^ 2 * T)) := by
  rw [bsLogPriceDensity_def, gaussianPDFReal_def, coe_bsLogPriceVar σ hT.le]
  have hsqrt : Real.sqrt (2 * Real.pi * (σ ^ 2 * T)) = σ * Real.sqrt (2 * Real.pi * T) := by
    rw [show 2 * Real.pi * (σ ^ 2 * T) = σ ^ 2 * (2 * Real.pi * T) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hsqrt, one_div, show 2 * (σ ^ 2 * T) = 2 * σ ^ 2 * T by ring]

/-- Pushforward of `gaussianReal 0 1` under the log-price map `z ↦ (r - σ² / 2) T + σ √T z`. -/
theorem map_logPrice_gaussianReal (r : ℝ) {σ T : ℝ} (hT : 0 ≤ T) :
    (gaussianReal 0 1).map (fun z ↦ bsLogPriceMean r σ T + σ * Real.sqrt T * z) =
      gaussianReal (bsLogPriceMean r σ T) (bsLogPriceVar σ T) := by
  have hcomp : (fun z : ℝ ↦ bsLogPriceMean r σ T + σ * Real.sqrt T * z) =
      (bsLogPriceMean r σ T + ·) ∘ (σ * Real.sqrt T * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mk, mul_one, coe_bsLogPriceVar σ hT, mul_pow, Real.sq_sqrt hT]

/-- Log-price integral representation of the risk-neutral call price:
`C = exp(-r T) ∫_ℝ (S₀ exp(x) - K)⁺ ρ(x) dx`. -/
theorem bsPrice_eq_logPrice_integral (S₀ r K : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    TauCeti.BlackScholes.riskNeutralPrice (fun s ↦ (s - K)⁺) S₀ r σ T =
      Real.exp (-r * T) * ∫ x : ℝ, (S₀ * Real.exp x - K)⁺ * bsLogPriceDensity r σ T x := by
  rw [TauCeti.BlackScholes.riskNeutralPrice_def]
  congr 1
  let φ : ℝ → ℝ := fun z ↦ bsLogPriceMean r σ T + σ * Real.sqrt T * z
  have hspot : ∀ z, TauCeti.BlackScholes.terminalSpot S₀ r σ T z = S₀ * Real.exp (φ z) := by
    intro z
    dsimp only [φ]
    rw [TauCeti.BlackScholes.terminalSpot_def, bsLogPriceMean_def]
  simp_rw [hspot]
  have hmeas_pay : AEStronglyMeasurable (fun x : ℝ ↦ (S₀ * Real.exp x - K)⁺)
      ((gaussianReal 0 1).map φ) := by
    have hc : Continuous (fun x : ℝ ↦ (S₀ * Real.exp x - K)⁺) := by
      simp_rw [posPart_def]
      fun_prop
    exact hc.aestronglyMeasurable
  rw [← MeasureTheory.integral_map (by fun_prop : AEMeasurable φ (gaussianReal 0 1)) hmeas_pay,
    map_logPrice_gaussianReal r hT.le,
    integral_gaussianReal_eq_integral_smul (bsLogPriceVar_ne_zero hσ hT)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, bsLogPriceDensity_def]

/-- Standard normal distribution function as the density integral
`N(u) = ∫_{-∞}^u (1 / √(2π)) exp(-v² / 2) dv`. -/
theorem stdNormalCDF_eq_integral (u : ℝ) :
    cdf (gaussianReal 0 1) u =
      ∫ v in Set.Iic u, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun v _ ↦ gaussianPDFReal_nonneg 0 1 v)]
  refine setIntegral_congr_fun measurableSet_Iic fun v _ ↦ ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, one_div, neg_div]

/-- Symmetry identity `N(u) + N(-u) = 1` for the standard normal distribution function. -/
theorem stdNormalCDF_add_neg (u : ℝ) :
    cdf (gaussianReal 0 1) u + cdf (gaussianReal 0 1) (-u) = 1 := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

private theorem integrable_bsLogPriceDensity (r σ T : ℝ) :
    Integrable (bsLogPriceDensity r σ T) := by
  rw [funext (bsLogPriceDensity_def r σ T)]
  exact integrable_gaussianPDFReal _ _

private theorem integrable_exp_mul_bsLogPriceDensity (r σ T : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp x * bsLogPriceDensity r σ T x) := by
  have h := integrable_gaussianPDFReal (bsLogPriceMean r σ T + (bsLogPriceVar σ T : ℝ) * 1)
    (bsLogPriceVar σ T)
  have heq : (fun x : ℝ ↦ Real.exp x * bsLogPriceDensity r σ T x) =
      fun x ↦ Real.exp (bsLogPriceMean r σ T * 1 + (bsLogPriceVar σ T : ℝ) * 1 ^ 2 / 2) *
        gaussianPDFReal (bsLogPriceMean r σ T + (bsLogPriceVar σ T : ℝ) * 1)
          (bsLogPriceVar σ T) x := by
    ext x
    have htil := TauCeti.Probability.gaussianPDFReal_mul_exp_div_mgf
      (bsLogPriceMean r σ T) (bsLogPriceVar σ T) 1 x
    rw [one_mul] at htil
    rw [bsLogPriceDensity_def, ← htil]
    have hexp_ne : Real.exp (bsLogPriceMean r σ T * 1 + (bsLogPriceVar σ T : ℝ) * 1 ^ 2 / 2) ≠
        0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  rw [heq]
  exact h.const_mul _

/-- Splitting the log-price call integral at `d = log(K / S₀)` into two Gaussian tails:
`C = exp(-r T) [S₀ ∫_{d}^∞ exp(x) ρ(x) dx - K ∫_{d}^∞ ρ(x) dx]`. -/
theorem bsPrice_eq_two_tails {S₀ K : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (r σ T : ℝ) :
    Real.exp (-r * T) * ∫ x : ℝ, (S₀ * Real.exp x - K)⁺ * bsLogPriceDensity r σ T x =
      Real.exp (-r * T) *
        (S₀ * (∫ x in Set.Ioi (Real.log (K / S₀)), Real.exp x * bsLogPriceDensity r σ T x) -
          K * (∫ x in Set.Ioi (Real.log (K / S₀)), bsLogPriceDensity r σ T x)) := by
  congr 1
  set d : ℝ := Real.log (K / S₀)
  have hind : (fun x : ℝ ↦ (S₀ * Real.exp x - K)⁺ * bsLogPriceDensity r σ T x) =
      (Set.Ioi d).indicator (fun x ↦
        S₀ * (Real.exp x * bsLogPriceDensity r σ T x) - K * bsLogPriceDensity r σ T x) := by
    ext x
    have hiff : K < S₀ * Real.exp x ↔ d < x := by
      rw [← div_lt_iff₀' hS₀, Real.log_lt_iff_lt_exp (div_pos hK hS₀)]
    by_cases hx : d < x
    · rw [Set.indicator_of_mem hx, posPart_eq_self.2 (sub_pos.2 (hiff.2 hx)).le]
      ring
    · rw [Set.indicator_of_notMem hx, posPart_eq_zero.2 (sub_nonpos.2 (not_lt.1 (mt hiff.1 hx))),
        zero_mul]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.integral_sub
      ((integrable_exp_mul_bsLogPriceDensity r σ T).const_mul S₀).integrableOn
      ((integrable_bsLogPriceDensity r σ T).const_mul K).integrableOn,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Evaluation of the second Gaussian tail:
`∫_{log(K / S₀)}^∞ ρ(x) dx = N(d₂)`. -/
theorem bsSecondTail_eval {S₀ K σ T : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T)
    (r : ℝ) :
    ∫ x in Set.Ioi (Real.log (K / S₀)), bsLogPriceDensity r σ T x =
      cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dMinus S₀ r σ K T) := by
  rw [funext (bsLogPriceDensity_def r σ T),
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf _ (bsLogPriceVar_ne_zero hσ hT),
    coe_bsLogPriceVar σ hT.le]
  congr 1
  have hsqrt : Real.sqrt (σ ^ 2 * T) = σ * Real.sqrt T := by
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hsqrt, bsLogPriceMean_def, TauCeti.BlackScholes.dMinus_eq,
    Real.log_div hK.ne' hS₀.ne', Real.log_div hS₀.ne' hK.ne']
  ring

/-- Completing the square in `exp(x) ρ(x)`: multiplying `bsLogPriceDensity r σ T` by `exp(x)`
produces `exp(r T)` times the Gaussian density of mean `(r + σ² / 2) T` and variance `σ² T`. -/
theorem bsExp_mul_logPriceDensity (r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    Real.exp x * bsLogPriceDensity r σ T x =
      Real.exp (r * T) * gaussianPDFReal ((r + σ ^ 2 / 2) * T) (bsLogPriceVar σ T) x := by
  have htil := TauCeti.Probability.gaussianPDFReal_mul_exp_div_mgf
    (bsLogPriceMean r σ T) (bsLogPriceVar σ T) 1 x
  rw [one_mul, coe_bsLogPriceVar σ hT, bsLogPriceMean_def] at htil
  have hm : (r - σ ^ 2 / 2) * T + σ ^ 2 * T * 1 = (r + σ ^ 2 / 2) * T := by ring
  have hmgf : (r - σ ^ 2 / 2) * T * 1 + σ ^ 2 * T * 1 ^ 2 / 2 = r * T := by ring
  rw [hm, hmgf] at htil
  rw [bsLogPriceDensity_def, bsLogPriceMean_def, ← htil]
  have hexp_ne : Real.exp (r * T) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne]

/-- Evaluation of the first (tilted) Gaussian tail:
`∫_{log(K / S₀)}^∞ exp(x) ρ(x) dx = exp(r T) N(d₁)`. -/
theorem bsFirstTail_eval {S₀ K σ T : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T)
    (r : ℝ) :
    ∫ x in Set.Ioi (Real.log (K / S₀)), Real.exp x * bsLogPriceDensity r σ T x =
      Real.exp (r * T) * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S₀ r σ K T) := by
  simp_rw [bsExp_mul_logPriceDensity r σ hT.le]
  rw [MeasureTheory.integral_const_mul,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf _ (bsLogPriceVar_ne_zero hσ hT),
    coe_bsLogPriceVar σ hT.le]
  congr 2
  have hsqrt : Real.sqrt (σ ^ 2 * T) = σ * Real.sqrt T := by
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hsqrt, TauCeti.BlackScholes.dPlus_def,
    Real.log_div hK.ne' hS₀.ne', Real.log_div hS₀.ne' hK.ne']
  ring

/-- Assembling the Black–Scholes closed form directly from the two log-price Gaussian tails:
`exp(-r T) ∫_ℝ (S₀ exp(x) - K)⁺ ρ(x) dx = S₀ N(d₁) - K exp(-r T) N(d₂)`. -/
theorem bsLogPrice_integral_eq_callPrice {S₀ K σ T : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ)
    (hK : 0 < K) (hT : 0 < T) (r : ℝ) :
    Real.exp (-r * T) * ∫ x : ℝ, (S₀ * Real.exp x - K)⁺ * bsLogPriceDensity r σ T x =
      TauCeti.BlackScholes.callPrice S₀ r σ K T := by
  rw [bsPrice_eq_two_tails hS₀ hK r σ T, bsFirstTail_eval hS₀ hσ hK hT r,
    bsSecondTail_eval hS₀ hσ hK hT r, TauCeti.BlackScholes.callPrice_def]
  have hexp : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination
    (S₀ * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus S₀ r σ K T)) * hexp

end LogPriceAndTwoTails

section PathIntegralFormula

/-- Black–Scholes European call pricing formula as a cylindrical Henstock–Kurzweil path integral:
for `S₀ > 0`, `σ > 0`, `K > 0`, `T > 0`, risk-free rate `r : ℝ`, and orthonormal terminal mode
`e : Fin 1 → H`, the cylindrical HK integral of `bsCallFunctional S₀ r σ K T e` over
`cylOfBox e (cubeBox 1 n)` exists for every `n : ℕ` and converges as `n → ∞` to
`TauCeti.BlackScholes.callPrice S₀ r σ K T = S₀ N(d₁) - K exp(-r T) N(d₂)`. -/
theorem blackScholes_hkIntegral_formula {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] {S₀ r σ K T : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T)
    {e : Fin 1 → H} (he : Orthonormal ℝ e) :
    (∀ n : ℕ, HKIntegrableArbWith e (gaussianCylindricalPremeasure H)
        (bsCallFunctional S₀ r σ K T e) (cubeBox 1 n)
        (∫ y in ((cubeBox 1 n : Box (Fin 1)) : Set (Fin 1 → ℝ)),
          ((bsCallPayoff S₀ r σ K T (y 0) : ℝ) : ℂ) ∂(coordGaussian e)))
      ∧ Tendsto (fun n : ℕ ↦
          ∫ y in ((cubeBox 1 n : Box (Fin 1)) : Set (Fin 1 → ℝ)),
            ((bsCallPayoff S₀ r σ K T (y 0) : ℝ) : ℂ) ∂(coordGaussian e))
          atTop (𝓝 ((TauCeti.BlackScholes.callPrice S₀ r σ K T : ℝ) : ℂ)) := by
  refine ⟨fun n ↦ blackScholes_HKIntegrable_box S₀ r σ K T he (cubeBox 1 n), ?_⟩
  let g : ℝ → ℝ := bsCallPayoff S₀ r σ K T
  have hsub : Integrable (fun z ↦ TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K)
      (gaussianReal 0 1) :=
    (TauCeti.BlackScholes.integrable_terminalSpot S₀ r σ T).sub (integrable_const K)
  have hpos : Integrable (fun z ↦ (TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K)⁺)
      (gaussianReal 0 1) := by
    simpa only [posPart_def] using hsub.pos_part
  have hg_int : Integrable g (gaussianReal 0 1) := by
    rw [show g = fun z ↦ Real.exp (-r * T) * (TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K)⁺
      from funext (bsCallPayoff_def S₀ r σ K T)]
    exact hpos.const_mul (Real.exp (-r * T))
  have hmp : MeasurePreserving (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ)
      (coordGaussian e) (gaussianReal 0 1) := by
    rw [coordGaussian_finOne_eq_pi he]
    exact MeasureTheory.measurePreserving_piUnique _
  have hemb : MeasurableEmbedding (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) :=
    (MeasurableEquiv.piUnique _).measurableEmbedding
  have hbox : ∀ n : ℕ,
      (∫ y in ((cubeBox 1 n : Box (Fin 1)) : Set (Fin 1 → ℝ)), ((g (y 0) : ℝ) : ℂ)
        ∂(coordGaussian e)) =
      ((∫ z in Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), g z ∂(gaussianReal 0 1) : ℝ) : ℂ) := by
    intro n
    have hpre : ((cubeBox 1 n : Box (Fin 1)) : Set (Fin 1 → ℝ)) =
        (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) ⁻¹'
          Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext y
      simp [coe_cubeBox, Fin.forall_fin_one]
    have hpi : (fun y : Fin 1 → ℝ ↦ ((g (y 0) : ℝ) : ℂ)) =
        fun y : Fin 1 → ℝ ↦ ((g ((MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) y) : ℝ) : ℂ) :=
      rfl
    rw [hpre, hpi,
      hmp.setIntegral_preimage_emb hemb (fun z : ℝ ↦ ((g z : ℝ) : ℂ))
        (Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))]
    exact integral_ofReal
      (μ := (gaussianReal 0 1).restrict (Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)))
  change Tendsto (fun n : ℕ ↦
      ∫ y in ((cubeBox 1 n : Box (Fin 1)) : Set (Fin 1 → ℝ)), ((g (y 0) : ℝ) : ℂ)
        ∂(coordGaussian e)) atTop
      (𝓝 ((TauCeti.BlackScholes.callPrice S₀ r σ K T : ℝ) : ℂ))
  simp_rw [hbox]
  have hfull : ∫ z : ℝ, g z ∂(gaussianReal 0 1) = TauCeti.BlackScholes.callPrice S₀ r σ K T := by
    rw [show g = fun z ↦ Real.exp (-r * T) * (TauCeti.BlackScholes.terminalSpot S₀ r σ T z - K)⁺
      from funext (bsCallPayoff_def S₀ r σ K T), integral_const_mul,
      ← TauCeti.BlackScholes.riskNeutralPrice_def (h := fun x ↦ (x - K)⁺),
      bsPrice_eq_logPrice_integral S₀ r K hσ hT, bsLogPrice_integral_eq_callPrice hS₀ hσ hK hT r]
  rw [← hfull]
  refine Continuous.tendsto Complex.continuous_ofReal _ |>.comp ?_
  have hdom : Tendsto (fun n : ℕ ↦
      ∫ z : ℝ, (Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator g z ∂(gaussianReal 0 1))
      atTop (𝓝 (∫ z : ℝ, g z ∂(gaussianReal 0 1))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖)
      (Eventually.of_forall fun n ↦
        (hg_int.aestronglyMeasurable.indicator measurableSet_Ioc))
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦
        norm_indicator_le_norm_self g z)
      hg_int.norm (Eventually.of_forall fun z ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt |z|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    have hzabs : |z| < (n : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
    have hzmem : z ∈ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      rw [abs_lt] at hzabs
      exact ⟨hzabs.1, hzabs.2.le⟩
    exact (Set.indicator_of_mem hzmem g).symm
  refine hdom.congr fun n ↦ ?_
  exact MeasureTheory.integral_indicator measurableSet_Ioc

/-- Explicit expanded form of `TauCeti.BlackScholes.callPrice` in terms of `d₁` and `d₂`. -/
theorem blackScholes_formula_expanded (S₀ r σ K T : ℝ) :
    TauCeti.BlackScholes.callPrice S₀ r σ K T =
      S₀ * cdf (gaussianReal 0 1)
          ((Real.log (S₀ / K) + (r + σ ^ 2 / 2) * T) / (σ * Real.sqrt T)) -
        K * Real.exp (-r * T) * cdf (gaussianReal 0 1)
          ((Real.log (S₀ / K) + (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T)) := by
  rw [TauCeti.BlackScholes.callPrice_def, TauCeti.BlackScholes.dPlus_def,
    TauCeti.BlackScholes.dMinus_eq]

/-- Concrete intended-domain instantiation of `blackScholes_hkIntegral_formula` on the Borel real
Hilbert space `EuclideanSpace ℝ (Fin 2)` with terminal mode
`fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0` and market parameters `S₀ = 100`,
`r = 1 / 20`, `σ = 1 / 5`, `K = 100`, `T = 1`. -/
theorem witness_blackScholes_euclidean :
    Tendsto (fun n : ℕ ↦
        ∫ y in ((cubeBox 1 n : Box (Fin 1)) : Set (Fin 1 → ℝ)),
          ((bsCallPayoff 100 (1 / 20) (1 / 5) 100 1 (y 0) : ℝ) : ℂ)
            ∂(coordGaussian (fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0)))
      atTop (𝓝 ((TauCeti.BlackScholes.callPrice 100 (1 / 20) (1 / 5) 100 1 : ℝ) : ℂ)) := by
  have he : Orthonormal ℝ (fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.comp (fun _ : Fin 1 ↦ (0 : Fin 2))
      (fun i j _ ↦ Subsingleton.elim i j)
  exact (blackScholes_hkIntegral_formula (S₀ := 100) (r := 1 / 20) (σ := 1 / 5) (K := 100) (T := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) he).2

end PathIntegralFormula

end Papers.arxiv_2610_37346
