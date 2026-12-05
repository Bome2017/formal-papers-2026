module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Adaptive Coordinate Transformations, Optimal-Transport Maps, and Power-Law Models

This module formalizes the real-axis decay hierarchy, the one-dimensional optimal-transport
diffeomorphism $g = K^{-1} \circ P$ pushing a double-exponentially regularized density onto the
standard Gaussian density $k(x) = \pi^{-1/2} e^{-x^2}$, the power-law coordinate transformations
$g(x) = x / (x^2 + \varepsilon)^\beta$ together with temperate-growth properties of their inverses,
and one-dimensional invertible residual neural network (iResNet) blocks from `arXiv:2604.16975v1`.

## Main declarations

* `HasAlgebraicDecay`, `HasExponentialDecayWith`, `HasExponentialDecay`,
  `HasSubGaussianDecay`, `HasGaussianDecay`, `HasSuperGaussianDecay`:
  real-axis algebraic and exponential decay classes and their inclusion hierarchy.
* `doubleExpPerturb`, `stdGaussianDensity`, `stdGaussianCDF`, `stdGaussianQuantile`:
  the double-exponential perturbation $\exp(-\exp(x^2))$ and the standard Gaussian density,
  cumulative distribution function, and quantile inverse on $(0, 1)$.
* `densityCDF`, `densityQuantile`, `monotoneTransportMap`, `monotoneTransportInv`,
  `regularizedNormConst`, `regularizedDensity`:
  the monotone optimal-transport diffeomorphism $g = K^{-1} \circ P$ and its inverse
  $P^{-1} \circ K$, $C^1$ and $C^\infty$ regularity, exact positive derivatives, Jacobian and
  pushforward identities, the Gaussian pullback bound, and vanishing derivative at $+\infty$ for
  $f(x) = (1 + x^2)^{-1}$.
* `powerLawTransform`, `powerLawTransformInv`: smooth strictly increasing power-law
  diffeomorphisms $g(x) = x / (x^2 + \varepsilon)^\beta$ for $\varepsilon > 0$ and $\beta < 1/2$,
  sublinear and superlinear bounds, asymptotic inverse lower bound, and
  `Function.HasTemperateGrowth` for $g^{-1}$ and $\sqrt{|(g^{-1})'|}$.
* `residualBlock1D`, `residualNet1D`: bi-Lipschitz bijectivity of 1D iResNet blocks and
  two-sided derivative bounds $(1 - L)^P \le g_r'(x) \le (1 + L)^P$ for $P$-block compositions.

## Source correspondence

* `Schwartz.tex` (`arXiv:2604.16975v1`):
  - Section 4.2, real-axis decay classes (lines 746–756): `HasAlgebraicDecay`,
    `HasExponentialDecayWith`, `HasExponentialDecay`, `HasSubGaussianDecay`,
    `HasGaussianDecay`, `HasSuperGaussianDecay`.
  - `\label{eq:definition_p}` and `\label{thm:adapt_to_decay}` proof (lines 769–814):
    `doubleExpPerturb`, `hasExponentialDecayWith_doubleExpPerturb`,
    `stdGaussianDensity`, `stdGaussianCDF`, `stdGaussianQuantile`,
    `monotoneTransportMap`, `monotoneTransportInv`, `regularizedDensity`,
    `stdGaussianDensity_eq_mul_abs_deriv_monotoneTransportInv`,
    `setIntegral_stdGaussianDensity_comp_monotoneTransportMap_mul_deriv`,
    `abs_pullback_regularizedDensity_le`, `hasGaussianDecay_pullback_regularizedDensity`.
  - Appendix A.1 (`\label{app:error_comp}`, lines 1304–1308):
    `tendsto_deriv_monotoneTransportMap_inv_one_add_sq_atTop`,
    `not_antilipschitzWith_monotoneTransportMap_inv_one_add_sq`.
  - `\label{eq:example_g}` (Section 4.2, lines 852–867): `powerLawTransform`,
    `powerLawTransformInv`, `hasTemperateGrowth_powerLawTransformInv`,
    `hasTemperateGrowth_sqrt_abs_deriv_powerLawTransformInv`,
    `exists_rpow_le_abs_powerLawTransformInv`, `abs_powerLawTransform_lt_rpow`,
    `rpow_lt_abs_powerLawTransform`.
  - `\label{eq:iResNet_block}` and Section 5.1 growth bound (lines 562–570, 1044–1048):
    `residualBlock1D`, `bijective_residualBlock1D`, `residualNet1D`,
    `one_sub_pow_le_deriv_residualNet1D`, `deriv_residualNet1D_le_one_add_pow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Real Set
open scoped ContDiff NNReal Topology

/-! ### 1. Real-axis decay classes -/

/-- A function `f : ℝ → ℝ` has algebraic decay along the real axis if there exist `c > 0` and
`α > 0` such that `|f x| ≤ c / (1 + |x|) ^ α` for all `x : ℝ`. -/
def HasAlgebraicDecay (f : ℝ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c / (1 + |x|) ^ α

theorem hasAlgebraicDecay_def (f : ℝ → ℝ) :
    HasAlgebraicDecay f ↔ ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c / (1 + |x|) ^ α := by
  rfl

@[simp, grind =] theorem hasAlgebraicDecay_iff (f : ℝ → ℝ) :
    HasAlgebraicDecay f ↔ ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c / (1 + |x|) ^ α := by
  rfl

/-- A function `f : ℝ → ℝ` has exponential decay of positive exponent `γ` along the real axis if
`0 < γ` and there exist `c > 0` and `α > 0` such that `|f x| ≤ c * exp (-α * |x| ^ γ)` on `ℝ`. -/
def HasExponentialDecayWith (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * |x| ^ γ)

theorem hasExponentialDecayWith_def (f : ℝ → ℝ) (γ : ℝ) :
    HasExponentialDecayWith f γ ↔
      0 < γ ∧ ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * |x| ^ γ) := by
  rfl

@[simp, grind =] theorem hasExponentialDecayWith_iff (f : ℝ → ℝ) (γ : ℝ) :
    HasExponentialDecayWith f γ ↔
      0 < γ ∧ ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * |x| ^ γ) := by
  rfl

/-- A function `f : ℝ → ℝ` has exponential decay along the real axis if it satisfies
`Real.HasExponentialDecayWith f γ` for some `γ > 0`. -/
def HasExponentialDecay (f : ℝ → ℝ) : Prop := ∃ γ > (0 : ℝ), HasExponentialDecayWith f γ

theorem hasExponentialDecay_def (f : ℝ → ℝ) :
    HasExponentialDecay f ↔ ∃ γ > (0 : ℝ), HasExponentialDecayWith f γ := by rfl

@[simp, grind =] theorem hasExponentialDecay_iff (f : ℝ → ℝ) :
    HasExponentialDecay f ↔ ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * |x| ^ γ) := by
  rw [hasExponentialDecay_def]; exact ⟨fun ⟨γ, hγ, _, hc⟩ ↦ ⟨γ, hγ, hc⟩,
    fun ⟨γ, hγ, hc⟩ ↦ ⟨γ, hγ, hγ, hc⟩⟩

/-- A function `f : ℝ → ℝ` has sub-Gaussian exponential decay along the real axis if it satisfies
`Real.HasExponentialDecayWith f γ` for some `0 < γ < 2`. -/
def HasSubGaussianDecay (f : ℝ → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ HasExponentialDecayWith f γ

theorem hasSubGaussianDecay_def (f : ℝ → ℝ) :
    HasSubGaussianDecay f ↔ ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ HasExponentialDecayWith f γ := by rfl

@[simp, grind =] theorem hasSubGaussianDecay_iff (f : ℝ → ℝ) :
    HasSubGaussianDecay f ↔ ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ ∃ c > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * |x| ^ γ) := by
  rw [hasSubGaussianDecay_def]; exact ⟨fun ⟨γ, h₀, h₂, _, hc⟩ ↦ ⟨γ, h₀, h₂, hc⟩,
    fun ⟨γ, h₀, h₂, hc⟩ ↦ ⟨γ, h₀, h₂, h₀, hc⟩⟩

/-- A function `f : ℝ → ℝ` has Gaussian decay along the real axis if it satisfies
`Real.HasExponentialDecayWith f 2`. -/
def HasGaussianDecay (f : ℝ → ℝ) : Prop := HasExponentialDecayWith f 2

theorem hasGaussianDecay_def (f : ℝ → ℝ) : HasGaussianDecay f ↔ HasExponentialDecayWith f 2 := by
  rfl

@[simp, grind =] theorem hasGaussianDecay_iff (f : ℝ → ℝ) :
    HasGaussianDecay f ↔
      ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * x ^ 2) := by
  rw [hasGaussianDecay_def]; simp

/-- A function `f : ℝ → ℝ` has super-Gaussian exponential decay along the real axis if it satisfies
`Real.HasExponentialDecayWith f γ` for some `γ > 2`. -/
def HasSuperGaussianDecay (f : ℝ → ℝ) : Prop := ∃ γ > (2 : ℝ), HasExponentialDecayWith f γ

theorem hasSuperGaussianDecay_def (f : ℝ → ℝ) :
    HasSuperGaussianDecay f ↔ ∃ γ > (2 : ℝ), HasExponentialDecayWith f γ := by rfl

@[simp, grind =] theorem hasSuperGaussianDecay_iff (f : ℝ → ℝ) :
    HasSuperGaussianDecay f ↔ ∃ γ > (2 : ℝ), ∃ c > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ, |f x| ≤ c * Real.exp (-α * |x| ^ γ) := by
  rw [hasSuperGaussianDecay_def]; exact ⟨fun ⟨γ, h₂, _, hc⟩ ↦ ⟨γ, h₂, hc⟩,
    fun ⟨γ, h₂, hc⟩ ↦ ⟨γ, h₂, by linarith, hc⟩⟩

/-- Exponential decay with exponent `γ₂` implies exponential decay with any smaller positive
exponent `0 < γ₁ ≤ γ₂`. -/
theorem HasExponentialDecayWith.mono_exponent {f : ℝ → ℝ} {γ₁ γ₂ : ℝ}
    (h : HasExponentialDecayWith f γ₂) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    HasExponentialDecayWith f γ₁ := by
  rcases h with ⟨_, c, hc, α, hα, hbound⟩
  refine ⟨hγ₁, c * Real.exp α, by positivity, α, hα, fun x ↦ (hbound x).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
  rcases le_total |x| 1 with hx | hx
  · nlinarith [Real.rpow_le_one (abs_nonneg x) hx hγ₁.le, Real.rpow_nonneg (abs_nonneg x) γ₂]
  · nlinarith [Real.rpow_le_rpow_of_exponent_le hx hγ]

/-- Any function satisfying `Real.HasExponentialDecayWith f γ` has exponential decay. -/
theorem HasExponentialDecayWith.hasExponentialDecay {f : ℝ → ℝ} {γ : ℝ}
    (h : HasExponentialDecayWith f γ) : HasExponentialDecay f := ⟨γ, h.1, h⟩

/-- Super-Gaussian decay implies Gaussian decay along the real axis. -/
theorem HasSuperGaussianDecay.hasGaussianDecay {f : ℝ → ℝ} (h : HasSuperGaussianDecay f) :
    HasGaussianDecay f := by rcases h with ⟨γ, hγ, hf⟩; exact hf.mono_exponent two_pos hγ.le

/-- Gaussian decay implies sub-Gaussian decay (with exponent `γ = 1`). -/
theorem HasGaussianDecay.hasSubGaussianDecay {f : ℝ → ℝ} (h : HasGaussianDecay f) :
    HasSubGaussianDecay f := ⟨1, one_pos, one_lt_two, h.mono_exponent one_pos one_le_two⟩

/-- Exponential decay of order `γ > 0` implies algebraic decay along the real axis. -/
theorem HasExponentialDecayWith.hasAlgebraicDecay {f : ℝ → ℝ} {γ : ℝ}
    (h : HasExponentialDecayWith f γ) : HasAlgebraicDecay f := by
  rcases h with ⟨hγ, c, hc, α, hα, hbound⟩
  set m : ℝ := min 1 α
  have hm : 0 < m := lt_min one_pos hα
  refine ⟨c * (2 : ℝ) ^ γ / m, by positivity, γ, hγ, fun x ↦ (hbound x).trans ?_⟩
  have hexp : Real.exp (-α * |x| ^ γ) ≤ (1 + α * |x| ^ γ)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (α * |x| ^ γ)])
  have hbase : 1 + |x| ≤ 2 * max 1 |x| := by
    rcases le_max_iff.mp (le_rfl : max 1 |x| ≤ max 1 |x|) with h1 | h1 <;>
      linarith [le_max_left (1 : ℝ) |x|, le_max_right (1 : ℝ) |x|]
  have hrpow : (1 + |x|) ^ γ ≤ (2 : ℝ) ^ γ * (1 + |x| ^ γ) := by
    calc (1 + |x|) ^ γ ≤ (2 * max 1 |x|) ^ γ := Real.rpow_le_rpow (by positivity) hbase hγ.le
      _ = (2 : ℝ) ^ γ * (max 1 |x|) ^ γ := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ (2 : ℝ) ^ γ * (1 + |x| ^ γ) := by
        gcongr
        rcases le_total 1 |x| with hx | hx
        · rw [max_eq_right hx]; linarith
        · rw [max_eq_left hx, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg x) γ]
  have hden : m * (1 + |x|) ^ γ ≤ (2 : ℝ) ^ γ * (1 + α * |x| ^ γ) := by
    calc m * (1 + |x|) ^ γ ≤ m * ((2 : ℝ) ^ γ * (1 + |x| ^ γ)) :=
          mul_le_mul_of_nonneg_left hrpow hm.le
      _ = (2 : ℝ) ^ γ * (m + m * |x| ^ γ) := by ring
      _ ≤ (2 : ℝ) ^ γ * (1 + α * |x| ^ γ) := by
        gcongr; exacts [min_le_left 1 α, min_le_right 1 α]
  calc c * Real.exp (-α * |x| ^ γ) ≤ c * (1 + α * |x| ^ γ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp hc.le
    _ = c * (2 : ℝ) ^ γ / ((2 : ℝ) ^ γ * (1 + α * |x| ^ γ)) := by
      field_simp [(Real.rpow_pos_of_pos two_pos γ).ne']
    _ ≤ c * (2 : ℝ) ^ γ / (m * (1 + |x|) ^ γ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = c * (2 : ℝ) ^ γ / m / (1 + |x|) ^ γ := div_mul_eq_div_div _ _ _

/-- Exponential decay along the real axis implies algebraic decay along the real axis. -/
theorem HasExponentialDecay.hasAlgebraicDecay {f : ℝ → ℝ} (h : HasExponentialDecay f) :
    HasAlgebraicDecay f := by rcases h with ⟨_, _, hf⟩; exact hf.hasAlgebraicDecay

/-! ### 2. Double-exponential perturbation and positive-density CDF/quantile theory -/

/-- The strictly positive double-exponential perturbation `x ↦ exp (-exp (x ^ 2))`. -/
def doubleExpPerturb (x : ℝ) : ℝ := Real.exp (-Real.exp (x ^ 2))
theorem doubleExpPerturb_def : doubleExpPerturb = fun x : ℝ ↦ Real.exp (-Real.exp (x ^ 2)) := by
  rfl
@[simp, grind =] theorem doubleExpPerturb_apply (x : ℝ) :
    doubleExpPerturb x = Real.exp (-Real.exp (x ^ 2)) := by rfl
theorem doubleExpPerturb_pos (x : ℝ) : 0 < doubleExpPerturb x := Real.exp_pos _
theorem contDiff_doubleExpPerturb : ContDiff ℝ ∞ doubleExpPerturb := by
  rw [doubleExpPerturb_def]; fun_prop
theorem integrable_doubleExpPerturb : Integrable doubleExpPerturb volume := by
  refine (integrable_exp_neg_mul_sq one_pos).mono'
    contDiff_doubleExpPerturb.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (doubleExpPerturb_pos x).le, doubleExpPerturb_apply, neg_one_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (by linarith [Real.add_one_le_exp (x ^ 2)]))

/-- `Real.doubleExpPerturb` decays faster than any exponential profile of finite positive exponent
`γ > 0`. -/
theorem hasExponentialDecayWith_doubleExpPerturb {γ : ℝ} (hγ : 0 < γ) :
    HasExponentialDecayWith doubleExpPerturb γ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (γ / 2)
  have hγm : γ ≤ 2 * (m : ℝ) := by linarith
  set M : ℝ := ((m + 1).factorial : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
  refine ⟨hγ, Real.exp (max 1 (M ^ m)), Real.exp_pos _, 1, one_pos, fun x ↦ ?_⟩
  rw [abs_of_pos (doubleExpPerturb_pos x), doubleExpPerturb_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rcases le_total |x| 1 with hx | hx
  · linarith [Real.rpow_le_one (abs_nonneg x) hx hγ.le, le_max_left (1 : ℝ) (M ^ m),
      Real.exp_pos (x ^ 2)]
  · have hrpow : |x| ^ γ ≤ (x ^ 2) ^ m := by
      calc |x| ^ γ ≤ |x| ^ (2 * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hγm
        _ = (|x| ^ (2 : ℝ)) ^ (m : ℝ) := Real.rpow_mul (abs_nonneg x) 2 m
        _ = (x ^ 2) ^ m := by rw [Real.rpow_two, sq_abs, Real.rpow_natCast]
    have hpow_le : (x ^ 2) ^ m - Real.exp (x ^ 2) ≤ M ^ m := by
      rcases le_total (x ^ 2) M with hxM | hxM
      · linarith [pow_le_pow_left₀ (sq_nonneg x) hxM m, Real.exp_pos (x ^ 2)]
      · have hfac := Real.pow_div_factorial_le_exp (x := x ^ 2) (sq_nonneg x) (m + 1)
        have hmul : (x ^ 2) ^ m * M ≤ M * Real.exp (x ^ 2) := by
          calc (x ^ 2) ^ m * M ≤ (x ^ 2) ^ m * x ^ 2 :=
                mul_le_mul_of_nonneg_left hxM (pow_nonneg (sq_nonneg x) m)
            _ = (x ^ 2) ^ (m + 1) := (pow_succ (x ^ 2) m).symm
            _ ≤ M * Real.exp (x ^ 2) := by rwa [div_le_iff₀ hM_pos, mul_comm] at hfac
        have hle : (x ^ 2) ^ m ≤ Real.exp (x ^ 2) :=
          le_of_mul_le_mul_left (by simpa [mul_comm] using hmul) hM_pos
        linarith [pow_nonneg hM_pos.le m]
    linarith [le_max_right (1 : ℝ) (M ^ m)]

/-- Cumulative distribution function `P(x) = ∫ t in (-∞, x], p(t) dt` of `p : ℝ → ℝ`. -/
def densityCDF (p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, p t

theorem densityCDF_def (p : ℝ → ℝ) (x : ℝ) : densityCDF p x = ∫ t in Iic x, p t := by rfl

@[simp, grind =] theorem densityCDF_apply (p : ℝ → ℝ) (x : ℝ) :
    densityCDF p x = ∫ t in Iic x, p t := by rfl

private lemma densityCDF_eq_add_intervalIntegral {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (x : ℝ) : densityCDF p x = densityCDF p 0 + ∫ t in (0 : ℝ)..x, p t := by
  rw [densityCDF_def, densityCDF_def,
    ← intervalIntegral.integral_Iic_sub_Iic hp_int.integrableOn hp_int.integrableOn]; ring

private lemma hasStrictDerivAt_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_int : Integrable p volume) (x : ℝ) : HasStrictDerivAt (densityCDF p) (p x) x := by
  rw [funext (densityCDF_eq_add_intervalIntegral hp_int)]
  exact (hp_cont.integral_hasStrictDerivAt 0 x).const_add (densityCDF p 0)

/-- For continuous integrable `p`, `Real.densityCDF p` has derivative `p x` at `x`. -/
theorem hasDerivAt_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_int : Integrable p volume) (x : ℝ) : HasDerivAt (densityCDF p) (p x) x :=
  (hasStrictDerivAt_densityCDF hp_cont hp_int x).hasDerivAt

/-- Derivative of `Real.densityCDF p` for continuous integrable `p`. -/
theorem deriv_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_int : Integrable p volume) :
    deriv (densityCDF p) = p := funext fun x ↦ (hasDerivAt_densityCDF hp_cont hp_int x).deriv

private lemma differentiable_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_int : Integrable p volume) : Differentiable ℝ (densityCDF p) :=
  fun x ↦ (hasDerivAt_densityCDF hp_cont hp_int x).differentiableAt

private lemma continuous_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_int : Integrable p volume) : Continuous (densityCDF p) :=
  (differentiable_densityCDF hp_cont hp_int).continuous

private lemma contDiff_one_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_int : Integrable p volume) : ContDiff ℝ 1 (densityCDF p) :=
  contDiff_one_iff_deriv.mpr
    ⟨differentiable_densityCDF hp_cont hp_int, by rwa [deriv_densityCDF hp_cont hp_int]⟩

private lemma contDiff_top_densityCDF {p : ℝ → ℝ} (hp_smooth : ContDiff ℝ ∞ p)
    (hp_int : Integrable p volume) : ContDiff ℝ ∞ (densityCDF p) :=
  contDiff_infty_iff_deriv.mpr ⟨differentiable_densityCDF hp_smooth.continuous hp_int,
    by rwa [deriv_densityCDF hp_smooth.continuous hp_int]⟩

private lemma strictMono_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) : StrictMono (densityCDF p) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_densityCDF hp_cont hp_int) hp_pos

private lemma tendsto_densityCDF_atBot {p : ℝ → ℝ} : Tendsto (densityCDF p) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

private lemma densityCDF_add_integral_Ioi {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (x : ℝ) : densityCDF p x + ∫ t in Ioi x, p t = 1 := by
  rw [densityCDF_def, intervalIntegral.integral_Iic_add_Ioi hp_int.integrableOn hp_int.integrableOn,
    hp_one]

private lemma tendsto_densityCDF_atTop {p : ℝ → ℝ} (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) : Tendsto (densityCDF p) atTop (𝓝 1) := by
  have h_ioi : Tendsto (fun x : ℝ ↦ ∫ t in Ioi x, p t) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ ↦ ∫ t in Iic x, p (-t)) atBot (𝓝 0) :=
      tendsto_integral_Iic_zero tendsto_id
    refine (hcomp.comp tendsto_neg_atTop_atBot).congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    have hsub := integral_image_eq_integral_abs_deriv_smul (s := Iic (-x)) measurableSet_Iic
      (f := Neg.neg) (f' := fun _ ↦ -1) (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt)
      neg_injective.injOn p
    have himg : Neg.neg '' Iic (-x) = Ici x := by ext t; simp
    rw [himg] at hsub; rw [← integral_Ici_eq_integral_Ioi, hsub]; simp
  have h1 : Tendsto (fun x : ℝ ↦ 1 - ∫ t in Ioi x, p t) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h_ioi
  rw [sub_zero] at h1
  exact h1.congr fun x ↦ by linarith [densityCDF_add_integral_Ioi hp_int hp_one x]

private lemma mem_Ioo_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (x : ℝ) :
    densityCDF p x ∈ Ioo (0 : ℝ) 1 := by
  have hmono := strictMono_densityCDF hp_cont hp_pos hp_int
  refine ⟨(setIntegral_nonneg measurableSet_Iic fun t _ ↦ (hp_pos t).le).trans_lt
    (hmono (sub_one_lt x)), ?_⟩
  have hlt := hmono (lt_add_one x)
  have hnn : 0 ≤ ∫ t in Ioi (x + 1), p t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (hp_pos t).le
  linarith [densityCDF_add_integral_Ioi hp_int hp_one (x + 1)]

private lemma range_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    range (densityCDF p) = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm
    (range_subset_iff.mpr (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one)) fun u hu ↦
    mem_range_of_exists_le_of_exists_ge (continuous_densityCDF hp_cont hp_int) ?_ ?_
  · obtain ⟨x, hx⟩ := (tendsto_densityCDF_atBot.eventually (gt_mem_nhds hu.1)).exists
    exact ⟨x, hx.le⟩
  · obtain ⟨x, hx⟩ :=
      ((tendsto_densityCDF_atTop hp_int hp_one).eventually (lt_mem_nhds hu.2)).exists
    exact ⟨x, hx.le⟩

/-- Quantile function `P⁻¹(u) = inf {x : ℝ | u ≤ P(x)}` inverting `Real.densityCDF p` on `(0, 1)`
(totalized by `0` outside `(0, 1)`). -/
def densityQuantile (p : ℝ → ℝ) (u : ℝ) : ℝ := sInf {x : ℝ | u ≤ densityCDF p x}

theorem densityQuantile_def (p : ℝ → ℝ) (u : ℝ) :
    densityQuantile p u = sInf {x : ℝ | u ≤ densityCDF p x} := by rfl

/-- `Real.densityQuantile p` is a left inverse of `Real.densityCDF p` on `ℝ`. -/
theorem densityQuantile_densityCDF {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (x : ℝ) : densityQuantile p (densityCDF p x) = x := by
  have hset : {t : ℝ | densityCDF p x ≤ densityCDF p t} = Ici x := by
    ext t; exact (strictMono_densityCDF hp_cont hp_pos hp_int).le_iff_le
  rw [densityQuantile_def, hset, csInf_Ici]

/-- `Real.densityQuantile p` is a right inverse of `Real.densityCDF p` on `(0, 1)`. -/
theorem densityCDF_densityQuantile {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    densityCDF p (densityQuantile p u) = u := by
  obtain ⟨x, rfl⟩ := (range_densityCDF hp_cont hp_pos hp_int hp_one).symm.subset hu
  rw [densityQuantile_densityCDF hp_cont hp_pos hp_int x]

private lemma strictMonoOn_densityQuantile {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    StrictMonoOn (densityQuantile p) (Ioo (0 : ℝ) 1) := fun _ hu₁ _ hu₂ hlt ↦
  (strictMono_densityCDF hp_cont hp_pos hp_int).lt_iff_lt.mp <| by
    rwa [densityCDF_densityQuantile hp_cont hp_pos hp_int hp_one hu₁,
      densityCDF_densityQuantile hp_cont hp_pos hp_int hp_one hu₂]

private def densityCDFOrderIso {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) : ℝ ≃o Ioo (0 : ℝ) 1 :=
  ((strictMono_densityCDF hp_cont hp_pos hp_int).orderIso (densityCDF p)).trans
    (Set.orderIsoOfEq _ _ (range_densityCDF hp_cont hp_pos hp_int hp_one))

private lemma densityCDFOrderIso_symm_eq {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1)
    (u : Ioo (0 : ℝ) 1) :
    (densityCDFOrderIso hp_cont hp_pos hp_int hp_one).symm u = densityQuantile p u := by
  set e := densityCDFOrderIso hp_cont hp_pos hp_int hp_one
  refine (strictMono_densityCDF hp_cont hp_pos hp_int).injective ?_
  rw [show densityCDF p (e.symm u) = (u : ℝ) from congrArg Subtype.val (e.apply_symm_apply u),
    densityCDF_densityQuantile hp_cont hp_pos hp_int hp_one u.2]

private lemma continuousOn_densityQuantile {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    ContinuousOn (densityQuantile p) (Ioo (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (densityCDFOrderIso hp_cont hp_pos hp_int hp_one).symm.continuous.congr
    (densityCDFOrderIso_symm_eq hp_cont hp_pos hp_int hp_one)

private def densityCDFOpenPartialHomeomorph {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    OpenPartialHomeomorph ℝ ℝ where
  toFun := densityCDF p
  invFun := densityQuantile p
  source := univ
  target := Ioo 0 1
  map_source' x _ := mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x
  map_target' _ _ := mem_univ _
  left_inv' x _ := densityQuantile_densityCDF hp_cont hp_pos hp_int x
  right_inv' _ hu := densityCDF_densityQuantile hp_cont hp_pos hp_int hp_one hu
  open_source := isOpen_univ
  open_target := isOpen_Ioo
  continuousOn_toFun := (continuous_densityCDF hp_cont hp_int).continuousOn
  continuousOn_invFun := continuousOn_densityQuantile hp_cont hp_pos hp_int hp_one

private lemma hasDerivAt_densityQuantile {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (densityQuantile p) (p (densityQuantile p u))⁻¹ u :=
  ((densityCDFOpenPartialHomeomorph hp_cont hp_pos hp_int hp_one).hasStrictDerivAt_symm hu
    (hp_pos _).ne' (hasStrictDerivAt_densityCDF hp_cont hp_int _)).hasDerivAt

private lemma contDiffOn_densityQuantile_of_contDiff {p : ℝ → ℝ} {n : WithTop ℕ∞}
    (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (hF : ContDiff ℝ n (densityCDF p)) :
    ContDiffOn ℝ n (densityQuantile p) (Ioo (0 : ℝ) 1) := fun _ hu ↦
  ((densityCDFOpenPartialHomeomorph hp_cont hp_pos hp_int hp_one).contDiffAt_symm_deriv
    (hp_pos _).ne' hu (hasDerivAt_densityCDF hp_cont hp_int _) hF.contDiffAt).contDiffWithinAt

/-! ### Standard Gaussian density, CDF, and quantile specialization -/

/-- The Hermite-normalized standard Gaussian probability density `k(x) = (√π)⁻¹ * exp (-x ^ 2)`. -/
def stdGaussianDensity (x : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2))
theorem stdGaussianDensity_def (x : ℝ) :
    stdGaussianDensity x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2)) := by rfl
theorem stdGaussianDensity_pos (x : ℝ) : 0 < stdGaussianDensity x := by
  rw [stdGaussianDensity_def]; positivity
theorem contDiff_stdGaussianDensity : ContDiff ℝ ∞ stdGaussianDensity := by
  rw [funext stdGaussianDensity_def]; fun_prop
private lemma continuous_stdGaussianDensity : Continuous stdGaussianDensity :=
  contDiff_stdGaussianDensity.continuous
theorem integrable_stdGaussianDensity : Integrable stdGaussianDensity volume := by
  have h : stdGaussianDensity = fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * x ^ 2) := by
    funext x; simp [stdGaussianDensity_def]
  rw [h]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
@[simp, grind =] theorem integral_stdGaussianDensity : ∫ x, stdGaussianDensity x = 1 := by
  have h : (∫ x, stdGaussianDensity x) =
      (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-1 * x ^ 2) := by
    simp_rw [stdGaussianDensity_def, neg_one_mul]; exact integral_const_mul _ _
  rw [h, integral_gaussian 1, div_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
/-- Cumulative distribution function `K(x) = ∫ t in (-∞, x], k(t) dt` of `stdGaussianDensity`. -/
def stdGaussianCDF (x : ℝ) : ℝ := ∫ t in Iic x, stdGaussianDensity t
theorem stdGaussianCDF_def (x : ℝ) : stdGaussianCDF x = ∫ t in Iic x, stdGaussianDensity t := by
  rfl
private lemma stdGaussianCDF_eq_densityCDF : stdGaussianCDF = densityCDF stdGaussianDensity := rfl
theorem hasDerivAt_stdGaussianCDF (x : ℝ) :
    HasDerivAt stdGaussianCDF (stdGaussianDensity x) x :=
  hasDerivAt_densityCDF continuous_stdGaussianDensity integrable_stdGaussianDensity x
@[simp, grind =] theorem deriv_stdGaussianCDF : deriv stdGaussianCDF = stdGaussianDensity :=
  deriv_densityCDF continuous_stdGaussianDensity integrable_stdGaussianDensity
theorem contDiff_stdGaussianCDF : ContDiff ℝ ∞ stdGaussianCDF :=
  contDiff_top_densityCDF contDiff_stdGaussianDensity integrable_stdGaussianDensity
theorem strictMono_stdGaussianCDF : StrictMono stdGaussianCDF :=
  strictMono_densityCDF continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity
theorem tendsto_stdGaussianCDF_atBot : Tendsto stdGaussianCDF atBot (𝓝 0) :=
  tendsto_densityCDF_atBot
theorem tendsto_stdGaussianCDF_atTop : Tendsto stdGaussianCDF atTop (𝓝 1) :=
  tendsto_densityCDF_atTop integrable_stdGaussianDensity integral_stdGaussianDensity
theorem mem_Ioo_stdGaussianCDF (x : ℝ) : stdGaussianCDF x ∈ Ioo (0 : ℝ) 1 :=
  mem_Ioo_densityCDF continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity integral_stdGaussianDensity x
@[simp, grind =] theorem range_stdGaussianCDF : range stdGaussianCDF = Ioo (0 : ℝ) 1 :=
  range_densityCDF continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity integral_stdGaussianDensity
/-- Quantile function `K⁻¹ : ℝ → ℝ` inverting `stdGaussianCDF` on `(0, 1)` (`0` outside). -/
def stdGaussianQuantile (u : ℝ) : ℝ := densityQuantile stdGaussianDensity u
theorem stdGaussianQuantile_def (u : ℝ) :
    stdGaussianQuantile u = densityQuantile stdGaussianDensity u := by rfl
@[simp, grind =] theorem stdGaussianQuantile_stdGaussianCDF (x : ℝ) :
    stdGaussianQuantile (stdGaussianCDF x) = x :=
  densityQuantile_densityCDF continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity x
@[simp, grind =] theorem stdGaussianCDF_stdGaussianQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stdGaussianCDF (stdGaussianQuantile u) = u :=
  densityCDF_densityQuantile continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity integral_stdGaussianDensity hu
theorem bijOn_stdGaussianQuantile : BijOn stdGaussianQuantile (Ioo (0 : ℝ) 1) univ := by
  refine ⟨fun _ _ ↦ mem_univ _, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_,
    fun x _ ↦ ⟨stdGaussianCDF x, mem_Ioo_stdGaussianCDF x, stdGaussianQuantile_stdGaussianCDF x⟩⟩
  rw [← stdGaussianCDF_stdGaussianQuantile hu₁, ← stdGaussianCDF_stdGaussianQuantile hu₂, heq]
theorem strictMonoOn_stdGaussianQuantile : StrictMonoOn stdGaussianQuantile (Ioo (0 : ℝ) 1) :=
  strictMonoOn_densityQuantile continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity integral_stdGaussianDensity
theorem contDiffOn_stdGaussianQuantile : ContDiffOn ℝ ∞ stdGaussianQuantile (Ioo (0 : ℝ) 1) :=
  contDiffOn_densityQuantile_of_contDiff continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity integral_stdGaussianDensity contDiff_stdGaussianCDF
theorem hasDerivAt_stdGaussianQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt stdGaussianQuantile (stdGaussianDensity (stdGaussianQuantile u))⁻¹ u :=
  hasDerivAt_densityQuantile continuous_stdGaussianDensity stdGaussianDensity_pos
    integrable_stdGaussianDensity integral_stdGaussianDensity hu
/-! ### 3. Monotone optimal-transport diffeomorphism $g = K^{-1} \circ P$ -/
/-- Monotone optimal-transport map `g = K⁻¹ ∘ P` pushing density `p` onto `stdGaussianDensity`. -/
def monotoneTransportMap (p : ℝ → ℝ) (x : ℝ) : ℝ := stdGaussianQuantile (densityCDF p x)
theorem monotoneTransportMap_def (p : ℝ → ℝ) (x : ℝ) :
    monotoneTransportMap p x = stdGaussianQuantile (densityCDF p x) := by rfl
@[simp, grind =] theorem monotoneTransportMap_apply (p : ℝ → ℝ) (x : ℝ) :
    monotoneTransportMap p x = stdGaussianQuantile (densityCDF p x) := by rfl
/-- Inverse monotone optimal-transport transformation `g⁻¹ = P⁻¹ ∘ K` on `ℝ`. -/
def monotoneTransportInv (p : ℝ → ℝ) (y : ℝ) : ℝ := densityQuantile p (stdGaussianCDF y)
theorem monotoneTransportInv_def (p : ℝ → ℝ) (y : ℝ) :
    monotoneTransportInv p y = densityQuantile p (stdGaussianCDF y) := by rfl
@[simp, grind =] theorem monotoneTransportInv_apply (p : ℝ → ℝ) (y : ℝ) :
    monotoneTransportInv p y = densityQuantile p (stdGaussianCDF y) := by rfl

section PositiveDensity
variable {p : ℝ → ℝ}
theorem monotoneTransportMap_inv (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    (∀ y : ℝ, monotoneTransportMap p (monotoneTransportInv p y) = y) ∧
      (∀ x : ℝ, monotoneTransportInv p (monotoneTransportMap p x) = x) := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [monotoneTransportMap_def, monotoneTransportInv_def,
      densityCDF_densityQuantile hp_cont hp_pos hp_int hp_one (mem_Ioo_stdGaussianCDF y),
      stdGaussianQuantile_stdGaussianCDF]
  · rw [monotoneTransportInv_def, monotoneTransportMap_def,
      stdGaussianCDF_stdGaussianQuantile (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x),
      densityQuantile_densityCDF hp_cont hp_pos hp_int]
theorem monotoneTransportMap_monotoneTransportInv (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (y : ℝ) :
    monotoneTransportMap p (monotoneTransportInv p y) = y :=
  (monotoneTransportMap_inv hp_cont hp_pos hp_int hp_one).1 y
theorem monotoneTransportInv_monotoneTransportMap (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (x : ℝ) :
    monotoneTransportInv p (monotoneTransportMap p x) = x :=
  (monotoneTransportMap_inv hp_cont hp_pos hp_int hp_one).2 x
theorem strictMono_monotoneTransportMap (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    StrictMono (monotoneTransportMap p) := fun x₁ x₂ hlt ↦ by
  rw [monotoneTransportMap_def, monotoneTransportMap_def]
  exact strictMonoOn_stdGaussianQuantile (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x₁)
    (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x₂)
    (strictMono_densityCDF hp_cont hp_pos hp_int hlt)
theorem strictMono_monotoneTransportInv (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    StrictMono (monotoneTransportInv p) := fun y₁ y₂ hlt ↦ by
  rw [monotoneTransportInv_def, monotoneTransportInv_def]
  exact strictMonoOn_densityQuantile hp_cont hp_pos hp_int hp_one (mem_Ioo_stdGaussianCDF y₁)
    (mem_Ioo_stdGaussianCDF y₂) (strictMono_stdGaussianCDF hlt)
theorem bijective_monotoneTransportMap (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    Function.Bijective (monotoneTransportMap p) :=
  ⟨Function.LeftInverse.injective (monotoneTransportInv_monotoneTransportMap hp_cont hp_pos
    hp_int hp_one), Function.RightInverse.surjective
    (monotoneTransportMap_monotoneTransportInv hp_cont hp_pos hp_int hp_one)⟩
theorem bijective_monotoneTransportInv (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    Function.Bijective (monotoneTransportInv p) :=
  ⟨Function.LeftInverse.injective (monotoneTransportMap_monotoneTransportInv hp_cont hp_pos
    hp_int hp_one), Function.RightInverse.surjective
    (monotoneTransportInv_monotoneTransportMap hp_cont hp_pos hp_int hp_one)⟩
theorem tendsto_monotoneTransportMap_atTop (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    Tendsto (monotoneTransportMap p) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [(tendsto_densityCDF_atTop hp_int hp_one).eventually
    (lt_mem_nhds (mem_Ioo_stdGaussianCDF B).2)] with x hx
  rw [← stdGaussianQuantile_stdGaussianCDF B, monotoneTransportMap_def]
  exact strictMonoOn_stdGaussianQuantile.monotoneOn (mem_Ioo_stdGaussianCDF B)
    (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x) hx.le
theorem contDiff_one_monotoneTransportMap (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    ContDiff ℝ 1 (monotoneTransportMap p) := by
  rw [funext (monotoneTransportMap_def p)]
  exact (contDiffOn_stdGaussianQuantile.of_le (by norm_num)).comp_contDiff
    (contDiff_one_densityCDF hp_cont hp_int) (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one)
theorem contDiff_one_monotoneTransportInv (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    ContDiff ℝ 1 (monotoneTransportInv p) := by
  rw [funext (monotoneTransportInv_def p)]
  exact (contDiffOn_densityQuantile_of_contDiff hp_cont hp_pos hp_int hp_one
    (contDiff_one_densityCDF hp_cont hp_int)).comp_contDiff
    (contDiff_stdGaussianCDF.of_le (by norm_num)) mem_Ioo_stdGaussianCDF
theorem contDiff_top_monotoneTransportMap (hp_smooth : ContDiff ℝ ∞ p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    ContDiff ℝ ∞ (monotoneTransportMap p) := by
  rw [funext (monotoneTransportMap_def p)]
  exact contDiffOn_stdGaussianQuantile.comp_contDiff (contDiff_top_densityCDF hp_smooth hp_int)
    (mem_Ioo_densityCDF hp_smooth.continuous hp_pos hp_int hp_one)
theorem contDiff_top_monotoneTransportInv (hp_smooth : ContDiff ℝ ∞ p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) :
    ContDiff ℝ ∞ (monotoneTransportInv p) := by
  rw [funext (monotoneTransportInv_def p)]
  exact (contDiffOn_densityQuantile_of_contDiff hp_smooth.continuous hp_pos hp_int hp_one
    (contDiff_top_densityCDF hp_smooth hp_int)).comp_contDiff
    contDiff_stdGaussianCDF mem_Ioo_stdGaussianCDF
theorem hasDerivAt_monotoneTransportMap (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (x : ℝ) :
    HasDerivAt (monotoneTransportMap p)
      (p x / stdGaussianDensity (monotoneTransportMap p x)) x := by
  rw [funext (monotoneTransportMap_def p)]
  exact ((hasDerivAt_stdGaussianQuantile
    (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x)).comp x
    (hasDerivAt_densityCDF hp_cont hp_int x)).congr_deriv (inv_mul_eq_div _ _)
theorem deriv_monotoneTransportMap (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (x : ℝ) :
    deriv (monotoneTransportMap p) x = p x / stdGaussianDensity (monotoneTransportMap p x) :=
  (hasDerivAt_monotoneTransportMap hp_cont hp_pos hp_int hp_one x).deriv
theorem deriv_monotoneTransportMap_pos (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (x : ℝ) :
    0 < deriv (monotoneTransportMap p) x := by
  rw [deriv_monotoneTransportMap hp_cont hp_pos hp_int hp_one x]
  exact div_pos (hp_pos x) (stdGaussianDensity_pos _)
theorem hasDerivAt_monotoneTransportInv (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (y : ℝ) :
    HasDerivAt (monotoneTransportInv p)
      (stdGaussianDensity y / p (monotoneTransportInv p y)) y := by
  rw [funext (monotoneTransportInv_def p)]
  exact ((hasDerivAt_densityQuantile hp_cont hp_pos hp_int hp_one
    (mem_Ioo_stdGaussianCDF y)).comp y (hasDerivAt_stdGaussianCDF y)).congr_deriv
    (inv_mul_eq_div _ _)
theorem deriv_monotoneTransportInv (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (y : ℝ) :
    deriv (monotoneTransportInv p) y = stdGaussianDensity y / p (monotoneTransportInv p y) :=
  (hasDerivAt_monotoneTransportInv hp_cont hp_pos hp_int hp_one y).deriv
theorem deriv_monotoneTransportInv_pos (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (y : ℝ) :
    0 < deriv (monotoneTransportInv p) y := by
  rw [deriv_monotoneTransportInv hp_cont hp_pos hp_int hp_one y]
  exact div_pos (stdGaussianDensity_pos y) (hp_pos _)
/-- Pointwise Jacobian identity `k(y) = p(g⁻¹(y)) * |(g⁻¹)'(y)|` everywhere on `ℝ`. -/
theorem stdGaussianDensity_eq_mul_abs_deriv_monotoneTransportInv (hp_cont : Continuous p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) (y : ℝ) :
    stdGaussianDensity y =
      p (monotoneTransportInv p y) * |deriv (monotoneTransportInv p) y| := by
  rw [abs_of_pos (deriv_monotoneTransportInv_pos hp_cont hp_pos hp_int hp_one y),
    deriv_monotoneTransportInv hp_cont hp_pos hp_int hp_one y,
    mul_div_cancel₀ _ (hp_pos _).ne']
/-- Pushforward identity `∫ x in A, k(g(x)) * g'(x) dx = ∫ x in A, p(x) dx`. -/
theorem setIntegral_stdGaussianDensity_comp_monotoneTransportMap_mul_deriv
    (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ x in A, stdGaussianDensity (monotoneTransportMap p x) * deriv (monotoneTransportMap p) x) =
      ∫ x in A, p x :=
  setIntegral_congr_fun hA fun x _ ↦ by
    rw [deriv_monotoneTransportMap hp_cont hp_pos hp_int hp_one x,
      mul_div_cancel₀ _ (stdGaussianDensity_pos _).ne']
theorem setIntegral_preimage_monotoneTransportInv_stdGaussianDensity
    (hp_cont : Continuous p) (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ y in monotoneTransportInv p ⁻¹' A, stdGaussianDensity y) = ∫ x in A, p x := by
  have himg : monotoneTransportMap p '' A = monotoneTransportInv p ⁻¹' A := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      change monotoneTransportInv p (monotoneTransportMap p x) ∈ A
      rwa [monotoneTransportInv_monotoneTransportMap hp_cont hp_pos hp_int hp_one x]
    · exact fun hy ↦ ⟨monotoneTransportInv p y, hy,
        monotoneTransportMap_monotoneTransportInv hp_cont hp_pos hp_int hp_one y⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul hA
    (fun x _ ↦ (hasDerivAt_monotoneTransportMap hp_cont hp_pos hp_int hp_one x).hasDerivWithinAt)
    (bijective_monotoneTransportMap hp_cont hp_pos hp_int hp_one).injective.injOn]
  refine setIntegral_congr_fun hA fun x _ ↦ ?_
  rw [abs_of_pos (div_pos (hp_pos x) (stdGaussianDensity_pos _)), smul_eq_mul,
    div_mul_cancel₀ _ (stdGaussianDensity_pos _).ne']
end PositiveDensity
/-! ### Regularized $L^2$ target density and Gaussian pullback bound -/
/-- Normalization constant `c = ∫ y, (f y ^ 2 + exp (-exp (y ^ 2))) dy`. -/
def regularizedNormConst (f : ℝ → ℝ) : ℝ := ∫ y, (f y ^ 2 + doubleExpPerturb y)
theorem regularizedNormConst_def (f : ℝ → ℝ) :
    regularizedNormConst f = ∫ y, (f y ^ 2 + doubleExpPerturb y) := by rfl
/-- Regularized positive density `p(x) = (f(x)^2 + exp(-exp(x^2))) / regularizedNormConst f`. -/
def regularizedDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x ^ 2 + doubleExpPerturb x) / regularizedNormConst f
theorem regularizedDensity_def (f : ℝ → ℝ) (x : ℝ) :
    regularizedDensity f x = (f x ^ 2 + doubleExpPerturb x) / regularizedNormConst f := by rfl
@[simp, grind =] theorem regularizedDensity_apply (f : ℝ → ℝ) (x : ℝ) :
    regularizedDensity f x = (f x ^ 2 + doubleExpPerturb x) / regularizedNormConst f := by rfl
theorem regularizedNormConst_pos {f : ℝ → ℝ} (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) :
    0 < regularizedNormConst f := by
  have h1 : 0 < ∫ y in Icc (0 : ℝ) 1, doubleExpPerturb y := by
    have hlow : (∫ _ in Icc (0 : ℝ) 1, doubleExpPerturb 1) ≤
        ∫ y in Icc (0 : ℝ) 1, doubleExpPerturb y :=
      setIntegral_mono_on (integrableOn_const (hs := by simp))
        integrable_doubleExpPerturb.integrableOn measurableSet_Icc fun y hy ↦ by
        rw [doubleExpPerturb_apply, doubleExpPerturb_apply]
        exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr
          (sq_le_sq' (by linarith [hy.1]) hy.2)))
    have hconst : (∫ _ in Icc (0 : ℝ) 1, doubleExpPerturb 1) = doubleExpPerturb 1 := by
      simp [Real.volume_real_Icc_of_le zero_le_one]
    linarith [doubleExpPerturb_pos 1]
  have h2 := setIntegral_le_integral (s := Icc (0 : ℝ) 1) integrable_doubleExpPerturb
    (Eventually.of_forall fun y ↦ (doubleExpPerturb_pos y).le)
  rw [regularizedNormConst_def]
  exact h1.trans_le (h2.trans (integral_mono integrable_doubleExpPerturb
    (hf_sq.add integrable_doubleExpPerturb) fun y ↦ by linarith [sq_nonneg (f y)]))
theorem continuous_regularizedDensity {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Continuous (regularizedDensity f) := by
  rw [funext (regularizedDensity_def f)]
  have hp : Continuous doubleExpPerturb := contDiff_doubleExpPerturb.continuous; fun_prop
theorem contDiff_regularizedDensity {f : ℝ → ℝ} (hf_smooth : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (regularizedDensity f) := by
  rw [funext (regularizedDensity_def f)]
  have hp : ContDiff ℝ ∞ doubleExpPerturb := contDiff_doubleExpPerturb; fun_prop
theorem regularizedDensity_pos {f : ℝ → ℝ} (hf_sq : Integrable (fun x ↦ f x ^ 2) volume)
    (x : ℝ) : 0 < regularizedDensity f x := by
  rw [regularizedDensity_def]
  exact div_pos (by linarith [sq_nonneg (f x), doubleExpPerturb_pos x])
    (regularizedNormConst_pos hf_sq)
theorem integrable_regularizedDensity {f : ℝ → ℝ}
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) :
    Integrable (regularizedDensity f) volume := by
  rw [funext (regularizedDensity_def f)]
  exact (hf_sq.add integrable_doubleExpPerturb).div_const (regularizedNormConst f)
theorem integral_regularizedDensity {f : ℝ → ℝ}
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) : ∫ x, regularizedDensity f x = 1 := by
  rw [funext (regularizedDensity_def f), integral_div, ← regularizedNormConst_def,
    div_self (regularizedNormConst_pos hf_sq).ne']
/-- Pointwise Gaussian decay bound on the weighted pullback `(W_{g⁻¹} f)(y)`. -/
theorem abs_pullback_regularizedDensity_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) (y : ℝ) :
    |(f (monotoneTransportInv (regularizedDensity f) y) *
        Real.sqrt |deriv (monotoneTransportInv (regularizedDensity f)) y|)| ≤
      Real.sqrt (regularizedNormConst f / Real.sqrt Real.pi) * Real.exp (-(y ^ 2 / 2)) := by
  set p := regularizedDensity f
  set gInv := monotoneTransportInv p
  have hc_pos : 0 < regularizedNormConst f := regularizedNormConst_pos hf_sq
  have hjac := stdGaussianDensity_eq_mul_abs_deriv_monotoneTransportInv
    (continuous_regularizedDensity hf_cont) (regularizedDensity_pos hf_sq)
    (integrable_regularizedDensity hf_sq) (integral_regularizedDensity hf_sq) y
  have hsq_le : f (gInv y) ^ 2 * |deriv gInv y| ≤
      regularizedNormConst f / Real.sqrt Real.pi * Real.exp (-(y ^ 2)) := by
    have hf_le : f (gInv y) ^ 2 ≤ regularizedNormConst f * p (gInv y) := by
      rw [show p (gInv y) = regularizedDensity f (gInv y) from rfl, regularizedDensity_def,
        mul_div_cancel₀ _ hc_pos.ne']
      linarith [doubleExpPerturb_pos (gInv y)]
    calc f (gInv y) ^ 2 * |deriv gInv y|
        ≤ regularizedNormConst f * p (gInv y) * |deriv gInv y| :=
          mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
      _ = regularizedNormConst f * stdGaussianDensity y := by rw [mul_assoc, ← hjac]
      _ = regularizedNormConst f / Real.sqrt Real.pi * Real.exp (-(y ^ 2)) := by
        rw [stdGaussianDensity_def]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  have hlhs : Real.sqrt (f (gInv y) ^ 2 * |deriv gInv y|) =
      |(f (gInv y) * Real.sqrt |deriv gInv y|)| := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hrhs : Real.sqrt (regularizedNormConst f / Real.sqrt Real.pi * Real.exp (-(y ^ 2))) =
      Real.sqrt (regularizedNormConst f / Real.sqrt Real.pi) * Real.exp (-(y ^ 2 / 2)) := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    have hsq : Real.exp (-(y ^ 2)) = (Real.exp (-(y ^ 2 / 2))) ^ 2 := by
      rw [pow_two (Real.exp (-(y ^ 2 / 2))), ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rwa [hlhs, hrhs] at hsqrt

/-- The weighted pullback `y ↦ f(g⁻¹(y)) * √|(g⁻¹)'(y)|` associated with
`Real.regularizedDensity f` has Gaussian decay along the real axis. -/
theorem hasGaussianDecay_pullback_regularizedDensity {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) :
    HasGaussianDecay fun y ↦
      f (monotoneTransportInv (regularizedDensity f) y) *
        Real.sqrt |deriv (monotoneTransportInv (regularizedDensity f)) y| := by
  rw [hasGaussianDecay_iff]
  have hc_pos : 0 < regularizedNormConst f / Real.sqrt Real.pi :=
    div_pos (regularizedNormConst_pos hf_sq) (Real.sqrt_pos.mpr Real.pi_pos)
  refine ⟨Real.sqrt (regularizedNormConst f / Real.sqrt Real.pi), Real.sqrt_pos.mpr hc_pos,
    1 / 2, by norm_num, fun y ↦ (abs_pullback_regularizedDensity_le hf_cont hf_sq y).trans_eq ?_⟩
  congr 2; ring

/-! ### Non-bi-Lipschitz behavior of $g = K^{-1} \circ P$ for algebraic decay -/

private lemma mills_upper_stdGaussianCDF {y : ℝ} (hy : 0 < y) :
    2 * y * (1 - stdGaussianCDF y) ≤ stdGaussianDensity y := by
  have htail : 1 - stdGaussianCDF y = ∫ t in Ioi y, stdGaussianDensity t := by
    rw [stdGaussianCDF_eq_densityCDF]
    linarith [densityCDF_add_integral_Ioi integrable_stdGaussianDensity
      integral_stdGaussianDensity y]
  let H : ℝ → ℝ := fun t ↦ -(2 * y)⁻¹ * stdGaussianDensity t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H ((t / y) * stdGaussianDensity t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).fun_neg
    have hd2 : HasDerivAt stdGaussianDensity (-2 * t * stdGaussianDensity t) t := by
      rw [funext stdGaussianDensity_def]
      exact (hd1.exp.const_mul (Real.sqrt Real.pi)⁻¹).congr_deriv (by ring)
    exact (hd2.const_mul (-(2 * y)⁻¹)).congr_deriv (by field_simp [hy.ne'])
  have h_ivl : ∀ B : ℝ, y ≤ B →
      (∫ t in y..B, stdGaussianDensity t) ≤ stdGaussianDensity y / (2 * y) := fun B hB ↦ by
    have hmono : (∫ t in y..B, stdGaussianDensity t) ≤
        ∫ t in y..B, (t / y) * stdGaussianDensity t :=
      intervalIntegral.integral_mono_on hB
        (continuous_stdGaussianDensity.intervalIntegrable y B)
        (((continuous_id.div_const y).mul continuous_stdGaussianDensity).intervalIntegrable y B)
        fun t ht ↦ le_mul_of_one_le_left (stdGaussianDensity_pos t).le ((one_le_div hy).mpr ht.1)
    have hftc : (∫ t in y..B, (t / y) * stdGaussianDensity t) = H B - H y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
        (((continuous_id.div_const y).mul continuous_stdGaussianDensity).intervalIntegrable y B)
    have hHB : H B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr (by positivity))) (stdGaussianDensity_pos B).le
    have hHy : -H y = stdGaussianDensity y / (2 * y) := by dsimp only [H]; ring
    linarith
  have hlim := intervalIntegral_tendsto_integral_Ioi y
    integrable_stdGaussianDensity.integrableOn tendsto_id
  rw [htail]
  exact (le_div_iff₀' (by positivity)).mp (le_of_tendsto hlim (eventually_atTop.mpr ⟨y, h_ivl⟩))

private lemma continuous_and_integrable_sq_inv_one_add_sq :
    Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ∧
      Integrable (fun x : ℝ ↦ ((1 + x ^ 2)⁻¹) ^ 2) volume := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun x ↦ by
      have : 0 ≤ x ^ 2 := sq_nonneg x
      linarith
  refine ⟨hcont, integrable_inv_one_add_sq.mono' (hcont.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  have hnn : 0 ≤ (1 + x ^ 2)⁻¹ := inv_nonneg.mpr (by linarith [sq_nonneg x])
  have hinv_le : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left hnn hinv_le

/-- For the rational target function `f(x) = (1 + x^2)⁻¹`, the derivative of the optimal-transport
coordinate transformation `monotoneTransportMap (regularizedDensity f)` tends to `0` as `x → +∞`,
showing that `g` is not bi-Lipschitz. -/
theorem tendsto_deriv_monotoneTransportMap_inv_one_add_sq_atTop :
    Tendsto (deriv (monotoneTransportMap (regularizedDensity fun x : ℝ ↦ (1 + x ^ 2)⁻¹)))
      atTop (𝓝 0) := by
  obtain ⟨hf_cont, hf_sq⟩ := continuous_and_integrable_sq_inv_one_add_sq
  let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  set p := regularizedDensity f
  set g := monotoneTransportMap p
  set C := regularizedNormConst f
  have hC_pos : 0 < C := regularizedNormConst_pos hf_sq
  have hp_cont : Continuous p := continuous_regularizedDensity hf_cont
  have hp_pos : ∀ x, 0 < p x := regularizedDensity_pos hf_sq
  have hp_int : Integrable p volume := integrable_regularizedDensity hf_sq
  have hp_one : ∫ x, p x = 1 := integral_regularizedDensity hf_sq
  have hg_top := tendsto_monotoneTransportMap_atTop hp_cont hp_pos hp_int hp_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (75 / 2 : ℝ))).div_atTop tendsto_id)
    (Eventually.of_forall fun x ↦
      (deriv_monotoneTransportMap_pos hp_cont hp_pos hp_int hp_one x).le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hg_top.eventually (eventually_ge_atTop (1 : ℝ))]
    with x hx1 hgx1
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx1
  have hp_upper : p x ≤ 3 / (C * x ^ 4) := by
    have hf_up : f x ^ 2 ≤ 1 / x ^ 4 := by
      dsimp only [f]; rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity)
        (by calc x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ ≤ (1 + x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) (by linarith) 2)
    have hpert_up : doubleExpPerturb x ≤ 2 / x ^ 4 := by
      have hfac := Real.pow_div_factorial_le_exp (x := x ^ 2) (sq_nonneg x) 2
      have hx4 : x ^ 4 / 2 ≤ Real.exp (x ^ 2) := by
        simpa [Nat.factorial, show (x ^ 2) ^ 2 = x ^ 4 by ring] using hfac
      rw [doubleExpPerturb_apply, Real.exp_neg, le_div_iff₀ (by positivity),
        inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (Real.exp (x ^ 2))]
    calc p x = (f x ^ 2 + doubleExpPerturb x) / C := regularizedDensity_def f x
      _ ≤ (1 / x ^ 4 + 2 / x ^ 4) / C :=
        div_le_div_of_nonneg_right (add_le_add hf_up hpert_up) hC_pos.le
      _ = 3 / (C * x ^ 4) := by field_simp [hC_pos.ne', hx_pos.ne']; ring
  have htail_low : (25 * C * x ^ 3)⁻¹ ≤ 1 - densityCDF p x := by
    have htail_eq : 1 - densityCDF p x = ∫ t in Ioi x, p t := by
      linarith [densityCDF_add_integral_Ioi hp_int hp_one x]
    have hsub := setIntegral_mono_set (s := Ioc x (2 * x)) (t := Ioi x) hp_int.integrableOn
      (ae_of_all _ fun t ↦ (hp_pos t).le) (Eventually.of_forall fun t ht ↦ ht.1)
    have hconst : (∫ _ in Ioc x (2 * x), (25 * C * x ^ 4)⁻¹) ≤ ∫ t in Ioc x (2 * x), p t :=
      setIntegral_mono_on (integrableOn_const (hs := by simp)) hp_int.integrableOn
        measurableSet_Ioc fun t ht ↦ by
        have h1t : 1 + t ^ 2 ≤ 5 * x ^ 2 := by nlinarith [ht.1, ht.2, hx1]
        have hft : (25 * x ^ 4)⁻¹ ≤ f t ^ 2 := by
          dsimp only [f]; rw [inv_pow]
          exact inv_anti₀ (by positivity)
            (by calc (1 + t ^ 2) ^ 2 ≤ (5 * x ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1t 2
              _ = 25 * x ^ 4 := by ring)
        calc (25 * C * x ^ 4)⁻¹ = (25 * x ^ 4)⁻¹ / C := by field_simp [hC_pos.ne', hx_pos.ne']
          _ ≤ (f t ^ 2 + doubleExpPerturb t) / C :=
            div_le_div_of_nonneg_right (by linarith [doubleExpPerturb_pos t]) hC_pos.le
          _ = p t := (regularizedDensity_def f t).symm
    have heval : (∫ _ in Ioc x (2 * x), (25 * C * x ^ 4)⁻¹) = (25 * C * x ^ 3)⁻¹ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      field_simp [hC_pos.ne', hx_pos.ne']; ring
    rw [htail_eq]; exact (heval ▸ hconst).trans hsub
  have hmills : 2 * g x * (1 - densityCDF p x) ≤ stdGaussianDensity (g x) := by
    have hcdf : stdGaussianCDF (g x) = densityCDF p x := by
      rw [show g x = stdGaussianQuantile (densityCDF p x) from monotoneTransportMap_def p x]
      exact stdGaussianCDF_stdGaussianQuantile (mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x)
    rw [← hcdf]; exact mills_upper_stdGaussianCDF (lt_of_lt_of_le one_pos hgx1)
  have hk_low : 2 * (25 * C * x ^ 3)⁻¹ ≤ stdGaussianDensity (g x) := by
    have h1P : 0 ≤ 1 - densityCDF p x := by
      linarith [(mem_Ioo_densityCDF hp_cont hp_pos hp_int hp_one x).2]
    exact (by nlinarith [htail_low] : 2 * (25 * C * x ^ 3)⁻¹ ≤ 2 * 1 * (1 - densityCDF p x)).trans
      ((mul_le_mul_of_nonneg_right (by linarith) h1P).trans hmills)
  rw [deriv_monotoneTransportMap hp_cont hp_pos hp_int hp_one x]
  calc p x / stdGaussianDensity (g x) ≤ (3 / (C * x ^ 4)) / (2 * (25 * C * x ^ 3)⁻¹) :=
        div_le_div₀ (by positivity) hp_upper (by positivity) hk_low
    _ = 75 / 2 / x := by field_simp [hC_pos.ne', hx_pos.ne']; ring

/-- The optimal-transport map `monotoneTransportMap (regularizedDensity (fun x ↦ (1 + x^2)⁻¹))`
is not anti-Lipschitz (hence not bi-Lipschitz) for any constant `K`. -/
theorem not_antilipschitzWith_monotoneTransportMap_inv_one_add_sq (K : ℝ≥0) :
    ¬ AntilipschitzWith K
        (monotoneTransportMap (regularizedDensity fun x : ℝ ↦ (1 + x ^ 2)⁻¹)) := by
  intro hanti
  obtain ⟨hf_cont, hf_sq⟩ := continuous_and_integrable_sq_inv_one_add_sq
  let p := regularizedDensity fun x : ℝ ↦ (1 + x ^ 2)⁻¹
  let g := monotoneTransportMap p
  have hp_cont : Continuous p := continuous_regularizedDensity hf_cont
  have hp_pos : ∀ x, 0 < p x := regularizedDensity_pos hf_sq
  have hp_int : Integrable p volume := integrable_regularizedDensity hf_sq
  have hp_one : ∫ x, p x = 1 := integral_regularizedDensity hf_sq
  rcases eq_or_ne K 0 with rfl | hK
  · have hdist := hanti.le_mul_dist 0 1
    simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hdist
    linarith [strictMono_monotoneTransportMap hp_cont hp_pos hp_int hp_one zero_lt_one]
  · have hK_pos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (tendsto_deriv_monotoneTransportMap_inv_one_add_sq_atTop.eventually
        (gt_mem_nhds (half_pos (inv_pos.mpr hK_pos))))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) (lt_add_one R)
      (contDiff_one_monotoneTransportMap hp_cont hp_pos hp_int hp_one).continuous.continuousOn
      fun t _ ↦ (hasDerivAt_monotoneTransportMap hp_cont hp_pos hp_int hp_one t).congr_deriv
        (deriv_monotoneTransportMap hp_cont hp_pos hp_int hp_one t).symm
    have hd := hanti.le_mul_dist R (R + 1)
    rw [Real.dist_eq, Real.dist_eq, show |R - (R + 1)| = 1 by norm_num, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (strictMono_monotoneTransportMap hp_cont hp_pos hp_int hp_one
        (lt_add_one R)))] at hd
    have hslope_ge : (K : ℝ)⁻¹ ≤ (g (R + 1) - g R) / (R + 1 - R) := by
      rw [add_sub_cancel_left, div_one, inv_le_iff_one_le_mul₀' hK_pos]; exact hd
    have hlt : deriv g c < (K : ℝ)⁻¹ / 2 := hR c hc_mem.1.le
    have hinv_pos : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hK_pos
    rw [← hc_eq] at hslope_ge
    exact not_lt_of_ge hslope_ge (hlt.trans (half_lt_self hinv_pos))

/-! ### 4. Power-law coordinate transformations and 1D iResNet blocks -/

/-- Power-law coordinate transformation `g(x) = x / (x ^ 2 + ε) ^ β` (`\label{eq:example_g}`). -/
def powerLawTransform (ε β x : ℝ) : ℝ := x / (x ^ 2 + ε) ^ β
theorem powerLawTransform_def (ε β x : ℝ) :
    powerLawTransform ε β x = x / (x ^ 2 + ε) ^ β := by rfl
@[simp, grind =] theorem powerLawTransform_zero (ε β : ℝ) : powerLawTransform ε β 0 = 0 := by
  simp [powerLawTransform_def]
@[simp, grind =] theorem powerLawTransform_neg (ε β x : ℝ) :
    powerLawTransform ε β (-x) = -powerLawTransform ε β x := by
  simp [powerLawTransform_def, neg_div]
private lemma powerLawTransform_eq_mul_rpow (ε β x : ℝ) (hε : 0 < ε) :
    powerLawTransform ε β x = x * (x ^ 2 + ε) ^ (-β) := by
  rw [powerLawTransform_def, Real.rpow_neg (by positivity), div_eq_mul_inv]
theorem contDiff_powerLawTransform {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    ContDiff ℝ ∞ (powerLawTransform ε β) := by
  rw [funext (powerLawTransform_eq_mul_rpow ε β · hε)]
  exact contDiff_id.mul (ContDiff.rpow_const_of_ne (by fun_prop) fun x ↦ by positivity)
theorem hasDerivAt_powerLawTransform {ε : ℝ} (hε : 0 < ε) (β x : ℝ) :
    HasDerivAt (powerLawTransform ε β)
      ((x ^ 2 + ε) ^ (-β - 1) * ((1 - 2 * β) * x ^ 2 + ε)) x := by
  rw [funext (powerLawTransform_eq_mul_rpow ε β · hε)]
  have hpos : 0 < x ^ 2 + ε := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const ε
  refine ((hasDerivAt_id x).mul (hquad.rpow_const (p := -β) (Or.inl hpos.ne'))).congr_deriv ?_
  have hsplit : (x ^ 2 + ε) ^ (-β) = (x ^ 2 + ε) ^ (-β - 1) * (x ^ 2 + ε) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [one_mul, id_eq, hsplit]; ring
theorem deriv_powerLawTransform {ε : ℝ} (hε : 0 < ε) (β x : ℝ) :
    deriv (powerLawTransform ε β) x = (x ^ 2 + ε) ^ (-β - 1) * ((1 - 2 * β) * x ^ 2 + ε) :=
  (hasDerivAt_powerLawTransform hε β x).deriv
theorem deriv_powerLawTransform_pos {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) (x : ℝ) :
    0 < deriv (powerLawTransform ε β) x := by
  rw [deriv_powerLawTransform hε β x]
  have h1 : 0 < 1 - 2 * β := by linarith
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
theorem strictMono_powerLawTransform {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    StrictMono (powerLawTransform ε β) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_powerLawTransform hε β) fun x ↦ by
    rw [← deriv_powerLawTransform hε β x]; exact deriv_powerLawTransform_pos hε hβ x
private lemma abs_powerLawTransform_bounds_of_ge {ε β x : ℝ} (hε : 0 < ε)
    (hx : max 1 (Real.sqrt ε) ≤ |x|) :
    min 1 ((2 : ℝ) ^ (-β)) * |x| ^ (1 - 2 * β) ≤ |powerLawTransform ε β x| ∧
      |powerLawTransform ε β x| ≤ max 1 ((2 : ℝ) ^ (-β)) * |x| ^ (1 - 2 * β) := by
  have hx_pos : 0 < |x| := lt_of_lt_of_le one_pos ((le_max_left 1 (Real.sqrt ε)).trans hx)
  have hx2_pos : 0 < x ^ 2 := by rw [← sq_abs]; positivity
  have hxε : ε ≤ x ^ 2 := by
    calc ε = Real.sqrt ε ^ 2 := (Real.sq_sqrt hε.le).symm
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg ε) ((le_max_right _ _).trans hx) 2
      _ = x ^ 2 := sq_abs x
  have habs_eq : |powerLawTransform ε β x| = |x| * (x ^ 2 + ε) ^ (-β) := by
    rw [powerLawTransform_eq_mul_rpow ε β x hε, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hx_rpow : (x ^ 2) ^ (-β) = |x| ^ (-2 * β) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have h2x_rpow : (2 * x ^ 2) ^ (-β) = (2 : ℝ) ^ (-β) * |x| ^ (-2 * β) := by
    rw [Real.mul_rpow zero_le_two hx2_pos.le, hx_rpow]
  have hfactor : min 1 ((2 : ℝ) ^ (-β)) * |x| ^ (-2 * β) ≤ (x ^ 2 + ε) ^ (-β) ∧
      (x ^ 2 + ε) ^ (-β) ≤ max 1 ((2 : ℝ) ^ (-β)) * |x| ^ (-2 * β) := by
    rcases le_total 0 (-β) with hβ0 | hβ0
    · have h1 := Real.rpow_le_rpow hx2_pos.le (by linarith : x ^ 2 ≤ x ^ 2 + ε) hβ0
      have h2 := Real.rpow_le_rpow (by positivity) (by linarith : x ^ 2 + ε ≤ 2 * x ^ 2) hβ0
      rw [hx_rpow] at h1; rw [h2x_rpow] at h2
      exact ⟨(mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) (min_le_left _ _)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))⟩
    · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : x ^ 2 + ε ≤ 2 * x ^ 2)
        hβ0
      have h2 := Real.rpow_le_rpow_of_nonpos hx2_pos (by linarith : x ^ 2 ≤ x ^ 2 + ε) hβ0
      rw [h2x_rpow] at h1; rw [hx_rpow] at h2
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx_pos.le _)).trans
        h1, h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) (le_max_left _ _))⟩
  have hmul_id : ∀ c : ℝ, |x| * (c * |x| ^ (-2 * β)) = c * |x| ^ (1 - 2 * β) := fun c ↦ by
    rw [show |x| * (c * |x| ^ (-2 * β)) = c * (|x| ^ (1 : ℝ) * |x| ^ (-2 * β)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_add hx_pos]; congr 2; ring
  rw [habs_eq, ← hmul_id, ← hmul_id]
  exact ⟨mul_le_mul_of_nonneg_left hfactor.1 hx_pos.le,
    mul_le_mul_of_nonneg_left hfactor.2 hx_pos.le⟩
private lemma tendsto_powerLawTransform_atTop {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    Tendsto (powerLawTransform ε β) atTop atTop := by
  have hγ : 0 < 1 - 2 * β := by linarith
  have hc₁ : 0 < min (1 : ℝ) ((2 : ℝ) ^ (-β)) := lt_min one_pos (Real.rpow_pos_of_pos two_pos _)
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hγ).const_mul_atTop hc₁)
  filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt ε))] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos ((le_max_left 1 (Real.sqrt ε)).trans hx)
  have hgx_pos : 0 < powerLawTransform ε β x := by
    simpa only [powerLawTransform_zero] using strictMono_powerLawTransform hε hβ hx_pos
  have hb := (abs_powerLawTransform_bounds_of_ge hε (β := β) (by rwa [abs_of_pos hx_pos])).1
  rwa [abs_of_pos hx_pos, abs_of_pos hgx_pos] at hb
theorem bijective_powerLawTransform {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    Function.Bijective (powerLawTransform ε β) := by
  refine ⟨(strictMono_powerLawTransform hε hβ).injective, fun y ↦ ?_⟩
  have hbot : Tendsto (powerLawTransform ε β) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp ((tendsto_powerLawTransform_atTop hε hβ).comp
      tendsto_neg_atBot_atTop)).congr fun x ↦ by simp [Function.comp_apply]
  exact mem_range_of_exists_le_of_exists_ge (contDiff_powerLawTransform hε β).continuous
    (hbot.eventually (eventually_le_atBot y)).exists
    ((tendsto_powerLawTransform_atTop hε hβ).eventually (eventually_ge_atTop y)).exists
theorem abs_powerLawTransform_lt_rpow {ε β x : ℝ} (hε : 0 < ε) (hβ₀ : 0 < β)
    (_hβ : β < 1 / 2) (hx : x ≠ 0) : |powerLawTransform ε β x| < |x| ^ (1 - 2 * β) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hx_rpow : (x ^ 2) ^ β = |x| ^ (2 * β) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul hx_pos.le]
  rw [powerLawTransform_def, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc |x| / (x ^ 2 + ε) ^ β < |x| / (x ^ 2) ^ β :=
        div_lt_div_of_pos_left hx_pos (Real.rpow_pos_of_pos hx2_pos β)
          (Real.rpow_lt_rpow hx2_pos.le (by linarith) hβ₀)
    _ = |x| ^ (1 : ℝ) / |x| ^ (2 * β) := by rw [Real.rpow_one, hx_rpow]
    _ = |x| ^ (1 - 2 * β) := (Real.rpow_sub hx_pos 1 (2 * β)).symm
theorem abs_powerLawTransform_le_rpow {ε β : ℝ} (hε : 0 < ε) (hβ₀ : 0 < β) (hβ : β < 1 / 2)
    (x : ℝ) : |powerLawTransform ε β x| ≤ |x| ^ (1 - 2 * β) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [powerLawTransform_zero, abs_zero, Real.zero_rpow (by linarith)]
  · exact (abs_powerLawTransform_lt_rpow hε hβ₀ hβ hx).le
theorem rpow_lt_abs_powerLawTransform {ε β x : ℝ} (hε : 0 < ε) (hβ : β < 0) (hx : x ≠ 0) :
    |x| ^ (1 - 2 * β) < |powerLawTransform ε β x| := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hx_rpow : (x ^ 2) ^ β = |x| ^ (2 * β) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul hx_pos.le]
  rw [powerLawTransform_def, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc |x| ^ (1 - 2 * β) = |x| ^ (1 : ℝ) / |x| ^ (2 * β) := Real.rpow_sub hx_pos 1 (2 * β)
    _ = |x| / (x ^ 2) ^ β := by rw [Real.rpow_one, hx_rpow]
    _ < |x| / (x ^ 2 + ε) ^ β :=
      div_lt_div_of_pos_left hx_pos (Real.rpow_pos_of_pos (by positivity) β)
        (Real.rpow_lt_rpow_of_neg hx2_pos (by linarith) hβ)
theorem rpow_le_abs_powerLawTransform {ε β : ℝ} (hε : 0 < ε) (hβ : β < 0) (x : ℝ) :
    |x| ^ (1 - 2 * β) ≤ |powerLawTransform ε β x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [powerLawTransform_zero, abs_zero, Real.zero_rpow (by linarith)]
  · exact (rpow_lt_abs_powerLawTransform hε hβ hx).le
/-- Inverse coordinate transformation `g⁻¹ : ℝ → ℝ` of `powerLawTransform ε β`. -/
def powerLawTransformInv (ε β y : ℝ) : ℝ := sInf {x : ℝ | y ≤ powerLawTransform ε β x}
theorem powerLawTransformInv_def (ε β y : ℝ) :
    powerLawTransformInv ε β y = sInf {x : ℝ | y ≤ powerLawTransform ε β x} := by rfl
@[grind =] theorem powerLawTransformInv_powerLawTransform {ε β : ℝ} (hε : 0 < ε)
    (hβ : β < 1 / 2) (x : ℝ) : powerLawTransformInv ε β (powerLawTransform ε β x) = x := by
  have hset : {t : ℝ | powerLawTransform ε β x ≤ powerLawTransform ε β t} = Ici x := by
    ext t; exact (strictMono_powerLawTransform hε hβ).le_iff_le
  rw [powerLawTransformInv_def, hset, csInf_Ici]
@[grind =] theorem powerLawTransform_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε)
    (hβ : β < 1 / 2) (y : ℝ) : powerLawTransform ε β (powerLawTransformInv ε β y) = y := by
  obtain ⟨x, rfl⟩ := (bijective_powerLawTransform hε hβ).surjective y
  rw [powerLawTransformInv_powerLawTransform hε hβ x]
theorem strictMono_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    StrictMono (powerLawTransformInv ε β) := fun y₁ y₂ hlt ↦
  (strictMono_powerLawTransform hε hβ).lt_iff_lt.mp <| by
    rwa [powerLawTransform_powerLawTransformInv hε hβ y₁,
      powerLawTransform_powerLawTransformInv hε hβ y₂]
theorem bijective_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    Function.Bijective (powerLawTransformInv ε β) :=
  ⟨Function.LeftInverse.injective (powerLawTransform_powerLawTransformInv hε hβ),
    Function.RightInverse.surjective (powerLawTransformInv_powerLawTransform hε hβ)⟩
private def powerLawHomeomorph {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) : ℝ ≃ₜ ℝ :=
  ((strictMono_powerLawTransform hε hβ).orderIsoOfSurjective _
    (bijective_powerLawTransform hε hβ).surjective).toHomeomorph
private lemma powerLawHomeomorph_symm_eq {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    ⇑(powerLawHomeomorph hε hβ).symm = powerLawTransformInv ε β := by
  funext y
  refine (strictMono_powerLawTransform hε hβ).injective ?_
  rw [show powerLawTransform ε β ((powerLawHomeomorph hε hβ).symm y) = y from
    (powerLawHomeomorph hε hβ).apply_symm_apply y, powerLawTransform_powerLawTransformInv hε hβ y]
theorem contDiff_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    ContDiff ℝ ∞ (powerLawTransformInv ε β) := by
  rw [← powerLawHomeomorph_symm_eq hε hβ]
  exact (powerLawHomeomorph hε hβ).contDiff_symm_deriv
    (fun x ↦ (deriv_powerLawTransform_pos hε hβ x).ne')
    (fun x ↦ (hasDerivAt_powerLawTransform hε β x).congr_deriv
      (deriv_powerLawTransform hε β x).symm) (contDiff_powerLawTransform hε β)
theorem hasDerivAt_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) (y : ℝ) :
    HasDerivAt (powerLawTransformInv ε β)
      ((powerLawTransformInv ε β y ^ 2 + ε) ^ (β + 1) /
        ((1 - 2 * β) * powerLawTransformInv ε β y ^ 2 + ε)) y := by
  set x := powerLawTransformInv ε β y
  have hsymm := (powerLawHomeomorph hε hβ).toOpenPartialHomeomorph.hasStrictDerivAt_symm
    (mem_univ y) (deriv_powerLawTransform_pos hε hβ x).ne' (by
      rw [show (powerLawHomeomorph hε hβ).toOpenPartialHomeomorph.symm y = x from
        congrFun (powerLawHomeomorph_symm_eq hε hβ) y]
      exact (contDiff_powerLawTransform hε β).contDiffAt.hasStrictDerivAt
        ((hasDerivAt_powerLawTransform hε β x).congr_deriv
          (deriv_powerLawTransform hε β x).symm) (by simp))
  have hd : HasDerivAt (powerLawTransformInv ε β) (deriv (powerLawTransform ε β) x)⁻¹ y := by
    rw [← powerLawHomeomorph_symm_eq hε hβ]; exact hsymm.hasDerivAt
  refine hd.congr_deriv ?_
  rw [deriv_powerLawTransform hε β x, mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ x ^ 2 + ε),
    show -(-β - 1) = β + 1 by ring, div_eq_mul_inv]
theorem deriv_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) (y : ℝ) :
    deriv (powerLawTransformInv ε β) y =
      (powerLawTransformInv ε β y ^ 2 + ε) ^ (β + 1) /
        ((1 - 2 * β) * powerLawTransformInv ε β y ^ 2 + ε) :=
  (hasDerivAt_powerLawTransformInv hε hβ y).deriv
theorem deriv_powerLawTransformInv_pos {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) (y : ℝ) :
    0 < deriv (powerLawTransformInv ε β) y := by
  rw [deriv_powerLawTransformInv hε hβ y]
  have h1 : 0 < 1 - 2 * β := by linarith
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
private lemma abs_powerLawTransform_eq {ε β x : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    |powerLawTransform ε β x| = powerLawTransform ε β |x| := by
  rcases le_total 0 x with hx | hx
  · have hgx : 0 ≤ powerLawTransform ε β x := by
      simpa only [powerLawTransform_zero] using (strictMono_powerLawTransform hε hβ).monotone hx
    rw [abs_of_nonneg hx, abs_of_nonneg hgx]
  · have hgx : powerLawTransform ε β x ≤ 0 := by
      simpa only [powerLawTransform_zero] using (strictMono_powerLawTransform hε hβ).monotone hx
    rw [abs_of_nonpos hx, abs_of_nonpos hgx, powerLawTransform_neg]
/-- Asymptotic power-law lower bound `c₀ * |y| ^ ((1 - 2 * β)⁻¹) ≤ |g⁻¹(y)|` for `R ≤ |y|`. -/
theorem exists_rpow_le_abs_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    ∃ c₀ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ y : ℝ, R ≤ |y| →
      c₀ * |y| ^ ((1 - 2 * β)⁻¹) ≤ |powerLawTransformInv ε β y| := by
  have hγ : 0 < 1 - 2 * β := by linarith
  set R₀ : ℝ := max 1 (Real.sqrt ε)
  set R : ℝ := powerLawTransform ε β R₀
  have hR_pos : 0 < R := by
    simpa only [powerLawTransform_zero] using
      strictMono_powerLawTransform hε hβ (lt_of_lt_of_le one_pos (le_max_left _ _))
  set c₂ : ℝ := max 1 ((2 : ℝ) ^ (-β))
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c₂ ^ (-(1 - 2 * β)⁻¹), Real.rpow_pos_of_pos hc₂_pos _, R, hR_pos, fun y hy ↦ ?_⟩
  set x := powerLawTransformInv ε β y
  have hgxy : powerLawTransform ε β x = y := powerLawTransform_powerLawTransformInv hε hβ y
  have hxR₀ : R₀ ≤ |x| := (strictMono_powerLawTransform hε hβ).le_iff_le.mp <| by
    rwa [← abs_powerLawTransform_eq hε hβ, hgxy]
  have hup := (abs_powerLawTransform_bounds_of_ge hε (β := β) hxR₀).2
  rw [hgxy] at hup
  have hrpow := Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hc₂_pos).mpr hup)
    (inv_pos.mpr hγ).le
  rwa [Real.div_rpow (abs_nonneg y) hc₂_pos.le, ← Real.rpow_mul (abs_nonneg x),
    mul_inv_cancel₀ hγ.ne', Real.rpow_one, div_eq_inv_mul, ← Real.rpow_neg hc₂_pos.le] at hrpow
private lemma hasTemperateGrowth_quad_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (fun x : ℝ ↦ (a * x ^ 2 + b) ^ r).HasTemperateGrowth := by
  set s : ℝ := Real.sqrt (a / b)
  have hs_sq : s ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  have hrew : (fun x : ℝ ↦ (a * x ^ 2 + b) ^ r) = fun x : ℝ ↦ b ^ r * (1 + ‖s * x‖ ^ 2) ^ r := by
    funext x
    have hq : a * x ^ 2 + b = b * (1 + ‖s * x‖ ^ 2) := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, hs_sq]; field_simp [hb.ne']; ring
    rw [hq, Real.mul_rpow hb.le (by positivity)]
  rw [hrew]
  exact (Function.HasTemperateGrowth.const (b ^ r)).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ r).comp (by fun_prop))
private lemma hasTemperateGrowth_of_deriv_comp {h Φ : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hΦ : Φ.HasTemperateGrowth) (hderiv : deriv h = Φ ∘ h) {k₀ : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound₀ : ∀ y : ℝ, ‖h y‖ ≤ C₀ * (1 + ‖y‖) ^ k₀) : h.HasTemperateGrowth := by
  have hunif : ∀ m : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ i ≤ m, ∀ y : ℝ, ‖iteratedFDeriv ℝ i h y‖ ≤ C * (1 + ‖y‖) ^ k := by
    intro m; induction m with
    | zero =>
      refine ⟨k₀, C₀, hC₀, fun i hi y ↦ ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi; simpa using hbound₀ y
    | succ m ih =>
      obtain ⟨k₁, C₁, hC₁, h₁⟩ := ih
      obtain ⟨k₂, C₂, _, h₂⟩ := hΦ.norm_iteratedFDeriv_le_uniform m
      have h₁_zero : ∀ y : ℝ, ‖h y‖ ≤ C₁ * (1 + ‖y‖) ^ k₁ := fun y ↦ by
        simpa using h₁ 0 (Nat.zero_le m) y
      set C₃ : ℝ := ∑ j ∈ Finset.range (k₂ + 1), C₂ * (k₂.choose j : ℝ) * C₁ ^ j
      set k_new : ℕ := max k₁ (k₁ * k₂ + k₁ * m)
      set C_new : ℝ := max C₁ ((m.factorial : ℝ) * C₃ * (1 + C₁) ^ m)
      have hC_new_nn : 0 ≤ C_new := hC₁.trans (le_max_left _ _)
      refine ⟨k_new, C_new, hC_new_nn, fun i hi y ↦ ?_⟩
      have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact (h₁ i (Nat.lt_succ_iff.mp hlt) y).trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_right₀ h1y (le_max_left _ _)) (by positivity) hC_new_nn)
      · have heq_norm : ‖iteratedFDeriv ℝ (m + 1) h y‖ = ‖iteratedFDeriv ℝ m (Φ ∘ h) y‖ := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', hderiv]
        have hΦ_bound : ∀ j ≤ m, ‖iteratedFDeriv ℝ j Φ (h y)‖ ≤ C₃ * (1 + ‖y‖) ^ (k₁ * k₂) := by
          intro j hj
          calc ‖iteratedFDeriv ℝ j Φ (h y)‖ ≤ C₂ * (1 + ‖h y‖) ^ k₂ := h₂ j hj (h y)
            _ = ∑ l ∈ Finset.range (k₂ + 1), C₂ * (‖h y‖ ^ l * (k₂.choose l : ℝ)) := by
              rw [add_comm, add_pow, Finset.mul_sum]; simp
            _ ≤ ∑ l ∈ Finset.range (k₂ + 1),
                C₂ * (k₂.choose l : ℝ) * C₁ ^ l * (1 + ‖y‖) ^ (k₁ * k₂) := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hhl := pow_le_pow_left₀ (norm_nonneg _) (h₁_zero y) l
              rw [mul_pow, ← pow_mul] at hhl
              have hpow_le : (1 + ‖y‖) ^ (k₁ * l) ≤ (1 + ‖y‖) ^ (k₁ * k₂) :=
                pow_le_pow_right₀ h1y
                  (Nat.mul_le_mul_left k₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
              calc C₂ * (‖h y‖ ^ l * (k₂.choose l : ℝ))
                  ≤ C₂ * (C₁ ^ l * (1 + ‖y‖) ^ (k₁ * k₂) * (k₂.choose l : ℝ)) := by
                    gcongr
                    exact hhl.trans (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hC₁ l))
                _ = C₂ * (k₂.choose l : ℝ) * C₁ ^ l * (1 + ‖y‖) ^ (k₁ * k₂) := by ring
            _ = C₃ * (1 + ‖y‖) ^ (k₁ * k₂) := by simp [C₃, Finset.sum_mul]
        have hh_bound : ∀ j, 1 ≤ j → j ≤ m →
            ‖iteratedFDeriv ℝ j h y‖ ≤ ((1 + C₁) * (1 + ‖y‖) ^ k₁) ^ j := fun j _ hjm ↦
          (h₁ j hjm y).trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
            (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h1y))
              (by omega)))
        rw [heq_norm]
        refine (norm_iteratedFDeriv_comp_le hΦ.1 hh (mod_cast le_top) y hΦ_bound hh_bound).trans ?_
        rw [mul_pow, ← pow_mul, show (m.factorial : ℝ) * (C₃ * (1 + ‖y‖) ^ (k₁ * k₂)) *
            ((1 + C₁) ^ m * (1 + ‖y‖) ^ (k₁ * m)) =
            ((m.factorial : ℝ) * C₃ * (1 + C₁) ^ m) * (1 + ‖y‖) ^ (k₁ * k₂ + k₁ * m) by
          rw [pow_add]; ring]
        exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ h1y (le_max_right _ _))
          (by positivity) hC_new_nn
  refine ⟨hh, fun n ↦ ?_⟩
  obtain ⟨k, C, _, h⟩ := hunif n; exact ⟨k, C, h n le_rfl⟩
/-- `Real.powerLawTransformInv ε β` has temperate growth on `ℝ` for `ε > 0` and `β < 1 / 2`. -/
theorem hasTemperateGrowth_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε) (hβ : β < 1 / 2) :
    (powerLawTransformInv ε β).HasTemperateGrowth := by
  have hγ : 0 < 1 - 2 * β := by linarith
  have hγ_inv : 0 < (1 - 2 * β)⁻¹ := inv_pos.mpr hγ
  set h := powerLawTransformInv ε β
  let Φ : ℝ → ℝ := fun x ↦ (1 * x ^ 2 + ε) ^ (β + 1) * ((1 - 2 * β) * x ^ 2 + ε) ^ (-1 : ℝ)
  have hΦ := (hasTemperateGrowth_quad_rpow one_pos hε (β + 1)).mul
    (hasTemperateGrowth_quad_rpow hγ hε (-1))
  have hderiv : deriv h = Φ ∘ h := funext fun y ↦ by
    rw [deriv_powerLawTransformInv hε hβ y]; dsimp only [Φ, Function.comp_apply]
    rw [one_mul, Real.rpow_neg_one, div_eq_mul_inv]
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 - 2 * β)⁻¹
  set R₀ : ℝ := max 1 (Real.sqrt ε)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set c₁ : ℝ := min 1 ((2 : ℝ) ^ (-β))
  have hc₁_pos : 0 < c₁ := lt_min one_pos (Real.rpow_pos_of_pos two_pos _)
  set C₀ : ℝ := R₀ + c₁ ^ (-(1 - 2 * β)⁻¹)
  refine hasTemperateGrowth_of_deriv_comp (contDiff_powerLawTransformInv hε hβ) hΦ hderiv
    (C₀ := C₀) (k₀ := k₀) (by positivity) fun y ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  rcases le_or_gt |h y| R₀ with hle | hgt
  · calc |h y| ≤ R₀ * 1 := by linarith
      _ ≤ C₀ * (1 + |y|) ^ k₀ :=
        mul_le_mul (by linarith [Real.rpow_pos_of_pos hc₁_pos (-(1 - 2 * β)⁻¹)])
          (one_le_pow₀ h1y) zero_le_one (by positivity)
  · have hlow := (abs_powerLawTransform_bounds_of_ge hε (β := β) hgt.le).1
    rw [powerLawTransform_powerLawTransformInv hε hβ y] at hlow
    have hrpow := Real.rpow_le_rpow (by positivity) ((le_div_iff₀' hc₁_pos).mpr hlow) hγ_inv.le
    rw [← Real.rpow_mul (abs_nonneg (h y)), mul_inv_cancel₀ hγ.ne', Real.rpow_one,
      Real.div_rpow (abs_nonneg y) hc₁_pos.le, div_eq_inv_mul,
      ← Real.rpow_neg hc₁_pos.le] at hrpow
    have hy_rpow : |y| ^ (1 - 2 * β)⁻¹ ≤ (1 + |y|) ^ k₀ :=
      (Real.rpow_le_rpow (abs_nonneg y) (by linarith) hγ_inv.le).trans
        ((Real.rpow_le_rpow_of_exponent_le h1y hk₀).trans_eq (Real.rpow_natCast _ k₀))
    exact hrpow.trans (mul_le_mul (by dsimp only [C₀]; linarith) hy_rpow
      (Real.rpow_nonneg (abs_nonneg y) _) (by positivity))
/-- `y ↦ √|deriv (powerLawTransformInv ε β) y|` has temperate growth for `ε > 0`, `β < 1/2`. -/
theorem hasTemperateGrowth_sqrt_abs_deriv_powerLawTransformInv {ε β : ℝ} (hε : 0 < ε)
    (hβ : β < 1 / 2) :
    (fun y : ℝ ↦ Real.sqrt |deriv (powerLawTransformInv ε β) y|).HasTemperateGrowth := by
  have hγ : 0 < 1 - 2 * β := by linarith
  let Ψ : ℝ → ℝ :=
    fun x ↦ (1 * x ^ 2 + ε) ^ ((β + 1) / 2) * ((1 - 2 * β) * x ^ 2 + ε) ^ (-(1 / 2 : ℝ))
  have hΨ := (hasTemperateGrowth_quad_rpow one_pos hε ((β + 1) / 2)).mul
    (hasTemperateGrowth_quad_rpow hγ hε (-(1 / 2 : ℝ)))
  have heq : (fun y : ℝ ↦ Real.sqrt |deriv (powerLawTransformInv ε β) y|) =
      Ψ ∘ powerLawTransformInv ε β := funext fun y ↦ by
    rw [abs_of_pos (deriv_powerLawTransformInv_pos hε hβ y), deriv_powerLawTransformInv hε hβ y,
      Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    dsimp only [Ψ, Function.comp_apply]
    rw [one_mul, show (β + 1) * (1 / 2) = (β + 1) / 2 by ring]
  rw [heq]; exact hΨ.comp (hasTemperateGrowth_powerLawTransformInv hε hβ)
/-! ### 1D invertible residual neural network (iResNet) blocks -/
/-- One-dimensional iResNet residual block `x ↦ x + σ(w₂ * σ(w₁ * x + b₁) + b₂)`. -/
def residualBlock1D (w₁ b₁ w₂ b₂ : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x + σ (w₂ * σ (w₁ * x + b₁) + b₂)
theorem residualBlock1D_def (w₁ b₁ w₂ b₂ : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    residualBlock1D w₁ b₁ w₂ b₂ σ x = x + σ (w₂ * σ (w₁ * x + b₁) + b₂) := by rfl
@[simp, grind =] theorem residualBlock1D_apply (w₁ b₁ w₂ b₂ : ℝ) (σ : ℝ → ℝ) (x : ℝ) :
    residualBlock1D w₁ b₁ w₂ b₂ σ x = x + σ (w₂ * σ (w₁ * x + b₁) + b₂) := by rfl
private lemma lipschitzWith_residualBranch1D (w₁ b₁ w₂ b₂ : ℝ) {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (hσ : LipschitzWith Kσ σ) :
    LipschitzWith ⟨|w₁| * |w₂| * (Kσ : ℝ) ^ 2, by positivity⟩
      (fun x : ℝ ↦ σ (w₂ * σ (w₁ * x + b₁) + b₂)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc dist (σ (w₂ * σ (w₁ * x + b₁) + b₂)) (σ (w₂ * σ (w₁ * y + b₁) + b₂))
      ≤ Kσ * dist (w₂ * σ (w₁ * x + b₁) + b₂) (w₂ * σ (w₁ * y + b₁) + b₂) := hσ.dist_le_mul _ _
    _ = Kσ * (|w₂| * dist (σ (w₁ * x + b₁)) (σ (w₁ * y + b₁))) := by
        rw [dist_add_right, Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    _ ≤ Kσ * (|w₂| * (Kσ * dist (w₁ * x + b₁) (w₁ * y + b₁))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hσ.dist_le_mul _ _) (abs_nonneg w₂)) Kσ.coe_nonneg
    _ = (⟨|w₁| * |w₂| * (Kσ : ℝ) ^ 2, by positivity⟩ : ℝ≥0) * dist x y := by
        rw [dist_add_right, Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
        change (Kσ : ℝ) * (|w₂| * (Kσ * (|w₁| * |x - y|))) =
          (|w₁| * |w₂| * (Kσ : ℝ) ^ 2) * |x - y|
        ring
theorem lipschitzWith_residualBlock1D (w₁ b₁ w₂ b₂ : ℝ) {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (hσ : LipschitzWith Kσ σ) :
    LipschitzWith (1 + ⟨|w₁| * |w₂| * (Kσ : ℝ) ^ 2, by positivity⟩)
      (residualBlock1D w₁ b₁ w₂ b₂ σ) := by
  rw [funext (residualBlock1D_def w₁ b₁ w₂ b₂ σ)]
  exact LipschitzWith.id.add (lipschitzWith_residualBranch1D w₁ b₁ w₂ b₂ hσ)
theorem antilipschitzWith_residualBlock1D {w₁ b₁ w₂ b₂ : ℝ} {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (hσ : LipschitzWith Kσ σ) (hcontract : |w₁| * |w₂| * (Kσ : ℝ) ^ 2 < 1) :
    AntilipschitzWith ⟨(1 - |w₁| * |w₂| * (Kσ : ℝ) ^ 2)⁻¹, by positivity⟩
      (residualBlock1D w₁ b₁ w₂ b₂ σ) := by
  set L : ℝ := |w₁| * |w₂| * (Kσ : ℝ) ^ 2
  have h1L : 0 < 1 - L := sub_pos.mpr hcontract
  have hφ := lipschitzWith_residualBranch1D w₁ b₁ w₂ b₂ hσ
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  have hdist_φ : dist (σ (w₂ * σ (w₁ * x + b₁) + b₂)) (σ (w₂ * σ (w₁ * y + b₁) + b₂)) ≤
      L * dist x y := hφ.dist_le_mul x y
  have htri : dist x y ≤ dist (residualBlock1D w₁ b₁ w₂ b₂ σ x)
      (residualBlock1D w₁ b₁ w₂ b₂ σ y) +
      dist (σ (w₂ * σ (w₁ * x + b₁) + b₂)) (σ (w₂ * σ (w₁ * y + b₁) + b₂)) := by
    simp only [Real.dist_eq, residualBlock1D_def]
    have hsplit : x - y =
        (x + σ (w₂ * σ (w₁ * x + b₁) + b₂) - (y + σ (w₂ * σ (w₁ * y + b₁) + b₂))) +
        (σ (w₂ * σ (w₁ * y + b₁) + b₂) - σ (w₂ * σ (w₁ * x + b₁) + b₂)) := by ring
    calc |x - y| ≤ |x + σ (w₂ * σ (w₁ * x + b₁) + b₂) - (y + σ (w₂ * σ (w₁ * y + b₁) + b₂))| +
          |σ (w₂ * σ (w₁ * y + b₁) + b₂) - σ (w₂ * σ (w₁ * x + b₁) + b₂)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (σ (w₂ * σ (w₁ * y + b₁) + b₂))]
  change dist x y ≤ (1 - L)⁻¹ *
    dist (residualBlock1D w₁ b₁ w₂ b₂ σ x) (residualBlock1D w₁ b₁ w₂ b₂ σ y)
  rw [inv_mul_eq_div, le_div_iff₀' h1L]; linarith
theorem strictMono_residualBlock1D {w₁ b₁ w₂ b₂ : ℝ} {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (hσ : LipschitzWith Kσ σ) (hcontract : |w₁| * |w₂| * (Kσ : ℝ) ^ 2 < 1) :
    StrictMono (residualBlock1D w₁ b₁ w₂ b₂ σ) := by
  intro x y hxy
  have hφ := (lipschitzWith_residualBranch1D w₁ b₁ w₂ b₂ hσ).dist_le_mul x y
  change dist (σ (w₂ * σ (w₁ * x + b₁) + b₂)) (σ (w₂ * σ (w₁ * y + b₁) + b₂)) ≤
    (|w₁| * |w₂| * (Kσ : ℝ) ^ 2) * dist x y at hφ
  rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hxy)] at hφ
  have hsub := le_abs_self (σ (w₂ * σ (w₁ * x + b₁) + b₂) - σ (w₂ * σ (w₁ * y + b₁) + b₂))
  rw [residualBlock1D_def, residualBlock1D_def]; nlinarith
/-- Bi-Lipschitz bijectivity of `Real.residualBlock1D` via Banach fixed-point contraction. -/
theorem bijective_residualBlock1D {w₁ b₁ w₂ b₂ : ℝ} {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (hσ : LipschitzWith Kσ σ) (hcontract : |w₁| * |w₂| * (Kσ : ℝ) ^ 2 < 1) :
    Function.Bijective (residualBlock1D w₁ b₁ w₂ b₂ σ) := by
  refine ⟨(antilipschitzWith_residualBlock1D hσ hcontract).injective, fun y ↦ ?_⟩
  set L : ℝ≥0 := ⟨|w₁| * |w₂| * (Kσ : ℝ) ^ 2, by positivity⟩
  have hL1 : L < 1 := by exact_mod_cast hcontract
  have hφ := lipschitzWith_residualBranch1D w₁ b₁ w₂ b₂ hσ
  let T : ℝ → ℝ := fun x ↦ y - σ (w₂ * σ (w₁ * x + b₁) + b₂)
  have hT_lip : LipschitzWith L T := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    have hle := hφ.dist_le_mul x₁ x₂
    have hsub : T x₁ - T x₂ =
        σ (w₂ * σ (w₁ * x₂ + b₁) + b₂) - σ (w₂ * σ (w₁ * x₁ + b₁) + b₂) := by
      dsimp only [T]; ring
    rw [Real.dist_eq, hsub, abs_sub_comm, ← Real.dist_eq]; exact hle
  have hT_contr : ContractingWith L T := ⟨hL1, hT_lip⟩
  refine ⟨ContractingWith.fixedPoint T hT_contr, ?_⟩
  have hfp : T (ContractingWith.fixedPoint T hT_contr) =
      ContractingWith.fixedPoint T hT_contr := hT_contr.fixedPoint_isFixedPt
  dsimp only [T] at hfp; rw [residualBlock1D_def]; linarith
/-- `P`-fold composition of one-dimensional residual blocks `x ↦ x + φ i x` for `i : Fin P`. -/
def residualNet1D : (P : ℕ) → (Fin P → ℝ → ℝ) → ℝ → ℝ
  | 0, _, x => x
  | P + 1, φ, x =>
    let y := residualNet1D P (fun i ↦ φ i.castSucc) x
    y + φ (Fin.last P) y
@[simp, grind =] theorem residualNet1D_zero (φ : Fin 0 → ℝ → ℝ) (x : ℝ) :
    residualNet1D 0 φ x = x := by rfl
@[simp, grind =] theorem residualNet1D_succ (P : ℕ) (φ : Fin (P + 1) → ℝ → ℝ) (x : ℝ) :
    residualNet1D (P + 1) φ x =
      residualNet1D P (fun i ↦ φ i.castSucc) x +
        φ (Fin.last P) (residualNet1D P (fun i ↦ φ i.castSucc) x) := by rfl
theorem contDiff_one_residualNet1D {P : ℕ} {φ : Fin P → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) : ContDiff ℝ 1 (residualNet1D P φ) := by
  induction P with
  | zero => rw [funext (residualNet1D_zero φ)]; exact contDiff_id
  | succ P ih =>
    have hprev := ih (φ := fun i ↦ φ i.castSucc) fun i ↦ hφ i.castSucc
    rw [funext (residualNet1D_succ P φ)]
    exact hprev.add ((hφ (Fin.last P)).comp hprev)
theorem deriv_residualNet1D_bounds {P : ℕ} {φ : Fin P → ℝ → ℝ} {L : ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hφ_diff : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_deriv : ∀ i x, |deriv (φ i) x| ≤ L) (x : ℝ) :
    0 < (1 - L) ^ P ∧ (1 - L) ^ P ≤ deriv (residualNet1D P φ) x ∧
      deriv (residualNet1D P φ) x ≤ (1 + L) ^ P := by
  have h1L_pos : 0 < 1 - L := sub_pos.mpr hL₁
  refine ⟨pow_pos h1L_pos P, ?_⟩
  induction P generalizing x with
  | zero => rw [funext (residualNet1D_zero φ)]; simp
  | succ P ih =>
    set gPrev := residualNet1D P (fun i ↦ φ i.castSucc)
    have hprev_bounds := ih (φ := fun i ↦ φ i.castSucc)
      (fun i ↦ hφ_diff i.castSucc) (fun i z ↦ hφ_deriv i.castSucc z) x
    have hprev_diff : DifferentiableAt ℝ gPrev x :=
      ((contDiff_one_residualNet1D fun i ↦ hφ_diff i.castSucc).differentiable one_ne_zero) x
    have hlast_diff : DifferentiableAt ℝ (φ (Fin.last P)) (gPrev x) :=
      ((hφ_diff (Fin.last P)).differentiable one_ne_zero) (gPrev x)
    have hhd : HasDerivAt (residualNet1D (P + 1) φ)
        ((1 + deriv (φ (Fin.last P)) (gPrev x)) * deriv gPrev x) x := by
      rw [funext (residualNet1D_succ P φ)]
      exact (hprev_diff.hasDerivAt.add (hlast_diff.hasDerivAt.comp x hprev_diff.hasDerivAt))
        |>.congr_deriv (by ring)
    rw [hhd.deriv]
    have habs := abs_le.mp (hφ_deriv (Fin.last P) (gPrev x))
    have hprev_nn : 0 ≤ deriv gPrev x := (pow_pos h1L_pos P).le.trans hprev_bounds.1
    refine ⟨?_, ?_⟩ <;> rw [pow_succ']
    · exact mul_le_mul (by linarith) hprev_bounds.1 (pow_pos h1L_pos P).le (by linarith)
    · exact mul_le_mul (by linarith) hprev_bounds.2 hprev_nn (by linarith)
/-- Lower derivative bound `(1 - L) ^ P ≤ deriv (residualNet1D P φ) x` for `P` residual blocks. -/
theorem one_sub_pow_le_deriv_residualNet1D {P : ℕ} {φ : Fin P → ℝ → ℝ} {L : ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hφ_diff : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_deriv : ∀ i x, |deriv (φ i) x| ≤ L) (x : ℝ) :
    (1 - L) ^ P ≤ deriv (residualNet1D P φ) x :=
  (deriv_residualNet1D_bounds hL₀ hL₁ hφ_diff hφ_deriv x).2.1
/-- Upper derivative bound `deriv (residualNet1D P φ) x ≤ (1 + L) ^ P` for `P` residual blocks. -/
theorem deriv_residualNet1D_le_one_add_pow {P : ℕ} {φ : Fin P → ℝ → ℝ} {L : ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hφ_diff : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_deriv : ∀ i x, |deriv (φ i) x| ≤ L) (x : ℝ) :
    deriv (residualNet1D P φ) x ≤ (1 + L) ^ P :=
  (deriv_residualNet1D_bounds hL₀ hL₁ hφ_diff hφ_deriv x).2.2

end Papers.arxiv_2604_16975
