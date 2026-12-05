module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_09756.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.CondExp

/-!
# Nonlinear Milstein Discretization, Assumption `(F)`, and Stepwise Positivity

This module formalizes Assumption `(F)`, the division-free discrete Milstein scheme, filtration
adaptedness, almost-sure nonvanishing for arbitrary step sizes $h \ge 0$, the deterministic
left-cutoff bound (`Lem.Non.h`), and the exact multiplicative and logarithmic step decompositions
for non-autonomous stochastic differential equations
$$dX(t) = a(t) X(t)\,dt + f(t, X(t))\,dW(t), \qquad X(0) = x_0 \neq 0,$$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), following Hue, Tang,
and Thuan (`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.SatisfiesAssumptionF`, `Papers.arxiv_2608_09756.HasAssumptionF`,
  `Papers.arxiv_2608_09756.nonlinearM1`, `Papers.arxiv_2608_09756.nonlinearM2`: standing
  nonlinear sector and elasticity condition `(F)` and derived positivity and ratio bounds.
* `Papers.arxiv_2608_09756.nonlinearMilsteinGrid`, `Papers.arxiv_2608_09756.gamma1`,
  `Papers.arxiv_2608_09756.gamma2`, `Papers.arxiv_2608_09756.nonlinearY`,
  `Papers.arxiv_2608_09756.nonlinearStepFactor`, `Papers.arxiv_2608_09756.nonlinearN`:
  division-free nonlinear Milstein recursion, state-dependent coefficients, step factors,
  filtration adaptedness, and almost-sure nonvanishing (`ae_nonlinearMilsteinGrid_ne_zero`).
* `Papers.arxiv_2608_09756.nonlinearMThreshold`,
  `Papers.arxiv_2608_09756.nonlinearStepThreshold`,
  `Papers.arxiv_2608_09756.lem4_1_nonlinearN_gt`,
  `Papers.arxiv_2608_09756.lem4_1_ae_nonlinearN_gt`,
  `Papers.arxiv_2608_09756.nonlinearMilsteinGrid_eq_prod`,
  `Papers.arxiv_2608_09756.log_abs_nonlinearMilsteinGrid_eq`: deterministic left-cutoff bound
  for $\mathcal{N}_k$, nonvanishing of $X_h(t_n)$, and multiplicative/logarithmic identities.
* `Papers.arxiv_2608_09756.condExp_comp_gammaPair_ae_eq_integral_gaussianReal`,
  `Papers.arxiv_2608_09756.nonlinearStepNoise`, `Papers.arxiv_2608_09756.nonlinearStepPerturb`:
  conditional Gaussian freezing formula along `gridFiltration` and polynomial Gaussian moment
  estimates for the frozen step noise and perturbation.

## Source correspondence

* Assumption `(F)` and multiplicative Milstein representation (`HTT_ArXiv.tex`, lines 306–326,
  1193–1208): `SatisfiesAssumptionF`, `HasAssumptionF`, `nonlinearM1`, `nonlinearM2`,
  `nonlinearMilsteinGrid`, `gamma1`, `gamma2`, `nonlinearY`, `nonlinearStepFactor`, `nonlinearN`,
  `nonlinearMilsteinGrid_eq_prod`, `log_abs_nonlinearMilsteinGrid_eq`.
* Left-cutoff bound and Gaussian freezing infrastructure (`HTT_ArXiv.tex`, lines 1213–1385):
  `nonlinearMThreshold`, `nonlinearStepThreshold`, `lem4_1_nonlinearN_gt`,
  `lem4_1_ae_nonlinearN_gt`, `condExp_comp_gammaPair_ae_eq_integral_gaussianReal`,
  `nonlinearStepNoise`, `nonlinearStepPerturb`.

## Formalization Notes

* None in the definitions and deterministic cutoff estimates of this module; see
  `README.md#formalization-notes` for the conditional-filtration analysis of $\gamma_{1k}$,
  $\gamma_{2k}$, and $\mathcal{N}_k$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Standing Nonlinear Assumption `(F)` and Derived Constants -/

section AssumptionF

/-- Explicit standing assumption `(F)` on a non-autonomous diffusion $f : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$: spatial differentiability for every $t \in \mathbb{R}$, linear sector
bounds $0 < f_* \le f(t,x)/x \le f^*$, and uniform logarithmic-derivative bounds
$\max(1/2, 2/(3 + 2\gamma_*)) \le x \partial_x f(t,x) / f(t,x) \le g^*$ on $x \neq 0$. -/
def SatisfiesAssumptionF (f : ℝ → ℝ → ℝ) (γ_low f_low f_high g_high : ℝ) : Prop :=
  (∀ t : ℝ, Differentiable ℝ (f t)) ∧ 0 < f_low ∧
    (∀ t x : ℝ, x ≠ 0 → f_low ≤ f t x / x ∧ f t x / x ≤ f_high) ∧
    (∀ t x : ℝ, x ≠ 0 →
      max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) ≤ x * deriv (f t) x / f t x ∧
        x * deriv (f t) x / f t x ≤ g_high)

theorem satisfiesAssumptionF_def (f : ℝ → ℝ → ℝ) (γ_low f_low f_high g_high : ℝ) :
    SatisfiesAssumptionF f γ_low f_low f_high g_high =
      ((∀ t : ℝ, Differentiable ℝ (f t)) ∧ 0 < f_low ∧
        (∀ t x : ℝ, x ≠ 0 → f_low ≤ f t x / x ∧ f t x / x ≤ f_high) ∧
        (∀ t x : ℝ, x ≠ 0 →
          max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) ≤ x * deriv (f t) x / f t x ∧
            x * deriv (f t) x / f t x ≤ g_high)) := rfl

@[simp, grind =]
theorem satisfiesAssumptionF_iff {f : ℝ → ℝ → ℝ} {γ_low f_low f_high g_high : ℝ} :
    SatisfiesAssumptionF f γ_low f_low f_high g_high ↔
      (∀ t : ℝ, Differentiable ℝ (f t)) ∧ 0 < f_low ∧
        (∀ t x : ℝ, x ≠ 0 → f_low ≤ f t x / x ∧ f t x / x ≤ f_high) ∧
        (∀ t x : ℝ, x ≠ 0 →
          max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) ≤ x * deriv (f t) x / f t x ∧
            x * deriv (f t) x / f t x ≤ g_high) := Iff.rfl

/-- Existentially quantified form of standing assumption `(F)`. -/
def HasAssumptionF (f : ℝ → ℝ → ℝ) (γ_low : ℝ) : Prop :=
  ∃ f_low f_high g_high, SatisfiesAssumptionF f γ_low f_low f_high g_high

theorem hasAssumptionF_def (f : ℝ → ℝ → ℝ) (γ_low : ℝ) :
    HasAssumptionF f γ_low =
      ∃ f_low f_high g_high, SatisfiesAssumptionF f γ_low f_low f_high g_high := rfl

@[simp, grind =]
theorem hasAssumptionF_iff {f : ℝ → ℝ → ℝ} {γ_low : ℝ} :
    HasAssumptionF f γ_low ↔
      ∃ f_low f_high g_high, SatisfiesAssumptionF f γ_low f_low f_high g_high := Iff.rfl

/-- Derived positive lower constant $M_1 = f_*^2 \max(1/2, 2/(3 + 2\gamma_*))$ for
$f(t,x) \partial_x f(t,x) / x$. -/
def nonlinearM1 (γ_low f_low : ℝ) : ℝ :=
  f_low ^ 2 * max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low))

theorem nonlinearM1_def (γ_low f_low : ℝ) :
    nonlinearM1 γ_low f_low = f_low ^ 2 * max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) := rfl

@[simp, grind =]
theorem nonlinearM1_apply (γ_low f_low : ℝ) :
    nonlinearM1 γ_low f_low = f_low ^ 2 * max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) := rfl

/-- Derived positive upper constant $M_2 = f^{*2} g^*$ for $f(t,x) \partial_x f(t,x) / x$. -/
def nonlinearM2 (f_high g_high : ℝ) : ℝ := f_high ^ 2 * g_high

theorem nonlinearM2_def (f_high g_high : ℝ) :
    nonlinearM2 f_high g_high = f_high ^ 2 * g_high := rfl

@[simp, grind =]
theorem nonlinearM2_apply (f_high g_high : ℝ) :
    nonlinearM2 f_high g_high = f_high ^ 2 * g_high := rfl

namespace SatisfiesAssumptionF

variable {f : ℝ → ℝ → ℝ} {γ_low f_low f_high g_high : ℝ}

/-- Every `SatisfiesAssumptionF` witness yields `HasAssumptionF`. -/
theorem hasAssumptionF (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    HasAssumptionF f γ_low := ⟨f_low, f_high, g_high, hf⟩

/-- Spatial continuity of `f t` under `SatisfiesAssumptionF`. -/
theorem continuous (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) (t : ℝ) :
    Continuous (f t) := (hf.1 t).continuous

/-- Borel measurability of `f t` under `SatisfiesAssumptionF`. -/
theorem measurable (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) (t : ℝ) :
    Measurable (f t) := (hf.continuous t).measurable

/-- Sector ordering $f_* \le f^*$. -/
theorem f_low_le_f_high (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    f_low ≤ f_high :=
  (hf.2.2.1 0 1 one_ne_zero).1.trans (hf.2.2.1 0 1 one_ne_zero).2

/-- Strict positivity $0 < f^*$. -/
theorem f_high_pos (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    0 < f_high := hf.2.1.trans_le hf.f_low_le_f_high

/-- Lower bound $1 / 2 \le g^*$ on the elasticity upper constant. -/
theorem half_le_g_high (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    (1 / 2 : ℝ) ≤ g_high :=
  (le_max_left (1 / 2 : ℝ) _).trans
    ((hf.2.2.2 0 1 one_ne_zero).1.trans (hf.2.2.2 0 1 one_ne_zero).2)

/-- Strict positivity $0 < g^*$. -/
theorem g_high_pos (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    0 < g_high := by linarith [hf.half_le_g_high]

/-- For every $x \neq 0$, $f(t, x) \neq 0$. -/
theorem apply_ne_zero (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high)
    (t : ℝ) {x : ℝ} (hx : x ≠ 0) : f t x ≠ 0 := by
  intro h0
  have hlow := (hf.2.2.1 t x hx).1
  rw [h0, zero_div] at hlow
  linarith [hf.2.1]

/-- Equilibrium vanishing $f(t, 0) = 0$ deduced from continuity of $f(t, \cdot)$ and the linear
sector bound $|f(t, x)| \le f^* |x|$ on $x \neq 0$. -/
theorem f_zero (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) (t : ℝ) :
    f t 0 = 0 := by
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_lim : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_lim1 : Tendsto (fun n ↦ f t (seq n)) atTop (𝓝 (f t 0)) :=
    ((hf.continuous t).tendsto 0).comp hseq_lim
  have hf_lim0 : Tendsto (fun n ↦ f t (seq n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hseq_lim.const_mul f_high)
    have hsec := hf.2.2.1 t (seq n) (hseq_pos n).ne'
    have hpos_div : 0 < f t (seq n) / seq n := hf.2.1.trans_le hsec.1
    have hpos_ft : 0 < f t (seq n) := (div_pos_iff_of_pos_right (hseq_pos n)).mp hpos_div
    rw [Real.norm_eq_abs, abs_of_pos hpos_ft]
    exact (div_le_iff₀ (hseq_pos n)).mp hsec.2
  exact tendsto_nhds_unique hf_lim1 hf_lim0

/-- Global linear growth bound $|f(t, x)| \le f^* |x|$ for all $t, x \in \mathbb{R}$. -/
theorem abs_apply_le (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) (t x : ℝ) :
    |f t x| ≤ f_high * |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hf.f_zero t]
  · have hsec := hf.2.2.1 t x hx
    have hpos : 0 < f t x / x := hf.2.1.trans_le hsec.1
    calc |f t x| = |f t x / x * x| := by rw [div_mul_cancel₀ _ hx]
      _ = (f t x / x) * |x| := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ f_high * |x| := mul_le_mul_of_nonneg_right hsec.2 (abs_nonneg x)

/-- Strict positivity $0 < M_1$. -/
theorem nonlinearM1_pos (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    0 < nonlinearM1 γ_low f_low := by
  rw [nonlinearM1_apply]
  have hmax : (0 : ℝ) < max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hf2 : 0 < f_low ^ 2 := sq_pos_of_pos hf.2.1
  positivity

/-- Strict positivity $0 < M_2$. -/
theorem nonlinearM2_pos (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    0 < nonlinearM2 f_high g_high := by
  rw [nonlinearM2_apply]
  have hf2 : 0 < f_high ^ 2 := sq_pos_of_pos hf.f_high_pos
  have hg := hf.g_high_pos
  positivity

/-- Uniform two-sided bounds $M_1 \le f(t,x) \partial_x f(t,x) / x \le M_2$ for $x \neq 0$. -/
theorem nonlinearM1_le_and_le_nonlinearM2
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high)
    (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    nonlinearM1 γ_low f_low ≤ f t x * deriv (f t) x / x ∧
      f t x * deriv (f t) x / x ≤ nonlinearM2 f_high g_high := by
  have hfx : f t x ≠ 0 := hf.apply_ne_zero t hx
  have hsec := hf.2.2.1 t x hx
  have hel := hf.2.2.2 t x hx
  have hident : f t x * deriv (f t) x / x = (f t x / x) ^ 2 * (x * deriv (f t) x / f t x) := by
    field_simp [hx, hfx]
  have hfl_nn : 0 ≤ f_low := hf.2.1.le
  have hq_nn : 0 ≤ f t x / x := hfl_nn.trans hsec.1
  have hmax_pos : (0 : ℝ) < max (1 / 2 : ℝ) (2 / (3 + 2 * γ_low)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hsq_low : f_low ^ 2 ≤ (f t x / x) ^ 2 := pow_le_pow_left₀ hfl_nn hsec.1 2
  have hsq_high : (f t x / x) ^ 2 ≤ f_high ^ 2 := pow_le_pow_left₀ hq_nn hsec.2 2
  rw [hident, nonlinearM1_apply, nonlinearM2_apply]
  exact ⟨mul_le_mul hsq_low hel.1 hmax_pos.le (sq_nonneg _),
    mul_le_mul hsq_high hel.2 (hmax_pos.le.trans hel.1) (sq_nonneg _)⟩

/-- Ordering $M_1 \le M_2$. -/
theorem nonlinearM1_le_nonlinearM2 (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) :
    nonlinearM1 γ_low f_low ≤ nonlinearM2 f_high g_high :=
  (hf.nonlinearM1_le_and_le_nonlinearM2 0 one_ne_zero).1.trans
    (hf.nonlinearM1_le_and_le_nonlinearM2 0 one_ne_zero).2

/-- Upper bound $(f(t,x)/x)^2 / (f(t,x) \partial_x f(t,x) / x) \le 3 / 2 + \gamma_*$ for
$\gamma_* > -1/2$ and $x \neq 0$. -/
theorem gamma_sq_div_le (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high)
    (hγ : -(1 / 2 : ℝ) < γ_low) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (f t x / x) ^ 2 / (f t x * deriv (f t) x / x) ≤ 3 / 2 + γ_low := by
  have hfx : f t x ≠ 0 := hf.apply_ne_zero t hx
  have hden_pos : 0 < 3 + 2 * γ_low := by linarith
  have hfrac_pos : 0 < 2 / (3 + 2 * γ_low) := div_pos two_pos hden_pos
  have hel_low : 2 / (3 + 2 * γ_low) ≤ x * deriv (f t) x / f t x :=
    (le_max_right (1 / 2 : ℝ) _).trans (hf.2.2.2 t x hx).1
  have hel_pos : 0 < x * deriv (f t) x / f t x := hfrac_pos.trans_le hel_low
  have hdx : deriv (f t) x ≠ 0 := by
    intro hd0; rw [hd0, mul_zero, zero_div] at hel_pos; exact lt_irrefl 0 hel_pos
  have hident :
      (f t x / x) ^ 2 / (f t x * deriv (f t) x / x) = 1 / (x * deriv (f t) x / f t x) := by
    field_simp [hx, hfx, hdx]
  rw [hident]
  calc 1 / (x * deriv (f t) x / f t x)
      ≤ 1 / (2 / (3 + 2 * γ_low)) := one_div_le_one_div_of_le hfrac_pos hel_low
    _ = 3 / 2 + γ_low := by field_simp [hden_pos.ne']

end SatisfiesAssumptionF

end AssumptionF

/-! ### 2. Nonlinear Milstein Scheme, Adaptedness, and Stepwise Multiplicative Structure -/

section SchemeAndMeasurability

/-- Division-free discrete Milstein scheme $X_h(t_n)$ for the nonlinear non-autonomous SDE
$dX(t) = a(t) X(t)\,dt + f(t, X(t))\,dW(t)$ started at $X_h(0) = x_0$. -/
def nonlinearMilsteinGrid {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 => fun ω ↦
      let x := nonlinearMilsteinGrid a f x₀ W h n ω
      let tk := gridTime h n
      let dw := brownianIncrement W h n ω
      x + driftIncrement a h n * x + f tk x * dw +
        (1 / 2 : ℝ) * f tk x * deriv (f tk) x * (dw ^ 2 - h)

@[simp, grind =]
theorem nonlinearMilsteinGrid_zero {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (ω : Ω) :
    nonlinearMilsteinGrid a f x₀ W h 0 ω = x₀ := rfl

@[simp, grind =]
theorem nonlinearMilsteinGrid_succ {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (n : ℕ) (ω : Ω) :
    nonlinearMilsteinGrid a f x₀ W h (n + 1) ω =
      nonlinearMilsteinGrid a f x₀ W h n ω +
        driftIncrement a h n * nonlinearMilsteinGrid a f x₀ W h n ω +
        f (gridTime h n) (nonlinearMilsteinGrid a f x₀ W h n ω) * brownianIncrement W h n ω +
        (1 / 2 : ℝ) * f (gridTime h n) (nonlinearMilsteinGrid a f x₀ W h n ω) *
          deriv (f (gridTime h n)) (nonlinearMilsteinGrid a f x₀ W h n ω) *
          (brownianIncrement W h n ω ^ 2 - h) := rfl

@[simp]
theorem nonlinearMilsteinGrid_zero_step {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    nonlinearMilsteinGrid a f x₀ W 0 n ω = x₀ := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

/-- State-dependent linear-ratio coefficient $\gamma_{1k} = f(t_k, X_h(t_k)) / X_h(t_k)$. -/
def gamma1 {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  let x := nonlinearMilsteinGrid a f x₀ W h k ω
  f (gridTime h k) x / x

theorem gamma1_def {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    gamma1 a f x₀ W h k ω =
      f (gridTime h k) (nonlinearMilsteinGrid a f x₀ W h k ω) /
        nonlinearMilsteinGrid a f x₀ W h k ω := rfl

@[simp, grind =]
theorem gamma1_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    gamma1 a f x₀ W h k ω =
      f (gridTime h k) (nonlinearMilsteinGrid a f x₀ W h k ω) /
        nonlinearMilsteinGrid a f x₀ W h k ω := rfl

/-- State-dependent Milstein coefficient
$\gamma_{2k} = f(t_k, X_h(t_k)) \partial_x f(t_k, X_h(t_k)) / X_h(t_k)$. -/
def gamma2 {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  let x := nonlinearMilsteinGrid a f x₀ W h k ω
  f (gridTime h k) x * deriv (f (gridTime h k)) x / x

theorem gamma2_def {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    gamma2 a f x₀ W h k ω =
      f (gridTime h k) (nonlinearMilsteinGrid a f x₀ W h k ω) *
        deriv (f (gridTime h k)) (nonlinearMilsteinGrid a f x₀ W h k ω) /
        nonlinearMilsteinGrid a f x₀ W h k ω := rfl

@[simp, grind =]
theorem gamma2_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    gamma2 a f x₀ W h k ω =
      f (gridTime h k) (nonlinearMilsteinGrid a f x₀ W h k ω) *
        deriv (f (gridTime h k)) (nonlinearMilsteinGrid a f x₀ W h k ω) /
        nonlinearMilsteinGrid a f x₀ W h k ω := rfl

/-- Quadratic Brownian step term
$\mathcal{Y}_k = \gamma_{1k} \Delta W_k + \frac{1}{2} \gamma_{2k} (\Delta W_k)^2$. -/
def nonlinearY {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  gamma1 a f x₀ W h k ω * brownianIncrement W h k ω +
    (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * brownianIncrement W h k ω ^ 2

theorem nonlinearY_def {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearY a f x₀ W h k ω =
      gamma1 a f x₀ W h k ω * brownianIncrement W h k ω +
        (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * brownianIncrement W h k ω ^ 2 := rfl

@[simp, grind =]
theorem nonlinearY_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearY a f x₀ W h k ω =
      gamma1 a f x₀ W h k ω * brownianIncrement W h k ω +
        (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * brownianIncrement W h k ω ^ 2 := rfl

/-- Multiplicative step factor $1 + \Delta A_k + \mathcal{Y}_k - \frac{1}{2} \gamma_{2k} h$. -/
def nonlinearStepFactor {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  1 + driftIncrement a h k + nonlinearY a f x₀ W h k ω -
    (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h

theorem nonlinearStepFactor_def {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearStepFactor a f x₀ W h k ω =
      1 + driftIncrement a h k + nonlinearY a f x₀ W h k ω -
        (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h := rfl

@[simp, grind =]
theorem nonlinearStepFactor_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearStepFactor a f x₀ W h k ω =
      1 + driftIncrement a h k + nonlinearY a f x₀ W h k ω -
        (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h := rfl

/-- Squared-step noise perturbation
$\mathcal{N}_k = 2(1 + \Delta A_k)(\mathcal{Y}_k - \gamma_{2k} h / 2) +
(\mathcal{Y}_k - \gamma_{2k} h / 2)^2$. -/
def nonlinearN {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  2 * (1 + driftIncrement a h k) *
      (nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) +
    (nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) ^ 2

theorem nonlinearN_def {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearN a f x₀ W h k ω =
      2 * (1 + driftIncrement a h k) *
          (nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) +
        (nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) ^ 2 := rfl

@[simp, grind =]
theorem nonlinearN_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearN a f x₀ W h k ω =
      2 * (1 + driftIncrement a h k) *
          (nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) +
        (nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) ^ 2 := rfl

/-- Exact identity `(nonlinearStepFactor ...)^2 = (1 + ΔA_k)^2 + nonlinearN ...`. -/
theorem nonlinearStepFactor_sq {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearStepFactor a f x₀ W h k ω ^ 2 =
      (1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω := by
  simp only [nonlinearStepFactor_apply, nonlinearN_apply]
  ring

/-- Multiplicative one-step identity $X_h(t_{k+1}) = X_h(t_k) \cdot \text{stepFactor}_k$ whenever
$X_h(t_k)(\omega) \neq 0$. -/
theorem nonlinearMilsteinGrid_succ_eq_mul_of_ne_zero {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) {ω : Ω}
    (hx : nonlinearMilsteinGrid a f x₀ W h k ω ≠ 0) :
    nonlinearMilsteinGrid a f x₀ W h (k + 1) ω =
      nonlinearMilsteinGrid a f x₀ W h k ω * nonlinearStepFactor a f x₀ W h k ω := by
  simp only [nonlinearMilsteinGrid_succ, nonlinearStepFactor_apply, nonlinearY_apply,
    gamma1_apply, gamma2_apply]
  field_simp [hx]
  ring

/-- Everywhere on $\Omega$ (including on $\{X_h(t_k) = 0\}$ via `div_zero`), `gamma1` lies in
$[0, f^*]$ and `gamma2` lies in $[0, M_2]$. -/
theorem gamma1_and_gamma2_nonneg_le {Ω : Type*} (a : ℝ → ℝ) {f : ℝ → ℝ → ℝ}
    {γ_low f_low f_high g_high : ℝ} (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high)
    (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    (0 ≤ gamma1 a f x₀ W h k ω ∧ gamma1 a f x₀ W h k ω ≤ f_high) ∧
      (0 ≤ gamma2 a f x₀ W h k ω ∧ gamma2 a f x₀ W h k ω ≤ nonlinearM2 f_high g_high) := by
  simp only [gamma1_apply, gamma2_apply]
  set x := nonlinearMilsteinGrid a f x₀ W h k ω
  rcases eq_or_ne x 0 with hx0 | hx
  · rw [hx0, div_zero, div_zero]
    exact ⟨⟨le_rfl, hf.f_high_pos.le⟩, ⟨le_rfl, hf.nonlinearM2_pos.le⟩⟩
  · have hg1 := hf.2.2.1 (gridTime h k) x hx
    have hg2 := hf.nonlinearM1_le_and_le_nonlinearM2 (gridTime h k) hx
    exact ⟨⟨hf.2.1.le.trans hg1.1, hg1.2⟩, ⟨hf.nonlinearM1_pos.le.trans hg2.1, hg2.2⟩⟩

/-- Strong $\mathcal{G}_k$-measurability of `nonlinearMilsteinGrid a f x₀ W h k` when `f t` is
measurable for each $t$. -/
theorem stronglyMeasurable_nonlinearMilsteinGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a : ℝ → ℝ) {f : ℝ → ℝ → ℝ} (hf : ∀ t : ℝ, Measurable (f t)) (x₀ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    StronglyMeasurable[gridFiltration ℱ h hh k] (nonlinearMilsteinGrid a f x₀ W h k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    let 𝒢 := gridFiltration ℱ h hh
    have hXn : StronglyMeasurable[𝒢 (n + 1)] (nonlinearMilsteinGrid a f x₀ W h n) :=
      ih.mono (𝒢.mono (Nat.le_succ n))
    have hfn : StronglyMeasurable[𝒢 (n + 1)]
        (fun ω ↦ f (gridTime h n) (nonlinearMilsteinGrid a f x₀ W h n ω)) :=
      (hf (gridTime h n)).stronglyMeasurable.comp_measurable hXn.measurable
    have hdn : StronglyMeasurable[𝒢 (n + 1)]
        (fun ω ↦ deriv (f (gridTime h n)) (nonlinearMilsteinGrid a f x₀ W h n ω)) :=
      (measurable_deriv (f (gridTime h n))).stronglyMeasurable.comp_measurable hXn.measurable
    have hdw : StronglyMeasurable[𝒢 (n + 1)] (brownianIncrement W h n) :=
      (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh n).1
    change StronglyMeasurable[𝒢 (n + 1)] fun ω ↦
      nonlinearMilsteinGrid a f x₀ W h n ω +
        driftIncrement a h n * nonlinearMilsteinGrid a f x₀ W h n ω +
        f (gridTime h n) (nonlinearMilsteinGrid a f x₀ W h n ω) * brownianIncrement W h n ω +
        (1 / 2 : ℝ) * f (gridTime h n) (nonlinearMilsteinGrid a f x₀ W h n ω) *
          deriv (f (gridTime h n)) (nonlinearMilsteinGrid a f x₀ W h n ω) *
          (brownianIncrement W h n ω ^ 2 - h)
    exact ((hXn.add (hXn.const_mul _)).add (hfn.mul hdw)).add
      (((hfn.const_mul _).mul hdn).mul ((hdw.pow 2).sub stronglyMeasurable_const))

/-- Strong $\mathcal{G}_k$-measurability of `gamma1` and `gamma2`. -/
theorem stronglyMeasurable_gamma1_and_gamma2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a : ℝ → ℝ) {f : ℝ → ℝ → ℝ} (hf : ∀ t : ℝ, Measurable (f t)) (x₀ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    StronglyMeasurable[gridFiltration ℱ h hh k] (gamma1 a f x₀ W h k) ∧
      StronglyMeasurable[gridFiltration ℱ h hh k] (gamma2 a f x₀ W h k) := by
  have hXk := (stronglyMeasurable_nonlinearMilsteinGrid hW a hf x₀ hh k).measurable
  have hfk : Measurable[gridFiltration ℱ h hh k]
      (fun ω ↦ f (gridTime h k) (nonlinearMilsteinGrid a f x₀ W h k ω)) :=
    (hf (gridTime h k)).comp hXk
  have hdk : Measurable[gridFiltration ℱ h hh k]
      (fun ω ↦ deriv (f (gridTime h k)) (nonlinearMilsteinGrid a f x₀ W h k ω)) :=
    (measurable_deriv (f (gridTime h k))).comp hXk
  exact ⟨(hfk.div hXk).stronglyMeasurable, ((hfk.mul hdk).div hXk).stronglyMeasurable⟩

/-- Strong $\mathcal{G}_{k+1}$-measurability of `nonlinearN`. -/
theorem stronglyMeasurable_nonlinearN {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a : ℝ → ℝ) {f : ℝ → ℝ → ℝ} (hf : ∀ t : ℝ, Measurable (f t)) (x₀ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    StronglyMeasurable[gridFiltration ℱ h hh (k + 1)] (nonlinearN a f x₀ W h k) := by
  let 𝒢 := gridFiltration ℱ h hh
  obtain ⟨hg1, hg2⟩ := stronglyMeasurable_gamma1_and_gamma2 hW a hf x₀ hh k
  have hg1' := hg1.mono (𝒢.mono (Nat.le_succ k))
  have hg2' := hg2.mono (𝒢.mono (Nat.le_succ k))
  have hdw := (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh k).1
  have hYc : StronglyMeasurable[𝒢 (k + 1)]
      (fun ω ↦ nonlinearY a f x₀ W h k ω - (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h) :=
    ((hg1'.mul hdw).add ((hg2'.const_mul _).mul (hdw.pow 2))).sub
      ((hg2'.const_mul _).mul_const h)
  exact (hYc.const_mul _).add (hYc.pow 2)

/-- Almost-sure nonvanishing of `nonlinearMilsteinGrid a f x₀ W h k` for **all** step sizes
$h \ge 0$ when $x_0 \neq 0$ and `SatisfiesAssumptionF` holds, proved via non-atomicity of
non-degenerate Gaussian increments. -/
theorem ae_nonlinearMilsteinGrid_ne_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a : ℝ → ℝ) {f : ℝ → ℝ → ℝ} {γ_low f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    ∀ᵐ ω ∂P, nonlinearMilsteinGrid a f x₀ W h k ω ≠ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · exact ae_of_all P fun ω ↦ by rw [nonlinearMilsteinGrid_zero_step]; exact hx₀
  · induction k with
    | zero => exact ae_of_all P fun _ ↦ hx₀
    | succ n ih =>
      let 𝒢 := gridFiltration ℱ h hh
      let tk := gridTime h n
      let Φ : ℝ × ℝ → ℝ := fun p ↦
        p.1 + driftIncrement a h n * p.1 + f tk p.1 * p.2 +
          (1 / 2 : ℝ) * f tk p.1 * deriv (f tk) p.1 * (p.2 ^ 2 - h)
      have hΦ_meas : Measurable Φ := by
        have h1 : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
        have h2 : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
        have hf1 := (hf.measurable tk).comp h1
        have hd1 := (measurable_deriv (f tk)).comp h1
        exact (((h1.add (h1.const_mul _)).add (hf1.mul h2)).add
          (((hf1.const_mul _).mul hd1).mul ((h2.pow_const 2).sub_const h)))
      let ind0 : ℝ × ℝ → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ)) ∘ Φ
      have hind0_meas : Measurable ind0 :=
        (measurable_const.indicator (measurableSet_singleton 0)).comp hΦ_meas
      have hind0_nn : ∀ p, 0 ≤ ind0 p := fun p ↦ by
        simp only [ind0, Function.comp_apply]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hind0_le : ∀ p, ‖ind0 p‖ ≤ 1 := fun p ↦ by
        simp only [ind0, Function.comp_apply, Real.norm_eq_abs]
        by_cases hp : Φ p = 0 <;> simp [hp]
      let Xn := nonlinearMilsteinGrid a f x₀ W h n
      let dW := brownianIncrement W h n
      have hXn_m : Measurable[𝒢 n] Xn :=
        (stronglyMeasurable_nonlinearMilsteinGrid hW a hf.measurable x₀ hh n).measurable
      obtain ⟨hdW_sm, hdW_ind⟩ :=
        stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh n
      have hdW_m : Measurable dW := (hdW_sm.mono (𝒢.le (n + 1))).measurable
      have hint : Integrable (fun ω ↦ ind0 (Xn ω, dW ω)) P :=
        (integrable_const (1 : ℝ)).mono'
          (hind0_meas.comp ((hXn_m.mono (𝒢.le n) le_rfl).prodMk hdW_m)).aestronglyMeasurable
          (ae_of_all P fun ω ↦ hind0_le (Xn ω, dW ω))
      have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        (𝒢.le n) hXn_m hdW_m hdW_ind hind0_meas.stronglyMeasurable hint
      have hmap : P.map dW = gaussianReal 0 (Real.toNNReal h) :=
        (hasLaw_brownianIncrement hW.toIsPreBrownianReal hh n).map_eq
      have hv_ne : Real.toNNReal h ≠ 0 := (Real.toNNReal_pos.mpr hh_pos).ne'
      have : NullSingletonClass (gaussianReal 0 (Real.toNNReal h)) :=
        nullSingletonClass_gaussianReal hv_ne
      have hfiber : ∀ x : ℝ, x ≠ 0 →
          ∫ w, ind0 (x, w) ∂gaussianReal 0 (Real.toNNReal h) = 0 := fun x hx ↦ by
        set c₂ := (1 / 2 : ℝ) * f tk x * deriv (f tk) x
        set c₁ := f tk x
        set c₀ := x + driftIncrement a h n * x - c₂ * h
        have hc₂_ne : c₂ ≠ 0 := by
          have hm1 := (hf.nonlinearM1_le_and_le_nonlinearM2 tk hx).1
          have hpos := hf.nonlinearM1_pos.trans_le hm1
          intro hc0
          have hprod0 : f tk x * deriv (f tk) x = 0 := by dsimp only [c₂] at hc0; linarith
          rw [hprod0, zero_div] at hpos
          exact lt_irrefl 0 hpos
        have hpoly : ∀ w, Φ (x, w) = c₀ + c₁ * w + c₂ * w ^ 2 := fun w ↦ by
          dsimp only [Φ, c₀, c₁, c₂]; ring
        by_cases hex : ∃ w₀ : ℝ, Φ (x, w₀) = 0
        · obtain ⟨w₀, hw₀⟩ := hex
          let w₁ := -w₀ - c₁ / c₂
          have hae0 : (fun w ↦ ind0 (x, w)) =ᵐ[gaussianReal 0 (Real.toNNReal h)] 0 := by
            have hne0 : ∀ᵐ w ∂gaussianReal 0 (Real.toNNReal h), w ≠ w₀ :=
              ae_iff.mpr (by simp)
            have hne1 : ∀ᵐ w ∂gaussianReal 0 (Real.toNNReal h), w ≠ w₁ :=
              ae_iff.mpr (by simp)
            filter_upwards [hne0, hne1] with w hw0 hw1
            simp only [ind0, Function.comp_apply, Pi.zero_apply]
            refine Set.indicator_of_notMem ?_ _
            rw [Set.mem_singleton_iff]
            intro hroot
            rw [hpoly] at hw₀ hroot
            have hfac : (w - w₀) * (c₂ * (w - w₁)) = 0 := by
              dsimp only [w₁]
              have : (w - w₀) * (c₂ * (w - (-w₀ - c₁ / c₂))) =
                  (c₀ + c₁ * w + c₂ * w ^ 2) - (c₀ + c₁ * w₀ + c₂ * w₀ ^ 2) := by
                field_simp [hc₂_ne]; ring
              rw [this, hroot, hw₀, sub_self]
            rcases mul_eq_zero.mp hfac with hsub0 | hsub1
            · exact hw0 (sub_eq_zero.mp hsub0)
            · exact hw1 (sub_eq_zero.mp ((mul_eq_zero.mp hsub1).resolve_left hc₂_ne))
          exact integral_eq_zero_of_ae hae0
        · push Not at hex
          have h0 : ∀ w, ind0 (x, w) = 0 := fun w ↦ by simp [ind0, hex w]
          simp [h0]
      have hce0 : P[fun ω ↦ ind0 (Xn ω, dW ω) | 𝒢 n] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hce, ih] with ω hω hxω
        rw [hω, hmap, hfiber (Xn ω) hxω]
      have hint0 : ∫ ω, ind0 (Xn ω, dW ω) ∂P = 0 := by
        rw [← integral_condExp (𝒢.le n), integral_congr_ae hce0, integral_zero]
      have hae_ind0 : (fun ω ↦ ind0 (Xn ω, dW ω)) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ hind0_nn _) hint).mp hint0
      filter_upwards [hae_ind0] with ω hω
      intro hzero
      have h1 : ind0 (Xn ω, dW ω) = 1 := by
        simp only [ind0, Function.comp_apply]
        have hΦeq : Φ (Xn ω, dW ω) = nonlinearMilsteinGrid a f x₀ W h (n + 1) ω := rfl
        rw [hΦeq, hzero, Set.indicator_of_mem (Set.mem_singleton 0)]
      rw [Pi.zero_apply, h1] at hω
      exact one_ne_zero hω

/-- Almost-sure two-sided bounds $f_* \le \gamma_{1k} \le f^*$ and
$M_1 \le \gamma_{2k} \le M_2$ for all $h \ge 0$ and $k \in \mathbb{N}$ when $x_0 \neq 0$. -/
theorem ae_gamma1_and_gamma2_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (a : ℝ → ℝ) {f : ℝ → ℝ → ℝ} {γ_low f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    ∀ᵐ ω ∂P,
      (f_low ≤ gamma1 a f x₀ W h k ω ∧ gamma1 a f x₀ W h k ω ≤ f_high) ∧
        (nonlinearM1 γ_low f_low ≤ gamma2 a f x₀ W h k ω ∧
          gamma2 a f x₀ W h k ω ≤ nonlinearM2 f_high g_high) := by
  filter_upwards [ae_nonlinearMilsteinGrid_ne_zero hW a hf hx₀ hh k] with ω hx
  exact ⟨hf.2.2.1 (gridTime h k) _ hx, hf.nonlinearM1_le_and_le_nonlinearM2 (gridTime h k) hx⟩

end SchemeAndMeasurability

/-! ### 3. Step-Size Threshold, Left-Cutoff Bound (`Lem.Non.h`), and Log Decomposition -/

section CutoffAndProduct

/-- Cutoff parameter threshold $((4 + 4\gamma_*) / (1 + 2\gamma_*))^2$ for $m$. -/
def nonlinearMThreshold (γ_low : ℝ) : ℝ :=
  ((4 + 4 * γ_low) / (1 + 2 * γ_low)) ^ 2

theorem nonlinearMThreshold_def (γ_low : ℝ) :
    nonlinearMThreshold γ_low = ((4 + 4 * γ_low) / (1 + 2 * γ_low)) ^ 2 := rfl

@[simp, grind =]
theorem nonlinearMThreshold_apply (γ_low : ℝ) :
    nonlinearMThreshold γ_low = ((4 + 4 * γ_low) / (1 + 2 * γ_low)) ^ 2 := rfl

/-- Step-size upper threshold
$h_\ddagger = (2(1 - 1/\sqrt{m})(1 + \gamma_*) - (3/2 + \gamma_*)) / M_2$. -/
def nonlinearStepThreshold (γ_low M₂ m : ℝ) : ℝ :=
  (2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - (3 / 2 + γ_low)) / M₂

theorem nonlinearStepThreshold_def (γ_low M₂ m : ℝ) :
    nonlinearStepThreshold γ_low M₂ m =
      (2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - (3 / 2 + γ_low)) / M₂ := rfl

@[simp, grind =]
theorem nonlinearStepThreshold_apply (γ_low M₂ m : ℝ) :
    nonlinearStepThreshold γ_low M₂ m =
      (2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - (3 / 2 + γ_low)) / M₂ := rfl

/-- For $\gamma_* > -1/2$, `1 < nonlinearMThreshold γ_low`. -/
theorem one_lt_nonlinearMThreshold {γ_low : ℝ} (hγ : -(1 / 2 : ℝ) < γ_low) :
    1 < nonlinearMThreshold γ_low := by
  rw [nonlinearMThreshold_apply]
  have hden : 0 < 1 + 2 * γ_low := by linarith
  have hgt1 : 1 < (4 + 4 * γ_low) / (1 + 2 * γ_low) :=
    (one_lt_div hden).mpr (by linarith)
  nlinarith

/-- For $\gamma_* > -1/2$, $M_2 > 0$, and $m > \text{nonlinearMThreshold}(\gamma_*)$, the step
threshold $h_\ddagger$ is strictly positive and $m > 1$. -/
theorem one_lt_and_nonlinearStepThreshold_pos {γ_low M₂ m : ℝ}
    (hγ : -(1 / 2 : ℝ) < γ_low) (hM₂ : 0 < M₂) (hm : nonlinearMThreshold γ_low < m) :
    1 < m ∧ 0 < nonlinearStepThreshold γ_low M₂ m := by
  have hm1 : 1 < m := (one_lt_nonlinearMThreshold hγ).trans hm
  refine ⟨hm1, ?_⟩
  have hden : 0 < 1 + 2 * γ_low := by linarith
  have hnum : 0 < 4 + 4 * γ_low := by linarith
  have h1γ : 0 < 1 + γ_low := by linarith
  have hratio_pos : 0 < (4 + 4 * γ_low) / (1 + 2 * γ_low) := div_pos hnum hden
  have hsqrt_gt : (4 + 4 * γ_low) / (1 + 2 * γ_low) < Real.sqrt m := by
    rw [← Real.sqrt_sq hratio_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hm
  have hsm_pos : 0 < Real.sqrt m := hratio_pos.trans hsqrt_gt
  have hinv_lt : 1 / Real.sqrt m < (1 + 2 * γ_low) / (4 + 4 * γ_low) := by
    rw [div_lt_div_iff₀ hsm_pos hnum]
    have hmul := (div_lt_iff₀ hden).mp hsqrt_gt
    linarith
  have hgap_pos : 0 < 2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - (3 / 2 + γ_low) := by
    have hsub : (3 + 2 * γ_low) / (4 + 4 * γ_low) < 1 - 1 / Real.sqrt m := by
      have : 1 - (1 + 2 * γ_low) / (4 + 4 * γ_low) = (3 + 2 * γ_low) / (4 + 4 * γ_low) := by
        field_simp [hnum.ne']; ring
      linarith
    have hmul := mul_lt_mul_of_pos_right hsub (show 0 < 2 * (1 + γ_low) by positivity)
    have hsimp : (3 + 2 * γ_low) / (4 + 4 * γ_low) * (2 * (1 + γ_low)) = 3 / 2 + γ_low := by
      field_simp [hnum.ne']; ring
    linarith
  exact div_pos hgap_pos hM₂

private lemma single_step_nonlinearN_gt {Ω : Type*} {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {γ_low f_low f_high g_high m x₀ h : ℝ} {W : ℝ≥0 → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high)
    (hγ : -(1 / 2 : ℝ) < γ_low) (hak : γ_low ≤ driftIncrement a h k)
    (hm : nonlinearMThreshold γ_low < m) (hh_pos : 0 < h)
    (hh_lt : h < nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)
    (hx : nonlinearMilsteinGrid a f x₀ W h k ω ≠ 0) :
    -(m - 1) / m * (1 + driftIncrement a h k) ^ 2 < nonlinearN a f x₀ W h k ω := by
  obtain ⟨hm1, _⟩ := one_lt_and_nonlinearStepThreshold_pos hγ hf.nonlinearM2_pos hm
  have hm0 : 0 < m := by linarith
  set s := Real.sqrt m
  have hs_sq : s ^ 2 = m := Real.sq_sqrt hm0.le
  have hs_gt1 : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hm1
  have hs_pos : 0 < s := by linarith
  set g1 := gamma1 a f x₀ W h k ω
  set g2 := gamma2 a f x₀ W h k ω
  set dw := brownianIncrement W h k ω
  set A := 1 + driftIncrement a h k
  set Y := nonlinearY a f x₀ W h k ω
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hg2_bounds := hf.nonlinearM1_le_and_le_nonlinearM2 (gridTime h k) hx
  have hg2_pos : 0 < g2 := hf.nonlinearM1_pos.trans_le hg2_bounds.1
  have hratio_le : g1 ^ 2 / g2 ≤ 3 / 2 + γ_low := hf.gamma_sq_div_le hγ (gridTime h k) hx
  have hY_ge : -(g1 ^ 2 / (2 * g2)) ≤ Y := by
    have hsq : 0 ≤ (g2 / 2) * (dw + g1 / g2) ^ 2 := by positivity
    have hg2_ne : g2 ≠ 0 := hg2_pos.ne'
    have hid : Y = (g2 / 2) * (dw + g1 / g2) ^ 2 - g1 ^ 2 / (2 * g2) := by
      have hY_def : Y = g1 * dw + (1 / 2 : ℝ) * g2 * dw ^ 2 := nonlinearY_apply a f x₀ W h k ω
      rw [hY_def]; field_simp [hg2_ne]; ring
    linarith
  have hg2h_lt : g2 * h < 2 * (1 - 1 / s) * (1 + γ_low) - (3 / 2 + γ_low) := by
    calc g2 * h ≤ nonlinearM2 f_high g_high * h :=
          mul_le_mul_of_nonneg_right hg2_bounds.2 hh_pos.le
      _ < nonlinearM2 f_high g_high *
            nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m :=
          mul_lt_mul_of_pos_left hh_lt hf.nonlinearM2_pos
      _ = 2 * (1 - 1 / s) * (1 + γ_low) - (3 / 2 + γ_low) := by
          rw [nonlinearStepThreshold_apply, mul_div_cancel₀ _ hf.nonlinearM2_pos.ne']
  have h1s_pos : 0 < 1 - 1 / s := by
    rw [sub_pos, div_lt_one hs_pos]; exact hs_gt1
  have hmono_A : 2 * (1 - 1 / s) * (1 + γ_low) ≤ 2 * (1 - 1 / s) * A :=
    mul_le_mul_of_nonneg_left hA_ge (by positivity)
  set Z := Y - (1 / 2 : ℝ) * g2 * h
  have hZ_gt : -(1 - 1 / s) * A < Z := by
    have hg2_ne : g2 ≠ 0 := hg2_pos.ne'
    have h2Z : -(g1 ^ 2 / g2 + g2 * h) ≤ 2 * Z := by
      have : g1 ^ 2 / g2 = 2 * (g1 ^ 2 / (2 * g2)) := by field_simp [hg2_ne]
      dsimp only [Z]; linarith
    linarith
  have hlin_pos : 0 < (2 * s - 2) / m * A ^ 2 + (2 / s) * A * Z := by
    have hrew : (2 * s - 2) / m * A ^ 2 + (2 / s) * A * Z =
        (2 / s) * A * ((1 - 1 / s) * A + Z) := by
      rw [← hs_sq]; field_simp [hs_pos.ne']
    rw [hrew]
    exact mul_pos (by positivity) (by linarith)
  have hN_decomp : nonlinearN a f x₀ W h k ω + (m - 1) / m * A ^ 2 =
      ((s - 1) / s * A + Z) ^ 2 + ((2 * s - 2) / m * A ^ 2 + (2 / s) * A * Z) := by
    have hN_eq : nonlinearN a f x₀ W h k ω = 2 * A * Z + Z ^ 2 := rfl
    rw [hN_eq, ← hs_sq]
    field_simp [hs_pos.ne']
    ring
  have hsq_nn : 0 ≤ ((s - 1) / s * A + Z) ^ 2 := sq_nonneg _
  have hneg_eq : -(m - 1) / m * A ^ 2 = -((m - 1) / m * A ^ 2) := by ring
  rw [hneg_eq]
  linarith

/-- Deterministic nonvanishing and strict left-cutoff bound (`Lem.Non.h`): under standing drift
lower bound `SatisfiesDriftLowerBound`, `SatisfiesAssumptionF`, $x_0 \neq 0$,
$m > ((4 + 4\gamma_*)/(1 + 2\gamma_*))^2$, and $0 < h < \min(h_0, h_\ddagger)$, every iterate
$X_h(t_k)(\omega)$ is nonzero and $\mathcal{N}_k(\omega) > -\frac{m-1}{m}(1 + \Delta A_k)^2$
everywhere on $\Omega$. -/
theorem nonlinearMilsteinGrid_ne_zero_and_lem4_1_gt {Ω : Type*} {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : nonlinearMThreshold γ_low < m) (W : ℝ≥0 → Ω → ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)))
    (k : ℕ) (ω : Ω) :
    nonlinearMilsteinGrid a f x₀ W h k ω ≠ 0 ∧
      -(m - 1) / m * (1 + driftIncrement a h k) ^ 2 < nonlinearN a f x₀ W h k ω := by
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh_th : h < nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m :=
    hh.2.trans_le (min_le_right _ _)
  obtain ⟨hm1, _⟩ := one_lt_and_nonlinearStepThreshold_pos ha.2.2.1 hf.nonlinearM2_pos hm
  have hm0 : 0 < m := by linarith
  have hne : ∀ n : ℕ, nonlinearMilsteinGrid a f x₀ W h n ω ≠ 0 := by
    intro n; induction n with
    | zero => exact hx₀
    | succ j ih =>
      have hN := single_step_nonlinearN_gt hf ha.2.2.1 (ha.2.2.2 h hh_h0 j) hm hh.1 hh_th ih
      have hA_pos : 0 < 1 + driftIncrement a h j := by
        linarith [ha.2.2.1, ha.2.2.2 h hh_h0 j]
      have hsf_sq_pos : 0 < nonlinearStepFactor a f x₀ W h j ω ^ 2 := by
        rw [nonlinearStepFactor_sq]
        have h1m : (1 + driftIncrement a h j) ^ 2 +
            (-(m - 1) / m * (1 + driftIncrement a h j) ^ 2) =
            (1 / m) * (1 + driftIncrement a h j) ^ 2 := by field_simp [hm0.ne']; ring
        have hpos_rhs : 0 < (1 / m) * (1 + driftIncrement a h j) ^ 2 := by positivity
        linarith
      have hsf_ne : nonlinearStepFactor a f x₀ W h j ω ≠ 0 :=
        fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hsf_sq_pos; exact lt_irrefl 0 hsf_sq_pos
      rw [nonlinearMilsteinGrid_succ_eq_mul_of_ne_zero a f x₀ W h j ih]
      exact mul_ne_zero ih hsf_ne
  exact ⟨hne k, single_step_nonlinearN_gt hf ha.2.2.1 (ha.2.2.2 h hh_h0 k) hm hh.1 hh_th (hne k)⟩

/-- Pointwise left-cutoff bound (`Lem.Non.h`) for $\mathcal{N}_k$. -/
theorem lem4_1_nonlinearN_gt {Ω : Type*} {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : nonlinearMThreshold γ_low < m) (W : ℝ≥0 → Ω → ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)))
    (k : ℕ) (ω : Ω) :
    -(m - 1) / m * (1 + driftIncrement a h k) ^ 2 < nonlinearN a f x₀ W h k ω :=
  (nonlinearMilsteinGrid_ne_zero_and_lem4_1_gt ha hf hx₀ hm W hh k ω).2

/-- Almost-sure formulation of `lem4_1_nonlinearN_gt` (`Lem.Non.h`). -/
theorem lem4_1_ae_nonlinearN_gt {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {a : ℝ → ℝ} {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : nonlinearMThreshold γ_low < m) (W : ℝ≥0 → Ω → ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)))
    (k : ℕ) :
    ∀ᵐ ω ∂P, -(m - 1) / m * (1 + driftIncrement a h k) ^ 2 < nonlinearN a f x₀ W h k ω :=
  ae_of_all P (lem4_1_nonlinearN_gt ha hf hx₀ hm W hh k)

/-- Multiplicative representation $X_h(t_n) = x_0 \prod_{k=0}^{n-1} \text{stepFactor}_k$ under the
step-size bound of `lem4_1_nonlinearN_gt`. -/
theorem nonlinearMilsteinGrid_eq_prod {Ω : Type*} {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : nonlinearMThreshold γ_low < m) (W : ℝ≥0 → Ω → ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)))
    (n : ℕ) (ω : Ω) :
    nonlinearMilsteinGrid a f x₀ W h n ω =
      x₀ * ∏ k ∈ Finset.range n, nonlinearStepFactor a f x₀ W h k ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hne := (nonlinearMilsteinGrid_ne_zero_and_lem4_1_gt ha hf hx₀ hm W hh k ω).1
    rw [nonlinearMilsteinGrid_succ_eq_mul_of_ne_zero a f x₀ W h k hne, ih,
      Finset.prod_range_succ, mul_assoc]

/-- Exact logarithmic identity
$\log |X_h(t_n)| = \log |x_0| + \frac{1}{2} \sum_{k=0}^{n-1} \log((1 + \Delta A_k)^2 +
\mathcal{N}_k)$ under the step-size bound of `lem4_1_nonlinearN_gt`. -/
theorem log_abs_nonlinearMilsteinGrid_eq {Ω : Type*} {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {m : ℝ} (hm : nonlinearMThreshold γ_low < m) (W : ℝ≥0 → Ω → ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)))
    (n : ℕ) (ω : Ω) :
    Real.log |nonlinearMilsteinGrid a f x₀ W h n ω| =
      Real.log |x₀| + (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
        Real.log ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) := by
  obtain ⟨hm1, _⟩ := one_lt_and_nonlinearStepThreshold_pos ha.2.2.1 hf.nonlinearM2_pos hm
  have hm0 : 0 < m := by linarith
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hsf_ne : ∀ k : ℕ, nonlinearStepFactor a f x₀ W h k ω ≠ 0 := fun k ↦ by
    have hN := lem4_1_nonlinearN_gt ha hf hx₀ hm W hh k ω
    have hA : 0 < 1 + driftIncrement a h k := by linarith [ha.2.2.1, ha.2.2.2 h hh_h0 k]
    have hpos : 0 < nonlinearStepFactor a f x₀ W h k ω ^ 2 := by
      rw [nonlinearStepFactor_sq]
      have h1m : (1 + driftIncrement a h k) ^ 2 +
          (-(m - 1) / m * (1 + driftIncrement a h k) ^ 2) =
          (1 / m) * (1 + driftIncrement a h k) ^ 2 := by field_simp [hm0.ne']; ring
      have hr : 0 < (1 / m) * (1 + driftIncrement a h k) ^ 2 := by positivity
      linarith
    intro h0; rw [h0, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
  rw [nonlinearMilsteinGrid_eq_prod ha hf hx₀ hm W hh n ω, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hx₀)
      (abs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsf_ne k)),
    Finset.abs_prod, Real.log_prod fun k _ ↦ abs_ne_zero.mpr (hsf_ne k), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← nonlinearStepFactor_sq, ← sq_abs, Real.log_pow, Nat.cast_ofNat]
  ring

end CutoffAndProduct

/-! ### 4. Conditional Gaussian Freezing Formula -/

section ConditionalFreezing

/-- Conditional Gaussian freezing formula along `gridFiltration`: if `U : Ω → ℝ × ℝ` is
`𝒢_k`-measurable and bounded on `[0, B₁] × [0, B₂]`, and `Φ : (ℝ × ℝ) × ℝ → ℝ` is measurable
with polynomial growth in the Gaussian coordinate, then `Φ (U ω, ΔW_k ω)` lies in `L^2(P)` and
its `𝒢_k`-conditional expectation is given by fibrewise integration against `gaussianReal 0 h`. -/
theorem condExp_comp_gammaPair_ae_eq_integral_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    {U : Ω → ℝ × ℝ} (hU_meas : Measurable[gridFiltration ℱ h hh k] U)
    {B₁ B₂ : ℝ} (hU_bdd : ∀ ω, (0 ≤ (U ω).1 ∧ (U ω).1 ≤ B₁) ∧ (0 ≤ (U ω).2 ∧ (U ω).2 ≤ B₂))
    {Φ : (ℝ × ℝ) × ℝ → ℝ} (hΦ_meas : Measurable Φ) {C : ℝ} {d : ℕ}
    (hΦ_growth : ∀ (u : ℝ × ℝ) (w : ℝ), (0 ≤ u.1 ∧ u.1 ≤ B₁) → (0 ≤ u.2 ∧ u.2 ≤ B₂) →
      |Φ (u, w)| ≤ C * (1 + |w| ^ d)) :
    MemLp (fun ω ↦ Φ (U ω, brownianIncrement W h k ω)) 2 P ∧
      P[fun ω ↦ Φ (U ω, brownianIncrement W h k ω) | gridFiltration ℱ h hh k] =ᵐ[P]
        fun ω ↦ ∫ w, Φ (U ω, w) ∂gaussianReal 0 (Real.toNNReal h) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := gridFiltration ℱ h hh
  let dW := brownianIncrement W h k
  obtain ⟨hdW_sm, hdW_ind⟩ :=
    stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh k
  have hdW_m : Measurable dW := (hdW_sm.mono (𝒢.le (k + 1))).measurable
  have hU_m : Measurable U := hU_meas.mono (𝒢.le k) le_rfl
  have hcomp_m : Measurable (fun ω ↦ Φ (U ω, dW ω)) := hΦ_meas.comp (hU_m.prodMk hdW_m)
  have hdW_abs_int : Integrable (fun ω ↦ |dW ω| ^ (2 * d)) P := by
    have hev : ∀ ω, |dW ω| ^ (2 * d) = dW ω ^ (2 * d) := fun ω ↦ by
      rw [pow_mul, pow_mul, sq_abs]
    simp_rw [hev]
    exact integrable_brownianIncrement_pow hW.toIsPreBrownianReal hh k (2 * d)
  have hpow_L2 : MemLp (fun ω ↦ |dW ω| ^ d) 2 P := by
    have hm_abs : Measurable (fun ω ↦ |dW ω| ^ d) :=
      ((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp hdW_m).pow_const d
    rw [memLp_two_iff_integrable_sq hm_abs.aestronglyMeasurable]
    simpa only [← pow_mul, mul_comm d 2] using hdW_abs_int
  have henv_L2 : MemLp (fun ω ↦ C * (1 + |dW ω| ^ d)) 2 P :=
    ((memLp_const (1 : ℝ)).add hpow_L2).const_mul C
  have hΦ_L2 : MemLp (fun ω ↦ Φ (U ω, dW ω)) 2 P := by
    refine henv_L2.mono' hcomp_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hΦ_growth (U ω) (dW ω) (hU_bdd ω).1 (hU_bdd ω).2
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (𝒢.le k) hU_meas hdW_m hdW_ind hΦ_meas.stronglyMeasurable (hΦ_L2.integrable one_le_two)
  have hmap : P.map dW = gaussianReal 0 (Real.toNNReal h) :=
    (hasLaw_brownianIncrement hW.toIsPreBrownianReal hh k).map_eq
  exact ⟨hΦ_L2, hce.trans (EventuallyEq.of_eq (funext fun ω ↦ by rw [hmap]))⟩

/-- Polynomial step noise `((g₁, g₂), w) ↦ g₁ w + ½ g₂ (w² - h)`. -/
def nonlinearStepNoise (h : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  p.1.1 * p.2 + (1 / 2 : ℝ) * p.1.2 * (p.2 ^ 2 - h)

/-- Explicit formula for `nonlinearStepNoise`. -/
theorem nonlinearStepNoise_def (h : ℝ) (p : (ℝ × ℝ) × ℝ) :
    nonlinearStepNoise h p = p.1.1 * p.2 + (1 / 2 : ℝ) * p.1.2 * (p.2 ^ 2 - h) := rfl

/-- Evaluation of `nonlinearStepNoise` along `(γ₁_k, γ₂_k)` and `ΔW_k`. -/
theorem nonlinearStepNoise_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearStepNoise h ((gamma1 a f x₀ W h k ω, gamma2 a f x₀ W h k ω),
      brownianIncrement W h k ω) = nonlinearY a f x₀ W h k ω -
        (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * h := by
  simp only [nonlinearStepNoise, nonlinearY_apply]; ring

/-- Polynomial step perturbation `(A, (g₁, g₂), w) ↦ 2 A z + z²` where `z = nonlinearStepNoise`,
satisfying `nonlinearStepPerturb (1 + ΔA_k) h ((γ₁_k, γ₂_k), ΔW_k) = nonlinearN_k`. -/
def nonlinearStepPerturb (A h : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  2 * A * nonlinearStepNoise h p + nonlinearStepNoise h p ^ 2

/-- Explicit formula for `nonlinearStepPerturb`. -/
theorem nonlinearStepPerturb_def (A h : ℝ) (p : (ℝ × ℝ) × ℝ) :
    nonlinearStepPerturb A h p =
      2 * A * nonlinearStepNoise h p + nonlinearStepNoise h p ^ 2 := rfl

/-- Evaluation of `nonlinearStepPerturb` along `(γ₁_k, γ₂_k)` and `ΔW_k` gives `nonlinearN`. -/
theorem nonlinearStepPerturb_apply {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    nonlinearStepPerturb (1 + driftIncrement a h k) h
      ((gamma1 a f x₀ W h k ω, gamma2 a f x₀ W h k ω), brownianIncrement W h k ω) =
      nonlinearN a f x₀ W h k ω := by
  simp only [nonlinearStepPerturb, nonlinearStepNoise, nonlinearN_apply, nonlinearY_apply]; ring

private lemma integral_pow_gaussianReal_even (v : ℝ≥0) (k : ℕ) :
    ∫ w, w ^ (2 * k) ∂gaussianReal 0 v = ((2 * k - 1 : ℕ)‼ : ℝ) * (v : ℝ) ^ k := by
  simpa only [sub_zero, mul_comm ((v : ℝ) ^ k)] using
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k

private lemma integral_pow_gaussianReal_odd (v : ℝ≥0) (k : ℕ) :
    ∫ w, w ^ (2 * k + 1) ∂gaussianReal 0 v = 0 := by
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k

private lemma integral_abs_pow_three_gaussianReal_eq {h : ℝ} (hh : 0 ≤ h) :
    ∫ w, |w| ^ 3 ∂gaussianReal 0 (Real.toNNReal h) =
      ((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma 2 / Real.sqrt Real.pi) * h ^ (3 / 2 : ℝ) := by
  rw [show ∫ w, |w| ^ 3 ∂gaussianReal 0 (Real.toNNReal h) =
      ∫ w, |w - 0| ^ 3 ∂gaussianReal 0 (Real.toNNReal h) by simp,
    TauCeti.Probability.integral_abs_sub_pow_gaussianReal, Real.coe_toNNReal h hh,
    show (((3 : ℕ) + 1 : ℝ) / 2) = (2 : ℝ) by norm_num,
    show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num,
    Real.mul_rpow zero_le_two hh]
  ring

/-- First and second Gaussian moments of `nonlinearStepNoise`. -/
theorem integral_nonlinearStepNoise_moments {u : ℝ × ℝ} {h : ℝ} (hh : 0 ≤ h) :
    (∫ w, nonlinearStepNoise h (u, w) ∂gaussianReal 0 (Real.toNNReal h) = 0) ∧
      (∫ w, nonlinearStepNoise h (u, w) ^ 2 ∂gaussianReal 0 (Real.toNNReal h) =
        u.1 ^ 2 * h + (1 / 2 : ℝ) * u.2 ^ 2 * h ^ 2) := by
  set v := Real.toNNReal h
  have hv : (v : ℝ) = h := Real.coe_toNNReal h hh
  have hi : ∀ m : ℕ, Integrable (fun w : ℝ ↦ w ^ m) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v
  have hi1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 v) := by simpa using hi 1
  have hm1 : ∫ w : ℝ, w ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hm2 : ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 v = h := by
    have h2 := integral_pow_gaussianReal_even v 1
    norm_num [Nat.doubleFactorial] at h2; rwa [hv] at h2
  have hm3 : ∫ w : ℝ, w ^ 3 ∂gaussianReal 0 v = 0 := integral_pow_gaussianReal_odd v 1
  have hm4 : ∫ w : ℝ, w ^ 4 ∂gaussianReal 0 v = 3 * h ^ 2 := by
    have h4 := integral_pow_gaussianReal_even v 2
    norm_num [Nat.doubleFactorial] at h4; rwa [hv] at h4
  refine ⟨?_, ?_⟩
  · have heq : (fun w ↦ nonlinearStepNoise h (u, w)) =
        fun w ↦ (u.1 * w + (1 / 2 : ℝ) * u.2 * w ^ 2) - (1 / 2 : ℝ) * u.2 * h := by
      ext w; simp only [nonlinearStepNoise]; ring
    have hi12 : Integrable (fun w ↦ u.1 * w + (1 / 2 : ℝ) * u.2 * w ^ 2) (gaussianReal 0 v) :=
      (hi1.const_mul u.1).add ((hi 2).const_mul ((1 / 2 : ℝ) * u.2))
    rw [heq, integral_sub hi12 (integrable_const _),
      integral_add (hi1.const_mul u.1) ((hi 2).const_mul ((1 / 2 : ℝ) * u.2)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hm1, hm2]
    ring
  · have heq : (fun w ↦ nonlinearStepNoise h (u, w) ^ 2) = fun w ↦
        ((u.1 ^ 2 - (1 / 2 : ℝ) * u.2 ^ 2 * h) * w ^ 2 +
          (u.1 * u.2 * w ^ 3 - u.1 * u.2 * h * w)) +
          ((1 / 4 : ℝ) * u.2 ^ 2 * w ^ 4 + (1 / 4 : ℝ) * u.2 ^ 2 * h ^ 2) := by
      ext w; simp only [nonlinearStepNoise]; ring
    have hi31 : Integrable (fun w ↦ u.1 * u.2 * w ^ 3 - u.1 * u.2 * h * w) (gaussianReal 0 v) :=
      ((hi 3).const_mul (u.1 * u.2)).sub (hi1.const_mul (u.1 * u.2 * h))
    have hiA : Integrable (fun w ↦ (u.1 ^ 2 - (1 / 2 : ℝ) * u.2 ^ 2 * h) * w ^ 2 +
        (u.1 * u.2 * w ^ 3 - u.1 * u.2 * h * w)) (gaussianReal 0 v) :=
      ((hi 2).const_mul (u.1 ^ 2 - (1 / 2 : ℝ) * u.2 ^ 2 * h)).add hi31
    have hiB : Integrable (fun w ↦ (1 / 4 : ℝ) * u.2 ^ 2 * w ^ 4 +
        (1 / 4 : ℝ) * u.2 ^ 2 * h ^ 2) (gaussianReal 0 v) :=
      ((hi 4).const_mul ((1 / 4 : ℝ) * u.2 ^ 2)).add
        (integrable_const ((1 / 4 : ℝ) * u.2 ^ 2 * h ^ 2))
    rw [heq, integral_add hiA hiB, integral_add ((hi 2).const_mul _) hi31,
      integral_sub ((hi 3).const_mul _) (hi1.const_mul _),
      integral_add ((hi 4).const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hm1, hm2, hm3, hm4]
    ring

private lemma abs_nonlinearStepNoise_le (u : ℝ × ℝ) (h w : ℝ) {B₁ B₂ : ℝ}
    (hu1 : 0 ≤ u.1 ∧ u.1 ≤ B₁) (hu2 : 0 ≤ u.2 ∧ u.2 ≤ B₂) (hh : 0 ≤ h) :
    |nonlinearStepNoise h (u, w)| ≤
      B₁ * |w| + (1 / 2 : ℝ) * B₂ * w ^ 2 + (1 / 2 : ℝ) * B₂ * h := by
  have heq : nonlinearStepNoise h (u, w) =
      (u.1 * w + (1 / 2 : ℝ) * u.2 * w ^ 2) + (-(1 / 2 : ℝ) * u.2 * h) := by
    simp only [nonlinearStepNoise]; ring
  rw [heq]
  have ht1 : u.1 * |w| ≤ B₁ * |w| := mul_le_mul_of_nonneg_right hu1.2 (abs_nonneg w)
  have ht2 : (1 / 2 : ℝ) * u.2 * w ^ 2 ≤ (1 / 2 : ℝ) * B₂ * w ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2.2 (by positivity)) (sq_nonneg w)
  have ht3 : (1 / 2 : ℝ) * u.2 * h ≤ (1 / 2 : ℝ) * B₂ * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2.2 (by positivity)) hh
  calc |(u.1 * w + (1 / 2 : ℝ) * u.2 * w ^ 2) + (-(1 / 2 : ℝ) * u.2 * h)|
      ≤ |u.1 * w + (1 / 2 : ℝ) * u.2 * w ^ 2| + |-(1 / 2 : ℝ) * u.2 * h| := abs_add_le _ _
    _ ≤ (|u.1 * w| + |(1 / 2 : ℝ) * u.2 * w ^ 2|) + |-(1 / 2 : ℝ) * u.2 * h| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = u.1 * |w| + (1 / 2 : ℝ) * u.2 * w ^ 2 + (1 / 2 : ℝ) * u.2 * h := by
        have hneg : |-(1 / 2 : ℝ) * u.2 * h| = (1 / 2 : ℝ) * u.2 * h := by
          rw [show -(1 / 2 : ℝ) * u.2 * h = -((1 / 2 : ℝ) * u.2 * h) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hu2.1) hh)]
        have hmid : |(1 / 2 : ℝ) * u.2 * w ^ 2| = (1 / 2 : ℝ) * u.2 * w ^ 2 :=
          abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hu2.1) (sq_nonneg w))
        rw [abs_mul, abs_of_nonneg hu1.1, hmid, hneg]
    _ ≤ B₁ * |w| + (1 / 2 : ℝ) * B₂ * w ^ 2 + (1 / 2 : ℝ) * B₂ * h := by linarith

private lemma integral_nonlinearStepNoise_cube {u : ℝ × ℝ} {h : ℝ} (hh : 0 ≤ h) :
    ∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 (Real.toNNReal h) =
      3 * u.1 ^ 2 * u.2 * h ^ 2 + u.2 ^ 3 * h ^ 3 := by
  set v := Real.toNNReal h
  have hv : (v : ℝ) = h := Real.coe_toNNReal h hh
  have hi : ∀ m : ℕ, Integrable (fun w : ℝ ↦ w ^ m) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v
  have hi1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 v) := by simpa using hi 1
  have hm1 : ∫ w : ℝ, w ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hm2 : ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 v = h := by
    have h2 := integral_pow_gaussianReal_even v 1
    norm_num [Nat.doubleFactorial] at h2; rwa [hv] at h2
  have hm3 : ∫ w : ℝ, w ^ 3 ∂gaussianReal 0 v = 0 := integral_pow_gaussianReal_odd v 1
  have hm4 : ∫ w : ℝ, w ^ 4 ∂gaussianReal 0 v = 3 * h ^ 2 := by
    have h4 := integral_pow_gaussianReal_even v 2
    norm_num [Nat.doubleFactorial] at h4; rwa [hv] at h4
  have hm5 : ∫ w : ℝ, w ^ 5 ∂gaussianReal 0 v = 0 := integral_pow_gaussianReal_odd v 2
  have hm6 : ∫ w : ℝ, w ^ 6 ∂gaussianReal 0 v = 15 * h ^ 3 := by
    have h6 := integral_pow_gaussianReal_even v 3
    norm_num [Nat.doubleFactorial] at h6; rwa [hv] at h6
  let c₀ : ℝ := -(1 / 8 : ℝ) * u.2 ^ 3 * h ^ 3
  let c₁ : ℝ := (3 / 4 : ℝ) * u.1 * u.2 ^ 2 * h ^ 2
  let c₂ : ℝ := -(3 / 2 : ℝ) * u.1 ^ 2 * u.2 * h + (3 / 8 : ℝ) * u.2 ^ 3 * h ^ 2
  let c₃ : ℝ := u.1 ^ 3 - (3 / 2 : ℝ) * u.1 * u.2 ^ 2 * h
  let c₄ : ℝ := (3 / 2 : ℝ) * u.1 ^ 2 * u.2 - (3 / 8 : ℝ) * u.2 ^ 3 * h
  let c₅ : ℝ := (3 / 4 : ℝ) * u.1 * u.2 ^ 2
  let c₆ : ℝ := (1 / 8 : ℝ) * u.2 ^ 3
  have heq : (fun w ↦ nonlinearStepNoise h (u, w) ^ 3) = fun w ↦
      ((c₀ + c₁ * w) + (c₂ * w ^ 2 + c₃ * w ^ 3)) +
        ((c₄ * w ^ 4 + c₅ * w ^ 5) + c₆ * w ^ 6) := by
    ext w; simp only [nonlinearStepNoise, c₀, c₁, c₂, c₃, c₄, c₅, c₆]; ring
  have hi01 : Integrable (fun w ↦ c₀ + c₁ * w) (gaussianReal 0 v) :=
    (integrable_const c₀).add (hi1.const_mul c₁)
  have hi23 : Integrable (fun w ↦ c₂ * w ^ 2 + c₃ * w ^ 3) (gaussianReal 0 v) :=
    ((hi 2).const_mul c₂).add ((hi 3).const_mul c₃)
  have hi45 : Integrable (fun w ↦ c₄ * w ^ 4 + c₅ * w ^ 5) (gaussianReal 0 v) :=
    ((hi 4).const_mul c₄).add ((hi 5).const_mul c₅)
  have hi03 : Integrable (fun w ↦ (c₀ + c₁ * w) + (c₂ * w ^ 2 + c₃ * w ^ 3)) (gaussianReal 0 v) :=
    hi01.add hi23
  have hi46 : Integrable (fun w ↦ (c₄ * w ^ 4 + c₅ * w ^ 5) + c₆ * w ^ 6) (gaussianReal 0 v) :=
    hi45.add ((hi 6).const_mul c₆)
  rw [heq, integral_add hi03 hi46, integral_add hi01 hi23,
    integral_add hi45 ((hi 6).const_mul c₆),
    integral_add (integrable_const c₀) (hi1.const_mul c₁),
    integral_add ((hi 2).const_mul c₂) ((hi 3).const_mul c₃),
    integral_add ((hi 4).const_mul c₄) ((hi 5).const_mul c₅),
    integral_const, probReal_univ, one_smul,
    integral_const_mul c₁, integral_const_mul c₂, integral_const_mul c₃,
    integral_const_mul c₄, integral_const_mul c₅, integral_const_mul c₆,
    hm1, hm2, hm3, hm4, hm5, hm6]
  dsimp only [c₀, c₂, c₄, c₆]
  ring

private lemma abs_integral_nonlinearStepNoise_cube_le {u : ℝ × ℝ} {h B₁ B₂ : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hu1 : 0 ≤ u.1 ∧ u.1 ≤ B₁) (hu2 : 0 ≤ u.2 ∧ u.2 ≤ B₂) :
    |∫ w, nonlinearStepNoise h (u, w) ^ 3 ∂gaussianReal 0 (Real.toNNReal h)| ≤
      (3 * B₁ ^ 2 * B₂ + B₂ ^ 3) * h ^ 2 := by
  have hB2 : 0 ≤ B₂ := hu2.1.trans hu2.2
  have hnn : 0 ≤ 3 * u.1 ^ 2 * u.2 * h ^ 2 + u.2 ^ 3 * h ^ 3 :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) hu2.1) (sq_nonneg h))
      (mul_nonneg (pow_nonneg hu2.1 3) (pow_nonneg hh 3))
  rw [integral_nonlinearStepNoise_cube hh, abs_of_nonneg hnn]
  have hg1_sq : u.1 ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ hu1.1 hu1.2 2
  have hg2_cu : u.2 ^ 3 ≤ B₂ ^ 3 := pow_le_pow_left₀ hu2.1 hu2.2 3
  have hh3 : h ^ 3 ≤ h ^ 2 := by nlinarith
  have ht1 : 3 * u.1 ^ 2 * u.2 * h ^ 2 ≤ 3 * B₁ ^ 2 * B₂ * h ^ 2 := by
    have : u.1 ^ 2 * u.2 ≤ B₁ ^ 2 * B₂ := mul_le_mul hg1_sq hu2.2 hu2.1 (sq_nonneg _)
    nlinarith [sq_nonneg h]
  have ht2 : u.2 ^ 3 * h ^ 3 ≤ B₂ ^ 3 * h ^ 2 :=
    mul_le_mul hg2_cu hh3 (pow_nonneg hh 3) (pow_nonneg hB2 3)
  linarith

private lemma nonlinearStepNoise_pow_le_sum {u : ℝ × ℝ} {h w B₁ B₂ : ℝ} (m : ℕ)
    (hh : 0 ≤ h) (hu1 : 0 ≤ u.1 ∧ u.1 ≤ B₁) (hu2 : 0 ≤ u.2 ∧ u.2 ≤ B₂) :
    |nonlinearStepNoise h (u, w)| ^ m ≤
      (3 : ℝ) ^ m * (B₁ + B₂) ^ m * (|w| ^ m + w ^ (2 * m) + h ^ m) := by
  have hB1 : 0 ≤ B₁ := hu1.1.trans hu1.2
  have hB2 : 0 ≤ B₂ := hu2.1.trans hu2.2
  let K : ℝ := B₁ + B₂
  have hK : 0 ≤ K := add_nonneg hB1 hB2
  have hbase : |nonlinearStepNoise h (u, w)| ≤ K * (|w| + w ^ 2 + h) := by
    refine (abs_nonlinearStepNoise_le u h w hu1 hu2 hh).trans ?_
    dsimp only [K]; nlinarith [abs_nonneg w, sq_nonneg w]
  let z := max |w| (max (w ^ 2) h)
  have hsum_u : |w| + w ^ 2 + h ≤ 3 * z := by
    linarith [le_max_left |w| (max (w ^ 2) h),
      (le_max_left (w ^ 2) h).trans (le_max_right |w| (max (w ^ 2) h)),
      (le_max_right (w ^ 2) h).trans (le_max_right |w| (max (w ^ 2) h))]
  have hum_le : z ^ m ≤ |w| ^ m + w ^ (2 * m) + h ^ m := by
    rcases max_choice |w| (max (w ^ 2) h) with h1 | h2
    · rw [show z = |w| from h1]; linarith [Even.pow_nonneg ⟨m, two_mul m⟩ w, pow_nonneg hh m]
    · rw [show z = max (w ^ 2) h from h2]
      rcases max_choice (w ^ 2) h with h3 | h4
      · rw [h3, ← pow_mul]; linarith [pow_nonneg (abs_nonneg w) m, pow_nonneg hh m]
      · rw [h4]; linarith [pow_nonneg (abs_nonneg w) m, Even.pow_nonneg ⟨m, two_mul m⟩ w]
  calc |nonlinearStepNoise h (u, w)| ^ m
      ≤ (K * (3 * z)) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) (hbase.trans (mul_le_mul_of_nonneg_left hsum_u hK)) m
    _ = (3 : ℝ) ^ m * K ^ m * z ^ m := by
        rw [show K * (3 * z) = 3 * K * z by ring, mul_pow, mul_pow]
    _ ≤ (3 : ℝ) ^ m * K ^ m * (|w| ^ m + w ^ (2 * m) + h ^ m) :=
        mul_le_mul_of_nonneg_left hum_le (by positivity)

/-- Uniform $O(h^2)$ bound on $\int |w|^m\,d\mathcal{N}(0, h)$ for $m \ge 4$ and $0 \le h \le 1$. -/
theorem integral_abs_pow_gaussianReal_le_h_sq (m : ℕ) (hm : 4 ≤ m)
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    ∫ w, |w| ^ m ∂gaussianReal 0 (Real.toNNReal h) ≤
      ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi) * h ^ 2 := by
  rw [show ∫ w, |w| ^ m ∂gaussianReal 0 (Real.toNNReal h) =
      ∫ w, |w - 0| ^ m ∂gaussianReal 0 (Real.toNNReal h) by simp,
    TauCeti.Probability.integral_abs_sub_pow_gaussianReal, Real.coe_toNNReal h hh]
  have hc_nn : 0 ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.Gamma_pos_of_pos (by positivity)).le) (Real.sqrt_nonneg _)
  rw [Real.mul_rpow zero_le_two hh]
  have heq : (2 : ℝ) ^ ((m : ℝ) / 2) * h ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) /
      Real.sqrt Real.pi =
      ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
        h ^ ((m : ℝ) / 2) := by ring
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [Real.zero_rpow (by positivity), zero_pow two_ne_zero]
  · have hexp : (2 : ℝ) ≤ (m : ℝ) / 2 := by
      have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
    calc h ^ ((m : ℝ) / 2) ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 hexp
      _ = h ^ 2 := Real.rpow_two h

/-- Integrability of `|nonlinearStepNoise h (u, w)| ^ m` under `gaussianReal 0 v`. -/
theorem integrable_abs_nonlinearStepNoise_pow (v : ℝ≥0) {h B₁ B₂ : ℝ} {u : ℝ × ℝ}
    (hh : 0 ≤ h) (hu1 : 0 ≤ u.1 ∧ u.1 ≤ B₁) (hu2 : 0 ≤ u.2 ∧ u.2 ≤ B₂) (m : ℕ) :
    Integrable (fun w ↦ |nonlinearStepNoise h (u, w)| ^ m) (gaussianReal 0 v) := by
  have hi_abs_m : Integrable (fun w : ℝ ↦ |w| ^ m) (gaussianReal 0 v) := by
    have hm_lp := memLp_id_gaussianReal' (μ := 0) (v := v) (m : ℝ≥0∞) (by simp)
    simpa only [id_eq, Real.norm_eq_abs, Real.rpow_natCast] using hm_lp.integrable_norm_pow'
  have hi_2m := TauCeti.integrable_pow_gaussianReal 0 v (2 * m)
  have henv := ((hi_abs_m.add hi_2m).add (integrable_const (h ^ m))).const_mul
    ((3 : ℝ) ^ m * (B₁ + B₂) ^ m)
  have hmeas : Measurable (fun w ↦ |nonlinearStepNoise h (u, w)| ^ m) := by
    unfold nonlinearStepNoise; fun_prop
  exact henv.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact nonlinearStepNoise_pow_le_sum m hh hu1 hu2)

/-- Uniform $O(h^2)$ bound on $\int |\text{nonlinearStepNoise}|^m\,d\mathcal{N}(0, h)$ for
$m \ge 4$ and $0 \le h \le 1$. -/
theorem integral_abs_nonlinearStepNoise_pow_ge_four_le (m : ℕ) (hm : 4 ≤ m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C_m ≥ 0, ∀ {u : ℝ × ℝ} {h : ℝ}, 0 ≤ h → h ≤ 1 →
      (0 ≤ u.1 ∧ u.1 ≤ B₁) → (0 ≤ u.2 ∧ u.2 ≤ B₂) →
      ∫ w, |nonlinearStepNoise h (u, w)| ^ m ∂gaussianReal 0 (Real.toNNReal h) ≤ C_m * h ^ 2 := by
  let c1 := (2 : ℝ) ^ ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) / Real.sqrt Real.pi
  let c2 := (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) *
    Real.Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi
  have hc1 : 0 ≤ c1 := div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.Gamma_pos_of_pos (by positivity)).le) (Real.sqrt_nonneg _)
  have hc2 : 0 ≤ c2 := div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.Gamma_pos_of_pos (by positivity)).le) (Real.sqrt_nonneg _)
  let C_m := (3 : ℝ) ^ m * (B₁ + B₂) ^ m * (c1 + c2 + 1)
  refine ⟨C_m, by positivity, fun {u h} hh hh1 hu1 hu2 ↦ ?_⟩
  set v := Real.toNNReal h
  have hi_abs_m : Integrable (fun w : ℝ ↦ |w| ^ m) (gaussianReal 0 v) := by
    have hm_lp := memLp_id_gaussianReal' (μ := 0) (v := v) (m : ℝ≥0∞) (by simp)
    simpa only [id_eq, Real.norm_eq_abs, Real.rpow_natCast] using hm_lp.integrable_norm_pow'
  have hi_2m := TauCeti.integrable_pow_gaussianReal 0 v (2 * m)
  have hi_sum1 : Integrable (fun w : ℝ ↦ |w| ^ m + w ^ (2 * m)) (gaussianReal 0 v) :=
    hi_abs_m.add hi_2m
  have hi_sum2 : Integrable (fun w : ℝ ↦ (|w| ^ m + w ^ (2 * m)) + h ^ m) (gaussianReal 0 v) :=
    hi_sum1.add (integrable_const (h ^ m))
  have hdom := integral_mono (integrable_abs_nonlinearStepNoise_pow v hh hu1 hu2 m)
    (hi_sum2.const_mul ((3 : ℝ) ^ m * (B₁ + B₂) ^ m))
    (fun w ↦ nonlinearStepNoise_pow_le_sum m hh hu1 hu2)
  rw [integral_const_mul, integral_add hi_sum1 (integrable_const _),
    integral_add hi_abs_m hi_2m, integral_const, probReal_univ, one_smul] at hdom
  have hb1 := integral_abs_pow_gaussianReal_le_h_sq m hm hh hh1
  have hb2 : ∫ w, w ^ (2 * m) ∂gaussianReal 0 v ≤ c2 * h ^ 2 := by
    have hev : ∫ w, w ^ (2 * m) ∂gaussianReal 0 v = ∫ w, |w| ^ (2 * m) ∂gaussianReal 0 v := by
      congr with w; rw [pow_mul, pow_mul, sq_abs]
    rw [hev]; exact integral_abs_pow_gaussianReal_le_h_sq (2 * m) (by omega) hh hh1
  have hb3 : h ^ m ≤ h ^ 2 := by
    rcases eq_or_lt_of_le hh with rfl | _
    · rw [zero_pow (by omega), zero_pow two_ne_zero]
    · exact pow_le_pow_of_le_one hh hh1 (by omega)
  calc ∫ w, |nonlinearStepNoise h (u, w)| ^ m ∂gaussianReal 0 v
      ≤ (3 : ℝ) ^ m * (B₁ + B₂) ^ m * (c1 * h ^ 2 + c2 * h ^ 2 + h ^ 2) :=
        hdom.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = C_m * h ^ 2 := by dsimp only [C_m]; ring

/-- Uniform $O(h^2)$ bound on $|\int \text{nonlinearStepNoise}^m\,d\mathcal{N}(0, h)|$ for
$m \ge 3$ and $0 \le h \le 1$. -/
theorem abs_integral_nonlinearStepNoise_pow_le (m : ℕ) (hm : 3 ≤ m)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C_m ≥ 0, ∀ {u : ℝ × ℝ} {h : ℝ}, 0 ≤ h → h ≤ 1 →
      (0 ≤ u.1 ∧ u.1 ≤ B₁) → (0 ≤ u.2 ∧ u.2 ≤ B₂) →
      |∫ w, nonlinearStepNoise h (u, w) ^ m ∂gaussianReal 0 (Real.toNNReal h)| ≤ C_m * h ^ 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · exact ⟨3 * B₁ ^ 2 * B₂ + B₂ ^ 3, by positivity,
      fun hh hh1 hu1 hu2 ↦ abs_integral_nonlinearStepNoise_cube_le hh hh1 hu1 hu2⟩
  · obtain ⟨C_m, hC_m, hbound⟩ :=
      integral_abs_nonlinearStepNoise_pow_ge_four_le m (by omega) hB₁ hB₂
    refine ⟨C_m, hC_m, fun {u h} hh hh1 hu1 hu2 ↦ ?_⟩
    calc |∫ w, nonlinearStepNoise h (u, w) ^ m ∂gaussianReal 0 (Real.toNNReal h)|
        ≤ ∫ w, |nonlinearStepNoise h (u, w) ^ m| ∂gaussianReal 0 (Real.toNNReal h) :=
          abs_integral_le_integral_abs
      _ = ∫ w, |nonlinearStepNoise h (u, w)| ^ m ∂gaussianReal 0 (Real.toNNReal h) := by
          congr with w; exact abs_pow _ m
      _ ≤ C_m * h ^ 2 := hbound hh hh1 hu1 hu2

/-- Uniform $O(h^{3/2})$ bound on $\int |\text{nonlinearStepNoise}|^3\,d\mathcal{N}(0, h)$ for
$0 \le h \le 1$. -/
theorem integral_abs_nonlinearStepNoise_cube_le {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C₃ ≥ 0, ∀ {u : ℝ × ℝ} {h : ℝ}, 0 ≤ h → h ≤ 1 →
      (0 ≤ u.1 ∧ u.1 ≤ B₁) → (0 ≤ u.2 ∧ u.2 ≤ B₂) →
      ∫ w, |nonlinearStepNoise h (u, w)| ^ 3 ∂gaussianReal 0 (Real.toNNReal h) ≤
        C₃ * h ^ (3 / 2 : ℝ) := by
  let c3 := (2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma 2 / Real.sqrt Real.pi
  let c6 := (2 : ℝ) ^ (((6 : ℕ) : ℝ) / 2) *
    Real.Gamma ((((6 : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi
  have hc3 : 0 ≤ c3 := div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.Gamma_pos_of_pos two_pos).le) (Real.sqrt_nonneg _)
  have hc6 : 0 ≤ c6 := div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.Gamma_pos_of_pos (by positivity)).le) (Real.sqrt_nonneg _)
  let C₃ := (3 : ℝ) ^ 3 * (B₁ + B₂) ^ 3 * (c3 + c6 + 1)
  refine ⟨C₃, by positivity, fun {u h} hh hh1 hu1 hu2 ↦ ?_⟩
  set v := Real.toNNReal h
  have hi_abs_3 : Integrable (fun w : ℝ ↦ |w| ^ 3) (gaussianReal 0 v) := by
    have hm_lp := memLp_id_gaussianReal' (μ := 0) (v := v) (3 : ℝ≥0∞) (by simp)
    simpa only [id_eq, Real.norm_eq_abs, Real.rpow_natCast] using hm_lp.integrable_norm_pow'
  have hi_6 := TauCeti.integrable_pow_gaussianReal 0 v 6
  have hi_s1 : Integrable (fun w : ℝ ↦ |w| ^ 3 + w ^ 6) (gaussianReal 0 v) := hi_abs_3.add hi_6
  have hi_s2 : Integrable (fun w : ℝ ↦ (|w| ^ 3 + w ^ 6) + h ^ 3) (gaussianReal 0 v) :=
    hi_s1.add (integrable_const (h ^ 3))
  have hdom := integral_mono (integrable_abs_nonlinearStepNoise_pow v hh hu1 hu2 3)
    (hi_s2.const_mul ((3 : ℝ) ^ 3 * (B₁ + B₂) ^ 3))
    (fun w ↦ nonlinearStepNoise_pow_le_sum 3 hh hu1 hu2)
  rw [integral_const_mul, integral_add hi_s1 (integrable_const _),
    integral_add hi_abs_3 hi_6, integral_const, probReal_univ, one_smul] at hdom
  have hh2_le_h32 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · rw [zero_pow two_ne_zero, Real.zero_rpow (by norm_num)]
    · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have hb1 : ∫ w, |w| ^ 3 ∂gaussianReal 0 v = c3 * h ^ (3 / 2 : ℝ) :=
    integral_abs_pow_three_gaussianReal_eq hh
  have hb2 : ∫ w, w ^ 6 ∂gaussianReal 0 v ≤ c6 * h ^ (3 / 2 : ℝ) := by
    have hev : ∫ w, w ^ 6 ∂gaussianReal 0 v = ∫ w, |w| ^ 6 ∂gaussianReal 0 v := by
      congr with w; rw [show 6 = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    rw [hev]
    exact (integral_abs_pow_gaussianReal_le_h_sq 6 (by omega) hh hh1).trans
      (mul_le_mul_of_nonneg_left hh2_le_h32 hc6)
  have hb3 : h ^ 3 ≤ h ^ (3 / 2 : ℝ) := (by nlinarith : h ^ 3 ≤ h ^ 2).trans hh2_le_h32
  calc ∫ w, |nonlinearStepNoise h (u, w)| ^ 3 ∂gaussianReal 0 v
      ≤ (3 : ℝ) ^ 3 * (B₁ + B₂) ^ 3 *
          (c3 * h ^ (3 / 2 : ℝ) + c6 * h ^ (3 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) :=
        hdom.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = C₃ * h ^ (3 / 2 : ℝ) := by dsimp only [C₃]; ring

/-- Uniform polynomial growth bound in `w` for `nonlinearStepPerturb A h (u, w) ^ l`. -/
theorem nonlinearStepPerturb_pow_growth {B_A B₁ B₂ : ℝ} (hBA_nn : 0 ≤ B_A) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (l : ℕ) :
    ∃ C ≥ 0, ∀ {A h : ℝ}, |A| ≤ B_A → 0 ≤ h → h ≤ 1 → ∀ (u : ℝ × ℝ) (w : ℝ),
      (0 ≤ u.1 ∧ u.1 ≤ B₁) → (0 ≤ u.2 ∧ u.2 ≤ B₂) →
      |nonlinearStepPerturb A h (u, w) ^ l| ≤ C * (1 + |w| ^ (4 * l)) := by
  let K : ℝ := B₁ + B₂
  have hK : 0 ≤ K := add_nonneg hB₁ hB₂
  let M : ℝ := 2 * B_A * (3 * K) + 9 * K ^ 2
  have hM : 0 ≤ M := by positivity
  refine ⟨(4 * M) ^ l, by positivity, fun {A h} hBA hh hh1 u w hu1 hu2 ↦ ?_⟩
  have hz : |nonlinearStepNoise h (u, w)| ≤ 3 * K * (1 + w ^ 2) := by
    have h1 := abs_nonlinearStepNoise_le u h w hu1 hu2 hh
    have hw_le : |w| ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg (|w| - 1), sq_abs w]
    dsimp only [K]; nlinarith [sq_nonneg w]
  have hz2 : nonlinearStepNoise h (u, w) ^ 2 ≤ 9 * K ^ 2 * (1 + w ^ 2) ^ 2 := by
    rw [← sq_abs (nonlinearStepNoise h (u, w))]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans_eq (by ring)
  have h2w2 : (1 + w ^ 2) ^ 2 ≤ 2 * (1 + w ^ 4) := by nlinarith [sq_nonneg (w ^ 2 - 1)]
  have htri : |nonlinearStepPerturb A h (u, w)| ≤
      2 * B_A * |nonlinearStepNoise h (u, w)| + nonlinearStepNoise h (u, w) ^ 2 := by
    simp only [nonlinearStepPerturb]
    calc |2 * A * nonlinearStepNoise h (u, w) + nonlinearStepNoise h (u, w) ^ 2|
        ≤ |2 * A * nonlinearStepNoise h (u, w)| +
            |nonlinearStepNoise h (u, w) ^ 2| := abs_add_le _ _
      _ = 2 * |A| * |nonlinearStepNoise h (u, w)| + nonlinearStepNoise h (u, w) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (sq_nonneg (nonlinearStepNoise h (u, w)))]
      _ ≤ 2 * B_A * |nonlinearStepNoise h (u, w)| + nonlinearStepNoise h (u, w) ^ 2 := by gcongr
  have h1w2_le : 1 + w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith [sq_nonneg w]
  have hpart1 :
      2 * B_A * |nonlinearStepNoise h (u, w)| ≤ 2 * B_A * (3 * K) * (1 + w ^ 2) ^ 2 := by
    calc 2 * B_A * |nonlinearStepNoise h (u, w)|
        ≤ 2 * B_A * (3 * K * (1 + w ^ 2)) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 2 * B_A * (3 * K) * (1 + w ^ 2) := by ring
      _ ≤ 2 * B_A * (3 * K) * (1 + w ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1w2_le (by positivity)
  have hn : |nonlinearStepPerturb A h (u, w)| ≤ 2 * M * (1 + w ^ 4) := by
    calc |nonlinearStepPerturb A h (u, w)|
        ≤ M * (1 + w ^ 2) ^ 2 := by dsimp only [M]; linarith
      _ ≤ M * (2 * (1 + w ^ 4)) := mul_le_mul_of_nonneg_left h2w2 hM
      _ = 2 * M * (1 + w ^ 4) := by ring
  let q := max (1 : ℝ) (|w| ^ 4)
  have h1w4_q : 1 + w ^ 4 ≤ 2 * q := by
    have hw4 : w ^ 4 = |w| ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    linarith [le_max_left (1 : ℝ) (|w| ^ 4), hw4.trans_le (le_max_right (1 : ℝ) (|w| ^ 4))]
  have hql : q ^ l ≤ 1 + |w| ^ (4 * l) := by
    rcases max_choice (1 : ℝ) (|w| ^ 4) with hq1 | hqw
    · rw [show q = 1 from hq1, one_pow]; linarith [pow_nonneg (abs_nonneg w) (4 * l)]
    · rw [show q = |w| ^ 4 from hqw, ← pow_mul]; linarith
  rw [abs_pow]
  calc |nonlinearStepPerturb A h (u, w)| ^ l
      ≤ (2 * M * (2 * q)) ^ l :=
        pow_le_pow_left₀ (abs_nonneg _)
          (hn.trans (mul_le_mul_of_nonneg_left h1w4_q (by positivity))) l
    _ = (4 * M) ^ l * q ^ l := by rw [show 2 * M * (2 * q) = 4 * M * q by ring, mul_pow]
    _ ≤ (4 * M) ^ l * (1 + |w| ^ (4 * l)) :=
        mul_le_mul_of_nonneg_left hql (by positivity)

/-- Joint measurability of `nonlinearStepNoise h`. -/
theorem measurable_nonlinearStepNoise (h : ℝ) : Measurable (nonlinearStepNoise h) := by
  have hp1 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 :=
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).comp measurable_fst
  have hp2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 :=
    (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).comp measurable_fst
  have hp3 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.2 := measurable_snd
  exact (hp1.mul hp3).add (((hp2.const_mul _).mul ((hp3.pow_const 2).sub_const h)))

/-- Joint measurability of `nonlinearStepPerturb A h`. -/
theorem measurable_nonlinearStepPerturb (A h : ℝ) : Measurable (nonlinearStepPerturb A h) :=
  ((measurable_nonlinearStepNoise h).const_mul (2 * A)).add
    ((measurable_nonlinearStepNoise h).pow_const 2)

/-- Integrability of `nonlinearStepNoise h (u, w) ^ m` under `gaussianReal 0 v`. -/
theorem integrable_nonlinearStepNoise_pow (v : ℝ≥0) (h : ℝ) (u : ℝ × ℝ) (m : ℕ) :
    Integrable (fun w ↦ nonlinearStepNoise h (u, w) ^ m) (gaussianReal 0 v) := by
  let q : Polynomial ℝ := Polynomial.C (-(1 / 2 : ℝ) * u.2 * h) +
    Polynomial.C u.1 * Polynomial.X + Polynomial.C ((1 / 2 : ℝ) * u.2) * Polynomial.X ^ 2
  have hqp : (fun w ↦ nonlinearStepNoise h (u, w) ^ m) = fun w ↦ (q ^ m).eval w := by
    ext w; simp [q, nonlinearStepNoise]; ring
  rw [hqp]; exact (TauCeti.memLp_two_eval_gaussianReal 0 v (q ^ m)).integrable one_le_two

end ConditionalFreezing

end Papers.arxiv_2608_09756
end
