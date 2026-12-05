module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba, Cecilia
   D. Williams, "On some inequalities for weighted products and ratios of the sine function",
   arXiv:2607.26092 (v1), https://arxiv.org/abs/2607.26092. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Analytic Preliminaries: Beta Reflection, Hölder, Reverse Hölder, and Sine Comparison

This module formalizes Section 2 (`\label{sec:prelim}`) of Mahu, Sehba, and Williams
(`arXiv:2607.26092v1`), establishing the four analytic tools driving the reflection-substitution
method:

1. **Euler's Beta reflection formula** (`\eqref{eq:reflection}`): for $x \in (0, 1)$,
   $\mathrm{B}(1 - x, x) = \mathrm{B}(x, 1 - x) = \pi / \sin(\pi x)$, and for $a \in \{x, 1 - x\}$,
   $\int_0^1 t^{a-1}(1-t)^{-a}\,dt = \pi / \sin(\pi x)$.
2. **Multi-function Hölder inequality** (`\label{lem:holder}`): for positive measurable functions
   $f_i$ ($i \in s$) on a measure space $(X, \mu)$ and exponents $p_i \in (1, \infty)$ with
   $\sum_{i \in s} 1/p_i = 1$, $\int_X \prod_{i \in s} f_i\,d\mu \le
   \prod_{i \in s} (\int_X f_i^{p_i}\,d\mu)^{1/p_i}$.
3. **Generalized multi-function reverse Hölder inequality** (`\label{lem:reverseholder}`, repaired):
   for positive measurable functions $f_i$ ($i \in s$) on $(X, \mu)$ and exponents
   $p_i \in \mathbb{R} \setminus \{0\}$ with $\sum_{i \in s} 1/p_i = 1$ such that a unique index
   $i_0 \in s$ satisfies $p_{i_0} \in (0, 1)$ and all $i \in s \setminus \{i_0\}$ satisfy $p_i < 0$,
   $\prod_{i \in s} (\int_X f_i^{p_i}\,d\mu)^{1/p_i} \le \int_X \prod_{i \in s} f_i\,d\mu$.
4. **Sine comparison equivalence** (`\label{lem:sine-compare}`): for $\lambda > 0$ and
   $\sigma, \tau \in (0, \lambda)$,
   $\sin(\pi\sigma/\lambda) \ge \sin(\pi\tau/\lambda) \iff (\sigma - \tau)(\sigma + \tau - \lambda)
   \le 0$, with equality if and only if $\sigma = \tau$ or $\sigma + \tau = \lambda$.

## Main declarations

- `Papers.«arxiv-2607.26092».beta_one_sub_eq_pi_div_sin`,
  `Papers.«arxiv-2607.26092».beta_self_one_sub_eq_pi_div_sin`,
  `Papers.«arxiv-2607.26092».intervalIntegrable_beta_refl`,
  `Papers.«arxiv-2607.26092».integral_beta_refl_eq_pi_div_sin`: Euler reflection for the Beta
  function and reflection-invariant unit-interval Beta integral.
- `Papers.«arxiv-2607.26092».integrable_prod_of_integrable_rpow`,
  `Papers.«arxiv-2607.26092».integral_prod_le_prod_integral_rpow`: multi-function integrability
  and Hölder inequality (`\label{lem:holder}`).
- `Papers.«arxiv-2607.26092».prod_integral_rpow_le_integral_prod`: repaired generalized
  multi-function reverse Hölder inequality (`\label{lem:reverseholder}`).
- `Papers.«arxiv-2607.26092».sin_pi_div_ge_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_div_eq_iff`: sine comparison and equality characterization
  (`\label{lem:sine-compare}`).

## Source correspondence

- `\eqref{eq:reflection}`: `beta_one_sub_eq_pi_div_sin`, `beta_self_one_sub_eq_pi_div_sin`,
  `intervalIntegrable_beta_refl`, `integral_beta_refl_eq_pi_div_sin`.
- `\label{lem:holder}`: `integrable_prod_of_integrable_rpow`,
  `integral_prod_le_prod_integral_rpow`.
- `\label{lem:reverseholder}`: `prod_integral_rpow_le_integral_prod`.
- `\label{lem:sine-compare}`: `sin_pi_div_ge_iff`, `sin_pi_div_eq_iff`.
-/

public section

namespace Papers.arxiv_2607_26092

open MeasureTheory Finset Set
open scoped ENNReal NNReal BigOperators

/-! ### Euler's Beta Reflection Formula -/

section BetaReflection

/-- Euler's reflection formula for the Beta function: `B(1 - x, x) = π / sin(π * x)`. -/
theorem beta_one_sub_eq_pi_div_sin (x : ℝ) :
    ProbabilityTheory.beta (1 - x) x = Real.pi / Real.sin (Real.pi * x) := by
  rw [ProbabilityTheory.beta, sub_add_cancel, Real.Gamma_one, div_one, mul_comm,
    Real.Gamma_mul_Gamma_one_sub x]

/-- Symmetric form of Euler's reflection formula for the Beta function:
`B(x, 1 - x) = π / sin(π * x)`. -/
theorem beta_self_one_sub_eq_pi_div_sin (x : ℝ) :
    ProbabilityTheory.beta x (1 - x) = Real.pi / Real.sin (Real.pi * x) := by
  rw [ProbabilityTheory.beta_comm, beta_one_sub_eq_pi_div_sin x]

/-- Interval integrability of the reflected Beta integrand `t ^ (a - 1) * (1 - t) ^ (-a)` on
`[0, 1]` for `0 < a < 1`. -/
theorem intervalIntegrable_beta_refl {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (-a)) volume 0 1 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha0 h1a
    (u := 0) (v := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine h.congr_uIoo fun t _ ↦ ?_
  have hsub : (1 - a) - 1 = -a := by ring
  rw [hsub]

/-- For `x ∈ (0, 1)` and either reflection choice `a = x` or `a = 1 - x`, the unit-interval Beta
integral `∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (-a)` equals `π / sin(π * x)`. -/
theorem integral_beta_refl_eq_pi_div_sin {x a : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (ha : a = x ∨ a = 1 - x) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (-a) = Real.pi / Real.sin (Real.pi * x) := by
  have ha0 : 0 < a := by
    rcases ha with rfl | rfl <;> linarith
  have ha1 : a < 1 := by
    rcases ha with rfl | rfl <;> linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have heq : (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (-a)) =
      fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ ((1 - a) - 1) := by
    ext t
    have hsub : (1 - a) - 1 = -a := by ring
    rw [hsub]
  rw [heq, TauCeti.integral_rpow_mul_one_sub_rpow ha0 h1a, beta_self_one_sub_eq_pi_div_sin a]
  rcases ha with rfl | rfl
  · rfl
  · have hsin : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hsin]

end BetaReflection

/-! ### Multi-Function Hölder and Reverse Hölder Inequalities -/

section HolderInequalities

private lemma lintegral_ofReal_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g μ) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ = ENNReal.ofReal (∫ ω, g ω ∂μ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
    hg_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
  have hlt := hg_int.hasFiniteIntegral
  refine ne_of_lt ?_
  calc
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ
        = ∫⁻ ω, ‖g ω‖ₑ ∂μ := by
          refine lintegral_congr fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal (hg_nonneg ω)]
    _ < ⊤ := hlt

private lemma integral_pos_of_pos_of_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g h : Ω → ℝ}
    (hg_pos : ∀ ω, 0 < g ω) (hg_int : Integrable g μ)
    (hh : 0 < ∫ ω, h ω ∂μ) :
    0 < ∫ ω, g ω ∂μ := by
  have hg_nonneg : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg fun ω ↦ (hg_pos ω).le
  rcases hg_nonneg.eq_or_lt with h0 | hpos
  · exfalso
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hg_pos ω).le) hg_int).1 h0.symm
    have hzero : ∫ ω, h ω ∂μ = 0 :=
      integral_eq_zero_of_ae (hae.mono fun ω hω ↦ absurd hω (hg_pos ω).ne')
    linarith
  · exact hpos

private lemma integrable_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Integrability of a finite product of nonnegative measurable functions from `L^{p_i}`
integrability of the factors when `p_i > 0` and `∑ 1 / p_i = 1`. -/
theorem integrable_prod_of_integrable_rpow {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} {p : ι → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_nonneg : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω)
    (hp_pos : ∀ i ∈ s, 0 < p i)
    (hp_sum : ∑ i ∈ s, 1 / p i = 1)
    (hf_int : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ p i) μ) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, (1 / p i) * f i ω ^ p i) μ :=
    integrable_sum_of_mem s fun i hi ↦ (hf_int i hi).const_mul (1 / p i)
  have hprod_meas : Measurable (fun ω ↦ ∏ i ∈ s, f i ω) :=
    Finset.measurable_prod s fun i hi ↦ hf_meas i hi
  refine hsum_int.mono' hprod_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i hi ↦ hf_nonneg i hi ω)]
  have hw_nonneg : ∀ i ∈ s, 0 ≤ 1 / p i := fun i hi ↦ one_div_nonneg.mpr (hp_pos i hi).le
  have hbase_nonneg : ∀ i ∈ s, 0 ≤ f i ω ^ p i :=
    fun i hi ↦ Real.rpow_nonneg (hf_nonneg i hi ω) (p i)
  have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun i ↦ 1 / p i)
    (fun i ↦ f i ω ^ p i) hw_nonneg hp_sum hbase_nonneg
  have hprod_eq : ∏ i ∈ s, (f i ω ^ p i) ^ (1 / p i) = ∏ i ∈ s, f i ω := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hf_nonneg i hi ω), mul_one_div_cancel (hp_pos i hi).ne', Real.rpow_one]
  rwa [hprod_eq] at hamgm

/-- **Multi-function Hölder inequality** (`\label{lem:holder}`): for positive measurable functions
`f i` on `(Ω, μ)` and exponents `p i > 1` with `∑ i ∈ s, 1 / p i = 1`,
`∫ ω, ∏ i ∈ s, f i ω ∂μ ≤ ∏ i ∈ s, (∫ ω, f i ω ^ p i ∂μ) ^ (1 / p i)`. -/
theorem integral_prod_le_prod_integral_rpow {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} {p : ι → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_pos : ∀ i ∈ s, ∀ ω, 0 < f i ω)
    (hp_gt : ∀ i ∈ s, 1 < p i)
    (hp_sum : ∑ i ∈ s, 1 / p i = 1)
    (hf_int : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ p i) μ) :
    ∫ ω, ∏ i ∈ s, f i ω ∂μ ≤ ∏ i ∈ s, (∫ ω, f i ω ^ p i ∂μ) ^ (1 / p i) := by
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i hi ↦ zero_lt_one.trans (hp_gt i hi)
  have hf_nonneg : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω := fun i hi ω ↦ (hf_pos i hi ω).le
  have hprod_int := integrable_prod_of_integrable_rpow s hf_meas hf_nonneg hp_pos hp_sum hf_int
  have hprod_nonneg : ∀ ω, 0 ≤ ∏ i ∈ s, f i ω :=
    fun ω ↦ Finset.prod_nonneg fun i hi ↦ hf_nonneg i hi ω
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
    (f := fun i ω ↦ ENNReal.ofReal (f i ω ^ p i))
    (p := fun i ↦ 1 / p i)
    (fun i hi ↦ ((hf_meas i hi).pow_const (p i)).ennreal_ofReal.aemeasurable)
    hp_sum
    (fun i hi ↦ one_div_nonneg.mpr (hp_pos i hi).le)
  have hlhs_eq :
      ∫⁻ ω, ∏ i ∈ s, ENNReal.ofReal (f i ω ^ p i) ^ (1 / p i) ∂μ =
        ENNReal.ofReal (∫ ω, ∏ i ∈ s, f i ω ∂μ) := by
    rw [← lintegral_ofReal_eq_ofReal_integral hprod_nonneg hprod_int]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun i hi ↦ hf_nonneg i hi ω)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hrpow_pos : 0 < f i ω ^ p i := Real.rpow_pos_of_pos (hf_pos i hi ω) (p i)
    rw [ENNReal.ofReal_rpow_of_pos hrpow_pos,
      ← Real.rpow_mul (hf_nonneg i hi ω), mul_one_div_cancel (hp_pos i hi).ne', Real.rpow_one]
  have hrhs_eq :
      ∏ i ∈ s, (∫⁻ ω, ENNReal.ofReal (f i ω ^ p i) ∂μ) ^ (1 / p i) =
        ENNReal.ofReal (∏ i ∈ s, (∫ ω, f i ω ^ p i ∂μ) ^ (1 / p i)) := by
    have hint_nonneg : ∀ i ∈ s, 0 ≤ ∫ ω, f i ω ^ p i ∂μ :=
      fun i hi ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nonneg i hi ω) (p i)
    rw [ENNReal.ofReal_prod_of_nonneg
      (fun i hi ↦ Real.rpow_nonneg (hint_nonneg i hi) (1 / p i))]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [lintegral_ofReal_eq_ofReal_integral
      (fun ω ↦ Real.rpow_nonneg (hf_nonneg i hi ω) (p i)) (hf_int i hi)]
    rcases (hint_nonneg i hi).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, Real.zero_rpow (one_div_pos.mpr (hp_pos i hi)).ne',
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr (hp_pos i hi)), ENNReal.ofReal_zero]
    · rw [← ENNReal.ofReal_rpow_of_pos hpos]
  rw [hlhs_eq, hrhs_eq] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nonneg i hi ω) (p i)) (1 / p i))).mp hholder

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Generalized multi-function reverse Hölder inequality** (`\label{lem:reverseholder}`,
repaired): for positive measurable functions `f i` on `(Ω, μ)` and exponents `p i` with
`∑ i ∈ s, 1 / p i = 1` where a unique index `i₀ ∈ s` satisfies `0 < p i₀ < 1` and all
`i ∈ s \ {i₀}` satisfy `p i < 0`,
`∏ i ∈ s, (∫ ω, f i ω ^ p i ∂μ) ^ (1 / p i) ≤ ∫ ω, ∏ i ∈ s, f i ω ∂μ`. -/
theorem prod_integral_rpow_le_integral_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ s)
    {f : ι → Ω → ℝ} {p : ι → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_pos : ∀ i ∈ s, ∀ ω, 0 < f i ω)
    (hp_i₀ : 0 < p i₀ ∧ p i₀ < 1)
    (hp_neg : ∀ i ∈ s, i ≠ i₀ → p i < 0)
    (hp_sum : ∑ i ∈ s, 1 / p i = 1)
    (hf_int : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ p i) μ)
    (hprod_int : Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ) :
    ∏ i ∈ s, (∫ ω, f i ω ^ p i ∂μ) ^ (1 / p i) ≤ ∫ ω, ∏ i ∈ s, f i ω ∂μ := by
  classical
  have hP_pos : ∀ ω, 0 < ∏ i ∈ s, f i ω :=
    fun ω ↦ Finset.prod_pos fun i hi ↦ hf_pos i hi ω
  have hP_nonneg : 0 ≤ ∫ ω, ∏ i ∈ s, f i ω ∂μ := integral_nonneg fun ω ↦ (hP_pos ω).le
  rcases hP_nonneg.eq_or_lt with hP0 | hP_pos_int
  · rw [← hP0]
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hP_pos ω).le) hprod_int).1 hP0.symm
    have hi₀_zero : ∫ ω, f i₀ ω ^ p i₀ ∂μ = 0 :=
      integral_eq_zero_of_ae (hae.mono fun ω hω ↦ absurd hω (hP_pos ω).ne')
    rw [← Finset.mul_prod_erase s _ hi₀, hi₀_zero,
      Real.zero_rpow (one_div_pos.mpr hp_i₀.1).ne', zero_mul]
  · have hint_pos : ∀ i ∈ s, 0 < ∫ ω, f i ω ^ p i ∂μ := fun i hi ↦
      integral_pos_of_pos_of_integral_pos
        (fun ω ↦ Real.rpow_pos_of_pos (hf_pos i hi ω) (p i)) (hf_int i hi) hP_pos_int
    let q : ι → ℝ := fun j ↦ -p i₀ / p j
    have hq₀_pos : 0 < p i₀ := hp_i₀.1
    have hq_nonneg : ∀ j ∈ s.erase i₀, 0 ≤ q j := by
      intro j hj
      have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      exact (div_pos_of_neg_of_neg (neg_lt_zero.mpr hq₀_pos) (hp_neg j hj_mem hj_ne)).le
    have hq_sum : p i₀ + ∑ j ∈ s.erase i₀, q j = 1 := by
      have herase_sum : ∑ j ∈ s.erase i₀, 1 / p j = 1 - 1 / p i₀ := by
        have h := Finset.add_sum_erase s (fun i ↦ 1 / p i) hi₀
        linarith
      have hq_eq : ∑ j ∈ s.erase i₀, q j = -p i₀ * ∑ j ∈ s.erase i₀, 1 / p j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [q, div_eq_mul_inv]
      rw [hq_eq, herase_sum]
      field_simp [hq₀_pos.ne']
      ring
    have hholder := ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ) (s.erase i₀)
      (g := fun ω ↦ ENNReal.ofReal (∏ i ∈ s, f i ω))
      (f := fun j ω ↦ ENNReal.ofReal (f j ω ^ p j))
      ((Finset.measurable_prod s fun i hi ↦ hf_meas i hi).ennreal_ofReal.aemeasurable)
      (fun j hj ↦ ((hf_meas j (Finset.mem_of_mem_erase hj)).pow_const
        (p j)).ennreal_ofReal.aemeasurable)
      (q := p i₀) (p := q) hq_sum hq₀_pos.le hq_nonneg
    have hlhs_eq :
        ∫⁻ ω, ENNReal.ofReal (∏ i ∈ s, f i ω) ^ p i₀ *
            ∏ j ∈ s.erase i₀, ENNReal.ofReal (f j ω ^ p j) ^ q j ∂μ =
          ENNReal.ofReal (∫ ω, f i₀ ω ^ p i₀ ∂μ) := by
      rw [← lintegral_ofReal_eq_ofReal_integral
        (fun ω ↦ Real.rpow_nonneg (hf_pos i₀ hi₀ ω).le (p i₀)) (hf_int i₀ hi₀)]
      refine lintegral_congr fun ω ↦ ?_
      have hprod_q_nonneg : ∀ j ∈ s.erase i₀, 0 ≤ (f j ω ^ p j) ^ q j :=
        fun j hj ↦ Real.rpow_nonneg (Real.rpow_nonneg (hf_pos j
          (Finset.mem_of_mem_erase hj) ω).le (p j)) (q j)
      rw [ENNReal.ofReal_rpow_of_pos (hP_pos ω)]
      have hinner :
          ∏ j ∈ s.erase i₀, ENNReal.ofReal (f j ω ^ p j) ^ q j =
            ENNReal.ofReal (∏ j ∈ s.erase i₀, (f j ω ^ p j) ^ q j) := by
        rw [ENNReal.ofReal_prod_of_nonneg hprod_q_nonneg]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_mem := Finset.mem_of_mem_erase hj
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hf_pos j hj_mem ω) (p j))]
      rw [hinner, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hP_pos ω).le (p i₀))]
      congr 1
      have hP_rpow : (∏ i ∈ s, f i ω) ^ p i₀ = ∏ i ∈ s, f i ω ^ p i₀ :=
        prod_rpow_of_nonneg s (fun i hi ↦ (hf_pos i hi ω).le) (p i₀)
      have hcancel_prod : ∏ j ∈ s.erase i₀, (f j ω ^ p j) ^ q j =
          ∏ j ∈ s.erase i₀, f j ω ^ (-p i₀) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_mem := Finset.mem_of_mem_erase hj
        have hj_ne := Finset.ne_of_mem_erase hj
        rw [← Real.rpow_mul (hf_pos j hj_mem ω).le]
        congr 1
        simp only [q]
        field_simp [(hp_neg j hj_mem hj_ne).ne]
      rw [hP_rpow, hcancel_prod, ← Finset.mul_prod_erase s _ hi₀, mul_assoc,
        ← Finset.prod_mul_distrib]
      have hones : ∏ j ∈ s.erase i₀, f j ω ^ p i₀ * f j ω ^ (-p i₀) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj_mem := Finset.mem_of_mem_erase hj
        rw [← Real.rpow_add (hf_pos j hj_mem ω), add_neg_cancel, Real.rpow_zero]
      rw [hones, mul_one]
    have hrhs_eq :
        (∫⁻ ω, ENNReal.ofReal (∏ i ∈ s, f i ω) ∂μ) ^ p i₀ *
            ∏ j ∈ s.erase i₀, (∫⁻ ω, ENNReal.ofReal (f j ω ^ p j) ∂μ) ^ q j =
          ENNReal.ofReal ((∫ ω, ∏ i ∈ s, f i ω ∂μ) ^ p i₀ *
            ∏ j ∈ s.erase i₀, (∫ ω, f j ω ^ p j ∂μ) ^ q j) := by
      rw [lintegral_ofReal_eq_ofReal_integral (fun ω ↦ (hP_pos ω).le) hprod_int,
        ENNReal.ofReal_rpow_of_pos hP_pos_int]
      have hprod_rhs :
          ∏ j ∈ s.erase i₀, (∫⁻ ω, ENNReal.ofReal (f j ω ^ p j) ∂μ) ^ q j =
            ENNReal.ofReal (∏ j ∈ s.erase i₀, (∫ ω, f j ω ^ p j ∂μ) ^ q j) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun j hj ↦
          Real.rpow_nonneg (hint_pos j (Finset.mem_of_mem_erase hj)).le (q j)]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_mem := Finset.mem_of_mem_erase hj
        rw [lintegral_ofReal_eq_ofReal_integral
          (fun ω ↦ Real.rpow_nonneg (hf_pos j hj_mem ω).le (p j)) (hf_int j hj_mem),
          ENNReal.ofReal_rpow_of_pos (hint_pos j hj_mem)]
      rw [hprod_rhs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hP_pos_int.le (p i₀))]
    rw [hlhs_eq, hrhs_eq] at hholder
    have hreal_bound :
        ∫ ω, f i₀ ω ^ p i₀ ∂μ ≤
          (∫ ω, ∏ i ∈ s, f i ω ∂μ) ^ p i₀ * ∏ j ∈ s.erase i₀, (∫ ω, f j ω ^ p j ∂μ) ^ q j := by
      refine (ENNReal.ofReal_le_ofReal_iff ?_).mp hholder
      exact mul_nonneg (Real.rpow_nonneg hP_pos_int.le (p i₀))
        (Finset.prod_nonneg fun j hj ↦
          Real.rpow_nonneg (hint_pos j (Finset.mem_of_mem_erase hj)).le (q j))
    have hpow := Real.rpow_le_rpow (hint_pos i₀ hi₀).le hreal_bound
      (one_div_nonneg.mpr hq₀_pos.le)
    have hrhs_pow :
        ((∫ ω, ∏ i ∈ s, f i ω ∂μ) ^ p i₀ *
            ∏ j ∈ s.erase i₀, (∫ ω, f j ω ^ p j ∂μ) ^ q j) ^ (1 / p i₀) =
          (∫ ω, ∏ i ∈ s, f i ω ∂μ) *
            ∏ j ∈ s.erase i₀, (∫ ω, f j ω ^ p j ∂μ) ^ (-(1 / p j)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hP_pos_int.le (p i₀))
        (Finset.prod_nonneg fun j hj ↦
          Real.rpow_nonneg (hint_pos j (Finset.mem_of_mem_erase hj)).le (q j))]
      congr 1
      · rw [← Real.rpow_mul hP_pos_int.le, mul_one_div_cancel hq₀_pos.ne', Real.rpow_one]
      · rw [prod_rpow_of_nonneg (s.erase i₀)
          (fun j hj ↦ Real.rpow_nonneg (hint_pos j (Finset.mem_of_mem_erase hj)).le (q j))
          (1 / p i₀)]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_mem := Finset.mem_of_mem_erase hj
        have hj_ne := Finset.ne_of_mem_erase hj
        rw [← Real.rpow_mul (hint_pos j hj_mem).le]
        congr 1
        simp only [q]
        field_simp [hq₀_pos.ne', (hp_neg j hj_mem hj_ne).ne]
    rw [hrhs_pow] at hpow
    have hmult_nonneg : 0 ≤ ∏ j ∈ s.erase i₀, (∫ ω, f j ω ^ p j ∂μ) ^ (1 / p j) :=
      Finset.prod_nonneg fun j hj ↦
        Real.rpow_nonneg (hint_pos j (Finset.mem_of_mem_erase hj)).le (1 / p j)
    have hmul := mul_le_mul_of_nonneg_right hpow hmult_nonneg
    rw [← Finset.mul_prod_erase s _ hi₀]
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have hones_int :
        ∏ j ∈ s.erase i₀,
            (∫ ω, f j ω ^ p j ∂μ) ^ (-(1 / p j)) * (∫ ω, f j ω ^ p j ∂μ) ^ (1 / p j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_mem := Finset.mem_of_mem_erase hj
      rw [← Real.rpow_add (hint_pos j hj_mem), neg_add_cancel, Real.rpow_zero]
    rw [hones_int, mul_one]

end HolderInequalities

/-! ### Sine Comparison Lemma -/

section SineComparison

/-- **Sine comparison criterion** (`\label{lem:sine-compare}`): for `λ > 0` and
`σ, τ ∈ (0, λ)`, `sin(π * σ / λ) ≥ sin(π * τ / λ)` if and only if
`(σ - τ) * (σ + τ - λ) ≤ 0`. -/
theorem sin_pi_div_ge_iff {lam sigma tau : ℝ} (hlam : 0 < lam)
    (hsigma : sigma ∈ Ioo 0 lam) (htau : tau ∈ Ioo 0 lam) :
    Real.sin (Real.pi * sigma / lam) ≥ Real.sin (Real.pi * tau / lam) ↔
      (sigma - tau) * (sigma + tau - lam) ≤ 0 := by
  have hdiff :
      Real.sin (Real.pi * sigma / lam) - Real.sin (Real.pi * tau / lam) =
        2 * Real.cos (Real.pi * (sigma + tau) / (2 * lam)) *
          Real.sin (Real.pi * (sigma - tau) / (2 * lam)) := by
    have h := Real.sin_sub_sin (Real.pi * sigma / lam) (Real.pi * tau / lam)
    rw [h]
    have h1 : (Real.pi * sigma / lam - Real.pi * tau / lam) / 2 =
        Real.pi * (sigma - tau) / (2 * lam) := by ring
    have h2 : (Real.pi * sigma / lam + Real.pi * tau / lam) / 2 =
        Real.pi * (sigma + tau) / (2 * lam) := by ring
    rw [h1, h2]
    ring
  have hsum_pos : 0 < Real.pi * (sigma + tau) / (2 * lam) := by
    have : 0 < sigma + tau := add_pos hsigma.1 htau.1
    positivity
  have hsum_lt_pi : Real.pi * (sigma + tau) / (2 * lam) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have : sigma + tau < 2 * lam := by linarith [hsigma.2, htau.2]
    nlinarith [Real.pi_pos]
  have hdiff_gt : -(Real.pi / 2) < Real.pi * (sigma - tau) / (2 * lam) := by
    have h1 : -lam < sigma - tau := by linarith [hsigma.1, htau.2]
    have h2 : -(Real.pi * lam) < Real.pi * (sigma - tau) := by nlinarith [Real.pi_pos]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hdiff_lt : Real.pi * (sigma - tau) / (2 * lam) < Real.pi / 2 := by
    have h1 : sigma - tau < lam := by linarith [hsigma.2, htau.1]
    have h2 : Real.pi * (sigma - tau) < Real.pi * lam := by nlinarith [Real.pi_pos]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hge_iff :
      Real.sin (Real.pi * sigma / lam) ≥ Real.sin (Real.pi * tau / lam) ↔
        0 ≤ Real.cos (Real.pi * (sigma + tau) / (2 * lam)) *
          Real.sin (Real.pi * (sigma - tau) / (2 * lam)) := by
    change Real.sin (Real.pi * tau / lam) ≤ Real.sin (Real.pi * sigma / lam) ↔ _
    rw [← sub_nonneg, hdiff, mul_assoc]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h (by positivity),
      fun h ↦ mul_nonneg (by positivity) h⟩
  rw [hge_iff]
  rcases lt_trichotomy (sigma + tau) lam with hlt_lam | heq_lam | hgt_lam
  · have hcos_pos : 0 < Real.cos (Real.pi * (sigma + tau) / (2 * lam)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hprod_iff :
        0 ≤ Real.cos (Real.pi * (sigma + tau) / (2 * lam)) *
          Real.sin (Real.pi * (sigma - tau) / (2 * lam)) ↔
          0 ≤ Real.sin (Real.pi * (sigma - tau) / (2 * lam)) :=
      ⟨fun h ↦ nonneg_of_mul_nonneg_right h hcos_pos, fun h ↦ mul_nonneg hcos_pos.le h⟩
    have hsin_iff : 0 ≤ Real.sin (Real.pi * (sigma - tau) / (2 * lam)) ↔ 0 ≤ sigma - tau := by
      constructor
      · intro hs
        by_contra! hneg
        have harg_neg : Real.pi * (sigma - tau) / (2 * lam) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hneg) (by positivity)
        have harg_gt : -Real.pi < Real.pi * (sigma - tau) / (2 * lam) := by
          linarith [Real.pi_pos]
        have hsin_neg : Real.sin (Real.pi * (sigma - tau) / (2 * lam)) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr harg_neg) (by linarith)
          rw [Real.sin_neg] at this
          linarith
        linarith
      · intro hnonneg
        rcases hnonneg.eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero, zero_div, Real.sin_zero]
        · refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).le
          · exact div_pos (mul_pos Real.pi_pos hpos) (by positivity)
          · linarith [Real.pi_pos]
    rw [hprod_iff, hsin_iff]
    have hneg2 : sigma + tau - lam < 0 := sub_neg.mpr hlt_lam
    constructor
    · intro h1
      exact mul_nonpos_of_nonneg_of_nonpos h1 hneg2.le
    · intro hmul
      by_contra! h1
      linarith [mul_pos_of_neg_of_neg h1 hneg2]
  · have harg : Real.pi * (sigma + tau) / (2 * lam) = Real.pi / 2 := by
      rw [heq_lam]
      field_simp [hlam.ne']
    rw [harg, Real.cos_pi_div_two, zero_mul, heq_lam, sub_self, mul_zero]
  · have hcos_neg : Real.cos (Real.pi * (sigma + tau) / (2 * lam)) < 0 := by
      refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ (by linarith [Real.pi_pos])
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hprod_iff :
        0 ≤ Real.cos (Real.pi * (sigma + tau) / (2 * lam)) *
          Real.sin (Real.pi * (sigma - tau) / (2 * lam)) ↔
          Real.sin (Real.pi * (sigma - tau) / (2 * lam)) ≤ 0 := by
      constructor
      · intro h
        by_contra! hpos
        linarith [mul_neg_of_neg_of_pos hcos_neg hpos]
      · intro h
        exact mul_nonneg_of_nonpos_of_nonpos hcos_neg.le h
    have hsin_iff : Real.sin (Real.pi * (sigma - tau) / (2 * lam)) ≤ 0 ↔ sigma - tau ≤ 0 := by
      constructor
      · intro hs
        by_contra! hpos
        have := Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos Real.pi_pos hpos) (by positivity : 0 < 2 * lam))
          (by linarith [hdiff_lt, Real.pi_pos])
        linarith
      · intro hle
        rcases hle.lt_or_eq with hneg | h0
        · have harg_neg : Real.pi * (sigma - tau) / (2 * lam) < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hneg) (by positivity)
          have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr harg_neg) (by linarith [Real.pi_pos])
          rw [Real.sin_neg] at this
          linarith
        · rw [h0, mul_zero, zero_div, Real.sin_zero]
    rw [hprod_iff, hsin_iff]
    have hpos2 : 0 < sigma + tau - lam := sub_pos.mpr hgt_lam
    constructor
    · intro h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 hpos2.le
    · intro hmul
      by_contra! h1
      linarith [mul_pos h1 hpos2]

/-- Equality characterization in the sine comparison lemma (`\label{lem:sine-compare}`): for
`λ > 0` and `σ, τ ∈ (0, λ)`, `sin(π * σ / λ) = sin(π * τ / λ)` if and only if
`σ = τ` or `σ + τ = λ`. -/
theorem sin_pi_div_eq_iff {lam sigma tau : ℝ} (hlam : 0 < lam)
    (hsigma : sigma ∈ Ioo 0 lam) (htau : tau ∈ Ioo 0 lam) :
    Real.sin (Real.pi * sigma / lam) = Real.sin (Real.pi * tau / lam) ↔
      sigma = tau ∨ sigma + tau = lam := by
  have h1 := sin_pi_div_ge_iff hlam hsigma htau
  have h2 := sin_pi_div_ge_iff hlam htau hsigma
  constructor
  · intro heq
    have hle1 : (sigma - tau) * (sigma + tau - lam) ≤ 0 := h1.mp (ge_of_eq heq)
    have hle2 : (tau - sigma) * (tau + sigma - lam) ≤ 0 := h2.mp (ge_of_eq heq.symm)
    have hprod0 : (sigma - tau) * (sigma + tau - lam) = 0 := by
      have : (tau - sigma) * (tau + sigma - lam) = -((sigma - tau) * (sigma + tau - lam)) := by
        ring
      linarith
    rcases mul_eq_zero.mp hprod0 with hst | hsum
    · exact Or.inl (sub_eq_zero.mp hst)
    · exact Or.inr (sub_eq_zero.mp hsum)
  · rintro (rfl | hsum)
    · rfl
    · have hτ : tau = lam - sigma := by linarith
      rw [hτ, mul_sub, sub_div, mul_div_cancel_right₀ _ hlam.ne', Real.sin_pi_sub]

end SineComparison

end Papers.arxiv_2607_26092
