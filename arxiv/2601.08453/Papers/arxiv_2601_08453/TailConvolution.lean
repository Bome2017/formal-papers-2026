module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Gismatullin, Patrick Tardivel, "Beta
   distribution and associated Stirling numbers of the second kind", arXiv:2601.08453,
   https://arxiv.org/abs/2601.08453, DOI: https://doi.org/10.37190/0208-4147.00156. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2601_08453.BetaMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Tail Convolution Densities and Large-$k$ Asymptotic Bounds

This module formalizes Section 3.2 and Section 5.3 of Gismatullin and Tardivel: the elementary
polynomial Beta integral, the reflected density $h_r$, the
exact tail formula and global upper bound for the $m$-fold convolutions $h_r^{*m}$ and
$g_r^{*m}$, the resulting upper and lower moment bounds and asymptotic
equivalence as $k \to +\infty$, and the large-$p$ upper and lower bounds for
$r$-associated Stirling numbers of the second kind $S_r(p, m)$ (eq. (11)).

## Main declarations

- `Papers.arxiv_2601_08453.integral_sub_pow_mul_pow`: the polynomial Beta integral
  $\int_0^x (x - t)^a t^b \, dt = \frac{a! b!}{(a + b + 1)!} x^{a + b + 1}$.
- `Papers.arxiv_2601_08453.betaReflDensity`,
  `Papers.arxiv_2601_08453.betaReflConvDensity`, and
  `Papers.arxiv_2601_08453.betaOneConvDensity`: the reflected $\mathrm{Beta}(r, 1)$ density
  $h_r$ and the $m$-fold convolution densities $h_r^{*m}$ and $g_r^{*m}$.
- `Papers.arxiv_2601_08453.betaReflConvDensity_eq_on_unit` and
  `Papers.arxiv_2601_08453.betaReflConvDensity_le_on_nonneg`: exact formula on $[0, 1]$ and
  upper bound on $[0, \infty)$ for $h_r^{*m}$.
- `Papers.arxiv_2601_08453.betaOneConvDensity_le`,
  `Papers.arxiv_2601_08453.betaOneConvDensity_eq_on_tail`, and
  `Papers.arxiv_2601_08453.betaOneConvDensity_one_eq_on_tail`: upper bound on $[0, m]$, exact
  formula on $[m - 1, m]$ for $g_r^{*m}$, and the $r = 1$ Irwin--Hall tail
  density specialization (line 471).
- `Papers.arxiv_2601_08453.betaSumMoment_le_tail_integral`,
  `Papers.arxiv_2601_08453.tail_integral_full_eq`,
  `Papers.arxiv_2601_08453.betaSumMoment_le_asym`,
  `Papers.arxiv_2601_08453.betaSumMoment_ge_tail_integral`,
  `Papers.arxiv_2601_08453.tail_integral_sub_eq`,
  `Papers.arxiv_2601_08453.betaSumMoment_ge_asym`,
  `Papers.arxiv_2601_08453.tendsto_tail_error_zero`, and
  `Papers.arxiv_2601_08453.tendsto_betaSumMoment_asym_ratio`: large-$k$ bounds, intermediate
  tail integral evaluations, error limit, and asymptotic equivalence for $\mathcal{M}_r(k, m)$.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_le_asym`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_pow_div_factorial`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_ge_asym`, and
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_asym_ratio`: large-$p$ bounds (eq.
  (11)) and asymptotic equivalence $S_r(p, m) \sim m^p / m!$ for `Nat.stirlingSecondAssoc`.

## Source correspondence

Source file: `HAL_article.tex` (`arXiv:2601.08453v1`):

- Section 5.3, `\label{intbeta}` (lines 398–401):
  `Papers.arxiv_2601_08453.integral_sub_pow_mul_pow`.
- Section 5.3, `\label{hbeta}` & `\label{lem:h}` (lines 403–444):
  `Papers.arxiv_2601_08453.betaReflDensity`,
  `Papers.arxiv_2601_08453.betaReflConvDensity`,
  `Papers.arxiv_2601_08453.betaReflConvDensity_eq_on_unit`,
  `Papers.arxiv_2601_08453.betaReflConvDensity_le_on_nonneg`.
- Section 3.2 & Section 5.3, `\label{cor:tail}` (lines 146–150, 449–471):
  `Papers.arxiv_2601_08453.betaOneConvDensity`,
  `Papers.arxiv_2601_08453.betaOneConvDensity_le`,
  `Papers.arxiv_2601_08453.betaOneConvDensity_eq_on_tail`,
  `Papers.arxiv_2601_08453.betaOneConvDensity_one_eq_on_tail`.
- Section 3.2 & Section 5.3, `\label{prop:asym}` (lines 152–165, 473–494):
  `Papers.arxiv_2601_08453.betaSumMoment_le_tail_integral`,
  `Papers.arxiv_2601_08453.tail_integral_full_eq`,
  `Papers.arxiv_2601_08453.betaSumMoment_le_asym`,
  `Papers.arxiv_2601_08453.betaSumMoment_ge_tail_integral`,
  `Papers.arxiv_2601_08453.tail_integral_sub_eq`,
  `Papers.arxiv_2601_08453.betaSumMoment_ge_asym`,
  `Papers.arxiv_2601_08453.tendsto_tail_error_zero`,
  `Papers.arxiv_2601_08453.tendsto_betaSumMoment_asym_ratio`.
- Section 3.2 & Section 3.3 recap, eq. (11) (lines 165, 194–201):
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_asym`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_pow_div_factorial`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_ge_asym`,
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_asym_ratio`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_08453

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal Nat Topology Convolution

/-- Polynomial Beta integral (`\label{intbeta}`, line 400): for $a, b \in \mathbb{N}$ and
$x \in \mathbb{R}$,
$$\int_0^x (x - t)^a t^b \, dt = \frac{a! b!}{(a + b + 1)!} x^{a + b + 1}.$$ -/
theorem integral_sub_pow_mul_pow (a b : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (x - t) ^ a * t ^ b =
      ((a ! : ℝ) * (b ! : ℝ)) / (((a + b + 1)! : ℝ)) * x ^ (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero b), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have hb_ne : (b ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1_ne : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    field_simp [hb_ne, hb1_ne]
    push_cast
    ring
  | succ a ih =>
    let u : ℝ → ℝ := fun t ↦ (x - t) ^ (a + 1)
    let u' : ℝ → ℝ := fun t ↦ -(((a + 1 : ℕ) : ℝ) * (x - t) ^ a)
    let v : ℝ → ℝ := fun t ↦ t ^ (b + 1) / ((b + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ b
    have hb1_ne : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    have hu : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt u (u' t) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      have hpow := hsub.pow (a + 1)
      convert hpow using 1
      dsimp [u']
      ring
    have hv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt v (v' t) t := by
      intro t _
      have hpow : HasDerivAt v (↑(b + 1) * t ^ (b + 1 - 1) * 1 / ↑(b + 1)) t :=
        ((hasDerivAt_id t).pow (b + 1)).div_const ((b + 1 : ℕ) : ℝ)
      convert hpow using 1
      dsimp [v']
      simp only [mul_one]
      exact (mul_div_cancel_left₀ _ hb1_ne).symm
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
    have hbdry : u x * v x - u 0 * v 0 = 0 := by
      dsimp [u, v]
      rw [sub_self, zero_pow (Nat.succ_ne_zero a), zero_mul,
        zero_pow (Nat.succ_ne_zero b), zero_div, mul_zero, sub_self]
    have hrew : ∫ t in (0 : ℝ)..x, u' t * v t =
        -(((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..x, (x - t) ^ a * t ^ (b + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [u', v]
      field_simp [hb1_ne]
    rw [hibp, hbdry, zero_sub, hrew, ih (b + 1)]
    have hfact_a : ((a + 1)! : ℝ) = ((a + 1 : ℕ) : ℝ) * (a ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfact_b : ((b + 1)! : ℝ) = ((b + 1 : ℕ) : ℝ) * (b ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hidx : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [hidx, hfact_a, hfact_b]
    have hden_ne : (((a + 1 + b + 1)! : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hb1_ne, hden_ne]

/-- The reflected density $h_r(x) = r x^{r - 1} \mathbf{1}_{[0, 1]}(x)$ of $1 - X$ for
$X \sim \mathrm{Beta}(1, r)$ (`\label{hbeta}`, line 405). -/
noncomputable def betaReflDensity (r : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then (r : ℝ) * x ^ (r - 1) else 0

/-- Definitional unfolding of `betaReflDensity`. -/
theorem betaReflDensity_def (r : ℕ) (x : ℝ) :
    betaReflDensity r x = if x ∈ Icc (0 : ℝ) 1 then (r : ℝ) * x ^ (r - 1) else 0 :=
  rfl

/-- `betaReflDensity r` is everywhere nonnegative. -/
theorem betaReflDensity_nonneg (r : ℕ) (x : ℝ) : 0 ≤ betaReflDensity r x := by
  rw [betaReflDensity_def]
  split_ifs with hx
  · have hx0 : 0 ≤ x := hx.1
    positivity
  · exact le_rfl

/-- `betaReflDensity r` is Borel measurable. -/
@[fun_prop]
theorem measurable_betaReflDensity (r : ℕ) : Measurable (betaReflDensity r) :=
  Measurable.ite measurableSet_Icc (by fun_prop) (by fun_prop)

/-- Reflection identity $g_r(x) = h_r(1 - x)$ between `betaOneDensity` and `betaReflDensity`. -/
theorem betaOneDensity_eq_betaReflDensity_one_sub (r : ℕ) (x : ℝ) :
    betaOneDensity r x = betaReflDensity r (1 - x) := by
  rw [betaOneDensity_def, betaReflDensity_def]
  have hmem : x ∈ Icc (0 : ℝ) 1 ↔ 1 - x ∈ Icc (0 : ℝ) 1 := by
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [ite_eq_left hx, ite_eq_left (hmem.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h ↦ hx (hmem.mpr h))]

/-- For `r ≥ 1`, `betaReflDensity r` agrees a.e. with `ProbabilityTheory.betaPDFReal r 1`. -/
theorem betaReflDensity_ae_eq_betaPDFReal {r : ℕ} (hr : 1 ≤ r) :
    betaReflDensity r =ᵐ[volume] betaPDFReal r 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hbeta : beta (r : ℝ) 1 = 1 / (r : ℝ) := by
    rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hr_pos.ne']
    field_simp [(Real.Gamma_pos_of_pos hr_pos).ne', hr_pos.ne']
  have hsub : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with x hx0 hx1
  rw [betaReflDensity_def, betaPDFReal]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    rw [ite_eq_left hxIcc, ite_eq_left ⟨hx.1, hx.2⟩, hbeta, one_div_one_div, sub_self,
      Real.rpow_zero, mul_one, hsub, Real.rpow_natCast]
  · have hxNotIcc : x ∉ Icc (0 : ℝ) 1 := by
      rintro ⟨h0, h1'⟩
      exact hx ⟨lt_of_le_of_ne h0 hx0.symm, lt_of_le_of_ne h1' hx1⟩
    have hxNotAnd : ¬ (0 < x ∧ x < 1) := fun h ↦ hx h
    rw [ite_eq_right hxNotIcc, ite_eq_right hxNotAnd]

/-- For `r ≥ 1`, the measure with Lebesgue density `betaReflDensity r` equals Mathlib's
canonical Beta measure `ProbabilityTheory.betaMeasure r 1`. -/
theorem withDensity_betaReflDensity_eq_betaMeasure {r : ℕ} (hr : 1 ≤ r) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (betaReflDensity r x)) = betaMeasure r 1 := by
  rw [betaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [betaReflDensity_ae_eq_betaPDFReal hr] with x hx
  rw [hx, betaPDF]

/-- The $m$-fold convolution density $h_r^{*m}$ of `betaReflDensity r`. -/
noncomputable def betaReflConvDensity (r : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => betaReflDensity r
  | m + 2 =>
    MeasureTheory.convolution (betaReflDensity r) (betaReflConvDensity r (m + 1))
      (ContinuousLinearMap.mul ℝ ℝ) volume

/-- The $m$-fold convolution density $g_r^{*m}$ of `betaOneDensity r`. -/
noncomputable def betaOneConvDensity (r : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => betaOneDensity r
  | m + 2 =>
    MeasureTheory.convolution (betaOneDensity r) (betaOneConvDensity r (m + 1))
      (ContinuousLinearMap.mul ℝ ℝ) volume

private lemma measurable_convolution_real {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  have hprod : Measurable (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  have hfun :
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume =
        fun x : ℝ ↦ ∫ t : ℝ, f t * g (x - t) := by
    ext x
    rw [MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
  rw [hfun]
  exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- `betaReflConvDensity r m` is Borel measurable for every $m \in \mathbb{N}$. -/
@[fun_prop]
theorem measurable_betaReflConvDensity (r m : ℕ) : Measurable (betaReflConvDensity r m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    cases m with
    | zero => exact measurable_betaReflDensity r
    | succ m => exact measurable_convolution_real (measurable_betaReflDensity r) ih

/-- `betaOneConvDensity r m` is Borel measurable for every $m \in \mathbb{N}$. -/
@[fun_prop]
theorem measurable_betaOneConvDensity (r m : ℕ) : Measurable (betaOneConvDensity r m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    cases m with
    | zero => exact measurable_betaOneDensity r
    | succ m => exact measurable_convolution_real (measurable_betaOneDensity r) ih

/-- `betaReflConvDensity r m` is everywhere nonnegative. -/
theorem betaReflConvDensity_nonneg (r m : ℕ) (x : ℝ) : 0 ≤ betaReflConvDensity r m x := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact betaReflDensity_nonneg r x
    | succ m =>
      rw [betaReflConvDensity, MeasureTheory.convolution_def]
      simp only [ContinuousLinearMap.mul_apply']
      exact integral_nonneg fun t ↦ mul_nonneg (betaReflDensity_nonneg r t) (ih (x - t))

/-- `betaOneConvDensity r m` is everywhere nonnegative. -/
theorem betaOneConvDensity_nonneg (r m : ℕ) (x : ℝ) : 0 ≤ betaOneConvDensity r m x := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact betaOneDensity_nonneg r x
    | succ m =>
      rw [betaOneConvDensity, MeasureTheory.convolution_def]
      simp only [ContinuousLinearMap.mul_apply']
      exact integral_nonneg fun t ↦ mul_nonneg (betaOneDensity_nonneg r t) (ih (x - t))

/-- Reflection identity $g_r^{*m}(x) = h_r^{*m}(m - x)$ (`\label{cor:tail}`, line 466). -/
theorem betaOneConvDensity_eq_betaReflConvDensity_sub {r m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    betaOneConvDensity r m x = betaReflConvDensity r m ((m : ℝ) - x) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k generalizing x with
  | zero =>
    simpa [betaOneConvDensity, betaReflConvDensity] using
      betaOneDensity_eq_betaReflDensity_one_sub r x
  | succ k ih =>
    rw [betaOneConvDensity, betaReflConvDensity, MeasureTheory.convolution_def,
      MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have hrew :
        (fun t : ℝ ↦ betaOneDensity r t * betaOneConvDensity r (k + 1) (x - t)) =
          fun t : ℝ ↦
            betaReflDensity r (1 - t) *
              betaReflConvDensity r (k + 1) (((k + 2 : ℕ) : ℝ) - x - (1 - t)) := by
      ext t
      rw [betaOneDensity_eq_betaReflDensity_one_sub, ih (x - t) (Nat.succ_pos k)]
      congr 2
      push_cast
      ring
    rw [hrew]
    exact integral_sub_left_eq_self
      (fun u : ℝ ↦
        betaReflDensity r u *
          betaReflConvDensity r (k + 1) (((k + 2 : ℕ) : ℝ) - x - u)) volume (1 : ℝ)

private lemma betaReflDensity_le_r (r : ℕ) (x : ℝ) : betaReflDensity r x ≤ (r : ℝ) := by
  rw [betaReflDensity_def]
  split_ifs with hx
  · have hx0 : 0 ≤ x := hx.1
    calc
      (r : ℝ) * x ^ (r - 1) ≤ (r : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx.2) (by positivity)
      _ = (r : ℝ) := mul_one _
  · positivity

private lemma betaOneDensity_le_r (r : ℕ) (x : ℝ) : betaOneDensity r x ≤ (r : ℝ) := by
  rw [betaOneDensity_eq_betaReflDensity_one_sub]
  exact betaReflDensity_le_r r (1 - x)

/-- For $r, m \ge 1$, the measure with Lebesgue density `betaOneConvDensity r m` equals the
$m$-fold convolution power of `betaMeasure 1 r`. -/
theorem withDensity_betaOneConvDensity_eq_convolutionPower {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (betaOneConvDensity r m x)) =
      (betaMeasure 1 r).convolutionPower m := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero =>
    rw [Measure.convolutionPower_one]
    exact withDensity_betaOneDensity_eq_betaMeasure hr
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have : IsProbabilityMeasure ((betaMeasure 1 r).convolutionPower (k + 1)) := inferInstance
    have hint_conv : Integrable (betaOneConvDensity r (k + 1)) volume :=
      TauCeti.Probability.integrable_of_eq_withDensity (ih hk1).symm
        (measurable_betaOneConvDensity r (k + 1)).aemeasurable
        (ae_of_all _ (betaOneConvDensity_nonneg r (k + 1)))
    have hexists : ∀ x : ℝ,
        ConvolutionExistsAt (betaOneDensity r) (betaOneConvDensity r (k + 1)) x
          (ContinuousLinearMap.mul ℝ ℝ) volume :=
      MeasureTheory.convolutionExists_of_ae_norm_le_of_integrable
        (ContinuousLinearMap.mul ℝ ℝ)
        (measurable_betaOneDensity r).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (betaOneDensity_nonneg r t)]
          exact betaOneDensity_le_r r t)
        hint_conv
    have hstep :
        volume.withDensity (fun x ↦ ENNReal.ofReal (betaOneConvDensity r (k + 2) x)) =
          (betaMeasure 1 r) ∗ ((betaMeasure 1 r).convolutionPower (k + 1)) := by
      have hconv_dens := MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
        (measurable_betaOneDensity r) (measurable_betaOneConvDensity r (k + 1))
        (betaOneDensity_nonneg r) (betaOneConvDensity_nonneg r (k + 1))
        (ae_of_all _ hexists)
      rw [withDensity_betaOneDensity_eq_betaMeasure hr, ih hk1] at hconv_dens
      exact hconv_dens.symm
    rw [hstep, Measure.conv_comm, ← Measure.convolutionPower_succ]

/-- `betaReflConvDensity r m` vanishes on $(-\infty, 0)$ for $m \ge 1$. -/
theorem betaReflConvDensity_eq_zero_of_lt_zero {r m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x < 0) :
    betaReflConvDensity r m x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k generalizing x with
  | zero =>
    rw [betaReflConvDensity, betaReflDensity_def, ite_eq_right]
    rintro ⟨h0, _⟩
    linarith
  | succ k ih =>
    rw [betaReflConvDensity, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rcases lt_or_ge t 0 with ht | ht
    · have h0 : betaReflDensity r t = 0 := by
        rw [betaReflDensity_def, ite_eq_right]
        rintro ⟨h0, _⟩
        linarith
      rw [h0, zero_mul]
      rfl
    · rw [ih (by linarith : x - t < 0) (Nat.succ_pos k), mul_zero]
      rfl

/-- `betaReflConvDensity r m` vanishes on $(m, +\infty)$ for $m \ge 1$. -/
theorem betaReflConvDensity_eq_zero_of_gt {r m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : (m : ℝ) < x) :
    betaReflConvDensity r m x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k generalizing x with
  | zero =>
    rw [betaReflConvDensity, betaReflDensity_def, ite_eq_right]
    rintro ⟨_, h1⟩
    simp only [Nat.zero_add, Nat.cast_one] at hx
    linarith
  | succ k ih =>
    rw [betaReflConvDensity, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rcases lt_or_ge 1 t with ht | ht
    · have h0 : betaReflDensity r t = 0 := by
        rw [betaReflDensity_def, ite_eq_right]
        rintro ⟨_, h1⟩
        linarith
      rw [h0, zero_mul]
      rfl
    · have hgt : ((k + 1 : ℕ) : ℝ) < x - t := by
        push_cast at hx ⊢
        linarith
      rw [ih (Nat.succ_pos k) hgt, mul_zero]
      rfl

private lemma betaReflConvDensity_succ_eq_intervalIntegral {r m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx0 : 0 ≤ x) :
    betaReflConvDensity r (m + 1) x =
      ∫ t in (0 : ℝ)..x, betaReflDensity r t * betaReflConvDensity r m (x - t) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [betaReflConvDensity, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [intervalIntegral.integral_of_le hx0, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero (μ := volume) (s := Ioo (0 : ℝ) x) ?_).symm
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne x] with t ht0 htx htNot
  simp only [Set.mem_Ioo, not_and_or, not_lt] at htNot
  rcases htNot with ht_le | hx_le
  · have ht_lt : t < 0 := lt_of_le_of_ne ht_le ht0
    have h0 : betaReflDensity r t = 0 := by
      rw [betaReflDensity_def, ite_eq_right]
      rintro ⟨h0, _⟩
      linarith
    rw [h0, zero_mul]
  · have hx_lt : x - t < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hx_le htx.symm)
    rw [betaReflConvDensity_eq_zero_of_lt_zero (Nat.succ_pos k) hx_lt, mul_zero]

/-- **Lemma `\label{lem:h}` (eq. (24), line 415)**: for $r, m \in \mathbb{N}_{>0}$ and
$x \in [0, 1]$,
$$h_r^{*m}(x) = \frac{(r!)^m}{(m r - 1)!} x^{m r - 1}.$$ -/
theorem betaReflConvDensity_eq_on_unit {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    betaReflConvDensity r m x =
      ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) * x ^ (m * r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k generalizing x with
  | zero =>
    rw [betaReflConvDensity, betaReflDensity_def, ite_eq_left ⟨hx0, hx1⟩]
    simp only [Nat.zero_add, one_mul, pow_one]
    have hfact : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
      rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hr), Nat.cast_mul]
    have hden_ne : ((r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfact]
    field_simp [hden_ne]
  | succ k ih =>
    rw [betaReflConvDensity_succ_eq_intervalIntegral (Nat.succ_pos k) hx0]
    have hcongr :
        ∫ t in (0 : ℝ)..x, betaReflDensity r t * betaReflConvDensity r (k + 1) (x - t) =
          ∫ t in (0 : ℝ)..x,
            ((r : ℝ) * ((r ! : ℝ) ^ (k + 1) / (((k + 1) * r - 1)! : ℝ))) *
              ((x - t) ^ ((k + 1) * r - 1) * t ^ (r - 1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx0] at ht
      have ht_unit : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx1⟩
      have hxt0 : 0 ≤ x - t := sub_nonneg.mpr ht.2
      have hxt1 : x - t ≤ 1 := by linarith [ht.1]
      rw [betaReflDensity_def, ite_eq_left ht_unit, ih hxt0 hxt1 (Nat.succ_pos k)]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_sub_pow_mul_pow ((k + 1) * r - 1) (r - 1) x]
    have hmul_eq : (k + 2) * r = (k + 1) * r + r := by ring
    have hidx : (k + 1) * r - 1 + (r - 1) + 1 = (k + 2) * r - 1 := by
      have : 1 ≤ (k + 1) * r := Nat.mul_pos (Nat.succ_pos k) hr
      omega
    have hfact_r : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
      rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hr), Nat.cast_mul]
    have hd1 : (((k + 1) * r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : (((k + 2) * r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hidx, pow_succ (r ! : ℝ) (k + 1), hfact_r]
    field_simp [hd1, hd2]

/-- **Lemma `\label{lem:h}` (eq. (25), line 416)**: for $r, m \in \mathbb{N}_{>0}$ and
$x \in \mathbb{R}_{\ge 0}$,
$$h_r^{*m}(x) \le \frac{(r!)^m}{(m r - 1)!} x^{m r - 1}.$$ -/
theorem betaReflConvDensity_le_on_nonneg {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {x : ℝ} (hx0 : 0 ≤ x) :
    betaReflConvDensity r m x ≤
      ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) * x ^ (m * r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k generalizing x with
  | zero =>
    rw [betaReflConvDensity, betaReflDensity_def]
    simp only [Nat.zero_add, one_mul, pow_one]
    have hfact : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
      rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hr), Nat.cast_mul]
    have hden_ne : ((r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrhs : ((r ! : ℝ) / ((r - 1)! : ℝ)) * x ^ (r - 1) = (r : ℝ) * x ^ (r - 1) := by
      rw [hfact]
      field_simp [hden_ne]
    rw [hrhs]
    split_ifs
    · exact le_rfl
    · positivity
  | succ k ih =>
    rw [betaReflConvDensity_succ_eq_intervalIntegral (Nat.succ_pos k) hx0]
    have hint_lhs :
        IntervalIntegrable
          (fun t : ℝ ↦ betaReflDensity r t * betaReflConvDensity r (k + 1) (x - t))
          volume 0 x := by
      have haesm :
          AEStronglyMeasurable
            (fun t : ℝ ↦ betaReflDensity r t * betaReflConvDensity r (k + 1) (x - t))
            (volume.restrict (uIoc 0 x)) :=
        ((measurable_betaReflDensity r).mul
          ((measurable_betaReflConvDensity r (k + 1)).comp
            (measurable_const.sub measurable_id))).aestronglyMeasurable
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) x)) := ⟨by simp⟩
      rw [intervalIntegrable_iff]
      refine Integrable.of_bound haesm
        ((r : ℝ) * (((r ! : ℝ) ^ (k + 1) / (((k + 1) * r - 1)! : ℝ)) * x ^ ((k + 1) * r - 1)))
        (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (betaReflDensity_nonneg r s)
        (betaReflConvDensity_nonneg r (k + 1) (x - s)))]
      rcases lt_or_ge s 0 with hs0 | hs0
      · have h0 : betaReflDensity r s = 0 := by
          rw [betaReflDensity_def, ite_eq_right]
          rintro ⟨h0, _⟩
          linarith
        rw [h0, zero_mul]
        positivity
      · rcases lt_or_ge x s with hxs | hsx
        · rw [betaReflConvDensity_eq_zero_of_lt_zero (Nat.succ_pos k) (sub_lt_zero.mpr hxs),
            mul_zero]
          positivity
        · have hs_le : betaReflConvDensity r (k + 1) (x - s) ≤
              ((r ! : ℝ) ^ (k + 1) / (((k + 1) * r - 1)! : ℝ)) * x ^ ((k + 1) * r - 1) := by
            refine (ih (sub_nonneg.mpr hsx) (Nat.succ_pos k)).trans ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sub_nonneg.mpr hsx) (by linarith) _) (by positivity)
          exact mul_le_mul (betaReflDensity_le_r r s) hs_le
            (betaReflConvDensity_nonneg r (k + 1) (x - s)) (by positivity)
    have hmono :
        ∫ t in (0 : ℝ)..x, betaReflDensity r t * betaReflConvDensity r (k + 1) (x - t) ≤
          ∫ t in (0 : ℝ)..x,
            ((r : ℝ) * ((r ! : ℝ) ^ (k + 1) / (((k + 1) * r - 1)! : ℝ))) *
              ((x - t) ^ ((k + 1) * r - 1) * t ^ (r - 1)) := by
      refine intervalIntegral.integral_mono_on hx0 hint_lhs
        (Continuous.intervalIntegrable (by fun_prop) 0 x) fun t ht ↦ ?_
      have hhr : betaReflDensity r t ≤ (r : ℝ) * t ^ (r - 1) := by
        rw [betaReflDensity_def]
        split_ifs
        · exact le_rfl
        · have ht0 : 0 ≤ t := ht.1
          positivity
      have hconv_le := ih (sub_nonneg.mpr ht.2) (Nat.succ_pos k)
      calc
        betaReflDensity r t * betaReflConvDensity r (k + 1) (x - t)
          ≤ ((r : ℝ) * t ^ (r - 1)) *
              (((r ! : ℝ) ^ (k + 1) / (((k + 1) * r - 1)! : ℝ)) *
                (x - t) ^ ((k + 1) * r - 1)) :=
            mul_le_mul hhr hconv_le (betaReflConvDensity_nonneg r (k + 1) (x - t))
              (by have ht0 : 0 ≤ t := ht.1; positivity)
        _ = ((r : ℝ) * ((r ! : ℝ) ^ (k + 1) / (((k + 1) * r - 1)! : ℝ))) *
              ((x - t) ^ ((k + 1) * r - 1) * t ^ (r - 1)) := by ring
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      integral_sub_pow_mul_pow ((k + 1) * r - 1) (r - 1) x]
    have hmul_eq : (k + 2) * r = (k + 1) * r + r := by ring
    have hidx : (k + 1) * r - 1 + (r - 1) + 1 = (k + 2) * r - 1 := by
      have : 1 ≤ (k + 1) * r := Nat.mul_pos (Nat.succ_pos k) hr
      omega
    have hfact_r : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
      rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hr), Nat.cast_mul]
    have hd1 : (((k + 1) * r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : (((k + 2) * r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hidx, pow_succ (r ! : ℝ) (k + 1), hfact_r]
    field_simp [hd1, hd2]

/-- **Corollary `\label{cor:tail}` (part 1, eq. (148) / line 452)**: for $r, m \in \mathbb{N}_{>0}$
and $x \in [0, m]$,
$$g_r^{*m}(x) \le \frac{(r!)^m}{(m r - 1)!} (m - x)^{m r - 1}.$$ -/
theorem betaOneConvDensity_le {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {x : ℝ} (hx : x ≤ (m : ℝ)) :
    betaOneConvDensity r m x ≤
      ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) * ((m : ℝ) - x) ^ (m * r - 1) := by
  rw [betaOneConvDensity_eq_betaReflConvDensity_sub hm]
  exact betaReflConvDensity_le_on_nonneg hr hm (sub_nonneg.mpr hx)

/-- **Corollary `\label{cor:tail}` (part 2, line 454)**: for $r, m \in \mathbb{N}_{>0}$ and
$x \in [m - 1, m]$,
$$g_r^{*m}(x) = \frac{(r!)^m}{(m r - 1)!} (m - x)^{m r - 1}.$$ -/
theorem betaOneConvDensity_eq_on_tail {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {x : ℝ} (hx0 : (m : ℝ) - 1 ≤ x) (hx1 : x ≤ (m : ℝ)) :
    betaOneConvDensity r m x =
      ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) * ((m : ℝ) - x) ^ (m * r - 1) := by
  rw [betaOneConvDensity_eq_betaReflConvDensity_sub hm]
  exact betaReflConvDensity_eq_on_unit hr hm (sub_nonneg.mpr hx1) (by linarith)

/-- Irwin--Hall tail density specialization ($r = 1$, line 471 of `HAL_article.tex`): for
$m \in \mathbb{N}_{>0}$ and $x \in [m - 1, m]$,
$$g_1^{*m}(x) = \frac{(m - x)^{m - 1}}{(m - 1)!}.$$ -/
theorem betaOneConvDensity_one_eq_on_tail {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx0 : (m : ℝ) - 1 ≤ x) (hx1 : x ≤ (m : ℝ)) :
    betaOneConvDensity 1 m x = ((m : ℝ) - x) ^ (m - 1) / ((m - 1)! : ℝ) := by
  have h := betaOneConvDensity_eq_on_tail (r := 1) (m := m) le_rfl hm hx0 hx1
  simpa only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one, one_div,
    inv_mul_eq_div] using h

/-- `betaOneConvDensity r m` vanishes on $(-\infty, 0)$ for $m \ge 1$. -/
theorem betaOneConvDensity_eq_zero_of_lt_zero {r m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x < 0) :
    betaOneConvDensity r m x = 0 := by
  rw [betaOneConvDensity_eq_betaReflConvDensity_sub hm]
  exact betaReflConvDensity_eq_zero_of_gt hm (by linarith)

/-- `betaOneConvDensity r m` vanishes on $(m, +\infty)$ for $m \ge 1$. -/
theorem betaOneConvDensity_eq_zero_of_gt {r m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : (m : ℝ) < x) :
    betaOneConvDensity r m x = 0 := by
  rw [betaOneConvDensity_eq_betaReflConvDensity_sub hm]
  exact betaReflConvDensity_eq_zero_of_lt_zero hm (sub_lt_zero.mpr hx)

private lemma betaSumMoment_eq_intervalIntegral {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    betaSumMoment r k m = ∫ x in (0 : ℝ)..(m : ℝ), x ^ k * betaOneConvDensity r m x := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [betaSumMoment_def, ← withDensity_betaOneConvDensity_eq_convolutionPower hr hm,
    integral_withDensity_eq_integral_toReal_smul₀ (μ := volume)
      (measurable_betaOneConvDensity r m).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (∫ x : ℝ, (ENNReal.ofReal (betaOneConvDensity r m x)).toReal • x ^ k) =
      ∫ x : ℝ, x ^ k * betaOneConvDensity r m x := by
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (betaOneConvDensity_nonneg r m x), smul_eq_mul, mul_comm]
  rw [hcongr]
  rw [intervalIntegral.integral_of_le hm0, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero (μ := volume)
    (s := Ioo (0 : ℝ) (m : ℝ)) ?_).symm
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne (m : ℝ)] with
    x hx0 hxm hxNot
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hxNot
  rcases hxNot with hx_le | hm_le
  · rw [betaOneConvDensity_eq_zero_of_lt_zero hm (lt_of_le_of_ne hx_le hx0), mul_zero]
  · rw [betaOneConvDensity_eq_zero_of_gt hm (lt_of_le_of_ne hm_le hxm.symm), mul_zero]

private lemma integrable_pow_mul_betaOneConvDensity {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Integrable (fun x : ℝ ↦ x ^ k * betaOneConvDensity r m x) volume := by
  have : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have hint_g : Integrable (betaOneConvDensity r m) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (withDensity_betaOneConvDensity_eq_convolutionPower hr hm).symm
      (measurable_betaOneConvDensity r m).aemeasurable
      (ae_of_all _ (betaOneConvDensity_nonneg r m))
  refine (hint_g.const_mul ((m : ℝ) ^ k)).mono'
    ((by fun_prop : Measurable (fun x : ℝ ↦ x ^ k)).mul
      (measurable_betaOneConvDensity r m)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [betaOneConvDensity_eq_zero_of_lt_zero hm hx0, mul_zero, norm_zero]
    positivity
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 k) (betaOneConvDensity_nonneg r m x))]
    rcases lt_or_ge (m : ℝ) x with hxm | hxm
    · rw [betaOneConvDensity_eq_zero_of_gt hm hxm, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxm k)
        (betaOneConvDensity_nonneg r m x)

/-- **Proposition `\label{prop:asym}` (Upper Tail Integral Bound, line 157)**: for
$r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\mathcal{M}_r(k, m) \le \frac{(r!)^m}{(m r - 1)!} \int_0^m x^k (m - x)^{m r - 1} \, dx.$$ -/
theorem betaSumMoment_le_tail_integral {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    betaSumMoment r k m ≤
      ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) *
        ∫ x in (0 : ℝ)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (m * r - 1) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [betaSumMoment_eq_intervalIntegral hr hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hm0
    (integrable_pow_mul_betaOneConvDensity (k := k) hr hm).intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) 0 (m : ℝ)) fun x ht ↦ ?_
  calc
    x ^ k * betaOneConvDensity r m x
      ≤ x ^ k * (((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) * ((m : ℝ) - x) ^ (m * r - 1)) :=
        mul_le_mul_of_nonneg_left (betaOneConvDensity_le hr hm ht.2) (pow_nonneg ht.1 k)
    _ = ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) * (x ^ k * ((m : ℝ) - x) ^ (m * r - 1)) := by
        ring

/-- **Proposition `\label{prop:asym}` (Full Tail Integral Evaluation, eq. (157))**: for
$r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\frac{(r!)^m}{(m r - 1)!} \int_0^m x^k (m - x)^{m r - 1} \, dx =
\frac{k! (r!)^m m^{k + r m}}{(k + m r)!}.$$ -/
theorem tail_integral_full_eq {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) *
        ∫ x in (0 : ℝ)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (m * r - 1) =
      ((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + r * m)) / (((k + m * r)! : ℝ)) := by
  have hcongr :
      ∫ x in (0 : ℝ)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (m * r - 1) =
        ∫ x in (0 : ℝ)..(m : ℝ), ((m : ℝ) - x) ^ (m * r - 1) * x ^ k :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hcongr, integral_sub_pow_mul_pow (m * r - 1) k (m : ℝ)]
  have hmr1 : 1 ≤ m * r := Nat.mul_pos hm hr
  have hidx1 : m * r - 1 + k + 1 = k + m * r := by omega
  have hidx2 : m * r - 1 + k + 1 = k + r * m := by
    rw [mul_comm r m]
    exact hidx1
  have hd1 : (((m * r - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : (((k + m * r)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hidx2, ← hidx2, hidx1]
  field_simp [hd1, hd2]

/-- **Proposition `\label{prop:asym}` (Upper Bound, eq. (157))**: for $r, m \in \mathbb{N}_{>0}$
and $k \in \mathbb{N}$,
$$\mathcal{M}_r(k, m) \le \frac{k! (r!)^m m^{k + r m}}{(k + m r)!}.$$ -/
theorem betaSumMoment_le_asym {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    betaSumMoment r k m ≤
      ((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + r * m)) / (((k + m * r)! : ℝ)) :=
  (betaSumMoment_le_tail_integral hr hm).trans_eq (tail_integral_full_eq hr hm)

/-- **Proposition `\label{prop:asym}` (Tail Integral Lower Bound, line 159)**: for
$r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\mathcal{M}_r(k, m) \ge \frac{(r!)^m}{(m r - 1)!} \int_{m - 1}^m x^k (m - x)^{m r - 1} \, dx.$$ -/
theorem betaSumMoment_ge_tail_integral {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) *
        ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (m * r - 1) ≤
      betaSumMoment r k m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hint1 := (integrable_pow_mul_betaOneConvDensity (k := k) hr hm).intervalIntegrable
    (a := (0 : ℝ)) (b := (m : ℝ) - 1)
  have hint2 := (integrable_pow_mul_betaOneConvDensity (k := k) hr hm).intervalIntegrable
    (a := (m : ℝ) - 1) (b := (m : ℝ))
  rw [betaSumMoment_eq_intervalIntegral hr hm,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..((m : ℝ) - 1), x ^ k * betaOneConvDensity r m x :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
      mul_nonneg (pow_nonneg hx.1 k) (betaOneConvDensity_nonneg r m x)
  have htail :
      ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ k * betaOneConvDensity r m x =
        ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) *
          ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (m * r - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [betaOneConvDensity_eq_on_tail hr hm hx.1 hx.2]
    ring
  linarith

/-- **Proposition `\label{prop:asym}` (Tail Sub-interval Integral Evaluation, eq. (160))**: for
$r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\frac{(r!)^m}{(m r - 1)!} \int_{m - 1}^m x^k (m - x)^{m r - 1} \, dx =
\frac{k! (r!)^m m^{k + m r}}{(k + m r)!}
\left(1 - \frac{(m - 1)^k}{m^{k + m r}}
\sum_{i = 1}^{m r} \binom{k + m r}{k + i} (m - 1)^i\right).$$ -/
theorem tail_integral_sub_eq {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((r ! : ℝ) ^ m / ((m * r - 1)! : ℝ)) *
        ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (m * r - 1) =
      (((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + m * r)) / (((k + m * r)! : ℝ))) *
        (1 - (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + m * r)) *
          ∑ i ∈ Finset.Icc 1 (m * r),
            ((Nat.choose (k + m * r) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  set d := m * r
  have hd1 : 1 ≤ d := Nat.mul_pos hm hr
  have hsplit :
      ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (d - 1) =
        (∫ x in (0 : ℝ)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (d - 1)) -
          (∫ x in (0 : ℝ)..((m : ℝ) - 1), x ^ k * ((m : ℝ) - x) ^ (d - 1)) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := fun x : ℝ ↦ x ^ k * ((m : ℝ) - x) ^ (d - 1)) (μ := volume)
      (a := (0 : ℝ)) (b := (m : ℝ) - 1) (c := (m : ℝ))
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 ((m : ℝ) - 1))
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) ((m : ℝ) - 1) (m : ℝ))
    linarith
  have hfull :
      ∫ x in (0 : ℝ)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (d - 1) =
        (((d - 1)! : ℝ) * (k ! : ℝ)) / (((k + d)! : ℝ)) * (m : ℝ) ^ (k + d) := by
    have hcongr :
        ∫ x in (0 : ℝ)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (d - 1) =
          ∫ x in (0 : ℝ)..(m : ℝ), ((m : ℝ) - x) ^ (d - 1) * x ^ k :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcongr, integral_sub_pow_mul_pow (d - 1) k (m : ℝ)]
    have hidx : d - 1 + k + 1 = k + d := by omega
    rw [hidx]
  have hbinom :
      ∫ x in (0 : ℝ)..((m : ℝ) - 1), x ^ k * ((m : ℝ) - x) ^ (d - 1) =
        ∑ j ∈ range d,
          ((Nat.choose (d - 1) j : ℕ) : ℝ) *
            (((j ! : ℝ) * (k ! : ℝ)) / (((j + k + 1)! : ℝ)) * ((m : ℝ) - 1) ^ (j + k + 1)) := by
    have hexp :
        ∫ x in (0 : ℝ)..((m : ℝ) - 1), x ^ k * ((m : ℝ) - x) ^ (d - 1) =
          ∫ x in (0 : ℝ)..((m : ℝ) - 1),
            ∑ j ∈ range d,
              ((Nat.choose (d - 1) j : ℕ) : ℝ) * (((m : ℝ) - 1 - x) ^ j * x ^ k) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hsub : (m : ℝ) - x = ((m : ℝ) - 1 - x) + 1 := by ring
      rw [hsub, add_pow, show d - 1 + 1 = d by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_pow, mul_one]
      ring
    rw [hexp, intervalIntegral.integral_of_le (by linarith)]
    have hint_on : ∀ j ∈ range d,
        IntegrableOn
          (fun x : ℝ ↦ ((Nat.choose (d - 1) j : ℕ) : ℝ) * (((m : ℝ) - 1 - x) ^ j * x ^ k))
          (Ioc 0 ((m : ℝ) - 1)) volume := by
      intro j _
      have hc : Continuous
          (fun x : ℝ ↦ ((Nat.choose (d - 1) j : ℕ) : ℝ) * (((m : ℝ) - 1 - x) ^ j * x ^ k)) := by
        fun_prop
      exact (hc.integrableOn_Ioc : IntegrableOn _ (Ioc 0 ((m : ℝ) - 1)) volume)
    rw [integral_finsetSum _ hint_on]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      integral_sub_pow_mul_pow j k ((m : ℝ) - 1)]
  have hreindex :
      ((r ! : ℝ) ^ m / ((d - 1)! : ℝ)) *
          (∑ j ∈ range d,
            ((Nat.choose (d - 1) j : ℕ) : ℝ) *
              (((j ! : ℝ) * (k ! : ℝ)) / (((j + k + 1)! : ℝ)) * ((m : ℝ) - 1) ^ (j + k + 1))) =
        (((k ! : ℝ) * (r ! : ℝ) ^ m) / (((k + d)! : ℝ))) *
          (((m : ℝ) - 1) ^ k *
            ∑ i ∈ Finset.Icc 1 d,
              ((Nat.choose (k + d) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hmap : Finset.Icc 1 d = (range d).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        omega
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    simp only [Function.Embedding.coeFn_mk]
    have hch1 :
        ((Nat.choose (d - 1) j : ℕ) : ℝ) * ((j ! : ℝ) * ((d - 1 - j)! : ℝ)) =
          (((d - 1)! : ℝ)) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ d - 1)
    have hch2 :
        ((Nat.choose (k + d) (k + (j + 1)) : ℕ) : ℝ) *
            (((k + (j + 1))! : ℝ) * ((d - 1 - j)! : ℝ)) =
          (((k + d)! : ℝ)) := by
      have hsub_eq : k + d - (k + (j + 1)) = d - 1 - j := by omega
      rw [← mul_assoc, ← hsub_eq]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k + (j + 1) ≤ k + d)
    have hidx_eq : j + k + 1 = k + (j + 1) := by omega
    rw [hidx_eq]
    have hd_mr1 : (((d - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_kmr : (((k + d)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_jk1 : (((k + (j + 1))! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_j : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_rem : (((d - 1 - j)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch1' : ((Nat.choose (d - 1) j : ℕ) : ℝ) =
        (((d - 1)! : ℝ)) / ((j ! : ℝ) * ((d - 1 - j)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hd_j hd_rem)]
      exact hch1
    have hch2' : ((Nat.choose (k + d) (k + (j + 1)) : ℕ) : ℝ) =
        (((k + d)! : ℝ)) / (((k + (j + 1))! : ℝ) * ((d - 1 - j)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hd_jk1 hd_rem)]
      exact hch2
    rw [hch1', hch2', pow_add ((m : ℝ) - 1) k (j + 1)]
    field_simp [hd_mr1, hd_kmr, hd_jk1, hd_j, hd_rem]
  change ((r ! : ℝ) ^ m / ((d - 1)! : ℝ)) *
      ∫ x in ((m : ℝ) - 1)..(m : ℝ), x ^ k * ((m : ℝ) - x) ^ (d - 1) =
    (((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + d)) / (((k + d)! : ℝ))) *
      (1 - (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + d)) *
        ∑ i ∈ Finset.Icc 1 d, ((Nat.choose (k + d) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i)
  rw [hsplit, hfull, hbinom, mul_sub, hreindex]
  have hd_mr1 : (((d - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_kmr : (((k + d)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hd_mr1, hd_kmr, pow_ne_zero (k + d) hm_pos.ne']

/-- **Proposition `\label{prop:asym}` (Explicit Lower Bound, eq. (160))**: for
$r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$,
$$\mathcal{M}_r(k, m) \ge \frac{k! (r!)^m m^{k + m r}}{(k + m r)!}
\left(1 - \frac{(m - 1)^k}{m^{k + m r}}
\sum_{i = 1}^{m r} \binom{k + m r}{k + i} (m - 1)^i\right).$$ -/
theorem betaSumMoment_ge_asym {r k m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + m * r)) / (((k + m * r)! : ℝ))) *
        (1 - (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + m * r)) *
          ∑ i ∈ Finset.Icc 1 (m * r),
            ((Nat.choose (k + m * r) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i) ≤
      betaSumMoment r k m :=
  (betaSumMoment_ge_tail_integral hr hm).trans_eq' (tail_integral_sub_eq hr hm)

private lemma choose_le_choose_of_add_ge {k d a b : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (hdk : d ≤ k) :
    Nat.choose (k + d) a ≤ Nat.choose (k + d) b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hbc ih =>
    refine (ih (by omega : c ≤ d)).trans ?_
    have h1 : (Nat.choose (k + d) (c + 1)) * (c + 1) = (Nat.choose (k + d) c) * (k + d - c) := by
      simpa [Nat.succ_eq_add_one] using Nat.choose_succ_right_eq (k + d) c
    have h2 : c + 1 ≤ k + d - c := by omega
    nlinarith [Nat.choose_pos (by omega : c ≤ k + d), Nat.choose_pos (by omega : c + 1 ≤ k + d)]

private lemma choose_mul_factorial_le_pow_nat (n d : ℕ) :
    Nat.choose n d * d ! ≤ n ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : Nat.choose n (d + 1) * (d + 1) = Nat.choose n d * (n - d) :=
      Nat.choose_succ_right_eq n d
    calc
      Nat.choose n (d + 1) * (d + 1)!
        = (Nat.choose n (d + 1) * (d + 1)) * d ! := by
          rw [Nat.factorial_succ]
          ring
      _ = (Nat.choose n d * d !) * (n - d) := by
          rw [h1]
          ring
      _ ≤ n ^ d * n := Nat.mul_le_mul ih (Nat.sub_le n d)
      _ = n ^ (d + 1) := by rw [pow_succ]

/-- **Proposition `\label{prop:asym}` (Asymptotic Error Limit, line 162)**: for fixed
$r, m \in \mathbb{N}_{>0}$,
$$\lim_{k \to +\infty} \frac{(m - 1)^k}{m^{k + m r}}
\sum_{i = 1}^{m r} \binom{k + m r}{k + i} (m - 1)^i = 0.$$ -/
theorem tendsto_tail_error_zero {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Tendsto
      (fun k : ℕ ↦
        (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + m * r)) *
          ∑ i ∈ Finset.Icc 1 (m * r),
            ((Nat.choose (k + m * r) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i)
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [Nat.ne_of_gt hk]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    set d := m * r
    have hd_pos : 0 < d := Nat.mul_pos hm hr
    let q : ℝ := ((m : ℝ) - 1) / (m : ℝ)
    have hq_pos : 0 < q := div_pos hm1_pos hm_pos
    have hq_lt1 : q < 1 := by
      rw [div_lt_one hm_pos]
      linarith
    have hneg_log_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq_lt1)
    let C : ℝ :=
      (((1 + d : ℕ) : ℝ) ^ d) * ((d : ℝ) * ((m : ℝ) - 1) ^ d / ((d ! : ℝ) * (m : ℝ) ^ d))
    have hC_nonneg : 0 ≤ C := by positivity
    have hlim_base :
        Tendsto (fun k : ℕ ↦ C * ((k : ℝ) ^ (d : ℝ) * Real.exp (-(-Real.log q) * (k : ℝ))))
          atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_const_nhds (x := C)).mul
          ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (-Real.log q)
            hneg_log_pos).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hlim_base
    filter_upwards [eventually_gt_atTop d, eventually_ge_atTop 1] with k hkd hk1
    have hsum_le :
        ∑ i ∈ Finset.Icc 1 d, ((Nat.choose (k + d) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i ≤
          (d : ℝ) * (((k + d : ℝ) ^ d / (d ! : ℝ)) * ((m : ℝ) - 1) ^ d) := by
      calc
        ∑ i ∈ Finset.Icc 1 d, ((Nat.choose (k + d) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i
          ≤ ∑ _i ∈ Finset.Icc 1 d, (((k + d : ℝ) ^ d / (d ! : ℝ)) * ((m : ℝ) - 1) ^ d) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_mem := Finset.mem_Icc.mp hi
            have hch_symm : Nat.choose (k + d) (k + i) = Nat.choose (k + d) (d - i) := by
              rw [← Nat.choose_symm (by omega : k + i ≤ k + d)]
              congr 1
              omega
            have hch_le_choose : Nat.choose (k + d) (d - i) ≤ Nat.choose (k + d) d :=
              choose_le_choose_of_add_ge (by omega : d - i ≤ d) le_rfl (by omega : d ≤ k)
            have hch_bound :
                ((Nat.choose (k + d) (k + i) : ℕ) : ℝ) ≤ (k + d : ℝ) ^ d / (d ! : ℝ) := by
              have hnat :
                  ((Nat.choose (k + d) d : ℕ) : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d / (d ! : ℝ) := by
                rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))]
                exact_mod_cast choose_mul_factorial_le_pow_nat (k + d) d
              calc
                ((Nat.choose (k + d) (k + i) : ℕ) : ℝ)
                  ≤ ((Nat.choose (k + d) d : ℕ) : ℝ) := by
                    exact_mod_cast hch_symm ▸ hch_le_choose
                _ ≤ (k + d : ℝ) ^ d / (d ! : ℝ) := by
                    simpa only [Nat.cast_add] using hnat
            have hpow_le : ((m : ℝ) - 1) ^ i ≤ ((m : ℝ) - 1) ^ d :=
              pow_le_pow_right₀ hm1_ge1 hi_mem.2
            exact mul_le_mul hch_bound hpow_le (by positivity) (by positivity)
        _ = (d : ℝ) * (((k + d : ℝ) ^ d / (d ! : ℝ)) * ((m : ℝ) - 1) ^ d) := by
            simp [Nat.card_Icc]
    have hkd_pow : (k + d : ℝ) ^ d ≤ (((1 + d : ℕ) : ℝ) ^ d) * (k : ℝ) ^ (d : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have hlin : (k : ℝ) + (d : ℝ) ≤ ((1 + d : ℕ) : ℝ) * (k : ℝ) := by
        push_cast
        nlinarith
      calc
        (k + d : ℝ) ^ d ≤ (((1 + d : ℕ) : ℝ) * (k : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) hlin d
        _ = (((1 + d : ℕ) : ℝ) ^ d) * (k : ℝ) ^ (d : ℝ) := by
          rw [mul_pow, Real.rpow_natCast]
    have hq_pow :
        ((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + d) =
          Real.exp (-(-Real.log q) * (k : ℝ)) / (m : ℝ) ^ d := by
      have hexp : Real.exp (-(-Real.log q) * (k : ℝ)) = q ^ k := by
        rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq_pos]
      rw [hexp, pow_add (m : ℝ) k d]
      dsimp [q]
      rw [div_pow]
      field_simp [pow_ne_zero k hm_pos.ne', pow_ne_zero d hm_pos.ne']
    calc
      (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + d)) *
          ∑ i ∈ Finset.Icc 1 d,
            ((Nat.choose (k + d) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i
        ≤ (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + d)) *
            ((d : ℝ) * (((k + d : ℝ) ^ d / (d ! : ℝ)) * ((m : ℝ) - 1) ^ d)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Real.exp (-(-Real.log q) * (k : ℝ)) / (m : ℝ) ^ d) *
            ((d : ℝ) * (((k + d : ℝ) ^ d / (d ! : ℝ)) * ((m : ℝ) - 1) ^ d)) := by
          rw [hq_pow]
      _ ≤ (Real.exp (-(-Real.log q) * (k : ℝ)) / (m : ℝ) ^ d) *
            ((d : ℝ) * (((((1 + d : ℕ) : ℝ) ^ d) * (k : ℝ) ^ (d : ℝ) / (d ! : ℝ)) *
              ((m : ℝ) - 1) ^ d)) := by
          gcongr
      _ = C * ((k : ℝ) ^ (d : ℝ) * Real.exp (-(-Real.log q) * (k : ℝ))) := by
          dsimp [C]
          ring

/-- **Proposition `\label{prop:asym}` (Moment Asymptotic Equivalence, lines 162 & 165)**: for
fixed $r, m \in \mathbb{N}_{>0}$,
$$\mathcal{M}_r(k, m) \sim \frac{k! (r!)^m m^{k + m r}}{(k + m r)!} \quad (k \to +\infty).$$ -/
theorem tendsto_betaSumMoment_asym_ratio {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Tendsto
      (fun k : ℕ ↦
        betaSumMoment r k m /
          (((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + m * r)) / (((k + m * r)! : ℝ))))
      atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let err : ℕ → ℝ := fun k ↦
    (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + m * r)) *
      ∑ i ∈ Finset.Icc 1 (m * r),
        ((Nat.choose (k + m * r) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i
  have hlim_lb : Tendsto (fun k : ℕ ↦ 1 - err k) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_tail_error_zero hr hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lb tendsto_const_nhds
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
  · have hA_pos :
        0 < ((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + m * r)) / (((k + m * r)! : ℝ)) := by
      positivity
    rw [le_div_iff₀ hA_pos, mul_comm]
    exact betaSumMoment_ge_asym hr hm
  · have hA_pos :
        0 < ((k ! : ℝ) * (r ! : ℝ) ^ m * (m : ℝ) ^ (k + m * r)) / (((k + m * r)! : ℝ)) := by
      positivity
    rw [div_le_one hA_pos]
    simpa only [mul_comm r m] using betaSumMoment_le_asym hr hm

/-- Large-$p$ upper bound for $r$-associated Stirling numbers (eq. (11), line 198):
$$S_r(p, m) \le \frac{m^p}{m!}.$$ -/
theorem associatedStirlingSecond_le_asym
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : r * m ≤ p) :
    (Nat.stirlingSecondAssoc r p m : ℝ) ≤ (m : ℝ) ^ p / (m ! : ℝ) := by
  rw [associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr hp]
  have hpref_nonneg : 0 ≤ (p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ)) := by
    positivity
  refine (mul_le_mul_of_nonneg_left (betaSumMoment_le_asym hr hm) hpref_nonneg).trans_eq ?_
  have hexp : p - r * m + r * m = p := Nat.sub_add_cancel hp
  have hcomm : p - r * m + m * r = p := by
    rw [mul_comm m r]
    exact hexp
  have hd_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hd_r : (r ! : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hd_k : ((p - r * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_p : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [hexp, hcomm]
  field_simp [hd_m, hd_r, hd_k, hd_p]

/-- Unconditional form of `associatedStirlingSecond_le_asym` valid for all $p \in \mathbb{N}$
and $m, r \in \mathbb{N}_{>0}$ (`S_r(p, m) = 0` when $p < r m$). -/
theorem associatedStirlingSecond_le_pow_div_factorial
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (Nat.stirlingSecondAssoc r p m : ℝ) ≤ (m : ℝ) ^ p / (m ! : ℝ) := by
  rcases le_or_gt (r * m) p with hp | hp
  · exact associatedStirlingSecond_le_asym hm hr hp
  · rw [associatedStirlingSecond_eq_zero_of_lt_mul hr hp, Nat.cast_zero]
    positivity

/-- Large-$p$ lower bound for $r$-associated Stirling numbers (eq. (11), line 197):
$$S_r(p, m) \ge \frac{m^p}{m!} - \frac{(m - 1)^{p - r m}}{m!}
\sum_{i = 1}^{m r} \binom{p}{p - r m + i} (m - 1)^i.$$ -/
theorem associatedStirlingSecond_ge_asym
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : r * m ≤ p) :
    (m : ℝ) ^ p / (m ! : ℝ) -
        (((m : ℝ) - 1) ^ (p - r * m) / (m ! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 (m * r),
            ((Nat.choose p (p - r * m + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i ≤
      (Nat.stirlingSecondAssoc r p m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr hp]
  have hpref_nonneg : 0 ≤ (p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ)) := by
    positivity
  refine (mul_le_mul_of_nonneg_left (betaSumMoment_ge_asym hr hm) hpref_nonneg).trans_eq' ?_
  have hcomm : p - r * m + m * r = p := by
    rw [mul_comm m r]
    exact Nat.sub_add_cancel hp
  have hd_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hd_r : (r ! : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hd_k : ((p - r * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_p : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [hcomm]
  field_simp [hd_m, hd_r, hd_k, hd_p, pow_ne_zero p hm_pos.ne']

/-- **Asymptotic Equivalence for Associated Stirling Numbers (lines 165 & 201)**: for fixed
$m, r \in \mathbb{N}_{>0}$,
$$S_r(p, m) \sim \frac{m^p}{m!} \quad (p \to +\infty).$$ -/
theorem tendsto_associatedStirlingSecond_asym_ratio {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Tendsto (fun p : ℕ ↦ (Nat.stirlingSecondAssoc r p m : ℝ) / ((m : ℝ) ^ p / (m ! : ℝ)))
      atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let err : ℕ → ℝ := fun k ↦
    (((m : ℝ) - 1) ^ k / (m : ℝ) ^ (k + m * r)) *
      ∑ i ∈ Finset.Icc 1 (m * r),
        ((Nat.choose (k + m * r) (k + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i
  have hlim_lb : Tendsto (fun p : ℕ ↦ 1 - err (p - r * m)) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_tail_error_zero hr hm).comp (Filter.tendsto_sub_atTop_nat (r * m)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lb tendsto_const_nhds ?_
    (Eventually.of_forall fun p ↦ ?_)
  · filter_upwards [eventually_ge_atTop (r * m)] with p hp
    have hB_pos : 0 < (m : ℝ) ^ p / (m ! : ℝ) := by positivity
    rw [le_div_iff₀ hB_pos]
    have hcomm : p - r * m + m * r = p := by
      rw [mul_comm m r]
      exact Nat.sub_add_cancel hp
    have hd_m : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrew :
        (1 - err (p - r * m)) * ((m : ℝ) ^ p / (m ! : ℝ)) =
          (m : ℝ) ^ p / (m ! : ℝ) -
            (((m : ℝ) - 1) ^ (p - r * m) / (m ! : ℝ)) *
              ∑ i ∈ Finset.Icc 1 (m * r),
                ((Nat.choose p (p - r * m + i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i := by
      dsimp [err]
      rw [hcomm]
      field_simp [hd_m, pow_ne_zero p hm_pos.ne']
    rw [hrew]
    exact associatedStirlingSecond_ge_asym hm hr hp
  · have hB_pos : 0 < (m : ℝ) ^ p / (m ! : ℝ) := by positivity
    rw [div_le_one hB_pos]
    exact associatedStirlingSecond_le_pow_div_factorial hm hr

end Papers.arxiv_2601_08453
