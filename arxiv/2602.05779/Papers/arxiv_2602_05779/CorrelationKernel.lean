module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.EdgeOfChaos
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Piecewise-$C^1$ Integration by Parts and Price's Identity for Gaussian Correlations

This module provides the analytic machinery behind Section 2 (`chi_general_eq`) of Emily Dent and
Jared Tanner, *"How Controlling the Variance can Improve Training Stability of Sparsely Activated
DNNs and CNNs"* (`arXiv:2602.05779v2`) under standard Lean axioms:

1. **Piecewise-$C^1$ Lipschitz bounds**: `abs_sub_le_of_finite_deriv_le` and
   `abs_apply_le_of_finite_deriv` deduce global Lipschitz and linear growth bounds from continuity
   and a bounded derivative outside a finite set of corners $S$.
2. **One-dimensional finite-exception integration by parts**:
   `integral_mul_deriv_eq_neg_integral_deriv_mul_of_finite` proves
   $\int_{\mathbb{R}} f g' = -\int_{\mathbb{R}} f' g$ for continuous $f$ differentiable outside a
   finite set $S$ and smooth $g$ vanishing at $\pm\infty$.
3. **Price's identity for $\rho \in (0, 1)$**: `hasDerivAt_correlationInner_Ioo` differentiates the
   two-input Gaussian correlation integral on $(0, 1)$ under the integral sign using the bivariate
   Gaussian kernel PDE, Fubini's theorem, and two one-dimensional finite-exception integrations by
   parts.

## Main declarations

* `Papers.arxiv_2602_05779.abs_sub_le_of_finite_deriv_le`
* `Papers.arxiv_2602_05779.abs_apply_le_of_finite_deriv`
* `Papers.arxiv_2602_05779.hasDerivAt_correlationInner_Ioo`

## Source correspondence

* Section 2 (`chi_general_eq`): analytic Price-identity differentiation lemma
  `hasDerivAt_correlationInner_Ioo` supporting `hasDerivWithinAt_correlationMap_one` in
  `CorrelationMap.lean`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2602_05779

/-- If $\phi : \mathbb{R} \to \mathbb{R}$ is continuous, differentiable outside a finite set $S$,
and satisfies $|\phi'(x)| \le M_1$ everywhere, then $|\phi(b) - \phi(a)| \le |M_1|(b - a)$ for all
$a \le b$. -/
theorem abs_sub_le_of_finite_deriv_le {φ : ℝ → ℝ} {M₁ : ℝ} (S : Finset ℝ)
    (hc0 : Continuous φ) (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x)
    (hM1 : ∀ x, |deriv φ x| ≤ M₁) :
    ∀ a b : ℝ, a ≤ b → |φ b - φ a| ≤ |M₁| * (b - a) := by
  have hK : ∀ x, |deriv φ x| ≤ |M₁| := fun x ↦ (hM1 x).trans (le_abs_self M₁)
  have haux : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (S.filter (· ∈ Set.Ioo a b)).card ≤ n → |φ b - φ a| ≤ |M₁| * (b - a) := by
    intro n
    induction n with
    | zero =>
      intro a b hab hcard
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hzero : S.filter (· ∈ Set.Ioo a b) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have hdiff : DifferentiableOn ℝ φ (Set.Ioo a b) := fun x hx ↦ by
          refine (hd x fun hxS ↦ ?_).differentiableWithinAt
          have hmem : x ∈ S.filter (· ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨hxS, hx⟩
          rw [hzero] at hmem
          exact Finset.notMem_empty x hmem
        obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope φ hlt hc0.continuousOn hdiff
        have hdiff_sub : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hfab : φ b - φ a = deriv φ c * (b - a) := by
          rw [hc, div_mul_cancel₀ _ hdiff_sub]
        rw [hfab, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right (hK c) (sub_nonneg.mpr hab)
    | succ n ih =>
      intro a b hab hcard
      by_cases hle : (S.filter (· ∈ Set.Ioo a b)).card ≤ n
      · exact ih a b hab hle
      · have hpos : 0 < (S.filter (· ∈ Set.Ioo a b)).card := by omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        obtain ⟨_, hca, hcb⟩ := Finset.mem_filter.mp hc
        have hlt1 : S.filter (· ∈ Set.Ioo a c) ⊂ S.filter (· ∈ Set.Ioo a b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxS, hx1, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxS, hx1, hx2.trans hcb⟩
          · have hmem : c ∈ S.filter (· ∈ Set.Ioo a c) := heq ▸ hc
            exact (Finset.mem_filter.mp hmem).2.2.false
        have hlt2 : S.filter (· ∈ Set.Ioo c b) ⊂ S.filter (· ∈ Set.Ioo a b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxS, hx1, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxS, hca.trans hx1, hx2⟩
          · have hmem : c ∈ S.filter (· ∈ Set.Ioo c b) := heq ▸ hc
            exact (Finset.mem_filter.mp hmem).2.1.false
        have h1 := ih a c hca.le (Nat.le_of_lt_succ ((Finset.card_lt_card hlt1).trans_le hcard))
        have h2 := ih c b hcb.le (Nat.le_of_lt_succ ((Finset.card_lt_card hlt2).trans_le hcard))
        have htri : |φ b - φ a| ≤ |φ b - φ c| + |φ c - φ a| := by
          simpa [sub_add_sub_cancel] using abs_add_le (φ b - φ c) (φ c - φ a)
        linarith
  exact fun a b hab ↦ haux _ a b hab le_rfl

/-- Linear growth bound $|\phi(y)| \le |\phi(0)| + |M_1| |y|$ for continuous piecewise-$C^1$
functions with bounded derivative. -/
theorem abs_apply_le_of_finite_deriv {φ : ℝ → ℝ} {M₁ : ℝ} (S : Finset ℝ)
    (hc0 : Continuous φ) (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x)
    (hM1 : ∀ x, |deriv φ x| ≤ M₁) (y : ℝ) :
    |φ y| ≤ |φ 0| + |M₁| * |y| := by
  have h := abs_sub_le_of_finite_deriv_le S hc0 hd hM1
  have hsub : |φ y - φ 0| ≤ |M₁| * |y| := by
    rcases le_total 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using h 0 y hy
    · rw [abs_sub_comm, abs_of_nonpos hy]
      simpa [sub_neg_eq_add, zero_sub] using h y 0 hy
  linarith [abs_sub_abs_le_abs_sub (φ y) (φ 0)]

private lemma one_add_abs_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (k : ℕ) (x : ℝ) :
    (1 + |x|) ^ k * Real.exp (-a * x ^ 2) ≤
      2 ^ k * Real.exp (-a * x ^ 2) +
        (2 ^ k * ((k.factorial : ℝ) / (a / 2) ^ k + 1)) * Real.exp (-(a / 2) * x ^ 2) := by
  have h1x : 1 + |x| ≤ 2 * max 1 |x| := by
    have h1 := le_max_left (1 : ℝ) |x|
    have h2 := le_max_right (1 : ℝ) |x|
    linarith
  have hpow : (1 + |x|) ^ k ≤ 2 ^ k * (1 + (x ^ 2) ^ k) := by
    have hm_le : (1 + |x|) ^ k ≤ (2 * max 1 |x|) ^ k :=
      pow_le_pow_left₀ (by positivity) h1x k
    have hmax : (max 1 |x|) ^ k ≤ 1 + (x ^ 2) ^ k := by
      rcases le_total 1 |x| with hx | hx
      · rw [max_eq_right hx]
        have hk : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx (by omega)
        rw [pow_mul, sq_abs] at hk
        linarith
      · rw [max_eq_left hx, one_pow]
        linarith [pow_nonneg (sq_nonneg x) k]
    calc
      (1 + |x|) ^ k ≤ (2 * max 1 |x|) ^ k := hm_le
      _ = 2 ^ k * (max 1 |x|) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * (1 + (x ^ 2) ^ k) := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hexp : ((a / 2) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) :=
    Real.pow_div_factorial_le_exp ((a / 2) * x ^ 2)
      (mul_nonneg (div_nonneg ha.le zero_le_two) (sq_nonneg x)) k
  have hk_fact : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have ha2 : (0 : ℝ) < (a / 2) ^ k := by positivity
  have hbound : (x ^ 2) ^ k ≤ ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * x ^ 2) := by
    rw [mul_pow] at hexp
    have h1 := mul_le_mul_of_nonneg_left hexp hk_fact.le
    rw [mul_div_cancel₀ _ hk_fact.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha2.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha2.ne', one_mul] at h2
    exact h2.trans_eq (by ring)
  have hexp_mul : Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) =
      Real.exp (-(a / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle_exp : 2 ^ k * (x ^ 2) ^ k * Real.exp (-a * x ^ 2) ≤
      (2 ^ k * ((k.factorial : ℝ) / (a / 2) ^ k + 1)) * Real.exp (-(a / 2) * x ^ 2) := by
    have h1 : 2 ^ k * (x ^ 2) ^ k * Real.exp (-a * x ^ 2) ≤
        2 ^ k * (((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * x ^ 2)) *
          Real.exp (-a * x ^ 2) := by
      gcongr
    have h2 : 2 ^ k * (((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * x ^ 2)) *
        Real.exp (-a * x ^ 2) =
        (2 ^ k * ((k.factorial : ℝ) / (a / 2) ^ k)) * Real.exp (-(a / 2) * x ^ 2) := by
      rw [mul_assoc (2 ^ k), mul_assoc, hexp_mul]; ring
    have h3 : 0 ≤ 2 ^ k * Real.exp (-(a / 2) * x ^ 2) := by positivity
    linarith
  calc
    (1 + |x|) ^ k * Real.exp (-a * x ^ 2)
      ≤ 2 ^ k * (1 + (x ^ 2) ^ k) * Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = 2 ^ k * Real.exp (-a * x ^ 2) + 2 ^ k * (x ^ 2) ^ k * Real.exp (-a * x ^ 2) := by ring
    _ ≤ 2 ^ k * Real.exp (-a * x ^ 2) +
          (2 ^ k * ((k.factorial : ℝ) / (a / 2) ^ k + 1)) * Real.exp (-(a / 2) * x ^ 2) := by
        linarith

private lemma integrable_one_add_abs_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ k * Real.exp (-a * x ^ 2)) := by
  set C := 2 ^ k * ((k.factorial : ℝ) / (a / 2) ^ k + 1)
  have hdom : Integrable (fun x : ℝ ↦
      2 ^ k * Real.exp (-a * x ^ 2) + C * Real.exp (-(a / 2) * x ^ 2)) :=
    ((integrable_exp_neg_mul_sq ha).const_mul (2 ^ k)).add
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul C)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_abs_pow_mul_exp_neg_mul_sq_le ha k x

private lemma tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (1 + |x|) ^ k * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
  have hexp_lim : ∀ {b : ℝ}, 0 < b → Tendsto (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
    fun {b} hb ↦ by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hb hsq)).congr
      fun x ↦ by simp only [Function.comp_apply, neg_mul]
  refine squeeze_zero (fun x ↦ by positivity) (one_add_abs_pow_mul_exp_neg_mul_sq_le ha k) ?_
  simpa using ((hexp_lim ha).const_mul (2 ^ k)).add
    ((hexp_lim (by linarith : 0 < a / 2)).const_mul _)

private lemma tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atBot {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (1 + |x|) ^ k * Real.exp (-a * x ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atTop ha k).comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, abs_neg, neg_sq] using h

private lemma integral_mul_deriv_eq_neg_integral_deriv_mul_of_finite
    {f g f' g' : ℝ → ℝ} (S : Finset ℝ) (hf_cont : Continuous f)
    (hf_diff : ∀ x ∉ S, HasDerivAt f (f' x) x) (hg_diff : ∀ x, HasDerivAt g (g' x) x)
    (hlim_bot : Tendsto (fun x ↦ f x * g x) atBot (𝓝 0))
    (hlim_top : Tendsto (fun x ↦ f x * g x) atTop (𝓝 0))
    (hf'g_int : Integrable (fun x ↦ f' x * g x))
    (hfg'_int : Integrable (fun x ↦ f x * g' x)) :
    (∫ x : ℝ, f x * g' x) = - ∫ x : ℝ, f' x * g x := by
  have hprod_int : Integrable (fun x ↦ f' x * g x + f x * g' x) := hf'g_int.add hfg'_int
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg_diff x).continuousAt
  have hinterval : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (S.filter (· ∈ Set.Ioo a b)).card ≤ n →
      (∫ x in a..b, (f' x * g x + f x * g' x)) = f b * g b - f a * g a := by
    intro n
    induction n with
    | zero =>
      intro a b hab hcard
      have hzero : S.filter (· ∈ Set.Ioo a b) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hf_cont.mul hg_cont).continuousOn (fun x hx ↦ ?_) hprod_int.intervalIntegrable
      have hxS : x ∉ S := fun hxS' ↦ by
        have hmem : x ∈ S.filter (· ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨hxS', hx⟩
        rw [hzero] at hmem
        exact Finset.notMem_empty x hmem
      exact (hf_diff x hxS).mul (hg_diff x)
    | succ n ih =>
      intro a b hab hcard
      by_cases hle : (S.filter (· ∈ Set.Ioo a b)).card ≤ n
      · exact ih a b hab hle
      · have hpos : 0 < (S.filter (· ∈ Set.Ioo a b)).card := by omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        obtain ⟨_, hca, hcb⟩ := Finset.mem_filter.mp hc
        have hlt1 : S.filter (· ∈ Set.Ioo a c) ⊂ S.filter (· ∈ Set.Ioo a b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxS, hx1, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxS, hx1, hx2.trans hcb⟩
          · have hmem : c ∈ S.filter (· ∈ Set.Ioo a c) := heq ▸ hc
            exact (Finset.mem_filter.mp hmem).2.2.false
        have hlt2 : S.filter (· ∈ Set.Ioo c b) ⊂ S.filter (· ∈ Set.Ioo a b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxS, hx1, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxS, hca.trans hx1, hx2⟩
          · have hmem : c ∈ S.filter (· ∈ Set.Ioo c b) := heq ▸ hc
            exact (Finset.mem_filter.mp hmem).2.1.false
        have h1 := ih a c hca.le (Nat.le_of_lt_succ ((Finset.card_lt_card hlt1).trans_le hcard))
        have h2 := ih c b hcb.le (Nat.le_of_lt_succ ((Finset.card_lt_card hlt2).trans_le hcard))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          hprod_int.intervalIntegrable hprod_int.intervalIntegrable, h1, h2]
        ring
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), (f' x * g x + f x * g' x))
      atTop (𝓝 (∫ x : ℝ, (f' x * g x + f x * g' x))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hprod_int
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_rhs : Tendsto (fun n : ℕ ↦ f n * g n - f (-n) * g (-n)) atTop (𝓝 0) := by
    have h1 := hlim_top.comp tendsto_natCast_atTop_atTop
    have h2 := hlim_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using h1.sub h2
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), (f' x * g x + f x * g' x))
      atTop (𝓝 0) :=
    hlim_rhs.congr fun n ↦ (hinterval _ (-(n : ℝ)) (n : ℝ) (by linarith) le_rfl).symm
  have hzero := tendsto_nhds_unique hlim_int hlim_lhs
  rw [MeasureTheory.integral_add hf'g_int hfg'_int] at hzero
  linarith

/-! ### Bivariate Gaussian kernel and Price's identity for $\rho \in (0, 1)$ -/

private def corrKernelG (qStar ρ z1 y : ℝ) : ℝ :=
  (1 / (2 * Real.pi * √qStar * √(1 - ρ ^ 2))) *
    Real.exp (-(y ^ 2 - 2 * √qStar * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2)))

private def corrKernelH (qStar ρ z1 y : ℝ) : ℝ :=
  -((y - √qStar * ρ * z1) / (√qStar * (1 - ρ ^ 2))) * corrKernelG qStar ρ z1 y

private def corrKernelDG (qStar ρ z1 y : ℝ) : ℝ :=
  (ρ / (1 - ρ ^ 2) -
    ((y - √qStar * ρ * z1) * (ρ * y - √qStar * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)) *
    corrKernelG qStar ρ z1 y

private lemma continuous_corrKernelG (qStar ρ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ corrKernelG qStar ρ p.1 p.2) := by
  unfold corrKernelG; fun_prop

private lemma continuous_corrKernelH (qStar ρ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ corrKernelH qStar ρ p.1 p.2) := by
  have hG := continuous_corrKernelG qStar ρ
  unfold corrKernelH; fun_prop

private lemma continuous_corrKernelDG (qStar ρ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ corrKernelDG qStar ρ p.1 p.2) := by
  have hG := continuous_corrKernelG qStar ρ
  unfold corrKernelDG; fun_prop

private lemma hasDerivAt_corrKernelG_y {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y' ↦ √qStar * corrKernelG qStar ρ z1 y') (corrKernelH qStar ρ z1 y) y := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = qStar := Real.sq_sqrt hq.le
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hquad : HasDerivAt (fun y' : ℝ ↦ y' ^ 2 - 2 * s * ρ * y' * z1 + qStar * z1 ^ 2)
      (2 * y - 2 * s * ρ * z1) y := by
    have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun y' : ℝ ↦ 2 * s * ρ * y' * z1) (2 * s * ρ * z1) y := by
      simpa [mul_assoc] using ((hasDerivAt_id' y).const_mul (2 * s * ρ)).mul_const z1
    simpa using (h1.sub h2).add_const (qStar * z1 ^ 2)
  have hexp_arg : HasDerivAt
      (fun y' : ℝ ↦ -(y' ^ 2 - 2 * s * ρ * y' * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2)))
      (-(2 * y - 2 * s * ρ * z1) / (2 * qStar * (1 - ρ ^ 2))) y :=
    hquad.neg.div_const (2 * qStar * (1 - ρ ^ 2))
  have hexp : HasDerivAt
      (fun y' : ℝ ↦ Real.exp
        (-(y' ^ 2 - 2 * s * ρ * y' * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))))
      (Real.exp
        (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) *
        (-(2 * y - 2 * s * ρ * z1) / (2 * qStar * (1 - ρ ^ 2)))) y :=
    (Real.hasDerivAt_exp _).comp (h := fun y' : ℝ ↦
      -(y' ^ 2 - 2 * s * ρ * y' * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) y hexp_arg
  have hfull : HasDerivAt (fun y' ↦ s * corrKernelG qStar ρ z1 y')
      (s * ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        (Real.exp
          (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) *
          (-(2 * y - 2 * s * ρ * z1) / (2 * qStar * (1 - ρ ^ 2)))))) y :=
    (hexp.const_mul (1 / (2 * Real.pi * s * √(1 - ρ ^ 2)))).const_mul s
  have hsqrt_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1mρ
  have hpref :
      s * ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        (-(2 * y - 2 * s * ρ * z1) / (2 * qStar * (1 - ρ ^ 2)))) =
      -((y - s * ρ * z1) / (s * (1 - ρ ^ 2))) * (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) := by
    field_simp [hs_pos.ne', h1mρ.ne', hsqrt_pos.ne']
    rw [hs_sq]
    ring
  refine hfull.congr_deriv ?_
  simp only [corrKernelH, corrKernelG]
  change s * ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
      (Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) *
        (-(2 * y - 2 * s * ρ * z1) / (2 * qStar * (1 - ρ ^ 2))))) =
    -((y - s * ρ * z1) / (s * (1 - ρ ^ 2))) * ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
      Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))))
  linear_combination
    Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) * hpref

private lemma hasDerivAt_corrKernelH_z1 {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z1' ↦ corrKernelH qStar ρ z1' y) (corrKernelDG qStar ρ z1 y) z1 := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = qStar := Real.sq_sqrt hq.le
  have hs_cub : s ^ 3 = s * qStar := by rw [pow_succ', hs_sq]
  have hs_quar : s ^ 4 = qStar ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsqrt_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1mρ
  have hquad : HasDerivAt (fun z1' : ℝ ↦ y ^ 2 - 2 * s * ρ * y * z1' + qStar * z1' ^ 2)
      (-(2 * s * ρ * y) + qStar * (2 * z1)) z1 := by
    have h1 : HasDerivAt (fun z1' : ℝ ↦ y ^ 2 - 2 * s * ρ * y * z1') (-(2 * s * ρ * y)) z1 := by
      have h0 := ((hasDerivAt_id' z1).const_mul (2 * s * ρ * y)).const_sub (y ^ 2)
      exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z1' ↦ by ring)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun z1' : ℝ ↦ qStar * z1' ^ 2) (qStar * (2 * z1)) z1 := by
      have hpow : HasDerivAt (fun z1' : ℝ ↦ z1' ^ 2) (2 * z1) z1 := by
        simpa using hasDerivAt_pow 2 z1
      exact hpow.const_mul qStar
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hexp_arg : HasDerivAt
      (fun z1' : ℝ ↦ -(y ^ 2 - 2 * s * ρ * y * z1' + qStar * z1' ^ 2) /
        (2 * qStar * (1 - ρ ^ 2)))
      (-(-(2 * s * ρ * y) + qStar * (2 * z1)) / (2 * qStar * (1 - ρ ^ 2))) z1 :=
    hquad.neg.div_const (2 * qStar * (1 - ρ ^ 2))
  have hG : HasDerivAt (fun z1' ↦ corrKernelG qStar ρ z1' y)
      ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        (Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) /
          (2 * qStar * (1 - ρ ^ 2))) *
        (-(-(2 * s * ρ * y) + qStar * (2 * z1)) / (2 * qStar * (1 - ρ ^ 2))))) z1 :=
    ((Real.hasDerivAt_exp _).comp (h := fun z1' : ℝ ↦
      -(y ^ 2 - 2 * s * ρ * y * z1' + qStar * z1' ^ 2) / (2 * qStar * (1 - ρ ^ 2))) z1
      hexp_arg).const_mul _
  have hlin : HasDerivAt (fun z1' : ℝ ↦ -((y - s * ρ * z1') / (s * (1 - ρ ^ 2))))
      (-((-(s * ρ)) / (s * (1 - ρ ^ 2)))) z1 := by
    have h1 := ((hasDerivAt_id' z1).const_mul (s * ρ)).const_sub y
    have h2 : HasDerivAt (fun z1' : ℝ ↦ (y - s * ρ * z1') / (s * (1 - ρ ^ 2)))
        ((-(s * ρ)) / (s * (1 - ρ ^ 2))) z1 := by
      refine (h1.div_const (s * (1 - ρ ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z1' ↦ by ring) |>.congr_deriv ?_
      ring
    exact h2.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hpref :
      (-((-(s * ρ)) / (s * (1 - ρ ^ 2)))) * (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) +
        (-((y - s * ρ * z1) / (s * (1 - ρ ^ 2)))) *
          ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
            (-(-(2 * s * ρ * y) + qStar * (2 * z1)) / (2 * qStar * (1 - ρ ^ 2)))) =
      (ρ / (1 - ρ ^ 2) - ((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)) *
        (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) := by
    field_simp [hs_pos.ne', h1mρ.ne', hsqrt_pos.ne']
    ring_nf
    simp only [hs_cub, hs_sq]
    ring
  refine (hlin.mul hG).congr_deriv ?_
  simp only [corrKernelDG, corrKernelG]
  change (-((-(s * ρ)) / (s * (1 - ρ ^ 2)))) *
      ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2)))) +
      (-((y - s * ρ * z1) / (s * (1 - ρ ^ 2)))) *
        ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
          (Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) *
            (-(-(2 * s * ρ * y) + qStar * (2 * z1)) / (2 * qStar * (1 - ρ ^ 2))))) =
    (ρ / (1 - ρ ^ 2) - ((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)) *
      ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))))
  linear_combination
    Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) * hpref

private lemma hasDerivAt_corrKernelG_rho {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun ρ' ↦ corrKernelG qStar ρ' z1 y) (corrKernelDG qStar ρ z1 y) ρ := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = qStar := Real.sq_sqrt hq.le
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsqrt_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1mρ
  have h1m_deriv : HasDerivAt (fun ρ' : ℝ ↦ 1 - ρ' ^ 2) (-2 * ρ) ρ := by
    have h := (hasDerivAt_pow 2 ρ).const_sub (1 : ℝ)
    exact h.congr_deriv (by ring)
  have hsqrt_deriv : HasDerivAt (fun ρ' : ℝ ↦ √(1 - ρ' ^ 2))
      ((1 / (2 * √(1 - ρ ^ 2))) * (-2 * ρ)) ρ :=
    HasDerivAt.comp (h := fun ρ' : ℝ ↦ 1 - ρ' ^ 2) ρ (Real.hasDerivAt_sqrt h1mρ.ne') h1m_deriv
  have hinv_sqrt : HasDerivAt (fun ρ' : ℝ ↦ 1 / √(1 - ρ' ^ 2))
      ((0 * √(1 - ρ ^ 2) - 1 * ((1 / (2 * √(1 - ρ ^ 2))) * (-2 * ρ))) /
        (√(1 - ρ ^ 2)) ^ 2) ρ :=
    (hasDerivAt_const ρ (1 : ℝ)).div hsqrt_deriv hsqrt_pos.ne'
  have hpref : HasDerivAt (fun ρ' : ℝ ↦ 1 / (2 * Real.pi * s * √(1 - ρ' ^ 2)))
      ((1 / (2 * Real.pi * s)) *
        ((0 * √(1 - ρ ^ 2) - 1 * ((1 / (2 * √(1 - ρ ^ 2))) * (-2 * ρ))) /
          (√(1 - ρ ^ 2)) ^ 2)) ρ := by
    have heq : (fun ρ' : ℝ ↦ 1 / (2 * Real.pi * s * √(1 - ρ' ^ 2))) =
        fun ρ' ↦ (1 / (2 * Real.pi * s)) * (1 / √(1 - ρ' ^ 2)) := by
      ext ρ'; ring
    rw [heq]
    exact hinv_sqrt.const_mul (1 / (2 * Real.pi * s))
  have hnum : HasDerivAt (fun ρ' : ℝ ↦ -(y ^ 2 - 2 * s * ρ' * y * z1 + qStar * z1 ^ 2))
      (2 * s * y * z1) ρ := by
    have h1 : HasDerivAt (fun ρ' : ℝ ↦ 2 * s * ρ' * y * z1) (2 * s * y * z1) ρ := by
      have hid := (((hasDerivAt_id' ρ).const_mul (2 * s)).mul_const y).mul_const z1
      exact (hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun ρ' : ℝ ↦ y ^ 2 - 2 * s * ρ' * y * z1 + qStar * z1 ^ 2)
        (-(2 * s * y * z1)) ρ :=
      ((h1.const_sub (y ^ 2)).add_const (qStar * z1 ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    exact h2.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by ring)
  have hden : HasDerivAt (fun ρ' : ℝ ↦ 2 * qStar * (1 - ρ' ^ 2)) (2 * qStar * (-2 * ρ)) ρ :=
    h1m_deriv.const_mul (2 * qStar)
  have hE : HasDerivAt
      (fun ρ' : ℝ ↦ -(y ^ 2 - 2 * s * ρ' * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ' ^ 2)))
      ((2 * s * y * z1 * (2 * qStar * (1 - ρ ^ 2)) -
        -(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) * (2 * qStar * (-2 * ρ))) /
        (2 * qStar * (1 - ρ ^ 2)) ^ 2) ρ :=
    hnum.div hden (by positivity)
  have hexp : HasDerivAt
      (fun ρ' : ℝ ↦ Real.exp (-(y ^ 2 - 2 * s * ρ' * y * z1 + qStar * z1 ^ 2) /
        (2 * qStar * (1 - ρ' ^ 2))))
      (Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) /
        (2 * qStar * (1 - ρ ^ 2))) *
        ((2 * s * y * z1 * (2 * qStar * (1 - ρ ^ 2)) -
          -(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) * (2 * qStar * (-2 * ρ))) /
          (2 * qStar * (1 - ρ ^ 2)) ^ 2)) ρ :=
    (Real.hasDerivAt_exp _).comp (h := fun ρ' : ℝ ↦
      -(y ^ 2 - 2 * s * ρ' * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ' ^ 2))) ρ hE
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsq : (√(1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1mρ.le
  have halg :
      ((1 / (2 * Real.pi * s)) *
          ((0 * √(1 - ρ ^ 2) - 1 * ((1 / (2 * √(1 - ρ ^ 2))) * (-2 * ρ))) /
            (√(1 - ρ ^ 2)) ^ 2)) +
        (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
          ((2 * s * y * z1 * (2 * qStar * (1 - ρ ^ 2)) -
            -(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) * (2 * qStar * (-2 * ρ))) /
            (2 * qStar * (1 - ρ ^ 2)) ^ 2) =
      (ρ / (1 - ρ ^ 2) - ((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)) *
        (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) := by
    field_simp [hs_pos.ne', h1mρ.ne', hsqrt_pos.ne', hpi]
    ring_nf
    simp only [hs_sq, hsq]
    ring
  refine (hpref.mul hexp).congr_deriv ?_
  simp only [corrKernelDG, corrKernelG]
  change ((1 / (2 * Real.pi * s)) *
        ((0 * √(1 - ρ ^ 2) - 1 * ((1 / (2 * √(1 - ρ ^ 2))) * (-2 * ρ))) /
          (√(1 - ρ ^ 2)) ^ 2)) *
      Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) +
    (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
      (Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) *
        ((2 * s * y * z1 * (2 * qStar * (1 - ρ ^ 2)) -
          -(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) * (2 * qStar * (-2 * ρ))) /
          (2 * qStar * (1 - ρ ^ 2)) ^ 2)) =
    (ρ / (1 - ρ ^ 2) - ((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)) *
      ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))))
  linear_combination
    Real.exp (-(y ^ 2 - 2 * s * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2))) * halg

private lemma corrKernelG_exp_le {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    -(y ^ 2 - 2 * √qStar * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2)) ≤
      -(1 / (4 * qStar)) * y ^ 2 + -(1 / 4) * z1 ^ 2 := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1m_abs : 1 - ρ ^ 2 ≤ 2 * (1 - |ρ|) := by
    have hsq : 0 ≤ (1 - |ρ|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs ρ]
  have hcs : (1 - |ρ|) * (y ^ 2 + qStar * z1 ^ 2) ≤
      y ^ 2 - 2 * √qStar * ρ * y * z1 + qStar * z1 ^ 2 := by
    have h2 : |2 * √qStar * ρ * y * z1| ≤ |ρ| * (y ^ 2 + qStar * z1 ^ 2) := by
      have hsq : 0 ≤ (|y| - √qStar * |z1|) ^ 2 := sq_nonneg _
      have hsub : 2 * √qStar * |y| * |z1| ≤ y ^ 2 + qStar * z1 ^ 2 := by
        have hs_sq : (√qStar) ^ 2 = qStar := Real.sq_sqrt hq.le
        nlinarith [sq_abs y, sq_abs z1]
      have hm := mul_le_mul_of_nonneg_left hsub (abs_nonneg ρ)
      have habs : |2 * √qStar * ρ * y * z1| = |ρ| * (2 * √qStar * |y| * |z1|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (Real.sqrt_nonneg qStar)]
        ring
      linarith
    have hex : (1 - |ρ|) * (y ^ 2 + qStar * z1 ^ 2) =
        (y ^ 2 + qStar * z1 ^ 2) - |ρ| * (y ^ 2 + qStar * z1 ^ 2) := by ring
    linarith [(abs_le.mp h2).2]
  have hlow : ((1 - ρ ^ 2) / 2) * (y ^ 2 + qStar * z1 ^ 2) ≤
      y ^ 2 - 2 * √qStar * ρ * y * z1 + qStar * z1 ^ 2 := by
    have hnn : 0 ≤ y ^ 2 + qStar * z1 ^ 2 :=
      add_nonneg (sq_nonneg y) (mul_nonneg hq.le (sq_nonneg z1))
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans hcs
  have hdiv : (y ^ 2 + qStar * z1 ^ 2) / (4 * qStar) ≤
      (y ^ 2 - 2 * √qStar * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4 * qStar)
    linarith
  have hneg : -(y ^ 2 - 2 * √qStar * ρ * y * z1 + qStar * z1 ^ 2) / (2 * qStar * (1 - ρ ^ 2)) ≤
      -(y ^ 2 + qStar * z1 ^ 2) / (4 * qStar) := by
    simpa only [neg_div] using neg_le_neg hdiv
  refine hneg.trans_eq ?_
  field_simp [hq.ne']
  ring

private lemma abs_corrKernelG_le {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    |corrKernelG qStar ρ z1 y| ≤
      (1 / (2 * Real.pi * √qStar * √(1 - ρ ^ 2))) *
        (Real.exp (-(1 / (4 * qStar)) * y ^ 2) * Real.exp (-(1 / 4) * z1 ^ 2)) := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hpos : 0 < corrKernelG qStar ρ z1 y := by simp only [corrKernelG]; positivity
  rw [abs_of_pos hpos, corrKernelG, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (corrKernelG_exp_le hq hρ)) (by positivity)

private lemma abs_corrKernelH_le {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    |corrKernelH qStar ρ z1 y| ≤
      ((1 + √qStar) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) *
        (((1 + |y|) * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) *
          ((1 + |z1|) * Real.exp (-(1 / 4) * z1 ^ 2))) := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = qStar := Real.sq_sqrt hq.le
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hρ_abs : |ρ| ≤ 1 := (abs_lt.mpr hρ).le
  have hnum : |y - s * ρ * z1| ≤ (1 + s) * ((1 + |y|) * (1 + |z1|)) := by
    have hm : |s * ρ * z1| ≤ s * |z1| := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs_pos.le hρ_abs) (abs_nonneg z1)
    have htri : |y - s * ρ * z1| ≤ |y| + s * |z1| := (abs_sub y (s * ρ * z1)).trans (by linarith)
    have hy1 : |y| ≤ (1 + |y|) * (1 + |z1|) := by nlinarith [abs_nonneg y, abs_nonneg z1]
    have hz1 : |z1| ≤ (1 + |y|) * (1 + |z1|) := by nlinarith [abs_nonneg y, abs_nonneg z1]
    nlinarith [hs_pos.le]
  rw [corrKernelH, abs_mul, abs_neg, abs_div, abs_of_pos (mul_pos hs_pos h1mρ)]
  have hG := abs_corrKernelG_le hq hρ (z1 := z1) (y := y)
  have hfrac : |y - s * ρ * z1| / (s * (1 - ρ ^ 2)) ≤
      ((1 + s) * ((1 + |y|) * (1 + |z1|))) / (s * (1 - ρ ^ 2)) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsq_ne : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mρ).ne'
  have hpref :
      ((1 + s) * ((1 + |y|) * (1 + |z1|))) / (s * (1 - ρ ^ 2)) *
        (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) =
      ((1 + s) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) *
        ((1 + |y|) * (1 + |z1|)) := by
    field_simp [hs_pos.ne', h1mρ.ne', hpi, hsq_ne]
    rw [hs_sq]
  refine (mul_le_mul hfrac hG (abs_nonneg _) (by positivity)).trans_eq ?_
  change ((1 + s) * ((1 + |y|) * (1 + |z1|))) / (s * (1 - ρ ^ 2)) *
      ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
        (Real.exp (-(1 / (4 * qStar)) * y ^ 2) * Real.exp (-(1 / 4) * z1 ^ 2))) =
    ((1 + s) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) *
      (((1 + |y|) * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) *
        ((1 + |z1|) * Real.exp (-(1 / 4) * z1 ^ 2)))
  linear_combination
    (Real.exp (-(1 / (4 * qStar)) * y ^ 2) * Real.exp (-(1 / 4) * z1 ^ 2)) * hpref

private lemma abs_corrKernelDG_le {qStar ρ z1 y : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    |corrKernelDG qStar ρ z1 y| ≤
      ((1 / (1 - ρ ^ 2) + (1 + √qStar) ^ 2 / (qStar * (1 - ρ ^ 2) ^ 2)) /
          (2 * Real.pi * √qStar * √(1 - ρ ^ 2))) *
        (((1 + |y|) ^ 2 * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) *
          ((1 + |z1|) ^ 2 * Real.exp (-(1 / 4) * z1 ^ 2))) := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hρ_abs : |ρ| ≤ 1 := (abs_lt.mpr hρ).le
  have hy1 : |y| ≤ (1 + |y|) * (1 + |z1|) := by nlinarith [abs_nonneg y, abs_nonneg z1]
  have hz1 : |z1| ≤ (1 + |y|) * (1 + |z1|) := by nlinarith [abs_nonneg y, abs_nonneg z1]
  have hA : |y - s * ρ * z1| ≤ (1 + s) * ((1 + |y|) * (1 + |z1|)) := by
    have hm : |s * ρ * z1| ≤ s * |z1| := by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs_pos.le hρ_abs) (abs_nonneg z1)
    have htri : |y - s * ρ * z1| ≤ |y| + |s * ρ * z1| := abs_sub y (s * ρ * z1)
    nlinarith [hs_pos.le]
  have hB : |ρ * y - s * z1| ≤ (1 + s) * ((1 + |y|) * (1 + |z1|)) := by
    have hm : |ρ * y| ≤ |y| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) hρ_abs
    have hm2 : |s * z1| = s * |z1| := by rw [abs_mul, abs_of_pos hs_pos]
    have htri : |ρ * y - s * z1| ≤ |ρ * y| + |s * z1| := abs_sub (ρ * y) (s * z1)
    nlinarith [hs_pos.le]
  have hprod : |(y - s * ρ * z1) * (ρ * y - s * z1)| ≤
      (1 + s) ^ 2 * ((1 + |y|) ^ 2 * (1 + |z1|) ^ 2) := by
    rw [abs_mul]
    exact (mul_le_mul hA hB (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h1le : 1 ≤ (1 + |y|) ^ 2 * (1 + |z1|) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [abs_nonneg y]) (by nlinarith [abs_nonneg z1])
  have hterm1 : |ρ / (1 - ρ ^ 2)| ≤ (1 / (1 - ρ ^ 2)) * ((1 + |y|) ^ 2 * (1 + |z1|) ^ 2) := by
    rw [abs_div, abs_of_pos h1mρ]
    simpa only [mul_one] using
      mul_le_mul (div_le_div_of_nonneg_right hρ_abs h1mρ.le) h1le zero_le_one (by positivity)
  have hterm2 :
      |((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)| ≤
        ((1 + s) ^ 2 / (qStar * (1 - ρ ^ 2) ^ 2)) * ((1 + |y|) ^ 2 * (1 + |z1|) ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < qStar * (1 - ρ ^ 2) ^ 2)]
    exact (div_le_div_of_nonneg_right hprod (by positivity)).trans_eq (by ring)
  have hpref :
      |ρ / (1 - ρ ^ 2) -
          ((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2)| ≤
        (1 / (1 - ρ ^ 2) + (1 + s) ^ 2 / (qStar * (1 - ρ ^ 2) ^ 2)) *
          ((1 + |y|) ^ 2 * (1 + |z1|) ^ 2) := by
    have htri := abs_sub (ρ / (1 - ρ ^ 2))
      (((y - s * ρ * z1) * (ρ * y - s * z1)) / (qStar * (1 - ρ ^ 2) ^ 2))
    linarith
  rw [corrKernelDG, abs_mul]
  refine (mul_le_mul hpref (abs_corrKernelG_le hq hρ (z1 := z1) (y := y)) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  ring

private lemma integral_gaussian_pair_eq_G {qStar ρ : ℝ} (hq : 0 < qStar)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (ψ1 ψ2 : ℝ → ℝ) :
    (∫ z1 : ℝ, (∫ z2 : ℝ, ψ1 (√qStar * z1) * ψ2 (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2))
      ∂gaussianReal 0 1) ∂gaussianReal 0 1) =
    ∫ z1 : ℝ, ∫ y : ℝ, ψ1 (√qStar * z1) * ψ2 y * corrKernelG qStar ρ z1 y := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = qStar := Real.sq_sqrt hq.le
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsqrt_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1mρ
  set c := s * √(1 - ρ ^ 2)
  have hc_pos : 0 < c := mul_pos hs_pos hsqrt_pos
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun z1 ↦ ?_)
  dsimp only
  rw [smul_eq_mul, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← MeasureTheory.integral_const_mul]
  have hshift :
      (∫ y : ℝ, ψ1 (s * z1) * ψ2 y * corrKernelG qStar ρ z1 y) =
      ∫ y : ℝ, ψ1 (s * z1) * ψ2 (s * ρ * z1 + y) *
        corrKernelG qStar ρ z1 (s * ρ * z1 + y) :=
    (MeasureTheory.integral_add_left_eq_self
      (fun y : ℝ ↦ ψ1 (s * z1) * ψ2 y * corrKernelG qStar ρ z1 y)
      (s * ρ * z1)).symm
  rw [hshift]
  have hscale :
      (∫ z2 : ℝ, ψ1 (s * z1) * ψ2 (s * ρ * z1 + c * z2) *
        corrKernelG qStar ρ z1 (s * ρ * z1 + c * z2)) =
      c⁻¹ * ∫ y : ℝ, ψ1 (s * z1) * ψ2 (s * ρ * z1 + y) *
        corrKernelG qStar ρ z1 (s * ρ * z1 + y) := by
    have h := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ ψ1 (s * z1) * ψ2 (s * ρ * z1 + y) *
        corrKernelG qStar ρ z1 (s * ρ * z1 + y)) c
    simpa [abs_of_pos hc_pos, smul_eq_mul] using h
  rw [← mul_inv_cancel_left₀ hc_pos.ne'
    (∫ y : ℝ, ψ1 (s * z1) * ψ2 (s * ρ * z1 + y) *
      corrKernelG qStar ρ z1 (s * ρ * z1 + y)), ← hscale,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z2 ↦ ?_)
  dsimp only
  have harg : s * ρ * z1 + c * z2 = s * (ρ * z1 + √(1 - ρ ^ 2) * z2) := by
    simp only [c]; ring
  rw [harg]
  have hgauss : gaussianPDFReal 0 1 z1 * gaussianPDFReal 0 1 z2 =
      c * corrKernelG qStar ρ z1 (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) := by
    simp only [gaussianPDFReal_zero_one_apply, corrKernelG, c]
    have hexp_eq :
        -z1 ^ 2 / 2 + -z2 ^ 2 / 2 =
          -((s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ^ 2 -
            2 * s * ρ * (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) * z1 + qStar * z1 ^ 2) /
          (2 * qStar * (1 - ρ ^ 2)) := by
      have hsq1 : (√(1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1mρ.le
      have hnum_eq :
          (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ^ 2 -
              2 * s * ρ * (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) * z1 + qStar * z1 ^ 2 =
            qStar * (1 - ρ ^ 2) * (z1 ^ 2 + z2 ^ 2) := by
        calc
          (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ^ 2 -
              2 * s * ρ * (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) * z1 + qStar * z1 ^ 2
            = s ^ 2 * ((ρ * z1 + √(1 - ρ ^ 2) * z2) ^ 2 -
                2 * ρ * (ρ * z1 + √(1 - ρ ^ 2) * z2) * z1) + qStar * z1 ^ 2 := by ring
          _ = qStar * (ρ ^ 2 * z1 ^ 2 + (√(1 - ρ ^ 2)) ^ 2 * z2 ^ 2 - 2 * ρ ^ 2 * z1 ^ 2) +
                qStar * z1 ^ 2 := by
              rw [hs_sq]; ring
          _ = qStar * (1 - ρ ^ 2) * (z1 ^ 2 + z2 ^ 2) := by
              rw [hsq1]; ring
      rw [hnum_eq]
      field_simp [hq.ne', h1mρ.ne']
      ring
    have hsqrt_pi : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    calc
      Real.exp (-z1 ^ 2 / 2) / √(2 * Real.pi) * (Real.exp (-z2 ^ 2 / 2) / √(2 * Real.pi))
        = (Real.exp (-z1 ^ 2 / 2) * Real.exp (-z2 ^ 2 / 2)) /
            (√(2 * Real.pi) * √(2 * Real.pi)) := by
          ring
      _ = Real.exp (-z1 ^ 2 / 2 + -z2 ^ 2 / 2) / (2 * Real.pi) := by rw [Real.exp_add, hsqrt_pi]
      _ = s * √(1 - ρ ^ 2) *
          ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
            Real.exp (-((s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ^ 2 -
              2 * s * ρ * (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) * z1 + qStar * z1 ^ 2) /
              (2 * qStar * (1 - ρ ^ 2)))) := by
          rw [hexp_eq]
          field_simp [hs_pos.ne', hsqrt_pos.ne', hpi_ne]
  simp only [smul_eq_mul]
  calc
    gaussianPDFReal 0 1 z1 *
        (gaussianPDFReal 0 1 z2 * (ψ1 (s * z1) * ψ2 (s * (ρ * z1 + √(1 - ρ ^ 2) * z2))))
      = ψ1 (s * z1) * ψ2 (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) *
          (gaussianPDFReal 0 1 z1 * gaussianPDFReal 0 1 z2) := by ring
    _ = c * (ψ1 (s * z1) * ψ2 (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) *
          corrKernelG qStar ρ z1 (s * (ρ * z1 + √(1 - ρ ^ 2) * z2))) := by
        rw [hgauss]; ring

private lemma integrable_prod_mul_corrKernelG {qStar ρ A₁ A₂ : ℝ} {k₁ k₂ : ℕ}
    (hq : 0 < qStar) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {ψ₁ ψ₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable ψ₁ volume) (hm₂ : AEStronglyMeasurable ψ₂ volume)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hb₁ : ∀ z1, |ψ₁ z1| ≤ A₁ * (1 + |z1|) ^ k₁)
    (hb₂ : ∀ y, |ψ₂ y| ≤ A₂ * (1 + |y|) ^ k₂) :
    Integrable (fun p : ℝ × ℝ ↦ ψ₁ p.1 * ψ₂ p.2 * corrKernelG qStar ρ p.1 p.2)
      (volume.prod volume) := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set C := (1 / (2 * Real.pi * √qStar * √(1 - ρ ^ 2))) * A₁ * A₂
  have hint1 : Integrable (fun z1 : ℝ ↦ C * ((1 + |z1|) ^ k₁ * Real.exp (-(1 / 4) * z1 ^ 2))) :=
    (integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / 4) (by norm_num) k₁).const_mul C
  have hint2 : Integrable (fun y : ℝ ↦ (1 + |y|) ^ k₂ * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) :=
    integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / (4 * qStar)) (by positivity) k₂
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ψ₁ p.1 * ψ₂ p.2 * corrKernelG qStar ρ p.1 p.2) (volume.prod volume) :=
    (hm₁.comp_fst.mul hm₂.comp_snd).mul (continuous_corrKernelG qStar ρ).aestronglyMeasurable
  refine (hint1.mul_prod hint2).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hG := abs_corrKernelG_le hq hρ (z1 := p.1) (y := p.2)
  have h12 : |ψ₁ p.1| * |ψ₂ p.2| ≤ (A₁ * (1 + |p.1|) ^ k₁) * (A₂ * (1 + |p.2|) ^ k₂) :=
    mul_le_mul (hb₁ p.1) (hb₂ p.2) (abs_nonneg _) (by positivity)
  refine (mul_le_mul h12 hG (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [C]; ring

private lemma integrable_prod_mul_corrKernelH {qStar ρ A₁ A₂ : ℝ} {k₁ k₂ : ℕ}
    (hq : 0 < qStar) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {ψ₁ ψ₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable ψ₁ volume) (hm₂ : AEStronglyMeasurable ψ₂ volume)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hb₁ : ∀ z1, |ψ₁ z1| ≤ A₁ * (1 + |z1|) ^ k₁)
    (hb₂ : ∀ y, |ψ₂ y| ≤ A₂ * (1 + |y|) ^ k₂) :
    Integrable (fun p : ℝ × ℝ ↦ ψ₁ p.1 * ψ₂ p.2 * corrKernelH qStar ρ p.1 p.2)
      (volume.prod volume) := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set C := ((1 + √qStar) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) * A₁ * A₂
  have hint1 :
      Integrable (fun z1 : ℝ ↦ C * ((1 + |z1|) ^ (k₁ + 1) * Real.exp (-(1 / 4) * z1 ^ 2))) :=
    (integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / 4) (by norm_num) (k₁ + 1)).const_mul C
  have hint2 :
      Integrable (fun y : ℝ ↦ (1 + |y|) ^ (k₂ + 1) * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) :=
    integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / (4 * qStar)) (by positivity) (k₂ + 1)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ψ₁ p.1 * ψ₂ p.2 * corrKernelH qStar ρ p.1 p.2) (volume.prod volume) :=
    (hm₁.comp_fst.mul hm₂.comp_snd).mul (continuous_corrKernelH qStar ρ).aestronglyMeasurable
  refine (hint1.mul_prod hint2).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hH := abs_corrKernelH_le hq hρ (z1 := p.1) (y := p.2)
  have h12 : |ψ₁ p.1| * |ψ₂ p.2| ≤ (A₁ * (1 + |p.1|) ^ k₁) * (A₂ * (1 + |p.2|) ^ k₂) :=
    mul_le_mul (hb₁ p.1) (hb₂ p.2) (abs_nonneg _) (by positivity)
  refine (mul_le_mul h12 hH (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [C, pow_succ]
  ring

private lemma integrable_prod_mul_corrKernelDG {qStar ρ A₁ A₂ : ℝ} {k₁ k₂ : ℕ}
    (hq : 0 < qStar) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {ψ₁ ψ₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable ψ₁ volume) (hm₂ : AEStronglyMeasurable ψ₂ volume)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hb₁ : ∀ z1, |ψ₁ z1| ≤ A₁ * (1 + |z1|) ^ k₁)
    (hb₂ : ∀ y, |ψ₂ y| ≤ A₂ * (1 + |y|) ^ k₂) :
    Integrable (fun p : ℝ × ℝ ↦ ψ₁ p.1 * ψ₂ p.2 * corrKernelDG qStar ρ p.1 p.2)
      (volume.prod volume) := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set C :=
    ((1 / (1 - ρ ^ 2) + (1 + √qStar) ^ 2 / (qStar * (1 - ρ ^ 2) ^ 2)) /
      (2 * Real.pi * √qStar * √(1 - ρ ^ 2))) * A₁ * A₂
  have hint1 :
      Integrable (fun z1 : ℝ ↦ C * ((1 + |z1|) ^ (k₁ + 2) * Real.exp (-(1 / 4) * z1 ^ 2))) :=
    (integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / 4) (by norm_num) (k₁ + 2)).const_mul C
  have hint2 :
      Integrable (fun y : ℝ ↦ (1 + |y|) ^ (k₂ + 2) * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) :=
    integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / (4 * qStar)) (by positivity) (k₂ + 2)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ψ₁ p.1 * ψ₂ p.2 * corrKernelDG qStar ρ p.1 p.2) (volume.prod volume) :=
    (hm₁.comp_fst.mul hm₂.comp_snd).mul (continuous_corrKernelDG qStar ρ).aestronglyMeasurable
  refine (hint1.mul_prod hint2).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hDG := abs_corrKernelDG_le hq hρ (z1 := p.1) (y := p.2)
  have h12 : |ψ₁ p.1| * |ψ₂ p.2| ≤ (A₁ * (1 + |p.1|) ^ k₁) * (A₂ * (1 + |p.2|) ^ k₂) :=
    mul_le_mul (hb₁ p.1) (hb₂ p.2) (abs_nonneg _) (by positivity)
  refine (mul_le_mul h12 hDG (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [C, pow_add, pow_two]
  ring

/-- Price's identity for piecewise-$C^1$ activations: for $q^* > 0$, $\rho \in (0, 1)$, and
continuous $\phi$ that is differentiable outside a finite set $S$ with bounded derivative, the
correlation inner integral is differentiable at $\rho$ with derivative equal to $q^*$ times the
correlation expectation of $\phi'$. -/
theorem hasDerivAt_correlationInner_Ioo {φ : ℝ → ℝ} {qStar M₁ : ℝ}
    (hq : 0 < qStar) (S : Finset ℝ) (hc0 : Continuous φ)
    (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x) (hM1 : ∀ x, |deriv φ x| ≤ M₁)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ z1 : ℝ,
        (∫ z2 : ℝ, φ (√qStar * z1) * φ (√qStar * (t * z1 + √(1 - t ^ 2) * z2))
          ∂gaussianReal 0 1) ∂gaussianReal 0 1)
      (qStar * ∫ z1 : ℝ,
        (∫ z2 : ℝ, deriv φ (√qStar * z1) *
          deriv φ (√qStar * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ∂gaussianReal 0 1)
          ∂gaussianReal 0 1) ρ := by
  set s := √qStar
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_sq : s ^ 2 = qStar := Real.sq_sqrt hq.le
  set K₁ := |M₁|
  have hK₁_nn : 0 ≤ K₁ := abs_nonneg M₁
  have hK₁ : ∀ x, |deriv φ x| ≤ K₁ := fun x ↦ (hM1 x).trans (le_abs_self M₁)
  set A₁ := |φ 0| + K₁ * s
  set A₂ := |φ 0| + K₁
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  have hφ_slin : ∀ z1, |φ (s * z1)| ≤ A₁ * (1 + |z1|) ^ 1 := fun z1 ↦ by
    have h := abs_apply_le_of_finite_deriv S hc0 hd hM1 (s * z1)
    rw [abs_mul, abs_of_pos hs_pos] at h
    rw [pow_one]
    nlinarith [abs_nonneg (φ 0), abs_nonneg z1]
  have hφ_lin : ∀ y, |φ y| ≤ A₂ * (1 + |y|) ^ 1 := fun y ↦ by
    have h := abs_apply_le_of_finite_deriv S hc0 hd hM1 y
    rw [pow_one]
    nlinarith [abs_nonneg (φ 0), abs_nonneg y]
  have hm_φs : AEStronglyMeasurable (fun z1 ↦ φ (s * z1)) volume :=
    (hc0.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hm_φ : AEStronglyMeasurable φ volume := hc0.aestronglyMeasurable
  have hm_dφs : AEStronglyMeasurable (fun z1 ↦ s * deriv φ (s * z1)) volume :=
    (measurable_const.mul ((measurable_deriv φ).comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hm_dφ : AEStronglyMeasurable (deriv φ) volume :=
    (measurable_deriv φ).aestronglyMeasurable
  have hdφs_bnd : ∀ z1, |s * deriv φ (s * z1)| ≤ (s * K₁) * (1 + |z1|) ^ 0 := fun z1 ↦ by
    rw [pow_zero, mul_one, abs_mul, abs_of_pos hs_pos]
    exact mul_le_mul_of_nonneg_left (hK₁ _) hs_pos.le
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set sBall := Set.Ioo (ρ / 2) ((1 + ρ) / 2)
  have hsBall_mem : sBall ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith [hρ.1]) (by linarith [hρ.2])
  have hsBall_sub : sBall ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [hρ.1, ht.1], by linarith [hρ.2, ht.2]⟩
  set δ := (1 - ρ) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hρ.2]
  have hsBall_denom : ∀ t ∈ sBall, δ ≤ 1 - t ^ 2 := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [hρ.1, ht.1]
    have ht1 : δ ≤ 1 - t := by dsimp only [δ]; linarith [ht.2]
    nlinarith
  set C_DG := (1 / δ + (1 + s) ^ 2 / (qStar * δ ^ 2)) / (2 * Real.pi * s * √δ)
  set C_bnd := C_DG * A₁ * A₂
  set bnd : ℝ × ℝ → ℝ := fun p ↦
    (C_bnd * ((1 + |p.1|) ^ 3 * Real.exp (-(1 / 4) * p.1 ^ 2))) *
      ((1 + |p.2|) ^ 3 * Real.exp (-(1 / (4 * qStar)) * p.2 ^ 2))
  have hbnd_int : Integrable bnd (volume.prod volume) :=
    ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / 4) (by norm_num) 3).const_mul
      C_bnd).mul_prod
      (integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / (4 * qStar)) (by positivity) 3)
  set F : ℝ → ℝ × ℝ → ℝ := fun t p ↦ φ (s * p.1) * φ p.2 * corrKernelG qStar t p.1 p.2
  set F' : ℝ → ℝ × ℝ → ℝ := fun t p ↦ φ (s * p.1) * φ p.2 * corrKernelDG qStar t p.1 p.2
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.prod volume) := fun t ↦
    (hm_φs.comp_fst.mul hm_φ.comp_snd).mul (continuous_corrKernelG qStar t).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.prod volume) :=
    (hm_φs.comp_fst.mul hm_φ.comp_snd).mul (continuous_corrKernelDG qStar ρ).aestronglyMeasurable
  have hρ' : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hF0_int : Integrable (F ρ) (volume.prod volume) :=
    integrable_prod_mul_corrKernelG hq hρ' hm_φs hm_φ hA₁_nn hA₂_nn hφ_slin hφ_lin
  have hF'0_int : Integrable (F' ρ) (volume.prod volume) :=
    integrable_prod_mul_corrKernelDG hq hρ' hm_φs hm_φ hA₁_nn hA₂_nn hφ_slin hφ_lin
  have h_bound : ∀ᵐ p ∂(volume.prod volume), ∀ t ∈ sBall, ‖F' t p‖ ≤ bnd p := by
    refine ae_of_all _ fun p t ht ↦ ?_
    have ht_Ioo := hsBall_sub ht
    have ht_Ioo' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht_Ioo.1], ht_Ioo.2⟩
    have hden : δ ≤ 1 - t ^ 2 := hsBall_denom t ht
    have hsqrt_le : √δ ≤ √(1 - t ^ 2) := Real.sqrt_le_sqrt hden
    have hC_le :
        (1 / (1 - t ^ 2) + (1 + s) ^ 2 / (qStar * (1 - t ^ 2) ^ 2)) /
            (2 * Real.pi * s * √(1 - t ^ 2)) ≤ C_DG := by
      have h1 : 1 / (1 - t ^ 2) ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos hden
      have h2 : (1 + s) ^ 2 / (qStar * (1 - t ^ 2) ^ 2) ≤ (1 + s) ^ 2 / (qStar * δ ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        gcongr
      have h3 : 2 * Real.pi * s * √δ ≤ 2 * Real.pi * s * √(1 - t ^ 2) := by gcongr
      exact div_le_div₀ (by positivity) (add_le_add h1 h2) (by positivity) h3
    have hDG := abs_corrKernelDG_le hq ht_Ioo' (z1 := p.1) (y := p.2)
    have h12 : |φ (s * p.1) * φ p.2| ≤ (A₁ * (1 + |p.1|) ^ 1) * (A₂ * (1 + |p.2|) ^ 1) := by
      rw [abs_mul]
      exact mul_le_mul (hφ_slin p.1) (hφ_lin p.2) (abs_nonneg _) (by positivity)
    have hprod_le : |F' t p| ≤
        (A₁ * (1 + |p.1|) ^ 1 * (A₂ * (1 + |p.2|) ^ 1)) *
          (C_DG * (((1 + |p.2|) ^ 2 * Real.exp (-(1 / (4 * qStar)) * p.2 ^ 2)) *
            ((1 + |p.1|) ^ 2 * Real.exp (-(1 / 4) * p.1 ^ 2)))) := by
      rw [show F' t p = (φ (s * p.1) * φ p.2) * corrKernelDG qStar t p.1 p.2 from rfl, abs_mul]
      exact mul_le_mul h12 (hDG.trans (mul_le_mul_of_nonneg_right hC_le (by positivity)))
        (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    refine hprod_le.trans_eq ?_
    simp only [bnd, C_bnd, pow_one]
    ring
  have h_diff : ∀ᵐ p ∂(volume.prod volume), ∀ t ∈ sBall, HasDerivAt (F · p) (F' t p) t := by
    refine ae_of_all _ fun p t ht ↦ ?_
    have ht_Ioo := hsBall_sub ht
    have ht_Ioo' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht_Ioo.1], ht_Ioo.2⟩
    simpa [F, F'] using (hasDerivAt_corrKernelG_rho hq ht_Ioo' (z1 := p.1) (y := p.2)).const_mul
      (φ (s * p.1) * φ p.2)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsBall_mem
    (Filter.Eventually.of_forall hF_meas) hF0_int hF'_meas h_bound hbnd_int h_diff).2
  have hcongr :
      (fun t : ℝ ↦ ∫ z1 : ℝ,
        (∫ z2 : ℝ, φ (s * z1) * φ (s * (t * z1 + √(1 - t ^ 2) * z2))
          ∂gaussianReal 0 1) ∂gaussianReal 0 1) =ᶠ[𝓝 ρ]
        fun t : ℝ ↦ ∫ p : ℝ × ℝ, F t p ∂(volume.prod volume) := by
    filter_upwards [hsBall_mem] with t ht
    have ht_Ioo := hsBall_sub ht
    have ht_Ioo' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht_Ioo.1], ht_Ioo.2⟩
    have hFt_int : Integrable (F t) (volume.prod volume) :=
      integrable_prod_mul_corrKernelG hq ht_Ioo' hm_φs hm_φ hA₁_nn hA₂_nn hφ_slin hφ_lin
    rw [integral_gaussian_pair_eq_G hq ht_Ioo φ φ, ← MeasureTheory.integral_prod (F t) hFt_int]
  have hd_prod :
      HasDerivAt
        (fun t : ℝ ↦ ∫ z1 : ℝ,
          (∫ z2 : ℝ, φ (s * z1) * φ (s * (t * z1 + √(1 - t ^ 2) * z2))
            ∂gaussianReal 0 1) ∂gaussianReal 0 1)
        (∫ p : ℝ × ℝ, F' ρ p ∂(volume.prod volume)) ρ :=
    hparam.congr_of_eventuallyEq hcongr
  set S₁ : Finset ℝ := S.image (· / s)
  have hIBP_z1 : ∀ y : ℝ,
      (∫ z1 : ℝ, φ (s * z1) * corrKernelDG qStar ρ z1 y) =
        - ∫ z1 : ℝ, (s * deriv φ (s * z1)) * corrKernelH qStar ρ z1 y := by
    intro y
    have hf_cont : Continuous (fun z1 : ℝ ↦ φ (s * z1)) :=
      hc0.comp (continuous_const.mul continuous_id)
    have hf_diff : ∀ z1 ∉ S₁,
        HasDerivAt (fun z1' : ℝ ↦ φ (s * z1')) (s * deriv φ (s * z1)) z1 := by
      intro z1 hz1
      have hs_ne : s * z1 ∉ S := fun hmem ↦ hz1 (Finset.mem_image.mpr
        ⟨s * z1, hmem, mul_div_cancel_left₀ z1 hs_pos.ne'⟩)
      have hlin : HasDerivAt (fun z1' : ℝ ↦ s * z1') s z1 := by
        simpa using (hasDerivAt_id' z1).const_mul s
      exact ((hd _ hs_ne).hasDerivAt.comp z1 hlin).congr_deriv (mul_comm _ _)
    have hg_diff : ∀ z1 : ℝ,
        HasDerivAt (fun z1' ↦ corrKernelH qStar ρ z1' y) (corrKernelDG qStar ρ z1 y) z1 :=
      fun z1 ↦ hasDerivAt_corrKernelH_z1 hq hρ'
    have hH_bnd : ∀ z1 : ℝ, |φ (s * z1) * corrKernelH qStar ρ z1 y| ≤
        (A₁ * ((1 + s) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) *
          ((1 + |y|) * Real.exp (-(1 / (4 * qStar)) * y ^ 2))) *
          ((1 + |z1|) ^ 2 * Real.exp (-(1 / 4) * z1 ^ 2)) := fun z1 ↦ by
      rw [abs_mul]
      refine (mul_le_mul (hφ_slin z1) (abs_corrKernelH_le hq hρ' (z1 := z1) (y := y))
        (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hlim_top : Tendsto (fun z1 : ℝ ↦ φ (s * z1) * corrKernelH qStar ρ z1 y) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun z1 ↦ (Real.norm_eq_abs _).le.trans (hH_bnd z1))
          ?_)
      simpa using (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atTop (a := 1 / 4) (by norm_num)
        2).const_mul _
    have hlim_bot : Tendsto (fun z1 : ℝ ↦ φ (s * z1) * corrKernelH qStar ρ z1 y) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun z1 ↦ (Real.norm_eq_abs _).le.trans (hH_bnd z1))
          ?_)
      simpa using (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atBot (a := 1 / 4) (by norm_num)
        2).const_mul _
    have hcont_DG : Continuous fun z1 ↦ corrKernelDG qStar ρ z1 y :=
      (continuous_corrKernelDG qStar ρ).comp (continuous_id.prodMk continuous_const)
    have hfg'_int : Integrable (fun z1 : ℝ ↦ φ (s * z1) * corrKernelDG qStar ρ z1 y) := by
      refine ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / 4) (by norm_num)
        3).const_mul (A₁ * ((1 / (1 - ρ ^ 2) + (1 + s) ^ 2 / (qStar * (1 - ρ ^ 2) ^ 2)) /
          (2 * Real.pi * s * √(1 - ρ ^ 2))) *
          ((1 + |y|) ^ 2 * Real.exp (-(1 / (4 * qStar)) * y ^ 2)))).mono'
        (hm_φs.mul hcont_DG.aestronglyMeasurable) (ae_of_all _ fun z1 ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hφ_slin z1) (abs_corrKernelDG_le hq hρ') (abs_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    have hcont_H : Continuous fun z1 ↦ corrKernelH qStar ρ z1 y :=
      (continuous_corrKernelH qStar ρ).comp (continuous_id.prodMk continuous_const)
    have hf'g_int :
        Integrable (fun z1 : ℝ ↦ (s * deriv φ (s * z1)) * corrKernelH qStar ρ z1 y) := by
      refine ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / 4) (by norm_num)
        1).const_mul ((s * K₁) * ((1 + s) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) *
          ((1 + |y|) * Real.exp (-(1 / (4 * qStar)) * y ^ 2)))).mono'
        (hm_dφs.mul hcont_H.aestronglyMeasurable) (ae_of_all _ fun z1 ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hdφs_bnd z1) (abs_corrKernelH_le hq hρ') (abs_nonneg _)
        (by positivity)).trans_eq ?_
      simp only [pow_zero, pow_one, mul_one]; ring
    exact integral_mul_deriv_eq_neg_integral_deriv_mul_of_finite S₁ hf_cont hf_diff hg_diff
      hlim_bot hlim_top hf'g_int hfg'_int
  have hIBP_y : ∀ z1 : ℝ,
      (∫ y : ℝ, φ y * corrKernelH qStar ρ z1 y) =
        - ∫ y : ℝ, deriv φ y * (s * corrKernelG qStar ρ z1 y) := by
    intro z1
    have hf_diff : ∀ y ∉ S, HasDerivAt φ (deriv φ y) y := fun y hy ↦ (hd y hy).hasDerivAt
    have hg_diff : ∀ y : ℝ,
        HasDerivAt (fun y' ↦ s * corrKernelG qStar ρ z1 y') (corrKernelH qStar ρ z1 y) y :=
      fun y ↦ hasDerivAt_corrKernelG_y hq hρ'
    have hG_bnd : ∀ y : ℝ, |φ y * (s * corrKernelG qStar ρ z1 y)| ≤
        (A₂ * s * (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) * Real.exp (-(1 / 4) * z1 ^ 2)) *
          ((1 + |y|) ^ 1 * Real.exp (-(1 / (4 * qStar)) * y ^ 2)) := fun y ↦ by
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have h3 : s * |corrKernelG qStar ρ z1 y| ≤
          s * ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
            (Real.exp (-(1 / (4 * qStar)) * y ^ 2) * Real.exp (-(1 / 4) * z1 ^ 2))) :=
        mul_le_mul_of_nonneg_left (abs_corrKernelG_le hq hρ' (z1 := z1) (y := y)) hs_pos.le
      refine (mul_le_mul (hφ_lin y) h3 (by positivity) (by positivity)).trans_eq ?_
      simp only [pow_one]; ring
    have hlim_top : Tendsto (fun y : ℝ ↦ φ y * (s * corrKernelG qStar ρ z1 y)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ (Real.norm_eq_abs _).le.trans (hG_bnd y)) ?_)
      simpa using (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atTop (a := 1 / (4 * qStar))
        (by positivity) 1).const_mul _
    have hlim_bot : Tendsto (fun y : ℝ ↦ φ y * (s * corrKernelG qStar ρ z1 y)) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ (Real.norm_eq_abs _).le.trans (hG_bnd y)) ?_)
      simpa using (tendsto_one_add_abs_pow_mul_exp_neg_mul_sq_atBot (a := 1 / (4 * qStar))
        (by positivity) 1).const_mul _
    have hcont_H : Continuous fun y ↦ corrKernelH qStar ρ z1 y :=
      (continuous_corrKernelH qStar ρ).comp (continuous_const.prodMk continuous_id)
    have hfg'_int : Integrable (fun y : ℝ ↦ φ y * corrKernelH qStar ρ z1 y) := by
      refine ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq (a := 1 / (4 * qStar))
        (by positivity) 2).const_mul
        (A₂ * ((1 + s) / (2 * Real.pi * qStar * (1 - ρ ^ 2) * √(1 - ρ ^ 2))) *
          ((1 + |z1|) * Real.exp (-(1 / 4) * z1 ^ 2)))).mono'
        (hm_φ.mul hcont_H.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hφ_lin y) (abs_corrKernelH_le hq hρ') (abs_nonneg _)
        (by positivity)).trans_eq ?_
      simp only [pow_one, pow_two]; ring
    have hcont_G : Continuous fun y ↦ s * corrKernelG qStar ρ z1 y :=
      continuous_const.mul
        ((continuous_corrKernelG qStar ρ).comp (continuous_const.prodMk continuous_id))
    have hf'g_int : Integrable (fun y : ℝ ↦ deriv φ y * (s * corrKernelG qStar ρ z1 y)) := by
      refine ((integrable_exp_neg_mul_sq (b := 1 / (4 * qStar)) (by positivity)).const_mul
        (K₁ * s * (1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
          Real.exp (-(1 / 4) * z1 ^ 2))).mono'
        (hm_dφ.mul hcont_G.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs_pos]
      have hG := abs_corrKernelG_le hq hρ' (z1 := z1) (y := y)
      have h12 : |deriv φ y| * (s * |corrKernelG qStar ρ z1 y|) ≤
          K₁ * (s * ((1 / (2 * Real.pi * s * √(1 - ρ ^ 2))) *
            (Real.exp (-(1 / (4 * qStar)) * y ^ 2) * Real.exp (-(1 / 4) * z1 ^ 2)))) :=
        mul_le_mul (hK₁ y) (mul_le_mul_of_nonneg_left hG hs_pos.le) (by positivity) hK₁_nn
      exact h12.trans_eq (by ring)
    exact integral_mul_deriv_eq_neg_integral_deriv_mul_of_finite S hc0 hf_diff hg_diff
      hlim_bot hlim_top hf'g_int hfg'_int
  have hH_prod_int : Integrable
      (fun p : ℝ × ℝ ↦ (s * deriv φ (s * p.1)) * φ p.2 * corrKernelH qStar ρ p.1 p.2)
      (volume.prod volume) :=
    integrable_prod_mul_corrKernelH hq hρ' hm_dφs hm_φ (mul_nonneg hs_pos.le hK₁_nn) hA₂_nn
      hdφs_bnd hφ_lin
  have hswap :
      (∫ y : ℝ, ∫ z1 : ℝ, (s * deriv φ (s * z1)) * φ y * corrKernelH qStar ρ z1 y) =
        ∫ z1 : ℝ, ∫ y : ℝ, (s * deriv φ (s * z1)) * φ y * corrKernelH qStar ρ z1 y :=
    (MeasureTheory.integral_prod_symm _ hH_prod_int).symm.trans
      (MeasureTheory.integral_prod _ hH_prod_int)
  have hG_id :
      (∫ p : ℝ × ℝ, F' ρ p ∂(volume.prod volume)) =
        qStar * ∫ z1 : ℝ,
          (∫ z2 : ℝ, deriv φ (s * z1) *
            deriv φ (s * (ρ * z1 + √(1 - ρ ^ 2) * z2)) ∂gaussianReal 0 1)
            ∂gaussianReal 0 1 := by
    rw [MeasureTheory.integral_prod_symm (F' ρ) hF'0_int]
    have h1 :
        (∫ y : ℝ, ∫ z1 : ℝ, F' ρ (z1, y)) =
          ∫ y : ℝ, φ y * (- ∫ z1 : ℝ, (s * deriv φ (s * z1)) * corrKernelH qStar ρ z1 y) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [F']
      rw [show (fun z1 : ℝ ↦ φ (s * z1) * φ y * corrKernelDG qStar ρ z1 y) =
          fun z1 ↦ φ y * (φ (s * z1) * corrKernelDG qStar ρ z1 y) by ext; ring,
        MeasureTheory.integral_const_mul, hIBP_z1 y]
    have h2 :
        (∫ y : ℝ, φ y * (- ∫ z1 : ℝ, (s * deriv φ (s * z1)) * corrKernelH qStar ρ z1 y)) =
          - ∫ y : ℝ, ∫ z1 : ℝ, (s * deriv φ (s * z1)) * φ y * corrKernelH qStar ρ z1 y := by
      rw [← MeasureTheory.integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [mul_neg, neg_inj, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z1 ↦ ?_)
      dsimp only; ring
    have h3 :
        (- ∫ z1 : ℝ, ∫ y : ℝ, (s * deriv φ (s * z1)) * φ y * corrKernelH qStar ρ z1 y) =
          qStar * ∫ z1 : ℝ, ∫ y : ℝ, deriv φ (s * z1) * deriv φ y * corrKernelG qStar ρ z1 y := by
      have hsub :
          (∫ z1 : ℝ, ∫ y : ℝ, (s * deriv φ (s * z1)) * φ y * corrKernelH qStar ρ z1 y) =
            - (qStar * ∫ z1 : ℝ, ∫ y : ℝ,
                deriv φ (s * z1) * deriv φ y * corrKernelG qStar ρ z1 y) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
        refine integral_congr_ae (ae_of_all _ fun z1 ↦ ?_)
        dsimp only
        have hpull :
            (∫ y : ℝ, (s * deriv φ (s * z1)) * φ y * corrKernelH qStar ρ z1 y) =
              (s * deriv φ (s * z1)) * ∫ y : ℝ, φ y * corrKernelH qStar ρ z1 y := by
          rw [← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; ring
        rw [hpull, hIBP_y z1, mul_neg, neg_inj, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← hs_sq]; ring
      rw [hsub, neg_neg]
    rw [h1, h2, hswap, h3, integral_gaussian_pair_eq_G hq hρ (deriv φ) (deriv φ)]
  exact hG_id ▸ hd_prod

end Papers.arxiv_2602_05779

end

end
