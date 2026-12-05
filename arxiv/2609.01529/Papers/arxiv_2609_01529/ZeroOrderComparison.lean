module

public import Papers.arxiv_2609_01529.DissociatedZeroOrder
public import Papers.arxiv_2609_01529.PositiveOrderComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zeroth-Order Rényi Entropy Comparisons and Anti-Concentration Consequences

This module formalizes the logarithmic comparisons between zeroth-order (Hartley) and
infinity-order (min-) Rényi entropies for weighted sums of independent symmetric Bernoulli random
variables, together with their anti-concentration versus subset-sum range consequence, from
Jiange Li, *Multiplicative comparisons of Rényi entropies for weighted Bernoulli sums*
(`main.tex`).

Given $w \in \mathbb{R}^n$ with $m = |\{i : w_i \ne 0\}|$ and $S_w = \sum_{i=1}^n w_i X_i$ for $X$
uniformly distributed on $\{0, 1\}^n$:
1. Every attained subset sum has probability at least $2^{-m}$, yielding the subcritical
   interpolation inequality $H_0(S_w) \le (1 - \alpha) H_\alpha(S_w) + \alpha m \log 2$ for
   $\alpha \in (0, 1)$.
2. Selecting $\alpha = H_\infty(S_w) / (m \log 2)$ when $H_\infty(S_w) < (m \log 2) / 2$ and
   applying the positive-order dyadic doubling comparison establishes
   $H_0(S_w) \le \bigl(2 + \log_2(m \log 2 / H_\infty(S_w))\bigr) H_\infty(S_w)$.
3. Combining this bound with the maximal-dissociated bound
   $H_0(S_w) \le \log_2(m + 1) H_\infty(S_w)$ yields the main zeroth-order comparison
   $H_0(S_w) \le C(w) H_\infty(S_w)$.
4. As an anti-concentration consequence, $\rho(w) \ge e^{-\varepsilon n}$ ($\varepsilon > 0$)
   implies $|\mathcal{R}(w)| \le e^{\delta(\varepsilon) n}$ with
   $\delta(\varepsilon) = O(\varepsilon \log(1 / \varepsilon))$ as $\varepsilon \to 0^+$.

## Main declarations

- `ProbabilityTheory.pmfRenyiEntropyReal_zero_le_interp`,
  `ProbabilityTheory.one_le_nonzero_mul_log_two_div_top_of_ne_zero`.
- `ProbabilityTheory.pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top`,
  `ProbabilityTheory.renyiEntropyRVReal_zero_le_two_add_logb_mul_top`.
- `ProbabilityTheory.zeroOrderComparisonFactor`,
  `ProbabilityTheory.pmfRenyiEntropyReal_zero_le_zeroOrderComparisonFactor_mul_top`,
  `ProbabilityTheory.renyiEntropyRVReal_zero_le_zeroOrderComparisonFactor_mul_top`.
- `ProbabilityTheory.subsetSumEntropyDelta`, `ProbabilityTheory.subsetSumEntropyDelta_nonneg`,
  `ProbabilityTheory.card_subsetSumRange_le_exp_subsetSumEntropyDelta`,
  `ProbabilityTheory.isBigO_subsetSumEntropyDelta`,
  `ProbabilityTheory.fin3_zeroOrderComparison_witness`.

## Source correspondence

In `main.tex`:
- `\label{eq:H0-interpolation}`: `pmfRenyiEntropyReal_zero_le_interp`,
  `one_le_nonzero_mul_log_two_div_top_of_ne_zero`.
- `\label{thm:zero-order-a}`, `\label{eq:log-loss}`:
  `pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top`,
  `renyiEntropyRVReal_zero_le_two_add_logb_mul_top`.
- `\label{thm:zero-order}`: `zeroOrderComparisonFactor`,
  `pmfRenyiEntropyReal_zero_le_zeroOrderComparisonFactor_mul_top`,
  `renyiEntropyRVReal_zero_le_zeroOrderComparisonFactor_mul_top`,
  `fin3_zeroOrderComparison_witness`.
- `\label{eq:rho-r}`, `\label{eq:delta}`: `subsetSumEntropyDelta`,
  `subsetSumEntropyDelta_nonneg`, `card_subsetSumRange_le_exp_subsetSumEntropyDelta`,
  `isBigO_subsetSumEntropyDelta`.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Finset Topology

namespace Papers.arxiv_2609_01529

namespace ProbabilityTheory
open _root_.ProbabilityTheory

section InterpolationAndLogLoss

/-- Subcritical interpolation bound between Hartley entropy and order-$\alpha$ Rényi entropy: for
$0 < \alpha < 1$ and $w : \mathrm{Fin}\,n \to \mathbb{R}$ with $m = |\{i : w_i \ne 0\}|$,
$H_0(S_w) \le (1 - \alpha) H_\alpha(S_w) + \alpha m \log 2$. -/
theorem pmfRenyiEntropyReal_zero_le_interp {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      (1 - α) *
          InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal α) (weightedBernoulliSumPMF w) +
        α * ({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2 := by
  let m : ℕ := {i : Fin n | w i ≠ 0}.ncard
  have hpoint : ∀ t ∈ subsetSumRange w,
      ((2 : ℝ)⁻¹ ^ m) ^ α ≤ subsetSumPMFApply w t ^ α := fun t ht ↦
    Real.rpow_le_rpow (by positivity) (two_zpow_neg_le_subsetSumPMFApply w t ht) hα0.le
  have hsum_ge : ((subsetSumRange w).card : ℝ) * ((2 : ℝ)⁻¹ ^ m) ^ α ≤
      ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hpoint
  have hcard_pos : 0 < ((subsetSumRange w).card : ℝ) :=
    Nat.cast_pos.mpr (subsetSumRange_nonempty w).card_pos
  have hpow_pos : 0 < ((2 : ℝ)⁻¹ ^ m) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hlog := Real.log_le_log (mul_pos hcard_pos hpow_pos) hsum_ge
  rw [Real.log_mul hcard_pos.ne' hpow_pos.ne', Real.log_rpow (by positivity),
    Real.log_pow, Real.log_inv] at hlog
  rw [pmfRenyiEntropyReal_zero_eq_log_card_subsetSumRange,
    pmfRenyiEntropyReal_ofReal_eq_sum_subsetSumRange w hα0 hα1.ne,
    ← mul_assoc (1 - α), mul_inv_cancel₀ (sub_pos.mpr hα1).ne', one_mul]
  change Real.log ((subsetSumRange w).card : ℝ) ≤
    Real.log (∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α) + α * (m : ℝ) * Real.log 2
  linarith

/-- Non-degeneracy guard for nonzero weight vectors $w \ne 0$: the min-entropy $H_\infty(S_w)$ is
strictly positive and the ratio $(m \log 2) / H_\infty(S_w)$ is at least $1$. -/
theorem one_le_nonzero_mul_log_two_div_top_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      1 ≤ (({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2) /
        InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) :=
  ⟨pmfRenyiEntropyReal_top_pos_of_ne_zero hw,
    (one_le_div (pmfRenyiEntropyReal_top_pos_of_ne_zero hw)).mpr
      (pmfRenyiEntropyReal_top_le_nonzero_mul_log_two w)⟩

private lemma dyadicDoublingSteps_le_logb_inv {α : ℝ} (hα0 : 0 < α) :
    (dyadicDoublingSteps α : ℝ) ≤ Real.logb 2 (1 / α) := by
  have hlt : (dyadicDoublingSteps α : ℝ) < Real.logb 2 (1 / (2 * α)) + 1 :=
    Int.ceil_lt_add_one _
  have hid : Real.logb 2 (1 / (2 * α)) + 1 = Real.logb 2 (1 / α) := by
    have hsplit : 1 / (2 * α) = (1 / α) / 2 := by field_simp [hα0.ne']
    rw [hsplit, Real.logb_div (div_pos one_pos hα0).ne' two_ne_zero,
      Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

/-- **Logarithmic-loss zeroth-order Rényi entropy comparison**: for every
$w : \mathrm{Fin}\,n \to \mathbb{R}$ with $m = |\{i : w_i \ne 0\}|$,
$H_0(S_w) \le \bigl(2 + \log_2(m \log 2 / H_\infty(S_w))\bigr) H_\infty(S_w)$. -/
theorem pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      (2 + Real.logb 2 ((({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2) /
        InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w))) *
        InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  by_cases hw : w = 0
  · subst hw; simp
  let m : ℕ := {i : Fin n | w i ≠ 0}.ncard
  let Htop : ℝ := InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)
  obtain ⟨hHtop_pos, hratio_ge1⟩ := one_le_nonzero_mul_log_two_div_top_of_ne_zero hw
  change InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
    (2 + Real.logb 2 (((m : ℝ) * Real.log 2) / Htop)) * Htop
  have hm_log_pos : 0 < (m : ℝ) * Real.log 2 :=
    hHtop_pos.trans_le (pmfRenyiEntropyReal_top_le_nonzero_mul_log_two w)
  by_cases hlarge : ((m : ℝ) * Real.log 2) / 2 ≤ Htop
  · have hlogb_nn : 0 ≤ Real.logb 2 (((m : ℝ) * Real.log 2) / Htop) :=
      Real.logb_nonneg (by norm_num) hratio_ge1
    have h0 := pmfRenyiEntropyReal_zero_le_nonzero_mul_log_two w
    change InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      (m : ℝ) * Real.log 2 at h0
    nlinarith
  · push Not at hlarge
    let α : ℝ := Htop / ((m : ℝ) * Real.log 2)
    have hα0 : 0 < α := div_pos hHtop_pos hm_log_pos
    have hα_half : α < 1 / 2 := by
      dsimp only [α]
      rw [div_lt_iff₀ hm_log_pos]
      linarith
    have hinterp := pmfRenyiEntropyReal_zero_le_interp hα0 (by linarith) w
    have hpos_ord := pmfRenyiEntropyReal_weightedBernoulliSum_le hα0 w
    rw [renyiPositiveOrderConst_of_lt_half hα_half] at hpos_ord
    have h1α_pos : 0 < 1 - α := by linarith
    have hscaled : (1 - α) *
        InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal α) (weightedBernoulliSumPMF w) ≤
          ((dyadicDoublingSteps α : ℝ) + 2 * (1 - (2 : ℝ) ^ dyadicDoublingSteps α * α)) * Htop := by
      have hm := mul_le_mul_of_nonneg_left hpos_ord h1α_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ h1α_pos.ne'] at hm
    have hrem_le : 2 * (1 - (2 : ℝ) ^ dyadicDoublingSteps α * α) ≤ 1 := by
      linarith [half_le_two_zpow_dyadicDoublingSteps_mul hα0]
    have hk_le : (dyadicDoublingSteps α : ℝ) ≤
        Real.logb 2 (((m : ℝ) * Real.log 2) / Htop) := by
      refine (dyadicDoublingSteps_le_logb_inv hα0).trans_eq ?_
      congr 1; dsimp only [α]; field_simp [hHtop_pos.ne', hm_log_pos.ne']
    have hαm : α * (m : ℝ) * Real.log 2 = Htop := by
      dsimp only [α]; rw [mul_assoc, div_mul_cancel₀ _ hm_log_pos.ne']
    change InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      (1 - α) * InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal α)
        (weightedBernoulliSumPMF w) + α * (m : ℝ) * Real.log 2 at hinterp
    nlinarith

/-- **Random-variable logarithmic-loss zeroth-order Rényi entropy comparison**: for $X$ uniformly
distributed on $\{0, 1\}^n$ under $\mathbb{P}$ and $w : \mathrm{Fin}\,n \to \mathbb{R}$ with
$m = |\{i : w_i \ne 0\}|$,
$H_0(\sum_i w_i X_i) \le \bigl(2 + \log_2(m \log 2 / H_\infty(\sum_i w_i X_i))\bigr)
H_\infty(\sum_i w_i X_i)$. -/
theorem renyiEntropyRVReal_zero_le_two_add_logb_mul_top
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : IsUniformZeroOneVec X «ℙ») (w : Fin n → ℝ) :
    InformationTheory.renyiEntropyRVReal 0 (fun ω ↦ ∑ i, w i * X ω i) «ℙ» ≤
      (2 + Real.logb 2 ((({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2) /
        InformationTheory.renyiEntropyRVReal ∞ (fun ω ↦ ∑ i, w i * X ω i) «ℙ»)) *
        InformationTheory.renyiEntropyRVReal ∞ (fun ω ↦ ∑ i, w i * X ω i) «ℙ» := by
  rw [renyiEntropyRVReal_sum_of_isUniformZeroOneVec hX w 0,
    renyiEntropyRVReal_sum_of_isUniformZeroOneVec hX w ∞]
  exact pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top w

end InterpolationAndLogLoss

section MainZeroOrderTheorem

/-- Zeroth-order Rényi comparison factor
$C(w) = \min\{\log_2(m + 1),\, 2 + \log_2(m \log 2 / H_\infty(S_w))\}$, where
$m = |\{i : w_i \ne 0\}|$. -/
def zeroOrderComparisonFactor {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  min (Real.logb 2 (({i : Fin n | w i ≠ 0}.ncard : ℝ) + 1))
    (2 + Real.logb 2 ((({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2) /
      InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)))

lemma zeroOrderComparisonFactor_def {n : ℕ} (w : Fin n → ℝ) :
    zeroOrderComparisonFactor w =
      min (Real.logb 2 (({i : Fin n | w i ≠ 0}.ncard : ℝ) + 1))
        (2 + Real.logb 2 ((({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2) /
          InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w))) := rfl

/-- **Logarithmic zeroth-order Rényi entropy comparison for weighted Bernoulli sums**: for every
$w : \mathrm{Fin}\,n \to \mathbb{R}$, $H_0(S_w) \le C(w) H_\infty(S_w)$. -/
theorem pmfRenyiEntropyReal_zero_le_zeroOrderComparisonFactor_mul_top
    {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      zeroOrderComparisonFactor w *
        InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  rw [zeroOrderComparisonFactor_def,
    min_mul_of_nonneg _ _ (InformationTheory.pmfRenyiEntropyReal_nonneg ∞ _)]
  exact le_min (pmfRenyiEntropyReal_zero_le_logb_mul_top w)
    (pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top w)

/-- **Random-variable zeroth-order Rényi entropy comparison**: if $X : \Omega \to \mathrm{Fin}\,n
\to \mathbb{R}$ is uniformly distributed on $\{0, 1\}^n$ under $\mathbb{P}$, then for every
$w : \mathrm{Fin}\,n \to \mathbb{R}$,
$H_0(\sum_i w_i X_i) \le C(w) H_\infty(\sum_i w_i X_i)$. -/
theorem renyiEntropyRVReal_zero_le_zeroOrderComparisonFactor_mul_top
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : IsUniformZeroOneVec X «ℙ») (w : Fin n → ℝ) :
    InformationTheory.renyiEntropyRVReal 0 (fun ω ↦ ∑ i, w i * X ω i) «ℙ» ≤
      zeroOrderComparisonFactor w *
        InformationTheory.renyiEntropyRVReal ∞ (fun ω ↦ ∑ i, w i * X ω i) «ℙ» := by
  rw [renyiEntropyRVReal_sum_of_isUniformZeroOneVec hX w 0,
    renyiEntropyRVReal_sum_of_isUniformZeroOneVec hX w ∞]
  exact pmfRenyiEntropyReal_zero_le_zeroOrderComparisonFactor_mul_top w

end MainZeroOrderTheorem

section AntiConcentrationDelta

/-- Exponent rate function $\delta(\varepsilon)$ governing the subset-sum range bound
$|\mathcal{R}(w)| \le e^{\delta(\varepsilon) n}$ whenever $\rho(w) \ge e^{-\varepsilon n}$:
$\varepsilon (2 + \log_2(\log 2 / \varepsilon))$ on $(0, \log 2)$, $\log 2$ on $[\log 2, \infty)$,
and $0$ on $(-\infty, 0]$. -/
def subsetSumEntropyDelta (ε : ℝ) : ℝ :=
  if ε ≤ 0 then 0
  else if ε < Real.log 2 then ε * (2 + Real.logb 2 (Real.log 2 / ε))
  else Real.log 2

lemma subsetSumEntropyDelta_def (ε : ℝ) :
    subsetSumEntropyDelta ε =
      if ε ≤ 0 then 0
      else if ε < Real.log 2 then ε * (2 + Real.logb 2 (Real.log 2 / ε))
      else Real.log 2 := rfl

/-- The rate function `subsetSumEntropyDelta ε` is nonnegative for all $\varepsilon \in
\mathbb{R}$. -/
theorem subsetSumEntropyDelta_nonneg (ε : ℝ) : 0 ≤ subsetSumEntropyDelta ε := by
  rw [subsetSumEntropyDelta_def]
  split_ifs with h0 hlt
  · exact le_rfl
  · have hε_pos : 0 < ε := not_le.mp h0
    have hlog_nn : 0 ≤ Real.logb 2 (Real.log 2 / ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε_pos).mpr hlt.le)
    exact mul_nonneg hε_pos.le (by linarith)
  · exact Real.log_nonneg (by norm_num)

private lemma log_two_bounds : Real.log 2 ≤ 1 ∧ 1 ≤ 2 * Real.log 2 := by
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ); linarith
  refine ⟨(Real.log_le_log two_pos h2_le_exp1).trans_eq (Real.log_exp 1), ?_⟩
  have h4_gt_e : Real.exp 1 ≤ 4 := by
    have hhalf := Real.add_one_le_exp (-((1 : ℝ) / 2))
    have he1 : Real.exp 1 * (Real.exp (-((1 : ℝ) / 2))) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-((1 : ℝ) / 2))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [Real.exp_pos 1]
  have hlog4 := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h4_gt_e)
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog4
  norm_num at hlog4; linarith

private lemma mul_two_add_logb_div_mono {A x y : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ A) :
    (2 + Real.logb 2 (A / x)) * x ≤ (2 + Real.logb 2 (A / y)) * y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  let g : ℝ → ℝ := fun t ↦ (2 + Real.logb 2 (A / t)) * t
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_eq : ∀ {t : ℝ}, 0 < t →
      g t = (2 + Real.log A / Real.log 2) * t - (t * Real.log t) / Real.log 2 := fun {t} ht ↦ by
    dsimp only [g]
    rw [Real.logb, Real.log_div hA.ne' ht.ne']
    field_simp [hlog2_pos.ne']
    ring
  let f : ℝ → ℝ := fun t ↦ (2 + Real.log A / Real.log 2) * t - (t * Real.log t) / Real.log 2
  have hf_deriv : ∀ t ∈ Set.Ioo x y,
      HasDerivAt f (2 + (Real.log A - Real.log t - 1) / Real.log 2) t := fun t ht ↦ by
    have ht_pos : 0 < t := hx.trans ht.1
    have hd1 : HasDerivAt (fun s ↦ (2 + Real.log A / Real.log 2) * s)
        (2 + Real.log A / Real.log 2) t := by
      simpa using (hasDerivAt_id t).const_mul (2 + Real.log A / Real.log 2)
    have hd2 : HasDerivAt (fun s ↦ (s * Real.log s) / Real.log 2)
        ((Real.log t + 1) / Real.log 2) t := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_mul_log ht_pos.ne').div_const (Real.log 2)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hlog2_pos.ne']
    ring
  have hf_cont : ContinuousOn f (Set.Icc x y) := by
    refine ContinuousOn.sub (continuousOn_const.mul continuousOn_id)
      (ContinuousOn.div_const (continuousOn_id.mul (Real.continuousOn_log.mono ?_)) _)
    intro t ht; exact (hx.trans_le ht.1).ne'
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont hf_deriv
  have hc_pos : 0 < c := hx.trans hc_mem.1
  have hlog_le : Real.log c ≤ Real.log A := Real.log_le_log hc_pos (hc_mem.2.le.trans hy)
  obtain ⟨_, htwo_log2_ge_one⟩ := log_two_bounds
  have hderiv_nn : 0 ≤ 2 + (Real.log A - Real.log c - 1) / Real.log 2 := by
    have hnum : -2 * Real.log 2 ≤ Real.log A - Real.log c - 1 := by linarith
    have hdiv : -2 ≤ (Real.log A - Real.log c - 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    linarith
  have hdiff_nn : 0 ≤ f y - f x := by
    have hsub_pos : 0 < y - x := sub_pos.mpr hlt
    have hm := mul_nonneg hderiv_nn hsub_pos.le
    rwa [hc_eq, div_mul_cancel₀ _ hsub_pos.ne'] at hm
  change g x ≤ g y
  rw [hg_eq hx, hg_eq (hx.trans hlt)]
  linarith

/-- **Anti-concentration versus subset-sum range cardinality**: for every $n \in \mathbb{N}$,
$w : \mathrm{Fin}\,n \to \mathbb{R}$, and $\varepsilon > 0$, if
$\rho(w) \ge e^{-\varepsilon n}$, then $|\mathcal{R}(w)| \le e^{\delta(\varepsilon) n}$. -/
theorem card_subsetSumRange_le_exp_subsetSumEntropyDelta
    {n : ℕ} (w : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hρ : Real.exp (-ε * (n : ℝ)) ≤ maxPointProb w) :
    ((subsetSumRange w).card : ℝ) ≤ Real.exp (subsetSumEntropyDelta ε * (n : ℝ)) := by
  have hcard_pos : 0 < ((subsetSumRange w).card : ℝ) :=
    Nat.cast_pos.mpr (subsetSumRange_nonempty w).card_pos
  suffices hlog : Real.log ((subsetSumRange w).card : ℝ) ≤ subsetSumEntropyDelta ε * (n : ℝ) from
    (Real.exp_log hcard_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
  rw [← pmfRenyiEntropyReal_zero_eq_log_card_subsetSumRange]
  by_cases hw : w = 0
  · subst hw
    simp only [pmfRenyiEntropyReal_weightedBernoulliSumPMF_zero]
    exact mul_nonneg (subsetSumEntropyDelta_nonneg ε) (Nat.cast_nonneg n)
  have hn0 : n ≠ 0 := by rintro rfl; exact hw (Subsingleton.elim _ _)
  have hm_le_n : ({i : Fin n | w i ≠ 0}.ncard : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH0_le_n : InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      Real.log 2 * (n : ℝ) :=
    (pmfRenyiEntropyReal_zero_le_nonzero_mul_log_two w).trans (by nlinarith)
  by_cases hlt : ε < Real.log 2
  · have hδ : subsetSumEntropyDelta ε = ε * (2 + Real.logb 2 (Real.log 2 / ε)) := by
      rw [subsetSumEntropyDelta_def]; split_ifs <;> linarith
    rw [hδ]
    let Htop : ℝ := InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)
    have hHtop_pos : 0 < Htop := pmfRenyiEntropyReal_top_pos_of_ne_zero hw
    have hHtop_le_εn : Htop ≤ ε * (n : ℝ) := by
      dsimp only [Htop]
      rw [pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb]
      have hlog := (Real.log_exp (-ε * (n : ℝ))).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) hρ)
      linarith
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hA_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
    have hm_le_nl : ({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hm_le_n hlog2_pos.le
    have hlogb_mono :
        Real.logb 2 ((({i : Fin n | w i ≠ 0}.ncard : ℝ) * Real.log 2) / Htop) ≤
          Real.logb 2 (((n : ℝ) * Real.log 2) / Htop) :=
      Real.logb_le_logb_of_le (by norm_num)
        (div_pos (hHtop_pos.trans_le (pmfRenyiEntropyReal_top_le_nonzero_mul_log_two w)) hHtop_pos)
        (div_le_div_of_nonneg_right hm_le_nl hHtop_pos.le)
    have hstep1 : InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
        (2 + Real.logb 2 (((n : ℝ) * Real.log 2) / Htop)) * Htop :=
      (pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top w).trans
        (mul_le_mul_of_nonneg_right (by linarith) hHtop_pos.le)
    have hstep2 : (2 + Real.logb 2 (((n : ℝ) * Real.log 2) / Htop)) * Htop ≤
        (2 + Real.logb 2 (((n : ℝ) * Real.log 2) / (ε * (n : ℝ)))) * (ε * (n : ℝ)) :=
      mul_two_add_logb_div_mono hA_pos hHtop_pos hHtop_le_εn (by nlinarith)
    refine hstep1.trans (hstep2.trans_eq ?_)
    have hdiv_eq : ((n : ℝ) * Real.log 2) / (ε * (n : ℝ)) = Real.log 2 / ε := by
      field_simp [hn_pos.ne', hε.ne']
    rw [hdiv_eq]; ring
  · have hδ : subsetSumEntropyDelta ε = Real.log 2 := by
      rw [subsetSumEntropyDelta_def]; split_ifs <;> linarith
    rw [hδ]; exact hH0_le_n

/-- Asymptotic bound $\delta(\varepsilon) = O(\varepsilon \log(1 / \varepsilon))$ as
$\varepsilon \to 0^+$. -/
theorem isBigO_subsetSumEntropyDelta :
    subsetSumEntropyDelta =O[nhdsWithin 0 (Set.Ioi 0)] fun ε ↦ ε * Real.log (1 / ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hlog2_le_one, htwo_log2_ge_one⟩ := log_two_bounds
  let e_inv2 : ℝ := Real.exp (-2)
  have he_pos : 0 < e_inv2 := Real.exp_pos _
  have he_lt_log2 : e_inv2 < Real.log 2 := by
    have h1 : e_inv2 < 1 / 2 := by
      dsimp only [e_inv2]
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 2) two_pos]
      have h := Real.add_one_lt_exp (x := 2) (by norm_num)
      linarith
    linarith
  refine Asymptotics.isBigO_iff.mpr ⟨1 + 1 / Real.log 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT he_pos] with ε ⟨hε_pos, hε_lt⟩
  have hε_lt_log2 : ε < Real.log 2 := hε_lt.trans he_lt_log2
  have hδ : subsetSumEntropyDelta ε = ε * (2 + Real.logb 2 (Real.log 2 / ε)) := by
    rw [subsetSumEntropyDelta_def]; split_ifs <;> linarith
  have hlog_inv_ge_two : 2 ≤ Real.log (1 / ε) := by
    have h1 : Real.exp 2 ≤ 1 / ε := by
      rw [le_div_iff₀ hε_pos]
      have hm := mul_le_mul_of_nonneg_left hε_lt.le (Real.exp_pos 2).le
      have hexp_cancel : Real.exp 2 * e_inv2 = 1 := by
        dsimp only [e_inv2]; rw [← Real.exp_add]; norm_num
      rwa [hexp_cancel] at hm
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) h1)
  have hlog_inv_pos : 0 < Real.log (1 / ε) := by linarith
  have hlogb_le : Real.logb 2 (Real.log 2 / ε) ≤ Real.log (1 / ε) / Real.log 2 := by
    rw [Real.logb, div_le_div_iff_of_pos_right hlog2_pos]
    exact Real.log_le_log (div_pos hlog2_pos hε_pos)
      (div_le_div_of_nonneg_right hlog2_le_one hε_pos.le)
  have hδ_nn : 0 ≤ subsetSumEntropyDelta ε := subsetSumEntropyDelta_nonneg ε
  rw [Real.norm_of_nonneg hδ_nn, Real.norm_of_nonneg (mul_nonneg hε_pos.le hlog_inv_pos.le), hδ]
  have hfactor : 2 + Real.logb 2 (Real.log 2 / ε) ≤
      (1 + 1 / Real.log 2) * Real.log (1 / ε) := by
    have hid : (1 + 1 / Real.log 2) * Real.log (1 / ε) =
        Real.log (1 / ε) + Real.log (1 / ε) / Real.log 2 := by ring
    rw [hid]
    linarith
  calc ε * (2 + Real.logb 2 (Real.log 2 / ε))
    _ ≤ ε * ((1 + 1 / Real.log 2) * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hfactor hε_pos.le
    _ = (1 + 1 / Real.log 2) * (ε * Real.log (1 / ε)) := by ring

end AntiConcentrationDelta

section ConcreteWitness

/-- Non-degenerate intended-domain witness on `w = ![1, 1, 2]` (`n = 3`) simultaneously verifying
$w \ne 0$, $0 < H_\infty(S_w)$, $0 < C(w)$, the zeroth-order comparison bounds, and the
anti-concentration range bound at $\varepsilon = \frac{2}{3} \log 2 \in (0, \log 2)$. -/
theorem fin3_zeroOrderComparison_witness :
    let w : Fin 3 → ℝ := ![1, 1, 2]
    let ε : ℝ := (2 / 3) * Real.log 2
    w ≠ 0 ∧
      {i : Fin 3 | w i ≠ 0}.ncard = 3 ∧
      0 < InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      zeroOrderComparisonFactor w = 2 ∧
      0 < zeroOrderComparisonFactor w ∧
      InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
        (2 + Real.logb 2 ((({i : Fin 3 | w i ≠ 0}.ncard : ℝ) * Real.log 2) /
          InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w))) *
          InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
        zeroOrderComparisonFactor w *
          InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      0 < ε ∧ ε < Real.log 2 ∧
      Real.exp (-ε * (3 : ℝ)) ≤ maxPointProb w ∧
      ((subsetSumRange w).card : ℝ) ≤ Real.exp (subsetSumEntropyDelta ε * (3 : ℝ)) := by
  intro w ε
  have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [w] at h0
  have hw_all_ne : ∀ i : Fin 3, w i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [w]
  have hncard : {i : Fin 3 | w i ≠ 0}.ncard = 3 := by
    rw [Set.eq_univ_of_forall (s := {i : Fin 3 | w i ≠ 0}) hw_all_ne, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨hmax, _, _⟩ := fin3_subsetSum_witness
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHtop : InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) =
      2 * Real.log 2 := by
    rw [pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb, hmax,
      show (1 : ℝ) / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hHtop_pos : 0 < InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
    rw [hHtop]; positivity
  have hCw : zeroOrderComparisonFactor w = 2 := by
    rw [zeroOrderComparisonFactor_def, hncard, hHtop, Nat.cast_ofNat]
    have h1 : Real.logb 2 ((3 : ℝ) + 1) = 2 := by
      rw [show (3 : ℝ) + 1 = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h2 : 0 ≤ Real.logb 2 (((3 : ℝ) * Real.log 2) / (2 * Real.log 2)) := by
      have hdiv : ((3 : ℝ) * Real.log 2) / (2 * Real.log 2) = 3 / 2 := by
        field_simp [hlog2_pos.ne']
      rw [hdiv]; exact Real.logb_nonneg (by norm_num) (by norm_num)
    rw [h1]; exact min_eq_left (by linarith)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < Real.log 2 := by dsimp [ε]; linarith
  have hρ_ge : Real.exp (-ε * (3 : ℝ)) ≤ maxPointProb w := by
    have hexp : Real.exp (-ε * (3 : ℝ)) = 1 / 4 := by
      have heq : -ε * (3 : ℝ) = Real.log (1 / 4) := by
        dsimp [ε]
        rw [show (1 : ℝ) / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        ring
      rw [heq, Real.exp_log (by norm_num)]
    rw [hexp, hmax]
  exact ⟨hw_ne, hncard, hHtop_pos, hCw, by linarith,
    pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top w,
    pmfRenyiEntropyReal_zero_le_zeroOrderComparisonFactor_mul_top w,
    hε_pos, hε_lt, hρ_ge, card_subsetSumRange_le_exp_subsetSumEntropyDelta w hε_pos hρ_ge⟩

end ConcreteWitness

end ProbabilityTheory

end Papers.arxiv_2609_01529

end
