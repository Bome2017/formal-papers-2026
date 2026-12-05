module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_01529.LargestFiberCoupling

/-!
# Positive-Order Rényi Entropy Comparisons for Weighted Bernoulli Sums

This module formalizes the dimension-free multiplicative comparisons between positive-order Rényi
entropies and min-entropy for weighted sums of independent symmetric Bernoulli random variables
from Jiange Li, *Multiplicative comparisons of Rényi entropies for weighted Bernoulli sums*
(`main.tex`).

For $w \in \mathbb{R}^n$, $X$ uniformly distributed on $\{0, 1\}^n$, $S_w = \sum_{i=1}^n w_i X_i$,
and any order $\alpha > 0$, we prove $H_\alpha(S_w) \le C_\alpha H_\infty(S_w)$, where $C_\alpha$
equals $(k_\alpha + 2(1 - 2^{k_\alpha}\alpha)) / (1 - \alpha)$ with
$k_\alpha = \lceil \log_2(1 / (2\alpha)) \rceil$ for $\alpha \in (0, 1/2)$, $2$ for
$\alpha \in [1/2, 2)$, and $\alpha / (\alpha - 1)$ for $\alpha \ge 2$. The proof combines the
largest-fiber XOR coupling fractional-moment inequality at the base order $\gamma = 1/2$, Rényi
entropy antotonicity across $\gamma \ge 1/2$, dyadic order-doubling induction over masked partial
sums for $\alpha \in (0, 1/2)$, and the supercritical norm comparison for $\alpha \ge 2$.

## Main declarations

- `ProbabilityTheory.dyadicDoublingSteps`, `ProbabilityTheory.one_le_dyadicDoublingSteps`,
  `ProbabilityTheory.half_le_two_zpow_dyadicDoublingSteps_mul`,
  `ProbabilityTheory.two_zpow_dyadicDoublingSteps_mul_lt_one`.
- `ProbabilityTheory.renyiPositiveOrderConst`, `ProbabilityTheory.renyiPositiveOrderConst_pos`,
  `ProbabilityTheory.renyiPositiveOrderConst_of_lt_half`,
  `ProbabilityTheory.renyiPositiveOrderConst_of_mem_Ico`,
  `ProbabilityTheory.renyiPositiveOrderConst_of_two_le`.
- `ProbabilityTheory.pmfRenyiEntropyReal_half_weightedBernoulliSum_le`,
  `ProbabilityTheory.pmfRenyiEntropyReal_le_two_mul_top_of_half_le`,
  `ProbabilityTheory.pmfRenyiEntropyReal_one_weightedBernoulliSum_le`.
- `ProbabilityTheory.pmfRenyiEntropyReal_weightedBernoulliSum_le`,
  `ProbabilityTheory.renyiEntropyRVReal_weightedBernoulliSum_le`,
  `ProbabilityTheory.fin3_positiveOrderComparison_witness`.

## Source correspondence

In `main.tex`:
- `\label{thm:non-zero-order}`: `dyadicDoublingSteps`, `one_le_dyadicDoublingSteps`,
  `half_le_two_zpow_dyadicDoublingSteps_mul`, `two_zpow_dyadicDoublingSteps_mul_lt_one`,
  `renyiPositiveOrderConst`, `renyiPositiveOrderConst_of_lt_half`,
  `renyiPositiveOrderConst_of_mem_Ico`, `renyiPositiveOrderConst_of_two_le`,
  `renyiPositiveOrderConst_pos`, `pmfRenyiEntropyReal_weightedBernoulliSum_le`,
  `renyiEntropyRVReal_weightedBernoulliSum_le`, `pmfRenyiEntropyReal_one_weightedBernoulliSum_le`,
  `fin3_positiveOrderComparison_witness`.
- `\label{eq:H_1/2}`: `pmfRenyiEntropyReal_half_weightedBernoulliSum_le`,
  `pmfRenyiEntropyReal_le_two_mul_top_of_half_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2609_01529

namespace ProbabilityTheory
open _root_.ProbabilityTheory

section PiecewiseConstant

/-- Number of dyadic order-doubling steps $k_\alpha = \lceil \log_2(1 / (2\alpha)) \rceil$ carrying
$\alpha \in (0, 1/2)$ into $[1/2, 1)$. -/
def dyadicDoublingSteps (α : ℝ) : ℤ := ⌈Real.logb 2 (1 / (2 * α))⌉

lemma dyadicDoublingSteps_def (α : ℝ) :
    dyadicDoublingSteps α = ⌈Real.logb 2 (1 / (2 * α))⌉ := rfl

/-- For $0 < \alpha < 1 / 2$, the dyadic step count satisfies $1 \le k_\alpha$. -/
theorem one_le_dyadicDoublingSteps {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    1 ≤ dyadicDoublingSteps α := by
  rw [dyadicDoublingSteps_def]
  have h1 : (1 : ℝ) < 1 / (2 * α) := (one_lt_div (by positivity)).mpr (by linarith)
  have hlog : ((0 : ℤ) : ℝ) < Real.logb 2 (1 / (2 * α)) := by
    rw [Int.cast_zero]; exact Real.logb_pos (by norm_num) h1
  exact Int.lt_ceil.mpr hlog

/-- For $0 < \alpha$, dyadic scaling places $2^{k_\alpha} \alpha$ at or above $1 / 2$. -/
theorem half_le_two_zpow_dyadicDoublingSteps_mul {α : ℝ} (hα0 : 0 < α) :
    1 / 2 ≤ (2 : ℝ) ^ dyadicDoublingSteps α * α := by
  have h2α_pos : 0 < 2 * α := by positivity
  have hle : Real.logb 2 (1 / (2 * α)) ≤ (dyadicDoublingSteps α : ℝ) := Int.le_ceil _
  have hrpow := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hle
  rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos h2α_pos),
    Real.rpow_intCast] at hrpow
  have hm := mul_le_mul_of_nonneg_right hrpow hα0.le
  refine (le_of_eq ?_).trans hm
  field_simp [hα0.ne']

/-- For $0 < \alpha$, dyadic scaling keeps $2^{k_\alpha} \alpha < 1$. -/
theorem two_zpow_dyadicDoublingSteps_mul_lt_one {α : ℝ} (hα0 : 0 < α) :
    (2 : ℝ) ^ dyadicDoublingSteps α * α < 1 := by
  have h2α_pos : 0 < 2 * α := by positivity
  have hlt : (dyadicDoublingSteps α : ℝ) < Real.logb 2 (1 / (2 * α)) + 1 :=
    Int.ceil_lt_add_one _
  have hrpow := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hlt
  rw [Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos h2α_pos),
    Real.rpow_intCast] at hrpow
  have hm := mul_lt_mul_of_pos_right hrpow hα0
  refine hm.trans_eq ?_
  field_simp [hα0.ne']

/-- Dimension-free comparison constant $C_\alpha$ bounding
$H_\alpha(S_w) \le C_\alpha H_\infty(S_w)$ for positive orders $\alpha > 0$:
$(k_\alpha + 2(1 - 2^{k_\alpha}\alpha)) / (1 - \alpha)$ on $(-\infty, 1/2)$, $2$ on $[1/2, 2)$,
and $\alpha / (\alpha - 1)$ on $[2, \infty)$. -/
def renyiPositiveOrderConst (α : ℝ) : ℝ :=
  if α < 1 / 2 then
    ((dyadicDoublingSteps α : ℝ) + 2 * (1 - (2 : ℝ) ^ dyadicDoublingSteps α * α)) / (1 - α)
  else if α < 2 then 2
  else α / (α - 1)

lemma renyiPositiveOrderConst_def (α : ℝ) :
    renyiPositiveOrderConst α =
      if α < 1 / 2 then
        ((dyadicDoublingSteps α : ℝ) + 2 * (1 - (2 : ℝ) ^ dyadicDoublingSteps α * α)) / (1 - α)
      else if α < 2 then 2
      else α / (α - 1) := rfl

/-- Formula for `renyiPositiveOrderConst α` in the sub-half regime $\alpha < 1 / 2$. -/
theorem renyiPositiveOrderConst_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    renyiPositiveOrderConst α =
      ((dyadicDoublingSteps α : ℝ) + 2 * (1 - (2 : ℝ) ^ dyadicDoublingSteps α * α)) / (1 - α) := by
  rw [renyiPositiveOrderConst_def]; split_ifs; rfl

/-- Formula for `renyiPositiveOrderConst α` in the intermediate regime $1 / 2 \le \alpha < 2$. -/
theorem renyiPositiveOrderConst_of_mem_Ico {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 2) :
    renyiPositiveOrderConst α = 2 := by
  rw [renyiPositiveOrderConst_def]; split_ifs with h₁ <;> linarith

/-- Formula for `renyiPositiveOrderConst α` in the supercritical regime $2 \le \alpha$. -/
theorem renyiPositiveOrderConst_of_two_le {α : ℝ} (hα : 2 ≤ α) :
    renyiPositiveOrderConst α = α / (α - 1) := by
  rw [renyiPositiveOrderConst_def]; split_ifs <;> linarith

/-- For every $\alpha > 0$, the positive-order comparison constant $C_\alpha$ is strictly
positive. -/
theorem renyiPositiveOrderConst_pos {α : ℝ} (hα : 0 < α) :
    0 < renyiPositiveOrderConst α := by
  by_cases h1 : α < 1 / 2
  · rw [renyiPositiveOrderConst_of_lt_half h1]
    have hk : (1 : ℝ) ≤ (dyadicDoublingSteps α : ℝ) :=
      by exact_mod_cast one_le_dyadicDoublingSteps hα h1
    have hlt1 := two_zpow_dyadicDoublingSteps_mul_lt_one hα
    exact div_pos (by linarith) (by linarith)
  · by_cases h2 : α < 2
    · rw [renyiPositiveOrderConst_of_mem_Ico (not_lt.mp h1) h2]; norm_num
    · rw [renyiPositiveOrderConst_of_two_le (not_lt.mp h2)]
      exact div_pos hα (by linarith)

end PiecewiseConstant

section PositiveOrderTheorem

private lemma sum_subsetSumPMFApply_half_le {n : ℕ} (w : Fin n → ℝ) :
    ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ ((1 : ℝ) / 2) ≤
      maxPointProb w ^ (-1 : ℝ) := by
  have h := sum_subsetSumPMFApply_rpow_le_avg_maskWeight w (γ := 1 / 2) (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h2] at h
  have h1 : ∀ v : Fin n → ℝ,
      (∑ u ∈ subsetSumRange v, subsetSumPMFApply v u ^ (1 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := fun v ↦ by
    simp_rw [Real.rpow_one]
    rw [sum_subsetSumRange_subsetSumPMFApply, Real.one_rpow]
  refine h.trans_eq ?_
  simp_rw [h1, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)), mul_one]

/-- Base-case Rényi comparison at order $1 / 2$: $H_{1/2}(S_w) \le 2 H_\infty(S_w)$ for all
$w : \mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem pmfRenyiEntropyReal_half_weightedBernoulliSum_le {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal (1 / 2)) (weightedBernoulliSumPMF w) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  rw [pmfRenyiEntropyReal_ofReal_eq_sum_subsetSumRange w (by norm_num) (by norm_num),
    pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb]
  obtain ⟨t₀, ht₀⟩ := subsetSumRange_nonempty w
  have hsum_pos : 0 < ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ ((1 : ℝ) / 2) :=
    Finset.sum_pos' (fun t _ ↦ Real.rpow_nonneg (subsetSumPMFApply_nonneg w t) _)
      ⟨t₀, ht₀, Real.rpow_pos_of_pos (subsetSumPMFApply_pos_iff_mem_subsetSumRange.mpr ht₀) _⟩
  have hρ_pos : 0 < maxPointProb w := maxPointProb_pos w
  have hlog := Real.log_le_log hsum_pos (sum_subsetSumPMFApply_half_le w)
  rw [Real.rpow_neg_one, Real.log_inv] at hlog
  linarith

/-- Monotonicity comparison for orders $\gamma \ge 1 / 2$: $H_\gamma(S_w) \le 2 H_\infty(S_w)$ for
all $w : \mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem pmfRenyiEntropyReal_le_two_mul_top_of_half_le {n : ℕ} {γ : ℝ} (hγ : 1 / 2 ≤ γ)
    (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal γ) (weightedBernoulliSumPMF w) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) :=
  (InformationTheory.pmfRenyiEntropyReal_anti_of_finite (finite_support_weightedBernoulliSumPMF w)
    (ENNReal.ofReal_le_ofReal hγ)).trans (pmfRenyiEntropyReal_half_weightedBernoulliSum_le w)

/-- Shannon entropy comparison $H_1(S_w) \le 2 H_\infty(S_w)$ for weighted sums of symmetric
Bernoulli random variables. -/
theorem pmfRenyiEntropyReal_one_weightedBernoulliSum_le {n : ℕ} (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 1 (weightedBernoulliSumPMF w) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  simpa using pmfRenyiEntropyReal_le_two_mul_top_of_half_le (γ := 1) (by norm_num) w

private lemma sum_subsetSumPMFApply_rpow_doubling_step {γ M : ℝ}
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) (hM : 0 ≤ M)
    (hstep : ∀ (m : ℕ) (v : Fin m → ℝ),
      ∑ t ∈ subsetSumRange v, subsetSumPMFApply v t ^ (2 * γ) ≤
        Real.exp (M * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF v)))
    {n : ℕ} (w : Fin n → ℝ) :
    ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ γ ≤
      Real.exp ((1 + M) * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)) := by
  have h1 := sum_subsetSumPMFApply_rpow_le_avg_maskWeight w hγ0 (by linarith)
  have hρ_exp : maxPointProb w ^ (-1 : ℝ) =
      Real.exp (InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)) := by
    rw [pmfRenyiEntropyReal_top_eq_neg_log_maxPointProb, Real.exp_neg,
      Real.exp_log (maxPointProb_pos w), Real.rpow_neg_one]
  have hmask_half : ∀ (z : Fin n → Bool) (val : Bool),
      (∑ u ∈ subsetSumRange (maskWeight w z val),
          subsetSumPMFApply (maskWeight w z val) u ^ (2 * γ)) ^ ((1 : ℝ) / 2) ≤
        Real.exp ((M / 2) *
          InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)) := fun z val ↦ by
    have hsum_nn : 0 ≤ ∑ u ∈ subsetSumRange (maskWeight w z val),
        subsetSumPMFApply (maskWeight w z val) u ^ (2 * γ) :=
      Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _
    have hsub := (hstep n (maskWeight w z val)).trans <| Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left (pmfRenyiEntropyReal_top_maskWeight_le w z val) hM
    refine (Real.rpow_le_rpow hsum_nn hsub (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul]; ring_nf
  have hprod : ∀ z ∈ (Finset.univ : Finset (Fin n → Bool)),
      (∑ u ∈ subsetSumRange (maskWeight w z false),
          subsetSumPMFApply (maskWeight w z false) u ^ (2 * γ)) ^ ((1 : ℝ) / 2) *
        (∑ v ∈ subsetSumRange (maskWeight w z true),
          subsetSumPMFApply (maskWeight w z true) v ^ (2 * γ)) ^ ((1 : ℝ) / 2) ≤
        Real.exp (M * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)) :=
    fun z _ ↦ by
      have hf := hmask_half z false
      have ht := hmask_half z true
      have hf_nn : 0 ≤ (∑ u ∈ subsetSumRange (maskWeight w z false),
          subsetSumPMFApply (maskWeight w z false) u ^ (2 * γ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _) _
      refine (mul_le_mul hf ht (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (subsetSumPMFApply_nonneg _ _) _) _) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]; ring_nf
  refine h1.trans ?_
  have hsum_z := Finset.sum_le_sum hprod
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_z
  have havg := mul_le_mul_of_nonneg_left hsum_z (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 ^ n))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul] at havg
  refine (mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg (maxPointProb_pos w).le _)).trans_eq ?_
  rw [hρ_exp, ← Real.exp_add, add_mul, one_mul]

private lemma sum_subsetSumPMFApply_rpow_iterated :
    ∀ (k : ℕ) {α : ℝ}, 0 < α → 1 / 2 ≤ (2 : ℝ) ^ k * α → (2 : ℝ) ^ k * α < 1 →
      ∀ (n : ℕ) (w : Fin n → ℝ),
        ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α ≤
          Real.exp (((k : ℝ) + 2 * (1 - (2 : ℝ) ^ k * α)) *
            InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w))
  | 0, α, hα0, hlo, hhi, n, w => by
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at hlo hhi ⊢
    have hent := pmfRenyiEntropyReal_le_two_mul_top_of_half_le hlo w
    rw [pmfRenyiEntropyReal_ofReal_eq_sum_subsetSumRange w hα0 hhi.ne] at hent
    have h1α : 0 < 1 - α := sub_pos.mpr hhi
    have hlog : Real.log (∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α) ≤
        2 * (1 - α) * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
      have hm := mul_le_mul_of_nonneg_left hent h1α.le
      rw [← mul_assoc, mul_inv_cancel₀ h1α.ne', one_mul] at hm
      linarith
    obtain ⟨t₀, ht₀⟩ := subsetSumRange_nonempty w
    have hsum_pos : 0 < ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α :=
      Finset.sum_pos' (fun t _ ↦ Real.rpow_nonneg (subsetSumPMFApply_nonneg w t) _)
        ⟨t₀, ht₀, Real.rpow_pos_of_pos (subsetSumPMFApply_pos_iff_mem_subsetSumRange.mpr ht₀) _⟩
    exact (Real.exp_log hsum_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
  | k + 1, α, hα0, hlo, hhi, n, w => by
    have hlo' : 1 / 2 ≤ (2 : ℝ) ^ k * (2 * α) := by
      rw [pow_succ'] at hlo; linarith
    have hhi' : (2 : ℝ) ^ k * (2 * α) < 1 := by
      rw [pow_succ'] at hhi; linarith
    have hα_half : α < 1 / 2 := by
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hM_nn : 0 ≤ (k : ℝ) + 2 * (1 - (2 : ℝ) ^ k * (2 * α)) := by linarith
    have hstep := sum_subsetSumPMFApply_rpow_doubling_step hα0 hα_half hM_nn
      (fun m v ↦ sum_subsetSumPMFApply_rpow_iterated k (by positivity) hlo' hhi' m v) w
    refine hstep.trans_eq ?_
    congr 1; push_cast; rw [pow_succ']; ring

/-- **Dimension-free positive-order Rényi entropy comparison for weighted Bernoulli sums**: for
every $\alpha > 0$ and $w : \mathrm{Fin}\,n \to \mathbb{R}$,
$H_\alpha(S_w) \le C_\alpha H_\infty(S_w)$. -/
theorem pmfRenyiEntropyReal_weightedBernoulliSum_le {n : ℕ} {α : ℝ} (hα : 0 < α)
    (w : Fin n → ℝ) :
    InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal α) (weightedBernoulliSumPMF w) ≤
      renyiPositiveOrderConst α *
        InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  by_cases h1 : α < 1 / 2
  · rw [renyiPositiveOrderConst_of_lt_half h1,
      pmfRenyiEntropyReal_ofReal_eq_sum_subsetSumRange w hα (by linarith)]
    have hk_pos : 1 ≤ dyadicDoublingSteps α := one_le_dyadicDoublingSteps hα h1
    let k : ℕ := (dyadicDoublingSteps α).toNat
    have hk_cast : (dyadicDoublingSteps α : ℝ) = (k : ℝ) := by
      have hk_eq : (k : ℤ) = dyadicDoublingSteps α := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hk_eq.symm
    have hpow_eq : (2 : ℝ) ^ dyadicDoublingSteps α = (2 : ℝ) ^ k := by
      have hk_eq : dyadicDoublingSteps α = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hk_eq, zpow_natCast]
    have hlo : 1 / 2 ≤ (2 : ℝ) ^ k * α := hpow_eq ▸ half_le_two_zpow_dyadicDoublingSteps_mul hα
    have hhi : (2 : ℝ) ^ k * α < 1 := hpow_eq ▸ two_zpow_dyadicDoublingSteps_mul_lt_one hα
    have hmom := sum_subsetSumPMFApply_rpow_iterated k hα hlo hhi n w
    obtain ⟨t₀, ht₀⟩ := subsetSumRange_nonempty w
    have hsum_pos : 0 < ∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α :=
      Finset.sum_pos' (fun t _ ↦ Real.rpow_nonneg (subsetSumPMFApply_nonneg w t) _)
        ⟨t₀, ht₀, Real.rpow_pos_of_pos (subsetSumPMFApply_pos_iff_mem_subsetSumRange.mpr ht₀) _⟩
    have hlog := (Real.log_le_log hsum_pos hmom).trans_eq (Real.log_exp _)
    have h1α : 0 < 1 - α := by linarith
    rw [hk_cast, hpow_eq]
    calc (1 - α)⁻¹ * Real.log (∑ t ∈ subsetSumRange w, subsetSumPMFApply w t ^ α)
      _ ≤ (1 - α)⁻¹ * (((k : ℝ) + 2 * (1 - (2 : ℝ) ^ k * α)) *
            InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
      _ = ((k : ℝ) + 2 * (1 - (2 : ℝ) ^ k * α)) / (1 - α) *
            InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
          rw [div_eq_mul_inv]; ring
  · by_cases h2 : α < 2
    · rw [renyiPositiveOrderConst_of_mem_Ico (not_lt.mp h1) h2]
      exact pmfRenyiEntropyReal_le_two_mul_top_of_half_le (not_lt.mp h1) w
    · rw [renyiPositiveOrderConst_of_two_le (not_lt.mp h2)]
      exact InformationTheory.pmfRenyiEntropyReal_ofReal_le_mul_top
        (by linarith) (weightedBernoulliSumPMF w)

/-- **Random-variable positive-order Rényi entropy comparison**: if $X : \Omega \to \mathrm{Fin}\,n
\to \mathbb{R}$ is uniformly distributed on $\{0, 1\}^n$ under $\mathbb{P}$, then for every
$\alpha > 0$ and $w : \mathrm{Fin}\,n \to \mathbb{R}$,
$H_\alpha(\sum_i w_i X_i) \le C_\alpha H_\infty(\sum_i w_i X_i)$. -/
theorem renyiEntropyRVReal_weightedBernoulliSum_le
    {Ω : Type*} [MeasurableSpace Ω] {«ℙ» : Measure Ω} [IsProbabilityMeasure «ℙ»]
    {n : ℕ} {X : Ω → Fin n → ℝ} (hX : IsUniformZeroOneVec X «ℙ»)
    {α : ℝ} (hα : 0 < α) (w : Fin n → ℝ) :
    InformationTheory.renyiEntropyRVReal (ENNReal.ofReal α) (fun ω ↦ ∑ i, w i * X ω i) «ℙ» ≤
      renyiPositiveOrderConst α *
        InformationTheory.renyiEntropyRVReal ∞ (fun ω ↦ ∑ i, w i * X ω i) «ℙ» := by
  rw [renyiEntropyRVReal_sum_of_isUniformZeroOneVec hX w (ENNReal.ofReal α),
    renyiEntropyRVReal_sum_of_isUniformZeroOneVec hX w ∞]
  exact pmfRenyiEntropyReal_weightedBernoulliSum_le hα w

end PositiveOrderTheorem

section ConcreteWitness

/-- Non-degenerate intended-domain witness on `w = ![1, 1, 2]` (`n = 3`) verifying positive
min-entropy $H_\infty(S_w) = 2 \log 2 > 0$ together with explicit evaluations of $C_\alpha$ and the
positive-order Rényi bound across all three regimes ($\alpha = 1/4$, $\alpha = 1$, $\alpha = 3$). -/
theorem fin3_positiveOrderComparison_witness :
    let w : Fin 3 → ℝ := ![1, 1, 2]
    0 < InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      renyiPositiveOrderConst (1 / 4) = 8 / 3 ∧
      renyiPositiveOrderConst 1 = 2 ∧
      renyiPositiveOrderConst 3 = 3 / 2 ∧
      InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal (1 / 4)) (weightedBernoulliSumPMF w) ≤
        (8 / 3) * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      InformationTheory.pmfRenyiEntropyReal 1 (weightedBernoulliSumPMF w) ≤
        2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) ∧
      InformationTheory.pmfRenyiEntropyReal (ENNReal.ofReal 3) (weightedBernoulliSumPMF w) ≤
        (3 / 2) * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  intro w
  have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [w] at h0
  have hpos_top : 0 < InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) :=
    pmfRenyiEntropyReal_top_pos_of_ne_zero hw_ne
  have hk_quarter : dyadicDoublingSteps (1 / 4) = 1 := by
    rw [dyadicDoublingSteps_def, show (1 : ℝ) / (2 * (1 / 4)) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hC_quarter : renyiPositiveOrderConst (1 / 4) = 8 / 3 := by
    rw [renyiPositiveOrderConst_of_lt_half (by norm_num), hk_quarter]
    norm_num
  have hC_one : renyiPositiveOrderConst 1 = 2 :=
    renyiPositiveOrderConst_of_mem_Ico (by norm_num) (by norm_num)
  have hC_three : renyiPositiveOrderConst 3 = 3 / 2 := by
    rw [renyiPositiveOrderConst_of_two_le (by norm_num)]; norm_num
  refine ⟨hpos_top, hC_quarter, hC_one, hC_three, ?_,
    pmfRenyiEntropyReal_one_weightedBernoulliSum_le w, ?_⟩
  · have hq := pmfRenyiEntropyReal_weightedBernoulliSum_le (α := 1 / 4) (by norm_num) w
    rwa [hC_quarter] at hq
  · have h3 := pmfRenyiEntropyReal_weightedBernoulliSum_le (α := 3) (by norm_num) w
    rwa [hC_three] at h3

end ConcreteWitness

end ProbabilityTheory

end Papers.arxiv_2609_01529

end
