module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicheng Liu, Liuquan Yao, Guiying Yan,
   Zhiming Ma, Zechun Hu, "Reliability-Dependent Scaling Laws of Deterministic Identification
   over Binary Symmetric Channels", arXiv:2608.03282 (v1), https://arxiv.org/abs/2608.03282.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Papers.arxiv_2608_03282.Defs

import PaperLib.InformationTheory.Coding.JohnsonElias
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse Bounds for Deterministic Identification over Binary Symmetric Channels

Total-variation upper bounds for shifted output distributions of the binary symmetric channel,
central binomial Stirling lower bounds, statistical-distinguishability lower bounds for achievable
deterministic identification (DID) codes, minimum Hamming distance lower bounds via total variation
and likelihood ratios, Walsh–Hadamard degree-two Bessel bounds for the constant-error regime, and
the finite-blocklength converse rate bound across all exponents $\alpha \in [0, 1]$.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_03282.half_pmfL1Dist_bscOutputPMF_le_one_sub_pow`,
  `Papers.arxiv_2608_03282.half_pmfL1Dist_bscOutputPMF_le_exp`,
  `Papers.arxiv_2608_03282.central_choose_stirling_lower_bound`,
  `Papers.arxiv_2608_03282.central_binomial_bsc_lower_bound`.
- `Papers.arxiv_2608_03282.one_sub_add_le_half_pmfL1Dist_dmcExtend`,
  `Papers.arxiv_2608_03282.one_sub_add_le_half_pmfL1Dist_of_isAchievableDID`.
- `Papers.arxiv_2608_03282.minDist_lower_bound_of_tv`,
  `Papers.arxiv_2608_03282.minDist_lower_bound_of_tv_two_mul`,
  `Papers.arxiv_2608_03282.minDist_lower_bound_of_likelihood_ratio`,
  `Papers.arxiv_2608_03282.hammingMinDist_lower_bound_of_likelihood_ratio`.
- `Papers.arxiv_2608_03282.maxDIDCard_le_const_mul_two_pow_div`,
  `Papers.arxiv_2608_03282.converse_rate_bound_zero`,
  `Papers.arxiv_2608_03282.converse_rate_bound`.

## Source correspondence & errata

Section III Converse of `arXiv:2608.03282v1`; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators

private lemma toReal_bsc_apply (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (x y : Bool) :
    (bsc δ hδ0 hδ1 x y).toReal = if y = x then 1 - δ else δ :=
  toReal_binarySymmetricChannel_apply δ hδ0.le (by linarith) x y

private lemma toReal_bscOutputPMF_prod (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (w y : Fin n → Bool) :
    (bscOutputPMF δ hδ0 hδ1 w y).toReal = ∏ k : Fin n, (bsc δ hδ0 hδ1 (w k) (y k)).toReal := by
  rw [bscOutputPMF_def, dmcExtend_apply, PMF.pi_apply]; exact ENNReal.toReal_prod Finset.univ _

section TotalVariationAndStirling

/-- Half the $\ell_1$ distance between two finite PMFs equals $1 - \sum_y \min(p(y), q(y))$. -/
theorem half_pmfL1Dist_eq_one_sub_sum_min {Y : Type*} [Fintype Y] (p q : PMF Y) :
    (1 / 2 : ℝ) * pmfL1Dist p q = 1 - ∑ y : Y, min (p y).toReal (q y).toReal := by
  have hpt : ∀ y : Y, |(p y).toReal - (q y).toReal| =
      (p y).toReal + (q y).toReal - 2 * min (p y).toReal (q y).toReal := fun y ↦ by
    rcases le_total (p y).toReal (q y).toReal with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  rw [pmfL1Dist_def]
  have hsum : (∑ y : Y, |(p y).toReal - (q y).toReal|) = (∑ y : Y, (p y).toReal) +
      (∑ y : Y, (q y).toReal) - 2 * ∑ y : Y, min (p y).toReal (q y).toReal := by
    simp_rw [hpt, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsum, p.sum_toReal_eq_one, q.sum_toReal_eq_one]; ring

/-- Sharp total-variation upper bound $\frac{1}{2} \|B_u - B_v\|_1 \le 1 - (2 \delta)^{d_H(u, v)}$
over $\mathrm{BSC}(\delta)$. -/
theorem half_pmfL1Dist_bscOutputPMF_le_one_sub_pow (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} (u v : Fin n → Bool) :
    (1 / 2 : ℝ) * pmfL1Dist (bscOutputPMF δ hδ0 hδ1 u) (bscOutputPMF δ hδ0 hδ1 v) ≤
      1 - (2 * δ) ^ hammingDist u v := by
  classical
  rw [half_pmfL1Dist_eq_one_sub_sum_min]
  suffices hmin : (2 * δ) ^ hammingDist u v ≤ ∑ y : Fin n → Bool,
      min (bscOutputPMF δ hδ0 hδ1 u y).toReal (bscOutputPMF δ hδ0 hδ1 v y).toReal by linarith
  let f : Fin n → Bool → ℝ := fun k b ↦
    min (bsc δ hδ0 hδ1 (u k) b).toReal (bsc δ hδ0 hδ1 (v k) b).toReal
  have hf0 : ∀ k b, 0 ≤ f k b := fun _ _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hprod_le : ∀ y : Fin n → Bool, ∏ k : Fin n, f k (y k) ≤
      min (bscOutputPMF δ hδ0 hδ1 u y).toReal (bscOutputPMF δ hδ0 hδ1 v y).toReal := fun y ↦ by
    rw [toReal_bscOutputPMF_prod, toReal_bscOutputPMF_prod]
    exact le_min (Finset.prod_le_prod₀ (fun k _ ↦ hf0 k (y k)) fun k _ ↦ min_le_left _ _)
      (Finset.prod_le_prod₀ (fun k _ ↦ hf0 k (y k)) fun k _ ↦ min_le_right _ _)
  have hcoord : ∀ k : Fin n, (∑ b : Bool, f k b) = if u k ≠ v k then 2 * δ else 1 := fun k ↦ by
    have hle : δ ≤ 1 - δ := by linarith
    rw [Fintype.sum_bool]; simp only [f, toReal_bsc_apply]
    cases u k <;> cases v k <;> simp [min_eq_left hle, min_eq_right hle] <;> ring
  calc (2 * δ) ^ hammingDist u v
      = ∏ k : Fin n, (if u k ≠ v k then 2 * δ else 1) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
    _ = ∏ k : Fin n, ∑ b : Bool, f k b := Finset.prod_congr rfl fun k _ ↦ (hcoord k).symm
    _ = ∑ y : Fin n → Bool, ∏ k : Fin n, f k (y k) := Fintype.prod_sum f
    _ ≤ _ := Finset.sum_le_sum fun y _ ↦ hprod_le y

/-- Exponential total-variation upper bound for distinct input words over $\mathrm{BSC}(\delta)$
with $c_0 = -\log \delta > 0$. -/
theorem half_pmfL1Dist_bscOutputPMF_le_exp (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} {u v : Fin n → Bool} (ht : 1 ≤ hammingDist u v) :
    (1 / 2 : ℝ) * pmfL1Dist (bscOutputPMF δ hδ0 hδ1 u) (bscOutputPMF δ hδ0 hδ1 v) ≤
      1 - 2 * Real.exp (-(-Real.log δ) * (hammingDist u v : ℝ)) := by
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ hammingDist u v := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  have hexp : Real.exp (-(-Real.log δ) * (hammingDist u v : ℝ)) = δ ^ hammingDist u v := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hδ0]
  have htwo : 2 * Real.exp (-(-Real.log δ) * (hammingDist u v : ℝ)) ≤ (2 * δ) ^ hammingDist u v :=
    by rw [hexp, mul_pow]; exact mul_le_mul_of_nonneg_right hpow2 (pow_nonneg hδ0.le _)
  linarith [half_pmfL1Dist_bscOutputPMF_le_one_sub_pow δ hδ0 hδ1 u v]

/-- Effective Stirling / Wallis lower bound $2^{2 m} / (2 \sqrt{\pi m}) \le \binom{2 m}{m}$ for
$1 \le m$. -/
theorem central_choose_stirling_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (Real.pi * (m : ℝ))) ≤ ((2 * m).choose m : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hchoose_pos : 0 < ((2 * m).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left m two_pos))
  have hfact_pos : 0 < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hchoose_eq : ((2 * m).factorial : ℝ) =
      ((2 * m).choose m : ℝ) * (Nat.factorial m : ℝ) ^ 2 := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
    rw [show 2 * m - m = m by omega] at hnat
    have hcast : (((2 * m).choose m * m.factorial * m.factorial : ℕ) : ℝ) =
        ((2 * m).factorial : ℝ) := by exact_mod_cast hnat
    linarith [show (((2 * m).choose m * m.factorial * m.factorial : ℕ) : ℝ) =
      ((2 * m).choose m : ℝ) * (Nat.factorial m : ℝ) ^ 2 by push_cast; ring]
  have hW : Real.Wallis.W m =
      (2 : ℝ) ^ (4 * m) / (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
    rw [Real.Wallis.W_eq_factorial_ratio, hchoose_eq]; field_simp [pow_ne_zero 4 hfact_pos.ne']
  have hW_le := Real.Wallis.W_le m; rw [hW, div_le_iff₀ (by positivity)] at hW_le
  have hsq : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤
      (((2 * m).choose m : ℝ) * (2 * Real.sqrt (Real.pi * (m : ℝ)))) ^ 2 := by
    calc ((2 : ℝ) ^ (2 * m)) ^ 2 = (2 : ℝ) ^ (4 * m) := by rw [← pow_mul]; ring_nf
      _ ≤ Real.pi / 2 * (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := hW_le
      _ = ((2 * m).choose m : ℝ) ^ 2 * (Real.pi / 2 * (2 * (m : ℝ) + 1)) := by ring
      _ ≤ ((2 * m).choose m : ℝ) ^ 2 * (4 * Real.pi * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [div_le_iff₀ (by positivity)]; exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Effective Stirling central-binomial lower bound for symmetric BSC crossover probabilities. -/
theorem central_binomial_bsc_lower_bound (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) :
    (2 * Real.sqrt (δ * (1 - δ))) ^ (2 * m) / (2 * Real.sqrt (Real.pi * (m : ℝ))) ≤
      ((2 * m).choose m : ℝ) * δ ^ m * (1 - δ) ^ m := by
  have h1m : 0 < 1 - δ := by linarith
  rw [show (2 * Real.sqrt (δ * (1 - δ))) ^ (2 * m) = (2 : ℝ) ^ (2 * m) * (δ ^ m * (1 - δ) ^ m) by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity), mul_pow],
    mul_div_right_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_right (central_choose_stirling_lower_bound hm) (by positivity)

end TotalVariationAndStirling

section DIDTotalVariationConverse

/-- Over any discrete memoryless channel $W$, any $(\lambda_1, \lambda_2)$-achievable DID code
separates distinct message output laws in total variation by at least $1 - (\lambda_1 + \lambda_2)$.
-/
theorem one_sub_add_le_half_pmfL1Dist_dmcExtend {X Y : Type*} [Fintype Y] {n N : ℕ}
    {W : DiscreteChannel X Y} {C : DIDCode X Y n N} {lam1 lam2 : ℝ}
    (hC : IsAchievableDID W C lam1 lam2) {i j : Fin N} (hij : i ≠ j) :
    1 - (lam1 + lam2) ≤
      (1 / 2 : ℝ) * pmfL1Dist (dmcExtend n W (C.codewords i)) (dmcExtend n W (C.codewords j)) := by
  classical
  rw [half_pmfL1Dist_eq_one_sub_sum_min]
  have h1 := hC.1 i; rw [didTypeIError_def] at h1
  have h2 := hC.2 i j hij; rw [didTypeIIError_def] at h2
  have hpt : ∀ y : Fin n → Y,
      min (dmcExtend n W (C.codewords i) y).toReal (dmcExtend n W (C.codewords j) y).toReal ≤
        (@ite ℝ (y ∉ C.regions i) (Classical.propDecidable _)
          (dmcExtend n W (C.codewords i) y).toReal 0) +
        (@ite ℝ (y ∈ C.regions i) (Classical.propDecidable _)
          (dmcExtend n W (C.codewords j) y).toReal 0) := fun y ↦ by
    by_cases hy : y ∈ C.regions i
    · simp only [hy, not_true_eq_false, ↓reduceIte, zero_add]; exact min_le_right _ _
    · simp only [hy, not_false_eq_true, ↓reduceIte, add_zero]; exact min_le_left _ _
  have hsum : (∑ y : Fin n → Y,
      min (dmcExtend n W (C.codewords i) y).toReal (dmcExtend n W (C.codewords j) y).toReal) ≤
      lam1 + lam2 := (Finset.sum_le_sum fun y _ ↦ hpt y).trans
        (by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2)
  linarith

/-- Pairwise total-variation lower bound for $(\lambda_1, \lambda_2)$-achievable DID codes over
$\mathrm{BSC}(\delta)$. -/
theorem one_sub_add_le_half_pmfL1Dist_of_isAchievableDID (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} {C : DIDCode Bool Bool n N} {lam1 lam2 : ℝ}
    (hC : IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2) {i j : Fin N} (hij : i ≠ j) :
    1 - (lam1 + lam2) ≤ (1 / 2 : ℝ) * pmfL1Dist (bscOutputPMF δ hδ0 hδ1 (C.codewords i))
      (bscOutputPMF δ hδ0 hδ1 (C.codewords j)) := by
  simpa only [bscOutputPMF_def] using one_sub_add_le_half_pmfL1Dist_dmcExtend hC hij

end DIDTotalVariationConverse

section MinimumDistanceBounds

/-- Pairwise Hamming distance lower bound deduced from `half_pmfL1Dist_bscOutputPMF_le_exp` and
`one_sub_add_le_half_pmfL1Dist_of_isAchievableDID` when $\lambda_1 + \lambda_2 < 1$. -/
theorem minDist_lower_bound_of_tv (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} {C : DIDCode Bool Bool n N} {lam1 lam2 : ℝ} (hsum : lam1 + lam2 < 1)
    (hC : IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2) {i j : Fin N} (hij : i ≠ j) :
    (-Real.log ((lam1 + lam2) / 2)) / (-Real.log δ) ≤
      (hammingDist (C.codewords i) (C.codewords j) : ℝ) := by
  have ht : 1 ≤ hammingDist (C.codewords i) (C.codewords j) :=
    Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr fun h ↦
      hij (injective_codewords_of_isAchievableDID hsum hC h))
  have hlog_le := Real.log_le_log (Real.exp_pos _) (by
    linarith [one_sub_add_le_half_pmfL1Dist_of_isAchievableDID δ hδ0 hδ1 hC hij,
      half_pmfL1Dist_bscOutputPMF_le_exp δ hδ0 hδ1 ht] :
    Real.exp (-(-Real.log δ) * (hammingDist (C.codewords i) (C.codewords j) : ℝ)) ≤
      (lam1 + lam2) / 2)
  rw [Real.log_exp] at hlog_le
  rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg hδ0 (by linarith)))]; linarith

/-- Sharper total-variation pairwise Hamming distance lower bound deduced from
`half_pmfL1Dist_bscOutputPMF_le_one_sub_pow`. -/
theorem minDist_lower_bound_of_tv_two_mul (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} {C : DIDCode Bool Bool n N} {lam1 lam2 : ℝ}
    (hC : IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2) {i j : Fin N} (hij : i ≠ j) :
    (-Real.log (lam1 + lam2)) / (-Real.log (2 * δ)) ≤
      (hammingDist (C.codewords i) (C.codewords j) : ℝ) := by
  have h2δ_pos : 0 < 2 * δ := by positivity
  have hlog_le := Real.log_le_log (pow_pos h2δ_pos _) (by
    linarith [one_sub_add_le_half_pmfL1Dist_of_isAchievableDID δ hδ0 hδ1 hC hij,
      half_pmfL1Dist_bscOutputPMF_le_one_sub_pow δ hδ0 hδ1 (C.codewords i) (C.codewords j)] :
    (2 * δ) ^ hammingDist (C.codewords i) (C.codewords j) ≤ lam1 + lam2)
  rw [Real.log_pow] at hlog_le
  rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg h2δ_pos (by linarith)))]; linarith

/-- Pointwise likelihood-ratio bound $B_u(y) \le ((1 - \delta) / \delta)^{d_H(u, v)} B_v(y)$
for $\mathrm{BSC}(\delta)$. -/
theorem toReal_bscOutputPMF_le_mul_pow_ratio (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} (u v y : Fin n → Bool) :
    (bscOutputPMF δ hδ0 hδ1 u y).toReal ≤
      ((1 - δ) / δ) ^ hammingDist u v * (bscOutputPMF δ hδ0 hδ1 v y).toReal := by
  classical
  have hratio : 1 ≤ (1 - δ) / δ := (one_le_div hδ0).mpr (by linarith)
  have hcoord : ∀ k : Fin n, (bsc δ hδ0 hδ1 (u k) (y k)).toReal ≤
      (if u k ≠ v k then (1 - δ) / δ else 1) * (bsc δ hδ0 hδ1 (v k) (y k)).toReal := fun k ↦ by
    by_cases huv : u k = v k
    · simp [huv]
    · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte, toReal_bsc_apply]
      by_cases hyu : y k = u k
      · simp only [hyu, huv, ↓reduceIte]; exact (div_mul_cancel₀ (1 - δ) hδ0.ne').ge
      · have hyv : y k = v k := by revert huv hyu; cases u k <;> cases v k <;> cases y k <;> decide
        simp only [hyv, Ne.symm huv, ↓reduceIte]; nlinarith
  have hr : ((1 - δ) / δ) ^ hammingDist u v =
      ∏ k : Fin n, (if u k ≠ v k then (1 - δ) / δ else 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
  rw [toReal_bscOutputPMF_prod, toReal_bscOutputPMF_prod, hr, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun k _ ↦ hcoord k

/-- Likelihood-ratio pairwise Hamming distance lower bound for $(\lambda_1, \lambda_2)$-achievable
DID codes over $\mathrm{BSC}(\delta)$, valid for arbitrary asymmetric positive error bounds. -/
theorem minDist_lower_bound_of_likelihood_ratio (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} {C : DIDCode Bool Bool n N} {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hsum : lam1 + lam2 < 1) (hC : IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2)
    {i j : Fin N} (hij : i ≠ j) :
    (-Real.log (min lam1 lam2) + Real.log (1 - (lam1 + lam2))) / Real.log ((1 - δ) / δ) ≤
      (hammingDist (C.codewords i) (C.codewords j) : ℝ) := by
  classical
  set t := hammingDist (C.codewords i) (C.codewords j)
  set R := (1 - δ) / δ
  have hR_gt : 1 < R := (one_lt_div hδ0).mpr (by linarith)
  have hRt_nonneg : 0 ≤ R ^ t := pow_nonneg (zero_lt_one.trans hR_gt).le t
  have hbound_lam2 : 1 - (lam1 + lam2) ≤ R ^ t * lam2 := by
    have hsum_Di : 1 - didTypeIError (bsc δ hδ0 hδ1) C i ≤
        R ^ t * didTypeIIError (bsc δ hδ0 hδ1) C i j := by
      rw [one_sub_didTypeIError, didTypeIIError_def, Finset.mul_sum]; refine Finset.sum_le_sum ?_
      intro y _; by_cases hy : y ∈ C.regions i
      · simp only [hy, ↓reduceIte, ← bscOutputPMF_def]
        exact toReal_bscOutputPMF_le_mul_pow_ratio δ hδ0 hδ1 (C.codewords i) (C.codewords j) y
      · simp [hy]
    linarith [hC.1 i, mul_le_mul_of_nonneg_left (hC.2 i j hij) hRt_nonneg]
  have hbound_lam1 : 1 - (lam1 + lam2) ≤ R ^ t * lam1 := by
    have hle_sum : (∑ y : Fin n → Bool,
        (dmcExtend n (bsc δ hδ0 hδ1) (C.codewords j) y).toReal) ≤
        didTypeIIError (bsc δ hδ0 hδ1) C i j + R ^ t * didTypeIError (bsc δ hδ0 hδ1) C i := by
      rw [didTypeIIError_def, didTypeIError_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_; by_cases hy : y ∈ C.regions i
      · simp [hy]
      · simp only [hy, not_false_eq_true, ↓reduceIte, zero_add, ← bscOutputPMF_def]
        simpa [t, hammingDist_comm] using
          toReal_bscOutputPMF_le_mul_pow_ratio δ hδ0 hδ1 (C.codewords j) (C.codewords i) y
    linarith [(dmcExtend n (bsc δ hδ0 hδ1) (C.codewords j)).sum_toReal_eq_one,
      hC.2 i j hij, mul_le_mul_of_nonneg_left (hC.1 i) hRt_nonneg]
  have hmin_pos : 0 < min lam1 lam2 := lt_min h1 h2
  have hbound_min : 1 - (lam1 + lam2) ≤ R ^ t * min lam1 lam2 := by
    rcases min_cases lam1 lam2 with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] <;> assumption
  have h1sub_pos : 0 < 1 - (lam1 + lam2) := by linarith
  have hlog := Real.log_le_log (div_pos h1sub_pos hmin_pos) ((div_le_iff₀ hmin_pos).mpr hbound_min)
  rw [Real.log_div h1sub_pos.ne' hmin_pos.ne', Real.log_pow] at hlog
  rw [div_le_iff₀ (Real.log_pos hR_gt)]; linarith

/-- Minimum codebook Hamming distance lower bound for $(\lambda_1, \lambda_2)$-achievable DID
codes with $2 \le N$. -/
theorem hammingMinDist_lower_bound_of_likelihood_ratio (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} {C : DIDCode Bool Bool n N} {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hsum : lam1 + lam2 < 1) (hN : 2 ≤ N) (hC : IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2) :
    (-Real.log (min lam1 lam2) + Real.log (1 - (lam1 + lam2))) / Real.log ((1 - δ) / δ) ≤
      ((Set.range C.codewords).hammingMinDist : ℝ) := by
  have hinj := injective_codewords_of_isAchievableDID hsum hC
  rw [Set.hammingMinDist_def]
  obtain ⟨x', ⟨i, rfl⟩, y', ⟨j, rfl⟩, hxy', hd⟩ :=
    Nat.sInf_mem (s := {d : ℕ | ∃ x ∈ Set.range C.codewords, ∃ y ∈ Set.range C.codewords,
      x ≠ y ∧ hammingDist x y = d}) ⟨_, C.codewords ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩,
        C.codewords ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩,
        fun heq ↦ absurd (congrArg Fin.val (hinj heq)) (by simp), rfl⟩
  rw [← hd]
  exact minDist_lower_bound_of_likelihood_ratio δ hδ0 hδ1 h1 h2 hsum hC
    (fun hij ↦ hxy' (congrArg C.codewords hij))

end MinimumDistanceBounds

section WalshHadamardConverse

private noncomputable def bscScore (δ : ℝ) {n : ℕ} (k : Fin n) (y : Fin n → Bool) : ℝ :=
  if y k then (1 - 2 * δ) / δ else -(1 - 2 * δ) / (1 - δ)

private noncomputable def bscScoreVar (δ : ℝ) : ℝ := (1 - 2 * δ) ^ 2 / (δ * (1 - δ))

private def twoBitWord {n : ℕ} (j k : Fin n) : Fin n → Bool := fun i ↦ decide (i = j ∨ i = k)

private def flipBit {n : ℕ} (u : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  Function.update u j (!u j)

private lemma finite_bessel_le {Y ι : Type*} [Fintype Y]
    (p : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y : Y, p y = 1) (I : Finset ι) (ψ : ι → Y → ℝ)
    {c : ℝ} (hc : 0 < c) (hnorm : ∀ α ∈ I, ∑ y : Y, p y * (ψ α y) ^ 2 = c)
    (horth : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → ∑ y : Y, p y * (ψ α y * ψ β y) = 0)
    (f : Y → ℝ) (hf : ∀ y, (f y) ^ 2 ≤ 1) :
    ∑ α ∈ I, (∑ y : Y, p y * (f y * ψ α y)) ^ 2 ≤ c := by
  classical
  let a : ι → ℝ := fun α ↦ ∑ y : Y, p y * (f y * ψ α y)
  have hquad : 0 ≤ ∑ y : Y, p y * (f y - ∑ α ∈ I, (a α / c) * ψ α y) ^ 2 :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hp0 y) (sq_nonneg _)
  have hcross : (∑ y : Y, p y * (2 * f y * ∑ α ∈ I, (a α / c) * ψ α y)) =
      2 * ∑ α ∈ I, (a α) ^ 2 / c := by
    have h1 : ∀ y : Y, p y * (2 * f y * ∑ α ∈ I, (a α / c) * ψ α y) =
        ∑ α ∈ I, 2 * (a α / c) * (p y * (f y * ψ α y)) := fun _ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ α ∈ I, (∑ y : Y, 2 * (a α / c) * (p y * (f y * ψ α y))) =
        2 * ((a α) ^ 2 / c) := fun α _ ↦ by
      rw [← Finset.mul_sum]; change 2 * (a α / c) * a α = 2 * ((a α) ^ 2 / c); ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  have hsq_sum : (∑ y : Y, p y * (∑ α ∈ I, (a α / c) * ψ α y) ^ 2) = ∑ α ∈ I, (a α) ^ 2 / c := by
    have h1 : ∀ y : Y, p y * (∑ α ∈ I, (a α / c) * ψ α y) ^ 2 =
        ∑ α ∈ I, ∑ β ∈ I, (a α / c) * (a β / c) * (p y * (ψ α y * ψ β y)) := fun _ ↦ by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ β ∈ I, (∑ y : Y, (a α / c) * (a β / c) * (p y * (ψ α y * ψ β y))) =
        if β = α then (a α) ^ 2 / c else 0 := fun β hβ ↦ by
      rw [← Finset.mul_sum]; by_cases hβα : β = α
      · subst hβα; simp_rw [← sq (ψ β _)]; rw [hnorm β hβ]; simp only [↓reduceIte]
        field_simp [hc.ne']
      · rw [horth α hα β hβ (Ne.symm hβα)]; simp [hβα]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' I α]; simp [hα]
  have hexpand : (∑ y : Y, p y * (f y - ∑ α ∈ I, (a α / c) * ψ α y) ^ 2) =
      (∑ y : Y, p y * (f y) ^ 2) - ∑ α ∈ I, (a α) ^ 2 / c := by
    have hpt : ∀ y : Y, p y * (f y - ∑ α ∈ I, (a α / c) * ψ α y) ^ 2 = p y * (f y) ^ 2 -
        p y * (2 * f y * ∑ α ∈ I, (a α / c) * ψ α y) + p y * (∑ α ∈ I, (a α / c) * ψ α y) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hpt, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hcross, hsq_sum]; ring
  have hf_le : ∑ y : Y, p y * (f y) ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hf y) (hp0 y)).trans_eq
      (by simpa using hp1)
  have hdiv_le : ∑ α ∈ I, (a α) ^ 2 / c ≤ 1 := by linarith
  rwa [← Finset.sum_div, div_le_iff₀ hc, one_mul] at hdiv_le

private lemma bscScore_eq_prod (δ : ℝ) {n : ℕ} (j : Fin n) (y : Fin n → Bool) :
    bscScore δ j y = ∏ i : Fin n, (bscScore δ i y) ^ (if i = j then 1 else 0) := by
  simp_rw [apply_ite (HPow.hPow (bscScore δ _ y)), pow_one, pow_zero]
  rw [Finset.prod_ite_eq' Finset.univ j]; simp

private lemma sum_bscOutputPMF_zero_mul_score_pow (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} (e : Fin n → ℕ) :
    (∑ y : Fin n → Bool, (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal *
        ∏ i : Fin n, (bscScore δ i y) ^ (e i)) =
      ∏ i : Fin n,
        (δ * ((1 - 2 * δ) / δ) ^ (e i) + (1 - δ) * (-(1 - 2 * δ) / (1 - δ)) ^ (e i)) := by
  have h0 : ∀ y : Fin n → Bool,
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal * ∏ i : Fin n, (bscScore δ i y) ^ (e i) =
        ∏ i : Fin n, ((bsc δ hδ0 hδ1 false (y i)).toReal *
          (if y i then (1 - 2 * δ) / δ else -(1 - 2 * δ) / (1 - δ)) ^ (e i)) := fun y ↦ by
    rw [toReal_bscOutputPMF_prod, ← Finset.prod_mul_distrib]; rfl
  simp_rw [h0]
  rw [(Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ (bsc δ hδ0 hδ1 false b).toReal *
    (if b then (1 - 2 * δ) / δ else -(1 - 2 * δ) / (1 - δ)) ^ (e i))).symm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]; simp only [toReal_bsc_apply]; norm_num

private lemma bscScore_moments (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ} :
    (∀ j : Fin n, (∑ y : Fin n → Bool,
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal * (bscScore δ j y) ^ 2) = bscScoreVar δ) ∧
    (∀ j k : Fin n, j ≠ k → (∑ y : Fin n → Bool,
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal * (bscScore δ j y * bscScore δ k y)) = 0) ∧
    (∀ p : Fin n × Fin n, p.1 < p.2 → (∑ y : Fin n → Bool,
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal *
        (bscScore δ p.1 y * bscScore δ p.2 y) ^ 2) = (bscScoreVar δ) ^ 2) ∧
    (∀ p q : Fin n × Fin n, p.1 < p.2 → q.1 < q.2 → p ≠ q → (∑ y : Fin n → Bool,
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal *
        ((bscScore δ p.1 y * bscScore δ p.2 y) * (bscScore δ q.1 y * bscScore δ q.2 y))) = 0) := by
  have h1m : 0 < 1 - δ := by linarith
  let m1 : ℕ → ℝ := fun r ↦ δ * ((1 - 2 * δ) / δ) ^ r + (1 - δ) * (-(1 - 2 * δ) / (1 - δ)) ^ r
  have hm0 : m1 0 = 1 := by dsimp [m1]; ring
  have hm1 : m1 1 = 0 := by dsimp [m1]; field_simp [hδ0.ne', h1m.ne']; ring
  have hm2 : m1 2 = bscScoreVar δ := by dsimp [m1, bscScoreVar]; field_simp [hδ0.ne', h1m.ne']; ring
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_, fun p hp ↦ ?_, fun p q hp hq hpq ↦ ?_⟩
  · have hpt : ∀ y : Fin n → Bool, (bscScore δ j y) ^ 2 =
        ∏ i : Fin n, (bscScore δ i y) ^ (2 * if i = j then 1 else 0) := fun y ↦ by
      rw [bscScore_eq_prod δ j y, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
    simp_rw [hpt]; rw [sum_bscOutputPMF_zero_mul_score_pow]
    change (∏ i : Fin n, m1 (2 * if i = j then 1 else 0)) = bscScoreVar δ
    have hfac : ∀ i : Fin n, m1 (2 * if i = j then 1 else 0) =
        if i = j then bscScoreVar δ else 1 := fun i ↦ by by_cases h : i = j <;> simp [h, hm2, hm0]
    simp_rw [hfac]; rw [Finset.prod_ite_eq' Finset.univ j]; simp
  · have hpt : ∀ y : Fin n → Bool, bscScore δ j y * bscScore δ k y =
        ∏ i : Fin n, (bscScore δ i y) ^ ((if i = j then 1 else 0) + if i = k then 1 else 0) :=
      fun y ↦ by
        rw [bscScore_eq_prod δ j y, bscScore_eq_prod δ k y, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (pow_add _ _ _).symm
    simp_rw [hpt]; rw [sum_bscOutputPMF_zero_mul_score_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [hjk, m1] using hm1)
  · have hp_ne : p.1 ≠ p.2 := hp.ne
    have hpt : ∀ y : Fin n → Bool, (bscScore δ p.1 y * bscScore δ p.2 y) ^ 2 = ∏ i : Fin n,
        (bscScore δ i y) ^ (2 * ((if i = p.1 then 1 else 0) + if i = p.2 then 1 else 0)) :=
      fun y ↦ by
        rw [bscScore_eq_prod δ p.1 y, bscScore_eq_prod δ p.2 y, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, ← pow_mul, mul_comm]
    simp_rw [hpt]; rw [sum_bscOutputPMF_zero_mul_score_pow]
    change (∏ i : Fin n, m1 (2 * ((if i = p.1 then 1 else 0) + if i = p.2 then 1 else 0))) = _
    have hfac : ∀ i : Fin n, m1 (2 * ((if i = p.1 then 1 else 0) + if i = p.2 then 1 else 0)) =
        (if i = p.1 then bscScoreVar δ else 1) * (if i = p.2 then bscScoreVar δ else 1) :=
      fun i ↦ by
        by_cases h1 : i = p.1
        · subst h1; simp [hp_ne, hm2]
        · by_cases h2 : i = p.2
          · subst h2; simp [hp_ne.symm, hm2]
          · simp [h1, h2, hm0]
    simp_rw [hfac, Finset.prod_mul_distrib]; simp [Finset.prod_ite_eq' Finset.univ, sq]
  · let e : Fin n → ℕ := fun i ↦ ((if i = p.1 then 1 else 0) + if i = p.2 then 1 else 0) +
      ((if i = q.1 then 1 else 0) + if i = q.2 then 1 else 0)
    have hpt : ∀ y : Fin n → Bool,
        (bscScore δ p.1 y * bscScore δ p.2 y) * (bscScore δ q.1 y * bscScore δ q.2 y) =
          ∏ i : Fin n, (bscScore δ i y) ^ (e i) := fun y ↦ by
      rw [bscScore_eq_prod δ p.1 y, bscScore_eq_prod δ p.2 y, bscScore_eq_prod δ q.1 y,
        bscScore_eq_prod δ q.2 y, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by dsimp [e]; simp only [pow_add]
    simp_rw [hpt]; rw [sum_bscOutputPMF_zero_mul_score_pow]
    change (∏ i : Fin n, m1 (e i)) = 0
    have hex : ∃ m : Fin n, e m = 1 := by
      by_cases h1 : p.1 = q.1
      · rcases lt_or_gt_of_ne (fun h2 ↦ hpq (Prod.ext h1 h2)) with hlt | hgt
        · exact ⟨p.2, by simp [e, hp.ne', show p.2 ≠ q.1 from h1 ▸ hp.ne', hlt.ne]⟩
        · exact ⟨q.2, by simp [e, show q.2 ≠ p.1 from h1.symm ▸ hq.ne', hgt.ne, hq.ne']⟩
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact ⟨p.1, by simp [e, hp.ne, hlt.ne, (hlt.trans hq).ne]⟩
        · exact ⟨q.1, by simp [e, hgt.ne, (hgt.trans hp).ne, hq.ne]⟩
    obtain ⟨m, hm⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hm, hm1])

private lemma toReal_bscOutputPMF_twoBitWord (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (y : Fin n → Bool) :
    (bscOutputPMF δ hδ0 hδ1 (twoBitWord j k) y).toReal =
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal *
        (1 + bscScore δ j y + bscScore δ k y + bscScore δ j y * bscScore δ k y) := by
  have h1m : 0 < 1 - δ := by linarith
  have hcoord : ∀ i : Fin n, (bsc δ hδ0 hδ1 (twoBitWord j k i) (y i)).toReal =
      (bsc δ hδ0 hδ1 false (y i)).toReal *
        (if i = j ∨ i = k then 1 + bscScore δ i y else 1) := fun i ↦ by
    simp only [twoBitWord, bscScore, toReal_bsc_apply]; by_cases hi : i = j ∨ i = k
    · simp only [hi, decide_true, ↓reduceIte]
      cases y i <;> simp <;> field_simp [hδ0.ne', h1m.ne'] <;> ring
    · simp [hi]
  rw [toReal_bscOutputPMF_prod, toReal_bscOutputPMF_prod]
  simp_rw [hcoord, Finset.prod_mul_distrib]; congr 1
  have hpair : (Finset.univ.filter fun i : Fin n ↦ i = j ∨ i = k) = {j, k} := by ext i; simp
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hpair, Finset.prod_pair hjk]; ring

private lemma eq_flipBit_of_hammingDist_eq_one {n : ℕ} {w z : Fin n → Bool} {i : Fin n}
    (h1 : hammingDist w z = 1) (hi : w i ≠ z i) : z = flipBit w i := by
  ext r; by_cases hr : r = i
  · subst hr; simp only [flipBit, Function.update_self]
    revert hi; cases w r <;> cases z r <;> decide
  · simp only [flipBit, Function.update_of_ne hr]; by_contra hne
    have hsub : ({i, r} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k ↦ w k ≠ z k) := by
      intro k hk; rw [Finset.mem_filter]; rcases Finset.mem_insert.mp hk with rfl | hkr
      · exact ⟨Finset.mem_univ _, hi⟩
      · rw [Finset.mem_singleton.mp hkr]; exact ⟨Finset.mem_univ _, Ne.symm hne⟩
    have h2 : 2 ≤ hammingDist w z :=
      (Finset.card_pair (Ne.symm hr)).symm.trans_le (Finset.card_le_card hsub)
    omega

private lemma card_le_of_hammingDist_two_deg_le {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → Bool)) {M : ℝ} (hM : 0 ≤ M)
    (hdeg : ∀ u ∈ S, ((S.filter fun v ↦ hammingDist u v = 2).card : ℝ) ≤ M * (n : ℝ)) :
    (S.card : ℝ) ≤ (2 * M + 3) * (2 : ℝ) ^ n / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  let m : (Fin n → Bool) → ℕ := fun z ↦ (S.filter fun u ↦ hammingDist u z = 1).card
  have hsph_card : ∀ u : Fin n → Bool, (TauCeti.hammingSphere u 1).card = n := fun u ↦ by
    rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_bool,
      Fintype.card_fin]; simp
  have hsum_m : (∑ z : Fin n → Bool, (m z : ℝ)) = (n : ℝ) * (S.card : ℝ) := by
    simp_rw [show ∀ z, (m z : ℝ) = ∑ u ∈ S, if hammingDist u z = 1 then (1 : ℝ) else 0 from
      fun z ↦ by simp [m, Finset.sum_boole]]
    rw [Finset.sum_comm]
    have h2 : ∀ u ∈ S, (∑ z : Fin n → Bool, if hammingDist u z = 1 then (1 : ℝ) else 0) =
        (n : ℝ) := fun u _ ↦ by
      have hsph : (Finset.univ.filter fun z : Fin n → Bool ↦ hammingDist u z = 1) =
          TauCeti.hammingSphere u 1 := by ext z; simp [TauCeti.mem_hammingSphere]
      rw [← Finset.sum_filter, hsph, Finset.sum_const, nsmul_eq_mul, mul_one, hsph_card]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpair_z : ∀ u v : Fin n → Bool, u ≠ v →
      ((Finset.univ.filter fun z : Fin n → Bool ↦
        hammingDist u z = 1 ∧ hammingDist v z = 1).card : ℝ) ≤
        if hammingDist u v ≤ 2 then 2 else 0 := fun u v huv ↦ by
    let Z := Finset.univ.filter fun z : Fin n → Bool ↦ hammingDist u z = 1 ∧ hammingDist v z = 1
    by_cases hle2 : hammingDist u v ≤ 2
    · simp only [hle2, ↓reduceIte]; obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
      have hsub : Z ⊆ {flipBit u i, flipBit v i} := fun z hz ↦ by
        obtain ⟨huz, hvz⟩ := (Finset.mem_filter.mp hz).2; by_cases huz_i : u i = z i
        · rw [eq_flipBit_of_hammingDist_eq_one hvz (fun h ↦ hi (huz_i.trans h.symm))]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [eq_flipBit_of_hammingDist_eq_one huz huz_i]; exact Finset.mem_insert_self _ _
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [hle2, ↓reduceIte]
      have hempty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        obtain ⟨huz, hvz⟩ := (Finset.mem_filter.mp hz).2
        have htri := hammingDist_triangle u z v; rw [hammingDist_comm z v] at htri; omega
      simp [Z, hempty]
  have hsum_m2 : (∑ z : Fin n → Bool, (m z : ℝ) * ((m z : ℝ) - 1)) ≤
      2 * (M + 1) * (n : ℝ) * (S.card : ℝ) := by
    have hpt_z : ∀ z : Fin n → Bool, (m z : ℝ) * ((m z : ℝ) - 1) = ∑ u ∈ S, ∑ v ∈ S,
        if u ≠ v ∧ hammingDist u z = 1 ∧ hammingDist v z = 1 then (1 : ℝ) else 0 := fun z ↦ by
      let T := S.filter fun u ↦ hammingDist u z = 1
      have hsqT : (T.card : ℝ) * ((T.card : ℝ) - 1) =
          ∑ u ∈ T, ∑ v ∈ T, if u ≠ v then (1 : ℝ) else 0 := by
        have hinner : ∀ u ∈ T, (∑ v ∈ T, if u ≠ v then (1 : ℝ) else 0) = (T.card : ℝ) - 1 :=
          fun u hu ↦ by
            have hflt : (T.filter fun v ↦ u ≠ v) = T.erase u := by
              ext v; simp [Finset.mem_erase, eq_comm, and_comm]
            rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      change (T.card : ℝ) * ((T.card : ℝ) - 1) = _; rw [hsqT]; simp only [T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases h1 : hammingDist u z = 1
      · simp only [h1, ↓reduceIte, true_and]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h2 : hammingDist v z = 1 <;> by_cases h3 : u ≠ v <;> simp [h2, h3]
      · simp [h1]
    simp_rw [hpt_z]; rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ)]
    have hswap : ∀ u ∈ S, ∀ v ∈ S, (∑ z : Fin n → Bool,
        if u ≠ v ∧ hammingDist u z = 1 ∧ hammingDist v z = 1 then (1 : ℝ) else 0) ≤
        if u ≠ v ∧ hammingDist u v ≤ 2 then 2 else 0 := fun u _ v _ ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · simp only [ne_eq, huv, not_false_eq_true, true_and, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one]; exact hpair_z u v huv
    have hdeg12 : ∀ u ∈ S,
        ((S.filter fun v ↦ u ≠ v ∧ hammingDist u v ≤ 2).card : ℝ) ≤ (M + 1) * (n : ℝ) :=
      fun u hu ↦ by
        have hsub : (S.filter fun v ↦ u ≠ v ∧ hammingDist u v ≤ 2) ⊆
            TauCeti.hammingSphere u 1 ∪ S.filter (fun v ↦ hammingDist u v = 2) := fun v hv ↦ by
          obtain ⟨hvS, huv, hle2⟩ := Finset.mem_filter.mp hv
          have hpos : 1 ≤ hammingDist u v :=
            Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr huv)
          rw [Finset.mem_union, TauCeti.mem_hammingSphere, Finset.mem_filter]
          rcases (by omega : hammingDist u v = 1 ∨ hammingDist u v = 2) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨hvS, h2⟩
        have hcard_nat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [hsph_card] at hcard_nat
        linarith [hdeg u hu, (show ((S.filter fun v ↦ u ≠ v ∧ hammingDist u v ≤ 2).card : ℝ) ≤
          (n : ℝ) + ((S.filter fun v ↦ hammingDist u v = 2).card : ℝ) by exact_mod_cast hcard_nat)]
    calc (∑ u ∈ S, ∑ v ∈ S, ∑ z : Fin n → Bool,
            if u ≠ v ∧ hammingDist u z = 1 ∧ hammingDist v z = 1 then (1 : ℝ) else 0)
        ≤ ∑ u ∈ S, ∑ v ∈ S, if u ≠ v ∧ hammingDist u v ≤ 2 then (2 : ℝ) else 0 :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hswap u hu v hv
      _ = ∑ u ∈ S, 2 * ((S.filter fun v ↦ u ≠ v ∧ hammingDist u v ≤ 2).card : ℝ) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ _u ∈ S, 2 * ((M + 1) * (n : ℝ)) :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hdeg12 u hu) (by norm_num)
      _ = 2 * (M + 1) * (n : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_sq : (∑ z : Fin n → Bool, (m z : ℝ) ^ 2) ≤ (2 * M + 3) * (n : ℝ) * (S.card : ℝ) := by
    have hid : (∑ z : Fin n → Bool, (m z : ℝ) ^ 2) =
        (∑ z : Fin n → Bool, (m z : ℝ) * ((m z : ℝ) - 1)) + ∑ z : Fin n → Bool, (m z : ℝ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hcs : ((n : ℝ) * (S.card : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ n * ∑ z : Fin n → Bool, (m z : ℝ) ^ 2 := by
    let avg : ℝ := (n : ℝ) * (S.card : ℝ) / (2 : ℝ) ^ n
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hnonneg : 0 ≤ ∑ z : Fin n → Bool, ((m z : ℝ) - avg) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcard_univ : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hexp : (∑ z : Fin n → Bool, ((m z : ℝ) - avg) ^ 2) =
        (∑ z : Fin n → Bool, (m z : ℝ) ^ 2) - 2 * avg * (∑ z : Fin n → Bool, (m z : ℝ)) +
          (2 : ℝ) ^ n * avg ^ 2 := by
      simp_rw [show ∀ z : Fin n → Bool, ((m z : ℝ) - avg) ^ 2 =
          (m z : ℝ) ^ 2 - 2 * avg * (m z : ℝ) + avg ^ 2 from fun _ ↦ by ring,
        sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard_univ]
    rw [hsum_m] at hexp
    have hsimpl : 2 * avg * ((n : ℝ) * (S.card : ℝ)) - (2 : ℝ) ^ n * avg ^ 2 =
        ((n : ℝ) * (S.card : ℝ)) ^ 2 / (2 : ℝ) ^ n := by
      dsimp [avg]; field_simp [hpow_pos.ne']; ring
    have hdiv : ((n : ℝ) * (S.card : ℝ)) ^ 2 / (2 : ℝ) ^ n ≤
        ∑ z : Fin n → Bool, (m z : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ hpow_pos] at hdiv; linarith
  have hmul : ((n : ℝ) * (S.card : ℝ)) ^ 2 ≤
      (2 * M + 3) * (2 : ℝ) ^ n * ((n : ℝ) * (S.card : ℝ)) :=
    hcs.trans ((mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans_eq (by ring))
  have hprod_pos : 0 < (n : ℝ) * (S.card : ℝ) := mul_pos hn_pos hScard_pos
  rw [le_div_iff₀ hn_pos, mul_comm]; nlinarith

private lemma card_le_of_sum_sq_le {ι : Type*} {I A : Finset ι} {g : ι → ℝ}
    {τ B : ℝ} (hτ : 0 < τ) (hsub : A ⊆ I) (hge : ∀ x ∈ A, τ ≤ |g x|)
    (hsum : ∑ x ∈ I, (g x) ^ 2 ≤ B) : (A.card : ℝ) ≤ B / τ ^ 2 := by
  rw [le_div_iff₀ (pow_pos hτ 2)]; refine (?_ : _ ≤ ∑ x ∈ I, (g x) ^ 2).trans hsum
  calc (A.card : ℝ) * τ ^ 2 = ∑ _x ∈ A, τ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ A, (g x) ^ 2 := Finset.sum_le_sum fun x hx ↦ by
        simpa [sq, sq_abs] using mul_self_le_mul_self hτ.le (hge x hx)
    _ ≤ ∑ x ∈ I, (g x) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Finite-blocklength Walsh–Hadamard + degree-2 Bessel cardinality upper bound for DID codes in
the constant-error regime ($\lambda_1 + \lambda_2 \le 1 - \varepsilon$, $\varepsilon > 0$). -/
theorem maxDIDCard_le_const_mul_two_pow_div (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) {lam1 lam2 ε : ℝ} (h1 : 0 ≤ lam1) (hε : 0 < ε)
    (hsum : lam1 + lam2 ≤ 1 - ε) :
    (maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 : ℝ) ≤
      (2 * ((18 * ((1 - 2 * δ) ^ 2 / (δ * (1 - δ))) +
        9 * ((1 - 2 * δ) ^ 2 / (δ * (1 - δ))) ^ 2) / ε ^ 2) + 3) *
        (2 : ℝ) ^ n / (n : ℝ) := by
  classical
  set γ_sq := bscScoreVar δ
  set M := (18 * γ_sq + 9 * γ_sq ^ 2) / ε ^ 2
  have h1m : 0 < 1 - δ := by linarith
  have h1m2 : 0 < 1 - 2 * δ := by linarith
  have hγ_pos : 0 < γ_sq := by dsimp [γ_sq, bscScoreVar]; positivity
  obtain ⟨C, hinj, hC⟩ := exists_didCode_card_eq_maxDIDCard (bsc δ hδ0 hδ1) n h1 lam2
  let S : Finset (Fin n → Bool) := Finset.univ.image C.codewords
  rw [← (show S.card = maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin])]
  refine card_le_of_hammingDist_two_deg_le hn S (by positivity) fun u hu ↦ ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hu
  let A : Set (Fin n → Bool) := {y : Fin n → Bool | boolWordXor (C.codewords i₀) y ∈ C.regions i₀}
  let p0 : (Fin n → Bool) → ℝ := fun y ↦ (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal
  let indA : (Fin n → Bool) → ℝ := fun y ↦ @ite ℝ (y ∈ A) (Classical.propDecidable _) 1 0
  let a : Fin n → ℝ := fun j ↦ ∑ y : Fin n → Bool, p0 y * (indA y * bscScore δ j y)
  let b : Fin n × Fin n → ℝ := fun p ↦
    ∑ y : Fin n → Bool, p0 y * (indA y * (bscScore δ p.1 y * bscScore δ p.2 y))
  let P : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 < p.2
  obtain ⟨hm_var, hm_orth1, hm_var2, hm_orth2⟩ := bscScore_moments δ hδ0 hδ1 (n := n)
  have hp0_nonneg : ∀ y, 0 ≤ p0 y := fun _ ↦ ENNReal.toReal_nonneg
  have hp0_sum : ∑ y : Fin n → Bool, p0 y = 1 :=
    (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false)).sum_toReal_eq_one
  have hindA_sq : ∀ y, (indA y) ^ 2 ≤ 1 := fun y ↦ by
    dsimp [indA]; by_cases hy : y ∈ A <;> simp [hy]
  have hbessel1 : ∑ j : Fin n, (a j) ^ 2 ≤ γ_sq :=
    finite_bessel_le p0 hp0_nonneg hp0_sum Finset.univ (bscScore δ) hγ_pos
      (fun j _ ↦ hm_var j) (fun j _ k _ hjk ↦ hm_orth1 j k hjk) indA hindA_sq
  have hbessel2 : ∑ p ∈ P, (b p) ^ 2 ≤ γ_sq ^ 2 :=
    finite_bessel_le p0 hp0_nonneg hp0_sum P (fun p y ↦ bscScore δ p.1 y * bscScore δ p.2 y)
      (pow_pos hγ_pos 2) (fun p hp ↦ hm_var2 p (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hpq ↦ hm_orth2 p q (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2 hpq) indA hindA_sq
  let Q : Finset (Fin n × Fin n) := P.filter fun p ↦ ε ≤ |a p.1 + a p.2 + b p|
  have hQ_card : (Q.card : ℝ) ≤ M * (n : ℝ) := by
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ε / 3 ≤ |a j|
    let Q₁ := P.filter fun p ↦ ε / 3 ≤ |a p.1|
    let Q₂ := P.filter fun p ↦ ε / 3 ≤ |a p.2|
    let Q₃ := P.filter fun p ↦ ε / 3 ≤ |b p|
    have hQ_sub : Q ⊆ Q₁ ∪ Q₂ ∪ Q₃ := fun p hp ↦ by
      obtain ⟨hpP, hge⟩ := Finset.mem_filter.mp hp
      simp only [Finset.mem_union, Q₁, Q₂, Q₃, Finset.mem_filter, hpP, true_and]
      by_contra hnot; push Not at hnot
      linarith [abs_add_le (a p.1 + a p.2) (b p), abs_add_le (a p.1) (a p.2),
        hnot.1.1, hnot.1.2, hnot.2]
    have hJ_card : (J.card : ℝ) ≤ 9 * γ_sq / ε ^ 2 :=
      (card_le_of_sum_sq_le (by positivity : 0 < ε / 3) (Finset.filter_subset _ _)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hbessel1).trans_eq (by field_simp [hε.ne']; ring)
    have hQ₁ : (Q₁.card : ℝ) ≤ (9 * γ_sq / ε ^ 2) * (n : ℝ) := by
      have hsub : Q₁ ⊆ J ×ˢ (Finset.univ : Finset (Fin n)) := fun p hp ↦ Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩
      have hnat := (Finset.card_le_card hsub).trans_eq (Finset.card_product J Finset.univ)
      rw [Finset.card_fin] at hnat
      exact (show (Q₁.card : ℝ) ≤ (J.card : ℝ) * (n : ℝ) by exact_mod_cast hnat).trans
        (mul_le_mul_of_nonneg_right hJ_card (Nat.cast_nonneg n))
    have hQ₂ : (Q₂.card : ℝ) ≤ (9 * γ_sq / ε ^ 2) * (n : ℝ) := by
      have hsub : Q₂ ⊆ (Finset.univ : Finset (Fin n)) ×ˢ J := fun p hp ↦ Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
      have hnat := (Finset.card_le_card hsub).trans_eq (Finset.card_product Finset.univ J)
      rw [Finset.card_fin] at hnat
      exact (show (Q₂.card : ℝ) ≤ (n : ℝ) * (J.card : ℝ) by exact_mod_cast hnat).trans
        ((mul_comm (n : ℝ) (J.card : ℝ)) ▸ mul_le_mul_of_nonneg_right hJ_card (Nat.cast_nonneg n))
    have hQ₃ : (Q₃.card : ℝ) ≤ (9 * γ_sq ^ 2 / ε ^ 2) * (n : ℝ) := by
      have hc : (Q₃.card : ℝ) ≤ 9 * γ_sq ^ 2 / ε ^ 2 :=
        (card_le_of_sum_sq_le (by positivity : 0 < ε / 3) (Finset.filter_subset _ _)
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2) hbessel2).trans_eq
          (by field_simp [hε.ne']; ring)
      exact (show (Q₃.card : ℝ) ≤ (9 * γ_sq ^ 2 / ε ^ 2) * 1 by linarith).trans
        (mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hn) (by positivity))
    have hunion : (Q.card : ℝ) ≤ (Q₁.card : ℝ) + (Q₂.card : ℝ) + (Q₃.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hQ_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    calc (Q.card : ℝ) ≤ (9 * γ_sq / ε ^ 2) * (n : ℝ) + (9 * γ_sq / ε ^ 2) * (n : ℝ) +
          (9 * γ_sq ^ 2 / ε ^ 2) * (n : ℝ) := by linarith
      _ = M * (n : ℝ) := by dsimp [M]; ring
  have himg_sub : (S.filter fun v ↦ hammingDist (C.codewords i₀) v = 2) ⊆
      Q.image (fun p ↦ boolWordXor (C.codewords i₀) (twoBitWord p.1 p.2)) := by
    intro v hv; obtain ⟨hvS, hdist2⟩ := Finset.mem_filter.mp hv
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hvS
    have hidx_ne : i₀ ≠ idx := fun h ↦ by subst h; simp at hdist2
    let w := boolWordXor (C.codewords i₀) (C.codewords idx)
    have hw_card : (Finset.univ.filter fun i : Fin n ↦ w i = true).card = 2 := by
      have hz : boolWordXor (C.codewords i₀) (fun _ ↦ false) = C.codewords i₀ := by ext r; simp
      have hd : hammingDist (fun _ ↦ false) w = 2 := by
        rw [← hammingDist_boolWordXor_left (C.codewords i₀), hz, boolWordXor_self_left, hdist2]
      exact (show (Finset.univ.filter fun i : Fin n ↦ w i = true) =
        (Finset.univ.filter fun i : Fin n ↦ (false : Bool) ≠ w i) by ext r; cases w r <;> simp) ▸ hd
    obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hw_card
    let p : Fin n × Fin n := if x < y then (x, y) else (y, x)
    have hp_lt : p.1 < p.2 := by
      dsimp [p]; rcases lt_or_gt_of_ne hxy with hlt | hgt
      · simp [hlt]
      · simp [hgt.asymm, hgt]
    have hw_eq : twoBitWord p.1 p.2 = w := by
      ext r; have hpair : ({p.1, p.2} : Finset (Fin n)) = {x, y} := by
        dsimp [p]; by_cases hlt : x < y <;> simp [hlt, Finset.pair_comm]
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
        (by simpa using (show r ∈ ({p.1, p.2} : Finset (Fin n)) ↔ w r = true by
          rw [hpair, ← hset]; simp)))
    have hp_Q : p ∈ Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp, hp_lt⟩, ?_⟩
      let eqv : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := boolWordXor (C.codewords i₀), invFun := boolWordXor (C.codewords i₀),
          left_inv := boolWordXor_self_left _, right_inv := boolWordXor_self_left _ }
      have hshift_A : ∀ cw : Fin n → Bool,
          (∑ z : Fin n → Bool,
            (bscOutputPMF δ hδ0 hδ1 (boolWordXor (C.codewords i₀) cw) z).toReal * indA z) =
            @Finset.sum (Fin n → Bool) ℝ _ Finset.univ fun z ↦
              @ite ℝ (z ∈ C.regions i₀) (Classical.propDecidable _)
                (dmcExtend n (bsc δ hδ0 hδ1) cw z).toReal 0 := fun cw ↦ by
        rw [← Equiv.sum_comp eqv]; simp_rw [← bscOutputPMF_def]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hprob := bscOutputPMF_boolWordXor δ hδ0 hδ1 (C.codewords i₀) cw z
        have hind : indA (eqv z) =
            @ite ℝ (z ∈ C.regions i₀) (Classical.propDecidable _) 1 0 := by
          simp only [indA, A, eqv, Equiv.coe_fn_mk, Set.mem_ofPred_eq, boolWordXor_self_left]
        change (bscOutputPMF δ hδ0 hδ1 (boolWordXor (C.codewords i₀) cw)
          (boolWordXor (C.codewords i₀) z)).toReal * indA (eqv z) = _
        rw [hprob, hind]; by_cases hzA : z ∈ C.regions i₀ <;> simp [hzA]
      have h0 : boolWordXor (C.codewords i₀) (C.codewords i₀) = fun _ ↦ false := by ext r; simp
      have hB0_A : (∑ z : Fin n → Bool, p0 z * indA z) =
          1 - didTypeIError (bsc δ hδ0 hδ1) C i₀ := by
        dsimp [p0]; rw [← h0, hshift_A (C.codewords i₀), ← one_sub_didTypeIError]
      have hBw_A : (∑ z : Fin n → Bool,
          (bscOutputPMF δ hδ0 hδ1 (twoBitWord p.1 p.2) z).toReal * indA z) =
          didTypeIIError (bsc δ hδ0 hδ1) C i₀ idx := by
        rw [hw_eq, hshift_A (C.codewords idx), ← didTypeIIError_def]
      have hdiff : (∑ z : Fin n → Bool,
          (bscOutputPMF δ hδ0 hδ1 (twoBitWord p.1 p.2) z).toReal * indA z) -
          (∑ z : Fin n → Bool, p0 z * indA z) = a p.1 + a p.2 + b p := by
        simp_rw [toReal_bscOutputPMF_twoBitWord δ hδ0 hδ1 hp_lt.ne]
        have hpt : ∀ z : Fin n → Bool, p0 z * (1 + bscScore δ p.1 z + bscScore δ p.2 z +
            bscScore δ p.1 z * bscScore δ p.2 z) * indA z - p0 z * indA z =
            p0 z * (indA z * bscScore δ p.1 z) + p0 z * (indA z * bscScore δ p.2 z) +
              p0 z * (indA z * (bscScore δ p.1 z * bscScore δ p.2 z)) := fun _ ↦ by ring
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun z _ ↦ hpt z,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact (by linarith [hC.1 i₀, hC.2 i₀ idx hidx_ne] : ε ≤ -(a p.1 + a p.2 + b p)).trans
        (neg_le_abs _)
    exact Finset.mem_image.mpr ⟨p, hp_Q, hw_eq ▸ boolWordXor_self_left _ _⟩
  exact (Nat.cast_le.mpr ((Finset.card_le_card himg_sub).trans Finset.card_image_le)).trans hQ_card

end WalshHadamardConverse

section ConverseRateBounds

private lemma qaryEntropyBase_two_le_mul_log_inv_add_one {x : ℝ} (hx1 : x < 1) :
    Real.qaryEntropyBase 2 x ≤ x * (Real.log (1 / x) + 1) / Real.log 2 := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1sub_bound : -(1 - x) * Real.log (1 - x) ≤ x := by
    have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos); rw [Real.log_inv] at hinv_le
    linarith [mul_le_mul_of_nonneg_left hinv_le h1mx_pos.le,
      show (1 - x) * ((1 - x)⁻¹ - 1) = x by field_simp [h1mx_pos.ne']; ring]
  have hexp : Real.qaryEntropyBase 2 x =
      (-x * Real.log x + (-(1 - x) * Real.log (1 - x))) / Real.log 2 := by
    rw [Real.qaryEntropyBase_eq_logb]; norm_num [Real.logb]; ring
  rw [hexp]; refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rw [one_div, Real.log_inv]; linarith

private lemma half_le_qaryEntropyBase_two_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    x / 2 ≤ Real.qaryEntropyBase 2 x - Real.qaryEntropyBase 2 (x / 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.qaryEntropyBase 2 u - u
  have hderiv : ∀ u ∈ interior (Set.Icc (0 : ℝ) (1 / 4)),
      HasDerivAt g (((Real.log (((2 : ℕ) : ℝ) - 1) + Real.log (1 - u) - Real.log u) /
        Real.log ((2 : ℕ) : ℝ)) - 1) u := fun u hu ↦ by
    rw [interior_Icc] at hu
    exact (Real.hasDerivAt_qaryEntropyBase 2 hu.1.ne' (by linarith [hu.2])).sub (hasDerivAt_id u)
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (((Real.qaryEntropyBase_continuous 2).sub continuous_id).continuousOn)
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u hu).deriv]; rw [interior_Icc] at hu
    have hlog_le : Real.log (2 * u) ≤ Real.log (1 - u) :=
      Real.log_le_log (by linarith [hu.1]) (by linarith [hu.2])
    rw [Real.log_mul two_ne_zero hu.1.ne'] at hlog_le
    norm_num; rw [one_le_div (Real.log_pos one_lt_two)]; linarith
  have hle := @hg_mono (x / 2) ⟨by linarith, by linarith⟩ x ⟨hx0, hx4⟩ (by linarith)
  dsimp [g] at hle; linarith

/-- Converse rate bound in the $\alpha = 0$ (constant-error) regime, with a universal constant
$C_2 \in (0, 1/2)$ independent of $\varepsilon$, $\lambda_1$, and $\lambda_2$. -/
theorem converse_rate_bound_zero (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C₂ > 0, C₂ < 1 / 2 ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ lam1 n ∧ lam1 n + lam2 n ≤ 1 - ε) →
      ∀ᶠ n in Filter.atTop,
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
          1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ)) := by
  refine ⟨1 / 4, by norm_num, by norm_num, fun {ε} hε {lam1 lam2} hlam ↦ ?_⟩
  set K := 2 * ((18 * ((1 - 2 * δ) ^ 2 / (δ * (1 - δ))) +
    9 * ((1 - 2 * δ) ^ 2 / (δ * (1 - δ))) ^ 2) / ε ^ 2) + 3
  have h1m : 0 < 1 - δ := by linarith
  have h1m2 : 0 < 1 - 2 * δ := by linarith
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [hlam, Filter.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop ((4 * Real.log K + Real.log 4 + 1) / 3)]
    with n hn_lam hn2 hlogn
  dsimp only [Function.comp_apply] at hlogn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlogb_le : Real.logb 2 (maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) : ℝ) ≤
      (n : ℝ) - Real.logb 2 (n : ℝ) + Real.logb 2 K := by
    have hle := Real.logb_le_logb_of_le one_lt_two
      (Nat.cast_pos.mpr (one_le_maxDIDCard (bsc δ hδ0 hδ1) n hn_lam.1 (lam2 n)))
      (maxDIDCard_le_const_mul_two_pow_div δ hδ0 hδ1 hn1 hn_lam.1 hε hn_lam.2)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Real.logb_div (mul_pos hK_pos hpow_pos).ne' hn_pos.ne',
      Real.logb_mul hK_pos.ne' hpow_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hle; linarith
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hent_le := qaryEntropyBase_two_le_mul_log_inv_add_one
    ((div_lt_one hn_pos).mpr (by linarith) : (1 / 4 : ℝ) / (n : ℝ) < 1)
  rw [show 1 / ((1 / 4 : ℝ) / (n : ℝ)) = 4 * (n : ℝ) by field_simp [hn_pos.ne'],
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hn_pos.ne'] at hent_le
  rw [optimalDIDRate_def]
  have hgap : Real.qaryEntropyBase 2 ((1 / 4 : ℝ) / (n : ℝ)) ≤
      (Real.logb 2 (n : ℝ) - Real.logb 2 K) / (n : ℝ) := by
    refine hent_le.trans ?_; simp only [Real.logb]
    rw [show (1 / 4 : ℝ) / (n : ℝ) * (Real.log 4 + Real.log (n : ℝ) + 1) / Real.log 2 =
        ((Real.log 4 + Real.log (n : ℝ) + 1) / 4) / (Real.log 2 * (n : ℝ)) by
          field_simp [hn_pos.ne', hlog2_pos.ne'],
      show (Real.log (n : ℝ) / Real.log 2 - Real.log K / Real.log 2) / (n : ℝ) =
        (Real.log (n : ℝ) - Real.log K) / (Real.log 2 * (n : ℝ)) by
          field_simp [hn_pos.ne', hlog2_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hdiv : Real.logb 2 (maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) : ℝ) / (n : ℝ) ≤
      1 - (Real.logb 2 (n : ℝ) - Real.logb 2 K) / (n : ℝ) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn_pos]; linarith
  linarith

/-- Finite-blocklength converse rate bound for deterministic identification over
$\mathrm{BSC}(\delta)$ across all polynomial reliability exponents $\alpha \in [0, 1]$, with a
constant $C_2 \in (0, 1/2)$ depending only on $(\delta, \alpha, c_{\mathrm{lo}})$. -/
theorem converse_rate_bound (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_lo : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hc_lo : 0 < c_lo) :
    ∃ C₂ > 0, C₂ < 1 / 2 ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n ≤ 1 - ε) →
      (∀ᶠ n : ℕ in Filter.atTop,
        c_lo * (n : ℝ) ^ α ≤ -Real.log (reliabilityParam lam1 lam2 n)) →
      ∀ᶠ n : ℕ in Filter.atTop,
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
          1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ) ^ (1 - α)) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · obtain ⟨C₂, hC₂_pos, hC₂_lt, hzero⟩ := converse_rate_bound_zero δ hδ0 hδ1
    refine ⟨C₂, hC₂_pos, hC₂_lt, fun {ε} hε0 {lam1 lam2} hlam _ ↦ ?_⟩
    filter_upwards [hzero hε0 (hlam.mono fun _ hn ↦ ⟨hn.1.le, hn.2.2⟩),
      Filter.eventually_ge_atTop 1] with n hn _
    simpa using hn
  · set L := Real.log ((1 - δ) / δ)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    set c₁ := min (c_lo / (8 * L)) (1 / 4)
    have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by norm_num)
    have hc₁_le : c₁ ≤ 1 / 4 := min_le_right _ _
    refine ⟨c₁ / 2, by positivity, by linarith, fun {ε} hε0 {lam1 lam2} hlam hrel ↦ ?_⟩
    set β := α / 2; have hβ_pos : 0 < β := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    filter_upwards [hlam, hrel, Filter.eventually_ge_atTop 2,
      ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (max (1 / c₁) ((2 * (-Real.log ε + 3 * L)) / c_lo)),
      ((tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (4 / (β * c₁ * Real.log 2))] with n hn_lam hn_rel hn2 hn_α hn_β
    dsimp only [Function.comp_apply] at hn_α hn_β
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    set x_n := c₁ / (n : ℝ) ^ (1 - α)
    have hx_pos : 0 < x_n := by positivity
    have hx_le_quarter : x_n ≤ 1 / 4 :=
      (div_le_self hc₁_pos.le (Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by linarith [hα.2]))
        ).trans (min_le_right _ _)
    rw [show (c₁ / 2) / (n : ℝ) ^ (1 - α) = x_n / 2 by dsimp [x_n]; ring]
    by_cases hcard2 : 2 ≤ maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n)
    · obtain ⟨C, hinj, hC⟩ :=
        exists_didCode_card_eq_maxDIDCard (bsc δ hδ0 hδ1) n hn_lam.1.le (lam2 n)
      let t : ℕ := ⌊2 * c₁ * (n : ℝ) ^ α⌋₊
      have ht_le_real : (t : ℝ) ≤ 2 * c₁ * (n : ℝ) ^ α := Nat.floor_le (by positivity)
      have hc₁_nα_ge1 : 1 ≤ c₁ * (n : ℝ) ^ α := by
        have h1 : 1 / c₁ ≤ (n : ℝ) ^ α := (le_max_left _ _).trans hn_α
        rwa [div_le_iff₀ hc₁_pos, mul_comm] at h1
      have ht_ge_real : c₁ * (n : ℝ) ^ α ≤ (t : ℝ) := by
        linarith [Nat.sub_one_lt_floor (2 * c₁ * (n : ℝ) ^ α)]
      have hadd_rpow : (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
      have hxn_mul : x_n * (n : ℝ) = c₁ * (n : ℝ) ^ α := by
        dsimp [x_n]; rw [div_mul_eq_mul_div, div_eq_iff
          (Real.rpow_pos_of_pos hn_pos (1 - α)).ne', mul_assoc, hadd_rpow]
      have htn_le_half : (t : ℝ) / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; nlinarith
      have ht_le_n : t ≤ n := by
        exact_mod_cast (show (t : ℝ) ≤ (n : ℝ) by linarith [(div_le_iff₀ hn_pos).mp htn_le_half])
      have hxn_le_tn : x_n ≤ (t : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
      have hsep : ∀ x ∈ Finset.univ.image C.codewords, ∀ y ∈ Finset.univ.image C.codewords,
          x ≠ y → 2 * t + 1 ≤ hammingDist x y := by
        intro x hx y hy hxy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        have hdist_lo := minDist_lower_bound_of_likelihood_ratio δ hδ0 hδ1 hn_lam.1
          hn_lam.2.1 (by linarith [hn_lam.2.2]) hC (fun h ↦ hxy (congrArg C.codewords h))
        have hlog_ge := Real.log_le_log hε0 (by linarith [hn_lam.2.2] : ε ≤ 1 - (lam1 n + lam2 n))
        have hnα_ge2 := (div_le_iff₀ hc_lo).mp ((le_max_right _ _).trans hn_α)
        have hnum_ge : (c_lo / 2) * (n : ℝ) ^ α + 3 * L ≤
            -Real.log (reliabilityParam lam1 lam2 n) + Real.log (1 - (lam1 n + lam2 n)) := by
          linarith [hn_rel]
        have hdiv_ge : (c_lo / (2 * L)) * (n : ℝ) ^ α + 3 ≤
            (hammingDist (C.codewords i) (C.codewords j) : ℝ) := by
          rw [← show ((c_lo / 2) * (n : ℝ) ^ α + 3 * L) / L = (c_lo / (2 * L)) * (n : ℝ) ^ α + 3 by
            field_simp [hL_pos.ne']]
          exact (div_le_div_of_nonneg_right hnum_ge hL_pos.le).trans hdist_lo
        have h4c₁ : 4 * c₁ ≤ c_lo / (2 * L) := by
          have := mul_le_mul_of_nonneg_left (min_le_left (c_lo / (8 * L)) (1 / 4))
            (by norm_num : (0 : ℝ) ≤ 4)
          linarith [show 4 * (c_lo / (8 * L)) = c_lo / (2 * L) by ring]
        exact_mod_cast (show (2 * (t : ℝ) + 1) ≤ (hammingDist (C.codewords i) (C.codewords j) : ℝ)
          by linarith [mul_le_mul_of_nonneg_right h4c₁ (Real.rpow_nonneg hn_pos.le α)])
      have himg_card : (Finset.univ.image C.codewords).card =
          maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hcard_code : maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
          TauCeti.maxHammingCodeCard 2 n (2 * t + 1) := by
        rw [← himg_card]
        exact TauCeti.card_le_maxHammingCodeCard hsep (Fintype.card_fin n) Fintype.card_bool
      have hpack_real : (maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) : ℝ) *
          (TauCeti.hammingBallVolume 2 n t : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.mul_le_mul_right _ hcard_code).trans
          (TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le 2 n t)
      have hmul_vol := (mul_le_mul_of_nonneg_left
        (TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume (by decide : 2 ≤ 2) hn1 ht_le_n)
        (Nat.cast_nonneg _)).trans hpack_real
      have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ))) :=
        Real.rpow_pos_of_pos two_pos _
      have hcard_rpow : (maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) : ℝ) ≤
          (n + 1 : ℝ) * (2 : ℝ) ^ n /
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ))) := by
        rw [le_div_iff₀ hrpow_pos]
        have := mul_le_mul_of_nonneg_left hmul_vol (by positivity : (0 : ℝ) ≤ n + 1)
        field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)] at this; linarith
      have hrate_raw : optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤
          1 - Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) +
            Real.logb 2 (n + 1 : ℝ) / (n : ℝ) := by
        have hlogb := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (by omega)) hcard_rpow
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [Real.logb_div (by positivity) hrpow_pos.ne',
          Real.logb_mul (by positivity) hpow_pos.ne', Real.logb_pow,
          Real.logb_rpow two_pos one_lt_two.ne', Real.logb_self_eq_one one_lt_two, mul_one] at hlogb
        rw [optimalDIDRate_def, div_le_iff₀ hn_pos]
        linarith [show (1 - Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) +
          Real.logb 2 (n + 1 : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) -
          (n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) + Real.logb 2 (n + 1 : ℝ) by
            field_simp [hn_pos.ne']]
      have hent_mono : Real.qaryEntropyBase 2 x_n ≤
          Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) := by
        rcases eq_or_lt_of_le hxn_le_tn with heq | hlt
        · rw [heq]
        · have hmono := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
          rw [show (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hmono
          exact (hmono ⟨hx_pos.le, by linarith⟩ ⟨by positivity, htn_le_half⟩ hlt).le
      have hent_gap := half_le_qaryEntropyBase_two_sub_half hx_pos.le hx_le_quarter
      have hlogb_le_half_xn : Real.logb 2 (n + 1 : ℝ) / (n : ℝ) ≤ x_n / 2 := by
        have hn2_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
        have hlog_np1 : Real.log (n + 1 : ℝ) ≤ 2 * Real.log (n : ℝ) :=
          (Real.log_le_log (by positivity) (by nlinarith : (n + 1 : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
            (by rw [Real.log_pow]; norm_num)
        have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) ^ β / β := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos β)
          rw [Real.log_rpow hn_pos] at h1; rw [le_div_iff₀ hβ_pos]; linarith
        have hlogb_np1 : Real.logb 2 (n + 1 : ℝ) ≤ (c₁ / 2) * (n : ℝ) ^ α := by
          have hα_eq : (n : ℝ) ^ α = (n : ℝ) ^ β * (n : ℝ) ^ β := by
            rw [← Real.rpow_add hn_pos]; congr 1; dsimp [β]; ring
          have h1 : Real.logb 2 (n + 1 : ℝ) ≤ (2 / (β * Real.log 2)) * (n : ℝ) ^ β := by
            rw [Real.logb]
            have hle : Real.log (n + 1 : ℝ) ≤ (2 / β) * (n : ℝ) ^ β := by
              have := mul_le_mul_of_nonneg_left hlog_n (by norm_num : (0 : ℝ) ≤ 2)
              linarith [show 2 * ((n : ℝ) ^ β / β) = (2 / β) * (n : ℝ) ^ β by ring]
            exact (div_le_div_of_nonneg_right hle hlog2_pos.le).trans_eq (by ring)
          have h2 : 2 / (β * Real.log 2) ≤ (c₁ / 2) * (n : ℝ) ^ β := by
            have := (div_le_iff₀ (by positivity : 0 < β * c₁ * Real.log 2)).mp hn_β
            rw [div_le_iff₀ (by positivity : 0 < β * Real.log 2)]; linarith
          exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans_eq
            (by rw [hα_eq]; ring)
        rw [div_le_iff₀ hn_pos]; linarith
      linarith
    · have hcard1 : maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) = 1 := by
        have hge1 := one_le_maxDIDCard (bsc δ hδ0 hδ1) n hn_lam.1.le (lam2 n); omega
      rw [optimalDIDRate_def, hcard1]; simp only [Nat.cast_one, Real.logb_one, zero_div]
      linarith [Real.qaryEntropyBase_le_one (q := 2) (by decide)
        (by linarith : 0 ≤ x_n / 2) (by linarith : x_n / 2 ≤ 1)]

end ConverseRateBounds

end Papers.arxiv_2608_03282
