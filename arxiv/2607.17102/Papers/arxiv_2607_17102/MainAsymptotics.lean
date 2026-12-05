module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Papers.arxiv_2607_17102.DiagonalAsymp
public import Papers.arxiv_2607_17102.HotellingProtocols
public import Papers.arxiv_2607_17102.StirlingSaddle

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Saddle-Point Asymptotics for Hotelling Protocol Counts (`arXiv:2607.17102v1`)

This module formalizes the saddle-point maximization and polynomial-ratio asymptotics for the
number $u(m, n)$ of Hotelling protocols from Steven E. Landsburg, *Some Integer Sequences Arising
From Game Theory* (`arXiv:2607.17102v1`). It defines the saddle-point constants
$r_0 = \log(1 + \sqrt{\zeta})$, $\alpha_0 = \sqrt{\zeta} / (r_0 (1 + \sqrt{\zeta}))$, and
$Z = 1 / r_0$ with decimal brackets including $5.30481 < Z^2 < 5.30482$, introduces the separable
majorant $\widehat{u}(m, n) = \Theta_m \Theta_n$, proves uniform logarithmic and polynomial-ratio
bounds for $\Psi_m(i) = i! \genfrac{\{}{\}}{0pt}{}{m}{i} \zeta^{-i/2}$, shows that
$\psi(\alpha) = f(\alpha) + \alpha \log(\zeta^{-1/2})$ attains its strict global maximum on
$(0, 1]$ uniquely at $\alpha_0$ with value $\log Z$, and establishes
$\widehat{u}(n, n) = (n!)^2 Z^{2n} n^{O(1)}$, $u(n, n) = (n!)^2 Z^{2n} n^{O(1)}$, the general
off-diagonal upper bound, and formal counterexamples for statement discrepancies in the source.

## Main declarations

- `r0Const`, `alpha0Const`, `zConst`: saddle constants $r_0$, $\alpha_0 = \phi(r_0)$, and
  $Z = 1 / r_0$, inversion identity `saddleR_alpha0Const`, and decimal enclosures.
- `tHat`, `psiTerm`, `thetaSum`, `phiLog`, `uHat`: majorant weights $\widehat{t}(i, j)$, summands
  $\Psi_m(i)$, row sums $\Theta_m$, logarithmic exponent $\Phi_m(i)$, and separable majorant
  $\widehat{u}(m, n) = \Theta_m \Theta_n$ (`uHat_eq_thetaSum_mul`).
- `uNum_le_two_mul_uHat`, `uNum_isBigO_uHat`, `abs_log_psiTerm_sub_le`,
  `psiTerm_isPolyRatioUniform`: majorization $u(m, n) \le 2 \widehat{u}(m, n)$ and uniform
  logarithmic and polynomial-ratio Stirling approximations for $1 \le i \le m$.
- `psiRate`, `hasDerivAt_psiRate`, `deriv_psiRate_eq_zero_iff`, `psiRate_alpha0Const`,
  `psiRate_lt_of_ne`, `isMaxOn_psiRate_Ioc`, `maxPsiTerm`, `nearestAlphaIdx`,
  `psiTerm_nearestAlphaIdx_isPolyRatio`, `maxPsiTerm_isPolyRatio`, `thetaSum_isPolyRatio`:
  rate maximization on $(0, 1]$ and row-sum asymptotics $\Theta_m = m! Z^m m^{O(1)}$.
- `uHat_diag_isPolyRatio`, `tNum_nearestAlphaIdx_isPolyRatio`, `uNum_diag_ge_term`,
  `uNum_diag_isPolyRatio`, `uNum_le_factorial_mul_zConst_pow_mul_rpow`,
  `uNum_le_factorial_mul_zConst_pow_mul_rpow_of_ne`: diagonal polynomial-ratio asymptotics for
  $\widehat{u}(n, n)$ and $u(n, n)$, and upper bounds for $m + n \ge 1$ and $m \ne n$.
- `hSeq`, `hHatExact`, `hHatRounded`, `hSeq_isPolyRatio_hHatExact`,
  `tendsto_hSeq_div_hHatRounded_zero`, `not_hSeq_isPolyRatio_hHatRounded`,
  `not_two_pow_mul_gDiag_one_neg_sign_isBigO`, `not_stirlingSecond_zero_isPolyRatio`,
  `psiTerm_zero_eq_zero`, `not_eventually_psiTerm_zero_eq_exp`: diagonal Hotelling sequence
  comparisons and formal counterexamples for source statement discrepancies.

## Source correspondence

`vercounts-arxiv.tex`, Sections 9–10 (lines 639–800):
- **Constants 9.1** (lines 643–647): `r0Const`, `r0Const_gt`, `r0Const_lt`, `alpha0Const`,
  `alpha0Const_eq_saddlePhi`, `alpha0Const_gt`, `alpha0Const_lt`, `saddleR_alpha0Const`, `zConst`,
  `zConst_gt`, `zConst_lt`, `zConst_sq_gt`, `zConst_sq_lt`.
- **Notation 9.2** (lines 654–664): `tHat`, `zeta_rpow_neg_half_gt`, `zeta_rpow_neg_half_lt`,
  `psiTerm`, `thetaSum`, `phiLog`, `uHat`, `uHat_eq_thetaSum_mul`.
- **Proposition 9.5** (lines 689–693): `uNum_le_two_mul_uHat`, `uNum_isBigO_uHat`.
- **Proposition 9.6** (lines 698–701): `abs_log_psiTerm_sub_le`, `psiTerm_isPolyRatioUniform`.
- **Theorem 9.7(a)–(b) & Eqs. (9.3)–(9.4)** (lines 703–728): `psiRate`, `phiLog_eq_mul_psiRate`,
  `hasDerivAt_psiRate`, `deriv_psiRate_eq_zero_iff`, `psiRate_alpha0Const`, `psiRate_lt_of_ne`,
  `isMaxOn_psiRate_Ioc`, `psiTerm_le_factorial_mul_zConst_pow`, `maxPsiTerm`, `nearestAlphaIdx`,
  `psiTerm_nearestAlphaIdx_isPolyRatio`, `maxPsiTerm_isPolyRatio`, `thetaSum_isPolyRatio`.
- **Corollary 9.8(a)–(b) & Observations 1–4** (lines 731–757): `uHat_diag_isPolyRatio`,
  `tNum_nearestAlphaIdx_isPolyRatio`, `uNum_diag_ge_term`, `uNum_diag_isPolyRatio`.
- **Remarks on $m \ne n$** (lines 767–772): `uNum_le_factorial_mul_zConst_pow_mul_rpow`,
  `uNum_le_factorial_mul_zConst_pow_mul_rpow_of_ne`.
- **Section 10 Concluding Remarks** (lines 777–794): `hSeq`, `hHatExact`, `hHatRounded`,
  `hSeq_isPolyRatio_hHatExact`.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2607_17102

/-! ### Optimal Saddle-Point Constants and Decimal Enclosures -/

/-- The optimal saddle-point parameter $r_0 = \log(1 + \sqrt{\zeta})$. -/
noncomputable def r0Const : ℝ := Real.log (1 + Real.sqrt zeta)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».r0Const`. -/
theorem r0Const_def : r0Const = Real.log (1 + Real.sqrt zeta) := rfl

private lemma sqrt_zeta_gt : (0.54368897 : ℝ) < Real.sqrt zeta := by
  rw [Real.lt_sqrt (by norm_num)]; linarith [zeta_gt]

private lemma sqrt_zeta_lt : Real.sqrt zeta < 0.54368907 := by
  rw [Real.sqrt_lt' (by norm_num)]; linarith [zeta_lt]

private lemma one_add_sqrt_zeta_pos : 0 < 1 + Real.sqrt zeta := by
  linarith [Real.sqrt_pos.2 zeta_pos]

/-- Strict positivity $0 < r_0$. -/
theorem r0Const_pos : 0 < r0Const :=
  Real.log_pos (by linarith [Real.sqrt_pos.2 zeta_pos])

/-- Verified decimal lower bound $0.4341749 < r_0$. -/
theorem r0Const_gt : (0.4341749 : ℝ) < r0Const := by
  rw [r0Const_def, Real.lt_log_iff_exp_lt one_add_sqrt_zeta_pos]
  have hexp := Real.exp_bound' (x := (0.4341749 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by decide)
  have hsum : (∑ m ∈ Finset.range 8, (0.4341749 : ℝ) ^ m / (m.factorial : ℝ)) +
      (0.4341749 : ℝ) ^ 8 * ((8 : ℝ) + 1) / ((8 : ℕ).factorial * (8 : ℝ)) <
      1 + 0.54368897 := by norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [sqrt_zeta_gt]

/-- Verified decimal upper bound $r_0 < 0.4341752$. -/
theorem r0Const_lt : r0Const < 0.4341752 := by
  rw [r0Const_def, Real.log_lt_iff_lt_exp one_add_sqrt_zeta_pos]
  have hexp := Real.sum_le_exp_of_nonneg (x := (0.4341752 : ℝ)) (by norm_num) 8
  have hsum : 1 + 0.54368907 <
      ∑ i ∈ Finset.range 8, (0.4341752 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [sqrt_zeta_lt]

/-- The optimal Stirling density ratio $\alpha_0 = \sqrt{\zeta} / (r_0 (1 + \sqrt{\zeta}))$. -/
noncomputable def alpha0Const : ℝ := Real.sqrt zeta / (r0Const * (1 + Real.sqrt zeta))

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».alpha0Const`. -/
theorem alpha0Const_def : alpha0Const = Real.sqrt zeta / (r0Const * (1 + Real.sqrt zeta)) := rfl

/-- Identification $\alpha_0 = \phi(r_0)$ with the saddle-point ratio function at $r_0$. -/
theorem alpha0Const_eq_saddlePhi : alpha0Const = saddlePhi r0Const := by
  have h1 := one_add_sqrt_zeta_pos
  have hr0 : Real.log (1 + Real.sqrt zeta) ≠ 0 := r0Const_pos.ne'
  rw [alpha0Const_def, saddlePhi_def, r0Const_def, Real.exp_neg, Real.exp_log h1]
  field_simp [h1.ne', hr0]; ring

/-- Strict positivity $0 < \alpha_0$. -/
theorem alpha0Const_pos : 0 < alpha0Const :=
  alpha0Const_eq_saddlePhi ▸ saddlePhi_pos r0Const_pos

/-- Strict upper bound $\alpha_0 < 1$. -/
theorem alpha0Const_lt_one : alpha0Const < 1 :=
  alpha0Const_eq_saddlePhi ▸ saddlePhi_lt_one r0Const_pos

/-- Verified decimal lower bound $0.81119 < \alpha_0$. -/
theorem alpha0Const_gt : (0.81119 : ℝ) < alpha0Const := by
  rw [alpha0Const_def, lt_div_iff₀ (mul_pos r0Const_pos one_add_sqrt_zeta_pos)]
  nlinarith [sqrt_zeta_gt, sqrt_zeta_lt, r0Const_pos, r0Const_lt]

/-- Verified decimal upper bound $\alpha_0 < 0.81120$. -/
theorem alpha0Const_lt : alpha0Const < 0.81120 := by
  rw [alpha0Const_def, div_lt_iff₀ (mul_pos r0Const_pos one_add_sqrt_zeta_pos)]
  nlinarith [sqrt_zeta_gt, sqrt_zeta_lt, r0Const_gt]

/-- Inversion identity $r(\alpha_0) = r_0$ for the implicit saddle parameter. -/
theorem saddleR_alpha0Const : saddleR alpha0Const = r0Const := by
  rw [saddleR_eq_iff alpha0Const_pos alpha0Const_lt_one r0Const_pos, ← saddlePhi_def,
    alpha0Const_eq_saddlePhi]

/-- Exponential growth base $Z = 1 / r_0$ for the Hotelling protocol counts. -/
noncomputable def zConst : ℝ := 1 / r0Const

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».zConst`. -/
theorem zConst_def : zConst = 1 / r0Const := rfl

/-- Strict positivity $0 < Z$. -/
theorem zConst_pos : 0 < zConst := one_div_pos.2 r0Const_pos

/-- Strict lower bound $1 < Z$. -/
theorem zConst_gt_one : 1 < zConst := by
  rw [zConst_def, one_lt_div r0Const_pos]; linarith [r0Const_lt]

/-- Verified decimal lower bound $2.30321 < Z$. -/
theorem zConst_gt : (2.30321 : ℝ) < zConst := by
  rw [zConst_def, lt_div_iff₀ r0Const_pos]; linarith [r0Const_lt]

/-- Verified decimal upper bound $Z < 2.30323$. -/
theorem zConst_lt : zConst < 2.30323 := by
  rw [zConst_def, div_lt_iff₀ r0Const_pos]; linarith [r0Const_gt]

/-- Verified decimal lower bound $5.30481 < Z^2$. -/
theorem zConst_sq_gt : (5.30481 : ℝ) < zConst ^ 2 := by
  rw [zConst_def, div_pow, one_pow, lt_div_iff₀ (pow_pos r0Const_pos 2)]
  nlinarith [r0Const_pos, r0Const_lt]

/-- Verified decimal upper bound $Z^2 < 5.30482$. -/
theorem zConst_sq_lt : zConst ^ 2 < 5.30482 := by
  rw [zConst_def, div_pow, one_pow, div_lt_iff₀ (pow_pos r0Const_pos 2)]
  nlinarith [r0Const_gt]

/-! ### Separable Majorant Sums and Exponential Weights -/

/-- Separable exponential majorant weight $\widehat{t}(i, j) = \zeta^{-(i + j) / 2}$. -/
noncomputable def tHat (i j : ℕ) : ℝ := zeta ^ (-((i : ℝ) + j) / 2)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».tHat`. -/
theorem tHat_def (i j : ℕ) : tHat i j = zeta ^ (-((i : ℝ) + j) / 2) := rfl

/-- Strict positivity $0 < \widehat{t}(i, j)$ for all $i, j \in \mathbb{N}$. -/
theorem tHat_pos (i j : ℕ) : 0 < tHat i j := Real.rpow_pos_of_pos zeta_pos _

private lemma zeta_rpow_neg_half_eq_inv_sqrt : zeta ^ (-(1 : ℝ) / 2) = (Real.sqrt zeta)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zeta_pos.le]; ring_nf

/-- Verified decimal lower bound $1.83928 < \zeta^{-1 / 2}$. -/
theorem zeta_rpow_neg_half_gt : (1.83928 : ℝ) < zeta ^ (-(1 : ℝ) / 2) := by
  rw [zeta_rpow_neg_half_eq_inv_sqrt, ← one_div, lt_div_iff₀ (Real.sqrt_pos.2 zeta_pos)]
  linarith [sqrt_zeta_lt]

/-- Verified decimal upper bound $\zeta^{-1 / 2} < 1.83930$. -/
theorem zeta_rpow_neg_half_lt : zeta ^ (-(1 : ℝ) / 2) < 1.83930 := by
  rw [zeta_rpow_neg_half_eq_inv_sqrt, ← one_div, div_lt_iff₀ (Real.sqrt_pos.2 zeta_pos)]
  linarith [sqrt_zeta_gt]

/-- Weighted Stirling summand $\Psi_m(i) = i! \genfrac{\{}{\}}{0pt}{}{m}{i} \zeta^{-i / 2}$. -/
noncomputable def psiTerm (m i : ℕ) : ℝ :=
  ((i.factorial * m.stirlingSecond i : ℕ) : ℝ) * zeta ^ (-(i : ℝ) / 2)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».psiTerm`. -/
theorem psiTerm_def (m i : ℕ) :
    psiTerm m i = ((i.factorial * m.stirlingSecond i : ℕ) : ℝ) * zeta ^ (-(i : ℝ) / 2) := rfl

private lemma psiTerm_nonneg (m i : ℕ) : 0 ≤ psiTerm m i :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg zeta_pos.le _)

/-- Strict positivity $0 < \Psi_m(i)$ for $1 \le i \le m$. -/
theorem psiTerm_pos {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) : 0 < psiTerm m i := by
  rw [psiTerm_def]
  obtain ⟨hlo, _⟩ := stirlingSecond_saddle_bounds hi1 him
  have hden_pos : 0 < (m.factorial : ℝ) * Real.exp ((m : ℝ) * saddleF ((i : ℝ) / m)) :=
    mul_pos (Nat.cast_pos.2 (Nat.factorial_pos m)) (Real.exp_pos _)
  have hlb_pos : 0 < (1 : ℝ) / (2 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 5)) := by positivity
  exact mul_pos ((div_pos_iff_of_pos_right hden_pos).1 (hlb_pos.trans_le hlo))
    (Real.rpow_pos_of_pos zeta_pos _)

/-- Vanishing $\Psi_m(0) = 0$ for every $m \ge 1$. -/
theorem psiTerm_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) : psiTerm m 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [psiTerm_def, Nat.stirlingSecond_succ_zero, mul_zero, Nat.cast_zero, zero_mul]

/-- One-dimensional majorant row sum $\Theta_m = \sum_{i = 0}^{m} \Psi_m(i)$. -/
noncomputable def thetaSum (m : ℕ) : ℝ := ∑ i ∈ Finset.range (m + 1), psiTerm m i

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».thetaSum`. -/
theorem thetaSum_def (m : ℕ) : thetaSum m = ∑ i ∈ Finset.range (m + 1), psiTerm m i := rfl

private lemma thetaSum_zero : thetaSum 0 = 1 := by simp [thetaSum_def, psiTerm_def]

private lemma thetaSum_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) :
    thetaSum m = ∑ i ∈ Finset.Icc 1 m, psiTerm m i := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by ext x; simp; omega
  rw [thetaSum_def, hset, Finset.sum_insert (by simp), psiTerm_zero_eq_zero hm, zero_add]

/-- Strict positivity $0 < \Theta_m$ for every $m \in \mathbb{N}$. -/
theorem thetaSum_pos (m : ℕ) : 0 < thetaSum m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [thetaSum_zero]; exact one_pos
  · exact lt_of_lt_of_le (psiTerm_pos le_rfl hm)
      (Finset.single_le_sum (fun i _ ↦ psiTerm_nonneg m i) (Finset.mem_range.2 (by omega)))

/-- Logarithmic exponent $\Phi_m(i) = m f(i / m) + i \log(\zeta^{-1 / 2})$. -/
noncomputable def phiLog (m i : ℕ) : ℝ :=
  (m : ℝ) * saddleF ((i : ℝ) / m) + (i : ℝ) * Real.log (zeta ^ (-(1 : ℝ) / 2))

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».phiLog`. -/
theorem phiLog_def (m i : ℕ) :
    phiLog m i = (m : ℝ) * saddleF ((i : ℝ) / m) + (i : ℝ) * Real.log (zeta ^ (-(1 : ℝ) / 2)) :=
  rfl

/-- Separable majorant $\widehat{u}(m, n) = \sum_{i = 0}^{m} \sum_{j = 0}^{n} i!\, j!\,
\genfrac{\{}{\}}{0pt}{}{m}{i} \genfrac{\{}{\}}{0pt}{}{n}{j} \widehat{t}(i, j)$. -/
noncomputable def uHat (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
    ((i.factorial * j.factorial * m.stirlingSecond i * n.stirlingSecond j : ℕ) : ℝ) * tHat i j

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».uHat`. -/
theorem uHat_def (m n : ℕ) :
    uHat m n = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      ((i.factorial * j.factorial * m.stirlingSecond i * n.stirlingSecond j : ℕ) : ℝ) *
        tHat i j := rfl

/-- Exact factorization $\widehat{u}(m, n) = \Theta_m \Theta_n$. -/
theorem uHat_eq_thetaSum_mul (m n : ℕ) : uHat m n = thetaSum m * thetaSum n := by
  rw [uHat_def, thetaSum_def, thetaSum_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tHat_def, psiTerm_def, psiTerm_def,
    show -((i : ℝ) + j) / 2 = -(i : ℝ) / 2 + -(j : ℝ) / 2 by ring, Real.rpow_add zeta_pos]
  push_cast; ring

/-- Strict positivity $0 < \widehat{u}(m, n)$ for all $m, n \in \mathbb{N}$. -/
theorem uHat_pos (m n : ℕ) : 0 < uHat m n :=
  uHat_eq_thetaSum_mul m n ▸ mul_pos (thetaSum_pos m) (thetaSum_pos n)

/-! ### Uniform Majorization and Logarithmic Stirling Approximation -/

/-- Explicit uniform upper bound $u(m, n) \le 2 \widehat{u}(m, n)$ for all $m, n \in \mathbb{N}$. -/
theorem uNum_le_two_mul_uHat (m n : ℕ) : (uNum m n : ℝ) ≤ 2 * uHat m n := by
  rw [uNum_eq_sum, uHat_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Nat.cast_mul, tHat_def]
  have h := mul_le_mul_of_nonneg_left (tNum_le_two_mul_zeta_rpow i j)
    (Nat.cast_nonneg (i.factorial * j.factorial * m.stirlingSecond i * n.stirlingSecond j))
  linarith

/-- Uniform big-O domination $u(m, n) = O(\widehat{u}(m, n))$ over all $(m, n) \in \mathbb{N}^2$. -/
theorem uNum_isBigO_uHat :
    (fun p : ℕ × ℕ ↦ (uNum p.1 p.2 : ℝ)) =O[⊤] (fun p : ℕ × ℕ ↦ uHat p.1 p.2) := by
  refine Asymptotics.isBigO_iff.2 ⟨2, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (uHat_pos p.1 p.2).le]
  exact uNum_le_two_mul_uHat p.1 p.2

private lemma exp_phiLog_eq (m i : ℕ) :
    Real.exp (phiLog m i) =
      Real.exp ((m : ℝ) * saddleF ((i : ℝ) / m)) * zeta ^ (-(i : ℝ) / 2) := by
  rw [phiLog_def, Real.exp_add, Real.log_rpow zeta_pos,
    ← Real.exp_log (Real.rpow_pos_of_pos zeta_pos (-(i : ℝ) / 2)), Real.log_rpow zeta_pos]
  congr 2; ring

private lemma psiTerm_div_eq_stirling_ratio (m i : ℕ) :
    psiTerm m i / ((m.factorial : ℝ) * Real.exp (phiLog m i)) =
      ((i.factorial * m.stirlingSecond i : ℕ) : ℝ) /
        ((m.factorial : ℝ) * Real.exp ((m : ℝ) * saddleF ((i : ℝ) / m))) := by
  rw [psiTerm_def, exp_phiLog_eq, ← mul_assoc]
  exact mul_div_mul_right _ _ (Real.rpow_pos_of_pos zeta_pos _).ne'

/-- Uniform logarithmic approximation
$|\log \Psi_m(i) - (\log(m!) + \Phi_m(i))| \le 7 \log m$ for all $1 \le i \le m$. -/
theorem abs_log_psiTerm_sub_le {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    |Real.log (psiTerm m i) - (Real.log (m.factorial : ℝ) + phiLog m i)| ≤
      7 * Real.log (m : ℝ) := by
  by_cases hm1 : m = 1
  · have hi_eq : i = 1 := by omega
    subst hm1; subst hi_eq
    simp [psiTerm_def, phiLog_def, Nat.stirlingSecond_self, Real.log_rpow zeta_pos]
  · have hm : 2 ≤ m := by omega
    obtain ⟨hlo, hhi⟩ := stirlingSecond_saddle_bounds hi1 him
    rw [← psiTerm_div_eq_stirling_ratio, one_div] at hlo
    rw [← psiTerm_div_eq_stirling_ratio] at hhi
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith
    have hpsi_pos : 0 < psiTerm m i := psiTerm_pos hi1 him
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.2 (Nat.factorial_pos m)
    have hden_pos : 0 < (m.factorial : ℝ) * Real.exp (phiLog m i) :=
      mul_pos hfac_pos (Real.exp_pos _)
    have hden_le : 2 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 5) ≤ (m : ℝ) ^ (7 : ℕ) := by
      have hp : (20 : ℝ) ≤ (m : ℝ) ^ (5 : ℕ) :=
        le_trans (by norm_num : (20 : ℝ) ≤ 2 ^ 5) (pow_le_pow_left₀ (by norm_num) hm2 5)
      have hq : 2 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 5) ≤ 20 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_nonneg hm_pos.le 2]
    have hinv_le := (inv_anti₀ (by positivity) hden_le).trans hlo
    rw [← Real.log_exp (phiLog m i), ← Real.log_mul hfac_pos.ne' (Real.exp_pos _).ne',
      ← Real.log_div hpsi_pos.ne' hden_pos.ne', abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_log (inv_pos.2 (pow_pos hm_pos 7)) hinv_le
      rwa [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at h1
    · have h1 := Real.log_le_log (div_pos hpsi_pos hden_pos) hhi
      rw [Real.log_one] at h1
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)]

/-- Uniform polynomial-ratio approximation $\Psi_m(i) = m! e^{\Phi_m(i)} m^{O(1)}$ over
$1 \le i \le m$. -/
theorem psiTerm_isPolyRatioUniform :
    IsPolyRatioUniform psiTerm (fun m i ↦ (m.factorial : ℝ) * Real.exp (phiLog m i))
      (fun m i ↦ 1 ≤ i ∧ i ≤ m) := by
  obtain ⟨C, hC, hb⟩ := isPolyRatioUniform_iff _ _ _ |>.1 stirlingSecond_isPolyRatioUniform
  refine IsPolyRatioUniform.of_bounds hC (hb.mono fun m hm i hi ↦ ?_)
  rw [psiTerm_div_eq_stirling_ratio]; exact hm i hi

/-! ### Saddle-Point Rate Maximization and Row-Sum Asymptotics -/

/-- Continuous exponential rate function $\psi(\alpha) = f(\alpha) + \alpha \log(\zeta^{-1/2})$. -/
noncomputable def psiRate (α : ℝ) : ℝ := saddleF α + α * Real.log (zeta ^ (-(1 : ℝ) / 2))

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».psiRate`. -/
theorem psiRate_def (α : ℝ) : psiRate α = saddleF α + α * Real.log (zeta ^ (-(1 : ℝ) / 2)) := rfl

/-- Scaling identity $\Phi_m(i) = m \psi(i / m)$ for $m \ge 1$. -/
theorem phiLog_eq_mul_psiRate {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    phiLog m i = (m : ℝ) * psiRate ((i : ℝ) / m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [phiLog_def, psiRate_def, mul_add, ← mul_assoc, mul_div_cancel₀ _ hm0]

private lemma continuousOn_psiRate_Ioc : ContinuousOn psiRate (Set.Ioc (0 : ℝ) 1) :=
  continuousOn_saddleF_Ioc.add (continuous_id.mul continuous_const).continuousOn

/-- Derivative formula $\psi'(\alpha) = \log(e^{r(\alpha)} - 1) + \log(\zeta^{-1/2})$ on
$(0, 1)$. -/
theorem hasDerivAt_psiRate {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    HasDerivAt psiRate (Real.log (Real.exp (saddleR α) - 1) + Real.log (zeta ^ (-(1 : ℝ) / 2)))
      α :=
  ((hasDerivAt_saddleF h0 h1).add ((hasDerivAt_id α).mul_const _)).congr_deriv (by ring)

private lemma log_zeta_rpow_neg_half :
    Real.log (zeta ^ (-(1 : ℝ) / 2)) = -Real.log (Real.sqrt zeta) := by
  rw [zeta_rpow_neg_half_eq_inv_sqrt, Real.log_inv]

private lemma exp_r0Const_sub_one : Real.exp r0Const - 1 = Real.sqrt zeta := by
  rw [r0Const_def, Real.exp_log one_add_sqrt_zeta_pos]; ring

private lemma deriv_psiRate_pos_of_lt {α : ℝ} (h0 : 0 < α) (hlt : α < alpha0Const) :
    0 < deriv psiRate α := by
  have h1 : α < 1 := lt_trans hlt alpha0Const_lt_one
  rw [(hasDerivAt_psiRate h0 h1).deriv, log_zeta_rpow_neg_half, ← sub_eq_add_neg]
  have hr : r0Const < saddleR α := saddleR_alpha0Const ▸
    strictAntiOn_saddleR ⟨h0, h1⟩ ⟨alpha0Const_pos, alpha0Const_lt_one⟩ hlt
  exact sub_pos.2 (Real.log_lt_log (Real.sqrt_pos.2 zeta_pos)
    (exp_r0Const_sub_one ▸ sub_lt_sub_right (Real.exp_lt_exp.2 hr) 1))

private lemma deriv_psiRate_neg_of_gt {α : ℝ} (hgt : alpha0Const < α) (h1 : α < 1) :
    deriv psiRate α < 0 := by
  have h0 : 0 < α := lt_trans alpha0Const_pos hgt
  rw [(hasDerivAt_psiRate h0 h1).deriv, log_zeta_rpow_neg_half, ← sub_eq_add_neg]
  have hr : saddleR α < r0Const := saddleR_alpha0Const ▸
    strictAntiOn_saddleR ⟨alpha0Const_pos, alpha0Const_lt_one⟩ ⟨h0, h1⟩ hgt
  have hexp_pos : 0 < Real.exp (saddleR α) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (saddleR_pos h0 h1))
  exact sub_neg.2 (Real.log_lt_log hexp_pos
    (exp_r0Const_sub_one ▸ sub_lt_sub_right (Real.exp_lt_exp.2 hr) 1))

/-- Unique stationary-point characterization $\psi'(\alpha) = 0 \iff \alpha = \alpha_0$ on
$(0, 1)$. -/
theorem deriv_psiRate_eq_zero_iff {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    deriv psiRate α = 0 ↔ α = alpha0Const := by
  rcases lt_trichotomy α alpha0Const with hlt | rfl | hgt
  · exact iff_of_false (deriv_psiRate_pos_of_lt h0 hlt).ne' hlt.ne
  · refine iff_of_true ?_ rfl
    rw [(hasDerivAt_psiRate h0 h1).deriv, saddleR_alpha0Const, exp_r0Const_sub_one,
      log_zeta_rpow_neg_half, add_neg_cancel]
  · exact iff_of_false (deriv_psiRate_neg_of_gt hgt h1).ne hgt.ne'

/-- Optimal rate value $\psi(\alpha_0) = \log Z$. -/
theorem psiRate_alpha0Const : psiRate alpha0Const = Real.log zConst := by
  rw [psiRate_def, saddleF_eq_of_mem_Ioo ⟨alpha0Const_pos, alpha0Const_lt_one⟩,
    saddleR_alpha0Const, exp_r0Const_sub_one, log_zeta_rpow_neg_half, zConst_def, one_div,
    Real.log_inv]
  ring

/-- Strict global optimality of $\alpha_0$ on $(0, 1]$: for every $\alpha \in (0, 1]$ with
$\alpha \ne \alpha_0$, $\psi(\alpha) < \psi(\alpha_0)$. -/
theorem psiRate_lt_of_ne {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hne : α ≠ alpha0Const) :
    psiRate α < psiRate alpha0Const := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine strictMonoOn_of_deriv_pos (convex_Icc α alpha0Const)
      (continuousOn_psiRate_Ioc.mono fun x hx ↦
        ⟨lt_of_lt_of_le hα.1 hx.1, hx.2.trans alpha0Const_lt_one.le⟩)
      (fun x hx ↦ ?_) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    rw [interior_Icc] at hx
    exact deriv_psiRate_pos_of_lt (lt_trans hα.1 hx.1) hx.2
  · refine strictAntiOn_of_deriv_neg (convex_Icc alpha0Const α)
      (continuousOn_psiRate_Ioc.mono fun x hx ↦
        ⟨lt_of_lt_of_le alpha0Const_pos hx.1, hx.2.trans hα.2⟩)
      (fun x hx ↦ ?_) ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    rw [interior_Icc] at hx
    exact deriv_psiRate_neg_of_gt hx.1 (lt_of_lt_of_le hx.2 hα.2)

/-- Global maximum characterization `IsMaxOn psiRate (Set.Ioc 0 1) alpha0Const`. -/
theorem isMaxOn_psiRate_Ioc : IsMaxOn psiRate (Set.Ioc (0 : ℝ) 1) alpha0Const :=
  isMaxOn_iff.2 fun α hα ↦
    if hne : α = alpha0Const then hne ▸ le_rfl else (psiRate_lt_of_ne hα hne).le

/-- Non-asymptotic upper bound $\Psi_m(i) \le m! Z^m$ for all $1 \le i \le m$. -/
theorem psiTerm_le_factorial_mul_zConst_pow {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    psiTerm m i ≤ (m.factorial : ℝ) * zConst ^ m := by
  have hm1 : 1 ≤ m := le_trans hi1 him
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  obtain ⟨_, hhi⟩ := stirlingSecond_saddle_bounds hi1 him
  rw [← psiTerm_div_eq_stirling_ratio] at hhi
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hle_exp : psiTerm m i ≤ (m.factorial : ℝ) * Real.exp (phiLog m i) :=
    (div_le_one (mul_pos hfac_pos (Real.exp_pos _))).1 hhi
  have hrate : psiRate ((i : ℝ) / m) ≤ Real.log zConst :=
    psiRate_alpha0Const ▸ isMaxOn_psiRate_Ioc
      ⟨div_pos (Nat.cast_pos.2 (by omega)) hm_pos, (div_le_one hm_pos).2 (by exact_mod_cast him)⟩
  have hexp_z : Real.exp (phiLog m i) ≤ zConst ^ m := by
    rw [phiLog_eq_mul_psiRate hm1, ← Real.exp_log (pow_pos zConst_pos m), Real.log_pow]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrate hm_pos.le)
  exact hle_exp.trans (mul_le_mul_of_nonneg_left hexp_z hfac_pos.le)

/-- Maximum summand $\max_{1 \le i \le m} \Psi_m(i)$ for $m \ge 1$, extended by $1$ at $m = 0$. -/
noncomputable def maxPsiTerm (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then (Finset.Icc 1 m).sup' ⟨1, Finset.left_mem_Icc.2 hm⟩ (psiTerm m) else 1

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».maxPsiTerm`. -/
theorem maxPsiTerm_def (m : ℕ) :
    maxPsiTerm m =
      if hm : 1 ≤ m then (Finset.Icc 1 m).sup' ⟨1, Finset.left_mem_Icc.2 hm⟩ (psiTerm m) else 1 :=
  rfl

/-- Domination $\Psi_m(i) \le \mathrm{maxPsiTerm}(m)$ for all $1 \le i \le m$. -/
theorem psiTerm_le_maxPsiTerm {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    psiTerm m i ≤ maxPsiTerm m := by
  have hm : 1 ≤ m := le_trans hi1 him
  simp only [maxPsiTerm_def, hm, ↓reduceDIte]
  exact Finset.le_sup' (psiTerm m) (Finset.mem_Icc.2 ⟨hi1, him⟩)

/-- Attainment of `maxPsiTerm m` at some index $i \in \{1, \dots, m\}$ when $m \ge 1$. -/
theorem exists_mem_Icc_psiTerm_eq_maxPsiTerm {m : ℕ} (hm : 1 ≤ m) :
    ∃ i ∈ Finset.Icc 1 m, psiTerm m i = maxPsiTerm m := by
  simp only [maxPsiTerm_def, hm, ↓reduceDIte]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' ⟨1, Finset.left_mem_Icc.2 hm⟩ (psiTerm m)
  exact ⟨i, hi, heq.symm⟩

private lemma maxPsiTerm_le_factorial_mul_zConst_pow {m : ℕ} (hm : 1 ≤ m) :
    maxPsiTerm m ≤ (m.factorial : ℝ) * zConst ^ m := by
  obtain ⟨i, hi, heq⟩ := exists_mem_Icc_psiTerm_eq_maxPsiTerm hm
  exact heq ▸ psiTerm_le_factorial_mul_zConst_pow (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2

/-- Nearest-integer index $i_0(n) = \lfloor \alpha_0 n + 1 / 2 \rfloor$ approximating
$\alpha_0 n$. -/
noncomputable def nearestAlphaIdx (n : ℕ) : ℕ := Nat.floor (alpha0Const * (n : ℝ) + 1 / 2)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».nearestAlphaIdx`. -/
theorem nearestAlphaIdx_def (n : ℕ) :
    nearestAlphaIdx n = Nat.floor (alpha0Const * (n : ℝ) + 1 / 2) := rfl

private lemma abs_nearestAlphaIdx_sub_le (n : ℕ) :
    |(nearestAlphaIdx n : ℝ) - alpha0Const * (n : ℝ)| ≤ 1 / 2 := by
  rw [nearestAlphaIdx_def, abs_le]
  have hnn : 0 ≤ alpha0Const * (n : ℝ) + 1 / 2 :=
    add_nonneg (mul_nonneg alpha0Const_pos.le (Nat.cast_nonneg n)) (by norm_num)
  constructor
  · linarith [Nat.lt_floor_add_one (alpha0Const * (n : ℝ) + 1 / 2)]
  · linarith [Nat.floor_le hnn]

private lemma nearestAlphaIdx_bounds {n : ℕ} (hn : 10 ≤ n) :
    1 ≤ nearestAlphaIdx n ∧ nearestAlphaIdx n ≤ n ∧
      (n : ℝ) / 2 ≤ (nearestAlphaIdx n : ℝ) ∧
      (nearestAlphaIdx n : ℝ) / n ∈ Set.Icc (1 / 2 : ℝ) (19 / 20) := by
  have hn_real : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_nearestAlphaIdx_sub_le n)
  have hidx_lo : (n : ℝ) / 2 ≤ (nearestAlphaIdx n : ℝ) := by nlinarith [alpha0Const_gt]
  have hidx_hi : (nearestAlphaIdx n : ℝ) ≤ (19 / 20 : ℝ) * n := by nlinarith [alpha0Const_lt]
  refine ⟨by exact_mod_cast (show (1 : ℝ) ≤ nearestAlphaIdx n by linarith),
    by exact_mod_cast (show (nearestAlphaIdx n : ℝ) ≤ n by linarith), hidx_lo,
    (le_div_iff₀ hn_pos).2 (by linarith), (div_le_iff₀ hn_pos).2 hidx_hi⟩

/-- Polynomial-ratio match $\Psi_n(\lfloor \alpha_0 n + 1/2 \rfloor) = n! Z^n n^{O(1)}$ along the
nearest-integer saddle sequence. -/
theorem psiTerm_nearestAlphaIdx_isPolyRatio :
    IsPolyRatio (fun n ↦ psiTerm n (nearestAlphaIdx n))
      (fun n ↦ (n.factorial : ℝ) * zConst ^ n) := by
  have hadm : ∀ᶠ n : ℕ in atTop, 1 ≤ nearestAlphaIdx n ∧ nearestAlphaIdx n ≤ n := by
    filter_upwards [eventually_ge_atTop 10] with n hn
    exact ⟨(nearestAlphaIdx_bounds hn).1, (nearestAlphaIdx_bounds hn).2.1⟩
  let M : ℝ := |Real.log (Real.exp (saddleR (19 / 20)) - 1)| +
    |Real.log (Real.exp (saddleR (1 / 2)) - 1)| + |Real.log (zeta ^ (-(1 : ℝ) / 2))|
  have hM_nn : 0 ≤ M := by positivity
  have hderiv_bound : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (19 / 20), ‖deriv psiRate x‖ ≤ M := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := by linarith [hx.2]
    rw [(hasDerivAt_psiRate hx0 hx1).deriv, Real.norm_eq_abs]
    have hr_lo : saddleR (19 / 20) ≤ saddleR x :=
      (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (strictAntiOn_saddleR ⟨hx0, hx1⟩ ⟨by norm_num, by norm_num⟩ hlt).le
    have hr_hi : saddleR x ≤ saddleR (1 / 2) :=
      (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (strictAntiOn_saddleR ⟨by norm_num, by norm_num⟩ ⟨hx0, hx1⟩ hlt).le
    have hlog_lo := Real.log_le_log
      (sub_pos.2 (Real.one_lt_exp_iff.2 (saddleR_pos (by norm_num) (by norm_num))))
      (sub_le_sub_right (Real.exp_le_exp.2 hr_lo) 1)
    have hlog_hi := Real.log_le_log
      (sub_pos.2 (Real.one_lt_exp_iff.2 (saddleR_pos hx0 hx1)))
      (sub_le_sub_right (Real.exp_le_exp.2 hr_hi) 1)
    have habs1 : |Real.log (Real.exp (saddleR x) - 1)| ≤
        |Real.log (Real.exp (saddleR (19 / 20)) - 1)| +
          |Real.log (Real.exp (saddleR (1 / 2)) - 1)| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (Real.exp (saddleR (19 / 20)) - 1)),
          abs_nonneg (Real.log (Real.exp (saddleR (1 / 2)) - 1))]
      · linarith [le_abs_self (Real.log (Real.exp (saddleR (1 / 2)) - 1)),
          abs_nonneg (Real.log (Real.exp (saddleR (19 / 20)) - 1))]
    exact (abs_add_le _ _).trans (by dsimp only [M]; linarith)
  refine (psiTerm_isPolyRatioUniform.apply hadm).trans
    (IsPolyRatio.of_const_bounds (c₂ := Real.exp (M / 2)) (Real.exp_pos (-(M / 2))) ?_)
  filter_upwards [eventually_ge_atTop 10] with n hn
  obtain ⟨_, _, _, hmem⟩ := nearestAlphaIdx_bounds hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have ha0_mem : alpha0Const ∈ Set.Icc (1 / 2 : ℝ) (19 / 20) :=
    ⟨by linarith [alpha0Const_gt], by linarith [alpha0Const_lt]⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (s := Set.Icc (1 / 2 : ℝ) (19 / 20))
    (fun x hx ↦ (hasDerivAt_psiRate (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt)
    hderiv_bound (convex_Icc _ _) ha0_mem hmem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdiff_a : |(nearestAlphaIdx n : ℝ) / n - alpha0Const| ≤ (1 / 2) / (n : ℝ) := by
    rw [show (nearestAlphaIdx n : ℝ) / n - alpha0Const =
      ((nearestAlphaIdx n : ℝ) - alpha0Const * n) / n by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (abs_nearestAlphaIdx_sub_le n) hn_pos.le
  have hphi_diff : |phiLog n (nearestAlphaIdx n) - (n : ℝ) * Real.log zConst| ≤ M / 2 := by
    rw [phiLog_eq_mul_psiRate (by omega : 1 ≤ n), ← psiRate_alpha0Const, ← mul_sub, abs_mul,
      abs_of_pos hn_pos]
    calc (n : ℝ) * |psiRate ((nearestAlphaIdx n : ℝ) / n) - psiRate alpha0Const|
        ≤ (n : ℝ) * (M * ((1 / 2) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hmvt.trans (mul_le_mul_of_nonneg_left hdiff_a hM_nn)) hn_pos.le
      _ = M / 2 := by field_simp [hn_pos.ne']
  rw [mul_div_mul_left _ _ hfac_ne, ← Real.exp_log (pow_pos zConst_pos n), Real.log_pow,
    ← Real.exp_sub]
  exact ⟨Real.exp_le_exp.2 (abs_le.1 hphi_diff).1, Real.exp_le_exp.2 (abs_le.1 hphi_diff).2⟩

/-- Polynomial-ratio asymptotics $\max_{1 \le i \le m} \Psi_m(i) = m! Z^m m^{O(1)}$. -/
theorem maxPsiTerm_isPolyRatio :
    IsPolyRatio maxPsiTerm (fun m ↦ (m.factorial : ℝ) * zConst ^ m) := by
  obtain ⟨C, hC, hb⟩ := isPolyRatio_iff _ _ |>.1 psiTerm_nearestAlphaIdx_isPolyRatio
  refine IsPolyRatio.of_bounds hC ?_
  filter_upwards [hb, eventually_ge_atTop 10] with m ⟨hlo, _⟩ hm
  obtain ⟨hi1, him, _, _⟩ := nearestAlphaIdx_bounds hm
  have hden_pos : 0 < (m.factorial : ℝ) * zConst ^ m :=
    mul_pos (Nat.cast_pos.2 (Nat.factorial_pos m)) (pow_pos zConst_pos m)
  exact ⟨hlo.trans (div_le_div_of_nonneg_right (psiTerm_le_maxPsiTerm hi1 him) hden_pos.le),
    ((div_le_one hden_pos).2 (maxPsiTerm_le_factorial_mul_zConst_pow (by omega))).trans
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) hC.le)⟩

/-- Polynomial-ratio asymptotics $\Theta_m = m! Z^m m^{O(1)}$ for the row sum. -/
theorem thetaSum_isPolyRatio :
    IsPolyRatio thetaSum (fun m ↦ (m.factorial : ℝ) * zConst ^ m) := by
  refine (IsPolyRatio.of_bounds one_pos ?_).trans maxPsiTerm_isPolyRatio
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨i₀, hi₀, heq₀⟩ := exists_mem_Icc_psiTerm_eq_maxPsiTerm hm
  have hmax_pos : 0 < maxPsiTerm m :=
    heq₀ ▸ psiTerm_pos (Finset.mem_Icc.1 hi₀).1 (Finset.mem_Icc.1 hi₀).2
  have hlo : maxPsiTerm m ≤ thetaSum m := by
    rw [thetaSum_eq_sum_Icc hm, ← heq₀]
    exact Finset.single_le_sum (fun i _ ↦ psiTerm_nonneg m i) hi₀
  have hhi : thetaSum m ≤ (m : ℝ) * maxPsiTerm m := by
    rw [thetaSum_eq_sum_Icc hm]
    refine (Finset.sum_le_sum fun i hi ↦
      psiTerm_le_maxPsiTerm (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.rpow_neg (by positivity), Real.rpow_one]
  exact ⟨le_trans (inv_le_one_of_one_le₀ hm1) ((one_le_div hmax_pos).2 hlo),
    (div_le_iff₀ hmax_pos).2 hhi⟩

/-! ### Diagonal Hotelling Protocol Asymptotics and General Upper Bound -/

/-- Diagonal polynomial-ratio asymptotics $\widehat{u}(n, n) = (n!)^2 Z^{2n} n^{O(1)}$. -/
theorem uHat_diag_isPolyRatio :
    IsPolyRatio (fun n ↦ uHat n n) (fun n ↦ (n.factorial : ℝ) ^ 2 * zConst ^ (2 * n)) := by
  refine (thetaSum_isPolyRatio.mul thetaSum_isPolyRatio).congr
    (Filter.Eventually.of_forall fun n ↦ (uHat_eq_thetaSum_mul n n).symm)
    (Filter.Eventually.of_forall fun n ↦ by dsimp only; rw [two_mul, pow_add]; ring)

/-- Polynomial-ratio estimate $t(i_0(n), i_0(n)) = \zeta^{-i_0(n)} n^{O(1)}$ along
$i_0(n) = \lfloor \alpha_0 n + 1/2 \rfloor$. -/
theorem tNum_nearestAlphaIdx_isPolyRatio :
    IsPolyRatio (fun n ↦ (tNum (nearestAlphaIdx n) (nearestAlphaIdx n) : ℝ))
      (fun n ↦ zeta ^ (-(nearestAlphaIdx n : ℤ))) := by
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.1
    (Asymptotics.isLittleO_iff.1 (tNum_diag_isEquivalent 0).isLittleO
      (by norm_num : (0 : ℝ) < 1 / 2))
  let K : ℝ := max (2 * c2Const) (4 / c2Const)
  have hc2_nn : 0 ≤ c2Const := c2Const_pos.le
  refine IsPolyRatio.of_bounds (C := 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (max 10 (2 * J₀ + 2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with n hn hKn
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hn10_r : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hn_pos : (0 : ℝ) < n := by linarith
  obtain ⟨_, hle_n, hidx_lo, _⟩ := nearestAlphaIdx_bounds hn10
  set j : ℕ := nearestAlphaIdx n
  have hjJ : J₀ ≤ j := by
    have hJr : (2 * J₀ + 2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    exact_mod_cast (show (J₀ : ℝ) ≤ (n : ℝ) / 2 by linarith).trans hidx_lo
  have hj_bound := hJ₀ j hjJ
  simp only [Pi.sub_apply, add_zero, show 2 * j - j + 1 = j + 1 by omega] at hj_bound
  rw [show zeta ^ (-((j : ℝ) + j) / 2) = zeta ^ (-(j : ℤ)) by
    rw [show -((j : ℝ) + j) / 2 = ((-(j : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]]
    at hj_bound
  set v : ℝ := c2Const * zeta ^ (-(j : ℤ)) / Real.sqrt (((j + 1 : ℕ) : ℝ))
  have hζ_pos : 0 < zeta ^ (-(j : ℤ)) := zpow_pos zeta_pos _
  have hsq_pos : 0 < Real.sqrt (((j + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos (mul_pos c2Const_pos hζ_pos) hsq_pos).le]
    at hj_bound
  obtain ⟨hdiff_lo, hdiff_hi⟩ := abs_le.1 hj_bound
  have hsq_le : Real.sqrt (((j + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
    have hj_r : (j : ℝ) ≤ n := by exact_mod_cast hle_n
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hs : Real.sqrt (((j + 1 : ℕ) : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))]
    exact hs.trans (by push_cast; linarith)
  have hsq_ge_one : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ)) :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.succ_pos j)
  have hrpow2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_ofNat (n : ℝ) 2
  have hv_div : v / zeta ^ (-(j : ℤ)) = c2Const / Real.sqrt (((j + 1 : ℕ) : ℝ)) := by
    dsimp only [v]; field_simp [hζ_pos.ne', hsq_pos.ne']
  refine ⟨?_, ?_⟩
  · have h1 : c2Const / (4 * (n : ℝ)) ≤ (tNum j j : ℝ) / zeta ^ (-(j : ℤ)) := by
      calc c2Const / (4 * (n : ℝ)) = (1 / 2) * (c2Const / (2 * (n : ℝ))) := by ring
        _ ≤ (1 / 2) * (c2Const / Real.sqrt (((j + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc2_nn hsq_pos hsq_le)
              (by norm_num)
        _ = ((1 / 2) * v) / zeta ^ (-(j : ℤ)) := by rw [← hv_div, mul_div_assoc]
        _ ≤ (tNum j j : ℝ) / zeta ^ (-(j : ℤ)) :=
            div_le_div_of_nonneg_right (by linarith) hζ_pos.le
    have hn_mul : 4 ≤ c2Const * (n : ℝ) := by
      linarith [(div_le_iff₀ c2Const_pos).1 (le_trans (le_max_right _ _) hKn)]
    refine (?_ : (n : ℝ) ^ (-(2 : ℝ)) ≤ c2Const / (4 * (n : ℝ))).trans h1
    rw [Real.rpow_neg hn_pos.le, hrpow2, inv_le_iff_one_le_mul₀ (pow_pos hn_pos 2)]
    calc (1 : ℝ) = (4 / (4 * (n : ℝ))) * n := by field_simp [hn_pos.ne']
      _ ≤ ((c2Const * n) / (4 * (n : ℝ))) * n := by gcongr
      _ = (c2Const / (4 * (n : ℝ))) * (n : ℝ) ^ 2 := by ring
  · have h1 : (tNum j j : ℝ) / zeta ^ (-(j : ℤ)) ≤ 2 * c2Const := by
      calc (tNum j j : ℝ) / zeta ^ (-(j : ℤ))
          ≤ ((3 / 2) * v) / zeta ^ (-(j : ℤ)) :=
            div_le_div_of_nonneg_right (by linarith) hζ_pos.le
        _ = (3 / 2) * (c2Const / Real.sqrt (((j + 1 : ℕ) : ℝ))) := by rw [← hv_div, mul_div_assoc]
        _ ≤ (3 / 2) * (c2Const / 1) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc2_nn one_pos hsq_ge_one)
              (by norm_num)
        _ ≤ 2 * c2Const := by linarith
    refine h1.trans ?_
    rw [hrpow2]; nlinarith [le_trans (le_max_left _ _) hKn]

/-- Single-diagonal-term lower bound
$\bigl(i! \genfrac{\{}{\}}{0pt}{}{n}{i}\bigr)^2 t(i, i) \le u(n, n)$ for every $i \le n$. -/
theorem uNum_diag_ge_term {n i : ℕ} (hi : i ≤ n) :
    (((i.factorial * n.stirlingSecond i : ℕ) : ℝ) ^ 2) * (tNum i i : ℝ) ≤ (uNum n n : ℝ) := by
  have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have hnat : (i.factorial * n.stirlingSecond i) ^ 2 * tNum i i ≤ uNum n n := by
    rw [uNum_eq_sum]
    have h1 := Finset.single_le_sum
      (f := fun j ↦ i.factorial * j.factorial * n.stirlingSecond i * n.stirlingSecond j * tNum i j)
      (fun _ _ ↦ Nat.zero_le _) hmem
    have h2 := Finset.single_le_sum
      (f := fun i' ↦ ∑ j ∈ Finset.range (n + 1),
        i'.factorial * j.factorial * n.stirlingSecond i' * n.stirlingSecond j * tNum i' j)
      (fun _ _ ↦ Nat.zero_le _) hmem
    exact (by ring : (i.factorial * n.stirlingSecond i) ^ 2 * tNum i i =
      i.factorial * i.factorial * n.stirlingSecond i * n.stirlingSecond i * tNum i i).trans_le
      (h1.trans h2)
  exact_mod_cast hnat

/-- Main diagonal polynomial-ratio asymptotics $u(n, n) = (n!)^2 Z^{2n} n^{O(1)}$. -/
theorem uNum_diag_isPolyRatio :
    IsPolyRatio (fun n ↦ (uNum n n : ℝ)) (fun n ↦ (n.factorial : ℝ) ^ 2 * zConst ^ (2 * n)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := isPolyRatio_iff _ _ |>.1 uHat_diag_isPolyRatio
  obtain ⟨C₂, _, hb₂⟩ := isPolyRatio_iff _ _ |>.1 psiTerm_nearestAlphaIdx_isPolyRatio
  obtain ⟨C₃, _, hb₃⟩ := isPolyRatio_iff _ _ |>.1 tNum_nearestAlphaIdx_isPolyRatio
  let C : ℝ := max (C₁ + 1) (2 * C₂ + C₃)
  refine IsPolyRatio.of_bounds (C := C) (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ?_
  filter_upwards [hb₁, hb₂, hb₃, eventually_ge_atTop 10] with n ⟨_, hu_hi⟩ ⟨hpsi_lo, _⟩
    ⟨ht_lo, _⟩ hn10
  obtain ⟨_, hle_n, _, _⟩ := nearestAlphaIdx_bounds hn10
  set i₀ : ℕ := nearestAlphaIdx n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hden_pos : 0 < (n.factorial : ℝ) ^ 2 * zConst ^ (2 * n) :=
    mul_pos (pow_pos (Nat.cast_pos.2 (Nat.factorial_pos n)) 2) (pow_pos zConst_pos (2 * n))
  refine ⟨?_, ?_⟩
  · have hζ_pos : 0 < zeta ^ (-(i₀ : ℤ)) := zpow_pos zeta_pos _
    have hterm_id : (((i₀.factorial * n.stirlingSecond i₀ : ℕ) : ℝ) ^ 2) * (tNum i₀ i₀ : ℝ) =
        psiTerm n i₀ ^ 2 * ((tNum i₀ i₀ : ℝ) / zeta ^ (-(i₀ : ℤ))) := by
      have hz2 : (zeta ^ (-(i₀ : ℝ) / 2)) ^ 2 = zeta ^ (-(i₀ : ℤ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zeta_pos.le,
          show -(i₀ : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((-(i₀ : ℤ) : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_intCast]
      rw [psiTerm_def, mul_pow, hz2, mul_assoc, mul_div_cancel₀ _ hζ_pos.ne']
    have hge := hterm_id ▸ uNum_diag_ge_term hle_n
    have hratio_ge : (psiTerm n i₀ / ((n.factorial : ℝ) * zConst ^ n)) ^ 2 *
        ((tNum i₀ i₀ : ℝ) / zeta ^ (-(i₀ : ℤ))) ≤
        (uNum n n : ℝ) / ((n.factorial : ℝ) ^ 2 * zConst ^ (2 * n)) := by
      have hden_sq : (n.factorial : ℝ) ^ 2 * zConst ^ (2 * n) =
          ((n.factorial : ℝ) * zConst ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm 2 n]
      rw [div_pow, div_mul_eq_mul_div, ← hden_sq]
      exact div_le_div_of_nonneg_right hge hden_pos.le
    have hp_nn : 0 ≤ (n : ℝ) ^ (-C₂) := Real.rpow_nonneg hn_pos.le _
    have hsq_lo :
        (n : ℝ) ^ (-(2 * C₂)) ≤ (psiTerm n i₀ / ((n.factorial : ℝ) * zConst ^ n)) ^ 2 := by
      rw [show -(2 * C₂) = -C₂ + -C₂ by ring, Real.rpow_add hn_pos, sq]
      exact mul_le_mul hpsi_lo hpsi_lo hp_nn (hp_nn.trans hpsi_lo)
    have hprod_lo : (n : ℝ) ^ (-(2 * C₂ + C₃)) ≤
        (psiTerm n i₀ / ((n.factorial : ℝ) * zConst ^ n)) ^ 2 *
          ((tNum i₀ i₀ : ℝ) / zeta ^ (-(i₀ : ℤ))) := by
      rw [show -(2 * C₂ + C₃) = -(2 * C₂) + -C₃ by ring, Real.rpow_add hn_pos]
      exact mul_le_mul hsq_lo ht_lo (Real.rpow_nonneg hn_pos.le _)
        ((Real.rpow_nonneg hn_pos.le _).trans hsq_lo)
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_right _ _))).trans
      (hprod_lo.trans hratio_ge)
  · have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      (Real.rpow_one (n : ℝ)).symm ▸ (by exact_mod_cast (by omega : 2 ≤ n))
    have hhi1 : (uNum n n : ℝ) / ((n.factorial : ℝ) ^ 2 * zConst ^ (2 * n)) ≤
        2 * (uHat n n / ((n.factorial : ℝ) ^ 2 * zConst ^ (2 * n))) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (uNum_le_two_mul_uHat n n) hden_pos.le
    have hhi2 : 2 * (uHat n n / ((n.factorial : ℝ) ^ 2 * zConst ^ (2 * n))) ≤
        (n : ℝ) ^ (C₁ + 1) := by
      rw [Real.rpow_add hn_pos, mul_comm ((n : ℝ) ^ C₁)]
      exact mul_le_mul h2_le hu_hi (div_nonneg (uHat_pos n n).le hden_pos.le)
        (Real.rpow_nonneg hn_pos.le _)
    exact (hhi1.trans hhi2).trans (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _))

private lemma thetaSum_le_succ_mul_factorial_mul_zConst_pow (m : ℕ) :
    thetaSum m ≤ ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * zConst ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [thetaSum_zero]
  · rw [thetaSum_eq_sum_Icc hm]
    have hsum : ∑ i ∈ Finset.Icc 1 m, psiTerm m i ≤
        (m : ℝ) * ((m.factorial : ℝ) * zConst ^ m) := by
      refine (Finset.sum_le_sum fun i hi ↦
        psiTerm_le_factorial_mul_zConst_pow (Finset.mem_Icc.1 hi).1
          (Finset.mem_Icc.1 hi).2).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
    refine hsum.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zConst_pos.le _))

/-- Explicit polynomial-factor upper bound
$u(m, n) \le m!\, n!\, Z^{m + n} (m + n)^3$ for all $m, n \in \mathbb{N}$ with $m + n \ge 1$. -/
theorem uNum_le_factorial_mul_zConst_pow_mul_rpow (m n : ℕ) (hmn : 1 ≤ m + n) :
    (uNum m n : ℝ) ≤
      (m.factorial : ℝ) * (n.factorial : ℝ) * zConst ^ (m + n) * ((m + n : ℕ) : ℝ) ^ (3 : ℝ) := by
  by_cases h1 : m + n = 1
  · have hcases : m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1 := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [uNum_zero_right 1, show 1 + 0 = 1 from rfl]
      simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, pow_one,
        Real.one_rpow]
      linarith [zConst_gt]
    · rw [uNum_zero_left 1, show 0 + 1 = 1 from rfl]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, one_mul, pow_one,
        Real.one_rpow]
      linarith [zConst_gt]
  · have hmn2 : 2 ≤ m + n := by omega
    have hm_th := thetaSum_le_succ_mul_factorial_mul_zConst_pow m
    have hn_th := thetaSum_le_succ_mul_factorial_mul_zConst_pow n
    have hpoly : 2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) ^ (3 : ℕ) := by
      push_cast
      have hs : (2 : ℝ) ≤ (m : ℝ) + n := by exact_mod_cast hmn2
      have hid : 2 * ((m : ℝ) + n) ^ 3 - 4 * ((m : ℝ) + 1) * ((n : ℝ) + 1) =
          ((m : ℝ) + n - 2) * (2 * ((m : ℝ) + n) ^ 2 + 3 * ((m : ℝ) + n) + 2) +
            ((m : ℝ) - n) ^ 2 := by ring
      nlinarith [sq_nonneg ((m : ℝ) - n),
        mul_nonneg (sub_nonneg.2 hs)
          (by positivity : 0 ≤ 2 * ((m : ℝ) + n) ^ 2 + 3 * ((m : ℝ) + n) + 2)]
    rw [Real.rpow_ofNat]
    have hprod := mul_le_mul hm_th hn_th (thetaSum_pos n).le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg zConst_pos.le _))
    calc (uNum m n : ℝ)
        ≤ 2 * (thetaSum m * thetaSum n) := uHat_eq_thetaSum_mul m n ▸ uNum_le_two_mul_uHat m n
      _ ≤ 2 * ((((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * zConst ^ m) *
            (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * zConst ^ n)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = (m.factorial : ℝ) * (n.factorial : ℝ) * zConst ^ (m + n) *
            (2 * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by rw [pow_add]; ring
      _ ≤ (m.factorial : ℝ) * (n.factorial : ℝ) * zConst ^ (m + n) * ((m + n : ℕ) : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hpoly
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (pow_nonneg zConst_pos.le _))

/-- Off-diagonal polynomial-factor upper bound
$u(m, n) \le m!\, n!\, Z^{m + n} (m + n)^3$ for all $m, n \in \mathbb{N}$ with $m \ne n$. -/
theorem uNum_le_factorial_mul_zConst_pow_mul_rpow_of_ne {m n : ℕ} (hmn : m ≠ n) :
    (uNum m n : ℝ) ≤
      (m.factorial : ℝ) * (n.factorial : ℝ) * zConst ^ (m + n) * ((m + n : ℕ) : ℝ) ^ (3 : ℝ) :=
  uNum_le_factorial_mul_zConst_pow_mul_rpow m n (by omega)

/-! ### Diagonal Sequence Comparisons and Errata Counterexamples -/

/-- Diagonal Hotelling protocol count $H(n) = u(n, n)$. -/
def hSeq (n : ℕ) : ℕ := uNum n n

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».hSeq`. -/
theorem hSeq_def (n : ℕ) : hSeq n = uNum n n := rfl

/-- Exact leading exponential-factorial benchmark $\widehat{H}_{\mathrm{exact}}(n) = (n!)^2
(Z^2)^n$. -/
noncomputable def hHatExact (n : ℕ) : ℝ := (n.factorial : ℝ) ^ 2 * (zConst ^ 2) ^ n

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».hHatExact`. -/
theorem hHatExact_def (n : ℕ) : hHatExact n = (n.factorial : ℝ) ^ 2 * (zConst ^ 2) ^ n := rfl

/-- Rounded benchmark sequence $\widehat{H}(n) = (n!)^2 \times 5.30482^n$. -/
noncomputable def hHatRounded (n : ℕ) : ℝ := (n.factorial : ℝ) ^ 2 * (5.30482 : ℝ) ^ n

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».hHatRounded`. -/
theorem hHatRounded_def (n : ℕ) : hHatRounded n = (n.factorial : ℝ) ^ 2 * (5.30482 : ℝ) ^ n := rfl

/-- Exact polynomial-ratio asymptotic equivalence $H(n) = \widehat{H}_{\mathrm{exact}}(n)
n^{O(1)}$. -/
theorem hSeq_isPolyRatio_hHatExact : IsPolyRatio (fun n ↦ (hSeq n : ℝ)) hHatExact :=
  uNum_diag_isPolyRatio.congr Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall fun n ↦ by rw [hHatExact_def, ← pow_mul])

private lemma hSeq_div_hHatRounded_eq (n : ℕ) :
    (hSeq n : ℝ) / hHatRounded n = ((hSeq n : ℝ) / hHatExact n) * (zConst ^ 2 / 5.30482) ^ n := by
  have hfac_ne : (n.factorial : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  rw [hHatRounded_def, hHatExact_def, div_pow]
  field_simp [hfac_ne, (pow_pos zConst_pos 2).ne']

/-- Exponential decay $\lim_{n \to \infty} H(n) / \widehat{H}(n) = 0$ caused by the strict
inequality $Z^2 < 5.30482$. -/
theorem tendsto_hSeq_div_hHatRounded_zero :
    Filter.Tendsto (fun n : ℕ ↦ (hSeq n : ℝ) / hHatRounded n) Filter.atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := isPolyRatio_iff _ _ |>.1 hSeq_isPolyRatio_hHatExact
  let r : ℝ := zConst ^ 2 / 5.30482
  have hr_nn : 0 ≤ r := div_nonneg (pow_nonneg zConst_pos.le 2) (by norm_num)
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (Nat.ceil C) hr_nn
    ((div_lt_one (by norm_num)).2 zConst_sq_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n ↦ by rw [hHatRounded_def]; positivity) ?_
  filter_upwards [hb, eventually_ge_atTop 1] with n ⟨_, hhi⟩ hn1
  rw [hSeq_div_hHatRounded_eq]
  have hpow : (n : ℝ) ^ C ≤ (n : ℝ) ^ Nat.ceil C :=
    (Real.rpow_natCast (n : ℝ) _).symm ▸
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (Nat.le_ceil C)
  exact mul_le_mul_of_nonneg_right (hhi.trans hpow) (pow_nonneg hr_nn n)

/-- Disproof of the rounded polynomial-ratio relation $H(n) = \widehat{H}(n) n^{O(1)}$. -/
theorem not_hSeq_isPolyRatio_hHatRounded : ¬ IsPolyRatio (fun n ↦ (hSeq n : ℝ)) hHatRounded := by
  intro hround
  obtain ⟨C₁, _, hb₁⟩ := isPolyRatio_iff _ _ |>.1 hround
  obtain ⟨C₂, _, hb₂⟩ := isPolyRatio_iff _ _ |>.1 hSeq_isPolyRatio_hHatExact
  let k : ℕ := Nat.ceil (C₁ + C₂)
  let r : ℝ := zConst ^ 2 / 5.30482
  have hr_nn : 0 ≤ r := div_nonneg (pow_nonneg zConst_pos.le 2) (by norm_num)
  have hev_lt : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k * r ^ n < 1 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one k hr_nn
      ((div_lt_one (by norm_num)).2 zConst_sq_lt)).eventually (Iio_mem_nhds one_pos)
  obtain ⟨n, ⟨⟨⟨hlo₁, _⟩, ⟨_, hhi₂⟩⟩, hlt_one⟩, hn1⟩ :=
    (((hb₁.and hb₂).and hev_lt).and (eventually_ge_atTop 1)).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [hSeq_div_hHatRounded_eq] at hlo₁
  dsimp only [r] at hlt_one hr_nn
  have hmul := mul_le_mul_of_nonneg_left
    (hlo₁.trans (mul_le_mul_of_nonneg_right hhi₂ (pow_nonneg hr_nn n)))
    (Real.rpow_nonneg hn_pos.le C₁)
  rw [← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero,
    ← Real.rpow_add hn_pos] at hmul
  have hpow : (n : ℝ) ^ (C₁ + C₂) ≤ (n : ℝ) ^ k :=
    (Real.rpow_natCast (n : ℝ) k).symm ▸
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (Nat.le_ceil _)
  linarith [hmul.trans (mul_le_mul_of_nonneg_right hpow (pow_nonneg hr_nn n))]

/-- Counterexample showing that replacing $(\sqrt{R(\zeta)})^{-1}$ by $(-\sqrt{R(\zeta)})^{-1}$ at
$k = 1$ falsifies the $O(\zeta^{-n - 3} n^{-3 / 2})$ remainder bound. -/
theorem not_two_pow_mul_gDiag_one_neg_sign_isBigO :
    ¬ ((fun n : ℕ ↦ (2 : ℂ) ^ 1 * (gDiag (1 : ℤ) n : ℂ) -
        (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ 1 * (-rSqrt (zeta : ℂ))⁻¹ *
          (halfIntCoeff (-1) (n + 2 * 1 + 1) : ℂ) *
          (zeta : ℂ) ^ (-(n : ℤ) - 2 * (1 : ℤ) - 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ zeta ^ (-(n : ℤ) - 2 * (1 : ℤ) - 1) * (n : ℝ) ^ (-(3 : ℝ) / 2))) := by
  intro hneg
  have hpos := two_pow_mul_gDiag_pos_isBigO (le_rfl : 1 ≤ 1)
  simp only [Nat.cast_one] at hpos
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 (hneg.sub hpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC
  let K : ℝ := 2 * (1 - zeta) * (2 * zeta * Real.sqrt zeta) *
    (2 * zeta * Real.sqrt (2 + zeta))⁻¹
  have hK_pos : 0 < K := by
    have := sub_pos.2 zeta_lt_one; have := zeta_pos; have := Real.sqrt_pos.2 zeta_pos
    have : 0 < Real.sqrt (2 + zeta) := Real.sqrt_pos.2 (by linarith)
    positivity
  let M : ℕ := max (max N 1) (Nat.ceil (max C 1 * Real.sqrt (5 * Real.pi) / K) + 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbound := hN M (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlhs_eq :
      ((2 : ℂ) ^ 1 * (gDiag (1 : ℤ) M : ℂ) -
        (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ 1 * (-rSqrt (zeta : ℂ))⁻¹ *
          (halfIntCoeff (-1) (M + 2 * 1 + 1) : ℂ) * (zeta : ℂ) ^ (-(M : ℤ) - 2 * (1 : ℤ) - 1)) -
      ((2 : ℂ) ^ 1 * (gDiag (1 : ℤ) M : ℂ) -
        (1 - (zeta : ℂ)) * aPoly (zeta : ℂ) ^ 1 * (rSqrt (zeta : ℂ))⁻¹ *
          (halfIntCoeff (-1) (M + 2 * 1 + 1) : ℂ) * (zeta : ℂ) ^ (-(M : ℤ) - 2 * (1 : ℤ) - 1)) =
      ((K * halfIntCoeff (-1) (M + 3) * zeta ^ (-(M : ℤ) - 3) : ℝ) : ℂ) := by
    rw [inv_neg, aPoly_zeta, rSqrt_zeta, pow_one, show M + 2 * 1 + 1 = M + 3 by omega,
      show -(M : ℤ) - 2 * (1 : ℤ) - 1 = -(M : ℤ) - 3 by omega]
    dsimp only [K]; push_cast; ring
  have hζp_pos : 0 < zeta ^ (-(M : ℤ) - 3) := zpow_pos zeta_pos _
  have hc_pos : 0 < halfIntCoeff (-1) (M + 3) := halfIntCoeff_neg_one_pos (M + 3)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  rw [hlhs_eq, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg hK_pos.le hc_pos.le) hζp_pos.le),
    show -(M : ℤ) - 2 * (1 : ℤ) - 1 = -(M : ℤ) - 3 by omega,
    Real.norm_of_nonneg (mul_nonneg hζp_pos.le (Real.rpow_nonneg hM_pos.le _))] at hbound
  have hC1 : K * halfIntCoeff (-1) (M + 3) ≤ max C 1 * (M : ℝ) ^ (-(3 : ℝ) / 2) :=
    (le_of_mul_le_mul_right (by linarith : K * halfIntCoeff (-1) (M + 3) * zeta ^ (-(M : ℤ) - 3) ≤
      C * (M : ℝ) ^ (-(3 : ℝ) / 2) * zeta ^ (-(M : ℤ) - 3)) hζp_pos).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hM_pos.le _))
  obtain ⟨hclb, _⟩ := halfIntCoeff_neg_one_bounds (by omega : 1 ≤ M + 3)
  have hsq_le : Real.sqrt ((((M + 3 : ℕ) : ℝ) + 1) * Real.pi) ≤
      Real.sqrt (5 * Real.pi) * Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    push_cast; nlinarith [Real.pi_pos]
  have hrpow_eq : (M : ℝ) ^ (-(3 : ℝ) / 2) = 1 / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
    rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hM_pos.le,
      Real.rpow_add hM_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hM_pos
  have hsq5_pos : 0 < Real.sqrt (5 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK_div : K / (Real.sqrt (5 * Real.pi) * Real.sqrt (M : ℝ)) ≤
      max C 1 / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
    calc K / (Real.sqrt (5 * Real.pi) * Real.sqrt (M : ℝ))
        = K * (1 / (Real.sqrt (5 * Real.pi) * Real.sqrt (M : ℝ))) := by ring
      _ ≤ K * (1 / Real.sqrt ((((M + 3 : ℕ) : ℝ) + 1) * Real.pi)) := by gcongr
      _ ≤ K * halfIntCoeff (-1) (M + 3) := mul_le_mul_of_nonneg_left hclb hK_pos.le
      _ ≤ max C 1 / ((M : ℝ) * Real.sqrt (M : ℝ)) := by rwa [hrpow_eq, mul_one_div] at hC1
  rw [div_le_div_iff₀ (mul_pos hsq5_pos hsqM_pos) (mul_pos hM_pos hsqM_pos)] at hK_div
  have hKM : K * (M : ℝ) ≤ max C 1 * Real.sqrt (5 * Real.pi) :=
    le_of_mul_le_mul_right
      (by linarith : K * (M : ℝ) * Real.sqrt M ≤ max C 1 * Real.sqrt (5 * Real.pi) * Real.sqrt M)
      hsqM_pos
  have hM_le : (M : ℝ) ≤ max C 1 * Real.sqrt (5 * Real.pi) / K :=
    (le_div_iff₀ hK_pos).2 (by linarith)
  have hceil : (Nat.ceil (max C 1 * Real.sqrt (5 * Real.pi) / K) : ℝ) + 1 ≤ M := by
    exact_mod_cast (le_max_right _ _ : Nat.ceil (max C 1 * Real.sqrt (5 * Real.pi) / K) + 1 ≤ M)
  linarith [Nat.le_ceil (max C 1 * Real.sqrt (5 * Real.pi) / K)]

/-- Universal counterexample at $i = 0$: for every real value $f_0 \in \mathbb{R}$, the boundary
sequence $0! \genfrac{\{}{\}}{0pt}{}{n}{0}$ fails `IsPolyRatio` against $n! e^{n f_0}$. -/
theorem not_stirlingSecond_zero_isPolyRatio (f0 : ℝ) :
    ¬ IsPolyRatio (fun n : ℕ ↦ (((0 : ℕ).factorial * n.stirlingSecond 0 : ℕ) : ℝ))
      (fun n : ℕ ↦ (n.factorial : ℝ) * Real.exp ((n : ℝ) * f0)) := by
  intro h
  obtain ⟨C, _, hb⟩ := isPolyRatio_iff _ _ |>.1 h
  obtain ⟨n, ⟨hlo, _⟩, hn1⟩ := (hb.and (eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.stirlingSecond_succ_zero, mul_zero, Nat.cast_zero, zero_div] at hlo
  linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) (-C)]

/-- Universal counterexample at $i = 0$ for $\Psi_m(0)$: no error sequence can represent
$\Psi_m(0) = 0$ in exponential form $e^{\log(m!) + \phi_0 + \mathrm{err}(m)}$ for large $m$. -/
theorem not_eventually_psiTerm_zero_eq_exp (phi0 : ℝ) (err : ℕ → ℝ) :
    ¬ ∃ N : ℕ, ∀ m ≥ max N 1,
      psiTerm m 0 = Real.exp (Real.log (m.factorial : ℝ) + phi0 + err m) := by
  rintro ⟨N, hN⟩
  have heq := hN (max N 1) le_rfl
  rw [psiTerm_zero_eq_zero (le_max_right N 1)] at heq
  exact (Real.exp_pos _).ne' heq.symm

end Papers.arxiv_2607_17102
