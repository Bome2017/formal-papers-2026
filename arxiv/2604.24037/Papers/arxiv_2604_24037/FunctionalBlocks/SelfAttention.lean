module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24037.FunctionalBlocks.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lip Numbers of Softmax and Self-Attention Blocks

This module formalizes Section 4.4 (Examples 3 and 4) and Appendix A.2.1 of `arXiv:2604.24037v1` in
Lean with standard Lean axioms: Euclidean `(1 / 2)`-Lipschitzness of `softmaxVec`, local
Frobenius-ball Lipschitz bounds and global non-Lipschitzness of single-head and multi-head
self-attention, and compiled counterexamples on genuine token-matrix carriers.

## Main declarations

- `Papers.«arxiv-2604.24037».softmaxVecLp`, `norm_softmaxVecLp_sub_le_half`,
  `lipschitzWith_half_softmaxVecLp`, `lipschitzWith_one_softmaxVecLp`: Euclidean `(1 / 2)`- and
  `1`-Lipschitz bounds for `softmaxVec`.
- `Papers.«arxiv-2604.24037».norm_rowStochastic_mul_le_sqrt`,
  `Papers.«arxiv-2604.24037».isLipschitzOn_closedBall_singleHeadAttention`,
  `lubLip_singleHeadAttention_closedBall_le`, `lubLip_singleHeadAttention_closedBall_le_sqrt`,
  `counterexample_row_stochastic_frob_le`, `not_isLipschitzOn_univ_singleHeadAttention`: local
  Frobenius-ball bounds, row-stochastic counterexample, and non-Lipschitzness
  (`\label{attention}`).
- `Papers.«arxiv-2604.24037».headClosedBallBound`,
  `Papers.«arxiv-2604.24037».isLipschitzOn_closedBall_multiHeadAttention`,
  `lubLip_multiHeadAttention_closedBall_le`, `counterexample_ex4_missing_output_projection_norm`:
  multi-head Frobenius-ball bound with `‖W^O‖₂` and 1-head counterexample (`\label{eq5}`).

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`), Section 4.4
(lines 917–946) and Appendix A.2.1 (lines 2141–2191).

## Formalization notes

1. **Appendix A.2.1 (`\label{attention}`, lines 2167 & 2187)**: Line 2167 asserts
   $\|P Z\|_F \le \|Z\|_F$ for the row-stochastic attention matrix $P(X)$; for $N \ge 2$ rows can
   concentrate on one column (`counterexample_row_stochastic_frob_le`). Instead $\|P Z\|_F \le
   \sqrt{N}\|Z\|_F$ (`lubLip_singleHeadAttention_closedBall_le_sqrt`), and centering around
   $P(0) = \frac{1}{N}\mathbf{1}\mathbf{1}^\top$ yields the $N$-independent bound
   $\|W^V\|_2(1 + \frac{3}{2}\frac{B^2}{\sqrt{d}}\|W^K\|_2\|W^Q\|_2)$
   (`lubLip_singleHeadAttention_closedBall_le`). Line 2187 also replaces spectral norms $\|W\|_2$
   by spectral radii $\rho(W) \le \|W\|_2$.
2. **Example 4 (`\label{eq5}`, line 944)**: The displayed bound omits $\|W^O\|_2$
   (`counterexample_ex4_missing_output_projection_norm` gives Lipschitz constant $2 > 1$ for
   $W^O = 2 I$).
-/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2604_24037

private lemma attentionScores_def {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X : TokenMatrix N d) : attentionScores W_Q W_K X = (Real.sqrt (d : ℝ))⁻¹ •
      ((tokenMatrixToMatrix X * W_Q) * (tokenMatrixToMatrix X * W_K).transpose) := rfl
private lemma attentionWeights_def {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X : TokenMatrix N d) : attentionWeights W_Q W_K X =
      Matrix.of fun i j ↦ softmaxVec (attentionScores W_Q W_K X i) j := rfl
private lemma multiHeadAttention_def {N d K d_K d_V : ℕ}
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) (X : TokenMatrix N d) :
    multiHeadAttention W_Q W_K W_V W_O X =
      let heads := fun h ↦ singleHeadAttention (W_Q h) (W_K h) (W_V h) X
      matrixToTokenMatrix ((Matrix.of fun i idx ↦
        (heads (finProdFinEquiv.symm idx).1).ofLp i (finProdFinEquiv.symm idx).2) * W_O) := rfl

/-! ### 1. Softmax Euclidean `(1 / 2)`-Lipschitz Bound -/

section SoftmaxEuclidean

/-- Euclidean-space wrapper of `softmaxVec` mapping `EuclideanSpace ℝ (Fin N)` to itself. -/
def softmaxVecLp {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (softmaxVec z.ofLp)

@[simp] theorem softmaxVecLp_ofLp_apply {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    (softmaxVecLp z).ofLp j = softmaxVec z.ofLp j := rfl

private lemma prob_variance_le_half {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j : Fin N, p j = 1) (v : Fin N → ℝ) :
    (∑ j : Fin N, p j * v j ^ 2) - (∑ j : Fin N, p j * v j) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j : Fin N, v j ^ 2 := by
  by_cases hall : ∀ k : Fin N, p k ≤ 1 / 2
  · refine (sub_le_self _ (sq_nonneg _)).trans ((Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hall j) (sq_nonneg (v j))).trans_eq (Finset.mul_sum _ _ _).symm)
  · push Not at hall; obtain ⟨m, hm⟩ := hall
    set E := (Finset.univ : Finset (Fin N)).erase m
    set s := ∑ k ∈ E, p k
    have hpm_s : p m + s = 1 := by rw [← hsum]; exact Finset.add_sum_erase _ _ (Finset.mem_univ m)
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hp k
    have hs_lt : s < 1 / 2 := by linarith
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hp_zero : ∀ k ∈ E, p k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp k).mp hs0.symm
      have hpm1 : p m = 1 := by linarith
      have hS2 : ∑ j : Fin N, p j * v j ^ 2 = v m ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hpm1, one_mul,
          Finset.sum_eq_zero fun k hk ↦ by rw [hp_zero k hk, zero_mul], add_zero]
      have hS1 : ∑ j : Fin N, p j * v j = v m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hpm1, one_mul,
          Finset.sum_eq_zero fun k hk ↦ by rw [hp_zero k hk, zero_mul], add_zero]
      rw [hS2, hS1, sub_self]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j))
    · set S₁ := ∑ k ∈ E, p k * v k
      set S₂ := ∑ k ∈ E, p k * v k ^ 2
      set ubar := s⁻¹ * S₁
      have hubar : s * ubar = S₁ := mul_inv_cancel_left₀ hs_pos.ne' S₁
      have htail_var : 0 ≤ S₂ - s * ubar ^ 2 := by
        have hnn : 0 ≤ ∑ k ∈ E, p k * (v k - ubar) ^ 2 :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
        have hc : ∑ k ∈ E, p k * (v k - ubar) ^ 2 =
            ∑ k ∈ E, (p k * v k ^ 2 - 2 * ubar * (p k * v k) + ubar ^ 2 * p k) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum] at hnn
        have hexp : S₂ - 2 * ubar * S₁ + ubar ^ 2 * s = S₂ - s * ubar ^ 2 := by rw [← hubar]; ring
        linarith
      have hS2_le : S₂ ≤ s * ∑ k ∈ E, v k ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun r _ ↦ hp r) hk) (sq_nonneg _)
      have htail_bound : S₂ - s * ubar ^ 2 ≤
          (1 / 2 : ℝ) * (∑ k ∈ E, v k ^ 2) - (1 / 2 : ℝ) * ubar ^ 2 := by
        have h1 : 1 ≤ (2 * s)⁻¹ := by rw [le_inv_comm₀ zero_lt_one (by positivity)]; linarith
        have hmul : S₂ - s * ubar ^ 2 ≤ (2 * s)⁻¹ * (S₂ - s * ubar ^ 2) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 htail_var
        have hrew : (2 * s)⁻¹ * (S₂ - s * ubar ^ 2) =
            (2 * s)⁻¹ * S₂ - (1 / 2 : ℝ) * ubar ^ 2 := by field_simp [hs_pos.ne']
        have hS2_div : (2 * s)⁻¹ * S₂ ≤ (1 / 2 : ℝ) * ∑ k ∈ E, v k ^ 2 :=
          (mul_le_mul_of_nonneg_left hS2_le (by positivity)).trans_eq (by field_simp [hs_pos.ne'])
        linarith
      have hpms_le : p m * s ≤ 1 / 4 := by nlinarith [sq_nonneg (p m - s), hpm_s]
      have hhead_bound : p m * s * (v m - ubar) ^ 2 ≤
          (1 / 2 : ℝ) * v m ^ 2 + (1 / 2 : ℝ) * ubar ^ 2 :=
        (mul_le_mul hpms_le (show (v m - ubar) ^ 2 ≤ 2 * (v m ^ 2 + ubar ^ 2) by
          nlinarith [sq_nonneg (v m + ubar)]) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
      have hsplit2 : ∑ j : Fin N, p j * v j ^ 2 = p m * v m ^ 2 + S₂ :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
      have hsplit1 : ∑ j : Fin N, p j * v j = p m * v m + s * ubar := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hubar]
      have hsplit_v : v m ^ 2 + ∑ k ∈ E, v k ^ 2 = ∑ j : Fin N, v j ^ 2 :=
        Finset.add_sum_erase (Finset.univ : Finset (Fin N)) (fun j ↦ v j ^ 2) (Finset.mem_univ m)
      have hid : (p m * v m ^ 2 + S₂) - (p m * v m + s * ubar) ^ 2 =
          p m * s * (v m - ubar) ^ 2 + (S₂ - s * ubar ^ 2) := by
        rw [show p m = 1 - s by linarith]; ring
      rw [hsplit2, hsplit1, hid]; linarith

private lemma abs_prob_cov_le_half {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j : Fin N, p j = 1) (w d : EuclideanSpace ℝ (Fin N)) :
    |∑ j : Fin N, p j * w.ofLp j * (d.ofLp j - ∑ r : Fin N, p r * d.ofLp r)| ≤
      (1 / 2 : ℝ) * ‖w‖ * ‖d‖ := by
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · simp [norm_eq_zero.mp hw0.symm]
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
  · simp [norm_eq_zero.mp hd0.symm]
  let wt : Fin N → ℝ := fun j ↦ w.ofLp j / ‖w‖
  let dt : Fin N → ℝ := fun j ↦ d.ofLp j / ‖d‖
  have hwt_sq : ∑ j : Fin N, wt j ^ 2 = 1 := by
    simp only [wt, div_pow, ← Finset.sum_div, ← euclideanSpace_norm_sq]
    exact div_self (pow_ne_zero 2 hw_pos.ne')
  have hdt_sq : ∑ j : Fin N, dt j ^ 2 = 1 := by
    simp only [dt, div_pow, ← Finset.sum_div, ← euclideanSpace_norm_sq]
    exact div_self (pow_ne_zero 2 hd_pos.ne')
  set mw := ∑ r : Fin N, p r * wt r
  set md := ∑ r : Fin N, p r * dt r
  have hcenter : ∑ j : Fin N, p j * wt j * (dt j - md) =
      ∑ j : Fin N, p j * (wt j - mw) * (dt j - md) := by
    have hzero : ∑ j : Fin N, p j * mw * (dt j - md) = 0 := by
      have hc : ∑ j : Fin N, p j * mw * (dt j - md) =
          mw * ∑ j : Fin N, p j * dt j - (mw * md) * ∑ j : Fin N, p j := by
        calc ∑ j : Fin N, p j * mw * (dt j - md)
            = ∑ j : Fin N, (mw * (p j * dt j) - (mw * md) * p j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = mw * ∑ j : Fin N, p j * dt j - (mw * md) * ∑ j : Fin N, p j := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hc, hsum, mul_one]; change mw * md - mw * md = 0; ring
    rw [← sub_zero (∑ j : Fin N, p j * wt j * (dt j - md)), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvar_eq : ∀ u : Fin N → ℝ,
      ∑ j : Fin N, p j * (u j - ∑ r : Fin N, p r * u r) ^ 2 =
        (∑ j : Fin N, p j * u j ^ 2) - (∑ r : Fin N, p r * u r) ^ 2 := fun u ↦ by
    set mu := ∑ r : Fin N, p r * u r
    have hc : ∑ j : Fin N, p j * (u j - mu) ^ 2 =
        ∑ j : Fin N, (p j * u j ^ 2 - 2 * mu * (p j * u j) + mu ^ 2 * p j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum]
    change (∑ j : Fin N, p j * u j ^ 2) - 2 * mu * mu + mu ^ 2 * 1 =
      (∑ j : Fin N, p j * u j ^ 2) - mu ^ 2
    ring
  have h2cov : 2 * |∑ j : Fin N, p j * wt j * (dt j - md)| ≤ 1 := by
    rw [hcenter]
    calc 2 * |∑ j : Fin N, p j * (wt j - mw) * (dt j - md)|
        ≤ 2 * ∑ j : Fin N, |p j * (wt j - mw) * (dt j - md)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ = ∑ j : Fin N, 2 * |p j * (wt j - mw) * (dt j - md)| := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin N, (p j * (wt j - mw) ^ 2 + p j * (dt j - md) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hp j)]
          nlinarith [sq_nonneg (|wt j - mw| - |dt j - md|), sq_abs (wt j - mw),
            sq_abs (dt j - md), hp j]
      _ = (∑ j : Fin N, p j * (wt j - mw) ^ 2) + ∑ j : Fin N, p j * (dt j - md) ^ 2 :=
          Finset.sum_add_distrib
      _ ≤ (1 / 2 : ℝ) * (∑ j : Fin N, wt j ^ 2) + (1 / 2 : ℝ) * ∑ j : Fin N, dt j ^ 2 := by
          rw [hvar_eq wt, hvar_eq dt]
          exact add_le_add (prob_variance_le_half hp hsum wt) (prob_variance_le_half hp hsum dt)
      _ = 1 := by rw [hwt_sq, hdt_sq]; norm_num
  have hmd_eq : ∑ r : Fin N, p r * d.ofLp r = ‖d‖ * md := by
    dsimp [md, dt]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    field_simp [hd_pos.ne']
  have hscale : ∑ j : Fin N, p j * w.ofLp j * (d.ofLp j - ∑ r : Fin N, p r * d.ofLp r) =
      ‖w‖ * ‖d‖ * ∑ j : Fin N, p j * wt j * (dt j - md) := by
    rw [Finset.mul_sum, hmd_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [wt, dt]
    field_simp [hw_pos.ne', hd_pos.ne']
  rw [hscale, abs_mul, abs_of_pos (mul_pos hw_pos hd_pos)]
  nlinarith [mul_pos hw_pos hd_pos]

/-- **Euclidean `(1 / 2)`-Lipschitz bound for `softmaxVecLp`**:
`‖softmax(x) - softmax(y)‖₂ ≤ (1 / 2) ‖x - y‖₂` for all `x, y ∈ ℝ^N`. -/
theorem norm_softmaxVecLp_sub_le_half {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    ‖softmaxVecLp x - softmaxVecLp y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Subsingleton.elim x y]
  set w := softmaxVecLp x - softmaxVecLp y
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; positivity
  set d := x - y
  let h : ℝ → ℝ := fun t ↦
    ∑ j : Fin N, w.ofLp j * softmaxVec (fun r ↦ y.ofLp r + t * d.ofLp r) j
  have hdiff : h 1 - h 0 = ‖w‖ ^ 2 := by
    have hx : (fun r : Fin N ↦ y.ofLp r + 1 * d.ofLp r) = x.ofLp := by funext r; simp [d]
    have hy : (fun r : Fin N ↦ y.ofLp r + 0 * d.ofLp r) = y.ofLp := by funext r; simp
    simp only [h, hx, hy, ← Finset.sum_sub_distrib, euclideanSpace_norm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, PiLp.sub_apply, softmaxVecLp_ofLp_apply]; ring
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (let p := softmaxVec (fun r ↦ y.ofLp r + t * d.ofLp r)
       ∑ j : Fin N, p j * w.ofLp j * (d.ofLp j - ∑ r : Fin N, p r * d.ofLp r)) t := by
    intro t
    let z : Fin N → ℝ → ℝ := fun r τ ↦ y.ofLp r + τ * d.ofLp r
    let S : ℝ → ℝ := fun τ ↦ ∑ r : Fin N, Real.exp (z r τ)
    have hS_pos : 0 < S t :=
      Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hz_d : ∀ r, HasDerivAt (fun τ ↦ Real.exp (z r τ))
        (Real.exp (z r t) * d.ofLp r) t := fun r ↦ by
      have h1 : HasDerivAt (z r) (d.ofLp r) t := by
        simpa [z] using (hasDerivAt_id t |>.mul_const (d.ofLp r)).const_add (y.ofLp r)
      simpa using h1.exp
    have hS_d : HasDerivAt S (∑ r : Fin N, Real.exp (z r t) * d.ofLp r) t :=
      HasDerivAt.fun_sum fun r _ ↦ hz_d r
    have hterm : ∀ j : Fin N, HasDerivAt (fun τ ↦ w.ofLp j * (Real.exp (z j τ) / S τ))
        (softmaxVec (fun r ↦ z r t) j * w.ofLp j *
          (d.ofLp j - ∑ r : Fin N, softmaxVec (fun r ↦ z r t) r * d.ofLp r)) t := fun j ↦ by
      refine (((hz_d j).div hS_d hS_pos.ne').const_mul (w.ofLp j)).congr_deriv ?_
      have hsum_eq : ∑ r : Fin N, softmaxVec (fun q ↦ z q t) r * d.ofLp r =
          (∑ r : Fin N, Real.exp (z r t) * d.ofLp r) / S t := by
        simp only [softmaxVec_apply, div_mul_eq_mul_div, ← Finset.sum_div]; rfl
      rw [hsum_eq, softmaxVec_apply]
      change w.ofLp j * ((Real.exp (z j t) * d.ofLp j * S t -
          Real.exp (z j t) * ∑ r : Fin N, Real.exp (z r t) * d.ofLp r) / (S t) ^ 2) =
        Real.exp (z j t) / S t * w.ofLp j *
          (d.ofLp j - (∑ r : Fin N, Real.exp (z r t) * d.ofLp r) / S t)
      field_simp [hS_pos.ne']
    have hfun : (fun τ ↦ ∑ j : Fin N, w.ofLp j * (Real.exp (z j τ) / S τ)) = h := by
      funext τ; exact Finset.sum_congr rfl fun j _ ↦ by rw [softmaxVec_apply]
    rw [← hfun]; exact HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(let p := softmaxVec (fun r ↦ y.ofLp r + t * d.ofLp r)
        ∑ j : Fin N, p j * w.ofLp j * (d.ofLp j - ∑ r : Fin N, p r * d.ofLp r))‖ ≤
        (1 / 2 : ℝ) * ‖w‖ * ‖d‖ := fun t _ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_prob_cov_le_half (softmaxVec_nonneg _) (sum_softmaxVec hN _) w d
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  have hsq_le : ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ * ‖d‖ := by
    rw [← hdiff]; exact (le_abs_self _).trans hmvt
  nlinarith

/-- `softmaxVecLp` is `(1 / 2)`-Lipschitz in the Euclidean norm. -/
theorem lipschitzWith_half_softmaxVecLp {N : ℕ} : LipschitzWith (1 / 2) (softmaxVecLp (N := N)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_softmaxVecLp_sub_le_half x y

/-- `softmaxVecLp` is `1`-Lipschitz in the Euclidean norm. -/
theorem lipschitzWith_one_softmaxVecLp {N : ℕ} : LipschitzWith 1 (softmaxVecLp (N := N)) :=
  lipschitzWith_half_softmaxVecLp.weaken (by norm_num)

end SoftmaxEuclidean

/-! ### 2. Examples 3 & 4 + Appendix A.2.1 (`\label{eq5}`, `\label{attention}`): Self-Attention -/

section SelfAttention

private lemma norm_tokenMatrix_mul_right_le {N d k : ℕ} (X : TokenMatrix N d)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖matrixToTokenMatrix (tokenMatrixToMatrix X * W)‖ ≤ matrixSpectralNorm W * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (matrixSpectralNorm_nonneg W) (norm_nonneg X))).mp ?_
  rw [tokenMatrix_norm_sq, mul_pow, tokenMatrix_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (matrixToTokenMatrix (tokenMatrixToMatrix X * W)).ofLp i =
      WithLp.toLp 2 (Wᵀ.mulVec (X.ofLp i).ofLp) := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow]
  have hle := norm_toLp_mulVec_le_spectralNorm Wᵀ (X.ofLp i)
  rw [matrixSpectralNorm_transpose] at hle
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)

private lemma norm_tokenMatrix_transpose {m n : ℕ} (A : TokenMatrix m n) :
    ‖matrixToTokenMatrix (tokenMatrixToMatrix A)ᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [tokenMatrix_norm_sq_entries, tokenMatrix_norm_sq_entries]; simpa using Finset.sum_comm

private lemma norm_tokenMatrix_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    ‖matrixToTokenMatrix (A * B)‖ ≤ ‖matrixToTokenMatrix A‖ * ‖matrixToTokenMatrix B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [tokenMatrix_norm_sq_entries, mul_pow, tokenMatrix_norm_sq_entries,
    tokenMatrix_norm_sq_entries]
  calc ∑ i : Fin m, ∑ j : Fin n, ((matrixToTokenMatrix (A * B)).ofLp i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin n, (∑ r : Fin k, A i r ^ 2) * ∑ r : Fin k, B r j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun r ↦ B r j)
    _ = (∑ i : Fin m, ∑ r : Fin k, A i r ^ 2) * ∑ r : Fin k, ∑ j : Fin n, B r j ^ 2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]; congr 1; exact Finset.sum_comm
    _ = _ := rfl

private lemma norm_uniformMatrix_mul_le {N k : ℕ} (Z : TokenMatrix N k) :
    ‖matrixToTokenMatrix (Matrix.of (fun _ _ : Fin N ↦ (N : ℝ)⁻¹) * tokenMatrixToMatrix Z)‖ ≤
      ‖Z‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Subsingleton.elim (matrixToTokenMatrix _) (0 : TokenMatrix 0 k),
      Subsingleton.elim Z (0 : TokenMatrix 0 k)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg Z)).mp ?_
  rw [tokenMatrix_norm_sq_entries, tokenMatrix_norm_sq_entries,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin N))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hcs : (∑ r : Fin N, Z.ofLp r c) ^ 2 ≤ (N : ℝ) * ∑ r : Fin N, (Z.ofLp r c) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun r ↦ Z.ofLp r c)
  calc ∑ i : Fin N, ((matrixToTokenMatrix
          (Matrix.of (fun _ _ : Fin N ↦ (N : ℝ)⁻¹) * tokenMatrixToMatrix Z)).ofLp i c) ^ 2
      = ∑ _i : Fin N, ((N : ℝ)⁻¹ * ∑ r : Fin N, Z.ofLp r c) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply, Finset.mul_sum]
    _ = (N : ℝ)⁻¹ * (∑ r : Fin N, Z.ofLp r c) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ∑ r : Fin N, (Z.ofLp r c) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hN_pos.le)
    _ = ∑ r : Fin N, (Z.ofLp r c) ^ 2 := inv_mul_cancel_left₀ hN_pos.ne' _

/-- Row-stochastic Frobenius operator bound: for any row-stochastic $N \times N$ matrix $P$,
`‖P Z‖_F ≤ √N ‖Z‖_F`. -/
theorem norm_rowStochastic_mul_le_sqrt {N k : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hsum : ∀ i, ∑ j : Fin N, P i j = 1) (Z : TokenMatrix N k) :
    ‖matrixToTokenMatrix (P * tokenMatrixToMatrix Z)‖ ≤ Real.sqrt (N : ℝ) * ‖Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Z))).mp ?_
  rw [tokenMatrix_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hrow_le : ∀ i : Fin N, ‖(matrixToTokenMatrix (P * tokenMatrixToMatrix Z)).ofLp i‖ ^ 2 ≤
      ‖Z‖ ^ 2 := fun i ↦ by
    rw [euclideanSpace_norm_sq, tokenMatrix_norm_sq_entries,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hp_sq : ∑ j : Fin N, (P i j) ^ 2 ≤ 1 := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (hsum i)
      have hj1 : P i j ≤ 1 := by
        rw [← hsum i]; exact Finset.single_le_sum (fun r _ ↦ hnn i r) (Finset.mem_univ j)
      nlinarith [hnn i j]
    calc ((matrixToTokenMatrix (P * tokenMatrixToMatrix Z)).ofLp i c) ^ 2
        = (∑ j : Fin N, P i j * Z.ofLp j c) ^ 2 := by simp [Matrix.mul_apply]
      _ ≤ (∑ j : Fin N, (P i j) ^ 2) * ∑ j : Fin N, (Z.ofLp j c) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ P i j) (fun j ↦ Z.ofLp j c)
      _ ≤ 1 * ∑ j : Fin N, (Z.ofLp j c) ^ 2 :=
          mul_le_mul_of_nonneg_right hp_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ j : Fin N, (Z.ofLp j c) ^ 2 := one_mul _
  exact (Finset.sum_le_sum fun i _ ↦ hrow_le i).trans_eq (by simp)

private lemma norm_attentionWeights_sub_le {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X Y : TokenMatrix N d) :
    ‖matrixToTokenMatrix (attentionWeights W_Q W_K X - attentionWeights W_Q W_K Y)‖ ≤
      (1 / 2 : ℝ) *
        ‖matrixToTokenMatrix (attentionScores W_Q W_K X - attentionScores W_Q W_K Y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [tokenMatrix_norm_sq, mul_pow, tokenMatrix_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let sx : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (attentionScores W_Q W_K X i)
  let sy : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (attentionScores W_Q W_K Y i)
  have hrow_p : (matrixToTokenMatrix (attentionWeights W_Q W_K X -
      attentionWeights W_Q W_K Y)).ofLp i = softmaxVecLp sx - softmaxVecLp sy := by
    ext j; simp [attentionWeights_def, sx, sy]
  have hrow_s : (matrixToTokenMatrix (attentionScores W_Q W_K X -
      attentionScores W_Q W_K Y)).ofLp i = sx - sy := by ext j; simp [sx, sy]
  rw [hrow_p, hrow_s]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_softmaxVecLp_sub_le_half sx sy) 2).trans_eq
    (mul_pow _ _ 2)

private lemma norm_attentionScores_le {N d d_K : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) (X : TokenMatrix N d) :
    ‖matrixToTokenMatrix (attentionScores W_Q W_K X)‖ ≤
      (‖X‖ ^ 2 / Real.sqrt (d : ℝ)) * matrixSpectralNorm W_K * matrixSpectralNorm W_Q := by
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hlin : matrixToTokenMatrix (attentionScores W_Q W_K X) =
      (Real.sqrt (d : ℝ))⁻¹ • matrixToTokenMatrix
        ((tokenMatrixToMatrix X * W_Q) * (tokenMatrixToMatrix X * W_K)ᵀ) := by
    ext i j; rw [attentionScores_def]; simp
  rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
  have hq := norm_tokenMatrix_mul_right_le X W_Q
  have hk : ‖matrixToTokenMatrix (tokenMatrixToMatrix X * W_K)ᵀ‖ ≤
      matrixSpectralNorm W_K * ‖X‖ := by
    have ht := norm_tokenMatrix_transpose (matrixToTokenMatrix (tokenMatrixToMatrix X * W_K))
    rw [tokenMatrixToMatrix_matrixToTokenMatrix] at ht
    exact ht.trans_le (norm_tokenMatrix_mul_right_le X W_K)
  have hmul := (norm_tokenMatrix_mul_le _ _).trans
    (mul_le_mul hq hk (norm_nonneg _)
      (mul_nonneg (matrixSpectralNorm_nonneg W_Q) (norm_nonneg X)))
  exact (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hd_pos.le)).trans_eq (by ring)

private lemma norm_attentionScores_sub_le {N d d_K : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) {B : ℝ} (hB : 0 ≤ B) {X Y : TokenMatrix N d}
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    ‖matrixToTokenMatrix (attentionScores W_Q W_K X - attentionScores W_Q W_K Y)‖ ≤
      (2 * B / Real.sqrt (d : ℝ)) * matrixSpectralNorm W_K * matrixSpectralNorm W_Q *
        ‖X - Y‖ := by
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsub_mat : tokenMatrixToMatrix (X - Y) =
      tokenMatrixToMatrix X - tokenMatrixToMatrix Y := by ext i j; rfl
  have hsplit : attentionScores W_Q W_K X - attentionScores W_Q W_K Y =
      (Real.sqrt (d : ℝ))⁻¹ •
        ((tokenMatrixToMatrix (X - Y) * W_Q) * (tokenMatrixToMatrix X * W_K)ᵀ +
          (tokenMatrixToMatrix Y * W_Q) * (tokenMatrixToMatrix (X - Y) * W_K)ᵀ) := by
    rw [attentionScores_def, attentionScores_def, ← smul_sub, hsub_mat]
    congr 1
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have hlin : matrixToTokenMatrix (attentionScores W_Q W_K X - attentionScores W_Q W_K Y) =
      (Real.sqrt (d : ℝ))⁻¹ •
        (matrixToTokenMatrix ((tokenMatrixToMatrix (X - Y) * W_Q) *
            (tokenMatrixToMatrix X * W_K)ᵀ) +
          matrixToTokenMatrix ((tokenMatrixToMatrix Y * W_Q) *
            (tokenMatrixToMatrix (X - Y) * W_K)ᵀ)) := by ext i j; rw [hsplit]; simp
  rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
  have h1 : ‖matrixToTokenMatrix ((tokenMatrixToMatrix (X - Y) * W_Q) *
        (tokenMatrixToMatrix X * W_K)ᵀ)‖ ≤
      B * matrixSpectralNorm W_K * matrixSpectralNorm W_Q * ‖X - Y‖ := by
    have hq := norm_tokenMatrix_mul_right_le (X - Y) W_Q
    have hk : ‖matrixToTokenMatrix (tokenMatrixToMatrix X * W_K)ᵀ‖ ≤
        matrixSpectralNorm W_K * B := by
      have ht := norm_tokenMatrix_transpose (matrixToTokenMatrix (tokenMatrixToMatrix X * W_K))
      rw [tokenMatrixToMatrix_matrixToTokenMatrix] at ht
      exact ht.trans_le ((norm_tokenMatrix_mul_right_le X W_K).trans
        (mul_le_mul_of_nonneg_left hX (matrixSpectralNorm_nonneg W_K)))
    exact (norm_tokenMatrix_mul_le _ _).trans ((mul_le_mul hq hk (norm_nonneg _)
      (mul_nonneg (matrixSpectralNorm_nonneg W_Q) (norm_nonneg _))).trans_eq (by ring))
  have h2 : ‖matrixToTokenMatrix ((tokenMatrixToMatrix Y * W_Q) *
        (tokenMatrixToMatrix (X - Y) * W_K)ᵀ)‖ ≤
      B * matrixSpectralNorm W_K * matrixSpectralNorm W_Q * ‖X - Y‖ := by
    have hq := (norm_tokenMatrix_mul_right_le Y W_Q).trans
      (mul_le_mul_of_nonneg_left hY (matrixSpectralNorm_nonneg W_Q))
    have hk : ‖matrixToTokenMatrix (tokenMatrixToMatrix (X - Y) * W_K)ᵀ‖ ≤
        matrixSpectralNorm W_K * ‖X - Y‖ := by
      have ht := norm_tokenMatrix_transpose
        (matrixToTokenMatrix (tokenMatrixToMatrix (X - Y) * W_K))
      rw [tokenMatrixToMatrix_matrixToTokenMatrix] at ht
      exact ht.trans_le (norm_tokenMatrix_mul_right_le (X - Y) W_K)
    exact (norm_tokenMatrix_mul_le _ _).trans ((mul_le_mul hq hk (norm_nonneg _)
      (mul_nonneg (matrixSpectralNorm_nonneg W_Q) hB)).trans_eq (by ring))
  have hsum : ‖matrixToTokenMatrix ((tokenMatrixToMatrix (X - Y) * W_Q) *
        (tokenMatrixToMatrix X * W_K)ᵀ) +
      matrixToTokenMatrix ((tokenMatrixToMatrix Y * W_Q) *
        (tokenMatrixToMatrix (X - Y) * W_K)ᵀ)‖ ≤
      2 * B * matrixSpectralNorm W_K * matrixSpectralNorm W_Q * ‖X - Y‖ :=
    (norm_add_le _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)).trans_eq (by ring)

private lemma norm_attentionWeights_sub_mul_V_le {N d d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) (W_V : Matrix (Fin d) (Fin d_V) ℝ)
    {B : ℝ} (hB : 0 ≤ B) {X Y : TokenMatrix N d} (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    ‖matrixToTokenMatrix ((attentionWeights W_Q W_K X - attentionWeights W_Q W_K Y) *
        (tokenMatrixToMatrix Y * W_V))‖ ≤
      ((B ^ 2 / Real.sqrt (d : ℝ)) * matrixSpectralNorm W_K * matrixSpectralNorm W_Q) *
        (matrixSpectralNorm W_V * ‖X - Y‖) := by
  have hPX_PY : ‖matrixToTokenMatrix (attentionWeights W_Q W_K X - attentionWeights W_Q W_K Y)‖ ≤
      (B / Real.sqrt (d : ℝ)) * matrixSpectralNorm W_K * matrixSpectralNorm W_Q * ‖X - Y‖ :=
    ((norm_attentionWeights_sub_le W_Q W_K X Y).trans
      (mul_le_mul_of_nonneg_left (norm_attentionScores_sub_le hd W_Q W_K hB hX hY)
        (by norm_num))).trans_eq (by ring)
  have hVY_norm : ‖matrixToTokenMatrix (tokenMatrixToMatrix Y * W_V)‖ ≤
      matrixSpectralNorm W_V * B :=
    (norm_tokenMatrix_mul_right_le Y W_V).trans
      (mul_le_mul_of_nonneg_left hY (matrixSpectralNorm_nonneg W_V))
  exact (norm_tokenMatrix_mul_le _ _).trans ((mul_le_mul hPX_PY hVY_norm (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hB (Real.sqrt_nonneg _))
      (matrixSpectralNorm_nonneg W_K)) (matrixSpectralNorm_nonneg W_Q))
        (norm_nonneg _))).trans_eq (by ring))

private lemma dist_singleHeadAttention_closedBall_le {N d d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) (W_V : Matrix (Fin d) (Fin d_V) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (X Y : TokenMatrix N d)
    (hX : X ∈ closedBall (0 : TokenMatrix N d) B)
    (hY : Y ∈ closedBall (0 : TokenMatrix N d) B) :
    dist (singleHeadAttention W_Q W_K W_V X) (singleHeadAttention W_Q W_K W_V Y) ≤
      matrixSpectralNorm W_V *
        (1 + (3 / 2 : ℝ) * (B ^ 2 / Real.sqrt (d : ℝ)) *
          matrixSpectralNorm W_K * matrixSpectralNorm W_Q) * dist X Y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Subsingleton.elim X Y]
  rw [mem_closedBall_zero_iff] at hX hY
  rw [dist_eq_norm, dist_eq_norm, singleHeadAttention_def, singleHeadAttention_def]
  let s := (B ^ 2 / Real.sqrt (d : ℝ)) * matrixSpectralNorm W_K * matrixSpectralNorm W_Q
  let PX := attentionWeights W_Q W_K X
  let PY := attentionWeights W_Q W_K Y
  let P₀ := attentionWeights W_Q W_K (0 : TokenMatrix N d)
  let VX := tokenMatrixToMatrix X * W_V
  let VY := tokenMatrixToMatrix Y * W_V
  have hs0_mat : attentionScores W_Q W_K (0 : TokenMatrix N d) = 0 := by
    ext i j; have h0 : tokenMatrixToMatrix (0 : TokenMatrix N d) = 0 := rfl
    simp [attentionScores_def, h0]
  have hP₀_eq : P₀ = Matrix.of (fun _ _ : Fin N ↦ (N : ℝ)⁻¹) := by
    ext i j; have hs0_row : attentionScores W_Q W_K (0 : TokenMatrix N d) i = fun _ ↦ 0 := by
      rw [hs0_mat]; rfl
    dsimp [P₀]; rw [attentionWeights_def]; simp [hs0_row]
  have hsplit : matrixToTokenMatrix (PX * VX) - matrixToTokenMatrix (PY * VY) =
      matrixToTokenMatrix (P₀ * (VX - VY)) +
        matrixToTokenMatrix ((PX - P₀) * (VX - VY)) +
        matrixToTokenMatrix ((PX - PY) * VY) := by
    ext i j
    have hmat : PX * VX - PY * VY = P₀ * (VX - VY) + (PX - P₀) * (VX - VY) + (PX - PY) * VY := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
    simpa using congrFun (congrFun hmat i) j
  have hV_diff_norm : ‖matrixToTokenMatrix (VX - VY)‖ ≤ matrixSpectralNorm W_V * ‖X - Y‖ := by
    have hVX_sub : VX - VY = tokenMatrixToMatrix (X - Y) * W_V := by
      dsimp [VX, VY]; rw [← Matrix.sub_mul]; rfl
    rw [hVX_sub]; exact norm_tokenMatrix_mul_right_le (X - Y) W_V
  have ht1 : ‖matrixToTokenMatrix (P₀ * (VX - VY))‖ ≤ matrixSpectralNorm W_V * ‖X - Y‖ := by
    have h0 : VX - VY = tokenMatrixToMatrix (matrixToTokenMatrix (VX - VY)) := rfl
    rw [hP₀_eq, h0]; exact (norm_uniformMatrix_mul_le _).trans hV_diff_norm
  have hPX_P₀ : ‖matrixToTokenMatrix (PX - P₀)‖ ≤ (1 / 2 : ℝ) * s := by
    have hsX := norm_attentionWeights_sub_le W_Q W_K X 0
    rw [hs0_mat, sub_zero] at hsX
    have hsc : ‖matrixToTokenMatrix (attentionScores W_Q W_K X)‖ ≤ s :=
      (norm_attentionScores_le hd W_Q W_K X).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg X) hX 2)
              (Real.sqrt_nonneg _))
            (matrixSpectralNorm_nonneg W_K))
          (matrixSpectralNorm_nonneg W_Q))
    exact hsX.trans (mul_le_mul_of_nonneg_left hsc (by norm_num))
  have hs_nn : 0 ≤ s := mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg B) (Real.sqrt_nonneg _))
    (matrixSpectralNorm_nonneg W_K)) (matrixSpectralNorm_nonneg W_Q)
  have ht2 : ‖matrixToTokenMatrix ((PX - P₀) * (VX - VY))‖ ≤
      ((1 / 2 : ℝ) * s) * (matrixSpectralNorm W_V * ‖X - Y‖) :=
    (norm_tokenMatrix_mul_le _ _).trans
      (mul_le_mul hPX_P₀ hV_diff_norm (norm_nonneg _) (mul_nonneg (by norm_num) hs_nn))
  have ht3 : ‖matrixToTokenMatrix ((PX - PY) * VY)‖ ≤ s * (matrixSpectralNorm W_V * ‖X - Y‖) :=
    norm_attentionWeights_sub_mul_V_le hd W_Q W_K W_V hB hX hY
  rw [hsplit]
  have htri := (norm_add_le (matrixToTokenMatrix (P₀ * (VX - VY)) +
      matrixToTokenMatrix ((PX - P₀) * (VX - VY))) (matrixToTokenMatrix ((PX - PY) * VY))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans ((show _ ≤ matrixSpectralNorm W_V * (1 + (3 / 2 : ℝ) * s) * ‖X - Y‖ by
    linarith).trans_eq ?_)
  dsimp [s]; ring

/-- `singleHeadAttention W_Q W_K W_V` is Lipschitz on every closed Frobenius ball (`0 < d`). -/
theorem isLipschitzOn_closedBall_singleHeadAttention {N d d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) (W_V : Matrix (Fin d) (Fin d_V) ℝ) (B : ℝ) :
    IsLipschitzOn (closedBall (0 : TokenMatrix N d) B) (singleHeadAttention W_Q W_K W_V) := by
  by_cases hB : 0 ≤ B
  · rw [isLipschitzOn_iff_exists_real]
    exact ⟨_, mul_nonneg (matrixSpectralNorm_nonneg W_V)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (sq_nonneg B) (Real.sqrt_nonneg _))) (matrixSpectralNorm_nonneg W_K))
        (matrixSpectralNorm_nonneg W_Q))),
      fun X hX Y hY ↦ dist_singleHeadAttention_closedBall_le hd W_Q W_K W_V hB X Y hX hY⟩
  · rw [closedBall_eq_empty.mpr (not_le.mp hB)]; exact ⟨0, fun _ hx ↦ False.elim hx⟩

/-- **Local Frobenius-ball LUB Lipschitz bound for `singleHeadAttention` (sequence-length
independent)** (`\label{attention}`). -/
theorem lubLip_singleHeadAttention_closedBall_le {N d d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) (W_V : Matrix (Fin d) (Fin d_V) ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    lubLip (closedBall (0 : TokenMatrix N d) B) (singleHeadAttention W_Q W_K W_V) ≤
      matrixSpectralNorm W_V *
        (1 + (3 / 2 : ℝ) * (B ^ 2 / Real.sqrt (d : ℝ)) *
          matrixSpectralNorm W_K * matrixSpectralNorm W_Q) :=
  lubLip_le_of_forall
    (mul_nonneg (matrixSpectralNorm_nonneg W_V)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (sq_nonneg B) (Real.sqrt_nonneg _))) (matrixSpectralNorm_nonneg W_K))
        (matrixSpectralNorm_nonneg W_Q))))
    fun X hX Y hY ↦ dist_singleHeadAttention_closedBall_le hd W_Q W_K W_V hB X Y hX hY

/-- **Row-stochastic `√N` Frobenius-ball Lipschitz bound for `singleHeadAttention`**. -/
theorem lubLip_singleHeadAttention_closedBall_le_sqrt {N d d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ) (W_V : Matrix (Fin d) (Fin d_V) ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    lubLip (closedBall (0 : TokenMatrix N d) B) (singleHeadAttention W_Q W_K W_V) ≤
      matrixSpectralNorm W_V *
        (Real.sqrt (N : ℝ) + (B ^ 2 / Real.sqrt (d : ℝ)) *
          matrixSpectralNorm W_K * matrixSpectralNorm W_Q) := by
  let s := (B ^ 2 / Real.sqrt (d : ℝ)) * matrixSpectralNorm W_K * matrixSpectralNorm W_Q
  have hs_nn : 0 ≤ s := mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg B) (Real.sqrt_nonneg _))
    (matrixSpectralNorm_nonneg W_K)) (matrixSpectralNorm_nonneg W_Q)
  refine lubLip_le_of_forall
    (mul_nonneg (matrixSpectralNorm_nonneg W_V) (add_nonneg (Real.sqrt_nonneg _) hs_nn))
    fun X hX Y hY ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Subsingleton.elim X Y]
  rw [mem_closedBall_zero_iff] at hX hY
  rw [dist_eq_norm, dist_eq_norm, singleHeadAttention_def, singleHeadAttention_def]
  let PX := attentionWeights W_Q W_K X
  let PY := attentionWeights W_Q W_K Y
  let VX := tokenMatrixToMatrix X * W_V
  let VY := tokenMatrixToMatrix Y * W_V
  have hsplit : matrixToTokenMatrix (PX * VX) - matrixToTokenMatrix (PY * VY) =
      matrixToTokenMatrix (PX * (VX - VY)) + matrixToTokenMatrix ((PX - PY) * VY) := by
    ext i j
    have hm : PX * VX - PY * VY = PX * (VX - VY) + (PX - PY) * VY := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    simpa using congrFun (congrFun hm i) j
  have ht1 : ‖matrixToTokenMatrix (PX * (VX - VY))‖ ≤
      Real.sqrt (N : ℝ) * (matrixSpectralNorm W_V * ‖X - Y‖) := by
    have hp_nn : ∀ i j, 0 ≤ PX i j := fun i j ↦ by
      dsimp [PX]; rw [attentionWeights_def]; exact softmaxVec_nonneg _ _
    have hp_sum : ∀ i, ∑ j : Fin N, PX i j = 1 := fun i ↦ by
      dsimp [PX]; rw [attentionWeights_def]; simpa using sum_softmaxVec hN _
    have hstep := norm_rowStochastic_mul_le_sqrt hp_nn hp_sum (matrixToTokenMatrix (VX - VY))
    rw [tokenMatrixToMatrix_matrixToTokenMatrix] at hstep
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have hVX_sub : VX - VY = tokenMatrixToMatrix (X - Y) * W_V := by
      dsimp [VX, VY]; rw [← Matrix.sub_mul]; rfl
    rw [hVX_sub]; exact norm_tokenMatrix_mul_right_le (X - Y) W_V
  have ht2 : ‖matrixToTokenMatrix ((PX - PY) * VY)‖ ≤ s * (matrixSpectralNorm W_V * ‖X - Y‖) :=
    norm_attentionWeights_sub_mul_V_le hd W_Q W_K W_V hB hX hY
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

/-- **Counterexample to Appendix A.2.1 line 2167 (`‖P Z‖_F ≤ ‖Z‖_F`)**:
for $N = 2, d = 1$, there exist $W^Q, W^K$ and $X, Z \in \mathbb{R}^{2 \times 1}$ such that
$P = \mathrm{attentionWeights}(W^Q, W^K, X)$ is row-stochastic yet $\|P Z\|_F > \|Z\|_F$. -/
theorem counterexample_row_stochastic_frob_le :
    ∃ (W_Q W_K : Matrix (Fin 1) (Fin 1) ℝ) (X Z : TokenMatrix 2 1),
      (∀ i j, 0 ≤ attentionWeights W_Q W_K X i j) ∧
      (∀ i, ∑ j : Fin 2, attentionWeights W_Q W_K X i j = 1) ∧
      ‖Z‖ < ‖matrixToTokenMatrix (attentionWeights W_Q W_K X * tokenMatrixToMatrix Z)‖ := by
  let W2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let X : TokenMatrix 2 1 :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (0 : ℝ) else 1
  refine ⟨W2, W2, X, X,
    fun i j ↦ by rw [attentionWeights_def]; exact softmaxVec_nonneg _ _,
    fun i ↦ by rw [attentionWeights_def]; simp [sum_softmaxVec (by decide : 0 < 2)], ?_⟩
  have hX_sq : ‖X‖ ^ 2 = 1 := by
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num [X]
  have hs0 : attentionScores W2 W2 X 0 = fun _ ↦ 0 := by
    ext j; fin_cases j <;> simp [attentionScores_def, W2, X, Matrix.mul_apply]
  have hs1 : attentionScores W2 W2 X 1 = fun j ↦ if j = 0 then (0 : ℝ) else 4 := by
    ext j; fin_cases j <;> simp [attentionScores_def, W2, X, Matrix.mul_apply]; norm_num
  let Y := matrixToTokenMatrix (attentionWeights W2 W2 X * tokenMatrixToMatrix X)
  have hY0 : Y.ofLp 0 0 = 1 / 2 := by
    simp [Y, attentionWeights_def, hs0, softmaxVec_apply, Fin.sum_univ_two, X, Matrix.mul_apply]
    norm_num
  have hY1 : Y.ofLp 1 0 = Real.exp 4 / (1 + Real.exp 4) := by
    simp [Y, attentionWeights_def, hs1, softmaxVec_apply, Fin.sum_univ_two, X, Matrix.mul_apply]
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp4 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    have he4 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hY1_ge : 16 / 17 ≤ Y.ofLp 1 0 := by rw [hY1, le_div_iff₀ (by positivity)]; linarith
  have hY_sq : 1 < ‖Y‖ ^ 2 := by
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hY0]
    nlinarith [sq_nonneg (Y.ofLp 1 0 - 16 / 17)]
  nlinarith [norm_nonneg X, norm_nonneg Y]

/-- **Global non-Lipschitzness of `singleHeadAttention`** (`\label{attention}`, line 2157):
on `TokenMatrix 2 1` with unit scalar projections, `singleHeadAttention 1 1 1` is not globally
Lipschitz on `univ`. -/
theorem not_isLipschitzOn_univ_singleHeadAttention :
    ¬ IsLipschitzOn (univ : Set (TokenMatrix 2 1))
      (singleHeadAttention (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [isLipschitzOn_iff_exists_real]; rintro ⟨L, hL_nn, hL⟩
  let W1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  let mkTok : ℝ → ℝ → TokenMatrix 2 1 := fun a b ↦
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then a else b
  let t : ℝ := max 2 (L + 8)
  have ht2 : (2 : ℝ) ≤ t := le_max_left _ _
  have htL : L + 8 ≤ t := le_max_right _ _
  have ht_pos : 0 < t := by linarith
  let X := mkTok 0 t
  let Y := mkTok t⁻¹ t
  have hdist_XY : dist Y X = t⁻¹ := by
    rw [dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr ht_pos.le)).mp ?_
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [X, Y, mkTok]
  have hsX0 : attentionScores W1 W1 X 0 = fun _ ↦ 0 := by
    ext j; fin_cases j <;> simp [attentionScores_def, W1, X, mkTok, Matrix.mul_apply]
  have hSAX0 : (singleHeadAttention W1 W1 W1 X).ofLp 0 0 = t / 2 := by
    rw [singleHeadAttention_def]
    simp [attentionWeights_def, hsX0, softmaxVec_apply, Fin.sum_univ_two, W1, X, mkTok,
      Matrix.mul_apply]; ring
  have hsY0 : attentionScores W1 W1 Y 0 = fun j ↦ if j = 0 then t⁻¹ * t⁻¹ else 1 := by
    ext j; fin_cases j
    · simp [attentionScores_def, W1, Y, mkTok, Matrix.mul_apply]
    · simp [attentionScores_def, W1, Y, mkTok, Matrix.mul_apply, inv_mul_cancel₀ ht_pos.ne']
  have hp1_ge : 7 / 11 ≤ softmaxVec (attentionScores W1 W1 Y 0) 1 := by
    rw [hsY0, softmaxVec_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
    have ht_inv : t⁻¹ ≤ 1 / 2 := by linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) ht2]
    have hsum_le : t⁻¹ * t⁻¹ + 3 / 4 ≤ 1 := by nlinarith [inv_nonneg.mpr ht_pos.le]
    have hexp34 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
    have hexp_cmp : Real.exp (t⁻¹ * t⁻¹) * (7 / 4) ≤ Real.exp 1 :=
      (mul_le_mul_of_nonneg_left hexp34 (Real.exp_pos _).le).trans
        ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr hsum_le))
    rw [le_div_iff₀ (by positivity)]; linarith
  have hSAY0 : (7 / 11 : ℝ) * t ≤ (singleHeadAttention W1 W1 W1 Y).ofLp 0 0 := by
    rw [singleHeadAttention_def]
    simp only [matrixToTokenMatrix_ofLp_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, W1, Matrix.one_apply_eq, mul_one, attentionWeights_def,
      Matrix.of_apply, tokenMatrixToMatrix_apply, Y, mkTok, ↓reduceIte, one_ne_zero]
    have hp0_nn := mul_nonneg (softmaxVec_nonneg (attentionScores W1 W1 Y 0) 0)
      (inv_nonneg.mpr ht_pos.le)
    nlinarith
  have hcoord_le : (3 / 22 : ℝ) * t ≤
      dist (singleHeadAttention W1 W1 W1 Y) (singleHeadAttention W1 W1 W1 X) := by
    set SY := singleHeadAttention W1 W1 W1 Y
    set SX := singleHeadAttention W1 W1 W1 X
    rw [dist_eq_norm]
    refine (show (3 / 22 : ℝ) * t ≤ SY.ofLp 0 0 - SX.ofLp 0 0 by linarith).trans
      ((le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_))
    rw [sq_abs, tokenMatrix_norm_sq_entries, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hlip_bd := hL Y (mem_univ Y) X (mem_univ X)
  rw [hdist_XY] at hlip_bd
  have hmul_le : (3 / 22 : ℝ) * t ^ 2 ≤ L := by
    have := mul_le_mul_of_nonneg_right (hcoord_le.trans hlip_bd) ht_pos.le
    have hcan : L * t⁻¹ * t = L := by field_simp [ht_pos.ne']
    nlinarith
  nlinarith [hL_nn]

/-- Single-head Frobenius-ball Lipschitz factor `‖W^V‖₂ (1 + (3 / 2) (B² / √d) ‖W^K‖₂ ‖W^Q‖₂)`. -/
def headClosedBallBound (d : ℕ) {d_K d_V : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (W_V : Matrix (Fin d) (Fin d_V) ℝ) (B : ℝ) : ℝ :=
  matrixSpectralNorm W_V *
    (1 + (3 / 2 : ℝ) * (B ^ 2 / Real.sqrt (d : ℝ)) *
      matrixSpectralNorm W_K * matrixSpectralNorm W_Q)

private def concatHeads {N K d_V : ℕ} (U : Fin K → TokenMatrix N d_V) :
    Matrix (Fin N) (Fin (K * d_V)) ℝ :=
  Matrix.of fun i idx ↦ (U (finProdFinEquiv.symm idx).1).ofLp i (finProdFinEquiv.symm idx).2

private lemma norm_sq_concatHeads {N K d_V : ℕ} (U : Fin K → TokenMatrix N d_V) :
    ‖matrixToTokenMatrix (concatHeads U)‖ ^ 2 = ∑ h : Fin K, ‖U h‖ ^ 2 := by
  rw [tokenMatrix_norm_sq_entries]
  have hrow : ∀ i : Fin N,
      ∑ idx : Fin (K * d_V), ((matrixToTokenMatrix (concatHeads U)).ofLp i idx) ^ 2 =
        ∑ h : Fin K, ∑ j : Fin d_V, ((U h).ofLp i j) ^ 2 := fun i ↦ by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [matrixToTokenMatrix_ofLp_apply, concatHeads, Matrix.of_apply,
      Equiv.symm_apply_apply]
    exact Fintype.sum_prod_type _
  simp_rw [hrow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ ↦ (tokenMatrix_norm_sq_entries (U h)).symm

private lemma dist_multiHeadAttention_closedBall_le {N d K d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (X Y : TokenMatrix N d) (hX : X ∈ closedBall (0 : TokenMatrix N d) B)
    (hY : Y ∈ closedBall (0 : TokenMatrix N d) B) :
    dist (multiHeadAttention W_Q W_K W_V W_O X) (multiHeadAttention W_Q W_K W_V W_O Y) ≤
      matrixSpectralNorm W_O *
        Real.sqrt (∑ h : Fin K, (headClosedBallBound d (W_Q h) (W_K h) (W_V h) B) ^ 2) *
        dist X Y := by
  rw [dist_eq_norm, dist_eq_norm, multiHeadAttention_def, multiHeadAttention_def]
  let diffHeads : Fin K → TokenMatrix N d_V := fun h ↦
    singleHeadAttention (W_Q h) (W_K h) (W_V h) X -
      singleHeadAttention (W_Q h) (W_K h) (W_V h) Y
  have hsub : matrixToTokenMatrix (concatHeads (fun h ↦
        singleHeadAttention (W_Q h) (W_K h) (W_V h) X) * W_O) -
      matrixToTokenMatrix (concatHeads (fun h ↦
        singleHeadAttention (W_Q h) (W_K h) (W_V h) Y) * W_O) =
      matrixToTokenMatrix (tokenMatrixToMatrix (matrixToTokenMatrix (concatHeads diffHeads)) *
        W_O) := by
    have hc : concatHeads (fun h ↦ singleHeadAttention (W_Q h) (W_K h) (W_V h) X) -
        concatHeads (fun h ↦ singleHeadAttention (W_Q h) (W_K h) (W_V h) Y) =
        concatHeads diffHeads := by ext i idx; rfl
    ext i j; rw [tokenMatrixToMatrix_matrixToTokenMatrix, ← hc, Matrix.sub_mul]; rfl
  change ‖matrixToTokenMatrix (concatHeads (fun h ↦
        singleHeadAttention (W_Q h) (W_K h) (W_V h) X) * W_O) -
      matrixToTokenMatrix (concatHeads (fun h ↦
        singleHeadAttention (W_Q h) (W_K h) (W_V h) Y) * W_O)‖ ≤ _
  rw [hsub]; refine (norm_tokenMatrix_mul_right_le _ W_O).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (matrixSpectralNorm_nonneg W_O)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_concatHeads, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun h _ ↦ sq_nonneg _), Finset.sum_mul]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have hh := dist_singleHeadAttention_closedBall_le hd (W_Q h) (W_K h) (W_V h) hB X Y hX hY
  rw [dist_eq_norm, dist_eq_norm] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (mul_pow _ _ 2)

/-- `multiHeadAttention W_Q W_K W_V W_O` is Lipschitz on every closed Frobenius ball (`0 < d`). -/
theorem isLipschitzOn_closedBall_multiHeadAttention {N d K d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) (B : ℝ) :
    IsLipschitzOn (closedBall (0 : TokenMatrix N d) B)
      (multiHeadAttention W_Q W_K W_V W_O) := by
  by_cases hB : 0 ≤ B
  · rw [isLipschitzOn_iff_exists_real]
    exact ⟨_, mul_nonneg (matrixSpectralNorm_nonneg W_O) (Real.sqrt_nonneg _),
      fun X hX Y hY ↦ dist_multiHeadAttention_closedBall_le hd W_Q W_K W_V W_O hB X Y hX hY⟩
  · rw [closedBall_eq_empty.mpr (not_le.mp hB)]; exact ⟨0, fun _ hx ↦ False.elim hx⟩

/-- **Example 4 (`\label{eq5}`) Frobenius-ball LUB Lipschitz bound for `multiHeadAttention`**. -/
theorem lubLip_multiHeadAttention_closedBall_le {N d K d_K d_V : ℕ} (hd : 0 < d)
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) {B : ℝ} (hB : 0 ≤ B) :
    lubLip (closedBall (0 : TokenMatrix N d) B) (multiHeadAttention W_Q W_K W_V W_O) ≤
      matrixSpectralNorm W_O *
        Real.sqrt (∑ h : Fin K, (headClosedBallBound d (W_Q h) (W_K h) (W_V h) B) ^ 2) :=
  lubLip_le_of_forall (mul_nonneg (matrixSpectralNorm_nonneg W_O) (Real.sqrt_nonneg _))
    fun X hX Y hY ↦ dist_multiHeadAttention_closedBall_le hd W_Q W_K W_V W_O hB X Y hX hY

/-- **Counterexample to Example 4 (`\label{eq5}`, line 944) omitting `‖W^O‖₂`**. -/
theorem counterexample_ex4_missing_output_projection_norm :
    let W_Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let W_K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let W_V : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let W_O : Matrix (Fin (1 * 1)) (Fin 1) ℝ := (2 : ℝ) • 1
    matrixSpectralNorm (W_V 0) *
        (1 + (1 ^ 2 / Real.sqrt (1 : ℝ)) *
          matrixSpectralNorm (W_K 0) * matrixSpectralNorm (W_Q 0)) = 1 ∧
      lubLip (closedBall (0 : TokenMatrix 1 1) 1) (multiHeadAttention W_Q W_K W_V W_O) = 2 := by
  intro W_Q W_K W_V W_O
  have hWV_norm : matrixSpectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [← lubLip_univ_linearBlock]
    have hid : linearBlock (1 : Matrix (Fin 1) (Fin 1) ℝ) = id := by
      ext x i; fin_cases i; simp [linearBlock_def]
    rw [hid]; refine le_antisymm (lubLip_id_le_one _) ?_
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    have he : 0 < dist e 0 := by
      rw [dist_zero_right]
      have hsq : ‖e‖ ^ 2 = 1 := by simp [euclideanSpace_norm_sq, e]
      nlinarith [norm_nonneg e]
    exact le_lubLip_of_mul_dist_le ⟨1, LipschitzWith.id.lipschitzOnWith⟩
      (mem_univ e) (mem_univ 0) he (by simp)
  have hWQ_norm : matrixSpectralNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    rw [← norm_linearBlockCLM]
    have h0 : linearBlockCLM (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      ext x i; simp [linearBlock_def]
    simp [h0]
  have hformula : matrixSpectralNorm (W_V 0) *
      (1 + (1 ^ 2 / Real.sqrt (1 : ℝ)) *
        matrixSpectralNorm (W_K 0) * matrixSpectralNorm (W_Q 0)) = 1 := by
    dsimp [W_Q, W_K, W_V]; rw [hWV_norm, hWQ_norm]; norm_num
  have hMSA_eq : ∀ X : TokenMatrix 1 1, multiHeadAttention W_Q W_K W_V W_O X = (2 : ℝ) • X := by
    intro X; ext i j; fin_cases i; fin_cases j; rw [multiHeadAttention_def]
    simp [singleHeadAttention_def, attentionWeights_def, softmaxVec_apply, W_V, W_O,
      Matrix.mul_apply, Subsingleton.elim (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 0]
  have hlub : lubLip (closedBall (0 : TokenMatrix 1 1) 1)
      (multiHeadAttention W_Q W_K W_V W_O) = 2 := by
    refine le_antisymm (lubLip_le_of_forall zero_le_two fun X _ Y _ ↦ ?_) ?_
    · rw [hMSA_eq X, hMSA_eq Y, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg zero_le_two]
    · let E₁ : TokenMatrix 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
      have hE₁_sq : ‖E₁‖ ^ 2 = 1 := by
        rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_one]; norm_num [E₁]
      have hE₁_norm : ‖E₁‖ = 1 := by nlinarith [norm_nonneg E₁]
      have hE₁_mem : E₁ ∈ closedBall (0 : TokenMatrix 1 1) 1 := by
        rw [mem_closedBall_zero_iff, hE₁_norm]
      have hdist_pos : 0 < dist E₁ 0 := by rw [dist_zero_right, hE₁_norm]; exact zero_lt_one
      exact le_lubLip_of_mul_dist_le
        (isLipschitzOn_closedBall_multiHeadAttention zero_lt_one W_Q W_K W_V W_O 1)
        hE₁_mem (by simp) hdist_pos
        (by rw [hMSA_eq E₁, hMSA_eq 0, smul_zero, dist_zero_right, dist_zero_right, norm_smul,
          Real.norm_of_nonneg zero_le_two])
  exact ⟨hformula, hlub⟩

end SelfAttention

end Papers.arxiv_2604_24037
