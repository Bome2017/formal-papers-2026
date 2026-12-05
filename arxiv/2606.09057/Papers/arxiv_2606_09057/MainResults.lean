module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "Weighted Hardy Inequality in
   $l_2$", arXiv:2606.09057, https://arxiv.org/abs/2606.09057. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09057.LowerBound
public import Papers.arxiv_2606_09057.UpperBound

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Main Theorems and Corollaries for the Finite Weighted Discrete $l_2$ Hardy Inequality

This module collects the main theorems and corollaries of Ivan Gadjev's paper *Weighted Hardy
Inequality in $l_2$*:

* the unweighted ($\epsilon = 0$) almost-extremal lower bound and $d_n$ estimate
  (Section 1, Theorem `\ref{th2}` at lines 144–162 and Eq. `\eqref{lb}` at line 170),
* the main weighted theorem (Section 1, Theorem `\ref{th2}` at lines 223–251, Eqs.
  `\eqref{S221}`, `\eqref{S20}`, `\eqref{S21}`, `\eqref{S6}`, `\eqref{S7}`), and
* the asymptotic rate of convergence as $n \to \infty$ (Section 1, Corollary `\ref{cor4}` at
  lines 260–271).

## Main declarations

* `Papers.arxiv_2606_09057.unweighted_almost_extremal_and_lower_bound`:
  unweighted ($\epsilon = 0$) specialization giving
  $\sum_{k=1}^n (\frac{1}{k}\sum_{j=1}^k a_j)^2 \ge \frac{4}{1 + 4\alpha^2}\sum_{k=1}^n a_k^2$ and
  $d_n > 4 - 16\pi^2 / \ln^2(n+1)$.
* `Papers.arxiv_2606_09057.weighted_hardy_inequality_main`:
  main theorem establishing the two-sided bounds on $d(n, \epsilon)$ and the reverse inequality for
  the almost-extremal sequence $a_k = \int_k^{k+1} h_\epsilon(x)\,dx$.
* `Papers.arxiv_2606_09057.weighted_hardy_const_asymptotic`:
  Corollary `\ref{cor4}` establishing
  $\frac{4}{(1-\epsilon)^2} - \frac{c_1}{\ln^2 n} \le d(n, \epsilon) \le
   \frac{4}{(1-\epsilon)^2} - \frac{c_2}{\ln^2 n}$ for all $n \ge 2$.
* `Papers.arxiv_2606_09057.tendsto_weightedHardyConst`:
  convergence $d(n, \epsilon) \to \frac{4}{(1 - \epsilon)^2}$ as $n \to \infty$.

## Source correspondence

* `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`):
  - Section 1, Theorem `\ref{th2}` (lines 144–162) & Eq. `\eqref{lb}` (line 170):
    `unweighted_almost_extremal_and_lower_bound`.
  - Section 1, Theorem `\ref{th2}` (lines 223–251, Eqs. `\eqref{S221}`–`\eqref{S7}`):
    `weighted_hardy_inequality_main`.
  - Section 1, Corollary `\ref{cor4}` (lines 260–271):
    `weighted_hardy_const_asymptotic`, `tendsto_weightedHardyConst`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_09057

/-- Unweighted ($\epsilon = 0$) specialization (Section 1, Theorem `\ref{th2}` at lines 144–162
and Eq. `\eqref{lb}` at line 170): for $n \ge 1$, letting $\alpha$ be the unique root of
$\tan(\alpha \ln(n + 1)) + 2\alpha = 0$ in $(\pi/(2\ln(n+1)), \pi/\ln(n+1))$ and
$a_k = \int_k^{k+1} x^{-1/2}(2\alpha \cos(\alpha \ln x) + \sin(\alpha \ln x))\,dx$, we have
$$ \sum_{k=1}^n \left(\frac{1}{k}\sum_{j=1}^k a_j\right)^2 \ge
   \frac{4}{1 + 4\alpha^2}\sum_{k=1}^n a_k^2 $$
and
$$ d_n \ge \frac{4}{1 + 4\alpha^2} \ge 4 - 16\alpha^2 > 4 - \frac{16\pi^2}{\ln^2(n+1)}. $$ -/
theorem unweighted_almost_extremal_and_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    let α := extremalFreq n 0
    let a := extremalSeq 0 α
    IsExtremalFreq n 0 α ∧
      (4 / (1 + 4 * α ^ 2) * ∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2) ∧
      4 - 16 * Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 < finiteHardyConst n := by
  dsimp only
  set α := extremalFreq n 0
  have hspec := extremalFreq_spec hn le_rfl zero_lt_one
  have hrev := almost_extremal_lower_bound hn le_rfl zero_lt_one
  have hge := weightedHardyConst_ge hn le_rfl zero_lt_one
  have hmem := extremalFreq_mem_Ioo hn le_rfl zero_lt_one
  have hα_pos : 0 < α := extremalFreq_pos hn le_rfl zero_lt_one
  have hL : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  have hrew_lhs : ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, extremalSeq 0 α j) / (k : ℝ)) ^ 2 =
      weightedHardyLhs n 0 (extremalSeq 0 α) := by
    simp [weightedHardyLhs_def]
  have hrew_rhs : ∑ k ∈ Finset.Icc 1 n, (extremalSeq 0 α k) ^ 2 =
      weightedHardyRhs n 0 (extremalSeq 0 α) := by
    simp [weightedHardyRhs_def]
  have hrew_c : 4 / (1 + 4 * α ^ 2) = 4 / ((1 - 0) ^ 2 + 4 * α ^ 2) := by ring
  refine ⟨hspec, ?_, ?_⟩
  · rw [hrew_lhs, hrew_rhs, hrew_c]
    exact hrev
  · rw [finiteHardyConst_def]
    have h1 : 4 - 16 * α ^ 2 ≤ 4 / ((1 - 0) ^ 2 + 4 * α ^ 2) := by
      have hden : 0 < 1 + 4 * α ^ 2 := by positivity
      have hsimp : (1 - (0 : ℝ)) ^ 2 + 4 * α ^ 2 = 1 + 4 * α ^ 2 := by ring
      rw [hsimp, le_div_iff₀ hden]
      nlinarith [sq_nonneg α]
    have hα_sq_lt : α ^ 2 < Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 := by
      have hlt := hmem.2
      have hsq : α ^ 2 < (Real.pi / Real.log ((n : ℝ) + 1)) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos hα_pos, abs_of_pos (by positivity)]
          exact hlt)
      rwa [div_pow] at hsq
    have h2 : 4 - 16 * Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 < 4 - 16 * α ^ 2 := by
      have hmul : 16 * α ^ 2 < 16 * Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 := by
        calc 16 * α ^ 2 < 16 * (Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2) := by linarith
          _ = 16 * Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 := by ring
      linarith
    linarith

/-- Main Theorem (`\ref{th2}`, Section 1, lines 223–251): for every $n \ge 1$ and
$0 \le \epsilon < 1$:
1. The weighted discrete $l_2$ Hardy inequality `\eqref{S221}` holds with constant $d(n, \epsilon)$:
   $\sum_{k=1}^n \left(\frac{1}{k}\sum_{j=1}^k a_j\right)^2 k^\epsilon \le
   d(n, \epsilon) \sum_{k=1}^n a_k^2 k^\epsilon$ for all $a : \mathbb{N} \to \mathbb{R}$.
2. The sharp constant $d(n, \epsilon)$ satisfies `\eqref{S20}`:
   $$ \frac{4}{(1 - \epsilon)^2 + 4\alpha^2} \le d(n, \epsilon) \le
      \frac{4}{(1 - \epsilon)^2} -
      \frac{4\sqrt{2}}{(1 - \epsilon)^2(8 + (1 - \epsilon)^2)} \frac{1}{\ln^2(n + 1)}, $$
   where $\alpha$ is the unique solution of
   $\tan(\alpha \ln(n + 1)) + \frac{2\alpha}{1 - \epsilon} = 0$
   in $(\pi / (2\ln(n+1)), \pi / \ln(n+1))$.
3. The sequence $a_k = \int_k^{k+1} h_\epsilon(x)\,dx$ (`\eqref{S21}`, `\eqref{S6}`) is
   almost extremal (`\eqref{S7}`):
   $\sum_{k=1}^n \left(\frac{1}{k}\sum_{j=1}^k a_j\right)^2 k^\epsilon \ge
   \frac{4}{(1 - \epsilon)^2 + 4\alpha^2} \sum_{k=1}^n a_k^2 k^\epsilon$. -/
theorem weighted_hardy_inequality_main {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    let α := extremalFreq n ε
    let a := extremalSeq ε α
    IsWeightedHardyConst n ε (weightedHardyConst n ε) ∧
      IsExtremalFreq n ε α ∧
      4 / ((1 - ε) ^ 2 + 4 * α ^ 2) ≤ weightedHardyConst n ε ∧
      weightedHardyConst n ε ≤
        4 / (1 - ε) ^ 2 -
          4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) *
            (1 / (Real.log ((n : ℝ) + 1)) ^ 2) ∧
      4 / ((1 - ε) ^ 2 + 4 * α ^ 2) * weightedHardyRhs n ε a ≤ weightedHardyLhs n ε a :=
  ⟨isWeightedHardyConst_weightedHardyConst n hε1.le,
    extremalFreq_spec hn hε0 hε1,
    weightedHardyConst_ge hn hε0 hε1,
    weightedHardyConst_le hn hε0 hε1,
    almost_extremal_lower_bound hn hε0 hε1⟩

/-- Corollary `\ref{cor4}` (Section 1, lines 260–271): for every $0 \le \epsilon < 1$, there exist
constants $c_1 = c_1(\epsilon) > 0$ and $c_2 = c_2(\epsilon) > 0$ such that for all $n \ge 2$,
$$ \frac{4}{(1 - \epsilon)^2} - \frac{c_1}{\ln^2 n} \le d(n, \epsilon) \le
   \frac{4}{(1 - \epsilon)^2} - \frac{c_2}{\ln^2 n}. $$ -/
theorem weighted_hardy_const_asymptotic {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 2 ≤ n →
      4 / (1 - ε) ^ 2 - c₁ / (Real.log (n : ℝ)) ^ 2 ≤ weightedHardyConst n ε ∧
        weightedHardyConst n ε ≤ 4 / (1 - ε) ^ 2 - c₂ / (Real.log (n : ℝ)) ^ 2 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c₁ : ℝ := 16 * Real.pi ^ 2 / (1 - ε) ^ 4
  set c₀ : ℝ := 4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2))
  set c₂ : ℝ := c₀ * (Real.log 2 / Real.log 3) ^ 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn2 ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  have hlognp1_gt : Real.log (n : ℝ) < Real.log ((n : ℝ) + 1) :=
    Real.log_lt_log hn_pos (by linarith)
  have hlognp1_pos : 0 < Real.log ((n : ℝ) + 1) := lt_trans hlogn_pos hlognp1_gt
  have hlog_sq_lt : (Real.log (n : ℝ)) ^ 2 < (Real.log ((n : ℝ) + 1)) ^ 2 :=
    sq_lt_sq.mpr (by
      rw [abs_of_pos hlogn_pos, abs_of_pos hlognp1_pos]
      exact hlognp1_gt)
  refine ⟨?_, ?_⟩
  · have hge := weightedHardyConst_ge hn1 hε0 hε1
    set α := extremalFreq n ε
    have hα_pos : 0 < α := extremalFreq_pos hn1 hε0 hε1
    have hα_lt : α < Real.pi / Real.log ((n : ℝ) + 1) :=
      (extremalFreq_mem_Ioo hn1 hε0 hε1).2
    have hα_sq : α ^ 2 < Real.pi ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 := by
      have h1 : α ^ 2 < (Real.pi / Real.log ((n : ℝ) + 1)) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos hα_pos, abs_of_pos (by positivity)]
          exact hα_lt)
      rwa [div_pow] at h1
    have hstep1 : 4 / (1 - ε) ^ 2 * (1 - 4 * α ^ 2 / (1 - ε) ^ 2) ≤
        4 / ((1 - ε) ^ 2 + 4 * α ^ 2) := by
      have h1ε2 : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1ε
      have hden : 0 < (1 - ε) ^ 2 + 4 * α ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1ε2 hden]
      have hnonneg : 0 ≤ 16 * α ^ 4 / (1 - ε) ^ 2 := by positivity
      calc 4 * (1 - 4 * α ^ 2 / (1 - ε) ^ 2) * ((1 - ε) ^ 2 + 4 * α ^ 2)
          = 4 * ((1 - ε) ^ 2 - 16 * α ^ 4 / (1 - ε) ^ 2) := by
            field_simp [h1ε2.ne']; ring
        _ ≤ 4 * (1 - ε) ^ 2 := by linarith
    have hstep2 : 4 / (1 - ε) ^ 2 - c₁ / (Real.log ((n : ℝ) + 1)) ^ 2 ≤
        4 / (1 - ε) ^ 2 * (1 - 4 * α ^ 2 / (1 - ε) ^ 2) := by
      have h1ε2_ne : (1 - ε) ^ 2 ≠ 0 := (sq_pos_of_pos h1ε).ne'
      have h1ε4_ne : (1 - ε) ^ 4 ≠ 0 := (pow_pos h1ε 4).ne'
      have hlog_ne : (Real.log ((n : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      have halg : 4 / (1 - ε) ^ 2 * (1 - 4 * α ^ 2 / (1 - ε) ^ 2) =
          4 / (1 - ε) ^ 2 - 16 * α ^ 2 / (1 - ε) ^ 4 := by
        field_simp [h1ε2_ne, h1ε4_ne]; ring
      rw [halg]
      have hmul : 16 * α ^ 2 / (1 - ε) ^ 4 ≤ c₁ / (Real.log ((n : ℝ) + 1)) ^ 2 := by
        dsimp [c₁]
        rw [div_le_div_iff₀ (pow_pos h1ε 4) (by positivity)]
        have h1 : 16 * α ^ 2 * (Real.log ((n : ℝ) + 1)) ^ 2 ≤ 16 * Real.pi ^ 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < (Real.log ((n : ℝ) + 1)) ^ 2)).mp hα_sq
          linarith
        rw [div_mul_cancel₀ _ h1ε4_ne]
        exact h1
      linarith
    have hstep3 : c₁ / (Real.log ((n : ℝ) + 1)) ^ 2 ≤ c₁ / (Real.log (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left hc₁.le (sq_pos_of_pos hlogn_pos) hlog_sq_lt.le
    linarith
  · have hle := weightedHardyConst_le hn1 hε0 hε1
    have hratio : Real.log 2 / Real.log 3 ≤ Real.log (n : ℝ) / Real.log ((n : ℝ) + 1) := by
      have h_concave : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ Real.log 3 - Real.log 2 := by
        have h1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
          rw [← Real.log_div (by positivity) hn_pos.ne']
          congr 1; field_simp [hn_pos.ne']
        have h2 : Real.log 3 - Real.log 2 = Real.log (1 + 1 / (2 : ℝ)) := by
          rw [← Real.log_div (by norm_num) (by norm_num)]
          congr 1; norm_num
        rw [h1, h2]
        exact Real.log_le_log (by positivity)
          (add_le_add_right (one_div_le_one_div_of_le (by norm_num) hn_ge2) 1)
      rw [div_le_div_iff₀ hlog3 hlognp1_pos]
      nlinarith
    have hratio_sq : (Real.log 2 / Real.log 3) ^ 2 ≤
        (Real.log (n : ℝ)) ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2 := by
      have h1 : (Real.log 2 / Real.log 3) ^ 2 ≤ (Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
          exact hratio)
      rw [div_pow (Real.log (n : ℝ))] at h1
      exact h1
    have hsub_le : c₂ / (Real.log (n : ℝ)) ^ 2 ≤ c₀ / (Real.log ((n : ℝ) + 1)) ^ 2 := by
      dsimp [c₂]
      have h1 : c₀ * (Real.log 2 / Real.log 3) ^ 2 ≤
          c₀ * ((Real.log (n : ℝ)) ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hratio_sq hc₀.le
      rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
      have hlogn_ne : (Real.log (n : ℝ)) ^ 2 ≠ 0 := by positivity
      calc c₀ * (Real.log 2 / Real.log 3) ^ 2
          ≤ c₀ * ((Real.log (n : ℝ)) ^ 2 / (Real.log ((n : ℝ) + 1)) ^ 2) := h1
        _ = c₀ / (Real.log ((n : ℝ) + 1)) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hlogn_ne]
    have hrew : 4 / (1 - ε) ^ 2 -
          4 * Real.sqrt 2 / ((1 - ε) ^ 2 * (8 + (1 - ε) ^ 2)) *
            (1 / (Real.log ((n : ℝ) + 1)) ^ 2) =
        4 / (1 - ε) ^ 2 - c₀ / (Real.log ((n : ℝ) + 1)) ^ 2 := by
      dsimp [c₀]; ring
    linarith

/-- Convergence $d(n, \epsilon) \to \frac{4}{(1 - \epsilon)^2}$ as $n \to \infty$
(Corollary `\ref{cor4}`). -/
theorem tendsto_weightedHardyConst {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ weightedHardyConst n ε) atTop (nhds (4 / (1 - ε) ^ 2)) := by
  obtain ⟨c₁, _, c₂, _, hbounds⟩ := weighted_hardy_const_asymptotic hε0 hε1
  have hlog_tendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_tendsto : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
    Tendsto.atTop_mul_atTop₀ hlog_tendsto hlog_tendsto |>.congr fun n ↦ (sq _).symm
  have hlow : Tendsto (fun n : ℕ ↦ 4 / (1 - ε) ^ 2 - c₁ / (Real.log (n : ℝ)) ^ 2) atTop
      (nhds (4 / (1 - ε) ^ 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog2_tendsto)
  have hhigh : Tendsto (fun n : ℕ ↦ 4 / (1 - ε) ^ 2 - c₂ / (Real.log (n : ℝ)) ^ 2) atTop
      (nhds (4 / (1 - ε) ^ 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog2_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (hbounds n hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (hbounds n hn).2

end Papers.arxiv_2606_09057
