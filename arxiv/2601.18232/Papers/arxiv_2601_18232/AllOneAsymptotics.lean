module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2601_18232.Asymptotics
public import Papers.arxiv_2601_18232.DoubleCover

import PaperLib.Combinatorics.Enumerative.CentralBinomialAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2601_18232.AllOneExact
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# All-One Matrix Double-Cover Asymptotics for arXiv:2601.18232

This module formalizes Appendix G of Zhou and Vontobel (`arXiv:2601.18232v1`), establishing the
general cycle-index asymptotic expansion $\Psi_n(a, b, m) \sim (n!)^2 b^n e^{a/b - m} n^{m - 1} /
\Gamma(m) \cdot (1 + O(n^{-1}))$ for all $a, b \in \mathbb{R}$ with $b \ne 0$ and
$m \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$ (Appendix G Lemma 1), the specialized half-integer
asymptotics and $1 + O(k^{-1})$ relative error bounds for $b_k$ and $c_k$, the relative error bound
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) / (n!)^4 = b_n (1 + O(n^{-4}))$
(Appendix G Lemma 2), and the ratio equivalence
$Z(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) / Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}
(\mathbf{1}_n)) \sim \sqrt{\pi n / e}$ for Corollary 2 (`cor:double:cover:allone`), using only
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.genChoose_one_half_eq_centralBinomHalf`:
  `genChoose (1 / 2) r = Real.centralBinomHalf r`.
* `Papers.arxiv_2601_18232.PsiFun_half_div_sq_factorial_isEquivalent`:
  asymptotic equivalence $\Psi_n(a, 1, 1/2) / (n!)^2 \sim e^{a - 1/2} / \sqrt{\pi n}$.
* `Papers.arxiv_2601_18232.PsiFun_div_sq_factorial_relError_isBigO`,
  `Papers.arxiv_2601_18232.PsiFun_div_sq_factorial_asymp`,
  `Papers.arxiv_2601_18232.PsiFun_div_sq_factorial_isEquivalent`:
  full general Appendix G Lemma 1 for $a, b \in \mathbb{R}$, $b \ne 0$,
  $m \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$.
* `Papers.arxiv_2601_18232.bSeq_isEquivalent`, `Papers.arxiv_2601_18232.bSeq_relError_isBigO`,
  `Papers.arxiv_2601_18232.cSeq_isEquivalent`, `Papers.arxiv_2601_18232.cSeq_relError_isBigO`,
  `Papers.arxiv_2601_18232.cSeq_bdd`: Appendix G Lemma 1 specializations and uniform bound.
* `Papers.arxiv_2601_18232.allOneZB2SumSq`,
  `Papers.arxiv_2601_18232.allOneZB2SumSq_div_isBigO`: Appendix G Lemma 2.
* `Papers.arxiv_2601_18232.allOne_ratio_isEquivalent_of_sum`,
  `Papers.arxiv_2601_18232.cor_double_cover_allone`:
  asymptotic equivalence for Corollary 2 (`cor:double:cover:allone`).
-/

namespace Papers.arxiv_2601_18232

public section

open Filter Topology
open scoped BigOperators

/-! ### Section 1: Half-Integer Generalized Binomial and Cycle-Index Asymptotics -/

/-- The generalized rising-factorial binomial coefficient at $m = 1/2$ equals the normalized
central binomial coefficient $\binom{2r}{r} / 4^r$. -/
theorem genChoose_one_half_eq_centralBinomHalf (r : ℕ) :
    genChoose (1 / 2 : ℝ) r = Real.centralBinomHalf r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := genChoose_succ (1 / 2 : ℝ) r
    have h2 := Real.centralBinomHalf_succ r
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr1
    rw [h1, ih, h2]
    field_simp [hr1]
    ring

/-- Partial sum $\sum_{j=0}^{n-1} x^j / j!$ of the real exponential series. -/
private noncomputable def expPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma factorial_mul_factorial_le_add (k n : ℕ) :
    k.factorial * n.factorial ≤ (k + n).factorial := by
  have hpos : 1 ≤ (k + n).choose k := Nat.choose_pos (Nat.le_add_right k n)
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k n)
  rw [Nat.add_sub_cancel_left] at hmul
  calc k.factorial * n.factorial
      = 1 * (k.factorial * n.factorial) := (one_mul _).symm
    _ ≤ (k + n).choose k * (k.factorial * n.factorial) := Nat.mul_le_mul_right _ hpos
    _ = (k + n).factorial := by linarith

private lemma abs_expPartial_sub_exp_le (x : ℝ) (n : ℕ) :
    |expPartial x n - Real.exp x| ≤ |x| ^ n / (n.factorial : ℝ) * Real.exp |x| := by
  have hsum : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) :=
    hasSum_exp_real x
  have hsplit := hsum.summable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq] at hsplit
  have hdiff : expPartial x n - Real.exp x =
      -(∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ)) := by
    dsimp [expPartial]
    linarith
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable (fun k : ℕ => ‖x ^ (k + n) / ((k + n).factorial : ℝ)‖) := by
    have hbase : Summable (fun j : ℕ => |x| ^ j / (j.factorial : ℝ)) :=
      (hasSum_exp_real |x|).summable
    have hshift : Summable (fun k : ℕ => |x| ^ (k + n) / ((k + n).factorial : ℝ)) :=
      (summable_nat_add_iff n).mpr hbase
    refine hshift.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + n).factorial : ℝ))]
  have hle1 : |∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ)| ≤
      ∑' k : ℕ, |x| ^ (k + n) / ((k + n).factorial : ℝ) := by
    have h1 := norm_tsum_le_tsum_norm hnorm_sum
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq (tsum_congr fun k => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + n).factorial : ℝ))]
  have hdom : Summable (fun k : ℕ => (|x| ^ n / (n.factorial : ℝ)) *
      (|x| ^ k / (k.factorial : ℝ))) :=
    (hasSum_exp_real |x|).summable.mul_left _
  have hle2 : ∑' k : ℕ, |x| ^ (k + n) / ((k + n).factorial : ℝ) ≤
      ∑' k : ℕ, (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) := by
    refine ((summable_nat_add_iff n).mpr (hasSum_exp_real |x|).summable).tsum_le_tsum
      (fun k => ?_) hdom
    have hfac : (k.factorial : ℝ) * (n.factorial : ℝ) ≤ ((k + n).factorial : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le_add k n
    have hpos1 : (0 : ℝ) < (k.factorial : ℝ) * (n.factorial : ℝ) := by positivity
    rw [pow_add, mul_comm (|x| ^ k) (|x| ^ n), div_mul_div_comm, mul_comm (n.factorial : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) hpos1 hfac
  calc |∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ)|
      ≤ ∑' k : ℕ, |x| ^ (k + n) / ((k + n).factorial : ℝ) := hle1
    _ ≤ ∑' k : ℕ, (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) := hle2
    _ = (|x| ^ n / (n.factorial : ℝ)) * Real.exp |x| := by
        rw [tsum_mul_left, (hasSum_exp_real |x|).tsum_eq]

private lemma sum_mul_pow_div_factorial_le (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range q, (j : ℝ) * (|x| ^ j / (j.factorial : ℝ)) ≤ |x| * Real.exp |x| := by
  obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [hq', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hrew : ∑ k ∈ Finset.range q',
      ((k + 1 : ℕ) : ℝ) * (|x| ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      |x| * ∑ k ∈ Finset.range q', |x| ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.factorial_succ, pow_succ']; push_cast
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (abs_nonneg x) q') (abs_nonneg x)

private lemma sum_Ico_pow_div_factorial_le (x : ℝ) {q n : ℕ} (hqn : q ≤ n + 1) :
    ∑ j ∈ Finset.Ico q (n + 1), |x| ^ j / (j.factorial : ℝ) ≤
      (|x| ^ q / (q.factorial : ℝ)) * Real.exp |x| := by
  have hpart := Finset.sum_range_add_sum_Ico (fun j => |x| ^ j / (j.factorial : ℝ)) hqn
  have hexp : expPartial |x| (n + 1) ≤ Real.exp |x| :=
    Real.sum_le_exp_of_nonneg (abs_nonneg x) (n + 1)
  have hsub : ∑ j ∈ Finset.Ico q (n + 1), |x| ^ j / (j.factorial : ℝ) ≤
      |Real.exp |x| - expPartial |x| q| := by
    have h1 : (∑ j ∈ Finset.range q, |x| ^ j / (j.factorial : ℝ)) +
        (∑ j ∈ Finset.Ico q (n + 1), |x| ^ j / (j.factorial : ℝ)) ≤ Real.exp |x| := by
      rw [hpart]; exact hexp
    exact (by rw [expPartial]; linarith :
      ∑ j ∈ Finset.Ico q (n + 1), |x| ^ j / (j.factorial : ℝ) ≤
        Real.exp |x| - expPartial |x| q).trans (le_abs_self _)
  have habs := abs_expPartial_sub_exp_le |x| q
  rw [abs_abs, abs_sub_comm] at habs
  exact hsub.trans habs

private lemma PsiFun_half_div_sq_factorial_eq (n : ℕ) (a : ℝ) :
    PsiFun n a 1 (1 / 2) / (n.factorial : ℝ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        ((a - 1 / 2) ^ j / (j.factorial : ℝ)) * Real.centralBinomHalf (n - j) := by
  rw [PsiFun_div_sq_factorial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_one, one_pow, one_mul, genChoose_one_half_eq_centralBinomHalf]

/-- Uniform exponential upper bound on $|\Psi_n(a, 1, 1/2) / (n!)^2|$ for all $n$. -/
private lemma abs_PsiFun_half_div_sq_factorial_le (n : ℕ) (a : ℝ) :
    |PsiFun n a 1 (1 / 2) / (n.factorial : ℝ) ^ 2| ≤ Real.exp |a - 1 / 2| := by
  rw [PsiFun_half_div_sq_factorial_eq]
  set x := a - 1 / 2
  calc |∑ j ∈ Finset.range (n + 1), (x ^ j / (j.factorial : ℝ)) * Real.centralBinomHalf (n - j)|
      ≤ ∑ j ∈ Finset.range (n + 1),
          |(x ^ j / (j.factorial : ℝ)) * Real.centralBinomHalf (n - j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (n + 1),
          (|x| ^ j / (j.factorial : ℝ)) * Real.centralBinomHalf (n - j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_div, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ)),
          Real.abs_centralBinomHalf]
    _ ≤ ∑ j ∈ Finset.range (n + 1), |x| ^ j / (j.factorial : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_of_le_one_right (by positivity) (Real.centralBinomHalf_le_one (n - j))
    _ ≤ Real.exp |x| := Real.sum_le_exp_of_nonneg (abs_nonneg x) (n + 1)

/-- Positivity of $\Psi_n(1, 1, 1/2)$ for all $n \in \mathbb{N}$. -/
theorem PsiFun_one_half_pos (n : ℕ) : 0 < PsiFun n 1 1 (1 / 2) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
  have hdiv_pos : 0 < PsiFun n 1 1 (1 / 2) / (n.factorial : ℝ) ^ 2 := by
    rw [PsiFun_half_div_sq_factorial_eq]
    refine Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    have hcb : 0 < Real.centralBinomHalf (n - j) := Real.centralBinomHalf_pos (n - j)
    positivity
  exact (div_pos_iff_of_pos_right hfac_pos).mp hdiv_pos

/-- Nonnegativity of $\Psi_n(0, 1, 1/2)$ for all $n \in \mathbb{N}$. -/
theorem PsiFun_zero_half_nonneg (n : ℕ) : 0 ≤ PsiFun n 0 1 (1 / 2) := by
  rw [PsiFun_def, cycleIndex_def]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => ?_))
  refine Finset.prod_nonneg fun k _ => pow_nonneg ?_ _
  split_ifs
  · exact le_rfl
  · positivity

private lemma centralBinomHalf_mul_sqrt_pi_sub_le {n j : ℕ} (hn : 2 ≤ n) (hj : j < n / 2) :
    |Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n) - 1| ≤
      2 * ((j : ℝ) + 1) / (n : ℝ) := by
  set m := n - j
  have hm1 : 1 ≤ m := by omega
  have h2mn : n ≤ 2 * m := by omega
  have hjn : j ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set w := Nat.centralBinomNorm m
  set s := Real.sqrt ((n : ℝ) / (m : ℝ))
  have hprod : Real.centralBinomHalf m * Real.sqrt (Real.pi * n) = w * s := by
    dsimp only [w, s]
    rw [Nat.centralBinomNorm_def, Real.centralBinomHalf_def,
      Real.sqrt_mul hpi_pos.le (n : ℝ), Real.sqrt_mul hpi_pos.le (m : ℝ),
      Real.sqrt_div hn_pos.le]
    have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hsqrt_m_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    field_simp [hsqrt_pi_ne, hsqrt_m_ne]
  have hw_lt : w < 1 := Nat.centralBinomNorm_lt_one hm1
  have hw_gt : Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2)) < w :=
    Nat.sqrt_div_lt_centralBinomNorm hm1
  set u := Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2))
  have hu_sq : u ^ 2 = (m : ℝ) / ((m : ℝ) + 1 / 2) := Real.sq_sqrt (by positivity)
  have hu_diff : 1 - u ≤ 1 / (2 * (m : ℝ)) := by
    have h1u : (1 : ℝ) ≤ 1 + u := by linarith [Real.sqrt_nonneg ((m : ℝ) / ((m : ℝ) + 1 / 2))]
    have hmul : (1 - u) * (1 + u) = 1 / (2 * (m : ℝ) + 1) := by
      rw [show (1 - u) * (1 + u) = 1 - u ^ 2 by ring, hu_sq]
      field_simp
      ring
    calc 1 - u ≤ (1 - u) * (1 + u) := le_mul_of_one_le_right (by linarith [hw_lt, hw_gt]) h1u
      _ = 1 / (2 * (m : ℝ) + 1) := hmul
      _ ≤ 1 / (2 * (m : ℝ)) := by
          gcongr
          linarith
  have hw_abs : |w - 1| ≤ 1 / (n : ℝ) := by
    have h2m_real : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2mn
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hw_lt)]
    calc 1 - w ≤ 1 - u := by linarith
      _ ≤ 1 / (2 * (m : ℝ)) := hu_diff
      _ ≤ 1 / (n : ℝ) := by gcongr
  have hs_ge : 1 ≤ s := by
    refine Real.one_le_sqrt.mpr ?_
    rw [one_le_div hm_pos]
    exact_mod_cast (by omega : m ≤ n)
  have hs_le : s ≤ 2 := by
    have h2m_real : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2mn
    have hle4 : (n : ℝ) / (m : ℝ) ≤ 2 ^ 2 := by
      rw [div_le_iff₀ hm_pos]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle4⟩
  have hs_abs : |s - 1| ≤ 2 * (j : ℝ) / (n : ℝ) := by
    have h2m_real : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2mn
    rw [abs_of_nonneg (sub_nonneg.mpr hs_ge)]
    have h1s : (1 : ℝ) ≤ s + 1 := by linarith
    have hm_cast : (m : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
    have hmul : (s - 1) * (s + 1) = (j : ℝ) / (m : ℝ) := by
      rw [show (s - 1) * (s + 1) = s ^ 2 - 1 by ring, Real.sq_sqrt (by positivity), hm_cast]
      have hmj : (n : ℝ) - (j : ℝ) ≠ 0 := hm_cast ▸ hm_pos.ne'
      field_simp [hmj]
      ring
    calc s - 1 ≤ (s - 1) * (s + 1) := le_mul_of_one_le_right (sub_nonneg.mpr hs_ge) h1s
      _ = (j : ℝ) / (m : ℝ) := hmul
      _ = 2 * (j : ℝ) / (2 * (m : ℝ)) := by ring
      _ ≤ 2 * (j : ℝ) / (n : ℝ) := by gcongr
  rw [hprod]
  calc |w * s - 1|
      = |(w - 1) * s + (s - 1)| := by ring_nf
    _ ≤ |(w - 1) * s| + |s - 1| := abs_add_le _ _
    _ = |w - 1| * |s| + |s - 1| := by rw [abs_mul]
    _ = |w - 1| * s + |s - 1| := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (1 / (n : ℝ)) * 2 + 2 * (j : ℝ) / (n : ℝ) :=
        add_le_add (mul_le_mul hw_abs hs_le (Real.sqrt_nonneg _) (by positivity)) hs_abs
    _ = 2 * ((j : ℝ) + 1) / (n : ℝ) := by ring

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

/-- Limit form of the half-integer $\Psi_n(a, 1, 1/2)$ asymptotic:
$\sqrt{\pi n} \cdot \Psi_n(a, 1, 1/2) / (n!)^2 \to e^{a - 1/2}$ as $n \to \infty$. -/
theorem tendsto_sqrt_pi_mul_PsiFun_half (a : ℝ) :
    Tendsto (fun n : ℕ =>
        (PsiFun n a 1 (1 / 2) / (n.factorial : ℝ) ^ 2) * Real.sqrt (Real.pi * n))
      atTop (𝓝 (Real.exp (a - 1 / 2))) := by
  set x := a - 1 / 2
  have hbound : ∀ n : ℕ, 2 ≤ n →
      |(PsiFun n a 1 (1 / 2) / (n.factorial : ℝ) ^ 2) * Real.sqrt (Real.pi * n) - Real.exp x| ≤
        (2 * (|x| + 1) * Real.exp |x|) / (n : ℝ) +
          Real.exp |x| * (|x| ^ (n / 2) / ((n / 2).factorial : ℝ)) +
          (4 * |x| * Real.exp |x|) * (|x| ^ (n / 2 - 1) / ((n / 2 - 1).factorial : ℝ)) := by
    intro n hn
    set q := n / 2
    have hq1 : 1 ≤ q := by omega
    have hqn : q ≤ n + 1 := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [PsiFun_half_div_sq_factorial_eq]
    have hsplit : (∑ j ∈ Finset.range (n + 1),
          ((x ^ j / (j.factorial : ℝ)) * Real.centralBinomHalf (n - j))) *
          Real.sqrt (Real.pi * n) - Real.exp x =
        (∑ j ∈ Finset.range q, (x ^ j / (j.factorial : ℝ)) *
            (Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n) - 1)) +
        (expPartial x q - Real.exp x) +
        (∑ j ∈ Finset.Ico q (n + 1), (x ^ j / (j.factorial : ℝ)) *
            (Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n))) := by
      rw [Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ hqn]
      simp only [expPartial, mul_sub, mul_one, Finset.sum_sub_distrib, mul_assoc]
      ring
    rw [hsplit]
    have hT1 : |∑ j ∈ Finset.range q, (x ^ j / (j.factorial : ℝ)) *
          (Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n) - 1)| ≤
        (2 * (|x| + 1) * Real.exp |x|) / (n : ℝ) := by
      calc _ ≤ ∑ j ∈ Finset.range q, |(x ^ j / (j.factorial : ℝ)) *
              (Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n) - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range q, (|x| ^ j / (j.factorial : ℝ)) * (2 * ((j : ℝ) + 1) / (n : ℝ)) :=
            Finset.sum_le_sum fun j hj => by
              rw [abs_mul, abs_div, abs_pow,
                abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ))]
              exact mul_le_mul_of_nonneg_left
                (centralBinomHalf_mul_sqrt_pi_sub_le hn (Finset.mem_range.mp hj)) (by positivity)
        _ = (2 / (n : ℝ)) * ((∑ j ∈ Finset.range q, (j : ℝ) * (|x| ^ j / (j.factorial : ℝ))) +
              (∑ j ∈ Finset.range q, |x| ^ j / (j.factorial : ℝ))) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (2 / (n : ℝ)) * (|x| * Real.exp |x| + Real.exp |x|) := by
            gcongr
            · exact sum_mul_pow_div_factorial_le x hq1
            · exact Real.sum_le_exp_of_nonneg (abs_nonneg x) q
        _ = (2 * (|x| + 1) * Real.exp |x|) / (n : ℝ) := by ring
    have hT2 : |expPartial x q - Real.exp x| ≤ Real.exp |x| * (|x| ^ q / (q.factorial : ℝ)) := by
      simpa [mul_comm] using abs_expPartial_sub_exp_le x q
    have hT3 : |∑ j ∈ Finset.Ico q (n + 1), (x ^ j / (j.factorial : ℝ)) *
          (Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n))| ≤
        (4 * |x| * Real.exp |x|) * (|x| ^ (q - 1) / ((q - 1).factorial : ℝ)) := by
      have hsqrt_le : Real.sqrt (Real.pi * n) ≤ 4 * (q : ℝ) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hn3q : (n : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * q)
        have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        exact Real.sqrt_le_iff.mpr ⟨by positivity,
          by nlinarith [mul_le_mul_of_nonneg_left hn3q Real.pi_pos.le]⟩
      have hq_fac : (q : ℝ) * (|x| ^ q / (q.factorial : ℝ)) =
          |x| * (|x| ^ (q - 1) / ((q - 1).factorial : ℝ)) := by
        obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        rw [hq', Nat.succ_sub_one, Nat.factorial_succ, pow_succ']; push_cast
        have hq'0 : ((q' : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      calc _ ≤ ∑ j ∈ Finset.Ico q (n + 1), |(x ^ j / (j.factorial : ℝ)) *
              (Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico q (n + 1), (|x| ^ j / (j.factorial : ℝ)) * (4 * (q : ℝ)) :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_div, abs_pow,
                abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ)),
                abs_mul, Real.abs_centralBinomHalf, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hcb : Real.centralBinomHalf (n - j) * Real.sqrt (Real.pi * n) ≤ 4 * (q : ℝ) :=
                (mul_le_of_le_one_left (Real.sqrt_nonneg _)
                  (Real.centralBinomHalf_le_one (n - j))).trans hsqrt_le
              exact mul_le_mul_of_nonneg_left hcb (by positivity)
        _ = (4 * (q : ℝ)) * ∑ j ∈ Finset.Ico q (n + 1), |x| ^ j / (j.factorial : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (4 * (q : ℝ)) * ((|x| ^ q / (q.factorial : ℝ)) * Real.exp |x|) :=
            mul_le_mul_of_nonneg_left (sum_Ico_pow_div_factorial_le x hqn) (by positivity)
        _ = (4 * |x| * Real.exp |x|) * (|x| ^ (q - 1) / ((q - 1).factorial : ℝ)) := by
            rw [show (4 * (q : ℝ)) * ((|x| ^ q / (q.factorial : ℝ)) * Real.exp |x|) =
              (4 * Real.exp |x|) * ((q : ℝ) * (|x| ^ q / (q.factorial : ℝ))) by ring, hq_fac]; ring
    exact (abs_add_three_le _ _ _).trans (by linarith)
  have hpow_fac : Tendsto (fun m : ℕ => |x| ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (hasSum_exp_real |x|).summable.tendsto_atTop_zero
  have hL1 : Tendsto (fun n : ℕ => (2 * (|x| + 1) * Real.exp |x|) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun n : ℕ => Real.exp |x| * (|x| ^ (n / 2) / ((n / 2).factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hpow_fac.comp (tendsto_atTop_atTop.mpr fun b =>
      ⟨2 * b, fun n hn => by omega⟩)).const_mul (Real.exp |x|)
  have hL3 : Tendsto (fun n : ℕ =>
      (4 * |x| * Real.exp |x|) * (|x| ^ (n / 2 - 1) / ((n / 2 - 1).factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hpow_fac.comp (tendsto_atTop_atTop.mpr fun b =>
      ⟨2 * (b + 1), fun n hn => by omega⟩)).const_mul (4 * |x| * Real.exp |x|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (eventually_ge_atTop 2 |>.mono hbound) (by simpa using (hL1.add hL2).add hL3)

/-- Asymptotic equivalence for $\Psi_n(a, 1, 1/2) / (n!)^2$:
$\Psi_n(a, 1, 1/2) / (n!)^2 \sim e^{a - 1/2} / \sqrt{\pi n}$ as $n \to \infty$. -/
theorem PsiFun_half_div_sq_factorial_isEquivalent (a : ℝ) :
    Asymptotics.IsEquivalent atTop
      (fun n => PsiFun n a 1 (1 / 2) / (n.factorial : ℝ) ^ 2)
      (fun n => Real.exp (a - 1 / 2) / Real.sqrt (Real.pi * n)) := by
  have hne : ∀ᶠ n : ℕ in atTop, Real.exp (a - 1 / 2) / Real.sqrt (Real.pi * n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hlim := (tendsto_sqrt_pi_mul_PsiFun_half a).div_const (Real.exp (a - 1 / 2))
  rw [div_self (Real.exp_pos _).ne'] at hlim
  refine hlim.congr fun n => ?_
  dsimp only [Pi.div_apply]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

/-! ### Section 2: Appendix G Lemma 1 — Sequences $b_k$ and $c_k$ -/

/-- Asymptotic equivalence $b_k = (\Psi_k(1, 1, 1/2) / (k!)^2)^2 \sim \frac{e}{\pi k}$
(Appendix G Lemma 1). -/
theorem bSeq_isEquivalent :
    Asymptotics.IsEquivalent atTop
      (fun k => (PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2) ^ 2)
      (fun k => Real.exp 1 / (Real.pi * k)) := by
  have h := (PsiFun_half_div_sq_factorial_isEquivalent 1).pow 2
  refine h.congr_right (Eventually.of_forall fun k => ?_)
  dsimp only [Pi.pow_apply]
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi * (k : ℝ)), ← Real.exp_nat_mul]
  norm_num

/-- Asymptotic equivalence $c_k = \Psi_k(0, 1, 1/2) / (k!)^2 \sim \frac{1}{\sqrt{\pi k e}}$
(Appendix G Lemma 1). -/
theorem cSeq_isEquivalent :
    Asymptotics.IsEquivalent atTop
      (fun k => PsiFun k 0 1 (1 / 2) / (k.factorial : ℝ) ^ 2)
      (fun k => 1 / Real.sqrt (Real.pi * k * Real.exp 1)) := by
  have h := PsiFun_half_div_sq_factorial_isEquivalent 0
  refine h.congr_right (Eventually.of_forall fun k => ?_)
  have hexp : Real.exp (0 - 1 / 2 : ℝ) = 1 / Real.sqrt (Real.exp 1) := by
    have hsq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      have h1 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rw [h1, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsq, zero_sub, Real.exp_neg]
    ring
  have hsqrt : Real.sqrt (Real.pi * (k : ℝ)) * Real.sqrt (Real.exp 1) =
      Real.sqrt (Real.pi * (k : ℝ) * Real.exp 1) :=
    (Real.sqrt_mul (by positivity : 0 ≤ Real.pi * (k : ℝ)) (Real.exp 1)).symm
  change Real.exp (0 - 1 / 2 : ℝ) / Real.sqrt (Real.pi * (k : ℝ)) =
    1 / Real.sqrt (Real.pi * (k : ℝ) * Real.exp 1)
  rw [hexp, ← hsqrt, div_div, mul_comm (Real.sqrt (Real.exp 1))]

/-- Uniform upper bound $c_k = \Psi_k(0, 1, 1/2) / (k!)^2 \le K_c$ for all $k \in \mathbb{N}$
(Appendix G Lemma 1). -/
theorem cSeq_bdd :
    ∃ Kc : ℝ, ∀ k : ℕ, PsiFun k 0 1 (1 / 2) / (k.factorial : ℝ) ^ 2 ≤ Kc := by
  refine ⟨Real.exp (1 / 2), fun k => ?_⟩
  have h := (le_abs_self _).trans (abs_PsiFun_half_div_sq_factorial_le k 0)
  simpa using h

/-! ### Section 2b: Full General Appendix G Lemma 1 and $O(k^{-1})$ Relative Error Bounds -/

private lemma genChoose_eq_Gamma_div {m : ℝ} (hm : ∀ k : ℕ, m ≠ -(k : ℝ)) (r : ℕ) :
    genChoose m r = Real.Gamma (m + r) / (Real.Gamma m * (r.factorial : ℝ)) := by
  have hm_ne : Real.Gamma m ≠ 0 := Real.Gamma_ne_zero hm
  induction r with
  | zero => simp [hm_ne]
  | succ r ih =>
    have hmr_ne : m + (r : ℝ) ≠ 0 := fun h => hm r (by linarith)
    have hG : Real.Gamma (m + ((r + 1 : ℕ) : ℝ)) = (m + (r : ℝ)) * Real.Gamma (m + r) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hmr_ne]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr1
    rw [genChoose_succ, ih, hG, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hm_ne, hr1, hrf]

private noncomputable def gPos (m : ℝ) (r : ℕ) : ℝ :=
  Real.Gamma (m + r) / ((r.factorial : ℝ) * (r : ℝ) ^ (m - 1))

private lemma tendsto_gPos (m : ℝ) : Tendsto (gPos m) atTop (𝓝 1) := by
  have hne : ∀ᶠ r : ℕ in atTop, (r : ℝ) ^ (m - 1) * (r.factorial : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact mul_ne_zero (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < r) _).ne' (by positivity)
  refine ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp
    (Real.isEquivalent_Gamma_natCast_add_one_add (m - 1))).congr fun r => ?_
  dsimp only [Pi.div_apply, gPos]
  rw [show (r : ℝ) + 1 + (m - 1) = m + (r : ℝ) by ring, mul_comm ((r : ℝ) ^ (m - 1))]

private lemma abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have hlo : -1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
  have hpos : 0 < 1 + t := by linarith
  rw [abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos hpos])]
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h2
  have h4 : t + ((1 + t)⁻¹ - 1) = t ^ 2 / (1 + t) := by field_simp [hpos.ne']; ring
  have h5 : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg t]
  linarith

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at h
    linarith
  · rw [abs_of_nonpos hu, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu))]
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    nlinarith [Real.one_le_exp (by linarith : 0 ≤ -u)]

private lemma gPos_sub_one_bound (m : ℝ) :
    ∃ R₀ : ℕ, ∃ C : ℝ, 2 ≤ R₀ ∧ 0 < C ∧
      ∀ r : ℕ, R₀ ≤ r → 0 < m + (r : ℝ) ∧ |gPos m r - 1| ≤ C / (r : ℝ) := by
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt (max (2 * |m - 1|) (|m| + 1))
  let R₀ : ℕ := max 2 R₁
  let Clog : ℝ := 2 * (m - 1) ^ 2 + 5 * |m - 1|
  let C : ℝ := Clog * Real.exp Clog + 1
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left 2 R₁
  have hClog_nn : 0 ≤ Clog := by positivity
  have hmr_pos : ∀ r : ℕ, R₀ ≤ r → 0 < m + (r : ℝ) := fun r hr => by
    have h1 : |m| + 1 < (r : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hR₁)
      (by exact_mod_cast le_trans (le_max_right 2 R₁) hr)
    linarith [neg_abs_le m]
  have h2m_le : ∀ r : ℕ, R₀ ≤ r → 2 * |m - 1| ≤ (r : ℝ) := fun r hr =>
    (le_trans (le_max_left _ _) hR₁.le).trans (by exact_mod_cast le_trans (le_max_right 2 R₁) hr)
  have hg_pos : ∀ r : ℕ, R₀ ≤ r → 0 < gPos m r := fun r hr =>
    div_pos (Real.Gamma_pos_of_pos (hmr_pos r hr))
      (mul_pos (by positivity)
        (Real.rpow_pos_of_pos (by have : 2 ≤ r := le_trans hR₀_ge2 hr; positivity) _))
  have hstep : ∀ r : ℕ, R₀ ≤ r →
      |Real.log (gPos m (r + 1)) - Real.log (gPos m r)| ≤
        Clog * (1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ)) := by
    intro r hr
    have hr2 : 2 ≤ r := le_trans hR₀_ge2 hr
    have hr_pos : (0 : ℝ) < r := by positivity
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hmr := hmr_pos r hr
    set t₁ := (m - 1) / ((r : ℝ) + 1)
    set t₂ := 1 / (r : ℝ)
    have hratio : gPos m (r + 1) / gPos m r = (1 + t₁) / (1 + t₂) ^ (m - 1) := by
      dsimp only [gPos, t₁, t₂]
      have hG : Real.Gamma (m + ((r + 1 : ℕ) : ℝ)) = (m + (r : ℝ)) * Real.Gamma (m + r) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hmr.ne']
      have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hrp : ((r + 1 : ℕ) : ℝ) ^ (m - 1) / (r : ℝ) ^ (m - 1) = (1 + 1 / (r : ℝ)) ^ (m - 1) := by
        rw [← Real.div_rpow (by positivity) hr_pos.le, Nat.cast_add, Nat.cast_one]
        congr 1; field_simp [hr_pos.ne']
      have hG_ne : Real.Gamma (m + r) ≠ 0 := (Real.Gamma_pos_of_pos hmr).ne'
      have hrf_ne : (r.factorial : ℝ) ≠ 0 := by positivity
      have hrp1_ne : ((r + 1 : ℕ) : ℝ) ^ (m - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hrp0_ne : (r : ℝ) ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
      rw [hG, hfac, ← hrp]; field_simp [hG_ne, hrf_ne, hr1_pos.ne', hrp1_ne, hrp0_ne]; ring
    have h1t1_pos : 0 < 1 + t₁ := by
      rw [show 1 + t₁ = (m + (r : ℝ)) / ((r : ℝ) + 1) by
        dsimp only [t₁]; field_simp [hr1_pos.ne']; ring]
      exact div_pos hmr hr1_pos
    have h1t2_pos : 0 < 1 + t₂ := by positivity
    have hlog_eq : Real.log (gPos m (r + 1)) - Real.log (gPos m r) =
        (Real.log (1 + t₁) - t₁) - (m - 1) * (Real.log (1 + t₂) - t₂) + (t₁ - (m - 1) * t₂) := by
      rw [← Real.log_div (hg_pos (r + 1) (by omega)).ne' (hg_pos r hr).ne', hratio,
        Real.log_div h1t1_pos.ne' (Real.rpow_pos_of_pos h1t2_pos _).ne', Real.log_rpow h1t2_pos]
      ring
    have ht1_le : |t₁| ≤ 1 / 2 := by
      dsimp only [t₁]; rw [abs_div, abs_of_pos hr1_pos, div_le_iff₀ hr1_pos]; linarith [h2m_le r hr]
    have ht2_le : |t₂| ≤ 1 / 2 := by
      dsimp only [t₂]; rw [abs_of_pos (by positivity), div_le_iff₀ hr_pos]
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      linarith
    have hb1 : |Real.log (1 + t₁) - t₁| ≤ 2 * (m - 1) ^ 2 / ((r : ℝ) * ((r : ℝ) + 1)) := by
      refine (abs_log_one_add_sub_le ht1_le).trans ?_
      dsimp only [t₁]; rw [div_pow, mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hb2 : |(m - 1) * (Real.log (1 + t₂) - t₂)| ≤
        4 * |m - 1| / ((r : ℝ) * ((r : ℝ) + 1)) := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le ht2_le) (abs_nonneg _)).trans ?_
      dsimp only [t₂]
      rw [show |m - 1| * (2 * (1 / (r : ℝ)) ^ 2) = 2 * |m - 1| / (r : ℝ) ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1r : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have hrr : (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hrr (by positivity : 0 ≤ 2 * |m - 1|)]
    have hb3 : |t₁ - (m - 1) * t₂| = |m - 1| / ((r : ℝ) * ((r : ℝ) + 1)) := by
      rw [show t₁ - (m - 1) * t₂ = -((m - 1) / ((r : ℝ) * ((r : ℝ) + 1))) by
        dsimp only [t₁, t₂]; field_simp [hr_pos.ne', hr1_pos.ne']; ring,
        abs_neg, abs_div, abs_of_pos (mul_pos hr_pos hr1_pos)]
    rw [hlog_eq, show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hr_pos.ne', hr1_pos.ne']; ring]
    have htri : |(Real.log (1 + t₁) - t₁) - (m - 1) * (Real.log (1 + t₂) - t₂) +
          (t₁ - (m - 1) * t₂)| ≤
        |Real.log (1 + t₁) - t₁| + |(m - 1) * (Real.log (1 + t₂) - t₂)| + |t₁ - (m - 1) * t₂| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hCeq : (2 * (m - 1) ^ 2 / ((r : ℝ) * ((r : ℝ) + 1)) +
        4 * |m - 1| / ((r : ℝ) * ((r : ℝ) + 1))) + |m - 1| / ((r : ℝ) * ((r : ℝ) + 1)) =
        Clog * (1 / ((r : ℝ) * ((r : ℝ) + 1))) := by dsimp only [Clog]; ring
    linarith
  refine ⟨R₀, C, hR₀_ge2, by positivity, fun r hr => ⟨hmr_pos r hr, ?_⟩⟩
  have hlog_le : |Real.log (gPos m r)| ≤ Clog / (r : ℝ) := by
    have hfin : ∀ N : ℕ, |Real.log (gPos m (r + N)) - Real.log (gPos m r)| ≤ Clog / (r : ℝ) := by
      intro N
      rw [show Real.log (gPos m (r + N)) - Real.log (gPos m r) = ∑ k ∈ Finset.range N,
        (Real.log (gPos m (r + k + 1)) - Real.log (gPos m (r + k))) by
          simpa [add_assoc] using (Finset.sum_range_sub (fun k => Real.log (gPos m (r +
            k))) N).symm]
      calc _ ≤ ∑ k ∈ Finset.range N, |Real.log (gPos m (r + k + 1)) - Real.log (gPos m (r + k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, Clog * (1 / ((r + k : ℕ) : ℝ) - 1 / ((r + k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k _ => hstep (r + k) (by omega)
        _ = Clog * (1 / (r : ℝ) - 1 / ((r + N : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]; congr 1
            simpa [add_assoc] using Finset.sum_range_sub' (fun k => 1 / ((r + k : ℕ) : ℝ)) N
        _ ≤ Clog / (r : ℝ) := by
            rw [show Clog / (r : ℝ) = Clog * (1 / (r : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_left
              (by linarith [show (0 : ℝ) ≤ 1 / ((r + N : ℕ) : ℝ) by positivity]) hClog_nn
    have hshift : Tendsto (fun N : ℕ => r + N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
    have hlim_log : Tendsto (fun N : ℕ => Real.log (gPos m (r + N))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        ((tendsto_gPos m).comp hshift)
      rw [Real.log_one] at h
      exact h
    exact le_of_tendsto (by simpa using (hlim_log.sub_const (Real.log (gPos m r))).abs)
      (Eventually.of_forall hfin)
  have hlog_C : |Real.log (gPos m r)| ≤ Clog :=
    hlog_le.trans (div_le_self hClog_nn (by exact_mod_cast (by omega : 1 ≤ r)))
  calc |gPos m r - 1|
      = |Real.exp (Real.log (gPos m r)) - 1| := by rw [Real.exp_log (hg_pos r hr)]
    _ ≤ |Real.log (gPos m r)| * Real.exp |Real.log (gPos m r)| := abs_exp_sub_one_le _
    _ ≤ (Clog / (r : ℝ)) * Real.exp Clog :=
        mul_le_mul hlog_le (Real.exp_le_exp.mpr hlog_C) (Real.exp_pos _).le (by positivity)
    _ ≤ C / (r : ℝ) := by
        rw [show (Clog / (r : ℝ)) * Real.exp Clog = (Clog * Real.exp Clog) / (r : ℝ) by ring]
        gcongr; dsimp only [C]; linarith

private lemma rpow_one_sub_sub_one_le (m : ℝ) {n j : ℕ} (hn : 2 ≤ n) (hj : j < n / 2) :
    |(((n - j : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1) - 1| ≤
      (2 * |m - 1| * Real.exp |m - 1|) * (j : ℝ) / (n : ℝ) ∧
    |(((n - j : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1)| ≤ Real.exp |m - 1| := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2jn : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
  set t := (j : ℝ) / (n : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht_half : t ≤ 1 / 2 := by dsimp only [t]; rw [div_le_iff₀ hn_pos]; linarith
  have h1t_eq : ((n - j : ℕ) : ℝ) / (n : ℝ) = 1 - t := by
    rw [Nat.cast_sub (by omega : j ≤ n)]; dsimp only [t]; field_simp [hn_pos.ne']
  have h1t_pos : 0 < 1 - t := by linarith
  have hlog_bd : |Real.log (1 - t)| ≤ 2 * t := by
    rw [abs_of_nonpos (Real.log_nonpos h1t_pos.le (by linarith))]
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
    rw [Real.log_inv] at h2
    have h3 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1t_pos.ne']; ring
    have h4 : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ h1t_pos]; nlinarith
    linarith
  have hu_le : |(m - 1) * Real.log (1 - t)| ≤ 2 * |m - 1| * t := by
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hlog_bd (abs_nonneg (m - 1))]
  have hu_le_m : |(m - 1) * Real.log (1 - t)| ≤ |m - 1| := by nlinarith [abs_nonneg (m - 1)]
  rw [h1t_eq, Real.rpow_def_of_pos h1t_pos, mul_comm (Real.log (1 - t))]
  refine ⟨?_, ?_⟩
  · calc |Real.exp ((m - 1) * Real.log (1 - t)) - 1|
        ≤ |(m - 1) * Real.log (1 - t)| * Real.exp |(m - 1) * Real.log (1 - t)| :=
          abs_exp_sub_one_le _
      _ ≤ (2 * |m - 1| * t) * Real.exp |m - 1| :=
          mul_le_mul hu_le (Real.exp_le_exp.mpr hu_le_m) (Real.exp_pos _).le (by positivity)
      _ = (2 * |m - 1| * Real.exp |m - 1|) * (j : ℝ) / (n : ℝ) := by dsimp only [t]; ring
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hu_le_m)

private lemma pow_mul_pow_div_factorial_le (K q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (q : ℝ) ^ K * (y ^ q / (q.factorial : ℝ)) ≤
      (K.factorial : ℝ) * Real.exp (y * Real.exp 1) := by
  have h1 : (q : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (q : ℝ) :=
    (Finset.single_le_sum (f := fun i => (q : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg q) (K + 1))
  have h2 : (q : ℝ) ^ K ≤ (K.factorial : ℝ) * (Real.exp 1) ^ q := by
    have hqK := (div_le_iff₀' (by positivity : (0 : ℝ) < K.factorial)).mp h1
    rwa [show Real.exp (q : ℝ) = (Real.exp 1) ^ q by rw [← Real.exp_nat_mul, mul_one]] at hqK
  have h3 : (y * Real.exp 1) ^ q / (q.factorial : ℝ) ≤ Real.exp (y * Real.exp 1) :=
    (Finset.single_le_sum (f := fun i => (y * Real.exp 1) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self q))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (q + 1))
  calc (q : ℝ) ^ K * (y ^ q / (q.factorial : ℝ))
      ≤ ((K.factorial : ℝ) * (Real.exp 1) ^ q) * (y ^ q / (q.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (K.factorial : ℝ) * ((y * Real.exp 1) ^ q / (q.factorial : ℝ)) := by rw [mul_pow]; ring
    _ ≤ (K.factorial : ℝ) * Real.exp (y * Real.exp 1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma PsiFun_div_sq_factorial_mul_pow_eq (n : ℕ) (a b m : ℝ) (hb : b ≠ 0) :
    PsiFun n a b m / ((n.factorial : ℝ) ^ 2 * b ^ n) =
      ∑ j ∈ Finset.range (n + 1), ((a / b - m) ^ j / (j.factorial : ℝ)) * genChoose m (n - j) := by
  rw [div_mul_eq_div_div, PsiFun_div_sq_factorial, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show a - m * b = b * (a / b - m) by field_simp [hb], mul_pow,
    show b ^ n = b ^ j * b ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]
  field_simp [pow_ne_zero j hb, pow_ne_zero (n - j) hb]

/-- Full general Appendix G Lemma 1 (`main_long.tex:1671-1679`), relative error form:
for all $a, b \in \mathbb{R}$ with $b \ne 0$ and $m \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$,
$$\frac{\Psi_n(a, b, m)}{(n!)^2 b^n e^{a/b - m} n^{m - 1} / \Gamma(m)} - 1 = O(n^{-1}).$$ -/
theorem PsiFun_div_sq_factorial_relError_isBigO (a b m : ℝ) (hb : b ≠ 0)
    (hm : ∀ k : ℕ, m ≠ -(k : ℝ)) :
    (fun n : ℕ =>
      PsiFun n a b m /
        ((n.factorial : ℝ) ^ 2 * b ^ n * Real.exp (a / b - m) * (n : ℝ) ^ (m - 1) /
          Real.Gamma m) - 1) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ)) := by
  set x := a / b - m
  have hm_ne : Real.Gamma m ≠ 0 := Real.Gamma_ne_zero hm
  obtain ⟨R₀, Cg, hR₀_ge2, hCg_pos, hg_bd⟩ := gPos_sub_one_bound m
  obtain ⟨p, hp⟩ := exists_nat_gt |m - 1|
  let M₀ : ℝ := (Finset.range R₀).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun r => |genChoose m r * Real.Gamma m|)
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun r => |genChoose m r * Real.Gamma m|)
      (Finset.mem_range.mpr (by omega : 0 < R₀)))
  let M : ℝ := M₀ + (1 + Cg)
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hpoly : ∀ n : ℕ, 1 ≤ n → ∀ j ≤ n,
      |genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1)| ≤ M * (n : ℝ) ^ (2 * p) := by
    intro n hn j hj
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum : |genChoose m (n - j) * Real.Gamma m| ≤ M * (n : ℝ) ^ p := by
      by_cases hlt : n - j < R₀
      · have hleM : |genChoose m (n - j) * Real.Gamma m| ≤ M := by
          have h1 := Finset.le_sup' (fun r => |genChoose m r * Real.Gamma m|)
            (Finset.mem_range.mpr hlt)
          dsimp only [M, M₀] at *; linarith
        exact hleM.trans (le_mul_of_one_le_right hM_pos.le (one_le_pow₀ hn1))
      · have hge : R₀ ≤ n - j := by omega
        have hr_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
          have : 2 ≤ n - j := le_trans hR₀_ge2 hge; positivity
        have hr1 : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - j)
        have hEq : genChoose m (n - j) * Real.Gamma m =
            gPos m (n - j) * ((n - j : ℕ) : ℝ) ^ (m - 1) := by
          rw [genChoose_eq_Gamma_div hm (n - j)]; dsimp only [gPos]
          field_simp [hm_ne, (Real.rpow_pos_of_pos hr_pos _).ne']
        have hg_le : |gPos m (n - j)| ≤ 1 + Cg := by
          have h1 := (hg_bd (n - j) hge).2
          have h2 : Cg / ((n - j : ℕ) : ℝ) ≤ Cg := div_le_self hCg_pos.le hr1
          linarith [abs_sub_abs_le_abs_sub (gPos m (n - j)) 1, (abs_one : |(1 : ℝ)| = 1)]
        have hrp_le : ((n - j : ℕ) : ℝ) ^ (m - 1) ≤ (n : ℝ) ^ p := by
          have h2 := Real.rpow_le_rpow_of_exponent_le hr1 ((le_abs_self (m - 1)).trans hp.le)
          rw [Real.rpow_natCast] at h2
          exact h2.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le n j) p)
        rw [hEq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        exact (mul_le_mul hg_le hrp_le (by positivity) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity))
    have hden : ((n : ℝ) ^ (m - 1))⁻¹ ≤ (n : ℝ) ^ p := by
      rw [← Real.rpow_neg hn_pos.le]
      simpa [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hn1 ((neg_le_abs (m - 1)).trans hp.le)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hn_pos _), div_eq_mul_inv]
    calc _ ≤ (M * (n : ℝ) ^ p) * (n : ℝ) ^ p := mul_le_mul hnum hden (by positivity) (by positivity)
      _ = M * (n : ℝ) ^ (2 * p) := by rw [two_mul, pow_add]; ring
  let Chead : ℝ := 2 * (Cg + |m - 1|) * Real.exp |m - 1|
  let K := 2 * p + 1
  let Ctail : ℝ := (3 : ℝ) ^ K * (K.factorial : ℝ) * Real.exp (|x| * Real.exp 1)
  let Ctot : ℝ := (Chead * (|x| + 1) * Real.exp |x| + (1 + M) * Real.exp |x| * Ctail) / Real.exp x
  refine Asymptotics.IsBigO.of_bound Ctot ?_
  filter_upwards [eventually_ge_atTop (2 * R₀)] with n hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  set q := n / 2
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n + 1 := by omega
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    show (n : ℝ) ^ (-1 : ℝ) = (n : ℝ)⁻¹ by
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_one]]
  have hrew : PsiFun n a b m /
        ((n.factorial : ℝ) ^ 2 * b ^ n * Real.exp x * (n : ℝ) ^ (m - 1) / Real.Gamma m) - 1 =
      ((∑ j ∈ Finset.range (n + 1), (x ^ j / (j.factorial : ℝ)) *
          (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1))) - Real.exp x) / Real.exp x := by
    have hsum_eq : (∑ j ∈ Finset.range (n + 1), (x ^ j / (j.factorial : ℝ)) *
          (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1))) =
        (PsiFun n a b m / ((n.factorial : ℝ) ^ 2 * b ^ n)) *
          (Real.Gamma m / (n : ℝ) ^ (m - 1)) := by
      rw [PsiFun_div_sq_factorial_mul_pow_eq n a b m hb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]
    field_simp [(Real.exp_pos x).ne', (Real.rpow_pos_of_pos hn_pos _).ne', hm_ne,
      pow_ne_zero n hb, (by positivity : (n.factorial : ℝ) ^ 2 ≠ 0)]
  rw [hrew, abs_div, abs_of_pos (Real.exp_pos x)]
  have hsplit : (∑ j ∈ Finset.range (n + 1), (x ^ j / (j.factorial : ℝ)) *
        (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1))) - Real.exp x =
      (∑ j ∈ Finset.range q, (x ^ j / (j.factorial : ℝ)) *
          (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1) - 1)) +
      (expPartial x q - Real.exp x) +
      (∑ j ∈ Finset.Ico q (n + 1), (x ^ j / (j.factorial : ℝ)) *
          (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1))) := by
    rw [← Finset.sum_range_add_sum_Ico _ hqn]
    simp only [expPartial, mul_sub, mul_one, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hT1 : |∑ j ∈ Finset.range q, (x ^ j / (j.factorial : ℝ)) *
        (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1) - 1)| ≤
      (Chead * (|x| + 1) * Real.exp |x|) / (n : ℝ) := by
    have hterm : ∀ j ∈ Finset.range q,
        |genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1) - 1| ≤
          Chead * ((j : ℝ) + 1) / (n : ℝ) := by
      intro j hj
      have hjq : j < n / 2 := Finset.mem_range.mp hj
      have hge : R₀ ≤ n - j := by omega
      have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by
        have : 2 ≤ n - j := le_trans hR₀_ge2 hge; positivity
      have hprod_eq : genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1) =
          gPos m (n - j) * (((n - j : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1) := by
        rw [genChoose_eq_Gamma_div hm (n -
          j), Real.div_rpow hnj_pos.le hn_pos.le]; dsimp only [gPos]
        field_simp [hm_ne, (Real.rpow_pos_of_pos hnj_pos _).ne',
          (Real.rpow_pos_of_pos hn_pos _).ne']
      obtain ⟨hs1, hs2⟩ := rpow_one_sub_sub_one_le m hn2 hjq
      have hg1 : |gPos m (n - j) - 1| ≤ 2 * Cg / (n : ℝ) := by
        have h2nj : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - j))
        exact ((hg_bd (n - j) hge).2).trans (by
          rw [show Cg / ((n - j : ℕ) : ℝ) = 2 * Cg / (2 * ((n - j : ℕ) : ℝ)) by ring]; gcongr)
      rw [hprod_eq]
      set s := (((n - j : ℕ) : ℝ) / (n : ℝ)) ^ (m - 1)
      calc |gPos m (n - j) * s - 1|
          = |(gPos m (n - j) - 1) * s + (s - 1)| := by ring_nf
        _ ≤ |gPos m (n - j) - 1| * |s| + |s - 1| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (2 * Cg / (n : ℝ)) * Real.exp |m - 1| +
              (2 * |m - 1| * Real.exp |m - 1|) * (j : ℝ) / (n : ℝ) :=
            add_le_add (mul_le_mul hg1 hs2 (abs_nonneg _) (by positivity)) hs1
        _ ≤ Chead * ((j : ℝ) + 1) / (n : ℝ) := by
            rw [show (2 * Cg / (n : ℝ)) * Real.exp |m - 1| +
                (2 * |m - 1| * Real.exp |m - 1|) * (j : ℝ) / (n : ℝ) =
              (2 * Cg * Real.exp |m - 1| +
                2 * |m - 1| * Real.exp |m - 1| * (j : ℝ)) / (n : ℝ) by ring]
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            dsimp only [Chead]
            have : (0 : ℝ) ≤ 2 * Cg * Real.exp |m - 1| * (j : ℝ) := by positivity
            have : (0 : ℝ) ≤ 2 * |m - 1| * Real.exp |m - 1| := by positivity
            linarith
    calc _ ≤ ∑ j ∈ Finset.range q, |(x ^ j / (j.factorial : ℝ)) *
            (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1) - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range q, (|x| ^ j / (j.factorial : ℝ)) * (Chead * ((j : ℝ) + 1) / (n : ℝ)) :=
          Finset.sum_le_sum fun j hj => by
            rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ))]
            exact mul_le_mul_of_nonneg_left (hterm j hj) (by positivity)
      _ = (Chead / (n : ℝ)) * ((∑ j ∈ Finset.range q, (j : ℝ) * (|x| ^ j / (j.factorial : ℝ))) +
            (∑ j ∈ Finset.range q, |x| ^ j / (j.factorial : ℝ))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Chead / (n : ℝ)) * (|x| * Real.exp |x| + Real.exp |x|) := by
          have : 0 ≤ Chead := by dsimp only [Chead]; positivity
          gcongr
          · exact sum_mul_pow_div_factorial_le x hq1
          · exact Real.sum_le_exp_of_nonneg (abs_nonneg x) q
      _ = (Chead * (|x| + 1) * Real.exp |x|) / (n : ℝ) := by ring
  have hpow_tail : (n : ℝ) ^ (2 * p) * (|x| ^ q / (q.factorial : ℝ)) ≤ Ctail / (n : ℝ) := by
    have hn3q : (n : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * q)
    rw [le_div_iff₀ hn_pos]
    calc (n : ℝ) ^ (2 * p) * (|x| ^ q / (q.factorial : ℝ)) * (n : ℝ)
        = (n : ℝ) ^ K * (|x| ^ q / (q.factorial : ℝ)) := by dsimp only [K]; rw [pow_succ]; ring
      _ ≤ (3 * (q : ℝ)) ^ K * (|x| ^ q / (q.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn_pos.le hn3q K) (by positivity)
      _ = (3 : ℝ) ^ K * ((q : ℝ) ^ K * (|x| ^ q / (q.factorial : ℝ))) := by rw [mul_pow]; ring
      _ ≤ Ctail := by
          dsimp only [Ctail]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (pow_mul_pow_div_factorial_le K q (abs_nonneg x))
            (by positivity)
  have hT2 : |expPartial x q - Real.exp x| ≤ Real.exp |x| * Ctail / (n : ℝ) := by
    have h2 : |x| ^ q / (q.factorial : ℝ) ≤ (n : ℝ) ^ (2 * p) * (|x| ^ q / (q.factorial : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)))
    calc |expPartial x q - Real.exp x|
        ≤ (|x| ^ q / (q.factorial : ℝ)) * Real.exp |x| := abs_expPartial_sub_exp_le x q
      _ ≤ (Ctail / (n : ℝ)) * Real.exp |x| :=
          mul_le_mul_of_nonneg_right (h2.trans hpow_tail) (Real.exp_pos _).le
      _ = Real.exp |x| * Ctail / (n : ℝ) := by ring
  have hT3 : |∑ j ∈ Finset.Ico q (n + 1), (x ^ j / (j.factorial : ℝ)) *
        (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1))| ≤
      M * Real.exp |x| * Ctail / (n : ℝ) := by
    calc _ ≤ ∑ j ∈ Finset.Ico q (n + 1), |(x ^ j / (j.factorial : ℝ)) *
            (genChoose m (n - j) * Real.Gamma m / (n : ℝ) ^ (m - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico q (n + 1), (|x| ^ j / (j.factorial : ℝ)) * (M * (n : ℝ) ^ (2 * p)) :=
          Finset.sum_le_sum fun j hj => by
            rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ))]
            exact mul_le_mul_of_nonneg_left
              (hpoly n (by omega) j (by have := (Finset.mem_Ico.mp hj).2; omega)) (by positivity)
      _ = (M * (n : ℝ) ^ (2 * p)) * ∑ j ∈ Finset.Ico q (n + 1), |x| ^ j / (j.factorial : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (M * (n : ℝ) ^ (2 * p)) * ((|x| ^ q / (q.factorial : ℝ)) * Real.exp |x|) :=
          mul_le_mul_of_nonneg_left (sum_Ico_pow_div_factorial_le x hqn) (by positivity)
      _ = M * Real.exp |x| * ((n : ℝ) ^ (2 * p) * (|x| ^ q / (q.factorial : ℝ))) := by ring
      _ ≤ M * Real.exp |x| * (Ctail / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_tail (by positivity)
      _ = M * Real.exp |x| * Ctail / (n : ℝ) := by ring
  have hsum_rhs : (Chead * (|x| + 1) * Real.exp |x|) / (n : ℝ) +
      Real.exp |x| * Ctail / (n : ℝ) + M * Real.exp |x| * Ctail / (n : ℝ) =
      (Chead * (|x| + 1) * Real.exp |x| + (1 + M) * Real.exp |x| * Ctail) / (n : ℝ) := by ring
  calc _ ≤ ((Chead * (|x| + 1) * Real.exp |x| + (1 + M) * Real.exp |x| * Ctail) / (n : ℝ)) /
          Real.exp x :=
        div_le_div_of_nonneg_right ((abs_add_three_le _ _ _).trans (by linarith))
          (Real.exp_pos x).le
    _ = Ctot * (n : ℝ)⁻¹ := by dsimp only [Ctot]; ring

/-- Full general Appendix G Lemma 1 (`main_long.tex:1671-1679`), additive big-O form:
for all $a, b \in \mathbb{R}$ with $b \ne 0$ and $m \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$,
$$\Psi_n(a, b, m) - (n!)^2 \frac{b^n e^{a/b - m} n^{m - 1}}{\Gamma(m)}
  = O\bigl((n!)^2 |b|^n n^{m - 2}\bigr).$$ -/
theorem PsiFun_div_sq_factorial_asymp (a b m : ℝ) (hb : b ≠ 0)
    (hm : ∀ k : ℕ, m ≠ -(k : ℝ)) :
    (fun n : ℕ =>
      PsiFun n a b m -
        (n.factorial : ℝ) ^ 2 *
          (b ^ n * Real.exp (a / b - m) * (n : ℝ) ^ (m - 1) / Real.Gamma m)) =O[atTop]
    (fun n : ℕ => (n.factorial : ℝ) ^ 2 * |b| ^ n * (n : ℝ) ^ (m - 2)) := by
  obtain ⟨C, hC⟩ := (PsiFun_div_sq_factorial_relError_isBigO a b m hb hm).bound
  have hm_ne : Real.Gamma m ≠ 0 := Real.Gamma_ne_zero hm
  refine Asymptotics.IsBigO.of_bound (C * Real.exp (a / b - m) / |Real.Gamma m|) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  have hn_pos : (0 : ℝ) < n := by positivity
  set D := (n.factorial : ℝ) ^ 2 * b ^ n * Real.exp (a / b - m) * (n : ℝ) ^ (m - 1) / Real.Gamma m
  have hD_ne : D ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity)
    (pow_ne_zero n hb)) (Real.exp_pos _).ne') (Real.rpow_pos_of_pos hn_pos _).ne') hm_ne
  have hD_abs : |D| = (n.factorial : ℝ) ^ 2 * |b| ^ n * Real.exp (a / b - m) *
      (n : ℝ) ^ (m - 1) / |Real.Gamma m| := by
    dsimp only [D]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ)),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn
  rw [show (n.factorial : ℝ) ^ 2 *
      (b ^ n * Real.exp (a / b - m) * (n : ℝ) ^ (m - 1) / Real.Gamma m) = D by dsimp only [D]; ring,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |PsiFun n a b m - D|
      = |PsiFun n a b m / D - 1| * |D| := by
        rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hD_ne, one_mul]
    _ ≤ (C * (n : ℝ) ^ (-1 : ℝ)) * |D| := mul_le_mul_of_nonneg_right hn (abs_nonneg D)
    _ = (C * Real.exp (a / b - m) / |Real.Gamma m|) *
          ((n.factorial : ℝ) ^ 2 * |b| ^ n * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (m - 1))) := by
        rw [hD_abs]; ring
    _ = (C * Real.exp (a / b - m) / |Real.Gamma m|) *
          ((n.factorial : ℝ) ^ 2 * |b| ^ n * (n : ℝ) ^ (m - 2)) := by
        rw [← Real.rpow_add hn_pos]; congr 3; ring

/-- Full general Appendix G Lemma 1 (`main_long.tex:1671-1679`), asymptotic equivalence form:
for all $a, b \in \mathbb{R}$ with $b \ne 0$ and $m \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$,
$$\Psi_n(a, b, m) \sim (n!)^2 \frac{b^n e^{a/b - m} n^{m - 1}}{\Gamma(m)}.$$ -/
theorem PsiFun_div_sq_factorial_isEquivalent (a b m : ℝ) (hb : b ≠ 0)
    (hm : ∀ k : ℕ, m ≠ -(k : ℝ)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => PsiFun n a b m)
      (fun n : ℕ =>
        (n.factorial : ℝ) ^ 2 *
          (b ^ n * Real.exp (a / b - m) * (n : ℝ) ^ (m - 1) / Real.Gamma m)) := by
  have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
  have h1 := ((PsiFun_div_sq_factorial_relError_isBigO a b m hb hm).trans_tendsto hdec).add_const 1
  simp only [sub_add_cancel, zero_add] at h1
  refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr fun n => ?_)
  dsimp only [Pi.div_apply]; congr 1; ring

private lemma one_half_ne_neg_nat : ∀ k : ℕ, (1 / 2 : ℝ) ≠ -(k : ℝ) := fun k => by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma rpow_neg_one_half_eq {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (k : ℝ))⁻¹ := by
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.sqrt_eq_rpow]

/-- Appendix G Lemma 1 relative error bound for $c_k$:
$c_k = \frac{1}{\sqrt{\pi k e}} (1 + O(k^{-1}))$. -/
theorem cSeq_relError_isBigO :
    (fun k : ℕ =>
      (PsiFun k 0 1 (1 / 2) / (k.factorial : ℝ) ^ 2) /
        (1 / Real.sqrt (Real.pi * k * Real.exp 1)) - 1) =O[atTop]
    (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) := by
  refine (PsiFun_div_sq_factorial_relError_isBigO 0 1 (1 / 2) one_ne_zero
    one_half_ne_neg_nat).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hexp : Real.exp (0 / 1 - 1 / 2 : ℝ) = (Real.sqrt (Real.exp 1))⁻¹ := by
    have hsq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      rw [show Real.exp 1 = Real.exp (1 / 2) ^ 2 by rw [sq, ← Real.exp_add]; norm_num,
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsq, zero_div, zero_sub, Real.exp_neg]
  rw [one_pow, mul_one, hexp, rpow_neg_one_half_eq hk, Real.Gamma_one_half_eq,
    Real.sqrt_mul (by positivity : 0 ≤ Real.pi * (k : ℝ)), Real.sqrt_mul Real.pi_pos.le]
  field_simp [(by positivity : (k.factorial : ℝ) ^ 2 ≠ 0),
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne',
    (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']

/-- Appendix G Lemma 1 relative error bound for $b_k$:
$b_k = \frac{e}{\pi k} (1 + O(k^{-1}))$. -/
theorem bSeq_relError_isBigO :
    (fun k : ℕ =>
      ((PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2) ^ 2) /
        (Real.exp 1 / (Real.pi * k)) - 1) =O[atTop]
    (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) := by
  let r : ℕ → ℝ := fun k => PsiFun k 1 1 (1 / 2) /
      ((k.factorial : ℝ) ^ 2 * (1 : ℝ) ^ k * Real.exp ((1 : ℝ) / 1 - 1 / 2) *
        (k : ℝ) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2))
  have hr_sub : (fun k => r k - 1) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) :=
    PsiFun_div_sq_factorial_relError_isBigO 1 1 (1 / 2) one_ne_zero one_half_ne_neg_nat
  have hdec : Tendsto (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
  have hr_lim : Tendsto (fun k => r k + 1) atTop (𝓝 2) := by
    have h1 := (hr_sub.trans_tendsto hdec).add_const (2 : ℝ)
    rw [zero_add] at h1
    exact h1.congr fun k => by ring
  have hmul : (fun k => (r k - 1) * (r k + 1)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) := by
    simpa only [mul_one] using hr_sub.mul (hr_lim.isBigO_one ℝ)
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hr_eq : (r k) ^ 2 = ((PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2) ^ 2) /
      (Real.exp 1 / (Real.pi * k)) := by
    dsimp only [r]
    rw [one_pow, mul_one, rpow_neg_one_half_eq hk, Real.Gamma_one_half_eq,
      show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num]
    have hfac_ne : (k.factorial : ℝ) ^ 2 ≠ 0 := by positivity
    have hexp_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt hk_pos.le, hexp_sq]
    field_simp [hfac_ne, Real.pi_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne']
  rw [← hr_eq]; ring

/-! ### Section 3: Appendix G Lemma 2 and Corollary 2 Ratio Asymptotics -/

/-- Exact double-cover sum $\sum_{k=0}^n \binom{n}{k}^2 \Psi_k(0, 1, 1/2) \Psi_{n-k}(1, 1, 1/2)^2$
representing $Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n))$. -/
noncomputable def allOneZB2SumSq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℝ) ^ 2) * PsiFun k 0 1 (1 / 2) * (PsiFun (n - k) 1 1 (1 / 2)) ^ 2

/-- Definitional expansion of `allOneZB2SumSq`. -/
lemma allOneZB2SumSq_def (n : ℕ) :
    allOneZB2SumSq n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) ^ 2) * PsiFun k 0 1 (1 / 2) * (PsiFun (n - k) 1 1 (1 / 2)) ^ 2 := by
  rfl

/-- Strict positivity of `allOneZB2SumSq n` for every $n \in \mathbb{N}$. -/
theorem allOneZB2SumSq_pos (n : ℕ) : 0 < allOneZB2SumSq n := by
  rw [allOneZB2SumSq_def]
  refine Finset.sum_pos' (fun k _ => ?_)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
  · have hc : 0 ≤ PsiFun k 0 1 (1 / 2) := PsiFun_zero_half_nonneg k
    positivity
  · have hpsi : 0 < PsiFun (n - 0) 1 1 (1 / 2) := PsiFun_one_half_pos (n - 0)
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul, PsiFun_zero, mul_one]
    exact sq_pos_of_pos hpsi

private lemma bSeq_pos (k : ℕ) :
    0 < (PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2) ^ 2 := by
  have h1 : 0 < PsiFun k 1 1 (1 / 2) := PsiFun_one_half_pos k
  positivity

private lemma bSeq_le_exp_one (k : ℕ) :
    (PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2) ^ 2 ≤ Real.exp 1 := by
  have habs := abs_PsiFun_half_div_sq_factorial_le k 1
  have h1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [h1] at habs
  calc (PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2) ^ 2
      = |PsiFun k 1 1 (1 / 2) / (k.factorial : ℝ) ^ 2| ^ 2 := (sq_abs _).symm
    _ ≤ Real.exp (1 / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (PsiFun k 1 1 (1 / 2) /
        (k.factorial : ℝ) ^ 2)]) habs
    _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num

private lemma bSeq_two_sided_bound :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ m : ℕ, 1 ≤ m →
      C₁ / (m : ℝ) ≤ (PsiFun m 1 1 (1 / 2) / (m.factorial : ℝ) ^ 2) ^ 2 ∧
        (PsiFun m 1 1 (1 / 2) / (m.factorial : ℝ) ^ 2) ^ 2 ≤ C₂ / (m : ℝ) := by
  let b : ℕ → ℝ := fun m => (PsiFun m 1 1 (1 / 2) / (m.factorial : ℝ) ^ 2) ^ 2
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp bSeq_isEquivalent
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hφ_eq
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((hφ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hφ_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))))
  let M₀ := max (max N₁ N₂) 1
  have htail : ∀ m : ℕ, M₀ ≤ m →
      (Real.exp 1 / (2 * Real.pi)) / (m : ℝ) ≤ b m ∧
        b m ≤ (2 * Real.exp 1 / Real.pi) / (m : ℝ) := by
    intro m hm
    have hm1 : N₁ ≤ m := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hm
    have hm2 : N₂ ≤ m := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hm
    have hm_pos : (0 : ℝ) < m := by have : 1 ≤ m := le_trans (le_max_right _ 1) hm; positivity
    obtain ⟨hlo, hhi⟩ := hN₂ m hm2
    have hbm : b m = φ m * (Real.exp 1 / (Real.pi * m)) := hN₁ m hm1
    rw [hbm]
    exact ⟨by rw [show (Real.exp 1 / (2 * Real.pi)) / (m : ℝ) =
      (1 / 2) * (Real.exp 1 / (Real.pi * m))
        by ring]; exact mul_le_mul_of_nonneg_right hlo.le (by positivity),
      by rw [show (2 * Real.exp 1 / Real.pi) / (m : ℝ) = 2 * (Real.exp 1 / (Real.pi * m)) by ring]
         exact mul_le_mul_of_nonneg_right hhi.le (by positivity)⟩
  let S_low : Finset ℝ :=
    insert (Real.exp 1 / (2 * Real.pi)) ((Finset.Ico 1 M₀).image (fun k : ℕ => (k : ℝ) * b k))
  let S_high : Finset ℝ :=
    insert (2 * Real.exp 1 / Real.pi) ((Finset.Ico 1 M₀).image (fun k : ℕ => (k : ℝ) * b k))
  let C₁ : ℝ := S_low.inf' (Finset.insert_nonempty _ _) id
  let C₂ : ℝ := S_high.sup' (Finset.insert_nonempty _ _) id
  refine ⟨C₁, C₂, ?_, ?_, fun m hm1 => ?_⟩
  · rw [Finset.lt_inf'_iff]; intro y hy
    simp only [S_low, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico] at hy
    rcases hy with rfl | ⟨k, ⟨hk_ge, _⟩, rfl⟩
    · exact div_pos (Real.exp_pos 1) (mul_pos two_pos Real.pi_pos)
    · exact mul_pos (by positivity) (bSeq_pos k)
  · exact lt_of_lt_of_le (div_pos (mul_pos two_pos (Real.exp_pos 1)) Real.pi_pos)
      (Finset.le_sup' id (Finset.mem_insert_self _ _))
  · have hm_pos : (0 : ℝ) < m := by positivity
    by_cases hmM : M₀ ≤ m
    · obtain ⟨hlo, hhi⟩ := htail m hmM
      exact ⟨le_trans (div_le_div_of_nonneg_right (Finset.inf'_le id (Finset.mem_insert_self _ _))
        hm_pos.le) hlo, le_trans hhi (div_le_div_of_nonneg_right
        (Finset.le_sup' id (Finset.mem_insert_self _ _)) hm_pos.le)⟩
    · have hmem : m ∈ Finset.Ico 1 M₀ := Finset.mem_Ico.mpr ⟨hm1, by omega⟩
      have h1 : (m : ℝ) * b m ∈ S_low :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hmem, rfl⟩)
      have h2 : (m : ℝ) * b m ∈ S_high :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hmem, rfl⟩)
      exact ⟨(div_le_iff₀' hm_pos).mpr (Finset.inf'_le id h1),
        (le_div_iff₀' hm_pos).mpr (Finset.le_sup' id h2)⟩

private lemma half_pow_mul_sub_factorial_le (n k : ℕ) (hk : 2 * k ≤ n + 1) :
    ((n : ℝ) / 2) ^ k * ((n - k).factorial : ℝ) ≤ (n.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hle : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
      linarith
    calc ((n : ℝ) / 2) ^ (k + 1) * ((n - (k + 1)).factorial : ℝ)
        = ((n : ℝ) / 2) ^ k * (((n : ℝ) / 2) * ((n - (k + 1)).factorial : ℝ)) := by ring
      _ ≤ ((n : ℝ) / 2) ^ k * (((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ)) := by gcongr
      _ = ((n : ℝ) / 2) ^ k * ((n - k).factorial : ℝ) := by rw [← hfac]
      _ ≤ (n.factorial : ℝ) := ih (by omega)

private lemma sub_factorial_div_factorial_le_pow {n k m : ℕ} (hn : 1 ≤ n)
    (h2m : 2 * m ≤ n + 1) (hmk : m ≤ k) :
    ((n - k).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 / (n : ℝ)) ^ m := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfac_le : ((n - k).factorial : ℝ) ≤ ((n - m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : n - k ≤ n - m)
  have hpow_le : ((n : ℝ) / 2) ^ m * ((n - k).factorial : ℝ) ≤ (n.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hfac_le (by positivity)).trans
      (half_pow_mul_sub_factorial_le n m h2m)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)]
  calc ((n - k).factorial : ℝ)
      = ((n : ℝ) / 2) ^ m * ((n - k).factorial : ℝ) * (2 / (n : ℝ)) ^ m := by
        rw [mul_right_comm, ← mul_pow, show (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 by
          field_simp [hn_pos.ne'], one_pow, one_mul]
    _ ≤ (2 / (n : ℝ)) ^ m * (n.factorial : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

private lemma sub_factorial_div_factorial_sq_le_part1 {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) :
    (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 ≤ (4 / (n : ℝ) ^ 2) ^ k := by
  have hdiv := sub_factorial_div_factorial_le_pow hn (by omega : 2 * k ≤ n + 1) le_rfl
  calc (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2
      ≤ ((2 / (n : ℝ)) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = ((2 / (n : ℝ)) ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
    _ = (4 / (n : ℝ) ^ 2) ^ k := by ring_nf

private lemma sub_factorial_div_factorial_sq_le_part2 {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : n / 2 < k) :
    (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 ≤ (2 / (n : ℝ)) ^ n := by
  set m := (n + 1) / 2
  have hdiv := sub_factorial_div_factorial_le_pow (by omega : 1 ≤ n) (by omega : 2 * m ≤ n + 1)
    (by omega : m ≤ k)
  have h2n_le1 : 2 / (n : ℝ) ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hn)
  calc (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2
      ≤ ((2 / (n : ℝ)) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = (2 / (n : ℝ)) ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
    _ ≤ (2 / (n : ℝ)) ^ n := pow_le_pow_of_le_one (by positivity) h2n_le1 (by omega)

private lemma allOneZB2SumSq_div_decomp {n : ℕ} (hn : 2 ≤ n) :
    let b : ℕ → ℝ := fun m => (PsiFun m 1 1 (1 / 2) / (m.factorial : ℝ) ^ 2) ^ 2
    let c : ℕ → ℝ := fun m => PsiFun m 0 1 (1 / 2) / (m.factorial : ℝ) ^ 2
    (allOneZB2SumSq n / (n.factorial : ℝ) ^ 4) / b n - 1 =
      ∑ k ∈ Finset.Ico 2 (n + 1),
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n := by
  intro b c
  rw [allOneZB2SumSq_def, Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) ^ 2 * PsiFun k 0 1 (1 / 2) * (PsiFun (n - k) 1 1 (1 / 2)) ^ 2) /
          (n.factorial : ℝ) ^ 4 =
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (n.choose k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      have hreal : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      field_simp [(by positivity : (k.factorial : ℝ) ≠ 0),
        (by positivity : ((n - k).factorial : ℝ) ≠ 0)]; exact hreal
    dsimp only [b, c]; rw [hchoose]
    field_simp [(by positivity : (n.factorial : ℝ) ≠ 0),
      (by positivity : (k.factorial : ℝ) ≠ 0), (by positivity : ((n - k).factorial : ℝ) ≠ 0)]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : (∑ k ∈ Finset.range (n + 1),
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k) =
      b n + ∑ k ∈ Finset.Ico 2 (n + 1),
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n + 1), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [c, (by positivity : (n.factorial : ℝ) ≠ 0)]
  rw [hsplit, add_div, div_self (bSeq_pos n).ne', add_sub_cancel_left, Finset.sum_div]

/-- Appendix G Lemma 2:
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) / (n!)^4 = b_n (1 + O(n^{-4}))$. -/
theorem allOneZB2SumSq_div_isBigO :
    (fun n =>
        (allOneZB2SumSq n / (n.factorial : ℝ) ^ 4) /
          ((PsiFun n 1 1 (1 / 2) / (n.factorial : ℝ) ^ 2) ^ 2) - 1) =O[atTop]
      (fun n => (n : ℝ) ^ (-4 : ℝ)) := by
  let b : ℕ → ℝ := fun m => (PsiFun m 1 1 (1 / 2) / (m.factorial : ℝ) ^ 2) ^ 2
  let c : ℕ → ℝ := fun m => PsiFun m 0 1 (1 / 2) / (m.factorial : ℝ) ^ 2
  obtain ⟨Kc, hKc⟩ := cSeq_bdd
  have hKc_nn : 0 ≤ Kc := (show (0 : ℝ) ≤ c 0 by simp [c]).trans (hKc 0)
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hC_bd⟩ := bSeq_two_sided_bound
  let M₁ : ℝ := (2 * C₂ / C₁ * Kc) * 18
  let M₂ : ℝ := (Real.exp 1 * Kc / C₁) * 64
  refine Asymptotics.IsBigO.of_bound (M₁ + M₂) ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    show (n : ℝ) ^ (-4 : ℝ) = ((n : ℝ) ^ 4)⁻¹ by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast],
    allOneZB2SumSq_div_decomp (by omega : 2 ≤ n)]
  have hc_nn : ∀ k, 0 ≤ c k := fun k => div_nonneg (PsiFun_zero_half_nonneg k) (by positivity)
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => by
    have := bSeq_pos (n - k); have := bSeq_pos n; have := hc_nn k; positivity),
    show Finset.Ico 2 (n + 1) = Finset.Ico 2 (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) (n + 1) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 2 (n / 2 + 1) (n + 1))]
  have hpart1 : (∑ k ∈ Finset.Ico 2 (n / 2 + 1),
      (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n) ≤
      M₁ / (n : ℝ) ^ 4 := by
    have hterm1 : ∀ k ∈ Finset.Ico 2 (n / 2 + 1),
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n ≤
          (2 * C₂ / C₁ * Kc) * (4 / (n : ℝ) ^ 2) ^ k := by
      intro k hk; rw [Finset.mem_Ico] at hk
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
      have h2nk : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
      have hratio_b : b (n - k) / b n ≤ 2 * C₂ / C₁ := by
        calc b (n - k) / b n
            ≤ (C₂ / ((n - k : ℕ) : ℝ)) / (C₁ / (n : ℝ)) :=
              div_le_div₀ (by positivity) (hC_bd (n - k) (by omega)).2 (by positivity)
                (hC_bd n (by omega)).1
          _ = (C₂ / C₁) * ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by
              field_simp [hC₁_pos.ne', hnk_pos.ne', hn_pos.ne']
          _ ≤ (C₂ / C₁) * 2 :=
              mul_le_mul_of_nonneg_left ((div_le_iff₀ hnk_pos).mpr (by linarith)) (by positivity)
          _ = 2 * C₂ / C₁ := by ring
      calc (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n
          = (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * (b (n - k) / b n) * c k := by ring
        _ ≤ (4 / (n : ℝ) ^ 2) ^ k * (2 * C₂ / C₁) * Kc :=
            mul_le_mul (mul_le_mul (sub_factorial_div_factorial_sq_le_part1 (by omega) (by omega))
              hratio_b (by positivity) (by positivity)) (hKc k) (hc_nn k) (by positivity)
        _ = (2 * C₂ / C₁ * Kc) * (4 / (n : ℝ) ^ 2) ^ k := by ring
    have hgeom : (∑ k ∈ Finset.Ico 2 (n / 2 + 1), (4 / (n : ℝ) ^ 2) ^ k) ≤ 18 / (n : ℝ) ^ 4 := by
      let r : ℝ := 4 / (n : ℝ) ^ 2
      have hshift : (∑ k ∈ Finset.Ico 2 (n + 1), r ^ k) =
          r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 2) (fun k hk => Finset.mem_range.mpr (by
            rw [Finset.mem_Ico] at hk; omega)) (fun k₁ hk₁ k₂ hk₂ h => by
            rw [Finset.mem_Ico] at hk₁ hk₂; omega) (fun j hj => ⟨j + 2, Finset.mem_Ico.mpr
            ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩, by omega⟩) (fun k hk => by
            rw [Finset.mem_Ico] at hk; rw [← pow_add, show 2 + (k - 2) = k by omega])
      have hr1 : r ≤ 1 / 9 := by
        dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (6 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hgeom_sum : (∑ j ∈ Finset.range (n - 1), r ^ j) ≤ 9 / 8 := by
        have h1 : (∑ j ∈ Finset.range (n - 1), r ^ j) ≤ 1 / (1 - r) := by
          rw [le_div_iff₀ (by linarith)]
          linarith [geom_sum_mul r (n - 1), pow_nonneg (by positivity : 0 ≤ r) (n - 1)]
        exact h1.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      calc (∑ k ∈ Finset.Ico 2 (n / 2 + 1), (4 / (n : ℝ) ^ 2) ^ k)
          ≤ ∑ k ∈ Finset.Ico 2 (n + 1), r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              fun _ _ _ => by positivity
        _ = r ^ 2 * ∑ j ∈ Finset.range (n - 1), r ^ j := hshift
        _ ≤ r ^ 2 * (9 / 8) := mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
        _ = 18 / (n : ℝ) ^ 4 := by dsimp only [r]; ring
    calc _ ≤ (2 * C₂ / C₁ * Kc) * ∑ k ∈ Finset.Ico 2 (n / 2 + 1), (4 / (n : ℝ) ^ 2) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm1
      _ ≤ (2 * C₂ / C₁ * Kc) * (18 / (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = M₁ / (n : ℝ) ^ 4 := by dsimp only [M₁]; ring
  have hpart2 : (∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
      (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n) ≤
      M₂ / (n : ℝ) ^ 4 := by
    have hinv_bn : 1 / b n ≤ (n : ℝ) / C₁ := by
      rw [div_le_div_iff₀ (bSeq_pos n) hC₁_pos]
      linarith [(div_le_iff₀ hn_pos).mp (hC_bd n (by omega)).1]
    have hterm2 : ∀ k ∈ Finset.Ico (n / 2 + 1) (n + 1),
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n ≤
          (Real.exp 1 * Kc / C₁) * ((n : ℝ) * (2 / (n : ℝ)) ^ n) := by
      intro k hk; rw [Finset.mem_Ico] at hk
      calc (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k / b n
          = (((n - k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 * b (n - k) * c k * (1 / b n) := by
            ring
        _ ≤ (2 / (n : ℝ)) ^ n * Real.exp 1 * Kc * ((n : ℝ) / C₁) :=
            mul_le_mul (mul_le_mul (mul_le_mul
              (sub_factorial_div_factorial_sq_le_part2 (by omega) (by omega))
              (bSeq_le_exp_one (n - k)) (by positivity) (by positivity))
              (hKc k) (hc_nn k) (by positivity)) hinv_bn (by positivity) (by positivity)
        _ = (Real.exp 1 * Kc / C₁) * ((n : ℝ) * (2 / (n : ℝ)) ^ n) := by ring
    have hcard : ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico (n / 2 + 1) (n + 1)).card ≤ n)
    have hpow_bd : (n : ℝ) ^ 2 * (2 / (n : ℝ)) ^ n ≤ 64 / (n : ℝ) ^ 4 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h2le : 2 / ((m + 6 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      calc ((m + 6 : ℕ) : ℝ) ^ 2 * (2 / ((m + 6 : ℕ) : ℝ)) ^ (m + 6)
          = (64 / ((m + 6 : ℕ) : ℝ) ^ 4) * (2 / ((m + 6 : ℕ) : ℝ)) ^ m := by
            rw [pow_add]; field_simp [(by positivity : ((m + 6 : ℕ) : ℝ) ≠ 0)]; ring
        _ ≤ 64 / ((m + 6 : ℕ) : ℝ) ^ 4 :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h2le)
    calc _ ≤ ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) *
            ((Real.exp 1 * Kc / C₁) * ((n : ℝ) * (2 / (n : ℝ)) ^ n)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm2
      _ ≤ (n : ℝ) * ((Real.exp 1 * Kc / C₁) * ((n : ℝ) * (2 / (n : ℝ)) ^ n)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Real.exp 1 * Kc / C₁) * ((n : ℝ) ^ 2 * (2 / (n : ℝ)) ^ n) := by ring
      _ ≤ (Real.exp 1 * Kc / C₁) * (64 / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow_bd (by positivity)
      _ = M₂ / (n : ℝ) ^ 4 := by dsimp only [M₂]; ring
  calc _ ≤ M₁ / (n : ℝ) ^ 4 + M₂ / (n : ℝ) ^ 4 := add_le_add hpart1 hpart2
    _ = (M₁ + M₂) * ((n : ℝ) ^ 4)⁻¹ := by ring

/-- Asymptotic equivalence for the double-cover permanent ratio in Corollary 2:
$(n!)^2 / \sqrt{\sum_{k=0}^n \binom{n}{k}^2 \Psi_k(0, 1, 1/2) \Psi_{n-k}(1, 1, 1/2)^2}
\sim \sqrt{\pi n / e}$ as $n \to \infty$. -/
theorem allOne_ratio_isEquivalent_of_sum :
    Asymptotics.IsEquivalent atTop
      (fun n => (n.factorial : ℝ) ^ 2 / Real.sqrt (allOneZB2SumSq n))
      (fun n => Real.sqrt (Real.pi * n / Real.exp 1)) := by
  let A : ℕ → ℝ := fun n => allOneZB2SumSq n / (n.factorial : ℝ) ^ 4
  let b : ℕ → ℝ := fun n => (PsiFun n 1 1 (1 / 2) / (n.factorial : ℝ) ^ 2) ^ 2
  have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ (-4 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp tendsto_natCast_atTop_atTop
  have hratio_one : Tendsto (fun n : ℕ => A n / b n) atTop (𝓝 1) := by
    simpa [A, b] using (allOneZB2SumSq_div_isBigO.trans_tendsto hdec).add_const 1
  have hAg : Asymptotics.IsEquivalent atTop A (fun n => Real.exp 1 / (Real.pi * n)) :=
    (Asymptotics.isEquivalent_of_tendsto_one hratio_one).trans bSeq_isEquivalent
  have hsqrt_Ag : Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt (A n)) (fun n => Real.sqrt (Real.exp 1 / (Real.pi * n))) := by
    have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.exp 1 / (Real.pi * n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < Real.pi := Real.pi_pos; positivity
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (hg_pos.mono fun _ hn => (Real.sqrt_pos.mpr hn).ne')]
    have hquot := (Asymptotics.isEquivalent_iff_tendsto_one (hg_pos.mono fun _ hn => hn.ne')).mp hAg
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hquot
    rw [Real.sqrt_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hAg.eventually_pos hg_pos, hg_pos] with n hAn _
    simp only [Function.comp_def, Pi.div_apply, Real.sqrt_div hAn.le]
  have hL : (fun n : ℕ => (Real.sqrt (A n))⁻¹) =
      (fun n : ℕ => (n.factorial : ℝ) ^ 2 / Real.sqrt (allOneZB2SumSq n)) := by
    ext n; dsimp only [A]
    rw [show (n.factorial : ℝ) ^ 4 = ((n.factorial : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_div (allOneZB2SumSq_pos n).le, Real.sqrt_sq (by positivity), inv_div]
  have hR : (fun n : ℕ => (Real.sqrt (Real.exp 1 / (Real.pi * n)))⁻¹) =
      (fun n : ℕ => Real.sqrt (Real.pi * n / Real.exp 1)) := by
    ext n; rw [← Real.sqrt_inv, inv_div]
  simpa only [Pi.inv_def, hL, hR] using hsqrt_Ag.inv

/-- Corollary 2 (`cor:double:cover:allone`, `main_long.tex:795-804`): for the all-one matrix
$\boldsymbol{\theta} = \mathbf{1}_n$,
$Z(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) /
Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) \sim \sqrt{\pi n / e}$. -/
theorem cor_double_cover_allone :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ =>
        denfgPartitionSumReal (allOneMatrix n ℂ) /
          denfgBethe2PartitionSum (allOneMatrix n ℂ))
      (fun n : ℕ => Real.sqrt (Real.pi * n / Real.exp 1)) := by
  have hfun :
      (fun n : ℕ =>
        denfgPartitionSumReal (allOneMatrix n ℂ) /
          denfgBethe2PartitionSum (allOneMatrix n ℂ)) =
      (fun n : ℕ => (n.factorial : ℝ) ^ 2 / Real.sqrt (allOneZB2SumSq n)) := by
    ext n
    have hZ_nonneg : 0 ≤ denfgPartitionSumReal (allOneMatrix n ℂ) := by
      rw [denfgPartitionSumReal_eq_normSq_permanent]
      positivity
    have hZ_eq : denfgPartitionSumReal (allOneMatrix n ℂ) = (n.factorial : ℝ) ^ 2 := by
      have hsq : denfgPartitionSumReal (allOneMatrix n ℂ) ^ 2 = ((n.factorial : ℝ) ^ 2) ^ 2 := by
        rw [thm_double_cover_allone_Z]
        ring
      nlinarith [sq_nonneg (denfgPartitionSumReal (allOneMatrix n ℂ) - (n.factorial : ℝ) ^ 2)]
    have hZB2_eq : denfgBethe2PartitionSum (allOneMatrix n ℂ) = Real.sqrt (allOneZB2SumSq n) := by
      rw [denfgBethe2PartitionSum_def, thm_double_cover_allone_ZB2, allOneZB2SumSq_def]
    rw [hZ_eq, hZB2_eq]
  rw [hfun]
  exact allOne_ratio_isEquivalent_of_sum

end

end Papers.arxiv_2601_18232
