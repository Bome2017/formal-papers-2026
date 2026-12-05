module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.RationalEnclosures
public import Papers.arxiv_2609_26134.PeelingAndMarking
public import Papers.arxiv_2609_26134.KernelBounds
public import Papers.arxiv_2609_26134.ForestEgf
public import Papers.arxiv_2609_26134.AsymptoticRates
public import Papers.arxiv_2609_26134.ExactSeamSmall
public import Papers.arxiv_2609_26134.ExactSeam
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unconditional Forest-Count and Component-Moment Bounds (Sections 4 and 5)

This module proves all unconditional theorems of Sections 4 and 5 of `arXiv:2609.26134v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 4 (`thm:L`, `thm:U`, `cor:52`)**:
  - `normForestCount_ge`: $1.647767 \le a_n$ for every $n \ge 2$ (`\label{thm:L}`).
  - `normForestCount_le_seventeen_tenths`: $a_n \le 17 / 10$ for every $n \ge 81$, with sharp
    threshold witness `normForestCount_eighty_gt` ($a_{80} > 17 / 10$) (`\label{thm:U}`).
  - `normForestCount_lt_five_halves` and `normForestCount_max_four`: $a_n \le 5 / 2$ for every
    $n \ge 1$ with equality nowhere (`a_n < 5 / 2`), and global maximum $a_4 = 19 / 8$
    (`a_n \le 19 / 8` for all $n \ge 1$ and $a_n < 19 / 8$ for $n \ne 4$) (`\label{cor:52}`).
* **Section 5 (`thm:mean`, `cor:M`, `thm:secondmoment`, `rem:tight`)**:
  - `meanComp_ge_and_le`: $1.4819 \le \mathbf{E}[c_n] \le 1.538952$ for every $n \ge 651$
    (`\label{thm:mean}`).
  - `meanComp_le_tail`: $\mathbf{E}[c_j] \le 1.5604$ for every $j \ge 41$, with forced-split
    sharpness witness `meanComp_forty_gt` ($1.5604 < \mathbf{E}[c_{40}]$) (`\label{cor:M}`).
  - `secondMomentComp_le`: $\mathbf{E}[c_n^2] \le 2.9123$ for every $n \ge 651$
    (`\label{thm:secondmoment}`), via component-marking tail elimination and the certified
    forty-term rational majorant $U := -0.1873399$.
  - `remark_tight_finite_n651` and `remark_tight_summary`: finite-$n_0 = 651$ tightness threshold
    checks showing that `M' = 1.6971` closes `≤ 2.99`, `M' = 1.6972` exceeds `2.99`, and `M' = 2`
    yields `≤ 3.1626` (`\label{rem:tight}`).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Section 4: Unconditional normalised forest-count bounds -/

/-- Theorem 4.6 (`\label{thm:L}`): $a_n \ge 1.647767$ for every $n \ge 2$. -/
theorem normForestCount_ge {n : ℕ} (hn : 2 ≤ n) :
    (1647767 / 10 ^ 6 : ℝ) ≤ normForestCount n := by
  by_cases hn500 : n ≤ 500
  · exact normForestCount_ge_1200 hn (by omega)
  · exact normForestCount_ge_of_ge_481 (by omega)

/-- Theorem 4.7 (`\label{thm:U}`): $a_n \le 17 / 10$ for every $n \ge 81$. -/
theorem normForestCount_le_seventeen_tenths {n : ℕ} (hn : 81 ≤ n) :
    normForestCount n ≤ 17 / 10 :=
  normForestCount_le_seventeen_tenths_of_base
    (fun m hm61 hm80 ↦ normForestCount_le_five_halves_1200 (by omega) (by omega))
    (fun m hm81 hm500 ↦ normForestCount_le_1200 hm81 (by omega))
    hn

/-- Sharpness of Theorem 4.7 (`\label{thm:U}`): $a_{80} > 17 / 10$. -/
theorem normForestCount_eighty_gt :
    (17 / 10 : ℝ) < normForestCount 80 ∧
      (1700555369 / 10 ^ 9 : ℝ) < normForestCount 80 ∧
      normForestCount 80 < 1700555370 / 10 ^ 9 :=
  ⟨normForestCount_eighty_bounds.2.2, normForestCount_eighty_bounds.1,
    normForestCount_eighty_bounds.2.1⟩

/-- Corollary 4.8 (`\label{cor:52}`): $a_n < 5 / 2$ (so $a_n \le 5 / 2$ with equality nowhere) for
every $n \ge 1$, with maximum $a_4 = 19 / 8$. -/
theorem normForestCount_lt_five_halves {n : ℕ} (hn : 1 ≤ n) : normForestCount n < 5 / 2 := by
  by_cases hn81 : n ≤ 80
  · exact normForestCount_lt_five_halves_1200 hn (by omega)
  · exact lt_of_le_of_lt (normForestCount_le_seventeen_tenths (by omega)) (by norm_num)

/-- Non-strict form of Corollary 4.8 (`\label{cor:52}`): $a_n \le 5 / 2$ for every $n \ge 1$. -/
theorem normForestCount_le_five_halves {n : ℕ} (hn : 1 ≤ n) : normForestCount n ≤ 5 / 2 :=
  (normForestCount_lt_five_halves hn).le

/-- Exact maximum value and strict `< 5 / 2` statement for Corollary 4.8 (`\label{cor:52}`):
$a_4 = 19 / 8$, $a_n \le 19 / 8$ for every $n \ge 1$ (strictly $< 19 / 8$ for $n \ne 4$), and
$a_n < 5 / 2$ for every $n \ge 1$. -/
theorem normForestCount_max_four :
    normForestCount 4 = 19 / 8 ∧
      (∀ n, 1 ≤ n → normForestCount n ≤ 19 / 8) ∧
      (∀ n, 1 ≤ n → n ≠ 4 → normForestCount n < 19 / 8) ∧
      (∀ n, 1 ≤ n → normForestCount n < 5 / 2) := by
  have hlt : ∀ n, 1 ≤ n → n ≠ 4 → normForestCount n < 19 / 8 := fun n hn1 hne4 ↦ by
    by_cases hn80 : n ≤ 80
    · exact normForestCount_lt_nineteen_eighths_1200 hn1 (by omega) hne4
    · exact (normForestCount_le_seventeen_tenths (by omega)).trans_lt (by norm_num)
  refine ⟨normForestCount_four_eq, fun n hn1 ↦ ?_, hlt,
    fun _ hn1 ↦ normForestCount_lt_five_halves hn1⟩
  by_cases hn4 : n = 4
  · subst hn4; rw [normForestCount_four_eq]
  · exact (hlt n hn1 hn4).le

/-! ### Section 5: Effective moments of the component count -/

private theorem eloRat_eq : eloRat = 82666416490601 / 30411275102208 := by
  norm_num [eloRat_def]

private theorem ehiRat_eq : ehiRat = 64836405090667451 / 23851980472320000 := by
  norm_num [ehiRat_def, eloRat_eq]

private theorem thmMean_lower_analytic {n : ℕ} (hn : 651 ≤ n) :
    (14819 / 10 ^ 4 : ℝ) ≤ meanComp n := by
  have hsub : Finset.Icc 1 40 ⊆ Finset.Icc 1 (n - 1) := fun k hk ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩
  have hdrop : 1 + ∑ k ∈ Finset.Icc 1 40, markSigma k n ≤ meanComp n := by
    rw [meanComp_eq_one_add_sum_markSigma (by omega)]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ ↦ markSigma_nonneg k n)
  have hterm : (thmMeanLowerRat : ℝ) ≤ 1 + ∑ k ∈ Finset.Icc 1 40, markSigma k n := by
    rw [thmMeanLowerRat_def]; push_cast
    refine add_le_add le_rfl ?_
    have hcoeff_nn : 0 ≤ (1647767 / 10 ^ 6 : ℝ) / (17 / 10 : ℝ) := by norm_num
    have hsum_step : (∑ k ∈ Finset.Icc (1 : ℕ) 40, (limitKernelLb k : ℝ)) -
          (∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * (limitKernelUb k : ℝ)) / 651 ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) 40, (1 - (k : ℝ) / (n : ℝ)) * limitKernel k := by
      have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsub_le : ∑ k ∈ Finset.Icc (1 : ℕ) 40, (1 - (k : ℝ) / (n : ℝ)) * limitKernel k =
          (∑ k ∈ Finset.Icc (1 : ℕ) 40, limitKernel k) -
            (∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * limitKernel k) / (n : ℝ) := by
        simp_rw [sub_mul, one_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsub_le]
      have h1 : ∑ k ∈ Finset.Icc (1 : ℕ) 40, (limitKernelLb k : ℝ) ≤
          ∑ k ∈ Finset.Icc (1 : ℕ) 40, limitKernel k :=
        Finset.sum_le_sum fun k _ ↦ limitKernelLb_le_limitKernel k
      have h2 : (∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * limitKernel k) / (n : ℝ) ≤
          (∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * (limitKernelUb k : ℝ)) / 651 := by
        have hs_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * limitKernel k :=
          Finset.sum_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg k)
            (limitKernel_pos (Finset.mem_Icc.mp hk).1).le
        have hs_le : ∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * limitKernel k ≤
            ∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * (limitKernelUb k : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (limitKernel_le_limitKernelUb k) (Nat.cast_nonneg k)
        exact (div_le_div_of_nonneg_left hs_nn (by norm_num) hn_r).trans
          (div_le_div_of_nonneg_right hs_le (by norm_num))
      linarith
    have hmain : ((1647767 / 10 ^ 6 : ℝ) / (17 / 10 : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) 40, (1 - (k : ℝ) / (n : ℝ)) * limitKernel k ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) 40, markSigma k n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk1, hk40⟩ := Finset.mem_Icc.mp hk
      rw [markSigma_eq_limitKernel_mul hk1 (by omega)]
      have hrho : 1 ≤ shiftedKernelRatio k n :=
        one_le_shiftedKernelRatio_of_thresh hk1 (by omega) (thmMean_thresh_holds hk1 hk40 hn)
      have ha_lo : (1647767 / 10 ^ 6 : ℝ) ≤ normForestCount (n - k) :=
        normForestCount_ge (by omega)
      have ha_hi : normForestCount n ≤ 17 / 10 := normForestCount_le_seventeen_tenths (by omega)
      have hratio_a : (1647767 / 10 ^ 6 : ℝ) / (17 / 10 : ℝ) ≤
          normForestCount (n - k) / normForestCount n :=
        div_le_div₀ (normForestCount_pos (by omega)).le ha_lo (normForestCount_pos (by omega)) ha_hi
      have hk_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
      have h1k_nn : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
        have hlt1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr hk_lt
        linarith
      have hfac1 : (1 - (k : ℝ) / (n : ℝ)) * limitKernel k ≤
          limitKernel k * (1 - (k : ℝ) / (n : ℝ)) * shiftedKernelRatio k n := by
        rw [mul_comm (limitKernel k)]
        exact le_mul_of_one_le_right
          (mul_nonneg h1k_nn (limitKernel_pos hk1).le) hrho
      have hprod := mul_le_mul hratio_a hfac1
        (mul_nonneg h1k_nn (limitKernel_pos hk1).le)
        (div_nonneg (normForestCount_pos (by omega)).le (normForestCount_pos (by omega)).le)
      linarith [hprod, show ((1647767 / 10 ^ 6 : ℝ) / (17 / 10 : ℝ)) *
          ((1 - (k : ℝ) / (n : ℝ)) * limitKernel k) ≤
          (normForestCount (n - k) / normForestCount n) *
            (limitKernel k * (1 - (k : ℝ) / (n : ℝ)) * shiftedKernelRatio k n) from hprod]
    exact (mul_le_mul_of_nonneg_left hsum_step hcoeff_nn).trans hmain
  have hrat : ((14819 / 10 ^ 4 : ℚ) : ℝ) ≤ (thmMeanLowerRat : ℝ) := by
    exact_mod_cast thmMeanLowerRat_ge
  push_cast at hrat
  exact hrat.trans (hterm.trans hdrop)

private theorem thmMean_upper_analytic {n : ℕ} (hn : 651 ≤ n) :
    meanComp n ≤ 1538952 / 10 ^ 6 := by
  have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 40 ∪ Finset.Ioc 40 (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 40) (Finset.Ioc 40 (n - 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hmean := meanComp_eq_one_add_sum_markSigma (by omega : 1 ≤ n)
  rw [hsplit, Finset.sum_union hdisj] at hmean
  have hhead : ∑ k ∈ Finset.Icc 1 40, markSigma k n ≤ (518390291 : ℝ) / 10 ^ 9 := by
    have hterm : ∑ k ∈ Finset.Icc 1 40, markSigma k n ≤ (thmMeanHeadRat : ℝ) := by
      rw [thmMeanHeadRat_def]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk1, hk40⟩ := Finset.mem_Icc.mp hk
      rw [markSigma_eq_limitKernel_mul hk1 (by omega)]
      have hk_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
      have h1k_nn : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
        have hlt1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr hk_lt
        linarith
      have h1k_le : 1 - (k : ℝ) / (n : ℝ) ≤ 1 := by
        have : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
        linarith
      have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp_le : 5 * (k : ℝ) / (2 * (n : ℝ)) + (k : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2) +
            (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
          ((5 * (k : ℚ) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) + (k : ℚ) ^ 2 / 651 ^ 2 : ℚ) :
            ℝ) := by
        push_cast
        have d1 : 5 * (k : ℝ) / (2 * (n : ℝ)) ≤ 5 * (k : ℝ) / (2 * 651) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        have d2 : (k : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 / (2 * 651 ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        have d3 : (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 / 651 ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        linarith
      have hrho : shiftedKernelRatio k n ≤
          (expPosUb (5 * (k : ℚ) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
            (k : ℚ) ^ 2 / 651 ^ 2) : ℝ) :=
        (shiftedKernelRatio_le_exp hk1 (by omega)).trans
          ((Real.exp_le_exp.mpr hexp_le).trans (exp_le_expPosUb (by positivity)))
      have ha_rat : normForestCount (n - k) / normForestCount n ≤
          (17 / 10 : ℝ) / (1647767 / 10 ^ 6 : ℝ) :=
        div_le_div₀ (by norm_num) (normForestCount_le_seventeen_tenths (by omega))
          (by norm_num) (normForestCount_ge (by omega))
      have hw : limitKernel k ≤ (limitKernelUb k : ℝ) := limitKernel_le_limitKernelUb k
      have hrho_nn : 0 ≤ shiftedKernelRatio k n :=
        (Real.exp_pos _).le.trans ((exp_le_kernelRatio hk1 (by omega)).trans
          (kernelRatio_le_shiftedKernelRatio hk1 (by omega)))
      have hprod1 : limitKernel k * (1 - (k : ℝ) / (n : ℝ)) * shiftedKernelRatio k n ≤
          (limitKernelUb k : ℝ) * (expPosUb (5 * (k : ℚ) / (2 * 651) +
            (k : ℚ) ^ 3 / (2 * 651 ^ 2) + (k : ℚ) ^ 2 / 651 ^ 2) : ℝ) := by
        have hleft : limitKernel k * (1 - (k : ℝ) / (n : ℝ)) ≤ (limitKernelUb k : ℝ) :=
          (mul_le_of_le_one_right (limitKernel_pos hk1).le h1k_le).trans hw
        exact mul_le_mul hleft hrho hrho_nn
          ((mul_nonneg (limitKernel_pos hk1).le h1k_nn).trans hleft)
      have hmark_nn : 0 ≤ limitKernel k * (1 - (k : ℝ) / (n : ℝ)) * shiftedKernelRatio k n :=
        mul_nonneg (mul_nonneg (limitKernel_pos hk1).le h1k_nn) hrho_nn
      have htot := mul_le_mul hprod1 ha_rat
        (div_nonneg (normForestCount_pos (by omega)).le (normForestCount_pos (by omega)).le)
        (hmark_nn.trans hprod1)
      exact htot.trans_eq (by ring)
    have hrat : (thmMeanHeadRat : ℝ) ≤ ((518390291 / 10 ^ 9 : ℚ) : ℝ) := by
      exact_mod_cast thmMeanHeadRat_le
    push_cast at hrat; exact hterm.trans hrat
  have htail : ∑ k ∈ Finset.Ioc 40 (n - 1), markSigma k n ≤ (18251379 : ℝ) / 10 ^ 9 := by
    have h40_half : 40 ≤ n / 2 := by omega
    have hsplit2 : Finset.Ioc 40 (n - 1) = Finset.Ioc 40 (n / 2) ∪ Finset.Ioc (n / 2) (n - 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Ioc 40 (n / 2)) (Finset.Ioc (n / 2) (n - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Ioc] at h1 h2; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio_all : ∀ k, 1 ≤ k → k ≤ n - 1 →
        normForestCount (n - k) / normForestCount n ≤ (5 / 2 : ℝ) / (1647767 / 10 ^ 6 : ℝ) :=
      fun k _ hkn ↦ div_le_div₀ (by norm_num) (normForestCount_le_five_halves (by omega))
        (by norm_num) (normForestCount_ge (by omega))
    have hmid : ∑ k ∈ Finset.Ioc 40 (n / 2), markSigma k n ≤
        ((5 / 2 : ℝ) / (1647767 / 10 ^ 6 : ℝ)) *
          ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi) *
            ∑ k ∈ Finset.Ioc (40 : ℕ) (n / 2), (k : ℝ) ^ (-5 / 2 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk40, hkh⟩ := Finset.mem_Ioc.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ n)]
        linarith [show 2 * (k : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 * k ≤ n)]
      have hnk_rpow := Real.rpow_le_rpow (by positivity) hnk_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hrew : (n : ℝ) ^ (3 / 2 : ℝ) /
          (Real.sqrt (2 * Real.pi) * (k : ℝ) ^ (5 / 2 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) =
          ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) * (k : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [Real.div_rpow hn_pos.le (by norm_num),
          show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hk_pos.le]
        have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        have : (k : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        have : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp
      have hq : peelKernel k n ≤
          ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) * (k : ℝ) ^ (-5 / 2 : ℝ) :=
        (peelKernel_le_stirling (by omega) (by omega)).trans
          ((div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hnk_rpow (by positivity))).trans_eq hrew)
      rw [markSigma_eq_peelKernel_mul (by omega) (by omega)]
      have hmul := mul_le_mul hq (hratio_all k (by omega) (by omega))
        (div_nonneg (normForestCount_pos (by omega)).le (normForestCount_pos (by omega)).le)
        (by positivity)
      exact hmul.trans_eq (by ring)
    have hfar : ∑ k ∈ Finset.Ioc (n / 2) (n - 1), markSigma k n ≤
        ((5 / 2 : ℝ) / (1647767 / 10 ^ 6 : ℝ)) *
          ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 651) *
            ∑ j ∈ Finset.Icc (1 : ℕ) n, (j : ℝ) ^ (-3 / 2 : ℝ)) := by
      have hterm : ∑ k ∈ Finset.Ioc (n / 2) (n - 1), markSigma k n ≤
          ((5 / 2 : ℝ) / (1647767 / 10 ^ 6 : ℝ)) *
            ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 651)) *
            ∑ k ∈ Finset.Ioc (n / 2) (n - 1), ((n - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ioc.mp hk
        have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk_rpow : ((n : ℝ) / 2) ^ (5 / 2 : ℝ) ≤ (k : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [show (n : ℝ) ≤ 2 * (k : ℝ) by exact_mod_cast (by omega : n ≤ 2 * k)])
            (by norm_num)
        have hrew : (n : ℝ) ^ (3 / 2 : ℝ) /
            (Real.sqrt (2 * Real.pi) * ((n : ℝ) / 2) ^ (5 / 2 : ℝ) *
              ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =
            ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * (n : ℝ))) *
              ((n - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [Real.div_rpow hn_pos.le (by norm_num),
            show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hnk_pos.le,
            show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
          have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
          have : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have : (n : ℝ) ≠ 0 := hn_pos.ne'
          have : (2 : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          have : ((n - k : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnk_pos _).ne'
          field_simp
        have hn_ge651 : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hq : peelKernel k n ≤
            ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 651)) *
              ((n - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          have hstep1 := (peelKernel_le_stirling (by omega) hk_hi).trans
            ((div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk_rpow (by positivity)) (by positivity))).trans_eq
              hrew)
          exact hstep1.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hn_ge651 (by positivity))) (by positivity))
        rw [markSigma_eq_peelKernel_mul (by omega) hk_hi]
        have hmul := mul_le_mul hq (hratio_all k (by omega) hk_hi)
          (div_nonneg (normForestCount_pos (by omega)).le (normForestCount_pos (by omega)).le)
          (by positivity)
        exact hmul.trans_eq (by ring)
      have hinj : ∑ k ∈ Finset.Ioc (n / 2) (n - 1), ((n - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) =
          ∑ j ∈ Finset.Icc 1 (n - (n / 2 + 1)), (j : ℝ) ^ (-3 / 2 : ℝ) :=
        Finset.sum_nbij (fun k ↦ n - k)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hk).2; omega,
            by have := (Finset.mem_Ioc.mp hk).1; omega⟩)
          (fun k₁ hk₁ k₂ hk₂ hEq ↦ by
            have := (Finset.mem_Ioc.mp hk₁).2; have := (Finset.mem_Ioc.mp hk₂).2
            dsimp only at hEq; omega)
          (fun j hj ↦ ⟨n - j, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
            ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
              by have := (Finset.mem_Icc.mp hj).1; omega⟩),
            by dsimp only; have := (Finset.mem_Icc.mp hj).2; omega⟩)
          (fun _ _ ↦ rfl)
      have hreindex : ∑ k ∈ Finset.Ioc (n / 2) (n - 1), ((n - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [hinj]; exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
          (fun _ _ _ ↦ by positivity)
      refine hterm.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hreindex (by positivity)) (by positivity)
    have hmid_tail_eq :
        ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi) *
            ∑ k ∈ Finset.Ioc (40 : ℕ) (n / 2), (k : ℝ) ^ (-5 / 2 : ℝ)) +
          ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 651) *
            ∑ j ∈ Finset.Icc (1 : ℕ) n, (j : ℝ) ^ (-3 / 2 : ℝ)) ≤
        (invSqrtTwoPiHi : ℝ) * ((sqrtHi 8 : ℝ) * (tailPow52Ub 40 : ℝ) +
          (sqrtHi 32 : ℝ) * (zeta32Ub : ℝ) / 651) := by
      have hpi := one_div_sqrt_two_pi_le_invSqrtTwoPiHi
      have hs8 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (sqrtHi 8 : ℝ) := by
        have heq : (2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact heq.trans_le (sqrt_le_sqrtHi_of_pos (q := 8) (sqrtLo_pos (by norm_num)))
      have hs32 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (sqrtHi 32 : ℝ) := by
        have heq : (2 : ℝ) ^ (5 / 2 : ℝ) = Real.sqrt (32 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact heq.trans_le (sqrt_le_sqrtHi_of_pos (q := 32) (sqrtLo_pos (by norm_num)))
      have hpow52 := sum_Ioc_rpow_neg_five_halves_le_tailPow52Ub (a := 40) (N := n / 2)
        (by omega) (sqrtLo_pos (by norm_num))
      have hz32 := sum_Icc_rpow_neg_three_halves_le_zeta32Ub n
      have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) *
            (∑ k ∈ Finset.Ioc (40 : ℕ) (n / 2), (k : ℝ) ^ (-5 / 2 : ℝ)) ≤
          (sqrtHi 8 : ℝ) * (tailPow52Ub 40 : ℝ) :=
        mul_le_mul hs8 hpow52 (Finset.sum_nonneg fun _ _ ↦ by positivity)
          ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ)).trans hs8)
      have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) n, (j : ℝ) ^ (-3 / 2 : ℝ)) / 651 ≤
          (sqrtHi 32 : ℝ) * (zeta32Ub : ℝ) / 651 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hs32 hz32 (Finset.sum_nonneg fun _ _ ↦ by positivity)
            ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ)).trans hs32))
          (by norm_num)
      have hrew : ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi) *
            ∑ k ∈ Finset.Ioc (40 : ℕ) (n / 2), (k : ℝ) ^ (-5 / 2 : ℝ)) +
          ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 651) *
            ∑ j ∈ Finset.Icc (1 : ℕ) n, (j : ℝ) ^ (-3 / 2 : ℝ)) =
          (1 / Real.sqrt (2 * Real.pi)) *
            ((2 : ℝ) ^ (3 / 2 : ℝ) *
              (∑ k ∈ Finset.Ioc (40 : ℕ) (n / 2), (k : ℝ) ^ (-5 / 2 : ℝ)) +
              (2 : ℝ) ^ (5 / 2 : ℝ) *
                (∑ j ∈ Finset.Icc (1 : ℕ) n, (j : ℝ) ^ (-3 / 2 : ℝ)) / 651) := by ring
      rw [hrew]
      exact mul_le_mul hpi (by linarith)
        (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
          (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
            (by norm_num)))
        ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi)).trans hpi)
    have htot : ∑ k ∈ Finset.Ioc 40 (n - 1), markSigma k n ≤ (thmMeanTailRat : ℝ) := by
      rw [hsplit2, Finset.sum_union hdisj2]
      have hsum_le := add_le_add hmid hfar
      rw [← mul_add] at hsum_le
      refine hsum_le.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hmid_tail_eq
        (by norm_num : (0 : ℝ) ≤ (5 / 2 : ℝ) / (1647767 / 10 ^ 6 : ℝ))
      refine hmul.trans_eq ?_
      rw [thmMeanTailRat_def]; push_cast; ring
    have hrat : (thmMeanTailRat : ℝ) ≤ ((18251379 / 10 ^ 9 : ℚ) : ℝ) := by
      exact_mod_cast thmMeanTailRat_le
    push_cast at hrat; exact htot.trans hrat
  linarith

/-- Theorem 5.2 (`\label{thm:mean}`): $1.4819 \le \mathbf{E}[c_n] \le 1.538952$ for every
$n \ge 651$. -/
theorem meanComp_ge_and_le {n : ℕ} (hn : 651 ≤ n) :
    (14819 / 10 ^ 4 : ℝ) ≤ meanComp n ∧ meanComp n ≤ 1538952 / 10 ^ 6 :=
  ⟨thmMean_lower_analytic hn, thmMean_upper_analytic hn⟩

/-- Corollary 5.3 (`\label{cor:M}`): $\mathbf{E}[c_j] \le 1.5604$ for every $j \ge 41$. -/
theorem meanComp_le_tail {j : ℕ} (hj : 41 ≤ j) : meanComp j ≤ 15604 / 10 ^ 4 := by
  by_cases hj700 : j ≤ 700
  · exact meanComp_le_tail_700 hj hj700
  · have h := thmMean_upper_analytic (by omega : 651 ≤ j)
    linarith only [h]

/-- Forced split at $K = 40$ for Corollary 5.3 (`\label{cor:M}`):
$\mathbf{E}[c_{40}] > 1.5604$, together with the nine-decimal enclosures at $40$ and $41$. -/
theorem meanComp_forty_gt :
    (15604 / 10 ^ 4 : ℝ) < meanComp 40 ∧
      ((1561838942 / 10 ^ 9 : ℝ) < meanComp 40 ∧ meanComp 40 < 1561838943 / 10 ^ 9) ∧
      ((1560354926 / 10 ^ 9 : ℝ) < meanComp 41 ∧ meanComp 41 < 1560354927 / 10 ^ 9) :=
  ⟨meanComp_forty_bounds.2.2, ⟨meanComp_forty_bounds.1, meanComp_forty_bounds.2.1⟩,
    meanComp_forty_one_bounds⟩

private def listIdxSumQ (f : ℕ → ℕ → ℕ → ℚ) : ℕ → List (ℕ × ℕ) → ℚ
  | _, [] => 0
  | k, p :: ps => f k p.1 p.2 + listIdxSumQ f (k + 1) ps

private theorem listIdxSumQ_eq_sum_range (f : ℕ → ℕ → ℕ → ℚ) (k : ℕ) (ps : List (ℕ × ℕ)) :
    listIdxSumQ f k ps =
      ∑ i ∈ Finset.range ps.length, f (k + i) (ps.getD i (0, 0)).1 (ps.getD i (0, 0)).2 := by
  induction ps generalizing k with
  | nil => simp [listIdxSumQ]
  | cons p ps ih =>
    simp only [listIdxSumQ, List.length_cons, Finset.sum_range_succ', ih (k + 1), add_zero,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + (i + 1) = k + 1 + i by omega]

private theorem listIdxSumQ_append (f : ℕ → ℕ → ℕ → ℚ) (k : ℕ) (xs ys : List (ℕ × ℕ)) :
    listIdxSumQ f k (xs ++ ys) =
      listIdxSumQ f k xs + listIdxSumQ f (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [listIdxSumQ]
  | cons x xs ih =>
    simp only [List.cons_append, listIdxSumQ, ih (k + 1), List.length_cons]
    rw [show k + 1 + xs.length = k + (xs.length + 1) by omega, add_assoc]

private theorem sum_Icc_one_getD_pair (n : ℕ) (L₁ L₂ : List ℕ)
    (hL₁ : L₁.length = n + 1) (hL₂ : L₂.length = n + 1) (f : ℕ → ℕ → ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 1 n, f j (L₁.getD j 0) (L₂.getD j 0) =
      listIdxSumQ f 1 (L₁.tail.zip L₂.tail) := by
  have h1 : L₁.tail.length = n := by rw [List.length_tail, hL₁]; omega
  have h2 : L₂.tail.length = n := by rw [List.length_tail, hL₂]; omega
  have hz : (L₁.tail.zip L₂.tail).length = n := by rw [List.length_zip, h1, h2, min_self]
  rw [listIdxSumQ_eq_sum_range, hz]
  have hrange : ∑ j ∈ Finset.Icc 1 n, f j (L₁.getD j 0) (L₂.getD j 0) =
      ∑ i ∈ Finset.range n, f (1 + i) (L₁.getD (1 + i) 0) (L₂.getD (1 + i) 0) := by
    clear hL₁ hL₂ h1 h2 hz
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
      congr 1; rw [add_comm 1 m]
  rw [hrange]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hi_z : i < (L₁.tail.zip L₂.tail).length := hz ▸ hi_lt
  have hi_t1 : i < L₁.tail.length := h1 ▸ hi_lt
  have hi_t2 : i < L₂.tail.length := h2 ▸ hi_lt
  have hzip_get : (L₁.tail.zip L₂.tail).getD i (0, 0) =
      (L₁.tail.getD i 0, L₂.tail.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_z,
      List.getElem?_eq_getElem hi_t1, List.getElem?_eq_getElem hi_t2, Option.getD_some,
      List.getElem_zip]
  have ht1 : L₁.tail.getD i 0 = L₁.getD (1 + i) 0 := by
    cases L₁ with
    | nil => simp at hL₁
    | cons _ _ => simp [add_comm 1 i]
  have ht2 : L₂.tail.getD i 0 = L₂.getD (1 + i) 0 := by
    cases L₂ with
    | nil => simp at hL₂
    | cons _ _ => simp [add_comm 1 i]
  rw [hzip_get, ht1, ht2]

/-- Rational exponential upper bound for the shifted kernel ratio $\rho_k(n)$ at threshold
$n_0 = 651$ for $1 \le k \le 40$. -/
def expP40 (k : ℕ) : ℚ :=
  ceilRat (expFracUb ((5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
    (k : ℚ) ^ 2 / 651 ^ 2)) (10 ^ 40)

/-- Unfolding identity for `expP40`. -/
theorem expP40_def (k : ℕ) :
    expP40 k = ceilRat (expFracUb ((5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
      (k : ℚ) ^ 2 / 651 ^ 2)) (10 ^ 40) := by rfl

private theorem expP40_eq_expPosUb {k : ℕ} (hk : k ≤ 40) :
    expPosUb ((5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
      (k : ℚ) ^ 2 / 651 ^ 2) = expP40 k := by
  have hkq : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hkq40 : (k : ℚ) ≤ 40 := by exact_mod_cast hk
  have hx0 : 0 ≤ (5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
      (k : ℚ) ^ 2 / 651 ^ 2 := by positivity
  have hx1 : (5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
      (k : ℚ) ^ 2 / 651 ^ 2 < 1 := by nlinarith
  have hfl : ⌊(5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
      (k : ℚ) ^ 2 / 651 ^ 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hx1⟩
  rw [expPosUb_def, hfl, expP40]; simp

/-- Sign-split rational majorant for the $j$-th head term
$\rho_j(n) \frac{A(j)}{j! e^j} (\mathbf{E}[c_j] - M')$ at threshold $n_0 = 651$. -/
def secMomTerm (M' : ℚ) (j a sc : ℕ) : ℚ :=
  let diff : ℚ := (sc : ℚ) / (a : ℚ) - M'
  let vUb : ℚ := (a : ℚ) * expNegUb (j : ℚ) / (j.factorial : ℚ)
  let vLb : ℚ := (a : ℚ) * expNegLb (j : ℚ) / (j.factorial : ℚ)
  if diff ≤ 0 then vLb * diff else expP40 j * vUb * diff

/-- Unfolding identity for `secMomTerm`. -/
theorem secMomTerm_def (M' : ℚ) (j a sc : ℕ) :
    secMomTerm M' j a sc =
      if (sc : ℚ) / (a : ℚ) - M' ≤ 0 then
        ((a : ℚ) * expNegLb (j : ℚ) / (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')
      else
        expP40 j * ((a : ℚ) * expNegUb (j : ℚ) / (j.factorial : ℚ)) *
          ((sc : ℚ) / (a : ℚ) - M') := by rfl

private theorem listIdxSumQ_eval_eq (M' : ℚ) (k : ℕ) (ps : List (ℕ × ℕ)) :
    listIdxSumQ (secMomTerm M') k ps =
      listIdxSumQ (fun j a sc ↦
        if (sc : ℚ) / (a : ℚ) - M' ≤ 0 then
          ((a : ℚ) * floorRat (1 / ceilRat (ehiRat ^ j) (10 ^ 40)) (10 ^ 40) /
            (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')
        else
          ceilRat (expFracUb ((5 * (j : ℚ)) / (2 * 651) + (j : ℚ) ^ 3 / (2 * 651 ^ 2) +
            (j : ℚ) ^ 2 / 651 ^ 2)) (10 ^ 40) *
            ((a : ℚ) * ceilRat (1 / floorRat (eloRat ^ j) (10 ^ 40)) (10 ^ 40) /
              (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')) k ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    simp only [listIdxSumQ]
    congr 1
    · rw [secMomTerm_def, expP40_def, expNegLb_def, expNegUb_def, expPosUb_natCast,
        expPosLb_natCast]
    · exact ih (k + 1)

private theorem listIdxSumQ_eval_pairs (M' : ℚ) (k : ℕ) (ps : List (ℕ × ℕ)) (ub : ℚ)
    (h : listIdxSumQ (fun j a sc ↦
        if (sc : ℚ) / (a : ℚ) - M' ≤ 0 then
          ((a : ℚ) * floorRat (1 / ceilRat (ehiRat ^ j) (10 ^ 40)) (10 ^ 40) /
            (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')
        else
          ceilRat (expFracUb ((5 * (j : ℚ)) / (2 * 651) + (j : ℚ) ^ 3 / (2 * 651 ^ 2) +
            (j : ℚ) ^ 2 / 651 ^ 2)) (10 ^ 40) *
            ((a : ℚ) * ceilRat (1 / floorRat (eloRat ^ j) (10 ^ 40)) (10 ^ 40) /
              (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')) k ps ≤ ub) :
    listIdxSumQ (secMomTerm M') k ps ≤ ub := by
  rwa [listIdxSumQ_eval_eq]

private theorem listIdxSumQ_eval_pairs_ge (M' : ℚ) (k : ℕ) (ps : List (ℕ × ℕ)) (lb : ℚ)
    (h : lb ≤ listIdxSumQ (fun j a sc ↦
        if (sc : ℚ) / (a : ℚ) - M' ≤ 0 then
          ((a : ℚ) * floorRat (1 / ceilRat (ehiRat ^ j) (10 ^ 40)) (10 ^ 40) /
            (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')
        else
          ceilRat (expFracUb ((5 * (j : ℚ)) / (2 * 651) + (j : ℚ) ^ 3 / (2 * 651 ^ 2) +
            (j : ℚ) ^ 2 / 651 ^ 2)) (10 ^ 40) *
            ((a : ℚ) * ceilRat (1 / floorRat (eloRat ^ j) (10 ^ 40)) (10 ^ 40) /
              (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')) k ps) :
    lb ≤ listIdxSumQ (secMomTerm M') k ps := by
  rwa [listIdxSumQ_eval_eq]

private theorem secMomTerm_chunk_le (M' : ℚ) (k s m : ℕ) (ub : ℚ)
    (h : listIdxSumQ (fun j a sc ↦
        if (sc : ℚ) / (a : ℚ) - M' ≤ 0 then
          ((a : ℚ) * floorRat (1 / ceilRat (ehiRat ^ j) (10 ^ 40)) (10 ^ 40) /
            (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M')
        else
          ceilRat (expFracUb ((5 * (j : ℚ)) / (2 * 651) + (j : ℚ) ^ 3 / (2 * 651 ^ 2) +
            (j : ℚ) ^ 2 / 651 ^ 2)) (10 ^ 40) *
            ((a : ℚ) * ceilRat (1 / floorRat (eloRat ^ j) (10 ^ 40)) (10 ^ 40) /
              (j.factorial : ℚ)) * ((sc : ℚ) / (a : ℚ) - M'))
        k ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop s).take m) ≤ ub) :
    listIdxSumQ (secMomTerm M') k
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop s).take m) ≤ ub :=
  listIdxSumQ_eval_pairs M' k _ ub h

private theorem secMomTerm_15604_chunk1 :
    listIdxSumQ (secMomTerm (15604 / 10 ^ 4)) 1
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 0).take 10) ≤
      -1885703723 / 10 ^ 10 := by
  refine secMomTerm_chunk_le _ 1 0 10 _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_zero, listIdxSumQ,
    expFracUb_def, expFracLb_def]; norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem secMomTerm_15604_chunk2 :
    listIdxSumQ (secMomTerm (15604 / 10 ^ 4)) 11
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 10).take 10) ≤
      1114297649 / 10 ^ 12 := by
  refine secMomTerm_chunk_le _ 11 10 10 _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero,
    listIdxSumQ, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem secMomTerm_15604_chunk3 :
    listIdxSumQ (secMomTerm (15604 / 10 ^ 4)) 21
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20).take 10) ≤
      103508955 / 10 ^ 12 := by
  refine secMomTerm_chunk_le _ 21 20 10 _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero,
    listIdxSumQ, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem secMomTerm_15604_chunk4 :
    listIdxSumQ (secMomTerm (15604 / 10 ^ 4)) 31
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 30).take 10) ≤
      12345091 / 10 ^ 12 := by
  refine secMomTerm_chunk_le _ 31 30 10 _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero,
    listIdxSumQ, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem thmSecondMoment_head_rat_le :
    ∑ j ∈ Finset.Icc 1 40, secMomTerm (15604 / 10 ^ 4) j (smallForestCount j) (smallSumComp j) ≤
      -1873399 / 10 ^ 7 := by
  have hsmall : ∀ j ∈ Finset.Icc 1 40,
      smallForestCount j = (smallForestTable.take 41).getD j 0 := fun j hj ↦ by
    have hj40 : j ≤ 40 := (Finset.mem_Icc.mp hj).2
    rw [smallForestCount_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  have hlen41 : (smallForestTable.take 41).length = 41 := by
    rw [smallForestTable_def]; decide
  have hlen_sc : smallSumCompTable.length = 41 := by
    rw [smallSumCompTable_def]; decide
  have hrew : ∑ j ∈ Finset.Icc 1 40,
      secMomTerm (15604 / 10 ^ 4) j (smallForestCount j) (smallSumComp j) =
      listIdxSumQ (secMomTerm (15604 / 10 ^ 4)) 1
        ((smallForestTable.take 41).tail.zip smallSumCompTable.tail) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hsmall j hj, smallSumComp_def]]
    exact sum_Icc_one_getD_pair 40 (smallForestTable.take 41) smallSumCompTable
      hlen41 hlen_sc (secMomTerm (15604 / 10 ^ 4))
  have hpart : (smallForestTable.take 41).tail.zip smallSumCompTable.tail =
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 0).take 10 ++
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 10).take 10 ++
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20).take 10 ++
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 30).take 10)) := by
    rw [smallForestTable_def, smallSumCompTable_def]; decide
  have hl1 :
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 0).take 10).length =
        10 := by
    rw [smallForestTable_def, smallSumCompTable_def]; decide
  have hl2 :
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 10).take 10).length =
        10 := by
    rw [smallForestTable_def, smallSumCompTable_def]; decide
  have hl3 :
      ((((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20).take 10).length =
        10 := by
    rw [smallForestTable_def, smallSumCompTable_def]; decide
  rw [hrew, hpart, listIdxSumQ_append, listIdxSumQ_append, listIdxSumQ_append, hl1, hl2, hl3]
  linarith [secMomTerm_15604_chunk1, secMomTerm_15604_chunk2, secMomTerm_15604_chunk3,
    secMomTerm_15604_chunk4]

private theorem tail_elimination_head_bound (M' : ℚ) {n : ℕ} (hn : 651 ≤ n) :
    ∑ j ∈ Finset.Icc 1 40,
      shiftedKernelRatio j n * forestEgfTerm j * (meanComp j - (M' : ℝ)) ≤
      ((∑ j ∈ Finset.Icc 1 40, secMomTerm M' j (smallForestCount j) (smallSumComp j) : ℚ) : ℝ) := by
  push_cast
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨hj1, hj40⟩ := Finset.mem_Icc.mp hj
  have hAj : smallForestCount j = forestCount j := smallForestCount_eq (by omega)
  have hSj : smallSumComp j = sumComp j := smallSumComp_eq hj40
  have hdiff_eq : ((((smallSumComp j : ℚ) / (smallForestCount j : ℚ) - M' : ℚ) : ℝ)) =
      meanComp j - (M' : ℝ) := by
    rw [meanComp_eq_div, hAj, hSj]; push_cast; rfl
  have hrho_lo : 1 ≤ shiftedKernelRatio j n :=
    one_le_shiftedKernelRatio_of_thresh hj1 (by omega) (thmMean_thresh_holds hj1 hj40 hn)
  have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_le : 5 * (j : ℝ) / (2 * (n : ℝ)) + (j : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2) +
        (j : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      ((5 * (j : ℚ) / (2 * 651) + (j : ℚ) ^ 3 / (2 * 651 ^ 2) + (j : ℚ) ^ 2 / 651 ^ 2 : ℚ) :
        ℝ) := by
    push_cast
    have d1 : 5 * (j : ℝ) / (2 * (n : ℝ)) ≤ 5 * (j : ℝ) / (2 * 651) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have d2 : (j : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2) ≤ (j : ℝ) ^ 3 / (2 * 651 ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have d3 : (j : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 / 651 ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    linarith
  have hrho_hi : shiftedKernelRatio j n ≤ (expP40 j : ℝ) := by
    rw [← expP40_eq_expPosUb hj40]
    exact (shiftedKernelRatio_le_exp hj1 (by omega)).trans
      ((Real.exp_le_exp.mpr hexp_le).trans (exp_le_expPosUb (by positivity)))
  have hv_lo : (((smallForestCount j : ℚ) * expNegLb (j : ℚ) / (j.factorial : ℚ) : ℚ) : ℝ) ≤
      forestEgfTerm j := by
    rw [forestEgfTerm_def, hAj]; push_cast
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using expNegLb_le_exp_neg (Nat.cast_nonneg j))
        (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hv_hi : forestEgfTerm j ≤
      (((smallForestCount j : ℚ) * expNegUb (j : ℚ) / (j.factorial : ℚ) : ℚ) : ℝ) := by
    rw [forestEgfTerm_def, hAj]; push_cast
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using exp_neg_le_expNegUb (Nat.cast_nonneg j))
        (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  rw [secMomTerm]
  split_ifs with hdiff
  · have hdiff_r : meanComp j - (M' : ℝ) ≤ 0 := by rw [← hdiff_eq]; exact_mod_cast hdiff
    have hprod : (((smallForestCount j : ℚ) * expNegLb (j : ℚ) / (j.factorial : ℚ) : ℚ) : ℝ) ≤
        shiftedKernelRatio j n * forestEgfTerm j :=
      hv_lo.trans (le_mul_of_one_le_left (forestEgfTerm_pos j).le hrho_lo)
    rw [Rat.cast_mul, hdiff_eq]
    exact mul_le_mul_of_nonpos_right hprod hdiff_r
  · have hdiff_r : 0 ≤ meanComp j - (M' : ℝ) := by
      rw [← hdiff_eq]; exact_mod_cast le_of_not_ge hdiff
    have hprod : shiftedKernelRatio j n * forestEgfTerm j ≤
        (expP40 j : ℝ) *
          (((smallForestCount j : ℚ) * expNegUb (j : ℚ) / (j.factorial : ℚ) : ℚ) : ℝ) :=
      mul_le_mul hrho_hi hv_hi (forestEgfTerm_pos j).le ((by positivity : (0 : ℝ) ≤ 1).trans
        (hrho_lo.trans hrho_hi))
    rw [Rat.cast_mul, Rat.cast_mul, hdiff_eq]
    exact mul_le_mul_of_nonneg_right hprod hdiff_r

private theorem tail_elimination_general {n : ℕ} (hn : 651 ≤ n) {M' : ℚ}
    (hTail : ∀ j, 41 ≤ j → j ≤ n - 1 → meanComp j ≤ (M' : ℝ)) :
    secondMomentComp n ≤
      ((((∑ j ∈ Finset.Icc 1 40, secMomTerm M' j (smallForestCount j) (smallSumComp j) : ℚ) -
        M') : ℚ) : ℝ) / normForestCount n + ((M' : ℝ) + 1) * meanComp n := by
  have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 40 ∪ Finset.Ioc 40 (n - 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 40) (Finset.Ioc 40 (n - 1)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsec := secondMomentComp_eq_falling_add_meanComp n
  rw [forestExpect_compFalling_eq_sum_markTau (by omega), hsplit, Finset.sum_union hdisj] at hsec
  have htail_le : ∑ j ∈ Finset.Ioc 40 (n - 1), markTau j n * meanComp j ≤
      (M' : ℝ) * ∑ j ∈ Finset.Ioc 40 (n - 1), markTau j n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj41, hjn⟩ := Finset.mem_Ioc.mp hj
    exact (mul_le_mul_of_nonneg_left (hTail j (by omega) hjn) (markTau_nonneg j n)).trans_eq
      (mul_comm _ _)
  have htau_tail : ∑ j ∈ Finset.Ioc 40 (n - 1), markTau j n =
      (meanComp n - 1 / normForestCount n) - ∑ j ∈ Finset.Icc 1 40, markTau j n := by
    have hs := markTau_sum_Icc_one_eq (by omega : 1 ≤ n)
    rw [hsplit, Finset.sum_union hdisj] at hs
    linarith
  have hhead_id :
      (∑ j ∈ Finset.Icc 1 40, markTau j n * meanComp j) +
        (M' : ℝ) * ((meanComp n - 1 / normForestCount n) -
          ∑ j ∈ Finset.Icc 1 40, markTau j n) =
      (∑ j ∈ Finset.Icc 1 40, markTau j n * (meanComp j - (M' : ℝ)) -
        (M' : ℝ) / normForestCount n) + (M' : ℝ) * meanComp n := by
    rw [mul_sub, mul_sub, Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (M' : ℝ) (markTau _ n)]
    ring
  have hhead_rew :
      (∑ j ∈ Finset.Icc 1 40, markTau j n * (meanComp j - (M' : ℝ)) -
          (M' : ℝ) / normForestCount n) =
        ((∑ j ∈ Finset.Icc 1 40,
            shiftedKernelRatio j n * forestEgfTerm j * (meanComp j - (M' : ℝ)) - (M' : ℝ)) /
          normForestCount n) := by
    rw [sub_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj40⟩ := Finset.mem_Icc.mp hj
    rw [markTau_eq_shiftedKernelRatio_mul hj1 (by omega)]
    ring
  have h1 : secondMomentComp n ≤
      (∑ j ∈ Finset.Icc 1 40, markTau j n * meanComp j) +
        (M' : ℝ) * ∑ j ∈ Finset.Ioc 40 (n - 1), markTau j n + meanComp n := by
    rw [hsec]; linarith [htail_le]
  rw [htau_tail, hhead_id, hhead_rew] at h1
  have hnum_le := tail_elimination_head_bound M' hn
  have hdiv_le :
      ((∑ j ∈ Finset.Icc 1 40,
            shiftedKernelRatio j n * forestEgfTerm j * (meanComp j - (M' : ℝ)) - (M' : ℝ)) /
          normForestCount n) ≤
      ((((∑ j ∈ Finset.Icc 1 40, secMomTerm M' j (smallForestCount j) (smallSumComp j) : ℚ) -
          M') : ℚ) : ℝ) / normForestCount n := by
    rw [Rat.cast_sub]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hnum_le (M' : ℝ))
      (normForestCount_pos (by omega : 1 ≤ n)).le
  linarith [h1, hdiv_le,
    show ((M' : ℝ) + 1) * meanComp n = (M' : ℝ) * meanComp n + meanComp n by ring]

/-- Theorem 5.4 (`\label{thm:secondmoment}`): $\mathbf{E}[c_n^2] \le 2.9123$ for every
$n \ge 651$, with verified forty-term certificate $U = -0.1873399$ and
$\frac{U - M}{17/10} + (M + 1) B = \frac{30942660571}{10625000000} \le 2.9123$. -/
theorem secondMomentComp_le {n : ℕ} (hn : 651 ≤ n) : secondMomentComp n ≤ 29123 / 10 ^ 4 := by
  have hgen := tail_elimination_general hn (M' := 15604 / 10 ^ 4)
    fun j hj41 _ ↦ by
      have h := meanComp_le_tail hj41
      norm_num at h ⊢; exact h
  have hM_eq : ((15604 / 10 ^ 4 : ℚ) : ℝ) = (15604 / 10 ^ 4 : ℝ) := by norm_num
  rw [hM_eq] at hgen
  have hU_rat := thmSecondMoment_head_rat_le
  have hUM_neg :
      ((((∑ j ∈ Finset.Icc 1 40,
          secMomTerm (15604 / 10 ^ 4) j (smallForestCount j) (smallSumComp j) : ℚ) -
          15604 / 10 ^ 4 : ℚ) : ℝ)) ≤
        (-1873399 / 10 ^ 7 : ℝ) - (15604 / 10 ^ 4 : ℝ) := by
    rw [Rat.cast_sub, hM_eq]
    have hU_r : ((∑ j ∈ Finset.Icc 1 40,
        secMomTerm (15604 / 10 ^ 4) j (smallForestCount j) (smallSumComp j) : ℚ) : ℝ) ≤
        (-1873399 / 10 ^ 7 : ℝ) := by
      have hq : ((∑ j ∈ Finset.Icc 1 40,
          secMomTerm (15604 / 10 ^ 4) j (smallForestCount j) (smallSumComp j) : ℚ) : ℝ) ≤
          ((-1873399 / 10 ^ 7 : ℚ) : ℝ) := Rat.cast_le.mpr hU_rat
      simpa using hq
    linarith
  have ha_pos : 0 < normForestCount n := normForestCount_pos (by omega)
  have ha_le := normForestCount_le_seventeen_tenths (by omega : 81 ≤ n)
  have hdiv_neg : ((-1873399 / 10 ^ 7 : ℝ) - 15604 / 10 ^ 4) / normForestCount n ≤
      ((-1873399 / 10 ^ 7 : ℝ) - 15604 / 10 ^ 4) / (17 / 10 : ℝ) :=
    (div_le_div_iff₀ ha_pos (by norm_num)).mpr (by nlinarith)
  have hB : meanComp n ≤ 1538952 / 10 ^ 6 := thmMean_upper_analytic hn
  have h1 := div_le_div_of_nonneg_right hUM_neg ha_pos.le
  have h2 := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ (15604 / 10 ^ 4 : ℝ) + 1)
  have hval : ((-1873399 / 10 ^ 7 : ℝ) - 15604 / 10 ^ 4) / (17 / 10 : ℝ) +
      ((15604 / 10 ^ 4 : ℝ) + 1) * (1538952 / 10 ^ 6) = 30942660571 / 10625000000 := by
    norm_num
  have hle_29123 : (30942660571 / 10625000000 : ℝ) ≤ 29123 / 10 ^ 4 := by norm_num
  linarith

/-- Rational tail-elimination second-moment majorant at $n_0 = 651$ as a function of the
uniform tail bound $M'$. -/
noncomputable def tailElimMajorantAt651Rat (M' : ℚ) : ℚ :=
  let U := ∑ j ∈ Finset.Icc 1 40, secMomTerm M' j (smallForestCount j) (smallSumComp j)
  (U - M') / (17 / 10) + (M' + 1) * (1538952 / 10 ^ 6)

/-- Unfolding identity for `tailElimMajorantAt651Rat`. -/
theorem tailElimMajorantAt651Rat_def (M' : ℚ) :
    tailElimMajorantAt651Rat M' =
      ((∑ j ∈ Finset.Icc 1 40, secMomTerm M' j (smallForestCount j) (smallSumComp j)) - M') /
        (17 / 10) + (M' + 1) * (1538952 / 10 ^ 6) := by rfl

private theorem tailElimMajorant_eval (M' : ℚ) :
    tailElimMajorantAt651Rat M' =
      (listIdxSumQ (secMomTerm M') 1 ((smallForestTable.take 41).tail.zip smallSumCompTable.tail) -
        M') / (17 / 10) + (M' + 1) * (1538952 / 10 ^ 6) := by
  have hsmall : ∀ j ∈ Finset.Icc 1 40,
      smallForestCount j = (smallForestTable.take 41).getD j 0 := fun j hj ↦ by
    have hj40 : j ≤ 40 := (Finset.mem_Icc.mp hj).2
    rw [smallForestCount_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  have hlen41 : (smallForestTable.take 41).length = 41 := by
    rw [smallForestTable_def]; decide
  have hlen_sc : smallSumCompTable.length = 41 := by
    rw [smallSumCompTable_def]; decide
  have hsum : ∑ j ∈ Finset.Icc 1 40, secMomTerm M' j (smallForestCount j) (smallSumComp j) =
      listIdxSumQ (secMomTerm M') 1
        ((smallForestTable.take 41).tail.zip smallSumCompTable.tail) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hsmall j hj, smallSumComp_def]]
    exact sum_Icc_one_getD_pair 40 (smallForestTable.take 41) smallSumCompTable
      hlen41 hlen_sc (secMomTerm M')
  rw [tailElimMajorantAt651Rat_def, hsum]

private theorem tailElim_16971_part1 :
    listIdxSumQ (secMomTerm (16971 / 10 ^ 4)) 1
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).take 20) ≤
      -27581155 / 10 ^ 8 := by
  refine listIdxSumQ_eval_pairs _ 1 _ _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, listIdxSumQ, expFracUb_def,
    expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem tailElim_16971_part2 :
    listIdxSumQ (secMomTerm (16971 / 10 ^ 4)) 21
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20) ≤
      -347608 / 10 ^ 9 := by
  refine listIdxSumQ_eval_pairs _ 21 _ _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero,
    listIdxSumQ, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem tailElim_16972_part1 :
    -27587616 / 10 ^ 8 ≤
      listIdxSumQ (secMomTerm (16972 / 10 ^ 4)) 1
        (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).take 20) := by
  refine listIdxSumQ_eval_pairs_ge _ 1 _ _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, listIdxSumQ, expFracUb_def,
    expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem tailElim_16972_part2 :
    -347939 / 10 ^ 9 ≤
      listIdxSumQ (secMomTerm (16972 / 10 ^ 4)) 21
        (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20) := by
  refine listIdxSumQ_eval_pairs_ge _ 21 _ _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero,
    listIdxSumQ, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem tailElim_2_part1 :
    listIdxSumQ (secMomTerm 2) 1
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).take 20) ≤
      -4709197 / 10 ^ 7 := by
  refine listIdxSumQ_eval_pairs _ 1 _ _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, listIdxSumQ, expFracUb_def,
    expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

private theorem tailElim_2_part2 :
    listIdxSumQ (secMomTerm 2) 21
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20) ≤
      -134624 / 10 ^ 8 := by
  refine listIdxSumQ_eval_pairs _ 21 _ _ ?_
  rw [smallForestTable_def, smallSumCompTable_def]; simp only [List.take_succ_cons, List.take_zero,
    List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero,
    listIdxSumQ, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq, ehiRat_eq, floorRat_def, ceilRat_def]

/-- Finite-$n = 651$ tightness comparison of the Remark 5.5 (`\label{rem:tight}`) majorants:
at $n_0 = 651$, `M' = 1.6971` gives bound $\le 2.99$, `M' = 1.6972` gives bound $> 2.99$, and
the crude bound `M' = 2` gives $\le 3.1626$. -/
theorem remark_tight_finite_n651 :
    ((tailElimMajorantAt651Rat (16971 / 10 ^ 4) : ℝ) ≤ 299 / 100) ∧
    ((299 / 100 : ℝ) < (tailElimMajorantAt651Rat (16972 / 10 ^ 4) : ℝ)) ∧
    ((tailElimMajorantAt651Rat 2 : ℝ) ≤ 31626 / 10 ^ 4) := by
  have hpart : (smallForestTable.take 41).tail.zip smallSumCompTable.tail =
      ((smallForestTable.take 41).tail.zip smallSumCompTable.tail).take 20 ++
      ((smallForestTable.take 41).tail.zip smallSumCompTable.tail).drop 20 := by
    rw [smallForestTable_def, smallSumCompTable_def]; decide
  have hlen :
      (((smallForestTable.take 41).tail.zip smallSumCompTable.tail).take 20).length = 20 := by
    rw [smallForestTable_def, smallSumCompTable_def]; decide
  have h16971 : tailElimMajorantAt651Rat (16971 / 10 ^ 4) ≤ 299 / 100 := by
    rw [tailElimMajorant_eval, hpart, listIdxSumQ_append, hlen]
    linarith [tailElim_16971_part1, tailElim_16971_part2]
  have h16972 : (299 / 100 : ℚ) < tailElimMajorantAt651Rat (16972 / 10 ^ 4) := by
    rw [tailElimMajorant_eval, hpart, listIdxSumQ_append, hlen]
    linarith [tailElim_16972_part1, tailElim_16972_part2]
  have h2 : tailElimMajorantAt651Rat 2 ≤ 31626 / 10 ^ 4 := by
    rw [tailElimMajorant_eval, hpart, listIdxSumQ_append, hlen]
    linarith [tailElim_2_part1, tailElim_2_part2]
  refine ⟨?_, ?_, ?_⟩
  · have hq : ((tailElimMajorantAt651Rat (16971 / 10 ^ 4) : ℚ) : ℝ) ≤ ((299 / 100 : ℚ) : ℝ) := by
      exact_mod_cast h16971
    push_cast at hq; exact hq
  · have hq : ((299 / 100 : ℚ) : ℝ) < ((tailElimMajorantAt651Rat (16972 / 10 ^ 4) : ℚ) : ℝ) := by
      exact_mod_cast h16972
    push_cast at hq; exact hq
  · have hq : ((tailElimMajorantAt651Rat 2 : ℚ) : ℝ) ≤ ((31626 / 10 ^ 4 : ℚ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hq; exact hq

/-- Full statement of Remark 5.5 (`\label{rem:tight}`): EGF evaluation/differentiation limits,
`tendsto_meanComp`, `tendsto_secondMomentComp`, `tendsto_evalY_bivariateForestEgf_div`, limiting
tail-elimination bound `2 + M'/2` (`≤ 2.99 ↔ M' ≤ 1.98`), and finite-$n_0 = 651$ threshold tests. -/
theorem remark_tight_summary (M' : ℝ) :
    (HasSum forestEgfTerm (Real.sqrt (Real.exp 1)) ∧
      HasSum (fun j : ℕ ↦ forestEgfTerm j * meanComp j) (Real.sqrt (Real.exp 1) / 2)) ∧
    (Filter.Tendsto meanComp Filter.atTop (nhds (3 / 2)) ∧
      Filter.Tendsto secondMomentComp Filter.atTop (nhds (11 / 4))) ∧
    (∀ u : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.evalY u bivariateForestEgf) /
        PowerSeries.coeff n forestEgf) Filter.atTop (nhds (u * Real.exp ((u - 1) / 2)))) ∧
    ((1 / Real.sqrt (Real.exp 1)) *
        (∑' j : ℕ, (if 1 ≤ j then forestEgfTerm j * (meanComp j - M') else 0) - M') +
        (M' + 1) * (3 / 2) = 2 + M' / 2 ∧
      (2 + M' / 2 ≤ 299 / 100 ↔ M' ≤ 198 / 100)) ∧
    (((tailElimMajorantAt651Rat (16971 / 10 ^ 4) : ℝ) ≤ 299 / 100) ∧
      ((299 / 100 : ℝ) < (tailElimMajorantAt651Rat (16972 / 10 ^ 4) : ℝ)) ∧
      ((tailElimMajorantAt651Rat 2 : ℝ) ≤ 31626 / 10 ^ 4)) :=
  ⟨⟨hasSum_forestEgfTerm, hasSum_forestEgfTerm_mul_meanComp⟩,
    ⟨tendsto_meanComp, tendsto_secondMomentComp⟩,
    tendsto_evalY_bivariateForestEgf_div,
    remark_tight_tail_elimination M',
    remark_tight_finite_n651⟩

end Papers.arxiv_2609_26134
