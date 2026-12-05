module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Section4_Characterization
public import Papers.arxiv_2610_06899.Section5_CountingBase
public import Papers.arxiv_2610_06899.Section5_TreeLowerBound

/-!
# Section 5: Counting and Asymptotic Theorems for `arXiv:2610.06899v1`

This module completes Section 5 of Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian
eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), unconditionally under standard Lean
axioms:

1. **Lemma 5.1 (`lem:counting`)**: `unlabeledExtremalTreeCount_le` — for every $n \ge 3$,
   $|\mathcal{T}_n^*| \le (n + 2) 2^{n - 3}$.
2. **Theorem 1.5 (`thm:asymptotic-intro`, solving Conjecture 1.3)**:
   `tendsto_unlabeledExtremalTreeCount_div_unlabeledTreeCount` —
   $\lim_{n \to \infty} |\mathcal{T}_n^*| / |\mathcal{T}_n| = 0$, proved unconditionally by
   combining Lemma 5.1 with the elementary exponential lower bound
   `unlabeledTreeCount_ge_exp` ($|\mathcal{T}_n| \ge \frac{1}{10} (21/10)^{n-6}$ for $n \ge 6$).
3. **Corollary 5.3 (`cor:almost-all-plus-one`)**:
   `tendsto_almostAll_lapCountLtOne_ge_ceilDivThree_add_one` and
   `almostAllUnlabeledIn_isUnlabeledTree_plus_one` — almost all unlabeled trees satisfy
   $m_T[0,1) \ge \lceil(d(T)+1)/3\rceil + 1$.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph

/-- **Lemma 5.1 (`lem:counting`, line 777)**: for every $n \ge 3$, the number of unlabeled trees of
order $n$ attaining $m_T[0,1) = \lceil(d(T)+1)/3\rceil$ satisfies
$|\mathcal{T}_n^*| \le (n + 2) 2^{n - 3}$. -/
theorem unlabeledExtremalTreeCount_le {n : ℕ} (hn : 3 ≤ n) :
    unlabeledExtremalTreeCount n ≤ (n + 2) * 2 ^ (n - 3) := by
  rw [unlabeledExtremalTreeCount_def]
  have hle :
      unlabeledCount IsUnlabeledExtremalTree n ≤
        unlabeledCount (fun C ↦ IsUnlabeledClassOne C ∨ IsUnlabeledClassTwo C) n := by
    refine unlabeledCount_mono fun C hC ↦ ?_
    refine Quotient.inductionOn C (fun G hG ↦ ?_) hC
    rw [isUnlabeledExtremalTree_iff,
      liftUnlabeled_mk (fun e ↦ Iso.isExtremalLapTree_iff e)] at hG
    rw [isUnlabeledClassOne_iff, isUnlabeledClassTwo_iff,
      liftUnlabeled_mk (fun e ↦ Iso.isClassOneExtremalTree_iff e),
      liftUnlabeled_mk (fun e ↦ Iso.isClassTwoExtremalTree_iff e)]
    exact isExtremalLapTree_iff_isClassOne_or_isClassTwo.mp hG
  exact hle.trans (unlabeledCount_classOne_or_classTwo_le hn)

/-- **Theorem 1.5 (`thm:asymptotic-intro`, line 228; Conjecture 1.3, line 146)**: the proportion of
unlabeled trees of order $n$ attaining $m_T[0,1) = \lceil(d(T)+1)/3\rceil$ tends to $0$:
$\lim_{n \to \infty} |\mathcal{T}_n^*| / |\mathcal{T}_n| = 0$. -/
theorem tendsto_unlabeledExtremalTreeCount_div_unlabeledTreeCount :
    Filter.Tendsto
      (fun n : ℕ ↦ (unlabeledExtremalTreeCount n : ℝ) / (unlabeledTreeCount n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_extremal_div_treeCount_of_exp_bounds
    (fun _ hn ↦ unlabeledExtremalTreeCount_le hn)
    (fun _ hn ↦ unlabeledTreeCount_ge_exp hn)

/-- **Corollary 5.3 (`cor:almost-all-plus-one`, line 830)**: almost all unlabeled trees satisfy
$m_T[0,1) \ge \lceil(d(T)+1)/3\rceil + 1$:
$\lim_{n \to \infty} |\{T \in \mathcal{T}_n : m_T[0,1) \ge \lceil(d(T)+1)/3\rceil + 1\}| /
|\mathcal{T}_n| = 1$. -/
theorem tendsto_almostAll_lapCountLtOne_ge_ceilDivThree_add_one :
    Filter.Tendsto
      (fun n : ℕ ↦
        (unlabeledCount
          (fun C ↦ IsUnlabeledTree C ∧
            liftUnlabeled (fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) C) n : ℝ) /
          (unlabeledTreeCount n : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_plus_one_div_treeCount_of_exp_bounds
    (fun _ hn ↦ unlabeledExtremalTreeCount_le hn)
    (fun _ hn ↦ unlabeledTreeCount_ge_exp hn)

/-- Equivalent `AlmostAllUnlabeledIn` formulation of **Corollary 5.3 (`cor:almost-all-plus-one`)**.
-/
theorem almostAllUnlabeledIn_isUnlabeledTree_plus_one :
    AlmostAllUnlabeledIn IsUnlabeledTree
      (liftUnlabeled fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) := by
  rw [almostAllUnlabeledIn_iff]
  simpa [unlabeledTreeCount_def] using tendsto_almostAll_lapCountLtOne_ge_ceilDivThree_add_one

end Papers.arxiv_2610_06899
