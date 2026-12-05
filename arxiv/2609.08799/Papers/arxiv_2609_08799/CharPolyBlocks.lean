module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08799.CharPoly

import Mathlib.Tactic.Ring

/-!
# Block Formulas and Monomial Counts for Characteristic Polynomials

This file formalizes Theorem 3.7 and Example 3.10 (with supporting 3- and 4-block examples) of
Dietz, Flowers, and Lockard (2026), *A study of m-ary partitions whose conjugates are q-ary*
(`arXiv:2609.08799`), deriving the unified telescoping formula, explicit odd/even block formulas,
exact `+1`/`-1` monomial counts for positive blocks and non-trivial simple partitions, and the
`(MR)^k` specializations.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.blockList`,
  `Papers.arxiv_2609_08799.ConjAryPartition.blockSumS`,
  `Papers.arxiv_2609_08799.ConjAryPartition.blockSumT`: indexed alternating block lists and
  partial exponent sums `S_r` and `T_r`.
- `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_blockList`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_blockList_odd`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_blockList_even`: unified telescoping form
  and odd/even block formulas.
- `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_blockList_monomial_counts`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_monomial_counts_of_isSimple`: exact
  `k + 1` positive / `k` negative monomial counts for strictly positive blocks and for non-trivial
  simple conjugate `(m, q)`-ary partitions.
- `Papers.arxiv_2609_08799.ConjAryPartition.example_charPoly_3blocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_charPoly_4blocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_MRk_odd`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_MRk_even`,
  `Papers.arxiv_2609_08799.ConjAryPartition.eval_charPoly_MRk_diag`: three- and four-block
  examples and `(MR)^k` formulas.

## Source correspondence

- Theorem 3.7:
  `charPoly_blockList`, `charPoly_blockList_odd`, `charPoly_blockList_even`,
  `charPoly_blockList_monomial_counts`, `charPoly_monomial_counts_of_isSimple`.
- Three- and four-block examples (Section 3): `example_charPoly_3blocks`,
  `example_charPoly_4blocks`.
- Example 3.10: `charPoly_MRk_odd`, `charPoly_MRk_even`,
  `eval_charPoly_MRk_diag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Theorem37

/-- Block list `[(s k, t k), ..., (s 1, t 1)]` generating `M^{s k} R^{t k} ... M^{s 1} R^{t 1}`. -/
def blockList : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, s, t => (s (k + 1), t (k + 1)) :: blockList k s t

@[simp]
theorem blockList_zero (s t : ℕ → ℕ) : blockList 0 s t = [] := by rw [blockList]

@[simp]
theorem blockList_succ (k : ℕ) (s t : ℕ → ℕ) :
    blockList (k + 1) s t = (s (k + 1), t (k + 1)) :: blockList k s t := by rw [blockList]

/-- Partial sum `S_r = ∑ j ∈ Icc 1 r, s j` of `M`-exponents. -/
def blockSumS (s : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 r, s j

/-- Partial sum `T_r = ∑ j ∈ Icc r k, t j` of `R`-exponents. -/
def blockSumT (t : ℕ → ℕ) (k r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r k, t j

@[simp]
theorem blockSumS_zero (s : ℕ → ℕ) : blockSumS s 0 = 0 := by simp [blockSumS]

/-- Recurrence `S_{r + 1} = S_r + s_{r + 1}` for partial `M`-exponent sums. -/
theorem blockSumS_succ (s : ℕ → ℕ) (r : ℕ) :
    blockSumS s (r + 1) = blockSumS s r + s (r + 1) := by
  rw [blockSumS, blockSumS]
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

/-- Recurrence `T_r^{(k+1)} = T_r^{(k)} + t_{k+1}` for partial `R`-exponent sums. -/
theorem blockSumT_succ_self (t : ℕ → ℕ) (k r : ℕ) (hr : r ≤ k + 1) :
    blockSumT t (k + 1) r = blockSumT t k r + t (k + 1) := by
  rw [blockSumT, blockSumT]
  have hIcc : Finset.Icc r (k + 1) = insert (k + 1) (Finset.Icc r k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Partial `R`-exponent sums above `k` vanish. -/
theorem blockSumT_of_gt (t : ℕ → ℕ) (k r : ℕ) (hr : k < r) : blockSumT t k r = 0 := by
  simp [blockSumT, Finset.Icc_eq_empty (by omega : ¬r ≤ k)]

/-- Total `M`-count of `blocksToOps (blockList k s t)` is `blockSumS s k`. -/
theorem count_M_blockList (k : ℕ) (s t : ℕ → ℕ) :
    (blocksToOps (blockList k s t)).count .M = blockSumS s k := by
  induction k with
  | zero => simp [blockSumS]
  | succ k ih =>
    rw [blockList_succ, blocksToOps_cons, List.count_append, List.count_append,
      count_M_replicate_M, count_M_replicate_R, add_zero, ih, blockSumS_succ, add_comm]

/-- Total `R`-count of `blocksToOps (blockList k s t)` is `blockSumT t k 1`. -/
theorem count_R_blockList (k : ℕ) (s t : ℕ → ℕ) :
    (blocksToOps (blockList k s t)).count .R = blockSumT t k 1 := by
  induction k with
  | zero => simp [blockSumT]
  | succ k ih =>
    rw [blockList_succ, blocksToOps_cons, List.count_append, List.count_append,
      count_R_replicate_M, count_R_replicate_R, zero_add, ih,
      blockSumT_succ_self t k 1 (by omega), add_comm]

/-- Unified telescoping form for `χ(M^{s_k} R^{t_k} ... M^{s_1} R^{t_1})`:
`∑ r ∈ range (k + 1), m^{S_r} q^{T_{r+1}} - ∑ r ∈ range k, m^{S_r} q^{T_{r+2}}`. -/
theorem charPoly_blockList (k : ℕ) (s t : ℕ → ℕ) :
    charPoly (blocksToOps (blockList k s t)) =
      ∑ r ∈ Finset.range (k + 1), mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 1)) -
        ∑ r ∈ Finset.range k, mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 2)) := by
  induction k with
  | zero => simp [blockSumS, blockSumT]
  | succ k ih =>
    rw [blockList_succ, blocksToOps_cons, List.append_assoc, charPoly_replicate_M_append,
      charPoly_replicate_R_append, ih]
    simp only [List.count_append, count_M_replicate_R, count_M_blockList, zero_add]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hpos_split : ∑ r ∈ Finset.range (k + 2),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (k + 1) (r + 1)) =
        (∑ r ∈ Finset.range (k + 1),
          qVar ^ t (k + 1) * (mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 1)))) +
          mVar ^ (blockSumS s k + s (k + 1)) := by
      rw [Finset.sum_range_succ, blockSumS_succ, blockSumT_of_gt t (k + 1) (k + 2) (by omega),
        pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [blockSumT_succ_self t k (r + 1) (by omega), pow_add]; ring
    have hneg_split : ∑ r ∈ Finset.range (k + 1),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (k + 1) (r + 2)) =
        (∑ r ∈ Finset.range k,
          qVar ^ t (k + 1) * (mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 2)))) +
          mVar ^ (blockSumS s k) := by
      rw [Finset.sum_range_succ, blockSumT_of_gt t (k + 1) (k + 2) (by omega), pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [blockSumT_succ_self t k (r + 2) (by omega), pow_add]; ring
    rw [hpos_split, hneg_split]; ring

private lemma sum_Icc_q_branch {k b : ℕ} (hb : b ≤ k) (s t : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (i - 1)) *
        qVar ^ (blockSumT t k (i + 1)) * (qVar ^ t i - 1) =
      (∑ r ∈ Finset.range b, mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 1))) -
      ∑ r ∈ Finset.range b, mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 2)) := by
  have hterm : ∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (i - 1)) *
        qVar ^ (blockSumT t k (i + 1)) * (qVar ^ t i - 1) =
      ∑ i ∈ Finset.Icc 1 b, (mVar ^ (blockSumS s (i - 1)) * qVar ^ (blockSumT t k i) -
        mVar ^ (blockSumS s (i - 1)) * qVar ^ (blockSumT t k (i + 1))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hik : i ≤ k := le_trans hi.2 hb
    have ht : blockSumT t k (i + 1) + t i = blockSumT t k i := by
      rw [blockSumT, blockSumT]
      have hIcc : Finset.Icc i k = insert i (Finset.Icc (i + 1) k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    rw [mul_sub, mul_one, mul_assoc, ← pow_add, ht]
  rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨r + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [show i - 1 + 1 = i by omega]
  · refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨r + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [show i - 1 + 2 = i + 1 by omega]

private lemma sum_Icc_m_branch {k b : ℕ} (hk : 1 ≤ k) (hb : b ≤ k) (s t : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (k - i)) *
        qVar ^ (blockSumT t k (k + 2 - i)) * (mVar ^ s (k + 1 - i) - 1) =
      (∑ r ∈ Finset.Icc (k + 1 - b) k, mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 1))) -
      ∑ r ∈ Finset.Icc (k - b) (k - 1),
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t k (r + 2)) := by
  have hterm : ∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (k - i)) *
        qVar ^ (blockSumT t k (k + 2 - i)) * (mVar ^ s (k + 1 - i) - 1) =
      ∑ i ∈ Finset.Icc 1 b,
        (mVar ^ (blockSumS s (k + 1 - i)) * qVar ^ (blockSumT t k (k + 2 - i)) -
         mVar ^ (blockSumS s (k - i)) * qVar ^ (blockSumT t k (k + 2 - i))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [mul_sub, mul_one, mul_right_comm, ← pow_add,
      show k + 1 - i = k - i + 1 by omega, ← blockSumS_succ]
  rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ k + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨k + 1 - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [show k + 1 - i + 1 = k + 2 - i by omega]
  · refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨k - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [show k - i + 2 = k + 2 - i by omega]

/-- Explicit odd-block formula for `χ(M^{s_k} R^{t_k} ... M^{s_1} R^{t_1})` when
`k = 2 * b + 1`. -/
theorem charPoly_blockList_odd (b : ℕ) (s t : ℕ → ℕ) :
    charPoly (blocksToOps (blockList (2 * b + 1) s t)) =
      (∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (2 * b + 1 - i)) *
          qVar ^ (blockSumT t (2 * b + 1) (2 * b + 3 - i)) * (mVar ^ s (2 * b + 2 - i) - 1)) +
        mVar ^ (blockSumS s (b + 1)) * qVar ^ (blockSumT t (2 * b + 1) (b + 2)) -
        mVar ^ (blockSumS s b) * qVar ^ (blockSumT t (2 * b + 1) (b + 2)) +
        mVar ^ (blockSumS s b) * qVar ^ (blockSumT t (2 * b + 1) (b + 1)) +
      ∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (i - 1)) *
        qVar ^ (blockSumT t (2 * b + 1) (i + 1)) * (qVar ^ t i - 1) := by
  rw [charPoly_blockList]
  have hs1 := sum_Icc_m_branch (k := 2 * b + 1) (b := b) (by omega) (by omega) s t
  simp only [show 2 * b + 1 + 2 = 2 * b + 3 by omega,
    show 2 * b + 1 + 1 = 2 * b + 2 by omega,
    show 2 * b + 2 - b = b + 2 by omega,
    show 2 * b + 1 - b = b + 1 by omega,
    show 2 * b + 1 - 1 = 2 * b by omega] at hs1
  have hs2 := sum_Icc_q_branch (k := 2 * b + 1) (b := b) (by omega) s t
  have hpos_all : ∑ r ∈ Finset.range (2 * b + 2),
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * b + 1) (r + 1)) =
      (∑ r ∈ Finset.range b,
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * b + 1) (r + 1))) +
      mVar ^ (blockSumS s b) * qVar ^ (blockSumT t (2 * b + 1) (b + 1)) +
      mVar ^ (blockSumS s (b + 1)) * qVar ^ (blockSumT t (2 * b + 1) (b + 2)) +
      ∑ r ∈ Finset.Icc (b + 2) (2 * b + 1),
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * b + 1) (r + 1)) := by
    have hsp : Finset.range (2 * b + 2) =
        Finset.range (b + 2) ∪ Finset.Icc (b + 2) (2 * b + 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (b + 2)) (Finset.Icc (b + 2) (2 * b + 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsp, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ]
  have hneg_all : ∑ r ∈ Finset.range (2 * b + 1),
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * b + 1) (r + 2)) =
      (∑ r ∈ Finset.range b,
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * b + 1) (r + 2))) +
      mVar ^ (blockSumS s b) * qVar ^ (blockSumT t (2 * b + 1) (b + 2)) +
      ∑ r ∈ Finset.Icc (b + 1) (2 * b),
        mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * b + 1) (r + 2)) := by
    have hsp : Finset.range (2 * b + 1) =
        Finset.range (b + 1) ∪ Finset.Icc (b + 1) (2 * b) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Icc (b + 1) (2 * b)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsp, Finset.sum_union hdisj, Finset.sum_range_succ]
  rw [hs1, hs2, hpos_all, hneg_all]; ring

/-- Explicit even-block formula for `χ(M^{s_k} R^{t_k} ... M^{s_1} R^{t_1})` when `k = 2 * b`. -/
theorem charPoly_blockList_even (b : ℕ) (s t : ℕ → ℕ) :
    charPoly (blocksToOps (blockList (2 * b) s t)) =
      (∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (2 * b - i)) *
          qVar ^ (blockSumT t (2 * b) (2 * b + 2 - i)) * (mVar ^ s (2 * b + 1 - i) - 1)) +
        mVar ^ (blockSumS s b) * qVar ^ (blockSumT t (2 * b) (b + 1)) +
      ∑ i ∈ Finset.Icc 1 b, mVar ^ (blockSumS s (i - 1)) *
        qVar ^ (blockSumT t (2 * b) (i + 1)) * (qVar ^ t i - 1) := by
  cases b with
  | zero => simp [blockSumS, blockSumT]
  | succ b =>
    rw [charPoly_blockList]
    have hs1 := sum_Icc_m_branch (k := 2 * (b + 1)) (b := b + 1) (by omega) (by omega) s t
    simp only [show 2 * (b + 1) + 1 - (b + 1) = b + 2 by omega,
      show 2 * (b + 1) - (b + 1) = b + 1 by omega] at hs1
    have hs2 := sum_Icc_q_branch (k := 2 * (b + 1)) (b := b + 1) (by omega) s t
    have hpos_all : ∑ r ∈ Finset.range (2 * (b + 1) + 1),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * (b + 1)) (r + 1)) =
        (∑ r ∈ Finset.range (b + 1),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * (b + 1)) (r + 1))) +
        mVar ^ (blockSumS s (b + 1)) * qVar ^ (blockSumT t (2 * (b + 1)) (b + 2)) +
        ∑ r ∈ Finset.Icc (b + 2) (2 * (b + 1)),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * (b + 1)) (r + 1)) := by
      have hsp : Finset.range (2 * (b + 1) + 1) =
          Finset.range (b + 2) ∪ Finset.Icc (b + 2) (2 * (b + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (b + 2)) (Finset.Icc (b + 2) (2 * (b + 1))) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
      rw [hsp, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hneg_all : ∑ r ∈ Finset.range (2 * (b + 1)),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * (b + 1)) (r + 2)) =
        (∑ r ∈ Finset.range (b + 1),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * (b + 1)) (r + 2))) +
        ∑ r ∈ Finset.Icc (b + 1) (2 * (b + 1) - 1),
          mVar ^ (blockSumS s r) * qVar ^ (blockSumT t (2 * (b + 1)) (r + 2)) := by
      have hsp : Finset.range (2 * (b + 1)) =
          Finset.range (b + 1) ∪ Finset.Icc (b + 1) (2 * (b + 1) - 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Icc (b + 1) (2 * (b + 1) - 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
      rw [hsp, Finset.sum_union hdisj]
    rw [hs1, hs2, hpos_all, hneg_all]; ring

private noncomputable def mqMonom (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mqMonom_inj {a₁ b₁ a₂ b₂ : ℕ} (h : mqMonom a₁ b₁ = mqMonom a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : a₁ = a₂ := by
    simpa [mqMonom] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 : b₁ = b₂ := by
    simpa [mqMonom] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  exact ⟨h0, h1⟩

private lemma mVar_pow_mul_qVar_pow (a b : ℕ) :
    (mVar ^ a * qVar ^ b : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial (mqMonom a b) 1 := by
  rw [mVar_def, qVar_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mqMonom]

private lemma blockSumS_strictMono {k : ℕ} {s : ℕ → ℕ} (hs : ∀ j ∈ Finset.Icc 1 k, 0 < s j)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < r₂) (hr₂ : r₂ ≤ k) : blockSumS s r₁ < blockSumS s r₂ := by
  have hpos : 0 < s (r₁ + 1) := hs (r₁ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hle : blockSumS s (r₁ + 1) ≤ blockSumS s r₂ :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by omega))
  rw [blockSumS_succ] at hle; omega

private lemma blockSumT_strictAnti {k : ℕ} {t : ℕ → ℕ} (ht : ∀ j ∈ Finset.Icc 1 k, 0 < t j)
    {r : ℕ} (hr : r ≤ k) (hr1 : 1 ≤ r) : blockSumT t k (r + 1) < blockSumT t k r := by
  have hpos : 0 < t r := ht r (Finset.mem_Icc.mpr ⟨hr1, hr⟩)
  have hIcc : Finset.Icc r k = insert r (Finset.Icc (r + 1) k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [blockSumT, blockSumT, hIcc, Finset.sum_insert (by simp)]; omega

private lemma sum_indicator_eq_ite {n : ℕ} (f : ℕ → Fin 2 →₀ ℕ)
    (hinj : ∀ r₁ ∈ Finset.range n, ∀ r₂ ∈ Finset.range n, f r₁ = f r₂ → r₁ = r₂)
    (d : Fin 2 →₀ ℕ) :
    (∑ r ∈ Finset.range n, if f r = d then (1 : ℤ) else 0) =
      if d ∈ (Finset.range n).image f then 1 else 0 := by
  classical
  simp only [Finset.sum_boole]
  by_cases hex : d ∈ (Finset.range n).image f
  · rw [Finset.mem_image] at hex
    obtain ⟨r, hr, rfl⟩ := hex
    have hmem : f r ∈ (Finset.range n).image f := Finset.mem_image_of_mem f hr
    have hflt : (Finset.range n).filter (fun x ↦ f x = f r) = {r} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hx, heq⟩ ↦ hinj x hx r hr heq, by rintro rfl; exact ⟨hr, rfl⟩⟩
    rw [hflt, Finset.card_singleton]; simp [hmem]
  · have hflt : (Finset.range n).filter (fun x ↦ f x = d) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      intro ⟨hx, heq⟩; exact hex (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, heq⟩)
    simp [hex, hflt]

private lemma card_filter_monomial_diff (k : ℕ) (fPos fNeg : ℕ → Fin 2 →₀ ℕ)
    (hfPos_inj : ∀ r₁ ∈ Finset.range (k + 1), ∀ r₂ ∈ Finset.range (k + 1),
      fPos r₁ = fPos r₂ → r₁ = r₂)
    (hfNeg_inj : ∀ r₁ ∈ Finset.range k, ∀ r₂ ∈ Finset.range k,
      fNeg r₁ = fNeg r₂ → r₁ = r₂)
    (hdisj : ∀ r₁ ∈ Finset.range (k + 1), ∀ r₂ ∈ Finset.range k, fPos r₁ ≠ fNeg r₂)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp_form : p =
      (∑ r ∈ Finset.range (k + 1), MvPolynomial.monomial (fPos r) (1 : ℤ)) -
        ∑ r ∈ Finset.range k, MvPolynomial.monomial (fNeg r) (1 : ℤ)) :
    (p.support.filter fun d ↦ p.coeff d = 1).card = k + 1 ∧
      (p.support.filter fun d ↦ p.coeff d = -1).card = k ∧
      ∀ d ∈ p.support, p.coeff d = 1 ∨ p.coeff d = -1 := by
  classical
  have hcoeff : ∀ d, p.coeff d =
      (if d ∈ (Finset.range (k + 1)).image fPos then (1 : ℤ) else 0) -
        (if d ∈ (Finset.range k).image fNeg then (1 : ℤ) else 0) := by
    intro d
    rw [hp_form, ← MvPolynomial.coeffAddMonoidHom_apply, map_sub,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [sum_indicator_eq_ite fPos hfPos_inj d, sum_indicator_eq_ite fNeg hfNeg_inj d]
  have hdisj_img : ∀ d, d ∈ (Finset.range (k + 1)).image fPos →
      d ∈ (Finset.range k).image fNeg → False := by
    intro d hp hn
    rw [Finset.mem_image] at hp hn
    obtain ⟨r₁, hr₁, rfl⟩ := hp
    obtain ⟨r₂, hr₂, heq⟩ := hn
    exact hdisj r₁ hr₁ r₂ hr₂ heq.symm
  have hpos_set : p.support.filter (fun d ↦ p.coeff d = 1) = (Finset.range (k + 1)).image fPos := by
    ext d
    simp only [Finset.mem_filter, MvPolynomial.mem_support_iff]
    rw [hcoeff d]
    by_cases hp : d ∈ (Finset.range (k + 1)).image fPos <;>
      by_cases hn : d ∈ (Finset.range k).image fNeg
    · exact absurd hn (hdisj_img d hp)
    · simp [hp, hn]
    · simp [hp, hn]
    · simp [hp, hn]
  have hneg_set : p.support.filter (fun d ↦ p.coeff d = -1) = (Finset.range k).image fNeg := by
    ext d
    simp only [Finset.mem_filter, MvPolynomial.mem_support_iff]
    rw [hcoeff d]
    by_cases hp : d ∈ (Finset.range (k + 1)).image fPos <;>
      by_cases hn : d ∈ (Finset.range k).image fNeg
    · exact absurd hn (hdisj_img d hp)
    · simp [hp, hn]
    · simp [hp, hn]
    · simp [hp, hn]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpos_set, Finset.card_image_of_injOn (fun x hx y hy h ↦ hfPos_inj x hx y hy h),
      Finset.card_range]
  · rw [hneg_set, Finset.card_image_of_injOn (fun x hx y hy h ↦ hfNeg_inj x hx y hy h),
      Finset.card_range]
  · intro d hd
    rw [MvPolynomial.mem_support_iff, hcoeff d] at hd
    rw [hcoeff d]
    by_cases hp : d ∈ (Finset.range (k + 1)).image fPos <;>
      by_cases hn : d ∈ (Finset.range k).image fNeg
    · exact absurd hn (hdisj_img d hp)
    · simp [hp, hn]
    · simp [hp, hn]
    · simp [hp, hn] at hd

/-- Monomial counts: when all block exponents `s_j, t_j` (`1 ≤ j ≤ k`) are strictly positive,
`χ(M^{s_k} R^{t_k} ... M^{s_1} R^{t_1})` has exactly `k + 1` distinct monomials with coefficient
`+1`, `k` distinct monomials with coefficient `-1`, and every nonzero coefficient is `±1`. -/
theorem charPoly_blockList_monomial_counts {k : ℕ} {s t : ℕ → ℕ}
    (hs : ∀ j ∈ Finset.Icc 1 k, 0 < s j) (ht : ∀ j ∈ Finset.Icc 1 k, 0 < t j) :
    let p := charPoly (blocksToOps (blockList k s t))
    (p.support.filter fun d ↦ p.coeff d = 1).card = k + 1 ∧
      (p.support.filter fun d ↦ p.coeff d = -1).card = k ∧
      ∀ d ∈ p.support, p.coeff d = 1 ∨ p.coeff d = -1 := by
  dsimp only
  let fPos : ℕ → (Fin 2 →₀ ℕ) := fun r ↦ mqMonom (blockSumS s r) (blockSumT t k (r + 1))
  let fNeg : ℕ → (Fin 2 →₀ ℕ) := fun r ↦ mqMonom (blockSumS s r) (blockSumT t k (r + 2))
  have hS_inj : ∀ r₁ ≤ k, ∀ r₂ ≤ k, blockSumS s r₁ = blockSumS s r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hS
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hS (ne_of_lt (blockSumS_strictMono hs hlt hr₂))
    · exact absurd hS.symm (ne_of_lt (blockSumS_strictMono hs hlt hr₁))
  have hfPos_inj : ∀ r₁ ∈ Finset.range (k + 1), ∀ r₂ ∈ Finset.range (k + 1),
      fPos r₁ = fPos r₂ → r₁ = r₂ := fun r₁ hr₁ r₂ hr₂ h ↦
    hS_inj r₁ (by rw [Finset.mem_range] at hr₁; omega) r₂
      (by rw [Finset.mem_range] at hr₂; omega) (mqMonom_inj h).1
  have hfNeg_inj : ∀ r₁ ∈ Finset.range k, ∀ r₂ ∈ Finset.range k,
      fNeg r₁ = fNeg r₂ → r₁ = r₂ := fun r₁ hr₁ r₂ hr₂ h ↦
    hS_inj r₁ (by rw [Finset.mem_range] at hr₁; omega) r₂
      (by rw [Finset.mem_range] at hr₂; omega) (mqMonom_inj h).1
  have hdisj : ∀ r₁ ∈ Finset.range (k + 1), ∀ r₂ ∈ Finset.range k, fPos r₁ ≠ fNeg r₂ := by
    intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_range] at hr₁ hr₂
    obtain ⟨hS, hT⟩ := mqMonom_inj h
    have hr_eq : r₁ = r₂ := hS_inj r₁ (by omega) r₂ (by omega) hS
    subst hr_eq
    exact absurd hT.symm (ne_of_lt (blockSumT_strictAnti ht (by omega) (by omega)))
  have hp_form : charPoly (blocksToOps (blockList k s t)) =
      (∑ r ∈ Finset.range (k + 1), MvPolynomial.monomial (fPos r) (1 : ℤ)) -
        ∑ r ∈ Finset.range k, MvPolynomial.monomial (fNeg r) (1 : ℤ) := by
    rw [charPoly_blockList]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ mVar_pow_mul_qVar_pow _ _
  exact card_filter_monomial_diff k fPos fNeg hfPos_inj hfNeg_inj hdisj hp_form

private lemma blockList_congr {k : ℕ} {s₁ s₂ t₁ t₂ : ℕ → ℕ}
    (hs : ∀ j, 1 ≤ j → j ≤ k → s₁ j = s₂ j) (ht : ∀ j, 1 ≤ j → j ≤ k → t₁ j = t₂ j) :
    blockList k s₁ t₁ = blockList k s₂ t₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockList_succ, blockList_succ, hs (k + 1) (by omega) le_rfl,
      ht (k + 1) (by omega) le_rfl,
      ih (fun j h1 h2 ↦ hs j h1 (by omega)) (fun j h1 h2 ↦ ht j h1 (by omega))]

private lemma blockList_of_length_eq (bs : List (ℕ × ℕ)) :
    blockList bs.length (fun j ↦ (bs[bs.length - j]!).1)
      (fun j ↦ (bs[bs.length - j]!).2) = bs := by
  induction bs with
  | nil => simp
  | cons p rest ih =>
    rw [List.length_cons, blockList_succ, Nat.sub_self]
    have hhd : ((p :: rest)[0]!).1 = p.1 ∧ ((p :: rest)[0]!).2 = p.2 := by simp
    rw [show (((p :: rest)[0]!).1, ((p :: rest)[0]!).2) = p from Prod.ext hhd.1 hhd.2]
    congr 1
    calc
      blockList rest.length (fun j ↦ ((p :: rest)[rest.length + 1 - j]!).1)
          (fun j ↦ ((p :: rest)[rest.length + 1 - j]!).2)
        = blockList rest.length (fun j ↦ (rest[rest.length - j]!).1)
            (fun j ↦ (rest[rest.length - j]!).2) := by
          refine blockList_congr (fun j h1 h2 ↦ ?_) (fun j h1 h2 ↦ ?_) <;>
          · rw [show rest.length + 1 - j = (rest.length - j) + 1 by omega]
            simp
      _ = rest := ih

/-- For every non-trivial simple conjugate `(m, q)`-ary partition `μ`, `charPoly (genSeq hm hq μ)`
has `k + 1` monomials with coefficient `+1`, `k` monomials with coefficient `-1`, and all
nonzero coefficients in `{1, -1}`, where `k` is the canonical block count. -/
theorem charPoly_monomial_counts_of_isSimple {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {μ : ConjAryPartition m q} (hne : μ ≠ trivial m q) (hsimp : IsSimple hm hq μ) :
    let k := (opsToBlocks (genSeq hm hq μ)).length
    let p := charPoly (genSeq hm hq μ)
    (p.support.filter fun d ↦ p.coeff d = 1).card = k + 1 ∧
      (p.support.filter fun d ↦ p.coeff d = -1).card = k ∧
      ∀ d ∈ p.support, p.coeff d = 1 ∨ p.coeff d = -1 := by
  dsimp only
  set bs := opsToBlocks (genSeq hm hq μ)
  have hcan : IsCanonicalBlocks bs := isCanonicalBlocks_opsToBlocks (genSeq hm hq μ)
  have hbs : applyRM hm hq (blocksToOps bs) (trivial m q) = μ := by
    rw [blocksToOps_opsToBlocks, applyRM_genSeq]
  have houter := (isSimple_iff_of_ne_trivial hm hq hne hcan hbs).mp hsimp
  obtain ⟨hbs_ne, hadj⟩ := (isCanonicalBlocks_iff_forall bs).mp hcan
  have hlen_pos : 0 < bs.length := List.length_pos_of_ne_nil hbs_ne
  have hhead_pos : 0 < (bs[0]'hlen_pos).1 := by
    have hhd : bs.head? = some (bs[0]'hlen_pos) := by
      rw [List.head?_eq_some_head hbs_ne, List.head_eq_getElem_zero]
    rw [hhd] at houter
    cases htl : bs.getLast? with
    | none => simp [htl] at houter
    | some q' => simp only [htl] at houter; exact houter.1
  have hlast_pos : 0 < (bs[bs.length - 1]'(by omega)).2 := by
    have htl : bs.getLast? = some (bs[bs.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hbs_ne, List.getLast_eq_getElem]
    rw [htl] at houter
    cases hhd : bs.head? with
    | none => simp [hhd] at houter
    | some p => simp only [hhd] at houter; exact houter.2
  have hpos : ∀ i, (hi : i < bs.length) → 0 < bs[i].1 ∧ 0 < bs[i].2 := by
    intro i hi
    refine ⟨?_, ?_⟩
    · cases i with
      | zero => exact hhead_pos
      | succ i => exact (hadj i hi).2
    · by_cases hi1 : i + 1 < bs.length
      · exact (hadj i hi1).1
      · have hieq : i = bs.length - 1 := by omega
        subst hieq
        exact hlast_pos
  let s : ℕ → ℕ := fun j ↦ (bs[bs.length - j]!).1
  let t : ℕ → ℕ := fun j ↦ (bs[bs.length - j]!).2
  have hs_pos : ∀ j ∈ Finset.Icc 1 bs.length, 0 < s j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hidx : bs.length - j < bs.length := by omega
    dsimp only [s]
    rw [getElem!_pos bs (bs.length - j) hidx]
    exact (hpos (bs.length - j) hidx).1
  have ht_pos : ∀ j ∈ Finset.Icc 1 bs.length, 0 < t j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hidx : bs.length - j < bs.length := by omega
    dsimp only [t]
    rw [getElem!_pos bs (bs.length - j) hidx]
    exact (hpos (bs.length - j) hidx).2
  have hgen : genSeq hm hq μ = blocksToOps (blockList bs.length s t) := by
    rw [blockList_of_length_eq bs]
    exact (blocksToOps_opsToBlocks (genSeq hm hq μ)).symm
  rw [hgen]
  exact charPoly_blockList_monomial_counts hs_pos ht_pos

end Theorem37

section Section3Examples

/-- Three-block formula for `χ(M^{s_3} R^{t_3} M^{s_2} R^{t_2} M^{s_1} R^{t_1})`. -/
theorem example_charPoly_3blocks (s₁ s₂ s₃ t₁ t₂ t₃ : ℕ) :
    let s : ℕ → ℕ := fun j ↦ match j with | 1 => s₁ | 2 => s₂ | 3 => s₃ | _ => 0
    let t : ℕ → ℕ := fun j ↦ match j with | 1 => t₁ | 2 => t₂ | 3 => t₃ | _ => 0
    charPoly (blocksToOps (blockList 3 s t)) =
      mVar ^ (s₁ + s₂) * (mVar ^ s₃ - 1) + mVar ^ (s₁ + s₂) * qVar ^ t₃ -
        mVar ^ s₁ * qVar ^ t₃ + mVar ^ s₁ * qVar ^ (t₂ + t₃) +
        qVar ^ (t₂ + t₃) * (qVar ^ t₁ - 1) := by
  dsimp only
  rw [charPoly_blockList]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, blockSumS, blockSumT]
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h23 : Finset.Icc 2 3 = {2, 3} := by decide
  simp [h12, h13, h23]; ring

/-- Four-block formula for
`χ(M^{s_4} R^{t_4} M^{s_3} R^{t_3} M^{s_2} R^{t_2} M^{s_1} R^{t_1})`. -/
theorem example_charPoly_4blocks (s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ : ℕ) :
    let s : ℕ → ℕ := fun j ↦ match j with | 1 => s₁ | 2 => s₂ | 3 => s₃ | 4 => s₄ | _ => 0
    let t : ℕ → ℕ := fun j ↦ match j with | 1 => t₁ | 2 => t₂ | 3 => t₃ | 4 => t₄ | _ => 0
    charPoly (blocksToOps (blockList 4 s t)) =
      mVar ^ (s₁ + s₂ + s₃) * (mVar ^ s₄ - 1) +
        mVar ^ (s₁ + s₂) * qVar ^ t₄ * (mVar ^ s₃ - 1) +
        mVar ^ (s₁ + s₂) * qVar ^ (t₃ + t₄) +
        mVar ^ s₁ * qVar ^ (t₃ + t₄) * (qVar ^ t₂ - 1) +
        qVar ^ (t₂ + t₃ + t₄) * (qVar ^ t₁ - 1) := by
  dsimp only
  rw [charPoly_blockList]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, blockSumS, blockSumT]
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h14 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have h24 : Finset.Icc 2 4 = {2, 3, 4} := by decide
  have h34 : Finset.Icc 3 4 = {3, 4} := by decide
  simp [h12, h13, h14, h24, h34]; ring

private lemma blockSumS_const_one (r : ℕ) : blockSumS (fun _ ↦ 1) r = r := by
  simp [blockSumS, Nat.card_Icc]

private lemma blockSumT_const_one (k r : ℕ) :
    blockSumT (fun _ ↦ 1) k r = k + 1 - r := by
  simp [blockSumT, Nat.card_Icc]

/-- Characteristic polynomial of `(MR)^{2 * b + 1}`. -/
theorem charPoly_MRk_odd (b : ℕ) :
    let ops := blocksToOps (blockList (2 * b + 1) (fun _ ↦ 1) (fun _ ↦ 1))
    charPoly ops =
      (∑ i ∈ Finset.Icc 1 b, mVar ^ (2 * b + 1 - i) * qVar ^ (i - 1) * (mVar - 1)) +
        mVar ^ (b + 1) * qVar ^ b - mVar ^ b * qVar ^ b + mVar ^ b * qVar ^ (b + 1) +
        ∑ i ∈ Finset.Icc 1 b, mVar ^ (i - 1) * qVar ^ (2 * b + 1 - i) * (qVar - 1) := by
  dsimp only
  rw [charPoly_blockList_odd b (fun _ ↦ 1) (fun _ ↦ 1)]
  simp only [blockSumS_const_one, blockSumT_const_one, pow_one,
    show 2 * b + 1 + 1 - (b + 2) = b by omega,
    show 2 * b + 1 + 1 - (b + 1) = b + 1 by omega]
  have hs1 : ∑ i ∈ Finset.Icc 1 b,
        mVar ^ (2 * b + 1 - i) * qVar ^ (2 * b + 1 + 1 - (2 * b + 3 - i)) * (mVar - 1) =
      ∑ i ∈ Finset.Icc 1 b, mVar ^ (2 * b + 1 - i) * qVar ^ (i - 1) * (mVar - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show 2 * b + 1 + 1 - (2 * b + 3 - i) = i - 1 by omega]
  have hs2 : ∑ i ∈ Finset.Icc 1 b,
        mVar ^ (i - 1) * qVar ^ (2 * b + 1 + 1 - (i + 1)) * (qVar - 1) =
      ∑ i ∈ Finset.Icc 1 b, mVar ^ (i - 1) * qVar ^ (2 * b + 1 - i) * (qVar - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show 2 * b + 1 + 1 - (i + 1) = 2 * b + 1 - i by omega]
  rw [hs1, hs2]

/-- Characteristic polynomial of `(MR)^{2 * b}`. -/
theorem charPoly_MRk_even (b : ℕ) :
    let ops := blocksToOps (blockList (2 * b) (fun _ ↦ 1) (fun _ ↦ 1))
    charPoly ops =
      (∑ i ∈ Finset.Icc 1 b, mVar ^ (2 * b - i) * qVar ^ (i - 1) * (mVar - 1)) +
        mVar ^ b * qVar ^ b +
        ∑ i ∈ Finset.Icc 1 b, mVar ^ (i - 1) * qVar ^ (2 * b - i) * (qVar - 1) := by
  dsimp only
  rw [charPoly_blockList_even b (fun _ ↦ 1) (fun _ ↦ 1)]
  simp only [blockSumS_const_one, blockSumT_const_one, pow_one,
    show 2 * b + 1 - (b + 1) = b by omega]
  have hs1 : ∑ i ∈ Finset.Icc 1 b,
        mVar ^ (2 * b - i) * qVar ^ (2 * b + 1 - (2 * b + 2 - i)) * (mVar - 1) =
      ∑ i ∈ Finset.Icc 1 b, mVar ^ (2 * b - i) * qVar ^ (i - 1) * (mVar - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show 2 * b + 1 - (2 * b + 2 - i) = i - 1 by omega]
  have hs2 : ∑ i ∈ Finset.Icc 1 b,
        mVar ^ (i - 1) * qVar ^ (2 * b + 1 - (i + 1)) * (qVar - 1) =
      ∑ i ∈ Finset.Icc 1 b, mVar ^ (i - 1) * qVar ^ (2 * b - i) * (qVar - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show 2 * b + 1 - (i + 1) = 2 * b - i by omega]
  rw [hs1, hs2]

/-- Evaluating `χ((MR)^k)` on the diagonal `(x, x)` gives
`k * x ^ (k - 1) * (x - 1) + x ^ k = k * x ^ k + (x - k) * x ^ (k - 1)` for `k ≥ 1`. -/
theorem eval_charPoly_MRk_diag {k : ℕ} (hk : 1 ≤ k) (x : ℤ) :
    let ops := blocksToOps (blockList k (fun _ ↦ 1) (fun _ ↦ 1))
    MvPolynomial.eval ![x, x] (charPoly ops) = k * x ^ (k - 1) * (x - 1) + x ^ k ∧
      MvPolynomial.eval ![x, x] (charPoly ops) = (k : ℤ) * x ^ k + (x - k) * x ^ (k - 1) := by
  dsimp only
  have hxk : x ^ k = x * x ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one]
    ring
  have h1 : MvPolynomial.eval ![x, x] (charPoly (blocksToOps (blockList k (fun _ ↦ 1)
      (fun _ ↦ 1)))) = (k : ℤ) * x ^ (k - 1) * (x - 1) + x ^ k := by
    rw [charPoly_blockList, map_sub, map_sum, map_sum]
    have hpos : ∑ r ∈ Finset.range (k + 1),
          MvPolynomial.eval ![x, x]
            (mVar ^ (blockSumS (fun _ ↦ 1) r) * qVar ^ (blockSumT (fun _ ↦ 1) k (r + 1))) =
        (k + 1 : ℤ) * x ^ k := by
      have hterm : ∀ r ∈ Finset.range (k + 1),
          MvPolynomial.eval ![x, x]
            (mVar ^ (blockSumS (fun _ ↦ 1) r) * qVar ^ (blockSumT (fun _ ↦ 1) k (r + 1))) =
          x ^ k := by
        intro r hr; rw [Finset.mem_range] at hr
        rw [blockSumS_const_one, blockSumT_const_one]
        simp only [map_mul, map_pow, eval_mVar, eval_qVar]
        rw [← pow_add, show r + (k + 1 - (r + 1)) = k by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hneg : ∑ r ∈ Finset.range k,
          MvPolynomial.eval ![x, x]
            (mVar ^ (blockSumS (fun _ ↦ 1) r) * qVar ^ (blockSumT (fun _ ↦ 1) k (r + 2))) =
        (k : ℤ) * x ^ (k - 1) := by
      have hterm : ∀ r ∈ Finset.range k,
          MvPolynomial.eval ![x, x]
            (mVar ^ (blockSumS (fun _ ↦ 1) r) * qVar ^ (blockSumT (fun _ ↦ 1) k (r + 2))) =
          x ^ (k - 1) := by
        intro r hr; rw [Finset.mem_range] at hr
        rw [blockSumS_const_one, blockSumT_const_one]
        simp only [map_mul, map_pow, eval_mVar, eval_qVar]
        rw [← pow_add, show r + (k + 1 - (r + 2)) = k - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hpos, hneg, hxk]; ring
  exact ⟨h1, by rw [h1, hxk]; ring⟩

end Section3Examples

end Papers.arxiv_2609_08799.ConjAryPartition
