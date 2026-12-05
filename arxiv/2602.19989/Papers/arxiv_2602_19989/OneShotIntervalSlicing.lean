module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Papers.arxiv_2602_19989.Errata
public import Papers.arxiv_2602_19989.OneShotBlocks

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interval Slicing and Type I / Type II Classification

Provides the subinterval index sets, block-slice counts, sum decompositions, partial-sum
membership bridges, deterministic boundary/all-block exclusion lemmas, and Type I / Type II
classification predicates for concatenated block orderings (`arXiv:2602.19989v1`, Section 2.3):

1. **Proper and short subintervals (`properIntervals`, `shortProperIntervals`,
   `intervalSliceCount`, `intervalSliceFinset`)**: counts and index sets of `[l, r]` intersecting
   each equal-size block `[m_p + idx * q, m_p + (idx + 1) * q)`.
2. **Block sum decomposition and boundary exclusions (`revConcatBlocksIntervalSum`,
   `revConcatBlocksIntervalSum_decomp`, `sum_revConcatBlocks_inside_P_or_N_ne_zero`,
   `sum_revConcatBlocks_all_blocks_ne_zero`, `addDissociated_sum_ne_zero`)**: reduces interval
   sums on `revConcatBlocks p t n` to `P`, `t`, and `n` parts and rules out pure `P`/`N` and
   all-block intervals using `IsPartialSumSequencing (revConcatMid p δ n)`.
3. **Type I / Type II predicates (`IsTypeIIInterval`, `bigBlockSet`, `touchedBlockSet`,
   `card_touchedBlockSet_le`)**: identifies blocks intersecting `[l, r]` in `[K, q - K]`,
   `> q - K`, or `> 0` elements.

## Main declarations

* `Papers.arxiv_2602_19989.properIntervals`,
  `Papers.arxiv_2602_19989.shortProperIntervals`: proper and short subinterval index finsets.
* `Papers.arxiv_2602_19989.intervalSliceCount`,
  `Papers.arxiv_2602_19989.intervalSliceFinset`: per-block slice counts and index subsets.
* `Papers.arxiv_2602_19989.revConcatBlocksIntervalSum`,
  `Papers.arxiv_2602_19989.revConcatBlocksIntervalSum_decomp`,
  `Papers.arxiv_2602_19989.sum_revConcatBlocks_inside_P_or_N_ne_zero`,
  `Papers.arxiv_2602_19989.sum_revConcatBlocks_all_blocks_ne_zero`: interval sum decomposition
  and deterministic endpoint/full-block non-vanishing.
* `Papers.arxiv_2602_19989.IsTypeIIInterval`, `Papers.arxiv_2602_19989.bigBlockSet`,
  `Papers.arxiv_2602_19989.touchedBlockSet`,
  `Papers.arxiv_2602_19989.card_touchedBlockSet_le`: Type I / Type II slice sets.

## Source correspondence

* Section 2.3 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Proper Intervals, Slice Counts, and Block Sum Decomposition -/

/-- All proper nonempty subintervals `(l, r)` (`l ≤ r`, `r - l + 1 < N`) in `[0, N)`. -/
def properIntervals (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 ≤ p.2 ∧ p.2 - p.1 + 1 < N

/-- Proper nonempty subintervals of length at most `t` (`l ≤ r`, `r - l + 1 < N`,
`r - l + 1 ≤ t`). -/
def shortProperIntervals (t N : ℕ) : Finset (ℕ × ℕ) :=
  (properIntervals N).filter fun p ↦ p.2 - p.1 + 1 ≤ t

theorem mem_properIntervals_iff {N l r : ℕ} :
    (l, r) ∈ properIntervals N ↔ l ≤ r ∧ r < N ∧ r - l + 1 < N := by
  simp only [properIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hr⟩, hlr, hlen⟩
    exact ⟨hlr, hr, hlen⟩
  · rintro ⟨hlr, hr, hlen⟩
    exact ⟨⟨lt_of_le_of_lt hlr hr, hr⟩, hlr, hlen⟩

theorem mem_shortProperIntervals_iff {t N l r : ℕ} :
    (l, r) ∈ shortProperIntervals t N ↔ l ≤ r ∧ r < N ∧ r - l + 1 < N ∧ r - l + 1 ≤ t := by
  simp only [shortProperIntervals, Finset.mem_filter, mem_properIntervals_iff, and_assoc]

theorem card_properIntervals_le (N : ℕ) : #(properIntervals N) ≤ N ^ 2 := by
  have hsub : properIntervals N ⊆ Finset.range N ×ˢ Finset.range N := Finset.filter_subset _ _
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_product, Finset.card_range, sq])

/-- Closed-form cardinality of `[l, r] ∩ [m_p + idx * q, m_p + (idx + 1) * q)`. -/
@[expose] def intervalSliceCount {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) : ℕ :=
  min (r + 1) (m_p + (idx.1 + 1) * q) - max l (m_p + idx.1 * q)

/-- Definitional unfolding of `intervalSliceCount`. -/
theorem intervalSliceCount_def {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) :
    intervalSliceCount m_p q l r idx =
      min (r + 1) (m_p + (idx.1 + 1) * q) - max l (m_p + idx.1 * q) :=
  rfl

/-- Finset of indices `k : Fin q` whose position `m_p + idx * q + k` lies in `[l, r]`. -/
def intervalSliceFinset {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) : Finset (Fin q) :=
  Finset.univ.filter fun k : Fin q ↦ l ≤ m_p + idx.1 * q + k.1 ∧ m_p + idx.1 * q + k.1 ≤ r

theorem mem_intervalSliceFinset_iff {M : ℕ} {m_p q l r : ℕ} {idx : Fin M} {k : Fin q} :
    k ∈ intervalSliceFinset m_p q l r idx ↔
      l ≤ m_p + idx.1 * q + k.1 ∧ m_p + idx.1 * q + k.1 ≤ r := by
  simp [intervalSliceFinset]

theorem card_intervalSliceFinset_eq {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) :
    #(intervalSliceFinset m_p q l r idx) = intervalSliceCount m_p q l r idx := by
  let a := m_p + idx.1 * q
  let b := m_p + (idx.1 + 1) * q
  have hbq : b = a + q := by dsimp [a, b]; ring
  let lo := max l a
  let hi := min (r + 1) b
  change #(Finset.univ.filter fun k : Fin q ↦ l ≤ a + k.1 ∧ a + k.1 ≤ r) = hi - lo
  have hbij : #(Finset.univ.filter fun k : Fin q ↦ l ≤ a + k.1 ∧ a + k.1 ≤ r) =
      #(Finset.Ico lo hi) := by
    refine Finset.card_bij (fun k _ ↦ a + k.1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ hEq ↦ ?_)
      (fun x hx ↦ ?_)
    · have hm := (Finset.mem_filter.mp hk).2
      have hk_lt := k.2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact Fin.ext (by omega)
    · have hxI := Finset.mem_Ico.mp hx
      have hxa : a ≤ x := (le_max_right l a).trans hxI.1
      have hxb : x < a + q := hbq ▸ hxI.2.trans_le (min_le_right _ _)
      have hxl : l ≤ x := (le_max_left l a).trans hxI.1
      have hxr : x ≤ r := Nat.lt_succ_iff.mp (hxI.2.trans_le (min_le_left _ _))
      refine ⟨⟨x - a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by dsimp only; omega⟩
      dsimp only
      omega
  rw [hbij, Nat.card_Ico]

theorem intervalSliceCount_le_q {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) :
    intervalSliceCount m_p q l r idx ≤ q := by
  rw [← card_intervalSliceFinset_eq]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)

theorem intervalSliceCount_eq_q_iff {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) (hq : 0 < q) :
    intervalSliceCount m_p q l r idx = q ↔
      l ≤ m_p + idx.1 * q ∧ m_p + (idx.1 + 1) * q ≤ r + 1 := by
  dsimp only [intervalSliceCount]
  rw [show m_p + (idx.1 + 1) * q = m_p + idx.1 * q + q by ring]
  omega

theorem intervalSliceCount_pos_iff {M : ℕ} (m_p q l r : ℕ) (idx : Fin M) :
    0 < intervalSliceCount m_p q l r idx ↔
      max l (m_p + idx.1 * q) < min (r + 1) (m_p + (idx.1 + 1) * q) := by
  dsimp only [intervalSliceCount]
  omega

theorem intervalSliceFinset_eq_univ_of_count_eq {M : ℕ} {m_p q l r : ℕ} {idx : Fin M}
    (h : intervalSliceCount m_p q l r idx = q) :
    intervalSliceFinset m_p q l r idx = Finset.univ := by
  ext k
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le k.1) k.2
  rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq] at h
  have hk : k.1 < q := k.2
  have hmul : (idx.1 + 1) * q = idx.1 * q + q := by ring
  simp only [intervalSliceFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

theorem intervalSliceCount_eq_q_of_between {M : ℕ} {m_p q l r : ℕ} {idx₁ idx idx₂ : Fin M}
    (h₁ : idx₁ < idx) (h₂ : idx < idx₂) (hc₁ : 0 < intervalSliceCount m_p q l r idx₁)
    (hc₂ : 0 < intervalSliceCount m_p q l r idx₂) :
    intervalSliceCount m_p q l r idx = q := by
  have hq : 0 < q := hc₁.trans_le (intervalSliceCount_le_q _ _ _ _ _)
  rw [intervalSliceCount_pos_iff] at hc₁ hc₂
  rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq]
  have hi₁ : idx₁.1 + 1 ≤ idx.1 := h₁
  have hi₂ : idx.1 + 1 ≤ idx₂.1 := h₂
  have hm₁ : (idx₁.1 + 1) * q ≤ idx.1 * q := Nat.mul_le_mul_right q hi₁
  have hm₂ : (idx.1 + 1) * q ≤ idx₂.1 * q := Nat.mul_le_mul_right q hi₂
  omega

/-- The sum of `revConcatBlocks p t n` over the subinterval `[l, r]`. -/
def revConcatBlocksIntervalSum {G : Type*} [AddCommMonoid G] {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G) (l r : ℕ) : G :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m_p + M * q + m_n) ↦ l ≤ i.1 ∧ i.1 ≤ r),
    revConcatBlocks p t n i

theorem revConcatBlocksIntervalSum_decomp {G : Type*} [AddCommMonoid G] {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G) (l r : ℕ) :
    revConcatBlocksIntervalSum p t n l r =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r),
          p i) +
        (∑ idx : Fin M, ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
          l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r), n j) := by
  classical
  let I := Finset.univ.filter (fun i : Fin (m_p + M * q + m_n) ↦ l ≤ i.1 ∧ i.1 ≤ r)
  let I_P := I.filter (fun i ↦ i.1 < m_p)
  let I_mid := I.filter (fun i ↦ m_p ≤ i.1 ∧ i.1 < m_p + M * q)
  let I_N := I.filter (fun i ↦ m_p + M * q ≤ i.1)
  have hpart₁ : I = (I_P ∪ I_mid) ∪ I_N := by
    ext i
    simp only [I, I_P, I_mid, I_N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hdisj₁ : Disjoint (I_P ∪ I_mid) I_N := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [I_P, I_mid, I_N, Finset.mem_union, Finset.mem_filter] at hi₁ hi₂
    omega
  have hdisj₂ : Disjoint I_P I_mid := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [I_P, I_mid, Finset.mem_filter] at hi₁ hi₂
    omega
  change ∑ i ∈ I, revConcatBlocks p t n i = _
  rw [hpart₁, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂]
  have hsum_P : ∑ i ∈ I_P, revConcatBlocks p t n i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r),
        p i := by
    refine Finset.sum_bij (fun i hi ↦ ⟨m_p - 1 - i.1, by
        have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun i hi ↦ by
        have hm := (Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2
        have hlt := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega)
      (fun i₁ h₁ i₂ h₂ hEq ↦ by
        have ht₁ := (Finset.mem_filter.mp h₁).2
        have ht₂ := (Finset.mem_filter.mp h₂).2
        have hv := Fin.ext_iff.mp hEq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun k hk ↦ by
        have hkm := (Finset.mem_filter.mp hk).2
        have hlt : m_p - 1 - k.1 < m_p := by omega
        refine ⟨⟨m_p - 1 - k.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hlt⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun i hi ↦ by
        have hlt := (Finset.mem_filter.mp hi).2
        exact revConcatBlocks_lt_mp p t n i hlt)
  have hsum_N : ∑ j ∈ I_N, revConcatBlocks p t n j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r), n j := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - (m_p + M * q), by
        have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩)
      (fun i hi ↦ by
        have hm := (Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2
        have hge := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega)
      (fun i₁ h₁ i₂ h₂ hEq ↦ by
        have ht₁ := (Finset.mem_filter.mp h₁).2
        have ht₂ := (Finset.mem_filter.mp h₂).2
        have hv := Fin.ext_iff.mp hEq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        have hjm := (Finset.mem_filter.mp hj).2
        have hjlt := j.2
        refine ⟨⟨m_p + M * q + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun i hi ↦ by
        have hge := (Finset.mem_filter.mp hi).2
        exact revConcatBlocks_ge_mid p t n i hge)
  have hsum_mid : ∑ i ∈ I_mid, revConcatBlocks p t n i =
      ∑ idx : Fin M, ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k := by
    let φ : (Σ _idx : Fin M, Fin q) → Fin (m_p + M * q + m_n) := fun x ↦
      ⟨m_p + x.1.1 * q + x.2.1, by have := x.1.2; have := x.2.2; nlinarith⟩
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ ↦ φ x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ hEq ↦ ?_)
      (fun i hi ↦ ?_) (fun x _ ↦ ?_)
    · have hmem := mem_intervalSliceFinset_iff.mp (Finset.mem_sigma.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
      dsimp only [φ]
      have h1 := x.1.2
      have h2 := x.2.2
      exact ⟨by omega, by nlinarith⟩
    · have hv := Fin.ext_iff.mp hEq
      dsimp only [φ] at hv
      have h1 : x₁.1.1 * q + x₁.2.1 = x₂.1.1 * q + x₂.2.1 := by omega
      have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le x₁.2.1) x₁.2.2
      have hidx : x₁.1 = x₂.1 := Fin.ext (by
        have ha : (x₁.1.1 * q + x₁.2.1) / q = (x₂.1.1 * q + x₂.2.1) / q := congrArg (· / q) h1
        rw [mul_comm x₁.1.1 q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt x₁.2.2, add_zero,
          mul_comm x₂.1.1 q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt x₂.2.2, add_zero] at ha
        exact ha)
      have hrem : x₁.2.1 = x₂.2.1 := by
        have hb : (x₁.1.1 * q + x₁.2.1) % q = (x₂.1.1 * q + x₂.2.1) % q := congrArg (· % q) h1
        rw [mul_comm x₁.1.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt x₁.2.2,
          mul_comm x₂.1.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt x₂.2.2] at hb
        exact hb
      cases x₁; cases x₂
      simp only at hidx hrem
      subst hidx
      congr 1
      exact Fin.ext hrem
    · have him := (Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2
      have hrange := (Finset.mem_filter.mp hi).2
      have hq_pos : 0 < q := by
        by_contra hq0
        have hq_zero : q = 0 := by omega
        have hMq0 : M * q = 0 := by simp [hq_zero]
        omega
      let off := i.1 - m_p
      have hoff_lt : off < M * q := by omega
      have hdiv_lt : off / q < M := Nat.div_lt_of_lt_mul (mul_comm M q ▸ hoff_lt)
      let idx : Fin M := ⟨off / q, hdiv_lt⟩
      let k : Fin q := ⟨off % q, Nat.mod_lt off hq_pos⟩
      have hmul_add : idx.1 * q + k.1 = off := by
        dsimp only [idx, k]
        rw [mul_comm, Nat.div_add_mod]
      refine ⟨⟨idx, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [mem_intervalSliceFinset_iff]
        dsimp only [idx, k] at hmul_add ⊢
        omega
      · exact Fin.ext (by dsimp only [φ]; omega)
    · exact (revConcatBlocks_mid p t n x.1 x.2).symm
  rw [hsum_P, hsum_mid, hsum_N]

theorem suffix_rev_sum_mem_initialSegmentSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m_p : ℕ} (p : Fin m_p → G) {l : ℕ} (hl : l ≤ m_p) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1), p i) ∈
      initialSegmentSums p := by
  by_cases hlt : l < m_p
  · rw [mem_initialSegmentSums_iff]
    right
    let k : Fin m_p := ⟨m_p - 1 - l, by omega⟩
    refine ⟨k, ?_⟩
    rw [partialSum_eq_sum_filter]
    refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, k]
    omega
  · have hle : l = m_p := by omega
    have hempty : Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := i.2
      omega
    rw [hempty, Finset.sum_empty]
    exact (mem_initialSegmentSums_iff p 0).mpr (Or.inl rfl)

theorem prefix_n_sum_mem_initialSegmentSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m_n M q m_p : ℕ} (n : Fin m_n → G) {r : ℕ} (hr : r < m_p + M * q + m_n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦ m_p + M * q + j.1 ≤ r), n j) ∈
      initialSegmentSums n := by
  by_cases hge : m_p + M * q ≤ r
  · rw [mem_initialSegmentSums_iff]
    right
    let k : Fin m_n := ⟨r - (m_p + M * q), by omega⟩
    refine ⟨k, ?_⟩
    rw [partialSum_eq_sum_filter]
    refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, k]
    omega
  · have hempty : Finset.univ.filter (fun j : Fin m_n ↦ m_p + M * q + j.1 ≤ r) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    exact (mem_initialSegmentSums_iff n 0).mpr (Or.inl rfl)

theorem addDissociated_sum_ne_zero {G : Type*} [AddCommGroup G]
    {D S : Finset G} (hD : AddDissociated (D : Set G)) (hSD : S ⊆ D) (hne : S.Nonempty) :
    ∑ x ∈ S, x ≠ 0 := by
  intro h0
  have h1 : S = ∅ := hD (Finset.coe_subset.mpr hSD) (by simp) (by simpa using h0)
  exact hne.ne_empty h1

theorem sum_intervalSliceFinset_prefix_eq_partialSum {G : Type*} [AddCommGroup G]
    {m_p M q : ℕ} {t : Fin M → Fin q → G} {l r : ℕ} {idx : Fin M}
    (hl : l ≤ m_p + idx.1 * q) (hr : m_p + idx.1 * q ≤ r) (hr' : r < m_p + (idx.1 + 1) * q) :
    ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k =
      partialSum (t idx) ⟨r - (m_p + idx.1 * q), by
        have hmul : (idx.1 + 1) * q = idx.1 * q + q := by ring
        omega⟩ := by
  rw [partialSum_eq_sum_filter]
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_intervalSliceFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem sum_intervalSliceFinset_suffix_eq_partialSum_rev {G : Type*} [AddCommGroup G]
    {m_p M q : ℕ} {t : Fin M → Fin q → G} {l r : ℕ} {idx : Fin M}
    (hl1 : m_p + idx.1 * q ≤ l) (hl2 : l < m_p + (idx.1 + 1) * q)
    (hr : m_p + (idx.1 + 1) * q ≤ r + 1) :
    ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k =
      partialSum (fun u : Fin q ↦ t idx u.rev) ⟨m_p + (idx.1 + 1) * q - 1 - l, by
        have hmul : (idx.1 + 1) * q = idx.1 * q + q := by ring
        omega⟩ := by
  have hmul : (idx.1 + 1) * q = idx.1 * q + q := by ring
  rw [partialSum_eq_sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k.rev)
    (fun k hk ↦ by
      have hm := mem_intervalSliceFinset_iff.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      have hrev := Fin.val_rev k
      omega)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hu
      have hrev := Fin.val_rev u
      refine ⟨u.rev, mem_intervalSliceFinset_iff.mpr ⟨by omega, by
        have := u.2; omega⟩, Fin.rev_rev u⟩)
    (fun k _ ↦ by simp)

theorem sum_revConcatBlocks_inside_P_or_N_ne_zero {G : Type*} [AddCommGroup G]
    {m_p M q m_n t_weak : ℕ} {p : Fin m_p → G} {t : Fin M → Fin q → G} {n : Fin m_n → G}
    {δ : G} (hMq : 0 < M * q) (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + M * q + m_n) (ht : r - l + 1 ≤ t_weak)
    (hzero : ∀ idx : Fin M, intervalSliceCount m_p q l r idx = 0) :
    revConcatBlocksIntervalSum p t n l r ≠ 0 := by
  have hno : r < m_p ∨ m_p + M * q ≤ l := by
    by_contra hnot
    push Not at hnot
    have hmid_l : l < m_p + M * q := hnot.2
    have hmid_r : m_p ≤ r := hnot.1
    have hi : max l m_p < min (r + 1) (m_p + M * q) := by omega
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hMq; omega
    let x := max l m_p
    let idx : Fin M := ⟨(x - m_p) / q, Nat.div_lt_of_lt_mul (mul_comm M q ▸ by omega)⟩
    have hx_eq : idx.1 * q + (x - m_p) % q = x - m_p := by
      dsimp [idx]; rw [mul_comm, Nat.div_add_mod]
    have hx_rem : (x - m_p) % q < q := Nat.mod_lt _ hq_pos
    have hpos : 0 < intervalSliceCount m_p q l r idx := by
      rw [intervalSliceCount_pos_iff]
      have hmul : (idx.1 + 1) * q = idx.1 * q + q := by ring
      omega
    exact (hzero idx).not_gt hpos
  rw [isWeakPartialSumSequencing_iff_forall_subinterval] at hseq
  rcases hno with hr_lt | hl_ge
  · have hlen : r - l + 1 < m_p + 1 + m_n := by omega
    have hne := hseq l r hlr (by omega) hlen ht
    have heq : revConcatBlocksIntervalSum p t n l r =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m_p + 1 + m_n) ↦ l ≤ k.1 ∧ k.1 ≤ r),
          revConcatMid p δ n k := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
          have hm := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k hk ↦ ⟨⟨k.1, by have hm := (Finset.mem_filter.mp hk).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩)
        (fun i hi ↦ by
          have hm := (Finset.mem_filter.mp hi).2
          rw [revConcatBlocks_lt_mp p t n i (by omega), revConcatMid_apply,
            dite_eq_left (by dsimp only; omega)])
    rwa [heq]
  · let l' := l - (M * q - 1)
    let r' := r - (M * q - 1)
    have hl'r' : l' ≤ r' := by dsimp [l', r']; omega
    have hr'_lt : r' < m_p + 1 + m_n := by dsimp [r']; omega
    have hlen : r' - l' + 1 < m_p + 1 + m_n := by dsimp [l', r']; omega
    have hne := hseq l' r' hl'r' hr'_lt hlen (by dsimp [l', r']; omega)
    have heq : revConcatBlocksIntervalSum p t n l r =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m_p + 1 + m_n) ↦ l' ≤ k.1 ∧ k.1 ≤ r'),
          revConcatMid p δ n k := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - (M * q - 1), by
          have hm := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩)
        (fun i hi ↦ by
          have hm := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [l', r']; omega)
        (fun i₁ h₁ i₂ h₂ hEq ↦ by
          have hm₁ := (Finset.mem_filter.mp h₁).2
          have hm₂ := (Finset.mem_filter.mp h₂).2
          have hv := Fin.ext_iff.mp hEq
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun k hk ↦ by
          have hm := (Finset.mem_filter.mp hk).2
          have hk_lt := k.2
          refine ⟨⟨k.1 + (M * q - 1), by dsimp [l', r'] at hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [l', r'] at hm ⊢; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
        (fun i hi ↦ by
          have hm := (Finset.mem_filter.mp hi).2
          rw [revConcatBlocks_ge_mid p t n i (by omega), revConcatMid_apply,
            dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
          congr 1
          exact Fin.ext (by dsimp; omega))
    rwa [heq]

theorem sum_revConcatBlocks_all_blocks_ne_zero {G : Type*} [AddCommGroup G]
    {m_p M q m_n t_weak : ℕ} {p : Fin m_p → G} {t : Fin M → Fin q → G} {n : Fin m_n → G}
    {δ : G} (hMq : 0 < M * q) (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (hsum_δ : ∑ idx : Fin M, ∑ k : Fin q, t idx k = δ)
    {l r : ℕ} (hl : l ≤ m_p) (hr_ge : m_p + M * q ≤ r + 1) (hr_lt : r < m_p + M * q + m_n)
    (hlen : r - l + 1 < m_p + M * q + m_n) (ht : r - l + 1 ≤ t_weak) :
    revConcatBlocksIntervalSum p t n l r ≠ 0 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hMq; omega
  have hall : ∀ idx : Fin M, intervalSliceCount m_p q l r idx = q := fun idx ↦ by
    rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq_pos]
    have h1 := Nat.le_add_right m_p (idx.1 * q)
    have h2 : (idx.1 + 1) * q ≤ M * q := Nat.mul_le_mul_right q idx.2
    omega
  rw [revConcatBlocksIntervalSum_decomp]
  have hmid : (∑ idx : Fin M, ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) = δ := by
    rw [← hsum_δ]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [intervalSliceFinset_eq_univ_of_count_eq (hall idx)]
  have hP_eq : Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) =
      Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _
    omega
  have hN_eq : Finset.univ.filter (fun j : Fin m_n ↦
      l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r) =
      Finset.univ.filter (fun j : Fin m_n ↦ m_p + M * q + j.1 ≤ r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _
    omega
  rw [hmid, hP_eq, hN_eq]
  let l' := l
  let r' := r - (M * q - 1)
  have hl'r' : l' ≤ r' := by dsimp [l', r']; omega
  have hr'_lt : r' < m_p + 1 + m_n := by dsimp [r']; omega
  have hlen' : r' - l' + 1 < m_p + 1 + m_n := by dsimp [l', r']; omega
  rw [isWeakPartialSumSequencing_iff_forall_subinterval] at hseq
  have hne := hseq l' r' hl'r' hr'_lt hlen' (by dsimp [l', r']; omega)
  let I := Finset.univ.filter (fun k : Fin (m_p + 1 + m_n) ↦ l' ≤ k.1 ∧ k.1 ≤ r')
  let I_P := I.filter (fun k ↦ k.1 < m_p)
  let I_δ := I.filter (fun k ↦ k.1 = m_p)
  let I_N := I.filter (fun k ↦ m_p < k.1)
  have hpart : I = (I_P ∪ I_δ) ∪ I_N := by
    ext k
    simp only [I, I_P, I_δ, I_N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj₁ : Disjoint (I_P ∪ I_δ) I_N := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    simp only [I_P, I_δ, I_N, Finset.mem_union, Finset.mem_filter] at h₁ h₂
    omega
  have hdisj₂ : Disjoint I_P I_δ := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    simp only [I_P, I_δ, Finset.mem_filter] at h₁ h₂
    omega
  have hI_δ : I_δ = {⟨m_p, by omega⟩} := by
    ext k
    simp only [I_δ, I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    dsimp only [l', r']
    constructor
    · rintro ⟨_, hk⟩; exact hk
    · intro hk; rw [hk]; exact ⟨⟨hl, by omega⟩, rfl⟩
  have hsum_P : ∑ k ∈ I_P, revConcatMid p δ n k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1), p i := by
    refine Finset.sum_bij (fun k hk ↦ ⟨m_p - 1 - k.1, by
        have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun k hk ↦ by
        have hm := (Finset.mem_filter.mp ((Finset.mem_filter.mp hk).1)).2
        have hlt := (Finset.mem_filter.mp hk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [l'] at hm ⊢; omega⟩)
      (fun k₁ h₁ k₂ h₂ hEq ↦ by
        have ht₁ := (Finset.mem_filter.mp h₁).2
        have ht₂ := (Finset.mem_filter.mp h₂).2
        have hv := Fin.ext_iff.mp hEq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun i hi ↦ by
        have hm := (Finset.mem_filter.mp hi).2
        refine ⟨⟨m_p - 1 - i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp [l', r']; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦ by
        have hlt := (Finset.mem_filter.mp hk).2
        rw [revConcatMid_apply, dite_eq_left hlt])
  have hsum_N : ∑ k ∈ I_N, revConcatMid p δ n k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦ m_p + M * q + j.1 ≤ r), n j := by
    have hMq_sub : M * q = (M * q - 1) + 1 := (Nat.sub_add_cancel hMq).symm
    have hr_sub : M * q - 1 ≤ r := by omega
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - (m_p + 1), by
        have := (Finset.mem_filter.mp hk).2; have := k.2; omega⟩)
      (fun k hk ↦ by
        have hm := (Finset.mem_filter.mp ((Finset.mem_filter.mp hk).1)).2
        have hgt := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [r'] at hm ⊢
        rw [hMq_sub]
        omega)
      (fun k₁ h₁ k₂ h₂ hEq ↦ by
        have ht₁ := (Finset.mem_filter.mp h₁).2
        have ht₂ := (Finset.mem_filter.mp h₂).2
        have hv := Fin.ext_iff.mp hEq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        have hm := (Finset.mem_filter.mp hj).2
        refine ⟨⟨m_p + 1 + j.1, by have := j.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp [l', r']; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦ by
        have hgt := (Finset.mem_filter.mp hk).2
        rw [revConcatMid_apply, dite_eq_right (by omega), dite_eq_right (by omega)])
  have hsum_δ : ∑ k ∈ I_δ, revConcatMid p δ n k = δ := by
    rw [hI_δ, Finset.sum_singleton, revConcatMid_apply, dite_eq_right (Nat.lt_irrefl _),
      dite_eq_left rfl]
  have htot : (∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1), p i) + δ +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦ m_p + M * q + j.1 ≤ r), n j) =
      ∑ k ∈ I, revConcatMid p δ n k := by
    rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, hsum_P, hsum_δ, hsum_N]
  rw [htot]
  exact hne

/-! ### 2. Type I / Type II Classification and Touched Block Cardinality -/

/-- Interval `(l, r)` is of Type II if some block `idx : Fin M` intersects `[l, r]` in between
`K` and `q - K` elements. -/
@[expose] def IsTypeIIInterval (m_p M q K l r : ℕ) : Prop :=
  ∃ idx : Fin M, K ≤ intervalSliceCount m_p q l r idx ∧ intervalSliceCount m_p q l r idx ≤ q - K

instance instDecidableIsTypeIIInterval (m_p M q K l r : ℕ) :
    Decidable (IsTypeIIInterval m_p M q K l r) :=
  inferInstanceAs (Decidable (∃ idx : Fin M,
    K ≤ intervalSliceCount m_p q l r idx ∧ intervalSliceCount m_p q l r idx ≤ q - K))

/-- Blocks `idx : Fin M` containing more than `q - K` elements of `[l, r]`. -/
def bigBlockSet (m_p M q K l r : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun idx ↦ q - K < intervalSliceCount m_p q l r idx

/-- Blocks `idx : Fin M` intersecting `[l, r]` in at least one element. -/
def touchedBlockSet (m_p M q l r : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun idx ↦ 0 < intervalSliceCount m_p q l r idx

theorem mem_bigBlockSet_iff {m_p M q K l r : ℕ} {idx : Fin M} :
    idx ∈ bigBlockSet m_p M q K l r ↔ q - K < intervalSliceCount m_p q l r idx := by
  simp [bigBlockSet]

theorem mem_touchedBlockSet_iff {m_p M q l r : ℕ} {idx : Fin M} :
    idx ∈ touchedBlockSet m_p M q l r ↔ 0 < intervalSliceCount m_p q l r idx := by
  simp [touchedBlockSet]

theorem bigBlockSet_subset_touchedBlockSet {m_p M q K l r : ℕ} :
    bigBlockSet m_p M q K l r ⊆ touchedBlockSet m_p M q l r := fun idx h ↦ by
  rw [mem_touchedBlockSet_iff]
  have hlt := mem_bigBlockSet_iff.mp h
  omega

theorem bigBlockSet_isInterval {m_p M q K l r : ℕ} (hKq : 4 * K ≤ q) (hK1 : 1 ≤ K)
    {idx₁ idx idx₂ : Fin M} (h₁ : idx₁ < idx) (h₂ : idx < idx₂)
    (hb₁ : idx₁ ∈ bigBlockSet m_p M q K l r) (hb₂ : idx₂ ∈ bigBlockSet m_p M q K l r) :
    idx ∈ bigBlockSet m_p M q K l r := by
  rw [mem_bigBlockSet_iff]
  have hc₁ := mem_touchedBlockSet_iff.mp (bigBlockSet_subset_touchedBlockSet hb₁)
  have hc₂ := mem_touchedBlockSet_iff.mp (bigBlockSet_subset_touchedBlockSet hb₂)
  rw [intervalSliceCount_eq_q_of_between h₁ h₂ hc₁ hc₂]
  omega

/-- An interval of length at most `t` touches at most `t` blocks. -/
theorem card_touchedBlockSet_le {M : ℕ} (m_p q l r t : ℕ) (hlr : l ≤ r)
    (hlen : r - l + 1 ≤ t) :
    #(touchedBlockSet m_p M q l r) ≤ t := by
  let g : Fin M → ℕ := fun idx ↦ max l (m_p + idx.1 * q)
  have hmem : ∀ idx ∈ touchedBlockSet m_p M q l r, g idx ∈ Finset.Icc l r := fun idx hidx ↦ by
    have hp := (intervalSliceCount_pos_iff m_p q l r idx).mp (mem_touchedBlockSet_iff.mp hidx)
    dsimp only [g]
    exact Finset.mem_Icc.mpr ⟨le_max_left _ _, by omega⟩
  have hinj : Set.InjOn g (touchedBlockSet m_p M q l r) := by
    intro idx₁ h₁ idx₂ h₂ hEq
    have hp₁ := (intervalSliceCount_pos_iff m_p q l r idx₁).mp (mem_touchedBlockSet_iff.mp h₁)
    have hp₂ := (intervalSliceCount_pos_iff m_p q l r idx₂).mp (mem_touchedBlockSet_iff.mp h₂)
    dsimp [g] at hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have hm1 : (idx₁.1 + 1) * q ≤ idx₂.1 * q := Nat.mul_le_mul_right q hlt
      omega
    · have hm2 : (idx₂.1 + 1) * q ≤ idx₁.1 * q := Nat.mul_le_mul_right q hgt
      omega
  have hcard := Finset.card_le_card_of_injOn g hmem hinj
  rw [Nat.card_Icc] at hcard
  exact hcard.trans (by omega)

end Papers.arxiv_2602_19989
