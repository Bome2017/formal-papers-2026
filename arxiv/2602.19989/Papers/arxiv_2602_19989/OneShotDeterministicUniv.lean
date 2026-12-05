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
public import Papers.arxiv_2602_19989.OneShotBlockSeq
public import Papers.arxiv_2602_19989.OneShotDeterministic
public import Papers.arxiv_2602_19989.OneShotIntervalSlicing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Deterministic Zero-Sum Exclusion for Full `bigBlockSet` (`2 ≤ s`)

Proves `oneShotSeq_typeI_univ_big_ne_zero`: in the `2 ≤ s` one-shot model, every proper nonempty
Type I subinterval touching every block in `> q - K` positions (`bigBlockSet = Finset.univ`)
deterministically has nonzero sum for `ω ∈ Fintype.piFinset (oneShotSupport ...)`, using
`IsPartialSumSequencing (revConcatMid p δ n)`, `IsAcceptableHead`, `IsAcceptableTail`, and
`AddDissociated ((D 0 ∪ D (s - 1) ∪ {δ} : Finset G) : Set G)` (`arXiv:2602.19989v1`, Section 2.3).

## Main declarations

* `Papers.arxiv_2602_19989.oneShotSeq_typeI_univ_big_ne_zero`: deterministic non-vanishing for
  proper nonempty intervals with `bigBlockSet = Finset.univ`.

## Source correspondence

* Section 2.3 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

* Uses `IsAcceptableTail` on `bt_{4s-1} ∘ Fin.rev` (item 3 of `Papers.arxiv_2602_19989.Errata`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-- In the `2 ≤ s` regime, every proper nonempty Type I interval with `bigBlockSet = Finset.univ`
deterministically has nonzero sum for `ω ∈ piFinset oneShotSupport`. -/
theorem oneShotSeq_typeI_univ_big_ne_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n t_weak : ℕ} (hq : m = 4 * q) (_hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    {p : Fin m_p → G} {n : Fin m_n → G} {δ : G}
    (hδ_def : δ = ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d)
    (hD_aug_diss : AddDissociated ((D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩ ∪ {δ} :
      Finset G) : Set G))
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    (hω : ω ∈ Fintype.piFinset (oneShotSupport hq hs e₀ e_last p n δ K))
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + (4 * s) * q + m_n)
    (hlen : r - l + 1 < m_p + (4 * s) * q + m_n) (ht : r - l + 1 ≤ t_weak)
    (hbig_univ : bigBlockSet m_p (4 * s) q K l r = Finset.univ) :
    revConcatBlocksIntervalSum p (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n
      l r ≠ 0 := by
  let t := oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  have hq_pos : 0 < q := by omega
  have hMq_pos : 0 < (4 * s) * q := by positivity
  have hsum_δ : ∑ idx : Fin (4 * s), ∑ k : Fin q, t idx k = δ :=
    (blockSum_oneShotSeq_eq_delta hq hs hD_card hD_diss e₀ e_last hKq ω).trans hδ_def.symm
  have hbig_all : ∀ idx : Fin (4 * s), q - K < intervalSliceCount m_p q l r idx := fun idx ↦ by
    have hm : idx ∈ bigBlockSet m_p (4 * s) q K l r := hbig_univ ▸ Finset.mem_univ idx
    exact mem_bigBlockSet_iff.mp hm
  have hcnt0 : 0 < intervalSliceCount m_p q l r (⟨0, by omega⟩ : Fin (4 * s)) :=
    (Nat.zero_le (q - K)).trans_lt (hbig_all ⟨0, by omega⟩)
  have hcnt_last : 0 < intervalSliceCount m_p q l r (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) :=
    (Nat.zero_le (q - K)).trans_lt (hbig_all ⟨4 * s - 1, by omega⟩)
  have hmid_full : ∀ idx : Fin (4 * s), 0 < idx.1 → idx.1 < 4 * s - 1 →
      intervalSliceCount m_p q l r idx = q := fun idx h1 h2 ↦
    intervalSliceCount_eq_q_of_between (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h2) hcnt0 hcnt_last
  have hl_upper : l < m_p + K := by
    have hb0 := hbig_all ⟨0, by omega⟩
    have hm0 := (intervalSliceCount_pos_iff m_p q l r (⟨0, by omega⟩ : Fin (4 * s))).mp hcnt0
    rw [intervalSliceCount_def] at hb0
    dsimp only at hb0 hm0
    omega
  have hr_lower : m_p + (4 * s) * q < r + 1 + K := by
    have hbL := hbig_all ⟨4 * s - 1, by omega⟩
    have hmL :=
      (intervalSliceCount_pos_iff m_p q l r (⟨4 * s - 1, by omega⟩ : Fin (4 * s))).mp hcnt_last
    have hmul : ((4 * s - 1 : ℕ) + 1) * q = (4 * s) * q := by congr 1; omega
    have hq_eq : (4 * s) * q = (4 * s - 1) * q + q := by rw [← hmul, Nat.add_mul, one_mul]
    rw [intervalSliceCount_def] at hbL
    dsimp only at hbL hmL
    rw [hmul] at hbL hmL
    rw [hq_eq] at hbL hmL ⊢
    omega
  by_cases hl_le : l ≤ m_p <;> by_cases hr_ge : m_p + (4 * s) * q ≤ r + 1
  · exact sum_revConcatBlocks_all_blocks_ne_zero hMq_pos hseq hsum_δ hl_le hr_ge hr hlen ht
  · have hr_lt : r + 1 < m_p + (4 * s) * q := Nat.lt_of_not_le hr_ge
    have hcnt_0 : intervalSliceCount m_p q l r (⟨0, by omega⟩ : Fin (4 * s)) = q := by
      rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq_pos]
      have h1 : m_p + (0 + 1) * q ≤ m_p + (4 * s - 1) * q := by
        have : 1 ≤ 4 * s - 1 := by omega
        nlinarith
      have h2 :=
        (intervalSliceCount_pos_iff m_p q l r (⟨4 * s - 1, by omega⟩ : Fin (4 * s))).mp hcnt_last
      dsimp at h2 ⊢; omega
    have hm_le_r : m_p ≤ r := by
      have hsq : q ≤ (4 * s) * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    have hP_eq : Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) =
        Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro _; omega
    have hN_empty : Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    let idxL : Fin (4 * s) := ⟨4 * s - 1, by omega⟩
    let k₂ := m_p + (4 * s) * q - (r + 1)
    have hk₂_pos : 1 ≤ k₂ := Nat.sub_pos_of_lt hr_lt
    have hk₂_lt : k₂ < K := by dsimp [k₂]; omega
    have hr_in_L : m_p + idxL.1 * q ≤ r := by
      have hm := (intervalSliceCount_pos_iff m_p q l r idxL).mp hcnt_last
      dsimp [idxL] at hm ⊢; omega
    have hmul_L : (idxL.1 + 1) * q = (4 * s) * q := by dsimp [idxL]; congr 1; omega
    have hslice_L : (∑ k ∈ intervalSliceFinset m_p q l r idxL, t idxL k) =
        (∑ k : Fin q, t idxL k) -
          partialSum (fun u : Fin q ↦ t idxL u.rev) ⟨k₂ - 1, by omega⟩ := by
      have hcompl_set : Finset.univ =
          intervalSliceFinset m_p q l r idxL ∪
            Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, mem_intervalSliceFinset_iff,
          Finset.mem_filter, true_and, true_iff]
        have hleft : l ≤ m_p + idxL.1 * q + k.1 := by omega
        omega
      have hdisj : Disjoint (intervalSliceFinset m_p q l r idxL)
          (Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r)) := by
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        rw [mem_intervalSliceFinset_iff] at hk₁
        have hm₂ := (Finset.mem_filter.mp hk₂).2
        omega
      have htot := Finset.sum_union hdisj (f := t idxL)
      rw [← hcompl_set] at htot
      have htail_sum : (∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r),
          t idxL k) =
          partialSum (fun u : Fin q ↦ t idxL u.rev) ⟨k₂ - 1, by omega⟩ := by
        rw [partialSum_eq_sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k.rev)
          (fun k hk ↦ by
            have hm := (Finset.mem_filter.mp hk).2
            have hk_lt : k.1 < q := k.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev, k₂]
            have hq_eq : (4 * s) * q = idxL.1 * q + q := by rw [← hmul_L]; ring
            omega)
          (fun _ _ _ _ h ↦ Fin.rev_injective h)
          (fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, k₂] at hu
            have hq_eq : (4 * s) * q = idxL.1 * q + q := by rw [← hmul_L]; ring
            refine ⟨u.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
              Fin.rev_rev u⟩)
          (fun k _ ↦ by simp)
      rw [htail_sum] at htot
      exact eq_sub_of_add_eq htot.symm
    have hother_full : ∀ idx : Fin (4 * s), idx ≠ idxL →
        ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k = ∑ k : Fin q, t idx k := fun idx hne ↦ by
      have hfull : intervalSliceCount m_p q l r idx = q := by
        rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
        · have : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hcnt_0
        · exact hmid_full idx hpos (by
            have := idx.2
            have hne1 : idx.1 ≠ 4 * s - 1 := fun h ↦ hne (Fin.ext h)
            omega)
      rw [intervalSliceFinset_eq_univ_of_count_eq hfull]
    have hmid_eq : (∑ idx : Fin (4 * s), ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
        δ - partialSum (fun u : Fin q ↦ t idxL u.rev) ⟨k₂ - 1, by omega⟩ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idxL), hslice_L]
      have herase : (∑ idx ∈ Finset.univ.erase idxL,
          ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
          ∑ idx ∈ Finset.univ.erase idxL, ∑ k : Fin q, t idx k :=
        Finset.sum_congr rfl fun idx hidx ↦ hother_full idx (Finset.ne_of_mem_erase hidx)
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ (fun idx ↦ ∑ k : Fin q, t idx k)
        (Finset.mem_univ idxL)
      rw [hsum_δ] at htot
      rw [← htot]
      abel
    rw [revConcatBlocksIntervalSum_decomp, hP_eq, hN_empty, Finset.sum_empty, add_zero, hmid_eq]
    have htail : IsAcceptableTail p n δ K (fun u : Fin q ↦ t idxL u.rev) := by
      have hmem_tail := (mem_oneShotSupport_tail_iff hq hs e₀ e_last p n δ K _).mp
        ((Fintype.mem_piFinset.mp hω) .tail)
      have heq : (fun u : Fin q ↦ t idxL u.rev) =
          (fun r : Fin q ↦
            (e_last ((ω .tail).raw.down ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev :=
        funext fun u ↦ oneShotBlockSeq_last_apply hq hs hD_card hD_diss e₀ e_last hKq ω u.rev
      rwa [heq]
    have hsp_mem := suffix_rev_sum_mem_initialSegmentSums p hl_le
    have hacc := (isAcceptableTail_def p n δ K _).mp htail k₂ hk₂_pos (le_min hk₂_lt.le (by omega))
    intro heq0
    apply hacc
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hsp_mem, ?_⟩)
    exact eq_of_sub_eq_zero (by rw [← heq0]; abel)
  · have hl_lt : m_p < l := Nat.lt_of_not_le hl_le
    have hcnt_last_eq : intervalSliceCount m_p q l r (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) =
        q := by
      rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq_pos]
      have hmul : ((4 * s - 1 : ℕ) + 1) * q = (4 * s) * q := by congr 1; omega
      have h1 : m_p + (4 * s - 1) * q ≥ m_p + q := by
        have : 1 ≤ 4 * s - 1 := by omega
        nlinarith
      dsimp only
      rw [hmul]
      omega
    have hP_empty : Finset.univ.filter (fun i : Fin m_p ↦
        l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    have hl_le_top : l ≤ m_p + (4 * s) * q := by
      have hq_le : q ≤ (4 * s) * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    have hN_eq : Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r) =
        Finset.univ.filter (fun j : Fin m_n ↦ m_p + (4 * s) * q + j.1 ≤ r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro _; omega
    let idx0 : Fin (4 * s) := ⟨0, by omega⟩
    let k₁ := l - m_p
    have hk₁_pos : 1 ≤ k₁ := Nat.sub_pos_of_lt hl_lt
    have hk₁_lt : k₁ < K := by dsimp [k₁]; omega
    have hslice_0 : (∑ k ∈ intervalSliceFinset m_p q l r idx0, t idx0 k) =
        (∑ k : Fin q, t idx0 k) - partialSum (t idx0) ⟨k₁ - 1, by omega⟩ := by
      have hcompl_set : Finset.univ =
          Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁) ∪
            intervalSliceFinset m_p q l r idx0 := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          mem_intervalSliceFinset_iff, true_iff, k₁, idx0]
        have h1 : m_p + 0 * q + k.1 ≤ r := by
          have : k.1 < q := k.2
          have : q ≤ (4 * s) * q := Nat.le_mul_of_pos_left q (by omega)
          omega
        omega
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁))
          (intervalSliceFinset m_p q l r idx0) := by
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        have hm₁ := (Finset.mem_filter.mp hk₁).2
        have hm₂ := mem_intervalSliceFinset_iff.mp hk₂
        dsimp [k₁, idx0] at hm₁ hm₂
        omega
      have htot := Finset.sum_union hdisj (f := t idx0)
      rw [← hcompl_set] at htot
      have hhead_sum : (∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁), t idx0 k) =
          partialSum (t idx0) ⟨k₁ - 1, by omega⟩ := by
        rw [partialSum_eq_sum_filter]
        refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hhead_sum] at htot
      exact eq_sub_of_add_eq (by rw [add_comm, ← htot])
    have hother_full : ∀ idx : Fin (4 * s), idx ≠ idx0 →
        ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k = ∑ k : Fin q, t idx k := fun idx hne ↦ by
      have hfull : intervalSliceCount m_p q l r idx = q := by
        by_cases hlast : idx.1 = 4 * s - 1
        · have : idx = ⟨4 * s - 1, by omega⟩ := Fin.ext hlast
          rw [this]; exact hcnt_last_eq
        · have hpos : 0 < idx.1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
          exact hmid_full idx hpos (by have := idx.2; omega)
      rw [intervalSliceFinset_eq_univ_of_count_eq hfull]
    have hmid_eq : (∑ idx : Fin (4 * s), ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
        δ - partialSum (t idx0) ⟨k₁ - 1, by omega⟩ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0), hslice_0]
      have herase : (∑ idx ∈ Finset.univ.erase idx0,
          ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
          ∑ idx ∈ Finset.univ.erase idx0, ∑ k : Fin q, t idx k :=
        Finset.sum_congr rfl fun idx hidx ↦ hother_full idx (Finset.ne_of_mem_erase hidx)
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ (fun idx ↦ ∑ k : Fin q, t idx k)
        (Finset.mem_univ idx0)
      rw [hsum_δ] at htot
      rw [← htot]
      abel
    rw [revConcatBlocksIntervalSum_decomp, hP_empty, Finset.sum_empty, zero_add, hmid_eq, hN_eq]
    have hhead : IsAcceptableHead p n δ K (t idx0) := by
      have hmem_head := (mem_oneShotSupport_head_iff hq hs e₀ e_last p n δ K _).mp
        ((Fintype.mem_piFinset.mp hω) .head)
      have heq : t idx0 = fun i : Fin q ↦ (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1 :=
        funext fun i ↦ oneShotBlockSeq_zero_apply hq hs hD_card hD_diss e₀ e_last hKq ω i
      rwa [heq]
    have hsn_mem := prefix_n_sum_mem_initialSegmentSums (M := 4 * s) (q := q) (m_p := m_p) n hr
    have hacc := (isAcceptableHead_def p n δ K _).mp hhead k₁ hk₁_pos (le_min hk₁_lt.le (by omega))
    intro heq0
    apply hacc
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hsn_mem, ?_⟩)
    exact eq_of_sub_eq_zero (by rw [← heq0]; abel)
  · have hl_lt : m_p < l := Nat.lt_of_not_le hl_le
    have hr_lt : r + 1 < m_p + (4 * s) * q := Nat.lt_of_not_le hr_ge
    have hP_empty : Finset.univ.filter (fun i : Fin m_p ↦
        l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    have hN_empty : Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    let idx0 : Fin (4 * s) := ⟨0, by omega⟩
    let idxL : Fin (4 * s) := ⟨4 * s - 1, by omega⟩
    have hidx_ne : idx0 ≠ idxL := fun h ↦ by
      have hv := Fin.ext_iff.mp h; dsimp [idx0, idxL] at hv; omega
    let k₁ := l - m_p
    let k₂ := m_p + (4 * s) * q - (r + 1)
    have hk₁_pos : 1 ≤ k₁ := Nat.sub_pos_of_lt hl_lt
    have hk₁_lt : k₁ < K := by dsimp [k₁]; omega
    have hk₂_pos : 1 ≤ k₂ := Nat.sub_pos_of_lt hr_lt
    have hk₂_lt : k₂ < K := by dsimp [k₂]; omega
    have hmul_L : (idxL.1 + 1) * q = (4 * s) * q := by dsimp [idxL]; congr 1; omega
    have hslice_0 : (∑ k ∈ intervalSliceFinset m_p q l r idx0, t idx0 k) =
        (∑ k : Fin q, t idx0 k) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁), t idx0 k := by
      have hcompl_set : Finset.univ =
          Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁) ∪
            intervalSliceFinset m_p q l r idx0 := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          mem_intervalSliceFinset_iff, true_iff, k₁, idx0]
        have h1 : m_p + 0 * q + k.1 ≤ r := by
          have : k.1 < q := k.2
          have hsq : 8 * q ≤ (4 * s) * q := Nat.mul_le_mul_right q (by omega)
          omega
        omega
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁))
          (intervalSliceFinset m_p q l r idx0) := by
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        have hm₁ := (Finset.mem_filter.mp hk₁).2
        have hm₂ := mem_intervalSliceFinset_iff.mp hk₂
        dsimp [k₁, idx0] at hm₁ hm₂; omega
      have htot := Finset.sum_union hdisj (f := t idx0)
      rw [← hcompl_set] at htot
      exact eq_sub_of_add_eq (by rw [add_comm, ← htot])
    have hslice_L : (∑ k ∈ intervalSliceFinset m_p q l r idxL, t idxL k) =
        (∑ k : Fin q, t idxL k) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r), t idxL k := by
      have hcompl_set : Finset.univ =
          intervalSliceFinset m_p q l r idxL ∪
            Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, mem_intervalSliceFinset_iff,
          Finset.mem_filter, true_and, true_iff]
        have h1 : l ≤ m_p + idxL.1 * q + k.1 := by
          have : q ≤ idxL.1 * q := Nat.le_mul_of_pos_left q (by dsimp [idxL]; omega)
          omega
        omega
      have hdisj : Disjoint (intervalSliceFinset m_p q l r idxL)
          (Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r)) := by
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        rw [mem_intervalSliceFinset_iff] at hk₁
        have hm₂ := (Finset.mem_filter.mp hk₂).2
        omega
      have htot := Finset.sum_union hdisj (f := t idxL)
      rw [← hcompl_set] at htot
      exact eq_sub_of_add_eq htot.symm
    have hother_full : ∀ idx : Fin (4 * s), idx ≠ idx0 → idx ≠ idxL →
        ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k = ∑ k : Fin q, t idx k := by
      intro idx h0 hL
      have hpos : 0 < idx.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have hlt : idx.1 < 4 * s - 1 := by
        have := idx.2
        have hne : idx.1 ≠ 4 * s - 1 := fun h ↦ hL (Fin.ext h)
        omega
      rw [intervalSliceFinset_eq_univ_of_count_eq (hmid_full idx hpos hlt)]
    let K₀ := Finset.univ.filter (fun k : Fin q ↦ k.1 < k₁)
    let KL := Finset.univ.filter (fun k : Fin q ↦ m_p + idxL.1 * q + k.1 > r)
    have hmid_eq : (∑ idx : Fin (4 * s), ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
        δ - (∑ k ∈ K₀, t idx0 k + ∑ k ∈ KL, t idxL k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
      have hL_in : idxL ∈ Finset.univ.erase idx0 :=
        Finset.mem_erase.mpr ⟨hidx_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hL_in, hslice_0, hslice_L]
      have herase : (∑ idx ∈ (Finset.univ.erase idx0).erase idxL,
          ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
          ∑ idx ∈ (Finset.univ.erase idx0).erase idxL, ∑ k : Fin q, t idx k :=
        Finset.sum_congr rfl fun idx hidx ↦ hother_full idx
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hidx)) (Finset.ne_of_mem_erase hidx)
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ (fun idx ↦ ∑ k : Fin q, t idx k)
        (Finset.mem_univ idx0)
      have htot2 := Finset.add_sum_erase (Finset.univ.erase idx0)
        (fun idx ↦ ∑ k : Fin q, t idx k) hL_in
      rw [← htot2] at htot
      rw [hsum_δ] at htot
      rw [← htot]
      abel
    rw [revConcatBlocksIntervalSum_decomp, hP_empty, Finset.sum_empty, zero_add,
      hN_empty, Finset.sum_empty, add_zero, hmid_eq]
    have hord0 := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx0
    have hordL := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idxL
    let S₁ := K₀.image (t idx0)
    let S₂ := KL.image (t idxL)
    have hS₁_sub : S₁ ⊆ D ⟨0, by omega⟩ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hb0 : blockOfIdx idx0 = ⟨0, by omega⟩ := blockOfIdx_zero (by omega)
      exact hb0 ▸ oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx0 (hord0.2.1 k)
    have hS₂_sub : S₂ ⊆ D ⟨s - 1, by omega⟩ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hbL : blockOfIdx idxL = ⟨s - 1, by omega⟩ := blockOfIdx_last (by omega)
      exact hbL ▸ oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idxL (hordL.2.1 k)
    have hS_disj : Disjoint S₁ S₂ :=
      Finset.disjoint_of_subset_left hS₁_sub
        (Finset.disjoint_of_subset_right hS₂_sub
          (hD_pair (by intro h; have := Fin.ext_iff.mp h; dsimp at this; omega)))
    have hsum_drop : ∑ k ∈ K₀, t idx0 k + ∑ k ∈ KL, t idxL k = ∑ x ∈ S₁ ∪ S₂, x := by
      rw [Finset.sum_union hS_disj]
      congr 1
      · exact (Finset.sum_image (f := id) (g := t idx0) fun _ _ _ _ h ↦ hord0.1 h).symm
      · exact (Finset.sum_image (f := id) (g := t idxL) fun _ _ _ _ h ↦ hordL.1 h).symm
    rw [hsum_drop]
    intro heq0
    have hsum_eq : ∑ x ∈ S₁ ∪ S₂, x = ∑ x ∈ ({δ} : Finset G), x := by
      rw [Finset.sum_singleton]
      exact (eq_of_sub_eq_zero heq0).symm
    have hsub₁ : ((S₁ ∪ S₂ : Finset G) : Set G) ⊆
        ((D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩ ∪ {δ} : Finset G) : Set G) := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx1 | hx2
      · exact Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hS₁_sub hx1)))
      · exact Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_union_right _ (hS₂_sub hx2)))
    have hsub₂ : (({δ} : Finset G) : Set G) ⊆
        ((D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩ ∪ {δ} : Finset G) : Set G) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    have hset_eq : S₁ ∪ S₂ = {δ} := hD_aug_diss hsub₁ hsub₂ hsum_eq
    have hne1 : S₁.Nonempty := by
      refine Finset.Nonempty.image ⟨⟨0, hq_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩ _
      dsimp; omega
    have hne2 : S₂.Nonempty := by
      refine Finset.Nonempty.image ⟨⟨q - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩ _
      have hq_eq : (4 * s) * q = idxL.1 * q + q := by rw [← hmul_L]; ring
      dsimp; omega
    have hcard := congrArg Finset.card hset_eq
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_singleton] at hcard
    have := hne1.card_pos
    have := hne2.card_pos
    omega

end Papers.arxiv_2602_19989
