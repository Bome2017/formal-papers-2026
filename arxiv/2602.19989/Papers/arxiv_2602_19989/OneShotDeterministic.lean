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
public import Papers.arxiv_2602_19989.OneShotIntervalSlicing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Deterministic Zero-Sum Exclusions for Empty `bigBlockSet` (`2 ≤ s`)

Provides the total block-sum identity `blockSum_oneShotSeq_eq_delta` and the deterministic
non-vanishing theorem `oneShotSeq_typeI_empty_big_ne_zero` for proper nonempty Type I subintervals
with empty `bigBlockSet` in the `2 ≤ s` one-shot model (`arXiv:2602.19989v1`, Section 2.3).

## Main declarations

* `Papers.arxiv_2602_19989.blockSum_oneShotSeq_eq_delta`: total sum over all `4 * s` quarter
  blocks equals `∑ ℓ : Fin s, ∑ d ∈ D ℓ, d`.
* `Papers.arxiv_2602_19989.oneShotSeq_typeI_empty_big_ne_zero`: every proper nonempty Type I
  subinterval with `bigBlockSet = ∅` deterministically has nonzero sum for
  `ω ∈ Fintype.piFinset (oneShotSupport ...)`.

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

private lemma filter_P_eq_empty_of_le (m_p l r : ℕ) (hl : m_p ≤ l) :
    Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) = ∅ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

private lemma filter_N_eq_empty_of_lt (m_p M q m_n l r : ℕ) (hr : r < m_p + M * q) :
    Finset.univ.filter (fun j : Fin m_n ↦
      l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r) = ∅ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

private lemma filter_P_eq_ge_of_le (m_p l r : ℕ) (hr : m_p ≤ r) :
    Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r) =
      Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  omega

private lemma filter_N_eq_le_of_le (m_p M q m_n l r : ℕ) (hl : l ≤ m_p + M * q) :
    Finset.univ.filter (fun j : Fin m_n ↦
      l ≤ m_p + M * q + j.1 ∧ m_p + M * q + j.1 ≤ r) =
      Finset.univ.filter (fun j : Fin m_n ↦ m_p + M * q + j.1 ≤ r) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  omega

/-- The sum of all `4 * s` quarter blocks of `oneShotBlockSeq` equals
`∑ ℓ : Fin s, ∑ d ∈ D ℓ, d`. -/
theorem blockSum_oneShotSeq_eq_delta {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    ∑ idx : Fin (4 * s), ∑ k : Fin q,
        oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idx k =
      ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d := by
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  have hblock : ∀ idx : Fin (4 * s),
      ∑ k : Fin q, oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idx k =
        ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x := fun idx ↦
    (oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx).2.2
  simp_rw [hblock]
  rw [← Finset.sum_fiberwise_of_maps_to (g := blockOfIdx)
    (fun idx _ ↦ Finset.mem_univ (blockOfIdx idx))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hfilt : Finset.univ.filter (fun idx : Fin (4 * s) ↦ blockOfIdx idx = ℓ) =
      partsOfBlock ℓ := by
    ext idx
    simp [mem_partsOfBlock_iff]
  rw [hfilt]
  exact sum_partsOfBlock_oneShotBlockSet hq hs hD4 e₀ e_last ω ℓ

/-- In the `2 ≤ s` regime, every proper nonempty Type I interval with `bigBlockSet = ∅`
deterministically has nonzero sum for `ω ∈ piFinset oneShotSupport`. -/
theorem oneShotSeq_typeI_empty_big_ne_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n t_weak : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    {p : Fin m_p → G} {n : Fin m_n → G} {δ : G}
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    (hω : ω ∈ Fintype.piFinset (oneShotSupport hq hs e₀ e_last p n δ K))
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + (4 * s) * q + m_n)
    (_hlen : r - l + 1 < m_p + (4 * s) * q + m_n) (ht : r - l + 1 ≤ t_weak)
    (hnot2 : ¬ IsTypeIIInterval m_p (4 * s) q K l r)
    (hbig0 : bigBlockSet m_p (4 * s) q K l r = ∅) :
    revConcatBlocksIntervalSum p (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n
      l r ≠ 0 := by
  let t := oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  have hltK : ∀ idx : Fin (4 * s), intervalSliceCount m_p q l r idx < K := fun idx ↦ by
    by_contra hge
    push Not at hge
    by_cases hgt : q - K < intervalSliceCount m_p q l r idx
    · have hmem : idx ∈ bigBlockSet m_p (4 * s) q K l r := mem_bigBlockSet_iff.mpr hgt
      rw [hbig0] at hmem
      exact Finset.notMem_empty idx hmem
    · exact hnot2 ⟨idx, hge, Nat.le_of_not_lt hgt⟩
  have hq_pos : 0 < q := by omega
  have hMq_pos : 0 < (4 * s) * q := by positivity
  let T := touchedBlockSet m_p (4 * s) q l r
  by_cases hT_empty : T = ∅
  · refine sum_revConcatBlocks_inside_P_or_N_ne_zero hMq_pos hseq hlr hr ht fun idx ↦ ?_
    by_contra hpos
    have hmem : idx ∈ T := mem_touchedBlockSet_iff.mpr (Nat.pos_of_ne_zero hpos)
    rw [hT_empty] at hmem
    exact Finset.notMem_empty idx hmem
  · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
    let idx₁ := T.min' hT_ne
    let idx₂ := T.max' hT_ne
    have hidx₁_mem : idx₁ ∈ T := Finset.min'_mem T hT_ne
    have hidx₂_mem : idx₂ ∈ T := Finset.max'_mem T hT_ne
    have hcnt₁_pos : 0 < intervalSliceCount m_p q l r idx₁ := mem_touchedBlockSet_iff.mp hidx₁_mem
    have hcnt₂_pos : 0 < intervalSliceCount m_p q l r idx₂ := mem_touchedBlockSet_iff.mp hidx₂_mem
    have hcnt₁_lt : intervalSliceCount m_p q l r idx₁ < K := hltK idx₁
    have hcnt₂_lt : intervalSliceCount m_p q l r idx₂ < K := hltK idx₂
    have hzero_outside : ∀ idx : Fin (4 * s), idx < idx₁ ∨ idx₂ < idx →
        intervalSliceFinset m_p q l r idx = ∅ := fun idx h ↦ by
      rw [← Finset.card_eq_zero, card_intervalSliceFinset_eq]
      by_contra hnz
      have hm : idx ∈ T := mem_touchedBlockSet_iff.mpr (Nat.pos_of_ne_zero hnz)
      rcases h with hlt | hgt
      · exact (Finset.min'_le T idx hm).not_gt hlt
      · exact (Finset.le_max' T idx hm).not_gt hgt
    have hadj : idx₁ = idx₂ ∨ idx₂.1 = idx₁.1 + 1 := by
      have hle : idx₁ ≤ idx₂ := Finset.min'_le T idx₂ hidx₂_mem
      by_contra hnot
      have hlt2 : idx₁.1 + 1 < idx₂.1 := by
        rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt
        · exact absurd (Fin.ext heq) (fun h ↦ hnot (Or.inl h))
        · omega
      let idxM : Fin (4 * s) := ⟨idx₁.1 + 1, by have := idx₂.2; omega⟩
      have hcntM := intervalSliceCount_eq_q_of_between (idx := idxM)
        (Fin.lt_def.mpr (by dsimp [idxM]; omega))
        (Fin.lt_def.mpr (by dsimp [idxM]; omega)) hcnt₁_pos hcnt₂_pos
      have := hltK idxM
      omega
    rcases hadj with hsame | hsucc
    · have hsum_mid : (∑ idx : Fin (4 * s), ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
          ∑ k ∈ intervalSliceFinset m_p q l r idx₁, t idx₁ k := by
        refine Finset.sum_eq_single idx₁ (fun idx _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        have hout : idx < idx₁ ∨ idx₂ < idx := by
          by_contra hnot
          have hc : idx₁ ≤ idx ∧ idx ≤ idx₂ := by omega
          exact hne (le_antisymm (hsame ▸ hc.2) hc.1)
        rw [hzero_outside idx hout, Finset.sum_empty]
      by_cases hl_lt : l < m_p
      · have hidx₁_0 : idx₁ = ⟨0, by omega⟩ := by
          by_contra hne0
          have h0pos : 0 < intervalSliceCount m_p q l r (⟨0, by omega⟩ : Fin (4 * s)) := by
            rw [intervalSliceCount_pos_iff]
            have hm1 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
            have h0lt : 0 < idx₁.1 := Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h)
            have hqle : q ≤ idx₁.1 * q := Nat.le_mul_of_pos_left q h0lt
            dsimp only
            omega
          have h0mem : (⟨0, by omega⟩ : Fin (4 * s)) ∈ T := mem_touchedBlockSet_iff.mpr h0pos
          exact hne0 (le_antisymm (Finset.min'_le T _ h0mem)
            (Fin.le_def.mpr (Nat.zero_le idx₁.1)))
        have hr_lt : r < m_p + q := by
          by_contra hr_ge
          have h1pos : 0 < intervalSliceCount m_p q l r (⟨1, by omega⟩ : Fin (4 * s)) := by
            rw [intervalSliceCount_pos_iff]
            have hm1 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
            have hq2 : (1 + 1) * q = q + q := by ring
            dsimp only
            omega
          have h1mem : (⟨1, by omega⟩ : Fin (4 * s)) ∈ T := mem_touchedBlockSet_iff.mpr h1pos
          have h1le : (⟨1, by omega⟩ : Fin (4 * s)) ≤ idx₁ := hsame ▸ Finset.le_max' T _ h1mem
          rw [hidx₁_0] at h1le
          exact absurd (Fin.le_def.mp h1le) (by dsimp; omega)
        have hle1 : q ≤ (4 * s) * q := Nat.le_mul_of_pos_left q (by omega)
        have hN_empty := filter_N_eq_empty_of_lt m_p (4 * s) q m_n l r (by omega)
        have hr_ge : m_p ≤ r := by
          have := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
          rw [hidx₁_0] at this
          dsimp at this
          omega
        have hP_eq := filter_P_eq_ge_of_le m_p l r hr_ge
        have hcnt₀ : intervalSliceCount m_p q l r idx₁ = r + 1 - m_p := by
          rw [intervalSliceCount_def, hidx₁_0]
          dsimp only
          omega
        rw [revConcatBlocksIntervalSum_decomp, hP_eq, hsum_mid, hN_empty, Finset.sum_empty,
          add_zero, hidx₁_0, sum_intervalSliceFinset_prefix_eq_partialSum (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)]
        have hhead : IsAcceptableHead p n δ K (t ⟨0, by omega⟩) := by
          have hmem_head := (mem_oneShotSupport_head_iff hq hs e₀ e_last p n δ K _).mp
            ((Fintype.mem_piFinset.mp hω) .head)
          have heq : t ⟨0, by omega⟩ =
              fun i : Fin q ↦ (e₀ ((ω .head).raw.down ⟨i.1, by omega⟩)).1 :=
            funext fun i ↦ oneShotBlockSeq_zero_apply hq hs hD_card hD_diss e₀ e_last hKq ω i
          rwa [heq]
        have hsp_mem := suffix_rev_sum_mem_initialSegmentSums p hl_lt.le
        have hr_ltK : r + 1 - m_p < K := hcnt₀ ▸ hcnt₁_lt
        have hacc := (isAcceptableHead_def p n δ K _).mp hhead (r + 1 - m_p)
          (by omega) (le_min hr_ltK.le (by omega))
        have hneq_sp : ∀ sp ∈ initialSegmentSums p,
            sp + partialSum (t ⟨0, by omega⟩) ⟨r + 1 - m_p - 1, by omega⟩ ≠ 0 := by
          intro sp hsp heq0
          apply hacc
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨sp, hsp, ?_⟩)
          exact (eq_neg_of_add_eq_zero_right heq0).symm
        have hidx_eq : (⟨r - (m_p + 0 * q), by omega⟩ : Fin q) =
            ⟨r + 1 - m_p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_eq]
        exact hneq_sp _ hsp_mem
      · have hl_ge : m_p ≤ l := Nat.le_of_not_lt hl_lt
        by_cases hr_ge : m_p + (4 * s) * q ≤ r
        · have hidx₁_last : idx₁ = ⟨4 * s - 1, by omega⟩ := by
            have hlast_pos : 0 < intervalSliceCount m_p q l r
                (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) := by
              rw [intervalSliceCount_pos_iff]
              have hm2 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
              have hle : (4 * s - 1 + 1) * q = (4 * s) * q := by
                rw [Nat.sub_add_cancel (by omega)]
              have hle_q : (4 * s - 1) * q + q = (4 * s) * q := by
                rw [← hle, add_mul, one_mul]
              have hle2 : idx₁.1 ≤ 4 * s - 1 := Nat.le_pred_of_lt idx₁.2
              have hle3 : m_p + idx₁.1 * q ≤ m_p + (4 * s - 1) * q :=
                Nat.add_le_add_left (Nat.mul_le_mul_right q hle2) m_p
              have hle4 : (idx₁.1 + 1) * q ≤ (4 * s) * q :=
                Nat.mul_le_mul_right q idx₁.2
              dsimp only
              omega
            have hmem : (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) ∈ T :=
              mem_touchedBlockSet_iff.mpr hlast_pos
            exact le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt idx₁.2))
              (hsame ▸ Finset.le_max' T _ hmem)
          have hl_ge_last : m_p + (4 * s - 1) * q ≤ l := by
            by_contra hl_lt_last
            have hprev_pos : 0 < intervalSliceCount m_p q l r
                (⟨4 * s - 2, by omega⟩ : Fin (4 * s)) := by
              rw [intervalSliceCount_pos_iff]
              have hmul : (4 * s - 2 + 1) * q = (4 * s - 1) * q := by congr 1; omega
              have hmul2 : (4 * s - 2) * q + q = (4 * s - 1) * q := by
                rw [← hmul, add_mul, one_mul]
              have hm1 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
              rw [hidx₁_last] at hm1
              dsimp only at hm1 ⊢
              omega
            have hmem : (⟨4 * s - 2, by omega⟩ : Fin (4 * s)) ∈ T :=
              mem_touchedBlockSet_iff.mpr hprev_pos
            have hle : idx₁ ≤ (⟨4 * s - 2, by omega⟩ : Fin (4 * s)) := Finset.min'_le T _ hmem
            rw [hidx₁_last] at hle
            exact absurd (Fin.le_def.mp hle) (by dsimp; omega)
          have hP_empty := filter_P_eq_empty_of_le m_p l r hl_ge
          have hmul_top : ((4 * s - 1 : ℕ) + 1) * q = (4 * s) * q := by congr 1; omega
          have hl_lt_top : l < m_p + (4 * s) * q := by
            have := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
            rw [hidx₁_last] at this
            dsimp at this
            omega
          have hN_eq := filter_N_eq_le_of_le m_p (4 * s) q m_n l r hl_lt_top.le
          rw [revConcatBlocksIntervalSum_decomp, hP_empty, Finset.sum_empty, zero_add, hsum_mid,
            hidx₁_last, sum_intervalSliceFinset_suffix_eq_partialSum_rev hl_ge_last
              (by dsimp; omega) (by dsimp; omega), hN_eq]
          have htail : IsAcceptableTail p n δ K
              (fun u : Fin q ↦ t ⟨4 * s - 1, by omega⟩ u.rev) := by
            have hmem_tail := (mem_oneShotSupport_tail_iff hq hs e₀ e_last p n δ K _).mp
              ((Fintype.mem_piFinset.mp hω) .tail)
            have heq : (fun u : Fin q ↦ t ⟨4 * s - 1, by omega⟩ u.rev) =
                (fun r : Fin q ↦
                  (e_last ((ω .tail).raw.down ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev :=
              funext fun u ↦ oneShotBlockSeq_last_apply hq hs hD_card hD_diss e₀ e_last hKq ω u.rev
            rwa [heq]
          have hsn_mem :=
            prefix_n_sum_mem_initialSegmentSums (M := 4 * s) (q := q) (m_p := m_p) n hr
          have hcnt_last : intervalSliceCount m_p q l r
              (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) = m_p + (4 * s) * q - l := by
            rw [intervalSliceCount_def]
            dsimp only
            rw [hmul_top]
            omega
          have hk'_pos : 1 ≤ m_p + (4 * s) * q - l := by omega
          have hk'_lt : m_p + (4 * s) * q - l < K := by
            rw [← hcnt_last, ← hidx₁_last]
            exact hcnt₁_lt
          have hacc := (isAcceptableTail_def p n δ K _).mp htail (m_p + (4 * s) * q - l) hk'_pos
            (le_min hk'_lt.le (by omega))
          have hneq_sn : ∀ sn ∈ initialSegmentSums n,
              partialSum (fun u : Fin q ↦ t ⟨4 * s - 1, by omega⟩ u.rev)
                ⟨m_p + (4 * s) * q - l - 1, by omega⟩ + sn ≠ 0 := by
            intro sn hsn heq0
            apply hacc
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨sn, hsn, ?_⟩)
            exact (eq_neg_of_add_eq_zero_left heq0).symm
          have hidx_eq : (⟨m_p + ((4 * s - 1) + 1) * q - 1 - l, by rw [hmul_top]; omega⟩ : Fin q) =
              ⟨m_p + (4 * s) * q - l - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hmul_top]; omega)
          rw [hidx_eq]
          exact hneq_sn _ hsn_mem
        · have hr_lt : r < m_p + (4 * s) * q := Nat.lt_of_not_le hr_ge
          have hP_empty := filter_P_eq_empty_of_le m_p l r hl_ge
          have hN_empty := filter_N_eq_empty_of_lt m_p (4 * s) q m_n l r hr_lt
          rw [revConcatBlocksIntervalSum_decomp, hP_empty, Finset.sum_empty, zero_add,
            hN_empty, Finset.sum_empty, add_zero, hsum_mid]
          let S_k := intervalSliceFinset m_p q l r idx₁
          let φ_t : Fin q → G := t idx₁
          have hord := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx₁
          let S_elem := S_k.image φ_t
          have hsum_img : ∑ k ∈ S_k, t idx₁ k = ∑ x ∈ S_elem, x :=
            (Finset.sum_image (f := id) (g := φ_t) fun _ _ _ _ h ↦ hord.1 h).symm
          have hS_sub : S_elem ⊆ D (blockOfIdx idx₁) := fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            exact oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx₁ (hord.2.1 k)
          have hS_ne : S_elem.Nonempty := by
            have hk_ne : S_k.Nonempty := by
              rw [← Finset.card_pos, card_intervalSliceFinset_eq]
              exact hcnt₁_pos
            exact Finset.Nonempty.image hk_ne _
          rw [hsum_img]
          exact addDissociated_sum_ne_zero (hD_diss (blockOfIdx idx₁)) hS_sub hS_ne
    · have hl_ge : m_p ≤ l := by
        by_contra hl_lt
        have h0pos : 0 < intervalSliceCount m_p q l r (⟨0, by omega⟩ : Fin (4 * s)) := by
          rw [intervalSliceCount_pos_iff]
          have hm2 := (intervalSliceCount_pos_iff m_p q l r idx₂).mp hcnt₂_pos
          have hqle : q ≤ idx₂.1 * q := Nat.le_mul_of_pos_left q (by omega)
          dsimp only
          omega
        have h0mem : (⟨0, by omega⟩ : Fin (4 * s)) ∈ T := mem_touchedBlockSet_iff.mpr h0pos
        have hidx₁0 : idx₁ = ⟨0, by omega⟩ :=
          le_antisymm (Finset.min'_le T _ h0mem) (Fin.le_def.mpr (Nat.zero_le idx₁.1))
        have hcnt0 : intervalSliceCount m_p q l r idx₁ = q := by
          rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq_pos, hidx₁0]
          have hm2 := (intervalSliceCount_pos_iff m_p q l r idx₂).mp hcnt₂_pos
          have hqle : 1 * q ≤ idx₂.1 * q := Nat.mul_le_mul_right q (by omega)
          dsimp only
          omega
        omega
      have hr_lt : r < m_p + (4 * s) * q := by
        by_contra hr_ge
        have hlast_pos : 0 < intervalSliceCount m_p q l r
            (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) := by
          rw [intervalSliceCount_pos_iff]
          have hm1 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
          have hle1 : idx₁.1 + 1 ≤ 4 * s - 1 := by omega
          have hmul : (4 * s - 1 + 1) * q = (4 * s) * q := by congr 1; omega
          have hlt_q : (4 * s - 1) * q < (4 * s) * q := by
            rw [← hmul, add_mul, one_mul]
            omega
          have hmul1 : (idx₁.1 + 1) * q ≤ (4 * s - 1) * q := Nat.mul_le_mul_right q hle1
          dsimp only
          omega
        have hmem : (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) ∈ T :=
          mem_touchedBlockSet_iff.mpr hlast_pos
        have hidx₂last : idx₂ = ⟨4 * s - 1, by omega⟩ :=
          le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt idx₂.2)) (Finset.le_max' T _ hmem)
        have hcnt_last : intervalSliceCount m_p q l r idx₂ = q := by
          rw [intervalSliceCount_eq_q_iff _ _ _ _ _ hq_pos, hidx₂last]
          have hm1 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
          have hle1 : (idx₁.1 + 1) * q ≤ (4 * s - 1) * q := Nat.mul_le_mul_right q (by omega)
          have hmul : (4 * s - 1 + 1) * q = (4 * s) * q := by congr 1; omega
          dsimp only
          omega
        omega
      have hP_empty := filter_P_eq_empty_of_le m_p l r hl_ge
      have hN_empty := filter_N_eq_empty_of_lt m_p (4 * s) q m_n l r hr_lt
      have hidx_ne : idx₁ ≠ idx₂ := fun h ↦ by rw [h] at hsucc; omega
      have hsum_mid : (∑ idx : Fin (4 * s), ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
          (∑ k ∈ intervalSliceFinset m_p q l r idx₁, t idx₁ k) +
          (∑ k ∈ intervalSliceFinset m_p q l r idx₂, t idx₂ k) := by
        have hpair : (∑ idx ∈ ({idx₁, idx₂} : Finset (Fin (4 * s))),
            ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) =
            (∑ k ∈ intervalSliceFinset m_p q l r idx₁, t idx₁ k) +
            (∑ k ∈ intervalSliceFinset m_p q l r idx₂, t idx₂ k) :=
          Finset.sum_pair hidx_ne
        rw [← hpair]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
        have hout : idx < idx₁ ∨ idx₂ < idx := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h1 : idx.1 ≠ idx₁.1 := fun h ↦ hnot.1 (Fin.ext h)
          have h2 : idx.1 ≠ idx₂.1 := fun h ↦ hnot.2 (Fin.ext h)
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · exact Or.inl hlt
          · exact Or.inr (Fin.lt_def.mpr (by omega))
        rw [hzero_outside idx hout, Finset.sum_empty]
      rw [revConcatBlocksIntervalSum_decomp, hP_empty, Finset.sum_empty, zero_add,
        hN_empty, Finset.sum_empty, add_zero, hsum_mid]
      have hl_in1 : m_p + idx₁.1 * q ≤ l := by
        by_contra hlt1
        have hm2 := (intervalSliceCount_pos_iff m_p q l r idx₂).mp hcnt₂_pos
        have hmul : (idx₁.1 + 1) * q ≤ idx₂.1 * q := Nat.mul_le_mul_right q (by omega)
        have hc1 : intervalSliceCount m_p q l r idx₁ = q :=
          (intervalSliceCount_eq_q_iff m_p q l r idx₁ hq_pos).mpr ⟨by omega, by omega⟩
        omega
      have hl_lt1 : l < m_p + (idx₁.1 + 1) * q :=
        (le_max_left _ _).trans_lt
          ((intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos |>.trans_le (min_le_right _ _))
      have hr_ge1 : m_p + (idx₁.1 + 1) * q ≤ r + 1 := by
        have hm2 := (intervalSliceCount_pos_iff m_p q l r idx₂).mp hcnt₂_pos
        have hmul : (idx₁.1 + 1) * q ≤ idx₂.1 * q := Nat.mul_le_mul_right q (by omega)
        omega
      have hl_le2 : l ≤ m_p + idx₂.1 * q := by
        have hmul : (idx₁.1 + 1) * q = idx₂.1 * q := by rw [hsucc]
        omega
      have hr_ge2 : m_p + idx₂.1 * q ≤ r := by
        have := (intervalSliceCount_pos_iff m_p q l r idx₂).mp hcnt₂_pos
        omega
      have hr_lt2 : r < m_p + (idx₂.1 + 1) * q := by
        by_contra hge2
        have hm1 := (intervalSliceCount_pos_iff m_p q l r idx₁).mp hcnt₁_pos
        have hmul : (idx₁.1 + 1) * q = idx₂.1 * q := by rw [hsucc]
        have hc2 : intervalSliceCount m_p q l r idx₂ = q :=
          (intervalSliceCount_eq_q_iff m_p q l r idx₂ hq_pos).mpr ⟨by omega, by omega⟩
        omega
      by_cases heven : idx₁.1 % 2 = 0
      · have hidx₂_eq : idx₂ = ⟨idx₁.1 + 1, by omega⟩ := Fin.ext hsucc
        have hb_eq : blockOfIdx idx₂ = blockOfIdx idx₁ := by
          rw [hidx₂_eq]
          exact blockOfIdx_even_succ_eq idx₁.1 (by omega) heven
        have hord₁ := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx₁
        have hord₂ := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx₂
        let S₁ := (intervalSliceFinset m_p q l r idx₁).image (t idx₁)
        let S₂ := (intervalSliceFinset m_p q l r idx₂).image (t idx₂)
        have hdisj_T : Disjoint (oneShotBlockSet hq hs hD4 e₀ e_last ω idx₁)
            (oneShotBlockSet hq hs hD4 e₀ e_last ω idx₂) :=
          oneShotBlockSet_disjoint_of_same_block hq hs hD4 e₀ e_last ω hb_eq.symm hidx_ne
        have hS₁_sub : S₁ ⊆ oneShotBlockSet hq hs hD4 e₀ e_last ω idx₁ := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          exact hord₁.2.1 k
        have hS₂_sub : S₂ ⊆ oneShotBlockSet hq hs hD4 e₀ e_last ω idx₂ := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
          exact hord₂.2.1 k
        have hS_disj : Disjoint S₁ S₂ :=
          Finset.disjoint_of_subset_left hS₁_sub (Finset.disjoint_of_subset_right hS₂_sub hdisj_T)
        have hS_sub_D : S₁ ∪ S₂ ⊆ D (blockOfIdx idx₁) := Finset.union_subset
          (hS₁_sub.trans (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx₁))
          (hS₂_sub.trans (hb_eq ▸ oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx₂))
        have hS_ne : (S₁ ∪ S₂).Nonempty := by
          have hk₁ : (intervalSliceFinset m_p q l r idx₁).Nonempty := by
            rw [← Finset.card_pos, card_intervalSliceFinset_eq]
            exact hcnt₁_pos
          exact Finset.Nonempty.inl (Finset.Nonempty.image hk₁ _)
        have hsum_eq : (∑ k ∈ intervalSliceFinset m_p q l r idx₁, t idx₁ k) +
            (∑ k ∈ intervalSliceFinset m_p q l r idx₂, t idx₂ k) = ∑ x ∈ S₁ ∪ S₂, x := by
          rw [Finset.sum_union hS_disj]
          congr 1
          · exact (Finset.sum_image (f := id) (g := t idx₁) fun _ _ _ _ h ↦ hord₁.1 h).symm
          · exact (Finset.sum_image (f := id) (g := t idx₂) fun _ _ _ _ h ↦ hord₂.1 h).symm
        rw [hsum_eq]
        exact addDissociated_sum_ne_zero (hD_diss (blockOfIdx idx₁)) hS_sub_D hS_ne
      · have hodd : idx₁.1 % 2 = 1 := by omega
        have hidx₁_pos : 1 ≤ idx₁.1 := by omega
        have hidx₂_lt : idx₂.1 < 4 * s := idx₂.2
        let r_p : Fin (2 * s - 1) := ⟨(idx₁.1 - 1) / 2, by omega⟩
        have h1_eq : idx₁ = ⟨2 * r_p.1 + 1, by have := r_p.2; omega⟩ := by
          apply Fin.ext; dsimp [r_p]; omega
        have h2_eq : idx₂ = ⟨2 * r_p.1 + 2, by have := r_p.2; omega⟩ := by
          apply Fin.ext; dsimp [r_p]; omega
        have hperm := oneShotBlockSeq_isPermissiblePair hq hs hD_card hD_diss e₀ e_last hKq ω r_p
        rw [← h1_eq, ← h2_eq] at hperm
        rw [sum_intervalSliceFinset_suffix_eq_partialSum_rev hl_in1 hl_lt1 hr_ge1,
          sum_intervalSliceFinset_prefix_eq_partialSum hl_le2 hr_ge2 hr_lt2]
        have hc1_eq : intervalSliceCount m_p q l r idx₁ = m_p + (idx₁.1 + 1) * q - l := by
          rw [intervalSliceCount_def]; omega
        have hc2_eq : intervalSliceCount m_p q l r idx₂ = r + 1 - (m_p + idx₂.1 * q) := by
          rw [intervalSliceCount_def]; omega
        have hi1 : 1 ≤ m_p + (idx₁.1 + 1) * q - l := by omega
        have hiK : m_p + (idx₁.1 + 1) * q - l ≤ min K q := by
          rw [← hc1_eq]; exact le_min hcnt₁_lt.le (by omega)
        have hj1 : 1 ≤ r + 1 - (m_p + idx₂.1 * q) := by omega
        have hjK : r + 1 - (m_p + idx₂.1 * q) ≤ min K q := by
          rw [← hc2_eq]; exact le_min hcnt₂_lt.le (by omega)
        have hne_pair := (isPermissiblePair_def K (t idx₁) (t idx₂)).mp hperm
          (m_p + (idx₁.1 + 1) * q - l) (r + 1 - (m_p + idx₂.1 * q)) hi1 hiK hj1 hjK
        have hf1 : (⟨m_p + (idx₁.1 + 1) * q - 1 - l, by
            have hmul : (idx₁.1 + 1) * q = idx₁.1 * q + q := by ring
            omega⟩ : Fin q) =
            ⟨m_p + (idx₁.1 + 1) * q - l - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hf2 : (⟨r - (m_p + idx₂.1 * q), by
            have hmul : (idx₂.1 + 1) * q = idx₂.1 * q + q := by ring
            omega⟩ : Fin q) =
            ⟨r + 1 - (m_p + idx₂.1 * q) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hf1, hf2]
        exact hne_pair

end Papers.arxiv_2602_19989
