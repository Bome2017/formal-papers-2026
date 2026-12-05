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
public import Papers.arxiv_2602_19989.Acceptability
public import Papers.arxiv_2602_19989.OneShotBlockSeq
public import Papers.arxiv_2602_19989.OneShotDepGraph
public import Papers.arxiv_2602_19989.OneShotDeterministic
public import Papers.arxiv_2602_19989.OneShotDeterministicUniv
public import Papers.arxiv_2602_19989.OneShotIntervalSlicing
public import Papers.arxiv_2602_19989.OneShotPermUtils

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Type I Interval Bad-Event Probability Bound (`2 ≤ s`)

Proves `oneShot_typeI_prob_le`, bounding the probability of a proper nonempty Type I subinterval
summing to `0` in the `2 ≤ s` one-shot random splitting and ordering model (`arXiv:2602.19989v1`):

1. **Empty and full `bigBlockSet` cases**: directly ruled out deterministically via
   `oneShotSeq_typeI_empty_big_ne_zero` and `oneShotSeq_typeI_univ_big_ne_zero`.
2. **Partial block extraction**: when `bigBlockSet` is nonempty and proper, monotonicity of
   `bigBlockSet` across interleaved quarter blocks yields a block `ℓ : Fin s` partially covered
   by `bigBlockSet`.
3. **Deterministic boundary error set and fiber conditioning**: decomposing the remaining boundary
   slice error into `ErrL ×ˢ ErrR` of cardinality at most `(m + 1) ^ (2 * K)` and conditioning on
   all coordinates outside `coordOfBlock hs ℓ` reduces the fiber probability bound to either
   permutation subset-sum anti-concentration (`card_perm_subset_sum_eq_le`) at `.head`/`.tail` or
   balanced 4-splitting anti-concentration (`Finset.addDissociated_splitting_prob_le_quarter`) at
   `.split`.

## Main declarations

* `Papers.arxiv_2602_19989.oneShot_typeI_prob_le`: probability upper bound
  `2 * (m + 1) ^ (2 * K) / 4 ^ q` for proper nonempty Type I subintervals when `2 ≤ s`.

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

/-! ### 1. Partial-Block Extraction for Nonempty Proper `bigBlockSet` -/

private lemma idxOfBlockQuarter_zero_val {s : ℕ} (ℓ : Fin s) :
    (idxOfBlockQuarter ℓ 0).1 = 2 * ℓ.1 :=
  rfl

private lemma idxOfBlockQuarter_two_val {s : ℕ} (ℓ : Fin s) :
    (idxOfBlockQuarter ℓ 2).1 = 2 * s + 2 * ℓ.1 :=
  rfl

private lemma exists_partial_block_of_nonempty_ne_univ
    {s m_p q K l r : ℕ} (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    (hne : (bigBlockSet m_p (4 * s) q K l r).Nonempty)
    (huniv : bigBlockSet m_p (4 * s) q K l r ≠ Finset.univ) :
    ∃ ℓ : Fin s,
      (partsOfBlock ℓ ∩ bigBlockSet m_p (4 * s) q K l r).Nonempty ∧
      ¬ partsOfBlock ℓ ⊆ bigBlockSet m_p (4 * s) q K l r := by
  let B := bigBlockSet m_p (4 * s) q K l r
  by_contra hnot
  push Not at hnot
  have hclean : ∀ ℓ : Fin s, (partsOfBlock ℓ ∩ B).Nonempty → partsOfBlock ℓ ⊆ B :=
    fun ℓ hℓ ↦ hnot ℓ hℓ
  obtain ⟨idx₀, hidx₀⟩ := hne
  let ℓ₀ := blockOfIdx idx₀
  have hmem₀ : idx₀ ∈ partsOfBlock ℓ₀ ∩ B :=
    Finset.mem_inter.mpr ⟨(mem_partsOfBlock_iff ℓ₀ idx₀).mpr rfl, hidx₀⟩
  have hsub₀ : partsOfBlock ℓ₀ ⊆ B := hclean ℓ₀ ⟨idx₀, hmem₀⟩
  have hb0 : idxOfBlockQuarter ℓ₀ 0 ∈ B :=
    hsub₀ ((mem_partsOfBlock_iff ℓ₀ _).mpr (blockOfIdx_idxOfBlockQuarter ℓ₀ 0))
  have hb2 : idxOfBlockQuarter ℓ₀ 2 ∈ B :=
    hsub₀ ((mem_partsOfBlock_iff ℓ₀ _).mpr (blockOfIdx_idxOfBlockQuarter ℓ₀ 2))
  have hall_blocks : ∀ ℓ : Fin s, partsOfBlock ℓ ⊆ B := by
    intro ℓ
    rcases lt_trichotomy ℓ ℓ₀ with hlt | rfl | hgt
    · have h1 : idxOfBlockQuarter ℓ₀ 0 < idxOfBlockQuarter ℓ 2 := by
        rw [Fin.lt_def, idxOfBlockQuarter_zero_val, idxOfBlockQuarter_two_val]
        have := ℓ₀.2
        omega
      have h2 : idxOfBlockQuarter ℓ 2 < idxOfBlockQuarter ℓ₀ 2 := by
        rw [Fin.lt_def, idxOfBlockQuarter_two_val, idxOfBlockQuarter_two_val]
        have := hlt
        omega
      have hb : idxOfBlockQuarter ℓ 2 ∈ B := bigBlockSet_isInterval hKq hK1 h1 h2 hb0 hb2
      exact hclean ℓ ⟨idxOfBlockQuarter ℓ 2,
        Finset.mem_inter.mpr
          ⟨(mem_partsOfBlock_iff ℓ _).mpr (blockOfIdx_idxOfBlockQuarter ℓ 2), hb⟩⟩
    · exact hsub₀
    · have h1 : idxOfBlockQuarter ℓ₀ 0 < idxOfBlockQuarter ℓ 0 := by
        rw [Fin.lt_def, idxOfBlockQuarter_zero_val, idxOfBlockQuarter_zero_val]
        exact Nat.mul_lt_mul_of_pos_left hgt (by decide)
      have h2 : idxOfBlockQuarter ℓ 0 < idxOfBlockQuarter ℓ₀ 2 := by
        rw [Fin.lt_def, idxOfBlockQuarter_zero_val, idxOfBlockQuarter_two_val]
        have := ℓ.2
        omega
      have hb : idxOfBlockQuarter ℓ 0 ∈ B := bigBlockSet_isInterval hKq hK1 h1 h2 hb0 hb2
      exact hclean ℓ ⟨idxOfBlockQuarter ℓ 0,
        Finset.mem_inter.mpr
          ⟨(mem_partsOfBlock_iff ℓ _).mpr (blockOfIdx_idxOfBlockQuarter ℓ 0), hb⟩⟩
  have hall : B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun idx ↦
    hall_blocks (blockOfIdx idx) ((mem_partsOfBlock_iff (blockOfIdx idx) idx).mpr rfl)
  exact huniv hall

/-! ### 2. Deterministic Boundary Error Decomposition -/

private def errFinsetAt {G : Type*} [AddCommGroup G] [DecidableEq G] {s : ℕ}
    (D : Fin s → Finset G) (m_p q K l r : ℕ) (idx : Fin (4 * s)) : Finset G :=
  if idx ∈ bigBlockSet m_p (4 * s) q K l r then
    (subsetSumsLe K (D (blockOfIdx idx))).image (-·)
  else
    subsetSumsLe K (D (blockOfIdx idx))

private lemma card_errFinsetAt_le {G : Type*} [AddCommGroup G] [DecidableEq G] {s m : ℕ}
    {D : Fin s → Finset G} (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (m_p q K l r : ℕ) (idx : Fin (4 * s)) :
    #(errFinsetAt D m_p q K l r idx) ≤ (m + 1) ^ K := by
  have hbase : #(subsetSumsLe K (D (blockOfIdx idx))) ≤ (m + 1) ^ K := by
    have h := card_subsetSumsLe_le_add_pow K (D (blockOfIdx idx))
    rwa [hD_card (blockOfIdx idx)] at h
  by_cases hB : idx ∈ bigBlockSet m_p (4 * s) q K l r
  · rw [errFinsetAt, ite_eq_left hB]
    exact Finset.card_image_le.trans hbase
  · rw [errFinsetAt, ite_eq_right hB]
    exact hbase

private lemma exists_err_sliceSum_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩) (hKq : 4 * K ≤ q)
    {l r : ℕ} (hnot2 : ¬ IsTypeIIInterval m_p (4 * s) q K l r)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (idx : Fin (4 * s)) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    ∃ e ∈ errFinsetAt D m_p q K l r idx,
      (∑ k ∈ intervalSliceFinset m_p q l r idx,
        oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω idx k) =
        (if idx ∈ bigBlockSet m_p (4 * s) q K l r then
          ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x else 0) + e := by
  intro hD4
  let t := oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω
  have hord := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx
  by_cases hB : idx ∈ bigBlockSet m_p (4 * s) q K l r
  · have hgt := mem_bigBlockSet_iff.mp hB
    let Kc := (intervalSliceFinset m_p q l r idx)ᶜ
    have hKc_card : #Kc ≤ K := by
      have hc : #Kc = q - intervalSliceCount m_p q l r idx := by
        change #((intervalSliceFinset m_p q l r idx)ᶜ) = _
        rw [Finset.card_compl, Fintype.card_fin, card_intervalSliceFinset_eq]
      have hle := intervalSliceCount_le_q m_p q l r idx
      omega
    let Sc := Kc.image (t idx)
    have hSc_sub : Sc ⊆ D (blockOfIdx idx) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx (hord.2.1 k)
    have hSc_card : #Sc ≤ K := Finset.card_image_le.trans hKc_card
    have hSc_sum_mem : (∑ x ∈ Sc, x) ∈ subsetSumsLe K (D (blockOfIdx idx)) :=
      (mem_subsetSumsLe_iff K (D (blockOfIdx idx)) _).mpr ⟨Sc, hSc_sub, hSc_card, rfl⟩
    have hKc_sum : ∑ k ∈ Kc, t idx k = ∑ x ∈ Sc, x :=
      (Finset.sum_image (f := id) (g := t idx) fun _ _ _ _ h ↦ hord.1 h).symm
    have he_mem : (-∑ k ∈ Kc, t idx k) ∈ errFinsetAt D m_p q K l r idx := by
      rw [errFinsetAt, ite_eq_left hB]
      exact Finset.mem_image.mpr ⟨∑ x ∈ Sc, x, hSc_sum_mem, hKc_sum.symm ▸ rfl⟩
    have hunion : intervalSliceFinset m_p q l r idx ∪ Kc = Finset.univ :=
      Finset.union_compl _
    have hdisj : Disjoint (intervalSliceFinset m_p q l r idx) Kc :=
      disjoint_compl_right
    have htot := Finset.sum_union hdisj (f := t idx)
    rw [hunion, hord.2.2] at htot
    refine ⟨-∑ k ∈ Kc, t idx k, he_mem, ?_⟩
    rw [ite_eq_left hB]
    exact eq_add_neg_of_add_eq htot.symm
  · have hle_qK : intervalSliceCount m_p q l r idx ≤ q - K := by
      by_contra hgt
      exact hB (mem_bigBlockSet_iff.mpr (Nat.lt_of_not_le hgt))
    have hltK : intervalSliceCount m_p q l r idx < K := by
      by_contra hge
      exact hnot2 ⟨idx, Nat.le_of_not_lt hge, hle_qK⟩
    let Sp := (intervalSliceFinset m_p q l r idx).image (t idx)
    have hSp_sub : Sp ⊆ D (blockOfIdx idx) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx (hord.2.1 k)
    have hSp_card : #Sp ≤ K := by
      have h1 : #Sp ≤ #(intervalSliceFinset m_p q l r idx) := Finset.card_image_le
      rw [card_intervalSliceFinset_eq] at h1
      omega
    have hSp_sum_mem : (∑ x ∈ Sp, x) ∈ subsetSumsLe K (D (blockOfIdx idx)) :=
      (mem_subsetSumsLe_iff K (D (blockOfIdx idx)) _).mpr ⟨Sp, hSp_sub, hSp_card, rfl⟩
    have hslice_sum : (∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k) = ∑ x ∈ Sp, x :=
      (Finset.sum_image (f := id) (g := t idx) fun _ _ _ _ h ↦ hord.1 h).symm
    refine ⟨∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k, ?_, ?_⟩
    · rw [errFinsetAt, ite_eq_right hB, hslice_sum]
      exact hSp_sum_mem
    · rw [ite_eq_right hB, zero_add]

private lemma revConcatBlocksIntervalSum_err_decomp
    {G : Type*} [AddCommGroup G] [DecidableEq G] {s m q K m_p m_n : ℕ}
    (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) {l r : ℕ}
    (hnot2 : ¬ IsTypeIIInterval m_p (4 * s) q K l r)
    (hTne : (touchedBlockSet m_p (4 * s) q l r).Nonempty)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    let T := touchedBlockSet m_p (4 * s) q l r
    let iMin := T.min' hTne
    let iMax := T.max' hTne
    let ErrL := errFinsetAt D m_p q K l r iMin
    let ErrR := if iMin = iMax then ({0} : Finset G) else errFinsetAt D m_p q K l r iMax
    let cPN :=
      (∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r),
        p i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
        l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r), n j)
    ∃ e₁ ∈ ErrL, ∃ e₂ ∈ ErrR,
      revConcatBlocksIntervalSum p (oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω) n
        l r =
        cPN + e₁ + e₂ +
          ∑ idx ∈ bigBlockSet m_p (4 * s) q K l r,
            ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x := by
  intro hD4 T iMin iMax ErrL ErrR cPN
  let t := oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq ω
  let B := bigBlockSet m_p (4 * s) q K l r
  let sliceSum : Fin (4 * s) → G := fun idx ↦
    ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k
  let blockSum : Fin (4 * s) → G := fun idx ↦
    ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x
  let ends : Finset (Fin (4 * s)) := {iMin, iMax}
  let mid : Finset (Fin (4 * s)) := Finset.univ.filter fun idx ↦ iMin < idx ∧ idx < iMax
  have hcntMin : 0 < intervalSliceCount m_p q l r iMin :=
    mem_touchedBlockSet_iff.mp (Finset.min'_mem T hTne)
  have hcntMax : 0 < intervalSliceCount m_p q l r iMax :=
    mem_touchedBlockSet_iff.mp (Finset.max'_mem T hTne)
  have hmid_sub_B : mid ⊆ B := fun idx hidx ↦ by
    have hm := (Finset.mem_filter.mp hidx).2
    have hc := intervalSliceCount_eq_q_of_between hm.1 hm.2 hcntMin hcntMax
    refine mem_bigBlockSet_iff.mpr ?_
    rw [hc]
    omega
  have hmid_eq_Bdiff : B \ ends = mid := by
    ext idx
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, mid,
      Finset.mem_filter, Finset.mem_univ, true_and, ends]
    constructor
    · rintro ⟨hB, hne1, hne2⟩
      have hT : idx ∈ T := bigBlockSet_subset_touchedBlockSet hB
      have h1 : iMin ≤ idx := Finset.min'_le T idx hT
      have h2 : idx ≤ iMax := Finset.le_max' T idx hT
      exact ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩
    · intro hm
      exact ⟨hmid_sub_B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩),
        ne_of_gt hm.1, ne_of_lt hm.2⟩
  have hmid_slice : ∀ idx ∈ mid, sliceSum idx = blockSum idx := fun idx hidx ↦ by
    have hm := (Finset.mem_filter.mp hidx).2
    have hc := intervalSliceCount_eq_q_of_between hm.1 hm.2 hcntMin hcntMax
    have huniv := intervalSliceFinset_eq_univ_of_count_eq hc
    have hord := oneShotBlockSeq_isOrdering hq hs hD_card hD_diss e₀ e_last hKq ω idx
    change ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k = blockSum idx
    rw [huniv]
    exact hord.2.2
  have hout_zero : ∀ idx ∈ Finset.univ \ ends, idx ∉ mid → sliceSum idx = 0 := by
    intro idx h1 h2
    have hne : idx ≠ iMin ∧ idx ≠ iMax := by
      simpa [ends] using (Finset.mem_sdiff.mp h1).2
    have hnot_between : ¬ (iMin < idx ∧ idx < iMax) := fun hm ↦
      h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hnotT : idx ∉ T := fun hT ↦ by
      have h1' := Finset.min'_le T idx hT
      have h2' := Finset.le_max' T idx hT
      exact hnot_between ⟨lt_of_le_of_ne h1' (Ne.symm hne.1), lt_of_le_of_ne h2' hne.2⟩
    have hc0 : intervalSliceCount m_p q l r idx = 0 := by
      by_contra hne0
      exact hnotT (mem_touchedBlockSet_iff.mpr (Nat.pos_of_ne_zero hne0))
    have hempty : intervalSliceFinset m_p q l r idx = ∅ := by
      rw [← Finset.card_eq_zero, card_intervalSliceFinset_eq, hc0]
    change ∑ k ∈ intervalSliceFinset m_p q l r idx, t idx k = 0
    rw [hempty, Finset.sum_empty]
  have hmid_sub_diff : mid ⊆ Finset.univ \ ends := by
    rw [← hmid_eq_Bdiff]
    exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  have hsum_diff : ∑ idx ∈ Finset.univ \ ends, sliceSum idx = ∑ idx ∈ B \ ends, blockSum idx := by
    rw [← Finset.sum_subset hmid_sub_diff hout_zero, hmid_eq_Bdiff]
    exact Finset.sum_congr rfl hmid_slice
  have hsum_split : (∑ idx : Fin (4 * s), sliceSum idx) =
      (∑ idx ∈ ends, sliceSum idx) + ∑ idx ∈ Finset.univ \ ends, sliceSum idx := by
    have h := Finset.sum_sdiff (Finset.subset_univ ends) (f := sliceSum)
    rw [add_comm] at h
    exact h.symm
  have hB_split : (∑ idx ∈ B, blockSum idx) =
      (∑ idx ∈ B ∩ ends, blockSum idx) + ∑ idx ∈ B \ ends, blockSum idx := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left : B ∩ ends ⊆ B) (f := blockSum)
    have hsdiff : B \ (B ∩ ends) = B \ ends := by
      ext idx
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsdiff, add_comm] at h
    exact h.symm
  obtain ⟨e₁, he₁, hslice₁⟩ :=
    exists_err_sliceSum_eq hq hs hD_card hD_diss e₀ e_last hKq hnot2 ω iMin
  have hslice₁' : sliceSum iMin = (if iMin ∈ B then blockSum iMin else 0) + e₁ := hslice₁
  have hends : ∃ e₂ ∈ ErrR,
      ∑ idx ∈ ends, sliceSum idx = (∑ idx ∈ B ∩ ends, blockSum idx) + e₁ + e₂ := by
    by_cases hsame : iMin = iMax
    · refine ⟨0, ?_, ?_⟩
      · simp [ErrR, hsame]
      · have hends_eq : ends = {iMin} := by simp [ends, hsame]
        rw [hends_eq, Finset.sum_singleton, hslice₁', add_zero]
        by_cases hMinB : iMin ∈ B
        · have hinter : B ∩ {iMin} = {iMin} := Finset.inter_eq_right.mpr
            (Finset.singleton_subset_iff.mpr hMinB)
          rw [ite_eq_left hMinB, hinter, Finset.sum_singleton]
        · have hinter : B ∩ {iMin} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_singleton_right.mpr hMinB)
          rw [ite_eq_right hMinB, hinter, Finset.sum_empty, zero_add]
    · obtain ⟨e₂, he₂, hslice₂⟩ :=
        exists_err_sliceSum_eq hq hs hD_card hD_diss e₀ e_last hKq hnot2 ω iMax
      have hslice₂' : sliceSum iMax = (if iMax ∈ B then blockSum iMax else 0) + e₂ := hslice₂
      refine ⟨e₂, ?_, ?_⟩
      · simpa [ErrR, hsame] using he₂
      · have hinter : B ∩ ends = ends.filter (· ∈ B) := by
          ext idx
          simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
        have hsum_inter : ∑ idx ∈ B ∩ ends, blockSum idx =
            ∑ idx ∈ ends, if idx ∈ B then blockSum idx else 0 := by
          rw [hinter, Finset.sum_filter]
        rw [hsum_inter, Finset.sum_pair hsame, Finset.sum_pair hsame, hslice₁', hslice₂']
        abel
  obtain ⟨e₂, he₂, hends_eq⟩ := hends
  refine ⟨e₁, he₁, e₂, he₂, ?_⟩
  rw [revConcatBlocksIntervalSum_decomp]
  change _ + (∑ idx : Fin (4 * s), sliceSum idx) + _ = _
  rw [hsum_split, hends_eq, hsum_diff, hB_split]
  dsimp only [cPN]
  abel

/-! ### 3. Coordinate Extensions and Fiber Anti-Concentration -/

private def projOther {G : Type*} {s m M : ℕ} {D : Fin s → Finset G} (v₀ : OneShotCoord s)
    (ω : ∀ v : OneShotCoord s, CoordVal D m M v) :
    ∀ u : {v : OneShotCoord s // v ≠ v₀}, CoordVal D m M u.1 :=
  fun u ↦ ω u.1

private def extCoord {G : Type*} {s m M : ℕ} {D : Fin s → Finset G} (v₀ : OneShotCoord s)
    (ω_o : ∀ u : {v : OneShotCoord s // v ≠ v₀}, CoordVal D m M u.1)
    (c : CoordVal D m M v₀) : ∀ v : OneShotCoord s, CoordVal D m M v :=
  fun v ↦ if hv : v = v₀ then hv.symm ▸ c else ω_o ⟨v, hv⟩

private lemma extCoord_self {G : Type*} {s m M : ℕ} {D : Fin s → Finset G} (v₀ : OneShotCoord s)
    (ω_o : ∀ u : {v : OneShotCoord s // v ≠ v₀}, CoordVal D m M u.1)
    (c : CoordVal D m M v₀) : extCoord v₀ ω_o c v₀ = c := by
  simp [extCoord]

private lemma extCoord_ne {G : Type*} {s m M : ℕ} {D : Fin s → Finset G} (v₀ : OneShotCoord s)
    (ω_o : ∀ u : {v : OneShotCoord s // v ≠ v₀}, CoordVal D m M u.1)
    (c : CoordVal D m M v₀) {v : OneShotCoord s} (hv : v ≠ v₀) :
    extCoord v₀ ω_o c v = ω_o ⟨v, hv⟩ :=
  dite_eq_right hv

private lemma extCoord_projOther {G : Type*} {s m M : ℕ} {D : Fin s → Finset G}
    (v₀ : OneShotCoord s) (ω : ∀ v : OneShotCoord s, CoordVal D m M v) :
    extCoord v₀ (projOther v₀ ω) (ω v₀) = ω := by
  funext v
  by_cases hv : v = v₀
  · rw [hv]; exact extCoord_self v₀ _ _
  · exact extCoord_ne v₀ _ _ hv

private lemma card_fiber_perm_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (I : Finset (Fin 4)) (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ)
    (ℓ b : Fin s) (e_b : Fin m ≃ D b) (w : OneShotCoord s)
    (rawPerm : CoordVal D m (oneShotPairMod q) w → Equiv.Perm (Fin m))
    (hraw_inj : Function.Injective rawPerm)
    (S_w : Finset (CoordVal D m (oneShotPairMod q) w))
    (hS_w : oneShotSupport hq hs e₀ e_last p n δ K w = S_w)
    (hS_card : Nat.factorial m ≤ 2 * #S_w)
    (hblock : ∀ (ω_o : ∀ u : {v : OneShotCoord s // v ≠ w}, CoordVal D m (oneShotPairMod q) u.1)
      (c : CoordVal D m (oneShotPairMod q) w) (k : Fin 4),
      oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last
        (extCoord w ω_o c) (idxOfBlockQuarter ℓ k) = permBlockSet hq e_b (rawPerm c) k)
    (ω_o : ∀ u : {v : OneShotCoord s // v ≠ w}, CoordVal D m (oneShotPairMod q) u.1)
    (x₀ : G) :
    #((oneShotSupport hq hs e₀ e_last p n δ K w).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last
          (extCoord w ω_o c) (idxOfBlockQuarter ℓ k), x = x₀) * 4 ^ q ≤
      2 * #(oneShotSupport hq hs e₀ e_last p n δ K w) := by
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  let S := oneShotSupport hq hs e₀ e_last p n δ K
  let J : Finset (Fin (4 * q)) := I.biUnion (quarterFin q)
  have hJ_card : #J = q * #I := by
    rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ quarterFin_disjoint q hne)]
    simp_rw [card_quarterFin]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let injFin : Fin (4 * q) ↪ Fin m :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let J_m : Finset (Fin m) := J.map injFin
  have hJm_card : #J_m = q * #I := by rw [Finset.card_map, hJ_card]
  let F_perm := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
    ∑ j ∈ J_m, (e_b (π j)).1 = x₀
  have hinj_raw : Set.InjOn rawPerm
      ((S w).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord w ω_o c) (idxOfBlockQuarter ℓ k), x = x₀) :=
    fun _ _ _ _ h ↦ hraw_inj h
  have hmaps : ∀ c ∈ (S w).filter (fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord w ω_o c) (idxOfBlockQuarter ℓ k), x = x₀),
      rawPerm c ∈ F_perm := by
    intro c hc
    have hsum := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hterm : ∀ k : Fin 4,
        ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord w ω_o c)
          (idxOfBlockQuarter ℓ k), x =
        ∑ j ∈ quarterFin q k, (e_b (rawPerm c ⟨j.1, by omega⟩)).1 := by
      intro k
      rw [hblock ω_o c k, sum_permBlockSet_eq]
    simp_rw [hterm] at hsum
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ quarterFin_disjoint q hne)] at hsum
    change ∑ j ∈ J, (e_b (rawPerm c (injFin j))).1 = x₀ at hsum
    rwa [Finset.sum_map]
  have hle_perm := Finset.card_le_card_of_injOn _ hmaps hinj_raw
  have hperm_bound := card_perm_subset_sum_eq_le (hD_diss b) e_b J_m x₀
  have hI_pos : 1 ≤ #I := hI_ne.card_pos
  have hI_le3 : #I ≤ 3 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI_univ)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have hchoose_le : 4 ^ q ≤ Nat.choose m #J_m := by
    rw [hJm_card, hq]
    exact (four_pow_le_choose_four_mul q).trans (choose_quarter_le_choose_mul hI_pos hI_le3)
  calc
    #((S w).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord w ω_o c) (idxOfBlockQuarter ℓ k), x = x₀) * 4 ^ q
      ≤ #F_perm * Nat.choose m #J_m := Nat.mul_le_mul hle_perm hchoose_le
    _ ≤ Nat.factorial m := hperm_bound
    _ ≤ 2 * #S_w := hS_card
    _ = 2 * #(S w) := by dsimp only [S]; rw [hS_w]

private lemma card_fiber_split_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (I : Finset (Fin 4)) (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ)
    (ℓ₀ : Fin (s - 2))
    (ω_o : ∀ u : {v : OneShotCoord s // v ≠ .split ℓ₀}, CoordVal D m (oneShotPairMod q) u.1)
    (x₀ : G) :
    #((oneShotSupport hq hs e₀ e_last p n δ K (.split ℓ₀)).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last
          (extCoord (.split ℓ₀) ω_o c) (idxOfBlockQuarter (splitBlockFin ℓ₀) k), x = x₀) *
        4 ^ q ≤
      2 * #(oneShotSupport hq hs e₀ e_last p n δ K (.split ℓ₀)) := by
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  let S := oneShotSupport hq hs e₀ e_last p n δ K
  let D_mid := D (splitBlockFin ℓ₀)
  let BQP := D_mid.balancedQuadPartitions
  let F_bal := BQP.filter fun f ↦
    ∑ i ∈ I, ∑ d ∈ D_mid.attach.filter (fun d ↦ f d = i), d.1 = x₀
  have hS_card : #(S (.split ℓ₀)) = #BQP := by
    refine Finset.card_bij (fun c _ ↦ c.raw)
      (fun c hc ↦ (mem_oneShotSupport_split_iff hq hs e₀ e_last p n δ K ℓ₀ c).mp hc)
      (fun c₁ _ c₂ _ h ↦ by rcases c₁ with ⟨r₁⟩; rcases c₂ with ⟨r₂⟩; cases h; rfl)
      (fun f hf ↦ ⟨CoordVal.mk f,
        (mem_oneShotSupport_split_iff hq hs e₀ e_last p n δ K ℓ₀ _).mpr hf, rfl⟩)
  have hinj_raw : Set.InjOn (fun c : CoordVal D m (oneShotPairMod q) (.split ℓ₀) ↦ c.raw)
      ((S (.split ℓ₀)).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord (.split ℓ₀) ω_o c) (idxOfBlockQuarter (splitBlockFin ℓ₀) k), x = x₀) := by
    intro c₁ _ c₂ _ h
    rcases c₁ with ⟨r₁⟩
    rcases c₂ with ⟨r₂⟩
    cases h
    rfl
  have hmaps : ∀ c ∈ (S (.split ℓ₀)).filter (fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord (.split ℓ₀) ω_o c) (idxOfBlockQuarter (splitBlockFin ℓ₀) k), x = x₀),
      c.raw ∈ F_bal := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hsum⟩
    let f : ↥D_mid → Fin 4 := c.raw
    have hc_mem : f ∈ BQP := (mem_oneShotSupport_split_iff hq hs e₀ e_last p n δ K ℓ₀ c).mp hcS
    have hω_mem : ((extCoord (.split ℓ₀) ω_o c) (.split ℓ₀)).raw ∈ BQP := by
      rwa [extCoord_self]
    refine Finset.mem_filter.mpr ⟨hc_mem, ?_⟩
    have hterm : ∀ k : Fin 4,
        ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord (.split ℓ₀) ω_o c)
          (idxOfBlockQuarter (splitBlockFin ℓ₀) k), x =
        ∑ d ∈ D_mid.attach.filter (fun d ↦ f d = k), d.1 := by
      intro k
      rw [oneShotBlockSet_split_of_mem hq hs hD4 e₀ e_last _ ℓ₀ k hω_mem, extCoord_self]
      exact sum_splitBlockSet_eq D_mid f k
    simpa only [hterm] using hsum
  have hle_bal := Finset.card_le_card_of_injOn _ hmaps hinj_raw
  have hprob := Finset.addDissociated_splitting_prob_le_quarter
    (hD_diss (splitBlockFin ℓ₀)) (hD4 (splitBlockFin ℓ₀)) hI_ne hI_univ x₀
  have hD_card_eq : #(D (splitBlockFin ℓ₀)) = 4 * q := (hD_card (splitBlockFin ℓ₀)).trans hq
  rw [hD_card_eq, show 4 * q / 4 = q from Nat.mul_div_right q (by decide)] at hprob
  have hBQP_pos : (0 : ℝ) < (#BQP : ℝ) :=
    Nat.cast_pos.mpr (Finset.balancedQuadPartitions_nonempty (hD4 (splitBlockFin ℓ₀))).card_pos
  have hch_pos : (0 : ℝ) < (Nat.choose (4 * q) q : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdiv_le : (#F_bal : ℝ) / (#BQP : ℝ) ≤ (1 : ℝ) / (Nat.choose (4 * q) q : ℝ) := by
    simpa [one_div] using hprob
  have hmul_real : (#F_bal : ℝ) * (Nat.choose (4 * q) q : ℝ) ≤ (#BQP : ℝ) := by
    rw [div_le_div_iff₀ hBQP_pos hch_pos] at hdiv_le
    simpa using hdiv_le
  have hmul_nat : #F_bal * Nat.choose (4 * q) q ≤ #BQP := by exact_mod_cast hmul_real
  calc
    #((S (.split ℓ₀)).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord (.split ℓ₀) ω_o c) (idxOfBlockQuarter (splitBlockFin ℓ₀) k), x = x₀) * 4 ^ q
      ≤ #F_bal * Nat.choose (4 * q) q :=
        Nat.mul_le_mul hle_bal (four_pow_le_choose_four_mul q)
    _ ≤ #BQP := hmul_nat
    _ ≤ 2 * #BQP := Nat.le_mul_of_pos_left _ (by decide)
    _ = 2 * #(S (.split ℓ₀)) := by rw [hS_card]

private lemma card_fiber_coord_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m) (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hhead_card : Nat.factorial m ≤ 2 * #(headSupport hq (by omega) e₀ p n δ K))
    (htail_card : Nat.factorial m ≤ 2 * #(tailSupport hq (by omega) e_last p n δ K))
    (I : Finset (Fin 4)) (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ)
    (ℓ : Fin s)
    (ω_o : ∀ u : {v : OneShotCoord s // v ≠ coordOfBlock hs ℓ},
      CoordVal D m (oneShotPairMod q) u.1)
    (x₀ : G) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩;
    let S := oneShotSupport hq hs e₀ e_last p n δ K;
    #((S (coordOfBlock hs ℓ)).filter fun c ↦
        ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last
          (extCoord (coordOfBlock hs ℓ) ω_o c) (idxOfBlockQuarter ℓ k), x = x₀) * 4 ^ q ≤
      2 * #(S (coordOfBlock hs ℓ)) := by
  by_cases h0 : ℓ.1 = 0
  · have hw : coordOfBlock hs ℓ = .head := by rw [coordOfBlock_def, dite_eq_left h0]
    revert ω_o
    generalize coordOfBlock hs ℓ = w at hw ⊢
    subst hw
    intro ω_o
    refine card_fiber_perm_le hq hs hD_card hD_diss e₀ e_last p n δ I hI_ne hI_univ
      ℓ ⟨0, by omega⟩ e₀ .head (fun c ↦ c.raw.down)
      (by rintro ⟨⟨r₁⟩⟩ ⟨⟨r₂⟩⟩ h; cases h; rfl)
      (headSupport hq (by omega) e₀ p n δ K)
      (oneShotSupport_head_eq hq hs e₀ e_last p n δ K) hhead_card ?_ ω_o x₀
    intro ω_o' c k
    have hb : blockOfIdx (idxOfBlockQuarter ℓ k) = ⟨0, by omega⟩ :=
      (blockOfIdx_idxOfBlockQuarter ℓ k).trans (Fin.ext h0)
    rw [oneShotBlockSet_blockZero hq hs _ e₀ e_last _ hb,
      quarterOfIdx_idxOfBlockQuarter, extCoord_self]
  · by_cases hlast : ℓ.1 = s - 1
    · have hw : coordOfBlock hs ℓ = .tail := by
        rw [coordOfBlock_def, dite_eq_right h0, dite_eq_left hlast]
      revert ω_o
      generalize coordOfBlock hs ℓ = w at hw ⊢
      subst hw
      intro ω_o
      refine card_fiber_perm_le hq hs hD_card hD_diss e₀ e_last p n δ I hI_ne hI_univ
        ℓ ⟨s - 1, by omega⟩ e_last .tail (fun c ↦ c.raw.down)
        (by rintro ⟨⟨r₁⟩⟩ ⟨⟨r₂⟩⟩ h; cases h; rfl)
        (tailSupport hq (by omega) e_last p n δ K)
        (oneShotSupport_tail_eq hq hs e₀ e_last p n δ K) htail_card ?_ ω_o x₀
      intro ω_o' c k
      have hb : blockOfIdx (idxOfBlockQuarter ℓ k) = ⟨s - 1, by omega⟩ :=
        (blockOfIdx_idxOfBlockQuarter ℓ k).trans (Fin.ext hlast)
      rw [oneShotBlockSet_blockLast hq hs _ e₀ e_last _ hb,
        quarterOfIdx_idxOfBlockQuarter, extCoord_self]
    · let ℓ₀ : Fin (s - 2) := ⟨ℓ.1 - 1, by have := ℓ.2; omega⟩
      have hℓ : ℓ = splitBlockFin ℓ₀ :=
        Fin.ext (by rw [splitBlockFin_val]; dsimp [ℓ₀]; omega)
      have hw : coordOfBlock hs ℓ = .split ℓ₀ := coordOfBlock_split hs h0 hlast
      revert ω_o
      generalize coordOfBlock hs ℓ = w at hw ⊢
      subst hw
      intro ω_o
      rw [hℓ]
      exact card_fiber_split_le hq hs hD_card hD_diss e₀ e_last p n δ I hI_ne hI_univ
        ℓ₀ ω_o x₀

/-! ### 4. Main Type I Probability Bound (`2 ≤ s`) -/

/-- Probability upper bound for any proper nonempty Type I subinterval summing to `0` in the
`2 ≤ s` one-shot random splitting and ordering model. -/
theorem oneShot_typeI_prob_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s m q K m_p m_n t_weak : ℕ} (hq : m = 4 * q) (hK1 : 1 ≤ K) (hKq : 4 * K ≤ q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (hD_diss : ∀ ℓ : Fin s, AddDissociated (D ℓ : Set G))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hδ_def : δ = ∑ ℓ : Fin s, ∑ d ∈ D ℓ, d)
    (hD_aug_diss : AddDissociated ((D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩ ∪ {δ} :
      Finset G) : Set G))
    (hseq : IsWeakPartialSumSequencing t_weak (revConcatMid p δ n))
    (hhead_card : Nat.factorial m ≤ 2 * #(headSupport hq (by omega) e₀ p n δ K))
    (htail_card : Nat.factorial m ≤ 2 * #(tailSupport hq (by omega) e_last p n δ K))
    (hne : ∀ v : OneShotCoord s, (oneShotSupport hq hs e₀ e_last p n δ K v).Nonempty)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < m_p + (4 * s) * q + m_n)
    (hlen : r - l + 1 < m_p + (4 * s) * q + m_n) (ht : r - l + 1 ≤ t_weak)
    (hnot2 : ¬ IsTypeIIInterval m_p (4 * s) q K l r) :
    (oneShotMeasure hq hs e₀ e_last p n δ K).real
        (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n (l, r)) ≤
      2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K)) / (4 : ℝ) ^ q := by
  classical
  let S := oneShotSupport hq hs e₀ e_last p n δ K
  let t := oneShotBlockSeq hq hs hD_card hD_diss e₀ e_last hKq
  let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
  let Bad := (Fintype.piFinset S).filter fun ω ↦
    revConcatBlocksIntervalSum p (t ω) n l r = 0
  have hmeas_eq : (oneShotMeasure hq hs e₀ e_last p n δ K).real
      (intervalZeroEvent hq hs hD_card hD_diss e₀ e_last hKq p n (l, r)) =
      (#Bad : ℝ) / (∏ v : OneShotCoord s, (#(S v) : ℝ)) := by
    rw [oneShotMeasure_def, intervalZeroEvent_def]
    exact measureReal_pi_uniformOn_eq_card_div S hne _
  rw [hmeas_eq]
  let B := bigBlockSet m_p (4 * s) q K l r
  by_cases hB_empty : B = ∅
  · have hBad_empty : Bad = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω hω
      exact oneShotSeq_typeI_empty_big_ne_zero hq hK1 hKq hs hD_card hD_diss e₀ e_last hseq ω hω
        hlr hr hlen ht hnot2 hB_empty
    rw [hBad_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · by_cases hB_univ : B = Finset.univ
    · have hBad_empty : Bad = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω hω
        exact oneShotSeq_typeI_univ_big_ne_zero hq hK1 hKq hs hD_card hD_diss hD_pair e₀ e_last
          hδ_def hD_aug_diss hseq ω hω hlr hr hlen ht hB_univ
      rw [hBad_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_empty
      obtain ⟨ℓ, hpart_ne, hpart_nsub⟩ :=
        exists_partial_block_of_nonempty_ne_univ hK1 hKq hB_ne hB_univ
      have hTne : (touchedBlockSet m_p (4 * s) q l r).Nonempty :=
        hB_ne.mono bigBlockSet_subset_touchedBlockSet
      let T := touchedBlockSet m_p (4 * s) q l r
      let iMin := T.min' hTne
      let iMax := T.max' hTne
      let ErrL := errFinsetAt D m_p q K l r iMin
      let ErrR := if iMin = iMax then ({0} : Finset G) else errFinsetAt D m_p q K l r iMax
      have hErrL_card : #ErrL ≤ (m + 1) ^ K := card_errFinsetAt_le hD_card m_p q K l r iMin
      have hErrR_card : #ErrR ≤ (m + 1) ^ K := by
        by_cases hsame : iMin = iMax
        · simp only [ErrR, hsame, ↓reduceIte, Finset.card_singleton]
          exact Nat.one_le_pow _ _ (Nat.succ_pos m)
        · simp only [ErrR, hsame, ↓reduceIte]
          exact card_errFinsetAt_le hD_card m_p q K l r iMax
      have hErrProd_card : #(ErrL ×ˢ ErrR) ≤ (m + 1) ^ (2 * K) := by
        rw [Finset.card_product, show 2 * K = K + K by ring, pow_add]
        exact Nat.mul_le_mul hErrL_card hErrR_card
      let I : Finset (Fin 4) := Finset.univ.filter fun k ↦ idxOfBlockQuarter ℓ k ∈ B
      have hI_ne : I.Nonempty := by
        obtain ⟨idx, hidx⟩ := hpart_ne
        rcases Finset.mem_inter.mp hidx with ⟨hidx_p, hidx_B⟩
        have hb := (mem_partsOfBlock_iff ℓ idx).mp hidx_p
        refine ⟨quarterOfIdx idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [← hb, idxOfBlockQuarter_block_quarter]
      have hI_univ : I ≠ Finset.univ := by
        intro hEq
        apply hpart_nsub
        intro idx hidx
        have hb := (mem_partsOfBlock_iff ℓ idx).mp hidx
        have hq_mem : quarterOfIdx idx ∈ I := hEq ▸ Finset.mem_univ _
        have hm := (Finset.mem_filter.mp hq_mem).2
        rwa [← hb, idxOfBlockQuarter_block_quarter] at hm
      let v₀ := coordOfBlock hs ℓ
      let S_other := Fintype.piFinset (fun u : {v : OneShotCoord s // v ≠ v₀} ↦ S u.1)
      let c₀ := (hne v₀).choose
      let cPN :=
        (∑ i ∈ Finset.univ.filter (fun i : Fin m_p ↦ l ≤ m_p - 1 - i.1 ∧ m_p - 1 - i.1 ≤ r),
          p i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m_n ↦
          l ≤ m_p + (4 * s) * q + j.1 ∧ m_p + (4 * s) * q + j.1 ≤ r), n j)
      have hfiber_le : ∀ ω_o ∈ S_other,
          #(Bad.filter fun ω ↦ projOther v₀ ω = ω_o) * 4 ^ q ≤
            (m + 1) ^ (2 * K) * (2 * #(S v₀)) := by
        intro ω_o _
        let restSum : G := ∑ idx ∈ B \ partsOfBlock ℓ,
          ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord v₀ ω_o c₀) idx, x
        let target : G × G → G := fun e ↦ -(cPN + e.1 + e.2 + restSum)
        let cover := (ErrL ×ˢ ErrR).biUnion fun e ↦
          (S v₀).filter fun c ↦
            ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord v₀ ω_o c)
              (idxOfBlockQuarter ℓ k), x = target e
        have hmaps : ∀ ω ∈ Bad.filter (fun ω ↦ projOther v₀ ω = ω_o), ω v₀ ∈ cover := by
          intro ω hω
          rcases Finset.mem_filter.mp hω with ⟨hω_Bad, hω_proj⟩
          rcases Finset.mem_filter.mp hω_Bad with ⟨hω_pi, hω_sum⟩
          have hc_S : ω v₀ ∈ S v₀ := (Fintype.mem_piFinset.mp hω_pi) v₀
          have hω_ext : extCoord v₀ ω_o (ω v₀) = ω := by
            rw [← hω_proj]
            exact extCoord_projOther v₀ ω
          obtain ⟨e₁, he₁, e₂, he₂, hdecomp⟩ := revConcatBlocksIntervalSum_err_decomp hq hK1 hKq
            hs hD_card hD_diss e₀ e_last p n hnot2 hTne ω
          have hB_split :
              (∑ idx ∈ B, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x) =
                (∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω (idxOfBlockQuarter ℓ k), x) +
                  restSum := by
            have h1 : (∑ idx ∈ B, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x) =
                (∑ idx ∈ B ∩ partsOfBlock ℓ,
                  ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x) +
                (∑ idx ∈ B \ partsOfBlock ℓ,
                  ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x) := by
              have hs1 := Finset.sum_sdiff (Finset.inter_subset_left : B ∩ partsOfBlock ℓ ⊆ B)
                (f := fun idx ↦ ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x)
              have hsdiff : B \ (B ∩ partsOfBlock ℓ) = B \ partsOfBlock ℓ := by
                ext idx
                simp only [Finset.mem_sdiff, Finset.mem_inter]
                tauto
              rw [hsdiff, add_comm] at hs1
              exact hs1.symm
            have hpart_bij :
                (∑ idx ∈ B ∩ partsOfBlock ℓ,
                  ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x) =
                ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω
                  (idxOfBlockQuarter ℓ k), x := by
              refine Finset.sum_bij (fun idx _ ↦ quarterOfIdx idx) ?_ ?_ ?_ ?_
              · intro idx hidx
                rcases Finset.mem_inter.mp hidx with ⟨hidxB, hidxP⟩
                have hb := (mem_partsOfBlock_iff ℓ idx).mp hidxP
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rwa [← hb, idxOfBlockQuarter_block_quarter]
              · intro idx₁ h₁ idx₂ h₂ hEq
                have hb₁ := (mem_partsOfBlock_iff ℓ idx₁).mp (Finset.mem_inter.mp h₁).2
                have hb₂ := (mem_partsOfBlock_iff ℓ idx₂).mp (Finset.mem_inter.mp h₂).2
                rw [← idxOfBlockQuarter_block_quarter idx₁, ← idxOfBlockQuarter_block_quarter idx₂,
                  hb₁, hb₂, hEq]
              · intro k hk
                have hkB := (Finset.mem_filter.mp hk).2
                refine ⟨idxOfBlockQuarter ℓ k, Finset.mem_inter.mpr ⟨hkB,
                  (mem_partsOfBlock_iff ℓ _).mpr (blockOfIdx_idxOfBlockQuarter ℓ k)⟩,
                  quarterOfIdx_idxOfBlockQuarter ℓ k⟩
              · intro idx hidx
                have hb := (mem_partsOfBlock_iff ℓ idx).mp (Finset.mem_inter.mp hidx).2
                congr 2
                rw [← hb, idxOfBlockQuarter_block_quarter]
            have hrest_eq :
                (∑ idx ∈ B \ partsOfBlock ℓ,
                  ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x) = restSum := by
              refine Finset.sum_congr rfl fun idx hidx ↦ ?_
              have hnotP : idx ∉ partsOfBlock ℓ := (Finset.mem_sdiff.mp hidx).2
              have hb_ne : blockOfIdx idx ≠ ℓ := fun h ↦
                hnotP ((mem_partsOfBlock_iff ℓ idx).mpr h)
              have hcoord_ne : coordOfBlock hs (blockOfIdx idx) ≠ v₀ := fun h ↦
                hb_ne (coordOfBlock_injective hs h)
              have heq_coord : ω (coordOfBlock hs (blockOfIdx idx)) =
                  (extCoord v₀ ω_o c₀) (coordOfBlock hs (blockOfIdx idx)) := by
                rw [extCoord_ne v₀ ω_o c₀ hcoord_ne, ← hω_proj]
                rfl
              rw [oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idx heq_coord]
            rw [h1, hpart_bij, hrest_eq]
          rw [hω_sum, hB_split] at hdecomp
          have hsum_I_eq :
              (∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord v₀ ω_o (ω v₀))
                (idxOfBlockQuarter ℓ k), x) = target (e₁, e₂) := by
            rw [hω_ext]
            dsimp only [target]
            exact eq_neg_of_add_eq_zero_right (calc
              (cPN + e₁ + e₂ + restSum) +
                  ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω (idxOfBlockQuarter ℓ k), x
                = (cPN + e₁ + e₂ +
                    ((∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω
                      (idxOfBlockQuarter ℓ k), x) + restSum)) := by abel
              _ = 0 := by dsimp only [cPN]; exact hdecomp.symm)
          exact Finset.mem_biUnion.mpr ⟨(e₁, e₂), Finset.mem_product.mpr ⟨he₁, he₂⟩,
            Finset.mem_filter.mpr ⟨hc_S, hsum_I_eq⟩⟩
        have hinj : Set.InjOn (fun ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v ↦
              ω v₀) (Bad.filter fun ω ↦ projOther v₀ ω = ω_o) := by
          intro ω₁ h₁ ω₂ h₂ hEq
          have hp₁ := (Finset.mem_filter.mp h₁).2
          have hp₂ := (Finset.mem_filter.mp h₂).2
          funext v
          by_cases hv : v = v₀
          · subst hv; exact hEq
          · have h1 := congrFun hp₁ ⟨v, hv⟩
            have h2 := congrFun hp₂ ⟨v, hv⟩
            exact h1.trans h2.symm
        have hle_cover := Finset.card_le_card_of_injOn _ hmaps hinj
        calc
          #(Bad.filter fun ω ↦ projOther v₀ ω = ω_o) * 4 ^ q
            ≤ #cover * 4 ^ q := Nat.mul_le_mul_right _ hle_cover
          _ ≤ (∑ e ∈ ErrL ×ˢ ErrR, #((S v₀).filter fun c ↦
                ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord v₀ ω_o c)
                  (idxOfBlockQuarter ℓ k), x = target e)) * 4 ^ q :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ e ∈ ErrL ×ˢ ErrR, #((S v₀).filter fun c ↦
                ∑ k ∈ I, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last (extCoord v₀ ω_o c)
                  (idxOfBlockQuarter ℓ k), x = target e) * 4 ^ q :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ _e ∈ ErrL ×ˢ ErrR, 2 * #(S v₀) :=
              Finset.sum_le_sum fun e _ ↦ card_fiber_coord_le hq hs hD_card hD_diss e₀ e_last
                p n δ hhead_card htail_card I hI_ne hI_univ ℓ ω_o (target e)
          _ = #(ErrL ×ˢ ErrR) * (2 * #(S v₀)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (m + 1) ^ (2 * K) * (2 * #(S v₀)) := Nat.mul_le_mul_right _ hErrProd_card
      have hBad_part : #Bad = ∑ ω_o ∈ S_other, #(Bad.filter fun ω ↦ projOther v₀ ω = ω_o) :=
        Finset.card_eq_sum_card_fiberwise fun ω hω ↦
          Fintype.mem_piFinset.mpr fun u ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hω).1) u.1
      have hS_other_card : #S_other * #(S v₀) = ∏ v : OneShotCoord s, #(S v) := by
        rw [Fintype.card_piFinset]
        have hsub : ∏ u : {v : OneShotCoord s // v ≠ v₀}, #(S u.1) =
            ∏ v ∈ Finset.univ.erase v₀, #(S v) :=
          (Finset.prod_subtype (Finset.univ.erase v₀) (fun v ↦ by simp) (fun v ↦ #(S v))).symm
        rw [hsub, mul_comm]
        exact Finset.mul_prod_erase Finset.univ (fun v ↦ #(S v)) (Finset.mem_univ v₀)
      have hBad_nat : #Bad * 4 ^ q ≤ (2 * (m + 1) ^ (2 * K)) * ∏ v : OneShotCoord s, #(S v) := by
        calc
          #Bad * 4 ^ q
            = ∑ ω_o ∈ S_other, #(Bad.filter fun ω ↦ projOther v₀ ω = ω_o) * 4 ^ q := by
                rw [hBad_part, Finset.sum_mul]
          _ ≤ ∑ _ω_o ∈ S_other, (m + 1) ^ (2 * K) * (2 * #(S v₀)) :=
              Finset.sum_le_sum hfiber_le
          _ = #S_other * ((m + 1) ^ (2 * K) * (2 * #(S v₀))) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * (m + 1) ^ (2 * K)) * (#S_other * #(S v₀)) := by ring
          _ = (2 * (m + 1) ^ (2 * K)) * ∏ v : OneShotCoord s, #(S v) := by rw [hS_other_card]
      have hBad_real : (#Bad : ℝ) * (4 : ℝ) ^ q ≤
          (2 * (((m + 1 : ℕ) : ℝ) ^ (2 * K))) * (∏ v : OneShotCoord s, (#(S v) : ℝ)) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using
          (Nat.cast_le (α := ℝ)).mpr hBad_nat
      have hprod_pos : (0 : ℝ) < ∏ v : OneShotCoord s, (#(S v) : ℝ) :=
        Finset.prod_pos fun v _ ↦ Nat.cast_pos.mpr (hne v).card_pos
      have h4_pos : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
      rwa [div_le_div_iff₀ hprod_pos h4_pos]

end Papers.arxiv_2602_19989
