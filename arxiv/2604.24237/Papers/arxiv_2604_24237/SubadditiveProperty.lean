module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.Preproc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interval-Exposed Optimal Orderings for Shifted Subadditive Costs (Lemma 5)

This module formalizes Lemma 5 (`lem:subadd-property`) from Section 4.1 of Pawlowski and Froese
(arXiv:2604.24237): whenever `f - f(0)` is subadditive, every instance admits an optimal ordering
in which every exposed part is either empty or a single interval.

## Main definitions

* `Papers.arxiv_2604_24237.IsIntervalExposed`: predicate that every exposed part of an ordering
  is empty or a single interval.

## Main results

* `exists_optimal_interval_exposed_of_shiftedSubadditive` (Lemma 5, `lem:subadd-property`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
/-! ### Lemma 5 (`lem:subadd-property`): Optimal interval-exposed orderings -/

/-- Every exposed part of ordering `σ` is either empty or a single interval. -/
def IsIntervalExposed {ℐ : Finset RealInterval} (σ : Ordering ℐ) : Prop :=
  ∀ k : Fin ℐ.card, exposedPart σ k = ∅ ∨ ∃ E : RealInterval, exposedPart σ k = E.toSet

theorem isIntervalExposed_iff {ℐ : Finset RealInterval} {σ : Ordering ℐ} :
    IsIntervalExposed σ ↔
      ∀ k : Fin ℐ.card, exposedPart σ k = ∅ ∨ ∃ E : RealInterval, exposedPart σ k = E.toSet := by
  rfl

private theorem perm_filter_not_append_filter {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a with
    | false =>
      simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)

/-- Underlying list of `moveSubsetAfter σ j M`. -/
private noncomputable def moveSubsetAfterList {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    (j : Fin ℐ.card) (M : Finset RealInterval) : List ℐ := by
  classical
  let L : List ℐ := (List.finRange ℐ.card).map σ
  exact (L.take j.val).filter (fun x => decide (x.1 ∉ M)) ++ [σ j] ++
    (L.take j.val).filter (fun x => decide (x.1 ∈ M)) ++ L.drop (j.val + 1)

private theorem moveSubsetAfterList_perm {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    (j : Fin ℐ.card) (M : Finset RealInterval) :
    (moveSubsetAfterList σ j M).Perm ((List.finRange ℐ.card).map σ) := by
  classical
  unfold moveSubsetAfterList
  set L : List ℐ := (List.finRange ℐ.card).map σ
  set pref := (L.take j.val).filter (fun x => decide (x.1 ∉ M))
  set moved := (L.take j.val).filter (fun x => decide (x.1 ∈ M))
  set suff := L.drop (j.val + 1)
  have hL_len : L.length = ℐ.card := by simp [L]
  have hL_split : L = L.take j.val ++ [σ j] ++ suff := by
    have hj_lt : j.val < L.length := by simp [hL_len]
    have htake : L.take (j.val + 1) = L.take j.val ++ [L[j.val]'hj_lt] :=
      List.take_succ_eq_append_getElem hj_lt
    have hget : L[j.val]'hj_lt = σ j := by simp [L]
    rw [hget] at htake
    have := List.take_append_drop (j.val + 1) L
    rw [htake] at this
    exact this.symm
  have hpart : (pref ++ moved).Perm (L.take j.val) := by
    have hp := perm_filter_not_append_filter (fun x : ℐ => decide (x.1 ∈ M)) (L.take j.val)
    have heq : (L.take j.val).filter (fun x : ℐ => !decide (x.1 ∈ M)) = pref := by
      refine List.filter_congr fun x _ => ?_; simp
    rw [heq] at hp
    exact hp
  have h1 : (pref ++ [σ j] ++ moved).Perm (pref ++ moved ++ [σ j]) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left pref List.perm_append_comm
  have h2 : (pref ++ moved ++ [σ j] ++ suff).Perm (L.take j.val ++ [σ j] ++ suff) :=
    ((hpart.append_right [σ j]).append_right suff)
  exact (h1.append_right suff).trans (h2.trans (by rw [← hL_split]))

/-- Construct a new ordering from `σ` by moving a subset `M ⊆ beforeSet σ j` to appear immediately
after `σ j`, keeping all other elements in their original relative order. -/
private noncomputable def moveSubsetAfter {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    (j : Fin ℐ.card) (M : Finset RealInterval) : Ordering ℐ := by
  let L : List ℐ := (List.finRange ℐ.card).map σ
  let L' : List ℐ := moveSubsetAfterList σ j M
  have hL_nd : L.Nodup := (List.nodup_finRange ℐ.card).map σ.injective
  have hL_len : L.length = ℐ.card := by simp [L]
  have hperm : L'.Perm L := moveSubsetAfterList_perm σ j M
  have hL'_nd : L'.Nodup := hperm.nodup_iff.mpr hL_nd
  have hL'_len : L'.length = ℐ.card := hperm.length_eq.trans hL_len
  have hL'_mem : ∀ x : ℐ, x ∈ L' := fun x =>
    hperm.mem_iff.mpr (List.mem_map.mpr ⟨σ.symm x, List.mem_finRange _, Equiv.apply_symm_apply _ _⟩)
  exact Equiv.ofBijective (fun k : Fin ℐ.card => L'[k.val]'(hL'_len.symm ▸ k.isLt))
    ⟨fun a b hab => by
       have hinj := List.nodup_iff_injective_getElem.mp hL'_nd
       have hfin : (⟨a.val, hL'_len.symm ▸ a.isLt⟩ : Fin L'.length) =
           ⟨b.val, hL'_len.symm ▸ b.isLt⟩ := hinj hab
       have hval : a.val = b.val := congrArg (fun x : Fin L'.length => x.val) hfin
       exact Fin.ext hval,
     fun x => by
       obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hL'_mem x)
       exact ⟨⟨i, hL'_len ▸ hi⟩, rfl⟩⟩

private theorem moveSubsetAfter_beforeSet [DecidableEq RealInterval] {ℐ : Finset RealInterval}
    (σ : Ordering ℐ) (j : Fin ℐ.card) {M : Finset RealInterval} (_hM : M ⊆ beforeSet σ j) :
    let σ' := moveSubsetAfter σ j M
    (∃ j' : Fin ℐ.card, σ' j' = σ j ∧ beforeSet σ' j' = beforeSet σ j \ M) ∧
    (∀ i : Fin ℐ.card, i < j → (σ i : RealInterval) ∉ M →
      ∃ i' : Fin ℐ.card, σ' i' = σ i ∧ beforeSet σ' i' = beforeSet σ i \ M) ∧
    (∀ i : Fin ℐ.card, i < j → (σ i : RealInterval) ∈ M →
      ∃ i' : Fin ℐ.card, σ' i' = σ i ∧ (σ j : RealInterval) ∈ beforeSet σ' i') ∧
    (∀ i : Fin ℐ.card, j < i →
      ∃ i' : Fin ℐ.card, σ' i' = σ i ∧ beforeSet σ' i' = beforeSet σ i) := by
  classical
  let L : List ℐ := (List.finRange ℐ.card).map σ
  let pref := (L.take j.val).filter (fun x => decide (x.1 ∉ M))
  let moved := (L.take j.val).filter (fun x => decide (x.1 ∈ M))
  let suff := L.drop (j.val + 1)
  let L' : List ℐ := pref ++ [σ j] ++ moved ++ suff
  have hL'_eq : moveSubsetAfterList σ j M = L' := by
    unfold moveSubsetAfterList
    dsimp only [L', pref, moved, suff, L]
    congr 1; congr 1
    · congr 1; exact List.filter_congr fun x _ => by simp
    · exact List.filter_congr fun x _ => by simp
  have hL_len : L.length = ℐ.card := by simp [L]
  have hL_nd : L.Nodup := (List.nodup_finRange ℐ.card).map σ.injective
  have hL_get : ∀ (k : ℕ) (hk : k < ℐ.card), L[k]'(by simpa [hL_len] using hk) = σ ⟨k, hk⟩ := by
    intro k hk; simp [L]
  have hpart : (pref ++ moved).Perm (L.take j.val) := by
    have hp := perm_filter_not_append_filter (fun x : ℐ => decide (x.1 ∈ M)) (L.take j.val)
    have heq : (L.take j.val).filter (fun x : ℐ => !decide (x.1 ∈ M)) = pref := by
      refine List.filter_congr fun x _ => ?_; simp
    rw [heq] at hp
    exact hp
  have hL'_len : L'.length = ℐ.card := by
    rw [← hL'_eq]; exact (moveSubsetAfterList_perm σ j M).length_eq.trans hL_len
  have hmem_take : ∀ x : ℐ, x ∈ L.take j.val ↔ x.1 ∈ beforeSet σ j := by
    intro x
    rw [mem_beforeSet]
    constructor
    · intro hx
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
      have hi_lt : i < j.val := by simp only [List.length_take, lt_min_iff] at hi; exact hi.1
      have hi_c : i < ℐ.card := lt_trans hi_lt j.isLt
      rw [List.getElem_take, hL_get i hi_c] at hget
      exact ⟨⟨i, hi_c⟩, Fin.lt_def.mpr hi_lt, congrArg Subtype.val hget⟩
    · rintro ⟨i, hij, heq⟩
      have hsub : σ i = x := Subtype.ext heq
      have hi_lt : i.val < (L.take j.val).length := by
        simp only [List.length_take, hL_len]
        have := Fin.lt_def.mp hij
        have := i.isLt
        omega
      have hget : (L.take j.val)[i.val]'hi_lt = x := by
        rw [List.getElem_take, hL_get i.val i.isLt, hsub]
      rw [← hget]
      exact List.getElem_mem hi_lt
  have hσ'_get : ∀ k : Fin ℐ.card, ∃ hk : k.val < L'.length,
      moveSubsetAfter σ j M k = L'[k.val]'hk := by
    intro k
    refine ⟨hL'_len.symm ▸ k.isLt, ?_⟩
    unfold moveSubsetAfter
    dsimp only [Equiv.ofBijective_apply]
    simp only [hL'_eq]
    rfl
  have hbef_L' : ∀ (i' : Fin ℐ.card) (I : RealInterval),
      I ∈ beforeSet (moveSubsetAfter σ j M) i' ↔
        ∃ x : ℐ, x ∈ L'.take i'.val ∧ x.1 = I := by
    intro i' I
    rw [mem_beforeSet]
    obtain ⟨hi', _⟩ := hσ'_get i'
    constructor
    · rintro ⟨k, hki, rfl⟩
      obtain ⟨hk', hgetk⟩ := hσ'_get k
      have hk_take : k.val < (L'.take i'.val).length := by
        simp only [List.length_take, lt_min_iff]; exact ⟨Fin.lt_def.mp hki, hk'⟩
      refine ⟨moveSubsetAfter σ j M k, ?_, rfl⟩
      have hgt : (L'.take i'.val)[k.val]'hk_take = L'[k.val]'hk' := List.getElem_take
      rw [hgetk, ← hgt]
      exact List.getElem_mem hk_take
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx
      have hki : k < i'.val := by simp only [List.length_take, lt_min_iff] at hk; exact hk.1
      have hk_c : k < ℐ.card := lt_trans hki i'.isLt
      refine ⟨⟨k, hk_c⟩, Fin.lt_def.mpr hki, ?_⟩
      obtain ⟨hk', hgk⟩ := hσ'_get ⟨k, hk_c⟩
      rw [hgk]
      rw [List.getElem_take] at hgetk
      exact congrArg Subtype.val hgetk
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `σ j` sits at index `pref.length`
    have hidx : pref.length < ℐ.card := by
      have : pref.length < L'.length := by
        simp only [L', List.length_append, List.length_singleton]; omega
      omega
    let j' : Fin ℐ.card := ⟨pref.length, hidx⟩
    refine ⟨j', ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hσ'_get j'
      rw [h2]
      have hsplit : L' = pref ++ ([σ j] ++ moved ++ suff) := by simp [L', List.append_assoc]
      have hge : pref.length ≤ pref.length := le_refl _
      have hget : L'[pref.length]'h1 = ([σ j] ++ moved ++ suff)[0]'(by simp) := by
        simp only [hsplit]
        rw [List.getElem_append_right hge]
        simp
      exact hget
    · ext I
      rw [hbef_L', Finset.mem_sdiff]
      have htake_j' : L'.take pref.length = pref := by
        have h1 : L' = pref ++ ([σ j] ++ moved ++ suff) := by simp [L', List.append_assoc]
        rw [h1, List.take_left]
      rw [htake_j']
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hx_t, hx_not⟩ := List.mem_filter.mp hx
        exact ⟨(hmem_take x).mp hx_t, of_decide_eq_true hx_not⟩
      · rintro ⟨hI_bef, hI_not⟩
        have hI_ℐ : I ∈ ℐ := beforeSet_subset σ j hI_bef
        refine ⟨⟨I, hI_ℐ⟩, List.mem_filter.mpr ⟨(hmem_take ⟨I, hI_ℐ⟩).mpr hI_bef,
          decide_eq_true hI_not⟩, rfl⟩
  · -- Part 2: `i < j` with `σ i ∉ M` sits inside `pref`
    intro i hij hi_not
    have hi_take : σ i ∈ L.take j.val := (hmem_take (σ i)).mpr
      ((mem_beforeSet σ j).mpr ⟨i, hij, rfl⟩)
    have hi_pref : σ i ∈ pref := List.mem_filter.mpr ⟨hi_take, decide_eq_true hi_not⟩
    obtain ⟨p, hp, hgetp⟩ := List.getElem_of_mem hi_pref
    have hp_c : p < ℐ.card := by
      have : pref.length ≤ L'.length := by simp [L']
      omega
    let i' : Fin ℐ.card := ⟨p, hp_c⟩
    refine ⟨i', ?_, ?_⟩
    · obtain ⟨_, h2⟩ := hσ'_get i'
      rw [h2]
      have h1 : L' = pref ++ ([σ j] ++ moved ++ suff) := by simp [L', List.append_assoc]
      have hp' : p < L'.length := hL'_len.symm ▸ hp_c
      have hget : L'[p]'hp' = pref[p]'hp := by
        simp only [h1]
        rw [List.getElem_append_left hp]
      exact hget.trans hgetp
    · ext I
      rw [hbef_L', Finset.mem_sdiff]
      have htake_p : L'.take p = pref.take p := by
        have h1 : L' = pref ++ ([σ j] ++ moved ++ suff) := by simp [L', List.append_assoc]
        rw [h1, List.take_append_of_le_length (le_of_lt hp)]
      rw [htake_p]
      have hsub_idx : ∀ (a b : ℕ) (ha : a < pref.length) (hb : b < pref.length),
          a < b → (σ.symm (pref[a]'ha)).val < (σ.symm (pref[b]'hb)).val := by
        have hpw_take : (L.take j.val).Pairwise (fun x y => (σ.symm x).val < (σ.symm y).val) := by
          have hpw_L : L.Pairwise (fun x y => (σ.symm x).val < (σ.symm y).val) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            have ha' : a < ℐ.card := by simpa [hL_len] using ha
            have hb' : b < ℐ.card := by simpa [hL_len] using hb
            rw [hL_get a ha', hL_get b hb', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            exact hab
          exact hpw_L.sublist (List.take_sublist _ _)
        have hpw_pref : pref.Pairwise (fun x y => (σ.symm x).val < (σ.symm y).val) :=
          hpw_take.sublist List.filter_sublist
        exact List.pairwise_iff_getElem.mp hpw_pref
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem hx
        have hap : a < p := by simp only [List.length_take, lt_min_iff] at ha; exact ha.1
        have ha_pref : a < pref.length := lt_trans hap hp
        rw [List.getElem_take] at hgeta
        have hlt := hsub_idx a p ha_pref hp hap
        rw [hgeta, hgetp, Equiv.symm_apply_apply] at hlt
        have hx_mem : x ∈ pref := hgeta ▸ List.getElem_mem ha_pref
        have hx_not := of_decide_eq_true (List.mem_filter.mp hx_mem).2
        refine ⟨(mem_beforeSet σ i).mpr ⟨σ.symm x, Fin.lt_def.mpr hlt, by simp⟩, hx_not⟩
      · rintro ⟨hI_bef, hI_not⟩
        obtain ⟨k, hki, rfl⟩ := (mem_beforeSet σ i).mp hI_bef
        have hk_j : k < j := lt_trans hki hij
        have hk_pref : σ k ∈ pref := List.mem_filter.mpr
          ⟨(hmem_take (σ k)).mpr ((mem_beforeSet σ j).mpr ⟨k, hk_j, rfl⟩), decide_eq_true hI_not⟩
        obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem hk_pref
        have hap : a < p := by
          by_contra hge; push Not at hge
          rcases lt_or_eq_of_le hge with hpa | rfl
          · have hlt := hsub_idx p a hp ha hpa
            rw [hgetp, hgeta, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
            have : k.val < i.val := hki; omega
          · have heq := hgeta.symm.trans hgetp
            have := σ.injective heq
            exact ne_of_lt hki this
        have ha_take : a < (pref.take p).length := by
          simp only [List.length_take, lt_min_iff]; exact ⟨hap, ha⟩
        refine ⟨σ k, ?_, rfl⟩
        have hgt : (pref.take p)[a]'ha_take = pref[a]'ha := List.getElem_take
        rw [← hgeta, ← hgt]
        exact List.getElem_mem ha_take
  · -- Part 3: `i < j` with `σ i ∈ M` sits inside `moved`, after `σ j`
    intro i hij hi_in
    have hi_take : σ i ∈ L.take j.val := (hmem_take (σ i)).mpr
      ((mem_beforeSet σ j).mpr ⟨i, hij, rfl⟩)
    have hi_moved : σ i ∈ moved := List.mem_filter.mpr ⟨hi_take, decide_eq_true hi_in⟩
    obtain ⟨p, hp, hgetp⟩ := List.getElem_of_mem hi_moved
    have hidx : pref.length + 1 + p < ℐ.card := by
      have : pref.length + 1 + moved.length ≤ L'.length := by
        simp only [L', List.length_append, List.length_singleton]; omega
      omega
    let i' : Fin ℐ.card := ⟨pref.length + 1 + p, hidx⟩
    refine ⟨i', ?_, ?_⟩
    · obtain ⟨_, h2⟩ := hσ'_get i'
      rw [h2]
      have hp' : pref.length + 1 + p < L'.length := hL'_len.symm ▸ hidx
      have hget : L'[pref.length + 1 + p]'hp' = moved[p]'hp := by
        have h1 : L' = (pref ++ [σ j]) ++ (moved ++ suff) := by simp [L', List.append_assoc]
        have hlen1 : (pref ++ [σ j]).length = pref.length + 1 := by simp
        have hge : (pref ++ [σ j]).length ≤ pref.length + 1 + p := by omega
        have hsub : pref.length + 1 + p - (pref ++ [σ j]).length = p := by omega
        simp only [h1]
        rw [List.getElem_append_right hge]
        simp only [hsub]
        rw [List.getElem_append_left hp]
      exact hget.trans hgetp
    · rw [hbef_L']
      refine ⟨σ j, ?_, rfl⟩
      have hj_idx : pref.length < (L'.take (pref.length + 1 + p)).length := by
        simp [List.length_take, hL'_len]; omega
      have hget : (L'.take (pref.length + 1 + p))[pref.length]'hj_idx = σ j := by
        rw [List.getElem_take]
        have hsplit : L' = pref ++ ([σ j] ++ moved ++ suff) := by simp [L', List.append_assoc]
        simp only [hsplit]
        rw [List.getElem_append_right (le_refl _)]
        simp
      rw [← hget]
      exact List.getElem_mem hj_idx
  · -- Part 4: `j < i` stays at the exact same index `i` in `suff`!
    intro i hji
    have hp_sum : pref.length + 1 + moved.length = j.val + 1 := by
      have hlen := hpart.length_eq
      simp only [List.length_append, List.length_take, hL_len] at hlen
      have hj := j.isLt
      omega
    refine ⟨i, ?_, ?_⟩
    · obtain ⟨_, h2⟩ := hσ'_get i
      rw [h2]
      have h1 : (pref ++ [σ j] ++ moved).length = j.val + 1 := by simp; omega
      have hge : (pref ++ [σ j] ++ moved).length ≤ i.val := by have : j.val < i.val := hji; omega
      have hi_L' : i.val < L'.length := hL'_len.symm ▸ i.isLt
      have hget : L'[i.val]'hi_L' = suff[i.val - (j.val + 1)]'(by simp [suff, hL_len]; omega) := by
        have hsub : i.val - (pref ++ [σ j] ++ moved).length = i.val - (j.val + 1) := by omega
        dsimp only [L']
        rw [List.getElem_append_right hge]
        simp only [hsub]
      rw [hget]
      simp only [suff, List.getElem_drop]
      have heq_idx : j.val + 1 + (i.val - (j.val + 1)) = i.val := by
        have : j.val < i.val := hji; omega
      simp [L, heq_idx]
    · ext I
      rw [hbef_L', mem_beforeSet]
      have htake_perm : (L'.take i.val).Perm (L.take i.val) := by
        have hlen1 : (pref ++ [σ j] ++ moved).length = j.val + 1 := by simp; omega
        have hge : j.val + 1 ≤ i.val := by have : j.val < i.val := hji; omega
        have hsplit1 : L'.take i.val =
            (pref ++ [σ j] ++ moved) ++ suff.take (i.val - (j.val + 1)) := by
          dsimp only [L']
          rw [List.take_append, hlen1, List.take_of_length_le (by omega)]
        have hsplit2 : L.take i.val = L.take (j.val + 1) ++ suff.take (i.val - (j.val + 1)) := by
          have hL_eq : L = L.take (j.val + 1) ++ suff := (List.take_append_drop (j.val + 1) L).symm
          have hl2 : (L.take (j.val + 1)).length = j.val + 1 := by
            simp [List.length_take, hL_len]; have := j.isLt; omega
          conv_lhs => rw [hL_eq]
          rw [List.take_append, hl2, List.take_of_length_le (by omega)]
        rw [hsplit1, hsplit2]
        refine List.Perm.append_right _ ?_
        have h1 : (pref ++ [σ j] ++ moved).Perm (pref ++ moved ++ [σ j]) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left pref List.perm_append_comm
        have htake_succ : L.take (j.val + 1) = L.take j.val ++ [σ j] := by
          have hj_lt : j.val < L.length := by simp [hL_len]
          have ht := List.take_succ_eq_append_getElem hj_lt
          rw [hL_get j.val j.isLt] at ht
          exact ht
        rw [htake_succ]
        exact h1.trans (hpart.append_right [σ j])
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' := htake_perm.subset hx
        obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx'
        have hki : k < i.val := by simp only [List.length_take, lt_min_iff] at hk; exact hk.1
        have hk_c : k < ℐ.card := lt_trans hki i.isLt
        rw [List.getElem_take, hL_get k hk_c] at hgetk
        exact ⟨⟨k, hk_c⟩, Fin.lt_def.mpr hki, congrArg Subtype.val hgetk⟩
      · rintro ⟨k, hki, rfl⟩
        have hk_take : k.val < (L.take i.val).length := by
          simp only [List.length_take, hL_len]
          have := Fin.lt_def.mp hki
          have := k.isLt
          omega
        have hmem_L : σ k ∈ L.take i.val := by
          have hget : (L.take i.val)[k.val]'hk_take = σ k := by
            rw [List.getElem_take, hL_get k.val k.isLt]
          rw [← hget]; exact List.getElem_mem hk_take
        exact ⟨σ k, htake_perm.symm.subset hmem_L, rfl⟩

/-- **Lemma 5 (`lem:subadd-property`)**: If `f - f(0)` is subadditive, then every instance `ℐ`
admits an optimal ordering in which every exposed part is empty or a single interval. -/
theorem exists_optimal_interval_exposed_of_shiftedSubadditive {f : ℝ → ℝ}
    (hf : ShiftedSubadditive f) (ℐ : Finset RealInterval) :
    ∃ σ : Ordering ℐ, IsOptimalOrdering f σ ∧ IsIntervalExposed σ := by
  classical
  let nonEmptyCnt (σ : Ordering ℐ) : ℕ :=
    (Finset.univ.filter fun k : Fin ℐ.card => (exposedPart σ k).Nonempty).card
  let optSet : Finset (Ordering ℐ) :=
    Finset.univ.filter (fun σ : Ordering ℐ => IsOptimalOrdering f σ)
  have hopt_ne : optSet.Nonempty := by
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    exact ⟨σ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isOptimalOrdering_iff_eq_optCost f σ).mpr hσ⟩⟩
  obtain ⟨σ, hσ_mem, hσ_min⟩ := Finset.exists_min_image optSet nonEmptyCnt hopt_ne
  have hσ_opt : IsOptimalOrdering f σ := (Finset.mem_filter.mp hσ_mem).2
  refine ⟨σ, hσ_opt, ?_⟩
  by_contra hnot
  rw [isIntervalExposed_iff] at hnot
  push Not at hnot
  obtain ⟨j, hj_ne, hj_not_int⟩ := hnot
  obtain ⟨cs, hcs⟩ := exists_intervalDecomposition_exposedPart σ j
  have hcs_ge2 : 2 ≤ cs.length := by
    cases cs with
    | nil =>
      rw [hcs.union_eq] at hj_ne
      simp at hj_ne
    | cons C0 rest =>
      cases rest with
      | nil =>
        exfalso; apply hj_not_int C0
        rw [hcs.union_eq]; simp
      | cons _ _ => simp
  set CL := cs[0]'(by omega)
  set CR := cs[1]'(by omega)
  have hCL_lt_CR : CL.endPt < CR.startPt :=
    (List.pairwise_iff_getElem.mp hcs.pairwise) 0 1 (by omega) (by omega) (by omega)
  have hCL_sub : CL.toSet ⊆ exposedPart σ j := fun x hx =>
    hcs.mem_iff.mpr ⟨CL, List.getElem_mem (by omega), hx⟩
  have hCR_sub : CR.toSet ⊆ exposedPart σ j := fun x hx =>
    hcs.mem_iff.mpr ⟨CR, List.getElem_mem (by omega), hx⟩
  have hCL_end_in_j : CL.endPt ∈ (σ j : RealInterval).toSet := by
    have h1 := exposedPart_subset σ j (hCL_sub CL.startPt_mem)
    have h2 := exposedPart_subset σ j (hCR_sub CR.startPt_mem)
    exact ⟨le_trans h1.1 (le_of_lt CL.lt), lt_trans hCL_lt_CR h2.2⟩
  have hCL_end_not_exp : CL.endPt ∉ exposedPart σ j := by
    intro hmem
    obtain ⟨C, hC, hxC⟩ := hcs.mem_iff.mp hmem
    obtain ⟨idx, hidx, hCeq⟩ := List.getElem_of_mem hC
    have hpw := List.pairwise_iff_getElem.mp hcs.pairwise
    rcases idx with _ | _ | idx'
    · rw [← hCeq] at hxC; exact not_lt.mpr (le_refl _) hxC.2
    · rw [← hCeq] at hxC; linarith [hCL_lt_CR, hxC.1]
    · have h1 := hpw 1 (idx' + 2) (by omega) hidx (by omega)
      rw [← hCeq] at hxC
      linarith [hCL_lt_CR, CR.lt, h1, hxC.1]
  have hCL_end_cov : CL.endPt ∈ coveredArea (beforeSet σ j) := by
    rw [exposedPart_eq, Set.mem_sdiff] at hCL_end_not_exp
    by_contra hnotcov
    exact hCL_end_not_exp ⟨hCL_end_in_j, hnotcov⟩
  obtain ⟨ds, hds⟩ := exists_intervalDecomposition_coveredArea (beforeSet_subset σ j)
  obtain ⟨D, hD_mem, hCL_end_D⟩ := hds.mem_iff.mp hCL_end_cov
  have hD_sub_j : D.toSet ⊆ (σ j : RealInterval).toSet := by
    rw [RealInterval.toSet_subset_iff]
    have hCL_s_not_D : CL.startPt ∉ D.toSet := fun h => by
      have hcov : CL.startPt ∈ coveredArea (beforeSet σ j) := hds.mem_iff.mpr ⟨D, hD_mem, h⟩
      have hexp := hCL_sub CL.startPt_mem
      rw [exposedPart_eq] at hexp; exact hexp.2 hcov
    have hCR_s_not_D : CR.startPt ∉ D.toSet := fun h => by
      have hcov : CR.startPt ∈ coveredArea (beforeSet σ j) := hds.mem_iff.mpr ⟨D, hD_mem, h⟩
      have hexp := hCR_sub CR.startPt_mem
      rw [exposedPart_eq] at hexp; exact hexp.2 hcov
    have h1 := exposedPart_subset σ j (hCL_sub CL.startPt_mem)
    have h2 := exposedPart_subset σ j (hCR_sub CR.startPt_mem)
    constructor
    · by_contra hlt; push Not at hlt
      apply hCL_s_not_D
      exact ⟨le_trans (le_of_lt hlt) h1.1, lt_trans CL.lt hCL_end_D.2⟩
    · by_contra hgt; push Not at hgt
      apply hCR_s_not_D
      exact ⟨le_trans hCL_end_D.1 (le_of_lt hCL_lt_CR), lt_trans h2.2 hgt⟩
  let M : Finset RealInterval := (beforeSet σ j).filter (fun I => I.toSet ⊆ D.toSet)
  have hM_sub : M ⊆ beforeSet σ j := Finset.filter_subset _ _
  have hD_disj_rest : Disjoint D.toSet (coveredArea (beforeSet σ j \ M)) := by
    refine Set.disjoint_left.mpr fun x hxD hxR => ?_
    obtain ⟨K, hK_sdiff, hxK⟩ := mem_coveredArea.mp hxR
    obtain ⟨hK_bef, hK_notM⟩ := Finset.mem_sdiff.mp hK_sdiff
    have hK_cov : K.toSet ⊆ coveredArea (beforeSet σ j) :=
      fun y hy => mem_coveredArea.mpr ⟨K, hK_bef, hy⟩
    obtain ⟨D', hD'_mem, hK_sub_D'⟩ := hds.subset_component hK_cov
    have hD'_ne : D' ≠ D := fun heq =>
      hK_notM (Finset.mem_filter.mpr ⟨hK_bef, heq ▸ hK_sub_D'⟩)
    obtain ⟨a, ha, hDa⟩ := List.getElem_of_mem hD'_mem
    obtain ⟨b, hb, hDb⟩ := List.getElem_of_mem hD_mem
    have hpw := List.pairwise_iff_getElem.mp hds.pairwise
    have hxD' : x ∈ ds[a].toSet := hDa.symm ▸ hK_sub_D' hxK
    have hxD_b : x ∈ ds[b].toSet := hDb.symm ▸ hxD
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · linarith [hpw a b ha hb hlt, hxD'.2, hxD_b.1]
    · exact hD'_ne (hDa.symm.trans hDb)
    · linarith [hpw b a hb ha hgt, hxD_b.2, hxD'.1]
  have hcov_M : coveredArea M = D.toSet := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨K, hKM, hxK⟩ := mem_coveredArea.mp hx
      exact (Finset.mem_filter.mp hKM).2 hxK
    · intro x hxD
      have hxcov : x ∈ coveredArea (beforeSet σ j) := hds.mem_iff.mpr ⟨D, hD_mem, hxD⟩
      obtain ⟨K, hK_bef, hxK⟩ := mem_coveredArea.mp hxcov
      by_cases hKM : K ∈ M
      · exact mem_coveredArea.mpr ⟨K, hKM, hxK⟩
      · exfalso
        exact Set.disjoint_left.mp hD_disj_rest hxD
          (mem_coveredArea.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hK_bef, hKM⟩, hxK⟩)
  have hM_ne : M.Nonempty := by
    have hmem : CL.endPt ∈ coveredArea M := hcov_M.symm ▸ hCL_end_D
    obtain ⟨K, hKM, _⟩ := mem_coveredArea.mp hmem
    exact ⟨K, hKM⟩
  -- Build rearranged ordering `σ'`
  let σ' : Ordering ℐ := moveSubsetAfter σ j M
  obtain ⟨⟨j', hj'_eq, hj'_bef⟩, hBefNotM, hBefM, hAfter⟩ := moveSubsetAfter_beforeSet σ j hM_sub
  -- Exposed parts of `σ'` vs `σ`
  have hexp_j' : exposedPart σ' j' = exposedPart σ j ∪ D.toSet := by
    rw [exposedPart_eq, exposedPart_eq, hj'_eq, hj'_bef]
    have hsplit : coveredArea (beforeSet σ j) = coveredArea (beforeSet σ j \ M) ∪ D.toSet := by
      rw [← hcov_M, ← coveredArea_union, Finset.sdiff_union_of_subset hM_sub]
    rw [hsplit]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hxj, hnot⟩
      by_cases hxD : x ∈ D.toSet
      · exact Or.inr hxD
      · exact Or.inl ⟨hxj, fun hu => hu.elim hnot hxD⟩
    · rintro (⟨hxj, hnot⟩ | hxD)
      · exact ⟨hxj, fun h => hnot (Or.inl h)⟩
      · exact ⟨hD_sub_j hxD, fun h => Set.disjoint_left.mp hD_disj_rest hxD h⟩
  have hdisj_j_D : Disjoint (exposedPart σ j) D.toSet := by
    refine Set.disjoint_left.mpr fun x hxe hxD => ?_
    rw [exposedPart_eq] at hxe
    exact hxe.2 (hds.mem_iff.mpr ⟨D, hD_mem, hxD⟩)
  -- Express `intervalSetLength (exposedPart σ j ∪ D.toSet)` via elementary cells on `gridOf ℐ`
  let g := gridOf ℐ
  let maskOf (i : Fin ℐ.card) := exposedDiffMask ℐ (σ i) (beforeSet σ i)
  have hmaskOf : ∀ i : Fin ℐ.card, g.setOfMask (maskOf i) = exposedPart σ i := fun i => by
    rw [exposedPart_eq]
    exact setOfMask_exposedDiffMask (σ i).2 (beforeSet_subset σ i)
  have hlen_union : intervalSetLength (exposedPart σ j ∪ D.toSet) =
      intervalSetLength (exposedPart σ j) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card => (σ i : RealInterval) ∈ M),
        intervalSetLength (exposedPart σ i) := by
    have hD_mask_eq : D.toSet = g.setOfMask (coveredMask ℐ M) := by
      rw [← hcov_M, setOfMask_coveredMask (Finset.Subset.trans hM_sub (beforeSet_subset σ j))]
    have hdisj_M : ∀ a b : Fin ℐ.card, (σ a : RealInterval) ∈ M → (σ b : RealInterval) ∈ M →
        a ≠ b → Disjoint (maskOf a) (maskOf b) := by
      intro a b _ _ hab
      rw [Finset.disjoint_left]
      intro k hka hkb
      have hxa : (g.cellInterval k).startPt ∈ exposedPart σ a := by
        rw [← hmaskOf a]; exact g.mem_setOfMask.mpr ⟨k, hka, RealInterval.startPt_mem _⟩
      have hxb : (g.cellInterval k).startPt ∈ exposedPart σ b := by
        rw [← hmaskOf b]; exact g.mem_setOfMask.mpr ⟨k, hkb, RealInterval.startPt_mem _⟩
      rw [exposedPart_eq] at hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hxb.2 (mem_coveredArea.mpr ⟨σ a, (mem_beforeSet σ b).mpr ⟨a, hlt, rfl⟩, hxa.1⟩)
      · exact hxa.2 (mem_coveredArea.mpr ⟨σ b, (mem_beforeSet σ a).mpr ⟨b, hgt, rfl⟩, hxb.1⟩)
    have hbiU : (Finset.univ.filter (fun i : Fin ℐ.card => (σ i : RealInterval) ∈ M)).biUnion
        maskOf = coveredMask ℐ M := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub_M : M ⊆ ℐ := Finset.Subset.trans hM_sub (beforeSet_subset σ j)
      have hiff_cov : k ∈ coveredMask ℐ M ↔ (g.cellInterval k).startPt ∈ coveredArea M := by
        rw [← setOfMask_coveredMask hsub_M, g.mem_setOfMask]
        constructor
        · intro hk; exact ⟨k, hk, RealInterval.startPt_mem _⟩
        · rintro ⟨k', hk', hx⟩
          have heq : k' = k := by
            by_contra hne
            exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hx (RealInterval.startPt_mem _)
          exact heq ▸ hk'
      have hiff_exp : ∀ i : Fin ℐ.card, k ∈ maskOf i ↔
          (g.cellInterval k).startPt ∈ exposedPart σ i := fun i => by
        rw [← hmaskOf i, g.mem_setOfMask]
        constructor
        · intro hk; exact ⟨k, hk, RealInterval.startPt_mem _⟩
        · rintro ⟨k', hk', hx⟩
          have heq : k' = k := by
            by_contra hne
            exact Set.disjoint_left.mp (g.cellSet_disjoint hne) hx (RealInterval.startPt_mem _)
          exact heq ▸ hk'
      rw [hiff_cov]
      constructor
      · rintro ⟨i, hiM, hki⟩
        have hxi := (hiff_exp i).mp hki
        exact mem_coveredArea.mpr ⟨σ i, hiM, (exposedPart_subset σ i) hxi⟩
      · intro hxM
        obtain ⟨K, hKM, hxK⟩ := mem_coveredArea.mp hxM
        let S : Finset (Fin ℐ.card) :=
          Finset.univ.filter fun i => (σ i : RealInterval) ∈ M ∧
            (g.cellInterval k).startPt ∈ (σ i : RealInterval).toSet
        have hSne : S.Nonempty := ⟨σ.symm ⟨K, hsub_M hKM⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hKM, by simpa using hxK⟩⟩
        let i0 := S.min' hSne
        have hi0 := Finset.mem_filter.mp (Finset.min'_mem S hSne)
        refine ⟨i0, hi0.2.1, (hiff_exp i0).mpr ?_⟩
        rw [exposedPart_eq]
        refine ⟨hi0.2.2, ?_⟩
        intro hcov_bef
        obtain ⟨I, hI_bef, hxI⟩ := mem_coveredArea.mp hcov_bef
        obtain ⟨i1, hi1_lt, rfl⟩ := (mem_beforeSet σ i0).mp hI_bef
        have hi0_lt_j : i0 < j := by
          obtain ⟨i0', hi0'_lt, hi0'_eq⟩ := (mem_beforeSet σ j).mp (hM_sub hi0.2.1)
          have : i0' = i0 := σ.injective (Subtype.ext hi0'_eq)
          exact this ▸ hi0'_lt
        have hi1_bef_j : (σ i1 : RealInterval) ∈ beforeSet σ j :=
          (mem_beforeSet σ j).mpr ⟨i1, lt_trans hi1_lt hi0_lt_j, rfl⟩
        have hi1_M : (σ i1 : RealInterval) ∈ M := by
          by_contra hnotM
          have hxD : (g.cellInterval k).startPt ∈ D.toSet :=
            (Finset.mem_filter.mp hi0.2.1).2 hi0.2.2
          exact Set.disjoint_left.mp hD_disj_rest hxD
            (mem_coveredArea.mpr ⟨σ i1, Finset.mem_sdiff.mpr ⟨hi1_bef_j, hnotM⟩, hxI⟩)
        have hi1_S : i1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1_M, hxI⟩
        have hle := Finset.min'_le S i1 hi1_S
        exact not_lt.mpr hle hi1_lt
    have hdisj_j_mask : Disjoint (maskOf j) (coveredMask ℐ M) := by
      rw [Finset.disjoint_left]
      intro k hkj hkM
      have hx1 : (g.cellInterval k).startPt ∈ exposedPart σ j := by
        rw [← hmaskOf j]; exact g.mem_setOfMask.mpr ⟨k, hkj, RealInterval.startPt_mem _⟩
      have hx2 : (g.cellInterval k).startPt ∈ D.toSet := by
        rw [hD_mask_eq]; exact g.mem_setOfMask.mpr ⟨k, hkM, RealInterval.startPt_mem _⟩
      exact Set.disjoint_left.mp hdisj_j_D hx1 hx2
    rw [← hmaskOf j, hD_mask_eq,
      g.intervalSetLength_setOfMask_union_disjoint hdisj_j_mask, ← hbiU]
    simp only [g.intervalSetLength_setOfMask, EndpointGrid.maskLength_eq]
    rw [Finset.sum_biUnion (fun a ha b hb hab =>
        hdisj_M a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hmaskOf i, g.intervalSetLength_setOfMask, EndpointGrid.maskLength_eq]
  -- Now compare `seqCost f σ'` with `seqCost f σ` and `nonEmptyCnt σ'` with `nonEmptyCnt σ`!
  let idxM : Finset (Fin ℐ.card) :=
    Finset.univ.filter (fun i : Fin ℐ.card => (σ i : RealInterval) ∈ M)
  have hj_not_M : j ∉ idxM := by
    simp only [idxM, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hM_j
    obtain ⟨i, hij, heq⟩ := (mem_beforeSet σ j).mp (hM_sub hM_j)
    exact ne_of_lt hij (σ.injective (Subtype.ext heq))
  have hM_card : idxM.card = M.card := by
    refine Finset.card_bij (fun i _ => (σ i : RealInterval)) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a _ b _ heq; exact σ.injective (Subtype.ext heq)
    · intro I hI
      have hI_ℐ := beforeSet_subset σ j (hM_sub hI)
      exact ⟨σ.symm ⟨I, hI_ℐ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hI⟩, by simp⟩
  -- For every `i ∉ insert j idxM`, `σ'` gives the exact same exposed part at `σ'.symm (σ i)`!
  have hsame_other : ∀ i : Fin ℐ.card, i ∉ insert j idxM →
      exposedPart σ' (σ'.symm (σ i)) = exposedPart σ i := by
    intro i hi_not
    have hij_ne : i ≠ j := fun h => hi_not (h ▸ Finset.mem_insert_self _ _)
    have hi_notM : (σ i : RealInterval) ∉ M := fun h =>
      hi_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · obtain ⟨i', hi'_eq, hi'_bef⟩ := hBefNotM i hlt hi_notM
      have hsymm : σ'.symm (σ i) = i' := by rw [← hi'_eq, Equiv.symm_apply_apply]
      rw [hsymm, exposedPart_eq, exposedPart_eq, hi'_eq, hi'_bef]
      have hI_disj_D : Disjoint (σ i : RealInterval).toSet D.toSet := by
        have hI_bef : (σ i : RealInterval) ∈ beforeSet σ j := (mem_beforeSet σ j).mpr ⟨i, hlt, rfl⟩
        have hI_sdiff : (σ i : RealInterval) ∈ beforeSet σ j \ M :=
          Finset.mem_sdiff.mpr ⟨hI_bef, hi_notM⟩
        exact Set.disjoint_left.mpr fun x hxI hxD =>
          Set.disjoint_left.mp hD_disj_rest hxD (mem_coveredArea.mpr ⟨_, hI_sdiff, hxI⟩)
      ext x
      simp only [Set.mem_sdiff]
      constructor
      · rintro ⟨hxI, hnot⟩
        refine ⟨hxI, fun hcov => ?_⟩
        obtain ⟨K, hK_bef, hxK⟩ := mem_coveredArea.mp hcov
        by_cases hKM : K ∈ M
        · exact Set.disjoint_left.mp hI_disj_D hxI ((Finset.mem_filter.mp hKM).2 hxK)
        · exact hnot (mem_coveredArea.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hK_bef, hKM⟩, hxK⟩)
      · rintro ⟨hxI, hnot⟩
        exact ⟨hxI, fun hcov => hnot (coveredArea_mono Finset.sdiff_subset hcov)⟩
    · obtain ⟨i', hi'_eq, hi'_bef⟩ := hAfter i hgt
      have hsymm : σ'.symm (σ i) = i' := by rw [← hi'_eq, Equiv.symm_apply_apply]
      rw [hsymm, exposedPart_eq, exposedPart_eq, hi'_eq, hi'_bef]
  have hempty_M : ∀ i ∈ idxM, exposedPart σ' (σ'.symm (σ i)) = ∅ := by
    intro i hi
    have hiM : (σ i : RealInterval) ∈ M := (Finset.mem_filter.mp hi).2
    have hij : i < j := by
      obtain ⟨i1, h1, heq⟩ := (mem_beforeSet σ j).mp (hM_sub hiM)
      have : i1 = i := σ.injective (Subtype.ext heq)
      exact this ▸ h1
    obtain ⟨i', hi'_eq, hj_bef⟩ := hBefM i hij hiM
    have hsymm : σ'.symm (σ i) = i' := by rw [← hi'_eq, Equiv.symm_apply_apply]
    rw [hsymm, exposedPart_eq, hi'_eq, Set.sdiff_eq_empty]
    intro x hx
    exact mem_coveredArea.mpr ⟨σ j, hj_bef, hD_sub_j ((Finset.mem_filter.mp hiM).2 hx)⟩
  have hj_symm : σ'.symm (σ j) = j' := by rw [← hj'_eq, Equiv.symm_apply_apply]
  -- Compare costs via bijection `i ↦ σ'.symm (σ i)`
  have hcost_le : seqCost f σ' ≤ seqCost f σ := by
    have hreidx : seqCost f σ' =
        ∑ i : Fin ℐ.card, f (intervalSetLength (exposedPart σ' (σ'.symm (σ i)))) := by
      rw [seqCost_eq]
      refine Finset.sum_bij (fun k _ => σ.symm (σ' k)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => σ'.injective (σ.symm.injective h))
        (fun i _ => ⟨σ'.symm (σ i), Finset.mem_univ _, by simp⟩) (fun k _ => by simp)
    rw [hreidx, seqCost_eq]
    let S := insert j idxM
    rw [← Finset.sum_sdiff (Finset.subset_univ S),
      ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hrest_eq : ∑ i ∈ Finset.univ \ S, f (intervalSetLength (exposedPart σ' (σ'.symm (σ i)))) =
        ∑ i ∈ Finset.univ \ S, f (intervalSetLength (exposedPart σ i)) :=
      Finset.sum_congr rfl fun i hi => by rw [hsame_other i (Finset.mem_sdiff.mp hi).2]
    rw [hrest_eq]
    refine add_le_add_right ?_ _
    rw [Finset.sum_insert hj_not_M, Finset.sum_insert hj_not_M, hj_symm, hexp_j', hlen_union]
    have hM_zero : ∑ i ∈ idxM, f (intervalSetLength (exposedPart σ' (σ'.symm (σ i)))) =
        (idxM.card : ℝ) * f 0 := by
      calc ∑ i ∈ idxM, f (intervalSetLength (exposedPart σ' (σ'.symm (σ i))))
          = ∑ _i ∈ idxM, f 0 := Finset.sum_congr rfl fun i hi => by
              rw [hempty_M i hi, intervalSetLength_empty]
        _ = (idxM.card : ℝ) * f 0 := by simp
    rw [hM_zero]
    have hsub_apply := hf.sum_le idxM
      (fun i => intervalSetLength (exposedPart σ i))
      (fun i _ => intervalSetLength_nonneg _)
      (intervalSetLength (exposedPart σ j))
      (intervalSetLength_nonneg _)
    linarith
  have hσ'_opt : IsOptimalOrdering f σ' := by
    rw [isOptimalOrdering_iff_eq_optCost] at hσ_opt ⊢
    exact le_antisymm (hσ_opt ▸ hcost_le) (optCost_le f σ')
  -- Now show `nonEmptyCnt σ' < nonEmptyCnt σ`!
  have hcnt_lt : nonEmptyCnt σ' < nonEmptyCnt σ := by
    have hreidx_cnt : nonEmptyCnt σ' =
        (Finset.univ.filter fun i : Fin ℐ.card =>
          (exposedPart σ' (σ'.symm (σ i))).Nonempty).card := by
      refine Finset.card_bij (fun k _ => σ.symm (σ' k)) ?_ ?_ ?_
      · intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa using (Finset.mem_filter.mp hk).2
      · intro a _ b _ h; exact σ'.injective (σ.symm.injective h)
      · intro i hi
        exact ⟨σ'.symm (σ i),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by simp⟩
    rw [hreidx_cnt]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro i hi
      have hne' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hi_S : i ∈ insert j idxM
      · rcases Finset.mem_insert.mp hi_S with rfl | hi_M
        · exact hj_ne
        · rw [hempty_M i hi_M] at hne'; exact absurd hne' Set.not_nonempty_empty
      · rwa [hsame_other i hi_S] at hne'
    · -- Find the earliest `i0 ∈ idxM`; it is nonempty in `σ` and empty in `σ'`!
      have hidxM_ne : idxM.Nonempty := by
        obtain ⟨K, hKM⟩ := hM_ne
        exact ⟨σ.symm ⟨K, beforeSet_subset σ j (hM_sub hKM)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hKM⟩⟩
      let i0 := idxM.min' hidxM_ne
      have hi0_in : i0 ∈ idxM := Finset.min'_mem idxM hidxM_ne
      have hi0_M : (σ i0 : RealInterval) ∈ M := (Finset.mem_filter.mp hi0_in).2
      have hi0_ne_σ : (exposedPart σ i0).Nonempty := by
        refine ⟨(σ i0 : RealInterval).startPt, ?_⟩
        rw [exposedPart_eq]
        refine ⟨RealInterval.startPt_mem _, fun hcov => ?_⟩
        obtain ⟨K, hK_bef, hxK⟩ := mem_coveredArea.mp hcov
        obtain ⟨i1, hi1_lt, rfl⟩ := (mem_beforeSet σ i0).mp hK_bef
        have hi0_lt_j : i0 < j := by
          obtain ⟨i0', h1, heq⟩ := (mem_beforeSet σ j).mp (hM_sub hi0_M)
          exact (σ.injective (Subtype.ext heq)) ▸ h1
        have hi1_bef_j : (σ i1 : RealInterval) ∈ beforeSet σ j :=
          (mem_beforeSet σ j).mpr ⟨i1, lt_trans hi1_lt hi0_lt_j, rfl⟩
        by_cases hi1_M : (σ i1 : RealInterval) ∈ M
        · have hle := Finset.min'_le idxM i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1_M⟩)
          exact not_lt.mpr hle hi1_lt
        · have hxD : (σ i0 : RealInterval).startPt ∈ D.toSet :=
            (Finset.mem_filter.mp hi0_M).2 (RealInterval.startPt_mem _)
          exact Set.disjoint_left.mp hD_disj_rest hxD
            (mem_coveredArea.mpr ⟨σ i1, Finset.mem_sdiff.mpr ⟨hi1_bef_j, hi1_M⟩, hxK⟩)
      intro heq
      have hmem1 : i0 ∈ Finset.univ.filter
          (fun i : Fin ℐ.card => (exposedPart σ i).Nonempty) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_ne_σ⟩
      rw [← heq, Finset.mem_filter] at hmem1
      rw [hempty_M i0 hi0_in] at hmem1
      exact Set.not_nonempty_empty hmem1.2
  have hle_min := hσ_min σ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'_opt⟩)
  omega


end Papers.arxiv_2604_24237
