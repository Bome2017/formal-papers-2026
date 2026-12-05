module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.Defs

/-!
# Odd Length of Short Longest Antipaths

This module formalizes the parity lemma of Klimošová and Stein cited in Gao–Lo
(`arXiv:2607.24738v1`): in any finite oriented digraph `D` with minimum pseudo-semidegree at least
`k ≥ 1`, if a longest antipath in `D` has length `m < 2 * k - 1`, then `m` is odd. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_24738.IsMaxAntipathLength.odd_of_lt_two_mul_sub_one`: if `D` is a finite
  oriented digraph with `1 ≤ k`, `k ≤ D.minPseudoSemidegree`, `IsMaxAntipathLength D m`, and
  `m < 2 * k - 1`, then `Odd m`.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 2, Lemma 2.1 (, lines 230–234, Klimošová–Stein [KS2023]):
    `IsMaxAntipathLength.odd_of_lt_two_mul_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

section OddLongestAntipath

private lemma disjoint_take_drop_reverse {V : Type*} {L : List V} (hL : L.Nodup) {a b : ℕ}
    (hab : a ≤ b) : List.Disjoint (L.take a) (L.drop b).reverse := fun _ hxa hxb ↦ by
  have hnodup : (L.take b ++ L.drop b).Nodup := by simpa [List.take_append_drop] using hL
  exact List.disjoint_iff_ne.mpr (List.nodup_append.mp hnodup).2.2
    ((List.take_sublist_take_left hab).mem hxa) (List.mem_reverse.mp hxb)

private lemma getElem_notMem_take {V : Type*} {L : List V} (hL : L.Nodup) {a i : ℕ}
    (hai : a ≤ i) (hi : i < L.length) : L[i] ∉ L.take a := fun hmem ↦ by
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_take] at hj; rw [List.getElem_take] at hEq
  have := hL.getElem_inj_iff.mp hEq; omega

private lemma getElem_notMem_drop {V : Type*} {L : List V} (hL : L.Nodup) {i b : ℕ}
    (hib : i < b) (hi : i < L.length) : L[i] ∉ L.drop b := fun hmem ↦ by
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_drop] at hj; rw [List.getElem_drop] at hEq
  have := hL.getElem_inj_iff.mp hEq; omega

private lemma exists_notMem_adj_or_adj_rev {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {S : Finset V} {v : V} {k : ℕ} (hk : 1 ≤ k) (hv : v ∈ S)
    (hout : k ≤ D.outDegree v) (hin : k ≤ D.inDegree v) (hcard : #S ≤ 2 * k) :
    ∃ w ∉ S, D.Adj v w ∨ D.Adj w v := by
  classical
  by_contra hnone
  push Not at hnone
  let Aout : Finset V := Finset.univ.filter fun w ↦ D.Adj v w
  let Ain : Finset V := Finset.univ.filter fun w ↦ D.Adj w v
  have hdisj : Disjoint Aout Ain := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hD h1 h2
  have hsub : Aout ∪ Ain ⊆ S.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    rcases Finset.mem_union.mp hw with h | h
    · have hadj : D.Adj v w := (Finset.mem_filter.mp h).2
      refine ⟨(hD.isLoopless.ne_of_adj hadj).symm, ?_⟩
      by_contra hwS; exact (hnone w hwS).1 hadj
    · have hadj : D.Adj w v := (Finset.mem_filter.mp h).2
      refine ⟨hD.isLoopless.ne_of_adj hadj, ?_⟩
      by_contra hwS; exact (hnone w hwS).2 hadj
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv,
    ← D.outDegree_eq_card_filter v, ← D.inDegree_eq_card_filter v] at hle
  omega

private lemma antipath_true_adj_step {V : Type*} {D : Digraph V} {n : ℕ}
    (f : (antipath true n).Copy D) {i : ℕ} (hi : i + 1 ≤ n) :
    if i % 2 = 0 then D.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)
    else D.Adj (f ⟨i + 1, by omega⟩) (f ⟨i, by omega⟩) := by
  by_cases hp : i % 2 = 0
  · simp only [hp, ↓reduceIte]
    exact f.map_adj ((antipath_adj true n ⟨i, by omega⟩ ⟨i + 1, by omega⟩).mpr
      (.inl ⟨rfl, Nat.lt_of_succ_le hi, by simp [hp]⟩))
  · simp only [hp, ↓reduceIte]
    exact f.map_adj ((antipath_adj true n ⟨i + 1, by omega⟩ ⟨i, by omega⟩).mpr
      (.inr ⟨rfl, Nat.lt_of_succ_le hi, by simp [hp]⟩))

private lemma getElem_toAlternatingList {V : Type*} {D : Digraph V} {n : ℕ} {b : Bool}
    (f : (antipath b n).Copy D) {i : ℕ} (hi : i < f.toAlternatingList.length) :
    f.toAlternatingList[i] = f ⟨i, by simpa [Copy.toAlternatingList_def] using hi⟩ := by
  simp only [Copy.toAlternatingList_def, List.getElem_ofFn]

private lemma mem_toAlternatingList_iff {V : Type*} {D : Digraph V} {n : ℕ} {b : Bool}
    (f : (antipath b n).Copy D) {z : V} :
    z ∈ f.toAlternatingList ↔ ∃ i, f i = z := by
  simp only [Copy.toAlternatingList_def, List.mem_ofFn]

private lemma notMem_take_of_forall_ne {V : Type*} {D : Digraph V} {n : ℕ} {b : Bool}
    (f : (antipath b n).Copy D) {w : V} (hw : ∀ j, f j ≠ w) (a : ℕ) :
    w ∉ f.toAlternatingList.take a := fun h ↦
  let ⟨j, hj⟩ := (mem_toAlternatingList_iff f).mp (List.mem_of_mem_take h); hw j hj

private lemma notMem_drop_rev_of_forall_ne {V : Type*} {D : Digraph V} {n : ℕ} {b : Bool}
    (f : (antipath b n).Copy D) {w : V} (hw : ∀ j, f j ≠ w) (c : ℕ) :
    w ∉ (f.toAlternatingList.drop c).reverse := fun h ↦
  let ⟨j, hj⟩ := (mem_toAlternatingList_iff f).mp
    (List.mem_of_mem_drop (List.mem_reverse.mp h)); hw j hj

private lemma antipath_copy_notMem_adj {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hk : 1 ≤ k) (hkl : ℓ + 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (f : (antipath true (2 * ℓ)).Copy D) {i a b : Fin (2 * ℓ + 1)}
    (ha : D.Adj (f i) (f a)) (hb : D.Adj (f b) (f i)) :
    ∃ w, (∀ j, f j ≠ w) ∧ (D.Adj (f i) w ∨ D.Adj w (f i)) := by
  classical
  let S : Finset V := Finset.univ.image f
  have hcardS : #S ≤ 2 * k := by
    have hle : #S ≤ Fintype.card (Fin (2 * ℓ + 1)) := Finset.card_image_le.trans_eq (by simp)
    rw [Fintype.card_fin] at hle; omega
  obtain ⟨w, hwS, hw⟩ := exists_notMem_adj_or_adj_rev hD hk
    (Finset.mem_image_of_mem f (Finset.mem_univ i))
    (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo ha)
    (le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo hb) hcardS
  exact ⟨w, fun j hj ↦ hwS (hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)), hw⟩

private lemma antipath_copy_outNeighbor_mem {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (hD : D.IsOriented) (hmax : IsMaxAntipathLength D (2 * ℓ))
    (f : (antipath true (2 * ℓ)).Copy D) :
    (∀ x, D.Adj (f 0) x → ∃ p : Fin (2 * ℓ), f p.succ = x) ∧
    (∀ y, D.Adj (f (Fin.last (2 * ℓ))) y → ∃ p : Fin (2 * ℓ), f p.castSucc = y) := by
  have hL := f.isAlternatingList_toAlternatingList
  have hlen : f.toAlternatingList.length = 2 * ℓ + 1 := by simp [Copy.toAlternatingList_def]
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxL : x ∈ f.toAlternatingList := by
      by_contra hxn
      have hhead : f.toAlternatingList.head hL.ne_nil = f 0 := by
        rw [List.head_eq_getElem, getElem_toAlternatingList]; rfl
      exact hmax.not_containsAntipath_succ (by
        simpa [hlen] using
          (hL.cons (b := false) hxn (by simpa [hhead] using hx)).containsAntipath)
    obtain ⟨i, rfl⟩ := (mem_toAlternatingList_iff f).mp hxL
    have hi : 0 < i.val := Fin.pos_of_ne_zero fun h ↦
      hD.isLoopless.not_adj_self (f 0) (h ▸ hx)
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    congr 1; apply Fin.ext; simp; omega
  · have hyL : y ∈ f.toAlternatingList := by
      by_contra hyn
      have hlast : f.toAlternatingList.getLast hL.ne_nil = f (Fin.last (2 * ℓ)) := by
        rw [List.getLast_eq_getElem, getElem_toAlternatingList]
        congr 1; apply Fin.ext; simp [hlen]
      have hpar : (f.toAlternatingList.length - 1) % 2 = 0 := by omega
      exact hmax.not_containsAntipath_succ (by
        simpa [hlen] using
          (isAlternatingList_append_singleton hL hyn
            (by simpa [hpar, hlast] using hy)).containsAntipath)
    obtain ⟨i, rfl⟩ := (mem_toAlternatingList_iff f).mp hyL
    have hneL : i ≠ Fin.last (2 * ℓ) := fun h ↦
      hD.isLoopless.not_adj_self (f (Fin.last (2 * ℓ))) (h ▸ hy)
    exact ⟨⟨i.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hneL (Fin.ext h))⟩, rfl⟩

private lemma antipath_copy_exists_crossing {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hℓ : 1 ≤ ℓ) (hkl : ℓ + 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ)) (f : (antipath true (2 * ℓ)).Copy D) :
    ∃ p : Fin (2 * ℓ), 1 ≤ p.val ∧
      D.Adj (f 0) (f p.succ) ∧ D.Adj (f (Fin.last (2 * ℓ))) (f p.castSucc) := by
  classical
  have h01 : D.Adj (f 0) (f ⟨1, by omega⟩) := by
    simpa using antipath_true_adj_step f (i := 0) (by omega)
  have hlast : D.Adj (f (Fin.last (2 * ℓ))) (f ⟨2 * ℓ - 1, by omega⟩) := by
    have hstep := antipath_true_adj_step f (i := 2 * ℓ - 1) (by omega)
    have hp : (2 * ℓ - 1) % 2 ≠ 0 := by omega
    simp only [hp, ↓reduceIte] at hstep
    convert hstep using 2; ext; simp; omega
  obtain ⟨hmem0, hmemL⟩ := antipath_copy_outNeighbor_mem hD hmax f
  let A₁ : Finset (Fin (2 * ℓ)) := Finset.univ.filter fun p ↦ D.Adj (f 0) (f p.succ)
  let A₂ : Finset (Fin (2 * ℓ)) :=
    Finset.univ.filter fun p ↦ D.Adj (f (Fin.last (2 * ℓ))) (f p.castSucc)
  have hA₁ : k ≤ #A₁ := (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo h01).trans (by
    rw [outDegree_eq_card_filter]
    refine Finset.card_le_card_of_surjOn (fun p : Fin (2 * ℓ) ↦ f p.succ) fun x hx ↦ ?_
    obtain ⟨p, hp⟩ := hmem0 x (Finset.mem_filter.mp hx).2
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp ▸ (Finset.mem_filter.mp hx).2⟩, hp⟩)
  have hA₂ : k ≤ #A₂ := (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo hlast).trans (by
    rw [outDegree_eq_card_filter]
    refine Finset.card_le_card_of_surjOn (fun p : Fin (2 * ℓ) ↦ f p.castSucc) fun y hy ↦ ?_
    obtain ⟨p, hp⟩ := hmemL y (Finset.mem_filter.mp hy).2
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp ▸ (Finset.mem_filter.mp hy).2⟩, hp⟩)
  have hunion : #(A₁ ∪ A₂) ≤ 2 * ℓ :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * ℓ))
  have hinter_card : 2 ≤ #(A₁ ∩ A₂) := by
    have hcard := Finset.card_inter_add_card_union A₁ A₂; omega
  have : NeZero (2 * ℓ) := ⟨by omega⟩
  have herase_ne : ((A₁ ∩ A₂).erase 0).Nonempty := Finset.card_pos.mp (by
    have hle := Finset.pred_card_le_card_erase (s := A₁ ∩ A₂) (a := 0); omega)
  obtain ⟨p, hp⟩ := herase_ne
  rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hp
  exact ⟨p, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hp.1), hp.2.1.2, hp.2.2.2⟩

private lemma antipath_copy_take {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ)).Copy D) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * ℓ + 1) :
    D.IsAlternatingList true (f.toAlternatingList.take a) ∧
      (f.toAlternatingList.take a).length = a ∧
      (∀ hne, (f.toAlternatingList.take a).head hne = f 0) ∧
      (∀ hne, (f.toAlternatingList.take a).getLast hne = f ⟨a - 1, by omega⟩) := by
  have hL := f.isAlternatingList_toAlternatingList
  have hlen : f.toAlternatingList.length = 2 * ℓ + 1 := by simp [Copy.toAlternatingList_def]
  have htlen : (f.toAlternatingList.take a).length = a := by rw [List.length_take, hlen]; omega
  refine ⟨hL.take ha1, htlen, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [List.head_eq_getElem, List.getElem_take, getElem_toAlternatingList]; rfl
  · rw [List.getLast_eq_getElem, List.getElem_take, getElem_toAlternatingList]
    congr 1; apply Fin.ext; simp [htlen]

private lemma antipath_copy_drop_reverse {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ)).Copy D) {b : ℕ} (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList true (f.toAlternatingList.drop b).reverse ∧
      (f.toAlternatingList.drop b).reverse.length = 2 * ℓ + 1 - b ∧
      (∀ hne, (f.toAlternatingList.drop b).reverse.head hne = f (Fin.last (2 * ℓ))) ∧
      (∀ hne, (f.toAlternatingList.drop b).reverse.getLast hne = f ⟨b, by omega⟩) := by
  have hL := f.isAlternatingList_toAlternatingList
  have hlen : f.toAlternatingList.length = 2 * ℓ + 1 := by simp [Copy.toAlternatingList_def]
  have hdlen : (f.toAlternatingList.drop b).length = 2 * ℓ + 1 - b := by
    rw [List.length_drop, hlen]
  have hrev_raw := isAlternatingList_reverseList (hL.drop (m := b) (by omega))
  rw [hdlen] at hrev_raw
  have hrev : D.IsAlternatingList true (f.toAlternatingList.drop b).reverse := by
    by_cases hb2 : b % 2 = 0
    · have hp : (2 * ℓ + 1 - b - 1) % 2 = 0 := by omega
      simpa [hb2, hp] using hrev_raw
    · have hp : (2 * ℓ + 1 - b - 1) % 2 ≠ 0 := by omega
      simpa [hb2, hp] using hrev_raw
  refine ⟨hrev, by simp [hdlen], fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_drop, getElem_toAlternatingList]
    congr 1; apply Fin.ext; simp [hdlen]; omega
  · rw [List.getLast_reverse, List.head_eq_getElem, List.getElem_drop, getElem_toAlternatingList]
    rfl

private lemma append_singleton_contra {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (hmax : IsMaxAntipathLength D (2 * ℓ)) {L₁ L₂ : List V} {w : V}
    (h₁ : D.IsAlternatingList true L₁) (h₂ : D.IsAlternatingList true L₂)
    (hdisj : List.Disjoint L₁ L₂) (hw₁ : w ∉ L₁) (hw₂ : w ∉ L₂)
    (heven : L₁.length % 2 = 0) (hlen : L₁.length + L₂.length = 2 * ℓ + 1)
    (hmid : D.Adj (L₂.head h₂.ne_nil) (L₁.getLast h₁.ne_nil))
    (hend : D.Adj (L₂.getLast h₂.ne_nil) w) : False := by
  have h1pos : 1 ≤ L₁.length := List.length_pos_iff.mpr h₁.ne_nil
  have hpar₁ : (L₁.length - 1) % 2 ≠ 0 := by omega
  have h₁₂ := isAlternatingList_append h₁ h₂ hdisj (by simp only [hpar₁, ↓reduceIte]; exact hmid)
    (by simp [heven])
  have hw₁₂ : w ∉ L₁ ++ L₂ := by
    rw [List.mem_append]; rintro (h | h); exacts [hw₁ h, hw₂ h]
  have h₁₂_len : (L₁ ++ L₂).length = 2 * ℓ + 1 := by rw [List.length_append, hlen]
  have hpar₁₂ : ((L₁ ++ L₂).length - 1) % 2 = 0 := by
    rw [h₁₂_len, Nat.add_sub_cancel]; exact Nat.mul_mod_right 2 ℓ
  have hfinal := isAlternatingList_append_singleton h₁₂ hw₁₂ (by
    simp only [hpar₁₂, ↓reduceIte, List.getLast_append_of_ne_nil _ h₂.ne_nil]; exact hend)
  have hlen_f : ((L₁ ++ L₂) ++ [w]).length - 1 = 2 * ℓ + 1 := by
    rw [List.length_append, h₁₂_len]; simp
  exact hmax.not_containsAntipath_succ (hlen_f ▸ hfinal.containsAntipath)

private lemma odd_crossing_contra {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hk : 1 ≤ k) (hkl : ℓ + 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ))
    (f : (antipath true (2 * ℓ)).Copy D) (p : Fin (2 * ℓ)) (hp1 : p.val % 2 = 1)
    (hadj0 : D.Adj (f 0) (f p.succ)) (hadjL : D.Adj (f (Fin.last (2 * ℓ))) (f p.castSucc)) :
    False := by
  have hadjp : D.Adj (f p.succ) (f p.castSucc) := by
    have hstep := antipath_true_adj_step f (i := p.val) p.isLt
    have hne : p.val % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hstep; exact hstep
  obtain ⟨w, hw, hw_adj⟩ := antipath_copy_notMem_adj hD hk hkl hpseudo f hadjp hadj0
  have hnodup := f.isAlternatingList_toAlternatingList.nodup
  have hlen : f.toAlternatingList.length = 2 * ℓ + 1 := by simp [Copy.toAlternatingList_def]
  obtain ⟨hL₁, hL₁_len, hL₁_head, hL₁_last⟩ := antipath_copy_take f (a := p.val + 1)
    (by omega) (by omega)
  have hlast_take : (f.toAlternatingList.take (p.val + 1)).getLast hL₁.ne_nil = f p.castSucc := by
    rw [hL₁_last]; rfl
  rcases hw_adj with hpw | hwp
  · obtain ⟨hL₂, hL₂_len, hL₂_head, hL₂_last⟩ := antipath_copy_drop_reverse f (b := p.val + 1)
      (by omega)
    exact append_singleton_contra hmax hL₁ hL₂
      (disjoint_take_drop_reverse hnodup le_rfl) (notMem_take_of_forall_ne f hw _)
      (notMem_drop_rev_of_forall_ne f hw _) (by rw [hL₁_len]; omega)
      (by rw [hL₁_len, hL₂_len]; omega) (by rw [hL₂_head, hlast_take]; exact hadjL)
      (by rw [hL₂_last]; exact hpw)
  · have hwp_pair : D.IsAlternatingList true [w, f p.succ] :=
      isAlternatingList_pair (fun h ↦ hw _ h.symm) hwp
    have hdisj_w : List.Disjoint [w, f p.succ] (f.toAlternatingList.take (p.val + 1)) := by
      intro z hz1 hz2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
      rcases hz1 with rfl | rfl
      · exact notMem_take_of_forall_ne f hw _ hz2
      · exact getElem_notMem_take hnodup le_rfl (by omega)
          ((show f.toAlternatingList[p.val + 1]'(by omega) = f p.succ by
            rw [getElem_toAlternatingList]; rfl) ▸ hz2)
    have hwL₁ := isAlternatingList_append hwp_pair hL₁ hdisj_w (by simpa [hL₁_head] using hadj0)
      (by simp)
    have hwL₁_len :
        ([w, f p.succ] ++ f.toAlternatingList.take (p.val + 1)).length = p.val + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; rw [hL₁_len]; omega
    by_cases hp_last : p.val + 1 = 2 * ℓ
    · exact hmax.not_containsAntipath_succ
        ((by omega : ([w, f p.succ] ++ f.toAlternatingList.take (p.val + 1)).length - 1 =
          2 * ℓ + 1) ▸ hwL₁.containsAntipath)
    · have hp_lt : p.val + 1 < 2 * ℓ := lt_of_le_of_ne p.isLt hp_last
      obtain ⟨hL₂, hL₂_len, hL₂_head, _⟩ := antipath_copy_drop_reverse f (b := p.val + 2)
        (by omega)
      have hdisj_all : List.Disjoint ([w, f p.succ] ++ f.toAlternatingList.take (p.val + 1))
          (f.toAlternatingList.drop (p.val + 2)).reverse := by
        intro z hz1 hz2; rcases List.mem_append.mp hz1 with hz_pair | hz_take
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_pair
          rcases hz_pair with rfl | rfl
          · exact notMem_drop_rev_of_forall_ne f hw _ hz2
          · exact getElem_notMem_drop hnodup (Nat.lt_succ_self _) (by omega)
              (List.mem_reverse.mp ((show f.toAlternatingList[p.val + 1]'(by omega) = f p.succ by
                rw [getElem_toAlternatingList]; rfl) ▸ hz2))
        · exact disjoint_take_drop_reverse hnodup (Nat.le_succ _) hz_take hz2
      have hpar_all : p.val % 2 ≠ 0 := by omega
      have hpar_all' : (p.val + 3) % 2 = 0 := by omega
      have hfinal := isAlternatingList_append hwL₁ hL₂ hdisj_all
        (by rw [hwL₁_len, List.getLast_append_of_ne_nil _ hL₁.ne_nil, hlast_take, hL₂_head]
            simpa [hpar_all] using hadjL)
        (by rw [hwL₁_len]; simp [hpar_all'])
      exact hmax.not_containsAntipath_succ ((by
        rw [List.length_append, hwL₁_len, hL₂_len]; omega :
        (([w, f p.succ] ++ f.toAlternatingList.take (p.val + 1)) ++
          (f.toAlternatingList.drop (p.val + 2)).reverse).length - 1 = 2 * ℓ + 1) ▸
        hfinal.containsAntipath)

private lemma even_crossing_contra {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hk : 1 ≤ k) (hkl : ℓ + 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ))
    (f : (antipath true (2 * ℓ)).Copy D) (p : Fin (2 * ℓ)) (hp1 : 1 ≤ p.val) (hp0 : p.val % 2 = 0)
    (hadj0 : D.Adj (f 0) (f p.succ)) (hadjL : D.Adj (f (Fin.last (2 * ℓ))) (f p.castSucc)) :
    False := by
  have hadjp : D.Adj (f p.castSucc) (f ⟨p.val - 1, by omega⟩) := by
    have hstep := antipath_true_adj_step f (i := p.val - 1) (by omega)
    have hne : (p.val - 1) % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hstep; convert hstep using 2; ext; simp; omega
  obtain ⟨u, hu, hu_adj⟩ := antipath_copy_notMem_adj hD hk hkl hpseudo f hadjp hadjL
  have hnodup := f.isAlternatingList_toAlternatingList.nodup
  have hlen : f.toAlternatingList.length = 2 * ℓ + 1 := by simp [Copy.toAlternatingList_def]
  obtain ⟨hR, hR_len_raw, hR_head, hR_last⟩ := antipath_copy_drop_reverse f (b := p.val + 1)
    (by omega)
  have hR_len : (f.toAlternatingList.drop (p.val + 1)).reverse.length = 2 * ℓ - p.val := by
    rw [hR_len_raw]; omega
  have hlast_R : (f.toAlternatingList.drop (p.val + 1)).reverse.getLast hR.ne_nil = f p.succ := by
    rw [hR_last]; rfl
  rcases hu_adj with hpu | hup
  · obtain ⟨hT, hT_len, hT_head, hT_last⟩ := antipath_copy_take f (a := p.val + 1)
      (by omega) (by omega)
    exact append_singleton_contra hmax hR hT
      (disjoint_take_drop_reverse hnodup le_rfl).symm (notMem_drop_rev_of_forall_ne f hu _)
      (notMem_take_of_forall_ne f hu _) (by rw [hR_len]; omega) (by rw [hR_len, hT_len]; omega)
      (by rw [hT_head, hlast_R]; exact hadj0) (by rw [hT_last]; exact hpu)
  · have hup_pair : D.IsAlternatingList true [u, f p.castSucc] :=
      isAlternatingList_pair (fun h ↦ hu _ h.symm) hup
    have hdisj_uR : List.Disjoint [u, f p.castSucc]
        (f.toAlternatingList.drop (p.val + 1)).reverse := by
      intro z hz1 hz2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
      rcases hz1 with rfl | rfl
      · exact notMem_drop_rev_of_forall_ne f hu _ hz2
      · exact getElem_notMem_drop hnodup (Nat.lt_succ_self _) (by omega)
          (List.mem_reverse.mp ((show f.toAlternatingList[p.val]'(by omega) = f p.castSucc by
            rw [getElem_toAlternatingList]; rfl) ▸ hz2))
    have huR := isAlternatingList_append hup_pair hR hdisj_uR (by simpa [hR_head] using hadjL)
      (by simp)
    obtain ⟨hT, hT_len, hT_head, _⟩ := antipath_copy_take f (a := p.val) (by omega) (by omega)
    have hdisj_all : List.Disjoint ([u, f p.castSucc] ++
        (f.toAlternatingList.drop (p.val + 1)).reverse) (f.toAlternatingList.take p.val) := by
      intro z hz1 hz2; rcases List.mem_append.mp hz1 with hz_pair | hz_R
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_pair
        rcases hz_pair with rfl | rfl
        · exact notMem_take_of_forall_ne f hu _ hz2
        · exact getElem_notMem_take hnodup le_rfl (by omega)
            ((show f.toAlternatingList[p.val]'(by omega) = f p.castSucc by
              rw [getElem_toAlternatingList]; rfl) ▸ hz2)
      · exact (disjoint_take_drop_reverse hnodup (Nat.le_succ _)).symm hz_R hz2
    have huR_len : ([u, f p.castSucc] ++
        (f.toAlternatingList.drop (p.val + 1)).reverse).length = 2 * ℓ - p.val + 2 := by
      simp [hR_len]
    have hpar_all : (2 * ℓ - p.val + 1) % 2 ≠ 0 := by omega
    have hpar_all' : (2 * ℓ - p.val + 2) % 2 = 0 := by omega
    have hfinal := isAlternatingList_append huR hT hdisj_all
      (by rw [huR_len, List.getLast_append_of_ne_nil _ hR.ne_nil, hlast_R, hT_head]
          simpa [hpar_all] using hadj0)
      (by rw [huR_len]; simp [hpar_all'])
    exact hmax.not_containsAntipath_succ ((by
      rw [List.length_append, huR_len, hT_len]; omega :
      (([u, f p.castSucc] ++ (f.toAlternatingList.drop (p.val + 1)).reverse) ++
        f.toAlternatingList.take p.val).length - 1 = 2 * ℓ + 1) ▸ hfinal.containsAntipath)

private lemma not_isMaxAntipathLength_two_mul_true {V : Type*} [Fintype V] {D : Digraph V}
    {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkl : ℓ + 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ))
    (f : (antipath true (2 * ℓ)).Copy D) : False := by
  obtain ⟨p, hp1, hadj0, hadjL⟩ :=
    antipath_copy_exists_crossing hD hℓ hkl hpseudo hmax f
  by_cases hpar : p.val % 2 = 1
  · exact odd_crossing_contra hD hk hkl hpseudo hmax f p hpar hadj0 hadjL
  · exact even_crossing_contra hD hk hkl hpseudo hmax f p hp1 (by omega) hadj0 hadjL

/-- In a finite oriented digraph with minimum pseudo-semidegree at least `k ≥ 1`, any maximum
antipath length strictly less than `2 * k - 1` must be odd. -/
theorem IsMaxAntipathLength.odd_of_lt_two_mul_sub_one {V : Type*} [Fintype V] {D : Digraph V}
    {k m : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D m) (hlt : m < 2 * k - 1) : Odd m := by
  have h1 : 1 ≤ m := hmax.le_of_containsAntipath
    (containsAntipath_one_of_one_le_minPseudoSemidegree hD (hk.trans hpseudo))
  by_contra hnot; rcases Nat.not_odd_iff_even.mp hnot with ⟨ℓ, hm⟩
  have hm2 : m = 2 * ℓ := by omega
  subst hm2; obtain ⟨b, ⟨f⟩⟩ := hmax.containsAntipath
  cases b
  · exact not_isMaxAntipathLength_two_mul_true (isOriented_reverse_iff.mpr hD) hk (by omega)
      (by omega) (by simpa using hpseudo) (isMaxAntipathLength_reverse_iff.mpr hmax)
      (by simpa using f.reverse)
  · exact not_isMaxAntipathLength_two_mul_true hD hk (by omega) (by omega) hpseudo hmax f

end OddLongestAntipath

end Papers.arxiv_2607_24738
