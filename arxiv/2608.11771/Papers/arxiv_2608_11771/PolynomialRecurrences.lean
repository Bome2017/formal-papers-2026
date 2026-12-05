module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.Defs
public import Papers.arxiv_2608_11771.Standardization

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial Recurrences for Jacobi and André I Permutations (`arXiv:2608.11771`)

Minimum-split bijections and polynomial recurrences for $D_n(t) = \text{jacobiAscPoly } n$,
$|\mathcal{A}^{\mathrm{I}}_n|$, and $J_{n,k}(t) = \text{jacobiLastAscPoly } n\, k$ in Section 5 of
Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan, *Bijective proofs of several conjectures on
Jacobi permutations* (`Jacobi-V0804.tex`, lines 2989–3059).

## Main declarations

- `card_jacobiPerms_eq_of_card_eq`, `card_andreIPerms_eq_of_card_eq`.
- `jacobiAscPoly_succ`: polynomial recurrence for $D_{n+1}(t)$.
- `card_andreIPermsN_succ`: quadratic recurrence for $|\mathcal{A}^{\mathrm{I}}_{n+1}|$.
- `jacobiLastAscPoly_one`, `jacobiLastAscPoly_succ_one`: identity $J_{n,1}(t) = D_{n-1}(t)$.
- `eq_jacobi_J_recurrence`: refined polynomial recurrence (`eq:jacobi-J-recurrence`) for
  $J_{n,k}(t)$.

## Source correspondence

Section 5 of `Jacobi-V0804.tex`:
- Lines 2990–3004: minimum-split recurrence for $D_{n+1}(t)$ (`jacobiAscPoly_succ`).
- Lines 3033–3042: boundary case $v = \epsilon$, $J_{n,1}(t) = D_{n-1}(t)$
  (`jacobiLastAscPoly_one`).
- Lines 3044–3058 (`eq:jacobi-J-recurrence`): refined recurrence for $J_{n,k}(t)$
  (`eq_jacobi_J_recurrence`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

open scoped Polynomial

section PolynomialRecurrences

private lemma sigma_prod_subtype_ext {T : Type} {P₁ P₂ : T → List ℕ → Prop}
    {u v : Σ t : T, { l // P₁ t l } × { l // P₂ t l }}
    (h0 : u.1 = v.1) (h1 : u.2.1.1 = v.2.1.1) (h2 : u.2.2.1 = v.2.2.1) : u = v := by
  rcases u with ⟨a, x₁, x₂⟩
  rcases v with ⟨b, y₁, y₂⟩
  dsimp only at h0 h1 h2
  subst h0
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext h1) (Subtype.ext h2)))

private lemma posRange_succ_erase_one (n : ℕ) :
    (posRange (n + 1)).erase 1 = Finset.Icc 2 (n + 1) := by
  ext x; simp [posRange_def]; omega

private lemma splitMin_snd_fst_eq_one {n : ℕ} {w : List ℕ}
    (hw_perm : IsPermOf (posRange (n + 1)) w) (hw : w ≠ []) :
    (splitMin w hw).2.1 = 1 := by
  apply le_antisymm
  · exact splitMin_le_of_mem hw ((hw_perm.mem_iff 1).mpr (mem_posRange_iff.mpr (by omega)))
  · exact (mem_posRange_iff.mp ((hw_perm.mem_iff _).mp (splitMin_min_mem w hw))).1

private lemma card_sdiff_Icc_two (n : ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 2 (n + 1)) :
    (Finset.Icc 2 (n + 1) \ A).card = n - A.card := by
  rw [Finset.card_sdiff_of_subset hA, Nat.card_Icc]; omega

private lemma insert_one_union_sdiff {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 2 (n + 1)) :
    insert 1 (A ∪ (Finset.Icc 2 (n + 1) \ A)) = posRange (n + 1) := by
  rw [Finset.union_sdiff_of_subset hA, ← posRange_succ_erase_one,
    Finset.insert_erase (mem_posRange_iff.mpr (by omega))]

private lemma notMem_one_of_subset_Icc_two {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 2 (n + 1)) : 1 ∉ A := fun h ↦ by
  have := (Finset.mem_Icc.mp (hA h)).1; omega

private lemma orderTransfer_eq_card_filter_lt_add_one {B : Finset ℕ} (m : ℕ)
    (hcard : B.card = (posRange m).card) {k : ℕ} (hk : k ∈ B) :
    orderTransfer B (posRange m) hcard k = (B.filter (· < k)).card + 1 := by
  let f := orderTransfer B (posRange m) hcard
  have hf_mem : f k ∈ posRange m := orderTransfer_mem hcard hk
  have hf_pos : 1 ≤ f k := (mem_posRange_iff.mp hf_mem).1
  have hf_le : f k ≤ m := (mem_posRange_iff.mp hf_mem).2
  have himg : (B.filter (· < k)).image f = (posRange m).filter (· < f k) := by
    ext z; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b, ⟨hb, hbk⟩, rfl⟩
      exact ⟨orderTransfer_mem hcard hb, orderTransfer_strictMono hcard b hb k hk hbk⟩
    · rintro ⟨hz, hzk⟩
      have hz_img : z ∈ B.image f := by rwa [orderTransfer_image hcard]
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz_img
      refine ⟨b, ⟨hb, ?_⟩, rfl⟩
      rcases lt_trichotomy b k with h | rfl | h
      · exact h
      · exact absurd hzk (lt_irrefl _)
      · exact absurd hzk (not_lt_of_gt (orderTransfer_strictMono hcard k hk b hb h))
  have hcard_eq : (B.filter (· < k)).card = ((posRange m).filter (· < f k)).card := by
    rw [← himg]
    exact (Finset.card_image_of_injOn fun a ha b hb hab ↦ by
      have haB := (Finset.mem_filter.mp ha).1
      have hbB := (Finset.mem_filter.mp hb).1
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (ne_of_lt (orderTransfer_strictMono hcard a haB b hbB h))
      · rfl
      · exact absurd hab.symm (ne_of_lt (orderTransfer_strictMono hcard b hbB a haB h))).symm
  have hfilter : (posRange m).filter (· < f k) = Finset.Icc 1 (f k - 1) := by
    ext z; simp only [Finset.mem_filter, mem_posRange_iff, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, by omega⟩⟩
  rw [hcard_eq, hfilter, Nat.card_Icc]
  have hfeq : orderTransfer B (posRange m) hcard k = f k := rfl
  rw [hfeq]; omega

private def jacobiTransferEquiv {S T : Finset ℕ} (hcard : S.card = T.card) :
    { w : List ℕ // w ∈ jacobiPerms S } ≃ { w : List ℕ // w ∈ jacobiPerms T } where
  toFun := fun w ↦
    have hw := mem_jacobiPerms_iff.mp w.2
    ⟨w.1.map (orderTransfer S T hcard), mem_jacobiPerms_iff.mpr
      ⟨by simpa only [orderTransfer_image hcard] using
          isPermOf_map_image (orderTransfer_strictMono hcard) hw.1,
        (isJacobiPerm_map_iff (orderTransfer_strictMono hcard)
          (fun x hx ↦ (hw.1.mem_iff x).mp hx)).mpr hw.2⟩⟩
  invFun := fun w ↦
    have hw := mem_jacobiPerms_iff.mp w.2
    ⟨w.1.map (orderTransfer T S hcard.symm), mem_jacobiPerms_iff.mpr
      ⟨by simpa only [orderTransfer_image hcard.symm] using
          isPermOf_map_image (orderTransfer_strictMono hcard.symm) hw.1,
        (isJacobiPerm_map_iff (orderTransfer_strictMono hcard.symm)
          (fun y hy ↦ (hw.1.mem_iff y).mp hy)).mpr hw.2⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    have hw := mem_jacobiPerms_iff.mp w.2
    dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    exact orderTransfer_symm_apply hcard ((hw.1.mem_iff x).mp hx)
  right_inv := fun w ↦ Subtype.ext <| by
    have hw := mem_jacobiPerms_iff.mp w.2
    dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id _)
    exact orderTransfer_symm_apply hcard.symm ((hw.1.mem_iff y).mp hy)

private def jacobiSubsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 2 (n + 1)).powerset.filter fun A ↦ Even (n - A.card)

private def jacobiSplitEquiv (n : ℕ) :
    { w : List ℕ // w ∈ jacobiPermsN (n + 1) } ≃
      Σ A : { A : Finset ℕ // A ∈ jacobiSubsets n },
        { α : List ℕ // α ∈ jacobiPerms A.1 } ×
          { β : List ℕ // β ∈ jacobiPerms (Finset.Icc 2 (n + 1) \ A.1) } where
  toFun := fun w ↦
    have hw_mem := mem_jacobiPermsN_iff.mp w.2
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    let p := splitMin w.1 hw
    have hm : p.2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
    have hp_union : p.1.toFinset ∪ p.2.2.toFinset = Finset.Icc 2 (n + 1) := by
      rw [hw_mem.1.splitMin_toFinset_union hw, hm, posRange_succ_erase_one]
    have hp_disj := hw_mem.1.splitMin_disjoint hw
    have hA_sub : p.1.toFinset ⊆ Finset.Icc 2 (n + 1) := by
      rw [← hp_union]; exact Finset.subset_union_left
    have hB_eq : p.2.2.toFinset = Finset.Icc 2 (n + 1) \ p.1.toFinset := by
      rw [← hp_union]; exact (Finset.union_sdiff_cancel_left hp_disj).symm
    have hp_j := (isJacobiPerm_ne_nil_iff hw).mp hw_mem.2
    have hlenB : p.2.2.length = n - p.1.toFinset.card := by
      rw [(hw_mem.1.splitMin_right hw).length_eq, hB_eq, card_sdiff_Icc_two n hA_sub]
    have hA_mem : p.1.toFinset ∈ jacobiSubsets n := by
      simp only [jacobiSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hA_sub, hlenB ▸ hp_j.2.2.2⟩
    ⟨⟨p.1.toFinset, hA_mem⟩,
      ⟨p.1, mem_jacobiPerms_iff.mpr ⟨hw_mem.1.splitMin_left hw, hp_j.2.1⟩⟩,
      ⟨p.2.2, mem_jacobiPerms_iff.mpr ⟨by rw [← hB_eq]; exact hw_mem.1.splitMin_right hw,
        hp_j.2.2.1⟩⟩⟩
  invFun := fun ⟨A, α, β⟩ ↦
    have hA_mem := Finset.mem_filter.mp A.2
    have hA_sub : A.1 ⊆ Finset.Icc 2 (n + 1) := Finset.mem_powerset.mp hA_mem.1
    have hα_mem := mem_jacobiPerms_iff.mp α.2
    have hβ_mem := mem_jacobiPerms_iff.mp β.2
    have hdisj : Disjoint A.1 (Finset.Icc 2 (n + 1) \ A.1) := disjoint_sdiff_self_right
    have hmA : 1 ∉ A.1 := notMem_one_of_subset_Icc_two hA_sub
    have hmB : 1 ∉ Finset.Icc 2 (n + 1) \ A.1 := fun h ↦
      notMem_one_of_subset_Icc_two Finset.sdiff_subset h
    have hw_perm : IsPermOf (posRange (n + 1)) (α.1 ++ [1] ++ β.1) := by
      simpa only [insert_one_union_sdiff hA_sub] using
        isPermOf_append_singleton_append hα_mem.1 hβ_mem.1 hdisj hmA hmB
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦
      (Finset.mem_Icc.mp (hA_sub ((hα_mem.1.mem_iff a).mp ha))).1
    have hβ_gt : ∀ b ∈ β.1, 1 < b := fun b hb ↦
      (Finset.mem_Icc.mp (Finset.sdiff_subset ((hβ_mem.1.mem_iff b).mp hb))).1
    have hβ_even : Even β.1.length := by
      rw [hβ_mem.1.length_eq, card_sdiff_Icc_two n hA_sub]; exact hA_mem.2
    have hw_j : IsJacobiPerm (α.1 ++ [1] ++ β.1) :=
      (isJacobiPerm_split_iff (by simp) hw_perm.1 rfl hα_gt hβ_gt).mpr
        ⟨hα_mem.2, hβ_mem.2, hβ_even⟩
    ⟨α.1 ++ [1] ++ β.1, mem_jacobiPermsN_iff.mpr ⟨hw_perm, hw_j⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    have hw_mem := mem_jacobiPermsN_iff.mp w.2
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    have hm : (splitMin w.1 hw).2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
    change (splitMin w.1 hw).1 ++ [1] ++ (splitMin w.1 hw).2.2 = w.1
    have happ := splitMin_append w.1 hw
    rwa [hm] at happ
  right_inv := fun ⟨A, α, β⟩ ↦ by
    have hA_sub : A.1 ⊆ Finset.Icc 2 (n + 1) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp A.2).1
    have hα_mem := mem_jacobiPerms_iff.mp α.2
    have hβ_mem := mem_jacobiPerms_iff.mp β.2
    have hw_perm : IsPermOf (posRange (n + 1)) (α.1 ++ [1] ++ β.1) := by
      simpa only [insert_one_union_sdiff hA_sub] using
        isPermOf_append_singleton_append hα_mem.1 hβ_mem.1 disjoint_sdiff_self_right
          (notMem_one_of_subset_Icc_two hA_sub) (notMem_one_of_subset_Icc_two Finset.sdiff_subset)
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦
      (Finset.mem_Icc.mp (hA_sub ((hα_mem.1.mem_iff a).mp ha))).1
    have hβ_gt : ∀ b ∈ β.1, 1 < b := fun b hb ↦
      (Finset.mem_Icc.mp (Finset.sdiff_subset ((hβ_mem.1.mem_iff b).mp hb))).1
    have hsplit : splitMin (α.1 ++ [1] ++ β.1) (by simp) = (α.1, 1, β.1) :=
      (splitMin_eq_iff (by simp) hw_perm.1).mpr ⟨rfl, hα_gt, hβ_gt⟩
    have h1 : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).1 = α.1 := congrArg Prod.fst hsplit
    have h2 : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).2.2 = β.1 :=
      congrArg (fun x ↦ x.2.2) hsplit
    have hA_eq : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).1.toFinset = A.1 := by
      rw [h1, hα_mem.1.2]
    dsimp only
    refine sigma_prod_subtype_ext (Subtype.ext hA_eq) h1 h2

private lemma jacobiSplitEquiv_asc (n : ℕ) (w : { w : List ℕ // w ∈ jacobiPermsN (n + 1) }) :
    asc w.1 = asc (jacobiSplitEquiv n w).2.1.1 + asc (jacobiSplitEquiv n w).2.2.1 +
      if n - (jacobiSplitEquiv n w).1.1.card = 0 then 0 else 1 := by
  have hw_mem := mem_jacobiPermsN_iff.mp w.2
  have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
  let p := splitMin w.1 hw
  have hm : p.2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
  have hα_gt : ∀ a ∈ p.1, 1 < a := fun a ha ↦ hm ▸ splitMin_lt_left hw ha
  have hβ_gt : ∀ b ∈ p.2.2, 1 < b := fun b hb ↦ hm ▸ splitMin_lt_right hw hw_mem.1.1 hb
  have hnd : (p.1 ++ [1] ++ p.2.2).Nodup := by
    have happ := splitMin_append w.1 hw
    rw [hm] at happ; rw [happ]; exact hw_mem.1.1
  have hasc := asc_split_min hnd hα_gt hβ_gt
  have happ : p.1 ++ [1] ++ p.2.2 = w.1 := by
    have h := splitMin_append w.1 hw; rwa [hm] at h
  rw [happ] at hasc
  have hp_union : p.1.toFinset ∪ p.2.2.toFinset = Finset.Icc 2 (n + 1) := by
    rw [hw_mem.1.splitMin_toFinset_union hw, hm, posRange_succ_erase_one]
  have hA_sub : p.1.toFinset ⊆ Finset.Icc 2 (n + 1) := by
    rw [← hp_union]; exact Finset.subset_union_left
  have hB_eq : p.2.2.toFinset = Finset.Icc 2 (n + 1) \ p.1.toFinset := by
    rw [← hp_union]; exact (Finset.union_sdiff_cancel_left (hw_mem.1.splitMin_disjoint hw)).symm
  have hlenB : p.2.2.length = n - p.1.toFinset.card := by
    rw [(hw_mem.1.splitMin_right hw).length_eq, hB_eq, card_sdiff_Icc_two n hA_sub]
  have hnil : (p.2.2 = []) = (n - p.1.toFinset.card = 0) :=
    propext (by rw [← List.length_eq_zero_iff, hlenB])
  have hjeq : ∃ a1 a2 a3, jacobiSplitEquiv n w = ⟨⟨p.1.toFinset, a1⟩, ⟨p.1, a2⟩, ⟨p.2.2, a3⟩⟩ := by
    unfold jacobiSplitEquiv; exact ⟨_, _, _, rfl⟩
  rcases hjeq with ⟨_, _, _, hjeq⟩
  rw [hjeq, hasc]; dsimp only; simp [hnil]

private lemma sum_jacobiPerms_asc_eq {A : Finset ℕ} :
    (∑ α ∈ jacobiPerms A, (Polynomial.X : Polynomial ℚ) ^ asc α) =
      jacobiAscPoly A.card := by
  have hcard : A.card = (posRange A.card).card := (card_posRange A.card).symm
  rw [jacobiAscPoly_def, jacobiPermsN_def, ← Finset.sum_coe_sort (jacobiPerms A),
    ← Finset.sum_coe_sort (jacobiPerms (posRange A.card))]
  refine Fintype.sum_equiv (jacobiTransferEquiv hcard) _ _ fun α ↦ ?_
  have hα := mem_jacobiPerms_iff.mp α.2
  change (Polynomial.X : Polynomial ℚ) ^ asc α.1 =
    (Polynomial.X : Polynomial ℚ) ^ asc (α.1.map (orderTransfer A (posRange A.card) hcard))
  rw [asc_map (orderTransfer_strictMono hcard) (fun x hx ↦ (hα.1.mem_iff x).mp hx)]

/-- Polynomial recurrence for `D_n(t) = jacobiAscPoly n` (`Jacobi-V0804.tex` lines 3000–3004). -/
theorem jacobiAscPoly_succ (n : ℕ) :
    jacobiAscPoly (n + 1) = jacobiAscPoly n +
      Polynomial.X * ∑ p ∈ Finset.range (n + 1),
        if 2 ≤ n - p ∧ Even (n - p) then
          (n.choose p : ℚ) • (jacobiAscPoly p * jacobiAscPoly (n - p))
        else 0 := by
  rw [jacobiAscPoly_def, ← Finset.sum_coe_sort (jacobiPermsN (n + 1))]
  rw [Fintype.sum_equiv (jacobiSplitEquiv n) _ (fun z ↦
    Polynomial.X ^ (asc z.2.1.1 + asc z.2.2.1 + if n - z.1.1.card = 0 then 0 else 1))
    (fun w ↦ by rw [jacobiSplitEquiv_asc])]
  rw [Fintype.sum_sigma, Finset.sum_coe_sort (jacobiSubsets n) (fun A ↦
    ∑ p : { α : List ℕ // α ∈ jacobiPerms A } ×
        { β : List ℕ // β ∈ jacobiPerms (Finset.Icc 2 (n + 1) \ A) },
      Polynomial.X ^ (asc p.1.1 + asc p.2.1 + if n - A.card = 0 then 0 else 1))]
  have hinner : ∀ A ∈ jacobiSubsets n,
      (∑ p : { α : List ℕ // α ∈ jacobiPerms A } ×
          { β : List ℕ // β ∈ jacobiPerms (Finset.Icc 2 (n + 1) \ A) },
        Polynomial.X ^ (asc p.1.1 + asc p.2.1 + if n - A.card = 0 then 0 else 1)) =
      (if n - A.card = 0 then 1 else Polynomial.X) *
        (jacobiAscPoly A.card * jacobiAscPoly (n - A.card)) := fun A hA ↦ by
    have hA_sub : A ⊆ Finset.Icc 2 (n + 1) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    calc
      (∑ p : { α : List ℕ // α ∈ jacobiPerms A } ×
          { β : List ℕ // β ∈ jacobiPerms (Finset.Icc 2 (n + 1) \ A) },
        Polynomial.X ^ (asc p.1.1 + asc p.2.1 + if n - A.card = 0 then 0 else 1))
        = ∑ α : { α : List ℕ // α ∈ jacobiPerms A },
            ∑ β : { β : List ℕ // β ∈ jacobiPerms (Finset.Icc 2 (n + 1) \ A) },
              (if n - A.card = 0 then 1 else Polynomial.X) *
                (Polynomial.X ^ asc α.1 * Polynomial.X ^ asc β.1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          by_cases h0 : n - A.card = 0
          · simp [h0, pow_add]
          · simp [h0, pow_add]; ring
      _ = (if n - A.card = 0 then 1 else Polynomial.X) *
            ((∑ α ∈ jacobiPerms A, (Polynomial.X : Polynomial ℚ) ^ asc α) *
              (∑ β ∈ jacobiPerms (Finset.Icc 2 (n + 1) \ A),
                (Polynomial.X : Polynomial ℚ) ^ asc β)) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          rw [Finset.sum_coe_sort (jacobiPerms A)
              (fun α ↦ (Polynomial.X : Polynomial ℚ) ^ asc α),
            Finset.sum_coe_sort (jacobiPerms (Finset.Icc 2 (n + 1) \ A))
              (fun β ↦ (Polynomial.X : Polynomial ℚ) ^ asc β)]
      _ = (if n - A.card = 0 then 1 else Polynomial.X) *
            (jacobiAscPoly A.card * jacobiAscPoly (n - A.card)) := by
          rw [sum_jacobiPerms_asc_eq, sum_jacobiPerms_asc_eq, card_sdiff_Icc_two n hA_sub]
  rw [Finset.sum_congr rfl hinner]
  have hmaps : ∀ A ∈ jacobiSubsets n, A.card ∈ Finset.range (n + 1) := fun A hA ↦ by
    have hA_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hle := Finset.card_le_card hA_sub
    rw [Nat.card_Icc] at hle
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ Finset.range (n + 1),
      (∑ A ∈ (jacobiSubsets n).filter (fun A ↦ A.card = p),
        (if n - A.card = 0 then 1 else Polynomial.X) *
          (jacobiAscPoly A.card * jacobiAscPoly (n - A.card))) =
      if p = n then jacobiAscPoly n
      else if 2 ≤ n - p ∧ Even (n - p) then
        Polynomial.X * ((n.choose p : ℚ) • (jacobiAscPoly p * jacobiAscPoly (n - p)))
      else 0 := fun p hp ↦ by
    have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hcongr : ∀ A ∈ (jacobiSubsets n).filter (fun A ↦ A.card = p),
        (if n - A.card = 0 then 1 else Polynomial.X) *
          (jacobiAscPoly A.card * jacobiAscPoly (n - A.card)) =
        (if n - p = 0 then 1 else Polynomial.X) *
          (jacobiAscPoly p * jacobiAscPoly (n - p)) := fun A hA ↦ by
      rw [(Finset.mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    by_cases hev : Even (n - p)
    · have hfil : (jacobiSubsets n).filter (fun A ↦ A.card = p) =
          (Finset.Icc 2 (n + 1)).powersetCard p := by
        ext A; simp only [jacobiSubsets, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hev⟩, h2⟩⟩
      rw [hfil, Finset.card_powersetCard, Nat.card_Icc, show n + 1 + 1 - 2 = n by omega]
      by_cases hpn : p = n
      · subst hpn
        simp only [tsub_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul,
          jacobiAscPoly_zero, mul_one]
      · have h2 : 2 ≤ n - p := by obtain ⟨k, hk⟩ := hev; omega
        simp only [hpn, ↓reduceIte, h2, hev, and_self, show n - p ≠ 0 by omega]
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]; ring
    · have hfil : (jacobiSubsets n).filter (fun A ↦ A.card = p) = ∅ := by
        ext A; simp only [jacobiSubsets, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hevA⟩, rfl⟩; exact hev hevA
      rw [hfil, Finset.card_empty, Nat.cast_zero, zero_mul]
      have hpn : p ≠ n := fun h ↦ hev (by subst h; simp)
      simp [hpn, hev]
  rw [Finset.sum_congr rfl hfib, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [tsub_self, not_le.mpr (by omega : (0 : ℕ) < 2), false_and, ↓reduceIte, add_zero,
    Finset.mul_sum]
  rw [add_comm _ (jacobiAscPoly n)]; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hp)
  simp only [hpn, ↓reduceIte]
  split_ifs <;> simp

private def andreISubsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 2 n).powerset

private lemma insert_one_union_sdiff_andre {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 2 n) :
    insert 1 (A ∪ (Finset.Icc 2 (n + 1) \ A)) = posRange (n + 1) :=
  insert_one_union_sdiff (hA.trans (Finset.Icc_subset_Icc_right (Nat.le_succ n)))

private def andreISplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    { w : List ℕ // w ∈ andreIPermsN (n + 1) } ≃
      Σ A : { A : Finset ℕ // A ∈ andreISubsets n },
        { α : List ℕ // α ∈ andreIPerms A.1 } ×
          { β : List ℕ // β ∈ andreIPerms (Finset.Icc 2 (n + 1) \ A.1) } where
  toFun := fun w ↦
    have hw_mem := mem_andreIPermsN_iff.mp w.2
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    have hw2 : 2 ≤ w.1.length := by rw [hw_mem.1.length_eq, card_posRange]; omega
    let p := splitMin w.1 hw
    have hm : p.2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
    have hp_union : p.1.toFinset ∪ p.2.2.toFinset = Finset.Icc 2 (n + 1) := by
      rw [hw_mem.1.splitMin_toFinset_union hw, hm, posRange_succ_erase_one]
    have hp_disj := hw_mem.1.splitMin_disjoint hw
    have hp_a := (isAndreWith_iff_of_two_le (· < ·) hw2).mp hw_mem.2
    have hn1_not_A : n + 1 ∉ p.1.toFinset := fun hmem ↦ by
      obtain ⟨b, hb, hlt⟩ := hp_a.2.2.2 (n + 1) (List.mem_toFinset.mp hmem)
      have hb_in : b ∈ Finset.Icc 2 (n + 1) := by
        rw [← hp_union]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hb)
      have hb_le := (Finset.mem_Icc.mp hb_in).2
      omega
    have hA_sub : p.1.toFinset ⊆ Finset.Icc 2 n := fun x hx ↦ by
      have hx_in : x ∈ Finset.Icc 2 (n + 1) := by
        rw [← hp_union]; exact Finset.mem_union_left _ hx
      have hx_le := (Finset.mem_Icc.mp hx_in).2
      have hx_ge := (Finset.mem_Icc.mp hx_in).1
      have hne : x ≠ n + 1 := fun h ↦ hn1_not_A (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨hx_ge, by omega⟩
    have hB_eq : p.2.2.toFinset = Finset.Icc 2 (n + 1) \ p.1.toFinset := by
      rw [← hp_union]; exact (Finset.union_sdiff_cancel_left hp_disj).symm
    ⟨⟨p.1.toFinset, Finset.mem_powerset.mpr hA_sub⟩,
      ⟨p.1, mem_andreIPerms_iff.mpr ⟨hw_mem.1.splitMin_left hw, hp_a.1⟩⟩,
      ⟨p.2.2, mem_andreIPerms_iff.mpr ⟨by rw [← hB_eq]; exact hw_mem.1.splitMin_right hw,
        hp_a.2.1⟩⟩⟩
  invFun := fun ⟨A, α, β⟩ ↦
    have hA_sub : A.1 ⊆ Finset.Icc 2 n := Finset.mem_powerset.mp A.2
    have hA_sub' : A.1 ⊆ Finset.Icc 2 (n + 1) :=
      hA_sub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ n))
    have hα_mem := mem_andreIPerms_iff.mp α.2
    have hβ_mem := mem_andreIPerms_iff.mp β.2
    have hw_perm : IsPermOf (posRange (n + 1)) (α.1 ++ [1] ++ β.1) := by
      simpa only [insert_one_union_sdiff_andre hA_sub] using
        isPermOf_append_singleton_append hα_mem.1 hβ_mem.1 disjoint_sdiff_self_right
          (notMem_one_of_subset_Icc_two hA_sub') (notMem_one_of_subset_Icc_two Finset.sdiff_subset)
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦
      (Finset.mem_Icc.mp (hA_sub' ((hα_mem.1.mem_iff a).mp ha))).1
    have hβ_gt : ∀ b ∈ β.1, 1 < b := fun b hb ↦
      (Finset.mem_Icc.mp (Finset.sdiff_subset ((hβ_mem.1.mem_iff b).mp hb))).1
    have hn1_not_A : n + 1 ∉ A.1 := fun h ↦ by
      have := (Finset.mem_Icc.mp (hA_sub h)).2; omega
    have hn1_mem_B : n + 1 ∈ β.1 := (hβ_mem.1.mem_iff (n + 1)).mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hn1_not_A⟩)
    have hβ_ne : β.1 ≠ [] := fun h ↦ by simp [h] at hn1_mem_B
    have hmax : ∀ a ∈ α.1, ∃ b ∈ β.1, a < b := fun a ha ↦ by
      have ha_le := (Finset.mem_Icc.mp (hA_sub ((hα_mem.1.mem_iff a).mp ha))).2
      exact ⟨n + 1, hn1_mem_B, by omega⟩
    have hw2 : 2 ≤ (α.1 ++ [1] ++ β.1).length := by
      rw [hw_perm.length_eq, card_posRange]; omega
    have hw_a : IsAndreIPerm (α.1 ++ [1] ++ β.1) :=
      (isAndreIPerm_split_iff hw2 hw_perm.1 rfl hα_gt hβ_gt).mpr
        ⟨hα_mem.2, hβ_mem.2, hβ_ne, hmax⟩
    ⟨α.1 ++ [1] ++ β.1, mem_andreIPermsN_iff.mpr ⟨hw_perm, hw_a⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    have hw_mem := mem_andreIPermsN_iff.mp w.2
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    have hm : (splitMin w.1 hw).2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
    change (splitMin w.1 hw).1 ++ [1] ++ (splitMin w.1 hw).2.2 = w.1
    have happ := splitMin_append w.1 hw
    rwa [hm] at happ
  right_inv := fun ⟨A, α, β⟩ ↦ by
    have hA_sub : A.1 ⊆ Finset.Icc 2 n := Finset.mem_powerset.mp A.2
    have hA_sub' : A.1 ⊆ Finset.Icc 2 (n + 1) :=
      hA_sub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ n))
    have hα_mem := mem_andreIPerms_iff.mp α.2
    have hβ_mem := mem_andreIPerms_iff.mp β.2
    have hw_perm : IsPermOf (posRange (n + 1)) (α.1 ++ [1] ++ β.1) := by
      simpa only [insert_one_union_sdiff_andre hA_sub] using
        isPermOf_append_singleton_append hα_mem.1 hβ_mem.1 disjoint_sdiff_self_right
          (notMem_one_of_subset_Icc_two hA_sub') (notMem_one_of_subset_Icc_two Finset.sdiff_subset)
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦
      (Finset.mem_Icc.mp (hA_sub' ((hα_mem.1.mem_iff a).mp ha))).1
    have hβ_gt : ∀ b ∈ β.1, 1 < b := fun b hb ↦
      (Finset.mem_Icc.mp (Finset.sdiff_subset ((hβ_mem.1.mem_iff b).mp hb))).1
    have hsplit : splitMin (α.1 ++ [1] ++ β.1) (by simp) = (α.1, 1, β.1) :=
      (splitMin_eq_iff (by simp) hw_perm.1).mpr ⟨rfl, hα_gt, hβ_gt⟩
    have h1 : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).1 = α.1 := congrArg Prod.fst hsplit
    have h2 : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).2.2 = β.1 :=
      congrArg (fun x ↦ x.2.2) hsplit
    have hA_eq : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).1.toFinset = A.1 := by
      rw [h1, hα_mem.1.2]
    dsimp only
    refine sigma_prod_subtype_ext (Subtype.ext hA_eq) h1 h2

private lemma card_andreIPerms_eq_N {A : Finset ℕ} :
    (andreIPerms A).card = (andreIPermsN A.card).card := by
  rw [andreIPermsN_def]
  exact card_andreIPerms_eq_of_card_eq (card_posRange A.card).symm

/-- Recurrence for `|(andreIPermsN (n + 1))|` when `1 ≤ n`. -/
theorem card_andreIPermsN_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * (andreIPermsN (n + 1)).card = ∑ p ∈ Finset.range (n + 1),
      n.choose p * (andreIPermsN p).card * (andreIPermsN (n - p)).card := by
  have hhalf : (andreIPermsN (n + 1)).card = ∑ p ∈ Finset.range n,
      (n - 1).choose p * (andreIPermsN p).card * (andreIPermsN (n - p)).card := by
    rw [← Fintype.card_coe (andreIPermsN (n + 1)), Fintype.card_congr (andreISplitEquiv hn),
      Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_coe, card_andreIPerms_eq_N]
    rw [Finset.sum_coe_sort (andreISubsets n) (fun A ↦
      (andreIPermsN A.card).card * (andreIPermsN (Finset.Icc 2 (n + 1) \ A).card).card)]
    have hterm : ∀ A ∈ andreISubsets n,
        (andreIPermsN A.card).card * (andreIPermsN (Finset.Icc 2 (n + 1) \ A).card).card =
        (andreIPermsN A.card).card * (andreIPermsN (n - A.card)).card := fun A hA ↦ by
      have hA_sub : A ⊆ Finset.Icc 2 (n + 1) :=
        (Finset.mem_powerset.mp hA).trans (Finset.Icc_subset_Icc_right (Nat.le_succ n))
      rw [card_sdiff_Icc_two n hA_sub]
    rw [Finset.sum_congr rfl hterm]
    have hmaps : ∀ A ∈ andreISubsets n, A.card ∈ Finset.range n := fun A hA ↦ by
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hA)
      rw [Nat.card_Icc] at hle
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcongr : ∀ A ∈ (andreISubsets n).filter (fun A ↦ A.card = p),
        (andreIPermsN A.card).card * (andreIPermsN (n - A.card)).card =
          (andreIPermsN p).card * (andreIPermsN (n - p)).card := fun A hA ↦ by
      rw [(Finset.mem_filter.mp hA).2]
    have hfil : (andreISubsets n).filter (fun A ↦ A.card = p) =
        (Finset.Icc 2 n).powersetCard p := by
      ext A; simp only [andreISubsets, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hfil,
      Finset.card_powersetCard, Nat.card_Icc, show n + 1 - 2 = n - 1 by omega, mul_assoc]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_sub_cancel] at hhalf
  have hrev : ∑ p ∈ Finset.range (m + 1),
      m.choose p * (andreIPermsN p).card * (andreIPermsN (m + 1 - p)).card =
      ∑ q ∈ Finset.range (m + 1),
        m.choose q * (andreIPermsN (q + 1)).card * (andreIPermsN (m - q)).card := by
    rw [← Finset.sum_range_reflect (fun p ↦
      m.choose p * (andreIPermsN p).card * (andreIPermsN (m + 1 - p)).card) (m + 1)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have h1 : m + 1 - 1 - p = m - p := by omega
    have h2 : m + 1 - (m - p) = p + 1 := by omega
    rw [h1, h2, Nat.choose_symm hpm]
    ring
  rw [two_mul]
  nth_rw 2 [hhalf]
  rw [hrev]
  nth_rw 1 [hhalf]
  rw [Finset.sum_range_succ' (fun p ↦
      m.choose p * (andreIPermsN p).card * (andreIPermsN (m + 1 - p)).card),
    Finset.sum_range_succ (fun p ↦
      m.choose p * (andreIPermsN (p + 1)).card * (andreIPermsN (m - p)).card)]
  simp only [Nat.choose_zero_right, one_mul, tsub_zero, Nat.choose_self, tsub_self]
  have hsub : ∑ k ∈ Finset.range m,
      m.choose (k + 1) * (andreIPermsN (k + 1)).card * (andreIPermsN (m + 1 - (k + 1))).card +
      ∑ x ∈ Finset.range m,
        m.choose x * (andreIPermsN (x + 1)).card * (andreIPermsN (m - x)).card =
      ∑ p ∈ Finset.range m,
        (m + 1).choose (p + 1) * (andreIPermsN (p + 1)).card * (andreIPermsN (m - p)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.add_sub_add_right, Nat.choose_succ_succ m p]
    ring
  have hRHS : ∑ p ∈ Finset.range (m + 2),
      (m + 1).choose p * (andreIPermsN p).card * (andreIPermsN (m + 1 - p)).card =
      (andreIPermsN 0).card * (andreIPermsN (m + 1)).card +
      ∑ p ∈ Finset.range m, (m + 1).choose (p + 1) * (andreIPermsN (p + 1)).card *
        (andreIPermsN (m - p)).card +
      (andreIPermsN (m + 1)).card * (andreIPermsN 0).card := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, tsub_zero, Nat.choose_self, tsub_self,
      Nat.add_sub_add_right]
    ring
  rw [hRHS, ← hsub]
  ring

private def jacobiLastOneEquiv (n : ℕ) :
    { w : List ℕ // w ∈ (jacobiPermsN (n + 1)).filter fun w ↦ last? w = some 1 } ≃
      { α : List ℕ // α ∈ jacobiPerms (Finset.Icc 2 (n + 1)) } where
  toFun := fun w ↦
    have hw_fil := Finset.mem_filter.mp w.2
    have hw_mem := mem_jacobiPermsN_iff.mp hw_fil.1
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    let p := splitMin w.1 hw
    have hm : p.2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
    have happ : w.1 = p.1 ++ [1] ++ p.2.2 := by
      have h := (splitMin_append w.1 hw).symm; rwa [hm] at h
    have hlast : last? (p.1 ++ [1] ++ p.2.2) = some 1 := happ ▸ hw_fil.2
    have hβ_nil : p.2.2 = [] := by
      rw [last?_append_singleton_append] at hlast
      by_cases hβ : p.2.2 = []
      · exact hβ
      · simp only [hβ, ↓reduceIte] at hlast
        obtain ⟨hne, _⟩ := last?_eq_some_iff.mp hlast
        have hmem_last : lastLetter p.2.2 hne ∈ p.2.2 := by
          rw [lastLetter_def]; exact List.getLast_mem hne
        have hgt := hm ▸ splitMin_lt_right hw hw_mem.1.1 hmem_last
        omega
    have hp_union : p.1.toFinset ∪ p.2.2.toFinset = Finset.Icc 2 (n + 1) := by
      rw [hw_mem.1.splitMin_toFinset_union hw, hm, posRange_succ_erase_one]
    have hA_eq : p.1.toFinset = Finset.Icc 2 (n + 1) := by
      simpa [hβ_nil] using hp_union
    have hp_j := (isJacobiPerm_ne_nil_iff hw).mp hw_mem.2
    ⟨p.1, mem_jacobiPerms_iff.mpr ⟨by rw [← hA_eq]; exact hw_mem.1.splitMin_left hw, hp_j.2.1⟩⟩
  invFun := fun α ↦
    have hα_mem := mem_jacobiPerms_iff.mp α.2
    have hw_perm : IsPermOf (posRange (n + 1)) (α.1 ++ [1] ++ []) := by
      have himg : insert 1 (Finset.Icc 2 (n + 1) ∪ ∅) = posRange (n + 1) := by
        rw [Finset.union_empty, ← posRange_succ_erase_one,
          Finset.insert_erase (mem_posRange_iff.mpr (by omega))]
      simpa only [himg] using isPermOf_append_singleton_append hα_mem.1
        (isPermOf_nil_iff.mpr rfl) (Finset.disjoint_empty_right _)
        (notMem_one_of_subset_Icc_two Finset.Subset.rfl) (Finset.notMem_empty 1)
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦
      (Finset.mem_Icc.mp ((hα_mem.1.mem_iff a).mp ha)).1
    have hw_j : IsJacobiPerm (α.1 ++ [1] ++ []) :=
      (isJacobiPerm_split_iff (by simp) hw_perm.1 rfl hα_gt (fun _ h ↦ by simp at h)).mpr
        ⟨hα_mem.2, isJacobiPerm_nil, by simp⟩
    ⟨α.1 ++ [1] ++ [], Finset.mem_filter.mpr ⟨mem_jacobiPermsN_iff.mpr ⟨hw_perm, hw_j⟩,
      by rw [last?_append_singleton_append]; simp⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    have hw_fil := Finset.mem_filter.mp w.2
    have hw_mem := mem_jacobiPermsN_iff.mp hw_fil.1
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    let p := splitMin w.1 hw
    have hm : p.2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
    have happ : w.1 = p.1 ++ [1] ++ p.2.2 := by
      have h := (splitMin_append w.1 hw).symm; rwa [hm] at h
    have hlast : last? (p.1 ++ [1] ++ p.2.2) = some 1 := happ ▸ hw_fil.2
    have hβ_nil : p.2.2 = [] := by
      rw [last?_append_singleton_append] at hlast
      by_cases hβ : p.2.2 = []
      · exact hβ
      · simp only [hβ, ↓reduceIte] at hlast
        obtain ⟨hne, _⟩ := last?_eq_some_iff.mp hlast
        have hgt := hm ▸ splitMin_lt_right hw hw_mem.1.1 (lastLetter_def p.2.2 hne ▸
          List.getLast_mem hne)
        omega
    change p.1 ++ [1] ++ [] = w.1
    calc
      p.1 ++ [1] ++ [] = p.1 ++ [1] ++ p.2.2 := by rw [hβ_nil]
      _ = w.1 := happ.symm
  right_inv := fun α ↦ Subtype.ext <| by
    have hα_mem := mem_jacobiPerms_iff.mp α.2
    have hw_perm : IsPermOf (posRange (n + 1)) (α.1 ++ [1] ++ []) := by
      have himg : insert 1 (Finset.Icc 2 (n + 1) ∪ ∅) = posRange (n + 1) := by
        rw [Finset.union_empty, ← posRange_succ_erase_one,
          Finset.insert_erase (mem_posRange_iff.mpr (by omega))]
      simpa only [himg] using isPermOf_append_singleton_append hα_mem.1
        (isPermOf_nil_iff.mpr rfl) (Finset.disjoint_empty_right _)
        (notMem_one_of_subset_Icc_two Finset.Subset.rfl) (Finset.notMem_empty 1)
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦
      (Finset.mem_Icc.mp ((hα_mem.1.mem_iff a).mp ha)).1
    have hsplit : splitMin (α.1 ++ [1] ++ []) (by simp) = (α.1, 1, []) :=
      (splitMin_eq_iff (by simp) hw_perm.1).mpr ⟨rfl, hα_gt, fun _ h ↦ by simp at h⟩
    exact congrArg Prod.fst hsplit

/-- Boundary polynomial identity `J_{n,1}(t) = D_{n-1}(t)` for `n ≥ 1`. -/
theorem jacobiLastAscPoly_one {n : ℕ} (hn : 1 ≤ n) :
    jacobiLastAscPoly n 1 = jacobiAscPoly (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_sub_cancel, jacobiLastAscPoly_def, ← Finset.sum_coe_sort]
  rw [Fintype.sum_equiv (jacobiLastOneEquiv m) _
    (fun α ↦ (Polynomial.X : Polynomial ℚ) ^ asc α.1) (fun w ↦ by
      have hw_fil := Finset.mem_filter.mp w.2
      have hw_mem := mem_jacobiPermsN_iff.mp hw_fil.1
      have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
      let p := splitMin w.1 hw
      have hm : p.2.1 = 1 := splitMin_snd_fst_eq_one hw_mem.1 hw
      have happ : w.1 = p.1 ++ [1] ++ p.2.2 := by
        have h := (splitMin_append w.1 hw).symm; rwa [hm] at h
      have hlast : last? (p.1 ++ [1] ++ p.2.2) = some 1 := happ ▸ hw_fil.2
      have hβ_nil : p.2.2 = [] := by
        rw [last?_append_singleton_append] at hlast
        by_cases hβ : p.2.2 = []
        · exact hβ
        · simp only [hβ, ↓reduceIte] at hlast
          obtain ⟨hne, _⟩ := last?_eq_some_iff.mp hlast
          have hgt := hm ▸ splitMin_lt_right hw hw_mem.1.1 (lastLetter_def p.2.2 hne ▸
            List.getLast_mem hne)
          omega
      have hα_gt : ∀ a ∈ p.1, 1 < a := fun a ha ↦ hm ▸ splitMin_lt_left hw ha
      have hβ_gt : ∀ b ∈ p.2.2, 1 < b := fun b hb ↦ hm ▸ splitMin_lt_right hw hw_mem.1.1 hb
      have hnd : (p.1 ++ [1] ++ p.2.2).Nodup := happ ▸ hw_mem.1.1
      have hasc := asc_split_min hnd hα_gt hβ_gt
      rw [← happ] at hasc
      change (Polynomial.X : Polynomial ℚ) ^ asc w.1 = (Polynomial.X : Polynomial ℚ) ^ asc p.1
      rw [hasc, hβ_nil]; simp)]
  rw [Finset.sum_coe_sort (jacobiPerms (Finset.Icc 2 (m + 1)))
    (fun α ↦ (Polynomial.X : Polynomial ℚ) ^ asc α)]
  rw [sum_jacobiPerms_asc_eq, Nat.card_Icc, show m + 1 + 1 - 2 = m by omega]

theorem jacobiLastAscPoly_succ_one (n : ℕ) :
    jacobiLastAscPoly (n + 1) 1 = jacobiAscPoly n := by
  simpa using jacobiLastAscPoly_one (Nat.succ_pos n)

private def jacobiLastSubsets (n k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.Icc 2 (k - 1)).powerset ×ˢ (Finset.Icc (k + 1) n).powerset).filter
    fun p ↦ Odd (p.1.card + p.2.card)

private lemma JLast_subset_disjoint {n k : ℕ} {B₁ B₂ : Finset ℕ}
    (hB₁ : B₁ ⊆ Finset.Icc 2 (k - 1)) (hB₂ : B₂ ⊆ Finset.Icc (k + 1) n) :
    Disjoint ((Finset.Icc 2 (k - 1) \ B₁) ∪ (Finset.Icc (k + 1) n \ B₂))
      (insert k (B₁ ∪ B₂)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert] at hxA hxB
  rcases hxA with ⟨⟨hx1, hx2⟩, hxB₁⟩ | ⟨⟨hx1, hx2⟩, hxB₂⟩
  · rcases hxB with rfl | h1 | h2
    · omega
    · exact hxB₁ h1
    · have := (Finset.mem_Icc.mp (hB₂ h2)).1; omega
  · rcases hxB with rfl | h1 | h2
    · omega
    · have := (Finset.mem_Icc.mp (hB₁ h1)).2; omega
    · exact hxB₂ h2

private lemma JLast_subset_union {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {B₁ B₂ : Finset ℕ} (hB₁ : B₁ ⊆ Finset.Icc 2 (k - 1)) (hB₂ : B₂ ⊆ Finset.Icc (k + 1) n) :
    ((Finset.Icc 2 (k - 1) \ B₁) ∪ (Finset.Icc (k + 1) n \ B₂)) ∪ insert k (B₁ ∪ B₂) =
      Finset.Icc 2 n := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ((⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩) | (rfl | h1 | h2))
    · exact ⟨h1, by omega⟩
    · exact ⟨by omega, h2⟩
    · exact ⟨hk2, hkn⟩
    · have h := Finset.mem_Icc.mp (hB₁ h1); exact ⟨h.1, by omega⟩
    · have h := Finset.mem_Icc.mp (hB₂ h2); exact ⟨by omega, h.2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · by_cases hx : x ∈ B₁
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inl (Or.inl ⟨⟨h1, by omega⟩, hx⟩)
    · exact Or.inr (Or.inl rfl)
    · by_cases hx : x ∈ B₂
      · exact Or.inr (Or.inr (Or.inr hx))
      · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, hx⟩)

private lemma JLast_insert_B_card {n k : ℕ} {B₁ B₂ : Finset ℕ}
    (hB₁ : B₁ ⊆ Finset.Icc 2 (k - 1)) (hB₂ : B₂ ⊆ Finset.Icc (k + 1) n) :
    (insert k (B₁ ∪ B₂)).card = B₁.card + B₂.card + 1 := by
  have hk_not : k ∉ B₁ ∪ B₂ := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := Finset.mem_Icc.mp (hB₁ h); omega
    · have := Finset.mem_Icc.mp (hB₂ h); omega
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have := (Finset.mem_Icc.mp (hB₁ h1)).2
    have := (Finset.mem_Icc.mp (hB₂ h2)).1
    omega
  rw [Finset.card_insert_of_notMem hk_not, Finset.card_union_of_disjoint hdisj]

private lemma JLast_A_card {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {B₁ B₂ : Finset ℕ} (hB₁ : B₁ ⊆ Finset.Icc 2 (k - 1)) (hB₂ : B₂ ⊆ Finset.Icc (k + 1) n) :
    ((Finset.Icc 2 (k - 1) \ B₁) ∪ (Finset.Icc (k + 1) n \ B₂)).card =
      n - B₁.card - B₂.card - 2 := by
  have hdisj : Disjoint (Finset.Icc 2 (k - 1) \ B₁) (Finset.Icc (k + 1) n \ B₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx1).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx2).1).1
    omega
  have hc1 := Finset.card_le_card hB₁
  have hc2 := Finset.card_le_card hB₂
  rw [Nat.card_Icc] at hc1 hc2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hB₁,
    Finset.card_sdiff_of_subset hB₂, Nat.card_Icc, Nat.card_Icc]
  omega

private lemma JLast_orderTransfer_k {n k : ℕ} {B₁ B₂ : Finset ℕ}
    (hB₁ : B₁ ⊆ Finset.Icc 2 (k - 1)) (hB₂ : B₂ ⊆ Finset.Icc (k + 1) n)
    (hcardB : (insert k (B₁ ∪ B₂)).card = (posRange (B₁.card + B₂.card + 1)).card) :
    orderTransfer (insert k (B₁ ∪ B₂)) (posRange (B₁.card + B₂.card + 1)) hcardB k =
      B₁.card + 1 := by
  rw [orderTransfer_eq_card_filter_lt_add_one _ hcardB (Finset.mem_insert_self _ _)]
  congr 1; congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨(rfl | h1 | h2), hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact h1
    · have := (Finset.mem_Icc.mp (hB₂ h2)).1; omega
  · intro h1
    have h1a := (Finset.mem_Icc.mp (hB₁ h1)).1
    have h1b := (Finset.mem_Icc.mp (hB₁ h1)).2
    exact ⟨Or.inr (Or.inl h1), by omega⟩

private def jacobiLastOrderEquiv {B : Finset ℕ} {i j k : ℕ} (hk : k ∈ B)
    (hcardB : B.card = (posRange (i + j + 1)).card)
    (hfk : orderTransfer B (posRange (i + j + 1)) hcardB k = i + 1) :
    { β : List ℕ // β ∈ (jacobiPerms B).filter fun β ↦ last? β = some k } ≃
      { β' : List ℕ //
        β' ∈ (jacobiPermsN (i + j + 1)).filter fun β' ↦ last? β' = some (i + 1) } where
  toFun := fun β ↦
    have hβ_fil := Finset.mem_filter.mp β.2
    have hβ := mem_jacobiPerms_iff.mp hβ_fil.1
    have hβ_map : β.1.map (orderTransfer B (posRange (i + j + 1)) hcardB) ∈
        jacobiPermsN (i + j + 1) := by
      rw [jacobiPermsN_def, mem_jacobiPerms_iff]
      refine ⟨?_, (isJacobiPerm_map_iff (orderTransfer_strictMono hcardB)
        (fun x hx ↦ (hβ.1.mem_iff x).mp hx)).mpr hβ.2⟩
      simpa only [orderTransfer_image hcardB] using
        isPermOf_map_image (orderTransfer_strictMono hcardB) hβ.1
    have hlast :
        last? (β.1.map (orderTransfer B (posRange (i + j + 1)) hcardB)) = some (i + 1) := by
      rw [last?_map, hβ_fil.2, Option.map_some, hfk]
    ⟨β.1.map (orderTransfer B (posRange (i + j + 1)) hcardB),
      Finset.mem_filter.mpr ⟨hβ_map, hlast⟩⟩
  invFun := fun β' ↦
    have hβ'_fil := Finset.mem_filter.mp β'.2
    have hβ' := mem_jacobiPermsN_iff.mp hβ'_fil.1
    have hβ'_map : β'.1.map (orderTransfer (posRange (i + j + 1)) B hcardB.symm) ∈
        jacobiPerms B := by
      rw [mem_jacobiPerms_iff]
      refine ⟨?_, (isJacobiPerm_map_iff (orderTransfer_strictMono hcardB.symm)
        (fun y hy ↦ (hβ'.1.mem_iff y).mp hy)).mpr hβ'.2⟩
      simpa only [orderTransfer_image hcardB.symm] using
        isPermOf_map_image (orderTransfer_strictMono hcardB.symm) hβ'.1
    have hlast :
        last? (β'.1.map (orderTransfer (posRange (i + j + 1)) B hcardB.symm)) = some k := by
      rw [last?_map, hβ'_fil.2, Option.map_some, ← hfk, orderTransfer_symm_apply hcardB hk]
    ⟨β'.1.map (orderTransfer (posRange (i + j + 1)) B hcardB.symm),
      Finset.mem_filter.mpr ⟨hβ'_map, hlast⟩⟩
  left_inv := fun β ↦ Subtype.ext <| by
    have hβ := mem_jacobiPerms_iff.mp (Finset.mem_filter.mp β.2).1
    dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    exact orderTransfer_symm_apply hcardB ((hβ.1.mem_iff x).mp hx)
  right_inv := fun β' ↦ Subtype.ext <| by
    have hβ' := mem_jacobiPermsN_iff.mp (Finset.mem_filter.mp β'.2).1
    dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id _)
    exact orderTransfer_symm_apply hcardB.symm ((hβ'.1.mem_iff y).mp hy)

private def jacobiLastSplitEquiv {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    { w : List ℕ // w ∈ (jacobiPermsN n).filter fun w ↦ last? w = some k } ≃
      Σ p : { p : Finset ℕ × Finset ℕ // p ∈ jacobiLastSubsets n k },
        { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1.1) ∪
            (Finset.Icc (k + 1) n \ p.1.2)) } ×
          { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1.1 ∪ p.1.2))).filter
            fun β ↦ last? β = some k } where
  toFun := fun w ↦
    have hw_fil := Finset.mem_filter.mp w.2
    have hw_mem := mem_jacobiPermsN_iff.mp hw_fil.1
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    have hn_eq : n - 1 + 1 = n := by omega
    have hw_perm' : IsPermOf (posRange (n - 1 + 1)) w.1 := hn_eq.symm ▸ hw_mem.1
    let q := splitMin w.1 hw
    have hm : q.2.1 = 1 := splitMin_snd_fst_eq_one hw_perm' hw
    have happ : w.1 = q.1 ++ [1] ++ q.2.2 := by
      have h := (splitMin_append w.1 hw).symm; rwa [hm] at h
    have hlast : last? (q.1 ++ [1] ++ q.2.2) = some k := happ ▸ hw_fil.2
    have hβ_ne : q.2.2 ≠ [] := fun hnil ↦ by
      rw [last?_append_singleton_append] at hlast
      simp only [hnil, ↓reduceIte] at hlast
      have h1k := Option.some.inj hlast
      omega
    have hlast_β : last? q.2.2 = some k := by
      rw [last?_append_singleton_append] at hlast
      simpa only [hβ_ne, ↓reduceIte] using hlast
    have hk_in_β : k ∈ q.2.2 := by
      obtain ⟨hne, hlast_eq⟩ := last?_eq_some_iff.mp hlast_β
      rw [← hlast_eq, lastLetter_def]
      exact List.getLast_mem hne
    have hp_union : q.1.toFinset ∪ q.2.2.toFinset = Finset.Icc 2 n := by
      have h := hw_perm'.splitMin_toFinset_union hw
      rw [hm, posRange_succ_erase_one, hn_eq] at h
      exact h
    have hp_disj := hw_mem.1.splitMin_disjoint hw
    have hB_sub : q.2.2.toFinset ⊆ Finset.Icc 2 n := by
      rw [← hp_union]; exact Finset.subset_union_right
    have hk_in_Bf : k ∈ q.2.2.toFinset := List.mem_toFinset.mpr hk_in_β
    let B₁ := q.2.2.toFinset ∩ Finset.Icc 2 (k - 1)
    let B₂ := q.2.2.toFinset ∩ Finset.Icc (k + 1) n
    have hB_eq : q.2.2.toFinset = insert k (B₁ ∪ B₂) := by
      ext x; simp only [B₁, B₂, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        Finset.mem_Icc]
      constructor
      · intro hx
        have hIcc := Finset.mem_Icc.mp (hB_sub hx)
        rcases lt_trichotomy x k with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hx, hIcc.1, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hx, by omega, hIcc.2⟩)
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
    have hA_eq : q.1.toFinset = (Finset.Icc 2 (k - 1) \ B₁) ∪ (Finset.Icc (k + 1) n \ B₂) := by
      have h1 : q.1.toFinset = Finset.Icc 2 n \ q.2.2.toFinset := by
        rw [← hp_union]; exact (Finset.union_sdiff_cancel_right hp_disj).symm
      rw [h1]
      ext x
      simp only [B₁, B₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxB⟩
        rcases lt_trichotomy x k with hlt | rfl | hgt
        · exact Or.inl ⟨⟨hx1, by omega⟩, fun ⟨h, _⟩ ↦ hxB h⟩
        · exact absurd hk_in_Bf hxB
        · exact Or.inr ⟨⟨by omega, hx2⟩, fun ⟨h, _⟩ ↦ hxB h⟩
      · rintro (⟨⟨hx1, hx2⟩, hnot⟩ | ⟨⟨hx1, hx2⟩, hnot⟩)
        · exact ⟨⟨hx1, by omega⟩, fun h ↦ hnot ⟨h, hx1, hx2⟩⟩
        · exact ⟨⟨by omega, hx2⟩, fun h ↦ hnot ⟨h, hx1, hx2⟩⟩
    have hp_j := (isJacobiPerm_ne_nil_iff hw).mp hw_mem.2
    have hB_card : q.2.2.toFinset.card = B₁.card + B₂.card + 1 := by
      rw [hB_eq]; exact JLast_insert_B_card Finset.inter_subset_right Finset.inter_subset_right
    have hodd : Odd (B₁.card + B₂.card) := by
      have hlen := (hw_mem.1.splitMin_right hw).length_eq
      rw [hB_card] at hlen
      have hev : Even (B₁.card + B₂.card + 1) := hlen ▸ hp_j.2.2.2
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
    have hp_mem : (B₁, B₂) ∈ jacobiLastSubsets n k := by
      simp only [jacobiLastSubsets, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, hodd⟩
    ⟨⟨(B₁, B₂), hp_mem⟩,
      ⟨q.1, mem_jacobiPerms_iff.mpr ⟨by rw [← hA_eq]; exact hw_mem.1.splitMin_left hw, hp_j.2.1⟩⟩,
      ⟨q.2.2, Finset.mem_filter.mpr ⟨mem_jacobiPerms_iff.mpr
        ⟨by rw [← hB_eq]; exact hw_mem.1.splitMin_right hw, hp_j.2.2.1⟩, hlast_β⟩⟩⟩
  invFun := fun ⟨p, α, β⟩ ↦
    have hp_mem := Finset.mem_filter.mp p.2
    have hp_prod := Finset.mem_product.mp hp_mem.1
    have hB₁ : p.1.1 ⊆ Finset.Icc 2 (k - 1) := Finset.mem_powerset.mp hp_prod.1
    have hB₂ : p.1.2 ⊆ Finset.Icc (k + 1) n := Finset.mem_powerset.mp hp_prod.2
    have hα_mem := mem_jacobiPerms_iff.mp α.2
    have hβ_fil := Finset.mem_filter.mp β.2
    have hβ_mem := mem_jacobiPerms_iff.mp hβ_fil.1
    have hdisj := JLast_subset_disjoint hB₁ hB₂
    have hunion := JLast_subset_union hk2 hkn hB₁ hB₂
    have hmA : 1 ∉ (Finset.Icc 2 (k - 1) \ p.1.1) ∪ (Finset.Icc (k + 1) n \ p.1.2) := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc]; omega
    have hmB : 1 ∉ insert k (p.1.1 ∪ p.1.2) := by
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (Finset.mem_Icc.mp (hB₁ h)).1; omega
      · have := (Finset.mem_Icc.mp (hB₂ h)).1; omega
    have hins : insert 1 (((Finset.Icc 2 (k - 1) \ p.1.1) ∪ (Finset.Icc (k + 1) n \ p.1.2)) ∪
        insert k (p.1.1 ∪ p.1.2)) = posRange n := by
      rw [hunion]
      have hn_eq : n - 1 + 1 = n := by omega
      rw [← hn_eq, ← posRange_succ_erase_one,
        Finset.insert_erase (mem_posRange_iff.mpr (by omega))]
    have hw_perm : IsPermOf (posRange n) (α.1 ++ [1] ++ β.1) := by
      simpa only [hins] using
        isPermOf_append_singleton_append hα_mem.1 hβ_mem.1 hdisj hmA hmB
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦ by
      have hm := (hα_mem.1.mem_iff a).mp ha
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc] at hm; omega
    have hβ_gt : ∀ b ∈ β.1, 1 < b := fun b hb ↦ by
      have hm := (hβ_mem.1.mem_iff b).mp hb
      simp only [Finset.mem_insert, Finset.mem_union] at hm
      rcases hm with rfl | h1 | h2
      · omega
      · have := (Finset.mem_Icc.mp (hB₁ h1)).1; omega
      · have := (Finset.mem_Icc.mp (hB₂ h2)).1; omega
    have hβ_even : Even β.1.length := by
      rw [hβ_mem.1.length_eq, JLast_insert_B_card hB₁ hB₂]
      exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hp_mem.2)
    have hw_j : IsJacobiPerm (α.1 ++ [1] ++ β.1) :=
      (isJacobiPerm_split_iff (by simp) hw_perm.1 rfl hα_gt hβ_gt).mpr
        ⟨hα_mem.2, hβ_mem.2, hβ_even⟩
    have hβ_ne : β.1 ≠ [] := hβ_mem.1.ne_nil_of_nonempty ⟨k, Finset.mem_insert_self _ _⟩
    have hlast : last? (α.1 ++ [1] ++ β.1) = some k := by
      rw [last?_append_singleton_append]
      simpa only [hβ_ne, ↓reduceIte] using hβ_fil.2
    ⟨α.1 ++ [1] ++ β.1, Finset.mem_filter.mpr ⟨mem_jacobiPermsN_iff.mpr ⟨hw_perm, hw_j⟩, hlast⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    have hw_mem := mem_jacobiPermsN_iff.mp (Finset.mem_filter.mp w.2).1
    have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
    have hn_eq : n - 1 + 1 = n := by omega
    have hw_perm' : IsPermOf (posRange (n - 1 + 1)) w.1 := hn_eq.symm ▸ hw_mem.1
    have hm : (splitMin w.1 hw).2.1 = 1 := splitMin_snd_fst_eq_one hw_perm' hw
    change (splitMin w.1 hw).1 ++ [1] ++ (splitMin w.1 hw).2.2 = w.1
    have happ := splitMin_append w.1 hw
    rwa [hm] at happ
  right_inv := fun ⟨p, α, β⟩ ↦ by
    have hp_mem := Finset.mem_filter.mp p.2
    have hp_prod := Finset.mem_product.mp hp_mem.1
    have hB₁ : p.1.1 ⊆ Finset.Icc 2 (k - 1) := Finset.mem_powerset.mp hp_prod.1
    have hB₂ : p.1.2 ⊆ Finset.Icc (k + 1) n := Finset.mem_powerset.mp hp_prod.2
    have hα_mem := mem_jacobiPerms_iff.mp α.2
    have hβ_mem := mem_jacobiPerms_iff.mp (Finset.mem_filter.mp β.2).1
    have hins : insert 1 (((Finset.Icc 2 (k - 1) \ p.1.1) ∪ (Finset.Icc (k + 1) n \ p.1.2)) ∪
        insert k (p.1.1 ∪ p.1.2)) = posRange n := by
      rw [JLast_subset_union hk2 hkn hB₁ hB₂]
      have hn_eq : n - 1 + 1 = n := by omega
      rw [← hn_eq, ← posRange_succ_erase_one,
        Finset.insert_erase (mem_posRange_iff.mpr (by omega))]
    have hmA : 1 ∉ (Finset.Icc 2 (k - 1) \ p.1.1) ∪ (Finset.Icc (k + 1) n \ p.1.2) := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc]; omega
    have hmB : 1 ∉ insert k (p.1.1 ∪ p.1.2) := by
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (Finset.mem_Icc.mp (hB₁ h)).1; omega
      · have := (Finset.mem_Icc.mp (hB₂ h)).1; omega
    have hw_perm : IsPermOf (posRange n) (α.1 ++ [1] ++ β.1) := by
      simpa only [hins] using isPermOf_append_singleton_append hα_mem.1 hβ_mem.1
        (JLast_subset_disjoint hB₁ hB₂) hmA hmB
    have hα_gt : ∀ a ∈ α.1, 1 < a := fun a ha ↦ by
      have hm := (hα_mem.1.mem_iff a).mp ha
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc] at hm; omega
    have hβ_gt : ∀ b ∈ β.1, 1 < b := fun b hb ↦ by
      have hm := (hβ_mem.1.mem_iff b).mp hb
      simp only [Finset.mem_insert, Finset.mem_union] at hm
      rcases hm with rfl | h1 | h2
      · omega
      · have := (Finset.mem_Icc.mp (hB₁ h1)).1; omega
      · have := (Finset.mem_Icc.mp (hB₂ h2)).1; omega
    have hsplit : splitMin (α.1 ++ [1] ++ β.1) (by simp) = (α.1, 1, β.1) :=
      (splitMin_eq_iff (by simp) hw_perm.1).mpr ⟨rfl, hα_gt, hβ_gt⟩
    have h1 : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).1 = α.1 := congrArg Prod.fst hsplit
    have h2 : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).2.2 = β.1 :=
      congrArg (fun x ↦ x.2.2) hsplit
    have hB_to : (splitMin (α.1 ++ [1] ++ β.1) (by simp)).2.2.toFinset =
        insert k (p.1.1 ∪ p.1.2) := by
      rw [h2, hβ_mem.1.2]
    have hp_eq : ((splitMin (α.1 ++ [1] ++ β.1) (by simp)).2.2.toFinset ∩ Finset.Icc 2 (k - 1),
        (splitMin (α.1 ++ [1] ++ β.1) (by simp)).2.2.toFinset ∩ Finset.Icc (k + 1) n) = p.1 := by
      rw [hB_to]; ext x <;> simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Icc]
      · constructor
        · rintro ⟨(rfl | h1x | h2x), hx1, hx2⟩
          · omega
          · exact h1x
          · have := (Finset.mem_Icc.mp (hB₂ h2x)).1; omega
        · intro h1x; have := Finset.mem_Icc.mp (hB₁ h1x); exact ⟨Or.inr (Or.inl h1x), this⟩
      · constructor
        · rintro ⟨(rfl | h1x | h2x), hx1, hx2⟩
          · omega
          · have := (Finset.mem_Icc.mp (hB₁ h1x)).2; omega
          · exact h2x
        · intro h2x; have := Finset.mem_Icc.mp (hB₂ h2x); exact ⟨Or.inr (Or.inr h2x), this⟩
    dsimp only
    refine sigma_prod_subtype_ext (Subtype.ext hp_eq) h1 h2

private lemma jacobiLastSplitEquiv_asc {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (w : { w : List ℕ // w ∈ (jacobiPermsN n).filter fun w ↦ last? w = some k }) :
    asc w.1 = asc (jacobiLastSplitEquiv hk2 hkn w).2.1.1 +
      asc (jacobiLastSplitEquiv hk2 hkn w).2.2.1 + 1 := by
  have hw_fil := Finset.mem_filter.mp w.2
  have hw_mem := mem_jacobiPermsN_iff.mp hw_fil.1
  have hw : w.1 ≠ [] := hw_mem.1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr (by omega)⟩
  have hn_eq : n - 1 + 1 = n := by omega
  have hw_perm' : IsPermOf (posRange (n - 1 + 1)) w.1 := hn_eq.symm ▸ hw_mem.1
  let q := splitMin w.1 hw
  have hm : q.2.1 = 1 := splitMin_snd_fst_eq_one hw_perm' hw
  have hα_gt : ∀ a ∈ q.1, 1 < a := fun a ha ↦ hm ▸ splitMin_lt_left hw ha
  have hβ_gt : ∀ b ∈ q.2.2, 1 < b := fun b hb ↦ hm ▸ splitMin_lt_right hw hw_mem.1.1 hb
  have happ : q.1 ++ [1] ++ q.2.2 = w.1 := by
    have h := splitMin_append w.1 hw; rwa [hm] at h
  have hnd : (q.1 ++ [1] ++ q.2.2).Nodup := happ ▸ hw_mem.1.1
  have hlast : last? (q.1 ++ [1] ++ q.2.2) = some k := happ ▸ hw_fil.2
  have hβ_ne : q.2.2 ≠ [] := fun hnil ↦ by
    rw [last?_append_singleton_append] at hlast
    simp only [hnil, ↓reduceIte] at hlast
    have h1k := Option.some.inj hlast
    omega
  have hasc := asc_split_min hnd hα_gt hβ_gt
  rw [happ] at hasc
  have hjeq : ∃ a0 a1 a2, jacobiLastSplitEquiv hk2 hkn w = ⟨a0, ⟨q.1, a1⟩, ⟨q.2.2, a2⟩⟩ := by
    unfold jacobiLastSplitEquiv; exact ⟨_, _, _, rfl⟩
  rcases hjeq with ⟨_, _, _, hjeq⟩
  rw [hjeq]
  simpa only [hβ_ne, ↓reduceIte] using hasc

/-- Refined polynomial recurrence for `J_{n,k}(t) = jacobiLastAscPoly n k` when `2 ≤ k ≤ n`
(`Jacobi-V0804.tex`, `eq:jacobi-J-recurrence`, lines 3052–3058). -/
theorem eq_jacobi_J_recurrence {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    jacobiLastAscPoly n k = Polynomial.X * ∑ i ∈ Finset.range (k - 1),
      ∑ j ∈ Finset.range (n + 1 - k),
        if Odd (i + j) then
          ((k - 2).choose i * (n - k).choose j : ℚ) •
            (jacobiLastAscPoly (i + j + 1) (i + 1) * jacobiAscPoly (n - i - j - 2))
        else 0 := by
  rw [jacobiLastAscPoly_def, ← Finset.sum_coe_sort]
  rw [Fintype.sum_equiv (jacobiLastSplitEquiv hk2 hkn) _
    (fun z ↦ (Polynomial.X : Polynomial ℚ) ^ (asc z.2.1.1 + asc z.2.2.1 + 1))
    (fun w ↦ by rw [jacobiLastSplitEquiv_asc hk2 hkn w])]
  rw [Fintype.sum_sigma, Finset.sum_coe_sort (jacobiLastSubsets n k) (fun p ↦
    ∑ z : { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1) ∪
            (Finset.Icc (k + 1) n \ p.2)) } ×
          { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1 ∪ p.2))).filter
            fun β ↦ last? β = some k },
      (Polynomial.X : Polynomial ℚ) ^ (asc z.1.1 + asc z.2.1 + 1))]
  have hinner : ∀ p ∈ jacobiLastSubsets n k,
      (∑ z : { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1) ∪
            (Finset.Icc (k + 1) n \ p.2)) } ×
          { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1 ∪ p.2))).filter
            fun β ↦ last? β = some k },
        (Polynomial.X : Polynomial ℚ) ^ (asc z.1.1 + asc z.2.1 + 1)) =
      Polynomial.X * (jacobiLastAscPoly (p.1.card + p.2.card + 1) (p.1.card + 1) *
        jacobiAscPoly (n - p.1.card - p.2.card - 2)) := fun p hp ↦ by
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hB₁ : p.1 ⊆ Finset.Icc 2 (k - 1) := Finset.mem_powerset.mp hp_prod.1
    have hB₂ : p.2 ⊆ Finset.Icc (k + 1) n := Finset.mem_powerset.mp hp_prod.2
    have hcardB : (insert k (p.1 ∪ p.2)).card = (posRange (p.1.card + p.2.card + 1)).card := by
      rw [JLast_insert_B_card hB₁ hB₂, card_posRange]
    have hfk := JLast_orderTransfer_k hB₁ hB₂ hcardB
    have hsumβ : (∑ β : { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1 ∪ p.2))).filter
          fun β ↦ last? β = some k }, (Polynomial.X : Polynomial ℚ) ^ asc β.1) =
        jacobiLastAscPoly (p.1.card + p.2.card + 1) (p.1.card + 1) := by
      rw [Fintype.sum_equiv (jacobiLastOrderEquiv (Finset.mem_insert_self k _) hcardB hfk) _
        (fun β' ↦ (Polynomial.X : Polynomial ℚ) ^ asc β'.1) (fun β ↦ by
          have hβ := mem_jacobiPerms_iff.mp (Finset.mem_filter.mp β.2).1
          change (Polynomial.X : Polynomial ℚ) ^ asc β.1 =
            (Polynomial.X : Polynomial ℚ) ^
              asc (β.1.map (orderTransfer (insert k (p.1 ∪ p.2))
                (posRange (p.1.card + p.2.card + 1)) hcardB))
          rw [asc_map (orderTransfer_strictMono hcardB) (fun x hx ↦ (hβ.1.mem_iff x).mp hx)])]
      rw [jacobiLastAscPoly_def]
      rw [Finset.sum_coe_sort _ (fun β' ↦ (Polynomial.X : Polynomial ℚ) ^ asc β')]
    have hsumα : (∑ α : { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1) ∪
          (Finset.Icc (k + 1) n \ p.2)) }, (Polynomial.X : Polynomial ℚ) ^ asc α.1) =
        jacobiAscPoly (n - p.1.card - p.2.card - 2) := by
      rw [Finset.sum_coe_sort _ (fun α ↦ (Polynomial.X : Polynomial ℚ) ^ asc α)]
      rw [sum_jacobiPerms_asc_eq, JLast_A_card hk2 hkn hB₁ hB₂]
    calc
      (∑ z : { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1) ∪
            (Finset.Icc (k + 1) n \ p.2)) } ×
          { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1 ∪ p.2))).filter
            fun β ↦ last? β = some k },
        (Polynomial.X : Polynomial ℚ) ^ (asc z.1.1 + asc z.2.1 + 1))
        = ∑ α : { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1) ∪
              (Finset.Icc (k + 1) n \ p.2)) },
            ∑ β : { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1 ∪ p.2))).filter
                fun β ↦ last? β = some k },
              Polynomial.X * ((Polynomial.X : Polynomial ℚ) ^ asc β.1 *
                (Polynomial.X : Polynomial ℚ) ^ asc α.1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [pow_add, pow_one]; ring
      _ = Polynomial.X *
            ((∑ β : { β : List ℕ // β ∈ (jacobiPerms (insert k (p.1 ∪ p.2))).filter
                fun β ↦ last? β = some k }, (Polynomial.X : Polynomial ℚ) ^ asc β.1) *
              (∑ α : { α : List ℕ // α ∈ jacobiPerms ((Finset.Icc 2 (k - 1) \ p.1) ∪
                  (Finset.Icc (k + 1) n \ p.2)) },
                (Polynomial.X : Polynomial ℚ) ^ asc α.1)) := by
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = Polynomial.X * (jacobiLastAscPoly (p.1.card + p.2.card + 1) (p.1.card + 1) *
            jacobiAscPoly (n - p.1.card - p.2.card - 2)) := by rw [hsumβ, hsumα]
  rw [Finset.sum_congr rfl hinner]
  have hmaps : ∀ p ∈ jacobiLastSubsets n k,
      (p.1.card, p.2.card) ∈ Finset.range (k - 1) ×ˢ Finset.range (n + 1 - k) := fun p hp ↦ by
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hc1 := Finset.card_le_card (Finset.mem_powerset.mp hp_prod.1)
    have hc2 := Finset.card_le_card (Finset.mem_powerset.mp hp_prod.2)
    rw [Nat.card_Icc] at hc1 hc2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∀ p ∈ (jacobiLastSubsets n k).filter (fun p ↦ (p.1.card, p.2.card) = (i, j)),
      Polynomial.X * (jacobiLastAscPoly (p.1.card + p.2.card + 1) (p.1.card + 1) *
        jacobiAscPoly (n - p.1.card - p.2.card - 2)) =
      Polynomial.X * (jacobiLastAscPoly (i + j + 1) (i + 1) *
        jacobiAscPoly (n - i - j - 2)) := fun p hp ↦ by
    obtain ⟨hpi, hpj⟩ := Prod.mk.inj (Finset.mem_filter.mp hp).2
    rw [hpi, hpj]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  by_cases hodd : Odd (i + j)
  · have hfil : (jacobiLastSubsets n k).filter (fun p ↦ (p.1.card, p.2.card) = (i, j)) =
        (Finset.Icc 2 (k - 1)).powersetCard i ×ˢ (Finset.Icc (k + 1) n).powersetCard j := by
      ext ⟨A₁, A₂⟩
      simp only [jacobiLastSubsets, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powersetCard, Prod.mk.injEq]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, ⟨hi, hj⟩⟩ ↦ ⟨⟨h1, hi⟩, ⟨h2, hj⟩⟩,
        fun ⟨⟨h1, hi⟩, ⟨h2, hj⟩⟩ ↦ ⟨⟨⟨h1, h2⟩, hi ▸ hj ▸ hodd⟩, ⟨hi, hj⟩⟩⟩
    rw [hfil, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Nat.card_Icc, Nat.card_Icc, show k - 1 + 1 - 2 = k - 2 by omega,
      show n + 1 - (k + 1) = n - k by omega]
    simp only [hodd, ↓reduceIte]
    rw [Polynomial.smul_eq_C_mul, Nat.cast_mul, Polynomial.C_mul,
      Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    ring
  · have hfil : (jacobiLastSubsets n k).filter (fun p ↦ (p.1.card, p.2.card) = (i, j)) = ∅ := by
      ext ⟨A₁, A₂⟩
      simp only [jacobiLastSubsets, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, ho⟩, ⟨rfl, rfl⟩⟩; exact hodd ho
    rw [hfil, Finset.card_empty, Nat.cast_zero, zero_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), mul_zero]

end PolynomialRecurrences

end Papers.arxiv_2608_11771
