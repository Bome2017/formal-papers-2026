module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.FirstCharge

import Mathlib.Tactic.FinCases

/-!
# Errata Counterexamples

This module formalizes finite counterexamples demonstrating the sharpness of the repaired
hypotheses in Section 2 and Section 3 of Wu and Grünewald (`arXiv:2608.23275v1`) under standard
Lean axioms:

* `not_card_sub_card_splitRestrict_erase_one`: Proposition 1 fails at `#X = 1` when `(X.erase
  x).Nonempty` is omitted.
* `Papers.arxiv_2608_23275.counterexPartnerSystem`,
  `Papers.arxiv_2608_23275.isTwoWeaklyCompatible_counterexPartnerSystem`,
  `Papers.arxiv_2608_23275.exists_partner_two_distinct_hardSix_card_three`: a 19-split
  $2$-weakly compatible split system on `Fin 9` in which `{0, 1, 2}` (`#A = 3`) is a partner of
  two distinct hard 6-vertices `{1, 2, 3}` and `{0, 2, 4}`, showing `4 ≤ #A` in Lemma 2(iii) is
  sharp.
* `Papers.arxiv_2608_23275.counterexEmptySystem`,
  `Papers.arxiv_2608_23275.isTwoWeaklyCompatible_counterexEmptySystem`,
  `Papers.arxiv_2608_23275.exists_charge₁_neg_not_isHardSixVertex_empty`: an 8-split
  $2$-weakly compatible split system on `Fin 8` where `∅` (`#A = 0`) satisfies `charge₁ < 0`
  without being a hard 6-vertex, showing `2 ≤ #A ≤ #X - 2` in Lemma 3(i) is needed.
* `Papers.arxiv_2608_23275.counterexDegSevenSystem`,
  `Papers.arxiv_2608_23275.isTwoWeaklyCompatible_counterexDegSevenSystem`,
  `Papers.arxiv_2608_23275.exists_charge₁_lt_min_five_sub_deg`: a 13-split $2$-weakly
  compatible split system on `Fin 8` where `{0}` (`#A = 1`, `deg = 7`) satisfies
  `charge₁ = -3 < -2 = min 0 (5 - deg)`, showing the lower bound in the proof of Theorem 2
  requires `#A ∉ {0, 1, #X - 1}`.

## Source correspondence

`2-wc_0726.tex`:

* Section 2, Proposition 1 (, L102–107):
  `not_card_sub_card_splitRestrict_erase_one`.
* Section 3, Lemma 2(iii) (, L151–194):
  `counterexPartnerSystem`, `isTwoWeaklyCompatible_counterexPartnerSystem`,
  `exists_partner_two_distinct_hardSix_card_three`.
* Section 3, Lemma 3(i) (, L198–218):
  `counterexEmptySystem`, `isTwoWeaklyCompatible_counterexEmptySystem`,
  `exists_charge₁_neg_not_isHardSixVertex_empty`.
* Section 3, Proof of Theorem 2 (L325–329):
  `counterexDegSevenSystem`, `isTwoWeaklyCompatible_counterexDegSevenSystem`,
  `exists_charge₁_lt_min_five_sub_deg`.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section CommonHelpers

private lemma mem_splitVertexSet_list {n : ℕ} {r : Fin n}
    {L : List (List (Fin n))} (hr : ∀ l ∈ L, r ∉ l) {A : Finset (Fin n)} :
    A ∈ splitVertexSet r
      ((L.map fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset :
        SplitSystem (Finset.univ : Finset (Fin n))) ↔
      L.any (fun l ↦ (List.finRange n).all fun x ↦ l.contains x == decide (x ∈ A)) = true := by
  rw [mem_splitVertexSet]
  have hr' : ∀ l ∈ L, r ∉ l.toFinset := fun l hl h ↦ hr l hl (List.mem_toFinset.mp h)
  have hiff : ∀ (l : List (Fin n)) (B : Finset (Fin n)),
      l.toFinset = B ↔
        ((List.finRange n).all fun x ↦ l.contains x == decide (x ∈ B)) = true := by
    intro l B
    rw [Finset.ext_iff, List.all_eq_true]
    simp only [beq_iff_eq, List.mem_toFinset]
    exact ⟨fun h x _ ↦ Bool.eq_iff_iff.mpr
        (by simpa [List.contains_iff_mem, decide_eq_true_eq] using h x),
      fun h x ↦ by
        have hx := Bool.eq_iff_iff.mp (h x (List.mem_finRange x))
        simpa [List.contains_iff_mem, decide_eq_true_eq] using hx⟩
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [List.mem_toFinset, List.mem_map] at hs
    rcases hs with ⟨l, hl, rfl⟩
    rw [Split.avoiding_ofSubset_of_notMem (subset_univ l.toFinset) (mem_univ r) (hr' l hl)]
    exact List.any_eq_true.mpr ⟨l, hl, (hiff l l.toFinset).mp rfl⟩
  · intro h
    obtain ⟨l, hl, hmatch⟩ := List.any_eq_true.mp h
    refine ⟨Split.ofSubset Finset.univ l.toFinset (subset_univ _), ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    · rw [Split.avoiding_ofSubset_of_notMem (subset_univ l.toFinset) (mem_univ r) (hr' l hl)]
      exact (hiff l A).mpr hmatch

private lemma isTwoWeaklyCompatible_list_of_length_le_two {n : ℕ}
    {L : List (List (Fin n))} (hL : ∀ l ∈ L, l.length ≤ 2) :
    SplitSystem.IsTwoWeaklyCompatible
      ((L.map fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset :
        SplitSystem (Finset.univ : Finset (Fin n))) := by
  refine SplitSystem.isTwoWeaklyCompatible_of_forall_size_le_two _ fun s hs ↦ ?_
  rw [List.mem_toFinset, List.mem_map] at hs
  rcases hs with ⟨l, hl, rfl⟩
  rw [Split.size_ofSubset]
  exact (min_le_left _ _).trans ((List.toFinset_card_le l).trans (hL l hl))

end CommonHelpers

section PropOneCounterexample

/-- **Proposition 1 counterexample (`#X = 1`)**: when `(X.erase x).Nonempty` is omitted,
`#S - #(S|_{X \ {x}}) = 0 ≠ 1 = #(S.xPairs x)` for `X = Fin 1`, `x = 0`, `S = univ`. -/
theorem not_card_sub_card_splitRestrict_erase_one :
    let X : Finset (Fin 1) := Finset.univ
    let x : Fin 1 := 0
    let S : SplitSystem X := Finset.univ
    #S - #(S.restrict (erase_subset x X)) = 0 ∧ #(S.xPairs x) = 1 := by
  intro X x S
  have hS : #S = 1 := by
    rw [show S = Finset.univ from rfl, card_univ, Split.card_split]
    decide
  have hres_le : #(S.restrict (erase_subset x X)) ≤ 1 :=
    (SplitSystem.card_restrict_le S (erase_subset x X)).trans hS.le
  have hres_pos : 1 ≤ #(S.restrict (erase_subset x X)) :=
    card_pos.mpr ⟨(Split.emptySplit X).restrict (erase_subset x X),
      SplitSystem.mem_restrict.mpr ⟨Split.emptySplit X, mem_univ _, rfl⟩⟩
  have hxp_le : #(S.xPairs x) ≤ 1 := by
    have hsub : #(S.xPairs x) ≤ Fintype.card (Split (X.erase x)) := card_le_univ _
    have hcard_er : Fintype.card (Split (X.erase x)) = 1 := by
      rw [Split.card_split, show X.erase x = ∅ by decide]
      simp
    exact hsub.trans hcard_er.le
  have hxp_pos : 1 ≤ #(S.xPairs x) := by
    refine card_pos.mpr ⟨Split.ofSubset (X.erase x) ∅ (empty_subset _), ?_⟩
    rw [SplitSystem.mem_xPairs_iff (mem_univ x) (empty_subset _)]
    exact ⟨mem_univ _, mem_univ _⟩
  exact ⟨by omega, by omega⟩

end PropOneCounterexample

section PartnerUniquenessCounterexample

/-- The 19-split system on `Fin 9` providing a counterexample to Lemma 2(iii) at `#A = 3`. -/
def counterexPartnerSystem : SplitSystem (Finset.univ : Finset (Fin 9)) :=
  ([ [0, 1, 2],
     [1, 2, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2, 3], [1, 2, 3, 5], [1, 2, 3, 6],
     [1, 3, 5], [2, 3, 6],
     [0, 2, 4], [0, 2], [2, 4], [0, 4], [0, 1, 2, 4], [0, 2, 4, 5], [0, 2, 4, 6],
     [0, 4, 5], [2, 4, 6] ] : List (List (Fin 9))).map
      (fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)) |>.toFinset

/-- Definitional unfolding of `counterexPartnerSystem`. -/
lemma counterexPartnerSystem_def :
    counterexPartnerSystem =
      (([ [0, 1, 2],
          [1, 2, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2, 3], [1, 2, 3, 5], [1, 2, 3, 6],
          [1, 3, 5], [2, 3, 6],
          [0, 2, 4], [0, 2], [2, 4], [0, 4], [0, 1, 2, 4], [0, 2, 4, 5], [0, 2, 4, 6],
          [0, 4, 5], [2, 4, 6] ] : List (List (Fin 9))).map
        fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset := by
  rfl

private def counterexLists : List (List (Fin 9)) :=
  [ [0, 1, 2],
    [1, 2, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2, 3], [1, 2, 3, 5], [1, 2, 3, 6],
    [1, 3, 5], [2, 3, 6],
    [0, 2, 4], [0, 2], [2, 4], [0, 4], [0, 1, 2, 4], [0, 2, 4, 5], [0, 2, 4, 6],
    [0, 4, 5], [2, 4, 6] ]

private lemma counterexPartnerSystem_eq :
    counterexPartnerSystem =
      (counterexLists.map fun l ↦
        Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset :=
  rfl

private lemma mem_splitVertexSet_counterexPartnerSystem (A : Finset (Fin 9)) :
    A ∈ splitVertexSet (8 : Fin 9) counterexPartnerSystem ↔
      counterexLists.any
        (fun l ↦ (List.finRange 9).all fun x ↦ l.contains x == decide (x ∈ A)) = true :=
  counterexPartnerSystem_eq ▸ mem_splitVertexSet_list (by decide)

private def counterexLargeLists : List (List (Fin 9)) :=
  [ [0, 1, 2], [1, 2, 3], [0, 1, 2, 3], [1, 2, 3, 5], [1, 2, 3, 6], [1, 3, 5], [2, 3, 6],
    [0, 2, 4], [0, 1, 2, 4], [0, 2, 4, 5], [0, 2, 4, 6], [0, 4, 5], [2, 4, 6] ]

private lemma counterexLists_large {l : List (Fin 9)}
    (hl : l ∈ counterexLists) (h3 : 3 ≤ #l.toFinset) :
    l ∈ counterexLargeLists := by
  have hnd : ∀ l ∈ counterexLists, l.Nodup ∧ (3 ≤ l.length → l ∈ counterexLargeLists) := by
    decide
  have hlen : 3 ≤ l.length := by
    rwa [← List.toFinset_card_of_nodup (hnd l hl).1]
  exact (hnd l hl).2 hlen

private def listMatchesTriple (ys L : List (Fin 9)) (u v z : Fin 9) : Bool :=
  (ys.all fun w ↦ L.contains w == (w == u || w == v || w == z)) ||
  (ys.all fun w ↦ L.contains w == !(w == u || w == v || w == z))

private lemma listMatchesTriple_comm (ys L : List (Fin 9)) (u v z : Fin 9) :
    listMatchesTriple ys L u v z = listMatchesTriple ys L v u z := by
  simp only [listMatchesTriple]
  have hor : ∀ w : Fin 9, (w == u || w == v || w == z) = (w == v || w == u || w == z) := by
    intro w; cases w == u <;> cases w == v <;> cases w == z <;> rfl
  simp_rw [hor]

private def checkSixList (ys : List (Fin 9)) : Bool :=
  ys.all fun u ↦ ys.all fun v ↦
    if u < v then
      !((ys.filter fun z ↦ z != u && z != v).all fun z ↦
        counterexLargeLists.any fun L ↦ listMatchesTriple ys L u v z)
    else true

private lemma exists_largeList_match {Y : Finset (Fin 9)} (hY : Y ⊆ Finset.univ)
    (hY6 : #Y = 6) {ys : List (Fin 9)} (hys : ∀ w, w ∈ ys ↔ w ∈ Y)
    {u v z : Fin 9} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hsub : ({u, v, z} : Finset (Fin 9)) ⊆ Y)
    (hmem : Split.ofSubset Y {u, v, z} hsub ∈ counterexPartnerSystem.restrict hY) :
    ∃ L ∈ counterexLargeLists, listMatchesTriple ys L u v z = true := by
  rw [SplitSystem.mem_restrict] at hmem
  rcases hmem with ⟨s, hs, hres⟩
  rw [counterexPartnerSystem_eq, List.mem_toFinset, List.mem_map] at hs
  rcases hs with ⟨l, hl, rfl⟩
  rw [Split.restrict_ofSubset, Split.ofSubset_eq_ofSubset_iff] at hres
  have hcard_uvz : #({u, v, z} : Finset (Fin 9)) = 3 := by
    rw [card_insert_of_notMem (by simp [huv, huz]), card_pair hvz]
  have hcard3 : #(l.toFinset ∩ Y) = 3 := by
    rcases hres with hBY | hBY
    · rw [hBY, hcard_uvz]
    · rw [hBY, card_sdiff_of_subset hsub, hY6, hcard_uvz]
  have h3leB : 3 ≤ #l.toFinset := hcard3 ▸ card_le_card inter_subset_left
  refine ⟨l, counterexLists_large hl h3leB, ?_⟩
  simp only [listMatchesTriple, Bool.or_eq_true, List.all_eq_true]
  have hiff : ∀ w ∈ ys, w ∈ l ↔ w ∈ l.toFinset ∩ Y := fun w hw ↦
    ⟨fun h ↦ mem_inter.mpr ⟨List.mem_toFinset.mpr h, (hys w).mp hw⟩,
      fun h ↦ List.mem_toFinset.mp (mem_inter.mp h).1⟩
  have bool_iff : ∀ a b : Bool, (a = true ↔ b = true) → (a == b) = true := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  rcases hres with hBY | hBY
  · refine Or.inl fun w hw ↦ bool_iff _ _ ?_
    rw [List.contains_iff_mem, hiff w hw, hBY]
    simp only [Bool.or_eq_true, beq_iff_eq, mem_insert, mem_singleton]
    tauto
  · refine Or.inr fun w hw ↦ bool_iff _ _ ?_
    rw [List.contains_iff_mem, hiff w hw, hBY, mem_sdiff]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      (hys w).mp hw, true_and, mem_insert, mem_singleton, not_or]
    tauto

/-- `counterexPartnerSystem` is $2$-weakly compatible. -/
theorem isTwoWeaklyCompatible_counterexPartnerSystem :
    counterexPartnerSystem.IsTwoWeaklyCompatible := by
  have hcheck : ((List.finRange 9).sublistsLen 6).all checkSixList = true := by decide
  rw [SplitSystem.isTwoWeaklyCompatible_iff_not_exists_six]
  rintro ⟨u, v, y₁, y₂, y₃, y₄, _, _, _, _, _, _, hnd, h1, h2, h3, h4⟩
  let Y : Finset (Fin 9) := {u, v, y₁, y₂, y₃, y₄}
  have hY : Y ⊆ Finset.univ := subset_univ Y
  let ys : List (Fin 9) := (List.finRange 9).filter (· ∈ Y)
  have hys : ∀ w, w ∈ ys ↔ w ∈ Y := fun w ↦ by simp [ys]
  have hys_nd : ys.Nodup := (List.nodup_finRange 9).filter _
  have hys_set : ys.toFinset = Y := by ext w; simp [ys]
  have hY_list : Y = [u, v, y₁, y₂, y₃, y₄].toFinset := by ext w; simp [Y]
  have hY6 : #Y = 6 := by rw [hY_list, List.toFinset_card_of_nodup hnd]; rfl
  have hys_len : ys.length = 6 := by rw [← List.toFinset_card_of_nodup hys_nd, hys_set, hY6]
  have hys_mem : ys ∈ (List.finRange 9).sublistsLen 6 :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hys_len⟩
  have hys_ok : checkSixList ys = true := (List.all_eq_true.mp hcheck) ys hys_mem
  have hu_ys : u ∈ ys := (hys u).mpr (by simp [Y])
  have hv_ys : v ∈ ys := (hys v).mpr (by simp [Y])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨huv_ne, huy₁, huy₂, huy₃, huy₄⟩, ⟨hvy₁, hvy₂, hvy₃, hvy₄⟩, _⟩
  have hstep_lt : ∀ {a b : Fin 9}, a < b → a ∈ ys → b ∈ ys →
      ∃ z ∈ ys, z ≠ a ∧ z ≠ b ∧
        ¬ (counterexLargeLists.any fun L ↦ listMatchesTriple ys L a b z) = true := by
    intro a b hab ha hb
    have h := (List.all_eq_true.mp ((List.all_eq_true.mp hys_ok) a ha)) b hb
    simp only [hab, ↓reduceIte, Bool.not_eq_true', List.all_eq_false, List.mem_filter,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with ⟨z, ⟨hz, hza, hzb⟩, hzno⟩
    exact ⟨z, hz, hza, hzb, hzno⟩
  obtain ⟨z, hz_ys, hzu, hzv, hz_no⟩ :
      ∃ z ∈ ys, z ≠ u ∧ z ≠ v ∧
        ¬ (counterexLargeLists.any fun L ↦ listMatchesTriple ys L u v z) = true := by
    rcases lt_or_gt_of_ne huv_ne with hlt | hlt
    · exact hstep_lt hlt hu_ys hv_ys
    · obtain ⟨z, hz, hzv, hzu, hzno⟩ := hstep_lt hlt hv_ys hu_ys
      exact ⟨z, hz, hzu, hzv, by simpa only [listMatchesTriple_comm ys _ v u z] using hzno⟩
  have hzY : z ∈ Y := (hys z).mp hz_ys
  simp only [Y, mem_insert, mem_singleton] at hzY
  have hnomatch : ∀ {y} (huy : u ≠ y) (hvy : v ≠ y)
      {hsub_y : ({u, v, y} : Finset (Fin 9)) ⊆ Y}
      (hy : Split.ofSubset Y {u, v, y} hsub_y ∈ counterexPartnerSystem.restrict hY),
      z = y → False := by
    intro y huy hvy hsub_y hy hzy
    subst hzy
    obtain ⟨L, hL, hmatch⟩ := exists_largeList_match hY hY6 hys huv_ne huy hvy hsub_y hy
    exact absurd (List.any_eq_true.mpr ⟨L, hL, hmatch⟩) hz_no
  rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hzu rfl
  · exact hzv rfl
  · exact hnomatch huy₁ hvy₁ h1 rfl
  · exact hnomatch huy₂ hvy₂ h2 rfl
  · exact hnomatch huy₃ hvy₃ h3 rfl
  · exact hnomatch huy₄ hvy₄ h4 rfl

/-- **Lemma 2(iii) counterexample (`#A = 3`)**: in `counterexPartnerSystem` with root `8`, the
size-`3` vertex `{0, 1, 2}` is simultaneously a partner of the two distinct hard 6-vertices
`{1, 2, 3}` and `{0, 2, 4}`. -/
theorem exists_partner_two_distinct_hardSix_card_three :
    #({0, 1, 2} : Finset (Fin 9)) = 3 ∧
      IsPartner (8 : Fin 9) counterexPartnerSystem {1, 2, 3} {0, 1, 2} ∧
      IsPartner (8 : Fin 9) counterexPartnerSystem {0, 2, 4} {0, 1, 2} ∧
      ({1, 2, 3} : Finset (Fin 9)) ≠ {0, 2, 4} := by
  have hp1 : IsPartner (8 : Fin 9) counterexPartnerSystem {1, 2, 3} {0, 1, 2} := by
    have heq : insert (0 : Fin 9) (({1, 2, 3} : Finset (Fin 9)).erase 3) = {0, 1, 2} := by decide
    rw [← heq]
    refine IsPartner.of_witness (a₁ := 3) (a₂ := 2) (a₃ := 1) (b₁ := 0) (b₂ := 5) (b₃ := 6)
      ?_ (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_rw [mem_splitVertexSet_counterexPartnerSystem]; decide
  have hp2 : IsPartner (8 : Fin 9) counterexPartnerSystem {0, 2, 4} {0, 1, 2} := by
    have heq : insert (1 : Fin 9) (({0, 2, 4} : Finset (Fin 9)).erase 4) = {0, 1, 2} := by decide
    rw [← heq]
    refine IsPartner.of_witness (a₁ := 4) (a₂ := 2) (a₃ := 0) (b₁ := 1) (b₂ := 5) (b₃ := 6)
      ?_ (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_rw [mem_splitVertexSet_counterexPartnerSystem]; decide
  exact ⟨by decide, hp1, hp2, by decide⟩

end PartnerUniquenessCounterexample

section FirstChargeCounterexamples

/-- The 8-split system on `Fin 8` containing `∅` and the seven non-root singletons `{0}, ..., {6}`,
giving a counterexample to Lemma 3(i) at `#A = 0`. -/
def counterexEmptySystem : SplitSystem (Finset.univ : Finset (Fin 8)) :=
  ([[], [0], [1], [2], [3], [4], [5], [6]] : List (List (Fin 8))).map
    (fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)) |>.toFinset

/-- Definitional unfolding of `counterexEmptySystem`. -/
lemma counterexEmptySystem_def :
    counterexEmptySystem =
      (([[], [0], [1], [2], [3], [4], [5], [6]] : List (List (Fin 8))).map
        fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset := by
  rfl

private def counterexEmptyLists : List (List (Fin 8)) :=
  [[], [0], [1], [2], [3], [4], [5], [6]]

private lemma counterexEmptySystem_eq :
    counterexEmptySystem =
      (counterexEmptyLists.map fun l ↦
        Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset :=
  rfl

private lemma mem_splitVertexSet_counterexEmptySystem (A : Finset (Fin 8)) :
    A ∈ splitVertexSet (7 : Fin 8) counterexEmptySystem ↔
      counterexEmptyLists.any
        (fun l ↦ (List.finRange 8).all fun x ↦ l.contains x == decide (x ∈ A)) = true :=
  counterexEmptySystem_eq ▸ mem_splitVertexSet_list (by decide)

/-- `counterexEmptySystem` is $2$-weakly compatible. -/
theorem isTwoWeaklyCompatible_counterexEmptySystem :
    counterexEmptySystem.IsTwoWeaklyCompatible :=
  counterexEmptySystem_eq ▸ isTwoWeaklyCompatible_list_of_length_le_two (by decide)

/-- **Lemma 3(i) counterexample (`#A = 0`)**: in `counterexEmptySystem` with root `7`, the empty
vertex `∅` has `charge₁ = -2 < 0` even though it is not a hard 6-vertex. -/
theorem exists_charge₁_neg_not_isHardSixVertex_empty :
    charge₁ (7 : Fin 8) counterexEmptySystem ∅ < 0 ∧
      ¬ IsHardSixVertex (7 : Fin 8) counterexEmptySystem ∅ := by
  have hout : outDeg (7 : Fin 8) counterexEmptySystem ∅ = 7 := by
    rw [outDeg_def]; simp_rw [mem_splitVertexSet_counterexEmptySystem]; decide
  have hin : inDeg (7 : Fin 8) counterexEmptySystem ∅ = 0 := by
    rw [inDeg_def]; simp_rw [mem_splitVertexSet_counterexEmptySystem]; decide
  have hdeg : deg (7 : Fin 8) counterexEmptySystem ∅ = 7 := by rw [deg_def, hout, hin]
  have hnot6 : ¬ IsSixVertex (7 : Fin 8) counterexEmptySystem ∅ := by
    intro h6; have := h6.deg_eq; omega
  have hnot6p : ¬ IsSixOrPartner (7 : Fin 8) counterexEmptySystem ∅ := by
    intro h
    rw [isSixOrPartner_iff] at h
    rcases h with h6 | ⟨_, hp⟩
    · exact hnot6 h6
    · have hc := hp.card_eq; have h3 := hp.isHardSixVertex.three_le_card; simp at hc; omega
  have hrecv := recv₁_eq_zero_of_not_isSixOrPartner hnot6p
  have hsent := sent₁_eq_zero_of_ne_one (X := (Finset.univ : Finset (Fin 8)))
    (r := (7 : Fin 8)) (S := counterexEmptySystem) (A := ∅) (by omega) (by omega)
  have hcharge : charge₁ (7 : Fin 8) counterexEmptySystem ∅ = -2 := by
    rw [charge₁_def, charge₀_def, hdeg, hrecv, hsent]; omega
  have hnotHard : ¬ IsHardSixVertex (7 : Fin 8) counterexEmptySystem ∅ := by
    intro h; have := h.three_le_card; simp at this
  exact ⟨by omega, hnotHard⟩

/-- The 13-split system on `Fin 8` consisting of `∅`, `{0}, ..., {5}`, and `{0, 1}, ..., {0, 6}`,
giving a counterexample to `charge₁ ≥ min 0 (5 - deg)` at `#A = 1`. -/
def counterexDegSevenSystem : SplitSystem (Finset.univ : Finset (Fin 8)) :=
  ([ [], [0], [1], [2], [3], [4], [5],
     [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6] ] : List (List (Fin 8))).map
      (fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)) |>.toFinset

/-- Definitional unfolding of `counterexDegSevenSystem`. -/
lemma counterexDegSevenSystem_def :
    counterexDegSevenSystem =
      (([ [], [0], [1], [2], [3], [4], [5],
          [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6] ] : List (List (Fin 8))).map
        fun l ↦ Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset := by
  rfl

private def counterexDegSevenLists : List (List (Fin 8)) :=
  [ [], [0], [1], [2], [3], [4], [5],
    [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6] ]

private lemma counterexDegSevenSystem_eq :
    counterexDegSevenSystem =
      (counterexDegSevenLists.map fun l ↦
        Split.ofSubset Finset.univ l.toFinset (subset_univ _)).toFinset :=
  rfl

private lemma mem_splitVertexSet_counterexDegSevenSystem (A : Finset (Fin 8)) :
    A ∈ splitVertexSet (7 : Fin 8) counterexDegSevenSystem ↔
      counterexDegSevenLists.any
        (fun l ↦ (List.finRange 8).all fun x ↦ l.contains x == decide (x ∈ A)) = true :=
  counterexDegSevenSystem_eq ▸ mem_splitVertexSet_list (by decide)

/-- `counterexDegSevenSystem` is $2$-weakly compatible. -/
theorem isTwoWeaklyCompatible_counterexDegSevenSystem :
    counterexDegSevenSystem.IsTwoWeaklyCompatible :=
  counterexDegSevenSystem_eq ▸ isTwoWeaklyCompatible_list_of_length_le_two (by decide)

/-- **Theorem 2 L327 counterexample (`#A = 1`)**: in `counterexDegSevenSystem` with root `7`, the
singleton `{0}` has `deg = 7` and sends `1` unit of charge to the 6-vertex `∅`, yielding
`charge₁ {0} = -3 < -2 = min 0 (5 - deg {0})`. -/
theorem exists_charge₁_lt_min_five_sub_deg :
    deg (7 : Fin 8) counterexDegSevenSystem {0} = 7 ∧
      charge₁ (7 : Fin 8) counterexDegSevenSystem {0} = -3 ∧
      charge₁ (7 : Fin 8) counterexDegSevenSystem {0} <
        min (0 : ℤ) (5 - (deg (7 : Fin 8) counterexDegSevenSystem {0} : ℤ)) := by
  have hout : outDeg (7 : Fin 8) counterexDegSevenSystem {0} = 6 := by
    rw [outDeg_def]; simp_rw [mem_splitVertexSet_counterexDegSevenSystem]; decide
  have hin : inDeg (7 : Fin 8) counterexDegSevenSystem {0} = 1 := by
    rw [inDeg_def]; simp_rw [mem_splitVertexSet_counterexDegSevenSystem]; decide
  have hdeg : deg (7 : Fin 8) counterexDegSevenSystem {0} = 7 := by rw [deg_def, hout, hin]
  have h0mem : (∅ : Finset (Fin 8)) ∈ splitVertexSet (7 : Fin 8) counterexDegSevenSystem := by
    rw [mem_splitVertexSet_counterexDegSevenSystem]; decide
  have h0out : outDeg (7 : Fin 8) counterexDegSevenSystem ∅ = 6 := by
    rw [outDeg_def]; simp_rw [mem_splitVertexSet_counterexDegSevenSystem]; decide
  have h0in : inDeg (7 : Fin 8) counterexDegSevenSystem ∅ = 0 := by
    rw [inDeg_def]; simp_rw [mem_splitVertexSet_counterexDegSevenSystem]; decide
  have h0_six : IsSixOrPartner (7 : Fin 8) counterexDegSevenSystem ∅ :=
    (isSixOrPartner_iff _ _ _).mpr (Or.inl
      ((isSixVertex_iff _ _ _).mpr ⟨h0mem, by rw [deg_def, h0out, h0in]⟩))
  have hnot6 : ¬ IsSixVertex (7 : Fin 8) counterexDegSevenSystem {0} := by
    intro h6; have := h6.deg_eq; omega
  have hnot6p : ¬ IsSixOrPartner (7 : Fin 8) counterexDegSevenSystem {0} := by
    intro h
    rw [isSixOrPartner_iff] at h
    rcases h with h6 | ⟨_, hp⟩
    · exact hnot6 h6
    · have hc := hp.card_eq; have h3 := hp.isHardSixVertex.three_le_card; simp at hc; omega
  have hrecv := recv₁_eq_zero_of_not_isSixOrPartner hnot6p
  have hsent : ∑ B ∈ splitVertexSet (7 : Fin 8) counterexDegSevenSystem,
      step1Flow (7 : Fin 8) counterexDegSevenSystem {0} B = 1 := by
    classical
    simp_rw [step1Flow_def]
    rw [sum_add_distrib, outFlow₁_eq_zero_of_outDeg_ne_one (by omega), zero_add]
    rw [Finset.sum_eq_single_of_mem ∅ h0mem]
    · have hs : sendsInCharge₁ (7 : Fin 8) counterexDegSevenSystem {0} ∅ := by
        rw [sendsInCharge₁_def]
        refine ⟨(mem_splitVertexSet_counterexDegSevenSystem {0}).mpr (by decide),
          h0mem, hin, h0_six, 0, mem_singleton_self 0, ?_⟩
        decide
      simp [hs]
    · intro B _ hBne
      rw [ite_eq_right_iff]
      intro hs
      rw [sendsInCharge₁_def] at hs
      rcases hs with ⟨_, _, _, _, a, ha, rfl⟩
      rw [mem_singleton.mp ha, erase_singleton] at hBne
      exact absurd rfl hBne
  have hcharge : charge₁ (7 : Fin 8) counterexDegSevenSystem {0} = -3 := by
    rw [charge₁_def, charge₀_def, hdeg, hrecv, hsent]; omega
  exact ⟨hdeg, hcharge, by omega⟩

end FirstChargeCounterexamples

end

end Papers.arxiv_2608_23275
