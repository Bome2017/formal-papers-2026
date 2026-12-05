module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12673.MediumBooks
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Weakened Book Gallai–Ramsey Numbers `gr^3_2(B_{13})` through `gr^3_2(B_{15})`

Formalizes the remaining exact weakened `3`-color Gallai–Ramsey numbers for `B_{13}`, `B_{14}`,
and `B_{15}` from Section 4 (`lines 750–863`) of *Weakened Gallai-Ramsey Numbers for Books*
(`arXiv:2608.12673`).

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `weakenedGallaiRamseyNumber_bookGraph_thirteen`:
  `weakenedGallaiRamseyNumber 3 2 (bookGraph 13) = 22`.
- `weakenedGallaiRamseyNumber_bookGraph_fourteen`:
  `weakenedGallaiRamseyNumber 3 2 (bookGraph 14) = 23` (with explicit `22`-vertex `fig16`
  critical Gallai `3`-coloring and `4`-block / `2`-block upper-bound analysis).
- `weakenedGallaiRamseyNumber_bookGraph_fifteen`:
  `weakenedGallaiRamseyNumber 3 2 (bookGraph 15) = 25` (with `24`-vertex red-`K_2` blowup of two
  `12`-vertex `paleyThirteen` subcolorings).

## Source correspondence & errata

Section 4 (`lines 750–863`) and Figure 16 (`fig16.pdf`) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none for `B_{13}`–`B_{15}`
(display arithmetic on lines `846` and `850` prints `23, 14` for `24, 15`; the proof of `B_{15}`
uses the true inequalities for `25` and `15`).
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

/-! ### 1. Exact Weakened Gallai–Ramsey Number `B_{13}` -/

/-- `gr^3_2(B_{13}) = 22`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_thirteen :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 13) = 22 := by
  refine le_antisymm
    (((weakenedGallaiRamseyNumber_le_iff (by decide)).trans isWeakenedGallaiRamsey_top_iff).mpr
      fun C hC ↦ ?_) ?_
  · refine exists_copy_bookGraph_of_upper_two_blocks_cases (by decide) (by decide) (by decide)
      (by decide) (by decide) C hC
      (fun _ _ _ _ hP _ _ hij _ _ _ hsum ↦ exists_copy_bookGraph_of_two_blocks_ramsey hP hij
        (a := 2) (b := 2) (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega)
        (by omega) (by omega))
      fun _ _ hx _ _ _ _ hP _ _ hij _ _ _ hsum ↦
        exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 1) (b := 2)
          (by rw [edgeRamseyNumber₂_bookGraph_one_two]; omega) (by omega) (by omega)
  · simpa using
      general_lower_bound_weakenedGallaiRamseyNumber_bookGraph 3 13 (by decide) (by decide)

/-! ### 2. Figure 16 Construction and `4`-Block Helper for `B_{14}` -/

private abbrev Fig16Sub := (i : Fin 5) × Fin (if i = 0 then 5 else 4)
private abbrev Fig16V := Option Fig16Sub

private def fig16Color (u v : Fig16V) : Fin 3 :=
  match u, v with
  | none, _ | _, none => 2
  | some p, some q => if p.1 = q.1 then 2 else if paleyFive.Adj p.1 q.1 then 0 else 1

private lemma fig16Color_symm (u v : Fig16V) : fig16Color u v = fig16Color v u := by
  rcases u with _ | ⟨i, _⟩ <;> rcases v with _ | ⟨j, _⟩ <;> simp only [fig16Color]
  revert i j; decide

private def fig16Coloring : TopEdgeLabeling Fig16V (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ fig16Color u v) (fun u v _ ↦ fig16Color_symm v u)

private lemma fig16Coloring_get {u v : Fig16V} (h : u ≠ v) :
    fig16Coloring.get u v h = fig16Color u v := by
  rw [fig16Coloring, EdgeLabeling.get_mk]

private lemma fig16Color_some_eq_zero {p q : Fig16Sub} (h : fig16Color (some p) (some q) = 0) :
    p.1 ≠ q.1 ∧ paleyFive.Adj p.1 q.1 := by
  dsimp [fig16Color] at h; split_ifs at h with hpq hadj
  · simp at h
  · exact ⟨hpq, hadj⟩
  · simp at h

private lemma fig16Color_some_eq_one {p q : Fig16Sub} (h : fig16Color (some p) (some q) = 1) :
    p.1 ≠ q.1 ∧ ¬ paleyFive.Adj p.1 q.1 := by
  dsimp [fig16Color] at h; split_ifs at h with hpq hadj
  · simp at h
  · simp at h
  · exact ⟨hpq, hadj⟩

private lemma fig16Color_some_eq_two {p q : Fig16Sub} (h : fig16Color (some p) (some q) = 2) :
    p.1 = q.1 := by
  dsimp [fig16Color] at h; split_ifs at h with hpq hadj
  · exact hpq
  · simp at h
  · simp at h

private lemma fig16Coloring_isGallai : fig16Coloring.IsGallaiColoring := by
  rw [TopEdgeLabeling.isGallaiColoring_iff]
  intro x y z _ _ _
  change fig16Color x y = fig16Color y z ∨ fig16Color y z = fig16Color z x ∨
    fig16Color z x = fig16Color x y
  rcases x with _ | ⟨i₁, s₁⟩; · exact Or.inr (Or.inr (by cases z <;> rfl))
  rcases y with _ | ⟨i₂, s₂⟩; · exact Or.inl rfl
  rcases z with _ | ⟨i₃, s₃⟩; · exact Or.inr (Or.inl rfl)
  by_cases h12 : i₁ = i₂; · subst h12; exact Or.inr (Or.inl (fig16Color_symm _ _))
  by_cases h13 : i₁ = i₃; · subst h13; exact Or.inl (fig16Color_symm _ _)
  by_cases h23 : i₂ = i₃; · subst h23; exact Or.inr (Or.inr (fig16Color_symm _ _))
  dsimp [fig16Color]; simp only [h12, Ne.symm h13, h23, ↓reduceIte]; split_ifs <;> simp

private def fig16Block (i : Fin 5) : Finset Fig16V :=
  Finset.univ.image fun k : Fin (if i = 0 then 5 else 4) ↦ some ⟨i, k⟩

private lemma fig16Block_mem {i : Fin 5} {p : Fig16Sub} : some p ∈ fig16Block i ↔ p.1 = i := by
  constructor
  · intro hp
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hp
    exact congrArg Sigma.fst (Option.some.inj hk.symm)
  · rintro rfl
    exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩

private lemma fig16Block_notMem_none (i : Fin 5) : none ∉ fig16Block i := by
  simp [fig16Block]

private lemma fig16_card : Fintype.card Fig16V = 22 := by
  simp [Fintype.card_sigma, Fin.sum_univ_five]

private lemma fig16Block_card (i : Fin 5) : (fig16Block i).card = if i = 0 then 5 else 4 := by
  rw [fig16Block, Finset.card_image_of_injective _ fun k₁ k₂ h ↦ by
    have h' := Option.some.inj h
    exact eq_of_heq (Sigma.ext_iff.mp h').2]
  simp

private lemma fig16Block_sum_paley (i : Fin 5) :
    ((fig16Block i).card - 1) + ∑ j ∈ paleyFive.neighborFinset i, (fig16Block j).card ≤ 12 := by
  simp_rw [fig16Block_card]; revert i; decide

private lemma fig16Block_sum_paley_compl (i : Fin 5) :
    ((fig16Block i).card - 1) + ∑ j ∈ paleyFiveᶜ.neighborFinset i, (fig16Block j).card ≤ 12 := by
  simp_rw [fig16Block_card]; revert i; decide

private def fig16Adj (H : SimpleGraph (Fin 5)) (u v : Fig16V) : Prop :=
  u ≠ v ∧ match u, v with
    | none, _ | _, none => True
    | some p, some q => p.1 = q.1 ∨ H.Adj p.1 q.1

private lemma fig16_zero_two_card_le (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (hfree : (bookGraph 1).Free H)
    (hsum : ∀ i : Fin 5, ((fig16Block i).card - 1) +
      ∑ j ∈ H.neighborFinset i, (fig16Block j).card ≤ 12)
    {u v : Fig16V} (huv : fig16Adj H u v) {S : Finset Fig16V}
    (hS : ∀ w ∈ S, fig16Adj H u w ∧ fig16Adj H v w) : S.card ≤ 12 := by
  classical
  have hstar : ∀ (q : Fig16Sub) {S' : Finset Fig16V},
      (∀ w ∈ S', fig16Adj H (some q) w ∧ w ≠ none) →
      S' ⊆ (fig16Block q.1).erase (some q) ∪ (H.neighborFinset q.1).biUnion fig16Block := by
    intro q S' hS' w hw
    obtain ⟨⟨hne, hrel⟩, hwn⟩ := hS' w hw
    rcases w with _ | r
    · exact False.elim (hwn rfl)
    · rcases hrel with hqr | hqr
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hne.symm, fig16Block_mem.mpr hqr.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨r.1, (H.mem_neighborFinset q.1 r.1).mpr hqr, fig16Block_mem.mpr rfl⟩)
  have hstar_card : ∀ (q : Fig16Sub) {S' : Finset Fig16V},
      (∀ w ∈ S', fig16Adj H (some q) w ∧ w ≠ none) → S'.card ≤ 12 := by
    intro q S' hS'
    have hle := (Finset.card_le_card (hstar q hS')).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem (fig16Block_mem.mpr rfl)] at hle
    exact hle.trans ((Nat.add_le_add_left Finset.card_biUnion_le _).trans (hsum q.1))
  rcases u with _ | p <;> rcases v with _ | q
  · exact False.elim (huv.1 rfl)
  · exact hstar_card q fun w hw ↦ ⟨(hS w hw).2, (hS w hw).1.1.symm⟩
  · exact hstar_card p fun w hw ↦ ⟨(hS w hw).1, (hS w hw).2.1.symm⟩
  · by_cases hpq : p.1 = q.1
    · let T := insert (none : Fig16V)
        (((fig16Block p.1).erase (some p)).erase (some q) ∪
          (H.neighborFinset p.1).biUnion fig16Block)
      have hsub_star := hstar p (S' := S.erase none) fun z hz ↦
        ⟨(hS z (Finset.mem_erase.mp hz).2).1, (Finset.mem_erase.mp hz).1⟩
      have hsub : S ⊆ T := fun w hw ↦ by
        rcases eq_or_ne w none with rfl | hwn
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          rcases Finset.mem_union.mp (hsub_star (Finset.mem_erase.mpr ⟨hwn, hw⟩)) with hblk | hnbr
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(hS w hw).2.1.symm, hblk⟩)
          · exact Finset.mem_union_right _ hnbr
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hun := Finset.card_union_le
        (((fig16Block p.1).erase (some p)).erase (some q))
        ((H.neighborFinset p.1).biUnion fig16Block)
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨huv.1.symm, fig16Block_mem.mpr hpq.symm⟩),
        Finset.card_erase_of_mem (fig16Block_mem.mpr rfl)] at hun
      have h4 : 4 ≤ (fig16Block p.1).card := by
        have := fig16Block_card p.1; split_ifs at this <;> omega
      have hbi : ((H.neighborFinset p.1).biUnion fig16Block).card ≤
          ∑ j ∈ H.neighborFinset p.1, (fig16Block j).card := Finset.card_biUnion_le
      have := hsum p.1; omega
    · have hadj : H.Adj p.1 q.1 := huv.2.resolve_left hpq
      have htri : ∀ r : Fin 5, ¬ (H.Adj p.1 r ∧ H.Adj q.1 r) := fun r ⟨h1, h2⟩ ↦ by
        have hlt := bookFree_iff_forall_commonNeighbors_lt.mp hfree hadj
        have hpos : 0 < (H.neighborFinset p.1 ∩ H.neighborFinset q.1).card :=
          Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr h1, (H.mem_neighborFinset _ _).mpr h2⟩⟩
        omega
      let T := insert (none : Fig16V)
        ((fig16Block p.1).erase (some p) ∪ (fig16Block q.1).erase (some q))
      have hsub : S ⊆ T := fun w hw ↦ by
        rcases w with _ | r
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          rcases (hS (some r) hw).1.2 with hpr | hpr
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
              ⟨(hS _ hw).1.1.symm, fig16Block_mem.mpr hpr.symm⟩)
          · rcases (hS (some r) hw).2.2 with hqr | hqr
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨(hS _ hw).2.1.symm, fig16Block_mem.mpr hqr.symm⟩)
            · exact False.elim (htri r.1 ⟨hpr, hqr⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hun := Finset.card_union_le
        ((fig16Block p.1).erase (some p)) ((fig16Block q.1).erase (some q))
      rw [Finset.card_erase_of_mem (fig16Block_mem.mpr rfl),
        Finset.card_erase_of_mem (fig16Block_mem.mpr rfl)] at hun
      have hp := fig16Block_card p.1; have hq := fig16Block_card q.1
      split_ifs at hp hq with hp0 hq0
      · exact False.elim (hpq (hp0.trans hq0.symm))
      all_goals omega

private lemma fig16_avoid (f : Copy (bookGraph 14) (⊤ : SimpleGraph Fig16V))
    (hf : fig16Coloring.UsesAtMostColors f 2) : False := by
  classical
  obtain ⟨a, b, hab, huv, hadj⟩ := usesAtMostColors_two_fin_three f hf
  let S : Finset Fig16V := Finset.univ.image (fun j : Fin 14 ↦ f (.inr j))
  have hS_card : S.card = 14 := (Finset.card_image_of_injective _
    (fun _ _ h ↦ Sum.inr.inj (f.injective h))).trans (Finset.card_fin 14)
  have hS : ∀ w ∈ S, (fig16Coloring.labelGraph a ⊔ fig16Coloring.labelGraph b).Adj
      (f (.inl 0)) w ∧
      (fig16Coloring.labelGraph a ⊔ fig16Coloring.labelGraph b).Adj (f (.inl 1)) w :=
    fun w hw ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; exact hadj j
  have h02 : ∀ u v : Fig16V,
      (fig16Coloring.labelGraph 0 ⊔ fig16Coloring.labelGraph 2).Adj u v →
      fig16Adj paleyFive u v := fun u v h ↦ by
    rcases (sup_adj ..).mp h with h' | h' <;>
      obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp h' <;>
      rw [fig16Coloring_get hne] at hc <;>
      refine ⟨hne, ?_⟩ <;> rcases u with _ | p <;> rcases v with _ | q
    · trivial
    · trivial
    · trivial
    · exact Or.inr (fig16Color_some_eq_zero hc).2
    · trivial
    · trivial
    · trivial
    · exact Or.inl (fig16Color_some_eq_two hc)
  have h12 : ∀ u v : Fig16V,
      (fig16Coloring.labelGraph 1 ⊔ fig16Coloring.labelGraph 2).Adj u v →
      fig16Adj paleyFiveᶜ u v := fun u v h ↦ by
    rcases (sup_adj ..).mp h with h' | h' <;>
      obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp h' <;>
      rw [fig16Coloring_get hne] at hc <;>
      refine ⟨hne, ?_⟩ <;> rcases u with _ | p <;> rcases v with _ | q
    · trivial
    · trivial
    · trivial
    · exact Or.inr ((compl_adj ..).mpr (fig16Color_some_eq_one hc))
    · trivial
    · trivial
    · trivial
    · exact Or.inl (fig16Color_some_eq_two hc)
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 : ∀ u v : Fig16V,
        (fig16Coloring.labelGraph 0 ⊔ fig16Coloring.labelGraph 1).Adj u v →
        ∃ p q : Fig16Sub, p.1 ≠ q.1 ∧ u = some p ∧ v = some q := fun u v h ↦ by
      rcases (sup_adj ..).mp h with h' | h' <;>
        obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp h' <;>
        rw [fig16Coloring_get hne] at hc <;>
        rcases u with _ | p <;> rcases v with _ | q
      · simp [fig16Color] at hc
      · simp [fig16Color] at hc
      · simp [fig16Color] at hc
      · exact ⟨p, q, (fig16Color_some_eq_zero hc).1, rfl, rfl⟩
      · simp [fig16Color] at hc
      · simp [fig16Color] at hc
      · simp [fig16Color] at hc
      · exact ⟨p, q, (fig16Color_some_eq_one hc).1, rfl, rfl⟩
    obtain ⟨p, q, hpq, hu, hv⟩ := h01 _ _ huv
    have hsub : S ⊆ (Finset.univ.erase none) \ (fig16Block p.1 ∪ fig16Block q.1) :=
      fun w hw ↦ by
      obtain ⟨h1, h2⟩ := hS w hw
      rw [hu] at h1; rw [hv] at h2
      obtain ⟨p₁, r₁, hr1, hpp1, rfl⟩ := h01 _ _ h1
      obtain ⟨q₂, r₂, hr2, hqq2, heq2⟩ := h01 _ _ h2
      have hp1 : p₁ = p := (Option.some.inj hpp1).symm
      have hq2 : q₂ = q := (Option.some.inj hqq2).symm
      have hr : r₂ = r₁ := (Option.some.inj heq2).symm
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
      simp only [Finset.mem_union, fig16Block_mem]
      rintro (h | h)
      · exact hr1 (by rw [hp1, h])
      · exact hr2 (by rw [hq2, hr, h])
    have hdisj : Disjoint (fig16Block p.1) (fig16Block q.1) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rcases w with _ | r
        · exact fig16Block_notMem_none _ hw1
        · exact hpq ((fig16Block_mem.mp hw1).symm.trans (fig16Block_mem.mp hw2))
    have hsub_u : fig16Block p.1 ∪ fig16Block q.1 ⊆ Finset.univ.erase none := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun h ↦ by
        subst h; exact (Finset.mem_union.mp hw).elim (fig16Block_notMem_none _)
          (fig16Block_notMem_none _), Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_erase_of_mem (Finset.mem_univ none),
      Finset.card_univ, fig16_card, Finset.card_union_of_disjoint hdisj] at hle
    have hp := fig16Block_card p.1; have hq := fig16Block_card q.1
    split_ifs at hp hq <;> omega
  · have := fig16_zero_two_card_le paleyFive bookFree_paleyFive fig16Block_sum_paley
      (h02 _ _ huv) fun w hw ↦ ⟨h02 _ _ (hS w hw).1, h02 _ _ (hS w hw).2⟩
    omega
  · have := fig16_zero_two_card_le paleyFiveᶜ bookFree_compl_paleyFive
      fig16Block_sum_paley_compl (h12 _ _ huv) fun w hw ↦
      ⟨h12 _ _ (hS w hw).1, h12 _ _ (hS w hw).2⟩
    omega

private lemma fin_two_eq_of_ne_right {a b c : Fin 2} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma sort_four_blocks_fin {m : ℕ} (block : Fin m → Fin 4) :
    ∃ i₁ i₂ i₃ i₄ : Fin 4,
      (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄) ∧
      (blockFiber block i₄).card ≤ (blockFiber block i₃).card ∧
      (blockFiber block i₃).card ≤ (blockFiber block i₂).card ∧
      (blockFiber block i₂).card ≤ (blockFiber block i₁).card ∧
      (blockFiber block i₁).card + (blockFiber block i₂).card +
        (blockFiber block i₃).card + (blockFiber block i₄).card = m ∧
      (∀ i : Fin 4, (blockFiber block i).card ≤ (blockFiber block i₁).card) := by
  let τ := Tuple.sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  have hmono := Tuple.monotone_sort (fun i : Fin 4 ↦ (blockFiber block i).card)
  refine ⟨τ 3, τ 2, τ 1, τ 0,
    ⟨τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
     τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide)⟩,
    hmono (by decide : (0 : Fin 4) ≤ 1), hmono (by decide : (1 : Fin 4) ≤ 2),
    hmono (by decide : (2 : Fin 4) ≤ 3), ?_, fun i ↦ ?_⟩
  · have h4 : (∑ a : Fin 4, (blockFiber block (τ a)).card) =
        (blockFiber block (τ 0)).card + (blockFiber block (τ 1)).card +
          (blockFiber block (τ 2)).card + (blockFiber block (τ 3)).card := by
      simp [Fin.sum_univ_four, add_assoc]
    have hperm := Equiv.sum_comp τ (fun i ↦ (blockFiber block i).card)
    have htot := sum_card_blockFiber_eq block
    rw [Fintype.card_fin] at htot; linarith
  · rw [← τ.apply_symm_apply i]; exact hmono (Fin.le_last (τ.symm i))

private lemma uniform_pair_fin_three (B : TopEdgeLabeling (Fin 4) (Fin 2))
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ (a b₁ b₂ : Fin 4) (hab₁ : a ≠ b₁) (hab₂ : a ≠ b₂) (_ : b₁ ≠ b₂) (d : Fin 2),
      ({a, b₁, b₂} : Finset (Fin 4)) = {i, j, k} ∧ B.get a b₁ hab₁ = d ∧ B.get a b₂ hab₂ = d := by
  by_cases h1 : B.get i j hij = B.get i k hik
  · exact ⟨i, j, k, hij, hik, hjk, B.get i j hij, rfl, rfl, h1.symm⟩
  by_cases h2 : B.get j i hij.symm = B.get j k hjk
  · exact ⟨j, i, k, hij.symm, hjk, hik, B.get j i hij.symm, by ext; simp; tauto, rfl, h2.symm⟩
  rw [EdgeLabeling.get_comm i j hij.symm] at h2
  have hki : B.get k i hik.symm = B.get k j hjk.symm := by
    rw [EdgeLabeling.get_comm i k hik.symm, EdgeLabeling.get_comm j k hjk.symm]
    exact fin_two_eq_of_ne_right (Ne.symm h1) (Ne.symm h2)
  exact ⟨k, i, j, hik.symm, hjk.symm, hij, B.get k i hik.symm, by ext; simp; tauto, rfl, hki.symm⟩

private lemma four_blocks_fourteen (C : TopEdgeLabeling (Fin 23) (Fin 3))
    {block : Fin 23 → Fin 4} {c₀ c₁ : Fin 3} {B : TopEdgeLabeling (Fin 4) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) :
    ∃ f : Copy (bookGraph 14) (⊤ : SimpleGraph (Fin 23)), C.UsesAtMostColors f 2 := by
  classical
  obtain ⟨i₁, i₂, i₃, i₄, hdisj, hk43, hk32, hk21, hsum, hmax⟩ := sort_four_blocks_fin block
  rcases hdisj with ⟨hi12, hi13, hi14, hi23, hi24, hi34⟩
  have get_mem : ∀ {u v : Fin 23} (h : u ≠ v), block u ≠ block v →
      C.get u v h = c₀ ∨ C.get u v h = c₁ := fun h hb ↦ by
    rw [hP.get_eq h hb]; split_ifs <;> simp
  by_cases hcase1 : 14 ≤ (blockFiber block i₁).card + (blockFiber block i₂).card
  · obtain ⟨u, hu⟩ := hP.blockFiber_nonempty i₃; obtain ⟨v, hv⟩ := hP.blockFiber_nonempty i₄
    have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
    have huv : u ≠ v := fun h ↦ hi34 (hbu.symm.trans (h ▸ hbv))
    have hS : (blockFiber block i₁ ∪ blockFiber block i₂).card =
        (blockFiber block i₁).card + (blockFiber block i₂).card :=
      Finset.card_union_of_disjoint (disjoint_blockFiber block hi12)
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv (hS ▸ hcase1)
      (get_mem huv (by rw [hbu, hbv]; exact hi34)) fun w hw ↦ ?_
    have hbw : block w = i₁ ∨ block w = i₂ := (Finset.mem_union.mp hw).elim
      (fun h ↦ Or.inl (mem_blockFiber.mp h)) (fun h ↦ Or.inr (mem_blockFiber.mp h))
    have hw3 : block w ≠ i₃ := hbw.elim (fun h ↦ h ▸ hi13) (fun h ↦ h ▸ hi23)
    have hw4 : block w ≠ i₄ := hbw.elim (fun h ↦ h ▸ hi14) (fun h ↦ h ▸ hi24)
    have huw : u ≠ w := fun h ↦ hw3 (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hw4 (h ▸ hbv)
    exact ⟨huw, hvw, get_mem huw (by rw [hbu]; exact hw3.symm),
      get_mem hvw (by rw [hbv]; exact hw4.symm)⟩
  have hk1_le : (blockFiber block i₁).card ≤ 8 := by omega
  have hk4_ge : 2 ≤ (blockFiber block i₄).card := by omega
  have h123_ge : 18 ≤ (blockFiber block i₁).card + (blockFiber block i₂).card +
      (blockFiber block i₃).card := by omega
  by_cases hc01 : c₀ = c₁
  · obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) hk4_ge)
    have hbu := mem_blockFiber.mp hu; have hbv := mem_blockFiber.mp hv
    let S : Finset (Fin 23) := Finset.univ \ blockFiber block i₄
    have hS_card : 14 ≤ S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS_card
      (c₁ := c₀) (c₂ := C.get u v huv) (Or.inr rfl) fun w hw ↦ ?_
    have hbw : block w ≠ i₄ := fun h ↦ (Finset.mem_sdiff.mp hw).2 (mem_blockFiber.mpr h)
    have huw : u ≠ w := fun h ↦ hbw (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hbw (h ▸ hbv)
    exact ⟨huw, hvw,
      Or.inl (by rw [hP.get_eq huw (by rw [hbu]; exact hbw.symm)]; split_ifs <;> simp [hc01]),
      Or.inl (by rw [hP.get_eq hvw (by rw [hbv]; exact hbw.symm)]; split_ifs <;> simp [hc01])⟩
  by_cases hex : ∃ (i : Fin 4) (u v : Fin 23) (huv : u ≠ v),
      block u = i ∧ block v = i ∧ (C.get u v huv = c₀ ∨ C.get u v huv = c₁)
  · obtain ⟨i, u, v, huv, hbu, hbv, hcuv⟩ := hex
    let S : Finset (Fin 23) := Finset.univ \ blockFiber block i
    have hS_card : 14 ≤ S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hmax i; omega
    refine exists_copy_bookGraph_usesAtMostColors_two_of_finset huv hS_card hcuv fun w hw ↦ ?_
    have hbw : block w ≠ i := fun h ↦ (Finset.mem_sdiff.mp hw).2 (mem_blockFiber.mpr h)
    have huw : u ≠ w := fun h ↦ hbw (h ▸ hbu); have hvw : v ≠ w := fun h ↦ hbw (h ▸ hbv)
    exact ⟨huw, hvw, get_mem huw (by rw [hbu]; exact hbw.symm),
      get_mem hvw (by rw [hbv]; exact hbw.symm)⟩
  push Not at hex
  have hc2_ex : ∃ c₂ : Fin 3, c₂ ≠ c₀ ∧ c₂ ≠ c₁ ∧ ∀ x : Fin 3, x ≠ c₀ → x ≠ c₁ → x = c₂ := by
    fin_cases c₀ <;> fin_cases c₁ <;> first | exact absurd rfl hc01 | decide
  obtain ⟨c₂, _, _, hc2_uniq⟩ := hc2_ex
  obtain ⟨a, b₁, b₂, hab₁, hab₂, hb₁₂, d, hset, hd₁, hd₂⟩ :=
    uniform_pair_fin_three B i₁ i₂ i₃ hi12 hi13 hi23
  have ha_two : 2 ≤ (blockFiber block a).card := by
    have hmem : a ∈ ({i₁, i₂, i₃} : Finset (Fin 4)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> omega
  have hsum_set : (blockFiber block a).card + (blockFiber block b₁).card +
      (blockFiber block b₂).card =
      (blockFiber block i₁).card + (blockFiber block i₂).card + (blockFiber block i₃).card := by
    have hsub : ∑ q ∈ ({a, b₁, b₂} : Finset (Fin 4)), (blockFiber block q).card =
        ∑ q ∈ ({i₁, i₂, i₃} : Finset (Fin 4)), (blockFiber block q).card := by rw [hset]
    rw [Finset.sum_insert (by simp [hab₁, hab₂]), Finset.sum_pair hb₁₂,
      Finset.sum_insert (by simp [hi12, hi13]), Finset.sum_pair hi23] at hsub
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) ha_two)
  have hbx := mem_blockFiber.mp hx; have hby := mem_blockFiber.mp hy
  let Pa : Finset (Fin 23) := ((blockFiber block a).erase x).erase y
  let S : Finset (Fin 23) := blockFiber block b₁ ∪ blockFiber block b₂ ∪ Pa
  have hdisj_Pa : Disjoint (blockFiber block b₁ ∪ blockFiber block b₂) Pa :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have hwa := mem_blockFiber.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2))
      exact (Finset.mem_union.mp hw1).elim
        (fun h ↦ hab₁ (hwa.symm.trans (mem_blockFiber.mp h)))
        (fun h ↦ hab₂ (hwa.symm.trans (mem_blockFiber.mp h)))
  have hS_card : 14 ≤ S.card := by
    rw [Finset.card_union_of_disjoint hdisj_Pa,
      Finset.card_union_of_disjoint (disjoint_blockFiber block hb₁₂),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx, Nat.sub_sub]
    omega
  refine exists_copy_bookGraph_usesAtMostColors_two_of_finset hxy hS_card
    (c₁ := c₂) (c₂ := if d = 0 then c₀ else c₁)
    (Or.inl (hc2_uniq _ (hex a x y hxy hbx hby).1 (hex a x y hxy hbx hby).2)) fun w hw ↦ ?_
  rcases Finset.mem_union.mp hw with hw12 | hwPa
  · have hbw : block w = b₁ ∨ block w = b₂ := (Finset.mem_union.mp hw12).elim
      (fun h ↦ Or.inl (mem_blockFiber.mp h)) (fun h ↦ Or.inr (mem_blockFiber.mp h))
    have hwa : block w ≠ a := hbw.elim (fun h ↦ h ▸ hab₁.symm) (fun h ↦ h ▸ hab₂.symm)
    have hxw : x ≠ w := fun h ↦ hwa (h ▸ hbx); have hyw : y ≠ w := fun h ↦ hwa (h ▸ hby)
    have hB : ∀ (z : Fin 23) (hbz : block z = a), z ≠ w →
        B.get (block z) (block w) (by rw [hbz]; exact hwa.symm) = d := fun z hbz _ ↦ by
      rcases hbw with h1 | h2
      · rw [← hd₁]; subst hbz h1; rfl
      · rw [← hd₂]; subst hbz h2; rfl
    refine ⟨hxw, hyw, Or.inr ?_, Or.inr ?_⟩
    · rw [hP.get_eq hxw (by rw [hbx]; exact hwa.symm), hB x hbx hxw]
    · rw [hP.get_eq hyw (by rw [hby]; exact hwa.symm), hB y hby hyw]
  · have hyw' := (Finset.mem_erase.mp hwPa).1
    have hxw' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwPa)).1
    have hbw : block w = a :=
      mem_blockFiber.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwPa))
    exact ⟨hxw'.symm, hyw'.symm,
      Or.inl (hc2_uniq _ (hex a x w hxw'.symm hbx hbw).1 (hex a x w hxw'.symm hbx hbw).2),
      Or.inl (hc2_uniq _ (hex a y w hyw'.symm hby hbw).1 (hex a y w hyw'.symm hby hbw).2)⟩

/-! ### 3. Exact Weakened Gallai–Ramsey Numbers `B_{14}` and `B_{15}` -/

/-- `gr^3_2(B_{14}) = 23`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_fourteen :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 14) = 23 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    classical
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC (by decide)
    have hP := hmin.isIndexedGallaiPartition; have hk2 := hP.two_le
    have hk3 := hmin.card_ne_three
    rcases (by omega : k = 2 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
    · obtain ⟨i, j, hij, hle⟩ : ∃ i j : Fin 2,
          i ≠ j ∧ (blockFiber block j).card ≤ (blockFiber block i).card := by
        by_cases h : (blockFiber block 1).card ≤ (blockFiber block 0).card
        · exact ⟨0, 1, by decide, h⟩
        · exact ⟨1, 0, by decide, by omega⟩
      by_cases hj1 : (blockFiber block j).card = 1
      · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hj1
        have hbx : block x = j := mem_blockFiber.mp (hx_eq ▸ Finset.mem_singleton_self x)
        let r : Fin 3 := if B.get 0 1 (by decide) = 0 then c₀ else c₁
        have hx_star : ∀ (y : Fin 23) (hy : x ≠ y), C.get x y hy = r := fun y hy ↦ by
          have hby : block y ≠ j := fun h ↦
            hy (Finset.mem_singleton.mp (hx_eq ▸ mem_blockFiber.mpr h)).symm
          exact isGallaiPartition_two_get_eq hP hy (by rw [hbx]; exact hby.symm)
        refine exists_copy_bookGraph_of_star_two_blocks_cases (by decide) (by decide) (by decide)
          (by decide) C hC x r hx_star fun block' _ _ _ hP' i' _ hij' _ hi14 _ hsum ↦ by
            by_cases hi11 : (blockFiber block' i').card = 11
            · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx_star hP' hij'
                (a := 2) (b := 3) (by rw [edgeRamseyNumber₂_bookGraph_two_three]; omega)
                (by omega) (by omega)
            · by_cases hi12 : (blockFiber block' i').card = 12
              · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx_star hP' hij'
                  (a := 2) (b := 2) (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega)
                  (by omega) (by omega)
              · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx_star hP' hij'
                  (a := 1) (b := 1) (by rw [edgeRamseyNumber₂_bookGraph_one_one]; omega)
                  (by omega) (by omega)
      · have hj2 : 2 ≤ (blockFiber block j).card := by
          have := Finset.card_pos.mpr (hP.blockFiber_nonempty j); omega
        by_cases hi_ge : 14 ≤ (blockFiber block i).card
        · exact exists_copy_bookGraph_usesAtMostColors_two_of_isGallaiPartition_two hP hij hi_ge hj2
        · have hsum : (blockFiber block i).card + (blockFiber block j).card = 23 := by
            simpa [Fintype.card_fin] using card_blockFiber_two_sum block hij
          exact exists_copy_bookGraph_of_two_blocks_ramsey hP hij (a := 2) (b := 2)
            (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega) (by omega) (by omega)
    · exact four_blocks_fourteen C hP
    · exact exists_copy_bookGraph_usesAtMostColors_two_of_gt C hP
        (lt_of_lt_of_le (by decide) (Nat.mul_le_mul_right _ hk5))
  · have hlt := lt_weakenedGallaiRamseyNumber_of_avoid_fintype (by decide : 1 ≤ 2)
      fig16Coloring fig16Coloring_isGallai fig16_avoid
    rw [fig16_card] at hlt; exact hlt

/-- `gr^3_2(B_{15}) = 25`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_fifteen :
    weakenedGallaiRamseyNumber 3 2 (bookGraph 15) = 25 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    refine exists_copy_bookGraph_of_upper_two_blocks_cases (by decide) (by decide) (by decide)
      (by decide) (by decide) C hC
      (fun _ _ _ _ hP _ _ hij _ _ _ hsum ↦ exists_copy_bookGraph_of_two_blocks_ramsey hP hij
        (a := 2) (b := 2) (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega)
        (by omega) (by omega))
      fun _ _ hx block _ _ _ hP i _ hij _ _ _ hsum ↦ by
        by_cases hi12 : (blockFiber block i).card = 12
        · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 2) (b := 3)
            (by rw [edgeRamseyNumber₂_bookGraph_two_three]; omega) (by omega) (by omega)
        · exact exists_copy_bookGraph_of_star_two_blocks_ramsey hx hP hij (a := 2) (b := 2)
            (by rw [edgeRamseyNumber₂_bookGraph_two_two]; omega) (by omega) (by omega)
  · obtain ⟨C₁, hb₁, hs₁⟩ := exists_twoColoring_paleyThirteen_sub (k := 12) (by decide)
    exact redBlowup_lower_bound (k₁ := 12) (k₂ := 12) (a₁ := 3) (a₂ := 3) (d₁ := 6) (d₂ := 6)
      (by decide) (by decide) (by decide) C₁ C₁ hb₁ hb₁
      (fun i ↦ hs₁ i _ le_rfl) (fun i ↦ hs₁ i _ le_rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2608_12673
