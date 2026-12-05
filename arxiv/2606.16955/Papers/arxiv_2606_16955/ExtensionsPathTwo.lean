module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.ExtensionsPathTwoHelpers

/-!
# `P₂`-Attached Extensions of Conform Systems (`lem:extend-family`)

Preservation of `n`-conformity under adding a single copy `φ'` intersecting a covering `n`-conform
system `(B, ℬ)` in a `2`-edge path `x - y - z`, with distances measured in `B - y`
(`lem:extend-family` of Section 3.1 of `arXiv:2606.16955`).
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-- Extending an `n`-conform `F`-system `(B, ℬ)` covering `B` by a copy `φ'` intersecting `B`
in a `2`-edge path `x - y - z` satisfying the distance condition in `B - y` preserves
`n`-conformity (`lem:extend-family`). -/
theorem isConform_extend_P2 {W V : Type*} [LinearOrder W] [LinearOrder V]
    {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {ℬ : Set (W ↪o V)} {φ' : W ↪o V} {n : ℕ}
    [Finite W] [Finite B.verts]
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hcover : ∀ w ∈ B.verts, ∃ φ ∈ ℬ, w ∈ Set.range φ)
    {x y z : V} (hxyB : B.Adj x y) (hyzB : B.Adj y z)
    (hdist : ∀ φ ∈ ℬ,
      max (3 : ℕ∞) ((n + 1 : ℕ) : ℕ∞) ≤
        subgraphEdistSet (B.induce (B.verts \ {y})) {x} (Set.range φ \ {y}) +
          subgraphEdistSet (B.induce (B.verts \ {y})) {z} (Set.range φ \ {y}))
    (hinter : Set.range φ' ∩ B.verts = {x, y, z})
    (hxyF' : (copySubgraph F φ').Adj x y) (hyzF' : (copySubgraph F φ').Adj y z) :
    (∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ copySubgraph F φ') F φ) ∧
      IsConform F (B ⊔ copySubgraph F φ').coe
        (copySet (B ⊔ copySubgraph F φ') F (insert φ' ℬ)) n := by
  classical
  let F' := copySubgraph F φ'
  let By := B.induce (B.verts \ {y})
  have hxy : x ≠ y := B.adj_sub hxyB
  have hyz : y ≠ z := B.adj_sub hyzB
  have hxB : x ∈ B.verts := hxyB.fst_mem
  have hyB : y ∈ B.verts := hxyB.snd_mem
  have hzB : z ∈ B.verts := hyzB.snd_mem
  have hxBy : x ∈ By.verts := ⟨hxB, hxy⟩
  have hzBy : z ∈ By.verts := ⟨hzB, hyz.symm⟩
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨φ, hφ, hxφ⟩ := hcover x hxB
    have h0 := subgraphEdistSet_eq_zero_of_mem_inter (B := By) (X := {x})
      (Y := Set.range φ \ {y}) hxBy (Set.mem_singleton x) ⟨hxφ, hxy⟩
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet By {x} (Set.range φ \ {y}) +
        subgraphEdistSet By {x} (Set.range φ \ {y}) := (le_max_left _ _).trans (hdist φ hφ)
    rw [h0] at hge
    exact not_lt_of_ge hge (by decide)
  have hno_xzB : ¬ B.Adj x z := by
    intro hadj
    obtain ⟨φ, hφ, hxφ⟩ := hcover x hxB
    have h0 := subgraphEdistSet_eq_zero_of_mem_inter (B := By) (X := {x})
      (Y := Set.range φ \ {y}) hxBy (Set.mem_singleton x) ⟨hxφ, hxy⟩
    have hadj_By : By.coe.Adj ⟨z, hzBy⟩ ⟨x, hxBy⟩ := ⟨hzBy, hxBy, hadj.symm⟩
    have h1 : subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ 1 :=
      subgraphEdistSet_le_length (B := By) (X := {z}) (Y := Set.range φ \ {y})
        (x := ⟨z, hzBy⟩) (y := ⟨x, hxBy⟩) (Set.mem_singleton z) ⟨hxφ, hxy⟩ hadj_By.toWalk
    have hle : subgraphEdistSet By {x} (Set.range φ \ {y}) +
        subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ 1 := by simpa [h0] using h1
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet By {x} (Set.range φ \ {y}) +
        subgraphEdistSet By {z} (Set.range φ \ {y}) := (le_max_left _ _).trans (hdist φ hφ)
    exact not_lt_of_ge (hge.trans hle) (by decide)
  have hno_both : ∀ φ ∈ ℬ, ¬ (x ∈ Set.range φ ∧ z ∈ Set.range φ) := by
    rintro φ hφ ⟨hxφ, hzφ⟩
    have h0x := subgraphEdistSet_eq_zero_of_mem_inter (B := By) (X := {x})
      (Y := Set.range φ \ {y}) hxBy (Set.mem_singleton x) ⟨hxφ, hxy⟩
    have h0z := subgraphEdistSet_eq_zero_of_mem_inter (B := By) (X := {z})
      (Y := Set.range φ \ {y}) hzBy (Set.mem_singleton z) ⟨hzφ, hyz.symm⟩
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet By {x} (Set.range φ \ {y}) +
        subgraphEdistSet By {z} (Set.range φ \ {y}) := (le_max_left _ _).trans (hdist φ hφ)
    rw [h0x, h0z] at hge
    exact not_lt_of_ge hge (by decide)
  have hno_common_nbr : ∀ w ∈ B.verts \ {x, y, z}, ¬ (B.Adj x w ∧ B.Adj z w) := by
    rintro w ⟨hwB, hw_not⟩ ⟨hxw, hzw⟩
    have hwy : w ≠ y := fun h => hw_not (Or.inr (Or.inl h))
    have hwBy : w ∈ By.verts := ⟨hwB, hwy⟩
    obtain ⟨φ, hφ, hwφ⟩ := hcover w hwB
    have hadj1 : By.coe.Adj ⟨x, hxBy⟩ ⟨w, hwBy⟩ := ⟨hxBy, hwBy, hxw⟩
    have hadj2 : By.coe.Adj ⟨z, hzBy⟩ ⟨w, hwBy⟩ := ⟨hzBy, hwBy, hzw⟩
    have h1 : subgraphEdistSet By {x} (Set.range φ \ {y}) ≤ 1 :=
      subgraphEdistSet_le_length (B := By) (X := {x}) (Y := Set.range φ \ {y})
        (x := ⟨x, hxBy⟩) (y := ⟨w, hwBy⟩) (Set.mem_singleton x) ⟨hwφ, hwy⟩ hadj1.toWalk
    have h2 : subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ 1 :=
      subgraphEdistSet_le_length (B := By) (X := {z}) (Y := Set.range φ \ {y})
        (x := ⟨z, hzBy⟩) (y := ⟨w, hwBy⟩) (Set.mem_singleton z) ⟨hwφ, hwy⟩ hadj2.toWalk
    have hle : subgraphEdistSet By {x} (Set.range φ \ {y}) +
        subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ 2 :=
      (add_le_add h1 h2).trans_eq one_add_one_eq_two
    have hge : (3 : ℕ∞) ≤ subgraphEdistSet By {x} (Set.range φ \ {y}) +
        subgraphEdistSet By {z} (Set.range φ \ {y}) := (le_max_left _ _).trans (hdist φ hφ)
    exact not_lt_of_ge (hge.trans hle) (by decide)
  have hindF' : ∀ u v : V, u ∈ F'.verts → v ∈ F'.verts → (B ⊔ F').Adj u v → F'.Adj u v := by
    intro u v hu hv hadj
    rcases hadj with hBuv | hFuv
    · have hu_inter : u ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hu, hBuv.fst_mem⟩
      have hv_inter : v ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hv, hBuv.snd_mem⟩
      have hne : u ≠ v := B.adj_sub hBuv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_inter hv_inter
      rcases hu_inter with rfl | rfl | rfl <;> rcases hv_inter with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hxyF'
      · exact (hno_xzB hBuv).elim
      · exact hxyF'.symm
      · exact (hne rfl).elim
      · exact hyzF'
      · exact (hno_xzB hBuv.symm).elim
      · exact hyzF'.symm
      · exact (hne rfl).elim
    · exact hFuv
  have hIndExt : ∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ F') F φ := by
    rintro φ (rfl | hφ)
    · refine ⟨fun w => Or.inr (Set.mem_range_self w), fun u v => ?_⟩
      exact ⟨fun h => (copySubgraph_adj_apply F φ u v).mp
        (hindF' (φ u) (φ v) (Set.mem_range_self u) (Set.mem_range_self v) h),
        fun h => Or.inr ((copySubgraph_adj_apply F φ u v).mpr h)⟩
    · refine ⟨fun w => Or.inl ((hB φ hφ).mem_verts w), fun u v => ?_⟩
      refine ⟨fun h => ((hB φ hφ).map_adj_iff u v).mp ?_,
        fun h => Or.inl (((hB φ hφ).map_adj_iff u v).mpr h)⟩
      rcases h with hBuv | hFuv
      · exact hBuv
      · have hu_inter : φ u ∈ ({x, y, z} : Set V) :=
          hinter ▸ ⟨hFuv.fst_mem, (hB φ hφ).mem_verts u⟩
        have hv_inter : φ v ∈ ({x, y, z} : Set V) :=
          hinter ▸ ⟨hFuv.snd_mem, (hB φ hφ).mem_verts v⟩
        have hne : φ u ≠ φ v := F'.adj_sub hFuv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_inter hv_inter
        rcases hu_inter with h1 | h1 | h1 <;> rcases hv_inter with h2 | h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · exact h1 ▸ h2 ▸ hxyB
        · exact (hno_both φ hφ ⟨h1 ▸ Set.mem_range_self u, h2 ▸ Set.mem_range_self v⟩).elim
        · exact h1 ▸ h2 ▸ hxyB.symm
        · exact (hne (h1.trans h2.symm)).elim
        · exact h1 ▸ h2 ▸ hyzB
        · exact (hno_both φ hφ ⟨h2 ▸ Set.mem_range_self v, h1 ▸ Set.mem_range_self u⟩).elim
        · exact h1 ▸ h2 ▸ hyzB.symm
        · exact (hne (h1.trans h2.symm)).elim
  have hcleanB : ∀ φ₁ ∈ ℬ, ∀ φ₂ ∈ ℬ, φ₁ ≠ φ₂ →
      HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ₁) (Set.range φ₂) :=
    fun φ₁ h1 φ₂ h2 h12 => hasCleanIntersection_spanningCoe_of_le le_sup_left
      (hasCleanIntersection_spanningCoe_of_conform hB hconf h1 h2 h12)
  have hclean_cross : ∀ φ ∈ ℬ,
      HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ) (Set.range φ') := by
    intro φ hφ
    have hsub : Set.range φ ∩ Set.range φ' ⊆ ({x, y, z} : Set V) := by
      intro w ⟨hw1, hw2⟩
      exact hinter ▸ ⟨hw2, (hB φ hφ).range_subset hw1⟩
    by_cases hxφ : x ∈ Set.range φ
    · have hsub1 : Set.range φ ∩ Set.range φ' ⊆ {x, y} ∩ {x, y} := by
        intro w hw
        rw [Set.inter_self]
        have hw' := hsub hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
        rcases hw' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hno_both φ hφ ⟨hxφ, hw.1⟩).elim
      exact hasCleanIntersection_of_inter_subset hsub1
        (Or.inr ⟨x, y, Or.inl hxyB, Set.inter_self _⟩)
    · have hsub2 : Set.range φ ∩ Set.range φ' ⊆ {y, z} ∩ {y, z} := by
        intro w hw
        rw [Set.inter_self]
        have hw' := hsub hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
        rcases hw' with rfl | rfl | rfl
        · exact (hxφ hw.1).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hasCleanIntersection_of_inter_subset hsub2
        (Or.inr ⟨y, z, Or.inl hyzB, Set.inter_self _⟩)
  refine ⟨hIndExt, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (i) Clean intersections
    intro f₁ hf₁ f₂ hf₂ hne
    rw [mem_copySet_iff] at hf₁ hf₂
    have hneφ : f₁.valOrderEmbedding ≠ f₂.valOrderEmbedding :=
      fun h => hne (OrderedIndCopy.valOrderEmbedding_injective h)
    rw [hasCleanIntersection_coe_iff, ← f₁.range_valOrderEmbedding,
      ← f₂.range_valOrderEmbedding]
    rcases hf₁ with h1 | h1 <;> rcases hf₂ with h2 | h2
    · exact (hneφ (h1.trans h2.symm)).elim
    · rw [h1]; exact (hclean_cross _ h2).symm
    · rw [h2]; exact hclean_cross _ h1
    · exact hcleanB _ h1 _ h2 hneφ
  · -- (ii) Clique number
    have : Finite (B ⊔ F').verts := by
      change Finite ↑(B.verts ∪ F'.verts)
      exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp ‹_›)
        (Set.finite_coe_iff.mp (finite_copySubgraph_verts F φ')))
    refine le_antisymm ?_
      (cliqueNum_le_of_hom
        (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding.toHom)
    obtain ⟨t, ht⟩ := (B ⊔ F').coe.exists_isNClique_cliqueNum
    rw [← ht.card_eq]
    by_cases hsubB : ∀ v ∈ t, v.1 ∈ B.verts
    · by_cases hboth : (∃ u ∈ t, u.1 = x) ∧ (∃ v ∈ t, v.1 = z)
      · obtain ⟨⟨u, hu, hux⟩, ⟨v, hv, hvz⟩⟩ := hboth
        have hsubF' : ∀ w ∈ t, w.1 ∈ F'.verts := by
          intro w hw
          by_contra hwF'
          have hw_not_inter : w.1 ∉ ({x, y, z} : Set V) := by
            intro hm
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            apply hwF'
            rcases hm with rfl | rfl | rfl
            · exact hxyF'.fst_mem
            · exact hxyF'.snd_mem
            · exact hyzF'.snd_mem
          have hwu : w ≠ u := fun h => hw_not_inter (Or.inl (hux ▸ congrArg Subtype.val h))
          have hwv : w ≠ v := fun h => hw_not_inter (Or.inr (Or.inr (hvz ▸ congrArg Subtype.val h)))
          have hadj1 : B.Adj u.1 w.1 := (ht.isClique hu hw hwu.symm).resolve_right
            (fun h => hwF' h.snd_mem)
          have hadj2 : B.Adj v.1 w.1 := (ht.isClique hv hw hwv.symm).resolve_right
            (fun h => hwF' h.snd_mem)
          exact hno_common_nbr w.1 ⟨hsubB w hw, hw_not_inter⟩ ⟨hux ▸ hadj1, hvz ▸ hadj2⟩
        exact clique_card_le_of_subgraph hsubF'
          (fun p hp q hq hpq => hindF' p.1 q.1 (hsubF' p hp) (hsubF' q hq) (ht.isClique hp hq hpq))
          (copySubgraph_cliqueNum F φ')
      · have hadjB : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → B.Adj p.1 q.1 := by
          intro p hp q hq hpq
          rcases ht.isClique hp hq hpq with hB' | hF'
          · exact hB'
          · have hp_inter : p.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hF'.fst_mem, hsubB p hp⟩
            have hq_inter : q.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hF'.snd_mem, hsubB q hq⟩
            have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_inter hq_inter
            rcases hp_inter with hp1 | hp1 | hp1 <;> rcases hq_inter with hq1 | hq1 | hq1
            · exact (hne (hp1.trans hq1.symm)).elim
            · exact hp1 ▸ hq1 ▸ hxyB
            · exact (hboth ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq1⟩⟩).elim
            · exact hp1 ▸ hq1 ▸ hxyB.symm
            · exact (hne (hp1.trans hq1.symm)).elim
            · exact hp1 ▸ hq1 ▸ hyzB
            · exact (hboth ⟨⟨q, hq, hq1⟩, ⟨p, hp, hp1⟩⟩).elim
            · exact hp1 ▸ hq1 ▸ hyzB.symm
            · exact (hne (hp1.trans hq1.symm)).elim
        exact clique_card_le_of_subgraph hsubB hadjB hconf.cliqueNum_eq
    · push Not at hsubB
      obtain ⟨u, hu, huB⟩ := hsubB
      have huF' : u.1 ∈ F'.verts := u.2.resolve_left huB
      have hsubF' : ∀ v ∈ t, v.1 ∈ F'.verts := by
        intro v hv
        by_contra hvF'
        have hvne : v ≠ u := fun h => hvF' (h ▸ huF')
        rcases ht.isClique hv hu hvne with hB' | hF'
        · exact huB hB'.snd_mem
        · exact hvF' hF'.fst_mem
      exact clique_card_le_of_subgraph hsubF'
        (fun p hp q hq hpq => hindF' p.1 q.1 (hsubF' p hp) (hsubF' q hq) (ht.isClique hp hq hpq))
        (copySubgraph_cliqueNum F φ')
  · -- (iii) Odd girth
    by_cases hxzF' : F'.Adj x z
    · have hF'_tri : F'.coe.eoddGirth ≤ 3 := by
        let vx : F'.verts := ⟨x, hxyF'.fst_mem⟩
        let vy : F'.verts := ⟨y, hxyF'.snd_mem⟩
        let vz : F'.verts := ⟨z, hyzF'.snd_mem⟩
        let exy : F'.coe.Adj vx vy := hxyF'
        let eyz : F'.coe.Adj vy vz := hyzF'
        let ezx : F'.coe.Adj vz vx := hxzF'.symm
        let c : F'.coe.Walk vx vx := Walk.cons exy (Walk.cons eyz (Walk.cons ezx .nil))
        have hc_odd : Odd c.length := ⟨1, by simp [c]⟩
        have hc_len : (c.length : ℕ∞) = 3 := by simp [c]
        exact (Walk.eoddGirth_le_length_of_odd hc_odd).trans_eq hc_len
      rw [copySubgraph_eoddGirth] at hF'_tri
      exact (min_le_left _ _).trans (hF'_tri.trans (B ⊔ F').coe.three_le_eoddGirth)
    · rw [le_eoddGirth]
      intro a W₀ _ hW₀_odd
      by_cases hallB : ∀ z' ∈ W₀.support, z'.1 ∈ B.verts
      · have hindB : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → (B ⊔ F').Adj u v → B.Adj u v := by
          intro u v hu hv hadj
          rcases hadj with h1 | h2
          · exact h1
          · have hu_inter : u ∈ ({x, y, z} : Set V) := hinter ▸ ⟨h2.fst_mem, hu⟩
            have hv_inter : v ∈ ({x, y, z} : Set V) := hinter ▸ ⟨h2.snd_mem, hv⟩
            have hne : u ≠ v := F'.adj_sub h2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_inter hv_inter
            rcases hu_inter with rfl | rfl | rfl <;> rcases hv_inter with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact hxyB
            · exact (hxzF' h2).elim
            · exact hxyB.symm
            · exact (hne rfl).elim
            · exact hyzB
            · exact (hxzF' h2.symm).elim
            · exact hyzB.symm
            · exact (hne rfl).elim
        obtain ⟨w₁, hw₁len, _⟩ := walkPullSubgraph W₀ (hallB a (Walk.start_mem_support _))
          (hallB a (Walk.end_mem_support _)) (darts_adj_in_of_induced hindB W₀ hallB)
        have hw₁_odd : Odd w₁.length := by simpa [hw₁len] using hW₀_odd
        exact hconf.eoddGirth_ge.trans ((Walk.eoddGirth_le_length_of_odd hw₁_odd).trans
          (ENat.natCast_le_natCast.mpr (by omega)))
      · by_cases hallF' : ∀ z' ∈ W₀.support, z'.1 ∈ F'.verts
        · obtain ⟨w₂, hw₂len, _⟩ := walkPullSubgraph W₀ (hallF' a (Walk.start_mem_support _))
            (hallF' a (Walk.end_mem_support _)) (darts_adj_in_of_induced hindF' W₀ hallF')
          have hw₂_odd : Odd w₂.length := by simpa [hw₂len] using hW₀_odd
          have hF'_og : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ F'.coe.eoddGirth := by
            rw [copySubgraph_eoddGirth]; exact min_le_left _ _
          exact hF'_og.trans ((Walk.eoddGirth_le_length_of_odd hw₂_odd).trans
            (ENat.natCast_le_natCast.mpr (by omega)))
        · push Not at hallB hallF'
          obtain ⟨v₀, hv₀_supp, hv₀_notB⟩ := hallB
          obtain ⟨u₀, hu₀_supp, hu₀_notF'⟩ := hallF'
          let w_rot := W₀.rotate u₀ hu₀_supp
          have hw_rot_len : w_rot.length = W₀.length := Walk.length_rotate W₀ u₀ hu₀_supp
          have hw_rot_odd : Odd w_rot.length := hw_rot_len ▸ hW₀_odd
          have hv₀_rot : v₀ ∈ w_rot.support :=
            (Walk.mem_support_rotate_iff W₀ u₀ hu₀_supp).mpr hv₀_supp
          have hv₀_F' : v₀.1 ∈ F'.verts := v₀.2.resolve_left hv₀_notB
          let S : Set (B ⊔ F').verts := { z' | z'.1 ∈ F'.verts }
          rcases findFirstMem S w_rot with hno | ⟨r₀, hr₀_F', pL, pR, hpL_eq, hL⟩
          · exact (hno v₀ hv₀_rot hv₀_F').elim
          · have hr₀_B : r₀.1 ∈ B.verts := by
              have hu₀_B : u₀.1 ∈ B.verts := u₀.2.resolve_right hu₀_notF'
              exact end_mem_left_of_walk_darts pL hu₀_B (darts_in_left_of_prefix_not_right hL)
            have hr₀_inter : r₀.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hr₀_F', hr₀_B⟩
            have hr₀_rot : r₀ ∈ w_rot.support := by
              rw [hpL_eq, Walk.support_append, List.mem_append]
              exact Or.inl (Walk.end_mem_support pL)
            let w₁ := w_rot.rotate r₀ hr₀_rot
            have hw₁_len : w₁.length = W₀.length :=
              (Walk.length_rotate w_rot r₀ hr₀_rot).trans hw_rot_len
            have hw₁_odd : Odd w₁.length := hw₁_len ▸ hW₀_odd
            have hinter_verts : B.verts ∩ F'.verts = {x, y, z} := by
              rw [Set.inter_comm]; exact hinter
            obtain ⟨a', c, hc_odd, hc_le, hc_pure⟩ := p2_odd_closed_walk_reduction hxy hyz hxz
              hxyB hyzB hxyF' hyzF' hno_xzB hxzF' hinter_verts hr₀_inter w₁ hw₁_odd
            have hc_len : c.length ≤ W₀.length := hw₁_len ▸ hc_le
            rcases hc_pure with hcB | hcF'
            · have ha'B : a'.1 ∈ B.verts := by
                cases c with
                | nil =>
                  rw [Walk.length_nil] at hc_odd
                  exact absurd hc_odd Nat.not_odd_zero
                | cons h' _ =>
                  exact (hcB ⟨(_, _), h'⟩ (by rw [Walk.darts_cons]; exact List.Mem.head _)).fst_mem
              obtain ⟨c_B, hc_Blen, _⟩ := walkPullSubgraph c ha'B ha'B hcB
              have hc_Bodd : Odd c_B.length := hc_Blen ▸ hc_odd
              exact hconf.eoddGirth_ge.trans ((Walk.eoddGirth_le_length_of_odd hc_Bodd).trans
                (ENat.natCast_le_natCast.mpr (hc_Blen ▸ hc_len)))
            · have ha'F' : a'.1 ∈ F'.verts := by
                cases c with
                | nil =>
                  rw [Walk.length_nil] at hc_odd
                  exact absurd hc_odd Nat.not_odd_zero
                | cons h' _ =>
                  exact (hcF' ⟨(_, _), h'⟩
                    (by rw [Walk.darts_cons]; exact List.Mem.head _)).fst_mem
              obtain ⟨c_F', hc_F'len, _⟩ := walkPullSubgraph c ha'F' ha'F' hcF'
              have hc_F'odd : Odd c_F'.length := hc_F'len ▸ hc_odd
              have hF'_og : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ F'.coe.eoddGirth := by
                rw [copySubgraph_eoddGirth]; exact min_le_left _ _
              exact hF'_og.trans ((Walk.eoddGirth_le_length_of_odd hc_F'odd).trans
                (ENat.natCast_le_natCast.mpr (hc_F'len ▸ hc_len)))
  · -- (iv) n-inducedness
    intro f hf
    rw [mem_copySet_iff] at hf
    rcases hf with hφ | hφ
    · have hEq : f = (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective hφ
      rw [hEq]
      intro x' y' _ p _ ⟨v, hv_supp, hv_range⟩ hplen
      suffices hrec : ∀ k ≤ n, ∀ ⦃x' y' : W⦄
          (p : (B ⊔ F').coe.Walk ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy x')
            ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy y')),
          p.length = k → (∃ v ∈ p.support, v ∉ Set.range
            (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy) → F.edist x' y' < k by
        exact hrec p.length hplen p rfl ⟨v, hv_supp, hv_range⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkn x' y' p hplen ⟨v, hv_supp, hv_range⟩
        have hv_notF' : v.1 ∉ F'.verts := by
          rintro ⟨a, ha⟩
          have ha' : ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy a : V) = v.1 := ha
          exact hv_range ⟨a, Subtype.ext ha'⟩
        let S : Set (B ⊔ F').verts := { z' | z'.1 ∈ F'.verts }
        obtain ⟨b, c, hbF', hcF', pL, E, pR, hp_eq, hE_len, hv_E,
            b₁, c₁, h₁, q₁, q₂, h₂, rfl, hq₁, hq₂⟩ :=
          extractExcursion S p (Set.mem_range_self x') (Set.mem_range_self y') hv_supp hv_notF'
        have hEx := excursion_darts_in_left_of_sup (B₁ := B) (B₂ := F') (b := b) (c := c)
          (w₀ := v) (b₁ := b₁) (c₁ := c₁) (h₁ := h₁) (q₁ := q₁) (q₂ := q₂) (h₂ := h₂) hq₁ hq₂
        have hb_inter : b.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hbF', hEx.1⟩
        have hc_inter : c.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hcF', hEx.2.1⟩
        have hlen_eq : pL.length +
            ((Walk.cons h₁ q₁).append (q₂.concat h₂)).length + pR.length = p.length := by
          have hlen := congrArg Walk.length hp_eq
          simp only [Walk.length_append] at hlen ⊢
          omega
        have hshortcut_eq : b = c → F.edist x' y' < k := by
          intro hbc
          let p' := pL.append (pR.copy hbc.symm rfl)
          have hp'_lt : p'.length < k := by
            have hp'_eq : p'.length = pL.length + pR.length := by
              simp [p', Walk.length_append, Walk.length_copy]
            omega
          by_cases hsub' : ∀ w ∈ p'.support, w ∈ Set.range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy
          · exact (edist_le_length_of_support_subset_range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding
              hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
          · push Not at hsub'
            exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
              (ENat.natCast_lt_natCast.mpr hp'_lt)
        have hshortcut_adj : b ≠ c → F'.Adj b.1 c.1 → F.edist x' y' < k := by
          intro _ hF'_bc
          let hadj : (B ⊔ F').coe.Adj b c := Or.inr hF'_bc
          let p' := pL.append (hadj.toWalk.append pR)
          have hp'_lt : p'.length < k := by
            have hp'_eq : p'.length = pL.length + 1 + pR.length := by
              simp [p', Walk.length_append]; omega
            omega
          by_cases hsub' : ∀ w ∈ p'.support, w ∈ Set.range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy
          · exact (edist_le_length_of_support_subset_range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding
              hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
          · push Not at hsub'
            exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
              (ENat.natCast_lt_natCast.mpr hp'_lt)
        have hxz_contra : b.1 ≠ y → c.1 ≠ y → (b.1 = x ∧ c.1 = z) ∨ (b.1 = z ∧ c.1 = x) →
            False := by
          intro hby hcy hbxz
          have hvB : v.1 ∈ B.verts := v.2.resolve_right hv_notF'
          have hvy : v.1 ≠ y := fun h => hv_notF' (h ▸ hxyF'.snd_mem)
          obtain ⟨φ, hφ, hvφ⟩ := hcover v.1 hvB
          have hy_mem_S : ∀ u : (B ⊔ F').verts, u.1 = y → u ∈ S := fun u hu => by
            change u.1 ∈ F'.verts
            rw [hu]
            exact hxyF'.snd_mem
          have hE_darts_By : ∀ d ∈ ((Walk.cons h₁ q₁).append (q₂.concat h₂)).darts,
              By.Adj d.fst.1 d.snd.1 := by
            intro d hd
            have hBd := hEx.2.2 d hd
            have hd_fst : d.fst.1 ≠ y := by
              rw [Walk.darts_append, List.mem_append] at hd
              rcases hd with hd1 | hd2
              · rw [Walk.darts_cons, List.mem_cons] at hd1
                rcases hd1 with rfl | hdq1
                · exact hby
                · exact fun h => hq₁ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₁ hdq1)
                    (hy_mem_S d.fst h)
              · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hd2
                rcases hd2 with hdq2 | rfl
                · exact fun h => hq₂ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₂ hdq2)
                    (hy_mem_S d.fst h)
                · exact fun h => hq₂ c₁ (Walk.end_mem_support q₂) (hy_mem_S c₁ h)
            have hd_snd : d.snd.1 ≠ y := by
              rw [Walk.darts_append, List.mem_append] at hd
              rcases hd with hd1 | hd2
              · rw [Walk.darts_cons, List.mem_cons] at hd1
                rcases hd1 with rfl | hdq1
                · exact fun h => hq₁ b₁ (Walk.start_mem_support q₁) (hy_mem_S b₁ h)
                · exact fun h => hq₁ d.snd (Walk.dart_snd_mem_support_of_mem_darts q₁ hdq1)
                    (hy_mem_S d.snd h)
              · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hd2
                rcases hd2 with hdq2 | rfl
                · exact fun h => hq₂ d.snd (Walk.dart_snd_mem_support_of_mem_darts q₂ hdq2)
                    (hy_mem_S d.snd h)
                · exact hcy
            exact ⟨⟨hBd.fst_mem, hd_fst⟩, ⟨hBd.snd_mem, hd_snd⟩, hBd⟩
          obtain ⟨E_By, hE_Bylen, hE_Bysupp⟩ :=
            walkPullSubgraph (B := By) ((Walk.cons h₁ q₁).append (q₂.concat h₂))
              ⟨hEx.1, hby⟩ ⟨hEx.2.1, hcy⟩ hE_darts_By
          obtain ⟨hvBy', hv_in_EBy⟩ := (hE_Bysupp v.1).mpr ⟨v.2, hv_E⟩
          have hdist_le : subgraphEdistSet By {x} (Set.range φ \ {y}) +
              subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ E_By.length := by
            rcases hbxz with ⟨hbx, hcz⟩ | ⟨hbz, hcx⟩
            · exact edist_sum_le_walk_through (B := By) (Y := Set.range φ \ {y})
                (u := ⟨b.1, ⟨hEx.1, hby⟩⟩) (m := ⟨v.1, hvBy'⟩) (v := ⟨c.1, ⟨hEx.2.1, hcy⟩⟩)
                (by simp [hbx]) ⟨hvφ, hvy⟩ (by simp [hcz]) E_By hv_in_EBy
            · rw [add_comm]
              exact edist_sum_le_walk_through (B := By) (Y := Set.range φ \ {y})
                (u := ⟨b.1, ⟨hEx.1, hby⟩⟩) (m := ⟨v.1, hvBy'⟩) (v := ⟨c.1, ⟨hEx.2.1, hcy⟩⟩)
                (by simp [hbz]) ⟨hvφ, hvy⟩ (by simp [hcx]) E_By hv_in_EBy
          have hge : ((n + 1 : ℕ) : ℕ∞) ≤
              subgraphEdistSet By {x} (Set.range φ \ {y}) +
                subgraphEdistSet By {z} (Set.range φ \ {y}) :=
            (le_max_right _ _).trans (hdist φ hφ)
          have hnat : n + 1 ≤ E_By.length := ENat.natCast_le_natCast.mp (hge.trans hdist_le)
          omega
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb_inter hc_inter
        rcases hb_inter with hb | hb | hb <;> rcases hc_inter with hc | hc | hc
        · exact hshortcut_eq (Subtype.ext (hb.trans hc.symm))
        · exact hshortcut_adj (fun h => hxy (hb ▸ hc ▸ congrArg Subtype.val h))
            (hb ▸ hc ▸ hxyF')
        · exact (hxz_contra (hb ▸ hxy) (hc ▸ hyz.symm) (Or.inl ⟨hb, hc⟩)).elim
        · exact hshortcut_adj (fun h => hxy.symm (hb ▸ hc ▸ congrArg Subtype.val h))
            (hb ▸ hc ▸ hxyF'.symm)
        · exact hshortcut_eq (Subtype.ext (hb.trans hc.symm))
        · exact hshortcut_adj (fun h => hyz (hb ▸ hc ▸ congrArg Subtype.val h))
            (hb ▸ hc ▸ hyzF')
        · exact (hxz_contra (hb ▸ hyz.symm) (hc ▸ hxy) (Or.inr ⟨hb, hc⟩)).elim
        · exact hshortcut_adj (fun h => hyz.symm (hb ▸ hc ▸ congrArg Subtype.val h))
            (hb ▸ hc ▸ hyzF'.symm)
        · exact hshortcut_eq (Subtype.ext (hb.trans hc.symm))
    · let φ := f.valOrderEmbedding
      have hEq : f = (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective rfl
      rw [hEq]
      let fB := (hB φ hφ).toOrderedIndCopy
      have hind_fB : IsNInduced fB.toGraphEmbedding n :=
        hconf.nInduced fB ((hB φ hφ).toOrderedIndCopy_mem_copySet hφ)
      intro x' y' _ p _ ⟨v, hv_supp, hv_range⟩ hplen
      suffices hrec : ∀ k ≤ n, ∀ ⦃x' y' : W⦄
          (p : (B ⊔ F').coe.Walk
            ((hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy x')
            ((hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy y')),
          p.length = k → (∃ v ∈ p.support, v ∉ Set.range
            (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy) → F.edist x' y' < k by
        exact hrec p.length hplen p rfl ⟨v, hv_supp, hv_range⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkn x' y' p hplen ⟨v, hv_supp, hv_range⟩
        by_cases hallB_darts : ∀ d ∈ p.darts, B.Adj d.fst.1 d.snd.1
        · obtain ⟨pB, hpBlen, hpBsupp⟩ := walkPullSubgraph p ((hB φ hφ).mem_verts x')
            ((hB φ hφ).mem_verts y') hallB_darts
          let pB' : B.coe.Walk (fB x') (fB y') := pB.copy rfl rfl
          have hvB : ∃ w ∈ pB'.support, w ∉ Set.range fB := by
            obtain ⟨hvB, hvmem⟩ := (hpBsupp v.1).mpr ⟨v.2, hv_supp⟩
            refine ⟨⟨v.1, hvB⟩, hvmem, ?_⟩
            rintro ⟨a, ha⟩
            have ha' : (fB a : V) = v.1 := congrArg Subtype.val ha
            exact hv_range ⟨a, Subtype.ext ha'⟩
          have hpB'_len : pB'.length = k := (Walk.length_copy pB _ _).trans (hpBlen.trans hplen)
          have hlt := (isNInduced_iff_walk fB.toGraphEmbedding n).mp hind_fB pB' hvB
            (hpB'_len.symm ▸ hkn)
          exact hpB'_len ▸ hlt
        · push Not at hallB_darts
          obtain ⟨d₀, hd₀_darts, hd₀_notB⟩ := hallB_darts
          have hd₀_F' : F'.Adj d₀.fst.1 d₀.snd.1 := d₀.adj.resolve_left hd₀_notB
          have hd₀_supp : d₀.fst ∈ p.support :=
            Walk.dart_fst_mem_support_of_mem_darts p hd₀_darts
          let S : Set (B ⊔ F').verts := { z' | z'.1 ∈ F'.verts }
          obtain ⟨b, c, hbF', hcF', pL, mid, pR, hp_eq, hL, hR⟩ :=
            splitFirstLastMem S p hd₀_supp hd₀_F'.fst_mem
          have hpL_darts : ∀ d ∈ pL.darts, B.Adj d.fst.1 d.snd.1 :=
            darts_in_left_of_prefix_not_right hL
          have hpR_darts : ∀ d ∈ pR.darts, B.Adj d.fst.1 d.snd.1 :=
            darts_in_left_of_suffix_not_right hR
          have hbB : b.1 ∈ B.verts :=
            end_mem_left_of_walk_darts pL ((hB φ hφ).mem_verts x') hpL_darts
          have hcB : c.1 ∈ B.verts :=
            start_mem_left_of_walk_darts pR ((hB φ hφ).mem_verts y') hpR_darts
          have hb_inter : b.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hbF', hbB⟩
          have hc_inter : c.1 ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hcF', hcB⟩
          have hlen_eq : pL.length + mid.length + pR.length = k := by
            have := congrArg Walk.length hp_eq
            simp only [Walk.length_append, hplen] at this
            omega
          have hmid_has_nonB : ∃ d ∈ mid.darts, ¬ B.Adj d.fst.1 d.snd.1 := by
            by_contra hmid_allB
            push Not at hmid_allB
            have hd₀_in : d₀ ∈ (pL.append (mid.append pR)).darts := hp_eq ▸ hd₀_darts
            rw [Walk.darts_append, List.mem_append, Walk.darts_append, List.mem_append] at hd₀_in
            rcases hd₀_in with hdL | hdM | hdR
            · exact hd₀_notB (hpL_darts d₀ hdL)
            · exact hd₀_notB (hmid_allB d₀ hdM)
            · exact hd₀_notB (hpR_darts d₀ hdR)
          have hmid_pos : 1 ≤ mid.length := by
            obtain ⟨d, hd, _⟩ := hmid_has_nonB
            cases mid with
            | nil => simp at hd
            | cons _ _ => simp
          have hshortcut_eq : b = c → F.edist x' y' < k := by
            intro hbc
            let p' := pL.append (pR.copy hbc.symm rfl)
            have hp'_lt : p'.length < k := by
              have hp'_eq : p'.length = pL.length + pR.length := by
                simp [p', Walk.length_append, Walk.length_copy]
              omega
            by_cases hsub' : ∀ w ∈ p'.support, w ∈ Set.range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy
            · exact (edist_le_length_of_support_subset_range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy.toGraphEmbedding
                hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
            · push Not at hsub'
              exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
                (ENat.natCast_lt_natCast.mpr hp'_lt)
          have hshortcut_adj : b ≠ c → B.Adj b.1 c.1 → F.edist x' y' < k := by
            intro _ hB_bc
            have hmid_ge2 : 2 ≤ mid.length := by
              obtain ⟨d, hd, hd_notB⟩ := hmid_has_nonB
              cases mid with
              | nil => simp at hd
              | cons _ mid2 =>
                cases mid2 with
                | nil =>
                  simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd
                  subst hd
                  exact (hd_notB hB_bc).elim
                | cons _ _ => simp
            let hadj : (B ⊔ F').coe.Adj b c := Or.inl hB_bc
            let p' := pL.append (hadj.toWalk.append pR)
            have hp'_lt : p'.length < k := by
              have hp'_eq : p'.length = pL.length + 1 + pR.length := by
                simp [p', Walk.length_append]; omega
              omega
            by_cases hsub' : ∀ w ∈ p'.support, w ∈ Set.range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy
            · exact (edist_le_length_of_support_subset_range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy.toGraphEmbedding
                hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
            · push Not at hsub'
              exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
                (ENat.natCast_lt_natCast.mpr hp'_lt)
          have hxz_contra : b.1 ≠ y → c.1 ≠ y → (b.1 = x ∧ c.1 = z) ∨ (b.1 = z ∧ c.1 = x) →
              False := by
            intro hby hcy hbxz
            have hy_mem_S : ∀ u : (B ⊔ F').verts, u.1 = y → u ∈ S := fun u hu => by
              change u.1 ∈ F'.verts
              rw [hu]
              exact hxyF'.snd_mem
            have hfx_not_y : φ x' ≠ y := by
              rcases hL with hlen | ⟨_, _, qL, rfl, hqL⟩
              · cases pL with
                | nil => exact hby
                | cons _ _ => simp at hlen
              · exact fun h => hqL _ (Walk.start_mem_support qL) (hy_mem_S _ h)
            have hfy_not_y : φ y' ≠ y := by
              rcases hR with hlen | ⟨_, _, qR, rfl, hqR⟩
              · cases pR with
                | nil => exact hcy
                | cons _ _ => simp at hlen
              · exact fun h => hqR _ (Walk.end_mem_support qR) (hy_mem_S _ h)
            have hpL_darts_By : ∀ d ∈ pL.darts, By.Adj d.fst.1 d.snd.1 := by
              intro d hd
              have hBd := hpL_darts d hd
              rcases hL with hlen | ⟨b', h, qL, rfl, hqL⟩
              · cases pL with
                | nil => simp at hd
                | cons _ _ => simp at hlen
              · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hd
                rcases hd with hdq | rfl
                · have hf_ne : d.fst.1 ≠ y := fun h0 =>
                    hqL d.fst (Walk.dart_fst_mem_support_of_mem_darts qL hdq) (hy_mem_S d.fst h0)
                  have hs_ne : d.snd.1 ≠ y := fun h0 =>
                    hqL d.snd (Walk.dart_snd_mem_support_of_mem_darts qL hdq) (hy_mem_S d.snd h0)
                  exact ⟨⟨hBd.fst_mem, hf_ne⟩, ⟨hBd.snd_mem, hs_ne⟩, hBd⟩
                · have hf_ne : b'.1 ≠ y := fun h0 =>
                    hqL b' (Walk.end_mem_support qL) (hy_mem_S b' h0)
                  exact ⟨⟨hBd.fst_mem, hf_ne⟩, ⟨hBd.snd_mem, hby⟩, hBd⟩
            have hpR_darts_By : ∀ d ∈ pR.darts, By.Adj d.fst.1 d.snd.1 := by
              intro d hd
              have hBd := hpR_darts d hd
              rcases hR with hlen | ⟨c', h, qR, rfl, hqR⟩
              · cases pR with
                | nil => simp at hd
                | cons _ _ => simp at hlen
              · rw [Walk.darts_cons, List.mem_cons] at hd
                rcases hd with rfl | hdq
                · have hs_ne : c'.1 ≠ y := fun h0 =>
                    hqR c' (Walk.start_mem_support qR) (hy_mem_S c' h0)
                  exact ⟨⟨hBd.fst_mem, hcy⟩, ⟨hBd.snd_mem, hs_ne⟩, hBd⟩
                · have hf_ne : d.fst.1 ≠ y := fun h0 =>
                    hqR d.fst (Walk.dart_fst_mem_support_of_mem_darts qR hdq) (hy_mem_S d.fst h0)
                  have hs_ne : d.snd.1 ≠ y := fun h0 =>
                    hqR d.snd (Walk.dart_snd_mem_support_of_mem_darts qR hdq) (hy_mem_S d.snd h0)
                  exact ⟨⟨hBd.fst_mem, hf_ne⟩, ⟨hBd.snd_mem, hs_ne⟩, hBd⟩
            obtain ⟨pL_By, hpL_Bylen, _⟩ := walkPullSubgraph (B := By) pL
              ⟨(hB φ hφ).mem_verts x', hfx_not_y⟩ ⟨hbB, hby⟩ hpL_darts_By
            obtain ⟨pR_By, hpR_Bylen, _⟩ := walkPullSubgraph (B := By) pR
              ⟨hcB, hcy⟩ ⟨(hB φ hφ).mem_verts y', hfy_not_y⟩ hpR_darts_By
            have hdist_le : subgraphEdistSet By {x} (Set.range φ \ {y}) +
                subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ pL.length + pR.length := by
              rcases hbxz with ⟨hbx, hcz⟩ | ⟨hbz, hcx⟩
              · have d1 : subgraphEdistSet By {x} (Set.range φ \ {y}) ≤ pL.length := by
                  rw [subgraphEdistSet_comm, ← hpL_Bylen]
                  exact subgraphEdistSet_le_length (B := By) (X := Set.range φ \ {y}) (Y := {x})
                    (x := ⟨φ x', ⟨(hB φ hφ).mem_verts x', hfx_not_y⟩⟩) (y := ⟨b.1, ⟨hbB, hby⟩⟩)
                    ⟨Set.mem_range_self x', hfx_not_y⟩ (by simp [hbx]) pL_By
                have d2 : subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ pR.length := by
                  rw [← hpR_Bylen]
                  exact subgraphEdistSet_le_length (B := By) (X := {z}) (Y := Set.range φ \ {y})
                    (x := ⟨c.1, ⟨hcB, hcy⟩⟩)
                    (y := ⟨φ y', ⟨(hB φ hφ).mem_verts y', hfy_not_y⟩⟩)
                    (by simp [hcz]) ⟨Set.mem_range_self y', hfy_not_y⟩ pR_By
                simpa [Nat.cast_add] using add_le_add d1 d2
              · have d2 : subgraphEdistSet By {z} (Set.range φ \ {y}) ≤ pL.length := by
                  rw [subgraphEdistSet_comm, ← hpL_Bylen]
                  exact subgraphEdistSet_le_length (B := By) (X := Set.range φ \ {y}) (Y := {z})
                    (x := ⟨φ x', ⟨(hB φ hφ).mem_verts x', hfx_not_y⟩⟩) (y := ⟨b.1, ⟨hbB, hby⟩⟩)
                    ⟨Set.mem_range_self x', hfx_not_y⟩ (by simp [hbz]) pL_By
                have d1 : subgraphEdistSet By {x} (Set.range φ \ {y}) ≤ pR.length := by
                  rw [← hpR_Bylen]
                  exact subgraphEdistSet_le_length (B := By) (X := {x}) (Y := Set.range φ \ {y})
                    (x := ⟨c.1, ⟨hcB, hcy⟩⟩)
                    (y := ⟨φ y', ⟨(hB φ hφ).mem_verts y', hfy_not_y⟩⟩)
                    (by simp [hcx]) ⟨Set.mem_range_self y', hfy_not_y⟩ pR_By
                simpa [Nat.cast_add, add_comm] using add_le_add d1 d2
            have hge : ((n + 1 : ℕ) : ℕ∞) ≤
                subgraphEdistSet By {x} (Set.range φ \ {y}) +
                  subgraphEdistSet By {z} (Set.range φ \ {y}) :=
              (le_max_right _ _).trans (hdist φ hφ)
            have hnat : n + 1 ≤ pL.length + pR.length :=
              ENat.natCast_le_natCast.mp (hge.trans hdist_le)
            omega
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb_inter hc_inter
          rcases hb_inter with hb | hb | hb <;> rcases hc_inter with hc | hc | hc
          · exact hshortcut_eq (Subtype.ext (hb.trans hc.symm))
          · exact hshortcut_adj (fun h => hxy (hb ▸ hc ▸ congrArg Subtype.val h))
              (hb ▸ hc ▸ hxyB)
          · exact (hxz_contra (hb ▸ hxy) (hc ▸ hyz.symm) (Or.inl ⟨hb, hc⟩)).elim
          · exact hshortcut_adj (fun h => hxy.symm (hb ▸ hc ▸ congrArg Subtype.val h))
              (hb ▸ hc ▸ hxyB.symm)
          · exact hshortcut_eq (Subtype.ext (hb.trans hc.symm))
          · exact hshortcut_adj (fun h => hyz (hb ▸ hc ▸ congrArg Subtype.val h))
              (hb ▸ hc ▸ hyzB)
          · exact (hxz_contra (hb ▸ hyz.symm) (hc ▸ hxy) (Or.inr ⟨hb, hc⟩)).elim
          · exact hshortcut_adj (fun h => hyz.symm (hb ▸ hc ▸ congrArg Subtype.val h))
              (hb ▸ hc ▸ hyzB.symm)
          · exact hshortcut_eq (Subtype.ext (hb.trans hc.symm))

end Papers.arxiv_2606_16955
