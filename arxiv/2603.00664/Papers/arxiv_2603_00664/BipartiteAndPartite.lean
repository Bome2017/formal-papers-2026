module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushali Shinde, Lata Kadam, "On the
   Transversal Coalition in r-Uniform Hypergraphs", arXiv:2603.00664,
   https://arxiv.org/abs/2603.00664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00664.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Transversal Coalition Numbers of Complete Bipartite and Complete Multipartite Hypergraphs

Formalizes the transversal coalition number formulas and bounds for complete bipartite `r`-uniform
hypergraphs $K_{m,n}^r$ (`completeBipartiteUniform r U W`) and complete `r`-partite `r`-uniform
hypergraphs $K_{n_1,\dots,n_r}^r$ (`TauCeti.UniformHypergraph.completeMultipartite s`) from
Vrushali Shinde and Lata Kadam, *On the Transversal Coalition in $r$-Uniform Hypergraphs*
(`arXiv:2603.00664`).

## Main declarations

- `Papers.arxiv_2603_00664.theorem3_part1`: for `3 ≤ r`, `1 < Fintype.card U`,
  `1 < Fintype.card W`, and `Fintype.card U + Fintype.card W = r`,
  `(completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r`.
- `Papers.arxiv_2603_00664.theorem3_part2`: for `3 ≤ r`, `1 < Fintype.card U`,
  `1 < Fintype.card W`, and `Fintype.card U + Fintype.card W = r + 1`,
  `(completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r + 1`.
- `Papers.arxiv_2603_00664.theorem3_part3`: for `3 ≤ r`, `1 < Fintype.card U`,
  `1 < Fintype.card W`, `r + 1 < Fintype.card U + Fintype.card W`, and
  `Fintype.card U = r - 1 ∨ Fintype.card W = r - 1`,
  `(completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r + 1`.
- `Papers.arxiv_2603_00664.theorem4_exact`: for `hs : ∀ i : Fin r, 1 ≤ s i`,
  `(TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph.transversalCoalitionNumber`
  equals `#{i | s i = 1} + 2 * #{i | 2 ≤ s i}`.
- `Papers.arxiv_2603_00664.theorem4_bounds`: for `hs : ∀ i : Fin r, 1 ≤ s i`,
  `r ≤ C_τ(K^r_{s_1,...,s_r}) ∧ C_τ(K^r_{s_1,...,s_r}) ≤ 2 * r`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00664`, compiled lines
127–158):
- `\label{th3}` (lines 127–138): `theorem3_part1`, `theorem3_part2`, `theorem3_part3`.
- `\label{th4}` (lines 144–158): `theorem4_exact`, `theorem4_bounds`.

## Formalization Notes

None in theorem statements; the proof of `\label{th4}` explicitly analyzes the cases where the
number of singleton parts is `r`, `1`, or `0`, which extends uniformly to the exact formula
`#{i | s i = 1} + 2 * #{i | 2 ≤ s i}` formalized in `theorem4_exact` under `∀ i, 1 ≤ s i`.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2603_00664

section CompleteBipartite

private lemma ncard_univ_sum (U W : Type*) [Fintype U] [Fintype W] :
    (Set.univ : Set (U ⊕ W)).ncard = Fintype.card U + Fintype.card W := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum]

private lemma order_completeBipartiteUniform (r : ℕ) (U W : Type*) [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] :
    (completeBipartiteUniform r U W).toHypergraph.order = Fintype.card U + Fintype.card W := by
  rw [Hypergraph.order_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet, ncard_univ_sum]

private lemma edgeSet_completeBipartiteUniform_eq_singleton_univ {r : ℕ} {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] (hr : 3 ≤ r)
    (hU : 1 < Fintype.card U) (hW : 1 < Fintype.card W)
    (hsum : Fintype.card U + Fintype.card W = r) :
    E((completeBipartiteUniform r U W).toHypergraph) = {Set.univ} := by
  ext e
  rw [mem_toHypergraph_edgeSet_completeBipartiteUniform_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcard, -, -⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_contra hx
    have hsub : e ⊆ Set.univ \ {x} := fun y hye ↦ ⟨Set.mem_univ y, fun hyx ↦ hx (hyx ▸ hye)⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), ncard_univ_sum, hsum, hcard] at hle
    exact absurd hle (Nat.not_le_of_gt (Nat.pred_lt (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) hr))))
  · rintro rfl
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hU)
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hW)
    exact ⟨(ncard_univ_sum U W).trans hsum, ⟨u₀, Set.mem_univ _⟩, ⟨w₀, Set.mem_univ _⟩⟩

/-- When `3 ≤ r`, `1 < Fintype.card U`, `1 < Fintype.card W`, and
`Fintype.card U + Fintype.card W = r`, the complete bipartite `r`-uniform hypergraph has a single
hyperedge containing all `r` vertices and transversal coalition number `r`. -/
theorem theorem3_part1 {r : ℕ} {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (hr : 3 ≤ r) (hU : 1 < Fintype.card U) (hW : 1 < Fintype.card W)
    (hsum : Fintype.card U + Fintype.card W = r) :
    (completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r := by
  let H := (completeBipartiteUniform r U W).toHypergraph
  have hedge : E(H) = {Set.univ} :=
    edgeSet_completeBipartiteUniform_eq_singleton_univ hr hU hW hsum
  have hsing_vc : ∀ x : U ⊕ W, H.IsVertexCover ({x} : Set (U ⊕ W)) := by
    intro x
    rw [Hypergraph.isVertexCover_iff, hedge]
    intro e he
    rw [Set.mem_singleton_iff] at he
    exact ⟨x, he ▸ Set.mem_univ x, Set.mem_singleton x⟩
  have hπ : H.IsTransversalCoalitionPartition
      (⊥ : Finpartition (Finset.univ : Finset (U ⊕ W))) := by
    rw [Hypergraph.isTransversalCoalitionPartition_iff]
    refine ⟨by simp [H, TauCeti.UniformHypergraph.toHypergraph_vertexSet], fun A hA _ ↦ ?_,
      fun A hA hncov ↦ ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      exact Finset.card_singleton x
    · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      exact absurd (hsing_vc x) (by simpa using hncov)
  apply le_antisymm
  · calc H.transversalCoalitionNumber ≤ H.order :=
            H.transversalCoalitionNumber_le_order (Set.toFinite _)
      _ = r := (order_completeBipartiteUniform r U W).trans hsum
  · calc r = (Finset.univ : Finset (U ⊕ W)).card := by
            rw [Finset.card_univ, Fintype.card_sum, hsum]
      _ = (⊥ : Finpartition (Finset.univ : Finset (U ⊕ W))).parts.card :=
            (Finpartition.card_bot _).symm
      _ ≤ H.transversalCoalitionNumber := Hypergraph.card_le_transversalCoalitionNumber hπ

private lemma not_isVertexCover_singleton_of_card_add_eq_succ {r : ℕ} {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (hU : 1 < Fintype.card U) (hW : 1 < Fintype.card W)
    (hsum : Fintype.card U + Fintype.card W = r + 1) (x : U ⊕ W) :
    ¬ (completeBipartiteUniform r U W).toHypergraph.IsVertexCover ({x} : Set (U ⊕ W)) := by
  rw [Hypergraph.isVertexCover_iff]
  intro hcov
  let e : Set (U ⊕ W) := Set.univ \ {x}
  have he_mem : e ∈ E((completeBipartiteUniform r U W).toHypergraph) := by
    rw [mem_toHypergraph_edgeSet_completeBipartiteUniform_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), ncard_univ_sum, hsum]
      omega
    · rcases x with u₀ | w₀
      · obtain ⟨u₁, hu₁⟩ := Fintype.exists_ne_of_one_lt_card hU u₀
        exact ⟨u₁, Set.mem_univ _, fun h ↦ hu₁ (Sum.inl.inj (Set.mem_singleton_iff.mp h))⟩
      · obtain ⟨u₁⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hU)
        exact ⟨u₁, Set.mem_univ _, by simp⟩
    · rcases x with u₀ | w₀
      · obtain ⟨w₁⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hW)
        exact ⟨w₁, Set.mem_univ _, by simp⟩
      · obtain ⟨w₁, hw₁⟩ := Fintype.exists_ne_of_one_lt_card hW w₀
        exact ⟨w₁, Set.mem_univ _, fun h ↦ hw₁ (Sum.inr.inj (Set.mem_singleton_iff.mp h))⟩
  obtain ⟨y, hye, hyx⟩ := hcov e he_mem
  exact hye.2 hyx

private lemma isVertexCover_pair_of_card_add_eq_succ {r : ℕ} {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] (hr : 3 ≤ r)
    (hsum : Fintype.card U + Fintype.card W = r + 1) {x y : U ⊕ W} (hxy : x ≠ y) :
    (completeBipartiteUniform r U W).toHypergraph.IsVertexCover ({x} ∪ {y} : Set (U ⊕ W)) := by
  rw [Hypergraph.isVertexCover_iff]
  intro e he
  have hcard : e.ncard = r := (mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mp he).1
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have he_sub : e ⊆ Set.univ \ ({x, y} : Set (U ⊕ W)) := by
    intro z hze
    refine ⟨Set.mem_univ z, fun hxy_mem ↦ ?_⟩
    have hz_inter : z ∈ e ∩ ({x} ∪ {y} : Set (U ⊕ W)) := by
      refine ⟨hze, ?_⟩
      rcases hxy_mem with rfl | hy
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr hy
    rw [hemp] at hz_inter
    exact hz_inter
  have hle := Set.ncard_le_ncard he_sub (Set.toFinite _)
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ ({x, y} : Set (U ⊕ W)))
    (Set.toFinite _)
  rw [Set.ncard_pair hxy, ncard_univ_sum, hsum] at hsdiff
  have hlt : (Set.univ \ ({x, y} : Set (U ⊕ W))).ncard < r := by
    have hr1 : 1 ≤ r := Nat.le_trans (by decide : 1 ≤ 3) hr
    omega
  omega

/-- When `3 ≤ r`, `1 < Fintype.card U`, `1 < Fintype.card W`, and
`Fintype.card U + Fintype.card W = r + 1`, the complete bipartite `r`-uniform hypergraph has
transversal coalition number `r + 1`. -/
theorem theorem3_part2 {r : ℕ} {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (hr : 3 ≤ r) (hU : 1 < Fintype.card U) (hW : 1 < Fintype.card W)
    (hsum : Fintype.card U + Fintype.card W = r + 1) :
    (completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r + 1 := by
  let H := (completeBipartiteUniform r U W).toHypergraph
  have hcard_univ : 1 < Fintype.card (U ⊕ W) := by
    rw [Fintype.card_sum]
    omega
  have hπ : H.IsTransversalCoalitionPartition
      (⊥ : Finpartition (Finset.univ : Finset (U ⊕ W))) := by
    rw [Hypergraph.isTransversalCoalitionPartition_iff]
    refine ⟨by simp [H, TauCeti.UniformHypergraph.toHypergraph_vertexSet], fun A hA _ ↦ ?_,
      fun A hA _ ↦ ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      exact Finset.card_singleton x
    · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card hcard_univ x
      refine ⟨{y}, Finpartition.mem_bot_iff.mpr ⟨y, Finset.mem_univ y, rfl⟩, ?_⟩
      rw [Hypergraph.isTransversalCoalition_iff, Finset.coe_singleton, Finset.coe_singleton]
      exact ⟨Set.disjoint_singleton.mpr hyx.symm,
        not_isVertexCover_singleton_of_card_add_eq_succ hU hW hsum x,
        not_isVertexCover_singleton_of_card_add_eq_succ hU hW hsum y,
        isVertexCover_pair_of_card_add_eq_succ hr hsum hyx.symm⟩
  apply le_antisymm
  · calc H.transversalCoalitionNumber ≤ H.order :=
            H.transversalCoalitionNumber_le_order (Set.toFinite _)
      _ = r + 1 := (order_completeBipartiteUniform r U W).trans hsum
  · calc r + 1 = (Finset.univ : Finset (U ⊕ W)).card := by
            rw [Finset.card_univ, Fintype.card_sum, hsum]
      _ = (⊥ : Finpartition (Finset.univ : Finset (U ⊕ W))).parts.card :=
            (Finpartition.card_bot _).symm
      _ ≤ H.transversalCoalitionNumber := Hypergraph.card_le_transversalCoalitionNumber hπ

/-- Vertex-cover characterization for `completeBipartiteUniform r U W` when
`Fintype.card W = r - 1`: a set `T` covers every hyperedge iff `T` misses fewer than `r` vertices
in total or contains the entire `W`-side. -/
private lemma isVertexCover_bipartite_of_card_right_iff {r : ℕ} {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] (hr : 1 ≤ r)
    (hW_eq : Fintype.card W = r - 1) {T : Set (U ⊕ W)} :
    (completeBipartiteUniform r U W).toHypergraph.IsVertexCover T ↔
      (Set.univ \ T).ncard < r ∨ ∀ w : W, Sum.inr w ∈ T := by
  rw [Hypergraph.isVertexCover_iff]
  constructor
  · intro hcov
    by_contra hnot
    push Not at hnot
    obtain ⟨hge, w₀, hw₀⟩ := hnot
    have hw₀M : Sum.inr w₀ ∈ Set.univ \ T := ⟨Set.mem_univ _, hw₀⟩
    have hM_diff : r - 1 ≤ ((Set.univ \ T) \ {Sum.inr w₀}).ncard := by
      have h1 := Set.ncard_sdiff_singleton_of_mem hw₀M
      omega
    obtain ⟨e', he'_sub, he'_card⟩ := Set.exists_subset_card_eq hM_diff
    let e : Set (U ⊕ W) := insert (Sum.inr w₀) e'
    have hw₀_not_e' : Sum.inr w₀ ∉ e' := fun h ↦ (he'_sub h).2 (Set.mem_singleton _)
    have he_card : e.ncard = r := by
      rw [Set.ncard_insert_of_notMem hw₀_not_e' (Set.toFinite _), he'_card]
      omega
    have he_U : ∃ u : U, Sum.inl u ∈ e := by
      by_contra hnoU
      push Not at hnoU
      have he_sub_W : e ⊆ Set.range Sum.inr := by
        intro x hxe
        rcases x with u | w
        · exact absurd hxe (hnoU u)
        · exact ⟨w, rfl⟩
      have hle := Set.ncard_le_ncard he_sub_W (Set.toFinite _)
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, hW_eq,
        he_card] at hle
      omega
    have he_mem : e ∈ E((completeBipartiteUniform r U W).toHypergraph) :=
      mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mpr
        ⟨he_card, he_U, ⟨w₀, Set.mem_insert _ _⟩⟩
    obtain ⟨x, hxe, hxT⟩ := hcov e he_mem
    rcases hxe with rfl | hxe'
    · exact hw₀ hxT
    · exact (he'_sub hxe').1.2 hxT
  · rintro (hlt | hallW) e he
    · obtain ⟨he_card, -, -⟩ := mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mp he
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : e ⊆ Set.univ \ T := fun x hxe ↦ ⟨Set.mem_univ x, fun hxT ↦ by
        have hm : x ∈ e ∩ T := ⟨hxe, hxT⟩
        rw [hemp] at hm
        exact hm⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · obtain ⟨-, -, w₀, hw₀⟩ := mem_toHypergraph_edgeSet_completeBipartiteUniform_iff.mp he
      exact ⟨Sum.inr w₀, hw₀, hallW w₀⟩

private lemma exists_trc_partition_bipartite_card_right {r : ℕ} {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (hr : 3 ≤ r) (hW : 1 < Fintype.card W)
    (hgt : r + 1 < Fintype.card U + Fintype.card W)
    (hW_eq : Fintype.card W = r - 1) :
    ∃ π : Finpartition (Finset.univ : Finset (U ⊕ W)),
      (completeBipartiteUniform r U W).toHypergraph.IsTransversalCoalitionPartition π ∧
        π.parts.card = r + 1 := by
  let H := (completeBipartiteUniform r U W).toHypergraph
  have hr1 : 1 ≤ r := Nat.le_trans (by decide : 1 ≤ 3) hr
  have hU_gt2 : 2 < Fintype.card U := by omega
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card U)
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hW)
  let P₁ : Finset (U ⊕ W) := (Finset.univ.erase u₀).image Sum.inl
  let P₂ : Finset (U ⊕ W) := {Sum.inl u₀}
  let SW : Finset (Finset (U ⊕ W)) :=
    Finset.univ.image (fun w : W ↦ ({Sum.inr w} : Finset (U ⊕ W)))
  let parts : Finset (Finset (U ⊕ W)) := insert P₁ (insert P₂ SW)
  have hP₁_ne : P₁.Nonempty := by
    obtain ⟨u₁, hu₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card U) u₀
    exact ⟨Sum.inl u₁,
      Finset.mem_image.mpr ⟨u₁, Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ _⟩, rfl⟩⟩
  have hP₁_not_P₂ : P₁ ≠ P₂ := by
    intro heq
    have hm : Sum.inl u₀ ∈ P₁ := heq ▸ Finset.mem_singleton_self _
    obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_erase.mp hu').1 (Sum.inl.inj hu'eq)
  have hP₁_not_SW : P₁ ∉ SW := by
    intro hmem
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
    obtain ⟨x, hx⟩ := hP₁_ne
    have hx' : x = Sum.inr w := Finset.mem_singleton.mp (hw ▸ hx)
    obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp hx
    exact nomatch hx'
  have hP₂_not_SW : P₂ ∉ SW := by
    intro hmem
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
    have hm : Sum.inl u₀ ∈ ({Sum.inr w} : Finset (U ⊕ W)) := hw ▸ Finset.mem_singleton_self _
    exact nomatch Finset.mem_singleton.mp hm
  have hSW_card : SW.card = r - 1 := by
    rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦
      Sum.inr.inj (Finset.singleton_injective h)), Finset.card_univ, hW_eq]
  have hparts_card : parts.card = r + 1 := by
    have hnot1 : P₁ ∉ insert P₂ SW := fun h ↦ by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hP₁_not_P₂ h1
      · exact hP₁_not_SW h2
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hP₂_not_SW, hSW_card]
    omega
  let π : Finpartition (Finset.univ : Finset (U ⊕ W)) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
      (fun x _ ↦ by
        rcases x with u | w
        · by_cases hu : u = u₀
          · subst hu
            refine ⟨P₂, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_singleton_self _⟩, ?_⟩
            rintro Q ⟨hQ, huQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQ2
            · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp huQ
              exact absurd (Sum.inl.inj heq) (Finset.mem_erase.mp hu').1
            · rcases Finset.mem_insert.mp hQ2 with rfl | hQSW
              · rfl
              · obtain ⟨w', -, hQw⟩ := Finset.mem_image.mp hQSW
                rw [← hQw] at huQ
                exact nomatch Finset.mem_singleton.mp huQ
          · refine ⟨P₁, ⟨Finset.mem_insert_self _ _, Finset.mem_image.mpr
              ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩⟩, ?_⟩
            rintro Q ⟨hQ, huQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQ2
            · rfl
            · rcases Finset.mem_insert.mp hQ2 with rfl | hQSW
              · exact absurd (Sum.inl.inj (Finset.mem_singleton.mp huQ)) hu
              · obtain ⟨w', -, hQw⟩ := Finset.mem_image.mp hQSW
                rw [← hQw] at huQ
                exact nomatch Finset.mem_singleton.mp huQ
        · refine ⟨{Sum.inr w}, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)), Finset.mem_singleton_self _⟩, ?_⟩
          rintro Q ⟨hQ, hwQ⟩
          rcases Finset.mem_insert.mp hQ with rfl | hQ2
          · obtain ⟨u', -, heq⟩ := Finset.mem_image.mp hwQ
            exact nomatch heq
          · rcases Finset.mem_insert.mp hQ2 with rfl | hQSW
            · dsimp only [P₂] at hwQ
              exact nomatch Finset.mem_singleton.mp hwQ
            · obtain ⟨w', -, hQw⟩ := Finset.mem_image.mp hQSW
              rw [← hQw] at hwQ ⊢
              rw [Finset.mem_singleton.mp hwQ])
      (by
        intro hemp
        rcases Finset.mem_insert.mp hemp with h1 | h2
        · exact hP₁_ne.ne_empty h1.symm
        · rcases Finset.mem_insert.mp h2 with h2' | hSW
          · exact Finset.singleton_ne_empty _ h2'.symm
          · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hSW
            exact Finset.singleton_ne_empty _ hw)
  have hπ_parts : π.parts = parts := rfl
  have hP₁_card : P₁.card = Fintype.card U - 1 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
  have hP₁_ncov : ¬ H.IsVertexCover (P₁ : Set (U ⊕ W)) := by
    rw [isVertexCover_bipartite_of_card_right_iff hr1 hW_eq]
    push Not
    refine ⟨?_, w₀, ?_⟩
    · have hsdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (P₁ : Set (U ⊕ W)))
        (Set.toFinite _)
      rw [Set.ncard_coe_finset, hP₁_card, ncard_univ_sum, hW_eq] at hsdiff
      omega
    · intro hm
      obtain ⟨u', -, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      exact nomatch heq
  have hP₂_ncov : ¬ H.IsVertexCover (P₂ : Set (U ⊕ W)) := by
    rw [isVertexCover_bipartite_of_card_right_iff hr1 hW_eq]
    push Not
    refine ⟨?_, w₀, by simp [P₂]⟩
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (P₂ : Set (U ⊕ W)))
      (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_singleton, ncard_univ_sum, hW_eq] at hsdiff
    omega
  have hP₁P₂_coal : H.IsTransversalCoalition (P₁ : Set (U ⊕ W)) (P₂ : Set (U ⊕ W)) := by
    rw [Hypergraph.isTransversalCoalition_iff]
    refine ⟨Finset.disjoint_coe.mpr (Finset.disjoint_singleton_right.mpr fun hm ↦ by
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_erase.mp hu').1 (Sum.inl.inj heq)),
      hP₁_ncov, hP₂_ncov, ?_⟩
    rw [isVertexCover_bipartite_of_card_right_iff hr1 hW_eq]
    left
    have hdisj : Disjoint P₁ P₂ := Finset.disjoint_singleton_right.mpr fun hm ↦ by
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_erase.mp hu').1 (Sum.inl.inj heq)
    have hunion_card : (P₁ ∪ P₂).card = Fintype.card U := by
      rw [Finset.card_union_of_disjoint hdisj, hP₁_card, Finset.card_singleton]
      omega
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
      (Set.subset_univ ((P₁ ∪ P₂ : Finset (U ⊕ W)) : Set (U ⊕ W))) (Set.toFinite _)
    rw [Set.ncard_coe_finset, hunion_card, Finset.coe_union, ncard_univ_sum, hW_eq] at hsdiff
    omega
  have hw_coal : ∀ w : W,
      H.IsTransversalCoalition ({Sum.inr w} : Set (U ⊕ W)) (P₁ : Set (U ⊕ W)) := by
    intro w
    rw [Hypergraph.isTransversalCoalition_iff]
    have hdisj : Disjoint ({Sum.inr w} : Finset (U ⊕ W)) P₁ := by
      rw [Finset.disjoint_singleton_left]
      intro hm
      obtain ⟨u', -, heq⟩ := Finset.mem_image.mp hm
      exact nomatch heq
    refine ⟨by simpa using Finset.disjoint_coe.mpr hdisj, ?_, hP₁_ncov, ?_⟩
    · rw [isVertexCover_bipartite_of_card_right_iff hr1 hW_eq]
      push Not
      obtain ⟨w', hw'⟩ := Fintype.exists_ne_of_one_lt_card hW w
      refine ⟨?_, w', fun h ↦ hw' (Sum.inr.inj (Set.mem_singleton_iff.mp h))⟩
      have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
        (Set.subset_univ ({Sum.inr w} : Set (U ⊕ W))) (Set.toFinite _)
      rw [Set.ncard_singleton, ncard_univ_sum, hW_eq] at hsdiff
      omega
    · rw [isVertexCover_bipartite_of_card_right_iff hr1 hW_eq]
      left
      have hunion_card : ({Sum.inr w} ∪ P₁).card = Fintype.card U := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hP₁_card]
        omega
      have hsdiff := Set.ncard_sdiff_add_ncard_of_subset
        (Set.subset_univ (({Sum.inr w} ∪ P₁ : Finset (U ⊕ W)) : Set (U ⊕ W))) (Set.toFinite _)
      rw [Set.ncard_coe_finset, hunion_card, Finset.coe_union, Finset.coe_singleton,
        ncard_univ_sum, hW_eq] at hsdiff
      omega
  refine ⟨π, ?_, (congrArg Finset.card hπ_parts).trans hparts_card⟩
  rw [Hypergraph.isTransversalCoalitionPartition_iff]
  refine ⟨by simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet], fun A hA hAcov ↦ ?_,
    fun A hA _ ↦ ?_⟩
  · rw [hπ_parts] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA2
    · exact absurd hAcov hP₁_ncov
    · rcases Finset.mem_insert.mp hA2 with rfl | hASW
      · exact Finset.card_singleton _
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hASW
        exact Finset.card_singleton _
  · rw [hπ_parts] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA2
    · exact ⟨P₂, hπ_parts.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        hP₁P₂_coal⟩
    · rcases Finset.mem_insert.mp hA2 with rfl | hASW
      · exact ⟨P₁, hπ_parts.symm ▸ Finset.mem_insert_self _ _, hP₁P₂_coal.symm⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hASW
        exact ⟨P₁, hπ_parts.symm ▸ Finset.mem_insert_self _ _, by simpa using hw_coal w⟩

private lemma transversalCoalitionNumber_completeBipartiteUniform_of_card_right {r : ℕ}
    {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (hr : 3 ≤ r) (hW : 1 < Fintype.card W)
    (hgt : r + 1 < Fintype.card U + Fintype.card W)
    (hW_eq : Fintype.card W = r - 1) :
    (completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r + 1 := by
  let H := (completeBipartiteUniform r U W).toHypergraph
  have hr1 : 1 ≤ r := Nat.le_trans (by decide : 1 ≤ 3) hr
  obtain ⟨π₀, hπ₀, hπ₀_card⟩ := exists_trc_partition_bipartite_card_right hr hW hgt hW_eq
  apply le_antisymm
  · obtain ⟨π, hπ, hcard⟩ := Hypergraph.exists_isTransversalCoalitionPartition_card_eq ⟨π₀, hπ₀⟩
    rw [← hcard]
    by_contra hlt
    have hge : r + 2 ≤ π.parts.card := by omega
    have hno_vc : ∀ X ∈ π.parts, ¬ H.IsVertexCover (X : Set (U ⊕ W)) := by
      intro X hX hXcov
      obtain ⟨x, hxX⟩ := Finset.card_eq_one.mp (hπ.card_eq_one_of_isVertexCover hX hXcov)
      subst hxX
      rw [Finset.coe_singleton, isVertexCover_bipartite_of_card_right_iff hr1 hW_eq] at hXcov
      rcases hXcov with hlt_r | hallW
      · rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), ncard_univ_sum] at hlt_r
        omega
      · obtain ⟨w₁, w₂, hw₁₂⟩ := Fintype.one_lt_card_iff.mp hW
        have h1 : Sum.inr w₁ = x := Set.mem_singleton_iff.mp (hallW w₁)
        have h2 : Sum.inr w₂ = x := Set.mem_singleton_iff.mp (hallW w₂)
        exact hw₁₂ (Sum.inr.inj (h1.trans h2.symm))
    have hmiss_ge_r : ∀ {X Y : Finset (U ⊕ W)}, X ∈ π.parts → Y ∈ π.parts → X ≠ Y →
        r ≤ (Set.univ \ ((X : Set (U ⊕ W)) ∪ (Y : Set (U ⊕ W)))).ncard := by
      intro X Y hX hY hXY
      set R' := (π.parts.erase X).erase Y with hR'_def
      have hY_er : Y ∈ π.parts.erase X := Finset.mem_erase.mpr ⟨hXY.symm, hY⟩
      have hR'_card : r ≤ R'.card := by
        have hc1 := Finset.card_erase_add_one hX
        have hc2 := Finset.card_erase_add_one hY_er
        rw [← hR'_def] at hc2
        omega
      have hdisj_R' : (R' : Set (Finset (U ⊕ W))).PairwiseDisjoint id :=
        π.disjoint.subset (Finset.coe_subset.mpr
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      have hsub : R'.biUnion id ⊆ Finset.univ \ (X ∪ Y) := by
        intro z hz
        obtain ⟨Z, hZ, hzZ⟩ := Finset.mem_biUnion.mp hz
        have hZY : Z ≠ Y := (Finset.mem_erase.mp hZ).1
        have hZ' := (Finset.mem_erase.mp hZ).2
        have hZX : Z ≠ X := (Finset.mem_erase.mp hZ').1
        have hZπ : Z ∈ π.parts := (Finset.mem_erase.mp hZ').2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzXY ↦ ?_⟩
        rcases Finset.mem_union.mp hzXY with hzX | hzY
        · exact Finset.disjoint_left.mp (π.disjoint hZπ hX hZX) hzZ hzX
        · exact Finset.disjoint_left.mp (π.disjoint hZπ hY hZY) hzZ hzY
      have hle_card : R'.card ≤ (Finset.univ \ (X ∪ Y)).card := by
        calc R'.card = ∑ _ ∈ R', 1 := by simp
          _ ≤ ∑ Z ∈ R', Z.card := Finset.sum_le_sum fun Z hZ ↦
                Finset.one_le_card.mpr (π.nonempty_of_mem_parts
                  (Finset.erase_subset _ _ (Finset.erase_subset _ _ hZ)))
          _ = (R'.biUnion id).card := (Finset.card_biUnion hdisj_R').symm
          _ ≤ (Finset.univ \ (X ∪ Y)).card := Finset.card_le_card hsub
      have heq_ncard :
          (Set.univ \ ((X : Set (U ⊕ W)) ∪ (Y : Set (U ⊕ W)))).ncard =
            (Finset.univ \ (X ∪ Y)).card := by
        rw [← Finset.coe_union, ← Finset.coe_univ, ← Finset.coe_sdiff, Set.ncard_coe_finset]
      omega
    have hcoal_allW : ∀ {X Y : Finset (U ⊕ W)}, X ∈ π.parts → Y ∈ π.parts →
        H.IsTransversalCoalition (X : Set (U ⊕ W)) (Y : Set (U ⊕ W)) →
        ∀ w : W, Sum.inr w ∈ (X : Set (U ⊕ W)) ∪ (Y : Set (U ⊕ W)) := by
      intro X Y hX hY hXY
      have hne : X ≠ Y := fun h ↦ hXY.ne (congrArg (fun S : Finset (U ⊕ W) ↦ (S : Set (U ⊕ W))) h)
      rcases (isVertexCover_bipartite_of_card_right_iff hr1 hW_eq).mp hXY.isVertexCover_union
        with hlt_r | hallW
      · exact absurd hlt_r (Nat.not_lt_of_ge (hmiss_ge_r hX hY hne))
      · exact hallW
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < π.parts.card)
    obtain ⟨B, hB, hAB⟩ := hπ.exists_isTransversalCoalition hA (hno_vc A hA)
    have hAB_ne : A ≠ B :=
      fun h ↦ hAB.ne (congrArg (fun S : Finset (U ⊕ W) ↦ (S : Set (U ⊕ W))) h)
    have hAB_W : ∀ w : W, Sum.inr w ∈ (A : Set (U ⊕ W)) ∪ (B : Set (U ⊕ W)) :=
      hcoal_allW hA hB hAB
    have hR_pos : 0 < ((π.parts.erase A).erase B).card := by
      have hc1 := Finset.card_erase_add_one hA
      have hc2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB_ne.symm, hB⟩)
      omega
    obtain ⟨C, hCR⟩ := Finset.card_pos.mp hR_pos
    have hCB : C ≠ B := (Finset.mem_erase.mp hCR).1
    have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hCR).2).1
    have hC : C ∈ π.parts := (Finset.mem_erase.mp (Finset.mem_erase.mp hCR).2).2
    obtain ⟨D, hD, hCD⟩ := hπ.exists_isTransversalCoalition hC (hno_vc C hC)
    have hCD_W : ∀ w : W, Sum.inr w ∈ (C : Set (U ⊕ W)) ∪ (D : Set (U ⊕ W)) :=
      hcoal_allW hC hD hCD
    have hD_W : ∀ w : W, Sum.inr w ∈ (D : Set (U ⊕ W)) := by
      intro w
      rcases hCD_W w with hwC | hwD
      · rcases hAB_W w with hwA | hwB
        · exact absurd hwA (Finset.disjoint_left.mp (π.disjoint hC hA hCA) hwC)
        · exact absurd hwB (Finset.disjoint_left.mp (π.disjoint hC hB hCB) hwC)
      · exact hwD
    exact hCD.not_isVertexCover_right
      ((isVertexCover_bipartite_of_card_right_iff hr1 hW_eq).mpr (Or.inr hD_W))
  · rw [← hπ₀_card]
    exact Hypergraph.card_le_transversalCoalitionNumber hπ₀

/-- When `3 ≤ r`, `1 < Fintype.card U`, `1 < Fintype.card W`,
`r + 1 < Fintype.card U + Fintype.card W`, and one of the two parts has size `r - 1`, the complete
bipartite `r`-uniform hypergraph has transversal coalition number `r + 1`. -/
theorem theorem3_part3 {r : ℕ} {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (hr : 3 ≤ r) (hU : 1 < Fintype.card U) (hW : 1 < Fintype.card W)
    (hgt : r + 1 < Fintype.card U + Fintype.card W)
    (hside : Fintype.card U = r - 1 ∨ Fintype.card W = r - 1) :
    (completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber = r + 1 := by
  rcases hside with hU_eq | hW_eq
  · rw [transversalCoalitionNumber_completeBipartiteUniform_comm]
    exact transversalCoalitionNumber_completeBipartiteUniform_of_card_right hr hU (by omega) hU_eq
  · exact transversalCoalitionNumber_completeBipartiteUniform_of_card_right hr hW hgt hW_eq

end CompleteBipartite

section CompleteMultipartite

private def multipartiteFiber {r : ℕ} (s : Fin r → ℕ) (i : Fin r) :
    Finset (Σ k : Fin r, Fin (s k)) :=
  Finset.univ.image (fun j : Fin (s i) ↦ (⟨i, j⟩ : Σ k : Fin r, Fin (s k)))

private lemma mem_multipartiteFiber_iff {r : ℕ} {s : Fin r → ℕ} {i : Fin r}
    {x : Σ k : Fin r, Fin (s k)} :
    x ∈ multipartiteFiber s i ↔ x.1 = i := by
  simp only [multipartiteFiber, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro hx
    rcases x with ⟨k, j⟩
    dsimp only at hx
    subst hx
    exact ⟨j, rfl⟩

private lemma card_multipartiteFiber {r : ℕ} (s : Fin r → ℕ) (i : Fin r) :
    (multipartiteFiber s i).card = s i := by
  rw [multipartiteFiber,
    Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ eq_of_heq (Sigma.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

private lemma isVertexCover_completeMultipartite_iff_fiber {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i, 1 ≤ s i) {T : Set (Σ i : Fin r, Fin (s i))} :
    (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph.IsVertexCover T ↔
      ∃ i : Fin r, (multipartiteFiber s i : Set (Σ k : Fin r, Fin (s k))) ⊆ T := by
  rw [isVertexCover_completeMultipartite_iff hs]
  refine exists_congr fun i ↦ ?_
  constructor
  · intro hi x hx
    rcases x with ⟨k, j⟩
    have hk : k = i := mem_multipartiteFiber_iff.mp (Finset.mem_coe.mp hx)
    subst hk
    exact hi j
  · intro hsub j
    exact hsub (Finset.mem_coe.mpr (mem_multipartiteFiber_iff.mpr rfl))

private def fiberTwoPartition {r : ℕ} (s : Fin r → ℕ) (i : Fin r) (h2 : 2 ≤ s i) :
    Finpartition (multipartiteFiber s i) :=
  let v₀ : Σ k : Fin r, Fin (s k) := ⟨i, ⟨0, by omega⟩⟩
  let v₁ : Σ k : Fin r, Fin (s k) := ⟨i, ⟨1, h2⟩⟩
  let A₁ : Finset (Σ k : Fin r, Fin (s k)) := {v₀}
  let A₂ : Finset (Σ k : Fin r, Fin (s k)) := multipartiteFiber s i \ A₁
  have hv₀_mem : v₀ ∈ multipartiteFiber s i := mem_multipartiteFiber_iff.mpr rfl
  have hv₁_A₂ : v₁ ∈ A₂ := Finset.mem_sdiff.mpr ⟨mem_multipartiteFiber_iff.mpr rfl, by
    rw [Finset.mem_singleton]
    intro h
    have hj : (⟨1, h2⟩ : Fin (s i)) = ⟨0, by omega⟩ := eq_of_heq (Sigma.mk.inj h).2
    exact absurd (congrArg Fin.val hj) (by simp)⟩
  Finpartition.ofExistsUnique {A₁, A₂}
    (fun P hP ↦ by
      rcases Finset.mem_insert.mp hP with rfl | hP2
      · exact Finset.singleton_subset_iff.mpr hv₀_mem
      · rw [Finset.mem_singleton.mp hP2]
        exact Finset.sdiff_subset)
    (fun x hx ↦ by
      by_cases hxv : x = v₀
      · subst hxv
        refine ⟨A₁, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩, ?_⟩
        rintro Q ⟨hQ, hxQ⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQ2
        · rfl
        · rw [Finset.mem_singleton.mp hQ2] at hxQ
          exact absurd (Finset.mem_singleton_self _) (Finset.mem_sdiff.mp hxQ).2
      · refine ⟨A₂, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxv⟩⟩, ?_⟩
        rintro Q ⟨hQ, hxQ⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQ2
        · exact absurd (Finset.mem_singleton.mp hxQ) hxv
        · exact Finset.mem_singleton.mp hQ2)
    (fun hemp ↦ by
      rcases Finset.mem_insert.mp hemp with h1 | h2
      · exact Finset.singleton_ne_empty _ h1.symm
      · exact Finset.Nonempty.ne_empty ⟨v₁, hv₁_A₂⟩ (Finset.mem_singleton.mp h2).symm)

private lemma parts_fiberTwoPartition {r : ℕ} (s : Fin r → ℕ) (i : Fin r) (h2 : 2 ≤ s i) :
    (fiberTwoPartition s i h2).parts =
      {({⟨i, ⟨0, by omega⟩⟩} : Finset (Σ k : Fin r, Fin (s k))),
        multipartiteFiber s i \ {⟨i, ⟨0, by omega⟩⟩}} := rfl

private lemma card_parts_fiberTwoPartition {r : ℕ} (s : Fin r → ℕ) (i : Fin r) (h2 : 2 ≤ s i) :
    (fiberTwoPartition s i h2).parts.card = 2 := by
  let v₀ : Σ k : Fin r, Fin (s k) := ⟨i, ⟨0, by omega⟩⟩
  let A₁ : Finset (Σ k : Fin r, Fin (s k)) := {v₀}
  let A₂ : Finset (Σ k : Fin r, Fin (s k)) := multipartiteFiber s i \ A₁
  have hne : A₁ ≠ A₂ := by
    intro heq
    have hm : v₀ ∈ A₂ := heq ▸ Finset.mem_singleton_self v₀
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self v₀)
  exact Finset.card_pair hne

private def fiberCoalitionPartition {r : ℕ} (s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i) (i : Fin r) :
    Finpartition (multipartiteFiber s i) :=
  if h1 : s i = 1 then ⊥
  else fiberTwoPartition s i (by have := hs i; omega)

private lemma fiberCoalitionPartition_of_eq_one {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {i : Fin r} (h1 : s i = 1) :
    fiberCoalitionPartition s hs i = ⊥ := by
  unfold fiberCoalitionPartition
  split_ifs
  rfl

private lemma fiberCoalitionPartition_of_two_le {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {i : Fin r} (h2 : 2 ≤ s i) :
    fiberCoalitionPartition s hs i = fiberTwoPartition s i h2 := by
  unfold fiberCoalitionPartition
  split_ifs with h1
  · omega
  · rfl

private lemma exists_trc_partition_completeMultipartite {r : ℕ} {s : Fin r → ℕ}
    (hs : ∀ i, 1 ≤ s i) :
    ∃ π : Finpartition (Finset.univ : Finset (Σ i : Fin r, Fin (s i))),
      (TauCeti.UniformHypergraph.completeMultipartite
        s).toHypergraph.IsTransversalCoalitionPartition π ∧
        π.parts.card =
          (Finset.univ.filter fun i : Fin r ↦ s i = 1).card +
            2 * (Finset.univ.filter fun i : Fin r ↦ 2 ≤ s i).card := by
  let V := Σ i : Fin r, Fin (s i)
  let H := (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph
  let P : ∀ i : Fin r, Finpartition (multipartiteFiber s i) := fiberCoalitionPartition s hs
  have hsupIndep : (Finset.univ : Finset (Fin r)).SupIndep (multipartiteFiber s) := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((mem_multipartiteFiber_iff.mp hx₁).symm.trans (mem_multipartiteFiber_iff.mp hx₂))
  have hsup_eq : (Finset.univ : Finset (Fin r)).sup (multipartiteFiber s) =
      (Finset.univ : Finset V) := by
    ext x
    rw [Finset.mem_sup]
    exact ⟨fun _ ↦ Finset.mem_univ x,
      fun _ ↦ ⟨x.1, Finset.mem_univ _, mem_multipartiteFiber_iff.mpr rfl⟩⟩
  let π : Finpartition (Finset.univ : Finset V) := (Finpartition.combine P hsupIndep).copy hsup_eq
  have hπ_parts : π.parts = Finset.univ.biUnion (fun i : Fin r ↦ (P i).parts) := by
    simp [π, Finpartition.copy_parts, Finpartition.combine_parts]
  have hdisj_parts : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i : Fin r ↦ (P i).parts) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨x, hxA⟩ := (P i₁).nonempty_of_mem_parts hA₁
    have hx₁ : x.1 = i₁ := mem_multipartiteFiber_iff.mp ((P i₁).le hA₁ hxA)
    have hx₂ : x.1 = i₂ := mem_multipartiteFiber_iff.mp ((P i₂).le hA₂ hxA)
    exact hne (hx₁.symm.trans hx₂)
  have hcard : π.parts.card =
      (Finset.univ.filter fun i : Fin r ↦ s i = 1).card +
        2 * (Finset.univ.filter fun i : Fin r ↦ 2 ≤ s i).card := by
    set I₁ := Finset.univ.filter fun i : Fin r ↦ s i = 1
    set I₂ := Finset.univ.filter fun i : Fin r ↦ 2 ≤ s i
    have huniv : I₁ ∪ I₂ = Finset.univ := by
      ext i
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hs i
      omega
    have hdisjI : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      omega
    rw [hπ_parts, Finset.card_biUnion hdisj_parts]
    have hsum_all : ∑ i : Fin r, (P i).parts.card =
        ∑ i ∈ I₁, (P i).parts.card + ∑ i ∈ I₂, (P i).parts.card := by
      rw [← Finset.sum_union hdisjI, huniv]
    have hsum₁ : ∑ i ∈ I₁, (P i).parts.card = I₁.card := by
      calc ∑ i ∈ I₁, (P i).parts.card = ∑ _ ∈ I₁, 1 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have h1 : s i = 1 := (Finset.mem_filter.mp hi).2
            dsimp only [P]
            rw [fiberCoalitionPartition_of_eq_one hs h1, Finpartition.card_bot,
              card_multipartiteFiber, h1]
        _ = I₁.card := by simp
    have hsum₂ : ∑ i ∈ I₂, (P i).parts.card = 2 * I₂.card := by
      calc ∑ i ∈ I₂, (P i).parts.card = ∑ _ ∈ I₂, 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have h2 : 2 ≤ s i := (Finset.mem_filter.mp hi).2
            dsimp only [P]
            rw [fiberCoalitionPartition_of_two_le hs h2, card_parts_fiberTwoPartition]
        _ = 2 * I₂.card := by simp [mul_comm]
    rw [hsum_all, hsum₁, hsum₂]
  refine ⟨π, ?_, hcard⟩
  rw [Hypergraph.isTransversalCoalitionPartition_iff]
  refine ⟨by simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet], fun A hA hAcov ↦ ?_,
    fun A hA hAncov ↦ ?_⟩
  · rw [hπ_parts, Finset.mem_biUnion] at hA
    obtain ⟨i, -, hAi⟩ := hA
    by_cases h1 : s i = 1
    · dsimp only [P] at hAi
      rw [fiberCoalitionPartition_of_eq_one hs h1] at hAi
      obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hAi
      exact Finset.card_singleton x
    · exfalso
      have h2 : 2 ≤ s i := by have := hs i; omega
      dsimp only [P] at hAi
      rw [fiberCoalitionPartition_of_two_le hs h2] at hAi
      have hA_sub : A ⊆ multipartiteFiber s i := (fiberTwoPartition s i h2).le hAi
      obtain ⟨k, hk⟩ := (isVertexCover_completeMultipartite_iff_fiber hs).mp hAcov
      have hki : k = i := by
        have hv : (⟨k, ⟨0, hs k⟩⟩ : V) ∈ A :=
          Finset.mem_coe.mp (hk (Finset.mem_coe.mpr (mem_multipartiteFiber_iff.mpr rfl)))
        exact mem_multipartiteFiber_iff.mp (hA_sub hv)
      subst hki
      have hcardA : A.card = s k :=
        le_antisymm (Finset.card_le_card hA_sub |>.trans (card_multipartiteFiber s k).le)
          ((card_multipartiteFiber s k).symm.le.trans
            (Finset.card_le_card (Finset.coe_subset.mp hk)))
      rw [parts_fiberTwoPartition] at hAi
      rcases Finset.mem_insert.mp hAi with hA1 | hA2
      · rw [hA1, Finset.card_singleton] at hcardA
        omega
      · have hv₀k : (⟨k, ⟨0, by omega⟩⟩ : V) ∈ multipartiteFiber s k :=
          mem_multipartiteFiber_iff.mpr rfl
        rw [Finset.mem_singleton.mp hA2,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀k),
          card_multipartiteFiber, Finset.card_singleton] at hcardA
        omega
  · rw [hπ_parts, Finset.mem_biUnion] at hA
    obtain ⟨i, -, hAi⟩ := hA
    by_cases h1 : s i = 1
    · exfalso
      dsimp only [P] at hAi
      rw [fiberCoalitionPartition_of_eq_one hs h1] at hAi
      obtain ⟨x, hx_fib, rfl⟩ := Finpartition.mem_bot_iff.mp hAi
      have hxi : x.1 = i := mem_multipartiteFiber_iff.mp hx_fib
      apply hAncov
      rw [isVertexCover_completeMultipartite_iff_fiber hs]
      refine ⟨i, fun y hy ↦ ?_⟩
      have hyi : y.1 = i := mem_multipartiteFiber_iff.mp (Finset.mem_coe.mp hy)
      rcases x with ⟨kx, jx⟩
      rcases y with ⟨ky, jy⟩
      dsimp only at hxi hyi
      subst hxi
      subst hyi
      have hj : jy = jx := Fin.ext (by omega)
      subst hj
      exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
    · have h2 : 2 ≤ s i := by have := hs i; omega
      dsimp only [P] at hAi
      rw [fiberCoalitionPartition_of_two_le hs h2, parts_fiberTwoPartition] at hAi
      let v₀ : V := ⟨i, ⟨0, by omega⟩⟩
      let A₁ : Finset V := {v₀}
      let A₂ : Finset V := multipartiteFiber s i \ A₁
      have hA₁_mem : A₁ ∈ π.parts := by
        rw [hπ_parts, Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ _, ?_⟩
        dsimp only [P]
        rw [fiberCoalitionPartition_of_two_le hs h2, parts_fiberTwoPartition]
        exact Finset.mem_insert_self _ _
      have hA₂_mem : A₂ ∈ π.parts := by
        rw [hπ_parts, Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ _, ?_⟩
        dsimp only [P]
        rw [fiberCoalitionPartition_of_two_le hs h2, parts_fiberTwoPartition]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hA₁_ncov : ¬ H.IsVertexCover (A₁ : Set V) := by
        rw [isVertexCover_completeMultipartite_iff_fiber hs]
        rintro ⟨k, hk⟩
        have hki : k = i := by
          have hv : (⟨k, ⟨0, hs k⟩⟩ : V) ∈ A₁ :=
            Finset.mem_coe.mp (hk (Finset.mem_coe.mpr (mem_multipartiteFiber_iff.mpr rfl)))
          exact congrArg Sigma.fst (Finset.mem_singleton.mp hv)
        subst hki
        have hv₁ : (⟨k, ⟨1, h2⟩⟩ : V) ∈ A₁ :=
          Finset.mem_coe.mp (hk (Finset.mem_coe.mpr (mem_multipartiteFiber_iff.mpr rfl)))
        have heq := Finset.mem_singleton.mp hv₁
        have hj : (⟨1, h2⟩ : Fin (s k)) = ⟨0, by omega⟩ := eq_of_heq (Sigma.mk.inj heq).2
        exact absurd (congrArg Fin.val hj) (by simp)
      have hA₂_ncov : ¬ H.IsVertexCover (A₂ : Set V) := by
        rw [isVertexCover_completeMultipartite_iff_fiber hs]
        rintro ⟨k, hk⟩
        have hv₀k : (⟨k, ⟨0, hs k⟩⟩ : V) ∈ A₂ :=
          Finset.mem_coe.mp (hk (Finset.mem_coe.mpr (mem_multipartiteFiber_iff.mpr rfl)))
        have hki : k = i := mem_multipartiteFiber_iff.mp (Finset.sdiff_subset hv₀k)
        subst hki
        exact (Finset.mem_sdiff.mp hv₀k).2 (Finset.mem_singleton_self _)
      have hcoal : H.IsTransversalCoalition (A₁ : Set V) (A₂ : Set V) := by
        rw [Hypergraph.isTransversalCoalition_iff]
        refine ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, hA₁_ncov, hA₂_ncov, ?_⟩
        rw [isVertexCover_completeMultipartite_iff_fiber hs]
        refine ⟨i, ?_⟩
        have hunion : A₁ ∪ A₂ = multipartiteFiber s i :=
          Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            (mem_multipartiteFiber_iff.mpr rfl))
        rw [← Finset.coe_union, hunion]
      rcases Finset.mem_insert.mp hAi with hA1 | hA2
      · rw [hA1]
        exact ⟨A₂, hA₂_mem, hcoal⟩
      · rw [Finset.mem_singleton.mp hA2]
        exact ⟨A₁, hA₁_mem, hcoal.symm⟩

/-- Exact formula for the transversal coalition number of the complete `r`-partite `r`-uniform
hypergraph with nonempty parts (`∀ i, 1 ≤ s i`): each part of size `1` contributes `1` and each
part of size at least `2` contributes `2`. -/
theorem theorem4_exact {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) :
    (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph.transversalCoalitionNumber =
      (Finset.univ.filter fun i : Fin r ↦ s i = 1).card +
        2 * (Finset.univ.filter fun i : Fin r ↦ 2 ≤ s i).card := by
  classical
  let V := Σ i : Fin r, Fin (s i)
  let H := (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph
  set I₁ := Finset.univ.filter fun i : Fin r ↦ s i = 1
  set I₂ := Finset.univ.filter fun i : Fin r ↦ 2 ≤ s i
  obtain ⟨π₀, hπ₀, hπ₀_card⟩ := exists_trc_partition_completeMultipartite hs
  apply le_antisymm
  · obtain ⟨π, hπ, hcard⟩ := Hypergraph.exists_isTransversalCoalitionPartition_card_eq ⟨π₀, hπ₀⟩
    rw [← hcard]
    set VC := π.parts.filter fun A : Finset V ↦ H.IsVertexCover (A : Set V)
    set NVC := π.parts.filter fun A : Finset V ↦ ¬ H.IsVertexCover (A : Set V)
    have hsplit : π.parts.card = VC.card + NVC.card :=
      (Finset.card_filter_add_card_filter_not
        (fun A : Finset V ↦ H.IsVertexCover (A : Set V))).symm
    have hVC_le : VC.card ≤ I₁.card := by
      have hex_i1 : ∀ A : VC, ∃ i ∈ I₁, (⟨i, ⟨0, hs i⟩⟩ : V) ∈ A.1 := by
        intro A
        have hAπ : A.1 ∈ π.parts := (Finset.mem_filter.mp A.2).1
        have hAcov : H.IsVertexCover (A.1 : Set V) := (Finset.mem_filter.mp A.2).2
        have hAcard : A.1.card = 1 := hπ.card_eq_one_of_isVertexCover hAπ hAcov
        obtain ⟨i, hi_sub⟩ := (isVertexCover_completeMultipartite_iff_fiber hs).mp hAcov
        have hsub_fin : multipartiteFiber s i ⊆ A.1 := Finset.coe_subset.mp hi_sub
        have hsi_le : s i ≤ 1 := by
          calc s i = (multipartiteFiber s i).card := (card_multipartiteFiber s i).symm
            _ ≤ A.1.card := Finset.card_le_card hsub_fin
            _ = 1 := hAcard
        have hsi_eq : s i = 1 := le_antisymm hsi_le (hs i)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi_eq⟩,
          hsub_fin (mem_multipartiteFiber_iff.mpr rfl)⟩
      let f : VC → I₁ := fun A ↦ ⟨(hex_i1 A).choose, (hex_i1 A).choose_spec.1⟩
      have hfinj : Function.Injective f := by
        intro A₁ A₂ heq
        have hi : (hex_i1 A₁).choose = (hex_i1 A₂).choose := congrArg Subtype.val heq
        have hm₁ : (⟨(hex_i1 A₁).choose, ⟨0, hs _⟩⟩ : V) ∈ A₁.1 := (hex_i1 A₁).choose_spec.2
        have hm₂ : (⟨(hex_i1 A₁).choose, ⟨0, hs _⟩⟩ : V) ∈ A₂.1 := by
          have h2 := (hex_i1 A₂).choose_spec.2
          rw [← hi] at h2
          exact h2
        by_contra hne
        have hA₁π := (Finset.mem_filter.mp A₁.2).1
        have hA₂π := (Finset.mem_filter.mp A₂.2).1
        exact Finset.disjoint_left.mp
          (π.disjoint hA₁π hA₂π (fun h ↦ hne (Subtype.ext h))) hm₁ hm₂
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hfinj
    have hNVC_le : NVC.card ≤ 2 * I₂.card := by
      have hex_i2 : ∀ A : NVC, ∃ i ∈ I₂,
          (A.1 ∩ multipartiteFiber s i).Nonempty ∧
            ∃ B ∈ π.parts, multipartiteFiber s i ⊆ A.1 ∪ B := by
        intro A
        have hAπ : A.1 ∈ π.parts := (Finset.mem_filter.mp A.2).1
        have hAncov : ¬ H.IsVertexCover (A.1 : Set V) := (Finset.mem_filter.mp A.2).2
        obtain ⟨B, hBπ, hAB⟩ := hπ.exists_isTransversalCoalition hAπ hAncov
        obtain ⟨i, hi_sub⟩ :=
          (isVertexCover_completeMultipartite_iff_fiber hs).mp hAB.isVertexCover_union
        have hsub_AB : multipartiteFiber s i ⊆ A.1 ∪ B := by
          rw [← Finset.coe_subset, Finset.coe_union]
          exact hi_sub
        have hA_hit : (A.1 ∩ multipartiteFiber s i).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub_B : multipartiteFiber s i ⊆ B := fun x hx ↦ by
            rcases Finset.mem_union.mp (hsub_AB hx) with hxA | hxB
            · have hm : x ∈ A.1 ∩ multipartiteFiber s i := Finset.mem_inter.mpr ⟨hxA, hx⟩
              rw [hemp] at hm
              exact absurd hm (Finset.notMem_empty x)
            · exact hxB
          exact hAB.not_isVertexCover_right
            ((isVertexCover_completeMultipartite_iff_fiber hs).mpr
              ⟨i, Finset.coe_subset.mpr hsub_B⟩)
        have hB_hit : (B ∩ multipartiteFiber s i).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub_A : multipartiteFiber s i ⊆ A.1 := fun x hx ↦ by
            rcases Finset.mem_union.mp (hsub_AB hx) with hxA | hxB
            · exact hxA
            · have hm : x ∈ B ∩ multipartiteFiber s i := Finset.mem_inter.mpr ⟨hxB, hx⟩
              rw [hemp] at hm
              exact absurd hm (Finset.notMem_empty x)
          exact hAncov
            ((isVertexCover_completeMultipartite_iff_fiber hs).mpr
              ⟨i, Finset.coe_subset.mpr hsub_A⟩)
        obtain ⟨x, hx⟩ := hA_hit
        obtain ⟨y, hy⟩ := hB_hit
        have hxy : x ≠ y := fun h ↦
          Set.disjoint_left.mp hAB.disjoint_sets (Finset.mem_inter.mp hx).1
            (h ▸ (Finset.mem_inter.mp hy).1)
        have h2 : 2 ≤ s i := by
          rw [← card_multipartiteFiber s i]
          exact Finset.one_lt_card.mpr
            ⟨x, (Finset.mem_inter.mp hx).2, y, (Finset.mem_inter.mp hy).2, hxy⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ⟨x, hx⟩, B, hBπ, hsub_AB⟩
      let g : NVC → I₂ := fun A ↦ ⟨(hex_i2 A).choose, (hex_i2 A).choose_spec.1⟩
      have hfib_le2 : ∀ b : I₂,
          ((Finset.univ : Finset NVC).filter (fun A ↦ g A = b)).card ≤ 2 := by
        intro b
        set F := (Finset.univ : Finset NVC).filter (fun A ↦ g A = b)
        by_cases hFne : F.Nonempty
        · obtain ⟨A₀, hA₀F⟩ := hFne
          have hgA₀ : (hex_i2 A₀).choose = b.1 :=
            congrArg Subtype.val (Finset.mem_filter.mp hA₀F).2
          obtain ⟨B₀, hB₀π, hsub₀⟩ := (hex_i2 A₀).choose_spec.2.2
          rw [hgA₀] at hsub₀
          have himg_sub : F.image (fun A : NVC ↦ A.1) ⊆ {A₀.1, B₀} := by
            intro C hC
            obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hC
            have hgA : (hex_i2 A).choose = b.1 :=
              congrArg Subtype.val (Finset.mem_filter.mp hAF).2
            obtain ⟨x, hx⟩ := (hex_i2 A).choose_spec.2.1
            have hxA : x ∈ A.1 := (Finset.mem_inter.mp hx).1
            have hxb : x ∈ multipartiteFiber s b.1 := by
              have hxf := (Finset.mem_inter.mp hx).2
              rwa [hgA] at hxf
            have hAπ : A.1 ∈ π.parts := (Finset.mem_filter.mp A.2).1
            have hA₀π : A₀.1 ∈ π.parts := (Finset.mem_filter.mp A₀.2).1
            rcases Finset.mem_union.mp (hsub₀ hxb) with hxA₀ | hxB₀
            · have heq : A.1 = A₀.1 := by
                by_contra hne
                exact Finset.disjoint_left.mp (π.disjoint hAπ hA₀π hne) hxA hxA₀
              exact Finset.mem_insert.mpr (Or.inl heq)
            · have heq : A.1 = B₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (π.disjoint hAπ hB₀π hne) hxA hxB₀
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq)
          calc F.card = (F.image (fun A : NVC ↦ A.1)).card :=
                (Finset.card_image_of_injective F Subtype.val_injective).symm
            _ ≤ ({A₀.1, B₀} : Finset (Finset V)).card := Finset.card_le_card himg_sub
            _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]
          omega
      calc NVC.card = (Finset.univ : Finset NVC).card := by simp
        _ = ∑ b ∈ (Finset.univ : Finset I₂),
              ((Finset.univ : Finset NVC).filter (fun A ↦ g A = b)).card :=
            Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
        _ ≤ ∑ _ ∈ (Finset.univ : Finset I₂), 2 := Finset.sum_le_sum fun b _ ↦ hfib_le2 b
        _ = 2 * I₂.card := by simp [mul_comm]
    omega
  · rw [← hπ₀_card]
    exact Hypergraph.card_le_transversalCoalitionNumber hπ₀

/-- Lower and upper bounds on the transversal coalition number of the complete `r`-partite
`r`-uniform hypergraph with nonempty parts (`∀ i, 1 ≤ s i`): `r ≤ C_τ(H) ≤ 2 * r`. -/
theorem theorem4_bounds {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) :
    r ≤ (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph.transversalCoalitionNumber ∧
      (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph.transversalCoalitionNumber ≤
        2 * r := by
  rw [theorem4_exact hs]
  set I₁ := Finset.univ.filter fun i : Fin r ↦ s i = 1
  set I₂ := Finset.univ.filter fun i : Fin r ↦ 2 ≤ s i
  have huniv : I₁ ∪ I₂ = Finset.univ := by
    ext i
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hs i
    omega
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    omega
  have hcard : I₁.card + I₂.card = r := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  omega

end CompleteMultipartite

end Papers.arxiv_2603_00664

end
