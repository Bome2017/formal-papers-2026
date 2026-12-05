module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

/-!
# Graph-Theoretic Preliminaries for the 3-Set Cover Integrality Gap

This module formalizes vertex-subset contraction, factor-critical graph bridges, the full
Gallai–Edmonds decomposition and matching characterization, and contraction preservation of
factor-criticality from Section 2 of Eli Berger and Ron Holzman,
"A sharp bound on the integrality gap in the 3-set cover problem" (`arXiv:2606.16921v1`):

1. Vertex-subset contraction `Papers.arxiv_2606_16921.SimpleGraph.contract` and bridges between
   `SimpleGraph.IsMatchOn` and `SimpleGraph.Subgraph.IsPerfectMatching` /
   `SimpleGraph.IsFactorCritical`.
2. The full Gallai–Edmonds decomposition (`Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsC`,
   component factor-criticality, bipartite matching avoiding any chosen component, perfect matching
   on `C`, and characterization of all maximum matchings), built on
   `PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds`.
3. Preservation of factor-criticality under contracting a vertex set whose complement admits a
   perfect matching
   (`Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.contract_of_hasPerfectMatching`).

## Main declarations

* **Contraction and factor-critical bridges**:
  `Papers.arxiv_2606_16921.SimpleGraph.contract`,
  `Papers.arxiv_2606_16921.SimpleGraph.contract_adj_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.contract_adj_some_some`,
  `Papers.arxiv_2606_16921.SimpleGraph.contract_adj_some_none`,
  `Papers.arxiv_2606_16921.SimpleGraph.contract_adj_none_some`,
  `Papers.arxiv_2606_16921.SimpleGraph.contract_adj_none_none`,
  `Papers.arxiv_2606_16921.SimpleGraph.contract_mono`,
  `Papers.arxiv_2606_16921.SimpleGraph.natCard_contract_verts`,
  `Papers.arxiv_2606_16921.SimpleGraph.natCard_contract_verts_lt`,
  `Papers.arxiv_2606_16921.SimpleGraph.card_contract_verts`,
  `Papers.arxiv_2606_16921.SimpleGraph.contractDeleteNoneIso`,
  `Papers.arxiv_2606_16921.SimpleGraph.contractDeleteNoneIso_apply_some`,
  `Papers.arxiv_2606_16921.SimpleGraph.contractDeleteNoneIso_symm_apply`,
  `Papers.arxiv_2606_16921.SimpleGraph.exists_isPerfectMatching_iff_exists_isMatchOn`,
  `Papers.arxiv_2606_16921.SimpleGraph.exists_isPerfectMatching_iff_of_iso`,
  `Papers.arxiv_2606_16921.SimpleGraph.isFactorCritical_iff_forall_exists_isMatchOn`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.odd_card`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.connected`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.mono`,
  `Papers.arxiv_2606_16921.SimpleGraph.isFactorCritical_of_card_eq_one`.
* **Gallai–Edmonds decomposition and corollaries**:
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsC`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsC_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.mem_gallaiEdmondsC`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_adj_mem_comp_or_A`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_maxMatch_restrict_comp_of_out`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_maxMatch_restrict_comp`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_comp_isFactorCritical`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsBipartiteAdj`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsBipartiteAdj_def`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsBipartiteAdj_iff`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_exists_matching_A_avoiding`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_card_A_lt_card_comps`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_C_has_perfectMatching`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_isMaxMatch_of_decomp`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_maxMatch_characterization`.
* **Contraction preserves factor-criticality**:
  `Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.contract_of_hasPerfectMatching`.

## Source correspondence

Corresponds to Section 2 of `3_cover.tex` (`arXiv:2606.16921v1`):
* `\label{thm:GE}`: `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_comp_isFactorCritical`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_exists_matching_A_avoiding`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_C_has_perfectMatching`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_isMaxMatch_of_decomp`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_maxMatch_characterization`.
* `\label{cor:NBR}`: `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_adj_mem_comp_or_A`.
* `\label{cor:BP}`:
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_exists_matching_A_avoiding`,
  `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_card_A_lt_card_comps`.
* `\label{cor:MM}`: `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmonds_maxMatch_restrict_comp`.
* `\label{lem:PM}`:
  `Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.contract_of_hasPerfectMatching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16921

namespace SimpleGraph

open Finset _root_.SimpleGraph

/-! ### 1. Vertex-Subset Contraction and Factor-Critical Bridges -/

section Contraction

variable {V : Type*}

/-- Contraction `G / X` of a vertex subset `X : Set V` in a simple graph `G`:
remaining vertices `u : {v : V // v ∉ X}` are represented by `some u` and the contracted
vertex `v_X` is represented by `none`. Two remaining vertices are adjacent iff they are
adjacent in `G`, and `some u` is adjacent to `none` iff `u` has a `G`-neighbor in `X`. -/
def contract (G : SimpleGraph V) (X : Set V) : SimpleGraph (Option {v : V // v ∉ X}) where
  Adj a b := match a, b with
    | some u, some w => G.Adj u.1 w.1
    | some u, none => ∃ v ∈ X, G.Adj u.1 v
    | none, some w => ∃ v ∈ X, G.Adj v w.1
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | w) h
    · exact h
    · exact h.imp fun v hv ↦ ⟨hv.1, hv.2.symm⟩
    · exact h.imp fun v hv ↦ ⟨hv.1, hv.2.symm⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u.1 h⟩

@[simp, grind =]
lemma contract_adj_some_some (G : SimpleGraph V) (X : Set V) (u w : {v : V // v ∉ X}) :
    (contract G X).Adj (some u) (some w) ↔ G.Adj u.1 w.1 := Iff.rfl

@[simp, grind =]
lemma contract_adj_some_none (G : SimpleGraph V) (X : Set V) (u : {v : V // v ∉ X}) :
    (contract G X).Adj (some u) none ↔ ∃ v ∈ X, G.Adj u.1 v := Iff.rfl

@[simp, grind =]
lemma contract_adj_none_some (G : SimpleGraph V) (X : Set V) (w : {v : V // v ∉ X}) :
    (contract G X).Adj none (some w) ↔ ∃ v ∈ X, G.Adj v w.1 := Iff.rfl

lemma contract_adj_none_none (G : SimpleGraph V) (X : Set V) :
    ¬ (contract G X).Adj none none := id

/-- Adjacency characterization for the vertex contraction `contract G X`. -/
lemma contract_adj_iff (G : SimpleGraph V) (X : Set V)
    (a b : Option {v : V // v ∉ X}) :
    (contract G X).Adj a b ↔ match a, b with
      | some u, some w => G.Adj u.1 w.1
      | some u, none => ∃ v ∈ X, G.Adj u.1 v
      | none, some w => ∃ v ∈ X, G.Adj v w.1
      | none, none => False := Iff.rfl

/-- Contraction is monotone in the underlying simple graph. -/
lemma contract_mono {G G' : SimpleGraph V} (h : G ≤ G') (X : Set V) :
    contract G X ≤ contract G' X := by
  rintro (_ | u) (_ | w) hadj
  · exact hadj
  · exact hadj.imp fun v hv ↦ ⟨hv.1, h hv.2⟩
  · exact hadj.imp fun v hv ↦ ⟨hv.1, h hv.2⟩
  · exact h hadj

/-- Cardinality identity for the vertex set of `contract G X` on a finite type `V`. -/
lemma natCard_contract_verts [Finite V] (X : Set V) :
    Nat.card (Option {v : V // v ∉ X}) + X.ncard = Nat.card V + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h1 : Nat.card (Option {v : V // v ∉ X}) = Nat.card {v : V // v ∉ X} + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have h2 : Nat.card {v : V // v ∉ X} = (Xᶜ).ncard := by
    change Nat.card (Xᶜ : Set V) = (Xᶜ).ncard
    exact Nat.card_coe_set_eq Xᶜ
  rw [h1, h2, add_assoc, add_comm 1 X.ncard, ← add_assoc, Set.ncard_compl_add_ncard]

/-- Contracting a set `X` with `2 ≤ X.ncard` strictly decreases vertex cardinality. -/
lemma natCard_contract_verts_lt [Finite V] {X : Set V} (hX : 2 ≤ X.ncard) :
    Nat.card (Option {v : V // v ∉ X}) < Nat.card V := by
  have h := natCard_contract_verts (V := V) X
  omega

/-- Cardinality of the vertex set of `contract G X` for a finite graph `G` and finite subset
`X : Finset V`. -/
lemma card_contract_verts [Fintype V] (X : Finset V)
    [Fintype (Option {v : V // v ∉ (X : Set V)})] :
    Fintype.card (Option {v : V // v ∉ (X : Set V)}) = Fintype.card V - X.card + 1 := by
  have hnat := natCard_contract_verts (V := V) (X : Set V)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hnat
  have hle : X.card ≤ Fintype.card V := X.card_le_univ
  omega

/-- Deleting the contracted vertex `none` from `contract G X` is isomorphic to `G.induce Xᶜ`. -/
def contractDeleteNoneIso (G : SimpleGraph V) (X : Set V) :
    (contract G X).induce ({none}ᶜ : Set (Option {v : V // v ∉ X})) ≃g G.induce Xᶜ where
  toEquiv :=
    { toFun := fun a ↦ match a with
        | ⟨some u, _⟩ => u
        | ⟨none, h⟩ => (h rfl).elim
      invFun := fun u ↦ ⟨some u, Option.some_ne_none u⟩
      left_inv := by
        rintro ⟨_ | u, h⟩
        · exact (h rfl).elim
        · rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨_ | u, hu⟩ ⟨_ | w, hw⟩
    · exact (hu rfl).elim
    · exact (hu rfl).elim
    · exact (hw rfl).elim
    · exact Iff.rfl

@[simp]
lemma contractDeleteNoneIso_apply_some (G : SimpleGraph V) (X : Set V)
    (u : {v : V // v ∉ X}) (h : (some u : Option {v : V // v ∉ X}) ∈ ({none}ᶜ : Set _)) :
    contractDeleteNoneIso G X ⟨some u, h⟩ = u := rfl

@[simp]
lemma contractDeleteNoneIso_symm_apply (G : SimpleGraph V) (X : Set V) (u : (Xᶜ : Set V)) :
    (contractDeleteNoneIso G X).symm u = ⟨some u, Option.some_ne_none u⟩ := rfl

end Contraction

section FactorCriticalBridges

variable {V W : Type*}

/-- Bridge between `Subgraph.IsPerfectMatching` on `G.induce S` and a full `IsMatchOn` on `S`. -/
theorem exists_isPerfectMatching_iff_exists_isMatchOn (G : SimpleGraph V) (S : Finset V) :
    (∃ M : (G.induce (S : Set V)).Subgraph, M.IsPerfectMatching) ↔
      ∃ m, G.IsMatchOn S m ∧ matchedOn S m = S.card := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    have huniq : ∀ x : (S : Set V), ∃! y : (S : Set V), M.Adj x y :=
      Subgraph.isPerfectMatching_iff.mp hM
    let m : V → Option V := fun v ↦
      if hv : v ∈ S then some ((huniq ⟨v, hv⟩).choose).1 else none
    refine ⟨m, ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
    · simp only [m] at huv
      split_ifs at huv with hu
      · cases huv
        have hadj := (huniq ⟨u, hu⟩).choose_spec.1
        exact ⟨hu, (huniq ⟨u, hu⟩).choose.2, hadj.adj_sub⟩
    · simp only [m] at huv
      split_ifs at huv with hu
      · cases huv
        have hv : (huniq ⟨u, hu⟩).choose.1 ∈ S := (huniq ⟨u, hu⟩).choose.2
        have hadj : M.Adj ⟨u, hu⟩ (huniq ⟨u, hu⟩).choose := (huniq ⟨u, hu⟩).choose_spec.1
        have hback : (huniq (huniq ⟨u, hu⟩).choose).choose = ⟨u, hu⟩ :=
          ((huniq (huniq ⟨u, hu⟩).choose).choose_spec.2 ⟨u, hu⟩ hadj.symm).symm
        simp only [m, hv, ↓reduceDIte]
        exact congrArg (some ∘ Subtype.val) hback
    · rw [matchedOn_def]
      convert rfl
      ext v
      simp [m]
  · rintro ⟨m, hm, hcard⟩
    have hall : ∀ v ∈ S, (m v).isSome := by
      have hsub : S.filter (fun v ↦ (m v).isSome) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [← matchedOn_def, hcard])
      intro v hv
      have hv' : v ∈ S.filter (fun v ↦ (m v).isSome) := hsub.symm ▸ hv
      exact (Finset.mem_filter.mp hv').2
    let M : (G.induce (S : Set V)).Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦ m u.1 = some v.1
        adj_sub := fun huv ↦ (hm.1 _ _ huv).2.2
        edge_vert := fun _ ↦ trivial
        symm := ⟨fun _ _ huv ↦ hm.2 _ _ huv⟩ }
    refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun u ↦ ?_⟩
    obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.mp (hall u.1 u.2)
    have hwS : w ∈ S := (hm.1 u.1 w hmw).2.1
    refine ⟨⟨w, hwS⟩, hmw, fun z hz ↦ Subtype.ext ?_⟩
    exact Option.some.inj (Eq.symm hz |>.trans hmw)

/-- Transport existence of a perfect matching along a graph isomorphism. -/
lemma exists_isPerfectMatching_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∃ M : H.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM.1, fun w ↦ ?_⟩
    exact ⟨e.symm w, hM.2 (e.symm w), e.apply_symm_apply w⟩
  · rintro ⟨M, hM⟩
    refine ⟨M.map e.symm.toHom, (Subgraph.Iso.isMatching_map e.symm).mpr hM.1, fun v ↦ ?_⟩
    exact ⟨e v, hM.2 (e v), e.symm_apply_apply v⟩

/-- Factor-criticality on a finite type in terms of `IsMatchOn` on vertex-deleted sets. -/
theorem isFactorCritical_iff_forall_exists_isMatchOn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.IsFactorCritical ↔
      ∀ v : V, ∃ m, G.IsMatchOn (Finset.univ.erase v) m ∧
        matchedOn (Finset.univ.erase v) m = Fintype.card V - 1 := by
  rw [isFactorCritical_iff]
  refine forall_congr' fun v ↦ ?_
  have hcard : (Finset.univ.erase v).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [← hcard, ← exists_isPerfectMatching_iff_exists_isMatchOn]
  let e : G.induce ({v}ᶜ : Set V) ≃g G.induce ((Finset.univ.erase v : Finset V) : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr
            ⟨Set.mem_compl_singleton_iff.mp x.2, Finset.mem_univ x.1⟩⟩
          invFun := fun x ↦ ⟨x.1, by
            have hx := x.2
            simp only [Finset.mem_coe, Finset.mem_erase] at hx
            exact hx.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact exists_isPerfectMatching_iff_of_iso e

/-- Every nonempty finite factor-critical graph has an odd number of vertices. -/
theorem IsFactorCritical.odd_card [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hfc : G.IsFactorCritical) : Odd (Fintype.card V) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨m, hm, hcard⟩ := (isFactorCritical_iff_forall_exists_isMatchOn G).mp hfc v₀
  obtain ⟨k, hk⟩ := hcard ▸ even_matchedOn hm
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  exact ⟨k, by omega⟩

/-- Every nonempty finite factor-critical graph is connected. -/
theorem IsFactorCritical.connected [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hfc : G.IsFactorCritical) : G.Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine Connected.mk fun u v ↦ ?_
  by_contra hnr
  let C : Finset V := Finset.univ.filter fun x ↦ G.Reachable u x
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hvC : v ∉ C := fun hv ↦ hnr (Finset.mem_filter.mp hv).2
  have hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := fun x hx y hadj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩
  have hrestrict : ∀ (w : V) (m : V → Option V),
      G.IsMatchOn (Finset.univ.erase w) m →
      matchedOn (Finset.univ.erase w) m = Fintype.card V - 1 →
      Even (C.erase w).card := by
    intro w m hm hcard
    have hall : ∀ x, x ≠ w → (m x).isSome := by
      have hsub : (Finset.univ.erase w).filter (fun x ↦ (m x).isSome) = Finset.univ.erase w :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          rw [← matchedOn_def, hcard, Finset.card_erase_of_mem (Finset.mem_univ w),
            Finset.card_univ])
      intro x hxw
      have hx' : x ∈ (Finset.univ.erase w).filter (fun x ↦ (m x).isSome) :=
        hsub.symm ▸ Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩
      exact (Finset.mem_filter.mp hx').2
    let m' : V → Option V := fun x ↦ if x ∈ C.erase w then m x else none
    have hm' : G.IsMatchOn (C.erase w) m' := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;>
        (by_cases hx : x ∈ C.erase w; swap; · simp only [m', hx, ↓reduceIte] at hxy; cases hxy)
      · simp only [m', hx, ↓reduceIte] at hxy
        have hxC : x ∈ C := (Finset.mem_erase.mp hx).2
        have hyC : y ∈ C := hclosed x hxC y (hm.1 x y hxy).2.2
        have hyw : y ≠ w := (Finset.mem_erase.mp (hm.1 x y hxy).2.1).1
        exact ⟨hx, Finset.mem_erase.mpr ⟨hyw, hyC⟩, (hm.1 x y hxy).2.2⟩
      · simp only [m', hx, ↓reduceIte] at hxy
        have hxC : x ∈ C := (Finset.mem_erase.mp hx).2
        have hyC : y ∈ C := hclosed x hxC y (hm.1 x y hxy).2.2
        have hyw : y ≠ w := (Finset.mem_erase.mp (hm.1 x y hxy).2.1).1
        have hyMem : y ∈ C.erase w := Finset.mem_erase.mpr ⟨hyw, hyC⟩
        simp only [m', hyMem, ↓reduceIte]
        exact hm.2 x y hxy
    have hmeq : matchedOn (C.erase w) m' = (C.erase w).card := by
      rw [matchedOn_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, m', and_iff_left_iff_imp]
      intro hx
      simpa [hx] using hall x (Finset.mem_erase.mp hx).1
    exact hmeq ▸ even_matchedOn hm'
  obtain ⟨mu, hmu, hmu_c⟩ := (isFactorCritical_iff_forall_exists_isMatchOn G).mp hfc u
  obtain ⟨mv, hmv, hmv_c⟩ := (isFactorCritical_iff_forall_exists_isMatchOn G).mp hfc v
  have he1 : Even (C.erase u).card := hrestrict u mu hmu hmu_c
  have he2 : Even (C.erase v).card := hrestrict v mv hmv hmv_c
  rw [Finset.card_erase_of_mem huC] at he1
  rw [Finset.erase_eq_of_notMem hvC] at he2
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, huC⟩
  obtain ⟨a, ha⟩ := he1
  obtain ⟨b, hb⟩ := he2
  omega

/-- Adding edges preserves factor-criticality. -/
theorem IsFactorCritical.mono {G G' : SimpleGraph V} (hle : G ≤ G')
    (hfc : G.IsFactorCritical) : G'.IsFactorCritical := by
  intro v
  obtain ⟨M, hM⟩ := hfc v
  have hle' : G.induce ({v}ᶜ : Set V) ≤ G'.induce ({v}ᶜ : Set V) :=
    fun _ _ hadj ↦ hle hadj
  refine ⟨M.map (Hom.ofLE hle'), hM.1.map_ofLE hle', fun x ↦ ?_⟩
  exact ⟨x, hM.2 x, rfl⟩

/-- Every 1-vertex simple graph is factor-critical. -/
theorem isFactorCritical_of_card_eq_one [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 1) : G.IsFactorCritical := by
  intro v
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  refine ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun ⟨x, hx⟩ ↦ ?_⟩
  exact (hx (Subsingleton.elim x v)).elim

end FactorCriticalBridges

/-! ### 2. Full Gallai–Edmonds Decomposition and Corollaries -/

section GallaiEdmondsFull

variable {W : Type*}

/-- The Gallai–Edmonds set `C(G, S) = S \ (D(G, S) ∪ A(G, S))`. -/
noncomputable def gallaiEdmondsC (G : SimpleGraph W) (S : Finset W) : Finset W := by
  classical
  exact S \ (G.gallaiEdmondsD S ∪ G.gallaiEdmondsA S)

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsC`. -/
lemma gallaiEdmondsC_def [DecidableEq W] (G : SimpleGraph W) (S : Finset W) :
    gallaiEdmondsC G S = S \ (G.gallaiEdmondsD S ∪ G.gallaiEdmondsA S) := by
  ext v
  classical
  simp [gallaiEdmondsC]

@[simp, grind =]
lemma mem_gallaiEdmondsC {G : SimpleGraph W} {S : Finset W} {v : W} :
    v ∈ gallaiEdmondsC G S ↔ v ∈ S ∧ v ∉ G.gallaiEdmondsD S ∧ v ∉ G.gallaiEdmondsA S := by
  classical
  simp [gallaiEdmondsC, not_or, and_assoc]

lemma gallaiEdmondsC_subset (G : SimpleGraph W) (S : Finset W) : gallaiEdmondsC G S ⊆ S :=
  fun _ hv ↦ (mem_gallaiEdmondsC.mp hv).1

lemma disjoint_gallaiEdmondsD_gallaiEdmondsC (G : SimpleGraph W) (S : Finset W) :
    Disjoint (G.gallaiEdmondsD S) (gallaiEdmondsC G S) :=
  Finset.disjoint_left.mpr fun _ hvD hvC ↦ (mem_gallaiEdmondsC.mp hvC).2.1 hvD

lemma disjoint_gallaiEdmondsA_gallaiEdmondsC (G : SimpleGraph W) (S : Finset W) :
    Disjoint (G.gallaiEdmondsA S) (gallaiEdmondsC G S) :=
  Finset.disjoint_left.mpr fun _ hvA hvC ↦ (mem_gallaiEdmondsC.mp hvC).2.2 hvA

lemma gallaiEdmonds_union_eq [DecidableEq W] (G : SimpleGraph W) (S : Finset W) :
    G.gallaiEdmondsD S ∪ G.gallaiEdmondsA S ∪ gallaiEdmondsC G S = S := by
  ext v
  simp only [Finset.mem_union, mem_gallaiEdmondsC]
  constructor
  · rintro ((hvD | hvA) | ⟨hvS, _, _⟩)
    · exact G.gallaiEdmondsD_subset S hvD
    · exact G.gallaiEdmondsA_subset S hvA
    · exact hvS
  · intro hvS
    by_cases hvD : v ∈ G.gallaiEdmondsD S
    · exact Or.inl (Or.inl hvD)
    · by_cases hvA : v ∈ G.gallaiEdmondsA S
      · exact Or.inl (Or.inr hvA)
      · exact Or.inr ⟨hvS, hvD, hvA⟩

lemma gallaiEdmonds_card_sum (G : SimpleGraph W) (S : Finset W) :
    (G.gallaiEdmondsD S).card + (G.gallaiEdmondsA S).card + (gallaiEdmondsC G S).card =
      S.card := by
  classical
  have h1 : Disjoint (G.gallaiEdmondsD S ∪ G.gallaiEdmondsA S) (gallaiEdmondsC G S) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_gallaiEdmondsD_gallaiEdmondsC G S, disjoint_gallaiEdmondsA_gallaiEdmondsC G S⟩
  rw [← Finset.card_union_of_disjoint (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S),
    ← Finset.card_union_of_disjoint h1, gallaiEdmonds_union_eq G S]

/-- Every neighbor inside `S` of a vertex in a Gallai–Edmonds component `K` lies in `K` or in
`A(G, S)`. -/
theorem gallaiEdmonds_adj_mem_comp_or_A {G : SimpleGraph W} {S K : Finset W}
    (hK : K ∈ G.gallaiEdmondsComps S) {v u : W} (hv : v ∈ K) (hu : u ∈ S) (hadj : G.Adj v u) :
    u ∈ K ∨ u ∈ G.gallaiEdmondsA S := by
  classical
  obtain ⟨hCbasic, hCclosed, _, _⟩ := G.gallaiEdmondsComps_props S
  have hvD : v ∈ G.gallaiEdmondsD S := (hCbasic K hK).2.1 hv
  by_cases huD : u ∈ G.gallaiEdmondsD S
  · exact Or.inl (hCclosed K hK v hv u huD hadj)
  · exact Or.inr (mem_gallaiEdmondsA.mpr ⟨hu, huD, v, hvD, hadj⟩)

private lemma isMatchOn_restrict_of_stay [DecidableEq W] {G : SimpleGraph W}
    {S T : Finset W} {m : W → Option W} (hm : G.IsMatchOn S m)
    (hstay : ∀ x ∈ T, ∃ y ∈ T, m x = some y) :
    let mT : W → Option W := fun x ↦ if x ∈ T then m x else none
    G.IsMatchOn T mT ∧ matchedOn T mT = T.card := by
  dsimp only
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ T
    · dsimp only at hxy
      rw [ite_eq_left hx] at hxy
      obtain ⟨y', hy', hxy'⟩ := hstay x hx
      have hyy : y = y' := Option.some.inj (hxy.symm.trans hxy')
      exact ⟨hx, hyy ▸ hy', (hm.1 x y hxy).2.2⟩
    · dsimp only at hxy
      rw [ite_eq_right hx] at hxy; cases hxy
  · by_cases hx : x ∈ T
    · dsimp only at hxy ⊢
      rw [ite_eq_left hx] at hxy
      obtain ⟨y', hy', hxy'⟩ := hstay x hx
      have hyy : y = y' := Option.some.inj (hxy.symm.trans hxy')
      have hyMem : y ∈ T := hyy ▸ hy'
      rw [ite_eq_left hyMem]
      exact hm.2 x y hxy
    · dsimp only at hxy
      rw [ite_eq_right hx] at hxy; cases hxy
  · rw [matchedOn_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    obtain ⟨y, _, hxy⟩ := hstay x hx
    simp [hx, hxy]

/-- In any maximum matching `m` on `S`, if `v ∈ K ∈ gallaiEdmondsComps` is either unmatched or
matched outside `K`, then `m` restricts to a perfect matching of `K.erase v`. -/
theorem gallaiEdmonds_maxMatch_restrict_comp_of_out [DecidableEq W] {G : SimpleGraph W}
    {S K : Finset W} {m : W → Option W} (hK : K ∈ G.gallaiEdmondsComps S) {v : W} (hv : v ∈ K)
    (hm : G.IsMatchOn S m) (hmax : matchedOn S m = G.maxMatchedOn S)
    (hvout : m v = none ∨ ∃ y, m v = some y ∧ y ∉ K) :
    let mK : W → Option W := fun x ↦ if x ∈ K.erase v then m x else none
    G.IsMatchOn (K.erase v) mK ∧ matchedOn (K.erase v) mK = (K.erase v).card ∧
      ∀ x ∈ K.erase v, ∃ y ∈ K.erase v, m x = some y := by
  obtain ⟨_, htight⟩ := gallai_edmonds_tightness hm hmax
  obtain ⟨u, _, hu_uniq⟩ := htight K hK
  have hvu : v = u := hu_uniq v ⟨hv, hvout⟩
  have hstay : ∀ x ∈ K.erase v, ∃ y ∈ K.erase v, m x = some y := by
    intro x hx
    obtain ⟨hxv, hxK⟩ := Finset.mem_erase.mp hx
    have hnotout : ¬ (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K) := fun hout ↦
      hxv ((hu_uniq x ⟨hxK, hout⟩).trans hvu.symm)
    cases hmx : m x with
    | none => exact (hnotout (Or.inl hmx)).elim
    | some y =>
      have hyK : y ∈ K := by
        by_contra hyK
        exact hnotout (Or.inr ⟨y, hmx, hyK⟩)
      have hyv : y ≠ v := by
        intro hyv
        subst hyv
        have hmv : m y = some x := hm.2 x y hmx
        rcases hvout with hnone | ⟨z, hmz, hzK⟩
        · rw [hmv] at hnone; cases hnone
        · rw [hmv] at hmz; cases hmz; exact hzK hxK
      exact ⟨y, Finset.mem_erase.mpr ⟨hyv, hyK⟩, rfl⟩
  obtain ⟨hmK, hmK_card⟩ := isMatchOn_restrict_of_stay hm hstay
  exact ⟨hmK, hmK_card, hstay⟩

/-- If `v` lies in a Gallai–Edmonds component `K` and a maximum matching `m` on `S` leaves `v`
unmatched, then `m` restricts to a perfect matching on `K.erase v`. -/
theorem gallaiEdmonds_maxMatch_restrict_comp [DecidableEq W] {G : SimpleGraph W}
    {S K : Finset W} {m : W → Option W} (hK : K ∈ G.gallaiEdmondsComps S) {v : W} (hv : v ∈ K)
    (hm : G.IsMatchOn S m) (hmax : matchedOn S m = G.maxMatchedOn S) (hmv : m v = none) :
    let mK : W → Option W := fun x ↦ if x ∈ K.erase v then m x else none
    G.IsMatchOn (K.erase v) mK ∧ matchedOn (K.erase v) mK = (K.erase v).card := by
  have h := gallaiEdmonds_maxMatch_restrict_comp_of_out hK hv hm hmax (Or.inl hmv)
  exact ⟨h.1, h.2.1⟩

/-- Every connected component `K ∈ G.gallaiEdmondsComps S` induces a factor-critical subgraph. -/
theorem gallaiEdmonds_comp_isFactorCritical {G : SimpleGraph W} {S K : Finset W}
    (hK : K ∈ G.gallaiEdmondsComps S) : (G.induce (K : Set W)).IsFactorCritical := by
  classical
  obtain ⟨hCbasic, _, _, _⟩ := G.gallaiEdmondsComps_props S
  intro ⟨v, hvK⟩
  have hvD : v ∈ G.gallaiEdmondsD S := (hCbasic K hK).2.1 hvK
  obtain ⟨_, m, hm, hmax, hmv⟩ := mem_gallaiEdmondsD.mp hvD
  obtain ⟨hmK, hmK_card⟩ := gallaiEdmonds_maxMatch_restrict_comp hK hvK hm hmax hmv
  have hpm : ∃ M : (G.induce ((K.erase v : Finset W) : Set W)).Subgraph, M.IsPerfectMatching :=
    (exists_isPerfectMatching_iff_exists_isMatchOn G (K.erase v)).mpr ⟨_, hmK, hmK_card⟩
  let e : (G.induce (K : Set W)).induce ({⟨v, hvK⟩}ᶜ : Set (K : Set W)) ≃g
      G.induce ((K.erase v : Finset W) : Set W) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, by
            simp only [Finset.mem_coe, Finset.mem_erase]
            exact ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, by
            intro h
            exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact (exists_isPerfectMatching_iff_of_iso e).mpr hpm

/-- Bipartite adjacency relation between components `K ∈ G.gallaiEdmondsComps S` and vertices
`a ∈ G.gallaiEdmondsA S`: `K` is adjacent to `a` iff some vertex of `K` is adjacent to `a`. -/
def gallaiEdmondsBipartiteAdj (G : SimpleGraph W) (S : Finset W)
    (K : {K // K ∈ G.gallaiEdmondsComps S}) (a : {a // a ∈ G.gallaiEdmondsA S}) : Prop :=
  ∃ v ∈ K.1, G.Adj v a.1

/-- Definitional equality for
`Papers.arxiv_2606_16921.SimpleGraph.gallaiEdmondsBipartiteAdj`. -/
lemma gallaiEdmondsBipartiteAdj_def (G : SimpleGraph W) (S : Finset W)
    (K : {K // K ∈ G.gallaiEdmondsComps S}) (a : {a // a ∈ G.gallaiEdmondsA S}) :
    gallaiEdmondsBipartiteAdj G S K a = (∃ v ∈ K.1, G.Adj v a.1) := rfl

@[simp, grind =]
lemma gallaiEdmondsBipartiteAdj_iff (G : SimpleGraph W) (S : Finset W)
    (K : {K // K ∈ G.gallaiEdmondsComps S}) (a : {a // a ∈ G.gallaiEdmondsA S}) :
    gallaiEdmondsBipartiteAdj G S K a ↔ ∃ v ∈ K.1, G.Adj v a.1 := Iff.rfl

/-- For any chosen component `K₀ ∈ G.gallaiEdmondsComps S`, there is a matching of size `|A|`
matching every `a ∈ A` to a vertex in a distinct component `φ a ≠ K₀`. -/
theorem gallaiEdmonds_exists_matching_A_avoiding {G : SimpleGraph W} {S K₀ : Finset W}
    (hK₀ : K₀ ∈ G.gallaiEdmondsComps S) :
    ∃ (φ : {a // a ∈ G.gallaiEdmondsA S} → {K // K ∈ G.gallaiEdmondsComps S})
      (v : {a // a ∈ G.gallaiEdmondsA S} → W),
      Function.Injective φ ∧
      (∀ a, (φ a).1 ≠ K₀) ∧
      (∀ a, v a ∈ (φ a).1 ∧ G.Adj (v a) a.1) := by
  classical
  obtain ⟨hCbasic, _, _, hCun⟩ := G.gallaiEdmondsComps_props S
  obtain ⟨v₀, hv₀⟩ := (hCbasic K₀ hK₀).1
  obtain ⟨_, m, hm, hmax, hmv₀⟩ := mem_gallaiEdmondsD.mp ((hCbasic K₀ hK₀).2.1 hv₀)
  obtain ⟨hA_match, htight⟩ := gallai_edmonds_tightness hm hmax
  have hcomp_ex : ∀ a : {a // a ∈ G.gallaiEdmondsA S},
      ∃ (K : {K // K ∈ G.gallaiEdmondsComps S}) (w : W),
        w ∈ K.1 ∧ m a.1 = some w ∧ G.Adj w a.1 := by
    intro a
    obtain ⟨w, hwD, hmaw⟩ := hA_match a.1 a.2
    have hwU : w ∈ (G.gallaiEdmondsComps S).biUnion id := hCun.symm ▸ hwD
    obtain ⟨K, hK, hwK⟩ := Finset.mem_biUnion.mp hwU
    exact ⟨⟨K, hK⟩, w, hwK, hmaw, (hm.1 a.1 w hmaw).2.2.symm⟩
  let φ : {a // a ∈ G.gallaiEdmondsA S} → {K // K ∈ G.gallaiEdmondsComps S} :=
    fun a ↦ (hcomp_ex a).choose
  let v : {a // a ∈ G.gallaiEdmondsA S} → W :=
    fun a ↦ (hcomp_ex a).choose_spec.choose
  have hspec : ∀ a, v a ∈ (φ a).1 ∧ m a.1 = some (v a) ∧ G.Adj (v a) a.1 :=
    fun a ↦ (hcomp_ex a).choose_spec.choose_spec
  have hv_out : ∀ a, m (v a) = some a.1 ∧ a.1 ∉ (φ a).1 := by
    intro a
    refine ⟨hm.2 a.1 (v a) (hspec a).2.1, fun haK ↦ ?_⟩
    exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
      ((hCbasic (φ a).1 (φ a).2).2.1 haK) a.2
  refine ⟨φ, v, ?_, ?_, fun a ↦ ⟨(hspec a).1, (hspec a).2.2⟩⟩
  · intro a₁ a₂ hφ
    obtain ⟨u, _, hu_uniq⟩ := htight (φ a₁).1 (φ a₁).2
    have h1 : v a₁ = u := hu_uniq (v a₁) ⟨(hspec a₁).1, Or.inr ⟨a₁.1, (hv_out a₁).1, (hv_out a₁).2⟩⟩
    have h2 : v a₂ = u := hu_uniq (v a₂)
      ⟨hφ ▸ (hspec a₂).1, Or.inr ⟨a₂.1, (hv_out a₂).1, hφ ▸ (hv_out a₂).2⟩⟩
    have hveq : v a₁ = v a₂ := h1.trans h2.symm
    apply Subtype.ext
    exact Option.some.inj ((hv_out a₁).1.symm.trans (hveq ▸ (hv_out a₂).1))
  · intro a hKeq
    obtain ⟨u, _, hu_uniq⟩ := htight K₀ hK₀
    have h1 : v₀ = u := hu_uniq v₀ ⟨hv₀, Or.inl hmv₀⟩
    have h2 : v a = u := hu_uniq (v a)
      ⟨hKeq ▸ (hspec a).1, Or.inr ⟨a.1, (hv_out a).1, hKeq ▸ (hv_out a).2⟩⟩
    have hveq : v a = v₀ := h2.trans h1.symm
    have hsome := (hv_out a).1
    rw [hveq, hmv₀] at hsome
    cases hsome

/-- If `D(G, S)` is nonempty, then `|A(G, S)| < |gallaiEdmondsComps G S|`. -/
theorem gallaiEdmonds_card_A_lt_card_comps {G : SimpleGraph W} {S : Finset W}
    (hD : (G.gallaiEdmondsD S).Nonempty) :
    (G.gallaiEdmondsA S).card < (G.gallaiEdmondsComps S).card := by
  classical
  obtain ⟨_, _, _, hCun⟩ := G.gallaiEdmondsComps_props S
  obtain ⟨v, hvD⟩ := hD
  obtain ⟨K₀, hK₀, _⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hvD)
  obtain ⟨φ, _, hφinj, hφne, _⟩ := gallaiEdmonds_exists_matching_A_avoiding hK₀
  let f : W → Finset W := fun a ↦ if ha : a ∈ G.gallaiEdmondsA S then (φ ⟨a, ha⟩).1 else ∅
  have hmaps : Set.MapsTo f (G.gallaiEdmondsA S : Set W)
      (((G.gallaiEdmondsComps S).erase K₀ : Finset (Finset W)) : Set (Finset W)) := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_erase]
    have ha' : a ∈ G.gallaiEdmondsA S := Finset.mem_coe.mp ha
    dsimp only [f]
    rw [dite_eq_left ha']
    exact ⟨hφne ⟨a, ha'⟩, (φ ⟨a, ha'⟩).2⟩
  have hinj : Set.InjOn f (G.gallaiEdmondsA S : Set W) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ G.gallaiEdmondsA S := Finset.mem_coe.mp ha₁
    have ha₂' : a₂ ∈ G.gallaiEdmondsA S := Finset.mem_coe.mp ha₂
    dsimp only [f] at heq
    rw [dite_eq_left ha₁', dite_eq_left ha₂'] at heq
    exact congrArg Subtype.val (hφinj (Subtype.ext heq))
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_erase_of_mem hK₀] at hle
  have hpos : 1 ≤ (G.gallaiEdmondsComps S).card := Finset.card_pos.mpr ⟨K₀, hK₀⟩
  omega

/-- Always `|A(G, S)| ≤ |gallaiEdmondsComps G S|`. -/
lemma gallaiEdmonds_card_A_le_card_comps (G : SimpleGraph W) (S : Finset W) :
    (G.gallaiEdmondsA S).card ≤ (G.gallaiEdmondsComps S).card := by
  by_cases hD : (G.gallaiEdmondsD S).Nonempty
  · exact (gallaiEdmonds_card_A_lt_card_comps hD).le
  · have hD0 : G.gallaiEdmondsD S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    have hA0 : G.gallaiEdmondsA S = ∅ := by
      ext a
      simp [hD0]
    simp [hA0]

/-- In any maximum matching `m` on `S`, every vertex of `C(G, S)` is matched to another vertex
of `C(G, S)`. -/
lemma gallaiEdmonds_maxMatch_restrict_C [DecidableEq W] {G : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : G.IsMatchOn S m) (hmax : matchedOn S m = G.maxMatchedOn S) :
    let C := gallaiEdmondsC G S
    let mC : W → Option W := fun x ↦ if x ∈ C then m x else none
    G.IsMatchOn C mC ∧ matchedOn C mC = C.card ∧ ∀ x ∈ C, ∃ y ∈ C, m x = some y := by
  obtain ⟨hA_match, _⟩ := gallai_edmonds_tightness hm hmax
  have hstay : ∀ x ∈ gallaiEdmondsC G S, ∃ y ∈ gallaiEdmondsC G S, m x = some y := by
    intro x hxC
    obtain ⟨hxS, hxNotD, hxNotA⟩ := mem_gallaiEdmondsC.mp hxC
    cases hmx : m x with
    | none =>
      exact (hxNotD (mem_gallaiEdmondsD.mpr ⟨hxS, m, hm, hmax, hmx⟩)).elim
    | some y =>
      have hyS : y ∈ S := (hm.1 x y hmx).2.1
      have hadj : G.Adj x y := (hm.1 x y hmx).2.2
      have hyNotD : y ∉ G.gallaiEdmondsD S := fun hyD ↦
        hxNotA (mem_gallaiEdmondsA.mpr ⟨hxS, hxNotD, y, hyD, hadj.symm⟩)
      have hyNotA : y ∉ G.gallaiEdmondsA S := fun hyA ↦ by
        obtain ⟨z, hzD, hmyz⟩ := hA_match y hyA
        have hmyx : m y = some x := hm.2 x y hmx
        have hxz : x = z := Option.some.inj (hmyx.symm.trans hmyz)
        exact hxNotD (hxz ▸ hzD)
      exact ⟨y, mem_gallaiEdmondsC.mpr ⟨hyS, hyNotD, hyNotA⟩, rfl⟩
  obtain ⟨hmC, hmC_card⟩ := isMatchOn_restrict_of_stay hm hstay
  exact ⟨hmC, hmC_card, hstay⟩

/-- The induced subgraph `G[C(G, S)]` has a perfect matching. -/
theorem gallaiEdmonds_C_has_perfectMatching (G : SimpleGraph W) (S : Finset W) :
    ∃ M : (G.induce (gallaiEdmondsC G S : Set W)).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
  obtain ⟨hmC, hmC_card, _⟩ := gallaiEdmonds_maxMatch_restrict_C hm hmax
  exact (exists_isPerfectMatching_iff_exists_isMatchOn G (gallaiEdmondsC G S)).mpr
    ⟨_, hmC, hmC_card⟩

/-- Assembling a maximum matching on `S` from a matching of `A` into distinct components of `D`,
near-perfect matchings on each component of `D`, and a perfect matching on `C`. -/
theorem gallaiEdmonds_isMaxMatch_of_decomp [DecidableEq W] {G : SimpleGraph W} {S : Finset W}
    (φ : {a // a ∈ G.gallaiEdmondsA S} → {K // K ∈ G.gallaiEdmondsComps S})
    (v : {a // a ∈ G.gallaiEdmondsA S} → W)
    (hφinj : Function.Injective φ)
    (hv : ∀ a, v a ∈ (φ a).1 ∧ G.Adj (v a) a.1)
    (uK : {K // K ∈ G.gallaiEdmondsComps S} → W)
    (huK : ∀ K, uK K ∈ K.1)
    (huK_match : ∀ a, uK (φ a) = v a)
    (mK : {K // K ∈ G.gallaiEdmondsComps S} → W → Option W)
    (hmK : ∀ K, G.IsMatchOn (K.1.erase (uK K)) (mK K) ∧
      matchedOn (K.1.erase (uK K)) (mK K) = (K.1.erase (uK K)).card)
    (mC : W → Option W)
    (hmC : G.IsMatchOn (gallaiEdmondsC G S) mC ∧
      matchedOn (gallaiEdmondsC G S) mC = (gallaiEdmondsC G S).card) :
    ∃ m, G.IsMatchOn S m ∧ matchedOn S m = G.maxMatchedOn S ∧
      (∀ a : {a // a ∈ G.gallaiEdmondsA S}, m a.1 = some (v a)) ∧
      (∀ K : {K // K ∈ G.gallaiEdmondsComps S},
        (∀ a, φ a ≠ K) → m (uK K) = none) := by
  classical
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props S
  have hcomp_of_D : ∀ x ∈ G.gallaiEdmondsD S, ∃ K ∈ G.gallaiEdmondsComps S, x ∈ K := by
    intro x hxD
    exact Finset.mem_biUnion.mp (hCun.symm ▸ hxD)
  have hcomp_uniq : ∀ {K₁ K₂ : Finset W} {x : W},
      K₁ ∈ G.gallaiEdmondsComps S → K₂ ∈ G.gallaiEdmondsComps S →
      x ∈ K₁ → x ∈ K₂ → K₁ = K₂ := by
    intro K₁ K₂ x hK₁ hK₂ hx₁ hx₂
    by_contra hne
    exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) hx₁ hx₂
  have hK_full : ∀ K : {K // K ∈ G.gallaiEdmondsComps S},
      ∀ x ∈ K.1.erase (uK K), ∃ y ∈ K.1.erase (uK K), mK K x = some y := by
    intro K x hx
    have hsub : (K.1.erase (uK K)).filter (fun z ↦ (mK K z).isSome) = K.1.erase (uK K) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← matchedOn_def, (hmK K).2])
    have hx' : x ∈ (K.1.erase (uK K)).filter (fun z ↦ (mK K z).isSome) := hsub.symm ▸ hx
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx').2
    exact ⟨y, ((hmK K).1.1 x y hxy).2.1, hxy⟩
  have hC_full : ∀ x ∈ gallaiEdmondsC G S, ∃ y ∈ gallaiEdmondsC G S, mC x = some y := by
    intro x hx
    have hsub : (gallaiEdmondsC G S).filter (fun z ↦ (mC z).isSome) = gallaiEdmondsC G S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← matchedOn_def, hmC.2])
    have hx' : x ∈ (gallaiEdmondsC G S).filter (fun z ↦ (mC z).isSome) := hsub.symm ▸ hx
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx').2
    exact ⟨y, (hmC.1.1 x y hxy).2.1, hxy⟩
  let m : W → Option W := fun x ↦
    if ha : x ∈ G.gallaiEdmondsA S then some (v ⟨x, ha⟩)
    else if hc : x ∈ gallaiEdmondsC G S then mC x
    else if hd : x ∈ G.gallaiEdmondsD S then
      let K : {K // K ∈ G.gallaiEdmondsComps S} :=
        ⟨(hcomp_of_D x hd).choose, (hcomp_of_D x hd).choose_spec.1⟩
      if hex : ∃ a : {a // a ∈ G.gallaiEdmondsA S}, φ a = K ∧ v a = x then
        some hex.choose.1
      else mK K x
    else none
  have hm_A : ∀ a : {a // a ∈ G.gallaiEdmondsA S}, m a.1 = some (v a) := by
    intro a
    dsimp only [m]
    rw [dite_eq_left a.2]
  have hm_C : ∀ x ∈ gallaiEdmondsC G S, m x = mC x := by
    intro x hx
    have hxA : x ∉ G.gallaiEdmondsA S := (mem_gallaiEdmondsC.mp hx).2.2
    dsimp only [m]
    rw [dite_eq_right hxA, dite_eq_left hx]
  have hm_D : ∀ K : {K // K ∈ G.gallaiEdmondsComps S}, ∀ x ∈ K.1,
      m x = if hex : ∃ a : {a // a ∈ G.gallaiEdmondsA S}, φ a = K ∧ v a = x then
        some hex.choose.1
      else mK K x := by
    intro K x hxK
    have hxD : x ∈ G.gallaiEdmondsD S := (hCbasic K.1 K.2).2.1 hxK
    have hxA : x ∉ G.gallaiEdmondsA S :=
      Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S) hxD
    have hxC : x ∉ gallaiEdmondsC G S :=
      Finset.disjoint_left.mp (disjoint_gallaiEdmondsD_gallaiEdmondsC G S) hxD
    have hKeq : (⟨(hcomp_of_D x hxD).choose, (hcomp_of_D x hxD).choose_spec.1⟩ :
        {K // K ∈ G.gallaiEdmondsComps S}) = K :=
      Subtype.ext (hcomp_uniq (hcomp_of_D x hxD).choose_spec.1 K.2
        (hcomp_of_D x hxD).choose_spec.2 hxK)
    dsimp only [m]
    rw [dite_eq_right hxA, dite_eq_right hxC, dite_eq_left hxD, hKeq]
  have hm_v : ∀ a : {a // a ∈ G.gallaiEdmondsA S}, m (v a) = some a.1 := by
    intro a
    rw [hm_D (φ a) (v a) (hv a).1]
    have hex : ∃ b : {b // b ∈ G.gallaiEdmondsA S}, φ b = φ a ∧ v b = v a := ⟨a, rfl, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg (some ∘ Subtype.val) (hφinj hex.choose_spec.1)
  have hm_uK_none : ∀ K : {K // K ∈ G.gallaiEdmondsComps S},
      (∀ a, φ a ≠ K) → m (uK K) = none := by
    intro K hno
    rw [hm_D K (uK K) (huK K)]
    have hnex : ¬ ∃ a : {a // a ∈ G.gallaiEdmondsA S}, φ a = K ∧ v a = uK K := by
      rintro ⟨a, ha, _⟩; exact hno a ha
    simp only [hnex, ↓reduceDIte]
    exact isMatchOn_none_of_notMem (hmK K).1 (Finset.notMem_erase (uK K) K.1)
  have hm_inK : ∀ K : {K // K ∈ G.gallaiEdmondsComps S}, ∀ x ∈ K.1.erase (uK K),
      m x = mK K x := by
    intro K x hx
    obtain ⟨hxu, hxK⟩ := Finset.mem_erase.mp hx
    rw [hm_D K x hxK]
    have hnex : ¬ ∃ a : {a // a ∈ G.gallaiEdmondsA S}, φ a = K ∧ v a = x := by
      rintro ⟨a, rfl, rfl⟩
      exact hxu (huK_match a).symm
    simp [hnex]
  have hm_match : G.IsMatchOn S m := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases hxA : x ∈ G.gallaiEdmondsA S
      · rw [hm_A ⟨x, hxA⟩] at hxy
        cases hxy
        have hvD : v ⟨x, hxA⟩ ∈ G.gallaiEdmondsD S :=
          (hCbasic (φ ⟨x, hxA⟩).1 (φ ⟨x, hxA⟩).2).2.1 (hv ⟨x, hxA⟩).1
        exact ⟨G.gallaiEdmondsA_subset S hxA, G.gallaiEdmondsD_subset S hvD,
          (hv ⟨x, hxA⟩).2.symm⟩
      · by_cases hxC : x ∈ gallaiEdmondsC G S
        · rw [hm_C x hxC] at hxy
          exact ⟨gallaiEdmondsC_subset G S (hmC.1.1 x y hxy).1,
            gallaiEdmondsC_subset G S (hmC.1.1 x y hxy).2.1, (hmC.1.1 x y hxy).2.2⟩
        · by_cases hxD : x ∈ G.gallaiEdmondsD S
          · obtain ⟨K, hK, hxK⟩ := hcomp_of_D x hxD
            rw [hm_D ⟨K, hK⟩ x hxK] at hxy
            split_ifs at hxy with hex
            · cases hxy
              have ha := hex.choose_spec
              refine ⟨G.gallaiEdmondsD_subset S hxD, G.gallaiEdmondsA_subset S hex.choose.2, ?_⟩
              convert (hv hex.choose).2 using 1
              exact ha.2.symm
            · have h1 := (hmK ⟨K, hK⟩).1.1 x y hxy
              exact ⟨G.gallaiEdmondsD_subset S ((hCbasic K hK).2.1 (Finset.mem_of_mem_erase h1.1)),
                G.gallaiEdmondsD_subset S ((hCbasic K hK).2.1 (Finset.mem_of_mem_erase h1.2.1)),
                h1.2.2⟩
          · dsimp only [m] at hxy
            rw [dite_eq_right hxA, dite_eq_right hxC, dite_eq_right hxD] at hxy
            cases hxy
    · by_cases hxA : x ∈ G.gallaiEdmondsA S
      · rw [hm_A ⟨x, hxA⟩] at hxy
        cases hxy
        exact hm_v ⟨x, hxA⟩
      · by_cases hxC : x ∈ gallaiEdmondsC G S
        · rw [hm_C x hxC] at hxy
          rw [hm_C y (hmC.1.1 x y hxy).2.1]
          exact hmC.1.2 x y hxy
        · by_cases hxD : x ∈ G.gallaiEdmondsD S
          · obtain ⟨K, hK, hxK⟩ := hcomp_of_D x hxD
            rw [hm_D ⟨K, hK⟩ x hxK] at hxy
            split_ifs at hxy with hex
            · cases hxy
              rw [hm_A hex.choose, hex.choose_spec.2]
            · have hyMem := ((hmK ⟨K, hK⟩).1.1 x y hxy).2.1
              rw [hm_inK ⟨K, hK⟩ y hyMem]
              exact (hmK ⟨K, hK⟩).1.2 x y hxy
          · dsimp only [m] at hxy
            rw [dite_eq_right hxA, dite_eq_right hxC, dite_eq_right hxD] at hxy
            cases hxy
  have hunm : unmatchedOn S m ≤ (G.gallaiEdmondsComps S).card - (G.gallaiEdmondsA S).card := by
    let unmComps : Finset (Finset W) :=
      (G.gallaiEdmondsComps S).filter fun K ↦
        ¬ ∃ a : {a // a ∈ G.gallaiEdmondsA S}, (φ a).1 = K
    let matchedComps : Finset (Finset W) :=
      (G.gallaiEdmondsComps S).filter fun K ↦
        ∃ a : {a // a ∈ G.gallaiEdmondsA S}, (φ a).1 = K
    have hcard_split : matchedComps.card + unmComps.card = (G.gallaiEdmondsComps S).card :=
      Finset.card_filter_add_card_filter_not _
    have hmatched_card : matchedComps.card = (G.gallaiEdmondsA S).card := by
      let g : W → Finset W := fun a ↦
        if ha : a ∈ G.gallaiEdmondsA S then (φ ⟨a, ha⟩).1 else ∅
      have himg : (G.gallaiEdmondsA S).image g = matchedComps := by
        ext K
        simp only [Finset.mem_image, matchedComps, Finset.mem_filter]
        constructor
        · rintro ⟨a, ha, rfl⟩
          dsimp only [g]
          rw [dite_eq_left ha]
          exact ⟨(φ ⟨a, ha⟩).2, ⟨⟨a, ha⟩, rfl⟩⟩
        · rintro ⟨_, a, rfl⟩
          refine ⟨a.1, a.2, ?_⟩
          dsimp only [g]
          rw [dite_eq_left a.2]
      have hinj : Set.InjOn g (G.gallaiEdmondsA S : Set W) := by
        intro a₁ ha₁ a₂ ha₂ heq
        have ha₁' : a₁ ∈ G.gallaiEdmondsA S := Finset.mem_coe.mp ha₁
        have ha₂' : a₂ ∈ G.gallaiEdmondsA S := Finset.mem_coe.mp ha₂
        dsimp only [g] at heq
        rw [dite_eq_left ha₁', dite_eq_left ha₂'] at heq
        exact congrArg Subtype.val (hφinj (Subtype.ext heq))
      rw [← himg, Finset.card_image_of_injOn hinj]
    let f : W → Finset W := fun x ↦
      if hx : x ∈ G.gallaiEdmondsD S then (hcomp_of_D x hx).choose else ∅
    have hunm_char : ∀ x ∈ S.filter (fun z ↦ m z = none),
        ∃ (hxD : x ∈ G.gallaiEdmondsD S),
          let K : {K // K ∈ G.gallaiEdmondsComps S} :=
            ⟨(hcomp_of_D x hxD).choose, (hcomp_of_D x hxD).choose_spec.1⟩
          x = uK K ∧ K.1 ∈ unmComps := by
      intro x hx
      obtain ⟨hxS, hmx⟩ := Finset.mem_filter.mp hx
      have hxNotA : x ∉ G.gallaiEdmondsA S := fun hxA ↦ by
        rw [hm_A ⟨x, hxA⟩] at hmx; cases hmx
      have hxNotC : x ∉ gallaiEdmondsC G S := fun hxC ↦ by
        obtain ⟨y, _, hxy⟩ := hC_full x hxC
        rw [hm_C x hxC, hxy] at hmx; cases hmx
      have hxD : x ∈ G.gallaiEdmondsD S := by
        by_contra hxNotD
        exact hxNotC (mem_gallaiEdmondsC.mpr ⟨hxS, hxNotD, hxNotA⟩)
      let K : {K // K ∈ G.gallaiEdmondsComps S} :=
        ⟨(hcomp_of_D x hxD).choose, (hcomp_of_D x hxD).choose_spec.1⟩
      have hxK : x ∈ K.1 := (hcomp_of_D x hxD).choose_spec.2
      have hxu : x = uK K := by
        by_contra hne
        have hxe : x ∈ K.1.erase (uK K) := Finset.mem_erase.mpr ⟨hne, hxK⟩
        obtain ⟨y, _, hxy⟩ := hK_full K x hxe
        rw [hm_inK K x hxe, hxy] at hmx; cases hmx
      have hKunm : K.1 ∈ unmComps := by
        refine Finset.mem_filter.mpr ⟨K.2, ?_⟩
        rintro ⟨a, ha⟩
        have hφeq : φ a = K := Subtype.ext ha
        have hvx : v a = x := by rw [← huK_match a, hφeq, hxu]
        have hmv := hm_v a
        rw [hvx, hmx] at hmv; cases hmv
      exact ⟨hxD, hxu, hKunm⟩
    have hmaps : Set.MapsTo f ((S.filter fun z ↦ m z = none : Finset W) : Set W)
        (unmComps : Set (Finset W)) := by
      intro x hx
      obtain ⟨hxD, _, hKunm⟩ := hunm_char x hx
      dsimp only [f]
      rw [dite_eq_left hxD]
      exact hKunm
    have hinj : Set.InjOn f ((S.filter fun z ↦ m z = none : Finset W) : Set W) := by
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁D, hxu₁, _⟩ := hunm_char x₁ hx₁
      obtain ⟨hx₂D, hxu₂, _⟩ := hunm_char x₂ hx₂
      dsimp only [f] at heq
      rw [dite_eq_left hx₁D, dite_eq_left hx₂D] at heq
      have hKeq : (⟨(hcomp_of_D x₁ hx₁D).choose, (hcomp_of_D x₁ hx₁D).choose_spec.1⟩ :
          {K // K ∈ G.gallaiEdmondsComps S}) =
          ⟨(hcomp_of_D x₂ hx₂D).choose, (hcomp_of_D x₂ hx₂D).choose_spec.1⟩ :=
        Subtype.ext heq
      rw [hxu₁, hxu₂, hKeq]
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [unmatchedOn_def]
    omega
  have hmax : matchedOn S m = G.maxMatchedOn S := by
    have hstruc := (G.gallai_edmonds_structure S).2
    have hle := matchedOn_le_maxMatchedOn hm_match
    have hadd := matchedOn_add_unmatchedOn S m
    have hAle := gallaiEdmonds_card_A_le_card_comps G S
    omega
  exact ⟨m, hm_match, hmax, hm_A, hm_uK_none⟩

/-- Decomposition of any maximum matching on `S` into a matching from `A` into distinct
components of `D`, near-perfect matchings on each component of `D`, and a perfect matching on `C`.
-/
theorem gallaiEdmonds_maxMatch_characterization [DecidableEq W] {G : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : G.IsMatchOn S m) (hmax : matchedOn S m = G.maxMatchedOn S) :
    ∃ (φ : {a // a ∈ G.gallaiEdmondsA S} → {K // K ∈ G.gallaiEdmondsComps S})
      (v : {a // a ∈ G.gallaiEdmondsA S} → W)
      (uK : {K // K ∈ G.gallaiEdmondsComps S} → W),
      Function.Injective φ ∧
      (∀ a, v a ∈ (φ a).1 ∧ m a.1 = some (v a)) ∧
      (∀ K, uK K ∈ K.1) ∧
      (∀ a, uK (φ a) = v a) ∧
      (∀ K, (∀ a, φ a ≠ K) → m (uK K) = none) ∧
      (∀ K : {K // K ∈ G.gallaiEdmondsComps S},
        let mK : W → Option W := fun x ↦ if x ∈ K.1.erase (uK K) then m x else none
        G.IsMatchOn (K.1.erase (uK K)) mK ∧
        matchedOn (K.1.erase (uK K)) mK = (K.1.erase (uK K)).card) ∧
      (let mC : W → Option W := fun x ↦ if x ∈ gallaiEdmondsC G S then m x else none
       G.IsMatchOn (gallaiEdmondsC G S) mC ∧
       matchedOn (gallaiEdmondsC G S) mC = (gallaiEdmondsC G S).card) ∧
      unmatchedOn S m = (G.gallaiEdmondsComps S).card - (G.gallaiEdmondsA S).card := by
  classical
  obtain ⟨hCbasic, _, _, hCun⟩ := G.gallaiEdmondsComps_props S
  obtain ⟨hA_match, htight⟩ := gallai_edmonds_tightness hm hmax
  have hcomp_ex : ∀ a : {a // a ∈ G.gallaiEdmondsA S},
      ∃ (K : {K // K ∈ G.gallaiEdmondsComps S}) (w : W), w ∈ K.1 ∧ m a.1 = some w := by
    intro a
    obtain ⟨w, hwD, hmaw⟩ := hA_match a.1 a.2
    obtain ⟨K, hK, hwK⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hwD)
    exact ⟨⟨K, hK⟩, w, hwK, hmaw⟩
  let φ : {a // a ∈ G.gallaiEdmondsA S} → {K // K ∈ G.gallaiEdmondsComps S} :=
    fun a ↦ (hcomp_ex a).choose
  let v : {a // a ∈ G.gallaiEdmondsA S} → W :=
    fun a ↦ (hcomp_ex a).choose_spec.choose
  have hspec : ∀ a, v a ∈ (φ a).1 ∧ m a.1 = some (v a) :=
    fun a ↦ (hcomp_ex a).choose_spec.choose_spec
  let uK : {K // K ∈ G.gallaiEdmondsComps S} → W := fun K ↦ (htight K.1 K.2).choose
  have huK_spec : ∀ K,
      (uK K ∈ K.1 ∧ (m (uK K) = none ∨ ∃ y, m (uK K) = some y ∧ y ∉ K.1)) ∧
      ∀ y, y ∈ K.1 ∧ (m y = none ∨ ∃ z, m y = some z ∧ z ∉ K.1) → y = uK K :=
    fun K ↦ (htight K.1 K.2).choose_spec
  have hv_out : ∀ a, m (v a) = some a.1 ∧ a.1 ∉ (φ a).1 := by
    intro a
    refine ⟨hm.2 a.1 (v a) (hspec a).2, fun haK ↦ ?_⟩
    exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
      ((hCbasic (φ a).1 (φ a).2).2.1 haK) a.2
  have huK_match : ∀ a, uK (φ a) = v a := by
    intro a
    exact ((huK_spec (φ a)).2 (v a)
      ⟨(hspec a).1, Or.inr ⟨a.1, (hv_out a).1, (hv_out a).2⟩⟩).symm
  have hφinj : Function.Injective φ := by
    intro a₁ a₂ hφ
    have hveq : v a₁ = v a₂ := by rw [← huK_match a₁, ← huK_match a₂, hφ]
    apply Subtype.ext
    exact Option.some.inj ((hv_out a₁).1.symm.trans (hveq ▸ (hv_out a₂).1))
  have hno_match : ∀ K : {K // K ∈ G.gallaiEdmondsComps S},
      (∀ a, φ a ≠ K) → m (uK K) = none := by
    intro K hno
    rcases (huK_spec K).1.2 with hnone | ⟨y, hmy, hyK⟩
    · exact hnone
    · exfalso
      have hyS : y ∈ S := (hm.1 (uK K) y hmy).2.1
      have hadj : G.Adj (uK K) y := (hm.1 (uK K) y hmy).2.2
      have hyA : y ∈ G.gallaiEdmondsA S := by
        rcases gallaiEdmonds_adj_mem_comp_or_A K.2 (huK_spec K).1.1 hyS hadj with hyK' | hyA
        · exact (hyK hyK').elim
        · exact hyA
      let a : {a // a ∈ G.gallaiEdmondsA S} := ⟨y, hyA⟩
      have hmyu : m y = some (uK K) := hm.2 (uK K) y hmy
      have hvu : v a = uK K := Option.some.inj ((hspec a).2.symm.trans hmyu)
      have hKeq : φ a = K := by
        apply Subtype.ext
        by_contra hne
        obtain ⟨_, _, hCdisj, _⟩ := G.gallaiEdmondsComps_props S
        exact Finset.disjoint_left.mp (hCdisj (φ a).2 K.2 hne) (hvu ▸ (hspec a).1) (huK_spec K).1.1
      exact hno a hKeq
  have hK_rest : ∀ K : {K // K ∈ G.gallaiEdmondsComps S},
      let mK : W → Option W := fun x ↦ if x ∈ K.1.erase (uK K) then m x else none
      G.IsMatchOn (K.1.erase (uK K)) mK ∧
        matchedOn (K.1.erase (uK K)) mK = (K.1.erase (uK K)).card := by
    intro K
    have h := gallaiEdmonds_maxMatch_restrict_comp_of_out K.2 (huK_spec K).1.1 hm hmax
      (huK_spec K).1.2
    exact ⟨h.1, h.2.1⟩
  have hC_rest := gallaiEdmonds_maxMatch_restrict_C hm hmax
  have hunm_eq : unmatchedOn S m = (G.gallaiEdmondsComps S).card - (G.gallaiEdmondsA S).card := by
    have hstruc := (G.gallai_edmonds_structure S).2
    have hadd := matchedOn_add_unmatchedOn S m
    have hAle := gallaiEdmonds_card_A_le_card_comps G S
    omega
  exact ⟨φ, v, uK, hφinj, hspec, fun K ↦ (huK_spec K).1.1, huK_match, hno_match, hK_rest,
    ⟨hC_rest.1, hC_rest.2.1⟩, hunm_eq⟩

end GallaiEdmondsFull

/-! ### 3. Contraction Preserves Factor-Criticality -/

section ContractFactorCritical

variable {V : Type*}

/-- If `G` is a finite factor-critical graph and `G - X` has a perfect matching, then the
contraction `G / X` is factor-critical. -/
theorem IsFactorCritical.contract_of_hasPerfectMatching [Finite V] {G : SimpleGraph V}
    (hfc : G.IsFactorCritical) {X : Set V}
    (hpm : ∃ M : (G.induce Xᶜ).Subgraph, M.IsPerfectMatching) :
    (contract G X).IsFactorCritical := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hneV : Nonempty V
  · let W := Option {v : V // v ∉ X}
    let H : SimpleGraph W := contract G X
    have hVodd : Odd (Fintype.card V) := IsFactorCritical.odd_card hfc
    have hXceven : Even (Fintype.card {v : V // v ∉ X}) := by
      obtain ⟨M, hM⟩ := hpm
      exact hM.even_card
    have hXcard : (Finset.univ.filter (· ∈ X)).card + Fintype.card {v : V // v ∉ X} =
        Fintype.card V := by
      have h1 : Fintype.card {v : V // v ∉ X} = (Finset.univ.filter (· ∉ X)).card :=
        Fintype.card_subtype _
      rw [h1]
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v ↦ v ∈ X)
    have hXodd : Odd (Finset.univ.filter (· ∈ X)).card := by
      obtain ⟨a, ha⟩ := hVodd
      obtain ⟨b, hb⟩ := hXceven
      exact ⟨a - b, by omega⟩
    have hXne : X.Nonempty := by
      have hpos : 0 < (Finset.univ.filter (· ∈ X)).card := by
        obtain ⟨k, hk⟩ := hXodd; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    have hWodd : Odd (Fintype.card W) := by
      rw [Fintype.card_option]
      obtain ⟨b, hb⟩ := hXceven
      exact ⟨b, by omega⟩
    have hpm_del : ∃ M : (H.induce ({none}ᶜ : Set W)).Subgraph, M.IsPerfectMatching :=
      (exists_isPerfectMatching_iff_of_iso (contractDeleteNoneIso G X)).mpr hpm
    have hm0_ex : ∃ m, H.IsMatchOn (Finset.univ.erase none) m ∧
        matchedOn (Finset.univ.erase none) m = Fintype.card W - 1 := by
      have hcard : (Finset.univ.erase (none : W)).card = Fintype.card W - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [← hcard, ← exists_isPerfectMatching_iff_exists_isMatchOn]
      let e : H.induce ({none}ᶜ : Set W) ≃g
          H.induce ((Finset.univ.erase (none : W) : Finset W) : Set W) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr
                ⟨Set.mem_compl_singleton_iff.mp x.2, Finset.mem_univ x.1⟩⟩
              invFun := fun x ↦ ⟨x.1, by
                have hx := x.2
                simp only [Finset.mem_coe, Finset.mem_erase] at hx
                exact hx.1⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      exact (exists_isPerfectMatching_iff_of_iso e).mp hpm_del
    obtain ⟨m₀, hm₀, hm₀_card⟩ := hm0_ex
    have hm₀_univ : H.IsMatchOn Finset.univ m₀ :=
      isMatchOn_mono hm₀ (Finset.erase_subset none Finset.univ)
    have hmax_eq : H.maxMatchedOn Finset.univ = Fintype.card W - 1 := by
      have hge : Fintype.card W - 1 ≤ H.maxMatchedOn Finset.univ := by
        rw [← hm₀_card, matchedOn_eq_of_isMatchOn hm₀ (Finset.erase_subset _ _)]
        exact matchedOn_le_maxMatchedOn hm₀_univ
      have hle : H.maxMatchedOn Finset.univ ≤ Fintype.card W := by
        simpa using H.maxMatchedOn_le_card Finset.univ
      obtain ⟨r, hr⟩ := H.even_maxMatchedOn Finset.univ
      obtain ⟨s, hs⟩ := hWodd
      omega
    have hnoneD : (none : W) ∈ H.gallaiEdmondsD Finset.univ := by
      refine mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ _, m₀, hm₀_univ, ?_,
        isMatchOn_none_of_notMem hm₀ (Finset.notMem_erase _ _)⟩
      rw [← matchedOn_eq_of_isMatchOn hm₀ (Finset.erase_subset _ _), hm₀_card, hmax_eq]
    let D := H.gallaiEdmondsD Finset.univ
    let A := H.gallaiEdmondsA Finset.univ
    let Comps := H.gallaiEdmondsComps Finset.univ
    obtain ⟨hCbasic, _, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props Finset.univ
    obtain ⟨hCodd, _⟩ := H.gallai_edmonds_structure Finset.univ
    let proj : V → W := fun v ↦ if hv : v ∈ X then none else some ⟨v, hv⟩
    let lift (K : Finset W) : Finset V := Finset.univ.filter fun v ↦ proj v ∈ K
    let liftA : Finset V := lift A
    have hproj_adj : ∀ {v w : V}, G.Adj v w → proj v ≠ proj w → H.Adj (proj v) (proj w) := by
      intro v w hadj hne
      by_cases hv : v ∈ X <;> by_cases hw : w ∈ X
      · exact (hne (by simp [proj, hv, hw])).elim
      · simp only [proj, hv, hw, ↓reduceDIte]
        exact ⟨v, hv, hadj⟩
      · simp only [proj, hv, hw, ↓reduceDIte]
        exact ⟨w, hw, hadj⟩
      · simp only [proj, hv, hw, ↓reduceDIte]
        exact hadj
    have hlift_nb : ∀ K ∈ Comps, ∀ v ∈ lift K, ∀ w : V, G.Adj v w →
        w ∈ lift K ∨ w ∈ liftA := by
      intro K hK v hv w hadj
      have hvK : proj v ∈ K := (Finset.mem_filter.mp hv).2
      by_cases heq : proj v = proj w
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq ▸ hvK⟩)
      · have hHadj : H.Adj (proj v) (proj w) := hproj_adj hadj heq
        rcases gallaiEdmonds_adj_mem_comp_or_A hK hvK (Finset.mem_univ _) hHadj with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩)
    have hlift_card_no_none : ∀ {T : Finset W}, (none : W) ∉ T → (lift T).card = T.card := by
      intro T hnone
      refine Finset.card_bij (fun v _ ↦ proj v) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁T : proj v₁ ∈ T := (Finset.mem_filter.mp hv₁).2
        have hv₁nX : v₁ ∉ X := fun h ↦ hnone (by simpa [proj, h] using hv₁T)
        have hv₂T : proj v₂ ∈ T := (Finset.mem_filter.mp hv₂).2
        have hv₂nX : v₂ ∉ X := fun h ↦ hnone (by simpa [proj, h] using hv₂T)
        dsimp only [proj] at heq
        rw [dite_eq_right hv₁nX, dite_eq_right hv₂nX] at heq
        exact congrArg Subtype.val (Option.some.inj heq)
      · rintro (_ | ⟨v, hv⟩) hmem
        · exact (hnone hmem).elim
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simpa [proj, hv] using hmem⟩,
            by simp [proj, hv]⟩
    have hlift_odd : ∀ K ∈ Comps, Odd (lift K).card := by
      intro K hK
      by_cases hn : (none : W) ∈ K
      · have hsplit : lift K = (Finset.univ.filter (· ∈ X)) ∪ lift (K.erase none) := by
          ext v
          simp only [lift, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          by_cases hv : v ∈ X
          · simp [proj, hv, hn]
          · simp [proj, hv]
        have hdisj : Disjoint (Finset.univ.filter (· ∈ X)) (lift (K.erase none)) := by
          refine Finset.disjoint_left.mpr fun v hvX hvK ↦ ?_
          have hvX' : v ∈ X := (Finset.mem_filter.mp hvX).2
          have hvK' := (Finset.mem_filter.mp hvK).2
          simp [proj, hvX'] at hvK'
        have hcard1 : (lift (K.erase none)).card = (K.erase none).card :=
          hlift_card_no_none (Finset.notMem_erase _ _)
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard1, Finset.card_erase_of_mem hn]
        obtain ⟨a, ha⟩ := hXodd
        obtain ⟨b, hb⟩ := hCodd K hK
        exact ⟨a + b, by omega⟩
      · rw [hlift_card_no_none hn]
        exact hCodd K hK
    have hnoneNotA : (none : W) ∉ A :=
      Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ) hnoneD
    have hA_empty : A = ∅ := by
      by_contra hAne
      obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
      have ha_ne_none : a ≠ none := fun h ↦ hnoneNotA (h ▸ haA)
      cases ha_eq : a with
      | none => exact ha_ne_none ha_eq
      | some u =>
        have huA : u.1 ∈ liftA := Finset.mem_filter.mpr
          ⟨Finset.mem_univ u.1, by simpa [proj, u.2, ha_eq] using haA⟩
        obtain ⟨m, hm, hm_card⟩ := (isFactorCritical_iff_forall_exists_isMatchOn G).mp hfc u.1
        have hm_all : ∀ v, v ≠ u.1 → ∃ w, w ≠ u.1 ∧ m v = some w := by
          have hsub : (Finset.univ.erase u.1).filter (fun z ↦ (m z).isSome) =
              Finset.univ.erase u.1 :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
              rw [← matchedOn_def, hm_card, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ])
          intro v hvu
          have hv' : v ∈ (Finset.univ.erase u.1).filter (fun z ↦ (m z).isSome) :=
            hsub.symm ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
          obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv').2
          exact ⟨w, (Finset.mem_erase.mp (hm.1 v w hvw).2.1).1, hvw⟩
        have hex_out : ∀ K ∈ Comps, ∃ x ∈ lift K, ∃ y ∈ liftA.erase u.1, m x = some y := by
          intro K hK
          have huNotK : u.1 ∉ lift K := fun huK ↦ by
            have : proj u.1 ∈ K := (Finset.mem_filter.mp huK).2
            have hA' : proj u.1 ∈ A := (Finset.mem_filter.mp huA).2
            exact Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
              ((hCbasic K hK).2.1 this) hA'
          by_contra hno
          push Not at hno
          let mK : V → Option V := fun x ↦ if x ∈ lift K then m x else none
          have hstay : ∀ x ∈ lift K, ∃ y ∈ lift K, m x = some y := by
            intro x hx
            have hxu : x ≠ u.1 := fun h ↦ huNotK (h ▸ hx)
            obtain ⟨y, hyu, hxy⟩ := hm_all x hxu
            rcases hlift_nb K hK x hx y (hm.1 x y hxy).2.2 with hyK | hyA
            · exact ⟨y, hyK, hxy⟩
            · exact (hno x hx y (Finset.mem_erase.mpr ⟨hyu, hyA⟩) hxy).elim
          obtain ⟨hmK, hmK_card⟩ := isMatchOn_restrict_of_stay hm hstay
          have heven : Even (lift K).card := hmK_card ▸ even_matchedOn hmK
          obtain ⟨p, hp⟩ := heven
          obtain ⟨q, hq⟩ := hlift_odd K hK
          omega
        let g : Finset W → V := fun K ↦
          if hK : K ∈ Comps then (hex_out K hK).choose_spec.2.choose else u.1
        have hmaps : Set.MapsTo g (Comps : Set (Finset W)) ((liftA.erase u.1 : Finset V) : Set V) :=
          by
            intro K hK
            have hK' : K ∈ Comps := Finset.mem_coe.mp hK
            dsimp only [g]
            rw [dite_eq_left hK']
            exact (hex_out K hK').choose_spec.2.choose_spec.1
        have hinj : Set.InjOn g (Comps : Set (Finset W)) := by
          intro K₁ hK₁ K₂ hK₂ heq
          have hK₁' : K₁ ∈ Comps := Finset.mem_coe.mp hK₁
          have hK₂' : K₂ ∈ Comps := Finset.mem_coe.mp hK₂
          dsimp only [g] at heq
          rw [dite_eq_left hK₁', dite_eq_left hK₂'] at heq
          set x₁ := (hex_out K₁ hK₁').choose
          set y₁ := (hex_out K₁ hK₁').choose_spec.2.choose
          set x₂ := (hex_out K₂ hK₂').choose
          set y₂ := (hex_out K₂ hK₂').choose_spec.2.choose
          have hx₁ : x₁ ∈ lift K₁ := (hex_out K₁ hK₁').choose_spec.1
          have hmx₁ : m x₁ = some y₁ := (hex_out K₁ hK₁').choose_spec.2.choose_spec.2
          have hx₂ : x₂ ∈ lift K₂ := (hex_out K₂ hK₂').choose_spec.1
          have hmx₂ : m x₂ = some y₂ := (hex_out K₂ hK₂').choose_spec.2.choose_spec.2
          have hx_eq : x₁ = x₂ :=
            Option.some.inj ((hm.2 x₁ y₁ hmx₁).symm.trans (heq ▸ hm.2 x₂ y₂ hmx₂))
          by_contra hne
          have hx₁' : proj x₁ ∈ K₁ := (Finset.mem_filter.mp hx₁).2
          have hx₂' : proj x₁ ∈ K₂ := hx_eq ▸ (Finset.mem_filter.mp hx₂).2
          exact Finset.disjoint_left.mp (hCdisj hK₁' hK₂' hne) hx₁' hx₂'
        have hle := Finset.card_le_card_of_injOn g hmaps hinj
        rw [Finset.card_erase_of_mem huA, hlift_card_no_none hnoneNotA] at hle
        have hlt := gallaiEdmonds_card_A_lt_card_comps (G := H) (S := Finset.univ) ⟨none, hnoneD⟩
        have hA_eq : (H.gallaiEdmondsA Finset.univ).card = A.card := rfl
        have hComps_eq : (H.gallaiEdmondsComps Finset.univ).card = Comps.card := rfl
        have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, haA⟩
        omega
    obtain ⟨K₁, hK₁, hnoneK₁⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hnoneD)
    have hnoneK₁' : (none : W) ∈ K₁ := hnoneK₁
    have hK₁_univ : K₁ = Finset.univ := by
      obtain ⟨x₀, hx₀⟩ := hXne
      have hx₀K₁ : x₀ ∈ lift K₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, ?_⟩
        dsimp only [proj]
        rw [dite_eq_left hx₀]
        exact hnoneK₁'
      have hliftK₁_closed : ∀ v ∈ lift K₁, ∀ w : V, G.Adj v w → w ∈ lift K₁ := by
        intro v hv w hadj
        rcases hlift_nb K₁ hK₁ v hv w hadj with hw | hwA
        · exact hw
        · have : proj w ∈ A := (Finset.mem_filter.mp hwA).2
          rw [hA_empty] at this
          exact (Finset.notMem_empty _ this).elim
      have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ lift K₁ → b ∈ lift K₁ := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ih => intro ha; exact ih (hliftK₁_closed a ha b hab)
      ext w
      simp only [Finset.mem_univ, iff_true]
      cases w with
      | none => exact hnoneK₁
      | some u =>
        obtain ⟨p⟩ := IsFactorCritical.connected hfc x₀ u.1
        have huMem : u.1 ∈ lift K₁ := hwalk p hx₀K₁
        simpa [lift, proj, u.2] using (Finset.mem_filter.mp huMem).2
    have hfcK₁ : (H.induce (K₁ : Set W)).IsFactorCritical :=
      gallaiEdmonds_comp_isFactorCritical hK₁
    let e : H.induce (K₁ : Set W) ≃g H :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun w ↦ ⟨w, by simp [hK₁_univ]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact (Iso.isFactorCritical_iff e).mp hfcK₁
  · have hcard : Fintype.card (Option {v : V // v ∉ X}) = 1 := by
      rw [Fintype.card_option]
      have : IsEmpty {v : V // v ∉ X} := ⟨fun x ↦ hneV ⟨x.1⟩⟩
      simp
    exact isFactorCritical_of_card_eq_one (contract G X) hcard

end ContractFactorCritical

end SimpleGraph

end Papers.arxiv_2606_16921
