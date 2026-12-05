module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O. D.
   Andriantiana, Valisoa R. M. Rakotonarivo, Zekhaya B. Shozi, "Ratio of the number of
   $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index",
   arXiv:2604.11813 (v1), https://arxiv.org/abs/2604.11813v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import Papers.arxiv_2604_11813.Defs

/-!
# Preliminaries: Recurrences, Connected Star Bounds, and Disjoint Unions

This module formalizes the preliminary structural lemmas from Section 2 of Audace A. V.
Dossou-Olory, Eric O. D. Andriantiana, Valisoa R. M. Rakotonarivo, and Zekhaya B. Shozi, *"Ratio
of the number of $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index"*
(`arXiv:2604.11813v1`), under standard Lean axioms.

## Main declarations

- **Connected-component finsets and component subgraphs** (building on `SimpleGraph.sigmaGraph`
  and `SimpleGraph.connectedComponentSigmaIso`): `connectedComponentsFinset`, `compFinset`,
  `compGraph`, `compGraphIso`, `connected_compGraph`, `isTree_compGraph_of_isAcyclic`,
  `sum_card_compFinset`.
- **Vertex-deletion recurrences**: `merrifieldSimmonsIndex_eq_deleteVerts_add`,
  `merrifieldSimmonsIndex_eq_induce_compl_add`, `nearlyIndepCount_one_eq_deleteVerts_add`,
  `nearlyIndepCount_one_eq_induce_compl_add`.
- **Extremal star bounds for connected graphs**:
  `nearlyIndepCount_one_finStarGraph_le_of_connected`,
  `nearlyIndepCount_one_eq_card_sub_one_iff_of_connected`,
  `nearlyIndepCount_one_eq_finStarGraph_iff_of_connected`,
  `merrifieldSimmonsIndex_le_finStarGraph_of_connected`,
  `merrifieldSimmonsIndex_eq_two_pow_add_one_iff_of_connected`,
  `merrifieldSimmonsIndex_eq_finStarGraph_iff_of_connected`.
- **Disjoint unions, disjoint copies, and isolated-vertex invariance**:
  `merrifieldSimmonsIndex_sigmaGraph_fin`, `merrifieldSimmonsIndex_sigmaGraph`,
  `merrifieldSimmonsIndex_eq_prod_connectedComponent`,
  `merrifieldSimmonsIndex_eq_prod_connectedComponentsFinset`, `nearlyIndepCount_one_sum`,
  `nearlyIndepCount_one_bot_boxProd`, `nearlyIndepRatio_sum`, `nearlyIndepRatio_sigmaGraph_fin`,
  `nearlyIndepRatio_sigmaGraph`, `nearlyIndepRatio_eq_sum_connectedComponent`,
  `nearlyIndepRatio_eq_sum_connectedComponentsFinset`, `nearlyIndepRatio_bot_boxProd`,
  `merrifieldSimmonsIndex_of_isIsolated`, `nearlyIndepCount_one_of_isIsolated`,
  `nearlyIndepRatio_deleteVerts_of_isIsolated`,
  `nearlyIndepRatio_induce_compl_singleton_of_isIsolated`.

## Source correspondence

- `Ratio.tex`, Section 2 (`\label{Sec:PRE}`, lines 146–248):
  - Indexed disjoint unions and connected-component decomposition (`SimpleGraph.sigmaGraph`,
    `SimpleGraph.connectedComponentSigmaIso`, `compGraph`).
  - `\label{Lem:Rec}`: `merrifieldSimmonsIndex_eq_deleteVerts_add`,
    `merrifieldSimmonsIndex_eq_induce_compl_add`, `nearlyIndepCount_one_eq_deleteVerts_add`,
    `nearlyIndepCount_one_eq_induce_compl_add`.
  - `\label{lem:lower-bound-for-sigma-1-of-connected-graphs}`:
    `nearlyIndepCount_one_finStarGraph_le_of_connected`,
    `nearlyIndepCount_one_eq_finStarGraph_iff_of_connected`,
    `nearlyIndepCount_one_eq_card_sub_one_iff_of_connected`.
  - `\label{lem:upper-bound-for-sigma-0-of-connected-graphs}`:
    `merrifieldSimmonsIndex_le_finStarGraph_of_connected`,
    `merrifieldSimmonsIndex_eq_finStarGraph_iff_of_connected`,
    `merrifieldSimmonsIndex_eq_two_pow_add_one_iff_of_connected`.
  - `\label{lem:sigma_0-and-Z_0}`: `merrifieldSimmonsIndex_sigmaGraph`,
    `merrifieldSimmonsIndex_sigmaGraph_fin`, `merrifieldSimmonsIndex_eq_prod_connectedComponent`,
    `merrifieldSimmonsIndex_eq_prod_connectedComponentsFinset`.
  - `\label{lem:sigma_1-and-Z_1}`: `nearlyIndepCount_one_sum`, `nearlyIndepCount_one_bot_boxProd`.
  - `\label{Lem:AVSum}`: `nearlyIndepRatio_sum`, `nearlyIndepRatio_sigmaGraph`,
    `nearlyIndepRatio_bot_boxProd`, `nearlyIndepRatio_deleteVerts_of_isIsolated`,
    `nearlyIndepRatio_induce_compl_singleton_of_isIsolated`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2604_11813

/-! ### 1. Indexed Disjoint Unions and Connected Components -/

section SigmaGraph

private def sigmaFinSuccIso {m : ℕ} {W : Fin (m + 1) → Type*}
    (H : ∀ i, SimpleGraph (W i)) :
    SimpleGraph.sigmaGraph H ≃g
      H 0 ⊕g SimpleGraph.sigmaGraph (fun j : Fin m ↦ H j.succ) where
  toEquiv :=
    { toFun := fun ⟨i, u⟩ ↦ Fin.cases (motive := fun i ↦ W i → W 0 ⊕ Σ j : Fin m, W j.succ)
        Sum.inl (fun j v ↦ Sum.inr ⟨j, v⟩) i u
      invFun := fun y ↦ match y with | Sum.inl u => ⟨0, u⟩ | Sum.inr ⟨j, v⟩ => ⟨j.succ, v⟩
      left_inv := fun ⟨i, u⟩ ↦ by refine Fin.cases ?_ ?_ i u <;> simp
      right_inv := fun y ↦ by rcases y with _ | ⟨_, _⟩ <;> simp }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    refine Fin.cases ?_ ?_ i u
    · intro u₀; refine Fin.cases ?_ ?_ j v
      · intro v₀; simp
      · intro k vk
        simp only [Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
          SimpleGraph.not_adj_sum_inl_inr, SimpleGraph.sigmaGraph_adj_mk, false_iff, not_exists]
        intro h; exact False.elim (Fin.succ_ne_zero k h.symm)
    · intro k uk; refine Fin.cases ?_ ?_ j v
      · intro v₀
        simp only [Equiv.coe_fn_mk, Fin.cases_succ, Fin.cases_zero, SimpleGraph.sum_adj,
          SimpleGraph.sigmaGraph_adj_mk, false_iff, not_exists]
        intro h; exact False.elim (Fin.succ_ne_zero k h)
      · intro l vl
        simp only [Equiv.coe_fn_mk, Fin.cases_succ, SimpleGraph.sum_adj_inr,
          SimpleGraph.sigmaGraph_adj_mk]
        refine ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩, fun ⟨h, hadj⟩ ↦ ?_⟩
        cases Fin.succ_injective _ h
        have hrfl : h = rfl := Subsingleton.elim h rfl; subst hrfl; exact ⟨rfl, hadj⟩

/-- The `Finset` of all connected components of a finite graph `G` (requiring only
`[Fintype V]`). -/
noncomputable def connectedComponentsFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset G.ConnectedComponent := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent; exact Finset.univ

@[simp]
theorem mem_connectedComponentsFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    C ∈ connectedComponentsFinset G := by simp [connectedComponentsFinset]

@[simp]
theorem card_connectedComponentsFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (connectedComponentsFinset G).card = Nat.card G.ConnectedComponent := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  change (@Finset.univ G.ConnectedComponent (Fintype.ofFinite G.ConnectedComponent)).card =
    @Fintype.card G.ConnectedComponent (Fintype.ofFinite G.ConnectedComponent)
  exact Finset.card_univ

/-- The vertex support of a connected component `C` as a `Finset V` (requiring only
`[Fintype V]`). -/
noncomputable def compFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : Finset V := by
  classical exact Finset.univ.filter (· ∈ C)

@[simp, grind =]
theorem mem_compFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {C : G.ConnectedComponent}
    {v : V} : v ∈ compFinset C ↔ v ∈ C := by classical simp [compFinset]

/-- The induced component graph on `compFinset C`, carrying an automatic `Fintype` instance without
`DecidableEq V`. -/
noncomputable abbrev compGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : SimpleGraph (compFinset C) :=
  G.comap (Function.Embedding.subtype (· ∈ compFinset C))

/-- Canonical graph isomorphism between `compGraph C` and `C.toSimpleGraph`. -/
noncomputable def compGraphIso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : compGraph C ≃g C.toSimpleGraph where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ mem_compFinset
  map_rel_iff' := Iff.rfl

/-- For every connected component `C` of `G`, the induced component graph `compGraph C` is
connected. -/
theorem connected_compGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : (compGraph C).Connected :=
  (compGraphIso C).connected_iff.mpr C.connected_toSimpleGraph

/-- Every connected component `compGraph C` of a finite acyclic graph `G` is a tree. -/
theorem isTree_compGraph_of_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (C : G.ConnectedComponent) : (compGraph C).IsTree :=
  (compGraphIso C).isTree_iff.mpr (hG.isTree_connectedComponent C)

/-- The vertex counts of the connected components `compFinset C` sum to `Fintype.card V`. -/
theorem sum_card_compFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ C ∈ connectedComponentsFinset G, Fintype.card (compFinset C) = Fintype.card V := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have hsum : ∑ C ∈ connectedComponentsFinset G, Fintype.card (compFinset C) =
      ∑ C : G.ConnectedComponent, C.supp.ncard := by
    refine Finset.sum_congr (by ext C; simp) fun C _ ↦ ?_
    rw [C.ncard_supp, ← Nat.card_congr (compGraphIso C).toEquiv, Nat.card_eq_fintype_card]
  rw [hsum, G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]

end SigmaGraph

/-! ### 2. Vertex-Deletion Recurrences for $\sigma_0$ and $\sigma_1$ -/

section Recurrences

variable {V : Type*} [Fintype V]

/-- Vertex-deletion recurrence $\sigma_0(G) = \sigma_0(G - v) + \sigma_0(G - N_G[v])$ on
`deleteVerts`. -/
theorem merrifieldSimmonsIndex_eq_deleteVerts_add (G : SimpleGraph V) (v : V) :
    G.merrifieldSimmonsIndex =
      (deleteVerts G {v}).merrifieldSimmonsIndex +
        (deleteVerts G (G.closedNeighborSet v)).merrifieldSimmonsIndex := by
  classical
  rw [G.merrifieldSimmonsIndex_def]
  let A := G.indepFinsets.filter (v ∈ ·)
  let B := G.indepFinsets.filter (v ∉ ·)
  have hpart : A.card + B.card = G.indepFinsets.card :=
    Finset.card_filter_add_card_filter_not (v ∈ ·)
  have hB : B.card = (deleteVerts G {v}).merrifieldSimmonsIndex := by
    rw [← nearlyIndepCount_zero (deleteVerts G {v}),
      ← card_filter_nearlyIndepFinsets_subset G 0 (complFinset {v})]
    refine congrArg Finset.card ?_; ext I
    simp only [B, Finset.mem_filter, nearlyIndepFinsets_zero, Finset.subset_iff,
      mem_complFinset, Set.mem_singleton_iff]
    exact ⟨fun ⟨hI, hvI⟩ ↦ ⟨hI, fun _ hx hxv ↦ hvI (hxv ▸ hx)⟩,
      fun ⟨hI, hsub⟩ ↦ ⟨hI, fun hvI ↦ hsub hvI rfl⟩⟩
  have hA : A.card = (deleteVerts G (G.closedNeighborSet v)).merrifieldSimmonsIndex := by
    let U := complFinset (G.closedNeighborSet v)
    have hcardU := card_filter_nearlyIndepFinsets_subset G 0 U
    rw [nearlyIndepFinsets_zero, nearlyIndepCount_zero] at hcardU; rw [← hcardU]
    refine Finset.card_bij (fun I : Finset V ↦ fun _ ↦ I.erase v)
      (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_) (fun J hJ ↦ ?_)
    · rcases Finset.mem_filter.mp hI with ⟨hIind, hvI⟩
      have hGind := (G.mem_indepFinsets I).mp hIind
      refine Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr
        (hGind.mono (Finset.erase_subset v I)), fun x hx ↦ ?_⟩
      rcases Finset.mem_erase.mp hx with ⟨hxv, hxI⟩
      exact mem_complFinset.mpr fun hmem ↦
        hmem.elim hxv fun hadj ↦ hGind hvI hxI (Ne.symm hxv) hadj
    · rcases Finset.mem_filter.mp hI₁ with ⟨_, hvI₁⟩
      rcases Finset.mem_filter.mp hI₂ with ⟨_, hvI₂⟩
      rw [← Finset.insert_erase hvI₁, ← Finset.insert_erase hvI₂, heq]
    · rcases Finset.mem_filter.mp hJ with ⟨hJind, hJU⟩
      have hGind := (G.mem_indepFinsets J).mp hJind
      have hvJ : v ∉ J := fun hvJ ↦ mem_complFinset.mp (hJU hvJ) (Or.inl rfl)
      refine ⟨insert v J, Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr ?_,
        Finset.mem_insert_self v J⟩, Finset.erase_insert hvJ⟩
      rw [Finset.coe_insert]; rintro x (rfl | hxJ) y (rfl | hyJ) hne hadj <;>
        [exact hne rfl; exact mem_complFinset.mp (hJU hyJ) (Or.inr hadj);
         exact mem_complFinset.mp (hJU hxJ) (Or.inr hadj.symm); exact hGind hxJ hyJ hne hadj]
  rw [← hpart, hA, hB, add_comm]

/-- Vertex-deletion recurrence $\sigma_0(G) = \sigma_0(G - v) + \sigma_0(G - N_G[v])$ stated
directly on `SimpleGraph.induce`. -/
theorem merrifieldSimmonsIndex_eq_induce_compl_add (G : SimpleGraph V) (v : V)
    [Fintype ↑({v}ᶜ : Set V)] [Fintype ↑((G.closedNeighborSet v)ᶜ)] :
    G.merrifieldSimmonsIndex =
      (G.induce ({v}ᶜ : Set V)).merrifieldSimmonsIndex +
        (G.induce (G.closedNeighborSet v)ᶜ).merrifieldSimmonsIndex := by
  rw [merrifieldSimmonsIndex_eq_deleteVerts_add G v,
    (deleteVertsIsoInduceCompl G {v}).merrifieldSimmonsIndex_eq,
    (deleteVertsIsoInduceCompl G (G.closedNeighborSet v)).merrifieldSimmonsIndex_eq]

/-- Vertex-deletion recurrence for $\sigma_1(G)$:
$\sigma_1(G) = \sigma_1(G - v) + \sigma_1(G - N_G[v]) +
  \sum_{u \in N_G(v)} \sigma_0(G - N_G[v] - N_G[u])$. -/
theorem nearlyIndepCount_one_eq_deleteVerts_add (G : SimpleGraph V) (v : V) :
    nearlyIndepCount G 1 =
      nearlyIndepCount (deleteVerts G {v}) 1 +
        nearlyIndepCount (deleteVerts G (G.closedNeighborSet v)) 1 +
        ∑ u ∈ openNeighborFinset G v, (deleteVerts G
          (G.closedNeighborSet v ∪ G.closedNeighborSet u)).merrifieldSimmonsIndex := by
  classical
  rw [nearlyIndepCount_def]
  let B := (nearlyIndepFinsets G 1).filter (v ∈ ·)
  let A := (nearlyIndepFinsets G 1).filter (v ∉ ·)
  have hBA : B.card + A.card = (nearlyIndepFinsets G 1).card :=
    Finset.card_filter_add_card_filter_not (v ∈ ·)
  have hA : A.card = nearlyIndepCount (deleteVerts G {v}) 1 := by
    rw [← card_filter_nearlyIndepFinsets_subset G 1 (complFinset {v})]
    refine congrArg Finset.card ?_; ext S
    simp only [A, Finset.mem_filter, Finset.subset_iff, mem_complFinset, Set.mem_singleton_iff]
    exact ⟨fun ⟨hS, hvS⟩ ↦ ⟨hS, fun _ hx hxv ↦ hvS (hxv ▸ hx)⟩,
      fun ⟨hS, hsub⟩ ↦ ⟨hS, fun hvS ↦ hsub hvS rfl⟩⟩
  let B₀ := B.filter fun S ↦ Disjoint S (openNeighborFinset G v)
  let B₁ := B.filter fun S ↦ ¬ Disjoint S (openNeighborFinset G v)
  have hB₀₁ : B₀.card + B₁.card = B.card :=
    Finset.card_filter_add_card_filter_not (fun S ↦ Disjoint S (openNeighborFinset G v))
  have hB₀ : B₀.card = nearlyIndepCount (deleteVerts G (G.closedNeighborSet v)) 1 := by
    let U := complFinset (G.closedNeighborSet v)
    rw [← card_filter_nearlyIndepFinsets_subset G 1 U]
    refine Finset.card_bij (fun S : Finset V ↦ fun _ ↦ S.erase v)
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun T hT ↦ ?_)
    · rcases Finset.mem_filter.mp hS with ⟨hSB, hdisj⟩
      rcases isNearlyIndepSet_one_iff_exists_adj.mp
        (mem_nearlyIndepFinsets.mp (Finset.mem_filter.mp hSB).1) with ⟨a, ha, b, hb, hadj, huniq⟩
      have hav : a ≠ v := fun hav_eq ↦
        Finset.disjoint_left.mp hdisj hb (mem_openNeighborFinset.mpr (hav_eq ▸ hadj))
      have hbv : b ≠ v := fun hbv_eq ↦
        Finset.disjoint_left.mp hdisj ha (mem_openNeighborFinset.mpr (hbv_eq ▸ hadj.symm))
      refine Finset.mem_filter.mpr ⟨mem_nearlyIndepFinsets.mpr ?_, fun x hx ↦ ?_⟩
      · rw [isNearlyIndepSet_one_iff_exists_adj]
        exact ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩, b, Finset.mem_erase.mpr ⟨hbv, hb⟩, hadj,
          fun x hx y hy hxy ↦ huniq x (Finset.erase_subset v S hx) y
            (Finset.erase_subset v S hy) hxy⟩
      · rcases Finset.mem_erase.mp hx with ⟨hxv, hxS⟩
        exact mem_complFinset.mpr fun hmem ↦ hmem.elim hxv fun hadjv ↦
          Finset.disjoint_left.mp hdisj hxS (mem_openNeighborFinset.mpr hadjv)
    · rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2,
        ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2, heq]
    · rcases Finset.mem_filter.mp hT with ⟨hT1, hTU⟩
      rcases isNearlyIndepSet_one_iff_exists_adj.mp (mem_nearlyIndepFinsets.mp hT1) with
        ⟨a, ha, b, hb, hadj, huniq⟩
      have hvT : v ∉ T := fun hvT ↦ mem_complFinset.mp (hTU hvT) (Or.inl rfl)
      refine ⟨insert v T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,
        Finset.mem_insert_self v T⟩, ?_⟩, Finset.erase_insert hvT⟩
      · rw [mem_nearlyIndepFinsets, Finset.coe_insert, isNearlyIndepSet_one_iff_exists_adj]
        refine ⟨a, Or.inr ha, b, Or.inr hb, hadj, fun x hx y hy hxy ↦ ?_⟩
        rcases hx with rfl | hxT <;> rcases hy with rfl | hyT <;>
          [exact False.elim (G.loopless.irrefl _ hxy);
           exact False.elim (mem_complFinset.mp (hTU hyT) (Or.inr hxy));
           exact False.elim (mem_complFinset.mp (hTU hxT) (Or.inr hxy.symm));
           exact huniq x hxT y hyT hxy]
      · rw [Finset.disjoint_left]; intro w hw hm
        have hadjv := mem_openNeighborFinset.mp hm
        rcases Finset.mem_insert.mp hw with rfl | hwT <;>
          [exact G.loopless.irrefl _ hadjv; exact mem_complFinset.mp (hTU hwT) (Or.inr hadjv)]
  let fiber : V → Finset (Finset V) := fun u ↦ B₁.filter (u ∈ ·)
  have hB₁_union : B₁ = (openNeighborFinset G v).biUnion fiber := by
    ext S; simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
    refine ⟨fun hS ↦ ?_, fun ⟨_, _, hS, _⟩ ↦ hS⟩
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hS).2 with ⟨u, huS, huN⟩
    exact ⟨u, huN, hS, huS⟩
  have hB₁_disj : Set.PairwiseDisjoint (openNeighborFinset G v : Set V) fiber := by
    intro u₁ hu₁ u₂ hu₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro S hS₁ hS₂
    rcases Finset.mem_filter.mp hS₁ with ⟨hSB₁, hu₁S⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨_, hu₂S⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hSB₁).1 with ⟨hS1, hvS⟩
    rcases isNearlyIndepSet_one_iff_exists_adj.mp (mem_nearlyIndepFinsets.mp hS1) with
      ⟨_, _, _, _, _, huniq⟩
    have hadj₁ : G.Adj v u₁ := mem_openNeighborFinset.mp (Finset.mem_coe.mp hu₁)
    have hadj₂ : G.Adj v u₂ := mem_openNeighborFinset.mp (Finset.mem_coe.mp hu₂)
    rcases Sym2.eq_iff.mp ((huniq v hvS u₁ hu₁S hadj₁).trans (huniq v hvS u₂ hu₂S hadj₂).symm)
      with ⟨-, h12⟩ | ⟨hvu₂, -⟩ <;> [exact hne h12; exact G.loopless.irrefl v (hvu₂ ▸ hadj₂)]
  have hfiber_card : ∀ u ∈ openNeighborFinset G v, (fiber u).card =
      (deleteVerts G (G.closedNeighborSet v ∪ G.closedNeighborSet u)).merrifieldSimmonsIndex := by
    intro u huN
    have hadj_vu : G.Adj v u := mem_openNeighborFinset.mp huN
    have hvu_ne : v ≠ u := G.ne_of_adj hadj_vu
    let U := complFinset (G.closedNeighborSet v ∪ G.closedNeighborSet u)
    have hcardU := card_filter_nearlyIndepFinsets_subset G 0 U
    rw [nearlyIndepFinsets_zero, nearlyIndepCount_zero] at hcardU; rw [← hcardU]
    refine Finset.card_bij (fun S : Finset V ↦ fun _ ↦ (S.erase v).erase u)
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun T hT ↦ ?_)
    · rcases Finset.mem_filter.mp hS with ⟨hSB₁, huS⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hSB₁).1 with ⟨hS1, hvS⟩
      rcases isNearlyIndepSet_one_iff_exists_adj.mp (mem_nearlyIndepFinsets.mp hS1) with
        ⟨a, _, b, _, _, huniq⟩
      have heq_vu : (s(v, u) : Sym2 V) = s(a, b) := huniq v hvS u huS hadj_vu
      refine Finset.mem_filter.mpr ⟨(G.mem_indepFinsets _).mpr ?_, fun x hx ↦ ?_⟩
      · intro x hx y hy _ hxy
        rcases Finset.mem_erase.mp (Finset.mem_erase.mp hx).2 with ⟨hxv, hxS⟩
        rcases Finset.mem_erase.mp (Finset.mem_erase.mp hy).2 with ⟨hyv, hyS⟩
        rcases Sym2.eq_iff.mp ((huniq x hxS y hyS hxy).trans heq_vu.symm) with
          ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> [exact hxv rfl; exact hyv rfl]
      · rcases Finset.mem_erase.mp hx with ⟨hxu, hx'⟩
        rcases Finset.mem_erase.mp hx' with ⟨hxv, hxS⟩
        refine mem_complFinset.mpr fun hmem ↦ ?_
        rcases hmem with (rfl | hadjv) | (rfl | hadju)
        · exact hxv rfl
        · rcases Sym2.eq_iff.mp ((huniq v hvS x hxS hadjv).trans heq_vu.symm) with
            ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> [exact hxu rfl; exact hvu_ne rfl]
        · exact hxu rfl
        · rcases Sym2.eq_iff.mp ((huniq u huS x hxS hadju).trans heq_vu.symm) with
            ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> [exact hvu_ne rfl; exact hxv rfl]
    · rcases Finset.mem_filter.mp hS₁ with ⟨hS₁B₁, huS₁⟩
      rcases Finset.mem_filter.mp hS₂ with ⟨hS₂B₁, huS₂⟩
      have her : S₁.erase v = S₂.erase v := by
        rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨hvu_ne.symm, huS₁⟩),
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hvu_ne.symm, huS₂⟩), heq]
      rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁B₁).1).2,
        ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂B₁).1).2, her]
    · rcases Finset.mem_filter.mp hT with ⟨hTind, hTU⟩
      have hGind := (G.mem_indepFinsets T).mp hTind
      have hvT : v ∉ T := fun hvT ↦ mem_complFinset.mp (hTU hvT) (Or.inl (Or.inl rfl))
      have huT : u ∉ T := fun huT ↦ mem_complFinset.mp (hTU huT) (Or.inr (Or.inl rfl))
      let S := insert v (insert u T)
      have hv_iu : v ∉ insert u T := by simp [hvu_ne, hvT]
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,
        Finset.mem_insert_self v _⟩, ?_⟩,
        Finset.mem_insert_of_mem (Finset.mem_insert_self u T)⟩, ?_⟩
      · rw [mem_nearlyIndepFinsets]
        have hcoe : (S : Set V) = insert v (insert u (T : Set V)) := by simp [S]
        rw [hcoe, isNearlyIndepSet_one_iff_exists_adj]
        refine ⟨v, Or.inl rfl, u, Or.inr (Or.inl rfl), hadj_vu, fun x hx y hy hxy ↦ ?_⟩
        rcases hx with rfl | rfl | hxT <;> rcases hy with rfl | rfl | hyT <;>
          [exact False.elim (G.loopless.irrefl _ hxy); rfl;
           exact False.elim (mem_complFinset.mp (hTU hyT) (Or.inl (Or.inr hxy)));
           exact Sym2.eq_swap; exact False.elim (G.loopless.irrefl _ hxy);
           exact False.elim (mem_complFinset.mp (hTU hyT) (Or.inr (Or.inr hxy)));
           exact False.elim (mem_complFinset.mp (hTU hxT) (Or.inl (Or.inr hxy.symm)));
           exact False.elim (mem_complFinset.mp (hTU hxT) (Or.inr (Or.inr hxy.symm)));
           exact False.elim (hGind hxT hyT (G.ne_of_adj hxy) hxy)]
      · exact Finset.not_disjoint_iff.mpr
          ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u T), huN⟩
      · dsimp only [S]; rw [Finset.erase_insert hv_iu, Finset.erase_insert huT]
  have hB₁_card : B₁.card = ∑ u ∈ openNeighborFinset G v,
      (deleteVerts G (G.closedNeighborSet v ∪ G.closedNeighborSet u)).merrifieldSimmonsIndex := by
    rw [hB₁_union, Finset.card_biUnion hB₁_disj]; exact Finset.sum_congr rfl hfiber_card
  omega

/-- Vertex-deletion recurrence for $\sigma_1(G)$ stated directly on `SimpleGraph.induce` and
`G.neighborFinset v`. -/
theorem nearlyIndepCount_one_eq_induce_compl_add (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] [Fintype ↑({v}ᶜ : Set V)]
    [Fintype ↑((G.closedNeighborSet v)ᶜ)]
    [∀ u, Fintype ↑((G.closedNeighborSet v ∪ G.closedNeighborSet u)ᶜ)] :
    nearlyIndepCount G 1 =
      nearlyIndepCount (G.induce ({v}ᶜ : Set V)) 1 +
        nearlyIndepCount (G.induce (G.closedNeighborSet v)ᶜ) 1 +
        ∑ u ∈ G.neighborFinset v,
          (G.induce (G.closedNeighborSet v ∪ G.closedNeighborSet u)ᶜ).merrifieldSimmonsIndex := by
  rw [nearlyIndepCount_one_eq_deleteVerts_add G v,
    nearlyIndepCount_congr (deleteVertsIsoInduceCompl G {v}) 1,
    nearlyIndepCount_congr (deleteVertsIsoInduceCompl G (G.closedNeighborSet v)) 1]
  congr 1; refine Finset.sum_congr (by ext u; simp) fun u _ ↦ ?_
  exact (deleteVertsIsoInduceCompl G
    (G.closedNeighborSet v ∪ G.closedNeighborSet u)).merrifieldSimmonsIndex_eq

end Recurrences

/-! ### 3. Extremal Star Bounds for Connected Graphs -/

section ConnectedExtremalBounds

variable {V : Type*} [Fintype V]

/-- Every connected graph `G` of order `n = Fintype.card V` satisfies
$\sigma_1(S_n) = n - 1 \le \sigma_1(G)$. -/
theorem nearlyIndepCount_one_finStarGraph_le_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    nearlyIndepCount (finStarGraph (Fintype.card V)) 1 ≤ nearlyIndepCount G 1 := by
  rw [nearlyIndepCount_one_finStarGraph]
  have h1 : Fintype.card V ≤ Nat.card G.edgeSet + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hG.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ nearlyIndepCount G 1 := card_edgeSet_le_nearlyIndepCount_one G
  omega

/-- Equality $\sigma_1(G) = |V| - 1$ for a connected graph `G` holds if and only if
`G = SimpleGraph.starGraph r` for some vertex `r : V`. -/
theorem nearlyIndepCount_one_eq_card_sub_one_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    nearlyIndepCount G 1 = Fintype.card V - 1 ↔ ∃ r : V, G = SimpleGraph.starGraph r := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · classical
    have : Nonempty V := hG.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have h1 : Fintype.card V ≤ Nat.card G.edgeSet + 1 := by
      rw [← Nat.card_eq_fintype_card]; exact hG.card_vert_le_card_edgeSet_add_one
    have h2 : Nat.card G.edgeSet ≤ nearlyIndepCount G 1 := card_edgeSet_le_nearlyIndepCount_one G
    have hedge_card : Nat.card G.edgeSet + 1 = Nat.card V := by
      have : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card; omega
    have hedge_eq : Nat.card G.edgeSet = nearlyIndepCount G 1 := by omega
    have hTree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hG, hedge_card⟩
    have hcf3 : G.CliqueFree 3 := hTree.isAcyclic.cliqueFree_three
    by_cases hsub : Subsingleton V
    · refine ⟨Classical.arbitrary V, ?_⟩; ext x y; simp [hsub.elim x y]
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨x₀, y₀, hx₀y₀⟩ := exists_pair_ne V; obtain ⟨p₀⟩ := hG x₀ y₀
      let u := x₀; let v := p₀.snd
      have huv : G.Adj u v := p₀.adj_snd (SimpleGraph.Walk.not_nil_of_ne hx₀y₀)
      have hvu_ne : u ≠ v := G.ne_of_adj huv
      have htriple : ∀ a b w : V, G.Adj a b → w ≠ a → w ≠ b → G.Adj a w ∨ G.Adj b w := by
        intro a b w hab hwa hwb
        by_contra hno; push Not at hno; rcases hno with ⟨hnaw, hnbw⟩
        have hab_ne : a ≠ b := G.ne_of_adj hab
        let S : Finset V := {a, b, w}
        have hSmem : S ∈ nearlyIndepFinsets G 1 := by
          rw [mem_nearlyIndepFinsets]
          have hcoe : (S : Set V) = {a, b, w} := by simp [S]
          rw [hcoe, isNearlyIndepSet_one_iff_exists_adj]
          refine ⟨a, Or.inl rfl, b, Or.inr (Or.inl rfl), hab, fun x hx y hy hxy ↦ ?_⟩
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            [exact False.elim (G.loopless.irrefl _ hxy); rfl; exact False.elim (hnaw hxy);
             exact Sym2.eq_swap; exact False.elim (G.loopless.irrefl _ hxy);
             exact False.elim (hnbw hxy); exact False.elim (hnaw hxy.symm);
             exact False.elim (hnbw hxy.symm); exact False.elim (G.loopless.irrefl _ hxy)]
        have hcard2 := card_eq_two_of_mem_nearlyIndepFinsets_of_card_edgeSet_eq hedge_eq hSmem
        have hcard3 : S.card = 3 := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem (by simp [hab_ne, hwa.symm]), Finset.card_pair hwb.symm]
        omega
      have huniv : G.IsUniversal u ∨ G.IsUniversal v := by
        by_contra hnu; push Not at hnu; rcases hnu with ⟨hnu₁, hnu₂⟩
        have not_univ : ∀ x : V, ¬ G.IsUniversal x → ∃ w : V, x ≠ w ∧ ¬ G.Adj x w := by
          intro x hx; contrapose! hx
          exact SimpleGraph.IsUniversal.of_neighborSet_eq <|
            Set.ext fun w ↦ ⟨fun hw ↦ Ne.symm (G.ne_of_adj hw), fun hw ↦ hx w (Ne.symm hw)⟩
        rcases not_univ u hnu₁ with ⟨w₁, huw₁_ne, hnuw₁⟩
        rcases not_univ v hnu₂ with ⟨w₂, hvw₂_ne, hnvw₂⟩
        have hw₁v : w₁ ≠ v := fun h ↦ hnuw₁ (h ▸ huv)
        have hw₂u : w₂ ≠ u := fun h ↦ hnvw₂ (h ▸ huv.symm)
        have hvw₁ : G.Adj v w₁ := (htriple u v w₁ huv huw₁_ne.symm hw₁v).resolve_left hnuw₁
        have huw₂ : G.Adj u w₂ := (htriple u v w₂ huv hw₂u hvw₂_ne.symm).resolve_right hnvw₂
        have hw₁₂_ne : w₁ ≠ w₂ := fun h ↦ hnvw₂ (h ▸ hvw₁)
        have hnw₁₂ : ¬ G.Adj w₂ w₁ := by
          intro hw₂₁
          let q₁ : G.Walk u w₁ := .cons huv (.cons hvw₁ .nil)
          let q₂ : G.Walk u w₁ := .cons huw₂ (.cons hw₂₁ .nil)
          have hq₁ : q₁.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [q₁, hvu_ne, huw₁_ne, hw₁v.symm]
          have hq₂ : q₂.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [q₂, hw₂u.symm, huw₁_ne, hw₁₂_ne.symm]
          have hp_eq : (⟨q₁, hq₁⟩ : G.Path u w₁) = ⟨q₂, hq₂⟩ :=
            (hTree.isAcyclic.subsingleton_path u w₁).elim _ _
          exact hvw₂_ne (congrArg (fun p : G.Path u w₁ ↦ p.1.snd) hp_eq)
        exact (htriple u w₂ w₁ huw₂ huw₁_ne.symm hw₁₂_ne).elim hnuw₁ hnw₁₂
      rcases huniv with hu | hv
      · exact ⟨u, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hu hcf3⟩
      · exact ⟨v, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hv hcf3⟩
  · rintro ⟨r, rfl⟩; exact nearlyIndepCount_one_starGraph r

/-- For a connected graph `G` of order `n = Fintype.card V`, $\sigma_1(G) = \sigma_1(S_n)$ holds if
and only if `G` is isomorphic to $S_n$. -/
theorem nearlyIndepCount_one_eq_finStarGraph_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    nearlyIndepCount G 1 = nearlyIndepCount (finStarGraph (Fintype.card V)) 1 ↔
      Nonempty (G ≃g finStarGraph (Fintype.card V)) := by
  have : Nonempty V := hG.nonempty
  rw [nearlyIndepCount_one_finStarGraph,
    nearlyIndepCount_one_eq_card_sub_one_iff_of_connected hG, nonempty_iso_finStarGraph_iff]

/-- Inductive tree bound: every finite tree `T` of order `n` satisfies
$\sigma_0(T) \le 2^{n - 1} + 1$, with equality iff `T = SimpleGraph.starGraph r`. -/
private theorem merrifieldSimmonsIndex_tree_bound :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (T : SimpleGraph W),
      Fintype.card W = n → T.IsTree →
      T.merrifieldSimmonsIndex ≤ 2 ^ (n - 1) + 1 ∧
        (T.merrifieldSimmonsIndex = 2 ^ (n - 1) + 1 → ∃ r : W, T = SimpleGraph.starGraph r) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ T hcard hT; classical
    have : Nonempty W := hT.connected.nonempty
    have hpos : 1 ≤ n := hcard ▸ Fintype.card_pos
    by_cases h1 : n = 1
    · subst h1; have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      let r : W := Classical.arbitrary W
      have hstar : T = SimpleGraph.starGraph r := by ext x y; simp [hsub.elim x y]
      rw [hstar, merrifieldSimmonsIndex_starGraph, hcard]; exact ⟨le_rfl, fun _ ↦ ⟨r, rfl⟩⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hadj_vu, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
      have hclosed : T.closedNeighborSet v = {v, u} :=
        closedNeighborSet_eq_pair_of_unique_adj hadj_vu fun w hw ↦ hu_uniq w hw
      let T₁ := deleteVerts T {v}; let T₂ := deleteVerts T (T.closedNeighborSet v)
      have hT₁_tree : T₁.IsTree :=
        ⟨(deleteVertsIsoInduceCompl T {v}).connected_iff.mpr
            (hT.connected.induce_compl_singleton_of_degree_eq_one hv_deg),
          hT.isAcyclic.of_comap _⟩
      have hcard₁ : Fintype.card (complFinset ({v} : Set W)) = m + 1 := by
        rw [card_complFinset_singleton, hcard]; omega
      have hcard₂ : Fintype.card (complFinset (T.closedNeighborSet v)) = m := by
        rw [hclosed, card_complFinset_pair (T.ne_of_adj hadj_vu), hcard]; omega
      obtain ⟨hT₁_le, _⟩ := ih (m + 1) (by omega) T₁ hcard₁ hT₁_tree
      have hT₁_le' : T₁.merrifieldSimmonsIndex ≤ 2 ^ m + 1 := hT₁_le
      have hT₂_le : T₂.merrifieldSimmonsIndex ≤ 2 ^ m := by
        have hle := merrifieldSimmonsIndex_le_two_pow_card T₂; rwa [hcard₂] at hle
      have hrec : T.merrifieldSimmonsIndex =
          T₁.merrifieldSimmonsIndex + T₂.merrifieldSimmonsIndex :=
        merrifieldSimmonsIndex_eq_deleteVerts_add T v
      have hpow : (2 ^ m + 1) + 2 ^ m = 2 ^ (m + 1) + 1 := by rw [pow_succ]; omega
      have hsum_le : T.merrifieldSimmonsIndex ≤ 2 ^ ((m + 2) - 1) + 1 := by
        change T.merrifieldSimmonsIndex ≤ 2 ^ (m + 1) + 1; omega
      refine ⟨hsum_le, fun heq ↦ ?_⟩
      have hT₂_eq :
          T₂.merrifieldSimmonsIndex = 2 ^ Fintype.card (complFinset (T.closedNeighborSet v)) := by
        rw [hcard₂]; change T.merrifieldSimmonsIndex = 2 ^ (m + 1) + 1 at heq; omega
      have hT₂_bot : T₂ = ⊥ := merrifieldSimmonsIndex_eq_two_pow_card_iff.mp hT₂_eq
      have hu_univ : T.IsUniversal u := by
        intro w hwu; by_cases hwv : w = v
        · exact hwv ▸ hadj_vu.symm
        · obtain ⟨p⟩ := hT.connected w u; let z := p.snd
          have hwz : T.Adj w z := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hwu.symm)
          by_cases hzu : z = u
          · exact (hzu ▸ hwz).symm
          · exfalso; by_cases hzv : z = v
            · exact hwu (hu_uniq w (hzv ▸ hwz.symm)).symm
            · have hw_mem : w ∈ complFinset (T.closedNeighborSet v) := by
                rw [mem_complFinset, hclosed]; simp [hwv, hwu.symm]
              have hz_mem : z ∈ complFinset (T.closedNeighborSet v) := by
                rw [mem_complFinset, hclosed]; simp [hzv, hzu]
              have hadj₂ : T₂.Adj ⟨w, hw_mem⟩ ⟨z, hz_mem⟩ := hwz
              rw [hT₂_bot] at hadj₂; exact hadj₂
      exact ⟨u, SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hu_univ
        hT.isAcyclic.cliqueFree_three⟩

/-- Every connected graph `G` of order `n = Fintype.card V` satisfies
$\sigma_0(G) \le \sigma_0(S_n) = 2^{n - 1} + 1$. -/
theorem merrifieldSimmonsIndex_le_finStarGraph_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    G.merrifieldSimmonsIndex ≤ (finStarGraph (Fintype.card V)).merrifieldSimmonsIndex := by
  have : Nonempty V := hG.nonempty
  rw [merrifieldSimmonsIndex_finStarGraph Fintype.card_pos]
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (merrifieldSimmonsIndex_anti hTG).trans
    (merrifieldSimmonsIndex_tree_bound (Fintype.card V) T rfl hT).1

/-- Equality $\sigma_0(G) = 2^{|V| - 1} + 1$ for a connected graph `G` holds if and only if
`G = SimpleGraph.starGraph r` for some vertex `r : V`. -/
theorem merrifieldSimmonsIndex_eq_two_pow_add_one_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    G.merrifieldSimmonsIndex = 2 ^ (Fintype.card V - 1) + 1 ↔
      ∃ r : V, G = SimpleGraph.starGraph r := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    obtain ⟨hT_le, hT_eq_star⟩ := merrifieldSimmonsIndex_tree_bound (Fintype.card V) T rfl hT
    have hGT_eq : T = G := by
      by_contra hne
      have hstrict := merrifieldSimmonsIndex_strictAnti (lt_of_le_of_ne hTG hne); omega
    subst hGT_eq; exact hT_eq_star heq
  · rintro ⟨r, rfl⟩; exact merrifieldSimmonsIndex_starGraph r

/-- For a connected graph `G` of order `n = Fintype.card V`, $\sigma_0(G) = \sigma_0(S_n)$ holds if
and only if `G` is isomorphic to $S_n$. -/
theorem merrifieldSimmonsIndex_eq_finStarGraph_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    G.merrifieldSimmonsIndex = (finStarGraph (Fintype.card V)).merrifieldSimmonsIndex ↔
      Nonempty (G ≃g finStarGraph (Fintype.card V)) := by
  have : Nonempty V := hG.nonempty
  rw [merrifieldSimmonsIndex_finStarGraph Fintype.card_pos,
    merrifieldSimmonsIndex_eq_two_pow_add_one_iff_of_connected hG,
    nonempty_iso_finStarGraph_iff]

end ConnectedExtremalBounds

/-! ### 4. Disjoint Unions, Disjoint Copies, and Isolated-Vertex Invariance -/

section DisjointUnions

/-- Finite-tuple form $\sigma_0(\bigsqcup_{i=1}^r H_i) = \prod_{i=1}^r \sigma_0(H_i)$. -/
theorem merrifieldSimmonsIndex_sigmaGraph_fin {r : ℕ} {W : Fin r → Type*} [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.sigmaGraph H).merrifieldSimmonsIndex =
      ∏ i : Fin r, (H i).merrifieldSimmonsIndex := by
  induction r with
  | zero => simp [PaperLib.SimpleGraph.merrifieldSimmonsIndex_isEmpty]
  | succ m ih =>
    rw [(sigmaFinSuccIso H).merrifieldSimmonsIndex_eq,
      PaperLib.SimpleGraph.merrifieldSimmonsIndex_disjointSum, ih (fun j ↦ H j.succ),
      Fin.prod_univ_succ]

/-- Multiplicativity $\sigma_0(\bigsqcup_i H_i) = \prod_i \sigma_0(H_i)$ over any finite indexed
disjoint union of finite graphs. -/
theorem merrifieldSimmonsIndex_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.sigmaGraph H).merrifieldSimmonsIndex =
      ∏ i : ι, (H i).merrifieldSimmonsIndex := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hiso : SimpleGraph.sigmaGraph (fun i ↦ H (e i)) ≃g SimpleGraph.sigmaGraph H :=
    SimpleGraph.sigmaGraphCongrIso e fun _ ↦ SimpleGraph.Iso.refl
  rw [← hiso.merrifieldSimmonsIndex_eq, merrifieldSimmonsIndex_sigmaGraph_fin]
  exact Equiv.prod_comp e fun i ↦ (H i).merrifieldSimmonsIndex

/-- Connected-component factorization $\sigma_0(G) = \prod_C \sigma_0(C)$ on `C.toSimpleGraph`. -/
theorem merrifieldSimmonsIndex_eq_prod_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    G.merrifieldSimmonsIndex =
      ∏ C : G.ConnectedComponent, C.toSimpleGraph.merrifieldSimmonsIndex := by
  rw [G.connectedComponentSigmaIso.merrifieldSimmonsIndex_eq, merrifieldSimmonsIndex_sigmaGraph]

/-- Connected-component factorization $\sigma_0(G) = \prod_C \sigma_0(C)$ requiring only
`[Fintype V]`. -/
theorem merrifieldSimmonsIndex_eq_prod_connectedComponentsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.merrifieldSimmonsIndex =
      ∏ C ∈ connectedComponentsFinset G, (compGraph C).merrifieldSimmonsIndex := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let _ : ∀ C : G.ConnectedComponent, Fintype C := fun C ↦ Fintype.ofFinite C
  rw [merrifieldSimmonsIndex_eq_prod_connectedComponent G]
  refine Finset.prod_congr (by ext C; simp) fun C _ ↦ ?_
  exact (compGraphIso C).symm.merrifieldSimmonsIndex_eq

/-- Convolution identity $\sigma_1(G_1 \oplus_g G_2) = \sigma_1(G_1) \sigma_0(G_2) +
\sigma_1(G_2) \sigma_0(G_1)$ for the disjoint union of two finite graphs. -/
theorem nearlyIndepCount_one_sum {V W : Type*} [Fintype V] [Fintype W] (G₁ : SimpleGraph V)
    (G₂ : SimpleGraph W) :
    nearlyIndepCount (G₁ ⊕g G₂) 1 =
      nearlyIndepCount G₁ 1 * G₂.merrifieldSimmonsIndex +
        nearlyIndepCount G₂ 1 * G₁.merrifieldSimmonsIndex := by
  classical
  let induceSumIso : ∀ (I : Finset V) (J : Finset W),
      SimpleGraph.Iso ((G₁ ⊕g G₂).induce ((I.disjSum J : Finset (V ⊕ W)) : Set (V ⊕ W)))
        (G₁.induce (I : Set V) ⊕g G₂.induce (J : Set W)) := fun I J ↦
    { toEquiv :=
        { toFun := fun x ↦ match x with
            | ⟨Sum.inl u, hx⟩ => Sum.inl ⟨u, by simpa using hx⟩
            | ⟨Sum.inr w, hx⟩ => Sum.inr ⟨w, by simpa using hx⟩
          invFun := fun y ↦ match y with
            | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, by simpa using hu⟩
            | Sum.inr ⟨w, hw⟩ => ⟨Sum.inr w, by simpa using hw⟩
          left_inv := fun ⟨x, _⟩ ↦ by rcases x with u | w <;> rfl
          right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨u | w, _⟩ <;> rcases y with ⟨u' | w', _⟩ <;> simp }
  have hmem_disjSum : ∀ (I : Finset V) (J : Finset W),
      I.disjSum J ∈ nearlyIndepFinsets (G₁ ⊕g G₂) 1 ↔
        (I ∈ nearlyIndepFinsets G₁ 1 ∧ J ∈ G₂.indepFinsets) ∨
          (I ∈ G₁.indepFinsets ∧ J ∈ nearlyIndepFinsets G₂ 1) := by
    intro I J
    rw [mem_nearlyIndepFinsets, mem_nearlyIndepFinsets, mem_nearlyIndepFinsets,
      G₁.mem_indepFinsets, G₂.mem_indepFinsets, ← isNearlyIndepSet_zero_iff,
      ← isNearlyIndepSet_zero_iff]
    simp only [isNearlyIndepSet_def]
    have hencard :
        ((G₁ ⊕g G₂).induce ((I.disjSum J : Finset (V ⊕ W)) : Set (V ⊕ W))).edgeSet.encard =
          (G₁.induce (I : Set V)).edgeSet.encard + (G₂.induce (J : Set W)).edgeSet.encard := by
      have heq_card := ENat.card_congr ((SimpleGraph.Iso.mapEdgeSet (induceSumIso I J)).trans
        SimpleGraph.edgeSetSumEquiv)
      change ((G₁ ⊕g G₂).induce ((I.disjSum J : Finset (V ⊕ W)) : Set (V ⊕ W))).edgeSet.encard =
        ENat.card ((G₁.induce (I : Set V)).edgeSet ⊕ (G₂.induce (J : Set W)).edgeSet) at heq_card
      rw [heq_card]
      have : Finite (G₁.induce (I : Set V)).edgeSet := Subtype.finite
      have : Finite (G₂.induce (J : Set W)).edgeSet := Subtype.finite
      change ENat.card ((G₁.induce (I : Set V)).edgeSet ⊕ (G₂.induce (J : Set W)).edgeSet) =
        ENat.card (G₁.induce (I : Set V)).edgeSet + ENat.card (G₂.induce (J : Set W)).edgeSet
      simp only [ENat.card_eq_coe_natCard, Nat.card_sum, Nat.cast_add]
    rw [hencard, (Set.toFinite (G₁.induce (I : Set V)).edgeSet).encard_eq_coe,
      (Set.toFinite (G₂.induce (J : Set W)).edgeSet).encard_eq_coe]
    norm_cast; omega
  let emb : Finset V × Finset W ↪ Finset (V ⊕ W) :=
    ⟨fun p ↦ p.1.disjSum p.2, fun _ _ heq ↦ Prod.ext
      (Finset.ext fun x ↦ by simpa using Finset.ext_iff.mp heq (Sum.inl x))
      (Finset.ext fun x ↦ by simpa using Finset.ext_iff.mp heq (Sum.inr x))⟩
  let L₁ := (nearlyIndepFinsets G₁ 1 ×ˢ G₂.indepFinsets).map emb
  let L₂ := (G₁.indepFinsets ×ˢ nearlyIndepFinsets G₂ 1).map emb
  have hunion : nearlyIndepFinsets (G₁ ⊕g G₂) 1 = L₁ ∪ L₂ := by
    ext S; simp only [Finset.mem_union, L₁, L₂, Finset.mem_map, Finset.mem_product, emb]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · let I : Finset V := Finset.univ.filter fun u ↦ Sum.inl u ∈ S
      let J : Finset W := Finset.univ.filter fun w ↦ Sum.inr w ∈ S
      have hIJ : I.disjSum J = S := by ext x; rcases x with u | w <;> simp [I, J]
      rw [← hIJ] at hS
      rcases (hmem_disjSum I J).mp hS with h₁ | h₂ <;>
        [exact Or.inl ⟨(I, J), h₁, hIJ⟩; exact Or.inr ⟨(I, J), h₂, hIJ⟩]
    · rintro (⟨⟨I, J⟩, h₁, rfl⟩ | ⟨⟨I, J⟩, h₂, rfl⟩) <;>
        [exact (hmem_disjSum I J).mpr (Or.inl h₁); exact (hmem_disjSum I J).mpr (Or.inr h₂)]
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]; intro S hL₁ hL₂
    rcases Finset.mem_map.mp hL₁ with ⟨⟨I₁, J₁⟩, h₁, rfl⟩
    rcases Finset.mem_map.mp hL₂ with ⟨⟨I₂, J₂⟩, h₂, heq⟩
    rcases Prod.mk.inj (emb.injective heq) with ⟨rfl, rfl⟩
    have hI1 := (Finset.mem_product.mp h₁).1; have hI0 := (Finset.mem_product.mp h₂).1
    rw [mem_nearlyIndepFinsets, isNearlyIndepSet_def] at hI1
    rw [G₁.mem_indepFinsets, ← isNearlyIndepSet_zero_iff, isNearlyIndepSet_def] at hI0
    rw [hI0] at hI1; exact absurd hI1 (by simp)
  rw [nearlyIndepCount_def, hunion, Finset.card_union_of_disjoint hdisj]; dsimp only [L₁, L₂]
  rw [Finset.card_map, Finset.card_map, Finset.card_product, Finset.card_product,
    nearlyIndepCount_def, nearlyIndepCount_def, G₁.merrifieldSimmonsIndex_def,
    G₂.merrifieldSimmonsIndex_def, Nat.mul_comm G₁.indepFinsets.card]

private def boxProdSigmaIso {V : Type*} (t : ℕ) (G : SimpleGraph V) :
    ((⊥ : SimpleGraph (Fin t)) □ G) ≃g SimpleGraph.sigmaGraph (fun _ : Fin t ↦ G) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun y ↦ (y.1, y.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    simp only [Equiv.coe_fn_mk, SimpleGraph.sigmaGraph_adj_mk,
      PaperLib.SimpleGraph.bot_boxProd_adj]
    exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩,
      fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩⟩

/-- Closed form $\sigma_1(t G) = t \cdot \sigma_1(G) \cdot \sigma_0(G)^{t - 1}$ on disjoint copies
`(⊥ : SimpleGraph (Fin t)) □ G`. -/
theorem nearlyIndepCount_one_bot_boxProd {V : Type*} [Fintype V] (t : ℕ) (G : SimpleGraph V) :
    nearlyIndepCount ((⊥ : SimpleGraph (Fin t)) □ G) 1 =
      t * nearlyIndepCount G 1 * G.merrifieldSimmonsIndex ^ (t - 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    let iso : ((⊥ : SimpleGraph (Fin (m + 1))) □ G) ≃g G ⊕g ((⊥ : SimpleGraph (Fin m)) □ G) :=
      (boxProdSigmaIso (m + 1) G).trans ((sigmaFinSuccIso (fun _ : Fin (m + 1) ↦ G)).trans
        (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl (boxProdSigmaIso m G).symm))
    rw [nearlyIndepCount_congr iso 1, nearlyIndepCount_one_sum,
      PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot_boxProd, ih]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Additivity $Q(G_1 \oplus_g G_2) = Q(G_1) + Q(G_2)$ of the ratio $Q = \sigma_1 / \sigma_0$ over
vertex-disjoint graph unions. -/
theorem nearlyIndepRatio_sum {V W : Type*} [Fintype V] [Fintype W] (G₁ : SimpleGraph V)
    (G₂ : SimpleGraph W) :
    nearlyIndepRatio (G₁ ⊕g G₂) = nearlyIndepRatio G₁ + nearlyIndepRatio G₂ := by
  have h1 : (G₁.merrifieldSimmonsIndex : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp G₁.one_le_merrifieldSimmonsIndex)
  have h2 : (G₂.merrifieldSimmonsIndex : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp G₂.one_le_merrifieldSimmonsIndex)
  rw [nearlyIndepRatio_def, nearlyIndepRatio_def, nearlyIndepRatio_def,
    nearlyIndepCount_one_sum, PaperLib.SimpleGraph.merrifieldSimmonsIndex_disjointSum]
  push_cast; field_simp

@[simp]
theorem nearlyIndepRatio_sum_bot {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) :
    nearlyIndepRatio (G ⊕g (⊥ : SimpleGraph W)) = nearlyIndepRatio G := by
  rw [nearlyIndepRatio_sum, nearlyIndepRatio_bot, add_zero]

@[simp]
theorem nearlyIndepRatio_bot_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) :
    nearlyIndepRatio ((⊥ : SimpleGraph W) ⊕g G) = nearlyIndepRatio G := by
  rw [nearlyIndepRatio_sum, nearlyIndepRatio_bot, zero_add]

/-- Finite-tuple form $Q(\bigsqcup_{i=1}^r H_i) = \sum_{i=1}^r Q(H_i)$. -/
theorem nearlyIndepRatio_sigmaGraph_fin {r : ℕ} {W : Fin r → Type*} [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    nearlyIndepRatio (SimpleGraph.sigmaGraph H) = ∑ i : Fin r, nearlyIndepRatio (H i) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [nearlyIndepRatio_congr (sigmaFinSuccIso H), nearlyIndepRatio_sum,
      ih (fun j ↦ H j.succ), Fin.sum_univ_succ]

/-- Additivity $Q(\bigsqcup_i H_i) = \sum_i Q(H_i)$ over any finite indexed disjoint union of
finite graphs. -/
theorem nearlyIndepRatio_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    nearlyIndepRatio (SimpleGraph.sigmaGraph H) = ∑ i : ι, nearlyIndepRatio (H i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hiso : SimpleGraph.sigmaGraph (fun i ↦ H (e i)) ≃g SimpleGraph.sigmaGraph H :=
    SimpleGraph.sigmaGraphCongrIso e fun _ ↦ SimpleGraph.Iso.refl
  rw [← nearlyIndepRatio_congr hiso, nearlyIndepRatio_sigmaGraph_fin]
  exact Equiv.sum_comp e fun i ↦ nearlyIndepRatio (H i)

/-- Connected-component additivity $Q(G) = \sum_C Q(C)$ on `C.toSimpleGraph`. -/
theorem nearlyIndepRatio_eq_sum_connectedComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    nearlyIndepRatio G = ∑ C : G.ConnectedComponent, nearlyIndepRatio C.toSimpleGraph := by
  rw [nearlyIndepRatio_congr G.connectedComponentSigmaIso, nearlyIndepRatio_sigmaGraph]

/-- Connected-component additivity $Q(G) = \sum_C Q(C)$ requiring only `[Fintype V]`. -/
theorem nearlyIndepRatio_eq_sum_connectedComponentsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    nearlyIndepRatio G = ∑ C ∈ connectedComponentsFinset G, nearlyIndepRatio (compGraph C) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let _ : ∀ C : G.ConnectedComponent, Fintype C := fun C ↦ Fintype.ofFinite C
  rw [nearlyIndepRatio_eq_sum_connectedComponent G]
  refine Finset.sum_congr (by ext C; simp) fun C _ ↦ ?_
  exact nearlyIndepRatio_congr (compGraphIso C).symm

/-- Linear scaling $Q(t G) = t \cdot Q(G)$ on disjoint copies `(⊥ : SimpleGraph (Fin t)) □ G`. -/
theorem nearlyIndepRatio_bot_boxProd {V : Type*} [Fintype V] (t : ℕ) (G : SimpleGraph V) :
    nearlyIndepRatio ((⊥ : SimpleGraph (Fin t)) □ G) = (t : ℝ) * nearlyIndepRatio G := by
  rw [nearlyIndepRatio_congr (boxProdSigmaIso t G), nearlyIndepRatio_sigmaGraph, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private noncomputable def isolatedIsoSumBot {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V}
    (hw : ∀ u, ¬ G.Adj w u) :
    G ≃g deleteVerts G {w} ⊕g (⊥ : SimpleGraph Unit) := by
  classical
  exact
    { toEquiv :=
        { toFun := fun x ↦ if hx : x = w then Sum.inr ()
            else Sum.inl ⟨x, mem_complFinset.mpr (by simpa using hx)⟩
          invFun := fun y ↦ match y with | Sum.inl x => x.1 | Sum.inr () => w
          left_inv := fun x ↦ by by_cases hx : x = w <;> simp [hx]
          right_inv := fun y ↦ by
            rcases y with ⟨x, hx⟩ | ⟨⟩
            · have hxw : x ≠ w := by simpa using mem_complFinset.mp hx
              simp [hxw]
            · simp }
      map_rel_iff' := fun {x y} ↦ by
        dsimp only [Equiv.coe_fn_mk]; by_cases hx : x = w <;> by_cases hy : y = w
        · subst hx hy; simp
        · subst hx; simp [hy, hw y]
        · subst hy; simp only [hx, ↓reduceDIte, SimpleGraph.sum_adj]
          exact ⟨False.elim, fun h : G.Adj x y ↦ hw x h.symm⟩
        · simp [hx, hy] }

/-- Deleting an isolated vertex halves $\sigma_0$: $\sigma_0(G) = 2 \sigma_0(G - w)$. -/
theorem merrifieldSimmonsIndex_of_isIsolated {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V}
    (hw : ∀ u, ¬ G.Adj w u) :
    G.merrifieldSimmonsIndex = 2 * (deleteVerts G {w}).merrifieldSimmonsIndex := by
  rw [(isolatedIsoSumBot hw).merrifieldSimmonsIndex_eq,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_disjointSum,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot, Fintype.card_unit, pow_one, mul_comm]

/-- Deleting an isolated vertex halves $\sigma_1$: $\sigma_1(G) = 2 \sigma_1(G - w)$. -/
theorem nearlyIndepCount_one_of_isIsolated {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V}
    (hw : ∀ u, ¬ G.Adj w u) :
    nearlyIndepCount G 1 = 2 * nearlyIndepCount (deleteVerts G {w}) 1 := by
  rw [nearlyIndepCount_congr (isolatedIsoSumBot hw) 1, nearlyIndepCount_one_sum,
    nearlyIndepCount_one_bot, zero_mul, add_zero,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot, Fintype.card_unit, pow_one, mul_comm]

/-- Isolated vertices do not affect $Q$: if `w` is isolated in `G`, then $Q(G - w) = Q(G)$. -/
theorem nearlyIndepRatio_deleteVerts_of_isIsolated {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V} (hw : ∀ u, ¬ G.Adj w u) :
    nearlyIndepRatio (deleteVerts G {w}) = nearlyIndepRatio G := by
  rw [nearlyIndepRatio_congr (isolatedIsoSumBot hw), nearlyIndepRatio_sum_bot]

/-- Isolated-vertex invariance of $Q$ stated on `G.induce {w}ᶜ`. -/
theorem nearlyIndepRatio_induce_compl_singleton_of_isIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V} [Fintype ↑({w}ᶜ : Set V)] (hw : ∀ u, ¬ G.Adj w u) :
    nearlyIndepRatio (G.induce ({w}ᶜ : Set V)) = nearlyIndepRatio G := by
  rw [← nearlyIndepRatio_congr (deleteVertsIsoInduceCompl G {w}),
    nearlyIndepRatio_deleteVerts_of_isIsolated hw]

end DisjointUnions

end Papers.arxiv_2604_11813
