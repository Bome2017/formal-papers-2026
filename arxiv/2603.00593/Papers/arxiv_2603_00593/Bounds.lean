module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.CompactPoset
public import Papers.arxiv_2603_00593.Basic

import PaperLib.Order.UpperLower.Dilworth

/-!
# General Lower and Upper Bounds on `fp(G)`

Formalizes Section 4 of András London,
*Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`), strictly inside
`namespace Papers.arxiv_2603_00593` and strictly under standard Lean axioms.

## Main declarations

- **Section 4.1 (`lem:lower`)**: `isInducedMatching_subsingleton_inter_of_isChainGraph`,
  `inducedMatchingNumber_le_ferrersPartitionNum`.
- **Section 4.2 (`thm:upper`)**: `NeighborhoodPoset`, `neighborhoodWidth`,
  `neighborhoodWidth_eq_vertexAntichainWidth`, `neighborhoodWidth_pos`,
  `neighborhoodWidth_le_ncard`, `ferrersPartitionNum_le_neighborhoodWidth`,
  `ferrersPartitionNum_le_min_neighborhoodWidth`.
- **Non-vacuity witness**: `nonvacuity_bounds_doubleStar_one_one`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex`:
  Section 4.1 (`lem:lower`) and Section 4.2 (`thm:upper`).

## Formalization notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

/-! ### 1. Induced-Matching Lower Bound (`lem:lower`) -/

section LowerBound

variable {V : Type*}

/-- Any induced matching `M` of `G` meets each chain subgraph `H ≤ G` in at most one edge. -/
theorem isInducedMatching_subsingleton_inter_of_isChainGraph {G H : SimpleGraph V}
    (hle : H ≤ G) (hH : H.IsChainGraph) {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) :
    (M ∩ H.edgeSet).Subsingleton := by
  intro e₁ he₁ e₂ he₂
  by_contra hne
  have h12 : H.IsInducedMatching ({e₁, e₂} : Set (Sym2 V)) := by
    rw [isInducedMatching_iff]
    refine ⟨fun e he ↦ ?_, fun a ha b hb hab u hu v hv ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp he with rfl | he
      · exact he₁.2
      · rw [Set.mem_singleton_iff.mp he]; exact he₂.2
    · have haM : a ∈ M := by
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact he₁.1
        · rw [Set.mem_singleton_iff.mp ha]; exact he₂.1
      have hbM : b ∈ M := by
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact he₁.1
        · rw [Set.mem_singleton_iff.mp hb]; exact he₂.1
      exact ⟨fun heq ↦ hM.not_mem_of_ne haM hbM hab hu (heq ▸ hv),
        fun hadj ↦ hM.not_adj haM hbM hab hu hv (hle hadj)⟩
  exact hH.isEmpty_twoK2Graph_embedding.false
    (exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding.mp
      ⟨e₁, e₂, hne, h12⟩).some

/-- Induced-matching lower bound: for every finite graph `G` (in particular every finite
bipartite graph), `G.inducedMatchingNumber ≤ ferrersPartitionNum G`. -/
theorem inducedMatchingNumber_le_ferrersPartitionNum [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingNumber ≤ ferrersPartitionNum G := by
  classical
  obtain ⟨M, hM, hMcard⟩ := exists_finset_isInducedMatching_card_eq_inducedMatchingNumber G
  obtain ⟨_, H, hle, hchain, -, hsup⟩ := hasFerrersPartition_ferrersPartitionNum G
  have hex : ∀ e : M, ∃ i : Fin (ferrersPartitionNum G), e.1 ∈ (H i).edgeSet := by
    rintro ⟨e, he⟩
    have heG : e ∈ G.edgeSet := hM.subset_edgeSet he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (⨆ i, H i).Adj u v := by rw [← mem_edgeSet, hsup]; exact heG
      exact iSup_adj.mp huv
  let pick : M → Fin (ferrersPartitionNum G) := fun e ↦ (hex e).choose
  have hinj : Function.Injective pick := by
    intro e₁ e₂ heq
    have hsub := isInducedMatching_subsingleton_inter_of_isChainGraph
      (hle (pick e₁)) (hchain (pick e₁)) hM
    have h1 : e₁.1 ∈ (M : Set (Sym2 V)) ∩ (H (pick e₁)).edgeSet :=
      ⟨e₁.2, (hex e₁).choose_spec⟩
    have h2 : e₂.1 ∈ (M : Set (Sym2 V)) ∩ (H (pick e₁)).edgeSet :=
      ⟨e₂.2, heq ▸ (hex e₂).choose_spec⟩
    exact Subtype.ext (hsub h1 h2)
  rw [← hMcard]
  simpa using Fintype.card_le_of_injective pick hinj

end LowerBound

/-! ### 2. Neighborhood-Inclusion Poset and Dilworth Upper Bound (`thm:upper`) -/

section NeighborhoodPoset

variable {V : Type*}

/-- The neighborhood-inclusion poset `𝒩_S = {N_G(u) : u ∈ S}` partially ordered by subset
inclusion (`⊆`). -/
def NeighborhoodPoset (G : SimpleGraph V) (S : Set V) : Type _ :=
  {A : Set V // ∃ u ∈ S, A = G.neighborSet u}

lemma neighborhoodPoset_def (G : SimpleGraph V) (S : Set V) :
    NeighborhoodPoset G S = {A : Set V // ∃ u ∈ S, A = G.neighborSet u} := rfl

noncomputable instance instPartialOrderNeighborhoodPoset (G : SimpleGraph V) (S : Set V) :
    PartialOrder (NeighborhoodPoset G S) :=
  Subtype.partialOrder _

@[simp, grind =]
lemma neighborhoodPoset_le_iff {G : SimpleGraph V} {S : Set V}
    {x y : NeighborhoodPoset G S} : x ≤ y ↔ x.1 ⊆ y.1 := Iff.rfl

/-- Canonical projection sending `u ∈ S` to its neighborhood `N_G(u)` in `NeighborhoodPoset G S`.
-/
def neighborhoodPosetMk (G : SimpleGraph V) {S : Set V} {u : V} (hu : u ∈ S) :
    NeighborhoodPoset G S :=
  ⟨G.neighborSet u, u, hu, rfl⟩

@[simp, grind =]
lemma coe_neighborhoodPosetMk (G : SimpleGraph V) {S : Set V} {u : V} (hu : u ∈ S) :
    (neighborhoodPosetMk G hu).1 = G.neighborSet u := rfl

noncomputable instance instFiniteNeighborhoodPoset [Finite V] (G : SimpleGraph V) (S : Set V) :
    Finite (NeighborhoodPoset G S) :=
  Finite.of_surjective (fun u : S ↦ neighborhoodPosetMk G u.2) fun ⟨_, u, hu, rfl⟩ ↦
    ⟨⟨u, hu⟩, rfl⟩

noncomputable instance instFintypeNeighborhoodPoset [Finite V] (G : SimpleGraph V) (S : Set V) :
    Fintype (NeighborhoodPoset G S) :=
  Fintype.ofFinite _

/-- The Dilworth antichain width `width(𝒫_S)` of `NeighborhoodPoset G S`. -/
noncomputable def neighborhoodWidth [Finite V] (G : SimpleGraph V) (S : Set V) : ℕ :=
  Order.antichainWidth (NeighborhoodPoset G S)

lemma neighborhoodWidth_def [Finite V] (G : SimpleGraph V) (S : Set V) :
    neighborhoodWidth G S = Order.antichainWidth (NeighborhoodPoset G S) := rfl

/-- When `S` is nonempty, `neighborhoodWidth G S` is positive. -/
theorem neighborhoodWidth_pos [Finite V] (G : SimpleGraph V) {S : Set V} (hS : S.Nonempty) :
    0 < neighborhoodWidth G S := by
  obtain ⟨u, hu⟩ := hS
  have : Nonempty (NeighborhoodPoset G S) := ⟨neighborhoodPosetMk G hu⟩
  exact Order.antichainWidth_pos_of_nonempty (NeighborhoodPoset G S)

/-- `neighborhoodWidth G S` is bounded above by `S.ncard`. -/
theorem neighborhoodWidth_le_ncard [Finite V] (G : SimpleGraph V) (S : Set V) :
    neighborhoodWidth G S ≤ S.ncard := by
  let _ : Fintype S := Fintype.ofFinite S
  let f : S → NeighborhoodPoset G S := fun u ↦ neighborhoodPosetMk G u.2
  have hsurj : Function.Surjective f := by
    rintro ⟨A, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hcard : Fintype.card (NeighborhoodPoset G S) ≤ Fintype.card S :=
    Fintype.card_le_of_surjective f hsurj
  have hS : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact (Order.antichainWidth_le_card (NeighborhoodPoset G S)).trans (hcard.trans_eq hS)

/-- Multiplicities do not affect width: `neighborhoodWidth G S` equals the maximum cardinality of a
vertex antichain `A ⊆ S` under `u ⪯ v ↔ G.neighborSet u ⊆ G.neighborSet v`. -/
theorem neighborhoodWidth_eq_vertexAntichainWidth [Finite V] (G : SimpleGraph V) (S : Set V) :
    neighborhoodWidth G S =
      sSup {m : ℕ | ∃ A : Finset V, (A : Set V) ⊆ S ∧
        IsAntichain (fun u v ↦ G.neighborSet u ⊆ G.neighborSet v) (A : Set V) ∧ A.card = m} := by
  classical
  let T : Set ℕ := {m : ℕ | ∃ A : Finset V, (A : Set V) ⊆ S ∧
    IsAntichain (fun u v ↦ G.neighborSet u ⊆ G.neighborSet v) (A : Set V) ∧ A.card = m}
  have hTne : T.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hTbdd' : BddAbove T := by
    have : Fintype V := Fintype.ofFinite V
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨A, _, _, rfl⟩
    exact A.card_le_univ
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hBanti, hBcard⟩ :=
      Order.exists_isAntichain_card_eq_antichainWidth (NeighborhoodPoset G S)
    let pick : NeighborhoodPoset G S → V := fun x ↦ x.2.choose
    have hpick_mem (x : NeighborhoodPoset G S) : pick x ∈ S := x.2.choose_spec.1
    have hpick_eq (x : NeighborhoodPoset G S) : G.neighborSet (pick x) = x.1 :=
      x.2.choose_spec.2.symm
    let A : Finset V := B.image pick
    have hinj : Set.InjOn pick (B : Set (NeighborhoodPoset G S)) := by
      intro x _ y _ heq
      apply Subtype.ext
      rw [← hpick_eq x, ← hpick_eq y, heq]
    have hAsub : (A : Set V) ⊆ S := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      exact hpick_mem x
    have hAanti : IsAntichain (fun u v ↦ G.neighborSet u ⊆ G.neighborSet v) (A : Set V) := by
      intro u hu v hv huv hsub
      obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h ↦ huv (h ▸ rfl)
      rw [hpick_eq x, hpick_eq y] at hsub
      exact hBanti hxB hyB hxy hsub
    have hAcard : A.card = neighborhoodWidth G S := by
      rw [Finset.card_image_of_injOn hinj, hBcard]
      rfl
    exact le_csSup hTbdd' ⟨A, hAsub, hAanti, hAcard⟩
  · refine csSup_le hTne ?_
    rintro _ ⟨A, hAS, hAanti, rfl⟩
    let B : Finset (NeighborhoodPoset G S) :=
      A.attach.image fun u ↦ neighborhoodPosetMk G (hAS u.2)
    have hBanti : IsAntichain (· ≤ ·) (B : Set (NeighborhoodPoset G S)) := by
      intro x hx y hy hxy hle
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have huv : u ≠ v := fun h ↦ hxy (by subst h; rfl)
      exact hAanti hu hv huv hle
    have hinj : Function.Injective (fun u : A ↦ neighborhoodPosetMk G (hAS u.2)) := by
      intro ⟨u, hu⟩ ⟨v, hv⟩ heq
      by_contra hne
      have huv : u ≠ v := fun h ↦ hne (Subtype.ext h)
      have hsub : G.neighborSet u ⊆ G.neighborSet v := by
        have := congrArg Subtype.val heq
        exact this.subset
      exact hAanti hu hv huv hsub
    have hBcard : B.card = A.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [← hBcard]
    exact Order.card_le_antichainWidth hBanti

/-- A finite vertex antichain in `S` under neighborhood inclusion gives a lower bound on
`neighborhoodWidth G S`. -/
theorem card_le_neighborhoodWidth [Finite V] {G : SimpleGraph V} {S : Set V}
    {A : Finset V} (hAS : (A : Set V) ⊆ S)
    (hanti : IsAntichain (fun u v ↦ G.neighborSet u ⊆ G.neighborSet v) (A : Set V)) :
    A.card ≤ neighborhoodWidth G S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [neighborhoodWidth_eq_vertexAntichainWidth]
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨A, hAS, hanti, rfl⟩
  rintro _ ⟨B, _, _, rfl⟩
  exact B.card_le_univ

/-- One-sided neighborhood-poset Dilworth upper bound: on a finite bipartite graph `(U, W)` with
`U ∪ W = Set.univ` and `U.Nonempty`, `ferrersPartitionNum G ≤ neighborhoodWidth G U`. -/
theorem ferrersPartitionNum_le_neighborhoodWidth [Finite V] {G : SimpleGraph V}
    {U W : Set V} (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ)
    (hU : U.Nonempty) :
    ferrersPartitionNum G ≤ neighborhoodWidth G U := by
  classical
  obtain ⟨𝒞, hcard, hpart⟩ :=
    Order.exists_chain_partition_card_eq_antichainWidth (NeighborhoodPoset G U)
  have hw : 1 ≤ 𝒞.card := by
    rw [hcard]
    exact neighborhoodWidth_pos G hU
  let eC : Fin 𝒞.card ≃ 𝒞 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒞)).symm
  let H : Fin 𝒞.card → SimpleGraph V := fun i ↦
    { Adj := fun x y ↦ G.Adj x y ∧
        ((∃ hx : x ∈ U, neighborhoodPosetMk G hx ∈ (eC i).1) ∨
         (∃ hy : y ∈ U, neighborhoodPosetMk G hy ∈ (eC i).1))
      symm := ⟨fun _ _ ⟨hadj, hxy⟩ ↦ ⟨hadj.symm, hxy.symm⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  have hle : ∀ i, H i ≤ G := fun _ _ _ h ↦ h.1
  have hchain : ∀ i, (H i).IsChainGraph := by
    intro i
    have hbip_i : (H i).IsBipartiteWith U W :=
      ⟨hbip.disjoint, fun _ _ hxy ↦ hbip.mem_of_adj (hle i hxy)⟩
    rw [isChainGraph_iff_nested_left_of_isBipartiteWith hbip_i huniv]
    intro u₁ hu₁ u₂ hu₂
    by_cases h1 : neighborhoodPosetMk G hu₁ ∈ (eC i).1
    · by_cases h2 : neighborhoodPosetMk G hu₂ ∈ (eC i).1
      · have hch := (hpart.1 (eC i) (eC i).2).2
        have hrel : (neighborhoodPosetMk G hu₁).1 ⊆ (neighborhoodPosetMk G hu₂).1 ∨
            (neighborhoodPosetMk G hu₂).1 ⊆ (neighborhoodPosetMk G hu₁).1 := by
          by_cases heq : neighborhoodPosetMk G hu₁ = neighborhoodPosetMk G hu₂
          · left; exact (congrArg Subtype.val heq).subset
          · exact hch h1 h2 heq
        rcases hrel with hsub | hsub
        · left
          intro w hw
          rcases hw with ⟨hadj, ⟨_, hw1⟩ | ⟨hwU, _⟩⟩
          · exact ⟨hsub hadj, Or.inl ⟨hu₂, h2⟩⟩
          · exact absurd (hbip.mem_of_mem_adj hu₁ hadj) (Set.disjoint_left.mp hbip.disjoint hwU)
        · right
          intro w hw
          rcases hw with ⟨hadj, ⟨_, hw2⟩ | ⟨hwU, _⟩⟩
          · exact ⟨hsub hadj, Or.inl ⟨hu₁, h1⟩⟩
          · exact absurd (hbip.mem_of_mem_adj hu₂ hadj) (Set.disjoint_left.mp hbip.disjoint hwU)
      · right
        intro w hw
        rcases hw with ⟨hadj, ⟨_, h2'⟩ | ⟨hwU, _⟩⟩
        · exact absurd h2' h2
        · exact absurd (hbip.mem_of_mem_adj hu₂ hadj) (Set.disjoint_left.mp hbip.disjoint hwU)
    · left
      intro w hw
      rcases hw with ⟨hadj, ⟨_, h1'⟩ | ⟨hwU, _⟩⟩
      · exact absurd h1' h1
      · exact absurd (hbip.mem_of_mem_adj hu₁ hadj) (Set.disjoint_left.mp hbip.disjoint hwU)
  have hdisj : Pairwise fun i j ↦ ∀ u v, ¬ ((H i).Adj u v ∧ (H j).Adj u v) := by
    intro i j hij u v ⟨⟨hadj, hi⟩, ⟨_, hj⟩⟩
    have hneC : (eC i).1 ≠ (eC j).1 := fun h ↦ hij (eC.injective (Subtype.ext h))
    have hdisjC := Finset.disjoint_left.mp (hpart.2.1 (eC i).2 (eC j).2 hneC)
    rcases hbip.mem_of_adj hadj with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
    · have hvNotU : v ∉ U := Set.disjoint_right.mp hbip.disjoint hvW
      rcases hi with ⟨_, hi'⟩ | ⟨hvU, _⟩
      · rcases hj with ⟨_, hj'⟩ | ⟨hvU, _⟩
        · have hi'' : neighborhoodPosetMk G huU ∈ (eC i).1 := by convert hi'
          have hj'' : neighborhoodPosetMk G huU ∈ (eC j).1 := by convert hj'
          exact hdisjC hi'' hj''
        · exact hvNotU hvU
      · exact hvNotU hvU
    · have huNotU : u ∉ U := Set.disjoint_right.mp hbip.disjoint huW
      rcases hi with ⟨huU, _⟩ | ⟨_, hi'⟩
      · exact huNotU huU
      · rcases hj with ⟨huU, _⟩ | ⟨_, hj'⟩
        · exact huNotU huU
        · have hi'' : neighborhoodPosetMk G hvU ∈ (eC i).1 := by convert hi'
          have hj'' : neighborhoodPosetMk G hvU ∈ (eC j).1 := by convert hj'
          exact hdisjC hi'' hj''
  have hcov : ∀ u v, G.Adj u v → ∃ i, (H i).Adj u v := by
    intro u v huv
    rcases hbip.mem_of_adj huv with ⟨huU, _⟩ | ⟨_, hvU⟩
    · obtain ⟨C, hC, hmem⟩ := hpart.2.2 (neighborhoodPosetMk G huU)
      exact ⟨eC.symm ⟨C, hC⟩, huv, Or.inl ⟨huU, by simpa [eC] using hmem⟩⟩
    · obtain ⟨C, hC, hmem⟩ := hpart.2.2 (neighborhoodPosetMk G hvU)
      exact ⟨eC.symm ⟨C, hC⟩, huv, Or.inr ⟨hvU, by simpa [eC] using hmem⟩⟩
  rw [neighborhoodWidth_def, ← hcard]
  exact ferrersPartitionNum_le_iff.mpr
    (hasFerrersPartition_of_edgePartition hw H hle hchain hdisj hcov)

/-- Two-sided neighborhood-poset Dilworth upper bound: for every finite bipartite graph
`G = (U, W)` with nonempty color classes `U` and `W` covering `Set.univ`,
`ferrersPartitionNum G ≤ min (neighborhoodWidth G U) (neighborhoodWidth G W)`. -/
theorem ferrersPartitionNum_le_min_neighborhoodWidth [Finite V] {G : SimpleGraph V}
    {U W : Set V} (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ)
    (hU : U.Nonempty) (hW : W.Nonempty) :
    ferrersPartitionNum G ≤ min (neighborhoodWidth G U) (neighborhoodWidth G W) :=
  le_min
    (ferrersPartitionNum_le_neighborhoodWidth hbip huniv hU)
    (ferrersPartitionNum_le_neighborhoodWidth hbip.symm (Set.union_comm U W ▸ huniv) hW)

end NeighborhoodPoset

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness for Section 4 bounds on `doubleStar 1 1` (the 4-vertex path `P₄`):
with bipartition `U = {Sum.inl (some 0), Sum.inr none}` and `W = {Sum.inl none, Sum.inr (some 0)}`,
all hypotheses of `ferrersPartitionNum_le_min_neighborhoodWidth` hold together with
`ν_ind(P₄) = fp(P₄) = 1` and the Dilworth upper bound. -/
theorem nonvacuity_bounds_doubleStar_one_one :
    let U : Set (Option (Fin 1) ⊕ Option (Fin 1)) := {Sum.inl (some 0), Sum.inr none}
    let W : Set (Option (Fin 1) ⊕ Option (Fin 1)) := {Sum.inl none, Sum.inr (some 0)}
    (doubleStar 1 1).IsBipartiteWith U W ∧
      U ∪ W = Set.univ ∧
      U.Nonempty ∧
      W.Nonempty ∧
      (doubleStar 1 1).inducedMatchingNumber = 1 ∧
      ferrersPartitionNum (doubleStar 1 1) = 1 ∧
      ferrersPartitionNum (doubleStar 1 1) ≤
        min (neighborhoodWidth (doubleStar 1 1) U) (neighborhoodWidth (doubleStar 1 1) W) := by
  dsimp only
  let U : Set (Option (Fin 1) ⊕ Option (Fin 1)) := {Sum.inl (some 0), Sum.inr none}
  let W : Set (Option (Fin 1) ⊕ Option (Fin 1)) := {Sum.inl none, Sum.inr (some 0)}
  have hbip : (doubleStar 1 1).IsBipartiteWith U W := by
    refine ⟨Set.disjoint_left.mpr fun x hxU hxW ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · rcases x with (_ | i) | (_ | j)
      · simp [U] at hxU
      · obtain rfl := Subsingleton.elim i 0
        simp [W] at hxW
      · simp [W] at hxW
      · obtain rfl := Subsingleton.elim j 0
        simp [U] at hxU
    · rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j')
      · simp at hxy
      · obtain rfl := Subsingleton.elim i' 0
        exact Or.inr ⟨by simp [W], by simp [U]⟩
      · exact Or.inr ⟨by simp [W], by simp [U]⟩
      · simp at hxy
      · obtain rfl := Subsingleton.elim i 0
        exact Or.inl ⟨by simp [U], by simp [W]⟩
      · simp at hxy
      · simp at hxy
      · simp at hxy
      · exact Or.inl ⟨by simp [U], by simp [W]⟩
      · simp at hxy
      · simp at hxy
      · obtain rfl := Subsingleton.elim j' 0
        exact Or.inl ⟨by simp [U], by simp [W]⟩
      · simp at hxy
      · simp at hxy
      · obtain rfl := Subsingleton.elim j 0
        exact Or.inr ⟨by simp [W], by simp [U]⟩
      · simp at hxy
  have huniv : U ∪ W = Set.univ := by
    ext x
    rcases x with (_ | i) | (_ | j)
    · simp [W]
    · obtain rfl := Subsingleton.elim i 0
      simp [U]
    · simp [U]
    · obtain rfl := Subsingleton.elim j 0
      simp [W]
  have hU : U.Nonempty := ⟨.inr none, by simp [U]⟩
  have hW : W.Nonempty := ⟨.inl none, by simp [W]⟩
  exact ⟨hbip, huniv, hU, hW,
    nonvacuity_doubleStar_one_one.2.2,
    nonvacuity_doubleStar_one_one.2.1,
    ferrersPartitionNum_le_min_neighborhoodWidth hbip huniv hU hW⟩

end NonVacuity

end Papers.arxiv_2603_00593
