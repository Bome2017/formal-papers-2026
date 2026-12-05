module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abel Cabrera-Martínez, José Luis
López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, "Independent domination in
central graphs", arXiv:2609.16357 (v1), https://arxiv.org/abs/2609.16357v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Nat.Choose.Cast

/-!
# Central Graphs, Exact-Neighborhood Indicators, and Double Stars

Foundational definitions and structural lemmas for the formalization of Abel Cabrera-Martínez,
José Luis López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, *Independent domination
in central graphs* (`arXiv:2609.16357v1`).

Given a simple graph $G = (V, E)$, its **central graph** $\mathtt{C}(G)$
(`SimpleGraph.centralGraph`) has vertex set $V \sqcup E$, obtained by subdividing each edge of $G$
once and joining all pairs of non-adjacent vertices of $G$. Alongside $\mathtt{C}(G)$ and its
degree, size, connectivity, and clique-number formulas, this module introduces:
* the **exact-neighborhood set** $P_G(X) = \{v \in V \setminus X : N_G(v) = X\}$
  (`SimpleGraph.privateNeighborSet`) and its $\{0, 1\}$-valued nonemptiness indicator
  $\delta(P_G(X))$ (`SimpleGraph.privateNeighborIndicator`), together with vanishing criteria on
  maximum cliques, edges of triangle-free graphs, cones $K_1 + G$ (`SimpleGraph.coneGraph`), and
  independent sets lifted into $\mathtt{C}(G)$;
* vertex-deletion edge-counting identities on cliques (`IsClique.ncard_edgeSet_induce_compl_real`);
* the auxiliary quadratic function $f_a(x) = \frac{x^2 - x(2a - 1)}{2}$
  (`SimpleGraph.cliqueEdgeQuad`) and its symmetry and monotonicity properties;
* the **double star** predicate `SimpleGraph.IsDoubleStar` (trees of diameter $3$) and its
  characterization via adjacent center vertices.

## Main declarations

* **Central graph**: `SimpleGraph.centralGraph`, `SimpleGraph.Iso.centralGraph`,
  `SimpleGraph.card_centralGraph_verts`, `SimpleGraph.natCard_centralGraph_verts`,
  `SimpleGraph.ncard_neighborSet_centralGraph_inl`, `SimpleGraph.degree_centralGraph_inl`,
  `SimpleGraph.ncard_neighborSet_centralGraph_inr`, `SimpleGraph.degree_centralGraph_inr`,
  `SimpleGraph.maxDegree_centralGraph`, `SimpleGraph.ncard_edgeSet_centralGraph`,
  `SimpleGraph.card_edgeFinset_centralGraph`, `SimpleGraph.ncard_edgeSet_centralGraph_real`,
  `SimpleGraph.Connected.centralGraph`, `SimpleGraph.centralGraph_ne_top`.
* **Clique number of central graphs**: `SimpleGraph.IsIndepSet.isClique_centralGraph_image_inl`,
  `SimpleGraph.cliqueNum_centralGraph`.
* **Exact-neighborhood set and indicator**: `SimpleGraph.privateNeighborSet`,
  `SimpleGraph.privateNeighborIndicator`, `SimpleGraph.Iso.image_privateNeighborSet`,
  `SimpleGraph.Iso.privateNeighborIndicator_image`,
  `SimpleGraph.privateNeighborIndicator_eq_zero_of_isNClique_cliqueNum`,
  `SimpleGraph.CliqueFree.privateNeighborIndicator_pair_eq_zero`,
  `SimpleGraph.privateNeighborIndicator_coneGraph_insert_none`,
  `SimpleGraph.privateNeighborIndicator_centralGraph_image_inl_eq_zero`.
* **Clique edge-deletion identities & quadratic helper**:
  `SimpleGraph.IsClique.ncard_edgeSet_induce_compl_add_sum_degree`,
  `SimpleGraph.IsClique.ncard_edgeSet_induce_compl_real`, `SimpleGraph.cliqueEdgeQuad`,
  `SimpleGraph.cliqueEdgeQuad_self_eq_sub_one`, `SimpleGraph.strictAntiOn_cliqueEdgeQuad`,
  `SimpleGraph.cliqueEdgeQuad_natCast_le_of_le`.
* **Double stars**: `SimpleGraph.IsDoubleStar`, `SimpleGraph.Iso.isDoubleStar_iff`,
  `SimpleGraph.isDoubleStar_doubleStar`, `SimpleGraph.isDoubleStar_iff_exists_adj_centers`.

## Source correspondence

Anchored to `IndDomCentral_Article_.tex`:
* Section 1 & Section 1.1: `SimpleGraph.centralGraph`, `SimpleGraph.privateNeighborSet`,
  `SimpleGraph.privateNeighborIndicator`, `SimpleGraph.IsDoubleStar`.
* `\label{lem-f}`, `\label{lem-f1}`, `\label{lem-f2}`: `SimpleGraph.cliqueEdgeQuad`,
  `SimpleGraph.cliqueEdgeQuad_self_eq_sub_one`, `SimpleGraph.strictAntiOn_cliqueEdgeQuad`,
  `SimpleGraph.cliqueEdgeQuad_natCast_le_of_le`.
* `\label{eq-33-upper}`, `\label{eq-33}`, `\label{eq-C2-A2}`:
  `SimpleGraph.IsClique.ncard_edgeSet_induce_compl_add_sum_degree`,
  `SimpleGraph.IsClique.ncard_edgeSet_induce_compl_real`.
* `\label{prop-clique}`: `SimpleGraph.IsIndepSet.isClique_centralGraph_image_inl`,
  `SimpleGraph.cliqueNum_centralGraph`.
* `\label{eq-C2-A1}`: `SimpleGraph.ncard_edgeSet_centralGraph`,
  `SimpleGraph.card_edgeFinset_centralGraph`, `SimpleGraph.ncard_edgeSet_centralGraph_real`.

-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_16357

/-! ### 1. The Central Graph $\mathtt{C}(G)$ -/

section CentralGraph

variable {V W : Type*}

/-- The **central graph** `G.centralGraph` ($\mathtt{C}(G)$) of a simple graph `G` on `V`, with
vertex type `V ⊕ G.edgeSet`: two original vertices `Sum.inl u` and `Sum.inl v` are adjacent iff
`Gᶜ.Adj u v`, an original vertex `Sum.inl v` and an edge-subdivision vertex `Sum.inr e` are
adjacent iff `v ∈ (e : Sym2 V)`, and no two edge-subdivision vertices are adjacent. -/
def centralGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => Gᶜ.Adj u v
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl u => exact Gᶜ.loopless.irrefl u
    | inr _ => exact id⟩

/-- Definitional expansion of adjacency in `centralGraph`. -/
lemma centralGraph_def (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    (centralGraph G).Adj x y =
      match x, y with
      | Sum.inl u, Sum.inl v => Gᶜ.Adj u v
      | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
      | Sum.inr _, Sum.inr _ => False :=
  rfl

@[simp, grind =]
theorem centralGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    (centralGraph G).Adj (Sum.inl u) (Sum.inl v) ↔ Gᶜ.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem centralGraph_adj_inl_inr {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    (centralGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp, grind =]
theorem centralGraph_adj_inr_inl {G : SimpleGraph V} {e : G.edgeSet} {v : V} :
    (centralGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp]
theorem centralGraph_adj_inr_inr {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    ¬ (centralGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) :=
  id

/-- Decidable adjacency instance for `centralGraph`. -/
instance instDecidableRelCentralGraphAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (centralGraph G).Adj := fun x y ↦
  match x, y with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (Gᶜ.Adj u v))
  | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

/-- Any graph isomorphism `G ≃g H` induces a graph isomorphism
`centralGraph G ≃g centralGraph H`. -/
def Iso.centralGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    centralGraph G ≃g centralGraph H where
  toEquiv := Equiv.sumCongr e.toEquiv e.mapEdgeSet
  map_rel_iff' {x y} := by
    rcases x with u | ⟨e₁, he₁⟩ <;> rcases y with v | ⟨e₂, he₂⟩
    · simp [compl_adj, e.map_adj_iff]
    · simp [Hom.mapEdgeSet, Sym2.mem_map]
    · simp [Hom.mapEdgeSet, Sym2.mem_map]
    · simp

@[simp]
theorem Iso.centralGraph_apply_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    (Iso.centralGraph e) (Sum.inl u) = Sum.inl (e u) :=
  rfl

@[simp]
theorem Iso.centralGraph_apply_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : G.edgeSet) : (Iso.centralGraph e) (Sum.inr x) = Sum.inr (e.mapEdgeSet x) :=
  rfl

@[simp]
theorem Iso.centralGraph_symm_apply_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (w : W) : (Iso.centralGraph e).symm (Sum.inl w) = Sum.inl (e.symm w) :=
  rfl

@[simp]
theorem Iso.centralGraph_symm_apply_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (y : H.edgeSet) : (Iso.centralGraph e).symm (Sum.inr y) = Sum.inr (e.symm.mapEdgeSet y) :=
  rfl

/-- The vertex type of `G.centralGraph` has `Fintype.card V + #G.edgeFinset` vertices. -/
theorem card_centralGraph_verts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + #G.edgeFinset := by
  rw [Fintype.card_sum, card_edgeSet]

/-- On a finite vertex type, `G.centralGraph` has `Nat.card V + G.edgeSet.ncard` vertices. -/
theorem natCard_centralGraph_verts [Finite V] (G : SimpleGraph V) :
    Nat.card (V ⊕ G.edgeSet) = Nat.card V + G.edgeSet.ncard := by
  rw [Nat.card_sum, Nat.card_coe_set_eq]

/-- Every original vertex `Sum.inl v` has `Fintype.card V - 1` neighbors in `centralGraph G`. -/
theorem ncard_neighborSet_centralGraph_inl [Fintype V] (G : SimpleGraph V) (v : V) :
    ((centralGraph G).neighborSet (Sum.inl v)).ncard = Fintype.card V - 1 := by
  classical
  let f : V → V ⊕ G.edgeSet := fun w ↦
    if h : G.Adj v w then Sum.inr ⟨s(v, w), h⟩ else Sum.inl w
  have hinj : Set.InjOn f ({v}ᶜ : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_cases h1 : G.Adj v w₁ <;> by_cases h2 : G.Adj v w₂ <;>
      simp only [f, h1, h2, ↓reduceDIte] at heq
    · have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val (Sum.inr.inj heq)
      rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd rfl hw₂
    · exact absurd heq Sum.inr_ne_inl
    · exact absurd heq Sum.inl_ne_inr
    · exact Sum.inl.inj heq
  have himg : f '' ({v}ᶜ : Set V) = (centralGraph G).neighborSet (Sum.inl v) := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, mem_neighborSet]
    constructor
    · rintro ⟨w, hw, rfl⟩
      dsimp only [f]
      split_ifs with h
      · simp
      · simp [compl_adj, Ne.symm hw, h]
    · rcases x with w | ⟨e, he⟩
      · simp only [centralGraph_adj_inl_inl, compl_adj]
        rintro ⟨hvw, hnadj⟩
        exact ⟨w, hvw.symm, by simp [f, hnadj]⟩
      · simp only [centralGraph_adj_inl_inr]
        intro hv
        induction e using Sym2.ind with | _ a b =>
          have hab : G.Adj a b := he
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · refine ⟨b, (G.ne_of_adj hab).symm, ?_⟩
            simp [f, hab]
          · refine ⟨a, G.ne_of_adj hab, ?_⟩
            have hba : G.Adj v a := hab.symm
            simp only [f, hba, ↓reduceDIte, Sum.inr.injEq]
            exact Subtype.ext Sym2.eq_swap
  rw [← himg, hinj.ncard_image, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card]

/-- Every original vertex `Sum.inl v` has degree `Fintype.card V - 1` in `centralGraph G`. -/
theorem degree_centralGraph_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (centralGraph G).degree (Sum.inl v) = Fintype.card V - 1 := by
  rw [← (centralGraph G).ncard_neighborSet, ncard_neighborSet_centralGraph_inl G]

/-- Every edge-subdivision vertex `Sum.inr e` has exactly `2` neighbors in `centralGraph G`. -/
theorem ncard_neighborSet_centralGraph_inr (G : SimpleGraph V) (e : G.edgeSet) :
    ((centralGraph G).neighborSet (Sum.inr e)).ncard = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u w =>
    have hset : (centralGraph G).neighborSet (Sum.inr ⟨s(u, w), he⟩) = {Sum.inl u, Sum.inl w} := by
      ext x
      rcases x with z | e' <;> simp
    rw [hset, Set.ncard_pair (Sum.inl_injective.ne (G.ne_of_adj he))]

/-- Every edge-subdivision vertex `Sum.inr e` has degree `2` in `centralGraph G`. -/
theorem degree_centralGraph_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) :
    (centralGraph G).degree (Sum.inr e) = 2 := by
  rw [← (centralGraph G).ncard_neighborSet, ncard_neighborSet_centralGraph_inr G]

/-- For any finite graph `G` with `3 ≤ Fintype.card V`, `centralGraph G` has maximum degree
`Fintype.card V - 1`. -/
theorem maxDegree_centralGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    (centralGraph G).maxDegree = Fintype.card V - 1 := by
  apply le_antisymm
  · refine (centralGraph G).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
    rcases x with v | e
    · rw [degree_centralGraph_inl G]
    · rw [degree_centralGraph_inr G]; omega
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    simpa [degree_centralGraph_inl G] using (centralGraph G).degree_le_maxDegree (Sum.inl v₀)

/-- The central graph `centralGraph G` has `#G.edgeFinset + (Fintype.card V).choose 2` edges. -/
theorem card_edgeFinset_centralGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(centralGraph G).edgeFinset = #G.edgeFinset + (Fintype.card V).choose 2 := by
  have hhand := (centralGraph G).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  simp only [degree_centralGraph_inl G, degree_centralGraph_inr G, sum_const, card_univ,
    smul_eq_mul, card_edgeSet] at hhand
  have hchoose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) :=
    (Nat.choose_two_right (Fintype.card V)) ▸
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (Fintype.card V))
  omega

/-- The central graph `centralGraph G` has `G.edgeSet.ncard + (Fintype.card V).choose 2` edges. -/
theorem ncard_edgeSet_centralGraph [Fintype V] (G : SimpleGraph V) :
    (centralGraph G).edgeSet.ncard = G.edgeSet.ncard + (Fintype.card V).choose 2 := by
  classical
  have h1 : (centralGraph G).edgeSet.ncard = #(centralGraph G).edgeFinset := by
    rw [← (centralGraph G).coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, h2, card_edgeFinset_centralGraph G]

/-- Real-valued edge-count formula for `centralGraph G`:
`|E(C(G))| = |E(G)| + |V|(|V| - 1) / 2`. -/
theorem ncard_edgeSet_centralGraph_real [Fintype V] (G : SimpleGraph V) :
    ((centralGraph G).edgeSet.ncard : ℝ) =
      (G.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  rw [ncard_edgeSet_centralGraph G, Nat.cast_add, Nat.cast_choose_two]

/-- If `G` is connected, then `centralGraph G` is connected. -/
theorem Connected.centralGraph {G : SimpleGraph V} (hconn : G.Connected) :
    (centralGraph G).Connected := by
  have : Nonempty (V ⊕ G.edgeSet) := ⟨Sum.inl hconn.nonempty.some⟩
  have hinl : ∀ u v : V,
      (Papers.arxiv_2609_16357.centralGraph G).Reachable (Sum.inl u) (Sum.inl v) := fun u v ↦ by
    obtain ⟨p⟩ := hconn.preconnected u v
    induction p with
    | nil => exact Reachable.rfl
    | @cons a b _ hab _ ih =>
      have h1 : (Papers.arxiv_2609_16357.centralGraph G).Adj
          (Sum.inl a) (Sum.inr ⟨s(a, b), hab⟩) := by simp
      have h2 : (Papers.arxiv_2609_16357.centralGraph G).Adj
          (Sum.inr ⟨s(a, b), hab⟩) (Sum.inl b) := by simp
      exact (h1.reachable.trans h2.reachable).trans ih
  have htoInl : ∀ x : V ⊕ G.edgeSet,
      ∃ u : V, (Papers.arxiv_2609_16357.centralGraph G).Reachable x (Sum.inl u) := fun x ↦ by
    rcases x with u | ⟨e, he⟩
    · exact ⟨u, Reachable.rfl⟩
    · revert he
      refine Sym2.ind (fun a b he ↦ ⟨a, Adj.reachable (by simp)⟩) e
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, hxu⟩ := htoInl x
  obtain ⟨v, hyv⟩ := htoInl y
  exact (hxu.trans (hinl u v)).trans hyv.symm

/-- If `G` has at least two edges (`2 ≤ G.edgeSet.ncard`), then `centralGraph G` is not complete. -/
theorem centralGraph_ne_top {G : SimpleGraph V} (hm : 2 ≤ G.edgeSet.ncard) :
    centralGraph G ≠ ⊤ := by
  have : Finite G.edgeSet :=
    (Set.finite_of_ncard_pos (by omega : 0 < G.edgeSet.ncard)).to_subtype
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < G.edgeSet.ncard)
  intro htop
  have hadj : (centralGraph G).Adj (Sum.inr ⟨e₁, he₁⟩) (Sum.inr ⟨e₂, he₂⟩) := by
    rw [htop, top_adj]
    exact fun h ↦ hne (congrArg Subtype.val (Sum.inr.inj h))
  exact centralGraph_adj_inr_inr hadj

end CentralGraph

/-! ### 2. Clique Number of the Central Graph -/

section CliqueNumCentralGraph

variable {V : Type*}

/-- Every independent set `I` of `G` lifts via `Sum.inl` to a clique of `centralGraph G`. -/
theorem IsIndepSet.isClique_centralGraph_image_inl {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) : (centralGraph G).IsClique (Sum.inl '' I) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  have huv : u ≠ v := fun h ↦ hne (congrArg Sum.inl h)
  exact ⟨huv, hI hu hv huv⟩

/-- For any finite non-complete graph `G`, the clique number of `centralGraph G` equals the
independence number of `G`. -/
theorem cliqueNum_centralGraph [Finite V] (G : SimpleGraph V) (hne : G ≠ ⊤) :
    (centralGraph G).cliqueNum = G.indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (centralGraph G).exists_isNClique_cliqueNum
    by_cases he : ∃ e : G.edgeSet, Sum.inr e ∈ S
    · obtain ⟨⟨e, heG⟩, heS⟩ := he
      have hpair : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
        by_contra! hall
        apply hne
        ext u v
        exact ⟨G.ne_of_adj, hall u v⟩
      obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := hpair
      have h2le : 2 ≤ G.indepNum := by
        have hind : G.IsIndepSet (({u₀, v₀} : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hnadj₀
          · exact fun h ↦ hnadj₀ h.symm
          · exact absurd rfl hxy
        simpa [Finset.card_pair huv₀] using hind.card_le_indepNum
      induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := heG
        have hsub : ∀ x ∈ S, x = Sum.inr ⟨s(a, b), heG⟩ ∨ x = Sum.inl a ∨ x = Sum.inl b := by
          intro x hx
          by_cases hxe : x = Sum.inr ⟨s(a, b), heG⟩
          · exact Or.inl hxe
          · rcases x with z | e'
            · have hz : z ∈ s(a, b) := hS.isClique heS hx (Ne.symm hxe)
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · exact False.elim (centralGraph_adj_inr_inr (hS.isClique heS hx (Ne.symm hxe)))
        have hnotboth : ¬ (Sum.inl a ∈ S ∧ Sum.inl b ∈ S) := by
          rintro ⟨haS, hbS⟩
          have hadj := hS.isClique haS hbS (Sum.inl_injective.ne (G.ne_of_adj hab))
          exact hadj.2 hab
        have hScard : #S ≤ 2 := by
          by_cases haS : Sum.inl a ∈ S
          · have hbS : Sum.inl b ∉ S := fun hbS ↦ hnotboth ⟨haS, hbS⟩
            have hle : S ⊆ {Sum.inr ⟨s(a, b), heG⟩, Sum.inl a} := fun x hx ↦ by
              rcases hsub x hx with rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hx hbS
            exact (Finset.card_le_card hle).trans (Finset.card_insert_le _ _)
          · have hle : S ⊆ {Sum.inr ⟨s(a, b), heG⟩, Sum.inl b} := fun x hx ↦ by
              rcases hsub x hx with rfl | rfl | rfl
              · simp
              · exact absurd hx haS
              · simp
            exact (Finset.card_le_card hle).trans (Finset.card_insert_le _ _)
        have hSc := hS.card_eq
        omega
    · push Not at he
      let I : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
      have hmap : I.map ⟨Sum.inl, Sum.inl_injective⟩ = S := by
        ext x
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_preimage, I]
        rcases x with v | e
        · simp
        · simp [he e]
      have hI : G.IsIndepSet (I : Set V) := by
        intro u hu v hv huv
        have huS : Sum.inl u ∈ S := mem_preimage.mp hu
        have hvS : Sum.inl v ∈ S := mem_preimage.mp hv
        exact (hS.isClique huS hvS (Sum.inl_injective.ne huv)).2
      have hcard : #S = #I := by rw [← hmap, card_map]
      exact hS.card_eq ▸ hcard ▸ hI.card_le_indepNum
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    let I' : Finset (V ⊕ G.edgeSet) := I.map ⟨Sum.inl, Sum.inl_injective⟩
    have hcl : (centralGraph G).IsClique (I' : Set (V ⊕ G.edgeSet)) := by
      rw [coe_map, Function.Embedding.coeFn_mk]
      exact IsIndepSet.isClique_centralGraph_image_inl hI.isIndepSet
    simpa [I', hI.card_eq] using hcl.card_le_cliqueNum

end CliqueNumCentralGraph

/-! ### 3. Exact-Neighborhood Set $P_G(X)$ and Indicator $\delta(P_G(X))$ -/

section PrivateNeighbor

variable {V W : Type*}

/-- The **exact-neighborhood set** `G.privateNeighborSet X` ($P_G(X)$) of `X : Set V` consists of
all vertices outside `X` whose open neighborhood in `G` is equal to `X`. -/
def privateNeighborSet (G : SimpleGraph V) (X : Set V) : Set V :=
  {v ∈ Xᶜ | G.neighborSet v = X}

/-- Definitional unfolding of `privateNeighborSet`. -/
lemma privateNeighborSet_def (G : SimpleGraph V) (X : Set V) :
    privateNeighborSet G X = {v ∈ Xᶜ | G.neighborSet v = X} :=
  rfl

@[simp, grind =]
theorem mem_privateNeighborSet {G : SimpleGraph V} {X : Set V} {v : V} :
    v ∈ privateNeighborSet G X ↔ v ∉ X ∧ G.neighborSet v = X :=
  Iff.rfl

/-- The $\{0, 1\}$-valued **exact-neighborhood indicator** `privateNeighborIndicator G X`
($\delta(P_G(X))$), equal to `1` if `privateNeighborSet G X` is nonempty and `0` otherwise. -/
noncomputable def privateNeighborIndicator (G : SimpleGraph V) (X : Set V) : ℕ := by
  classical exact if (privateNeighborSet G X).Nonempty then 1 else 0

/-- Definitional unfolding of `privateNeighborIndicator`. -/
lemma privateNeighborIndicator_def (G : SimpleGraph V) (X : Set V) :
    privateNeighborIndicator G X =
      by classical exact if (privateNeighborSet G X).Nonempty then 1 else 0 :=
  rfl

@[simp, grind =]
theorem privateNeighborIndicator_eq_one_iff {G : SimpleGraph V} {X : Set V} :
    privateNeighborIndicator G X = 1 ↔ (privateNeighborSet G X).Nonempty := by
  classical
  unfold privateNeighborIndicator
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem privateNeighborIndicator_eq_zero_iff {G : SimpleGraph V} {X : Set V} :
    privateNeighborIndicator G X = 0 ↔ privateNeighborSet G X = ∅ := by
  classical
  unfold privateNeighborIndicator
  split_ifs with h
  · exact iff_of_false (by decide) h.ne_empty
  · exact iff_of_true rfl (Set.not_nonempty_iff_eq_empty.mp h)

/-- The exact-neighborhood indicator `privateNeighborIndicator G X` is at most `1`. -/
theorem privateNeighborIndicator_le_one (G : SimpleGraph V) (X : Set V) :
    privateNeighborIndicator G X ≤ 1 := by
  classical
  unfold privateNeighborIndicator
  split_ifs <;> omega

/-- Graph isomorphisms commute with `privateNeighborSet`. -/
theorem Iso.image_privateNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X : Set V) : e '' privateNeighborSet G X = privateNeighborSet H (e '' X) := by
  ext w
  simp only [Set.mem_image, mem_privateNeighborSet]
  have hN : ∀ v : V, H.neighborSet (e v) = e '' G.neighborSet v := fun v ↦ by
    ext y
    simp only [mem_neighborSet, Set.mem_image]
    exact ⟨fun hy ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa using hy), e.apply_symm_apply y⟩,
      by rintro ⟨z, hz, rfl⟩; exact e.map_adj_iff.mpr hz⟩
  constructor
  · rintro ⟨v, ⟨hvX, hvN⟩, rfl⟩
    refine ⟨fun ⟨u, huX, huv⟩ ↦ hvX (e.injective huv ▸ huX), ?_⟩
    rw [hN v, hvN]
  · rintro ⟨hwX, hwN⟩
    refine ⟨e.symm w, ⟨fun hvX ↦ hwX ⟨e.symm w, hvX, e.apply_symm_apply w⟩, ?_⟩,
      e.apply_symm_apply w⟩
    apply Set.image_injective.mpr e.injective
    rw [← hN (e.symm w), e.apply_symm_apply w, hwN]

/-- Graph isomorphisms preserve `privateNeighborIndicator`. -/
theorem Iso.privateNeighborIndicator_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X : Set V) : privateNeighborIndicator H (e '' X) = privateNeighborIndicator G X := by
  classical
  unfold privateNeighborIndicator
  rw [← Iso.image_privateNeighborSet e X, Set.image_nonempty]

/-- For any maximum clique `B` of a finite graph `G` (`G.IsNClique G.cliqueNum B`), the
exact-neighborhood indicator `privateNeighborIndicator G B` vanishes. -/
theorem privateNeighborIndicator_eq_zero_of_isNClique_cliqueNum [Finite V] {G : SimpleGraph V}
    {B : Finset V} (hB : G.IsNClique G.cliqueNum B) :
    privateNeighborIndicator G (B : Set V) = 0 := by
  classical
  rw [privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  rintro v ⟨hvB, hvN⟩
  have hcl : G.IsNClique (G.cliqueNum + 1) (insert v B) :=
    hB.insert fun u hu ↦ by
      have hu' : u ∈ G.neighborSet v := hvN ▸ hu
      exact hu'
  have hle : #(insert v B) ≤ G.cliqueNum := hcl.isClique.card_le_cliqueNum
  have hcard := hcl.card_eq
  omega

/-- In a triangle-free graph `G`, the exact-neighborhood indicator of the endpoints `{u, v}` of any
edge `G.Adj u v` vanishes. -/
theorem CliqueFree.privateNeighborIndicator_pair_eq_zero {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v : V} (hadj : G.Adj u v) :
    privateNeighborIndicator G ({u, v} : Set V) = 0 := by
  classical
  rw [privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  rintro w ⟨_, hwN⟩
  have hwu : G.Adj w u := by
    have : u ∈ G.neighborSet w := hwN ▸ Or.inl rfl
    exact this
  have hwv : G.Adj w v := by
    have : v ∈ G.neighborSet w := hwN ▸ Or.inr rfl
    exact this
  exact htf {w, u, v} (is3Clique_triple_iff.mpr ⟨hwu, hwv, hadj⟩)

/-- Adjoining the cone apex `none` to `Option.some '' X` preserves the exact-neighborhood indicator
in `coneGraph G`. -/
theorem privateNeighborIndicator_coneGraph_insert_none (G : SimpleGraph V) (X : Set V) :
    privateNeighborIndicator (coneGraph G) (insert none (Option.some '' X)) =
      privateNeighborIndicator G X := by
  classical
  have hset : privateNeighborSet (coneGraph G) (insert none (Option.some '' X)) =
      Option.some '' privateNeighborSet G X := by
    ext z
    rcases z with _ | v
    · simp
    · simp only [mem_privateNeighborSet, Set.mem_insert_iff, reduceCtorEq, Set.mem_image,
        Option.some.injEq, exists_eq_right, false_or]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · ext w
        have := Set.ext_iff.mp h (some w)
        simpa [mem_neighborSet] using this
      · ext y
        rcases y with _ | w
        · simp [mem_neighborSet]
        · simpa [mem_neighborSet] using Set.ext_iff.mp h w
  unfold privateNeighborIndicator
  rw [hset, Set.image_nonempty]

/-- In a finite connected graph `G` with `3 ≤ Fintype.card V`, every independent set `I` of `G` has
`privateNeighborIndicator (centralGraph G) (Sum.inl '' I) = 0`. -/
theorem privateNeighborIndicator_centralGraph_image_inl_eq_zero [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) {I : Set V} (hI : G.IsIndepSet I) :
    privateNeighborIndicator (centralGraph G) (Sum.inl '' I) = 0 := by
  rw [privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  rintro (v | ⟨e, he⟩) ⟨_, hN⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hvw.symm
    | @cons _ u _ hvu _ =>
      have hmem : Sum.inr ⟨s(v, u), hvu⟩ ∈ (centralGraph G).neighborSet (Sum.inl v) := by simp
      rw [hN] at hmem
      rcases hmem with ⟨_, _, hcontra⟩
      exact Sum.inl_ne_inr hcontra
  · induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := he
      have ha : Sum.inl a ∈ (centralGraph G).neighborSet (Sum.inr ⟨s(a, b), he⟩) := by simp
      have hb : Sum.inl b ∈ (centralGraph G).neighborSet (Sum.inr ⟨s(a, b), he⟩) := by simp
      rw [hN] at ha hb
      rcases ha with ⟨a', ha', haeq⟩
      rcases hb with ⟨b', hb', hbeq⟩
      obtain rfl := Sum.inl.inj haeq
      obtain rfl := Sum.inl.inj hbeq
      exact hI ha' hb' (G.ne_of_adj hab) hab

end PrivateNeighbor

/-! ### 4. Clique Vertex-Deletion Edge Counting -/

section CliqueEdgeDeletion

variable {V : Type*}

/-- Deleting a clique `S` from a finite graph `G` satisfies
`|E(G - S)| + ∑ v ∈ S, deg_G(v) = |E(G)| + (|S|).choose 2`. -/
theorem IsClique.ncard_edgeSet_induce_compl_add_sum_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : G.IsClique (S : Set V)) :
    (G.induce (S : Set V)ᶜ).edgeSet.ncard + ∑ v ∈ S, G.degree v =
      #G.edgeFinset + S.card.choose 2 := by
  classical
  let E_out : Finset (Sym2 V) := {e ∈ G.edgeFinset | ∀ x ∈ e, x ∉ S}
  let E_in : Finset (Sym2 V) := {e ∈ G.edgeFinset | ∀ x ∈ e, x ∈ S}
  have hout : (G.induce (S : Set V)ᶜ).edgeSet.ncard = #E_out := by
    let valC : ((S : Set V)ᶜ : Set V) → V := Subtype.val
    have hinj : Function.Injective (Sym2.map valC) :=
      Sym2.map.injective Subtype.val_injective
    have himg : Sym2.map valC '' (G.induce (S : Set V)ᶜ).edgeSet =
        (E_out : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_image, coe_filter, mem_edgeFinset, E_out]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ a b =>
          refine ⟨he', fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact a.2
          · exact b.2
      · rintro ⟨he, hall⟩
        induction e using Sym2.ind with | _ a b =>
          exact ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
            he, rfl⟩
    rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset]
  have hin : #E_in = S.card.choose 2 := by
    rw [← Finset.card_powersetCard 2 S]
    refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_edgeFinset, E_in] at he
      rw [mem_powersetCard]
      refine ⟨fun x hx ↦ he.2 x (Sym2.mem_toFinset.mp hx), ?_⟩
      exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet he.1)
    · intro e₁ he₁ e₂ he₂ heq
      simp only [mem_filter, mem_edgeFinset, E_in] at he₁ he₂
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        have hne₁ : a₁ ≠ b₁ := G.ne_of_adj he₁.1
        have hne₂ : a₂ ≠ b₂ := G.ne_of_adj he₂.1
        have hmem : ∀ x, x ∈ s(a₁, b₁) ↔ x ∈ s(a₂, b₂) := fun x ↦ by
          simpa only [Sym2.mem_toFinset] using Finset.ext_iff.mp heq x
        have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by simpa using (hmem a₁).mp (Sym2.mem_mk_left _ _)
        have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by simpa using (hmem b₁).mp (Sym2.mem_mk_right _ _)
        have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := by simpa using (hmem a₂).mpr (Sym2.mem_mk_left _ _)
        have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := by simpa using (hmem b₂).mpr (Sym2.mem_mk_right _ _)
        rw [Sym2.eq_iff]
        rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
        · exact absurd rfl hne₁
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne₁
    · intro t ht
      rw [mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
      have haS : a ∈ S := ht.1 (by simp)
      have hbS : b ∈ S := ht.1 (by simp)
      have hadj : G.Adj a b := hS haS hbS hab
      refine ⟨s(a, b), ?_, by ext x; simp⟩
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, E_in]
      refine ⟨hadj, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hdeg_sum : ∑ v ∈ S, G.degree v = ∑ e ∈ G.edgeFinset, #{v ∈ S | v ∈ e} := by
    have h1 : ∀ v : V, G.degree v = #{e ∈ G.edgeFinset | v ∈ e} := fun v ↦ by
      rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v]
    simp_rw [h1, Finset.card_filter]
    exact Finset.sum_comm
  have hpt : ∀ e ∈ G.edgeFinset,
      (if ∀ x ∈ e, x ∉ S then 1 else 0) + #{v ∈ S | v ∈ e} =
        1 + (if ∀ x ∈ e, x ∈ S then 1 else 0) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := G.ne_of_adj he
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have hflt : {v ∈ S | v ∈ s(a, b)} = {a, b} := by
          ext x; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hflt, Finset.card_pair hab]
        simp [ha, hb]
      · have hflt : {v ∈ S | v ∈ s(a, b)} = {a} := by
          ext x; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
          exact ⟨fun ⟨hxS, hx⟩ ↦ hx.resolve_right fun hxb ↦ hb (hxb ▸ hxS),
            fun h ↦ ⟨h ▸ ha, Or.inl h⟩⟩
        rw [hflt, Finset.card_singleton]
        simp [ha, hb]
      · have hflt : {v ∈ S | v ∈ s(a, b)} = {b} := by
          ext x; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
          exact ⟨fun ⟨hxS, hx⟩ ↦ hx.resolve_left fun hxa ↦ ha (hxa ▸ hxS),
            fun h ↦ ⟨h ▸ hb, Or.inr h⟩⟩
        rw [hflt, Finset.card_singleton]
        simp [ha, hb]
      · have hflt : {v ∈ S | v ∈ s(a, b)} = ∅ := by
          ext x; simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false, not_and]
          rintro hxS (rfl | rfl)
          · exact ha hxS
          · exact hb hxS
        rw [hflt, Finset.card_empty]
        simp [ha, hb]
  have hout_sum : #E_out = ∑ e ∈ G.edgeFinset, (if ∀ x ∈ e, x ∉ S then 1 else 0) :=
    Finset.card_filter _ _
  have hin_sum : #E_in = ∑ e ∈ G.edgeFinset, (if ∀ x ∈ e, x ∈ S then 1 else 0) :=
    Finset.card_filter _ _
  rw [hout, hout_sum, hdeg_sum, ← hin, hin_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

/-- Real-valued clique vertex-deletion edge formula:
`|E(G - S)| = |E(G)| - ∑ v ∈ S, deg_G(v) + |S|(|S| - 1) / 2`. -/
theorem IsClique.ncard_edgeSet_induce_compl_real [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : G.IsClique (S : Set V)) :
    ((G.induce (S : Set V)ᶜ).edgeSet.ncard : ℝ) =
      (#G.edgeFinset : ℝ) - (∑ v ∈ S, (G.degree v : ℝ)) +
        (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
  have hnat : (((G.induce (S : Set V)ᶜ).edgeSet.ncard + ∑ v ∈ S, G.degree v : ℕ) : ℝ) =
      ((#G.edgeFinset + S.card.choose 2 : ℕ) : ℝ) :=
    congrArg Nat.cast (IsClique.ncard_edgeSet_induce_compl_add_sum_degree hS)
  push_cast at hnat
  rw [Nat.cast_choose_two] at hnat
  linarith

end CliqueEdgeDeletion

/-! ### 5. Quadratic Helper $f_a(x) = \frac{x^2 - x(2a - 1)}{2}$ -/

section CliqueEdgeQuad

/-- Auxiliary quadratic polynomial $f_a(x) = \frac{x^2 - x(2a - 1)}{2}$ governing the clique
vertex-deletion lower bound on central graphs. -/
noncomputable def cliqueEdgeQuad (a : ℕ) (x : ℝ) : ℝ :=
  (x ^ 2 - x * (2 * (a : ℝ) - 1)) / 2

/-- Definitional unfolding of `SimpleGraph.cliqueEdgeQuad`. -/
lemma cliqueEdgeQuad_def (a : ℕ) (x : ℝ) :
    cliqueEdgeQuad a x = (x ^ 2 - x * (2 * (a : ℝ) - 1)) / 2 :=
  rfl

/-- Symmetry across $a - \frac{1}{2}$ at the integer endpoints $a$ and $a - 1$:
`cliqueEdgeQuad a a = cliqueEdgeQuad a (a - 1)`. -/
theorem cliqueEdgeQuad_self_eq_sub_one (a : ℕ) :
    cliqueEdgeQuad a (a : ℝ) = cliqueEdgeQuad a ((a : ℝ) - 1) := by
  unfold cliqueEdgeQuad
  ring

/-- `cliqueEdgeQuad a` is strictly decreasing on the interval $[1, a - 1]$. -/
theorem strictAntiOn_cliqueEdgeQuad (a : ℕ) :
    StrictAntiOn (cliqueEdgeQuad a) (Set.Icc (1 : ℝ) ((a : ℝ) - 1)) := by
  rintro x ⟨_, hxa⟩ y ⟨_, hya⟩ hxy
  have hdiff : cliqueEdgeQuad a x - cliqueEdgeQuad a y =
      (y - x) * (2 * (a : ℝ) - 1 - x - y) / 2 := by
    unfold cliqueEdgeQuad; ring
  have hpos1 : 0 < y - x := by linarith
  have hpos2 : 0 < 2 * (a : ℝ) - 1 - x - y := by linarith
  have hprod : 0 < (y - x) * (2 * (a : ℝ) - 1 - x - y) / 2 := by positivity
  linarith

/-- For natural numbers `1 ≤ s ≤ w ≤ a`, `cliqueEdgeQuad a w ≤ cliqueEdgeQuad a s`. -/
theorem cliqueEdgeQuad_natCast_le_of_le {a s w : ℕ} (hs : 1 ≤ s) (hsw : s ≤ w) (hwa : w ≤ a) :
    cliqueEdgeQuad a (w : ℝ) ≤ cliqueEdgeQuad a (s : ℝ) := by
  rcases eq_or_lt_of_le hsw with rfl | hlt
  · exact le_rfl
  · have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    have hsa : (s : ℝ) ≤ (a : ℝ) - 1 := by
      have : (s : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hlt hwa)
      linarith
    rcases eq_or_lt_of_le hwa with rfl | hwlt
    · rw [cliqueEdgeQuad_self_eq_sub_one]
      exact (strictAntiOn_cliqueEdgeQuad w).antitoneOn ⟨hs1, hsa⟩ ⟨hs1.trans hsa, le_rfl⟩ hsa
    · have hw1 : (1 : ℝ) ≤ (w : ℝ) := hs1.trans (Nat.cast_le.mpr hlt.le)
      have hwa' : (w : ℝ) ≤ (a : ℝ) - 1 := by
        have : (w : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hwlt
        linarith
      exact (strictAntiOn_cliqueEdgeQuad a).antitoneOn ⟨hs1, hsa⟩ ⟨hw1, hwa'⟩
        (Nat.cast_le.mpr hlt.le)

end CliqueEdgeQuad

/-! ### 6. Double Stars $\mathcal{DS}_n$ -/

section DoubleStar

variable {V W : Type*}

/-- A graph `G` is a **double star** if it is a tree of diameter `3`. -/
def IsDoubleStar (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ G.diam = 3

/-- Definitional unfolding of `IsDoubleStar`. -/
lemma isDoubleStar_def (G : SimpleGraph V) :
    IsDoubleStar G = (G.IsTree ∧ G.diam = 3) :=
  rfl

@[simp, grind =]
theorem isDoubleStar_iff {G : SimpleGraph V} :
    IsDoubleStar G ↔ G.IsTree ∧ G.diam = 3 :=
  Iff.rfl

/-- Graph isomorphisms preserve `IsDoubleStar`. -/
theorem Iso.isDoubleStar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsDoubleStar G ↔ IsDoubleStar H := by
  have hecc : ∀ u : V, H.eccent (e u) = G.eccent u := fun u ↦ by
    rw [eccent, eccent, ← e.surjective.iSup_comp (H.edist (e u))]
    exact iSup_congr fun v ↦ e.edist_eq u v
  have hediam : H.ediam = G.ediam := by
    rw [ediam, ediam, ← e.surjective.iSup_comp H.eccent]
    exact iSup_congr hecc
  have hdiam : H.diam = G.diam := congrArg ENat.toNat hediam
  exact and_congr e.isTree_iff (by rw [hdiam])

private lemma IsTree.length_eq_dist_of_isPath {G : SimpleGraph V} (hG : G.IsTree)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist x y
  exact (congrArg (fun r : G.Path x y ↦ r.1.length)
    ((hG.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)).trans hlen

/-- For `1 ≤ m` and `1 ≤ n`, `doubleStar m n` is a double star (`IsTree` and `diam = 3`). -/
theorem isDoubleStar_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsDoubleStar (doubleStar m n) := by
  have htree := isTree_doubleStar m n
  have hl : ∀ a : Option (Fin m),
      (doubleStar m n).edist (Sum.inl a) (Sum.inl none) ≤ 1 := fun a ↦ by
    cases a with
    | none => simp
    | some _ => exact (edist_eq_one_iff_adj.mpr (by simp)).le
  have hr : ∀ b : Option (Fin n),
      (doubleStar m n).edist (Sum.inr none) (Sum.inr b) ≤ 1 := fun b ↦ by
    cases b with
    | none => simp
    | some _ => exact (edist_eq_one_iff_adj.mpr (by simp)).le
  have hmid : (doubleStar m n).edist (Sum.inl none) (Sum.inr none) = 1 :=
    edist_eq_one_iff_adj.mpr (by simp)
  have hed : (doubleStar m n).ediam ≤ 3 := ediam_le_of_edist_le fun x y ↦ by
    rcases x with a | b <;> rcases y with a' | b'
    · calc (doubleStar m n).edist (Sum.inl a) (Sum.inl a')
        ≤ (doubleStar m n).edist (Sum.inl a) (Sum.inl none) +
            (doubleStar m n).edist (Sum.inl none) (Sum.inl a') := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (hl a) (SimpleGraph.edist_comm (G := doubleStar m n) ▸ hl a')
      _ ≤ 3 := by decide
    · calc (doubleStar m n).edist (Sum.inl a) (Sum.inr b')
        ≤ (doubleStar m n).edist (Sum.inl a) (Sum.inl none) +
            ((doubleStar m n).edist (Sum.inl none) (Sum.inr none) +
              (doubleStar m n).edist (Sum.inr none) (Sum.inr b')) :=
          SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
      _ ≤ 1 + (1 + 1) := add_le_add (hl a) (add_le_add hmid.le (hr b'))
      _ = 3 := by decide
    · rw [SimpleGraph.edist_comm]
      calc (doubleStar m n).edist (Sum.inl a') (Sum.inr b)
        ≤ (doubleStar m n).edist (Sum.inl a') (Sum.inl none) +
            ((doubleStar m n).edist (Sum.inl none) (Sum.inr none) +
              (doubleStar m n).edist (Sum.inr none) (Sum.inr b)) :=
          SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
      _ ≤ 1 + (1 + 1) := add_le_add (hl a') (add_le_add hmid.le (hr b))
      _ = 3 := by decide
    · calc (doubleStar m n).edist (Sum.inr b) (Sum.inr b')
        ≤ (doubleStar m n).edist (Sum.inr b) (Sum.inr none) +
            (doubleStar m n).edist (Sum.inr none) (Sum.inr b') := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (SimpleGraph.edist_comm (G := doubleStar m n) ▸ hr b) (hr b')
      _ ≤ 3 := by decide
  refine ⟨htree, le_antisymm (ENat.toNat_le_toNat hed (by decide)) ?_⟩
  have h1 : (doubleStar m n).Adj (Sum.inl (some ⟨0, hm⟩)) (Sum.inl none) := by simp
  have h2 : (doubleStar m n).Adj (Sum.inl none) (Sum.inr none) := by simp
  have h3 : (doubleStar m n).Adj (Sum.inr none) (Sum.inr (some ⟨0, hn⟩)) := by simp
  have hp3 : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsPath := by
    rw [Walk.isPath_def]; simp
  have hd3 : (doubleStar m n).dist (Sum.inl (some ⟨0, hm⟩)) (Sum.inr (some ⟨0, hn⟩)) = 3 :=
    (IsTree.length_eq_dist_of_isPath htree hp3).symm
  exact hd3 ▸ dist_le_diam (ne_top_of_le_ne_top (by decide) hed)

/-- Structural characterization of double stars: a graph `G` is a double star iff it admits two
adjacent center vertices `u` and `v` whose deletion leaves an edgeless graph, each adjacent to at
least one non-center vertex, such that every remaining vertex is adjacent to exactly one of `u`
and `v`. -/
theorem isDoubleStar_iff_exists_adj_centers (G : SimpleGraph V) :
    IsDoubleStar G ↔
      ∃ u v : V, G.Adj u v ∧
        (G.induce ({u, v} : Set V)ᶜ).edgeSet = ∅ ∧
        (∃ a, a ≠ v ∧ G.Adj u a) ∧
        (∃ b, b ≠ u ∧ G.Adj v b) ∧
        ∀ w, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬ G.Adj w v) := by
  classical
  constructor
  · rintro ⟨hG, hdiam⟩
    have : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
    have hed_ne : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
    obtain ⟨a, b, hab_dist⟩ := G.exists_dist_eq_diam
    rw [hdiam] at hab_dist
    obtain ⟨p, hp, hp_len⟩ := hG.connected.exists_path_of_dist a b
    rw [hab_dist] at hp_len
    rcases p with _ | ⟨hau, _ | ⟨huv, _ | ⟨hvb, p_rest⟩⟩⟩
    · simp at hp_len
    · simp at hp_len
    · simp at hp_len
    · cases p_rest with
      | @cons _ _ _ _ _ => simp only [Walk.length_cons] at hp_len; omega
      | nil =>
        rename_i u v
        have hnodup : ([a, u, v, b] : List V).Nodup := by simpa using hp.support_nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
        obtain ⟨⟨_, hav, _⟩, ⟨_, hub⟩, _, _⟩ := hnodup
        have hnot_both : ∀ w : V, ¬ (G.Adj w u ∧ G.Adj w v) := by
          rintro w ⟨hwu, hwv⟩
          have hw_ne_v : w ≠ v := G.ne_of_adj hwv
          have hp2 : (Walk.cons hwu (Walk.cons huv Walk.nil)).IsPath := by
            rw [Walk.isPath_def]
            simp [G.ne_of_adj hwu, hw_ne_v, G.ne_of_adj huv]
          have h1 := IsTree.length_eq_dist_of_isPath hG hp2
          have h2 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr hwv
          simp only [Walk.length_cons, Walk.length_nil] at h1
          omega
        have hor : ∀ w : V, w ≠ u → w ≠ v → G.Adj w u ∨ G.Adj w v := by
          intro w hwu hwv
          obtain ⟨q, hq, _⟩ := hG.connected.exists_path_of_dist u w
          cases q with
          | nil => exact absurd rfl hwu
          | @cons _ z₁ _ huz₁ q' =>
            have hq' : q'.IsPath := hq.of_cons
            by_cases hz₁v : z₁ = v
            · subst hz₁v
              have ha_notMem : a ∉ (Walk.cons huz₁ q').support := fun ha_mem ↦
                hav (by simpa using hG.isAcyclic.eq_snd_of_adj_start hq hau.symm ha_mem)
              have hpa : (Walk.cons hau (Walk.cons huz₁ q')).IsPath := hq.cons ha_notMem
              have hlen_a := IsTree.length_eq_dist_of_isPath hG hpa
              have hd_le : G.dist a w ≤ 3 := hdiam ▸ dist_le_diam hed_ne
              cases q' with
              | nil => exact absurd rfl hwv
              | @cons _ z₂ _ hvz₂ q'' =>
                cases q'' with
                | nil => exact Or.inr hvz₂.symm
                | @cons _ _ _ _ _ =>
                  simp only [Walk.length_cons] at hlen_a
                  omega
            · have hv_notMem : v ∉ (Walk.cons huz₁ q').support := fun hv_mem ↦
                hz₁v (by simpa using (hG.isAcyclic.eq_snd_of_adj_start hq huv hv_mem).symm)
              have hr : (Walk.cons huv.symm (Walk.cons huz₁ q')).IsPath := hq.cons hv_notMem
              have hb_notMem : b ∉ (Walk.cons huv.symm (Walk.cons huz₁ q')).support := fun hb_mem ↦
                Ne.symm hub (by simpa using hG.isAcyclic.eq_snd_of_adj_start hr hvb hb_mem)
              have hpb : (Walk.cons hvb.symm (Walk.cons huv.symm (Walk.cons huz₁ q'))).IsPath :=
                hr.cons hb_notMem
              have hlen_b := IsTree.length_eq_dist_of_isPath hG hpb
              have hd_le : G.dist b w ≤ 3 := hdiam ▸ dist_le_diam hed_ne
              cases q' with
              | nil => exact Or.inl huz₁.symm
              | @cons _ _ _ _ _ =>
                simp only [Walk.length_cons] at hlen_b
                omega
        have hind : (G.induce ({u, v} : Set V)ᶜ).edgeSet = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with | _ x y =>
            have hxy : G.Adj x.1 y.1 := he
            have hx_mem : x.1 ∉ ({u, v} : Set V) := x.2
            have hy_mem : y.1 ∉ ({u, v} : Set V) := y.2
            have hx_ne : x.1 ≠ u ∧ x.1 ≠ v :=
              ⟨fun h ↦ hx_mem (Or.inl h), fun h ↦ hx_mem (Or.inr h)⟩
            have hy_ne : y.1 ≠ u ∧ y.1 ≠ v :=
              ⟨fun h ↦ hy_mem (Or.inl h), fun h ↦ hy_mem (Or.inr h)⟩
            have hxy_ne : x.1 ≠ y.1 := G.ne_of_adj hxy
            rcases hor x.1 hx_ne.1 hx_ne.2 with hxu | hxv <;>
              rcases hor y.1 hy_ne.1 hy_ne.2 with hyu | hyv
            · have hp2 : (Walk.cons hxu (Walk.cons hyu.symm Walk.nil)).IsPath := by
                rw [Walk.isPath_def]; simp [hx_ne.1, hxy_ne, hy_ne.1.symm]
              have h1 := IsTree.length_eq_dist_of_isPath hG hp2
              have h2 : G.dist x.1 y.1 = 1 := dist_eq_one_iff_adj.mpr hxy
              simp only [Walk.length_cons, Walk.length_nil] at h1; omega
            · have hp3 : (Walk.cons hxu (Walk.cons huv (Walk.cons hyv.symm Walk.nil))).IsPath := by
                rw [Walk.isPath_def]
                simp [hx_ne.1, hx_ne.2, hxy_ne, G.ne_of_adj huv, hy_ne.1.symm, hy_ne.2.symm]
              have h1 := IsTree.length_eq_dist_of_isPath hG hp3
              have h2 : G.dist x.1 y.1 = 1 := dist_eq_one_iff_adj.mpr hxy
              simp only [Walk.length_cons, Walk.length_nil] at h1; omega
            · have hp3 : (Walk.cons hxv (Walk.cons huv.symm
                  (Walk.cons hyu.symm Walk.nil))).IsPath := by
                rw [Walk.isPath_def]
                simp [hx_ne.2, hx_ne.1, hxy_ne, (G.ne_of_adj huv).symm, hy_ne.2.symm, hy_ne.1.symm]
              have h1 := IsTree.length_eq_dist_of_isPath hG hp3
              have h2 : G.dist x.1 y.1 = 1 := dist_eq_one_iff_adj.mpr hxy
              simp only [Walk.length_cons, Walk.length_nil] at h1; omega
            · have hp2 : (Walk.cons hxv (Walk.cons hyv.symm Walk.nil)).IsPath := by
                rw [Walk.isPath_def]; simp [hx_ne.2, hxy_ne, hy_ne.2.symm]
              have h1 := IsTree.length_eq_dist_of_isPath hG hp2
              have h2 : G.dist x.1 y.1 = 1 := dist_eq_one_iff_adj.mpr hxy
              simp only [Walk.length_cons, Walk.length_nil] at h1; omega
        refine ⟨u, v, huv, hind, ⟨a, hav, hau.symm⟩, ⟨b, Ne.symm hub, hvb⟩, fun w hwu hwv ↦ ?_⟩
        exact ⟨fun hwu' hwv' ↦ hnot_both w ⟨hwu', hwv'⟩,
          fun hn ↦ (hor w hwu hwv).resolve_right hn⟩
  · rintro ⟨u, v, huv, hind, ⟨a, hav, hua⟩, ⟨b, hbu, hvb⟩, hxor⟩
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hno_compl : ∀ {x y : V}, x ≠ u → x ≠ v → y ≠ u → y ≠ v → ¬ G.Adj x y := by
      intro x y hxu hxv hyu hyv hxy
      have hmem : s(⟨x, by simp [hxu, hxv]⟩, ⟨y, by simp [hyu, hyv]⟩) ∈
          (G.induce ({u, v} : Set V)ᶜ).edgeSet := hxy
      rw [hind] at hmem
      exact hmem
    have hleaf_u : ∀ {w : V}, w ≠ u → w ≠ v → G.Adj w u → G.IsLeaf w := fun {w} hwu hwv hadj ↦ by
      refine ⟨u, hadj, fun z hzw ↦ ?_⟩
      by_cases hzu : z = u
      · exact hzu
      · by_cases hzv : z = v
        · subst hzv; exact False.elim ((hxor w hwu hwv).mp hadj hzw)
        · exact False.elim (hno_compl hwu hwv hzu hzv hzw)
    have hleaf_v : ∀ {w : V}, w ≠ u → w ≠ v → G.Adj w v → G.IsLeaf w := fun {w} hwu hwv hadj ↦ by
      refine ⟨v, hadj, fun z hzw ↦ ?_⟩
      by_cases hzv : z = v
      · exact hzv
      · by_cases hzu : z = u
        · subst hzu; exact False.elim ((hxor w hwu hwv).mp hzw hadj)
        · exact False.elim (hno_compl hwu hwv hzu hzv hzw)
    have hconn : G.Connected := by
      have : Nonempty V := ⟨u⟩
      have hto : ∀ x : V, G.Reachable x u := fun x ↦ by
        by_cases hxu : x = u
        · subst hxu; exact Reachable.rfl
        · by_cases hxv : x = v
          · subst hxv; exact huv.symm.reachable
          · by_cases h : G.Adj x u
            · exact h.reachable
            · have hxv' : G.Adj x v := (hxor x hxu hxv).not_left.mp h
              exact hxv'.reachable.trans huv.symm.reachable
      exact ⟨fun x y ↦ (hto x).trans (hto y).symm⟩
    have hacyc : G.IsAcyclic := by
      rw [isAcyclic_iff_forall_adj_isBridge]
      have hbr_leaf : ∀ {x y : V}, G.Adj x y → G.IsLeaf x → G.IsBridge s(x, y) :=
        fun {x y} hxy hx ↦ isBridge_iff.mpr <|
          not_reachable_of_neighborSet_left_eq_empty (G.ne_of_adj hxy) <| by
            ext z
            simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and, not_not]
            intro hxz
            have : z = y := hx.eq_of_adj hxz hxy
            subst this; rfl
      have hbr_uv : G.IsBridge s(u, v) := by
        rw [isBridge_iff]
        rintro ⟨q⟩
        let side : V → Bool := fun z ↦ decide (z = u ∨ (z ≠ v ∧ G.Adj z u))
        have hstep : ∀ {x y : V}, (G.deleteEdges {s(u, v)}).Walk x y → side x = side y := by
          intro x y w
          induction w with
          | nil => rfl
          | @cons x y z hxy _ ih =>
            obtain ⟨hadj, hne_e⟩ := deleteEdges_adj.mp hxy
            have hxy_side : side x = side y := by
              by_cases hxu : x = u
              · subst hxu
                have hyv : y ≠ v := fun h ↦ hne_e (h ▸ rfl)
                simp [side, hyv, hadj.symm]
              · by_cases hxv : x = v
                · subst hxv
                  have hyu : y ≠ u := fun h ↦ hne_e (h ▸ Sym2.eq_swap)
                  have hnadj : ¬ G.Adj y u := fun hyu' ↦
                    (hxor y hyu (G.ne_of_adj hadj).symm).mp hyu' hadj.symm
                  simp [side, huv_ne.symm, hyu, hnadj]
                · by_cases hyu : y = u
                  · subst hyu; simp [side, hxv, hadj]
                  · by_cases hyv : y = v
                    · subst hyv
                      have hnadj : ¬ G.Adj x u := fun hxu' ↦
                        (hxor x hxu hxv).mp hxu' hadj
                      simp [side, huv_ne.symm, hxu, hnadj]
                    · exact False.elim (hno_compl hxu hxv hyu hyv hadj)
            exact hxy_side.trans ih
        have heq := hstep q
        simp [side, huv_ne.symm] at heq
      intro x y hxy
      by_cases hxu : x = u
      · subst hxu
        by_cases hyv : y = v
        · subst hyv; exact hbr_uv
        · have hyu : y ≠ x := (G.ne_of_adj hxy).symm
          rw [Sym2.eq_swap]
          exact hbr_leaf hxy.symm (hleaf_u hyu hyv hxy.symm)
      · by_cases hxv : x = v
        · subst hxv
          by_cases hyu : y = u
          · subst hyu; rw [Sym2.eq_swap]; exact hbr_uv
          · have hyv : y ≠ x := (G.ne_of_adj hxy).symm
            rw [Sym2.eq_swap]
            exact hbr_leaf hxy.symm (hleaf_v hyu hyv hxy.symm)
        · by_cases h : G.Adj x u
          · exact hbr_leaf hxy (hleaf_u hxu hxv h)
          · have h' : G.Adj x v := (hxor x hxu hxv).not_left.mp h
            exact hbr_leaf hxy (hleaf_v hxu hxv h')
    have htree : G.IsTree := ⟨hconn, hacyc⟩
    have hed_close : ∀ x : V, G.edist x u ≤ 1 ∨ G.edist x v ≤ 1 := fun x ↦ by
      by_cases hxu : x = u
      · subst hxu; exact Or.inl (by simp)
      · by_cases hxv : x = v
        · subst hxv; exact Or.inr (by simp)
        · by_cases h : G.Adj x u
          · exact Or.inl (edist_eq_one_iff_adj.mpr h).le
          · have h' : G.Adj x v := (hxor x hxu hxv).not_left.mp h
            exact Or.inr (edist_eq_one_iff_adj.mpr h').le
    have hed_uv : G.edist u v = 1 := edist_eq_one_iff_adj.mpr huv
    have hed : G.ediam ≤ 3 := ediam_le_of_edist_le fun x y ↦ by
      rcases hed_close x with hx | hx <;> rcases hed_close y with hy | hy
      · calc G.edist x y ≤ G.edist x u + G.edist u y := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add hx (SimpleGraph.edist_comm (G := G) ▸ hy)
          _ ≤ 3 := by decide
      · calc G.edist x y ≤ G.edist x u + (G.edist u v + G.edist v y) :=
            SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ 1 + (1 + 1) := add_le_add hx
            (add_le_add hed_uv.le (SimpleGraph.edist_comm (G := G) ▸ hy))
          _ = 3 := by decide
      · calc G.edist x y ≤ G.edist x v + (G.edist v u + G.edist u y) :=
            SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ 1 + (1 + 1) := add_le_add hx
            (add_le_add (SimpleGraph.edist_comm (G := G) ▸ hed_uv.le)
              (SimpleGraph.edist_comm (G := G) ▸ hy))
          _ = 3 := by decide
      · calc G.edist x y ≤ G.edist x v + G.edist v y := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add hx (SimpleGraph.edist_comm (G := G) ▸ hy)
          _ ≤ 3 := by decide
    refine ⟨htree, le_antisymm (ENat.toNat_le_toNat hed (by decide)) ?_⟩
    have hau_ne : a ≠ u := (G.ne_of_adj hua).symm
    have hbv_ne : b ≠ v := (G.ne_of_adj hvb).symm
    have hab_ne : a ≠ b := fun h ↦ by
      subst h
      exact (hxor a hau_ne hav).mp hua.symm hvb.symm
    have hp3 : (Walk.cons hua.symm (Walk.cons huv (Walk.cons hvb Walk.nil))).IsPath := by
      rw [Walk.isPath_def]
      simp [hau_ne, hav, hab_ne, huv_ne, hbu.symm, hbv_ne.symm]
    have hd3 : G.dist a b = 3 := (IsTree.length_eq_dist_of_isPath htree hp3).symm
    exact hd3 ▸ dist_le_diam (ne_top_of_le_ne_top (by decide) hed)

end DoubleStar

end Papers.arxiv_2609_16357
