module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.TensorProduct
public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Combinatorial Group Invariants: Core Definitions

Core definitions for Fernandes, Qureshi, Reis, and Ribas,
*On a class of combinatorial group invariants* (`arXiv:2609.20516`):

* Order multiset `orderMultiset` ($\mathcal{O}(G)$) and order multiplicities `orderCount`.
* Vertex-weighted digraphs `VertexWeightedDigraph`, their isomorphisms, loop-addition, and
  indexed tensor products.
* Cyclic subgroup semi-lattice digraph `cyclicSubgroupDigraph` ($\Lambda(G)$), $p$-power cyclic
  subgroups `pCyclicSubgroups` ($\mathcal{C}_G^{(p)}$), and power-map digraph `powerMapDigraph`
  ($\Gamma_t(G)$).
* Restrictions to power-closed families `sUnionSubgroups` ($\cup A$), `inducedCyclicDigraph`
  ($\Lambda(A)$), `inducedPowerGraph` ($\Gamma(A)$), `inducedPowerMapDigraph` ($\Gamma_t(A)$),
  and `inducedOrderMultiset` ($\mathcal{O}(A)$).
* The six equivalence relations `Rel₁`–`Rel₆` ($\sim_1, \dots, \sim_6$), indexed `RelByIdx`, and
  the partition refinement order `PartitionLe`, `PartitionEq`, `PartitionLt`.
* Compatible systems of generators `IsCompatibleSystem` and hereditary families `IsHereditary`.
* $\alpha$-sets `IsAlphaSetFor` / `IsAlphaSet`, $\alpha$-groups `IsAlphaGroup`, solution counts
  `solCount` ($n_i(S)$) / `rootCount`, and maximal subgroups `maxSubgroups` ($\mu_S$).
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

/-! ### 1. Order Multiset -/

/-- The order multiset $\mathcal{O}(G) = \{\mathrm{ord}(g) : g \in G\}$ of a finite group `G`
(Definition, Section 1, `paper-FQRR-final.tex:124-126`). -/
noncomputable def orderMultiset (G : Type*) [Group G] [Fintype G] : Multiset ℕ :=
  Finset.univ.val.map (orderOf : G → ℕ)

lemma orderMultiset_def (G : Type*) [Group G] [Fintype G] :
    orderMultiset G = Finset.univ.val.map (orderOf : G → ℕ) := by rfl

@[simp]
theorem card_orderMultiset (G : Type*) [Group G] [Fintype G] :
    (orderMultiset G).card = Fintype.card G := by
  simp [orderMultiset_def]

/-- The number `n(G, a)` of elements of order `a` in a finite group `G`. -/
noncomputable def orderCount (G : Type*) [Group G] [Fintype G] (a : ℕ) : ℕ :=
  (orderMultiset G).count a

lemma orderCount_def (G : Type*) [Group G] [Fintype G] (a : ℕ) :
    orderCount G a = (orderMultiset G).count a := by rfl

theorem orderCount_eq_card_filter (G : Type*) [Group G] [Fintype G] (a : ℕ) :
    orderCount G a = (Finset.univ.filter (fun g : G ↦ orderOf g = a)).card := by
  classical
  rw [orderCount_def, orderMultiset_def, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  congr 1
  ext g
  exact eq_comm

theorem orderMultiset_eq_iff_orderCount_eq {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] :
    orderMultiset G = orderMultiset H ↔ ∀ a : ℕ, orderCount G a = orderCount H a := by
  simp only [orderCount_def, Multiset.ext]

theorem orderMultiset_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : orderMultiset G = orderMultiset H := by
  rw [orderMultiset_eq_iff_orderCount_eq]
  intro a
  classical
  rw [orderCount_eq_card_filter, orderCount_eq_card_filter]
  refine Finset.card_bij (fun g _ ↦ e g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [e.orderOf_eq, hg]
  · intro g₁ _ g₂ _ h
    exact e.injective h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e.symm.orderOf_eq, hh]

/-! ### 2. Vertex-Weighted Digraphs -/

/-- A directed graph whose vertices carry natural-number weights. -/
structure VertexWeightedDigraph (V : Type*) where
  /-- The underlying directed graph. -/
  digraph : Digraph V
  /-- The weight assigned to each vertex. -/
  weight : V → ℕ

namespace VertexWeightedDigraph

/-- An isomorphism of vertex-weighted digraphs is a digraph isomorphism preserving vertex
weights. -/
structure Iso {V W : Type*} (D : VertexWeightedDigraph V) (E : VertexWeightedDigraph W) extends
    D.digraph.Iso E.digraph where
  /-- Vertex weights are preserved. -/
  map_weight' : ∀ v : V, E.weight (toEquiv v) = D.weight v

instance {V W : Type*} {D : VertexWeightedDigraph V} {E : VertexWeightedDigraph W} :
    FunLike (Iso D E) V W where
  coe f := f.toEquiv
  coe_injective f g h := by
    cases f; cases g
    congr 1
    exact DFunLike.coe_injective h

@[simp]
theorem Iso.coe_toEquiv {V W : Type*} {D : VertexWeightedDigraph V} {E : VertexWeightedDigraph W}
    (f : Iso D E) (v : V) : f.toEquiv v = f v := by rfl

@[simp]
theorem Iso.coe_toRelIso {V W : Type*} {D : VertexWeightedDigraph V} {E : VertexWeightedDigraph W}
    (f : Iso D E) (v : V) : f.toRelIso v = f v := by rfl

@[simp]
theorem Iso.map_weight {V W : Type*} {D : VertexWeightedDigraph V} {E : VertexWeightedDigraph W}
    (f : Iso D E) (v : V) : E.weight (f v) = D.weight v :=
  f.map_weight' v

@[simp]
theorem Iso.map_rel_iff {V W : Type*} {D : VertexWeightedDigraph V} {E : VertexWeightedDigraph W}
    (f : Iso D E) {u v : V} : E.digraph.Adj (f u) (f v) ↔ D.digraph.Adj u v :=
  f.toRelIso.map_rel_iff

/-- Reflexivity of vertex-weighted digraph isomorphism. -/
def Iso.refl {V : Type*} (D : VertexWeightedDigraph V) : Iso D D where
  toRelIso := RelIso.refl _
  map_weight' _ := rfl

/-- Symmetry of vertex-weighted digraph isomorphism. -/
def Iso.symm {V W : Type*} {D : VertexWeightedDigraph V} {E : VertexWeightedDigraph W}
    (f : Iso D E) : Iso E D where
  toRelIso := f.toRelIso.symm
  map_weight' w := by
    have h := f.map_weight' (f.toEquiv.symm w)
    rw [f.toEquiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of vertex-weighted digraph isomorphism. -/
def Iso.trans {U V W : Type*} {D : VertexWeightedDigraph U} {E : VertexWeightedDigraph V}
    {F : VertexWeightedDigraph W} (f : Iso D E) (g : Iso E F) : Iso D F where
  toRelIso := f.toRelIso.trans g.toRelIso
  map_weight' u := by
    change F.weight (g.toEquiv (f.toEquiv u)) = D.weight u
    rw [g.map_weight', f.map_weight']

@[simp]
theorem Iso.symm_apply_apply {V W : Type*} {D : VertexWeightedDigraph V}
    {E : VertexWeightedDigraph W} (f : Iso D E) (v : V) : f.symm (f v) = v :=
  f.toEquiv.symm_apply_apply v

@[simp]
theorem Iso.apply_symm_apply {V W : Type*} {D : VertexWeightedDigraph V}
    {E : VertexWeightedDigraph W} (f : Iso D E) (w : W) : f (f.symm w) = w :=
  f.toEquiv.apply_symm_apply w

/-- Adding a self-loop at every vertex of a vertex-weighted digraph ($\overline{\mathcal{G}}$). -/
def addLoops {V : Type*} (D : VertexWeightedDigraph V) : VertexWeightedDigraph V where
  digraph := D.digraph ⊔ Digraph.diagDigraph V
  weight := D.weight

lemma addLoops_def {V : Type*} (D : VertexWeightedDigraph V) :
    D.addLoops = ⟨D.digraph ⊔ Digraph.diagDigraph V, D.weight⟩ := by rfl

@[simp]
theorem addLoops_adj {V : Type*} (D : VertexWeightedDigraph V) (u v : V) :
    D.addLoops.digraph.Adj u v ↔ D.digraph.Adj u v ∨ u = v := by
  simp [addLoops_def, Digraph.diagDigraph_adj]

@[simp]
theorem addLoops_weight {V : Type*} (D : VertexWeightedDigraph V) (v : V) :
    D.addLoops.weight v = D.weight v := by rfl

/-- For loopless vertex-weighted digraphs, `D ≅ E ↔ D.addLoops ≅ E.addLoops`. -/
theorem nonempty_iso_iff_addLoops {V W : Type*} {D : VertexWeightedDigraph V}
    {E : VertexWeightedDigraph W} (hD : D.digraph.IsLoopless) (hE : E.digraph.IsLoopless) :
    Nonempty (Iso D E) ↔ Nonempty (Iso D.addLoops E.addLoops) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨⟨f.toEquiv, fun {u v} ↦ ?_⟩, f.map_weight'⟩⟩
    simp only [addLoops_adj]
    exact or_congr f.toRelIso.map_rel_iff f.toEquiv.apply_eq_iff_eq
  · rintro ⟨f⟩
    refine ⟨⟨⟨f.toEquiv, fun {u v} ↦ ?_⟩, f.map_weight'⟩⟩
    have hiff := f.toRelIso.map_rel_iff (a := u) (b := v)
    simp only [addLoops_adj, Iso.coe_toRelIso] at hiff
    constructor
    · intro h
      rcases hiff.mp (Or.inl h) with h' | heq
      · exact h'
      · subst heq; exact (hE (f u) h).elim
    · intro h
      rcases hiff.mpr (Or.inl h) with h' | heq
      · exact h'
      · have huv : u = v := f.toEquiv.injective heq
        subst huv; exact (hD u h).elim

/-- Indexed tensor product $\bigotimes_{i \in \iota} D_i$ of vertex-weighted digraphs with
product vertex weights (Proposition `prop:prime`, Eq. (430)). -/
def piTensorProd {ι : Type*} [Fintype ι] {V : ι → Type*}
    (D : ∀ i, VertexWeightedDigraph (V i)) : VertexWeightedDigraph (∀ i, V i) where
  digraph := ⟨fun f g ↦ ∀ i, (D i).digraph.Adj (f i) (g i)⟩
  weight f := ∏ i, (D i).weight (f i)

lemma piTensorProd_def {ι : Type*} [Fintype ι] {V : ι → Type*}
    (D : ∀ i, VertexWeightedDigraph (V i)) :
    piTensorProd D =
      ⟨⟨fun f g ↦ ∀ i, (D i).digraph.Adj (f i) (g i)⟩, fun f ↦ ∏ i, (D i).weight (f i)⟩ := by
  rfl

@[simp]
theorem piTensorProd_adj {ι : Type*} [Fintype ι] {V : ι → Type*}
    (D : ∀ i, VertexWeightedDigraph (V i)) (f g : ∀ i, V i) :
    (piTensorProd D).digraph.Adj f g ↔ ∀ i, (D i).digraph.Adj (f i) (g i) := by rfl

@[simp]
theorem piTensorProd_weight {ι : Type*} [Fintype ι] {V : ι → Type*}
    (D : ∀ i, VertexWeightedDigraph (V i)) (f : ∀ i, V i) :
    (piTensorProd D).weight f = ∏ i, (D i).weight (f i) := by rfl

/-- Componentwise isomorphisms induce an isomorphism of indexed tensor products. -/
def Iso.piTensorProdMap {ι : Type*} [Fintype ι] {V W : ι → Type*}
    {D : ∀ i, VertexWeightedDigraph (V i)} {E : ∀ i, VertexWeightedDigraph (W i)}
    (f : ∀ i, Iso (D i) (E i)) : Iso (piTensorProd D) (piTensorProd E) where
  toRelIso :=
    { toEquiv := Equiv.piCongrRight (fun i ↦ (f i).toEquiv)
      map_rel_iff' := by
        intro a b
        simp only [piTensorProd_adj, Equiv.piCongrRight_apply]
        exact forall_congr' (fun i ↦ (f i).toRelIso.map_rel_iff) }
  map_weight' a := by
    simp only [piTensorProd_weight, Equiv.piCongrRight_apply]
    exact Finset.prod_congr rfl (fun i _ ↦ (f i).map_weight' (a i))

end VertexWeightedDigraph

/-! ### 3. Cyclic Subgroup Semi-Lattice Digraph, $p$-Subgroups, and Power-Map Digraph -/

/-- The family $\mathcal{C}_G^{(p)}$ of cyclic subgroups of `G` whose order is a power of `p`
(Section 1, `paper-FQRR-final.tex:231`). -/
def pCyclicSubgroups (G : Type*) [Group G] (p : ℕ) : Set (Subgroup G) :=
  {C : Subgroup G | IsCyclic C ∧ ∃ i : ℕ, Nat.card C = p ^ i}

lemma pCyclicSubgroups_def (G : Type*) [Group G] (p : ℕ) :
    pCyclicSubgroups G p = {C : Subgroup G | IsCyclic C ∧ ∃ i : ℕ, Nat.card C = p ^ i} := by rfl

@[simp]
theorem mem_pCyclicSubgroups_iff {G : Type*} [Group G] {p : ℕ} {C : Subgroup G} :
    C ∈ pCyclicSubgroups G p ↔ IsCyclic C ∧ ∃ i : ℕ, Nat.card C = p ^ i := by rfl

theorem pCyclicSubgroups_subset_cyclicSubgroups (G : Type*) [Group G] (p : ℕ) :
    pCyclicSubgroups G p ⊆ Group.cyclicSubgroups G :=
  fun _ h ↦ h.1

theorem bot_mem_pCyclicSubgroups (G : Type*) [Group G] (p : ℕ) :
    (⊥ : Subgroup G) ∈ pCyclicSubgroups G p :=
  ⟨inferInstance, 0, by simp⟩

/-- The cyclic subgroup semi-lattice digraph $\Lambda(G)$: vertices are cyclic subgroups
`Group.cyclicSubgroups G` weighted by `Nat.card`, with directed edge `C₁ → C₂` iff `C₂ < C₁`
(Definition, Section 1, `paper-FQRR-final.tex:133-136`). -/
noncomputable def cyclicSubgroupDigraph (G : Type*) [Group G] :
    VertexWeightedDigraph (Group.cyclicSubgroups G) where
  digraph := ⟨fun C₁ C₂ ↦ C₂.1 < C₁.1⟩
  weight C := Nat.card C.1

lemma cyclicSubgroupDigraph_def (G : Type*) [Group G] :
    cyclicSubgroupDigraph G = ⟨⟨fun C₁ C₂ ↦ C₂.1 < C₁.1⟩, fun C ↦ Nat.card C.1⟩ := by rfl

@[simp]
theorem cyclicSubgroupDigraph_adj {G : Type*} [Group G]
    (C₁ C₂ : Group.cyclicSubgroups G) :
    (cyclicSubgroupDigraph G).digraph.Adj C₁ C₂ ↔ C₂.1 < C₁.1 := by rfl

@[simp]
theorem cyclicSubgroupDigraph_weight {G : Type*} [Group G]
    (C : Group.cyclicSubgroups G) :
    (cyclicSubgroupDigraph G).weight C = Nat.card C.1 := by rfl

theorem cyclicSubgroupDigraph_isLoopless (G : Type*) [Group G] :
    (cyclicSubgroupDigraph G).digraph.IsLoopless :=
  fun C h ↦ lt_irrefl C.1 h

/-- The functional digraph $\Gamma_t(G)$ of the power map $g \mapsto g^t$ ($t \in \mathbb{Z}$)
on a group `G` (Definition, Section 1, `paper-FQRR-final.tex:160-162`). -/
def powerMapDigraph (G : Type*) [Group G] (t : ℤ) : Digraph G where
  Adj g h := h = g ^ t

lemma powerMapDigraph_def (G : Type*) [Group G] (t : ℤ) :
    powerMapDigraph G t = ⟨fun g h ↦ h = g ^ t⟩ := by rfl

@[simp]
theorem powerMapDigraph_adj {G : Type*} [Group G] (t : ℤ) (g h : G) :
    (powerMapDigraph G t).Adj g h ↔ h = g ^ t := by rfl

/-- Isomorphisms of power-map digraphs correspond to bijections commuting with `g ↦ g ^ t`
(Remark `rem:P2-P5`, `paper-FQRR-final.tex:182-184`). -/
theorem nonempty_powerMapDigraph_iso_iff {G H : Type*} [Group G] [Group H] (t : ℤ) :
    Nonempty ((powerMapDigraph G t).Iso (powerMapDigraph H t)) ↔
      ∃ f : G ≃ H, ∀ g : G, f (g ^ t) = (f g) ^ t := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toEquiv, fun g ↦ ?_⟩
    exact (φ.map_rel_iff (a := g) (b := g ^ t)).mpr rfl
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, fun {g₁ g₂} ↦ ?_⟩⟩
    simp only [powerMapDigraph_adj, ← hf g₁, Equiv.apply_eq_iff_eq]

/-! ### 4. Power-Closed Sets and Induced Objects (Subsection 2.1) -/

/-- The union $\cup A = \bigcup_{C \in A} C \subseteq G$ of a family `A` of subgroups
(Definition, Subsection 2.1, `paper-FQRR-final.tex:310-311`). -/
def sUnionSubgroups {G : Type*} [Group G] (A : Set (Subgroup G)) : Set G :=
  ⋃ C ∈ A, (C : Set G)

lemma sUnionSubgroups_def {G : Type*} [Group G] (A : Set (Subgroup G)) :
    sUnionSubgroups A = ⋃ C ∈ A, (C : Set G) := by rfl

@[simp]
theorem mem_sUnionSubgroups_iff {G : Type*} [Group G] {A : Set (Subgroup G)} {g : G} :
    g ∈ sUnionSubgroups A ↔ ∃ C ∈ A, g ∈ C := by
  simp [sUnionSubgroups_def]

/-- The induced vertex-weighted subdigraph $\Lambda(A)$ of $\Lambda(G)$ on a family `A` of
subgroups (Definition, Subsection 2.1 (i), `paper-FQRR-final.tex:314`). -/
noncomputable def inducedCyclicDigraph {G : Type*} [Group G] (A : Set (Subgroup G)) :
    VertexWeightedDigraph A where
  digraph := ⟨fun C₁ C₂ ↦ C₂.1 < C₁.1⟩
  weight C := Nat.card C.1

lemma inducedCyclicDigraph_def {G : Type*} [Group G] (A : Set (Subgroup G)) :
    inducedCyclicDigraph A = ⟨⟨fun C₁ C₂ ↦ C₂.1 < C₁.1⟩, fun C ↦ Nat.card C.1⟩ := by rfl

@[simp]
theorem inducedCyclicDigraph_adj {G : Type*} [Group G] {A : Set (Subgroup G)} (C₁ C₂ : A) :
    (inducedCyclicDigraph A).digraph.Adj C₁ C₂ ↔ C₂.1 < C₁.1 := by rfl

@[simp]
theorem inducedCyclicDigraph_weight {G : Type*} [Group G] {A : Set (Subgroup G)} (C : A) :
    (inducedCyclicDigraph A).weight C = Nat.card C.1 := by rfl

theorem inducedCyclicDigraph_isLoopless {G : Type*} [Group G] (A : Set (Subgroup G)) :
    (inducedCyclicDigraph A).digraph.IsLoopless :=
  fun C h ↦ lt_irrefl C.1 h

/-- The induced power graph $\Gamma(A)$ on $\cup A$
(Definition, Subsection 2.1 (ii), `paper-FQRR-final.tex:315`). -/
def inducedPowerGraph {G : Type*} [Group G] (A : Set (Subgroup G)) :
    SimpleGraph (sUnionSubgroups A) :=
  (Group.powerGraph G).induce (sUnionSubgroups A)

lemma inducedPowerGraph_def {G : Type*} [Group G] (A : Set (Subgroup G)) :
    inducedPowerGraph A = (Group.powerGraph G).induce (sUnionSubgroups A) := by rfl

@[simp]
theorem inducedPowerGraph_adj {G : Type*} [Group G] {A : Set (Subgroup G)}
    (x y : sUnionSubgroups A) :
    (inducedPowerGraph A).Adj x y ↔ (Group.powerGraph G).Adj x.1 y.1 := by rfl

/-- The induced power-map digraph $\Gamma_t(A)$ on $\cup A$
(Definition, Subsection 2.1 (ii), `paper-FQRR-final.tex:315`). -/
def inducedPowerMapDigraph {G : Type*} [Group G] (A : Set (Subgroup G)) (t : ℤ) :
    Digraph (sUnionSubgroups A) :=
  (powerMapDigraph G t).induce (sUnionSubgroups A)

lemma inducedPowerMapDigraph_def {G : Type*} [Group G] (A : Set (Subgroup G)) (t : ℤ) :
    inducedPowerMapDigraph A t = (powerMapDigraph G t).induce (sUnionSubgroups A) := by rfl

@[simp]
theorem inducedPowerMapDigraph_adj {G : Type*} [Group G] {A : Set (Subgroup G)} (t : ℤ)
    (x y : sUnionSubgroups A) :
    (inducedPowerMapDigraph A t).Adj x y ↔ y.1 = x.1 ^ t := by
  simp [inducedPowerMapDigraph_def, Digraph.induce_adj]

/-- The order multiset $\mathcal{O}(A) = \{\mathrm{ord}(g) : g \in \cup A\}$ of a family `A`
(Definition, Subsection 2.1 (iii), `paper-FQRR-final.tex:316-317`). -/
noncomputable def inducedOrderMultiset {G : Type*} [Group G] [Fintype G]
    (A : Set (Subgroup G)) : Multiset ℕ := by
  classical
  exact (Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups A)).val.map (orderOf : G → ℕ)

theorem inducedOrderMultiset_eq_map {G : Type*} [Group G] [Fintype G]
    (A : Set (Subgroup G)) [DecidablePred (· ∈ sUnionSubgroups A)] :
    inducedOrderMultiset A =
      (Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups A)).val.map (orderOf : G → ℕ) := by
  unfold inducedOrderMultiset
  congr 2
  ext g
  simp

/-- Remark (`paper-FQRR-final.tex:324-326`): for $A = \mathcal{C}_G$, $\cup A = G$. -/
@[simp]
theorem sUnionSubgroups_cyclicSubgroups (G : Type*) [Group G] :
    sUnionSubgroups (Group.cyclicSubgroups G) = Set.univ := by
  ext g
  simp only [mem_sUnionSubgroups_iff, Set.mem_univ, iff_true]
  exact ⟨Subgroup.zpowers g, Group.zpowers_mem_cyclicSubgroups g, Subgroup.mem_zpowers g⟩

/-- Remark (`paper-FQRR-final.tex:324-326`): $\Lambda(\mathcal{C}_G) = \Lambda(G)$. -/
theorem inducedCyclicDigraph_cyclicSubgroups (G : Type*) [Group G] :
    inducedCyclicDigraph (Group.cyclicSubgroups G) = cyclicSubgroupDigraph G := by rfl

/-- Remark (`paper-FQRR-final.tex:324-326`): $\mathcal{O}(\mathcal{C}_G) = \mathcal{O}(G)$. -/
theorem inducedOrderMultiset_cyclicSubgroups (G : Type*) [Group G] [Fintype G] :
    inducedOrderMultiset (Group.cyclicSubgroups G) = orderMultiset G := by
  classical
  rw [inducedOrderMultiset_eq_map, orderMultiset_def]
  congr 2
  ext g
  simp [sUnionSubgroups_cyclicSubgroups]

/-- Canonical equivalence between `sUnionSubgroups (Group.cyclicSubgroups G)` and `G`. -/
def sUnionCyclicSubgroupsEquiv (G : Type*) [Group G] :
    sUnionSubgroups (Group.cyclicSubgroups G) ≃ G where
  toFun x := x.1
  invFun g := ⟨g, by rw [sUnionSubgroups_cyclicSubgroups]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Remark (`paper-FQRR-final.tex:324-326`): $\Gamma(\mathcal{C}_G) \cong \Gamma(G)$. -/
def inducedPowerGraphCyclicSubgroupsIso (G : Type*) [Group G] :
    inducedPowerGraph (Group.cyclicSubgroups G) ≃g Group.powerGraph G where
  toEquiv := sUnionCyclicSubgroupsEquiv G
  map_rel_iff' := Iff.rfl

/-- Remark (`paper-FQRR-final.tex:324-326`): $\Gamma_t(\mathcal{C}_G) \cong \Gamma_t(G)$. -/
def inducedPowerMapDigraphCyclicSubgroupsIso (G : Type*) [Group G] (t : ℤ) :
    (inducedPowerMapDigraph (Group.cyclicSubgroups G) t).Iso (powerMapDigraph G t) where
  toEquiv := sUnionCyclicSubgroupsEquiv G
  map_rel_iff' := by
    intro x y
    simp [sUnionCyclicSubgroupsEquiv]

/-- `sUnionSubgroups A` is power-closed: if `g ∈ ∪A` then `g ^ t ∈ ∪A` for all `t : ℤ`
(`paper-FQRR-final.tex:322`). -/
theorem zpow_mem_sUnionSubgroups {G : Type*} [Group G] {A : Set (Subgroup G)}
    {g : G} (hg : g ∈ sUnionSubgroups A) (t : ℤ) : g ^ t ∈ sUnionSubgroups A := by
  rcases mem_sUnionSubgroups_iff.mp hg with ⟨C, hCA, hgC⟩
  exact mem_sUnionSubgroups_iff.mpr ⟨C, hCA, C.zpow_mem hgC t⟩

theorem pow_mem_sUnionSubgroups {G : Type*} [Group G] {A : Set (Subgroup G)}
    {g : G} (hg : g ∈ sUnionSubgroups A) (n : ℕ) : g ^ n ∈ sUnionSubgroups A := by
  rcases mem_sUnionSubgroups_iff.mp hg with ⟨C, hCA, hgC⟩
  exact mem_sUnionSubgroups_iff.mpr ⟨C, hCA, C.pow_mem hgC n⟩

/-! ### 5. The Six Equivalence Relations and Partition Refinement Order -/

/-- Relation $\sim_1$: ordinary group isomorphism $G \cong H$ (`paper-FQRR-final.tex:173`). -/
def Rel₁ (G H : Type*) [Group G] [Group H] : Prop :=
  Nonempty (G ≃* H)

theorem rel₁_iff {G H : Type*} [Group G] [Group H] : Rel₁ G H ↔ Nonempty (G ≃* H) := by rfl

/-- Relation $\sim_2$: existence of a bijection $\varphi : G \to H$ satisfying
$\varphi(g^t) = \varphi(g)^t$ for all $g \in G$ and $t \in \mathbb{Z}$
(`paper-FQRR-final.tex:174`). -/
def Rel₂ (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ φ : G ≃ H, ∀ (g : G) (t : ℤ), φ (g ^ t) = (φ g) ^ t

theorem rel₂_iff {G H : Type*} [Group G] [Group H] :
    Rel₂ G H ↔ ∃ φ : G ≃ H, ∀ (g : G) (t : ℤ), φ (g ^ t) = (φ g) ^ t := by rfl

/-- Relation $\sim_3$: $\Lambda(G) \cong \Lambda(H)$ as vertex-weighted digraphs
(`paper-FQRR-final.tex:175`). -/
def Rel₃ (G H : Type*) [Group G] [Group H] : Prop :=
  Nonempty ((cyclicSubgroupDigraph G).Iso (cyclicSubgroupDigraph H))

theorem rel₃_iff {G H : Type*} [Group G] [Group H] :
    Rel₃ G H ↔ Nonempty ((cyclicSubgroupDigraph G).Iso (cyclicSubgroupDigraph H)) := by rfl

/-- Relation $\sim_4$: $\Gamma(G) \cong \Gamma(H)$ as simple graphs
(`paper-FQRR-final.tex:176`). -/
def Rel₄ (G H : Type*) [Group G] [Group H] : Prop :=
  Nonempty (Group.powerGraph G ≃g Group.powerGraph H)

theorem rel₄_iff {G H : Type*} [Group G] [Group H] :
    Rel₄ G H ↔ Nonempty (Group.powerGraph G ≃g Group.powerGraph H) := by rfl

/-- Relation $\sim_5$: $\Gamma_t(G) \cong \Gamma_t(H)$ for all $t \in \mathbb{Z}$
(`paper-FQRR-final.tex:177`). -/
def Rel₅ (G H : Type*) [Group G] [Group H] : Prop :=
  ∀ t : ℤ, Nonempty ((powerMapDigraph G t).Iso (powerMapDigraph H t))

theorem rel₅_iff {G H : Type*} [Group G] [Group H] :
    Rel₅ G H ↔ ∀ t : ℤ, Nonempty ((powerMapDigraph G t).Iso (powerMapDigraph H t)) := by rfl

/-- Relation $\sim_6$: $\mathcal{O}(G) = \mathcal{O}(H)$ (`paper-FQRR-final.tex:178`). -/
def Rel₆ (G H : Type*) [Group G] [Fintype G] [Group H] [Fintype H] : Prop :=
  orderMultiset G = orderMultiset H

theorem rel₆_iff {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    Rel₆ G H ↔ orderMultiset G = orderMultiset H := by rfl

/-- Indexed access to $\sim_j$ for $1 \le j \le 6$. -/
def RelByIdx (j : ℕ) (G H : Type*) [Group G] [Fintype G] [Group H] [Fintype H] : Prop :=
  match j with
  | 1 => Rel₁ G H
  | 2 => Rel₂ G H
  | 3 => Rel₃ G H
  | 4 => Rel₄ G H
  | 5 => Rel₅ G H
  | 6 => Rel₆ G H
  | _ => False

@[simp] theorem relByIdx_one {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    RelByIdx 1 G H ↔ Rel₁ G H := by rfl
@[simp] theorem relByIdx_two {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    RelByIdx 2 G H ↔ Rel₂ G H := by rfl
@[simp] theorem relByIdx_three {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    RelByIdx 3 G H ↔ Rel₃ G H := by rfl
@[simp] theorem relByIdx_four {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    RelByIdx 4 G H ↔ Rel₄ G H := by rfl
@[simp] theorem relByIdx_five {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    RelByIdx 5 G H ↔ Rel₅ G H := by rfl
@[simp] theorem relByIdx_six {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] :
    RelByIdx 6 G H ↔ Rel₆ G H := by rfl

/-- Remark `rem:P2-P5` (`paper-FQRR-final.tex:182-184`): characterization of $\sim_5$ in terms of
per-$t$ power-preserving bijections. -/
theorem rel₅_iff_forall_equiv_zpow {G H : Type*} [Group G] [Group H] :
    Rel₅ G H ↔ ∀ t : ℤ, ∃ f : G ≃ H, ∀ g : G, f (g ^ t) = (f g) ^ t :=
  forall_congr' (fun t ↦ nonempty_powerMapDigraph_iso_iff t)

/-- Reflexivity of `Rel₁`–`Rel₆`. -/
theorem rel₁_refl (G : Type*) [Group G] : Rel₁ G G := ⟨MulEquiv.refl G⟩

theorem rel₂_refl (G : Type*) [Group G] : Rel₂ G G := ⟨Equiv.refl G, fun _ _ ↦ rfl⟩

theorem rel₃_refl (G : Type*) [Group G] : Rel₃ G G :=
  ⟨VertexWeightedDigraph.Iso.refl _⟩

theorem rel₄_refl (G : Type*) [Group G] : Rel₄ G G := ⟨SimpleGraph.Iso.refl⟩

theorem rel₅_refl (G : Type*) [Group G] : Rel₅ G G := fun _ ↦ ⟨RelIso.refl _⟩

theorem rel₆_refl (G : Type*) [Group G] [Fintype G] : Rel₆ G G := by rfl

theorem relByIdx_refl {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (G : Type*) [Group G] [Fintype G] :
    RelByIdx j G G := by
  interval_cases j
  · exact rel₁_refl G
  · exact rel₂_refl G
  · exact rel₃_refl G
  · exact rel₄_refl G
  · exact rel₅_refl G
  · exact rel₆_refl G

/-- Symmetry of `Rel₁`–`Rel₆`. -/
theorem rel₁_symm {G H : Type*} [Group G] [Group H] (h : Rel₁ G H) : Rel₁ H G :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem rel₂_symm {G H : Type*} [Group G] [Group H] (h : Rel₂ G H) : Rel₂ H G := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ.symm, fun x t ↦ ?_⟩
  apply φ.injective
  rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]

theorem rel₃_symm {G H : Type*} [Group G] [Group H] (h : Rel₃ G H) : Rel₃ H G :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem rel₄_symm {G H : Type*} [Group G] [Group H] (h : Rel₄ G H) : Rel₄ H G :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem rel₅_symm {G H : Type*} [Group G] [Group H] (h : Rel₅ G H) : Rel₅ H G :=
  fun t ↦ let ⟨e⟩ := h t; ⟨e.symm⟩

theorem rel₆_symm {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (h : Rel₆ G H) : Rel₆ H G := h.symm

/-- Transitivity of `Rel₁`–`Rel₆`. -/
theorem rel₁_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (h₁ : Rel₁ G H) (h₂ : Rel₁ H K) : Rel₁ G K :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

theorem rel₂_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (h₁ : Rel₂ G H) (h₂ : Rel₂ H K) : Rel₂ G K := by
  rcases h₁ with ⟨φ₁, hφ₁⟩
  rcases h₂ with ⟨φ₂, hφ₂⟩
  exact ⟨φ₁.trans φ₂, fun g t ↦ by simp [hφ₁, hφ₂]⟩

theorem rel₃_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (h₁ : Rel₃ G H) (h₂ : Rel₃ H K) : Rel₃ G K :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

theorem rel₄_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (h₁ : Rel₄ G H) (h₂ : Rel₄ H K) : Rel₄ G K :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

theorem rel₅_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (h₁ : Rel₅ G H) (h₂ : Rel₅ H K) : Rel₅ G K :=
  fun t ↦ let ⟨e₁⟩ := h₁ t; let ⟨e₂⟩ := h₂ t; ⟨e₁.trans e₂⟩

theorem rel₆_trans {G H K : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    [Group K] [Fintype K] (h₁ : Rel₆ G H) (h₂ : Rel₆ H K) : Rel₆ G K :=
  h₁.trans h₂

/-- Group isomorphism implies all other relations (`P₁ ≤ Pⱼ`). -/
theorem rel₁_imp_rel₂ {G H : Type*} [Group G] [Group H] (h : Rel₁ G H) : Rel₂ G H := by
  rcases h with ⟨e⟩
  exact ⟨e.toEquiv, fun g t ↦ map_zpow e g t⟩

theorem rel₁_imp_rel₃ {G H : Type*} [Group G] [Group H] (h : Rel₁ G H) : Rel₃ G H := by
  rcases h with ⟨e⟩
  let mapSub : Group.cyclicSubgroups G ≃ Group.cyclicSubgroups H :=
    { toFun := fun C ↦ ⟨C.1.map e.toMonoidHom, by
        have : IsCyclic C.1 := C.2
        exact isCyclic_of_surjective (e.subgroupMap C.1) (e.subgroupMap C.1).surjective⟩
      invFun := fun D ↦ ⟨D.1.map e.symm.toMonoidHom, by
        have : IsCyclic D.1 := D.2
        exact isCyclic_of_surjective (e.symm.subgroupMap D.1)
          (e.symm.subgroupMap D.1).surjective⟩
      left_inv := fun C ↦ Subtype.ext (by ext x; simp)
      right_inv := fun D ↦ Subtype.ext (by ext y; simp) }
  refine ⟨⟨⟨mapSub, fun {C₁ C₂} ↦ ?_⟩, fun C ↦ ?_⟩⟩
  · simp only [cyclicSubgroupDigraph_adj, mapSub, Equiv.coe_fn_mk]
    constructor
    · intro hlt
      exact lt_of_le_of_ne
        (fun x hx ↦ by
          have := hlt.le (Subgroup.mem_map_of_mem _ hx)
          rcases Subgroup.mem_map.mp this with ⟨y, hy, hyx⟩
          exact e.injective hyx ▸ hy)
        (fun heq ↦ hlt.ne (by rw [heq]))
    · intro hlt
      exact lt_of_le_of_ne (Subgroup.map_mono hlt.le) (fun heq ↦ hlt.ne (by
        ext x
        have hx : e x ∈ C₂.1.map e.toMonoidHom ↔ e x ∈ C₁.1.map e.toMonoidHom := by rw [heq]
        simpa using hx))
  · simp only [cyclicSubgroupDigraph_weight, mapSub, Equiv.coe_fn_mk]
    exact Nat.card_congr (e.subgroupMap C.1).toEquiv.symm

theorem rel₁_imp_rel₄ {G H : Type*} [Group G] [Group H] (h : Rel₁ G H) : Rel₄ G H :=
  let ⟨e⟩ := h; ⟨e.powerGraphIso⟩

theorem rel₁_imp_rel₅ {G H : Type*} [Group G] [Group H] (h : Rel₁ G H) : Rel₅ G H := by
  rw [rel₅_iff_forall_equiv_zpow]
  rcases h with ⟨e⟩
  exact fun t ↦ ⟨e.toEquiv, fun g ↦ map_zpow e g t⟩

theorem rel₁_imp_rel₆ {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (h : Rel₁ G H) : Rel₆ G H :=
  let ⟨e⟩ := h; orderMultiset_congr e

theorem relByIdx_congr {j : ℕ} {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁]
    [Group G₂] [Fintype G₂] [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    (eG : G₁ ≃* G₂) (eH : H₁ ≃* H₂) :
    RelByIdx j G₁ H₁ ↔ RelByIdx j G₂ H₂ := by
  cases j with
  | zero => exact Iff.rfl
  | succ n =>
    rcases n with _ | _ | _ | _ | _ | _ | _
    · exact ⟨fun h ↦ rel₁_trans (rel₁_symm ⟨eG⟩) (rel₁_trans h ⟨eH⟩),
        fun h ↦ rel₁_trans ⟨eG⟩ (rel₁_trans h (rel₁_symm ⟨eH⟩))⟩
    · exact ⟨fun h ↦ rel₂_trans (rel₁_imp_rel₂ ⟨eG.symm⟩) (rel₂_trans h (rel₁_imp_rel₂ ⟨eH⟩)),
        fun h ↦ rel₂_trans (rel₁_imp_rel₂ ⟨eG⟩) (rel₂_trans h (rel₁_imp_rel₂ ⟨eH.symm⟩))⟩
    · exact ⟨fun h ↦ rel₃_trans (rel₁_imp_rel₃ ⟨eG.symm⟩) (rel₃_trans h (rel₁_imp_rel₃ ⟨eH⟩)),
        fun h ↦ rel₃_trans (rel₁_imp_rel₃ ⟨eG⟩) (rel₃_trans h (rel₁_imp_rel₃ ⟨eH.symm⟩))⟩
    · exact ⟨fun h ↦ rel₄_trans (rel₁_imp_rel₄ ⟨eG.symm⟩) (rel₄_trans h (rel₁_imp_rel₄ ⟨eH⟩)),
        fun h ↦ rel₄_trans (rel₁_imp_rel₄ ⟨eG⟩) (rel₄_trans h (rel₁_imp_rel₄ ⟨eH.symm⟩))⟩
    · exact ⟨fun h ↦ rel₅_trans (rel₁_imp_rel₅ ⟨eG.symm⟩) (rel₅_trans h (rel₁_imp_rel₅ ⟨eH⟩)),
        fun h ↦ rel₅_trans (rel₁_imp_rel₅ ⟨eG⟩) (rel₅_trans h (rel₁_imp_rel₅ ⟨eH.symm⟩))⟩
    · exact ⟨fun h ↦ rel₆_trans (rel₁_imp_rel₆ ⟨eG.symm⟩) (rel₆_trans h (rel₁_imp_rel₆ ⟨eH⟩)),
        fun h ↦ rel₆_trans (rel₁_imp_rel₆ ⟨eG⟩) (rel₆_trans h (rel₁_imp_rel₆ ⟨eH.symm⟩))⟩
    · exact Iff.rfl

/-- `PartitionLe K j k` asserts $P_j \le P_k$ on a class `K` of finite groups:
for all $G, H \in K$, $G \sim_j H \implies G \sim_k H$ (`paper-FQRR-final.tex:188`). -/
def PartitionLe.{u} (K : ∀ (G : Type u) [Group G] [Fintype G], Prop) (j k : ℕ) : Prop :=
  ∀ (G H : Type u) [Group G] [Fintype G] [Group H] [Fintype H],
    K G → K H → RelByIdx j G H → RelByIdx k G H

theorem partitionLe_iff.{u} {K : ∀ (G : Type u) [Group G] [Fintype G], Prop} {j k : ℕ} :
    PartitionLe.{u} K j k ↔
      ∀ (G H : Type u) [Group G] [Fintype G] [Group H] [Fintype H],
        K G → K H → RelByIdx j G H → RelByIdx k G H := by rfl

/-- `PartitionEq K j k` asserts $P_j = P_k$ on a class `K` of finite groups. -/
def PartitionEq.{u} (K : ∀ (G : Type u) [Group G] [Fintype G], Prop) (j k : ℕ) : Prop :=
  PartitionLe.{u} K j k ∧ PartitionLe.{u} K k j

theorem partitionEq_iff.{u} {K : ∀ (G : Type u) [Group G] [Fintype G], Prop} {j k : ℕ} :
    PartitionEq.{u} K j k ↔ PartitionLe.{u} K j k ∧ PartitionLe.{u} K k j := by rfl

/-- `PartitionLt K j k` asserts $P_j < P_k$ on a class `K` of finite groups. -/
def PartitionLt.{u} (K : ∀ (G : Type u) [Group G] [Fintype G], Prop) (j k : ℕ) : Prop :=
  PartitionLe.{u} K j k ∧ ¬ PartitionLe.{u} K k j

theorem partitionLt_iff.{u} {K : ∀ (G : Type u) [Group G] [Fintype G], Prop} {j k : ℕ} :
    PartitionLt.{u} K j k ↔ PartitionLe.{u} K j k ∧ ¬ PartitionLe.{u} K k j := by rfl

/-- The class of all finite groups (in universe `u`). -/
@[nolint unusedArguments]
def AllFiniteGroups.{u} (G : Type u) [Group G] [Fintype G] : Prop := True

@[simp]
theorem allFiniteGroups_iff.{u} (G : Type u) [Group G] [Fintype G] :
    AllFiniteGroups.{u} G ↔ True := by rfl

/-- The class of finite nilpotent groups (in universe `u`). -/
@[nolint unusedArguments]
def FiniteNilpotentGroups.{u} (G : Type u) [Group G] [Fintype G] : Prop := Group.IsNilpotent G

@[simp]
theorem finiteNilpotentGroups_iff.{u} (G : Type u) [Group G] [Fintype G] :
    FiniteNilpotentGroups.{u} G ↔ Group.IsNilpotent G := by rfl

/-! ### 6. Compatible Systems of Generators and Hereditary Families (Section 2) -/

/-- A subset $S \subseteq G$ is a compatible system of generators for a nonempty family
$\mathcal{F} \subseteq \mathcal{C}_G$ if each $C \in \mathcal{F}$ has a unique generator in $S$,
every $g \in S$ generates a member of $\mathcal{F}$, and
$g_1^{|C_1|/|C_1 \cap C_2|} = g_2^{|C_2|/|C_1 \cap C_2|}$ for all $g_1, g_2 \in S$
(Definition, Section 2, `paper-FQRR-final.tex:250-253`). -/
def IsCompatibleSystem {G : Type*} [Group G] (F : Set (Subgroup G)) (S : Set G) : Prop :=
  F.Nonempty ∧
  (∀ g ∈ S, Subgroup.zpowers g ∈ F) ∧
  (∀ C ∈ F, ∃! g ∈ S, Subgroup.zpowers g = C) ∧
  (∀ g₁ ∈ S, ∀ g₂ ∈ S,
    g₁ ^ (Nat.card (Subgroup.zpowers g₁) /
          Nat.card (Subgroup.zpowers g₁ ⊓ Subgroup.zpowers g₂ : Subgroup G)) =
    g₂ ^ (Nat.card (Subgroup.zpowers g₂) /
          Nat.card (Subgroup.zpowers g₁ ⊓ Subgroup.zpowers g₂ : Subgroup G)))

theorem isCompatibleSystem_iff {G : Type*} [Group G] {F : Set (Subgroup G)} {S : Set G} :
    IsCompatibleSystem F S ↔
      F.Nonempty ∧
      (∀ g ∈ S, Subgroup.zpowers g ∈ F) ∧
      (∀ C ∈ F, ∃! g ∈ S, Subgroup.zpowers g = C) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S,
        g₁ ^ (Nat.card (Subgroup.zpowers g₁) /
              Nat.card (Subgroup.zpowers g₁ ⊓ Subgroup.zpowers g₂ : Subgroup G)) =
        g₂ ^ (Nat.card (Subgroup.zpowers g₂) /
              Nat.card (Subgroup.zpowers g₁ ⊓ Subgroup.zpowers g₂ : Subgroup G))) := by rfl

/-- A compatible system of generators for the full group `G` (`paper-FQRR-final.tex:252`). -/
def IsCompatibleSystemForGroup (G : Type*) [Group G] (S : Set G) : Prop :=
  IsCompatibleSystem (Group.cyclicSubgroups G) S

theorem isCompatibleSystemForGroup_iff {G : Type*} [Group G] {S : Set G} :
    IsCompatibleSystemForGroup G S ↔ IsCompatibleSystem (Group.cyclicSubgroups G) S := by rfl

/-- A nonempty subset $S \subseteq \mathcal{C}_G$ is hereditary if it is closed under taking
subgroups (Definition, Section 2, `paper-FQRR-final.tex:261-263`). -/
def IsHereditary {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  S.Nonempty ∧ S ⊆ Group.cyclicSubgroups G ∧ ∀ C ∈ S, ∀ C₀ : Subgroup G, C₀ ≤ C → C₀ ∈ S

theorem isHereditary_iff {G : Type*} [Group G] {S : Set (Subgroup G)} :
    IsHereditary S ↔
      S.Nonempty ∧ S ⊆ Group.cyclicSubgroups G ∧
        ∀ C ∈ S, ∀ C₀ : Subgroup G, C₀ ≤ C → C₀ ∈ S := by rfl

theorem bot_mem_of_isHereditary {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hS : IsHereditary S) : (⊥ : Subgroup G) ∈ S := by
  rcases hS.1 with ⟨C, hC⟩
  exact hS.2.2 C hC ⊥ bot_le

/-! ### 7. $\alpha$-Sets, $\alpha$-Groups, and Maximal Subgroups (Section 5) -/

/-- The number $n_i(S) = \#\{x \in \cup S : x^{p^i} = 1_G\}$
(Definition `def:alpha`, `paper-FQRR-final.tex:710`). -/
noncomputable def solCount {G : Type*} [Group G] [Fintype G]
    (p i : ℕ) (S : Set (Subgroup G)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ x ^ (p ^ i) = 1)).card

/-- The number $\#\{x \in \cup S : x^{p^i} = g\}$ of $p^i$-th roots of $g$ in $\cup S$. -/
noncomputable def rootCount {G : Type*} [Group G] [Fintype G]
    (p i : ℕ) (S : Set (Subgroup G)) (g : G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ x ^ (p ^ i) = g)).card

theorem rootCount_one {G : Type*} [Group G] [Fintype G]
    (p i : ℕ) (S : Set (Subgroup G)) :
    rootCount p i S 1 = solCount p i S := by rfl

theorem solCount_eq_card_filter {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (p i : ℕ) (S : Set (Subgroup G)) [DecidablePred (· ∈ sUnionSubgroups S)] :
    solCount p i S =
      (Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ x ^ (p ^ i) = 1)).card := by
  unfold solCount
  congr 1
  ext x
  simp

theorem rootCount_eq_card_filter {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (p i : ℕ) (S : Set (Subgroup G)) (g : G) [DecidablePred (· ∈ sUnionSubgroups S)] :
    rootCount p i S g =
      (Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ x ^ (p ^ i) = g)).card := by
  unfold rootCount
  congr 1
  ext x
  simp

/-- `S` is an $\alpha$-set with respect to the prime divisor `p` of `#G`
(Definition `def:alpha`, `paper-FQRR-final.tex:703-711`). -/
def IsAlphaSetFor {G : Type*} [Group G] [Fintype G] (p : ℕ) (S : Set (Subgroup G)) : Prop :=
  p.Prime ∧ p ∣ Fintype.card G ∧ IsHereditary S ∧ S ⊆ pCyclicSubgroups G p ∧
    ∀ i : ℕ, 1 ≤ i → ∀ g ∈ sUnionSubgroups S,
      rootCount p i S g = 0 ∨ rootCount p i S g = solCount p i S

theorem isAlphaSetFor_iff {G : Type*} [Group G] [Fintype G] {p : ℕ} {S : Set (Subgroup G)} :
    IsAlphaSetFor p S ↔
      p.Prime ∧ p ∣ Fintype.card G ∧ IsHereditary S ∧ S ⊆ pCyclicSubgroups G p ∧
        ∀ i : ℕ, 1 ≤ i → ∀ g ∈ sUnionSubgroups S,
          rootCount p i S g = 0 ∨ rootCount p i S g = solCount p i S := by rfl

/-- `S` is an $\alpha$-set (`paper-FQRR-final.tex:704-711`). -/
def IsAlphaSet {G : Type*} [Group G] [Fintype G] (S : Set (Subgroup G)) : Prop :=
  ∃ p : ℕ, IsAlphaSetFor p S

theorem isAlphaSet_iff {G : Type*} [Group G] [Fintype G] {S : Set (Subgroup G)} :
    IsAlphaSet S ↔ ∃ p : ℕ, IsAlphaSetFor p S := by rfl

/-- A finite group `G` is an $\alpha$-group if $\mathcal{C}_G^{(p)}$ is an $\alpha$-set for
every prime divisor `p` of `#G` (Definition `def:alpha`, `paper-FQRR-final.tex:712`). -/
def IsAlphaGroup (G : Type*) [Group G] [Fintype G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → IsAlphaSetFor p (pCyclicSubgroups G p)

theorem isAlphaGroup_iff {G : Type*} [Group G] [Fintype G] :
    IsAlphaGroup G ↔
      ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → IsAlphaSetFor p (pCyclicSubgroups G p) := by rfl

/-- The class of finite nilpotent $\alpha$-groups (in universe `u`). -/
def FiniteNilpotentAlphaGroups.{u} (G : Type u) [Group G] [Fintype G] : Prop :=
  Group.IsNilpotent G ∧ IsAlphaGroup G

@[simp]
theorem finiteNilpotentAlphaGroups_iff.{u} (G : Type u) [Group G] [Fintype G] :
    FiniteNilpotentAlphaGroups.{u} G ↔ Group.IsNilpotent G ∧ IsAlphaGroup G := by rfl

/-- The set $\mu_S$ of maximal elements of $S \subseteq \mathcal{C}_G$ with respect to inclusion
(Definition, Section 5, `paper-FQRR-final.tex:742-744`). -/
def maxSubgroups {G : Type*} [Group G] (S : Set (Subgroup G)) : Set (Subgroup G) :=
  {C : Subgroup G | Maximal (· ∈ S) C}

lemma maxSubgroups_def {G : Type*} [Group G] (S : Set (Subgroup G)) :
    maxSubgroups S = {C : Subgroup G | Maximal (· ∈ S) C} := by rfl

@[simp]
theorem mem_maxSubgroups_iff {G : Type*} [Group G] {S : Set (Subgroup G)} {C : Subgroup G} :
    C ∈ maxSubgroups S ↔ C ∈ S ∧ ∀ D ∈ S, C ≤ D → D ≤ C := by rfl

theorem maxSubgroups_subset {G : Type*} [Group G] (S : Set (Subgroup G)) :
    maxSubgroups S ⊆ S :=
  fun _ h ↦ h.1

private theorem isAlphaGroup_of_mulEquiv {A B : Type*} [Group A] [Fintype A]
    [Group B] [Fintype B] (f : A ≃* B) (hA : IsAlphaGroup A) : IsAlphaGroup B := by
  intro p hp hpB
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr f.toEquiv
  have hpA : p ∣ Fintype.card A := hcard ▸ hpB
  obtain ⟨_, _, _, _, hroot⟩ := hA p hp hpA
  have hmemU : ∀ b : B, b ∈ sUnionSubgroups (pCyclicSubgroups B p) ↔
      f.symm b ∈ sUnionSubgroups (pCyclicSubgroups A p) := by
    intro b
    simp only [mem_sUnionSubgroups_iff, mem_pCyclicSubgroups_iff]
    constructor
    · rintro ⟨C, ⟨hCyc, i, hCi⟩, hbC⟩
      refine ⟨C.map f.symm.toMonoidHom, ⟨?_, i, ?_⟩, Subgroup.mem_map_of_mem _ hbC⟩
      · have : IsCyclic C := hCyc
        exact isCyclic_of_surjective (f.symm.subgroupMap C) (f.symm.subgroupMap C).surjective
      · rw [← hCi]
        exact Nat.card_congr (f.symm.subgroupMap C).toEquiv.symm
    · rintro ⟨C, ⟨hCyc, i, hCi⟩, hbC⟩
      refine ⟨C.map f.toMonoidHom, ⟨?_, i, ?_⟩, ?_⟩
      · have : IsCyclic C := hCyc
        exact isCyclic_of_surjective (f.subgroupMap C) (f.subgroupMap C).surjective
      · rw [← hCi]
        exact Nat.card_congr (f.subgroupMap C).toEquiv.symm
      · simpa using Subgroup.mem_map_of_mem f.toMonoidHom hbC
  have hrootEq : ∀ (i : ℕ) (b : B),
      rootCount p i (pCyclicSubgroups B p) b =
        rootCount p i (pCyclicSubgroups A p) (f.symm b) := by
    intro i b
    classical
    rw [rootCount_eq_card_filter, rootCount_eq_card_filter]
    refine Finset.card_bij (fun x _ ↦ f.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨(hmemU x).mp hx.1, by rw [← map_pow, hx.2]⟩
    · intro x₁ _ x₂ _ h; exact f.symm.injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨f a, ?_, f.symm_apply_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hmemU (f a)).mpr (by simpa using ha.1), ?_⟩
      apply f.symm.injective
      rw [map_pow, f.symm_apply_apply, ha.2]
  refine ⟨hp, hpB, ⟨⟨⊥, bot_mem_pCyclicSubgroups B p⟩,
    pCyclicSubgroups_subset_cyclicSubgroups B p, ?_⟩, Set.Subset.rfl, ?_⟩
  · intro C hC C₀ hle
    have : IsCyclic C := hC.1
    rcases hC.2 with ⟨i, hi⟩
    have hC₀_cyc : IsCyclic C₀ := isCyclic_of_le hle
    have hdvd : Nat.card C₀ ∣ p ^ i := hi ▸ Subgroup.card_dvd_of_le hle
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, _, hj⟩
    exact ⟨hC₀_cyc, j, hj⟩
  · intro i hi b hb
    rw [hrootEq i b, ← rootCount_one, hrootEq i 1, map_one, rootCount_one]
    exact hroot i hi (f.symm b) ((hmemU b).mp hb)

theorem isAlphaGroup_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : IsAlphaGroup G ↔ IsAlphaGroup H :=
  ⟨isAlphaGroup_of_mulEquiv e, isAlphaGroup_of_mulEquiv e.symm⟩

end Papers.arxiv_2609_20516
