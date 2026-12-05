module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.InducedForest.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2608_17350.Bipyramid
public import Papers.arxiv_2608_17350.GadgetProfile

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Explicit 31-Vertex Triangulated Seed and Facial Ports

Formalizes the `31`-vertex substituted core graph $H = X(B, Q)$ (`abSeedCoreGraph`) and
its sphere-triangulated completion $T = H + \{\{6, 12\}, \{6, 20\}\}$ (`abSeedGraph`),
the explicit `58`-face triangular spherical rotation system (`abSeedRotation`),
topological and maximal planarity of $T$, the exact induced-forest number $a(H) = a(T) = 15$ with
the `15`-vertex induced-path witness $W$ (`abSeedPathWitness`,
`abSeedPathIso`), the degree multiset $4^1\,5^{17}\,6^6\,7^7$ with unique degree-`4`
vertex `4`, and the vertex-disjoint facial port triangles $P = (0, 4, 6)$ (`abPortP`)
and $R = (2, 19, 24)$ (`abPortR`) used in the annular amplification family $M_k$.

## Main declarations

* **Substituted core $H$ and triangulated seed $T$**:
  `Papers.arxiv_2608_17350.abBaseMap`, `Papers.arxiv_2608_17350.abCopy1Map`,
  `Papers.arxiv_2608_17350.abCopy2Map`,
  `Papers.arxiv_2608_17350.abSeedCoreGraph`, `Papers.arxiv_2608_17350.abBaseGraphEmbed`,
  `Papers.arxiv_2608_17350.abCopy1GraphEmbed`,
  `Papers.arxiv_2608_17350.abCopy2GraphEmbed`,
  `Papers.arxiv_2608_17350.card_edgeFinset_abSeedCoreGraph`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abSeedCoreGraph`,
  `Papers.arxiv_2608_17350.connected_abSeedCoreGraph`,
  `Papers.arxiv_2608_17350.not_adj_abSeedCoreGraph_6_12`,
  `Papers.arxiv_2608_17350.not_adj_abSeedCoreGraph_6_20`,
  `Papers.arxiv_2608_17350.abSeedGraph`,
  `Papers.arxiv_2608_17350.abSeedCoreGraph_le_abSeedGraph`,
  `Papers.arxiv_2608_17350.card_edgeFinset_abSeedGraph`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abSeedGraph`,
  `Papers.arxiv_2608_17350.connected_abSeedGraph`.
* **Spherical rotation system on $T$**:
  `Papers.arxiv_2608_17350.abSeedNeighbors`,
  `Papers.arxiv_2608_17350.abSeedNeighbors_copy1_internal`,
  `Papers.arxiv_2608_17350.abSeedNeighbors_copy2_internal`,
  `Papers.arxiv_2608_17350.abSeedGraph_adj_iff_mem_abSeedNeighbors`,
  `Papers.arxiv_2608_17350.abSeedNext`, `Papers.arxiv_2608_17350.abSeedRotation`,
  `Papers.arxiv_2608_17350.isTriangularRotation_abSeedRotation`,
  `Papers.arxiv_2608_17350.orbitCount_facePerm_abSeedRotation`,
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abSeedGraph`,
  `Papers.arxiv_2608_17350.isMaximalPlanarGraph_abSeedGraph`.
* **Exact induced-forest number $a(T) = 15$ and degree multiset $4^1\,5^{17}\,6^6\,7^7$**:
  `Papers.arxiv_2608_17350.card_le_fifteen_of_isInducedForest_abSeedCoreGraph`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedCoreGraph_le`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedGraph_le`,
  `Papers.arxiv_2608_17350.abSeedPathList`, `Papers.arxiv_2608_17350.abSeedPathWitness`,
  `Papers.arxiv_2608_17350.abSeedPathIso`,
  `Papers.arxiv_2608_17350.isInducedForest_abSeedPathWitness`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedGraph`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSeedCoreGraph`,
  `Papers.arxiv_2608_17350.multiset_degree_abSeedGraph`,
  `Papers.arxiv_2608_17350.degree_abSeedGraph_eq_four_iff`,
  `Papers.arxiv_2608_17350.five_le_degree_abSeedGraph_of_ne_four`.
* **Section 6 facial port triangles $P = (0, 4, 6)$ and $R = (2, 19, 24)$**:
  `Papers.arxiv_2608_17350.abPortP`, `Papers.arxiv_2608_17350.abPortR`,
  `Papers.arxiv_2608_17350.injective_abPortP`,
  `Papers.arxiv_2608_17350.injective_abPortR`, `Papers.arxiv_2608_17350.isClique_range_abPortP`,
  `Papers.arxiv_2608_17350.isClique_range_abPortR`,
  `Papers.arxiv_2608_17350.isThreeClique_abPortP`,
  `Papers.arxiv_2608_17350.isThreeClique_abPortR`,
  `Papers.arxiv_2608_17350.disjoint_range_abPortP_range_abPortR`,
  `Papers.arxiv_2608_17350.disjoint_range_abPortP_abSeedPathWitness`,
  `Papers.arxiv_2608_17350.disjoint_range_abPortR_abSeedPathWitness`,
  `Papers.arxiv_2608_17350.abPortPDart`, `Papers.arxiv_2608_17350.abPortRDart`,
  `Papers.arxiv_2608_17350.not_sameCycle_facePerm_abPortPDart_abPortRDart`,
  `Papers.arxiv_2608_17350.degree_abPortP_triple`,
  `Papers.arxiv_2608_17350.degree_abPortR_triple`,
  `Papers.arxiv_2608_17350.notMem_ports_of_degree_abSeedGraph_eq_five`.

## Source correspondence

Corresponds to Section 5 ("The explicit 31-vertex seed", lines 625–752) and the facial port setup
of Section 6 ("Annular amplification", lines 753–773) of Heejae Jung, *A 15/31 Counterexample
Family to the Albertson--Berman Conjecture*, `arXiv:2608.17350v1`:
* Section 5 opening construction & `\eqref{eq:completion}` — `abBaseMap`,
  `abCopy1Map`, `abCopy2Map`, `abSeedCoreGraph`,
  `abSeedGraph`, `abSeedNeighbors`, `abSeedRotation`.
* Proposition 5.1 and uniqueness of the degree-`4` vertex —
  `isTopologicallyPlanar_abSeedGraph`, `isMaximalPlanarGraph_abSeedGraph`,
  `card_edgeFinset_abSeedGraph`, `ncard_edgeSet_abSeedGraph`,
  `abSeedPathWitness`, `abSeedPathIso`,
  `inducedForestNum_abSeedGraph`, `inducedForestNum_abSeedCoreGraph`,
  `multiset_degree_abSeedGraph`, `degree_abSeedGraph_eq_four_iff`,
  `five_le_degree_abSeedGraph_of_ne_four`.
* Section 6 facial ports `\eqref{eq:ports}` and `\eqref{eq:portdegrees}` —
  `abPortP`, `abPortR`, `abPortPDart`,
  `abPortRDart`, `degree_abPortP_triple`,
  `degree_abPortR_triple`,
  `notMem_ports_of_degree_abSeedGraph_eq_five`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (IsInducedForest inducedForestNum)
end SimpleGraph

namespace Papers.arxiv_2608_17350

open SimpleGraph PaperLib.SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Explicit 31-Vertex Substituted Core $H$ and Triangulated Seed $T$ -/

/-- Inclusion `Fin 7 ↪ Fin 31` of the pentagonal-bipyramid base vertices `0..6` into the
`31`-vertex seed vertex set. -/
@[expose]
def abBaseMap : Fin 7 ↪ Fin 31 where
  toFun v := ⟨v.val, by omega⟩
  inj' _ _ h := Fin.ext (congrArg (fun z : Fin 31 ↦ z.val) h)

/-- Definitional expansion of `abBaseMap`. -/
theorem abBaseMap_def (v : Fin 7) : abBaseMap v = ⟨v.val, by omega⟩ := rfl

@[simp, grind =]
theorem val_abBaseMap (v : Fin 7) : (abBaseMap v).val = v.val := rfl

/-- First gadget-copy vertex embedding `Fin 14 ↪ Fin 31` onto the decorated rim edge `(0, 1)`,
sending `abTermG ↦ 0`, `abTermH ↦ 1`, and internal vertices `abInternalEmbed x ↦ 7 + x`. -/
@[expose]
def abCopy1Map : Fin 14 ↪ Fin 31 where
  toFun w :=
    if w = abTermG then 0
    else if w = abTermH then 1
    else if w.val < 6 then ⟨7 + w.val, by omega⟩
    else ⟨5 + w.val, by omega⟩
  inj' := by decide

/-- Definitional expansion of `abCopy1Map`. -/
theorem abCopy1Map_def (w : Fin 14) :
    abCopy1Map w =
      if w = abTermG then 0
      else if w = abTermH then 1
      else if w.val < 6 then ⟨7 + w.val, by omega⟩
      else ⟨5 + w.val, by omega⟩ := rfl

@[simp, grind =]
theorem abCopy1Map_abTermG : abCopy1Map abTermG = 0 := rfl

@[simp, grind =]
theorem abCopy1Map_abTermH : abCopy1Map abTermH = 1 := rfl

@[simp, grind =]
theorem abCopy1Map_abInternalEmbed (x : Fin 12) :
    abCopy1Map (abInternalEmbed x) = ⟨7 + x.val, by omega⟩ := by
  fin_cases x <;> rfl

/-- Second gadget-copy vertex embedding `Fin 14 ↪ Fin 31` onto the decorated rim edge `(2, 3)`,
sending `abTermG ↦ 2`, `abTermH ↦ 3`, and internal vertices `abInternalEmbed x ↦ 19 + x`. -/
@[expose]
def abCopy2Map : Fin 14 ↪ Fin 31 where
  toFun w :=
    if w = abTermG then 2
    else if w = abTermH then 3
    else if h : w.val < 6 then ⟨19 + w.val, by omega⟩
    else ⟨17 + w.val, by omega⟩
  inj' := by decide

/-- Definitional expansion of `abCopy2Map`. -/
theorem abCopy2Map_def (w : Fin 14) :
    abCopy2Map w =
      if w = abTermG then 2
      else if w = abTermH then 3
      else if h : w.val < 6 then ⟨19 + w.val, by omega⟩
      else ⟨17 + w.val, by omega⟩ := rfl

@[simp, grind =]
theorem abCopy2Map_abTermG : abCopy2Map abTermG = 2 := rfl

@[simp, grind =]
theorem abCopy2Map_abTermH : abCopy2Map abTermH = 3 := rfl

@[simp, grind =]
theorem abCopy2Map_abInternalEmbed (x : Fin 12) :
    abCopy2Map (abInternalEmbed x) = ⟨19 + x.val, by omega⟩ := by
  fin_cases x <;> rfl

/-- The `31`-vertex edge-substituted core graph $H = X(B, Q)$ on `Fin 31`, formed as the union of
the base pentagonal bipyramid along `abBaseMap` and two copies of `abGadget` along `abCopy1Map`
and `abCopy2Map`. -/
@[expose]
def abSeedCoreGraph : SimpleGraph (Fin 31) :=
  abPentagonalBipyramid.map abBaseMap ⊔ abGadget.map abCopy1Map ⊔ abGadget.map abCopy2Map

/-- Definitional expansion of `abSeedCoreGraph`. -/
theorem abSeedCoreGraph_def :
    abSeedCoreGraph =
      abPentagonalBipyramid.map abBaseMap ⊔ abGadget.map abCopy1Map ⊔
        abGadget.map abCopy2Map := rfl

/-- Adjacency characterization of `abSeedCoreGraph` as edges coming from
`abPentagonalBipyramid` via `abBaseMap`, or from `abGadget` via `abCopy1Map` or `abCopy2Map`. -/
@[simp, grind =]
theorem abSeedCoreGraph_adj {u v : Fin 31} :
    abSeedCoreGraph.Adj u v ↔
      (∃ a b : Fin 7, abPentagonalBipyramid.Adj a b ∧ abBaseMap a = u ∧ abBaseMap b = v) ∨
        (∃ a b : Fin 14, abGadget.Adj a b ∧ abCopy1Map a = u ∧ abCopy1Map b = v) ∨
        (∃ a b : Fin 14, abGadget.Adj a b ∧ abCopy2Map a = u ∧ abCopy2Map b = v) := by
  simp only [abSeedCoreGraph_def, sup_adj, map_adj, or_assoc]

/-- Decidable adjacency instance on `abSeedCoreGraph`. -/
instance instDecidableRelAbSeedCoreGraphAdj : DecidableRel abSeedCoreGraph.Adj := fun u v ↦
  let b? (x : Fin 31) : Option (Fin 7) :=
    if h : x.val < 7 then some ⟨x.val, h⟩ else none
  let c1? (x : Fin 31) : Option (Fin 14) :=
    if x = 0 then some abTermG
    else if x = 1 then some abTermH
    else if h : 7 ≤ x.val ∧ x.val < 13 then some ⟨x.val - 7, by omega⟩
    else if h' : 13 ≤ x.val ∧ x.val < 19 then some ⟨x.val - 5, by omega⟩
    else none
  let c2? (x : Fin 31) : Option (Fin 14) :=
    if x = 2 then some abTermG
    else if x = 3 then some abTermH
    else if h : 19 ≤ x.val ∧ x.val < 25 then some ⟨x.val - 19, by omega⟩
    else if h' : 25 ≤ x.val then some ⟨x.val - 17, by omega⟩
    else none
  decidable_of_iff
    ((((b? u).bind fun a ↦ (b? v).map fun b ↦ decide (abPentagonalBipyramid.Adj a b)).getD false ||
      ((c1? u).bind fun a ↦ (c1? v).map fun b ↦ decide (abGadget.Adj a b)).getD false ||
      ((c2? u).bind fun a ↦ (c2? v).map fun b ↦ decide (abGadget.Adj a b)).getD false) = true)
    (by
      have hb : ∀ (x : Fin 31) (a : Fin 7), b? x = some a ↔ abBaseMap a = x := by decide
      have hc1 : ∀ (x : Fin 31) (a : Fin 14), c1? x = some a ↔ abCopy1Map a = x := fun x ↦ by
        fin_cases x <;> decide
      have hc2 : ∀ (x : Fin 31) (a : Fin 14), c2? x = some a ↔ abCopy2Map a = x := fun x ↦ by
        fin_cases x <;> decide
      have hopt {α : Type} (f : α ↪ Fin 31) (R : α → α → Prop) [DecidableRel R]
          (inv : Fin 31 → Option α) (hinv : ∀ x a, inv x = some a ↔ f a = x) :
          (∃ a b : α, R a b ∧ f a = u ∧ f b = v) ↔
            ((inv u).bind fun a ↦ (inv v).map fun b ↦ decide (R a b)).getD false = true := by
        cases ha : inv u with
        | none =>
          exact ⟨fun ⟨a, _, _, hau, _⟩ ↦ (by rw [(hinv u a).mpr hau] at ha; cases ha),
            fun h ↦ (by cases h)⟩
        | some a =>
          cases hbv : inv v with
          | none =>
            exact ⟨fun ⟨_, b, _, _, hv⟩ ↦ (by rw [(hinv v b).mpr hv] at hbv; cases hbv),
              fun h ↦ (by cases h)⟩
          | some b =>
            simp only [Option.bind_some, Option.map_some, Option.getD_some, decide_eq_true_eq]
            refine ⟨fun ⟨a', b', hadj, ha', hb'⟩ ↦ ?_,
              fun hadj ↦ ⟨a, b, hadj, (hinv u a).mp ha, (hinv v b).mp hbv⟩⟩
            obtain rfl := f.injective (ha'.trans ((hinv u a).mp ha).symm)
            obtain rfl := f.injective (hb'.trans ((hinv v b).mp hbv).symm)
            exact hadj
      rw [abSeedCoreGraph_adj]
      simp only [Bool.or_eq_true, or_assoc]
      exact (or_congr (hopt abBaseMap abPentagonalBipyramid.Adj b? hb)
        (or_congr (hopt abCopy1Map abGadget.Adj c1? hc1)
          (hopt abCopy2Map abGadget.Adj c2? hc2))).symm)

/-- Induced graph embedding `abPentagonalBipyramid ↪g abSeedCoreGraph` along `abBaseMap`. -/
@[expose]
def abBaseGraphEmbed : abPentagonalBipyramid ↪g abSeedCoreGraph where
  toEmbedding := abBaseMap
  map_rel_iff' := @fun u v ↦ by revert u v; decide

/-- Induced graph embedding `abGadget ↪g abSeedCoreGraph` of the first gadget copy along
`abCopy1Map`. -/
@[expose]
def abCopy1GraphEmbed : abGadget ↪g abSeedCoreGraph where
  toEmbedding := abCopy1Map
  map_rel_iff' := @fun u v ↦ by revert u v; decide

/-- Induced graph embedding `abGadget ↪g abSeedCoreGraph` of the second gadget copy along
`abCopy2Map`. -/
@[expose]
def abCopy2GraphEmbed : abGadget ↪g abSeedCoreGraph where
  toEmbedding := abCopy2Map
  map_rel_iff' := @fun u v ↦ by revert u v; decide

/-- The substituted core graph `abSeedCoreGraph` has `85` edges (`edgeFinset.card = 85`). -/
@[simp, grind =]
theorem card_edgeFinset_abSeedCoreGraph : abSeedCoreGraph.edgeFinset.card = 85 := by
  have hdeg : ∑ v : Fin 31, abSeedCoreGraph.degree v = 170 := by decide
  have hsum := abSeedCoreGraph.sum_degrees_eq_twice_card_edges
  omega

/-- The edge set of `abSeedCoreGraph` has `ncard` equal to `85`. -/
@[simp, grind =]
theorem ncard_edgeSet_abSeedCoreGraph : abSeedCoreGraph.edgeSet.ncard = 85 := by
  rw [← abSeedCoreGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_abSeedCoreGraph]

/-- The substituted core graph `abSeedCoreGraph` is connected. -/
theorem connected_abSeedCoreGraph : abSeedCoreGraph.Connected := by
  have hr_base : ∀ a : Fin 7, abSeedCoreGraph.Reachable 0 (abBaseMap a) := fun a ↦
    (connected_abPentagonalBipyramid.preconnected 0 a).map abBaseGraphEmbed.toHom
  have hr_c1 : ∀ w : Fin 14, abSeedCoreGraph.Reachable 0 (abCopy1Map w) := fun w ↦
    (connected_abGadget.preconnected abTermG w).map abCopy1GraphEmbed.toHom
  have hr02 : abSeedCoreGraph.Reachable 0 (abCopy2GraphEmbed.toHom abTermG) := hr_base 2
  have hr_c2 : ∀ w : Fin 14, abSeedCoreGraph.Reachable 0 (abCopy2Map w) := fun w ↦
    hr02.trans ((connected_abGadget.preconnected abTermG w).map abCopy2GraphEmbed.toHom)
  have hr0 : ∀ u : Fin 31, abSeedCoreGraph.Reachable 0 u := fun u ↦ by
    by_cases hu7 : u.val < 7
    · exact hr_base ⟨u.val, hu7⟩
    · by_cases hu19 : u.val < 19
      · have hmem : abCopy1Map (abInternalEmbed ⟨u.val - 7, by omega⟩) = u := by
          rw [abCopy1Map_abInternalEmbed]; exact Fin.ext (by dsimp only; omega)
        exact hmem ▸ hr_c1 _
      · have hmem : abCopy2Map (abInternalEmbed ⟨u.val - 19, by omega⟩) = u := by
          rw [abCopy2Map_abInternalEmbed]; exact Fin.ext (by dsimp only; omega)
        exact hmem ▸ hr_c2 _
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- The completion diagonal `{6, 12}` is not an edge of `abSeedCoreGraph`. -/
theorem not_adj_abSeedCoreGraph_6_12 : ¬ abSeedCoreGraph.Adj 6 12 := by decide

/-- The completion diagonal `{6, 20}` is not an edge of `abSeedCoreGraph`. -/
theorem not_adj_abSeedCoreGraph_6_20 : ¬ abSeedCoreGraph.Adj 6 20 := by decide

/-- The `31`-vertex sphere-triangulated seed $T = H + \{\{6, 12\}, \{6, 20\}\}$ on `Fin 31`,
obtained by inserting the two quadrilateral-splitting diagonals `{6, 12}` and `{6, 20}` into
`abSeedCoreGraph`. -/
@[expose]
def abSeedGraph : SimpleGraph (Fin 31) :=
  abSeedCoreGraph ⊔ SimpleGraph.edge 6 12 ⊔ SimpleGraph.edge 6 20

/-- Definitional expansion of `abSeedGraph`. -/
theorem abSeedGraph_def :
    abSeedGraph = abSeedCoreGraph ⊔ SimpleGraph.edge 6 12 ⊔ SimpleGraph.edge 6 20 := rfl

/-- Adjacency characterization of `abSeedGraph`. -/
@[simp, grind =]
theorem abSeedGraph_adj {u v : Fin 31} :
    abSeedGraph.Adj u v ↔
      abSeedCoreGraph.Adj u v ∨
        (u = 6 ∧ v = 12) ∨ (u = 12 ∧ v = 6) ∨
        (u = 6 ∧ v = 20) ∨ (u = 20 ∧ v = 6) := by
  rw [abSeedGraph_def, sup_adj, sup_adj, edge_adj, edge_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h | ⟨h12, _⟩) | ⟨h20, _⟩
    · exact Or.inl h
    · exact Or.inr (h12.elim Or.inl fun h' ↦ Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h20))
  · rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    · exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩)
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩

/-- Decidable adjacency instance on `abSeedGraph`. -/
instance instDecidableRelAbSeedGraphAdj : DecidableRel abSeedGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (abSeedCoreGraph.Adj u v ∨
      (u = 6 ∧ v = 12) ∨ (u = 12 ∧ v = 6) ∨ (u = 6 ∧ v = 20) ∨ (u = 20 ∧ v = 6))
    abSeedGraph_adj.symm

/-- Spanning-subgraph inclusion `abSeedCoreGraph ≤ abSeedGraph` ($H \subseteq T$). -/
theorem abSeedCoreGraph_le_abSeedGraph : abSeedCoreGraph ≤ abSeedGraph :=
  le_sup_of_le_left le_sup_left

/-- The `31`-vertex triangulated seed `abSeedGraph` has `87` edges (`edgeFinset.card = 87`). -/
@[simp, grind =]
theorem card_edgeFinset_abSeedGraph : abSeedGraph.edgeFinset.card = 87 := by
  have hdeg : ∑ v : Fin 31, abSeedGraph.degree v = 174 := by decide
  have hsum := abSeedGraph.sum_degrees_eq_twice_card_edges
  omega

/-- The edge set of `abSeedGraph` has `ncard` equal to `87`. -/
@[simp, grind =]
theorem ncard_edgeSet_abSeedGraph : abSeedGraph.edgeSet.ncard = 87 := by
  rw [← abSeedGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_abSeedGraph]

/-- The `31`-vertex triangulated seed `abSeedGraph` is connected. -/
theorem connected_abSeedGraph : abSeedGraph.Connected :=
  connected_abSeedCoreGraph.mono abSeedCoreGraph_le_abSeedGraph

/-! ### 2. Explicit Spherical Rotation System on $T$ -/

/-- Cyclic neighbor lists around vertices `0..30` of the `31`-vertex triangulated seed
`abSeedGraph`, obtained by splicing `abGadgetNeighbors` unreflected along `abCopy1Map` on `(0, 1)`,
reflected (reversed) along `abCopy2Map` on `(2, 3)`, and inserting the completion diagonals
`6-12` and `6-20`. -/
@[expose]
def abSeedNeighbors (u : Fin 31) : List (Fin 31) :=
  match u.val with
  | 0 => [4, 5, 1, 8, 7, 12, 6]
  | 1 => [6, 12, 13, 8, 0, 5, 2]
  | 2 => [1, 5, 3, 24, 19, 20, 6]
  | 3 => [6, 20, 25, 24, 2, 5, 4]
  | 4 => [3, 5, 0, 6]
  | 5 => [0, 4, 3, 2, 1]
  | 6 => [0, 12, 1, 2, 20, 3, 4]
  | 7 => [8, 9, 10, 11, 12, 0]
  | 8 => [7, 0, 1, 13, 14, 9]
  | 9 => [7, 8, 14, 15, 10]
  | 10 => [7, 9, 15, 16, 11]
  | 11 => [7, 10, 16, 17, 12]
  | 12 => [7, 11, 17, 13, 1, 6, 0]
  | 13 => [8, 1, 12, 17, 18, 14]
  | 14 => [8, 13, 18, 15, 9]
  | 15 => [9, 14, 18, 16, 10]
  | 16 => [10, 15, 18, 17, 11]
  | 17 => [11, 16, 18, 13, 12]
  | 18 => [13, 17, 16, 15, 14]
  | 19 => [2, 24, 23, 22, 21, 20]
  | 20 => [21, 26, 25, 3, 6, 2, 19]
  | 21 => [22, 27, 26, 20, 19]
  | 22 => [23, 28, 27, 21, 19]
  | 23 => [24, 29, 28, 22, 19]
  | 24 => [2, 3, 25, 29, 23, 19]
  | 25 => [26, 30, 29, 24, 3, 20]
  | 26 => [21, 27, 30, 25, 20]
  | 27 => [22, 28, 30, 26, 21]
  | 28 => [23, 29, 30, 27, 22]
  | 29 => [24, 25, 30, 28, 23]
  | 30 => [26, 27, 28, 29, 25]
  | _ => []

/-- Definitional equation for `abSeedNeighbors`. -/
theorem abSeedNeighbors_def (u : Fin 31) :
    abSeedNeighbors u =
      match u.val with
      | 0 => [4, 5, 1, 8, 7, 12, 6] | 1 => [6, 12, 13, 8, 0, 5, 2]
      | 2 => [1, 5, 3, 24, 19, 20, 6] | 3 => [6, 20, 25, 24, 2, 5, 4]
      | 4 => [3, 5, 0, 6] | 5 => [0, 4, 3, 2, 1] | 6 => [0, 12, 1, 2, 20, 3, 4]
      | 7 => [8, 9, 10, 11, 12, 0] | 8 => [7, 0, 1, 13, 14, 9]
      | 9 => [7, 8, 14, 15, 10] | 10 => [7, 9, 15, 16, 11]
      | 11 => [7, 10, 16, 17, 12] | 12 => [7, 11, 17, 13, 1, 6, 0]
      | 13 => [8, 1, 12, 17, 18, 14] | 14 => [8, 13, 18, 15, 9]
      | 15 => [9, 14, 18, 16, 10] | 16 => [10, 15, 18, 17, 11]
      | 17 => [11, 16, 18, 13, 12] | 18 => [13, 17, 16, 15, 14]
      | 19 => [2, 24, 23, 22, 21, 20] | 20 => [21, 26, 25, 3, 6, 2, 19]
      | 21 => [22, 27, 26, 20, 19] | 22 => [23, 28, 27, 21, 19]
      | 23 => [24, 29, 28, 22, 19] | 24 => [2, 3, 25, 29, 23, 19]
      | 25 => [26, 30, 29, 24, 3, 20] | 26 => [21, 27, 30, 25, 20]
      | 27 => [22, 28, 30, 26, 21] | 28 => [23, 29, 30, 27, 22]
      | 29 => [24, 25, 30, 28, 23] | 30 => [26, 27, 28, 29, 25]
      | _ => [] := rfl

/-- At every internal vertex `7 + x` of Copy 1 except `12` (`x = 5`, $f$), `abSeedNeighbors` is the
unreflected image of `abGadgetNeighbors (abInternalEmbed x)` under `abCopy1Map`. -/
theorem abSeedNeighbors_copy1_internal {x : Fin 12} (hx : x ≠ 5) :
    abSeedNeighbors ⟨7 + x.val, by omega⟩ =
      (abGadgetNeighbors (abInternalEmbed x)).map abCopy1Map := by
  fin_cases x <;> first | rfl | (dsimp only at hx; exact absurd rfl hx)

/-- At every internal vertex `19 + x` of Copy 2 except `20` (`x = 1`, $b$), `abSeedNeighbors` is the
reflected (reversed) image of `abGadgetNeighbors (abInternalEmbed x)` under `abCopy2Map`. -/
theorem abSeedNeighbors_copy2_internal {x : Fin 12} (hx : x ≠ 1) :
    abSeedNeighbors ⟨19 + x.val, by omega⟩ =
      (abGadgetNeighbors (abInternalEmbed x)).reverse.map abCopy2Map := by
  fin_cases x <;> first | rfl | (dsimp only at hx; exact absurd rfl hx)

/-- Adjacency in `abSeedGraph` agrees with membership in the cyclic neighbor list
`abSeedNeighbors`. -/
theorem abSeedGraph_adj_iff_mem_abSeedNeighbors {u v : Fin 31} :
    abSeedGraph.Adj u v ↔ v ∈ abSeedNeighbors u := by
  revert v
  fin_cases u <;> decide

/-- Cyclic successor of `v` in the outgoing neighbor list `abSeedNeighbors u` around `u`. -/
@[expose]
def abSeedNext (u v : Fin 31) : Fin 31 :=
  ((abSeedNeighbors u)[((abSeedNeighbors u).idxOf v + 1) % (abSeedNeighbors u).length]?).getD v

/-- Definitional equation for `abSeedNext`. -/
theorem abSeedNext_def (u v : Fin 31) :
    abSeedNext u v =
      ((abSeedNeighbors u)[((abSeedNeighbors u).idxOf v + 1) %
        (abSeedNeighbors u).length]?).getD v := rfl

private def abSeedPrev (u v : Fin 31) : Fin 31 :=
  ((abSeedNeighbors u).reverse[((abSeedNeighbors u).reverse.idxOf v + 1) %
    (abSeedNeighbors u).reverse.length]?).getD v

private lemma abSeedNext_mem :
    ∀ u : Fin 31, ∀ v ∈ abSeedNeighbors u, abSeedNext u v ∈ abSeedNeighbors u := by decide

private lemma abSeedPrev_mem :
    ∀ u : Fin 31, ∀ v ∈ abSeedNeighbors u, abSeedPrev u v ∈ abSeedNeighbors u := by decide

private lemma abSeedPrev_next_mem :
    ∀ u : Fin 31, ∀ v ∈ abSeedNeighbors u, abSeedPrev u (abSeedNext u v) = v := by decide

private lemma abSeedNext_prev_mem :
    ∀ u : Fin 31, ∀ v ∈ abSeedNeighbors u, abSeedNext u (abSeedPrev u v) = v := by decide

private lemma abSeedNext_adj {u v : Fin 31} (h : abSeedGraph.Adj u v) :
    abSeedGraph.Adj u (abSeedNext u v) :=
  abSeedGraph_adj_iff_mem_abSeedNeighbors.mpr
    (abSeedNext_mem u v (abSeedGraph_adj_iff_mem_abSeedNeighbors.mp h))

private lemma abSeedPrev_adj {u v : Fin 31} (h : abSeedGraph.Adj u v) :
    abSeedGraph.Adj u (abSeedPrev u v) :=
  abSeedGraph_adj_iff_mem_abSeedNeighbors.mpr
    (abSeedPrev_mem u v (abSeedGraph_adj_iff_mem_abSeedNeighbors.mp h))

private lemma abSeedPrev_next {u v : Fin 31} (h : abSeedGraph.Adj u v) :
    abSeedPrev u (abSeedNext u v) = v :=
  abSeedPrev_next_mem u v (abSeedGraph_adj_iff_mem_abSeedNeighbors.mp h)

private lemma abSeedNext_prev {u v : Fin 31} (h : abSeedGraph.Adj u v) :
    abSeedNext u (abSeedPrev u v) = v :=
  abSeedNext_prev_mem u v (abSeedGraph_adj_iff_mem_abSeedNeighbors.mp h)

private def abSeedRot : Perm abSeedGraph.Dart where
  toFun d := ⟨(d.fst, abSeedNext d.fst d.snd), abSeedNext_adj d.adj⟩
  invFun d := ⟨(d.fst, abSeedPrev d.fst d.snd), abSeedPrev_adj d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (abSeedPrev_next d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (abSeedNext_prev d.adj))

private lemma abSeedRot_pow_fst_snd (n : ℕ) (d : abSeedGraph.Dart) :
    ((abSeedRot ^ n) d).fst = d.fst ∧
      ((abSeedRot ^ n) d).snd = (abSeedNext d.fst)^[n] d.snd := by
  induction n generalizing d with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    obtain ⟨hfst, hsnd⟩ := ih d
    refine ⟨hfst, ?_⟩
    change abSeedNext ((abSeedRot ^ n) d).fst ((abSeedRot ^ n) d).snd = _
    rw [hfst, hsnd, Function.iterate_succ_apply']

private def abSeedFirstNeighbor (u : Fin 31) : Fin 31 := (abSeedNeighbors u).headI

private lemma abSeedFirstNeighbor_mem :
    ∀ u : Fin 31, abSeedFirstNeighbor u ∈ abSeedNeighbors u := by decide

private lemma abSeedFirstNeighbor_adj (u : Fin 31) :
    abSeedGraph.Adj u (abSeedFirstNeighbor u) :=
  abSeedGraph_adj_iff_mem_abSeedNeighbors.mpr (abSeedFirstNeighbor_mem u)

private def abSeedBaseDart (u : Fin 31) : abSeedGraph.Dart :=
  ⟨(u, abSeedFirstNeighbor u), abSeedFirstNeighbor_adj u⟩

private lemma abSeedNext_iter_idxOf_mem :
    ∀ u : Fin 31, ∀ v ∈ abSeedNeighbors u,
      (abSeedNext u)^[(abSeedNeighbors u).idxOf v] (abSeedFirstNeighbor u) = v := by decide

private lemma abSeedRot_sameCycle_base (d : abSeedGraph.Dart) :
    abSeedRot.SameCycle (abSeedBaseDart d.fst) d := by
  let k := (abSeedNeighbors d.fst).idxOf d.snd
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast]
  obtain ⟨hfst, hsnd⟩ := abSeedRot_pow_fst_snd k (abSeedBaseDart d.fst)
  exact Dart.ext _ _ (Prod.ext hfst (hsnd.trans
    (abSeedNext_iter_idxOf_mem d.fst d.snd (abSeedGraph_adj_iff_mem_abSeedNeighbors.mp d.adj))))

private lemma abSeedRot_sameCycle_of_fst_eq (d₁ d₂ : abSeedGraph.Dart) (h : d₁.fst = d₂.fst) :
    abSeedRot.SameCycle d₁ d₂ := by
  have h2 := abSeedRot_sameCycle_base d₂
  rw [← h] at h2
  exact (abSeedRot_sameCycle_base d₁).symm.trans h2

private lemma orbitCount_abSeedRot : orbitCount abSeedRot = 31 := by
  have hsc : ∀ d₁ d₂ : abSeedGraph.Dart, abSeedRot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
    refine fun d₁ d₂ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, abSeedRot_sameCycle_of_fst_eq d₁ d₂⟩
    have hz : ∀ m : ℤ, ∀ d : abSeedGraph.Dart, ((abSeedRot ^ m) d).fst = d.fst := fun m d ↦ by
      induction m using Int.induction_on generalizing d with
      | zero => rfl
      | succ m ih => rw [zpow_add_one, Perm.mul_apply, ih]; rfl
      | pred m ih => rw [zpow_sub_one, Perm.mul_apply, ih]; rfl
    rw [← hk, hz]
  let e : Quotient (SameCycle.setoid abSeedRot) ≃ Fin 31 :=
    { toFun := Quotient.lift (fun d : abSeedGraph.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
      invFun := fun u ↦ ⟦abSeedBaseDart u⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
      right_inv := fun _ ↦ rfl }
  rw [orbitCount_def, Nat.card_congr e, Nat.card_fin]

private def abSeedFaceStep (p : Fin 31 × Fin 31) : Fin 31 × Fin 31 :=
  (abSeedNext p.1 p.2, p.1)

private lemma abSeedFaceStep_three_and_ne_mem :
    ∀ u : Fin 31, ∀ v ∈ abSeedNeighbors u,
      abSeedFaceStep (abSeedFaceStep (abSeedFaceStep (u, v))) = (u, v) ∧
        abSeedFaceStep (u, v) ≠ (u, v) := by decide

private lemma minimalPeriod_abSeedFacePerm0 (d : abSeedGraph.Dart) :
    Function.minimalPeriod (dartRev abSeedGraph * abSeedRot) d = 3 := by
  let F := dartRev abSeedGraph * abSeedRot
  have htoProd : ∀ x : abSeedGraph.Dart, (F x).toProd = abSeedFaceStep x.toProd := fun _ ↦ rfl
  obtain ⟨h3p, hnep⟩ := abSeedFaceStep_three_and_ne_mem d.fst d.snd
    (abSeedGraph_adj_iff_mem_abSeedNeighbors.mp d.adj)
  have h3 : F (F (F d)) = d := Dart.ext _ _ (by rw [htoProd, htoProd, htoProd]; exact h3p)
  have hne : F d ≠ d := fun h ↦ hnep (by rw [← htoProd, h])
  have hper : Function.IsPeriodicPt F 3 d := h3
  have hdvd : Function.minimalPeriod F d ∣ 3 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod F d :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hne1 : Function.minimalPeriod F d ≠ 1 := fun h1 ↦ by
    have hfix : (F ^ Function.minimalPeriod F d) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := F) (x := d)
    rw [h1, pow_one] at hfix
    exact hne hfix
  have hle : Function.minimalPeriod F d ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Function.minimalPeriod F d = 2 ∨ Function.minimalPeriod F d = 3) with h2 | h
  · exfalso; rw [h2] at hdvd; omega
  · exact h

private lemma card_dart_abSeedGraph : Fintype.card abSeedGraph.Dart = 174 := by
  rw [abSeedGraph.dart_card_eq_twice_card_edges, card_edgeFinset_abSeedGraph]

private lemma orbitCount_abSeedFacePerm0 :
    orbitCount (dartRev abSeedGraph * abSeedRot) = 58 := by
  classical
  let σ := dartRev abSeedGraph * abSeedRot
  let instFintypeQuot : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid σ)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ q : Quotient (SameCycle.setoid σ),
      (Finset.univ.filter fun x : abSeedGraph.Dart ↦
        Quotient.mk (SameCycle.setoid σ) x = q).card = 3 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    set m := Function.minimalPeriod σ x
    have hm : m = 3 := minimalPeriod_abSeedFacePerm0 x
    have hm_pos : 0 < m := by omega
    let img : Finset abSeedGraph.Dart := (Finset.range m).image (fun i ↦ (σ ^ i) x)
    have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (σ ^ a) x = (σ ^ b) x → a = b := fun a ha b hb hab ↦
      Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
        (by simpa only [Perm.coe_pow] using hab)
    have heq : Finset.univ.filter
        (fun y : abSeedGraph.Dart ↦ Quotient.mk (SameCycle.setoid σ) y = ⟦x⟧) = img := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, img, Finset.mem_image,
        Finset.mem_range]
      refine ⟨fun hsc ↦ ?_,
        fun ⟨i, _, hi⟩ ↦ hi ▸ Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]⟩⟩
      obtain ⟨r, rfl⟩ := (Perm.SameCycle.symm hsc).exists_nat_pow_eq
      refine ⟨r % m, Nat.mod_lt r hm_pos, ?_⟩
      simpa only [Perm.coe_pow] using
        Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x) (n := r)
    rw [heq, Finset.card_image_of_injOn hinj, Finset.card_range, hm]
  rw [Finset.card_univ, card_dart_abSeedGraph, Finset.sum_congr rfl fun q _ ↦ hfib q,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  change orbitCount σ = 58
  rw [orbitCount_def, Nat.card_eq_fintype_card]
  omega

/-- Explicit genus-zero spherical rotation system on `abSeedGraph` induced by the cyclic neighbor
table `abSeedNeighbors`. -/
def abSeedRotation : PlanarRotation abSeedGraph where
  rot := abSeedRot
  fst_rot _ := rfl
  sameCycle_of_fst_eq := abSeedRot_sameCycle_of_fst_eq
  euler_eq_two := by
    have hcard : Nat.card abSeedGraph.Dart = 174 := by
      rw [Nat.card_eq_fintype_card, card_dart_abSeedGraph]
    have hrev : orbitCount (dartRev abSeedGraph) = 87 := by
      have hpm := (dartRev_isPerfectMatching abSeedGraph).two_mul_orbitCount
      rw [hcard] at hpm
      omega
    rw [orbitCount_abSeedRot, hrev, orbitCount_abSeedFacePerm0, hcard]
    rfl

/-- Characterization of the head vertex of `abSeedRotation.rot d` via `abSeedNext`. -/
@[simp, grind =]
theorem abSeedRotation_rot_snd (d : abSeedGraph.Dart) :
    (abSeedRotation.rot d).snd = abSeedNext d.fst d.snd := by rfl

/-- Characterization of the third vertex `(abSeedRotation.facePerm d).fst` of the face to the left
of dart `d` via `abSeedNext`. -/
@[grind =]
theorem abSeedRotation_facePerm_fst (d : abSeedGraph.Dart) :
    (abSeedRotation.facePerm d).fst = abSeedNext d.fst d.snd := by rfl

/-- Characterization of `(abSeedRotation.facePerm d).snd` as `d.fst`. -/
@[grind =]
theorem abSeedRotation_facePerm_snd (d : abSeedGraph.Dart) :
    (abSeedRotation.facePerm d).snd = d.fst := by rfl

/-- The spherical rotation system `abSeedRotation` is triangular: every face cycle has minimal
period `3`. -/
theorem isTriangularRotation_abSeedRotation : abSeedRotation.IsTriangularRotation :=
  fun d ↦ minimalPeriod_abSeedFacePerm0 d

/-- The spherical rotation system `abSeedRotation` has `58` triangular faces. -/
@[simp, grind =]
theorem orbitCount_facePerm_abSeedRotation : orbitCount abSeedRotation.facePerm = 58 :=
  orbitCount_abSeedFacePerm0

/-- **Proposition 5.1 (planarity)**: the `31`-vertex seed `abSeedGraph` is topologically planar. -/
theorem isTopologicallyPlanar_abSeedGraph : abSeedGraph.IsTopologicallyPlanar :=
  isTriangularRotation_abSeedRotation.isTopologicallyPlanar connected_abSeedGraph (by simp)

/-- **Proposition 5.1 (maximal planarity)**: the `31`-vertex seed `abSeedGraph` is a simple maximal
planar graph (`|E(T)| + 6 = 3|V(T)|`). -/
theorem isMaximalPlanarGraph_abSeedGraph : abSeedGraph.IsMaximalPlanarGraph :=
  IsMaximalPlanarGraph.of_isTopologicallyPlanar (by simp) isTopologicallyPlanar_abSeedGraph
    (by rw [ncard_edgeSet_abSeedGraph, Nat.card_fin])

/-! ### 3. Proposition 5.1: Exact Induced-Forest Number $a(T) = 15$ and Degree Multiset -/

private lemma isAcyclic_induce_preimage_of_embed {U V : Type*} {K : SimpleGraph U}
    {G : SimpleGraph V} (e : K ↪g G) {F : Set V} (hF : (G.induce F).IsAcyclic) :
    (K.induce (e ⁻¹' F)).IsAcyclic :=
  hF.embedding
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
      map_rel_iff' := e.map_rel_iff }

/-- Every induced forest `F` of the substituted core graph `abSeedCoreGraph` has cardinality at
most `15`. -/
theorem card_le_fifteen_of_isInducedForest_abSeedCoreGraph (F : Finset (Fin 31))
    (hF : abSeedCoreGraph.IsInducedForest (F : Set (Fin 31))) :
    F.card ≤ 15 := by
  classical
  have hF_acyc : (abSeedCoreGraph.induce (F : Set (Fin 31))).IsAcyclic :=
    isInducedForest_iff.mp hF
  let S : Finset (Fin 7) := Finset.univ.filter fun v : Fin 7 ↦ abBaseMap v ∈ F
  have hS_coe : (S : Set (Fin 7)) = abBaseGraphEmbed ⁻¹' (F : Set (Fin 31)) := by
    ext v; simp [S, abBaseGraphEmbed]
  have hS_acyc : (abPentagonalBipyramid.induce (S : Set (Fin 7))).IsAcyclic := by
    rw [hS_coe]
    exact isAcyclic_induce_preimage_of_embed abBaseGraphEmbed hF_acyc
  have hphi := abBipyramidPhi_le_three_of_isAcyclic S hS_acyc
  let F₁ : Set (Fin 14) := abCopy1GraphEmbed ⁻¹' (F : Set (Fin 31))
  let F₂ : Set (Fin 14) := abCopy2GraphEmbed ⁻¹' (F : Set (Fin 31))
  have hF₁_acyc : (abGadget.induce F₁).IsAcyclic :=
    isAcyclic_induce_preimage_of_embed abCopy1GraphEmbed hF_acyc
  have hF₂_acyc : (abGadget.induce F₂).IsAcyclic :=
    isAcyclic_induce_preimage_of_embed abCopy2GraphEmbed hF_acyc
  have hub₁ := card_filter_abInternalEmbed_le_of_isAcyclic (S := F₁) hF₁_acyc
  have hub₂ := card_filter_abInternalEmbed_le_of_isAcyclic (S := F₂) hF₂_acyc
  let F_base : Finset (Fin 31) := F.filter fun u ↦ u.val < 7
  let F_c1 : Finset (Fin 31) := F.filter fun u ↦ 7 ≤ u.val ∧ u.val < 19
  let F_c2 : Finset (Fin 31) := F.filter fun u ↦ 19 ≤ u.val
  have hd_01 : Disjoint F_base F_c1 :=
    Finset.disjoint_left.mpr fun u hu0 hu1 ↦ by
      have h0 := (Finset.mem_filter.mp hu0).2
      have h1 := (Finset.mem_filter.mp hu1).2
      omega
  have hd_012 : Disjoint (F_base ∪ F_c1) F_c2 :=
    Finset.disjoint_left.mpr fun u hu01 hu2 ↦ by
      have h2 := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu01 with hu0 | hu1
      · have h0 := (Finset.mem_filter.mp hu0).2; omega
      · have h1 := (Finset.mem_filter.mp hu1).2; omega
  have hF_union : F = F_base ∪ F_c1 ∪ F_c2 := by
    ext u
    simp only [F_base, F_c1, F_c2, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · by_cases h7 : u.val < 7
      · exact Or.inl (Or.inl ⟨hu, h7⟩)
      · by_cases h19 : u.val < 19
        · exact Or.inl (Or.inr ⟨hu, by omega, h19⟩)
        · exact Or.inr ⟨hu, by omega⟩
    · rcases h with (⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩ <;> exact hu
  have hF_card : F.card = F_base.card + F_c1.card + F_c2.card := by
    conv_lhs => rw [hF_union]
    rw [Finset.card_union_of_disjoint hd_012, Finset.card_union_of_disjoint hd_01]
  have hbase_card : F_base.card = S.card := by
    have himg : F_base = S.map abBaseMap := by
      ext u
      simp only [F_base, S, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨huF, hu7⟩ ↦ ⟨⟨u.val, hu7⟩, huF, Fin.ext rfl⟩, ?_⟩
      rintro ⟨a, haF, rfl⟩
      exact ⟨haF, a.isLt⟩
    rw [himg, Finset.card_map]
  let Y₁ := Finset.univ.filter fun x : Fin 12 ↦ abInternalEmbed x ∈ F₁
  have hc1_card : F_c1.card = Y₁.card := by
    let emb1 : Fin 12 ↪ Fin 31 :=
      ⟨fun x ↦ ⟨7 + x.val, by omega⟩, fun x y h ↦ Fin.ext (by
        have hv := congrArg (fun z : Fin 31 ↦ z.val) h; dsimp only at hv; omega)⟩
    have himg : F_c1 = Y₁.map emb1 := by
      ext u
      simp only [F_c1, Y₁, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨huF, h7, h19⟩ ↦
        ⟨⟨u.val - 7, by omega⟩, ?_, Fin.ext (by change 7 + (u.val - 7) = u.val; omega)⟩, ?_⟩
      · change abCopy1Map (abInternalEmbed ⟨u.val - 7, by omega⟩) ∈ F
        rw [abCopy1Map_abInternalEmbed]
        have hu_eq :
            (⟨7 + (⟨u.val - 7, by omega⟩ : Fin 12).val, by omega⟩ : Fin 31) = u :=
          Fin.ext (by change 7 + (u.val - 7) = u.val; omega)
        rwa [hu_eq]
      · rintro ⟨x, hxF, rfl⟩
        change abCopy1Map (abInternalEmbed x) ∈ F at hxF
        rw [abCopy1Map_abInternalEmbed] at hxF
        exact ⟨hxF, by change 7 ≤ 7 + x.val; omega, by change 7 + x.val < 19; omega⟩
    rw [himg, Finset.card_map]
  let Y₂ := Finset.univ.filter fun x : Fin 12 ↦ abInternalEmbed x ∈ F₂
  have hc2_card : F_c2.card = Y₂.card := by
    let emb2 : Fin 12 ↪ Fin 31 :=
      ⟨fun x ↦ ⟨19 + x.val, by omega⟩, fun x y h ↦ Fin.ext (by
        have hv := congrArg (fun z : Fin 31 ↦ z.val) h; dsimp only at hv; omega)⟩
    have himg : F_c2 = Y₂.map emb2 := by
      ext u
      simp only [F_c2, Y₂, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨huF, h19⟩ ↦
        ⟨⟨u.val - 19, by omega⟩, ?_, Fin.ext (by change 19 + (u.val - 19) = u.val; omega)⟩, ?_⟩
      · change abCopy2Map (abInternalEmbed ⟨u.val - 19, by omega⟩) ∈ F
        rw [abCopy2Map_abInternalEmbed]
        have hu_eq :
            (⟨19 + (⟨u.val - 19, by omega⟩ : Fin 12).val, by omega⟩ : Fin 31) = u :=
          Fin.ext (by change 19 + (u.val - 19) = u.val; omega)
        rwa [hu_eq]
      · rintro ⟨x, hxF, rfl⟩
        change abCopy2Map (abInternalEmbed x) ∈ F at hxF
        rw [abCopy2Map_abInternalEmbed] at hxF
        exact ⟨hxF, by change 19 ≤ 19 + x.val; omega⟩
    rw [himg, Finset.card_map]
  have hterm1 : (abTermG ∈ F₁ ∧ abTermH ∈ F₁) ↔ ((0 : Fin 7) ∈ S ∧ (1 : Fin 7) ∈ S) := by
    simp only [F₁, S, abCopy1GraphEmbed, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  have hterm2 : (abTermG ∈ F₂ ∧ abTermH ∈ F₂) ↔ ((2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S) := by
    simp only [F₂, S, abCopy2GraphEmbed, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  change Y₁.card ≤ 6 - if abTermG ∈ F₁ ∧ abTermH ∈ F₁ then 1 else 0 at hub₁
  change Y₂.card ≤ 6 - if abTermG ∈ F₂ ∧ abTermH ∈ F₂ then 1 else 0 at hub₂
  rw [abBipyramidPhi_def] at hphi
  by_cases h01 : (0 : Fin 7) ∈ S ∧ (1 : Fin 7) ∈ S <;>
    by_cases h23 : (2 : Fin 7) ∈ S ∧ (3 : Fin 7) ∈ S <;>
    simp [h01, h23] at hphi <;>
    simp [hterm1, h01] at hub₁ <;>
    simp [hterm2, h23] at hub₂ <;>
    omega

/-- Upper bound `a(H) ≤ 15` on the induced-forest number of `abSeedCoreGraph`. -/
theorem inducedForestNum_abSeedCoreGraph_le : abSeedCoreGraph.inducedForestNum ≤ 15 :=
  inducedForestNum_le_iff.mpr card_le_fifteen_of_isInducedForest_abSeedCoreGraph

/-- Upper bound `a(T) ≤ 15` on the induced-forest number of `abSeedGraph`, deduced from
`abSeedCoreGraph ≤ abSeedGraph` by edge antimonotonicity. -/
theorem inducedForestNum_abSeedGraph_le : abSeedGraph.inducedForestNum ≤ 15 :=
  (inducedForestNum_anti abSeedCoreGraph_le_abSeedGraph).trans inducedForestNum_abSeedCoreGraph_le

/-- Ordered `15`-vertex list `[16, 11, 7, 9, 14, 13, 1, 5, 3, 20, 26, 27, 22, 23, 29]` tracing the
induced path witness $W$ in `abSeedGraph`. -/
@[expose]
def abSeedPathList : List (Fin 31) :=
  [16, 11, 7, 9, 14, 13, 1, 5, 3, 20, 26, 27, 22, 23, 29]

/-- Definitional expansion of `abSeedPathList`. -/
theorem abSeedPathList_def :
    abSeedPathList = [16, 11, 7, 9, 14, 13, 1, 5, 3, 20, 26, 27, 22, 23, 29] := rfl

@[simp, grind =]
theorem length_abSeedPathList : abSeedPathList.length = 15 := rfl

/-- The `15`-vertex induced-path witness `W = abSeedPathList.toFinset`
(`{1, 3, 5, 7, 9, 11, 13, 14, 16, 20, 22, 23, 26, 27, 29}`) in `abSeedGraph`. -/
@[expose]
def abSeedPathWitness : Finset (Fin 31) := abSeedPathList.toFinset

/-- Definitional expansion of `abSeedPathWitness`. -/
theorem abSeedPathWitness_def : abSeedPathWitness = abSeedPathList.toFinset := rfl

/-- Explicit sorted set representation of `abSeedPathWitness` matching Section 5. -/
theorem abSeedPathWitness_eq_finset :
    abSeedPathWitness = {1, 3, 5, 7, 9, 11, 13, 14, 16, 20, 22, 23, 26, 27, 29} := by decide

/-- The path witness `abSeedPathWitness` has cardinality `15`. -/
@[simp, grind =]
theorem card_abSeedPathWitness : abSeedPathWitness.card = 15 := by decide

private lemma idxOf_abSeedPathList_lt {u : Fin 31} (hu : u ∈ abSeedPathWitness) :
    abSeedPathList.idxOf u < 15 := by
  revert u hu; decide

private lemma get_idxOf_abSeedPathList {u : Fin 31} (hu : u ∈ abSeedPathWitness) :
    abSeedPathList[abSeedPathList.idxOf u]'(by
      rw [length_abSeedPathList]; exact idxOf_abSeedPathList_lt hu) = u := by
  revert u hu; decide

private lemma idxOf_get_abSeedPathList (i : Fin 15) :
    abSeedPathList.idxOf (abSeedPathList[i.val]'(by rw [length_abSeedPathList]; exact i.isLt)) =
      i.val := by
  revert i; decide

/-- Explicit graph isomorphism `pathGraph 15 ≃g abSeedGraph.induce abSeedPathWitness`, certifying
that `abSeedPathWitness` induces the exact `15`-vertex path
`16-11-7-9-14-13-1-5-3-20-26-27-22-23-29` in `abSeedGraph`. -/
def abSeedPathIso : pathGraph 15 ≃g abSeedGraph.induce (abSeedPathWitness : Set (Fin 31)) where
  toFun i :=
    ⟨abSeedPathList[i.val]'(by rw [length_abSeedPathList]; exact i.isLt),
      Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem _))⟩
  invFun v := ⟨abSeedPathList.idxOf v.1, idxOf_abSeedPathList_lt v.2⟩
  left_inv i := Fin.ext (idxOf_get_abSeedPathList i)
  right_inv v := Subtype.ext (get_idxOf_abSeedPathList v.2)
  map_rel_iff' := @fun i j ↦ by revert i j; decide

/-- Definitional vertex action of `abSeedPathIso`. -/
theorem val_abSeedPathIso_apply (i : Fin 15) :
    (abSeedPathIso i).1 =
      abSeedPathList[i.val]'(by rw [length_abSeedPathList]; exact i.isLt) := by rfl

/-- The `15`-vertex subset `abSeedPathWitness` is an induced forest in `abSeedGraph`. -/
theorem isInducedForest_abSeedPathWitness :
    abSeedGraph.IsInducedForest (abSeedPathWitness : Set (Fin 31)) := by
  rw [isInducedForest_iff]
  exact abSeedPathIso.symm.isAcyclic_iff.mpr (isAcyclic_pathGraph 15)

/-- **Proposition 5.1 (exact induced-forest number)**: `abSeedGraph.inducedForestNum = 15`. -/
@[simp, grind =]
theorem inducedForestNum_abSeedGraph : abSeedGraph.inducedForestNum = 15 :=
  le_antisymm inducedForestNum_abSeedGraph_le
    (card_abSeedPathWitness ▸ isInducedForest_abSeedPathWitness.card_le_inducedForestNum)

/-- Exact induced-forest number of the substituted core graph:
`abSeedCoreGraph.inducedForestNum = 15`. -/
@[simp, grind =]
theorem inducedForestNum_abSeedCoreGraph : abSeedCoreGraph.inducedForestNum = 15 :=
  le_antisymm inducedForestNum_abSeedCoreGraph_le
    (inducedForestNum_abSeedGraph ▸ inducedForestNum_anti abSeedCoreGraph_le_abSeedGraph)

private lemma nodup_abSeedNeighbors : ∀ u : Fin 31, (abSeedNeighbors u).Nodup := by decide

/-- For every vertex `u : Fin 31`, `abSeedGraph.degree u` equals the length of its cyclic neighbor
list `abSeedNeighbors u`. -/
theorem degree_abSeedGraph_eq_length (u : Fin 31) :
    abSeedGraph.degree u = (abSeedNeighbors u).length := by
  rw [← abSeedGraph.card_neighborFinset_eq_degree]
  have heq : abSeedGraph.neighborFinset u = (abSeedNeighbors u).toFinset := by
    ext v
    rw [mem_neighborFinset, List.mem_toFinset]
    exact abSeedGraph_adj_iff_mem_abSeedNeighbors
  rw [heq, List.toFinset_card_of_nodup (nodup_abSeedNeighbors u)]

/-- Exact count of degree-`4` vertices in `abSeedGraph` (`1`). -/
theorem card_filter_degree_abSeedGraph_four :
    (Finset.univ.filter fun v : Fin 31 ↦ abSeedGraph.degree v = 4).card = 1 := by
  simp_rw [degree_abSeedGraph_eq_length]
  decide

/-- Exact count of degree-`5` vertices in `abSeedGraph` (`17`). -/
theorem card_filter_degree_abSeedGraph_five :
    (Finset.univ.filter fun v : Fin 31 ↦ abSeedGraph.degree v = 5).card = 17 := by
  simp_rw [degree_abSeedGraph_eq_length]
  decide

/-- Exact count of degree-`6` vertices in `abSeedGraph` (`6`). -/
theorem card_filter_degree_abSeedGraph_six :
    (Finset.univ.filter fun v : Fin 31 ↦ abSeedGraph.degree v = 6).card = 6 := by
  simp_rw [degree_abSeedGraph_eq_length]
  decide

/-- Exact count of degree-`7` vertices in `abSeedGraph` (`7`). -/
theorem card_filter_degree_abSeedGraph_seven :
    (Finset.univ.filter fun v : Fin 31 ↦ abSeedGraph.degree v = 7).card = 7 := by
  simp_rw [degree_abSeedGraph_eq_length]
  decide

/-- Every vertex degree of `abSeedGraph` belongs to `{4, 5, 6, 7}`. -/
theorem degree_abSeedGraph_mem_range (v : Fin 31) :
    abSeedGraph.degree v ∈ ({4, 5, 6, 7} : Finset ℕ) := by
  rw [degree_abSeedGraph_eq_length]
  revert v
  decide

/-- For every `d ∉ {4, 5, 6, 7}`, `abSeedGraph` has `0` vertices of degree `d`. -/
theorem card_filter_degree_abSeedGraph_of_notMem {d : ℕ}
    (hd : d ∉ ({4, 5, 6, 7} : Finset ℕ)) :
    (Finset.univ.filter fun v : Fin 31 ↦ abSeedGraph.degree v = d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hvd
  exact hd (hvd ▸ degree_abSeedGraph_mem_range v)

/-- **Proposition 5.1 (degree multiset)**: the degree multiset of `abSeedGraph` is
$4^1\,5^{17}\,6^6\,7^7$. -/
theorem multiset_degree_abSeedGraph :
    (Finset.univ : Finset (Fin 31)).val.map (fun v ↦ abSeedGraph.degree v) =
      Multiset.replicate 1 4 + Multiset.replicate 17 5 +
        Multiset.replicate 6 6 + Multiset.replicate 7 7 := by
  rw [Multiset.ext]
  intro d
  have hcount :
      ((Finset.univ : Finset (Fin 31)).val.map (fun v ↦ abSeedGraph.degree v)).count d =
        (Finset.univ.filter fun v : Fin 31 ↦ abSeedGraph.degree v = d).card := by
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_def]
    congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hcount, Multiset.count_add, Multiset.count_add, Multiset.count_add,
    Multiset.count_replicate, Multiset.count_replicate, Multiset.count_replicate,
    Multiset.count_replicate]
  by_cases h4 : d = 4
  · subst h4; rw [card_filter_degree_abSeedGraph_four]; decide
  · by_cases h5 : d = 5
    · subst h5; rw [card_filter_degree_abSeedGraph_five]; decide
    · by_cases h6 : d = 6
      · subst h6; rw [card_filter_degree_abSeedGraph_six]; decide
      · by_cases h7 : d = 7
        · subst h7; rw [card_filter_degree_abSeedGraph_seven]; decide
        · have hnot : d ∉ ({4, 5, 6, 7} : Finset ℕ) := by
            simp [h4, h5, h6, h7]
          rw [card_filter_degree_abSeedGraph_of_notMem hnot]
          simp [Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]

/-- Vertex `4` is the unique vertex of degree `4` in `abSeedGraph`. -/
theorem degree_abSeedGraph_eq_four_iff (v : Fin 31) :
    abSeedGraph.degree v = 4 ↔ v = 4 := by
  rw [degree_abSeedGraph_eq_length]
  revert v
  decide

/-- Every vertex `v ≠ 4` of `abSeedGraph` has degree at least `5`. -/
theorem five_le_degree_abSeedGraph_of_ne_four (v : Fin 31) (hv : v ≠ 4) :
    5 ≤ abSeedGraph.degree v := by
  have hmem := degree_abSeedGraph_mem_range v
  have hne4 : abSeedGraph.degree v ≠ 4 := mt (degree_abSeedGraph_eq_four_iff v).mp hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

/-! ### 4. Section 6 Facial Port Data (`P = (0, 4, 6)` and `R = (2, 19, 24)`) -/

/-- First ordered facial port triple $P = (0, 4, 6)$ in `abSeedGraph` (`\eqref{eq:ports}`). -/
@[expose]
def abPortP : Fin 3 → Fin 31 := ![0, 4, 6]

/-- Definitional expansion of `abPortP`. -/
theorem abPortP_def : abPortP = ![(0 : Fin 31), 4, 6] := rfl

@[simp, grind =] theorem abPortP_zero : abPortP 0 = 0 := rfl
@[simp, grind =] theorem abPortP_one : abPortP 1 = 4 := rfl
@[simp, grind =] theorem abPortP_two : abPortP 2 = 6 := rfl

/-- Second ordered facial port triple $R = (2, 19, 24)$ in `abSeedGraph` (`\eqref{eq:ports}`). -/
@[expose]
def abPortR : Fin 3 → Fin 31 := ![2, 19, 24]

/-- Definitional expansion of `abPortR`. -/
theorem abPortR_def : abPortR = ![(2 : Fin 31), 19, 24] := rfl

@[simp, grind =] theorem abPortR_zero : abPortR 0 = 2 := rfl
@[simp, grind =] theorem abPortR_one : abPortR 1 = 19 := rfl
@[simp, grind =] theorem abPortR_two : abPortR 2 = 24 := rfl

/-- The port triple `abPortP` is injective. -/
theorem injective_abPortP : Function.Injective abPortP := by decide

/-- The port triple `abPortR` is injective. -/
theorem injective_abPortR : Function.Injective abPortR := by decide

/-- Two vertices of `abPortP` are adjacent in `abSeedGraph` if and only if their indices differ. -/
theorem adj_abPortP_iff {i j : Fin 3} :
    abSeedGraph.Adj (abPortP i) (abPortP j) ↔ i ≠ j := by
  revert i j; decide

/-- Two vertices of `abPortR` are adjacent in `abSeedGraph` if and only if their indices differ. -/
theorem adj_abPortR_iff {i j : Fin 3} :
    abSeedGraph.Adj (abPortR i) (abPortR j) ↔ i ≠ j := by
  revert i j; decide

/-- The vertex set `Set.range abPortP` (`{0, 4, 6}`) is a clique in `abSeedGraph`. -/
theorem isClique_range_abPortP : abSeedGraph.IsClique (Set.range abPortP) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact adj_abPortP_iff.mpr fun hij ↦ hne (congrArg abPortP hij)

/-- The vertex set `Set.range abPortR` (`{2, 19, 24}`) is a clique in `abSeedGraph`. -/
theorem isClique_range_abPortR : abSeedGraph.IsClique (Set.range abPortR) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact adj_abPortR_iff.mpr fun hij ↦ hne (congrArg abPortR hij)

/-- `Finset.univ.image abPortP` (`{0, 4, 6}`) forms a `3`-clique (triangle) in `abSeedGraph`. -/
theorem isThreeClique_abPortP : abSeedGraph.IsNClique 3 (Finset.univ.image abPortP) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact isClique_range_abPortP
  · rw [Finset.card_image_of_injective _ injective_abPortP, Finset.card_univ, Fintype.card_fin]

/-- `Finset.univ.image abPortR` (`{2, 19, 24}`) forms a `3`-clique (triangle) in `abSeedGraph`. -/
theorem isThreeClique_abPortR : abSeedGraph.IsNClique 3 (Finset.univ.image abPortR) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact isClique_range_abPortR
  · rw [Finset.card_image_of_injective _ injective_abPortR, Finset.card_univ, Fintype.card_fin]

/-- The two facial ports `abPortP` (`{0, 4, 6}`) and `abPortR` (`{2, 19, 24}`) are
vertex-disjoint. -/
theorem disjoint_range_abPortP_range_abPortR :
    Disjoint (Set.range abPortP) (Set.range abPortR) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  revert i j hj
  decide

/-- The facial port `abPortP` (`{0, 4, 6}`) is disjoint from the `15`-vertex path witness
`abSeedPathWitness`. -/
theorem disjoint_range_abPortP_abSeedPathWitness :
    Disjoint (Set.range abPortP) (abSeedPathWitness : Set (Fin 31)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ hw
  rw [Finset.mem_coe] at hw
  revert i hw
  decide

/-- The facial port `abPortR` (`{2, 19, 24}`) is disjoint from the `15`-vertex path witness
`abSeedPathWitness`. -/
theorem disjoint_range_abPortR_abSeedPathWitness :
    Disjoint (Set.range abPortR) (abSeedPathWitness : Set (Fin 31)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ hw
  rw [Finset.mem_coe] at hw
  revert i hw
  decide

/-- Distinguished boundary dart `0 → 6` of `abSeedGraph` whose `abSeedRotation.facePerm` cycle
traces the triangular port face $P = (0, 4, 6)$. -/
@[expose]
def abPortPDart : abSeedGraph.Dart :=
  ⟨(0, 6), by decide⟩

/-- Definitional expansion of `abPortPDart`. -/
theorem abPortPDart_def : abPortPDart = ⟨((0 : Fin 31), 6), by decide⟩ := by rfl

@[simp, grind =] theorem abPortPDart_fst : abPortPDart.fst = 0 := by rfl
@[simp, grind =] theorem abPortPDart_snd : abPortPDart.snd = 6 := by rfl

/-- First `facePerm` step of `abPortPDart` has tail `4` (`abPortP 1`). -/
@[grind =]
theorem facePerm_abPortPDart_fst : (abSeedRotation.facePerm abPortPDart).fst = 4 := by rfl

/-- First `facePerm` step of `abPortPDart` has head `0` (`abPortP 0`). -/
@[grind =]
theorem facePerm_abPortPDart_snd : (abSeedRotation.facePerm abPortPDart).snd = 0 := by rfl

/-- Second `facePerm` step of `abPortPDart` has tail `6` (`abPortP 2`). -/
@[grind =]
theorem facePerm_facePerm_abPortPDart_fst :
    (abSeedRotation.facePerm (abSeedRotation.facePerm abPortPDart)).fst = 6 := by rfl

/-- Second `facePerm` step of `abPortPDart` has head `4` (`abPortP 1`). -/
@[grind =]
theorem facePerm_facePerm_abPortPDart_snd :
    (abSeedRotation.facePerm (abSeedRotation.facePerm abPortPDart)).snd = 4 := by rfl

/-- Applying `abSeedRotation.facePerm` three times to `abPortPDart` returns `abPortPDart`. -/
theorem facePerm_three_abPortPDart :
    abSeedRotation.facePerm (abSeedRotation.facePerm (abSeedRotation.facePerm abPortPDart)) =
      abPortPDart :=
  isTriangularRotation_abSeedRotation.facePerm_apply_three abPortPDart

/-- The `facePerm` cycle of `abPortPDart` visits `(abPortP 0, abPortP 1, abPortP 2) = (0, 4, 6)`. -/
theorem abPortPDart_face_triple :
    (abPortPDart.fst,
      (abSeedRotation.facePerm abPortPDart).fst,
      (abSeedRotation.facePerm (abSeedRotation.facePerm abPortPDart)).fst) =
      (abPortP 0, abPortP 1, abPortP 2) := by rfl

/-- Distinguished boundary dart `2 → 24` of `abSeedGraph` whose `abSeedRotation.facePerm` cycle
traces the triangular port face $R = (2, 19, 24)$ ($gaf$ in Copy 2). -/
@[expose]
def abPortRDart : abSeedGraph.Dart :=
  ⟨(2, 24), by decide⟩

/-- Definitional expansion of `abPortRDart`. -/
theorem abPortRDart_def : abPortRDart = ⟨((2 : Fin 31), 24), by decide⟩ := by rfl

@[simp, grind =] theorem abPortRDart_fst : abPortRDart.fst = 2 := by rfl
@[simp, grind =] theorem abPortRDart_snd : abPortRDart.snd = 24 := by rfl

/-- First `facePerm` step of `abPortRDart` has tail `19` (`abPortR 1`). -/
@[grind =]
theorem facePerm_abPortRDart_fst : (abSeedRotation.facePerm abPortRDart).fst = 19 := by rfl

/-- First `facePerm` step of `abPortRDart` has head `2` (`abPortR 0`). -/
@[grind =]
theorem facePerm_abPortRDart_snd : (abSeedRotation.facePerm abPortRDart).snd = 2 := by rfl

/-- Second `facePerm` step of `abPortRDart` has tail `24` (`abPortR 2`). -/
@[grind =]
theorem facePerm_facePerm_abPortRDart_fst :
    (abSeedRotation.facePerm (abSeedRotation.facePerm abPortRDart)).fst = 24 := by rfl

/-- Second `facePerm` step of `abPortRDart` has head `19` (`abPortR 1`). -/
@[grind =]
theorem facePerm_facePerm_abPortRDart_snd :
    (abSeedRotation.facePerm (abSeedRotation.facePerm abPortRDart)).snd = 19 := by rfl

/-- Applying `abSeedRotation.facePerm` three times to `abPortRDart` returns `abPortRDart`. -/
theorem facePerm_three_abPortRDart :
    abSeedRotation.facePerm (abSeedRotation.facePerm (abSeedRotation.facePerm abPortRDart)) =
      abPortRDart :=
  isTriangularRotation_abSeedRotation.facePerm_apply_three abPortRDart

/-- The `facePerm` cycle of `abPortRDart` visits
`(abPortR 0, abPortR 1, abPortR 2) = (2, 19, 24)`. -/
theorem abPortRDart_face_triple :
    (abPortRDart.fst,
      (abSeedRotation.facePerm abPortRDart).fst,
      (abSeedRotation.facePerm (abSeedRotation.facePerm abPortRDart)).fst) =
      (abPortR 0, abPortR 1, abPortR 2) := by rfl

/-- The facial boundary darts `abPortPDart` and `abPortRDart` lie in distinct face cycles of
`abSeedRotation`. -/
theorem not_sameCycle_facePerm_abPortPDart_abPortRDart :
    ¬ abSeedRotation.facePerm.SameCycle abPortPDart abPortRDart := by
  intro hsc
  obtain ⟨r, hr⟩ := hsc.exists_nat_pow_eq
  set F := abSeedRotation.facePerm
  have hm : Function.minimalPeriod F abPortPDart = 3 :=
    isTriangularRotation_abSeedRotation abPortPDart
  have hmod : (F ^ (r % 3)) abPortPDart = abPortRDart := by
    rw [← hr, ← hm]
    simpa only [Perm.coe_pow] using
      Function.iterate_mod_minimalPeriod_eq (f := F) (x := abPortPDart) (n := r)
  have hlt : r % 3 < 3 := Nat.mod_lt r (by omega)
  rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h0 | h1 | h2
  · rw [h0, pow_zero, Perm.one_apply] at hmod
    have hfst := congrArg (fun d : abSeedGraph.Dart ↦ d.fst) hmod
    rw [abPortPDart_fst, abPortRDart_fst] at hfst
    exact absurd hfst (by decide)
  · rw [h1, pow_one] at hmod
    have hfst := congrArg (fun d : abSeedGraph.Dart ↦ d.fst) hmod
    dsimp only [F] at hfst
    rw [facePerm_abPortPDart_fst, abPortRDart_fst] at hfst
    exact absurd hfst (by decide)
  · rw [h2, show (F ^ 2) abPortPDart = F (F abPortPDart) by
      simp [pow_succ, pow_zero, Perm.mul_apply]] at hmod
    have hfst := congrArg (fun d : abSeedGraph.Dart ↦ d.fst) hmod
    dsimp only [F] at hfst
    rw [facePerm_facePerm_abPortPDart_fst, abPortRDart_fst] at hfst
    exact absurd hfst (by decide)

/-- Degree of `abPortP 0 = 0` in `abSeedGraph` (`7`). -/
theorem degree_abPortP_zero : abSeedGraph.degree (abPortP 0) = 7 := by
  rw [degree_abSeedGraph_eq_length]; rfl

/-- Degree of `abPortP 1 = 4` in `abSeedGraph` (`4`). -/
theorem degree_abPortP_one : abSeedGraph.degree (abPortP 1) = 4 := by
  rw [degree_abSeedGraph_eq_length]; rfl

/-- Degree of `abPortP 2 = 6` in `abSeedGraph` (`7`). -/
theorem degree_abPortP_two : abSeedGraph.degree (abPortP 2) = 7 := by
  rw [degree_abSeedGraph_eq_length]; rfl

/-- **Eq. `\eqref{eq:portdegrees}` for $P$**: $\deg_T(P) = (7, 4, 7)$. -/
theorem degree_abPortP_triple :
    (abSeedGraph.degree (abPortP 0),
      abSeedGraph.degree (abPortP 1),
      abSeedGraph.degree (abPortP 2)) = (7, 4, 7) := by
  rw [degree_abPortP_zero, degree_abPortP_one, degree_abPortP_two]

/-- Degree of `abPortR 0 = 2` in `abSeedGraph` (`7`). -/
theorem degree_abPortR_zero : abSeedGraph.degree (abPortR 0) = 7 := by
  rw [degree_abSeedGraph_eq_length]; rfl

/-- Degree of `abPortR 1 = 19` in `abSeedGraph` (`6`). -/
theorem degree_abPortR_one : abSeedGraph.degree (abPortR 1) = 6 := by
  rw [degree_abSeedGraph_eq_length]; rfl

/-- Degree of `abPortR 2 = 24` in `abSeedGraph` (`6`). -/
theorem degree_abPortR_two : abSeedGraph.degree (abPortR 2) = 6 := by
  rw [degree_abSeedGraph_eq_length]; rfl

/-- **Eq. `\eqref{eq:portdegrees}` for $R$**: $\deg_T(R) = (7, 6, 6)$. -/
theorem degree_abPortR_triple :
    (abSeedGraph.degree (abPortR 0),
      abSeedGraph.degree (abPortR 1),
      abSeedGraph.degree (abPortR 2)) = (7, 6, 6) := by
  rw [degree_abPortR_zero, degree_abPortR_one, degree_abPortR_two]

/-- Every degree-`5` vertex of `abSeedGraph` lies outside both facial ports `abPortP` and
`abPortR`. -/
theorem notMem_ports_of_degree_abSeedGraph_eq_five (v : Fin 31)
    (hv : abSeedGraph.degree v = 5) :
    v ∉ Set.range abPortP ∧ v ∉ Set.range abPortR := by
  rw [degree_abSeedGraph_eq_length] at hv
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> exact absurd hv (by decide)
  · rintro ⟨i, rfl⟩
    fin_cases i <;> exact absurd hv (by decide)

end Papers.arxiv_2608_17350
