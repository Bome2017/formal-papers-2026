module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, "Generating Dicke State
   Graphs", arXiv:2609.22564 (v1), https://arxiv.org/abs/2609.22564. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.DickeState
public import Papers.arxiv_2609_22564.ExperimentGraph

/-!
# Doubled Complete Bipartite $K_{3,3}$ Counterexample and Experiment Graph Symmetries

This module formalizes experiment graph automorphisms, vertex-transitivity, and edge-transitivity,
and constructs the doubled complete bipartite experiment graph on $K_{3,3}$ showing that vertex-
and edge-transitivity together with excitation balance do not suffice to generate Dicke states:
1. Automorphisms `ExperimentGraph.Aut` of photonic experiment graphs preserving active optical
   paths, active crystals, incidence relations, and half-edge photon mode colorings, together
   with `ExperimentGraph.IsVertexTransitive` and `ExperimentGraph.IsEdgeTransitive`.
2. The doubled complete bipartite experiment graph `doubleBipartiteGraph X Y` and its $K_{3,3}$
   specialization `doubleK33Graph` on $6$ optical paths and $18$ crystals, proved to be
   excitation-balanced (`doubleK33Graph_isExcitationBalanced`), single-excitation
   (`doubleK33Graph_isSingleExcitation`), vertex-transitive
   (`doubleK33Graph_isVertexTransitive`), and edge-transitive (`doubleK33Graph_isEdgeTransitive`).
3. Classification of the $48$ coincidences of `doubleK33Graph` (`doubleK33Graph_card_coincidence`),
   proof that every coincidence registers Hamming weight $3$
   (`doubleK33Graph_bitWeight_registeredWord_eq`), the exact multiplicity formula
   $\mu(x) = r!(3 - r)!$ (`doubleK33Graph_multiplicity_eq`), support cardinality $20$ across all
   weight-$3$ bitstrings (`doubleK33Graph_card_support_multiplicity`), explicit multiplicities
   $6$ on `111000` and `000111` (`doubleK33Graph_multiplicity_111000`,
   `doubleK33Graph_multiplicity_000111`) and $2$ on all other weight-$3$ bitstrings
   (`doubleK33Graph_multiplicity_other_weight_three`), and non-proportionality of the
   post-selected state to $|D_3^6\rangle$ (`doubleK33Graph_not_areProportional_dickeState`,
   `doubleK33Graph_not_areProportional_qubitTensor_dickeState`), proved in Lean with standard
   axioms.

## Main declarations

- `Papers.arxiv_2609_22564.ExperimentGraph.Aut`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsVertexTransitive`,
  `Papers.arxiv_2609_22564.ExperimentGraph.IsEdgeTransitive`: experiment graph automorphisms and
  vertex/edge transitivity predicates.
- `Papers.arxiv_2609_22564.DoubleBipartiteEdge`,
  `Papers.arxiv_2609_22564.doubleBipartiteGraph`,
  `Papers.arxiv_2609_22564.doubleK33Graph`,
  `Papers.arxiv_2609_22564.k33VertexEquiv`: doubled complete bipartite experiment graph
  construction and $6$-mode vertex enumeration on $K_{3,3}$.
- `Papers.arxiv_2609_22564.doubleK33Graph_card_crystals`,
  `Papers.arxiv_2609_22564.doubleK33Graph_isExcitationBalanced`,
  `Papers.arxiv_2609_22564.doubleK33Graph_isSingleExcitation`,
  `Papers.arxiv_2609_22564.doubleK33Graph_isVertexTransitive`,
  `Papers.arxiv_2609_22564.doubleK33Graph_isEdgeTransitive`: crystal count, excitation
  balance, single-excitation property, vertex-transitivity, and edge-transitivity of
  `doubleK33Graph`.
- `Papers.arxiv_2609_22564.doubleK33Graph_bitWeight_registeredWord_eq`,
  `Papers.arxiv_2609_22564.doubleK33Graph_card_coincidence`,
  `Papers.arxiv_2609_22564.doubleK33Graph_multiplicity_eq`,
  `Papers.arxiv_2609_22564.doubleK33Graph_multiplicity_eq_zero_of_ne`,
  `Papers.arxiv_2609_22564.doubleK33Graph_forall_weight_three_pos`,
  `Papers.arxiv_2609_22564.doubleK33Graph_card_support_multiplicity`,
  `Papers.arxiv_2609_22564.k33Word111000`, `Papers.arxiv_2609_22564.k33Word000111`,
  `Papers.arxiv_2609_22564.doubleK33Graph_multiplicity_111000`,
  `Papers.arxiv_2609_22564.doubleK33Graph_multiplicity_000111`,
  `Papers.arxiv_2609_22564.doubleK33Graph_multiplicity_other_weight_three`,
  `Papers.arxiv_2609_22564.doubleK33Graph_not_areProportional_dickeState`,
  `Papers.arxiv_2609_22564.doubleK33Graph_not_areProportional_qubitTensor_dickeState`:
  coincidence counting, pattern multiplicities, and non-proportionality to $|D_3^6\rangle$.

## Source correspondence

- `main.tex` (`arXiv:2609.22564v1`, Section 4,
  , ):
  - `ExperimentGraph.Aut`, `ExperimentGraph.IsVertexTransitive`,
    `ExperimentGraph.IsEdgeTransitive`
  - `DoubleBipartiteEdge`, `doubleBipartiteGraph`, `doubleK33Graph`, `k33VertexEquiv`,
    `doubleK33Graph_card_crystals`, `doubleK33Graph_isExcitationBalanced`,
    `doubleK33Graph_isSingleExcitation`, `doubleK33Graph_isVertexTransitive`,
    `doubleK33Graph_isEdgeTransitive`
  - `doubleK33Graph_bitWeight_registeredWord_eq`, `doubleK33Graph_card_coincidence`,
    `doubleK33Graph_multiplicity_eq`, `doubleK33Graph_multiplicity_eq_zero_of_ne`,
    `doubleK33Graph_forall_weight_three_pos`, `doubleK33Graph_card_support_multiplicity`,
    `k33Word111000`, `k33Word000111`, `doubleK33Graph_multiplicity_111000`,
    `doubleK33Graph_multiplicity_000111`, `doubleK33Graph_multiplicity_other_weight_three`,
    `doubleK33Graph_not_areProportional_dickeState`,
    `doubleK33Graph_not_areProportional_qubitTensor_dickeState`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Graph

namespace Papers.arxiv_2609_22564

/-! ### Experiment Graph Automorphisms and Transitivity -/

namespace ExperimentGraph

variable {V E : Type*}

/-- An automorphism of a photonic experiment graph `G` consists of ambient permutations
`toVertexEquiv` and `toEdgeEquiv` preserving the active vertex set `V(G.graph)`, the active
crystal set `E(G.graph)`, binary endpoint incidence `IsLink`, and half-edge photon mode colors
`armColor`. -/
@[ext]
structure Aut (G : ExperimentGraph V E) where
  /-- Ambient permutation of optical path identifiers. -/
  toVertexEquiv : V ≃ V
  /-- Ambient permutation of crystal identifiers. -/
  toEdgeEquiv : E ≃ E
  /-- Preservation of the active optical-path vertex set `V(G.graph)`. -/
  vertexSet_image : toVertexEquiv '' V(G.graph) = V(G.graph)
  /-- Preservation of the active crystal edge set `E(G.graph)`. -/
  edgeSet_image : toEdgeEquiv '' E(G.graph) = E(G.graph)
  /-- Preservation and reflection of binary endpoint incidence. -/
  isLink_congr :
    ∀ e u v, G.graph.IsLink (toEdgeEquiv e) (toVertexEquiv u) (toVertexEquiv v) ↔
      G.graph.IsLink e u v
  /-- Preservation of half-edge photon mode colors. -/
  armColor_congr : ∀ e v, G.armColor (toEdgeEquiv e) (toVertexEquiv v) = G.armColor e v

namespace Aut

/-- The identity automorphism of an experiment graph `G`. -/
def refl (G : ExperimentGraph V E) : G.Aut where
  toVertexEquiv := Equiv.refl V
  toEdgeEquiv := Equiv.refl E
  vertexSet_image := Set.image_id _
  edgeSet_image := Set.image_id _
  isLink_congr _ _ _ := Iff.rfl
  armColor_congr _ _ := rfl

/-- The inverse of an experiment graph automorphism `φ`. -/
def symm {G : ExperimentGraph V E} (φ : G.Aut) : G.Aut where
  toVertexEquiv := φ.toVertexEquiv.symm
  toEdgeEquiv := φ.toEdgeEquiv.symm
  vertexSet_image := by
    calc
      φ.toVertexEquiv.symm '' V(G.graph) =
          φ.toVertexEquiv.symm '' (φ.toVertexEquiv '' V(G.graph)) := by
        rw [φ.vertexSet_image]
      _ = V(G.graph) := Equiv.symm_image_image _ _
  edgeSet_image := by
    calc
      φ.toEdgeEquiv.symm '' E(G.graph) =
          φ.toEdgeEquiv.symm '' (φ.toEdgeEquiv '' E(G.graph)) := by
        rw [φ.edgeSet_image]
      _ = E(G.graph) := Equiv.symm_image_image _ _
  isLink_congr e u v := by
    calc
      G.graph.IsLink (φ.toEdgeEquiv.symm e) (φ.toVertexEquiv.symm u) (φ.toVertexEquiv.symm v) ↔
          G.graph.IsLink (φ.toEdgeEquiv (φ.toEdgeEquiv.symm e))
            (φ.toVertexEquiv (φ.toVertexEquiv.symm u))
            (φ.toVertexEquiv (φ.toVertexEquiv.symm v)) :=
        (φ.isLink_congr _ _ _).symm
      _ ↔ G.graph.IsLink e u v := by simp
  armColor_congr e v := by
    calc
      G.armColor (φ.toEdgeEquiv.symm e) (φ.toVertexEquiv.symm v) =
          G.armColor (φ.toEdgeEquiv (φ.toEdgeEquiv.symm e))
            (φ.toVertexEquiv (φ.toVertexEquiv.symm v)) :=
        (φ.armColor_congr _ _).symm
      _ = G.armColor e v := by simp

/-- Composition of two experiment graph automorphisms `φ` followed by `ψ`. -/
def trans {G : ExperimentGraph V E} (φ ψ : G.Aut) : G.Aut where
  toVertexEquiv := φ.toVertexEquiv.trans ψ.toVertexEquiv
  toEdgeEquiv := φ.toEdgeEquiv.trans ψ.toEdgeEquiv
  vertexSet_image := by
    rw [Equiv.coe_trans, Set.image_comp, φ.vertexSet_image, ψ.vertexSet_image]
  edgeSet_image := by
    rw [Equiv.coe_trans, Set.image_comp, φ.edgeSet_image, ψ.edgeSet_image]
  isLink_congr e u v := (ψ.isLink_congr _ _ _).trans (φ.isLink_congr _ _ _)
  armColor_congr e v := (ψ.armColor_congr _ _).trans (φ.armColor_congr _ _)

/-- Evaluation of the vertex permutation of `φ.trans ψ`. -/
@[simp]
theorem trans_toVertexEquiv {G : ExperimentGraph V E} (φ ψ : G.Aut) (v : V) :
    (φ.trans ψ).toVertexEquiv v = ψ.toVertexEquiv (φ.toVertexEquiv v) :=
  rfl

/-- Evaluation of the crystal permutation of `φ.trans ψ`. -/
@[simp]
theorem trans_toEdgeEquiv {G : ExperimentGraph V E} (φ ψ : G.Aut) (e : E) :
    (φ.trans ψ).toEdgeEquiv e = ψ.toEdgeEquiv (φ.toEdgeEquiv e) :=
  rfl

/-- An automorphism preserves and reflects unary incidence. -/
theorem inc_congr {G : ExperimentGraph V E} (φ : G.Aut) (e : E) (v : V) :
    G.graph.Inc (φ.toEdgeEquiv e) (φ.toVertexEquiv v) ↔ G.graph.Inc e v := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨φ.toVertexEquiv.symm w, (φ.isLink_congr e v (φ.toVertexEquiv.symm w)).mp ?_⟩
    simpa using hw
  · rintro ⟨w, hw⟩
    exact ⟨φ.toVertexEquiv w, (φ.isLink_congr e v w).mpr hw⟩

end Aut

/-- An experiment graph `G` is vertex-transitive if for any two active optical paths
`u, v ∈ V(G.graph)`, there exists an automorphism mapping `u` to `v`. -/
def IsVertexTransitive (G : ExperimentGraph V E) : Prop :=
  ∀ u v : V, u ∈ V(G.graph) → v ∈ V(G.graph) → ∃ φ : G.Aut, φ.toVertexEquiv u = v

/-- Definitional expansion of `ExperimentGraph.IsVertexTransitive`. -/
theorem isVertexTransitive_def (G : ExperimentGraph V E) :
    G.IsVertexTransitive ↔
      ∀ u v : V, u ∈ V(G.graph) → v ∈ V(G.graph) → ∃ φ : G.Aut, φ.toVertexEquiv u = v :=
  Iff.rfl

/-- Subtype equivalence characterization of `ExperimentGraph.IsVertexTransitive`. -/
theorem isVertexTransitive_iff (G : ExperimentGraph V E) :
    G.IsVertexTransitive ↔ ∀ u v : V(G.graph), ∃ φ : G.Aut, φ.toVertexEquiv u.1 = v.1 :=
  ⟨fun h u v ↦ h u.1 v.1 u.2 v.2, fun h u v hu hv ↦ h ⟨u, hu⟩ ⟨v, hv⟩⟩

/-- An experiment graph `G` is edge-transitive if for any two active crystals
`e₁, e₂ ∈ E(G.graph)`, there exists an automorphism mapping `e₁` to `e₂`. -/
def IsEdgeTransitive (G : ExperimentGraph V E) : Prop :=
  ∀ e₁ e₂ : E, e₁ ∈ E(G.graph) → e₂ ∈ E(G.graph) → ∃ φ : G.Aut, φ.toEdgeEquiv e₁ = e₂

/-- Definitional expansion of `ExperimentGraph.IsEdgeTransitive`. -/
theorem isEdgeTransitive_def (G : ExperimentGraph V E) :
    G.IsEdgeTransitive ↔
      ∀ e₁ e₂ : E, e₁ ∈ E(G.graph) → e₂ ∈ E(G.graph) → ∃ φ : G.Aut, φ.toEdgeEquiv e₁ = e₂ :=
  Iff.rfl

/-- Subtype equivalence characterization of `ExperimentGraph.IsEdgeTransitive`. -/
theorem isEdgeTransitive_iff (G : ExperimentGraph V E) :
    G.IsEdgeTransitive ↔ ∀ e₁ e₂ : E(G.graph), ∃ φ : G.Aut, φ.toEdgeEquiv e₁.1 = e₂.1 :=
  ⟨fun h e₁ e₂ ↦ h e₁.1 e₂.1 e₁.2 e₂.2, fun h e₁ e₂ he₁ he₂ ↦ h ⟨e₁, he₁⟩ ⟨e₂, he₂⟩⟩

end ExperimentGraph

/-! ### Doubled Complete Bipartite Experiment Graph $K_{3,3}$ -/

/-- Edge index type for the doubled complete bipartite experiment graph between parts `X` and
`Y`: `Sum.inl (x, y)` emits $|1_x, 0_y\rangle$ and `Sum.inr (x, y)` emits $|0_x, 1_y\rangle$. -/
abbrev DoubleBipartiteEdge (X Y : Type*) : Type _ :=
  (X × Y) ⊕ (X × Y)

/-- The doubled complete bipartite experiment graph on vertex set `X ⊕ Y`, where every pair
`(x, y) ∈ X × Y` carries two parallel crystals linking `Sum.inl x` and `Sum.inr y`: `Sum.inl (x, y)`
emits an excited photon into `Sum.inl x` and a ground photon into `Sum.inr y`, while
`Sum.inr (x, y)` emits a ground photon into `Sum.inl x` and an excited photon into `Sum.inr y`. -/
noncomputable def doubleBipartiteGraph (X Y : Type*) :
    ExperimentGraph (X ⊕ Y) (DoubleBipartiteEdge X Y) where
  graph := graphOfEndpoints
    (Sum.elim (fun p : X × Y ↦ (Sum.inl p.1, Sum.inr p.2))
      (fun p : X × Y ↦ (Sum.inl p.1, Sum.inr p.2)))
  loopless := by
    rw [graphOfEndpoints_loopless_iff]
    rintro (⟨x, y⟩ | ⟨x, y⟩) <;> exact Sum.inl_ne_inr
  armColor e v := by
    classical
    exact match e, v with
      | .inl (x, _), .inl x' => if x' = x then .excited else .ground
      | .inl (_, _), .inr _ => .ground
      | .inr (_, _), .inl _ => .ground
      | .inr (_, y), .inr y' => if y' = y then .excited else .ground
  armColor_of_not_inc e v hinc := by
    rw [graphOfEndpoints_inc_iff] at hinc
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases v with x' | y'
    · have hx : x' ≠ x := fun h ↦ hinc (Or.inl (congrArg Sum.inl h))
      simp [hx]
    · rfl
    · rfl
    · have hy : y' ≠ y := fun h ↦ hinc (Or.inr (congrArg Sum.inr h))
      simp [hy]

/-- The active vertex set of `doubleBipartiteGraph X Y` is `Set.univ`. -/
@[simp]
theorem vertexSet_doubleBipartiteGraph (X Y : Type*) :
    V((doubleBipartiteGraph X Y).graph) = Set.univ :=
  rfl

/-- The active crystal set of `doubleBipartiteGraph X Y` is `Set.univ`. -/
@[simp]
theorem edgeSet_doubleBipartiteGraph (X Y : Type*) :
    E((doubleBipartiteGraph X Y).graph) = Set.univ :=
  rfl

/-- Binary incidence of a left-excited crystal `Sum.inl (x, y)` in `doubleBipartiteGraph X Y`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_isLink_inl (X Y : Type*) (x : X) (y : Y) (u v : X ⊕ Y) :
    (doubleBipartiteGraph X Y).graph.IsLink (Sum.inl (x, y)) u v ↔
      s(u, v) = s(Sum.inl x, Sum.inr y) :=
  Iff.rfl

/-- Binary incidence of a right-excited crystal `Sum.inr (x, y)` in `doubleBipartiteGraph X Y`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_isLink_inr (X Y : Type*) (x : X) (y : Y) (u v : X ⊕ Y) :
    (doubleBipartiteGraph X Y).graph.IsLink (Sum.inr (x, y)) u v ↔
      s(u, v) = s(Sum.inl x, Sum.inr y) :=
  Iff.rfl

/-- Unary incidence of a left-excited crystal `Sum.inl (x, y)` in `doubleBipartiteGraph X Y`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_inc_inl (X Y : Type*) (x : X) (y : Y) (v : X ⊕ Y) :
    (doubleBipartiteGraph X Y).graph.Inc (Sum.inl (x, y)) v ↔ v = Sum.inl x ∨ v = Sum.inr y :=
  graphOfEndpoints_inc_iff _ (Sum.inl (x, y)) v

/-- Unary incidence of a right-excited crystal `Sum.inr (x, y)` in `doubleBipartiteGraph X Y`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_inc_inr (X Y : Type*) (x : X) (y : Y) (v : X ⊕ Y) :
    (doubleBipartiteGraph X Y).graph.Inc (Sum.inr (x, y)) v ↔ v = Sum.inl x ∨ v = Sum.inr y :=
  graphOfEndpoints_inc_iff _ (Sum.inr (x, y)) v

/-- A left-excited crystal `Sum.inl (x, y)` emits `.excited` into `Sum.inl x`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_armColor_inl_inl_self (X Y : Type*) (x : X) (y : Y) :
    (doubleBipartiteGraph X Y).armColor (Sum.inl (x, y)) (Sum.inl x) = .excited := by
  simp [doubleBipartiteGraph]

/-- A left-excited crystal `Sum.inl (x, y)` emits `.ground` into `Sum.inl x'` for `x' ≠ x`. -/
theorem doubleBipartiteGraph_armColor_inl_inl_of_ne (X Y : Type*) {x x' : X} (h : x' ≠ x)
    {y : Y} :
    (doubleBipartiteGraph X Y).armColor (Sum.inl (x, y)) (Sum.inl x') = .ground := by
  simp [doubleBipartiteGraph, h]

/-- A left-excited crystal `Sum.inl (x, y)` emits `.ground` into every `Sum.inr y'`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_armColor_inl_inr (X Y : Type*) (x : X) (y y' : Y) :
    (doubleBipartiteGraph X Y).armColor (Sum.inl (x, y)) (Sum.inr y') = .ground :=
  rfl

/-- A right-excited crystal `Sum.inr (x, y)` emits `.ground` into every `Sum.inl x'`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_armColor_inr_inl (X Y : Type*) (x x' : X) (y : Y) :
    (doubleBipartiteGraph X Y).armColor (Sum.inr (x, y)) (Sum.inl x') = .ground :=
  rfl

/-- A right-excited crystal `Sum.inr (x, y)` emits `.excited` into `Sum.inr y`. -/
@[simp, grind =]
theorem doubleBipartiteGraph_armColor_inr_inr_self (X Y : Type*) (x : X) (y : Y) :
    (doubleBipartiteGraph X Y).armColor (Sum.inr (x, y)) (Sum.inr y) = .excited := by
  simp [doubleBipartiteGraph]

/-- A right-excited crystal `Sum.inr (x, y)` emits `.ground` into `Sum.inr y'` for `y' ≠ y`. -/
theorem doubleBipartiteGraph_armColor_inr_inr_of_ne (X Y : Type*) {x : X} {y y' : Y}
    (h : y' ≠ y) :
    (doubleBipartiteGraph X Y).armColor (Sum.inr (x, y)) (Sum.inr y') = .ground := by
  simp [doubleBipartiteGraph, h]

/-- Every doubled complete bipartite experiment graph is excitation-balanced. -/
theorem doubleBipartiteGraph_isExcitationBalanced (X Y : Type*) :
    (doubleBipartiteGraph X Y).IsExcitationBalanced := by
  rw [ExperimentGraph.isExcitationBalanced_iff_armColor_ne]
  intro e u v huv
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · rw [doubleBipartiteGraph_isLink_inl, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [doubleBipartiteGraph_isLink_inr, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The doubled complete bipartite experiment graph $K_{3,3}$ on $3 + 3 = 6$ optical paths and
$18$ crystals. -/
noncomputable def doubleK33Graph :
    ExperimentGraph (Fin 3 ⊕ Fin 3) (DoubleBipartiteEdge (Fin 3) (Fin 3)) :=
  doubleBipartiteGraph (Fin 3) (Fin 3)

/-- Definitional expansion of `doubleK33Graph`. -/
theorem doubleK33Graph_def : doubleK33Graph = doubleBipartiteGraph (Fin 3) (Fin 3) :=
  rfl

/-- Canonical $6$-mode vertex enumeration of `doubleK33Graph`, mapping `Sum.inl i` to
`Fin.castAdd 3 i` and `Sum.inr j` to `Fin.natAdd 3 j`. -/
def k33VertexEquiv : V(doubleK33Graph.graph) ≃ Fin 6 :=
  (Equiv.Set.univ (Fin 3 ⊕ Fin 3)).trans finSumFinEquiv

/-- Definitional expansion of `k33VertexEquiv`. -/
theorem k33VertexEquiv_def :
    k33VertexEquiv = (Equiv.Set.univ (Fin 3 ⊕ Fin 3)).trans finSumFinEquiv :=
  rfl

/-- Forward evaluation of `k33VertexEquiv` on a left-partition optical path `Sum.inl i`. -/
@[simp]
theorem k33VertexEquiv_inl (i : Fin 3) :
    k33VertexEquiv ⟨Sum.inl i, Set.mem_univ _⟩ = Fin.castAdd 3 i :=
  rfl

/-- Forward evaluation of `k33VertexEquiv` on a right-partition optical path `Sum.inr j`. -/
@[simp]
theorem k33VertexEquiv_inr (j : Fin 3) :
    k33VertexEquiv ⟨Sum.inr j, Set.mem_univ _⟩ = Fin.natAdd 3 j :=
  rfl

/-- Inverse evaluation of `k33VertexEquiv` on a left-block index `Fin.castAdd 3 i`. -/
@[simp]
theorem k33VertexEquiv_symm_castAdd (i : Fin 3) :
    k33VertexEquiv.symm (Fin.castAdd 3 i) = ⟨Sum.inl i, Set.mem_univ _⟩ := by
  apply Subtype.ext
  exact finSumFinEquiv_symm_apply_castAdd i

/-- Inverse evaluation of `k33VertexEquiv` on a right-block index `j.addNat 3`. -/
@[simp]
theorem k33VertexEquiv_symm_addNat (j : Fin 3) :
    k33VertexEquiv.symm (j.addNat 3) = ⟨Sum.inr j, Set.mem_univ _⟩ := by
  apply Subtype.ext
  rw [← Fin.natAdd_eq_addNat]
  exact finSumFinEquiv_symm_apply_natAdd j

/-- Inverse evaluation of `k33VertexEquiv` on a right-block index `Fin.natAdd 3 j`. -/
theorem k33VertexEquiv_symm_natAdd (j : Fin 3) :
    k33VertexEquiv.symm (Fin.natAdd 3 j) = ⟨Sum.inr j, Set.mem_univ _⟩ := by
  apply Subtype.ext
  exact finSumFinEquiv_symm_apply_natAdd j

/-- The doubled $K_{3,3}$ experiment graph contains $18$ crystals. -/
theorem doubleK33Graph_card_crystals :
    Fintype.card (DoubleBipartiteEdge (Fin 3) (Fin 3)) = 18 := by
  decide

/-- The doubled $K_{3,3}$ experiment graph is excitation-balanced. -/
theorem doubleK33Graph_isExcitationBalanced : doubleK33Graph.IsExcitationBalanced :=
  doubleBipartiteGraph_isExcitationBalanced (Fin 3) (Fin 3)

/-- The doubled $K_{3,3}$ experiment graph is single-excitation. -/
theorem doubleK33Graph_isSingleExcitation : doubleK33Graph.IsSingleExcitation :=
  doubleK33Graph_isExcitationBalanced.isSingleExcitation

private noncomputable def k33ProdAut (α β : Equiv.Perm (Fin 3)) : doubleK33Graph.Aut where
  toVertexEquiv := Equiv.sumCongr α β
  toEdgeEquiv := Equiv.sumCongr (Equiv.prodCongr α β) (Equiv.prodCongr α β)
  vertexSet_image := by
    simp only [doubleK33Graph_def, vertexSet_doubleBipartiteGraph, Set.image_univ,
      Equiv.range_eq_univ]
  edgeSet_image := by
    simp only [doubleK33Graph_def, edgeSet_doubleBipartiteGraph, Set.image_univ,
      Equiv.range_eq_univ]
  isLink_congr e u v := by
    rw [doubleK33Graph_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · change (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.IsLink
        (Sum.inl (α x, β y)) ((Equiv.sumCongr α β) u) ((Equiv.sumCongr α β) v) ↔
        (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.IsLink (Sum.inl (x, y)) u v
      rw [doubleBipartiteGraph_isLink_inl, doubleBipartiteGraph_isLink_inl]
      have hmap : s((Equiv.sumCongr α β) u, (Equiv.sumCongr α β) v) =
          Sym2.map (Equiv.sumCongr α β) s(u, v) := rfl
      have hrhs : s(Sum.inl (α x), Sum.inr (β y)) =
          Sym2.map (Equiv.sumCongr α β) s(Sum.inl x, Sum.inr y) := rfl
      rw [hmap, hrhs, (Sym2.map.injective (Equiv.sumCongr α β).injective).eq_iff]
    · change (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.IsLink
        (Sum.inr (α x, β y)) ((Equiv.sumCongr α β) u) ((Equiv.sumCongr α β) v) ↔
        (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.IsLink (Sum.inr (x, y)) u v
      rw [doubleBipartiteGraph_isLink_inr, doubleBipartiteGraph_isLink_inr]
      have hmap : s((Equiv.sumCongr α β) u, (Equiv.sumCongr α β) v) =
          Sym2.map (Equiv.sumCongr α β) s(u, v) := rfl
      have hrhs : s(Sum.inl (α x), Sum.inr (β y)) =
          Sym2.map (Equiv.sumCongr α β) s(Sum.inl x, Sum.inr y) := rfl
      rw [hmap, hrhs, (Sym2.map.injective (Equiv.sumCongr α β).injective).eq_iff]
  armColor_congr e v := by
    rw [doubleK33Graph_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases v with x' | y'
    · by_cases hx : x' = x
      · subst hx; simp
      · have hax : α x' ≠ α x := fun h ↦ hx (α.injective h)
        simp [doubleBipartiteGraph_armColor_inl_inl_of_ne _ _ hx,
          doubleBipartiteGraph_armColor_inl_inl_of_ne _ _ hax]
    · simp
    · simp
    · by_cases hy : y' = y
      · subst hy; simp
      · have hby : β y' ≠ β y := fun h ↦ hy (β.injective h)
        simp [doubleBipartiteGraph_armColor_inr_inr_of_ne _ _ hy,
          doubleBipartiteGraph_armColor_inr_inr_of_ne _ _ hby]

@[simp]
private theorem k33ProdAut_toVertexEquiv (α β : Equiv.Perm (Fin 3)) :
    (k33ProdAut α β).toVertexEquiv = Equiv.sumCongr α β :=
  rfl

@[simp]
private theorem k33ProdAut_toEdgeEquiv (α β : Equiv.Perm (Fin 3)) :
    (k33ProdAut α β).toEdgeEquiv = Equiv.sumCongr (Equiv.prodCongr α β) (Equiv.prodCongr α β) :=
  rfl

private noncomputable def k33SwapAut : doubleK33Graph.Aut where
  toVertexEquiv := Equiv.sumComm (Fin 3) (Fin 3)
  toEdgeEquiv :=
    { toFun := Sum.elim (fun p ↦ Sum.inr (p.2, p.1)) (fun p ↦ Sum.inl (p.2, p.1))
      invFun := Sum.elim (fun p ↦ Sum.inr (p.2, p.1)) (fun p ↦ Sum.inl (p.2, p.1))
      left_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> rfl
      right_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> rfl }
  vertexSet_image := by
    simp only [doubleK33Graph_def, vertexSet_doubleBipartiteGraph, Set.image_univ,
      Equiv.range_eq_univ]
  edgeSet_image := by
    simp only [doubleK33Graph_def, edgeSet_doubleBipartiteGraph, Set.image_univ,
      Equiv.range_eq_univ]
  isLink_congr e u v := by
    rw [doubleK33Graph_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, doubleBipartiteGraph_isLink_inr,
        doubleBipartiteGraph_isLink_inl]
      have hmap : s((Equiv.sumComm (Fin 3) (Fin 3)) u, (Equiv.sumComm (Fin 3) (Fin 3)) v) =
          Sym2.map (Equiv.sumComm (Fin 3) (Fin 3)) s(u, v) := rfl
      have hrhs : s(Sum.inl y, Sum.inr x) =
          Sym2.map (Equiv.sumComm (Fin 3) (Fin 3)) s(Sum.inl x, Sum.inr y) := by
        rw [Sym2.eq_swap]
        rfl
      rw [hmap, hrhs, (Sym2.map.injective (Equiv.sumComm (Fin 3) (Fin 3)).injective).eq_iff]
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, doubleBipartiteGraph_isLink_inl,
        doubleBipartiteGraph_isLink_inr]
      have hmap : s((Equiv.sumComm (Fin 3) (Fin 3)) u, (Equiv.sumComm (Fin 3) (Fin 3)) v) =
          Sym2.map (Equiv.sumComm (Fin 3) (Fin 3)) s(u, v) := rfl
      have hrhs : s(Sum.inl y, Sum.inr x) =
          Sym2.map (Equiv.sumComm (Fin 3) (Fin 3)) s(Sum.inl x, Sum.inr y) := by
        rw [Sym2.eq_swap]
        rfl
      rw [hmap, hrhs, (Sym2.map.injective (Equiv.sumComm (Fin 3) (Fin 3)).injective).eq_iff]
  armColor_congr e v := by
    rw [doubleK33Graph_def]
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases v with x' | y'
    · by_cases hx : x' = x
      · subst hx; simp
      · simp [doubleBipartiteGraph_armColor_inr_inr_of_ne _ _ hx,
          doubleBipartiteGraph_armColor_inl_inl_of_ne _ _ hx]
    · simp
    · simp
    · by_cases hy : y' = y
      · subst hy; simp
      · simp [doubleBipartiteGraph_armColor_inl_inl_of_ne _ _ hy,
          doubleBipartiteGraph_armColor_inr_inr_of_ne _ _ hy]

@[simp]
private theorem k33SwapAut_toVertexEquiv :
    k33SwapAut.toVertexEquiv = Equiv.sumComm (Fin 3) (Fin 3) :=
  rfl

@[simp]
private theorem k33SwapAut_toEdgeEquiv_inl (x y : Fin 3) :
    k33SwapAut.toEdgeEquiv (Sum.inl (x, y)) = Sum.inr (y, x) :=
  rfl

@[simp]
private theorem k33SwapAut_toEdgeEquiv_inr (x y : Fin 3) :
    k33SwapAut.toEdgeEquiv (Sum.inr (x, y)) = Sum.inl (y, x) :=
  rfl

/-- The doubled $K_{3,3}$ experiment graph is vertex-transitive. -/
theorem doubleK33Graph_isVertexTransitive : doubleK33Graph.IsVertexTransitive := by
  intro u v _ _
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
  · exact ⟨k33ProdAut (Equiv.swap x₁ x₂) (Equiv.refl _), by simp⟩
  · exact ⟨k33SwapAut.trans (k33ProdAut (Equiv.refl _) (Equiv.swap x₁ y₂)), by simp⟩
  · exact ⟨k33SwapAut.trans (k33ProdAut (Equiv.swap y₁ x₂) (Equiv.refl _)), by simp⟩
  · exact ⟨k33ProdAut (Equiv.refl _) (Equiv.swap y₁ y₂), by simp⟩

/-- The doubled $K_{3,3}$ experiment graph is edge-transitive. -/
theorem doubleK33Graph_isEdgeTransitive : doubleK33Graph.IsEdgeTransitive := by
  intro e₁ e₂ _ _
  rcases e₁ with ⟨x₁, y₁⟩ | ⟨x₁, y₁⟩ <;> rcases e₂ with ⟨x₂, y₂⟩ | ⟨x₂, y₂⟩
  · exact ⟨k33ProdAut (Equiv.swap x₁ x₂) (Equiv.swap y₁ y₂), by simp⟩
  · exact ⟨k33SwapAut.trans (k33ProdAut (Equiv.swap y₁ x₂) (Equiv.swap x₁ y₂)), by simp⟩
  · exact ⟨k33SwapAut.trans (k33ProdAut (Equiv.swap y₁ x₂) (Equiv.swap x₁ y₂)), by simp⟩
  · exact ⟨k33ProdAut (Equiv.swap x₁ x₂) (Equiv.swap y₁ y₂), by simp⟩

/-! ### Coincidence Classification, Pattern Multiplicities, and Non-Proportionality -/

private noncomputable def k33CoincidenceEdge (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool)
    (i : Fin 3) : E(doubleK33Graph.graph) :=
  ⟨if b i then Sum.inl (i, σ i) else Sum.inr (i, σ i), Set.mem_univ _⟩

private theorem k33CoincidenceEdge_inc_inl (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool)
    (i : Fin 3) :
    doubleK33Graph.graph.Inc (k33CoincidenceEdge σ b i).1 (Sum.inl i) := by
  change (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc
    (if b i then Sum.inl (i, σ i) else Sum.inr (i, σ i)) (Sum.inl i)
  split_ifs
  · rw [doubleBipartiteGraph_inc_inl]
    exact Or.inl rfl
  · rw [doubleBipartiteGraph_inc_inr]
    exact Or.inl rfl

private theorem k33CoincidenceEdge_inc_inr (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool)
    (i : Fin 3) :
    doubleK33Graph.graph.Inc (k33CoincidenceEdge σ b i).1 (Sum.inr (σ i)) := by
  change (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc
    (if b i then Sum.inl (i, σ i) else Sum.inr (i, σ i)) (Sum.inr (σ i))
  split_ifs
  · rw [doubleBipartiteGraph_inc_inl]
    exact Or.inr rfl
  · rw [doubleBipartiteGraph_inc_inr]
    exact Or.inr rfl

private theorem k33CoincidenceEdge_inc_iff (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool)
    (i : Fin 3) (v : Fin 3 ⊕ Fin 3) :
    doubleK33Graph.graph.Inc (k33CoincidenceEdge σ b i).1 v ↔
      v = Sum.inl i ∨ v = Sum.inr (σ i) := by
  change (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc
    (if b i then Sum.inl (i, σ i) else Sum.inr (i, σ i)) v ↔
      v = Sum.inl i ∨ v = Sum.inr (σ i)
  split_ifs
  · exact doubleBipartiteGraph_inc_inl _ _ _ _ _
  · exact doubleBipartiteGraph_inc_inr _ _ _ _ _

private noncomputable def k33CoincidenceOfPair (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :
    doubleK33Graph.Coincidence :=
  ⟨Set.range (k33CoincidenceEdge σ b), Graph.isPerfectMatching_def.mpr
    ⟨Graph.isMatching_def.mpr
      ⟨fun e _ x hloop ↦ doubleK33Graph.loopless.not_isLoopAt e.1 x hloop,
       by
        rintro e₁ ⟨i₁, rfl⟩ e₂ ⟨i₂, rfl⟩ hne v ⟨hv₁, hv₂⟩
        rw [k33CoincidenceEdge_inc_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h12 | h12
        · exact hne (congrArg (k33CoincidenceEdge σ b) (Sum.inl.inj h12))
        · exact Sum.inl_ne_inr h12
        · exact Sum.inr_ne_inl h12
        · exact hne (congrArg (k33CoincidenceEdge σ b) (σ.injective (Sum.inr.inj h12)))⟩,
     by
      rintro ⟨x | y, _⟩
      · exact ⟨k33CoincidenceEdge σ b x, ⟨x, rfl⟩, k33CoincidenceEdge_inc_inl σ b x⟩
      · refine ⟨k33CoincidenceEdge σ b (σ.symm y), ⟨σ.symm y, rfl⟩, ?_⟩
        simpa using k33CoincidenceEdge_inc_inr σ b (σ.symm y)⟩⟩

private noncomputable def k33PermFun (M : doubleK33Graph.Coincidence) (i : Fin 3) : Fin 3 :=
  match (doubleK33Graph.feedingCrystal M ⟨Sum.inl i, Set.mem_univ _⟩).1 with
  | .inl (_, y) => y
  | .inr (_, y) => y

private noncomputable def k33ModeFun (M : doubleK33Graph.Coincidence) (i : Fin 3) : Bool :=
  match (doubleK33Graph.feedingCrystal M ⟨Sum.inl i, Set.mem_univ _⟩).1 with
  | .inl _ => true
  | .inr _ => false

private theorem inc_inl_val_eq (e : DoubleBipartiteEdge (Fin 3) (Fin 3)) (i : Fin 3) :
    (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc e (Sum.inl i) →
      e = if (match e with | .inl _ => true | .inr _ => false)
        then Sum.inl (i, match e with | .inl (_, y) => y | .inr (_, y) => y)
        else Sum.inr (i, match e with | .inl (_, y) => y | .inr (_, y) => y) := by
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · rw [doubleBipartiteGraph_inc_inl]
    rintro (h | h)
    · cases Sum.inl.inj h
      rfl
    · exact False.elim (Sum.inl_ne_inr h)
  · rw [doubleBipartiteGraph_inc_inr]
    rintro (h | h)
    · cases Sum.inl.inj h
      rfl
    · exact False.elim (Sum.inl_ne_inr h)

private theorem feedingCrystal_inl_val_eq (M : doubleK33Graph.Coincidence) (i : Fin 3) :
    (doubleK33Graph.feedingCrystal M ⟨Sum.inl i, Set.mem_univ _⟩).1 =
      if k33ModeFun M i then Sum.inl (i, k33PermFun M i)
      else Sum.inr (i, k33PermFun M i) :=
  inc_inl_val_eq _ i (doubleK33Graph.inc_feedingCrystal M ⟨Sum.inl i, Set.mem_univ _⟩)

private theorem exists_inl_of_inc_inr (e : DoubleBipartiteEdge (Fin 3) (Fin 3)) (j : Fin 3) :
    (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc e (Sum.inr j) →
      ∃ x : Fin 3, (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc e (Sum.inl x) ∧
        (match e with | .inl (_, y) => y | .inr (_, y) => y) = j := by
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · rw [doubleBipartiteGraph_inc_inl]
    rintro (h | h)
    · exact False.elim (Sum.inr_ne_inl h)
    · cases Sum.inr.inj h
      exact ⟨x, (doubleBipartiteGraph_inc_inl _ _ _ _ _).mpr (Or.inl rfl), rfl⟩
  · rw [doubleBipartiteGraph_inc_inr]
    rintro (h | h)
    · exact False.elim (Sum.inr_ne_inl h)
    · cases Sum.inr.inj h
      exact ⟨x, (doubleBipartiteGraph_inc_inr _ _ _ _ _).mpr (Or.inl rfl), rfl⟩

private theorem k33PermFun_bijective (M : doubleK33Graph.Coincidence) :
    Function.Bijective (k33PermFun M) := by
  refine (Fintype.bijective_iff_surjective_and_card (k33PermFun M)).mpr ⟨fun j ↦ ?_, rfl⟩
  have hmem := doubleK33Graph.feedingCrystal_mem M ⟨Sum.inr j, Set.mem_univ _⟩
  have hinc := doubleK33Graph.inc_feedingCrystal M ⟨Sum.inr j, Set.mem_univ _⟩
  obtain ⟨x, hincL, hy⟩ := exists_inl_of_inc_inr _ j hinc
  have heq := doubleK33Graph.eq_feedingCrystal_of_inc M hmem
    (v := ⟨Sum.inl x, Set.mem_univ _⟩) hincL
  refine ⟨x, ?_⟩
  dsimp only [k33PermFun]
  rw [← heq]
  exact hy

private theorem exists_inl_inc (e : DoubleBipartiteEdge (Fin 3) (Fin 3)) :
    ∃ x : Fin 3, (doubleBipartiteGraph (Fin 3) (Fin 3)).graph.Inc e (Sum.inl x) := by
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · exact ⟨x, (doubleBipartiteGraph_inc_inl _ _ _ _ _).mpr (Or.inl rfl)⟩
  · exact ⟨x, (doubleBipartiteGraph_inc_inr _ _ _ _ _).mpr (Or.inl rfl)⟩

private noncomputable def k33CoincidenceEquiv :
    doubleK33Graph.Coincidence ≃ Equiv.Perm (Fin 3) × (Fin 3 → Bool) where
  toFun M := (Equiv.ofBijective (k33PermFun M) (k33PermFun_bijective M), k33ModeFun M)
  invFun p := k33CoincidenceOfPair p.1 p.2
  left_inv M := by
    apply Subtype.ext
    ext e
    change e ∈ Set.range (k33CoincidenceEdge
      (Equiv.ofBijective (k33PermFun M) (k33PermFun_bijective M)) (k33ModeFun M)) ↔ e ∈ M.1
    constructor
    · rintro ⟨i, rfl⟩
      have heq : k33CoincidenceEdge
          (Equiv.ofBijective (k33PermFun M) (k33PermFun_bijective M)) (k33ModeFun M) i =
          doubleK33Graph.feedingCrystal M ⟨Sum.inl i, Set.mem_univ _⟩ :=
        Subtype.ext (feedingCrystal_inl_val_eq M i).symm
      rw [heq]
      exact doubleK33Graph.feedingCrystal_mem M ⟨Sum.inl i, Set.mem_univ _⟩
    · intro he
      obtain ⟨x, hinc⟩ := exists_inl_inc e.1
      have hfc := doubleK33Graph.eq_feedingCrystal_of_inc M he
        (v := ⟨Sum.inl x, Set.mem_univ _⟩) hinc
      refine ⟨x, Subtype.ext ?_⟩
      dsimp only [k33CoincidenceEdge]
      rw [Equiv.coe_ofBijective, ← feedingCrystal_inl_val_eq M x, ← hfc]
  right_inv p := by
    rcases p with ⟨σ, b⟩
    have hfc : ∀ i : Fin 3,
        doubleK33Graph.feedingCrystal (k33CoincidenceOfPair σ b) ⟨Sum.inl i, Set.mem_univ _⟩ =
          k33CoincidenceEdge σ b i := by
      intro i
      exact (doubleK33Graph.eq_feedingCrystal_of_inc (k33CoincidenceOfPair σ b)
        (⟨i, rfl⟩ : k33CoincidenceEdge σ b i ∈ (k33CoincidenceOfPair σ b).1)
        (k33CoincidenceEdge_inc_inl σ b i)).symm
    ext i
    · simp only [Equiv.coe_ofBijective]
      dsimp only [k33PermFun]
      rw [hfc i]
      dsimp only [k33CoincidenceEdge]
      cases b i <;> rfl
    · change k33ModeFun (k33CoincidenceOfPair σ b) i = b i
      dsimp only [k33ModeFun]
      rw [hfc i]
      dsimp only [k33CoincidenceEdge]
      cases b i <;> rfl

private theorem registeredWord_k33CoincidenceOfPair_castAdd
    (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (i : Fin 3) :
    doubleK33Graph.registeredWord k33VertexEquiv (k33CoincidenceOfPair σ b) (Fin.castAdd 3 i) =
      b i := by
  rw [doubleK33Graph.registeredWord_eq_armColor_feedingCrystal, k33VertexEquiv_symm_castAdd]
  have hfc : doubleK33Graph.feedingCrystal (k33CoincidenceOfPair σ b) ⟨Sum.inl i, Set.mem_univ _⟩ =
      k33CoincidenceEdge σ b i :=
    (doubleK33Graph.eq_feedingCrystal_of_inc (k33CoincidenceOfPair σ b)
      (⟨i, rfl⟩ : k33CoincidenceEdge σ b i ∈ (k33CoincidenceOfPair σ b).1)
      (k33CoincidenceEdge_inc_inl σ b i)).symm
  rw [hfc]
  change ((doubleBipartiteGraph (Fin 3) (Fin 3)).armColor
    (if b i then Sum.inl (i, σ i) else Sum.inr (i, σ i)) (Sum.inl i)).toBool = b i
  cases hb : b i <;> simp

private theorem registeredWord_k33CoincidenceOfPair_natAdd
    (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (j : Fin 3) :
    doubleK33Graph.registeredWord k33VertexEquiv (k33CoincidenceOfPair σ b) (Fin.natAdd 3 j) =
      !(b (σ.symm j)) := by
  rw [doubleK33Graph.registeredWord_eq_armColor_feedingCrystal, k33VertexEquiv_symm_natAdd]
  have hinc : doubleK33Graph.graph.Inc (k33CoincidenceEdge σ b (σ.symm j)).1
      (⟨Sum.inr j, Set.mem_univ _⟩ : V(doubleK33Graph.graph)).1 := by
    simpa using k33CoincidenceEdge_inc_inr σ b (σ.symm j)
  have hfc : doubleK33Graph.feedingCrystal (k33CoincidenceOfPair σ b) ⟨Sum.inr j, Set.mem_univ _⟩ =
      k33CoincidenceEdge σ b (σ.symm j) :=
    (doubleK33Graph.eq_feedingCrystal_of_inc (k33CoincidenceOfPair σ b)
      (⟨σ.symm j, rfl⟩ : k33CoincidenceEdge σ b (σ.symm j) ∈ (k33CoincidenceOfPair σ b).1)
      hinc).symm
  rw [hfc]
  change ((doubleBipartiteGraph (Fin 3) (Fin 3)).armColor
    (if b (σ.symm j) then Sum.inl (σ.symm j, σ (σ.symm j))
      else Sum.inr (σ.symm j, σ (σ.symm j)))
    (Sum.inr j)).toBool = !(b (σ.symm j))
  rw [σ.apply_symm_apply]
  cases hb : b (σ.symm j) <;> simp

/-- Every coincidence of `doubleK33Graph` registers a computational-basis bitstring of Hamming
weight $3$. -/
theorem doubleK33Graph_bitWeight_registeredWord_eq (M : doubleK33Graph.Coincidence) :
    QuantumInformation.bitWeight (doubleK33Graph.registeredWord k33VertexEquiv M) = 3 := by
  obtain ⟨⟨σ, b⟩, rfl⟩ := k33CoincidenceEquiv.symm.surjective M
  change QuantumInformation.bitWeight
    (doubleK33Graph.registeredWord k33VertexEquiv (k33CoincidenceOfPair σ b)) = 3
  rw [QuantumInformation.bitWeight_eq_add_castAdd_natAdd (a := 3) (b := 3)]
  simp_rw [registeredWord_k33CoincidenceOfPair_castAdd, registeredWord_k33CoincidenceOfPair_natAdd]
  rw [QuantumInformation.bitWeight_def, QuantumInformation.bitWeight_def]
  have hsymm :
      (Finset.univ.filter fun j : Fin 3 ↦ (!b (σ.symm j)) = true).card =
        (Finset.univ.filter fun i : Fin 3 ↦ (!b i) = true).card := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ σ.symm.injective h) (fun i hi ↦ ⟨σ i, ?_, σ.symm_apply_apply i⟩)
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by rw [σ.symm_apply_apply]; exact hi.2⟩
  rw [hsymm]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun i : Fin 3 ↦ b i = true)
  simpa using hpart

/-- The doubled $K_{3,3}$ experiment graph admits $48$ coincidences. -/
theorem doubleK33Graph_card_coincidence : Fintype.card doubleK33Graph.Coincidence = 48 := by
  rw [Fintype.card_congr k33CoincidenceEquiv, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  decide

private def leftTrueEquiv (xL : Fin 3 → Bool) :
    Fin 3 ≃ {i : Fin 3 // xL i = true} ⊕ {i : Fin 3 // xL i = false} where
  toFun i := if h : xL i = true then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by
    dsimp only
    split_ifs <;> rfl
  right_inv := by rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp [hi]

private def rightFalseEquiv (xR : Fin 3 → Bool) :
    Fin 3 ≃ {j : Fin 3 // xR j = false} ⊕ {j : Fin 3 // xR j = true} where
  toFun j :=
    if h : xR j = false then Sum.inl ⟨j, h⟩
    else Sum.inr ⟨j, Bool.eq_true_of_not_eq_false h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv j := by
    dsimp only
    split_ifs <;> rfl
  right_inv := by rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;> simp [hj]

private def permFiberEquiv (xL xR : Fin 3 → Bool) :
    {σ : Equiv.Perm (Fin 3) // ∀ i : Fin 3, xR (σ i) = !xL i} ≃
      ({i : Fin 3 // xL i = true} ≃ {j : Fin 3 // xR j = false}) ×
        ({i : Fin 3 // xL i = false} ≃ {j : Fin 3 // xR j = true}) where
  toFun σ :=
    ({ toFun := fun ⟨i, hi⟩ ↦ ⟨σ.1 i, by rw [σ.2 i, hi]; rfl⟩
       invFun := fun ⟨j, hj⟩ ↦ ⟨σ.1.symm j, by
         have h := σ.2 (σ.1.symm j)
         rw [σ.1.apply_symm_apply, hj] at h
         cases hx : xL (σ.1.symm j)
         · rw [hx] at h
           contradiction
         · rfl⟩
       left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.1.symm_apply_apply i)
       right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.1.apply_symm_apply j) },
     { toFun := fun ⟨i, hi⟩ ↦ ⟨σ.1 i, by rw [σ.2 i, hi]; rfl⟩
       invFun := fun ⟨j, hj⟩ ↦ ⟨σ.1.symm j, by
         have h := σ.2 (σ.1.symm j)
         rw [σ.1.apply_symm_apply, hj] at h
         cases hx : xL (σ.1.symm j)
         · rfl
         · rw [hx] at h
           contradiction⟩
       left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.1.symm_apply_apply i)
       right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.1.apply_symm_apply j) })
  invFun φ :=
    ⟨(leftTrueEquiv xL).trans ((Equiv.sumCongr φ.1 φ.2).trans (rightFalseEquiv xR).symm),
     fun i ↦ by
       simp only [leftTrueEquiv, rightFalseEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
         Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
       split_ifs with hi
       · rw [hi]
         exact (φ.1 ⟨i, hi⟩).2
       · have hfalse : xL i = false := Bool.eq_false_iff.mpr hi
         rw [hfalse]
         exact (φ.2 ⟨i, hfalse⟩).2⟩
  left_inv σ := by
    ext i
    simp only [leftTrueEquiv, rightFalseEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    split_ifs <;> rfl
  right_inv φ := by
    rcases φ with ⟨φ₁, φ₂⟩
    ext ⟨i, hi⟩
    · simp only [leftTrueEquiv, rightFalseEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      simp [hi]
    · simp only [leftTrueEquiv, rightFalseEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      have hnot : ¬(xL i = true) := by simp [hi]
      simp [hnot]

private theorem fin6_funext {α : Type*} {f g : Fin 6 → α}
    (hL : ∀ i : Fin 3, f (Fin.castAdd 3 i) = g (Fin.castAdd 3 i))
    (hR : ∀ j : Fin 3, f (Fin.natAdd 3 j) = g (Fin.natAdd 3 j)) : f = g := by
  ext k
  have hk6 : k.val < 6 := k.isLt
  by_cases hk : k.val < 3
  · rw [show k = Fin.castAdd 3 ⟨k.val, hk⟩ from Fin.ext rfl]
    exact hL ⟨k.val, hk⟩
  · rw [show k = Fin.natAdd (m := 3) 3 ⟨k.val - 3, by omega⟩ from
      Fin.ext (by rw [Fin.val_natAdd]; dsimp only; omega)]
    exact hR ⟨k.val - 3, by omega⟩

private theorem registeredWord_k33CoincidenceOfPair_eq_iff
    (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (x : Fin 6 → Bool) :
    doubleK33Graph.registeredWord k33VertexEquiv (k33CoincidenceOfPair σ b) = x ↔
      b = (fun i : Fin 3 ↦ x (Fin.castAdd 3 i)) ∧
        ∀ i : Fin 3, x (Fin.natAdd 3 (σ i)) = !b i := by
  constructor
  · intro hreg
    have hb : b = fun i : Fin 3 ↦ x (Fin.castAdd 3 i) := by
      ext i
      have hi := congr_fun hreg (Fin.castAdd 3 i)
      rwa [registeredWord_k33CoincidenceOfPair_castAdd] at hi
    refine ⟨hb, fun i ↦ ?_⟩
    have hi := congr_fun hreg (Fin.natAdd 3 (σ i))
    rw [registeredWord_k33CoincidenceOfPair_natAdd, σ.symm_apply_apply] at hi
    exact hi.symm
  · rintro ⟨rfl, hnat⟩
    refine fin6_funext (fun i ↦ registeredWord_k33CoincidenceOfPair_castAdd σ _ i) fun j ↦ ?_
    rw [registeredWord_k33CoincidenceOfPair_natAdd, ← hnat (σ.symm j), σ.apply_symm_apply]

private theorem card_filter_eq_false (f : Fin 3 → Bool) :
    (Finset.univ.filter fun i : Fin 3 ↦ f i = false).card =
      3 - (Finset.univ.filter fun i : Fin 3 ↦ f i = true).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun i : Fin 3 ↦ f i = true)
  have hfilt :
      (Finset.univ.filter fun i : Fin 3 ↦ ¬(f i = true)) =
        Finset.univ.filter fun i : Fin 3 ↦ f i = false := by
    ext i
    simp
  rw [hfilt, Finset.card_fin] at hpart
  omega

/-- Exact pattern multiplicity formula for `doubleK33Graph`: for any $6$-bit string $x$ of
Hamming weight $3$ having $r$ ones in its first three coordinates,
$\mu(x) = r!\,(3 - r)!$. -/
theorem doubleK33Graph_multiplicity_eq (x : Fin 6 → Bool)
    (hx : QuantumInformation.bitWeight x = 3) :
    doubleK33Graph.multiplicity k33VertexEquiv x =
      let r := (Finset.univ.filter fun i : Fin 3 ↦ x (Fin.castAdd 3 i) = true).card
      Nat.factorial r * Nat.factorial (3 - r) := by
  classical
  let xL : Fin 3 → Bool := fun i ↦ x (Fin.castAdd 3 i)
  let xR : Fin 3 → Bool := fun j ↦ x (Fin.natAdd 3 j)
  let r : ℕ := (Finset.univ.filter fun i : Fin 3 ↦ xL i = true).card
  change doubleK33Graph.multiplicity k33VertexEquiv x = Nat.factorial r * Nat.factorial (3 - r)
  rw [doubleK33Graph.multiplicity_def, ← Fintype.card_subtype]
  have hfib :
      {M : doubleK33Graph.Coincidence // doubleK33Graph.registeredWord k33VertexEquiv M = x} ≃
        {σ : Equiv.Perm (Fin 3) // ∀ i : Fin 3, xR (σ i) = !xL i} := by
    refine
      { toFun := fun M ↦ ⟨(k33CoincidenceEquiv M.1).1, fun i ↦ ?_⟩
        invFun := fun σ ↦ ⟨k33CoincidenceEquiv.symm (σ.1, xL), ?_⟩
        left_inv := fun M ↦ ?_
        right_inv := fun σ ↦ ?_ }
    · have hreg : doubleK33Graph.registeredWord k33VertexEquiv
          (k33CoincidenceEquiv.symm (k33CoincidenceEquiv M.1)) = x := by
        simpa using M.2
      rcases hpair : k33CoincidenceEquiv M.1 with ⟨σ, b⟩
      rw [hpair] at hreg
      dsimp only
      obtain ⟨hb, hnat⟩ := (registeredWord_k33CoincidenceOfPair_eq_iff σ b x).mp hreg
      subst hb
      exact hnat i
    · change doubleK33Graph.registeredWord k33VertexEquiv (k33CoincidenceOfPair σ.1 xL) = x
      exact (registeredWord_k33CoincidenceOfPair_eq_iff σ.1 xL x).mpr ⟨rfl, σ.2⟩
    · apply Subtype.ext
      have hreg : doubleK33Graph.registeredWord k33VertexEquiv
          (k33CoincidenceEquiv.symm (k33CoincidenceEquiv M.1)) = x := by
        simpa using M.2
      rcases hpair : k33CoincidenceEquiv M.1 with ⟨σ, b⟩
      rw [hpair] at hreg
      obtain ⟨hb, -⟩ := (registeredWord_k33CoincidenceOfPair_eq_iff σ b x).mp hreg
      subst hb
      dsimp only
      rw [hpair]
      dsimp only
      rw [← hpair]
      exact k33CoincidenceEquiv.symm_apply_apply M.1
    · ext i
      dsimp only [k33CoincidenceEquiv, Equiv.coe_fn_symm_mk]
      exact (k33CoincidenceEquiv.apply_symm_apply (σ.1, xL)) ▸ rfl
  rw [Fintype.card_congr hfib, Fintype.card_congr (permFiberEquiv xL xR), Fintype.card_prod]
  have hrle : r ≤ 3 := by
    simpa [r] using Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun i ↦ xL i = true)
  have hwt : r + QuantumInformation.bitWeight xR = 3 := by
    have hsplit := QuantumInformation.bitWeight_eq_add_castAdd_natAdd (a := 3) (b := 3) x
    rw [hx, QuantumInformation.bitWeight_def xL] at hsplit
    exact hsplit.symm
  have hcardL1 : Fintype.card {i : Fin 3 // xL i = true} = r :=
    Fintype.card_subtype _
  have hcardL0 : Fintype.card {i : Fin 3 // xL i = false} = 3 - r := by
    rw [Fintype.card_subtype, card_filter_eq_false]
  have hcardR0 : Fintype.card {j : Fin 3 // xR j = true} = 3 - r := by
    rw [Fintype.card_subtype, ← QuantumInformation.bitWeight_def xR]
    omega
  have hcardR1 : Fintype.card {j : Fin 3 // xR j = false} = r := by
    rw [Fintype.card_subtype, card_filter_eq_false, ← QuantumInformation.bitWeight_def xR]
    omega
  have e1 : ({i : Fin 3 // xL i = true} ≃ {j : Fin 3 // xR j = false}) ≃ Equiv.Perm (Fin r) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hcardL1) (Fintype.equivFinOfCardEq hcardR1)
  have e0 :
      ({i : Fin 3 // xL i = false} ≃ {j : Fin 3 // xR j = true}) ≃ Equiv.Perm (Fin (3 - r)) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hcardL0) (Fintype.equivFinOfCardEq hcardR0)
  rw [Fintype.card_congr e1, Fintype.card_congr e0, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]

/-- Every $6$-bit string of Hamming weight different from $3$ has multiplicity $0$ in
`doubleK33Graph`. -/
theorem doubleK33Graph_multiplicity_eq_zero_of_ne (x : Fin 6 → Bool)
    (hx : QuantumInformation.bitWeight x ≠ 3) :
    doubleK33Graph.multiplicity k33VertexEquiv x = 0 := by
  classical
  rw [doubleK33Graph.multiplicity_def]
  have hempty :
      (Finset.univ.filter fun M : doubleK33Graph.Coincidence ↦
        doubleK33Graph.registeredWord k33VertexEquiv M = x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro M _ hMx
    exact hx (hMx ▸ doubleK33Graph_bitWeight_registeredWord_eq M)
  rw [hempty, Finset.card_empty]

/-- Every $6$-bit string of Hamming weight $3$ occurs with strictly positive multiplicity in
`doubleK33Graph`. -/
theorem doubleK33Graph_forall_weight_three_pos :
    ∀ x : Fin 6 → Bool, QuantumInformation.bitWeight x = 3 →
      0 < doubleK33Graph.multiplicity k33VertexEquiv x := by
  intro x hx
  rw [doubleK33Graph_multiplicity_eq x hx]
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

/-- All $\binom{6}{3} = 20$ bitstrings of Hamming weight $3$ appear in the support of the
post-selected state of `doubleK33Graph`. -/
theorem doubleK33Graph_card_support_multiplicity :
    (Finset.univ.filter fun x : Fin 6 → Bool ↦
      0 < doubleK33Graph.multiplicity k33VertexEquiv x).card = 20 := by
  have hfilt :
      (Finset.univ.filter fun x : Fin 6 → Bool ↦
        0 < doubleK33Graph.multiplicity k33VertexEquiv x) =
        Finset.univ.filter fun x : Fin 6 → Bool ↦ QuantumInformation.bitWeight x = 3 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpos
      by_contra hne
      rw [doubleK33Graph_multiplicity_eq_zero_of_ne x hne] at hpos
      exact Nat.lt_irrefl 0 hpos
    · exact doubleK33Graph_forall_weight_three_pos x
  rw [hfilt, QuantumInformation.card_bitWeight_eq 6 3]
  decide

/-- The $6$-bit string $111000$ corresponding to all excitations occurring in the first partition
of $K_{3,3}$. -/
def k33Word111000 : Fin 6 → Bool :=
  fun i ↦ decide (i.val < 3)

/-- Definitional expansion of `k33Word111000`. -/
theorem k33Word111000_def : k33Word111000 = fun i : Fin 6 ↦ decide (i.val < 3) :=
  rfl

/-- Coordinate evaluation of `k33Word111000`. -/
@[simp, grind =]
theorem k33Word111000_apply (i : Fin 6) : k33Word111000 i = decide (i.val < 3) :=
  rfl

/-- The $6$-bit string $000111$ corresponding to all excitations occurring in the second partition
of $K_{3,3}$. -/
def k33Word000111 : Fin 6 → Bool :=
  fun i ↦ decide (3 ≤ i.val)

/-- Definitional expansion of `k33Word000111`. -/
theorem k33Word000111_def : k33Word000111 = fun i : Fin 6 ↦ decide (3 ≤ i.val) :=
  rfl

/-- Coordinate evaluation of `k33Word000111`. -/
@[simp, grind =]
theorem k33Word000111_apply (i : Fin 6) : k33Word000111 i = decide (3 ≤ i.val) :=
  rfl

/-- The bitstring $111000$ has multiplicity $3! = 6$ in `doubleK33Graph`. -/
theorem doubleK33Graph_multiplicity_111000 :
    doubleK33Graph.multiplicity k33VertexEquiv k33Word111000 = 6 := by
  have hwt : QuantumInformation.bitWeight k33Word111000 = 3 := by decide
  rw [doubleK33Graph_multiplicity_eq k33Word111000 hwt]
  decide

/-- The bitstring $000111$ has multiplicity $3! = 6$ in `doubleK33Graph`. -/
theorem doubleK33Graph_multiplicity_000111 :
    doubleK33Graph.multiplicity k33VertexEquiv k33Word000111 = 6 := by
  have hwt : QuantumInformation.bitWeight k33Word000111 = 3 := by decide
  rw [doubleK33Graph_multiplicity_eq k33Word000111 hwt]
  decide

/-- Every weight-$3$ bitstring other than $111000$ and $000111$ has multiplicity $2$ in
`doubleK33Graph`. -/
theorem doubleK33Graph_multiplicity_other_weight_three :
    ∀ x : Fin 6 → Bool, QuantumInformation.bitWeight x = 3 →
      x ≠ k33Word111000 → x ≠ k33Word000111 →
        doubleK33Graph.multiplicity k33VertexEquiv x = 2 := by
  intro x hx hne1 hne0
  rw [doubleK33Graph_multiplicity_eq x hx]
  let xL : Fin 3 → Bool := fun i ↦ x (Fin.castAdd 3 i)
  let xR : Fin 3 → Bool := fun j ↦ x (Fin.natAdd 3 j)
  let r : ℕ := (Finset.univ.filter fun i : Fin 3 ↦ xL i = true).card
  change Nat.factorial r * Nat.factorial (3 - r) = 2
  have hrle : r ≤ 3 := by
    simpa [r] using Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun i ↦ xL i = true)
  have hwt : r + QuantumInformation.bitWeight xR = 3 := by
    have hsplit := QuantumInformation.bitWeight_eq_add_castAdd_natAdd (a := 3) (b := 3) x
    rw [hx, QuantumInformation.bitWeight_def xL] at hsplit
    exact hsplit.symm
  have hr_ne3 : r ≠ 3 := by
    intro hr3
    have huniv : (Finset.univ.filter fun i : Fin 3 ↦ xL i = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa [r] using hr3.symm.le)
    have hxL : ∀ i : Fin 3, xL i = true := fun i ↦ by
      have hi : i ∈ Finset.univ.filter (fun i : Fin 3 ↦ xL i = true) := by
        rw [huniv]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hwtR : QuantumInformation.bitWeight xR = 0 := by omega
    rw [QuantumInformation.bitWeight_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hwtR
    apply hne1
    refine fin6_funext (fun i ↦ ?_) (fun j ↦ ?_)
    · simpa [xL] using hxL i
    · have hj : ¬((Fin.natAdd 3 j).val < 3) := by simp
      have hxRj : xR j = false := Bool.eq_false_iff.mpr (hwtR (Finset.mem_univ j))
      simpa [xR, hj] using hxRj
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hr0' : (Finset.univ.filter fun i : Fin 3 ↦ xL i = true) = ∅ :=
      Finset.card_eq_zero.mp hr0
    rw [Finset.filter_eq_empty_iff] at hr0'
    have hxL : ∀ i : Fin 3, xL i = false := fun i ↦
      Bool.eq_false_iff.mpr (hr0' (Finset.mem_univ i))
    have hwtR : QuantumInformation.bitWeight xR = 3 := by omega
    have huniv : (Finset.univ.filter fun j : Fin 3 ↦ xR j = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by simpa [QuantumInformation.bitWeight_def] using hwtR.symm.le)
    have hxR : ∀ j : Fin 3, xR j = true := fun j ↦ by
      have hj : j ∈ Finset.univ.filter (fun j : Fin 3 ↦ xR j = true) := by
        rw [huniv]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    apply hne0
    refine fin6_funext (fun i ↦ ?_) (fun j ↦ ?_)
    · have hi : ¬(3 ≤ i.val) := by omega
      simpa [xL, hi] using hxL i
    · simpa [xR] using hxR j
  rcases (by omega : r = 1 ∨ r = 2) with h1 | h2
  · rw [h1]
    decide
  · rw [h2]
    decide

/-- The post-selected state of `doubleK33Graph` is not proportional to the $6$-qubit Dicke state
$|D_3^6\rangle$. -/
theorem doubleK33Graph_not_areProportional_dickeState :
    ¬ QuantumInformation.AreProportional (doubleK33Graph.postSelectedState k33VertexEquiv)
      (QuantumInformation.dickeState 6 3) := by
  let y : Fin 6 → Bool := fun i ↦ decide (i.val < 2 ∨ i.val = 3)
  have hwy : QuantumInformation.bitWeight y = 3 := by decide
  have hy1 : y ≠ k33Word111000 := by decide
  have hy0 : y ≠ k33Word000111 := by decide
  have hdicke :
      (QuantumInformation.dickeState 6 3).ofLp k33Word111000 =
        (QuantumInformation.dickeState 6 3).ofLp y := by
    have hw1 : QuantumInformation.bitWeight k33Word111000 = 3 := by decide
    simp [QuantumInformation.dickeState_apply, hw1, hwy]
  have hpost :
      (doubleK33Graph.postSelectedState k33VertexEquiv).ofLp k33Word111000 ≠
        (doubleK33Graph.postSelectedState k33VertexEquiv).ofLp y := by
    rw [doubleK33Graph.postSelectedState_apply, doubleK33Graph.postSelectedState_apply,
      doubleK33Graph_multiplicity_111000,
      doubleK33Graph_multiplicity_other_weight_three y hwy hy1 hy0]
    norm_num
  exact QuantumInformation.not_areProportional_of_coord_ne hdicke hpost

/-- The post-selected state of `doubleK33Graph` is not proportional to
$|D_3^6\rangle \otimes |0^0\rangle$. -/
theorem doubleK33Graph_not_areProportional_qubitTensor_dickeState :
    ¬ QuantumInformation.AreProportional (doubleK33Graph.postSelectedState k33VertexEquiv)
      (QuantumInformation.qubitTensor (QuantumInformation.dickeState 6 3)
        (QuantumInformation.ket (fun _ : Fin 0 ↦ false))) := by
  let y : Fin 6 → Bool := fun i ↦ decide (i.val < 2 ∨ i.val = 3)
  have hwy : QuantumInformation.bitWeight y = 3 := by decide
  have hy1 : y ≠ k33Word111000 := by decide
  have hy0 : y ≠ k33Word000111 := by decide
  let φ := QuantumInformation.qubitTensor (QuantumInformation.dickeState 6 3)
    (QuantumInformation.ket (fun _ : Fin 0 ↦ false))
  have h1 : φ.ofLp k33Word111000 = ((Real.sqrt (Nat.choose 6 3 : ℝ))⁻¹ : ℂ) := by
    dsimp only [φ]
    rw [QuantumInformation.qubitTensor_dickeState_zero_apply]
    have h0 : ∀ j : Fin 0, k33Word111000 (Fin.natAdd 6 j) = false := fun j ↦ j.elim0
    have hcast : (fun i : Fin 6 ↦ k33Word111000 (Fin.castAdd 0 i)) = k33Word111000 := by
      ext i
      simp
    have hw1 : QuantumInformation.bitWeight k33Word111000 = 3 := by decide
    rw [hcast]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨h0, hw1⟩)
  have h2 : φ.ofLp y = ((Real.sqrt (Nat.choose 6 3 : ℝ))⁻¹ : ℂ) := by
    dsimp only [φ]
    rw [QuantumInformation.qubitTensor_dickeState_zero_apply]
    have h0 : ∀ j : Fin 0, y (Fin.natAdd 6 j) = false := fun j ↦ j.elim0
    have hcast : (fun i : Fin 6 ↦ y (Fin.castAdd 0 i)) = y := by
      ext i
      simp
    rw [hcast]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨h0, hwy⟩)
  have hpost :
      (doubleK33Graph.postSelectedState k33VertexEquiv).ofLp k33Word111000 ≠
        (doubleK33Graph.postSelectedState k33VertexEquiv).ofLp y := by
    rw [doubleK33Graph.postSelectedState_apply, doubleK33Graph.postSelectedState_apply,
      doubleK33Graph_multiplicity_111000,
      doubleK33Graph_multiplicity_other_weight_three y hwy hy1 hy0]
    norm_num
  exact QuantumInformation.not_areProportional_of_coord_ne (h1.trans h2.symm) hpost

end Papers.arxiv_2609_22564
