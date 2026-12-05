module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernst Althaus, Benjamin Merlin Bumpus,
   James Fairbanks, Emilio Minichiello, Daniel Rosiak, "A Parameterized Algorithm for Testing
   whether the Limit of a Diagram is Empty", arXiv:2605.24240 (v1),
   https://arxiv.org/abs/2605.24240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2605_24240.ImageDiagram

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Structured Co-Decompositions, Barycentric Subdivisions, Filter, and Glue

Foundational graph-diagram infrastructure for `arXiv:2605.24240`, formalized under standard Lean
axioms: finite multi-digraphs and simple graphs with their fully faithful dart embedding,
barycentric subdivisions without nontrivial compositions, structured co-decompositions and global
matching families, categorical edge filtering (`Filter`) in regular categories with limit
preservation and `FintypeCat` characterizations, bridge decompositions and diagram gluing (`Glue`),
feedback vertex set cycle hitting and edge bounds, and the step-counted diagram oracle model.

## Main declarations

- **Graphs & barycentric subdivisions**: `MultiDigraph`, `IsMultiDigraphLoop`, `FinSimpleGraphCat`,
  `finite_dart_of_finite`, `simpleGraphToMultiDigraph`, `simpleGraphToMultiDigraphFullyFaithful`,
  `MultiDigraphBarycentric`, `multiDigraphBarycentric_no_comp`, `BarycentricSubdivision`,
  `barycentricSubdivision_no_comp`, `incHom`, `barycentricOfLE`, `barycentricInduce`,
  `mkStructuredCoDecomp`.
- **Co-decompositions, `Filter` & `Glue`**: `StructuredCoDecomp`, `restrictInduceCoDecomp`,
  `IsTreeShaped`, `IsForestShaped`, `maxVertexCard`, `MatchingFamily`, `limitEquivMatchingFamily`,
  `limitIsoMatchingFamily`, `example36Diagram`, `nat_card_matchingFamily_example36Diagram`,
  `IsEdgeCospanObj`, `mem_edge_left_of_eq`, `mem_edge_right_of_eq`, `EdgeCospanPoset`,
  `edgePullbackObj`, `edgePullbackIsoPullback`, `filterDiagram`, `filterDiagramHom`,
  `limitFilterDiagramIso`, `range_filterDiagramHom_app_vert_left`,
  `range_filterDiagramHom_app_vert_right`, `range_filterDiagramHom_app_edge`, `bridgeLeftSet`,
  `bridgeRightSet`, `bridge_edge_trichotomy`, `isTree_induce_bridgeLeftSet`,
  `isTree_induce_bridgeRightSet`, `nat_card_edgeSet_eq_add_bridge`, `glueDiagram`,
  `matchingFamilyGlueEquiv`.
- **Feedback vertex sets & step-counted diagram oracles**:
  `isFeedbackVertexSet_iff_forall_isCycle_inter`, `nat_card_edgeSet_le_of_isFeedbackVertexSet`,
  `DiagramQuery`, `DiagramAns`, `diagramOracle`, `diagramOfOracle`, `queryIncMap`.

## Source correspondence

- Section 3 (`main.tex`, lines 531–689): Definitions 3.1, 3.2, 3.4,
  3.7, 3.9, Lemma 3.5, Example 3.6, Lemma 3.8 (part 1), `\label{par tree-shaped str decomp}`.
- Section 4 (`main.tex`, lines 870–873): Definition 4.1, edge-count
  bound from feedback vertex sets, and step-counted morphism-dictionary oracle representation.
-/

@[expose] public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

universe u w v₂ u₂ v₃ u₃
lemma dite_of_pos {α : Sort*} {P : Prop} [Decidable P] (h : P) (t : P → α) (f : ¬ P → α) :
    (if hp : P then t hp else f hp) = t h := by split_ifs; rfl
lemma dite_of_neg {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (t : P → α) (f : ¬ P → α) :
    (if hp : P then t hp else f hp) = f h := by split_ifs; rfl

/-! ### 1. Finite Multi-Digraphs, Simple Graphs, and Full Faithfulness -/
/-- Category of finite multi-digraphs (`WalkingParallelPair ⥤ FintypeCat.{0}`). -/
abbrev MultiDigraph : Type 1 := WalkingParallelPair ⥤ FintypeCat.{0}
/-- Edge set of a finite multi-digraph `G`. -/
abbrev multiDigraphEdges (G : MultiDigraph) : FintypeCat.{0} := G.obj .zero
/-- Vertex set of a finite multi-digraph `G`. -/
abbrev multiDigraphVerts (G : MultiDigraph) : FintypeCat.{0} := G.obj .one
/-- Source map of a finite multi-digraph `G`. -/
abbrev multiDigraphSrc (G : MultiDigraph) : multiDigraphEdges G ⟶ multiDigraphVerts G := G.map .left
/-- Target map of a finite multi-digraph `G`. -/
abbrev multiDigraphTgt (G : MultiDigraph) : multiDigraphEdges G ⟶ multiDigraphVerts G :=
  G.map .right
/-- An edge `e` of a multi-digraph `G` is a loop when its source and target coincide. -/
def IsMultiDigraphLoop (G : MultiDigraph) (e : multiDigraphEdges G) : Prop :=
  multiDigraphSrc G e = multiDigraphTgt G e
lemma isMultiDigraphLoop_def (G : MultiDigraph) (e : multiDigraphEdges G) :
    IsMultiDigraphLoop G e = (multiDigraphSrc G e = multiDigraphTgt G e) := rfl
@[simp, grind =] theorem isMultiDigraphLoop_iff {G : MultiDigraph} {e : multiDigraphEdges G} :
    IsMultiDigraphLoop G e ↔ multiDigraphSrc G e = multiDigraphTgt G e := Iff.rfl
/-- Bundled finite undirected simple graphs. -/
structure FinSimpleGraphCat : Type 1 where
  /-- Finite vertex type of the simple graph. -/
  carrier : FintypeCat.{0}
  /-- Adjacency relation on `carrier`. -/
  graph : SimpleGraph carrier
instance instCategoryFinSimpleGraphCat : Category FinSimpleGraphCat where
  Hom G G' := G.graph →g G'.graph
  id _ := SimpleGraph.Hom.id
  comp f g := SimpleGraph.Hom.comp g f
/-- Extract the underlying `SimpleGraph.Hom` from a morphism in `FinSimpleGraphCat`. -/
abbrev finSimpleGraphHom {G G' : FinSimpleGraphCat} (f : G ⟶ G') : G.graph →g G'.graph := f
@[ext] theorem FinSimpleGraphCat.hom_ext {G G' : FinSimpleGraphCat} {f g : G ⟶ G'}
    (h : ∀ v : G.carrier, finSimpleGraphHom f v = finSimpleGraphHom g v) : f = g :=
  DFunLike.ext (finSimpleGraphHom f) (finSimpleGraphHom g) h
@[simp] lemma FinSimpleGraphCat.id_apply (G : FinSimpleGraphCat) (v : G.carrier) :
    finSimpleGraphHom (𝟙 G) v = v := rfl
@[simp] lemma FinSimpleGraphCat.comp_apply {G₁ G₂ G₃ : FinSimpleGraphCat}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (v : G₁.carrier) :
    finSimpleGraphHom (f ≫ g) v = finSimpleGraphHom g (finSimpleGraphHom f v) := rfl
lemma finite_dart_of_finite {V : Type u} [Finite V] (Γ : SimpleGraph V) : Finite Γ.Dart :=
  Finite.of_injective SimpleGraph.Dart.toProd fun _ _ h ↦ SimpleGraph.Dart.ext _ _ h
/-- Embedding of finite simple graphs into finite multi-digraphs via oppositely oriented darts. -/
def simpleGraphToMultiDigraph : FinSimpleGraphCat ⥤ MultiDigraph where
  obj G :=
    have : Finite G.graph.Dart := finite_dart_of_finite G.graph
    { obj := fun | .zero => FintypeCat.of G.graph.Dart | .one => G.carrier
      map := fun {X Y} f ↦ match X, Y, f with
        | _, _, WalkingParallelPairHom.id _ => 𝟙 _
        | .zero, .one, .left => FintypeCat.homMk fun d : G.graph.Dart ↦ d.fst
        | .zero, .one, .right => FintypeCat.homMk fun d : G.graph.Dart ↦ d.snd
      map_id := fun | .zero => rfl | .one => rfl
      map_comp := fun {X Y Z} f g ↦ match X, Y, Z, f, g with
        | _, _, _, WalkingParallelPairHom.id _, _ => by simp
        | .zero, .one, .one, .left, WalkingParallelPairHom.id _ => by simp
        | .zero, .one, .one, .right, WalkingParallelPairHom.id _ => by simp }
  map {G G'} f :=
    { app := fun
        | .zero =>
          have : Finite G.graph.Dart := finite_dart_of_finite G.graph
          have : Finite G'.graph.Dart := finite_dart_of_finite G'.graph
          FintypeCat.homMk fun d : G.graph.Dart ↦
            ⟨(finSimpleGraphHom f d.fst, finSimpleGraphHom f d.snd),
              (finSimpleGraphHom f).map_rel d.adj⟩
        | .one => FintypeCat.homMk (finSimpleGraphHom f)
      naturality := fun {X Y} g ↦ match X, Y, g with
        | .zero, .zero, WalkingParallelPairHom.id _ | .one, .one, WalkingParallelPairHom.id _
        | .zero, .one, .left | .zero, .one, .right => FintypeCat.hom_ext _ _ fun _ ↦ rfl }
  map_id _ := NatTrans.ext (funext fun | .zero => rfl | .one => rfl)
  map_comp _ _ := NatTrans.ext (funext fun | .zero => rfl | .one => rfl)
/-- Multi-digraphs arising from simple graphs have no loops. -/
theorem not_isMultiDigraphLoop_simpleGraphToMultiDigraph (G : FinSimpleGraphCat)
    (d : multiDigraphEdges (simpleGraphToMultiDigraph.obj G)) :
    ¬ IsMultiDigraphLoop (simpleGraphToMultiDigraph.obj G) d := (d : G.graph.Dart).adj.ne
instance instFaithfulSimpleGraphToMultiDigraph : simpleGraphToMultiDigraph.Faithful where
  map_injective {G G' _ _} h := FinSimpleGraphCat.hom_ext fun v ↦
    congrArg (fun α : simpleGraphToMultiDigraph.obj G ⟶ simpleGraphToMultiDigraph.obj G' ↦
      α.app .one v) h
instance instFullSimpleGraphToMultiDigraph : simpleGraphToMultiDigraph.Full where
  map_surjective {G G'} α := by
    have : Finite G.graph.Dart := finite_dart_of_finite G.graph
    let fv : G.carrier → G'.carrier := α.app .one
    let fe : G.graph.Dart → G'.graph.Dart := α.app .zero
    have hfst (d : G.graph.Dart) : (fe d).fst = fv d.fst :=
      (FunctorToFintypeCat.naturality _ _ α .left d).symm
    have hsnd (d : G.graph.Dart) : (fe d).snd = fv d.snd :=
      (FunctorToFintypeCat.naturality _ _ α .right d).symm
    refine ⟨⟨fv, fun {x y} hadj ↦ ?_⟩, NatTrans.ext (funext fun | .zero => ?_ | .one => ?_)⟩
    · let d : G.graph.Dart := ⟨(x, y), hadj⟩; simpa [hfst d, hsnd d] using (fe d).adj
    · exact FintypeCat.hom_ext _ _ fun (d : G.graph.Dart) ↦
        SimpleGraph.Dart.ext _ _ (Prod.ext (hfst d).symm (hsnd d).symm)
    · exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
/-- Witness that `simpleGraphToMultiDigraph` is fully faithful. -/
noncomputable def simpleGraphToMultiDigraphFullyFaithful :
    simpleGraphToMultiDigraph.FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful simpleGraphToMultiDigraph

/-! ### 2. Barycentric Subdivisions -/
/-- Barycentric subdivision of a finite multi-digraph `G`, with edge and vertex objects. -/
inductive MultiDigraphBarycentric (G : MultiDigraph) : Type
  | edge (e : multiDigraphEdges G) : MultiDigraphBarycentric G
  | vert (v : multiDigraphVerts G) : MultiDigraphBarycentric G
instance instPartialOrderMultiDigraphBarycentric (G : MultiDigraph) :
    PartialOrder (MultiDigraphBarycentric G) where
  le | .edge e₁, .edge e₂ => e₁ = e₂ | .vert v₁, .vert v₂ => v₁ = v₂
     | .edge e, .vert v => multiDigraphSrc G e = v ∨ multiDigraphTgt G e = v
     | .vert _, .edge _ => False
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all
theorem multiDigraphBarycentric_le_iff {G : MultiDigraph} {a b : MultiDigraphBarycentric G} :
    a ≤ b ↔ a = b ∨ ∃ (e : multiDigraphEdges G) (v : multiDigraphVerts G),
      a = .edge e ∧ b = .vert v ∧ (multiDigraphSrc G e = v ∨ multiDigraphTgt G e = v) := by
  cases a <;> cases b <;> simp [LE.le]
/-- No two strict inequalities compose in `MultiDigraphBarycentric G`. -/
theorem multiDigraphBarycentric_no_comp {G : MultiDigraph}
    {a b c : MultiDigraphBarycentric G} (hab : a < b) (hbc : b < c) : False := by
  rcases multiDigraphBarycentric_le_iff.mp hab.le with rfl | ⟨_, _, rfl, rfl, _⟩
  · exact hab.ne rfl
  · rcases multiDigraphBarycentric_le_iff.mp hbc.le with rfl | ⟨_, _, hcontra, _, _⟩
    · exact hbc.ne rfl
    · cases hcontra
theorem multiDigraphBarycentric_not_lt_of_lt {G : MultiDigraph}
    {a b c : MultiDigraphBarycentric G} (hab : a < b) : ¬ b < c :=
  fun hbc ↦ multiDigraphBarycentric_no_comp hab hbc
/-- Barycentric subdivision poset of a simple graph `G`, whose objects are vertices and edges. -/
inductive BarycentricSubdivision {V : Type u} (G : SimpleGraph V) : Type u
  | vert (v : V) : BarycentricSubdivision G
  | edge (e : G.edgeSet) : BarycentricSubdivision G

section BarycentricSimpleGraph
variable {V : Type u}
instance instPartialOrderBarycentricSubdivision (G : SimpleGraph V) :
    PartialOrder (BarycentricSubdivision G) where
  le | .vert v₁, .vert v₂ => v₁ = v₂ | .edge e₁, .edge e₂ => e₁ = e₂
     | .edge e, .vert v => v ∈ (e : Sym2 V) | .vert _, .edge _ => False
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all
variable {G : SimpleGraph V}
@[simp] lemma barycentricSubdivision_vert_le_vert_iff {v₁ v₂ : V} :
    (.vert v₁ : BarycentricSubdivision G) ≤ .vert v₂ ↔ v₁ = v₂ := Iff.rfl
@[simp] lemma barycentricSubdivision_edge_le_edge_iff {e₁ e₂ : G.edgeSet} :
    (.edge e₁ : BarycentricSubdivision G) ≤ .edge e₂ ↔ e₁ = e₂ := Iff.rfl
@[simp] lemma barycentricSubdivision_edge_le_vert_iff {e : G.edgeSet} {v : V} :
    (.edge e : BarycentricSubdivision G) ≤ .vert v ↔ v ∈ (e : Sym2 V) := Iff.rfl
@[simp] lemma barycentricSubdivision_not_vert_le_edge {v : V} {e : G.edgeSet} :
    ¬ ((.vert v : BarycentricSubdivision G) ≤ .edge e) := id
theorem barycentricSubdivision_le_iff {a b : BarycentricSubdivision G} :
    a ≤ b ↔ a = b ∨ ∃ (e : G.edgeSet) (v : V), a = .edge e ∧ b = .vert v ∧ v ∈ (e : Sym2 V) := by
  cases a <;> cases b <;> simp
/-- `BarycentricSubdivision G` has no nontrivial compositions of strict inequalities. -/
theorem barycentricSubdivision_no_comp {a b c : BarycentricSubdivision G}
    (hab : a < b) (hbc : b < c) : False := by
  rcases barycentricSubdivision_le_iff.mp hab.le with rfl | ⟨_, _, rfl, rfl, _⟩
  · exact hab.ne rfl
  · rcases barycentricSubdivision_le_iff.mp hbc.le with rfl | ⟨_, _, hcontra, _, _⟩
    · exact hbc.ne rfl
    · cases hcontra
/-- Unique incidence morphism `.edge e ⟶ .vert v` in `BarycentricSubdivision G`. -/
abbrev incHom (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    BarycentricSubdivision.edge e ⟶ BarycentricSubdivision.vert v := homOfLE hv
/-- Equivalence decomposing `BarycentricSubdivision G` into vertices and edges. -/
def barycentricEquivSum (G : SimpleGraph V) : BarycentricSubdivision G ≃ V ⊕ G.edgeSet where
  toFun | .vert v => .inl v | .edge e => .inr e
  invFun | .inl v => .vert v | .inr e => .edge e
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
instance instFiniteBarycentricSubdivision [Finite V] (G : SimpleGraph V) :
    Finite (BarycentricSubdivision G) :=
  let _ : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  Finite.of_equiv (V ⊕ G.edgeSet) (barycentricEquivSum G).symm
instance instDecidableEqBarycentricSubdivision [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (BarycentricSubdivision G)
  | .vert v₁, .vert v₂ =>
    decidable_of_iff (v₁ = v₂) ⟨congrArg BarycentricSubdivision.vert, fun h ↦ by injection h⟩
  | .edge e₁, .edge e₂ =>
    decidable_of_iff (e₁ = e₂) ⟨congrArg BarycentricSubdivision.edge, fun h ↦ by injection h⟩
  | .vert _, .edge _ => isFalse nofun
  | .edge _, .vert _ => isFalse nofun
instance instFintypeBarycentricSubdivision [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (BarycentricSubdivision G) :=
  Fintype.ofEquiv (V ⊕ G.edgeSet) (barycentricEquivSum G).symm
noncomputable instance instFinCategoryBarycentricSubdivision [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : FinCategory (BarycentricSubdivision G) :=
  FinCategory.mk inferInstance fun _ _ ↦ Fintype.ofFinite _
noncomputable instance instFinCategoryOpBarycentricSubdivision [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : FinCategory (BarycentricSubdivision G)ᵒᵖ :=
  CategoryTheory.finCategoryOpposite
private lemma hasLimitsOfShape_op_of_finite {P : Type u} [PartialOrder P] [Finite P]
    (E : Type u₂) [Category.{v₂} E] [HasFiniteLimits E] : HasLimitsOfShape Pᵒᵖ E := by
  let _ : Fintype P := Fintype.ofFinite _; let _ : FinCategory P :=
    FinCategory.mk inferInstance fun _ _ ↦ Fintype.ofFinite _
  infer_instance
private lemma preservesLimitsOfShape_op_of_finite {P : Type u} [PartialOrder P] [Finite P]
    {E : Type u₂} [Category.{v₂} E] {E' : Type u₃} [Category.{v₃} E']
    (F : E ⥤ E') [PreservesFiniteLimits F] : PreservesLimitsOfShape Pᵒᵖ F := by
  let _ : Fintype P := Fintype.ofFinite _; let _ : FinCategory P :=
    FinCategory.mk inferInstance fun _ _ ↦ Fintype.ofFinite _
  infer_instance
instance instHasLimitsOfShapeOpBarycentricSubdivision [Finite V] (G : SimpleGraph V)
    (E : Type u₂) [Category.{v₂} E] [HasFiniteLimits E] :
    HasLimitsOfShape (BarycentricSubdivision G)ᵒᵖ E :=
  hasLimitsOfShape_op_of_finite (P := BarycentricSubdivision G) E
instance instPreservesLimitsOfShapeOpBarycentricSubdivision [Finite V] (G : SimpleGraph V)
    {E : Type u₂} [Category.{v₂} E] {E' : Type u₃} [Category.{v₃} E']
    (F : E ⥤ E') [PreservesFiniteLimits F] :
    PreservesLimitsOfShape (BarycentricSubdivision G)ᵒᵖ F :=
  preservesLimitsOfShape_op_of_finite (P := BarycentricSubdivision G) F
/-- Functoriality of `BarycentricSubdivision` with respect to subgraph inclusion `G₀ ≤ G`. -/
def barycentricOfLE {G₀ G : SimpleGraph V} (h : G₀ ≤ G) :
    BarycentricSubdivision G₀ ⥤ BarycentricSubdivision G where
  obj | .vert v => .vert v | .edge e => .edge ⟨e.1, SimpleGraph.edgeSet_mono h e.2⟩
  map {a b} f := by
    cases a <;> cases b
    · exact homOfLE f.le
    · exact False.elim f.le
    · exact homOfLE f.le
    · have he : _ = _ := f.le; exact homOfLE (by simp [he])
@[simp] lemma barycentricOfLE_obj_vert {G₀ G : SimpleGraph V} (h : G₀ ≤ G) (v : V) :
    (barycentricOfLE h).obj (.vert v) = .vert v := rfl
@[simp] lemma barycentricOfLE_obj_edge {G₀ G : SimpleGraph V} (h : G₀ ≤ G) (e : G₀.edgeSet) :
    (barycentricOfLE h).obj (.edge e) = .edge ⟨e.1, SimpleGraph.edgeSet_mono h e.2⟩ := rfl
lemma map_subtype_mem_edgeSet (G : SimpleGraph V) (S : Set V) (e : (G.induce S).edgeSet) :
    Sym2.map (Subtype.val : S → V) e.1 ∈ G.edgeSet := by
  obtain ⟨⟨u, v⟩, he⟩ := e; exact G.mem_edgeSet.mpr ((G.induce S).mem_edgeSet.mp he)
lemma sym2_mem_map_of_mem {α β : Type*} (f : α → β) {a : α} {z : Sym2 α} (ha : a ∈ z) :
    f a ∈ Sym2.map f z := Sym2.mem_map.mpr ⟨a, ha, rfl⟩
/-- Functoriality of `BarycentricSubdivision` along an induced subgraph `G.induce S`. -/
def barycentricInduce (G : SimpleGraph V) (S : Set V) :
    BarycentricSubdivision (G.induce S) ⥤ BarycentricSubdivision G where
  obj | .vert x => .vert x.1
      | .edge e => .edge ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet G S e⟩
  map {a b} f := by
    cases a <;> cases b
    · have hv : _ = _ := f.le; exact homOfLE (by simp [hv])
    · exact False.elim f.le
    · exact homOfLE (sym2_mem_map_of_mem Subtype.val f.le)
    · have he : _ = _ := f.le; exact homOfLE (by simp [he])
@[simp] lemma barycentricInduce_obj_vert (G : SimpleGraph V) (S : Set V) (x : S) :
    (barycentricInduce G S).obj (.vert x) = .vert x.1 := rfl
@[simp] lemma barycentricInduce_obj_edge (G : SimpleGraph V) (S : Set V)
    (e : (G.induce S).edgeSet) : (barycentricInduce G S).obj (.edge e) =
      .edge ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet G S e⟩ := rfl
@[simp] lemma barycentricInduce_map_incHom (G : SimpleGraph V) (S : Set V)
    (e : (G.induce S).edgeSet) (x : S) (hx : x ∈ (e : Sym2 S)) :
    (barycentricInduce G S).map (incHom e x hx) =
      incHom ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet G S e⟩ x.1
        (sym2_mem_map_of_mem Subtype.val hx) := Subsingleton.elim _ _
/-- Construct `(BarycentricSubdivision G)ᵒᵖ ⥤ E` from `obj` and incidence morphisms `mapInc`. -/
def mkStructuredCoDecomp {E : Type u₂} [Category.{v₂} E] (obj : (BarycentricSubdivision G)ᵒᵖ → E)
    (mapInc : ∀ (e : G.edgeSet) (v : V) (_ : v ∈ (e : Sym2 V)),
      obj (op (.vert v)) ⟶ obj (op (.edge e))) : (BarycentricSubdivision G)ᵒᵖ ⥤ E where
  obj := obj
  map {a b} f := match a, b, f.unop.le with
    | op (.vert _), op (.vert _), h => eqToHom (by subst h; rfl)
    | op (.edge _), op (.edge _), h => eqToHom (by subst h; rfl)
    | op (.vert v), op (.edge e), h => mapInc e v h
    | op (.edge _), op (.vert _), h => False.elim h
  map_id a := by rcases a with ⟨_ | _⟩ <;> rfl
  map_comp {a b c} f g := by
    rcases a with ⟨va | ea⟩ <;> rcases b with ⟨vb | eb⟩ <;> rcases c with ⟨vc | ec⟩
    all_goals try exact False.elim f.unop.le
    all_goals try exact False.elim g.unop.le
    · have h₁ : vb = va := f.unop.le; have h₂ : vc = vb := g.unop.le; subst h₁; subst h₂; simp
    · have h₁ : vb = va := f.unop.le; subst h₁; simp
    · have h₂ : ec = eb := g.unop.le; subst h₂; simp
    · have h₁ : eb = ea := f.unop.le; have h₂ : ec = eb := g.unop.le; subst h₁; subst h₂; simp
@[simp] lemma mkStructuredCoDecomp_obj {E : Type u₂} [Category.{v₂} E]
    (obj : (BarycentricSubdivision G)ᵒᵖ → E)
    (mapInc : ∀ (e : G.edgeSet) (v : V) (_ : v ∈ (e : Sym2 V)),
      obj (op (.vert v)) ⟶ obj (op (.edge e))) (u : (BarycentricSubdivision G)ᵒᵖ) :
    (mkStructuredCoDecomp obj mapInc).obj u = obj u := rfl
@[simp] lemma mkStructuredCoDecomp_map_incHom {E : Type u₂} [Category.{v₂} E]
    (obj : (BarycentricSubdivision G)ᵒᵖ → E)
    (mapInc : ∀ (e : G.edgeSet) (v : V) (_ : v ∈ (e : Sym2 V)),
      obj (op (.vert v)) ⟶ obj (op (.edge e))) (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (mkStructuredCoDecomp obj mapInc).map (incHom e v hv).op = mapInc e v hv := rfl

end BarycentricSimpleGraph

/-! ### 3. Structured Co-Decompositions, Matching Families, and Path-Graph Example -/
/-- Structured co-decomposition of shape `G` in `E`: functor `(BarycentricSubdivision G)ᵒᵖ ⥤ E`. -/
abbrev StructuredCoDecomp {V : Type u} (G : SimpleGraph V) (E : Type u₂) [Category.{v₂} E] :=
  (BarycentricSubdivision G)ᵒᵖ ⥤ E
section StructuredCoDecompBasic
variable {V : Type u} {G : SimpleGraph V} {E : Type u₂} [Category.{v₂} E]
/-- Restriction of a structured co-decomposition `d` on `G` to an induced subgraph `G.induce S`. -/
abbrev restrictInduceCoDecomp (d : StructuredCoDecomp G E) (S : Set V) :
    StructuredCoDecomp (G.induce S) E := (barycentricInduce G S).op ⋙ d
/-- A structured co-decomposition on `G` is tree-shaped when `G` is a tree. -/
def IsTreeShaped (d : StructuredCoDecomp G E) : Prop := let _ := d; G.IsTree
lemma isTreeShaped_def (d : StructuredCoDecomp G E) : IsTreeShaped d = G.IsTree := rfl
@[simp, grind =] theorem isTreeShaped_iff {d : StructuredCoDecomp G E} :
    IsTreeShaped d ↔ G.IsTree := Iff.rfl
/-- A structured co-decomposition on `G` is forest-shaped when `G` is acyclic. -/
def IsForestShaped (d : StructuredCoDecomp G E) : Prop := let _ := d; G.IsAcyclic
lemma isForestShaped_def (d : StructuredCoDecomp G E) : IsForestShaped d = G.IsAcyclic := rfl
@[simp, grind =] theorem isForestShaped_iff {d : StructuredCoDecomp G E} :
    IsForestShaped d ↔ G.IsAcyclic := Iff.rfl
theorem IsTreeShaped.isForestShaped {d : StructuredCoDecomp G E} (h : IsTreeShaped d) :
    IsForestShaped d := h.isAcyclic
end StructuredCoDecompBasic

section MatchingFamilies
variable {V : Type u} {G : SimpleGraph V}
/-- Maximum cardinality $\max_{x \in V} |d(x)|$ of vertex bags (`0` when `V` is empty). -/
noncomputable def maxVertexCard [Finite V] (d : StructuredCoDecomp G FintypeCat.{0}) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  Finset.univ.sup fun x : V ↦ Nat.card (d.obj (op (.vert x)))
theorem nat_card_vert_le_maxVertexCard [Finite V] (d : StructuredCoDecomp G FintypeCat.{0})
    (x : V) : Nat.card (d.obj (op (.vert x))) ≤ maxVertexCard d := by
  let _ : Fintype V := Fintype.ofFinite V
  let f : V → ℕ := fun y ↦ Nat.card (d.obj (op (.vert y)))
  exact Finset.le_sup (f := f) (Finset.mem_univ x)
theorem maxVertexCard_le_iff [Finite V] (d : StructuredCoDecomp G FintypeCat.{0}) (B : ℕ) :
    maxVertexCard d ≤ B ↔ ∀ x : V, Nat.card (d.obj (op (.vert x))) ≤ B := by
  let _ : Fintype V := Fintype.ofFinite V; simp [maxVertexCard]
@[simp] theorem maxVertexCard_of_isEmpty [Finite V] [IsEmpty V]
    (d : StructuredCoDecomp G FintypeCat.{0}) : maxVertexCard d = 0 := by
  let _ : Fintype V := Fintype.ofFinite V; simp [maxVertexCard]
theorem maxVertexCard_restrictInduce_le [Finite V] (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) : maxVertexCard (restrictInduceCoDecomp d S) ≤ maxVertexCard d :=
  (maxVertexCard_le_iff _ _).mpr fun x ↦ nat_card_vert_le_maxVertexCard d x.1
/-- Global matching families of a `FintypeCat`-valued structured co-decomposition `d`. -/
def MatchingFamily (d : StructuredCoDecomp G FintypeCat.{w}) : Type (max u w) :=
  { a : ∀ v : V, d.obj (op (.vert v)) //
    ∀ (e : G.edgeSet) (x y : V) (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)),
      d.map (incHom e x hx).op (a x) = d.map (incHom e y hy).op (a y) }
instance instCoeFunMatchingFamily (d : StructuredCoDecomp G FintypeCat.{w}) :
    CoeFun (MatchingFamily d) (fun _ ↦ ∀ v : V, d.obj (op (.vert v))) := ⟨Subtype.val⟩
@[ext] theorem MatchingFamily.ext {d : StructuredCoDecomp G FintypeCat.{w}} {a b : MatchingFamily d}
    (h : ∀ v : V, a v = b v) : a = b := Subtype.ext (funext h)
theorem MatchingFamily.compat {d : StructuredCoDecomp G FintypeCat.{w}} (a : MatchingFamily d)
    (e : G.edgeSet) {x y : V} (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) :
    d.map (incHom e x hx).op (a x) = d.map (incHom e y hy).op (a y) := a.2 e x y hx hy
instance instFiniteMatchingFamily [Finite V] (d : StructuredCoDecomp G FintypeCat.{w}) :
    Finite (MatchingFamily d) := Subtype.finite
lemma exists_mem_edge_sym2 (e : G.edgeSet) : ∃ x : V, x ∈ (e : Sym2 V) := by
  obtain ⟨⟨x, y⟩, _⟩ := e; exact ⟨x, Sym2.mem_mk_left x y⟩
/-- Equivalence between sections of `d ⋙ FintypeCat.incl` and `MatchingFamily d`. -/
noncomputable def sectionsEquivMatchingFamily (d : StructuredCoDecomp G FintypeCat.{w}) :
    (d ⋙ FintypeCat.incl).sections ≃ MatchingFamily d where
  toFun s := ⟨fun v ↦ s.1 (op (.vert v)), fun e x y hx hy ↦
    (s.2 (incHom e x hx).op).trans (s.2 (incHom e y hy).op).symm⟩
  invFun a :=
    ⟨fun | op (.vert v) => a v
         | op (.edge e) => d.map (incHom e _ (exists_mem_edge_sym2 e).choose_spec).op
             (a (exists_mem_edge_sym2 e).choose), fun {u₁ u₂} f ↦ by
        rcases u₁ with ⟨v₁ | e₁⟩ <;> rcases u₂ with ⟨v₂ | e₂⟩
        · have h : v₂ = v₁ := f.unop.le; subst h; rw [Subsingleton.elim f (𝟙 _)]; simp
        · have hv : v₁ ∈ (e₂ : Sym2 V) := f.unop.le
          rw [Subsingleton.elim f (incHom e₂ v₁ hv).op]
          exact a.compat e₂ hv (exists_mem_edge_sym2 e₂).choose_spec
        · exact False.elim f.unop.le
        · have h : e₂ = e₁ := f.unop.le; subst h; rw [Subsingleton.elim f (𝟙 _)]; simp⟩
  left_inv s := by
    ext ⟨v | e⟩ <;> [rfl; exact s.2 (incHom e _ (exists_mem_edge_sym2 e).choose_spec).op]
  right_inv _ := rfl
/-- Equivalence between `limit d` in `FintypeCat.{w}` and `MatchingFamily d`. -/
noncomputable def limitEquivMatchingFamily [Finite V] (d : StructuredCoDecomp G FintypeCat.{w}) :
    ((limit d : FintypeCat.{w}) : Type w) ≃ MatchingFamily d :=
  (Types.isLimitEquivSections (isLimitOfPreserves FintypeCat.incl (limit.isLimit d))).trans
    (sectionsEquivMatchingFamily d)
@[simp] theorem limitEquivMatchingFamily_apply [Finite V] (d : StructuredCoDecomp G FintypeCat.{w})
    (s : (limit d : FintypeCat.{w})) (v : V) :
    limitEquivMatchingFamily d s v = limit.π d (op (.vert v)) s :=
  (Types.isLimitEquivSections_apply (isLimitOfPreserves FintypeCat.incl (limit.isLimit d))
    (op (.vert v)) s : _)
@[simp] theorem limit_π_vert_limitEquivMatchingFamily_symm [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{w}) (a : MatchingFamily d) (v : V) :
    limit.π d (op (.vert v)) ((limitEquivMatchingFamily d).symm a) = a v := by
  rw [← limitEquivMatchingFamily_apply, Equiv.apply_symm_apply]
theorem limit_π_edge_limitEquivMatchingFamily_symm [Finite V]
    (d : StructuredCoDecomp G FintypeCat.{w}) (a : MatchingFamily d) (e : G.edgeSet)
    {v : V} (hv : v ∈ (e : Sym2 V)) :
    limit.π d (op (.edge e)) ((limitEquivMatchingFamily d).symm a) =
      d.map (incHom e v hv).op (a v) := by
  have hw := congrArg (fun f : limit d ⟶ d.obj (op (.edge e)) ↦
      f ((limitEquivMatchingFamily d).symm a)) (limit.w d (incHom e v hv).op)
  rw [FintypeCat.comp_apply, limit_π_vert_limitEquivMatchingFamily_symm] at hw; exact hw.symm
/-- Isomorphism in `FintypeCat` between `limit d` and `FintypeCat.of (MatchingFamily d)`. -/
noncomputable def limitIsoMatchingFamily {V : Type w} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{w}) : limit d ≅ FintypeCat.of (MatchingFamily d) :=
  FintypeCat.equivEquivIso (limitEquivMatchingFamily d)
theorem mem_range_limit_π_vert_iff [Finite V] (d : StructuredCoDecomp G FintypeCat.{w})
    (v : V) (x : d.obj (op (.vert v))) :
    x ∈ Set.range (limit.π d (op (.vert v))) ↔ ∃ a : MatchingFamily d, a v = x :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨limitEquivMatchingFamily d s, (limitEquivMatchingFamily_apply d s v).trans hs⟩,
    fun ⟨a, ha⟩ ↦ ⟨(limitEquivMatchingFamily d).symm a,
      (limit_π_vert_limitEquivMatchingFamily_symm d a v).trans ha⟩⟩
theorem mem_range_limit_π_edge_iff [Finite V] (d : StructuredCoDecomp G FintypeCat.{w})
    (e : G.edgeSet) {v : V} (hv : v ∈ (e : Sym2 V)) (c : d.obj (op (.edge e))) :
    c ∈ Set.range (limit.π d (op (.edge e))) ↔
      ∃ a : MatchingFamily d, d.map (incHom e v hv).op (a v) = c := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨limitEquivMatchingFamily d s, ?_⟩, fun ⟨a, ha⟩ ↦
    ⟨(limitEquivMatchingFamily d).symm a,
      (limit_π_edge_limitEquivMatchingFamily_symm d a e hv).trans ha⟩⟩
  have hw := congrArg (fun f : limit d ⟶ d.obj (op (.edge e)) ↦ f s)
    (limit.w d (incHom e v hv).op)
  rw [FintypeCat.comp_apply, ← limitEquivMatchingFamily_apply] at hw; exact hw.trans hs

end MatchingFamilies

section Example36
private lemma finite_of_bool_surj {α : Type} (x y : α) (h : ∀ z : α, z = x ∨ z = y) : Finite α :=
  Finite.of_surjective (fun b : Bool ↦ if b then x else y) fun z ↦
    (h z).elim (fun hzx ↦ ⟨true, hzx.symm⟩) (fun hzy ↦ ⟨false, hzy.symm⟩)
/-- Vertex bag at vertex `0` in `example36Diagram`. -/
inductive Example36V0 : Type | a | b | c deriving DecidableEq
/-- Edge bag over `{0, 1}` in `example36Diagram`. -/
inductive Example36E01 : Type | x | y deriving DecidableEq
/-- Vertex bag at vertex `1` in `example36Diagram`. -/
inductive Example36V1 : Type | alpha | beta deriving DecidableEq
/-- Edge bag over `{1, 2}` in `example36Diagram`. -/
inductive Example36E12 : Type | u | v deriving DecidableEq
/-- Vertex bag at vertex `2` in `example36Diagram`. -/
inductive Example36V2 : Type | r | s deriving DecidableEq
instance instFiniteExample36V0 : Finite Example36V0 :=
  Finite.of_injective (fun | .a => (0 : Fin 3) | .b => 1 | .c => 2)
    fun x y h ↦ by cases x <;> cases y <;> simp at h <;> rfl
instance instFiniteExample36E01 : Finite Example36E01 :=
  finite_of_bool_surj .x .y fun | .x => .inl rfl | .y => .inr rfl
instance instFiniteExample36V1 : Finite Example36V1 :=
  finite_of_bool_surj .alpha .beta fun | .alpha => .inl rfl | .beta => .inr rfl
instance instFiniteExample36E12 : Finite Example36E12 :=
  finite_of_bool_surj .u .v fun | .u => .inl rfl | .v => .inr rfl
instance instFiniteExample36V2 : Finite Example36V2 :=
  finite_of_bool_surj .r .s fun | .r => .inl rfl | .s => .inr rfl
/-- The edge `{0, 1}` of `SimpleGraph.pathGraph 3`. -/
def example36Edge01 : (SimpleGraph.pathGraph 3).edgeSet :=
  ⟨s((0 : Fin 3), 1), by simp [SimpleGraph.pathGraph_adj]⟩
/-- The edge `{1, 2}` of `SimpleGraph.pathGraph 3`. -/
def example36Edge12 : (SimpleGraph.pathGraph 3).edgeSet :=
  ⟨s((1 : Fin 3), 2), by simp [SimpleGraph.pathGraph_adj]⟩
lemma pathGraph3_edge_cases (e : (SimpleGraph.pathGraph 3).edgeSet) :
    e = example36Edge01 ∨ e = example36Edge12 := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀; refine Sym2.ind (fun i j he₀ ↦ ?_) e₀
  have hadj : (SimpleGraph.pathGraph 3).Adj i j := he₀
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj] at hadj <;>
    simp [example36Edge01, example36Edge12, Subtype.ext_iff, Sym2.eq_swap]
/-- Object map of `example36Diagram` on `BarycentricSubdivision (SimpleGraph.pathGraph 3)`. -/
def example36Obj : (BarycentricSubdivision (SimpleGraph.pathGraph 3))ᵒᵖ → FintypeCat.{0}
  | op (.vert v) => if v = 0 then FintypeCat.of Example36V0
      else if v = 1 then FintypeCat.of Example36V1 else FintypeCat.of Example36V2
  | op (.edge e) => if (0 : Fin 3) ∈ (e : Sym2 (Fin 3)) then FintypeCat.of Example36E01
      else FintypeCat.of Example36E12
/-- Concrete structured co-decomposition `{a, b, c} → {x, y} ← {α, β} → {u, v} ← {r, s}` over
`SimpleGraph.pathGraph 3`. -/
def example36Diagram : StructuredCoDecomp (SimpleGraph.pathGraph 3) FintypeCat.{0} :=
  mkStructuredCoDecomp example36Obj fun e i hi ↦ if he0 : (0 : Fin 3) ∈ (e : Sym2 (Fin 3)) then
      if hi0 : i = 0 then eqToHom (by subst hi0; rfl) ≫
        FintypeCat.homMk (X := FintypeCat.of Example36V0) (Y := FintypeCat.of Example36E01)
          (fun | .a => .x | .b => .x | .c => .y) ≫ eqToHom (by simp [example36Obj, he0])
      else if hi1 : i = 1 then eqToHom (by subst hi1; rfl) ≫
        FintypeCat.homMk (X := FintypeCat.of Example36V1) (Y := FintypeCat.of Example36E01)
          (fun | .alpha => .x | .beta => .y) ≫ eqToHom (by simp [example36Obj, he0])
      else False.elim <| by
        have := (pathGraph3_edge_cases e).resolve_right fun h ↦ by simp [h, example36Edge12] at he0
        fin_cases i <;> simp_all [example36Edge01]
    else if hi0 : i = 0 then False.elim (he0 (hi0 ▸ hi))
    else if hi1 : i = 1 then eqToHom (by subst hi1; rfl) ≫
      FintypeCat.homMk (X := FintypeCat.of Example36V1) (Y := FintypeCat.of Example36E12)
        (fun | .alpha => .u | .beta => .v) ≫ eqToHom (by simp [example36Obj, he0])
    else eqToHom (by fin_cases i <;> simp_all [example36Obj]) ≫
      FintypeCat.homMk (X := FintypeCat.of Example36V2) (Y := FintypeCat.of Example36E12)
        (fun | .r => .v | .s => .v) ≫ eqToHom (by simp [example36Obj, he0])
/-- Helper constructing the vertex tuple `(c, β, w)` in `example36Diagram`. -/
def example36Tuple (w : Example36V2) : ∀ v : Fin 3, example36Diagram.obj (op (.vert v)) := fun v ↦
  if hv0 : v = 0 then cast (by subst hv0; rfl) Example36V0.c
  else if hv1 : v = 1 then cast (by subst hv1; rfl) Example36V1.beta
  else cast (by fin_cases v <;> simp_all; rfl) w
/-- First global matching family `(c, β, r)` of `example36Diagram`. -/
def example36FamilyR : MatchingFamily example36Diagram :=
  ⟨example36Tuple .r, fun e i j hi hj ↦ by
    rcases pathGraph3_edge_cases e with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first | rfl | simp [example36Edge01, example36Edge12] at hi hj⟩
/-- Second global matching family `(c, β, s)` of `example36Diagram`. -/
def example36FamilyS : MatchingFamily example36Diagram :=
  ⟨example36Tuple .s, fun e i j hi hj ↦ by
    rcases pathGraph3_edge_cases e with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first | rfl | simp [example36Edge01, example36Edge12] at hi hj⟩
theorem matchingFamily_example36Diagram_eq (a : MatchingFamily example36Diagram) :
    a = example36FamilyR ∨ a = example36FamilyS := by
  have h12 := a.compat example36Edge12 (x := 1) (y := 2)
    (by simp [example36Edge12]) (by simp [example36Edge12])
  have h01 := a.compat example36Edge01 (x := 0) (y := 1)
    (by simp [example36Edge01]) (by simp [example36Edge01])
  rcases h1 : (a 1 : Example36V1) with _ | _
  · rcases h2 : (a 2 : Example36V2) with _ | _ <;> (rw [h1, h2] at h12; cases h12)
  · have h0 : (a 0 : Example36V0) = .c := by
      rcases hx0 : (a 0 : Example36V0) with _ | _ | _ <;> [skip; skip; rfl] <;>
        (rw [hx0, h1] at h01; cases h01)
    rcases h2 : (a 2 : Example36V2) with _ | _ <;> [left; right] <;>
      (ext i; fin_cases i <;> [exact h0; exact h1; exact h2])
/-- The structured co-decomposition `example36Diagram` has exactly two global matching families. -/
theorem nat_card_matchingFamily_example36Diagram :
    Nat.card (MatchingFamily example36Diagram) = 2 := by
  classical
  have hne : example36FamilyR ≠ example36FamilyS := fun h ↦ by
    cases congrArg (fun a : MatchingFamily example36Diagram ↦ (a 2 : Example36V2)) h
  refine (Nat.card_congr ⟨fun b : Bool ↦ if b then example36FamilyR else example36FamilyS,
    fun a ↦ decide (a = example36FamilyR), fun b ↦ by cases b <;> simp [hne.symm], fun a ↦ by
      rcases matchingFamily_example36Diagram_eq a with rfl | rfl <;> simp [hne.symm]⟩).symm.trans ?_
  simp
private lemma exists_example36Family_iff {α : Type} (f : MatchingFamily example36Diagram → α)
    (h : f example36FamilyR = f example36FamilyS) (z : α) :
    (∃ a, f a = z) ↔ z ∈ ({f example36FamilyR} : Set α) :=
  ⟨fun ⟨a, ha⟩ ↦ (matchingFamily_example36Diagram_eq a).elim
    (fun hr ↦ show z = f example36FamilyR from (hr ▸ ha).symm)
    (fun hs ↦ show z = f example36FamilyR from (hs ▸ ha).symm.trans h.symm),
    fun hz ↦ ⟨example36FamilyR, hz.symm⟩⟩
theorem range_limit_π_example36Diagram_vert0 :
    Set.range (limit.π example36Diagram (op (.vert 0))) = ({Example36V0.c} : Set Example36V0) := by
  ext z; exact (mem_range_limit_π_vert_iff _ _ _).trans (exists_example36Family_iff (· 0) rfl z)
theorem range_limit_π_example36Diagram_vert1 :
    Set.range (limit.π example36Diagram (op (.vert 1))) =
      ({Example36V1.beta} : Set Example36V1) := by
  ext z; exact (mem_range_limit_π_vert_iff _ _ _).trans (exists_example36Family_iff (· 1) rfl z)
theorem range_limit_π_example36Diagram_vert2 :
    Set.range (limit.π example36Diagram (op (.vert 2))) =
      ({Example36V2.r, Example36V2.s} : Set Example36V2) := by
  ext z; rw [mem_range_limit_π_vert_iff]; let z' : Example36V2 := z
  change (∃ a : MatchingFamily example36Diagram, a 2 = z') ↔ z' ∈ ({.r, .s} : Set Example36V2)
  cases z' <;> [exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨example36FamilyR, rfl⟩⟩;
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨example36FamilyS, rfl⟩⟩]
theorem range_limit_π_example36Diagram_edge01 :
    Set.range (limit.π example36Diagram (op (.edge example36Edge01))) =
      ({Example36E01.y} : Set Example36E01) := by
  ext z; exact (mem_range_limit_π_edge_iff _ _ (v := 0) (by simp [example36Edge01]) z).trans
    (exists_example36Family_iff (fun a ↦ example36Diagram.map
      (incHom example36Edge01 0 (by simp [example36Edge01])).op (a 0)) rfl z)
theorem range_limit_π_example36Diagram_edge12 :
    Set.range (limit.π example36Diagram (op (.edge example36Edge12))) =
      ({Example36E12.v} : Set Example36E12) := by
  ext z; exact (mem_range_limit_π_edge_iff _ _ (v := 1) (by simp [example36Edge12]) z).trans
    (exists_example36Family_iff (fun a ↦ example36Diagram.map
      (incHom example36Edge12 1 (by simp [example36Edge12])).op (a 1)) rfl z)

end Example36

/-! ### 4. Categorical Edge Filtering (`Filter`) and Limit Preservation -/
section EdgeFilter
variable {V : Type u} {G : SimpleGraph V}
/-- Predicate selecting the three objects of `BarycentricSubdivision G` over an edge `e`. -/
abbrev IsEdgeCospanObj (e : G.edgeSet) : BarycentricSubdivision G → Prop
  | .vert v => v ∈ (e : Sym2 V)
  | .edge e' => e' = e
lemma isEdgeCospanObj_vert_iff (e : G.edgeSet) (v : V) :
    IsEdgeCospanObj e (.vert v) ↔ v ∈ (e : Sym2 V) := Iff.rfl
lemma isEdgeCospanObj_edge_iff (e e' : G.edgeSet) :
    IsEdgeCospanObj e (.edge e') ↔ e' = e := Iff.rfl
lemma isEdgeCospanObj_upward {e : G.edgeSet} {a b : BarycentricSubdivision G}
    (hab : a ≤ b) (ha : IsEdgeCospanObj e a) : IsEdgeCospanObj e b := by
  cases a <;> cases b <;> simp_all
lemma mem_edge_left_of_eq {e : G.edgeSet} {x y : V} (he : (e : Sym2 V) = s(x, y)) :
    x ∈ (e : Sym2 V) := by rw [he]; exact Sym2.mem_mk_left x y
lemma mem_edge_right_of_eq {e : G.edgeSet} {x y : V} (he : (e : Sym2 V) = s(x, y)) :
    y ∈ (e : Sym2 V) := by rw [he]; exact Sym2.mem_mk_right x y
/-- Three-element full subposet of `BarycentricSubdivision G` spanned by `e` and its endpoints. -/
abbrev EdgeCospanPoset (e : G.edgeSet) : Type u :=
  { z : BarycentricSubdivision G // IsEdgeCospanObj e z }
instance instFiniteEdgeCospanPoset (e : G.edgeSet) : Finite (EdgeCospanPoset e) := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀; refine Sym2.ind (fun x y he₀ ↦ ?_) e₀
  let f : Fin 3 → EdgeCospanPoset ⟨s(x, y), he₀⟩ := fun
    | 0 => ⟨.edge ⟨s(x, y), he₀⟩, rfl⟩
    | 1 => ⟨.vert x, Sym2.mem_mk_left x y⟩
    | 2 => ⟨.vert y, Sym2.mem_mk_right x y⟩
  refine Finite.of_surjective f fun ⟨z, hz⟩ ↦ ?_
  cases z with
  | vert v => rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  | edge e' => subst hz; exact ⟨0, rfl⟩
instance instHasLimitsOfShapeOpEdgeCospanPoset (e : G.edgeSet)
    (E : Type u₂) [Category.{v₂} E] [HasFiniteLimits E] :
    HasLimitsOfShape (EdgeCospanPoset e)ᵒᵖ E :=
  hasLimitsOfShape_op_of_finite (P := EdgeCospanPoset e) E
instance instPreservesLimitsOfShapeOpEdgeCospanPoset (e : G.edgeSet)
    {E : Type u₂} [Category.{v₂} E] {E' : Type u₃} [Category.{v₃} E']
    (F : E ⥤ E') [PreservesFiniteLimits F] : PreservesLimitsOfShape (EdgeCospanPoset e)ᵒᵖ F :=
  preservesLimitsOfShape_op_of_finite (P := EdgeCospanPoset e) F
/-- Full subposet inclusion `EdgeCospanPoset e ⥤ BarycentricSubdivision G`. -/
abbrev edgeCospanIncl (e : G.edgeSet) : EdgeCospanPoset e ⥤ BarycentricSubdivision G where
  obj z := z.1; map f := homOfLE f.le
/-- Restriction of `d` to the cospan over edge `e`. -/
abbrev edgeCospanDiagram {E : Type u₂} [Category.{v₂} E]
    (d : StructuredCoDecomp G E) (e : G.edgeSet) : (EdgeCospanPoset e)ᵒᵖ ⥤ E :=
  (edgeCospanIncl e).op ⋙ d
/-- Canonical symmetry-preserving pullback object of `d` over the cospan of `e`. -/
noncomputable abbrev edgePullbackObj {E : Type u₂} [Category.{v₂} E] [HasFiniteLimits E]
    (d : StructuredCoDecomp G E) (e : G.edgeSet) : E := limit (edgeCospanDiagram d e)
/-- Projection `π_z : edgePullbackObj d e ⟶ d(z)` for any cospan object `z` of `e`. -/
noncomputable abbrev edgePullbackProj {E : Type u₂} [Category.{v₂} E] [HasFiniteLimits E]
    (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {z : BarycentricSubdivision G} (hz : IsEdgeCospanObj e z) :
    edgePullbackObj d e ⟶ d.obj (op z) := limit.π (edgeCospanDiagram d e) (op ⟨z, hz⟩)
@[reassoc] lemma edgePullbackProj_w_incHom {E : Type u₂} [Category.{v₂} E] [HasFiniteLimits E]
    (d : StructuredCoDecomp G E) (e : G.edgeSet) {v : V} (hv : v ∈ (e : Sym2 V)) :
    edgePullbackProj d e (z := .vert v) hv ≫ d.map (incHom e v hv).op =
      edgePullbackProj d e (z := .edge e) rfl :=
  limit.w (edgeCospanDiagram d e) (homOfLE (X := EdgeCospanPoset e)
    (x := ⟨.edge e, rfl⟩) (y := ⟨.vert v, hv⟩) hv).op
/-- Whenever `(e : Sym2 V) = s(x, y)`, `edgePullbackObj d e` is isomorphic to
`pullback (d(e_x)) (d(e_y))`. -/
noncomputable def edgePullbackIsoPullback {E : Type u₂} [Category.{v₂} E] [HasFiniteLimits E]
    (d : StructuredCoDecomp G E) (e : G.edgeSet) {x y : V} (he : (e : Sym2 V) = s(x, y)) :
    edgePullbackObj d e ≅
      pullback (d.map (incHom e x (mem_edge_left_of_eq he)).op)
        (d.map (incHom e y (mem_edge_right_of_eq he)).op) := by
  classical
  have hne : x ≠ y := (G.mem_edgeSet.mp (he ▸ e.2)).ne
  let hx : x ∈ (e : Sym2 V) := mem_edge_left_of_eq he
  let hy : y ∈ (e : Sym2 V) := mem_edge_right_of_eq he
  let fx := d.map (incHom e x hx).op; let fy := d.map (incHom e y hy).op
  let coneApp : ∀ u : (EdgeCospanPoset e)ᵒᵖ, pullback fx fy ⟶ (edgeCospanDiagram d e).obj u := fun
    | op ⟨.edge e', he'⟩ => pullback.fst fx fy ≫ fx ≫ eqToHom (by subst he'; rfl)
    | op ⟨.vert v, hv⟩ => if hvx : v = x then pullback.fst fx fy ≫ eqToHom (by subst hvx; rfl)
      else pullback.snd fx fy ≫ eqToHom (by
        have hvy : v = y := (Sym2.mem_iff.mp (he ▸ hv)).resolve_left hvx; subst hvy; rfl)
  let c : Cone (edgeCospanDiagram d e) :=
    { pt := pullback fx fy
      π := { app := coneApp
             naturality := fun u₁ u₂ f ↦ by
               rcases u₁ with ⟨⟨v₁ | e₁, h₁⟩⟩ <;> rcases u₂ with ⟨⟨v₂ | e₂, h₂⟩⟩
               · have hv : v₂ = v₁ := f.unop.le; subst hv; rw [Subsingleton.elim f (𝟙 _)]; simp
               · cases (h₂ : e₂ = e); dsimp [coneApp]; split_ifs with hvx
                 · subst hvx; simp [fx]
                 · have hvy : v₁ = y :=
                     (Sym2.mem_iff.mp (he ▸ (h₁ : v₁ ∈ (e : Sym2 V)))).resolve_left hvx
                   subst hvy; dsimp [fy]; simp only [Category.id_comp, Category.comp_id]
                   exact pullback.condition (f := fx) (g := fy)
               · exact False.elim f.unop.le
               · cases (h₁ : e₁ = e); cases (h₂ : e₂ = e); rw [Subsingleton.elim f (𝟙 _)]; simp } }
  refine
    { hom := pullback.lift (edgePullbackProj d e (z := .vert x) hx)
        (edgePullbackProj d e (z := .vert y) hy)
        ((edgePullbackProj_w_incHom d e hx).trans (edgePullbackProj_w_incHom d e hy).symm)
      inv := limit.lift (edgeCospanDiagram d e) c
      hom_inv_id := by
        refine limit.hom_ext fun u ↦ ?_; rw [Category.assoc, limit.lift_π, Category.id_comp]
        rcases u with ⟨⟨v | e', hu⟩⟩
        · have hv' : v ∈ s(x, y) := he ▸ (hu : v ∈ (e : Sym2 V))
          rcases Sym2.mem_iff.mp hv' with rfl | rfl
          · simp [c, coneApp, fx, fy]
          · simp [c, coneApp, hne.symm, fx, fy]
        · cases (hu : e' = e); dsimp [c, coneApp, fx]
          rw [Category.comp_id, pullback.lift_fst_assoc]; exact edgePullbackProj_w_incHom d e hx
      inv_hom_id := pullback.hom_ext (by simp [c, coneApp, fx, fy])
        (by simp [c, coneApp, hne.symm, fx, fy]) }
@[simp, reassoc] lemma edgePullbackIsoPullback_hom_fst {E : Type u₂} [Category.{v₂} E]
    [HasFiniteLimits E] (d : StructuredCoDecomp G E) (e : G.edgeSet) {x y : V}
    (he : (e : Sym2 V) = s(x, y)) : (edgePullbackIsoPullback d e he).hom ≫
      pullback.fst (d.map (incHom e x (mem_edge_left_of_eq he)).op)
        (d.map (incHom e y (mem_edge_right_of_eq he)).op) =
      edgePullbackProj d e (z := .vert x) (mem_edge_left_of_eq he) := by
  simp [edgePullbackIsoPullback]
@[simp, reassoc] lemma edgePullbackIsoPullback_hom_snd {E : Type u₂} [Category.{v₂} E]
    [HasFiniteLimits E] (d : StructuredCoDecomp G E) (e : G.edgeSet) {x y : V}
    (he : (e : Sym2 V) = s(x, y)) : (edgePullbackIsoPullback d e he).hom ≫
      pullback.snd (d.map (incHom e x (mem_edge_left_of_eq he)).op)
        (d.map (incHom e y (mem_edge_right_of_eq he)).op) =
      edgePullbackProj d e (z := .vert y) (mem_edge_right_of_eq he) := by
  simp [edgePullbackIsoPullback]
/-- Monic subobject node `ι : obj ⟶ X` used in constructing `filterDiagram`. -/
structure FilterNode {E : Type u₂} [Category.{v₂} E] (X : E) where
  /-- Underlying subobject of `X`. -/
  obj : E
  /-- Monomorphism `obj ⟶ X`. -/
  ι : obj ⟶ X
  /-- Witness that `ι` is a monomorphism. -/
  mono : Mono ι := by infer_instance
private lemma FilterNode.ι_eq_of_eq {E : Type u₂} [Category.{v₂} E] {X : E}
    {n₁ n₂ : FilterNode X} (h : n₁ = n₂) :
    n₁.ι = eqToHom (congrArg FilterNode.obj h) ≫ n₂.ι := by subst h; simp

section RegularFilter
variable {E : Type u₂} [Category.{v₂} E] [Regular E]
/-- Nodewise subobject of `d.obj u` for `filterDiagram d e`. -/
noncomputable def filterNode (d : StructuredCoDecomp G E) (e : G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) : FilterNode (d.obj u) := by
  classical
  exact if hu : IsEdgeCospanObj e u.unop then
    { obj := image (edgePullbackProj d e hu), ι := image.ι (edgePullbackProj d e hu) }
  else { obj := d.obj u, ι := 𝟙 (d.obj u) }
lemma filterNode_of_pos (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {u : (BarycentricSubdivision G)ᵒᵖ} (hu : IsEdgeCospanObj e u.unop) :
    filterNode d e u =
      { obj := image (edgePullbackProj d e hu), ι := image.ι (edgePullbackProj d e hu) } := by
  simp [filterNode, hu]
lemma filterNode_of_neg (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {u : (BarycentricSubdivision G)ᵒᵖ} (hu : ¬ IsEdgeCospanObj e u.unop) :
    filterNode d e u = { obj := d.obj u, ι := 𝟙 (d.obj u) } := by simp [filterNode, hu]
lemma filterNode_map_exists (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {u w : (BarycentricSubdivision G)ᵒᵖ} (f : u ⟶ w) :
    ∃ m : (filterNode d e u).obj ⟶ (filterNode d e w).obj,
      m ≫ (filterNode d e w).ι = (filterNode d e u).ι ≫ d.map f := by
  classical
  by_cases hu : IsEdgeCospanObj e u.unop
  · rw [filterNode_of_pos d e hu]; by_cases hw : IsEdgeCospanObj e w.unop
    · rw [filterNode_of_pos d e hw]
      let f₀ : (⟨w.unop, hw⟩ : EdgeCospanPoset e) ⟶ ⟨u.unop, hu⟩ := homOfLE f.unop.le
      have hf : edgePullbackProj d e hu ≫ d.map f = edgePullbackProj d e hw :=
        limit.w (edgeCospanDiagram d e) f₀.op
      have sq : CommSq (factorThruImage (edgePullbackProj d e hw))
          (factorThruImage (edgePullbackProj d e hu)) (image.ι (edgePullbackProj d e hw))
          (image.ι (edgePullbackProj d e hu) ≫ d.map f) :=
        ⟨by rw [← Category.assoc, image.fac, image.fac, hf]⟩
      exact ⟨sq.lift, sq.fac_right⟩
    · rw [filterNode_of_neg d e hw]
      exact ⟨image.ι (edgePullbackProj d e hu) ≫ d.map f, Category.comp_id _⟩
  · rw [filterNode_of_neg d e hu,
      filterNode_of_neg d e (fun hw ↦ hu (isEdgeCospanObj_upward f.unop.le hw))]
    exact ⟨d.map f, (Category.comp_id _).trans (Category.id_comp _).symm⟩
/-- Filtered structured co-decomposition `Filter(d, e)` in any regular category `E`. -/
noncomputable def filterDiagram (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    StructuredCoDecomp G E where
  obj u := (filterNode d e u).obj; map f := (filterNode_map_exists d e f).choose
  map_id u := by
    have _ : Mono (filterNode d e u).ι := (filterNode d e u).mono
    refine (cancel_mono (filterNode d e u).ι).mp ?_
    rw [(filterNode_map_exists d e (𝟙 u)).choose_spec, d.map_id, Category.comp_id, Category.id_comp]
  map_comp {_ _ c} f g := by
    have _ : Mono (filterNode d e c).ι := (filterNode d e c).mono
    refine (cancel_mono (filterNode d e c).ι).mp ?_
    rw [(filterNode_map_exists d e (f ≫ g)).choose_spec, Category.assoc,
      (filterNode_map_exists d e g).choose_spec, ← Category.assoc,
      (filterNode_map_exists d e f).choose_spec, Category.assoc, d.map_comp]
/-- Canonical sub-diagram monomorphism `filterDiagram d e ⟶ d`. -/
noncomputable def filterDiagramHom (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    filterDiagram d e ⟶ d where
  app u := (filterNode d e u).ι; naturality _ _ f := (filterNode_map_exists d e f).choose_spec
instance instMonoFilterDiagramHomApp (d : StructuredCoDecomp G E) (e : G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) : Mono ((filterDiagramHom d e).app u) :=
  (filterNode d e u).mono
instance instMonoFilterDiagramHom (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    Mono (filterDiagramHom d e) := NatTrans.mono_of_mono_app _
theorem filterDiagram_obj_of_not_cospan (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {z : BarycentricSubdivision G} (hz : ¬ IsEdgeCospanObj e z) :
    (filterDiagram d e).obj (op z) = d.obj (op z) := by simp [filterDiagram, filterNode, hz]
theorem filterDiagramHom_app_of_not_cospan (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {z : BarycentricSubdivision G} (hz : ¬ IsEdgeCospanObj e z) :
    (filterDiagramHom d e).app (op z) =
      eqToHom (filterDiagram_obj_of_not_cospan d e hz) ≫ 𝟙 (d.obj (op z)) :=
  FilterNode.ι_eq_of_eq (filterNode_of_neg d e hz)
theorem filterDiagramHom_app_of_ne (d : StructuredCoDecomp G E) (e : G.edgeSet)
    {x y : V} (he : (e : Sym2 V) = s(x, y)) {z : BarycentricSubdivision G}
    (hzx : z ≠ .vert x) (hzy : z ≠ .vert y) (hze : z ≠ .edge e) :
    ∃ h : (filterDiagram d e).obj (op z) = d.obj (op z),
      (filterDiagramHom d e).app (op z) = eqToHom h ≫ 𝟙 (d.obj (op z)) := by
  have hz : ¬ IsEdgeCospanObj e z := by
    cases z with
    | vert v =>
      intro hv; have hv' : v ∈ s(x, y) := he ▸ (hv : v ∈ (e : Sym2 V))
      rcases Sym2.mem_iff.mp hv' with rfl | rfl <;> [exact hzx rfl; exact hzy rfl]
    | edge e' => intro he'; exact hze (congrArg BarycentricSubdivision.edge he')
  exact ⟨filterDiagram_obj_of_not_cospan d e hz, filterDiagramHom_app_of_not_cospan d e hz⟩
lemma liftCone_app_exists (d : StructuredCoDecomp G E) (e : G.edgeSet)
    (c : Cone d) (u : (BarycentricSubdivision G)ᵒᵖ) :
    ∃ g : c.pt ⟶ (filterDiagram d e).obj u, g ≫ (filterDiagramHom d e).app u = c.π.app u := by
  classical
  let c₀ : Cone (edgeCospanDiagram d e) := c.whisker (edgeCospanIncl e).op
  change ∃ g : c.pt ⟶ (filterNode d e u).obj, g ≫ (filterNode d e u).ι = c.π.app u
  by_cases hu : IsEdgeCospanObj e u.unop
  · rw [filterNode_of_pos d e hu]
    exact ⟨limit.lift (edgeCospanDiagram d e) c₀ ≫ factorThruImage (edgePullbackProj d e hu),
      by rw [Category.assoc, image.fac]; exact limit.lift_π c₀ (op ⟨u.unop, hu⟩)⟩
  · rw [filterNode_of_neg d e hu]; exact ⟨c.π.app u, Category.comp_id _⟩
lemma liftLimitCone_app_exists [Finite V] (d : StructuredCoDecomp G E) (e : G.edgeSet)
    (u : (BarycentricSubdivision G)ᵒᵖ) :
    ∃ g : limit d ⟶ (filterDiagram d e).obj u,
      g ≫ (filterDiagramHom d e).app u = limit.π d u := liftCone_app_exists d e (limit.cone d) u
/-- Canonical lift of `limit.cone d` to a cone over `filterDiagram d e`. -/
noncomputable abbrev liftLimitConeToFilter [Finite V] (d : StructuredCoDecomp G E)
    (e : G.edgeSet) : Cone (filterDiagram d e) where
  pt := limit d
  π := { app := fun u ↦ (liftLimitCone_app_exists d e u).choose
         naturality := fun u w f ↦ (cancel_mono ((filterDiagramHom d e).app w)).mp <| by
           dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
           rw [Category.id_comp, Category.assoc, (filterDiagramHom d e).naturality f,
             ← Category.assoc, (liftLimitCone_app_exists d e u).choose_spec,
             (liftLimitCone_app_exists d e w).choose_spec]
           exact (limit.w d f).symm }
/-- Filtering an edge `e` preserves the limit of any structured co-decomposition `d` in any regular
category `E`. -/
noncomputable def limitFilterDiagramIso [Finite V] (d : StructuredCoDecomp G E) (e : G.edgeSet) :
    limit (filterDiagram d e) ≅ limit d where
  hom := limMap (filterDiagramHom d e)
  inv := limit.lift (filterDiagram d e) (liftLimitConeToFilter d e)
  hom_inv_id := limit.hom_ext fun u ↦ (cancel_mono ((filterDiagramHom d e).app u)).mp <| by
    simp only [Category.assoc, Category.id_comp, limit.lift_π_assoc]
    change limMap (filterDiagramHom d e) ≫
        (liftLimitCone_app_exists d e u).choose ≫ (filterDiagramHom d e).app u = _
    rw [(liftLimitCone_app_exists d e u).choose_spec]; exact limMap_π (filterDiagramHom d e) u
  inv_hom_id := limit.hom_ext fun u ↦ by
    simp only [Category.assoc, limMap_π, Category.id_comp, limit.lift_π_assoc]
    exact (liftLimitCone_app_exists d e u).choose_spec
@[simp, reassoc] lemma limitFilterDiagramIso_hom_π [Finite V] (d : StructuredCoDecomp G E)
    (e : G.edgeSet) (u : (BarycentricSubdivision G)ᵒᵖ) :
    (limitFilterDiagramIso d e).hom ≫ limit.π d u =
      limit.π (filterDiagram d e) u ≫ (filterDiagramHom d e).app u :=
  limMap_π (filterDiagramHom d e) u

end RegularFilter
private lemma fintypeCat_range_image_ι {X Y : FintypeCat.{w}} (f : X ⟶ Y) :
    Set.range (image.ι f) = Set.range f := by
  have _ : IsRegularEpi (factorThruImage f) :=
    (isRegularEpi_iff_strongEpi (factorThruImage f)).mpr inferInstance
  have hsurj : Function.Surjective (factorThruImage f) :=
    (isRegularEpi_fintypeCat_iff_surjective _).mp inferInstance
  ext y; refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨x, hx⟩ ↦
    ⟨factorThruImage f x, (congrArg (fun k : X ⟶ Y ↦ k x) (image.fac f)).trans hx⟩⟩
  obtain ⟨x, rfl⟩ := hsurj z
  exact ⟨x, (congrArg (fun k : X ⟶ Y ↦ k x) (image.fac f)).symm.trans hz⟩
private lemma mem_range_edgePullbackProj_vert_iff (d : StructuredCoDecomp G FintypeCat.{w})
    (e : G.edgeSet) {x y : V} (he : (e : Sym2 V) = s(x, y)) (a : d.obj (op (.vert x))) :
    a ∈ Set.range (edgePullbackProj d e (z := .vert x) (mem_edge_left_of_eq he)) ↔
      ∃ b : d.obj (op (.vert y)), d.map (incHom e x (mem_edge_left_of_eq he)).op a =
        d.map (incHom e y (mem_edge_right_of_eq he)).op b := by
  let hx : x ∈ (e : Sym2 V) := mem_edge_left_of_eq he
  let hy : y ∈ (e : Sym2 V) := mem_edge_right_of_eq he
  let fx := d.map (incHom e x hx).op; let fy := d.map (incHom e y hy).op
  have hp := (Types.isPullback_iff _ _ _ _).mp
    (Functor.map_isPullback FintypeCat.incl (IsPullback.of_hasPullback fx fy))
  refine ⟨fun ⟨p, hp_x⟩ ↦ ?_, fun ⟨b, hab⟩ ↦ ?_⟩
  · refine ⟨pullback.snd fx fy ((edgePullbackIsoPullback d e he).hom p), ?_⟩
    have hx' : pullback.fst fx fy ((edgePullbackIsoPullback d e he).hom p) = a :=
      (congrArg (fun k : edgePullbackObj d e ⟶ d.obj (op (.vert x)) ↦ k p)
        (edgePullbackIsoPullback_hom_fst d e he)).trans hp_x
    have hcond := congrArg (fun k : pullback fx fy ⟶ d.obj (op (.edge e)) ↦
      k ((edgePullbackIsoPullback d e he).hom p)) (pullback.condition (f := fx) (g := fy))
    simpa [fx, fy, hx'] using hcond
  · obtain ⟨q, hq₁, _⟩ := hp.2.2 a b hab
    exact ⟨(edgePullbackIsoPullback d e he).inv q,
      (congrArg (fun k : pullback fx fy ⟶ d.obj (op (.vert x)) ↦ k q)
        ((Iso.inv_comp_eq (edgePullbackIsoPullback d e he)).mpr
          (edgePullbackIsoPullback_hom_fst d e he).symm)).trans hq₁⟩
private lemma range_filterDiagramHom_app_of_pos (d : StructuredCoDecomp G FintypeCat.{0})
    (e : G.edgeSet) {u : (BarycentricSubdivision G)ᵒᵖ} (hu : IsEdgeCospanObj e u.unop) :
    Set.range ((filterDiagramHom d e).app u) = Set.range (edgePullbackProj d e hu) := by
  rw [show Set.range ((filterDiagramHom d e).app u) = Set.range (filterNode d e u).ι from rfl,
    filterNode_of_pos d e hu, fintypeCat_range_image_ι]
theorem range_filterDiagramHom_app_vert_left (d : StructuredCoDecomp G FintypeCat.{0})
    (e : G.edgeSet) {x y : V} (he : (e : Sym2 V) = s(x, y)) :
    Set.range ((filterDiagramHom d e).app (op (.vert x))) =
      { a : d.obj (op (.vert x)) | ∃ b : d.obj (op (.vert y)),
        d.map (incHom e x (mem_edge_left_of_eq he)).op a =
          d.map (incHom e y (mem_edge_right_of_eq he)).op b } := by
  rw [range_filterDiagramHom_app_of_pos d e (mem_edge_left_of_eq he)]
  ext a; exact mem_range_edgePullbackProj_vert_iff d e he a
theorem range_filterDiagramHom_app_vert_right (d : StructuredCoDecomp G FintypeCat.{0})
    (e : G.edgeSet) {x y : V} (he : (e : Sym2 V) = s(x, y)) :
    Set.range ((filterDiagramHom d e).app (op (.vert y))) =
      { b : d.obj (op (.vert y)) | ∃ a : d.obj (op (.vert x)),
        d.map (incHom e x (mem_edge_left_of_eq he)).op a =
          d.map (incHom e y (mem_edge_right_of_eq he)).op b } := by
  ext b
  have h := Set.ext_iff.mp (range_filterDiagramHom_app_vert_left d e (he.trans Sym2.eq_swap)) b
  exact h.trans ⟨fun ⟨a, hab⟩ ↦ ⟨a, hab.symm⟩, fun ⟨a, hab⟩ ↦ ⟨a, hab.symm⟩⟩
theorem range_filterDiagramHom_app_edge (d : StructuredCoDecomp G FintypeCat.{0})
    (e : G.edgeSet) {x y : V} (he : (e : Sym2 V) = s(x, y)) :
    Set.range ((filterDiagramHom d e).app (op (.edge e))) = { c : d.obj (op (.edge e)) |
        ∃ (a : d.obj (op (.vert x))) (b : d.obj (op (.vert y))),
          d.map (incHom e x (mem_edge_left_of_eq he)).op a = c ∧
            d.map (incHom e y (mem_edge_right_of_eq he)).op b = c } := by
  let hx : x ∈ (e : Sym2 V) := mem_edge_left_of_eq he
  let hy : y ∈ (e : Sym2 V) := mem_edge_right_of_eq he
  rw [range_filterDiagramHom_app_of_pos d e (rfl : IsEdgeCospanObj e (.edge e))]; ext c
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨a, b, ha, hb⟩ ↦ ?_⟩
  · exact ⟨edgePullbackProj d e (z := .vert x) hx p, edgePullbackProj d e (z := .vert y) hy p,
      (congrArg (fun k : edgePullbackObj d e ⟶ _ ↦ k p) (edgePullbackProj_w_incHom d e hx)).trans
        hp,
      (congrArg (fun k : edgePullbackObj d e ⟶ _ ↦ k p) (edgePullbackProj_w_incHom d e hy)).trans
        hp⟩
  · obtain ⟨p, hp_x⟩ := (mem_range_edgePullbackProj_vert_iff d e he a).mpr ⟨b, ha.trans hb.symm⟩
    exact ⟨p, ((congrArg (fun k : edgePullbackObj d e ⟶ _ ↦ k p)
      (edgePullbackProj_w_incHom d e hx)).symm).trans
        ((congrArg (d.map (incHom e x hx).op) hp_x).trans ha)⟩
@[simp] theorem range_filterDiagramHom_app_of_not_cospan (d : StructuredCoDecomp G FintypeCat.{0})
    (e : G.edgeSet) {z : BarycentricSubdivision G} (hz : ¬ IsEdgeCospanObj e z) :
    Set.range ((filterDiagramHom d e).app (op z)) = Set.univ := by
  rw [filterDiagramHom_app_of_not_cospan d e hz, Category.comp_id]; ext a
  let h := filterDiagram_obj_of_not_cospan d e hz
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨eqToHom h.symm a,
    congrArg (fun f : d.obj (op z) ⟶ d.obj (op z) ↦ f a) (eqToHom_trans h.symm h)⟩⟩
theorem maxVertexCard_filterDiagram_le [Finite V] (d : StructuredCoDecomp G FintypeCat.{0})
    (e : G.edgeSet) : maxVertexCard (filterDiagram d e) ≤ maxVertexCard d :=
  (maxVertexCard_le_iff _ _).mpr fun x ↦
    (Nat.card_le_card_of_injective _ ((mono_fintypeCat_iff_injective _).mp
      (instMonoFilterDiagramHomApp d e (op (.vert x))))).trans (nat_card_vert_le_maxVertexCard d x)

end EdgeFilter

/-! ### 5. Bridge Splitting and Diagram Gluing (`Glue`) -/

section BridgeSplitting
variable {V : Type u}
/-- Left vertex component across `s(x, y)` in `G.deleteEdges {s(x, y)}`. -/
def bridgeLeftSet (G : SimpleGraph V) (x y : V) : Set V :=
  { z : V | (G.deleteEdges {s(x, y)}).Reachable x z }
/-- Right vertex set across `s(x, y)`, defined as `(bridgeLeftSet G x y)ᶜ`. -/
def bridgeRightSet (G : SimpleGraph V) (x y : V) : Set V := (bridgeLeftSet G x y)ᶜ
lemma bridgeLeftSet_def (G : SimpleGraph V) (x y : V) :
    bridgeLeftSet G x y = { z : V | (G.deleteEdges {s(x, y)}).Reachable x z } := rfl
lemma bridgeRightSet_def (G : SimpleGraph V) (x y : V) :
    bridgeRightSet G x y = (bridgeLeftSet G x y)ᶜ := rfl
variable {G : SimpleGraph V}
@[simp, grind =] lemma mem_bridgeLeftSet_iff {x y z : V} :
    z ∈ bridgeLeftSet G x y ↔ (G.deleteEdges {s(x, y)}).Reachable x z := Iff.rfl
@[simp, grind =] lemma mem_bridgeRightSet_iff {x y z : V} :
    z ∈ bridgeRightSet G x y ↔ ¬ (G.deleteEdges {s(x, y)}).Reachable x z := Iff.rfl
theorem mem_bridgeLeftSet_self (G : SimpleGraph V) (x y : V) : x ∈ bridgeLeftSet G x y :=
  SimpleGraph.Reachable.rfl
theorem mem_bridgeRightSet_self {x y : V} (hbr : G.IsBridge s(x, y)) : y ∈ bridgeRightSet G x y :=
  SimpleGraph.isBridge_iff.mp hbr
theorem isCompClosed_deleteEdges_bridgeLeftSet (G : SimpleGraph V) (x y : V) :
    (G.deleteEdges {s(x, y)}).IsCompClosed (bridgeLeftSet G x y) := fun _ _ hu hadj ↦
  hu.trans hadj.reachable
theorem isCompClosed_deleteEdges_bridgeRightSet (G : SimpleGraph V) (x y : V) :
    (G.deleteEdges {s(x, y)}).IsCompClosed (bridgeRightSet G x y) :=
  (isCompClosed_deleteEdges_bridgeLeftSet G x y).compl
private lemma induce_bridge_eq_deleteEdges_aux {S : Set V} {x y : V}
    (hno : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → s(u, v) ≠ s(x, y)) :
    G.induce S = (G.deleteEdges {s(x, y)}).induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, iff_self_and]; intro _; exact hno hu hv
theorem induce_bridgeLeftSet_eq_deleteEdges {x y : V} (hbr : G.IsBridge s(x, y)) :
    G.induce (bridgeLeftSet G x y) = (G.deleteEdges {s(x, y)}).induce (bridgeLeftSet G x y) :=
  induce_bridge_eq_deleteEdges_aux fun u v hu hv heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact mem_bridgeRightSet_self hbr hv; exact mem_bridgeRightSet_self hbr hu]
theorem induce_bridgeRightSet_eq_deleteEdges {x y : V} (hbr : G.IsBridge s(x, y)) :
    G.induce (bridgeRightSet G x y) = (G.deleteEdges {s(x, y)}).induce (bridgeRightSet G x y) :=
  induce_bridge_eq_deleteEdges_aux fun u v hu hv heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact hu (mem_bridgeLeftSet_self G u v); exact hv (mem_bridgeLeftSet_self G v u)]
/-- Every edge of `G` is either `s(x, y)` or lies wholly in `bridgeLeftSet` or `bridgeRightSet`. -/
theorem bridge_edge_trichotomy (x y : V) (e : G.edgeSet) :
    (e : Sym2 V) = s(x, y) ∨ (∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) ∨
      (∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet G x y) := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀; refine Sym2.ind (fun u v huv ↦ ?_) e₀
  by_cases heq : s(u, v) = s(x, y)
  · exact Or.inl heq
  · have hadj : (G.deleteEdges {s(x, y)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp huv, Set.mem_singleton_iff.not.mpr heq⟩
    by_cases hu : u ∈ bridgeLeftSet G x y
    · have := isCompClosed_deleteEdges_bridgeLeftSet G x y hu hadj
      exact Or.inr (Or.inl fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption)
    · have := isCompClosed_deleteEdges_bridgeRightSet G x y hu hadj
      exact Or.inr (Or.inr fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption)
private lemma walk_support_compClosed {H : SimpleGraph V} {S : Set V}
    (hS : H.IsCompClosed S) {a b : V} (p : H.Walk a b) (ha : a ∈ S) :
    ∀ w ∈ p.support, w ∈ S := by
  induction p with
  | nil => intro w hw; exact (List.mem_singleton.mp hw) ▸ ha
  | cons hadj _ ih => intro w hw; rcases List.mem_cons.mp hw with rfl | hw' <;>
      [exact ha; exact ih (hS ha hadj) w hw']
private lemma compClosed_reachable_induce {H : SimpleGraph V} {S : Set V}
    (hS : H.IsCompClosed S) {u v : S} (hreach : H.Reachable u.1 v.1) :
    (H.induce S).Reachable u v := by
  obtain ⟨p⟩ := hreach; exact ⟨p.induce S (walk_support_compClosed hS p u.2)⟩
theorem bridgeRightSet_eq_reachable_of_isTree {x y : V} (hT : G.IsTree) (hadj : G.Adj x y) :
    bridgeRightSet G x y = { z : V | (G.deleteEdges {s(x, y)}).Reachable y z } := by
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  ext z; simp only [mem_bridgeRightSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hnot ↦ ?_, fun hyz hxz ↦ hbr (hxz.trans hyz.symm)⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x z
  have he_mem : s(x, y) ∈ p.edges := p.mem_edges_of_not_reachable_deleteEdges hnot
  have hysnd := hT.isAcyclic.eq_snd_of_adj_start hp hadj (p.snd_mem_support_of_mem_edges he_mem)
  cases p with
  | nil => simp at he_mem
  | @cons _ w _ _ q =>
    have hyw : y = w := by simpa using hysnd
    subst hyw; exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
      ⟨q, (List.nodup_cons.mp hp.edges_nodup).1⟩
theorem isTree_induce_bridgeLeftSet {x y : V} (hT : G.IsTree) (hadj : G.Adj x y) :
    (G.induce (bridgeLeftSet G x y)).IsTree := by
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have _ : Nonempty (bridgeLeftSet G x y) := ⟨⟨x, mem_bridgeLeftSet_self G x y⟩⟩
  refine ⟨⟨fun u v ↦ ?_⟩, hT.isAcyclic.induce _⟩; rw [induce_bridgeLeftSet_eq_deleteEdges hbr]
  exact compClosed_reachable_induce (isCompClosed_deleteEdges_bridgeLeftSet G x y)
    (u.2.symm.trans v.2)
theorem isTree_induce_bridgeRightSet {x y : V} (hT : G.IsTree) (hadj : G.Adj x y) :
    (G.induce (bridgeRightSet G x y)).IsTree := by
  have hsymm : bridgeRightSet G x y = bridgeLeftSet G y x := by
    rw [bridgeRightSet_eq_reachable_of_isTree hT hadj, bridgeLeftSet_def, Sym2.eq_swap]
  exact hsymm ▸ isTree_induce_bridgeLeftSet hT hadj.symm
theorem nat_card_edgeSet_eq_add_bridge [Finite V] {x y : V} (hT : G.IsTree) (hadj : G.Adj x y) :
    Nat.card G.edgeSet = Nat.card (G.induce (bridgeLeftSet G x y)).edgeSet +
      Nat.card (G.induce (bridgeRightSet G x y)).edgeSet + 1 := by
  classical
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hL := (isTree_induce_bridgeLeftSet hT hadj).ncard_edgeSet_add_one
  have hR := (isTree_induce_bridgeRightSet hT hadj).ncard_edgeSet_add_one
  have hG := hT.ncard_edgeSet_add_one; rw [← Nat.card_coe_set_eq] at hL hR hG
  have hV : Nat.card (bridgeLeftSet G x y) + Nat.card (bridgeRightSet G x y) = Nat.card V := by
    rw [bridgeRightSet_def]
    simpa [Nat.card_sum] using Nat.card_congr (Equiv.Set.sumCompl (bridgeLeftSet G x y))
  have : 0 < Nat.card (bridgeLeftSet G x y) := @Nat.card_pos _ ⟨⟨x, mem_bridgeLeftSet_self G x y⟩⟩ _
  have : 0 < Nat.card (bridgeRightSet G x y) := @Nat.card_pos _ ⟨⟨y, mem_bridgeRightSet_self hbr⟩⟩ _
  omega
theorem bridgeLeftSet_eq_singleton_of_isLeaf {x y : V} (hadj : G.Adj x y) (hx : G.IsLeaf x) :
    bridgeLeftSet G x y = {x} := by
  ext z; simp only [mem_bridgeLeftSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ SimpleGraph.Reachable.rfl⟩
  cases p with
  | nil => rfl
  | @cons _ _ _ hstep _ =>
    obtain ⟨hxw, hne⟩ := SimpleGraph.deleteEdges_adj.mp hstep
    exact absurd (congrArg (Sym2.mk x) (hx.eq_of_adj hxw hadj)) hne
theorem exists_isLeaf_adj_of_isTree [Finite V] (hT : G.IsTree) (hne : G.edgeSet.Nonempty) :
    ∃ x y : V, G.IsLeaf x ∧ G.Adj x y := by
  obtain ⟨e, he⟩ := hne
  have _ : Nontrivial V := by
    revert he; exact Sym2.ind (fun u v huv ↦ ⟨⟨u, v, (G.mem_edgeSet.mp huv).ne⟩⟩) e
  let _ : Fintype V := Fintype.ofFinite V; classical
  obtain ⟨x, hx_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hx : G.IsLeaf x := SimpleGraph.isLeaf_iff_degree_eq_one.mpr hx_deg
  obtain ⟨y, hxy, _⟩ := SimpleGraph.isLeaf_iff.mp hx; exact ⟨x, y, hx, hxy⟩
/-- Lift an edge `e` of `G` whose endpoints lie in `S` to `(G.induce S).edgeSet`. -/
def liftInduceEdge {S : Set V} (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S) :
    (G.induce S).edgeSet := ⟨e.1.pmap (fun z hz ↦ (⟨z, hz⟩ : S)) he, by
    obtain ⟨e₀, he₀⟩ := e; revert he₀ he
    exact Sym2.ind (fun _ _ he₀ _ ↦ (G.induce S).mem_edgeSet.mpr (G.mem_edgeSet.mp he₀)) e₀⟩
@[simp] lemma map_coe_liftInduceEdge {S : Set V} (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S) :
    Sym2.map (Subtype.val : S → V) (liftInduceEdge e he).1 = (e : Sym2 V) := by
  obtain ⟨e₀, he₀⟩ := e; revert he₀ he; exact Sym2.ind (fun _ _ _ _ ↦ rfl) e₀
lemma mem_liftInduceEdge {S : Set V} (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S)
    {v : V} (hv : v ∈ (e : Sym2 V)) : (⟨v, he v hv⟩ : S) ∈ ((liftInduceEdge e he) : Sym2 S) := by
  have h := map_coe_liftInduceEdge e he
  obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.mp (h ▸ hv : v ∈ Sym2.map Subtype.val (liftInduceEdge e he).1)
  exact (Subtype.ext hwv : w = ⟨v, he v hv⟩) ▸ hw
private lemma ne_cut_of_forall_bridgeLeft {x y : V} (hbr : G.IsBridge s(x, y)) (e : G.edgeSet)
    (he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) : (e : Sym2 V) ≠ s(x, y) := fun h ↦
  mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
private lemma ne_cut_of_forall_bridgeRight {x y : V} (e : G.edgeSet)
    (he₂ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet G x y) : (e : Sym2 V) ≠ s(x, y) := fun h ↦
  he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
private lemma not_forall_bridgeLeft_of_forall_bridgeRight {x y : V} (e : G.edgeSet)
    (he₂ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet G x y) :
    ¬ (∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) := fun he₁ ↦ by
  obtain ⟨z, hz⟩ := exists_mem_edge_sym2 e; exact he₂ z hz (he₁ z hz)
end BridgeSplitting

section GlueDiagram
variable {V : Type u} {G : SimpleGraph V} {E : Type u₂} [Category.{v₂} E] {x y : V}
/-- Object map of `glueDiagram` over the left component, right component, and bridge `s(x, y)`. -/
noncomputable def glueDiagramObj (_ : G.IsBridge s(x, y))
    (d₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (d₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E) (de : E) :
    (BarycentricSubdivision G)ᵒᵖ → E := fun u ↦ by
  classical
  exact match u with
    | op (.vert v) => if hv : v ∈ bridgeLeftSet G x y then d₁.obj (op (.vert ⟨v, hv⟩))
      else d₂.obj (op (.vert ⟨v, hv⟩))
    | op (.edge e) => if he : (e : Sym2 V) = s(x, y) then de
      else if he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y then
        d₁.obj (op (.edge (liftInduceEdge e he₁)))
      else d₂.obj (op (.edge (liftInduceEdge e
        (((bridge_edge_trichotomy x y e).resolve_left he).resolve_left he₁))))
/-- Glued structured co-decomposition `Glue(d₁, δ₁, d₂, δ₂)` across a bridge `s(x, y)`. -/
noncomputable def glueDiagram (_ : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (d₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
    (d₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E) (de : E)
    (δ₁ : d₁.obj (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ⟶ de)
    (δ₂ : d₂.obj (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ⟶ de) :
    StructuredCoDecomp G E :=
  mkStructuredCoDecomp (glueDiagramObj hbr d₁ d₂ de) fun e v hv_e ↦ by
    classical
    by_cases hv : v ∈ bridgeLeftSet G x y
    · have hob_v : glueDiagramObj hbr d₁ d₂ de (op (.vert v)) = d₁.obj (op (.vert ⟨v, hv⟩)) := by
        dsimp [glueDiagramObj]; exact dite_of_pos hv _ _
      by_cases he : (e : Sym2 V) = s(x, y)
      · have hob_e : glueDiagramObj hbr d₁ d₂ de (op (.edge e)) = de := by
          dsimp [glueDiagramObj]; exact dite_of_pos he _ _
        have hvx : v = x := (Sym2.mem_iff.mp (he ▸ hv_e)).resolve_right fun hvy ↦ by
          subst hvy; exact mem_bridgeRightSet_self hbr hv
        exact eqToHom hob_v ≫ eqToHom (by subst hvx; rfl) ≫ δ₁ ≫ eqToHom hob_e.symm
      · by_cases he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y
        · have hob_e : glueDiagramObj hbr d₁ d₂ de (op (.edge e)) =
              d₁.obj (op (.edge (liftInduceEdge e he₁))) := by
            dsimp [glueDiagramObj]; rw [dite_of_neg he, dite_of_pos he₁]
          exact eqToHom hob_v ≫ d₁.map (incHom (liftInduceEdge e he₁) ⟨v, hv⟩
            (mem_liftInduceEdge e he₁ hv_e)).op ≫ eqToHom hob_e.symm
        · exact absurd (((bridge_edge_trichotomy x y e).resolve_left he).resolve_left he₁ v hv_e)
            (not_not.mpr hv)
    · have hob_v : glueDiagramObj hbr d₁ d₂ de (op (.vert v)) = d₂.obj (op (.vert ⟨v, hv⟩)) := by
        dsimp [glueDiagramObj]; exact dite_of_neg hv _ _
      by_cases he : (e : Sym2 V) = s(x, y)
      · have hob_e : glueDiagramObj hbr d₁ d₂ de (op (.edge e)) = de := by
          dsimp [glueDiagramObj]; exact dite_of_pos he _ _
        have hvy : v = y := (Sym2.mem_iff.mp (he ▸ hv_e)).resolve_left fun hvx ↦ by
          subst hvx; exact hv (mem_bridgeLeftSet_self G v y)
        exact eqToHom hob_v ≫ eqToHom (by subst hvy; rfl) ≫ δ₂ ≫ eqToHom hob_e.symm
      · by_cases he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y
        · exact absurd (he₁ v hv_e) hv
        · let he_r := ((bridge_edge_trichotomy x y e).resolve_left he).resolve_left he₁
          have hob_e : glueDiagramObj hbr d₁ d₂ de (op (.edge e)) =
              d₂.obj (op (.edge (liftInduceEdge e he_r))) := by
            dsimp [glueDiagramObj]; rw [dite_of_neg he, dite_of_neg he₁]
          exact eqToHom hob_v ≫ d₂.map (incHom (liftInduceEdge e he_r) ⟨v, hv⟩
            (mem_liftInduceEdge e he_r hv_e)).op ≫ eqToHom hob_e.symm

section GlueSimps
variable (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
  (d₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) E)
  (d₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) E) (de : E)
  (δ₁ : d₁.obj (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ⟶ de)
  (δ₂ : d₂.obj (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ⟶ de)
@[simp] theorem glueDiagram_obj_vert_left {v : V} (hv : v ∈ bridgeLeftSet G x y) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).obj (op (.vert v)) = d₁.obj (op (.vert ⟨v, hv⟩)) := by
  classical
  dsimp [glueDiagram, glueDiagramObj]; exact dite_of_pos hv _ _
@[simp] theorem glueDiagram_obj_vert_right {v : V} (hv : v ∈ bridgeRightSet G x y) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).obj (op (.vert v)) = d₂.obj (op (.vert ⟨v, hv⟩)) := by
  classical
  dsimp [glueDiagram, glueDiagramObj]; exact dite_of_neg hv _ _
@[simp] theorem glueDiagram_obj_edge_cut (e : G.edgeSet) (he : (e : Sym2 V) = s(x, y)) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).obj (op (.edge e)) = de := by
  classical
  dsimp [glueDiagram, glueDiagramObj]; exact dite_of_pos he _ _
@[simp] theorem glueDiagram_obj_edge_left (e : G.edgeSet)
    (he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).obj (op (.edge e)) =
      d₁.obj (op (.edge (liftInduceEdge e he₁))) := by
  classical
  rw [glueDiagram, mkStructuredCoDecomp_obj]; dsimp [glueDiagramObj]
  rw [dite_of_neg (ne_cut_of_forall_bridgeLeft hbr e he₁), dite_of_pos he₁]
@[simp] theorem glueDiagram_obj_edge_right (e : G.edgeSet)
    (he₂ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet G x y) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).obj (op (.edge e)) =
      d₂.obj (op (.edge (liftInduceEdge e he₂))) := by
  classical
  rw [glueDiagram, mkStructuredCoDecomp_obj]; dsimp [glueDiagramObj]
  rw [dite_of_neg (ne_cut_of_forall_bridgeRight e he₂),
    dite_of_neg (not_forall_bridgeLeft_of_forall_bridgeRight e he₂)]
theorem glueDiagram_map_incHom_cut_left (e : G.edgeSet) (he : (e : Sym2 V) = s(x, y)) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).map (incHom e x (mem_edge_left_of_eq he)).op =
      eqToHom (glueDiagram_obj_vert_left hadj hbr d₁ d₂ de δ₁ δ₂
        (mem_bridgeLeftSet_self G x y)) ≫ δ₁ ≫
        eqToHom (glueDiagram_obj_edge_cut hadj hbr d₁ d₂ de δ₁ δ₂ e he).symm := by
  classical
  dsimp [glueDiagram]; rw [dite_of_pos (mem_bridgeLeftSet_self G x y), dite_of_pos he]; simp
theorem glueDiagram_map_incHom_cut_right (e : G.edgeSet) (he : (e : Sym2 V) = s(x, y)) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).map (incHom e y (mem_edge_right_of_eq he)).op =
      eqToHom (glueDiagram_obj_vert_right hadj hbr d₁ d₂ de δ₁ δ₂
        (mem_bridgeRightSet_self hbr)) ≫ δ₂ ≫
        eqToHom (glueDiagram_obj_edge_cut hadj hbr d₁ d₂ de δ₁ δ₂ e he).symm := by
  classical
  dsimp [glueDiagram]; rw [dite_of_neg (mem_bridgeRightSet_self hbr), dite_of_pos he]; simp
theorem glueDiagram_map_incHom_left (e : G.edgeSet)
    (he₁ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) {v : V} (hv_e : v ∈ (e : Sym2 V)) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).map (incHom e v hv_e).op =
      eqToHom (glueDiagram_obj_vert_left hadj hbr d₁ d₂ de δ₁ δ₂ (he₁ v hv_e)) ≫
        d₁.map (incHom (liftInduceEdge e he₁) ⟨v, he₁ v hv_e⟩
          (mem_liftInduceEdge e he₁ hv_e)).op ≫
        eqToHom (glueDiagram_obj_edge_left hadj hbr d₁ d₂ de δ₁ δ₂ e he₁).symm := by
  classical
  dsimp [glueDiagram]
  rw [dite_of_pos (he₁ v hv_e), dite_of_neg (ne_cut_of_forall_bridgeLeft hbr e he₁),
    dite_of_pos he₁]
theorem glueDiagram_map_incHom_right (e : G.edgeSet)
    (he₂ : ∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet G x y) {v : V} (hv_e : v ∈ (e : Sym2 V)) :
    (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).map (incHom e v hv_e).op =
      eqToHom (glueDiagram_obj_vert_right hadj hbr d₁ d₂ de δ₁ δ₂ (he₂ v hv_e)) ≫
        d₂.map (incHom (liftInduceEdge e he₂) ⟨v, he₂ v hv_e⟩
          (mem_liftInduceEdge e he₂ hv_e)).op ≫
        eqToHom (glueDiagram_obj_edge_right hadj hbr d₁ d₂ de δ₁ δ₂ e he₂).symm := by
  classical
  dsimp [glueDiagram]
  rw [dite_of_neg (he₂ v hv_e), dite_of_neg (ne_cut_of_forall_bridgeRight e he₂),
    dite_of_neg (not_forall_bridgeLeft_of_forall_bridgeRight e he₂)]
end GlueSimps
end GlueDiagram
private lemma eqToHom_inv_apply_fintypeCat {A B : FintypeCat.{w}} (h : A = B) (x : B) :
    eqToHom h (eqToHom h.symm x) = x := congrArg (fun k : B ⟶ B ↦ k x) (eqToHom_trans h.symm h)
private lemma eqToHom_symm_apply_fintypeCat {A B : FintypeCat.{w}} (h : A = B) (x : A) :
    eqToHom h.symm (eqToHom h x) = x := congrArg (fun k : A ⟶ A ↦ k x) (eqToHom_trans h h.symm)
private lemma eq_of_eqToHom_apply_fintypeCat {A B : FintypeCat.{w}} (h : A = B) {x y : A}
    (hxy : eqToHom h x = eqToHom h y) : x = y := by
  have h1 := congrArg (eqToHom h.symm) hxy
  rwa [eqToHom_symm_apply_fintypeCat, eqToHom_symm_apply_fintypeCat] at h1
private lemma d_map_incHom_congr_edge {V : Type u} {H : SimpleGraph V}
    (d : StructuredCoDecomp H FintypeCat.{w}) {e₁ e₂ : H.edgeSet} (he : e₁ = e₂)
    {u v : V} (hu₁ : u ∈ (e₁ : Sym2 V)) (hv₁ : v ∈ (e₁ : Sym2 V))
    (hu₂ : u ∈ (e₂ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V))
    {a : d.obj (op (.vert u))} {b : d.obj (op (.vert v))}
    (h : d.map (incHom e₁ u hu₁).op a = d.map (incHom e₁ v hv₁).op b) :
    d.map (incHom e₂ u hu₂).op a = d.map (incHom e₂ v hv₂).op b := by subst he; exact h
/-- Restrict a matching family `a : MatchingFamily dG` to an induced subgraph `G.induce S`. -/
def restrictMatchingFamily {V : Type u} {G : SimpleGraph V} {S : Set V}
    {dG : StructuredCoDecomp G FintypeCat.{w}}
    {dS : StructuredCoDecomp (G.induce S) FintypeCat.{w}} (a : MatchingFamily dG)
    (hob_v : ∀ {v : V} (hv : v ∈ S), dG.obj (op (.vert v)) = dS.obj (op (.vert ⟨v, hv⟩)))
    (hob_e : ∀ (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S),
      dG.obj (op (.edge e)) = dS.obj (op (.edge (liftInduceEdge e he))))
    (hmap : ∀ (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∈ S) {v : V} (hv : v ∈ (e : Sym2 V)),
      dG.map (incHom e v hv).op = eqToHom (hob_v (he v hv)) ≫
        dS.map (incHom (liftInduceEdge e he) ⟨v, he v hv⟩ (mem_liftInduceEdge e he hv)).op ≫
        eqToHom (hob_e e he).symm) : MatchingFamily dS :=
  ⟨fun u ↦ eqToHom (hob_v u.2) (a u.1), fun e u v hu hv ↦ by
    let eG : G.edgeSet := ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet G S e⟩
    have he : ∀ z ∈ (eG : Sym2 V), z ∈ S := fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hz; exact w.2
    have hlift : liftInduceEdge eG he = e :=
      Subtype.ext (Sym2.map.injective Subtype.val_injective (map_coe_liftInduceEdge eG he))
    have hc := a.compat eG (sym2_mem_map_of_mem Subtype.val hu)
      (sym2_mem_map_of_mem Subtype.val hv)
    rw [hmap eG he, hmap eG he] at hc; exact d_map_incHom_congr_edge dS hlift _ _ hu hv
      (eq_of_eqToHom_apply_fintypeCat (hob_e eG he).symm hc)⟩
/-- Equivalence identifying global matching families of `glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂` with
compatible pairs `(a₁, a₂) : MatchingFamily d₁ × MatchingFamily d₂`. -/
noncomputable def matchingFamilyGlueEquiv {V : Type u} {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (d₁ : StructuredCoDecomp (G.induce (bridgeLeftSet G x y)) FintypeCat.{w})
    (d₂ : StructuredCoDecomp (G.induce (bridgeRightSet G x y)) FintypeCat.{w}) (de : FintypeCat.{w})
    (δ₁ : d₁.obj (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩)) ⟶ de)
    (δ₂ : d₂.obj (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)) ⟶ de) :
    MatchingFamily (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂) ≃
      { p : MatchingFamily d₁ × MatchingFamily d₂ //
        δ₁ (p.1 ⟨x, mem_bridgeLeftSet_self G x y⟩) =
          δ₂ (p.2 ⟨y, mem_bridgeRightSet_self hbr⟩) } := by
  classical
  let e_cut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩; refine
    { toFun := fun a ↦
        ⟨(restrictMatchingFamily a (glueDiagram_obj_vert_left hadj hbr d₁ d₂ de δ₁ δ₂)
            (glueDiagram_obj_edge_left hadj hbr d₁ d₂ de δ₁ δ₂)
            (glueDiagram_map_incHom_left hadj hbr d₁ d₂ de δ₁ δ₂),
          restrictMatchingFamily a (glueDiagram_obj_vert_right hadj hbr d₁ d₂ de δ₁ δ₂)
            (glueDiagram_obj_edge_right hadj hbr d₁ d₂ de δ₁ δ₂)
            (glueDiagram_map_incHom_right hadj hbr d₁ d₂ de δ₁ δ₂)), by
          have hc := a.compat e_cut (mem_edge_left_of_eq rfl) (mem_edge_right_of_eq rfl)
          rw [glueDiagram_map_incHom_cut_left hadj hbr d₁ d₂ de δ₁ δ₂ e_cut rfl,
            glueDiagram_map_incHom_cut_right hadj hbr d₁ d₂ de δ₁ δ₂ e_cut rfl] at hc
          exact eq_of_eqToHom_apply_fintypeCat
            (glueDiagram_obj_edge_cut hadj hbr d₁ d₂ de δ₁ δ₂ e_cut rfl).symm hc⟩
      invFun := fun p ↦
        let val : ∀ v : V, (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).obj (op (.vert v)) := fun v ↦
          if hv : v ∈ bridgeLeftSet G x y then
            eqToHom (glueDiagram_obj_vert_left hadj hbr d₁ d₂ de δ₁ δ₂ hv).symm (p.1.1 ⟨v, hv⟩)
          else
            eqToHom (glueDiagram_obj_vert_right hadj hbr d₁ d₂ de δ₁ δ₂ hv).symm (p.1.2 ⟨v, hv⟩)
        have hval_L (v : V) (hv : v ∈ bridgeLeftSet G x y) :
            eqToHom (glueDiagram_obj_vert_left hadj hbr d₁ d₂ de δ₁ δ₂ hv) (val v) =
              p.1.1 ⟨v, hv⟩ := by
          dsimp [val]; rw [dite_of_pos hv]; exact eqToHom_inv_apply_fintypeCat _ _
        have hval_R (v : V) (hv : v ∈ bridgeRightSet G x y) :
            eqToHom (glueDiagram_obj_vert_right hadj hbr d₁ d₂ de δ₁ δ₂ hv) (val v) =
              p.1.2 ⟨v, hv⟩ := by
          dsimp [val]; rw [dite_of_neg hv]; exact eqToHom_inv_apply_fintypeCat _ _
        ⟨val, fun e u v hu hv ↦ by
          rcases bridge_edge_trichotomy x y e with he | he₁ | he₂
          · have hcut : (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).map
                (incHom e x (mem_edge_left_of_eq he)).op (val x) =
                (glueDiagram hadj hbr d₁ d₂ de δ₁ δ₂).map
                  (incHom e y (mem_edge_right_of_eq he)).op (val y) := by
              rw [glueDiagram_map_incHom_cut_left hadj hbr d₁ d₂ de δ₁ δ₂ e he,
                glueDiagram_map_incHom_cut_right hadj hbr d₁ d₂ de δ₁ δ₂ e he]
              simp only [FintypeCat.comp_apply, hval_L x (mem_bridgeLeftSet_self G x y),
                hval_R y (mem_bridgeRightSet_self hbr), p.2]
            rcases Sym2.mem_iff.mp (he ▸ hu) with rfl | rfl <;>
              rcases Sym2.mem_iff.mp (he ▸ hv) with rfl | rfl <;>
              [rfl; exact hcut; exact hcut.symm; rfl]
          · rw [glueDiagram_map_incHom_left hadj hbr d₁ d₂ de δ₁ δ₂ e he₁ hu,
              glueDiagram_map_incHom_left hadj hbr d₁ d₂ de δ₁ δ₂ e he₁ hv]
            simp only [FintypeCat.comp_apply, hval_L u (he₁ u hu), hval_L v (he₁ v hv),
              p.1.1.compat (liftInduceEdge e he₁) (mem_liftInduceEdge e he₁ hu)
                (mem_liftInduceEdge e he₁ hv)]
          · rw [glueDiagram_map_incHom_right hadj hbr d₁ d₂ de δ₁ δ₂ e he₂ hu,
              glueDiagram_map_incHom_right hadj hbr d₁ d₂ de δ₁ δ₂ e he₂ hv]
            simp only [FintypeCat.comp_apply, hval_R u (he₂ u hu), hval_R v (he₂ v hv),
              p.1.2.compat (liftInduceEdge e he₂) (mem_liftInduceEdge e he₂ hu)
                (mem_liftInduceEdge e he₂ hv)]⟩
      left_inv := fun a ↦ by
        ext v; by_cases hv : v ∈ bridgeLeftSet G x y <;>
          [change (if h : v ∈ bridgeLeftSet G x y then _ else _) = a v;
           change (if h : v ∈ bridgeLeftSet G x y then _ else _) = a v] <;>
          [rw [dite_of_pos hv]; rw [dite_of_neg hv]] <;> exact eqToHom_symm_apply_fintypeCat _ _
      right_inv := fun ⟨⟨a₁, a₂⟩, _⟩ ↦ by
        ext ⟨v, hv⟩ <;> dsimp [restrictMatchingFamily] <;>
          [rw [dite_of_pos hv]; rw [dite_of_neg hv]] <;> exact eqToHom_inv_apply_fintypeCat _ _ }

/-! ### 6. Feedback Vertex Sets and Step-Counted `DiagramOracle` -/
/-- `S` is a feedback vertex set of `G` iff every cycle of `G` meets `S`. -/
theorem isFeedbackVertexSet_iff_forall_isCycle_inter {V : Type u} {G : SimpleGraph V} {S : Set V} :
    G.IsFeedbackVertexSet S ↔ ∀ (u : V) (p : G.Walk u u), p.IsCycle → ∃ v ∈ p.support, v ∈ S := by
  rw [SimpleGraph.isFeedbackVertexSet_iff]; refine ⟨fun hacyc u p hp ↦ ?_, fun hhit u q hq ↦ ?_⟩
  · by_contra hno; push Not at hno
    let f : G.induce Sᶜ →g G := (SimpleGraph.Embedding.induce Sᶜ).toHom
    let q := p.induce Sᶜ hno; have hmap : q.map f = p := p.map_induce hno
    refine hacyc q ⟨⟨⟨?_⟩, fun hnil ↦ hp.ne_nil (by rw [← hmap, hnil]; rfl)⟩, ?_⟩
    · have hedges : q.edges.map (Sym2.map f) = p.edges := by
        rw [← SimpleGraph.Walk.edges_map, hmap]; rfl
      exact List.Nodup.of_map _ (hedges ▸ hp.edges_nodup)
    · have hsupp : q.support.tail.map f = p.support.tail := by
        rw [List.map_tail, ← SimpleGraph.Walk.support_map, hmap]; rfl
      exact List.Nodup.of_map _ (hsupp ▸ hp.support_nodup)
  · let f : G.induce Sᶜ ↪g G := SimpleGraph.Embedding.induce Sᶜ
    obtain ⟨v, hv_supp, hvS⟩ := hhit (f.toHom u) (q.map f.toHom) (hq.map f.injective)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv_supp
    obtain ⟨w, _, rfl⟩ := hv_supp; exact w.2 hvS
/-- Upper bound `|E(G)| ≤ |S| · |V| + |V|` from any feedback vertex set `S` of `G`. -/
theorem nat_card_edgeSet_le_of_isFeedbackVertexSet {V : Type u} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsFeedbackVertexSet S) :
    Nat.card G.edgeSet ≤ Nat.card S * Nat.card V + Nat.card V := by
  classical
  have _ : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  have _ : Finite (Sym2 (Sᶜ : Set V)) :=
    Finite.of_surjective (Sym2.mk (α := (Sᶜ : Set V))).uncurry Sym2.mk_surjective
  have hforest_le : Nat.card (G.induce Sᶜ).edgeSet ≤ Nat.card V := by
    by_cases hne : Nonempty (Sᶜ : Set V)
    · have hle := hS.ncard_edgeSet_add_one_le_card; rw [← Nat.card_coe_set_eq] at hle
      have hsub : Nat.card (Sᶜ : Set V) ≤ Nat.card V :=
        Nat.card_le_card_of_injective (Subtype.val : (Sᶜ : Set V) → V) Subtype.val_injective
      omega
    · have _ : IsEmpty (Sᶜ : Set V) := not_nonempty_iff.mp hne
      have _ : IsEmpty (G.induce Sᶜ).edgeSet :=
        ⟨fun ⟨e, he⟩ ↦ isEmptyElim (exists_mem_edge_sym2 ⟨e, he⟩).choose⟩
      simp
  let ψ : (S × V) ⊕ (G.induce Sᶜ).edgeSet → Sym2 V := fun
    | .inl (s, v) => s(s.1, v) | .inr e' => Sym2.map Subtype.val e'.1
  have hcov : ∀ e : G.edgeSet, ∃ w, ψ w = e.1 := fun ⟨e₀, he₀⟩ ↦ by
    revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
    by_cases hu : u ∈ S
    · exact ⟨.inl (⟨u, hu⟩, v), rfl⟩
    · by_cases hv : v ∈ S
      · exact ⟨.inl (⟨v, hv⟩, u), Sym2.eq_swap⟩
      · exact ⟨.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (G.induce Sᶜ).mem_edgeSet.mpr
          (G.mem_edgeSet.mp he₀)⟩, rfl⟩
  have hinj : Function.Injective (fun e : G.edgeSet ↦ (hcov e).choose) := fun e₁ e₂ h ↦
    Subtype.ext (((hcov e₁).choose_spec).symm.trans ((congrArg ψ h).trans (hcov e₂).choose_spec))
  calc Nat.card G.edgeSet
      ≤ Nat.card ((S × V) ⊕ (G.induce Sᶜ).edgeSet) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.card S * Nat.card V + Nat.card (G.induce Sᶜ).edgeSet := by
        rw [Nat.card_sum, Nat.card_prod]
    _ ≤ Nat.card S * Nat.card V + Nat.card V := Nat.add_le_add_left hforest_le _

section DiagramOracle
variable {V : Type}
/-- Dependent query type for step-counted oracle access to incidence maps of `d`. -/
abbrev DiagramQuery (G : SimpleGraph V) (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}) :
    Type := Σ (e : G.edgeSet), Σ (v : { x : V // x ∈ (e : Sym2 V) }), obj (op (.vert v.1))
/-- Dependent answer family for `DiagramQuery G obj`, returning an element of `obj(e)`. -/
abbrev DiagramAns (G : SimpleGraph V) (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (q : DiagramQuery G obj) : Type := obj (op (.edge q.1))
variable {G : SimpleGraph V}
/-- Morphism-dictionary oracle extracted from a structured co-decomposition `d`. -/
def diagramOracle (d : StructuredCoDecomp G FintypeCat.{0}) :
    ∀ q : DiagramQuery G d.obj, DiagramAns G d.obj q :=
  fun ⟨e, ⟨v, hv⟩, a⟩ ↦ d.map (incHom e v hv).op a
@[simp] lemma diagramOracle_apply (d : StructuredCoDecomp G FintypeCat.{0}) (e : G.edgeSet) (v : V)
    (hv : v ∈ (e : Sym2 V)) (a : d.obj (op (.vert v))) :
    diagramOracle d ⟨e, ⟨v, hv⟩, a⟩ = d.map (incHom e v hv).op a := rfl
/-- Reconstruct a structured co-decomposition on `G` from `obj` and a dependent incidence oracle. -/
def diagramOfOracle (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) : StructuredCoDecomp G FintypeCat.{0} :=
  mkStructuredCoDecomp obj fun e v hv ↦ FintypeCat.homMk fun a ↦ O ⟨e, ⟨v, hv⟩, a⟩
@[simp] lemma diagramOfOracle_obj (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) (u : (BarycentricSubdivision G)ᵒᵖ) :
    (diagramOfOracle obj O).obj u = obj u := rfl
lemma diagramOfOracle_map_incHom_apply (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) (e : G.edgeSet) (v : V)
    (hv : v ∈ (e : Sym2 V)) (a : obj (op (.vert v))) :
    (diagramOfOracle obj O).map (incHom e v hv).op a = O ⟨e, ⟨v, hv⟩, a⟩ := rfl
@[simp] theorem diagramOfOracle_diagramOracle (d : StructuredCoDecomp G FintypeCat.{0}) :
    diagramOfOracle d.obj (diagramOracle d) = d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {u w} f ↦ FintypeCat.hom_ext _ _ fun x ↦ ?_
  rcases u with ⟨v₁ | e₁⟩ <;> rcases w with ⟨v₂ | e₂⟩
  · have h : v₂ = v₁ := f.unop.le; subst h
    rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]; simp; rfl
  · have hv : v₁ ∈ (e₂ : Sym2 V) := f.unop.le
    rw [Subsingleton.elim f (incHom e₂ v₁ hv).op]; simp; rfl
  · exact False.elim f.unop.le
  · have h : e₂ = e₁ := f.unop.le; subst h
    rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]; simp; rfl
@[simp] theorem diagramOracle_diagramOfOracle
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (O : ∀ q : DiagramQuery G obj, DiagramAns G obj q) :
    diagramOracle (diagramOfOracle obj O) = O := by funext ⟨e, ⟨v, hv⟩, a⟩; rfl
/-- Single-query primitive in `QueryComplexity.OracleAlg` evaluating `d(e_v)(a)` at unit cost. -/
abbrev queryIncMap (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) (a : obj (op (.vert v))) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) (obj (op (.edge e))) :=
  QueryComplexity.OracleAlg.singleQuery (Q := DiagramQuery G obj) (A := DiagramAns G obj)
    ⟨e, ⟨v, hv⟩, a⟩
end DiagramOracle

end Papers.arxiv_2605_24240
