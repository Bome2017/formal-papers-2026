module

/- Source paper attribution (adapted work):
Title: The Cayley graph of a quandle
Authors: David Dolžan, Bogdana Oliynyk
Source: arXiv:2604.17011 (v1), https://arxiv.org/abs/2604.17011
Copyright: Copyright (c) 2026 David Dolžan, Bogdana Oliynyk
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.Quandle.Subrack
public import PaperLib.Combinatorics.Digraph.Components

/-!
# Right-Action Quandles, Cayley Digraphs, and Basic Examples

This module establishes the right-action quandle conventions, the right Cayley digraph
`cayleyDigraph Q` of a quandle `Q`, graph-theoretic completeness, edgelessness, and
weak/strong component coincidence for symmetric digraphs, the evaluation and bridge formulas for
the paper's standard quandle families, and the trivial-quandle characterization of edgeless Cayley
digraphs from Sections 1–3 of `arXiv:2604.17011v1`.

## Main declarations

- `Papers.arxiv_2604_17011.rightAct`, `rightAct_self`, `rightAct_right_distrib`,
  `rightTranslation`, `rightTranslation_map_rightAct`, `isInvolutory_iff_rightAct`: right-action
  operation `x ▷ y = y ◃ x`, right translations as quandle automorphisms, and involutivity.
- `cayleyDigraph`, `cayleyDigraph_adj`, `cayleyDigraph_adj_self`,
  `diagDigraph_le_cayleyDigraph`, `cayleyDigraphIsoOfShelfEquiv`: the right Cayley digraph `Γ_Q`,
  self-loops at every vertex, and invariance under quandle isomorphism.
- `IsCompleteDirected`, `IsEdgeless`, `isSymmetric_toWCC_eq_iff_toSCC_eq`,
  `sccEquivWCCOfIsSymmetric`: directed completeness (with a unique loop at each vertex),
  edgelessness (loops only), and coincidence of weak and strong connected components on symmetric
  digraphs.
- `trivial_rightAct`, `conjOpposite_rightAct`, `conj_rightAct`, `conjClassesUnionSubquandle`,
  `conjOppositeClassesUnionSubquandle`, `core_rightAct`, `addCore_rightAct`,
  `addCore_rightAct_comm`, `addAlexander_rightAct`, `addAlexanderNegEquivAddCore`,
  `genAlexander_rightAct`, `genAlexanderEquivAddAlexander`, `dihedral_rightAct`: right-action
  formulas, conjugation-class union subquandles, and abelian Alexander coincidence.
- `isEdgeless_cayleyDigraph_iff_isTrivial`: `Γ_Q` is edgeless if and only if `Q` is trivial.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`):
- Section 1 (Definitions 1–2): `rightAct`, `rightTranslation`, `isInvolutory_iff_rightAct`,
  `cayleyDigraph`.
- Section 2 (Examples 2.1–2.6, Lemma 2.7, and directed-graph definitions):
  `trivial_rightAct`, `conjOpposite_rightAct`, `conj_rightAct`, `conjClassesUnionSubquandle`,
  `conjOppositeClassesUnionSubquandle`, `core_rightAct`, `addCore_rightAct`,
  `addAlexander_rightAct`, `addAlexanderNegEquivAddCore`, `genAlexander_rightAct`,
  `genAlexanderEquivAddAlexander`, `dihedral_rightAct`, `cayleyDigraph_adj_self`,
  `diagDigraph_le_cayleyDigraph`, `IsCompleteDirected`, `IsEdgeless`,
  `isSymmetric_toWCC_eq_iff_toSCC_eq`, `sccEquivWCCOfIsSymmetric`.
- Section 3 (Lemma 3.1): `isEdgeless_cayleyDigraph_iff_isTrivial`.
- Section 4 (Lemma 4.5): `rightTranslation`, `rightTranslation_bijective`,
  `rightTranslation_map_rightAct`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quandles

namespace Papers.arxiv_2604_17011

/-! ### Right-Action Quandle Convention and Right Translations -/

section RightAction

/-- Right-action binary operation `x ▷ y := y ◃ x` associated to a `Shelf` `S`. -/
def rightAct {S : Type*} [Shelf S] (x y : S) : S := y ◃ x

/-- Definitional unfolding of `rightAct`. -/
theorem rightAct_def {S : Type*} [Shelf S] :
    (rightAct : S → S → S) = fun x y ↦ y ◃ x := rfl

/-- Evaluation of `rightAct`. -/
@[simp, grind =] theorem rightAct_apply {S : Type*} [Shelf S] (x y : S) :
    rightAct x y = y ◃ x := rfl

/-- Left-associative right-action notation `x ▷ y := rightAct x y`. -/
scoped infixl:65 " ▷ " => Papers.arxiv_2604_17011.rightAct

open scoped Papers.arxiv_2604_17011

/-- Right self-distributivity: `(x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)`. -/
theorem rightAct_right_distrib {S : Type*} [Shelf S] (x y z : S) :
    (x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z) :=
  Shelf.self_distrib

/-- Idempotency of the right action on any quandle: `x ▷ x = x`. -/
theorem rightAct_self {Q : Type*} [Quandle Q] (x : Q) : x ▷ x = x :=
  Quandle.fix

/-- Right translation `R_b(x) = x ▷ b` as a bundled rack/quandle automorphism of `R`. -/
abbrev rightTranslation {R : Type*} [Rack R] (b : R) : R ≃◃ R := Rack.innerAut b

/-- Evaluation of `rightTranslation b` on `x : R`. -/
theorem rightTranslation_apply {R : Type*} [Rack R] (b x : R) :
    rightTranslation b x = x ▷ b := rfl

/-- Evaluation of `(rightTranslation b).symm` on `x : R`. -/
theorem rightTranslation_symm_apply {R : Type*} [Rack R] (b x : R) :
    (rightTranslation b).symm x = b ◃⁻¹ x := rfl

/-- Every right translation `R_b` on a rack is bijective. -/
theorem rightTranslation_bijective {R : Type*} [Rack R] (b : R) :
    Function.Bijective (rightTranslation b) :=
  (rightTranslation b).bijective

/-- Every right translation `R_b` preserves the right action `▷`, so `R_b` is a rack/quandle
automorphism. -/
theorem rightTranslation_map_rightAct {R : Type*} [Rack R] (b x y : R) :
    rightTranslation b (x ▷ y) = rightTranslation b x ▷ rightTranslation b y :=
  rightAct_right_distrib x y b

/-- A rack `R` is involutory (a kei) if and only if `(x ▷ y) ▷ y = x` for all `x, y : R`. -/
theorem isInvolutory_iff_rightAct {R : Type*} [Rack R] :
    Rack.IsInvolutory R ↔ ∀ x y : R, (x ▷ y) ▷ y = x := by
  rw [Rack.isInvolutory_iff]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Triviality of a shelf `S` expressed in right-action form: `x ▷ y = x` for all `x, y : S`. -/
theorem isTrivial_iff_rightAct {S : Type*} [Shelf S] :
    Shelf.IsTrivial S ↔ ∀ x y : S, x ▷ y = x := by
  rw [Shelf.isTrivial_iff]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

end RightAction

/-! ### Right Cayley Digraph of a Quandle -/

section CayleyDigraph

open scoped Papers.arxiv_2604_17011

/-- The (right) Cayley digraph `Γ_Q` of a shelf or quandle `Q`: vertices are elements of `Q`, and
there is a directed arc `x → y` if and only if `∃ z : Q, x ▷ z = y`. -/
def cayleyDigraph (Q : Type*) [Shelf Q] : Digraph Q where
  Adj x y := ∃ z : Q, x ▷ z = y

/-- Definitional unfolding of `cayleyDigraph`. -/
theorem cayleyDigraph_def (Q : Type*) [Shelf Q] :
    cayleyDigraph Q = ⟨fun x y ↦ ∃ z : Q, x ▷ z = y⟩ := rfl

/-- Adjacency characterization for `cayleyDigraph`. -/
@[simp, grind =] theorem cayleyDigraph_adj {Q : Type*} [Shelf Q] (x y : Q) :
    (cayleyDigraph Q).Adj x y ↔ ∃ z : Q, x ▷ z = y := .rfl

/-- Every right-action step `x → x ▷ y` is a directed arc of `cayleyDigraph Q`. -/
theorem cayleyDigraph_adj_of_act {Q : Type*} [Shelf Q] (x y : Q) :
    (cayleyDigraph Q).Adj x (x ▷ y) := ⟨y, rfl⟩

/-- In the Cayley digraph `Γ_Q` of any quandle `Q`, there is a loop at every vertex `x`. -/
theorem cayleyDigraph_adj_self {Q : Type*} [Quandle Q] (x : Q) :
    (cayleyDigraph Q).Adj x x := ⟨x, rightAct_self x⟩

/-- Every vertex in `cayleyDigraph Q` has a self-loop (`Digraph.diagDigraph Q ≤ cayleyDigraph Q`).
-/
theorem diagDigraph_le_cayleyDigraph {Q : Type*} [Quandle Q] :
    Digraph.diagDigraph Q ≤ cayleyDigraph Q := by
  intro x y hxy
  rw [Digraph.diagDigraph_adj] at hxy
  exact hxy ▸ cayleyDigraph_adj_self x

/-- Every shelf/quandle isomorphism `e : S₁ ≃◃ S₂` induces an isomorphism of right Cayley
digraphs `(cayleyDigraph S₁).Iso (cayleyDigraph S₂)`. -/
def cayleyDigraphIsoOfShelfEquiv {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    (cayleyDigraph S₁).Iso (cayleyDigraph S₂) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [cayleyDigraph_adj, rightAct_apply]
    change (∃ w : S₂, w ◃ e x = e y) ↔ ∃ z : S₁, z ◃ x = y
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      refine ⟨e.symm w, e.injective ?_⟩
      simpa only [e.map_act, e.apply_symm_apply] using hw
    · rintro ⟨z, hz⟩
      exact ⟨e z, by rw [← e.map_act, hz]⟩

/-- Forward evaluation of `cayleyDigraphIsoOfShelfEquiv e`. -/
@[simp] theorem cayleyDigraphIsoOfShelfEquiv_apply {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (e : S₁ ≃◃ S₂) (x : S₁) : cayleyDigraphIsoOfShelfEquiv e x = e x := rfl

/-- Inverse evaluation of `cayleyDigraphIsoOfShelfEquiv e`. -/
@[simp] theorem cayleyDigraphIsoOfShelfEquiv_symm_apply {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]
    (e : S₁ ≃◃ S₂) (y : S₂) : (cayleyDigraphIsoOfShelfEquiv e).symm y = e.symm y := rfl

end CayleyDigraph

/-! ### Complete, Edgeless, and Symmetric Directed Graphs -/

section GraphProperties

variable {V W : Type*}

/-- A directed graph `D` is complete (in the looped sense of the paper) if every pair of vertices
is joined by a directed arc (and in particular every vertex has a loop), i.e. `D = ⊤`. -/
def IsCompleteDirected (D : Digraph V) : Prop := D = ⊤

/-- Definitional unfolding of `IsCompleteDirected`. -/
theorem isCompleteDirected_def (D : Digraph V) : IsCompleteDirected D = (D = ⊤) := rfl

/-- Characterization of `IsCompleteDirected D` as `D = ⊤`. -/
@[simp, grind =] theorem isCompleteDirected_iff {D : Digraph V} :
    IsCompleteDirected D ↔ D = ⊤ := .rfl

/-- A digraph is complete iff every ordered pair `(u, v)` is adjacent. -/
theorem isCompleteDirected_iff_forall_adj {D : Digraph V} :
    IsCompleteDirected D ↔ ∀ u v : V, D.Adj u v := by
  rw [isCompleteDirected_iff]
  exact ⟨fun h u v ↦ h ▸ trivial, fun h ↦ by ext u v; simp [h u v]⟩

/-- A digraph is complete iff it is reflexively complete on `Set.univ`. -/
theorem isCompleteDirected_iff_isReflexiveCompleteOn_univ {D : Digraph V} :
    IsCompleteDirected D ↔ D.IsReflexiveCompleteOn Set.univ := by
  rw [isCompleteDirected_iff_forall_adj, Digraph.isReflexiveCompleteOn_iff]
  exact ⟨fun h u _ v _ ↦ h u v, fun h u v ↦ h trivial trivial⟩

/-- The complete digraph `⊤` is complete. -/
theorem isCompleteDirected_top : IsCompleteDirected (⊤ : Digraph V) := rfl

/-- An induced subdigraph `D.induce S` is complete iff `D.IsReflexiveCompleteOn S`. -/
theorem isCompleteDirected_induce_iff {D : Digraph V} {S : Set V} :
    IsCompleteDirected (D.induce S) ↔ D.IsReflexiveCompleteOn S := by
  rw [isCompleteDirected_iff_forall_adj, Digraph.isReflexiveCompleteOn_iff]
  exact ⟨fun h u hu v hv ↦ Digraph.induce_adj.mp (h ⟨u, hu⟩ ⟨v, hv⟩),
    fun h u v ↦ Digraph.induce_adj.mpr (h u.2 v.2)⟩

/-- Directed completeness is preserved and reflected by digraph isomorphisms. -/
theorem isCompleteDirected_congr {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsCompleteDirected D ↔ IsCompleteDirected E := by
  simp only [isCompleteDirected_iff_forall_adj]
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ φ.map_rel_iff.mp (h (φ u) (φ v))⟩
  obtain ⟨u, rfl⟩ := φ.surjective x
  obtain ⟨v, rfl⟩ := φ.surjective y
  exact φ.map_rel_iff.mpr (h u v)

/-- A directed graph `D` is edgeless (in the looped sense of the paper) if its arcs are precisely
the loops `(a, a)`, i.e. `D = Digraph.diagDigraph V`. -/
def IsEdgeless (D : Digraph V) : Prop := D = Digraph.diagDigraph V

/-- Definitional unfolding of `IsEdgeless`. -/
theorem isEdgeless_def (D : Digraph V) : IsEdgeless D = (D = Digraph.diagDigraph V) := rfl

/-- Characterization of `IsEdgeless D` as `D = Digraph.diagDigraph V`. -/
@[simp, grind =] theorem isEdgeless_iff {D : Digraph V} :
    IsEdgeless D ↔ D = Digraph.diagDigraph V := .rfl

/-- A digraph is edgeless iff `D.Adj u v ↔ u = v` for all `u, v : V`. -/
theorem isEdgeless_iff_forall_adj {D : Digraph V} :
    IsEdgeless D ↔ ∀ u v : V, D.Adj u v ↔ u = v := by
  rw [isEdgeless_iff]
  exact ⟨fun h u v ↦ by rw [h]; rfl, fun h ↦ by ext u v; exact h u v⟩

/-- `Digraph.diagDigraph V` is edgeless. -/
theorem isEdgeless_diagDigraph : IsEdgeless (Digraph.diagDigraph V) := rfl

/-- In any symmetric digraph `D`, two vertices lie in the same weakly connected component iff they
lie in the same strongly connected component. -/
theorem isSymmetric_toWCC_eq_iff_toSCC_eq {D : Digraph V} (hD : D.IsSymmetric) {u v : V} :
    D.toWCC u = D.toWCC v ↔ D.toSCC u = D.toSCC v := by
  refine ⟨fun hwcc ↦ ?_, Digraph.toWCC_eq_of_toSCC_eq⟩
  obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc
  clear hwcc
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    have hab : D.toSCC a = D.toSCC b := by
      rcases hadj.2 with hdir | hrev
      · exact Digraph.toSCC_eq_iff.mpr ⟨.single hdir, .single (hD hdir)⟩
      · exact Digraph.toSCC_eq_iff.mpr ⟨.single (hD hrev), .single hrev⟩
    exact hab.trans ih

/-- In any symmetric digraph `D`, the weakly and strongly connected component carriers of any
vertex `u` coincide. -/
theorem isSymmetric_carrier_toWCC_eq {D : Digraph V} (hD : D.IsSymmetric) (u : V) :
    (D.toWCC u).carrier = (D.toSCC u).carrier := by
  ext v
  simp only [Digraph.WCC.mem_carrier, Digraph.SCC.mem_carrier,
    isSymmetric_toWCC_eq_iff_toSCC_eq hD]

/-- Canonical carrier-preserving bijection between `D.SCC` and `D.WCC` for any symmetric digraph
`D`. -/
def sccEquivWCCOfIsSymmetric {D : Digraph V} (hD : D.IsSymmetric) : D.SCC ≃ D.WCC where
  toFun := Digraph.SCC.toWCC
  invFun W := W.lift D.toSCC fun _ _ p _ ↦
    (isSymmetric_toWCC_eq_iff_toSCC_eq hD).mp (SimpleGraph.ConnectedComponent.sound p.reachable)
  left_inv C := by
    obtain ⟨u, rfl⟩ := D.toSCC_surjective C
    rfl
  right_inv W := W.ind fun _ ↦ rfl

/-- Evaluation of `sccEquivWCCOfIsSymmetric` on `D.toSCC u`. -/
@[simp, grind =] theorem sccEquivWCCOfIsSymmetric_toSCC {D : Digraph V} (hD : D.IsSymmetric)
    (u : V) : sccEquivWCCOfIsSymmetric hD (D.toSCC u) = D.toWCC u := rfl

/-- Evaluation of `(sccEquivWCCOfIsSymmetric hD).symm` on `D.toWCC u`. -/
@[simp, grind =] theorem sccEquivWCCOfIsSymmetric_symm_toWCC {D : Digraph V} (hD : D.IsSymmetric)
    (u : V) : (sccEquivWCCOfIsSymmetric hD).symm (D.toWCC u) = D.toSCC u := rfl

end GraphProperties

/-! ### Right-Action Formulas, Subquandles, and Bridges for Standard Families -/

section Examples

open scoped Papers.arxiv_2604_17011

/-- In the trivial quandle `Shelf.Trivial X`, `x ▷ y = x`. -/
@[simp, grind =] theorem trivial_rightAct {X : Type*} (x y : Shelf.Trivial X) :
    x ▷ y = x := rfl

/-- In the opposite conjugation quandle `(Quandle.Conj G)ᵐᵒᵖ`, `op x ▷ op y = op (y⁻¹ * x * y)`.
-/
@[grind =] theorem conjOpposite_rightAct {G : Type*} [Group G] (x y : G) :
    (MulOpposite.op (x : Quandle.Conj G)) ▷ (MulOpposite.op (y : Quandle.Conj G)) =
      MulOpposite.op ((y⁻¹ * x * y : G) : Quandle.Conj G) := by
  simp only [rightAct_apply, Rack.op_act_op_eq, Quandle.conj_invAct_eq]

/-- In `Quandle.Conj G`, `x ▷ y = y * x * y⁻¹`. -/
@[simp, grind =] theorem conj_rightAct {G : Type*} [Group G] (x y : Quandle.Conj G) :
    x ▷ y = ((y : G) * (x : G) * (y : G)⁻¹ : G) := rfl

/-- Any union of conjugacy classes `S : Set (ConjClasses G)` forms a subquandle of
`Quandle.Conj G`. -/
def conjClassesUnionSubquandle {G : Type*} [Group G] (S : Set (ConjClasses G)) :
    Subquandle (Quandle.Conj G) where
  carrier := ⋃ C ∈ S, {x : Quandle.Conj G | (x : G) ∈ C.carrier}
  act_mem' {x y} _ hy := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨C, hCS, hyC⟩ := hy
    refine ⟨C, hCS, ?_⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hyC ⊢
    rw [← hyC, ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.mpr ⟨(x : G)⁻¹, ?_⟩
    change (x : G)⁻¹ * ((x : G) * (y : G) * (x : G)⁻¹) * (x : G)⁻¹⁻¹ = (y : G)
    simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  invAct_mem' {x y} _ hy := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨C, hCS, hyC⟩ := hy
    refine ⟨C, hCS, ?_⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hyC ⊢
    rw [← hyC, ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.mpr ⟨(x : G), ?_⟩
    change (x : G) * ((x : G)⁻¹ * (y : G) * (x : G)) * (x : G)⁻¹ = (y : G)
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

/-- Membership characterization for `conjClassesUnionSubquandle S`. -/
@[simp, grind =] theorem mem_conjClassesUnionSubquandle {G : Type*} [Group G]
    (S : Set (ConjClasses G)) {x : Quandle.Conj G} :
    x ∈ conjClassesUnionSubquandle S ↔ ConjClasses.mk (x : G) ∈ S := by
  change (x ∈ ⋃ C ∈ S, {y : Quandle.Conj G | (y : G) ∈ C.carrier}) ↔ ConjClasses.mk (x : G) ∈ S
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨ConjClasses.mk (x : G), h, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
  rintro ⟨C, hCS, hxC⟩
  rwa [ConjClasses.mem_carrier_iff_mk_eq.mp hxC]

/-- Any union of conjugacy classes `S : Set (ConjClasses G)` forms a subquandle of
`(Quandle.Conj G)ᵐᵒᵖ` (matching `x ▷ y = y⁻¹ * x * y`). -/
def conjOppositeClassesUnionSubquandle {G : Type*} [Group G] (S : Set (ConjClasses G)) :
    Subquandle (Quandle.Conj G)ᵐᵒᵖ where
  carrier := ⋃ C ∈ S, {x : (Quandle.Conj G)ᵐᵒᵖ | (MulOpposite.unop x : G) ∈ C.carrier}
  act_mem' {x y} _ hy := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨C, hCS, hyC⟩ := hy
    refine ⟨C, hCS, ?_⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hyC ⊢
    rw [← hyC, ConjClasses.mk_eq_mk_iff_isConj]
    change IsConj (MulOpposite.unop (x ◃ y) : G) (MulOpposite.unop y : G)
    rw [← MulOpposite.op_unop x, ← MulOpposite.op_unop y, Rack.op_act_op_eq,
      MulOpposite.unop_op]
    refine isConj_iff.mpr ⟨(MulOpposite.unop x : G), ?_⟩
    change (MulOpposite.unop x : G) *
        ((MulOpposite.unop x : G)⁻¹ * (MulOpposite.unop y : G) * (MulOpposite.unop x : G)) *
        (MulOpposite.unop x : G)⁻¹ = (MulOpposite.unop y : G)
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  invAct_mem' {x y} _ hy := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨C, hCS, hyC⟩ := hy
    refine ⟨C, hCS, ?_⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hyC ⊢
    rw [← hyC, ConjClasses.mk_eq_mk_iff_isConj]
    change IsConj (MulOpposite.unop (x ◃⁻¹ y) : G) (MulOpposite.unop y : G)
    rw [← MulOpposite.op_unop x, ← MulOpposite.op_unop y, Rack.op_invAct_op_eq,
      MulOpposite.unop_op]
    refine isConj_iff.mpr ⟨(MulOpposite.unop x : G)⁻¹, ?_⟩
    change (MulOpposite.unop x : G)⁻¹ *
        ((MulOpposite.unop x : G) * (MulOpposite.unop y : G) * (MulOpposite.unop x : G)⁻¹) *
        (MulOpposite.unop x : G)⁻¹⁻¹ = (MulOpposite.unop y : G)
    simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- Membership characterization for `conjOppositeClassesUnionSubquandle S`. -/
@[simp, grind =] theorem mem_conjOppositeClassesUnionSubquandle {G : Type*} [Group G]
    (S : Set (ConjClasses G)) {x : (Quandle.Conj G)ᵐᵒᵖ} :
    x ∈ conjOppositeClassesUnionSubquandle S ↔ ConjClasses.mk (MulOpposite.unop x : G) ∈ S := by
  change (x ∈ ⋃ C ∈ S, {y : (Quandle.Conj G)ᵐᵒᵖ | (MulOpposite.unop y : G) ∈ C.carrier}) ↔
    ConjClasses.mk (MulOpposite.unop x : G) ∈ S
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨ConjClasses.mk _, h, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
  rintro ⟨C, hCS, hxC⟩
  rwa [ConjClasses.mem_carrier_iff_mk_eq.mp hxC]

/-- In the core quandle `Quandle.Core G`, `x ▷ y = y * x⁻¹ * y`. -/
@[simp, grind =] theorem core_rightAct {G : Type*} [Group G] (x y : Quandle.Core G) :
    x ▷ y = Quandle.Core.ofVal (y.val * x.val⁻¹ * y.val) := rfl

/-- In the additive core quandle `Quandle.AddCore A`, `x ▷ y = y - x + y`. -/
@[simp, grind =] theorem addCore_rightAct {A : Type*} [AddGroup A] (x y : Quandle.AddCore A) :
    x ▷ y = Quandle.AddCore.ofVal (y.val - x.val + y.val) := rfl

/-- Over an abelian group `A`, the Takasaki quandle `Quandle.AddCore A` satisfies
`x ▷ y = 2 • y - x`. -/
theorem addCore_rightAct_comm {A : Type*} [AddCommGroup A] (x y : Quandle.AddCore A) :
    x ▷ y = Quandle.AddCore.ofVal (2 • y.val - x.val) :=
  Quandle.AddCore.act_eq_two_nsmul_sub y x

/-- In the additive Alexander quandle `Quandle.AddAlexander G t`, `x ▷ y = t x + (y - t y)`. -/
@[grind =] theorem addAlexander_rightAct {G : Type*} [AddCommGroup G] (t : AddAut G)
    (x y : Quandle.AddAlexander G t) :
    x ▷ y = Quandle.AddAlexander.ofVal (t x.val + (y.val - t y.val)) := by
  simp only [rightAct_apply, Quandle.AddAlexander.act_eq, add_sub_assoc]

/-- Specializing `Quandle.AddAlexander G t` at the negation automorphism `t(x) = -x` recovers
the Takasaki quandle `Quandle.AddCore G`. -/
def addAlexanderNegEquivAddCore (G : Type*) [AddCommGroup G] :
    Quandle.AddAlexander G (AddEquiv.neg G) ≃◃ Quandle.AddCore G where
  toFun x := Quandle.AddCore.ofVal x.val
  invFun y := Quandle.AddAlexander.ofVal y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := Quandle.AddCore.ext <| by
    simp only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, AddEquiv.neg_apply,
      Quandle.AddCore.act_eq, Quandle.AddCore.val_ofVal]
    abel

/-- Evaluation of `addAlexanderNegEquivAddCore G`. -/
@[simp, grind =] theorem addAlexanderNegEquivAddCore_apply {G : Type*} [AddCommGroup G]
    (x : Quandle.AddAlexander G (AddEquiv.neg G)) :
    addAlexanderNegEquivAddCore G x = Quandle.AddCore.ofVal x.val := rfl

/-- Evaluation of `(addAlexanderNegEquivAddCore G).symm`. -/
@[simp, grind =] theorem addAlexanderNegEquivAddCore_symm_apply {G : Type*} [AddCommGroup G]
    (y : Quandle.AddCore G) :
    (addAlexanderNegEquivAddCore G).symm y = Quandle.AddAlexander.ofVal y.val := rfl

/-- In the generalized Alexander quandle `Quandle.GenAlexander G φ`,
`x ▷ y = φ (x * y⁻¹) * y`. -/
@[simp, grind =] theorem genAlexander_rightAct {G : Type*} [Group G] (φ : MulAut G)
    (x y : Quandle.GenAlexander G φ) :
    x ▷ y = Quandle.GenAlexander.ofVal (φ (x.val * y.val⁻¹) * y.val) := rfl

/-- Over an abelian group `G`, the generalized Alexander quandle `Quandle.GenAlexander G φ`
coincides with the additive Alexander quandle `Quandle.AddAlexander (Additive G) φ.toAdditive`. -/
def genAlexanderEquivAddAlexander (G : Type*) [CommGroup G] (φ : MulAut G) :
    Quandle.GenAlexander G φ ≃◃ Quandle.AddAlexander (Additive G) φ.toAdditive where
  toFun x := Quandle.AddAlexander.ofVal (Additive.ofMul x.val)
  invFun y := Quandle.GenAlexander.ofVal (Additive.toMul y.val)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := Quandle.AddAlexander.ext <| by
    change Additive.ofMul (φ (y.val * x.val⁻¹) * x.val) =
      Additive.ofMul (φ y.val) + Additive.ofMul x.val - Additive.ofMul (φ x.val)
    rw [ofMul_mul, map_mul, map_inv, ofMul_mul, ofMul_inv]
    abel

/-- Evaluation of `genAlexanderEquivAddAlexander G φ`. -/
@[simp, grind =] theorem genAlexanderEquivAddAlexander_apply {G : Type*} [CommGroup G]
    (φ : MulAut G) (x : Quandle.GenAlexander G φ) :
    genAlexanderEquivAddAlexander G φ x =
      Quandle.AddAlexander.ofVal (Additive.ofMul x.val) := rfl

/-- Evaluation of `(genAlexanderEquivAddAlexander G φ).symm`. -/
@[simp, grind =] theorem genAlexanderEquivAddAlexander_symm_apply {G : Type*} [CommGroup G]
    (φ : MulAut G) (y : Quandle.AddAlexander (Additive G) φ.toAdditive) :
    (genAlexanderEquivAddAlexander G φ).symm y =
      Quandle.GenAlexander.ofVal (Additive.toMul y.val) := rfl

/-- In the dihedral quandle `Quandle.Dihedral n`, `a ▷ b = 2 * b - a` in `ZMod n`. -/
@[grind =] theorem dihedral_rightAct {n : ℕ} (a b : Quandle.Dihedral n) :
    a ▷ b = Quandle.Dihedral.ofZMod (2 * Quandle.Dihedral.toZMod b - Quandle.Dihedral.toZMod a) :=
  rfl

end Examples

/-! ### Lemma 3.1: Edgeless Cayley Graphs and Trivial Quandles -/

section Lemma31

open scoped Papers.arxiv_2604_17011

/-- For any quandle `Q`, the Cayley digraph `cayleyDigraph Q` is edgeless if and only if `Q` is a
trivial quandle. -/
theorem isEdgeless_cayleyDigraph_iff_isTrivial {Q : Type*} [Quandle Q] :
    IsEdgeless (cayleyDigraph Q) ↔ Shelf.IsTrivial Q := by
  rw [isEdgeless_iff_forall_adj, isTrivial_iff_rightAct]
  refine ⟨fun h x y ↦ ((h x (x ▷ y)).mp (cayleyDigraph_adj_of_act x y)).symm, fun h u v ↦ ?_⟩
  simp only [cayleyDigraph_adj, h u]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun huv ↦ ⟨u, huv⟩⟩

/-- `cayleyDigraph Q = Digraph.diagDigraph Q` if and only if `Q` is a trivial quandle. -/
theorem cayleyDigraph_eq_diagDigraph_iff_isTrivial {Q : Type*} [Quandle Q] :
    cayleyDigraph Q = Digraph.diagDigraph Q ↔ Shelf.IsTrivial Q :=
  isEdgeless_cayleyDigraph_iff_isTrivial

end Lemma31

end Papers.arxiv_2604_17011
