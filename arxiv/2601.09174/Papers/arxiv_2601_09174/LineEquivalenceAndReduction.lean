module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Papers.arxiv_2601_09174.HypergraphRepresentations

/-!
# Line-Equivalence and Degree-One Vertex Reduction of Hypergraphs

This module formalizes line-equivalence, its intersection-cardinality characterization, reduced
hypergraphs, and the finite reduction theorem from Section 3 of Kauê Cardoso, "Line Multigraphs
of General Hypergraphs" (`arXiv:2601.09174v2`, `Line_Arxiv.tex`,
lines 349–366), inside `namespace Papers.arxiv_2601_09174` under standard Lean axioms.

## Main declarations

- `LineEquivalent`, `lineEquivalent_def`, `lineEquivalent_iff`, `lineEquivalent_refl`,
  `lineEquivalent_symm`, `lineEquivalent_trans`, `equivalence_lineEquivalent`,
  `setoidLineEquivalent`: line-equivalence of hypergraphs via multigraph isomorphism of their line
  multigraphs.
- `lineEquivalent_iff_exists_equiv_ncard`: for hypergraphs with finite hyperedges, line-equivalence
  holds if and only if there is a hyperedge bijection preserving pairwise intersection
  cardinalities `(e ∩ f).ncard` for all distinct `e ≠ f`.
- `removeVertex_lineEquivalent`, `uniformize_lineEquivalent`, `uniformizeTo_lineEquivalent`,
  `padSingleEdge_lineEquivalent`: line-equivalence invariance under degree-one vertex removal,
  canonical uniformization, target-rank `k`-uniformization, and single-edge padding.
- `lineEquiv_diag_counterexample`: concrete witness on `P₃` and a single-edge padding showing why
  the off-diagonal condition `e ≠ f` is necessary in `lineEquivalent_iff_exists_equiv_ncard`.
- `IsReducedHypergraph`, `isReducedHypergraph_def`, `isReducedHypergraph_iff`,
  `exists_reduced_lineEquivalent`: reduced hypergraphs, existence of a
  simple line-equivalent reduced hypergraph of no greater order, and
  the concrete witness `exampleFigureOne_reduced_witness`.

## Formalization Notes

In `Line_Arxiv.tex` (, line 350), line-equivalence is phrased as
`|e ∩ f| = |φ(e) ∩ φ(f)|` for all `e, f ∈ E(H₁)` without excluding `e = f`, and claimed
equivalent to `L(H₁) ≅ L(H₂)`. When `e = f`, the diagonal identity forces `|e| = |φ(e)|`, which
fails under degree-one padding (`lineEquiv_diag_counterexample`). The exact characterization of
`L(H₁) ≅ L(H₂)` (`lineEquivalent_iff_exists_equiv_ncard`) requires `e ≠ f`.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Hypergraph Sym2

/-! ### 1. Line-Equivalence Relation and Setoid -/

section LineEquivalence

variable {U W X V : Type*}

/-- Two hypergraphs `H₁` and `H₂` are *line-equivalent* if their line multigraphs are isomorphic. -/
def LineEquivalent (H₁ : Hypergraph U) (H₂ : Hypergraph W) : Prop :=
  Nonempty ((lineMultigraph H₁).Iso (lineMultigraph H₂))

/-- Definitional unfolding of `LineEquivalent`. -/
lemma lineEquivalent_def (H₁ : Hypergraph U) (H₂ : Hypergraph W) :
    LineEquivalent H₁ H₂ ↔ Nonempty ((lineMultigraph H₁).Iso (lineMultigraph H₂)) := Iff.rfl

/-- Characterization of `LineEquivalent` as existence of a multigraph isomorphism between line
multigraphs. -/
theorem lineEquivalent_iff (H₁ : Hypergraph U) (H₂ : Hypergraph W) :
    LineEquivalent H₁ H₂ ↔ Nonempty ((lineMultigraph H₁).Iso (lineMultigraph H₂)) := Iff.rfl

/-- Every hypergraph is line-equivalent to itself. -/
theorem lineEquivalent_refl (H : Hypergraph U) : LineEquivalent H H :=
  ⟨Graph.Iso.refl (lineMultigraph H)⟩

/-- Line-equivalence is symmetric across arbitrary vertex types. -/
theorem lineEquivalent_symm {H₁ : Hypergraph U} {H₂ : Hypergraph W}
    (h : LineEquivalent H₁ H₂) : LineEquivalent H₂ H₁ := by
  obtain ⟨Φ⟩ := h
  exact ⟨Φ.symm⟩

/-- Line-equivalence is transitive across arbitrary vertex types. -/
theorem lineEquivalent_trans {H₁ : Hypergraph U} {H₂ : Hypergraph W} {H₃ : Hypergraph X}
    (h₁ : LineEquivalent H₁ H₂) (h₂ : LineEquivalent H₂ H₃) : LineEquivalent H₁ H₃ := by
  obtain ⟨Φ⟩ := h₁
  obtain ⟨Ψ⟩ := h₂
  exact ⟨Φ.trans Ψ⟩

/-- Line-equivalence is an equivalence relation on `Hypergraph V`. -/
theorem equivalence_lineEquivalent (V : Type*) : Equivalence (@LineEquivalent V V) :=
  ⟨lineEquivalent_refl, @lineEquivalent_symm V V, @lineEquivalent_trans V V V⟩

/-- The `Setoid` on `Hypergraph V` induced by `LineEquivalent`. -/
def setoidLineEquivalent (V : Type*) : Setoid (Hypergraph V) where
  r := LineEquivalent
  iseqv := equivalence_lineEquivalent V

/-- Definitional unfolding of the equivalence relation of `setoidLineEquivalent`. -/
lemma setoidLineEquivalent_r (V : Type*) (H₁ H₂ : Hypergraph V) :
    (setoidLineEquivalent V).r H₁ H₂ ↔ LineEquivalent H₁ H₂ := Iff.rfl

end LineEquivalence

/-! ### 2. Intersection-Cardinality Characterization -/

section IntersectionCharacterization

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro q₁ q₂ h
  induction q₁ using Sym2.ind with | _ a b =>
  induction q₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private lemma out_ne_of_not_isDiag {α : Type*} {q : Sym2 α} (hq : ¬ q.IsDiag) :
    q.out.1 ≠ q.out.2 := by
  intro heq; apply hq
  rw [← Quot.out_eq q]; change (s(q.out.1, q.out.2)).IsDiag
  rw [heq]; exact Sym2.diag_isDiag _

private lemma inter_coe_eq_of_sym2_eq {V : Type*} {H : Hypergraph V} {a b c d : E(H)}
    (heq : s(a, b) = s(c, d)) : (a : Set V) ∩ (b : Set V) = (c : Set V) ∩ (d : Set V) := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Set.inter_comm _ _

private noncomputable def lineEdgeToPair {V : Type*} (H : Hypergraph V)
    (p : Graph.edgeSet (lineMultigraph H)) : Sym2 E(H) :=
  let hex := (mem_lineMultigraph_edgeSet_iff H p.1).mp p.2
  let h1 := Classical.choose_spec hex
  s(⟨Classical.choose hex, h1.1⟩, ⟨Classical.choose h1.2, (Classical.choose_spec h1.2).1⟩)

private lemma lineEdgeToPair_map {V : Type*} (H : Hypergraph V)
    (p : Graph.edgeSet (lineMultigraph H)) : (lineEdgeToPair H p).map Subtype.val = p.1.1 := by
  have h1 := Classical.choose_spec ((mem_lineMultigraph_edgeSet_iff H p.1).mp p.2)
  change s(Classical.choose ((mem_lineMultigraph_edgeSet_iff H p.1).mp p.2),
    Classical.choose h1.2) = p.1.1
  exact (Classical.choose_spec h1.2).2.2.2.symm

private lemma lineEdgeToPair_not_isDiag {V : Type*} (H : Hypergraph V)
    (p : Graph.edgeSet (lineMultigraph H)) : ¬ (lineEdgeToPair H p).IsDiag := by
  intro hd
  have h1 := Classical.choose_spec ((mem_lineMultigraph_edgeSet_iff H p.1).mp p.2)
  rw [lineEdgeToPair, Sym2.mk_isDiag_iff] at hd
  exact (Classical.choose_spec h1.2).2.1 (congrArg Subtype.val hd)

private lemma lineEdgeToPair_mem_inter {V : Type*} (H : Hypergraph V)
    (p : Graph.edgeSet (lineMultigraph H)) :
    p.1.2 ∈ ((lineEdgeToPair H p).out.1 : Set V) ∩ ((lineEdgeToPair H p).out.2 : Set V) := by
  have h1 := Classical.choose_spec ((mem_lineMultigraph_edgeSet_iff H p.1).mp p.2)
  have h2 := Classical.choose_spec h1.2
  let a : E(H) := ⟨Classical.choose ((mem_lineMultigraph_edgeSet_iff H p.1).mp p.2), h1.1⟩
  let b : E(H) := ⟨Classical.choose h1.2, h2.1⟩
  have hinter : (a : Set V) ∩ (b : Set V) =
      ((lineEdgeToPair H p).out.1 : Set V) ∩ ((lineEdgeToPair H p).out.2 : Set V) :=
    inter_coe_eq_of_sym2_eq (Quot.out_eq (lineEdgeToPair H p)).symm
  exact hinter ▸ h2.2.2.1

private lemma sigma_pair_ext {V : Type*} {H : Hypergraph V}
    {x y : Σ q : {q : Sym2 E(H) // ¬ q.IsDiag}, ↥((q.1.out.1 : Set V) ∩ (q.1.out.2 : Set V))}
    (hq : x.1.1 = y.1.1) (hv : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨⟨qx, _⟩, ⟨vx, _⟩⟩; rcases y with ⟨⟨qy, _⟩, ⟨vy, _⟩⟩
  dsimp only at hq hv; subst hq hv; rfl

private noncomputable def lineEdgeSigmaEquiv {V : Type*} (H : Hypergraph V) :
    Graph.edgeSet (lineMultigraph H) ≃
      Σ q : {q : Sym2 E(H) // ¬ q.IsDiag}, ↥((q.1.out.1 : Set V) ∩ (q.1.out.2 : Set V)) where
  toFun p :=
    ⟨⟨lineEdgeToPair H p, lineEdgeToPair_not_isDiag H p⟩, ⟨p.1.2, lineEdgeToPair_mem_inter H p⟩⟩
  invFun s :=
    let q := s.1.1; let a := q.out.1; let b := q.out.2
    ⟨(q.map Subtype.val, s.2.1),
      (mem_lineMultigraph_edgeSet_iff H _).mpr ⟨a.1, a.2, b.1, b.2,
        Subtype.coe_ne_coe.mpr (out_ne_of_not_isDiag s.1.2), s.2.2, by
        change q.map Subtype.val = s(a.1, b.1); rw [← Quot.out_eq q, Sym2.map_mk]⟩⟩
  left_inv p := Subtype.ext (Prod.ext (lineEdgeToPair_map H p) rfl)
  right_inv s := sigma_pair_ext
    (sym2_map_injective Subtype.coe_injective (lineEdgeToPair_map H _)) rfl

private lemma lineMultigraph_isLink_iff_sigma {V : Type*} (H : Hypergraph V)
    (p : Graph.edgeSet (lineMultigraph H)) (x y : E(H)) :
    (lineMultigraph H).IsLink p.1 x.1 y.1 ↔ x ≠ y ∧ (lineEdgeSigmaEquiv H p).1.1 = s(x, y) := by
  rw [lineMultigraph_isLink_iff]
  constructor
  · rintro ⟨-, -, hne, -, hp1⟩
    refine ⟨Subtype.coe_ne_coe.mp hne, sym2_map_injective Subtype.coe_injective ?_⟩
    change (lineEdgeToPair H p).map Subtype.val = (s(x, y)).map Subtype.val
    rw [lineEdgeToPair_map, Sym2.map_mk, hp1]
  · rintro ⟨hne, hq⟩
    have hq' : lineEdgeToPair H p = s(x, y) := hq
    have hp1 : p.1.1 = s(x.1, y.1) := by rw [← lineEdgeToPair_map H p, hq', Sym2.map_mk]
    have hinter : ((lineEdgeToPair H p).out.1 : Set V) ∩ ((lineEdgeToPair H p).out.2 : Set V) =
        x.1 ∩ y.1 := inter_coe_eq_of_sym2_eq ((Quot.out_eq _).trans hq')
    exact ⟨x.2, y.2, Subtype.coe_ne_coe.mpr hne, hinter ▸ lineEdgeToPair_mem_inter H p, hp1⟩

private noncomputable def lineMultigraphIsoOfEquiv {U W : Type*} {H₁ : Hypergraph U}
    {H₂ : Hypergraph W} (hE₁ : ∀ e ∈ E(H₁), e.Finite) (hE₂ : ∀ f ∈ E(H₂), f.Finite)
    (φ : E(H₁) ≃ E(H₂))
    (hinter : ∀ e f : E(H₁), e ≠ f →
      ((e : Set U) ∩ (f : Set U)).ncard = ((φ e : Set W) ∩ (φ f : Set W)).ncard) :
    (lineMultigraph H₁).Iso (lineMultigraph H₂) := by
  let sym2Equiv : {q : Sym2 E(H₁) // ¬ q.IsDiag} ≃ {q' : Sym2 E(H₂) // ¬ q'.IsDiag} :=
    { toFun := fun q ↦ ⟨q.1.map φ, (Sym2.isDiag_map φ.injective).not.mpr q.2⟩
      invFun := fun q' ↦ ⟨q'.1.map φ.symm, (Sym2.isDiag_map φ.symm.injective).not.mpr q'.2⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (by
        induction q using Sym2.ind with | _ a b => simp)
      right_inv := fun ⟨q', _⟩ ↦ Subtype.ext (by
        induction q' using Sym2.ind with | _ c d => simp) }
  let fiberEquiv : ∀ q : {q : Sym2 E(H₁) // ¬ q.IsDiag},
      ↥((q.1.out.1 : Set U) ∩ (q.1.out.2 : Set U)) ≃
        ↥(((sym2Equiv q).1.out.1 : Set W) ∩ ((sym2Equiv q).1.out.2 : Set W)) := fun q ↦
    let a := q.1.out.1
    let b := q.1.out.2
    let c := (sym2Equiv q).1.out.1
    let d := (sym2Equiv q).1.out.2
    have hab : a ≠ b := out_ne_of_not_isDiag q.2
    have hsym_eq : s(c, d) = s(φ a, φ b) := by
      calc s(c, d) = (sym2Equiv q).1 := Quot.out_eq _
        _ = q.1.map φ := rfl
        _ = (s(a, b)).map φ := congrArg (Sym2.map φ) (Quot.out_eq q.1).symm
        _ = s(φ a, φ b) := Sym2.map_mk _ _ _
    have hcd_eq : (c : Set W) ∩ (d : Set W) = (φ a : Set W) ∩ (φ b : Set W) :=
      inter_coe_eq_of_sym2_eq hsym_eq
    have hs : ((a : Set U) ∩ (b : Set U)).Finite := (hE₁ a.1 a.2).inter_of_left _
    have ht : ((c : Set W) ∩ (d : Set W)).Finite := (hE₂ c.1 c.2).inter_of_left _
    have hcard : ((a : Set U) ∩ (b : Set U)).ncard = ((c : Set W) ∩ (d : Set W)).ncard := by
      rw [hcd_eq]
      exact hinter a b hab
    let _ : Finite ↥((a : Set U) ∩ (b : Set U)) := hs.to_subtype
    let _ : Finite ↥((c : Set W) ∩ (d : Set W)) := ht.to_subtype
    (Finite.equivFin _).trans
      ((finCongr (by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard])).trans
        (Finite.equivFin _).symm)
  let edgeEquiv : Graph.edgeSet (lineMultigraph H₁) ≃ Graph.edgeSet (lineMultigraph H₂) :=
    (lineEdgeSigmaEquiv H₁).trans ((Equiv.sigmaCongr sym2Equiv fiberEquiv).trans
      (lineEdgeSigmaEquiv H₂).symm)
  let vertEquiv : Graph.vertexSet (lineMultigraph H₁) ≃ Graph.vertexSet (lineMultigraph H₂) :=
    (lineMultigraphVertexEquiv H₁).trans (φ.trans (lineMultigraphVertexEquiv H₂).symm)
  refine ⟨vertEquiv, edgeEquiv, fun p x y ↦ ?_⟩
  let x' : E(H₁) := lineMultigraphVertexEquiv H₁ x
  let y' : E(H₁) := lineMultigraphVertexEquiv H₁ y
  have hx' : x'.1 = x.1 := coe_lineMultigraphVertexEquiv H₁ x
  have hy' : y'.1 = y.1 := coe_lineMultigraphVertexEquiv H₁ y
  have hvx : (vertEquiv x).1 = (φ x').1 := by
    simp [vertEquiv, x', coe_lineMultigraphVertexEquiv_symm]
  have hvy : (vertEquiv y).1 = (φ y').1 := by
    simp [vertEquiv, y', coe_lineMultigraphVertexEquiv_symm]
  rw [hvx, hvy, ← hx', ← hy',
    lineMultigraph_isLink_iff_sigma H₂ (edgeEquiv p) (φ x') (φ y'),
    lineMultigraph_isLink_iff_sigma H₁ p x' y']
  have heq_pair : (lineEdgeSigmaEquiv H₂ (edgeEquiv p)).1.1 =
      (lineEdgeSigmaEquiv H₁ p).1.1.map φ := by
    dsimp only [edgeEquiv, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [heq_pair, ← Sym2.map_mk φ, (sym2_map_injective φ.injective).eq_iff, φ.injective.ne_iff]

/-- Two hypergraphs with finite hyperedges are line-equivalent if and only if there exists a
bijection between their hyperedge sets preserving pairwise intersection cardinalities
`(e ∩ f).ncard` for all distinct hyperedges `e ≠ f`. -/
theorem lineEquivalent_iff_exists_equiv_ncard {U W : Type*} {H₁ : Hypergraph U}
    {H₂ : Hypergraph W} (hE₁ : ∀ e ∈ E(H₁), e.Finite) (hE₂ : ∀ f ∈ E(H₂), f.Finite) :
    LineEquivalent H₁ H₂ ↔
      ∃ φ : E(H₁) ≃ E(H₂),
        ∀ e f : E(H₁), e ≠ f →
          ((e : Set U) ∩ (f : Set U)).ncard = ((φ e : Set W) ∩ (φ f : Set W)).ncard := by
  constructor
  · rintro ⟨Φ⟩
    let φ : E(H₁) ≃ E(H₂) := Φ.vertexEquiv
    refine ⟨φ, fun e f hne ↦ ?_⟩
    have hne_coe : (e : Set U) ≠ (f : Set U) := Subtype.coe_ne_coe.mpr hne
    have hne_phi : ((φ e : Set W) ≠ (φ f : Set W)) :=
      Subtype.coe_ne_coe.mpr (φ.injective.ne hne)
    rw [← lineMultigraph_edgeMultiplicity_eq H₁ e.2 f.2 hne_coe,
      ← lineMultigraph_edgeMultiplicity_eq H₂ (φ e).2 (φ f).2 hne_phi]
    exact (isoGraph_edgeMultiplicity_eq Φ e f).symm
  · rintro ⟨φ, hinter⟩
    exact ⟨lineMultigraphIsoOfEquiv hE₁ hE₂ φ hinter⟩

end IntersectionCharacterization

/-! ### 3. Invariance Under Reduction, Uniformization, and Padding -/

section Invariance

variable {V : Type*}

/-- Removing a degree-one vertex `v ∈ e` from a simple hypergraph yields a line-equivalent
hypergraph. -/
theorem removeVertex_lineEquivalent {H : Hypergraph V} (hsimp : IsSimpleHypergraph H)
    {e : Set V} {v : V} (he : e ∈ E(H)) (hv : v ∈ e) (hdeg : H.degree v = 1) :
    LineEquivalent H (removeVertex H v) :=
  ⟨lineMultigraphRemoveVertexIso hsimp he hv hdeg⟩

/-- Canonical uniformization preserves line-equivalence. -/
theorem uniformize_lineEquivalent (H : Hypergraph V) : LineEquivalent H (uniformize H) :=
  ⟨(lineMultigraphUniformizeIso H).symm⟩

/-- Target-rank `k`-uniformization preserves line-equivalence. -/
theorem uniformizeTo_lineEquivalent (H : Hypergraph V) (k : ℕ) :
    LineEquivalent H (uniformizeTo H k) :=
  ⟨(lineMultigraphUniformizeToIso H k).symm⟩

/-- Padding a single hyperedge with `p` fresh degree-one vertices preserves line-equivalence. -/
theorem padSingleEdge_lineEquivalent (H : Hypergraph V) (e : Set V) (p : ℕ) :
    LineEquivalent H (padSingleEdge H e p) :=
  ⟨(lineMultigraphPadSingleEdgeIso H e p).symm⟩

/-- Counterexample showing that the off-diagonal condition `e ≠ f` is necessary in
`lineEquivalent_iff_exists_equiv_ncard`: `P₃` and `padSingleEdge P₃ {0, 1} 1` are simple,
connected, and line-equivalent, yet admit no hyperedge bijection preserving
`((e : Set _) ∩ (f : Set _)).ncard` on the diagonal `e = f`. -/
theorem lineEquiv_diag_counterexample :
    let H₁ := (SimpleGraph.pathGraph 3).toHypergraph
    let H₂ := padSingleEdge H₁ ({0, 1} : Set (Fin 3)) 1
    IsSimpleHypergraph H₁ ∧ H₁.IsConnected ∧
      IsSimpleHypergraph H₂ ∧ H₂.IsConnected ∧
      LineEquivalent H₁ H₂ ∧
      ¬ ∃ φ : E(H₁) ≃ E(H₂), ∀ e f : E(H₁),
        ((e : Set (Fin 3)) ∩ (f : Set (Fin 3))).ncard =
          ((φ e : Set (Fin 3 ⊕ ℕ)) ∩ (φ f : Set (Fin 3 ⊕ ℕ))).ncard := by
  dsimp only
  let H₁ := (SimpleGraph.pathGraph 3).toHypergraph
  let H₂ := padSingleEdge H₁ ({0, 1} : Set (Fin 3)) 1
  have hu2 : H₁.IsUniform 2 := (SimpleGraph.pathGraph 3).toHypergraph_isUniform
  have hsimp₁ : IsSimpleHypergraph H₁ := (isSimpleHypergraph_def H₁).mpr
    ⟨hu2.hasNonemptyEdges (by omega),
      fun e he ↦ ⟨hu2.finite_of_mem he, (hu2.ncard_eq he).symm ▸ le_refl 2⟩,
      fun e₁ he₁ e₂ he₂ hsub ↦ Set.eq_of_subset_of_ncard_le hsub
        (by rw [hu2.ncard_eq he₁, hu2.ncard_eq he₂]) (hu2.finite_of_mem he₂)⟩
  have he01 : ({0, 1} : Set (Fin 3)) ∈ E(H₁) :=
    SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  have he12 : ({1, 2} : Set (Fin 3)) ∈ E(H₁) :=
    SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  have h01_ne_12 : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
    have := Set.ext_iff.mp h 0
    simp at this
  have hconn₁ : H₁.IsConnected := by
    refine (Hypergraph.isConnected_def H₁).mpr ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have h01 : H₁.VertReachable 0 1 :=
      Hypergraph.VertReachable.of_mem_edgeSet he01 (by simp) (by simp)
    have h12 : H₁.VertReachable 1 2 :=
      Hypergraph.VertReachable.of_mem_edgeSet he12 (by simp) (by simp)
    have h0 : ∀ x : Fin 3, H₁.VertReachable 0 x := fun x ↦ by
      fin_cases x
      · exact Hypergraph.VertReachable.refl (Set.mem_univ 0)
      · exact h01
      · exact h01.trans h12
    exact (h0 u).symm.trans (h0 v)
  have hsimp₂ : IsSimpleHypergraph H₂ := padSingleEdge_isSimpleHypergraph hsimp₁ _ 1
  have hconn₂ : H₂.IsConnected :=
    padSingleEdge_isConnected hconn₁ hsimp₁.hasNonemptyEdges he01 1
  refine ⟨hsimp₁, hconn₁, hsimp₂, hconn₂, padSingleEdge_lineEquivalent H₁ _ 1, ?_⟩
  rintro ⟨φ, hφ⟩
  let Ψ := (lineMultigraphPadSingleEdgeIso H₁ ({0, 1} : Set (Fin 3)) 1).symm
  let e₁ : Graph.vertexSet (lineMultigraph H₁) :=
    ⟨{0, 1}, by rw [lineMultigraph_vertexSet]; exact he01⟩
  let e₂ : Graph.vertexSet (lineMultigraph H₁) :=
    ⟨{1, 2}, by rw [lineMultigraph_vertexSet]; exact he12⟩
  let f₁ : Graph.vertexSet (lineMultigraph H₂) := Ψ.vertexEquiv e₁
  let f₂ : Graph.vertexSet (lineMultigraph H₂) := Ψ.vertexEquiv e₂
  have hf₁E : f₁.1 ∈ E(H₂) := (lineMultigraph_vertexSet H₂) ▸ f₁.2
  have hf₂E : f₂.1 ∈ E(H₂) := (lineMultigraph_vertexSet H₂) ▸ f₂.2
  have hf_ne : f₁.1 ≠ f₂.1 :=
    Subtype.coe_ne_coe.mpr (Ψ.vertexEquiv.injective.ne (Subtype.coe_ne_coe.mp h01_ne_12))
  have hE₁ : ∀ e ∈ E(H₁), e = ({0, 1} : Set (Fin 3)) ∨ e = {1, 2} := fun e he ↦ by
    rw [SimpleGraph.toHypergraph_edgeSet] at he
    obtain ⟨u, v, hadj, rfl⟩ := he
    rw [SimpleGraph.pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj
    · exact Or.inl rfl
    · exact Or.inl (Set.pair_comm 1 0)
    · exact Or.inr rfl
    · exact Or.inr (Set.pair_comm 2 1)
  have hE₂ : ∀ f ∈ E(H₂), f = f₁.1 ∨ f = f₂.1 := fun f hf ↦ by
    let g := Ψ.vertexEquiv.symm ⟨f, (lineMultigraph_vertexSet H₂).symm ▸ hf⟩
    have hpre := Ψ.vertexEquiv.apply_symm_apply ⟨f, (lineMultigraph_vertexSet H₂).symm ▸ hf⟩
    rcases hE₁ g.1 ((lineMultigraph_vertexSet H₁) ▸ g.2) with h | h
    · have hg : g = e₁ := Subtype.ext h
      change Ψ.vertexEquiv g = _ at hpre
      rw [hg] at hpre
      left; exact (congrArg Subtype.val hpre).symm
    · have hg : g = e₂ := Subtype.ext h
      change Ψ.vertexEquiv g = _ at hpre
      rw [hg] at hpre
      right; exact (congrArg Subtype.val hpre).symm
  have hV₂_sub : V(H₂) ⊆ f₁.1 ∪ f₂.1 := fun x hx ↦ by
    have hnot_iso := not_isIsolated_of_isConnected_nonempty hconn₂
      ⟨f₁.1, hf₁E⟩ hsimp₂.hasNonemptyEdges x hx
    have hex : ∃ g ∈ E(H₂), x ∈ g := by
      by_contra hnot
      push Not at hnot
      exact hnot_iso hnot
    obtain ⟨g, hg, hxg⟩ := hex
    rcases hE₂ g hg with rfl | rfl
    · exact Or.inl hxg
    · exact Or.inr hxg
  have hfin_f₁ : f₁.1.Finite := hsimp₂.finite_of_mem_edgeSet hf₁E
  have hfin_f₂ : f₂.1.Finite := hsimp₂.finite_of_mem_edgeSet hf₂E
  have hord₂ : H₂.order = 4 := by
    have hV₁ : V(H₁).Finite := Set.toFinite _
    rw [show H₂ = padSingleEdge H₁ {0, 1} 1 from rfl, padSingleEdge_order hV₁,
      Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet]
    simp
  have hle_union : 4 ≤ (f₁.1 ∪ f₂.1).ncard := by
    rw [← hord₂, Hypergraph.order_def]
    exact Set.ncard_le_ncard hV₂_sub (hfin_f₁.union hfin_f₂)
  have hinter_f : (f₁.1 ∩ f₂.1).ncard = 1 := by
    rw [← lineMultigraph_edgeMultiplicity_eq H₂ hf₁E hf₂E hf_ne,
      isoGraph_edgeMultiplicity_eq Ψ e₁ e₂,
      lineMultigraph_edgeMultiplicity_eq H₁ he01 he12 h01_ne_12]
    have hinter_e : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
      ext x; fin_cases x <;> simp
    rw [hinter_e, Set.ncard_singleton]
  have hcard_f₁ : f₁.1.ncard = 2 := by
    have hd := hφ (φ.symm ⟨f₁.1, hf₁E⟩) (φ.symm ⟨f₁.1, hf₁E⟩)
    rw [Set.inter_self, Set.inter_self, Equiv.apply_symm_apply] at hd
    exact hd.symm.trans (hu2.ncard_eq (φ.symm ⟨f₁.1, hf₁E⟩).2)
  have hcard_f₂ : f₂.1.ncard = 2 := by
    have hd := hφ (φ.symm ⟨f₂.1, hf₂E⟩) (φ.symm ⟨f₂.1, hf₂E⟩)
    rw [Set.inter_self, Set.inter_self, Equiv.apply_symm_apply] at hd
    exact hd.symm.trans (hu2.ncard_eq (φ.symm ⟨f₂.1, hf₂E⟩).2)
  have hsum := Set.ncard_union_add_ncard_inter f₁.1 f₂.1 hfin_f₁ hfin_f₂
  omega

end Invariance

/-! ### 4. Reduced Hypergraphs and Existence of Reduced Representatives -/

section ReducedHypergraphs

variable {V : Type*}

/-- A hypergraph `H` is *reduced* if no hyperedge `e ∈ E(H)` with `3 ≤ e.ncard` contains a
degree-one vertex `v ∈ e` such that `e \ {v}` is not contained in any other hyperedge of `H`. -/
def IsReducedHypergraph (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), 3 ≤ e.ncard → ∀ v ∈ e, H.degree v = 1 → ∃ f ∈ E(H), f ≠ e ∧ e \ {v} ⊆ f

/-- Definitional unfolding of `IsReducedHypergraph`. -/
lemma isReducedHypergraph_def (H : Hypergraph V) :
    IsReducedHypergraph H ↔
      ∀ e ∈ E(H), 3 ≤ e.ncard → ∀ v ∈ e, H.degree v = 1 → ∃ f ∈ E(H), f ≠ e ∧ e \ {v} ⊆ f :=
  Iff.rfl

/-- Characterization of `IsReducedHypergraph`. -/
theorem isReducedHypergraph_iff (H : Hypergraph V) :
    IsReducedHypergraph H ↔
      ∀ e ∈ E(H), 3 ≤ e.ncard → ∀ v ∈ e, H.degree v = 1 → ∃ f ∈ E(H), f ≠ e ∧ e \ {v} ⊆ f :=
  Iff.rfl

private theorem exists_reduced_lineEquivalent_aux :
    ∀ n : ℕ, ∀ H : Hypergraph V, H.order = n → V(H).Finite → IsSimpleHypergraph H →
      ∃ H' : Hypergraph V, V(H').Finite ∧ IsSimpleHypergraph H' ∧ IsReducedHypergraph H' ∧
        LineEquivalent H H' ∧ (H.IsConnected → H'.IsConnected) ∧ H'.order ≤ H.order := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn hV hsimp
    by_cases hred : IsReducedHypergraph H
    · exact ⟨H, hV, hsimp, hred, lineEquivalent_refl H, id, le_rfl⟩
    · rw [isReducedHypergraph_def] at hred
      push Not at hred
      obtain ⟨e, he, hcard, v, hv, hdeg, hnot_sub⟩ := hred
      let H₁ := removeVertex H v
      obtain ⟨hV₁_eq, -, hsimp₁, hconn₁, hiso₁⟩ :=
        lem_remove_vertex hsimp he hv hdeg hcard hnot_sub
      have hV₁ : V(H₁).Finite := hV₁_eq ▸ hV.sdiff
      have hlt : H₁.order < H.order := by
        rw [Hypergraph.order_def, Hypergraph.order_def, hV₁_eq]
        exact Set.ncard_sdiff_singleton_lt_of_mem (H.mem_vertexSet_of_mem_edgeSet he hv) hV
      obtain ⟨H', hV', hsimp', hred', hline', hconn', hord'⟩ :=
        ih H₁.order (hn ▸ hlt) H₁ rfl hV₁ hsimp₁
      exact ⟨H', hV', hsimp', hred', lineEquivalent_trans hiso₁ hline',
        fun hc ↦ hconn' (hconn₁ hc), hord'.trans hlt.le⟩

/-- Every finite simple hypergraph `H` is line-equivalent to a finite simple reduced hypergraph
`H'` on the same vertex type, preserving connectedness and satisfying `H'.order ≤ H.order`. -/
theorem exists_reduced_lineEquivalent {H : Hypergraph V} (hV : V(H).Finite)
    (hsimp : IsSimpleHypergraph H) :
    ∃ H' : Hypergraph V,
      V(H').Finite ∧ IsSimpleHypergraph H' ∧ IsReducedHypergraph H' ∧
        LineEquivalent H H' ∧ (H.IsConnected → H'.IsConnected) ∧ H'.order ≤ H.order :=
  exists_reduced_lineEquivalent_aux H.order H rfl hV hsimp

private lemma degree_ne_one_of_two_incEdges {H : Hypergraph (Fin 5)} {v : Fin 5}
    {f₁ f₂ : Set (Fin 5)} (hne : f₁ ≠ f₂) (hf₁ : f₁ ∈ E(H)) (hf₂ : f₂ ∈ E(H))
    (hv₁ : v ∈ f₁) (hv₂ : v ∈ f₂) : H.degree v ≠ 1 := by
  have hsub : ({f₁, f₂} : Set (Set (Fin 5))) ⊆ H.incEdges v := by
    rintro g (rfl | rfl)
    · exact Hypergraph.mem_incEdges_iff.mpr ⟨hf₁, hv₁⟩
    · exact Hypergraph.mem_incEdges_iff.mpr ⟨hf₂, hv₂⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne, ← Hypergraph.degree_def] at hle
  omega

/-- Concrete reduction witness on `exampleFigureOne`: `exampleFigureOne` is not reduced, whereas
removing the degree-one vertex `1` yields a reduced line-equivalent hypergraph. -/
theorem exampleFigureOne_reduced_witness :
    ¬ IsReducedHypergraph exampleFigureOne ∧
      IsReducedHypergraph (removeVertex exampleFigureOne 1) ∧
      LineEquivalent exampleFigureOne (removeVertex exampleFigureOne 1) := by
  let e₁ : Set (Fin 5) := {0, 1, 2}
  let e₂ : Set (Fin 5) := {0, 3, 4}
  let e₃ : Set (Fin 5) := {2, 3, 4}
  have he₁ : e₁ ∈ E(exampleFigureOne) := exampleFigureOne_edgeSet ▸ Or.inl rfl
  have he₂ : e₂ ∈ E(exampleFigureOne) := exampleFigureOne_edgeSet ▸ Or.inr (Or.inl rfl)
  have he₃ : e₃ ∈ E(exampleFigureOne) := exampleFigureOne_edgeSet ▸ Or.inr (Or.inr rfl)
  have hc₁ : e₁.ncard = 3 := by
    dsimp only [e₁]
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have hinc1 : exampleFigureOne.incEdges 1 = {e₁} := by
    ext f
    simp only [Hypergraph.mem_incEdges_iff, exampleFigureOne_edgeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hv⟩
      · rfl
      · simp at hv
      · simp at hv
    · rintro rfl
      exact ⟨Or.inl rfl, by simp [e₁]⟩
  have hdeg1 : exampleFigureOne.degree 1 = 1 := by
    rw [Hypergraph.degree_def, hinc1, Set.ncard_singleton]
  have hnot_red : ¬ IsReducedHypergraph exampleFigureOne := by
    intro hred
    obtain ⟨f, hf, hne, hsub⟩ := hred e₁ he₁ (by omega) 1 (by simp [e₁]) hdeg1
    rw [exampleFigureOne_edgeSet] at hf
    rcases hf with rfl | rfl | rfl
    · exact hne rfl
    · have h2 : (2 : Fin 5) ∈ ({0, 3, 4} : Set (Fin 5)) := hsub ⟨by simp [e₁], by decide⟩
      simp at h2
    · have h0 : (0 : Fin 5) ∈ ({2, 3, 4} : Set (Fin 5)) := hsub ⟨by simp [e₁], by decide⟩
      simp at h0
  have hred' : IsReducedHypergraph (removeVertex exampleFigureOne 1) := by
    let H' := removeVertex exampleFigureOne 1
    have he₁' : e₁ \ {1} ∈ E(H') := by
      rw [removeVertex_edgeSet]; exact ⟨e₁, he₁, rfl⟩
    have he₂' : e₂ ∈ E(H') := by
      rw [removeVertex_edgeSet]; exact ⟨e₂, he₂, Set.sdiff_singleton_eq_self (by simp [e₂])⟩
    have he₃' : e₃ ∈ E(H') := by
      rw [removeVertex_edgeSet]; exact ⟨e₃, he₃, Set.sdiff_singleton_eq_self (by simp [e₃])⟩
    have hne12 : e₁ \ {1} ≠ e₂ := fun h ↦ by
      have := Set.ext_iff.mp h 2; simp [e₁, e₂] at this
    have hne13 : e₁ \ {1} ≠ e₃ := fun h ↦ by
      have := Set.ext_iff.mp h 0; simp [e₁, e₃] at this
    have hne23 : e₂ ≠ e₃ := fun h ↦ by
      have := Set.ext_iff.mp h 0; simp [e₂, e₃] at this
    have hdeg_ne : ∀ v : Fin 5, v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 → H'.degree v ≠ 1 := by
      rintro v (rfl | rfl | rfl | rfl)
      · exact degree_ne_one_of_two_incEdges hne12 he₁' he₂' ⟨by simp [e₁], by decide⟩ (by simp [e₂])
      · exact degree_ne_one_of_two_incEdges hne13 he₁' he₃' ⟨by simp [e₁], by decide⟩ (by simp [e₃])
      · exact degree_ne_one_of_two_incEdges hne23 he₂' he₃' (by simp [e₂]) (by simp [e₃])
      · exact degree_ne_one_of_two_incEdges hne23 he₂' he₃' (by simp [e₂]) (by simp [e₃])
    intro f hf hcard v hv hdeg'
    rw [removeVertex_edgeSet] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [exampleFigureOne_edgeSet] at hg
    rcases hg with rfl | rfl | rfl
    · dsimp only at hcard
      rw [Set.ncard_sdiff_singleton_of_mem (by simp), hc₁] at hcard; omega
    · dsimp only at hv; rw [Set.sdiff_singleton_eq_self (by simp)] at hv
      have hv' : v = 0 ∨ v = 3 ∨ v = 4 := by simpa using hv
      exact absurd hdeg' (hdeg_ne v (by rcases hv' with rfl | rfl | rfl <;> simp))
    · dsimp only at hv; rw [Set.sdiff_singleton_eq_self (by simp)] at hv
      have hv' : v = 2 ∨ v = 3 ∨ v = 4 := by simpa using hv
      exact absurd hdeg' (hdeg_ne v (by rcases hv' with rfl | rfl | rfl <;> simp))
  exact ⟨hnot_red, hred', removeVertex_lineEquivalent exampleFigureOne_spec.1 he₁ (by simp [e₁])
    hdeg1⟩

end ReducedHypergraphs

end Papers.arxiv_2601_09174
