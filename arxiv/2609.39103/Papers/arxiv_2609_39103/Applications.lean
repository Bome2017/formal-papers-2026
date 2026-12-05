module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Saraswati Girish Nanoti, "On
   Eternal Connected Vertex Cover", arXiv:2609.39103, https://arxiv.org/abs/2609.39103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import Papers.arxiv_2609_39103.Counterexample
public import Papers.arxiv_2609_39103.MinimallyTwoConnected
public import Papers.arxiv_2609_39103.StructuralCriterion

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Full Subdivisions, Subdivided Counterexample, and Minimally 2-Connected Graphs

Applications of the tight-counting structural criterion and the high-degree forest recognition test
to two complementary families of graphs, together with a complete before-and-after structural
analysis of the 32-vertex counterexample under full subdivision, formalized in Lean with standard
axioms:

1. **Full subdivisions (`H.oneSubdivision`)**:
   For any finite connected graph `H` on vertex type `V` with minimum degree at least two, its
   `1`-subdivision `H.oneSubdivision` on `SimpleGraph.OneSubdivVertex H` has `Nat.card V + |E(H)|`
   vertices, `2|E(H)|` edges, and minimum degree at least two. Every spanning tree `T ≤ H`
   generates a canonical minimum connected vertex cover `subdivisionTreeCover H T` of size
   `2 * Nat.card V - 1` inducing a tree in `H.oneSubdivision` whose complement consists of
   degree-two subdivision vertices, and extending single edges to spanning trees shows that every
   vertex lies in some minimum connected vertex cover. Consequently `H.oneSubdivision` belongs to
   the tight counting class, `ecvc H.oneSubdivision = cvc H.oneSubdivision = 2 * Nat.card V - 1`,
   and every minimum connected vertex cover of `H.oneSubdivision` is eternally winning.
2. **Revisiting the 32-vertex counterexample after subdivision**:
   Whereas `counterexampleGraph` ($G_0$, 32 vertices, 60 edges) has `cvc = 19 < 20 = ecvc` and lies
   outside the tight counting class (witnessed both numerically and by the high-degree 4-cycle
   `a 0 - q 0 - c 0 - r 0 - a 0`), its full subdivision `counterexampleGraph.oneSubdivision` has 92
   vertices, 120 edges, and satisfies `ecvc = cvc = 63`. We construct the explicit 31-edge spanning
   tree `counterexampleSpanningTree` ($T_0$) and its induced 63-vertex eternally winning tree cover
   `counterexampleSubdivCover` ($C_{T_0}$), and prove that all six original support vertices remain
   cut vertices in `counterexampleGraph.oneSubdivision`, so the subdivided graph is not
   2-vertex-connected.
3. **Minimally 2-connected graphs**:
   Combining Plummer's cycle theorem (`IsMinimallyTwoConnected.two_le_ncard_degree_two_mem_isCycle`)
   and its high-degree forest consequence
   (`IsMinimallyTwoConnected.induce_three_le_degree_isAcyclic`) with the tight-class equality
   criterion shows that every finite minimally 2-connected graph `G` lies in `InTightClass`,
   satisfies `ecvc G = cvc G` with `(cvc G : ℤ) = 2 * Nat.card V - |E(G)| - 1`, and has every
   minimum connected vertex cover eternally winning, illustrated concretely on $K_{2,3}$.

## Main declarations

- **Full subdivisions**:
  `Papers.arxiv_2609_39103.natCard_oneSubdivVertex`,
  `Papers.arxiv_2609_39103.ncard_edgeSet_oneSubdivision`,
  `Papers.arxiv_2609_39103.ncard_neighborSet_oneSubdivision_inl`,
  `Papers.arxiv_2609_39103.ncard_neighborSet_oneSubdivision_inr`,
  `Papers.arxiv_2609_39103.connected_oneSubdivision`,
  `Papers.arxiv_2609_39103.two_le_ncard_neighborSet_oneSubdivision`,
  `Papers.arxiv_2609_39103.isIndepSet_three_le_degree_oneSubdivision`,
  `Papers.arxiv_2609_39103.three_le_ncard_degree_two_mem_isCycle_oneSubdivision`,
  `Papers.arxiv_2609_39103.subdivisionTreeCover`,
  `Papers.arxiv_2609_39103.exists_isTree_le_mem_edgeSet`,
  `Papers.arxiv_2609_39103.inTightClass_oneSubdivision`,
  `Papers.arxiv_2609_39103.full_subdivision_ecvc_eq_cvc`,
  `Papers.arxiv_2609_39103.ecvc_oneSubdivision_eq_cvc`,
  `Papers.arxiv_2609_39103.cvc_oneSubdivision_eq_two_mul_natCard_sub_one`,
  `Papers.arxiv_2609_39103.ecvc_oneSubdivision_eq_two_mul_natCard_sub_one`,
  `Papers.arxiv_2609_39103.isEternallyWinning_oneSubdivision_of_isMinConnectedVertexCover`.
- **Subdivided counterexample**:
  `Papers.arxiv_2609_39103.natCard_oneSubdivVertex_counterexampleGraph`,
  `Papers.arxiv_2609_39103.ncard_edgeSet_oneSubdivision_counterexampleGraph`,
  `Papers.arxiv_2609_39103.cvc_oneSubdivision_counterexampleGraph`,
  `Papers.arxiv_2609_39103.ecvc_oneSubdivision_counterexampleGraph`,
  `Papers.arxiv_2609_39103.ecvc_eq_cvc_oneSubdivision_counterexampleGraph`,
  `Papers.arxiv_2609_39103.counterexampleSpanningTree`,
  `Papers.arxiv_2609_39103.counterexampleSubdivCover`,
  `Papers.arxiv_2609_39103.not_inTightClass_counterexampleGraph`,
  `Papers.arxiv_2609_39103.inTightClass_oneSubdivision_counterexampleGraph`,
  `Papers.arxiv_2609_39103.isCutVertex_oneSubdivision_counterexampleGraph_support`,
  `Papers.arxiv_2609_39103.not_isVertexConnected_two_oneSubdivision_counterexampleGraph`.
- **Minimally 2-connected graphs**:
  `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.inTightClass`,
  `Papers.arxiv_2609_39103.minimally_two_connected_ecvc_eq_cvc`,
  `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.ecvc_eq_cvc`,
  `Papers.arxiv_2609_39103.IsMinimallyTwoConnected.cvc_eq_tight_bound`,
  `IsMinimallyTwoConnected.isEternallyWinning_of_isMinConnectedVertexCover`,
  `Papers.arxiv_2609_39103.cvc_completeBipartiteGraph_two_three`,
  `Papers.arxiv_2609_39103.ecvc_completeBipartiteGraph_two_three`,
  `forall_isMinConnectedVertexCover_isEternallyWinning_completeBipartiteGraph_two_three`,
  `Papers.arxiv_2609_39103.isEternallyWinning_completeBipartiteGraph_two_three_witness`.

## Source correspondence

Corresponds to `main.tex`, Section `sec:applications`
(lines 1343–1489):
- Subsection `sec:subdivisions` and Theorem `thm:full-subdivision` (lines 1351–1400):
  `natCard_oneSubdivVertex`, `ncard_edgeSet_oneSubdivision`, `subdivisionTreeCover`,
  `exists_isTree_le_mem_edgeSet`, `inTightClass_oneSubdivision`, `full_subdivision_ecvc_eq_cvc`.
- Subsection `subsec:subdivided-counterexample` and equation `eq:subdivided-counterexample`
  (lines 1402–1456): `natCard_oneSubdivVertex_counterexampleGraph`,
  `ncard_edgeSet_oneSubdivision_counterexampleGraph`, `cvc_oneSubdivision_counterexampleGraph`,
  `ecvc_oneSubdivision_counterexampleGraph`, `counterexampleSpanningTree`,
  `counterexampleSubdivCover`, `not_inTightClass_counterexampleGraph`,
  `inTightClass_oneSubdivision_counterexampleGraph`,
  `isCutVertex_oneSubdivision_counterexampleGraph_support`,
  `not_isVertexConnected_two_oneSubdivision_counterexampleGraph`.
- Subsection `minimally-2-connected` and Theorem `thm:minimally-2-connected` (lines 1458–1488):
  `IsMinimallyTwoConnected.inTightClass`, `minimally_two_connected_ecvc_eq_cvc`,
  `IsMinimallyTwoConnected.ecvc_eq_cvc`, `IsMinimallyTwoConnected.cvc_eq_tight_bound`,
  `IsMinimallyTwoConnected.isEternallyWinning_of_isMinConnectedVertexCover`, and the $K_{2,3}$
  specialization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39103

open SimpleGraph

/-! ### 1. Full Subdivisions -/

/-- The `1`-subdivision of a finite graph `H` on `V` has `Nat.card V + H.edgeSet.ncard`
vertices. -/
theorem natCard_oneSubdivVertex {V : Type*} [Finite V] {H : SimpleGraph V} :
    Nat.card (OneSubdivVertex H) = Nat.card V + H.edgeSet.ncard := by
  change Nat.card (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}) = Nat.card V + H.edgeSet.ncard
  rw [Nat.card_sum, Nat.card_coe_set_eq]

/-- In `H.oneSubdivision`, each original vertex `.inl v` has the same degree as `v` in `H`. -/
theorem ncard_neighborSet_oneSubdivision_inl {V : Type*} {H : SimpleGraph V} (v : V) :
    (H.oneSubdivision.neighborSet (.inl v)).ncard = (H.neighborSet v).ncard := by
  have hequiv : ↥(H.neighborSet v) ≃ ↥(H.oneSubdivision.neighborSet (.inl v)) :=
    { toFun := fun u ↦ ⟨.inr ⟨s(v, u.1), u.2⟩, by simp⟩
      invFun := fun x ↦ by
        rcases x with ⟨w | ⟨e, he⟩, hx⟩
        · have hadj : H.oneSubdivision.Adj (.inl v) (.inl w) := hx
          exact False.elim (oneSubdivision_adj_inl_inl hadj)
        · classical
          have hadj : H.oneSubdivision.Adj (.inl v) (.inr ⟨e, he⟩) := hx
          have hmem : v ∈ e := oneSubdivision_adj_inl_inr.mp hadj
          exact ⟨Sym2.Mem.other hmem, by
            have hspec := Sym2.other_spec hmem
            rw [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_edgeSet, hspec]
            exact he⟩
      left_inv := fun u ↦ by
        classical
        apply Subtype.ext
        have hmem : v ∈ s(v, u.1) := Sym2.mem_mk_left v u.1
        have hspec : s(v, Sym2.Mem.other hmem) = s(v, u.1) := Sym2.other_spec hmem
        rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨hv_eq, h_other⟩
        · exact h
        · exact h_other.trans hv_eq
      right_inv := fun x ↦ by
        rcases x with ⟨w | ⟨e, he⟩, hx⟩
        · have hadj : H.oneSubdivision.Adj (.inl v) (.inl w) := hx
          exact False.elim (oneSubdivision_adj_inl_inl hadj)
        · classical
          have hadj : H.oneSubdivision.Adj (.inl v) (.inr ⟨e, he⟩) := hx
          apply Subtype.ext
          simp only [Sum.inr.injEq]
          apply Subtype.ext
          exact Sym2.other_spec (oneSubdivision_adj_inl_inr.mp hadj) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hequiv.symm

/-- Every edge-midpoint vertex `.inr e` in `H.oneSubdivision` has degree two. -/
theorem ncard_neighborSet_oneSubdivision_inr {V : Type*} {H : SimpleGraph V}
    (e : {e : Sym2 V // e ∈ H.edgeSet}) :
    (H.oneSubdivision.neighborSet (.inr e)).ncard = 2 := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := he₀
    have hEq : H.oneSubdivision.neighborSet (.inr ⟨s(a, b), he₀⟩) = {.inl a, .inl b} := by
      ext x
      rcases x with v | e'
      · simp [SimpleGraph.mem_neighborSet]
      · simp [SimpleGraph.mem_neighborSet]
    rw [hEq, Set.ncard_pair (Sum.inl_injective.ne hab.ne)]

/-- The `1`-subdivision of a finite graph `H` has twice as many edges as `H`. -/
theorem ncard_edgeSet_oneSubdivision {V : Type*} [Finite V] {H : SimpleGraph V} :
    H.oneSubdivision.edgeSet.ncard = 2 * H.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  classical
  let E : Finset {e : Sym2 V // e ∈ H.edgeSet} := Finset.univ
  let inc : {e : Sym2 V // e ∈ H.edgeSet} → Finset (Sym2 (OneSubdivVertex H)) := fun e ↦
    (H.oneSubdivision.neighborFinset (.inr e)).image (fun x ↦ s(.inr e, x))
  have hinc_card : ∀ e, (inc e).card = 2 := fun e ↦ by
    have hinj : Function.Injective (fun x : OneSubdivVertex H ↦ s(.inr e, x)) := by
      intro x₁ x₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [Finset.card_image_of_injective _ hinj,
      ← Set.ncard_coe_finset (H.oneSubdivision.neighborFinset (.inr e)),
      SimpleGraph.coe_neighborFinset, ncard_neighborSet_oneSubdivision_inr]
  have hdisj : (E : Set {e : Sym2 V // e ∈ H.edgeSet}).PairwiseDisjoint inc := by
    intro e₁ _ e₂ _ hne
    change Disjoint (inc e₁) (inc e₂)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [inc, Finset.mem_image, SimpleGraph.mem_neighborFinset] at hf₁ hf₂
    obtain ⟨x₁, hx₁, rfl⟩ := hf₁
    obtain ⟨x₂, _, heq⟩ := hf₂
    rcases x₁ with v₁ | d₁
    · rcases Sym2.eq_iff.mp heq with ⟨hinr, _⟩ | ⟨hcross, _⟩
      · exact hne (Sum.inr.inj hinr).symm
      · cases hcross
    · exact oneSubdivision_adj_inr_inr hx₁
  have hbiU : E.biUnion inc = H.oneSubdivision.edgeFinset := by
    ext f
    simp only [E, inc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨e, x, hadj, hf⟩ ↦ hf ▸ hadj, fun hf ↦ ?_⟩
    induction f using Sym2.ind with
    | _ x y =>
      have hadj : H.oneSubdivision.Adj x y := hf
      rcases x with u | e <;> rcases y with v | e'
      · exact False.elim (oneSubdivision_adj_inl_inl hadj)
      · exact ⟨e', .inl u, hadj.symm, Sym2.eq_swap⟩
      · exact ⟨e, .inl v, hadj, rfl⟩
      · exact False.elim (oneSubdivision_adj_inr_inr hadj)
  have hcard1 : H.oneSubdivision.edgeSet.ncard = H.oneSubdivision.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.oneSubdivision.edgeFinset, SimpleGraph.coe_edgeFinset]
  have hcard2 : H.edgeSet.ncard = E.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Finset.card_univ.symm
  rw [hcard1, ← hbiU, Finset.card_biUnion hdisj, hcard2]
  calc
    ∑ e ∈ E, (inc e).card = ∑ _e ∈ E, 2 := Finset.sum_congr rfl fun e _ ↦ hinc_card e
    _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem reachable_oneSubdivision_inl_of_walk {V : Type*} {H : SimpleGraph V}
    {u w : V} (p : H.Walk u w) :
    H.oneSubdivision.Reachable (.inl u) (.inl w) := by
  induction p with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    let e : {e : Sym2 V // e ∈ H.edgeSet} := ⟨s(a, b), hab⟩
    have h1 : H.oneSubdivision.Adj (.inl a) (.inr e) :=
      oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left a b)
    have h2 : H.oneSubdivision.Adj (.inr e) (.inl b) :=
      oneSubdivision_adj_inr_inl.mpr (Sym2.mem_mk_right a b)
    exact (h1.reachable.trans h2.reachable).trans ih

/-- If `H` is connected, then its `1`-subdivision `H.oneSubdivision` is connected. -/
theorem connected_oneSubdivision {V : Type*} {H : SimpleGraph V} (hconn : H.Connected) :
    H.oneSubdivision.Connected := by
  obtain ⟨v₀⟩ := hconn.nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl v₀, fun x ↦ ?_⟩
  rcases x with v | ⟨e, he⟩
  · obtain ⟨p⟩ := hconn v₀ v
    exact reachable_oneSubdivision_inl_of_walk p
  · induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨p⟩ := hconn v₀ a
      have hstep : H.oneSubdivision.Adj (.inl a) (.inr ⟨s(a, b), he⟩) :=
        oneSubdivision_adj_inl_inr.mpr (Sym2.mem_mk_left a b)
      exact (reachable_oneSubdivision_inl_of_walk p).trans hstep.reachable

/-- If every vertex of `H` has degree at least two, then every vertex of `H.oneSubdivision` has
degree at least two. -/
theorem two_le_ncard_neighborSet_oneSubdivision {V : Type*} {H : SimpleGraph V}
    (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) (x : OneSubdivVertex H) :
    2 ≤ (H.oneSubdivision.neighborSet x).ncard := by
  rcases x with v | e
  · rw [ncard_neighborSet_oneSubdivision_inl]
    exact hdeg v
  · rw [ncard_neighborSet_oneSubdivision_inr]

/-- In `H.oneSubdivision`, the vertices of degree at least three form an independent set. -/
theorem isIndepSet_three_le_degree_oneSubdivision {V : Type*} (H : SimpleGraph V) :
    H.oneSubdivision.IsIndepSet
      {x : OneSubdivVertex H | 3 ≤ (H.oneSubdivision.neighborSet x).ncard} := by
  intro x hx y hy _ hadj
  rcases x with u | e <;> rcases y with v | e'
  · exact oneSubdivision_adj_inl_inl hadj
  · have h2 : (H.oneSubdivision.neighborSet (.inr e')).ncard = 2 :=
      ncard_neighborSet_oneSubdivision_inr e'
    have h3 : 3 ≤ (H.oneSubdivision.neighborSet (.inr e')).ncard := hy
    omega
  · have h2 : (H.oneSubdivision.neighborSet (.inr e)).ncard = 2 :=
      ncard_neighborSet_oneSubdivision_inr e
    have h3 : 3 ≤ (H.oneSubdivision.neighborSet (.inr e)).ncard := hx
    omega
  · exact oneSubdivision_adj_inr_inr hadj

private theorem eq_sym2_of_mem_of_mem_of_ne {V : Type*} {e : Sym2 V} {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact False.elim (hne rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (hne rfl)

private theorem adj_oneSubdivision_inl_iff {V : Type*} {H : SimpleGraph V} {u : V}
    {y : OneSubdivVertex H} :
    H.oneSubdivision.Adj (.inl u) y ↔
      ∃ e : {e : Sym2 V // e ∈ H.edgeSet}, y = .inr e ∧ u ∈ e.1 := by
  rcases y with v | e <;> simp

private theorem adj_oneSubdivision_inr_iff {V : Type*} {H : SimpleGraph V}
    {e : {e : Sym2 V // e ∈ H.edgeSet}} {y : OneSubdivVertex H} :
    H.oneSubdivision.Adj (.inr e) y ↔ ∃ u : V, y = .inl u ∧ u ∈ e.1 := by
  rcases y with v | e' <;> simp

private theorem exists_three_inr_of_isCycle_inr {V : Type*} {H : SimpleGraph V}
    {e₀ : {e : Sym2 V // e ∈ H.edgeSet}} {d : H.oneSubdivision.Walk (.inr e₀) (.inr e₀)}
    (hd : d.IsCycle) :
    ∃ e₁ e₂ e₃ : {e : Sym2 V // e ∈ H.edgeSet},
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      (.inr e₁ : OneSubdivVertex H) ∈ d.support ∧
      (.inr e₂ : OneSubdivVertex H) ∈ d.support ∧
      (.inr e₃ : OneSubdivVertex H) ∈ d.support := by
  have hlen3 := hd.three_le_length
  have hnodup := hd.support_nodup
  cases d with
  | nil => simp at hlen3
  | @cons _ x₁ _ h01 d₁ =>
    obtain ⟨u₁, rfl, hu₁0⟩ := adj_oneSubdivision_inr_iff.mp h01
    cases d₁ with
    | @cons _ x₂ _ h12 d₂ =>
      obtain ⟨e₂, rfl, hu₁2⟩ := adj_oneSubdivision_inl_iff.mp h12
      cases d₂ with
      | nil => simp at hlen3
      | @cons _ x₃ _ h23 d₃ =>
        obtain ⟨u₃, rfl, hu₃2⟩ := adj_oneSubdivision_inr_iff.mp h23
        cases d₃ with
        | @cons _ x₄ _ h34 d₄ =>
          obtain ⟨e₄, rfl, hu₃4⟩ := adj_oneSubdivision_inl_iff.mp h34
          cases d₄ with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
            have hu : u₁ ≠ u₃ := fun h ↦ hnodup.1.2.1 (congrArg Sum.inl h)
            have he0 : e₀.1 = s(u₁, u₃) := eq_sym2_of_mem_of_mem_of_ne hu₁0 hu₃4 hu
            have he2 : e₂.1 = s(u₁, u₃) := eq_sym2_of_mem_of_mem_of_ne hu₁2 hu₃2 hu
            exact False.elim (hnodup.2.1.2 (congrArg Sum.inr (Subtype.ext (he2.trans he0.symm))))
          | @cons _ x₅ _ _ rest =>
            simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons,
              not_or] at hnodup
            have he₀_rest : (.inr e₀ : OneSubdivVertex H) ∈ rest.support := rest.end_mem_support
            exact ⟨e₂, e₄, e₀,
              fun h ↦ hnodup.2.1.2.1 (congrArg Sum.inr h),
              fun h ↦ hnodup.2.1.2.2 (h ▸ he₀_rest),
              fun h ↦ hnodup.2.2.2.1 (h ▸ he₀_rest),
              by simp, by simp, by simp [he₀_rest]⟩

/-- Every cycle in `H.oneSubdivision` contains at least three subdivision vertices (each of degree
two in `H.oneSubdivision`), since `H` has no parallel edges and `H.oneSubdivision` is bipartite. -/
theorem three_le_ncard_degree_two_mem_isCycle_oneSubdivision {V : Type*} {H : SimpleGraph V}
    {x₀ : OneSubdivVertex H} {c : H.oneSubdivision.Walk x₀ x₀} (hc : c.IsCycle) :
    3 ≤ {x : OneSubdivVertex H |
      x ∈ c.support ∧ (H.oneSubdivision.neighborSet x).ncard = 2}.ncard := by
  classical
  have hex : ∃ e₁ e₂ e₃ : {e : Sym2 V // e ∈ H.edgeSet},
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      (.inr e₁ : OneSubdivVertex H) ∈ c.support ∧
      (.inr e₂ : OneSubdivVertex H) ∈ c.support ∧
      (.inr e₃ : OneSubdivVertex H) ∈ c.support := by
    rcases x₀ with u₀ | e₀
    · obtain ⟨e₀, hsnd, _⟩ := adj_oneSubdivision_inl_iff.mp (c.adj_snd hc.not_nil)
      have hmem : (.inr e₀ : OneSubdivVertex H) ∈ c.support :=
        hsnd ▸ c.getVert_mem_support 1
      obtain ⟨e₁, e₂, e₃, h12, h13, h23, m1, m2, m3⟩ :=
        exists_three_inr_of_isCycle_inr (hc.rotate hmem)
      exact ⟨e₁, e₂, e₃, h12, h13, h23,
        (c.mem_support_rotate_iff _ hmem).mp m1,
        (c.mem_support_rotate_iff _ hmem).mp m2,
        (c.mem_support_rotate_iff _ hmem).mp m3⟩
    · exact exists_three_inr_of_isCycle_inr hc
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hm1, hm2, hm3⟩ := hex
  have hfin : {x : OneSubdivVertex H |
      x ∈ c.support ∧ (H.oneSubdivision.neighborSet x).ncard = 2}.Finite :=
    c.support.finite_toSet.subset fun _ h ↦ h.1
  have hsub : ({.inr e₁, .inr e₂, .inr e₃} : Set (OneSubdivVertex H)) ⊆
      {x | x ∈ c.support ∧ (H.oneSubdivision.neighborSet x).ncard = 2} := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨hm1, ncard_neighborSet_oneSubdivision_inr e₁⟩
    · exact ⟨hm2, ncard_neighborSet_oneSubdivision_inr e₂⟩
    · exact ⟨hm3, ncard_neighborSet_oneSubdivision_inr e₃⟩
  have hc3 : ({.inr e₁, .inr e₂, .inr e₃} : Set (OneSubdivVertex H)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_pair (Sum.inr_injective.ne h23)]
  exact hc3 ▸ Set.ncard_le_ncard hsub hfin

/-- Canonical vertex cover $C_T = V(H) \cup \{s_e : e \in E(T)\}$ of `H.oneSubdivision` associated
to a subgraph `T` of `H`. -/
def subdivisionTreeCover {V : Type*} (H T : SimpleGraph V) : Set (OneSubdivVertex H) :=
  Set.range Sum.inl ∪ {x | ∃ e : {e : Sym2 V // e ∈ H.edgeSet}, x = .inr e ∧ e.1 ∈ T.edgeSet}

theorem subdivisionTreeCover_def {V : Type*} (H T : SimpleGraph V) :
    subdivisionTreeCover H T =
      Set.range Sum.inl ∪
        {x | ∃ e : {e : Sym2 V // e ∈ H.edgeSet}, x = .inr e ∧ e.1 ∈ T.edgeSet} :=
  rfl

@[simp]
theorem mem_subdivisionTreeCover_inl {V : Type*} (H T : SimpleGraph V) (v : V) :
    (.inl v : OneSubdivVertex H) ∈ subdivisionTreeCover H T :=
  Or.inl ⟨v, rfl⟩

@[simp, grind =]
theorem mem_subdivisionTreeCover_inr {V : Type*} {H T : SimpleGraph V}
    {e : {e : Sym2 V // e ∈ H.edgeSet}} :
    (.inr e : OneSubdivVertex H) ∈ subdivisionTreeCover H T ↔ e.1 ∈ T.edgeSet := by
  simp [subdivisionTreeCover_def]

theorem mem_subdivisionTreeCover_iff {V : Type*} {H T : SimpleGraph V} {x : OneSubdivVertex H} :
    x ∈ subdivisionTreeCover H T ↔
      (∃ v : V, x = .inl v) ∨
        ∃ e : {e : Sym2 V // e ∈ H.edgeSet}, x = .inr e ∧ e.1 ∈ T.edgeSet := by
  rcases x with v | e <;> simp

/-- Every `subdivisionTreeCover H T` is a vertex cover of `H.oneSubdivision`, since every edge of
`H.oneSubdivision` has an endpoint in `V`. -/
theorem isVertexCover_subdivisionTreeCover {V : Type*} (H T : SimpleGraph V) :
    H.oneSubdivision.IsVertexCover (subdivisionTreeCover H T) := by
  intro x y hadj
  rcases x with u | e <;> rcases y with v | e'
  · exact False.elim (oneSubdivision_adj_inl_inl hadj)
  · exact Or.inl (mem_subdivisionTreeCover_inl H T u)
  · exact Or.inr (mem_subdivisionTreeCover_inl H T v)
  · exact False.elim (oneSubdivision_adj_inr_inr hadj)

/-- For any spanning subgraph `T ≤ H`, the subgraph of `H.oneSubdivision` induced by
`subdivisionTreeCover H T` is canonically isomorphic to `T.oneSubdivision`. -/
def subdivisionTreeCoverIso {V : Type*} {H T : SimpleGraph V} (hTH : T ≤ H) :
    H.oneSubdivision.induce (subdivisionTreeCover H T) ≃g T.oneSubdivision where
  toFun x :=
    match x with
    | ⟨.inl v, _⟩ => .inl v
    | ⟨.inr e, hx⟩ => .inr ⟨e.1, mem_subdivisionTreeCover_inr.mp hx⟩
  invFun y :=
    match y with
    | .inl v => ⟨.inl v, mem_subdivisionTreeCover_inl H T v⟩
    | .inr e => ⟨.inr ⟨e.1, SimpleGraph.edgeSet_mono hTH e.2⟩,
        mem_subdivisionTreeCover_inr.mpr e.2⟩
  left_inv x := by
    rcases x with ⟨v | ⟨e, heH⟩, hx⟩ <;> rfl
  right_inv y := by
    rcases y with v | ⟨e, heT⟩ <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u | e₁, hx⟩ <;> rcases y with ⟨v | e₂, hy⟩ <;> simp

/-- When `T ≤ H` is a spanning tree, `subdivisionTreeCover H T` is a connected vertex cover of
`H.oneSubdivision`. -/
theorem isConnectedVertexCover_subdivisionTreeCover {V : Type*} {H T : SimpleGraph V}
    (hTH : T ≤ H) (hT : T.IsTree) :
    IsConnectedVertexCover H.oneSubdivision (subdivisionTreeCover H T) :=
  isConnectedVertexCover_iff.mpr
    ⟨isVertexCover_subdivisionTreeCover H T,
      (subdivisionTreeCoverIso hTH).connected_iff.mpr (connected_oneSubdivision hT.connected)⟩

/-- The `1`-subdivision of a finite tree is a tree. -/
theorem isTree_oneSubdivision {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.oneSubdivision.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_oneSubdivision hT.connected, ?_⟩
  have h1 := hT.ncard_edgeSet_add_one
  have h2 : Nat.card T.oneSubdivision.edgeSet = 2 * T.edgeSet.ncard := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_oneSubdivision]
  have h3 := natCard_oneSubdivVertex (H := T)
  omega

/-- When `T ≤ H` is a spanning tree of a finite graph `H`, `subdivisionTreeCover H T` induces a
tree in `H.oneSubdivision`. -/
theorem isTree_induce_subdivisionTreeCover {V : Type*} [Finite V] {H T : SimpleGraph V}
    (hTH : T ≤ H) (hT : T.IsTree) :
    (H.oneSubdivision.induce (subdivisionTreeCover H T)).IsTree :=
  (subdivisionTreeCoverIso hTH).isTree_iff.mpr (isTree_oneSubdivision hT)

/-- Every vertex outside `subdivisionTreeCover H T` is a subdivision vertex and hence has degree two
in `H.oneSubdivision`. -/
theorem ncard_neighborSet_oneSubdivision_eq_two_of_compl_subdivisionTreeCover {V : Type*}
    {H T : SimpleGraph V} {x : OneSubdivVertex H} (hx : x ∈ (subdivisionTreeCover H T)ᶜ) :
    (H.oneSubdivision.neighborSet x).ncard = 2 := by
  rcases x with v | e
  · exact False.elim (hx (mem_subdivisionTreeCover_inl H T v))
  · exact ncard_neighborSet_oneSubdivision_inr e

/-- When `T ≤ H` is a spanning tree of a finite graph `H`, `subdivisionTreeCover H T` has
cardinality `2 * Nat.card V - 1`. -/
theorem ncard_subdivisionTreeCover {V : Type*} [Finite V] {H T : SimpleGraph V}
    (hTH : T ≤ H) (hT : T.IsTree) :
    (subdivisionTreeCover H T).ncard = 2 * Nat.card V - 1 := by
  have hbij : Nat.card ↥(subdivisionTreeCover H T) = Nat.card (OneSubdivVertex T) :=
    Nat.card_congr (subdivisionTreeCoverIso hTH).toEquiv
  rw [← Nat.card_coe_set_eq, hbij, natCard_oneSubdivVertex]
  have h1 := hT.ncard_edgeSet_add_one
  omega

/-- When `H` has minimum degree at least two and `T ≤ H` is a spanning tree,
`subdivisionTreeCover H T` is a minimum connected vertex cover of `H.oneSubdivision`. -/
theorem isMinConnectedVertexCover_subdivisionTreeCover {V : Type*} [Finite V] {H T : SimpleGraph V}
    (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) (hTH : T ≤ H) (hT : T.IsTree) :
    IsMinConnectedVertexCover H.oneSubdivision (subdivisionTreeCover H T) := by
  have hconn : H.Connected := hT.connected.mono hTH
  exact ((isConnectedVertexCover_subdivisionTreeCover hTH hT
    ).isMinConnectedVertexCover_of_isTree_of_compl_degree_two
    (connected_oneSubdivision hconn)
    (two_le_ncard_neighborSet_oneSubdivision hdeg)
    (isTree_induce_subdivisionTreeCover hTH hT)
    (fun _ hx ↦ ncard_neighborSet_oneSubdivision_eq_two_of_compl_subdivisionTreeCover hx)).1

/-- Every edge of a connected graph `H` extends to a spanning tree `T ≤ H` containing that edge. -/
theorem exists_isTree_le_mem_edgeSet {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ e ∈ T.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := he
    have hle : SimpleGraph.edge u v ≤ H := by
      intro a b hab
      rw [SimpleGraph.edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    have hacyc : (SimpleGraph.edge u v).IsAcyclic := by
      have hnreach : ¬(⊥ : SimpleGraph V).Reachable u v := by
        rw [SimpleGraph.reachable_bot]
        exact huv.ne
      simpa using SimpleGraph.isAcyclic_bot.sup_edge_of_not_reachable hnreach
    obtain ⟨T, heT, hTH, hT⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic hle hacyc
    have huv_edge : (SimpleGraph.edge u v).Adj u v := by
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
    exact ⟨T, hTH, hT, heT huv_edge⟩

/-- Every vertex of `H.oneSubdivision` belongs to `subdivisionTreeCover H T` for some spanning tree
`T ≤ H`. -/
theorem exists_isTree_mem_subdivisionTreeCover {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (x : OneSubdivVertex H) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ x ∈ subdivisionTreeCover H T := by
  rcases x with v | e
  · obtain ⟨T, hTH, hT⟩ := hconn.exists_isTree_le
    exact ⟨T, hTH, hT, mem_subdivisionTreeCover_inl H T v⟩
  · obtain ⟨T, hTH, hT, heT⟩ := exists_isTree_le_mem_edgeSet hconn e.2
    exact ⟨T, hTH, hT, mem_subdivisionTreeCover_inr.mpr heT⟩

/-- In the `1`-subdivision of a finite connected graph of minimum degree at least two, every vertex
belongs to some minimum connected vertex cover. -/
theorem forall_mem_isMinConnectedVertexCover_oneSubdivision {V : Type*} [Finite V]
    {H : SimpleGraph V} (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (x : OneSubdivVertex H) :
    ∃ S : Set (OneSubdivVertex H), IsMinConnectedVertexCover H.oneSubdivision S ∧ x ∈ S := by
  obtain ⟨T, hTH, hT, hx⟩ := exists_isTree_mem_subdivisionTreeCover hconn x
  exact ⟨subdivisionTreeCover H T, isMinConnectedVertexCover_subdivisionTreeCover hdeg hTH hT, hx⟩

/-- For any finite connected graph `H` with minimum degree at least two, `H.oneSubdivision` belongs
to the tight counting class $\mathcal{F}$. -/
theorem inTightClass_oneSubdivision {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) :
    InTightClass H.oneSubdivision := by
  obtain ⟨T, hTH, hT⟩ := hconn.exists_isTree_le
  exact ((isConnectedVertexCover_subdivisionTreeCover hTH hT
    ).isMinConnectedVertexCover_of_isTree_of_compl_degree_two
    (connected_oneSubdivision hconn)
    (two_le_ncard_neighborSet_oneSubdivision hdeg)
    (isTree_induce_subdivisionTreeCover hTH hT)
    (fun _ hx ↦ ncard_neighborSet_oneSubdivision_eq_two_of_compl_subdivisionTreeCover hx)).2.1

/-- Full-subdivision theorem: for any finite connected graph `H` on `V` with minimum degree at least
two, $\mathrm{ecvc}(S(H)) = \mathrm{cvc}(S(H)) = 2|V| - 1$, and every minimum connected vertex cover
of `H.oneSubdivision` is an eternally winning configuration. -/
theorem full_subdivision_ecvc_eq_cvc {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) :
    ecvc H.oneSubdivision = cvc H.oneSubdivision ∧
      cvc H.oneSubdivision = 2 * Nat.card V - 1 ∧
      ∀ S : Set (OneSubdivVertex H),
        IsMinConnectedVertexCover H.oneSubdivision S → IsEternallyWinning H.oneSubdivision S := by
  obtain ⟨T, hTH, hT⟩ := hconn.exists_isTree_le
  obtain ⟨heq, hcvc, _, hew⟩ :=
    ecvc_eq_cvc_of_isTree_cover
      (connected_oneSubdivision hconn)
      (two_le_ncard_neighborSet_oneSubdivision hdeg)
      (isConnectedVertexCover_subdivisionTreeCover hTH hT)
      (isTree_induce_subdivisionTreeCover hTH hT)
      (fun _ hx ↦ ncard_neighborSet_oneSubdivision_eq_two_of_compl_subdivisionTreeCover hx)
      (forall_mem_isMinConnectedVertexCover_oneSubdivision hconn hdeg)
  exact ⟨heq, hcvc.trans (ncard_subdivisionTreeCover hTH hT), hew⟩

/-- Equality $\mathrm{ecvc}(S(H)) = \mathrm{cvc}(S(H))$ for the `1`-subdivision of any finite
connected graph `H` of minimum degree at least two. -/
theorem ecvc_oneSubdivision_eq_cvc {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) :
    ecvc H.oneSubdivision = cvc H.oneSubdivision :=
  (full_subdivision_ecvc_eq_cvc hconn hdeg).1

/-- Exact formula $\mathrm{cvc}(S(H)) = 2|V| - 1$ for the `1`-subdivision of any finite connected
graph `H` of minimum degree at least two. -/
theorem cvc_oneSubdivision_eq_two_mul_natCard_sub_one {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) :
    cvc H.oneSubdivision = 2 * Nat.card V - 1 :=
  (full_subdivision_ecvc_eq_cvc hconn hdeg).2.1

/-- Exact formula $\mathrm{ecvc}(S(H)) = 2|V| - 1$ for the `1`-subdivision of any finite connected
graph `H` of minimum degree at least two. -/
theorem ecvc_oneSubdivision_eq_two_mul_natCard_sub_one {V : Type*} [Finite V] {H : SimpleGraph V}
    (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard) :
    ecvc H.oneSubdivision = 2 * Nat.card V - 1 :=
  (ecvc_oneSubdivision_eq_cvc hconn hdeg).trans
    (cvc_oneSubdivision_eq_two_mul_natCard_sub_one hconn hdeg)

/-- Every minimum connected vertex cover of `H.oneSubdivision` is eternally winning whenever `H` is
a finite connected graph of minimum degree at least two. -/
theorem isEternallyWinning_oneSubdivision_of_isMinConnectedVertexCover {V : Type*} [Finite V]
    {H : SimpleGraph V} (hconn : H.Connected) (hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    {S : Set (OneSubdivVertex H)} (hS : IsMinConnectedVertexCover H.oneSubdivision S) :
    IsEternallyWinning H.oneSubdivision S :=
  (full_subdivision_ecvc_eq_cvc hconn hdeg).2.2 S hS

/-! ### 2. Revisiting the Counterexample After Subdivision -/

/-- The subdivided counterexample graph $S(G_0)$ has `92` vertices (`32 + 60`). -/
theorem natCard_oneSubdivVertex_counterexampleGraph :
    Nat.card (OneSubdivVertex counterexampleGraph) = 92 := by
  rw [natCard_oneSubdivVertex, natCard_counterexampleVertex, ncard_edgeSet_counterexampleGraph]

/-- The subdivided counterexample graph $S(G_0)$ has `120` edges (`2 * 60`). -/
theorem ncard_edgeSet_oneSubdivision_counterexampleGraph :
    counterexampleGraph.oneSubdivision.edgeSet.ncard = 120 := by
  rw [ncard_edgeSet_oneSubdivision, ncard_edgeSet_counterexampleGraph]

/-- The connected vertex cover number of $S(G_0)$ is `63` (`2 * 32 - 1 = 2 * 92 - 120 - 1`). -/
theorem cvc_oneSubdivision_counterexampleGraph :
    cvc counterexampleGraph.oneSubdivision = 63 := by
  rw [cvc_oneSubdivision_eq_two_mul_natCard_sub_one connected_counterexampleGraph
      two_le_degree_counterexampleGraph, natCard_counterexampleVertex]

/-- The eternal connected vertex cover number of $S(G_0)$ is `63`. -/
theorem ecvc_oneSubdivision_counterexampleGraph :
    ecvc counterexampleGraph.oneSubdivision = 63 := by
  rw [ecvc_oneSubdivision_eq_two_mul_natCard_sub_one connected_counterexampleGraph
      two_le_degree_counterexampleGraph, natCard_counterexampleVertex]

/-- Equality $\mathrm{ecvc}(S(G_0)) = \mathrm{cvc}(S(G_0))$ holds after subdividing the 32-vertex
counterexample graph. -/
theorem ecvc_eq_cvc_oneSubdivision_counterexampleGraph :
    ecvc counterexampleGraph.oneSubdivision = cvc counterexampleGraph.oneSubdivision :=
  ecvc_oneSubdivision_eq_cvc connected_counterexampleGraph two_le_degree_counterexampleGraph

/-- Parent map toward root `.a 0` ($a_1$) defining the explicit 31-edge spanning tree $T_0$ of
`counterexampleGraph`:
- Backbone path $a_1 - z_{12} - a_2 - z_{23} - a_3$;
- For each $i \in \{1,2,3\}$, path $a_i - r_i - c_i$ and leaf $a_i - q_i$;
- Private leaves $a_i - \mathrm{privA}_{i,b}$ and $c_i - \mathrm{privC}_{i,b}$;
- Attachments $a_1 - z_{13}$, $a_1 - z_0$, $c_1 - u_{12}$, $c_1 - u_{13}$, $c_1 - u_0$, and
  $c_2 - u_{23}$. -/
def counterexampleSpanningTreeParent : CounterexampleVertex → Option CounterexampleVertex
  | .a 0 => none
  | .a 1 => some (.z (some .p12))
  | .a 2 => some (.z (some .p23))
  | .r i => some (.a i)
  | .c i => some (.r i)
  | .q i => some (.a i)
  | .privA i _ => some (.a i)
  | .privC i _ => some (.c i)
  | .z (some .p12) => some (.a 0)
  | .z (some .p23) => some (.a 1)
  | .z (some .p13) => some (.a 0)
  | .z none => some (.a 0)
  | .u (some .p12) => some (.c 0)
  | .u (some .p13) => some (.c 0)
  | .u none => some (.c 0)
  | .u (some .p23) => some (.c 1)

private def treeDepthA : Fin 3 → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 4

private def treeDepth : CounterexampleVertex → ℕ
  | .a i => treeDepthA i
  | .r i => treeDepthA i + 1
  | .c i => treeDepthA i + 2
  | .q i => treeDepthA i + 1
  | .privA i _ => treeDepthA i + 1
  | .privC i _ => treeDepthA i + 3
  | .z (some .p12) => 1
  | .z (some .p23) => 3
  | .z (some .p13) => 1
  | .z none => 1
  | .u (some .p12) => 3
  | .u (some .p13) => 3
  | .u none => 3
  | .u (some .p23) => 5

private theorem treeDepth_eq_succ_of_parent {u v : CounterexampleVertex}
    (h : counterexampleSpanningTreeParent u = some v) :
    treeDepth u = treeDepth v + 1 := by
  rcases u with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij)
  · fin_cases i
    · simp [counterexampleSpanningTreeParent] at h
    · injection h with hv; subst hv; rfl
    · injection h with hv; subst hv; rfl
  all_goals first | (cases ij <;> (injection h with hv; subst hv; rfl)) |
    (injection h with hv; subst hv; rfl)

private theorem counterexampleSpanningTreeParent_eq_none_iff (v : CounterexampleVertex) :
    counterexampleSpanningTreeParent v = none ↔ v = .a 0 := by
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij)
  · fin_cases i <;> simp [counterexampleSpanningTreeParent]
  all_goals first | (cases ij <;> simp [counterexampleSpanningTreeParent]) |
    simp [counterexampleSpanningTreeParent]

/-- Explicit 31-edge spanning tree $T_0$ of `counterexampleGraph` rooted at $a_1$ (`.a 0`). -/
def counterexampleSpanningTree : SimpleGraph CounterexampleVertex where
  Adj u v :=
    counterexampleSpanningTreeParent u = some v ∨ counterexampleSpanningTreeParent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hp | hp <;>
      { have hd := treeDepth_eq_succ_of_parent hp
        omega }⟩

theorem counterexampleSpanningTree_adj_def (u v : CounterexampleVertex) :
    counterexampleSpanningTree.Adj u v ↔
      counterexampleSpanningTreeParent u = some v ∨
        counterexampleSpanningTreeParent v = some u :=
  Iff.rfl

/-- Explicit verification of the edges of `counterexampleSpanningTree`: the backbone path
`a 0 - z (some .p12) - a 1 - z (some .p23) - a 2`, the paths `a i - r i - c i` and leaves
`a i - q i`, the private attachments `a i - privA i b` and `c i - privC i b`, and the remaining
`z`/`u` leaf attachments. -/
theorem counterexampleSpanningTree_edges_spec :
    counterexampleSpanningTree.Adj (.a 0) (.z (some .p12)) ∧
      counterexampleSpanningTree.Adj (.z (some .p12)) (.a 1) ∧
      counterexampleSpanningTree.Adj (.a 1) (.z (some .p23)) ∧
      counterexampleSpanningTree.Adj (.z (some .p23)) (.a 2) ∧
      (∀ i : Fin 3,
        counterexampleSpanningTree.Adj (.a i) (.r i) ∧
        counterexampleSpanningTree.Adj (.r i) (.c i) ∧
        counterexampleSpanningTree.Adj (.a i) (.q i)) ∧
      (∀ (i : Fin 3) (b : Fin 2),
        counterexampleSpanningTree.Adj (.a i) (.privA i b) ∧
        counterexampleSpanningTree.Adj (.c i) (.privC i b)) ∧
      counterexampleSpanningTree.Adj (.a 0) (.z (some .p13)) ∧
      counterexampleSpanningTree.Adj (.a 0) (.z none) ∧
      counterexampleSpanningTree.Adj (.c 0) (.u (some .p12)) ∧
      counterexampleSpanningTree.Adj (.c 0) (.u (some .p13)) ∧
      counterexampleSpanningTree.Adj (.c 0) (.u none) ∧
      counterexampleSpanningTree.Adj (.c 1) (.u (some .p23)) := by
  refine ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, fun _ ↦ ⟨Or.inr rfl, Or.inr rfl,
    Or.inr rfl⟩, fun _ _ ↦ ⟨Or.inr rfl, Or.inr rfl⟩, Or.inr rfl, Or.inr rfl, Or.inr rfl,
    Or.inr rfl, Or.inr rfl, Or.inr rfl⟩

private theorem counterexampleGraph_adj_of_parent {u v : CounterexampleVertex}
    (h : counterexampleSpanningTreeParent u = some v) :
    counterexampleGraph.Adj u v := by
  rcases u with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij)
  · fin_cases i
    · simp [counterexampleSpanningTreeParent] at h
    · injection h with hv; subst hv; simp
    · injection h with hv; subst hv; simp
  all_goals first | (cases ij <;> (injection h with hv; subst hv; simp)) |
    (injection h with hv; subst hv; simp)

/-- The explicit graph `counterexampleSpanningTree` is a spanning subgraph of
`counterexampleGraph`. -/
theorem counterexampleSpanningTree_le :
    counterexampleSpanningTree ≤ counterexampleGraph := by
  intro u v h
  rcases h with hp | hp
  · exact counterexampleGraph_adj_of_parent hp
  · exact (counterexampleGraph_adj_of_parent hp).symm

/-- `counterexampleSpanningTree` has `31` edges (one parent edge for each vertex `v ≠ .a 0`). -/
theorem ncard_edgeSet_counterexampleSpanningTree :
    counterexampleSpanningTree.edgeSet.ncard = 31 := by
  have parent_some : ∀ u : {v : CounterexampleVertex // v ≠ .a 0},
      (counterexampleSpanningTreeParent u.1).isSome := fun u ↦
    Option.ne_none_iff_isSome.mp fun h ↦
      u.2 ((counterexampleSpanningTreeParent_eq_none_iff u.1).mp h)
  let pVal : {v : CounterexampleVertex // v ≠ .a 0} → CounterexampleVertex :=
    fun u ↦ (counterexampleSpanningTreeParent u.1).get (parent_some u)
  have hpVal : ∀ u, counterexampleSpanningTreeParent u.1 = some (pVal u) :=
    fun u ↦ (Option.some_get (parent_some u)).symm
  let g : {v : CounterexampleVertex // v ≠ .a 0} → Sym2 CounterexampleVertex :=
    fun u ↦ s(u.1, pVal u)
  have hinj : Function.Injective g := by
    intro u w h
    have hdu := treeDepth_eq_succ_of_parent (hpVal u)
    have hdw := treeDepth_eq_succ_of_parent (hpVal w)
    rcases Sym2.eq_iff.mp h with ⟨huw, _⟩ | ⟨hu_pw, hpu_w⟩
    · exact Subtype.ext huw
    · rw [hu_pw, hpu_w] at hdu
      omega
  have hrange : Set.range g = counterexampleSpanningTree.edgeSet := by
    ext e
    refine ⟨by rintro ⟨u, rfl⟩; exact Or.inl (hpVal u), fun he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases he with hxy | hyx
      · have hx : x ≠ .a 0 := fun h ↦ by simp [h, counterexampleSpanningTreeParent] at hxy
        have hp : pVal ⟨x, hx⟩ = y := Option.some.inj ((hpVal ⟨x, hx⟩).symm.trans hxy)
        exact ⟨⟨x, hx⟩, by dsimp only [g]; rw [hp]⟩
      · have hy : y ≠ .a 0 := fun h ↦ by simp [h, counterexampleSpanningTreeParent] at hyx
        have hp : pVal ⟨y, hy⟩ = x := Option.some.inj ((hpVal ⟨y, hy⟩).symm.trans hyx)
        exact ⟨⟨y, hy⟩, by dsimp only [g]; rw [hp, Sym2.eq_swap]⟩
  have hnonroot : ({v : CounterexampleVertex | v ≠ .a 0}).ncard = 31 := by
    have hEq : ({v : CounterexampleVertex | v ≠ .a 0}) = Set.univ \ {.a 0} := by ext; simp
    rw [hEq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ,
      natCard_counterexampleVertex]
  rw [← hrange, Set.ncard_range_of_injective hinj]
  exact (Nat.card_coe_set_eq {v : CounterexampleVertex | v ≠ .a 0}).trans hnonroot

/-- `counterexampleSpanningTree` is connected. -/
theorem connected_counterexampleSpanningTree : counterexampleSpanningTree.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.a 0, ?_⟩
  have hreach_depth : ∀ n : ℕ, ∀ v : CounterexampleVertex, treeDepth v ≤ n →
      counterexampleSpanningTree.Reachable (.a 0) v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rcases hp : counterexampleSpanningTreeParent v with _ | w
      · rw [(counterexampleSpanningTreeParent_eq_none_iff v).mp hp]
      · have hd := treeDepth_eq_succ_of_parent hp
        omega
    | succ n ih =>
      intro v hv
      rcases hp : counterexampleSpanningTreeParent v with _ | w
      · rw [(counterexampleSpanningTreeParent_eq_none_iff v).mp hp]
      · have hd := treeDepth_eq_succ_of_parent hp
        have hw : treeDepth w ≤ n := by omega
        have hadj : counterexampleSpanningTree.Adj w v := Or.inr hp
        exact (ih w hw).trans hadj.reachable
  exact fun v ↦ hreach_depth (treeDepth v) v le_rfl

/-- `counterexampleSpanningTree` ($T_0$) is a spanning tree of `counterexampleGraph`. -/
theorem isTree_counterexampleSpanningTree : counterexampleSpanningTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_counterexampleSpanningTree, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_counterexampleSpanningTree, natCard_counterexampleVertex]

/-- Explicit 63-vertex minimum connected vertex cover $C_{T_0}$ of
`counterexampleGraph.oneSubdivision` induced by `counterexampleSpanningTree`. -/
def counterexampleSubdivCover : Set (OneSubdivVertex counterexampleGraph) :=
  subdivisionTreeCover counterexampleGraph counterexampleSpanningTree

theorem counterexampleSubdivCover_def :
    counterexampleSubdivCover =
      subdivisionTreeCover counterexampleGraph counterexampleSpanningTree :=
  rfl

/-- `counterexampleSubdivCover` ($C_{T_0}$) has `63` vertices. -/
theorem ncard_counterexampleSubdivCover : counterexampleSubdivCover.ncard = 63 := by
  rw [counterexampleSubdivCover_def,
    ncard_subdivisionTreeCover counterexampleSpanningTree_le isTree_counterexampleSpanningTree,
    natCard_counterexampleVertex]

/-- The complement of `counterexampleSubdivCover` in `counterexampleGraph.oneSubdivision` has `29`
vertices (`92 - 63`), each a degree-two subdivision vertex outside $T_0$. -/
theorem ncard_compl_counterexampleSubdivCover :
    counterexampleSubdivCoverᶜ.ncard = 29 ∧
      ∀ x ∈ counterexampleSubdivCoverᶜ,
        (counterexampleGraph.oneSubdivision.neighborSet x).ncard = 2 := by
  refine ⟨?_, fun _ hx ↦
    ncard_neighborSet_oneSubdivision_eq_two_of_compl_subdivisionTreeCover hx⟩
  have hsum := Set.ncard_add_ncard_compl counterexampleSubdivCover
  rw [ncard_counterexampleSubdivCover, natCard_oneSubdivVertex_counterexampleGraph] at hsum
  omega

/-- `counterexampleSubdivCover` induces a tree in `counterexampleGraph.oneSubdivision`. -/
theorem isTree_induce_counterexampleSubdivCover :
    (counterexampleGraph.oneSubdivision.induce counterexampleSubdivCover).IsTree :=
  isTree_induce_subdivisionTreeCover counterexampleSpanningTree_le isTree_counterexampleSpanningTree

/-- `counterexampleSubdivCover` is a minimum connected vertex cover of
`counterexampleGraph.oneSubdivision`. -/
theorem isMinConnectedVertexCover_counterexampleSubdivCover :
    IsMinConnectedVertexCover counterexampleGraph.oneSubdivision counterexampleSubdivCover :=
  isMinConnectedVertexCover_subdivisionTreeCover two_le_degree_counterexampleGraph
    counterexampleSpanningTree_le isTree_counterexampleSpanningTree

/-- `counterexampleSubdivCover` is an eternally winning configuration on
`counterexampleGraph.oneSubdivision`. -/
theorem isEternallyWinning_counterexampleSubdivCover :
    IsEternallyWinning counterexampleGraph.oneSubdivision counterexampleSubdivCover :=
  isEternallyWinning_oneSubdivision_of_isMinConnectedVertexCover connected_counterexampleGraph
    two_le_degree_counterexampleGraph isMinConnectedVertexCover_counterexampleSubdivCover

/-- In `counterexampleGraph`, the subgraph induced by vertices of degree at least three is not
acyclic: the four-cycle $a_1 - q_1 - c_1 - r_1 - a_1$ lies entirely in
$\{v : d_{G_0}(v) \ge 3\}$. -/
theorem not_isAcyclic_induce_three_le_counterexampleGraph :
    ¬(counterexampleGraph.induce
      {v : CounterexampleVertex | 3 ≤ (counterexampleGraph.neighborSet v).ncard}).IsAcyclic := by
  let B : Set CounterexampleVertex :=
    {v : CounterexampleVertex | 3 ≤ (counterexampleGraph.neighborSet v).ncard}
  have ha0 : CounterexampleVertex.a 0 ∈ B :=
    three_le_degree_counterexampleGraph_of_nonprivate (by simp) (by simp)
  have hq0 : CounterexampleVertex.q 0 ∈ B :=
    three_le_degree_counterexampleGraph_of_nonprivate (by simp) (by simp)
  have hc0 : CounterexampleVertex.c 0 ∈ B :=
    three_le_degree_counterexampleGraph_of_nonprivate (by simp) (by simp)
  have hr0 : CounterexampleVertex.r 0 ∈ B :=
    three_le_degree_counterexampleGraph_of_nonprivate (by simp) (by simp)
  let v0 : ↥B := ⟨.a 0, ha0⟩
  let v1 : ↥B := ⟨.q 0, hq0⟩
  let v2 : ↥B := ⟨.c 0, hc0⟩
  let v3 : ↥B := ⟨.r 0, hr0⟩
  have h01 : (counterexampleGraph.induce B).Adj v0 v1 := by simp [v0, v1]
  have h12 : (counterexampleGraph.induce B).Adj v1 v2 := by simp [v1, v2]
  have h23 : (counterexampleGraph.induce B).Adj v2 v3 := by simp [v2, v3]
  have h30 : (counterexampleGraph.induce B).Adj v3 v0 := by simp [v3, v0]
  let tail : (counterexampleGraph.induce B).Walk v1 v0 :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil))
  have htail_path : tail.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩, ?_⟩ <;> simp [v0, v1, v2, v3]
  have hcyc : (Walk.cons h01 tail).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨htail_path, ?_⟩
    simp [tail, v0, v1, v2, v3]
  exact fun hacyc ↦ hacyc (Walk.cons h01 tail) hcyc

/-- Numerical failure of the tight lower bound on `counterexampleGraph`:
`cvc = 19 ≠ 3 = 2 * 32 - 60 - 1`. -/
theorem cvc_counterexampleGraph_ne_tight_bound :
    (cvc counterexampleGraph : ℤ) ≠
      2 * (Nat.card CounterexampleVertex : ℤ) - (counterexampleGraph.edgeSet.ncard : ℤ) - 1 := by
  rw [cvc_counterexampleGraph, natCard_counterexampleVertex, ncard_edgeSet_counterexampleGraph]
  decide

/-- The 32-vertex counterexample graph `counterexampleGraph` does not belong to `InTightClass`
(certified both by the high-degree 4-cycle $a_1 - q_1 - c_1 - r_1 - a_1$ via the forest recognition
test and numerically by `19 ≠ 3`). -/
theorem not_inTightClass_counterexampleGraph : ¬InTightClass counterexampleGraph := by
  rw [inTightClass_iff_induce_three_le_isAcyclic connected_counterexampleGraph
      two_le_degree_counterexampleGraph]
  exact not_isAcyclic_induce_three_le_counterexampleGraph

/-- By contrast, the subdivided counterexample `counterexampleGraph.oneSubdivision` belongs to the
tight counting class $\mathcal{F}$. -/
theorem inTightClass_oneSubdivision_counterexampleGraph :
    InTightClass counterexampleGraph.oneSubdivision :=
  inTightClass_oneSubdivision connected_counterexampleGraph two_le_degree_counterexampleGraph

private theorem isCutVertex_oneSubdivision_counterexampleGraph_a (i : Fin 3) :
    counterexampleGraph.oneSubdivision.IsCutVertex (.inl (.a i)) := by
  let G' := counterexampleGraph.oneSubdivision
  let P : Set (OneSubdivVertex counterexampleGraph) :=
    {x | (∃ b : Fin 2, x = .inl (.privA i b)) ∨
      ∃ (e : {e : Sym2 CounterexampleVertex // e ∈ counterexampleGraph.edgeSet}) (b : Fin 2),
        x = .inr e ∧ CounterexampleVertex.privA i b ∈ e.1}
  have hclosed : ∀ {x y : OneSubdivVertex counterexampleGraph},
      x ∈ P → G'.Adj x y → y ≠ .inl (.a i) → y ∈ P := by
    intro x y hx hadj hya
    rcases hx with ⟨b, rfl⟩ | ⟨⟨e, he⟩, b, rfl, hmem⟩
    · rcases y with v | e'
      · exact False.elim (oneSubdivision_adj_inl_inl hadj)
      · exact Or.inr ⟨e', b, rfl, oneSubdivision_adj_inl_inr.mp hadj⟩
    · rcases y with v | e'
      · have hv_mem : v ∈ e := oneSubdivision_adj_inr_inl.mp hadj
        induction e using Sym2.ind with
        | _ u w =>
          have huw : counterexampleGraph.Adj u w := he
          rcases Sym2.mem_iff.mp hmem with hu_eq | hw_eq
          · subst hu_eq
            rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
            · exact Or.inl ⟨b, rfl⟩
            · rcases (counterexampleGraph_adj_privA_iff i b v).mp huw with rfl | ⟨b', _, rfl⟩
              · exact False.elim (hya rfl)
              · exact Or.inl ⟨b', rfl⟩
          · subst hw_eq
            rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
            · rcases (counterexampleGraph_adj_privA_iff i b v).mp huw.symm with rfl | ⟨b', _, rfl⟩
              · exact False.elim (hya rfl)
              · exact Or.inl ⟨b', rfl⟩
            · exact Or.inl ⟨b, rfl⟩
      · exact False.elim (oneSubdivision_adj_inr_inr hadj)
  have hconn : G'.Connected := connected_oneSubdivision connected_counterexampleGraph
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨.inl (.privA i 0), .inl (.c i), by simp, by simp, hconn _ _, fun p ↦ ?_⟩
  by_contra hnot
  have hwalk : ∀ {x y : OneSubdivVertex counterexampleGraph} (q : G'.Walk x y),
      x ∈ P → (∀ z ∈ q.support, z ≠ .inl (.a i)) → y ∈ P := by
    intro x y q hx hno
    induction q with
    | nil => exact hx
    | @cons s t r hst rest ih =>
      have ht_ne : t ≠ .inl (.a i) :=
        hno t (List.mem_cons_of_mem s rest.start_mem_support)
      exact ih (hclosed hx hst ht_ne) (fun z hz ↦ hno z (List.mem_cons_of_mem s hz))
  have hc_in_P : (.inl (.c i) : OneSubdivVertex counterexampleGraph) ∈ P :=
    hwalk p (Or.inl ⟨0, rfl⟩) (fun z hz hza ↦ hnot (hza ▸ hz))
  rcases hc_in_P with ⟨b, h⟩ | ⟨_, _, h, _⟩ <;> simp at h

private theorem iso_isCutVertex {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {v : V} (hv : G.IsCutVertex v) : H.IsCutVertex (φ v) := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv ⊢
  obtain ⟨u, w, huv, hwv, hreach, hall⟩ := hv
  refine ⟨φ u, φ w, φ.injective.ne huv, φ.injective.ne hwv, hreach.map φ.toHom, fun p ↦ ?_⟩
  let q : G.Walk u w := (p.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply w)
  have hmem : v ∈ q.support := hall q
  change v ∈ ((p.map φ.symm.toHom).copy _ _).support at hmem
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
  obtain ⟨z, hz, hzv⟩ := hmem
  have hz_eq : z = φ v := by
    rw [← hzv]
    exact (φ.apply_symm_apply z).symm
  exact hz_eq ▸ hz

/-- Every original support vertex $a_i$ and $c_i$ remains a cut vertex in the subdivided
counterexample graph `counterexampleGraph.oneSubdivision`. -/
theorem isCutVertex_oneSubdivision_counterexampleGraph_support (i : Fin 3) :
    counterexampleGraph.oneSubdivision.IsCutVertex (.inl (.a i)) ∧
      counterexampleGraph.oneSubdivision.IsCutVertex (.inl (.c i)) := by
  have ha := isCutVertex_oneSubdivision_counterexampleGraph_a i
  refine ⟨ha, ?_⟩
  let ψ := counterexampleFlipIso.oneSubdivisionCongr
  have hψ : ψ (.inl (.a i)) = .inl (.c i) := rfl
  exact hψ ▸ iso_isCutVertex ψ ha

/-- The subdivided counterexample graph `counterexampleGraph.oneSubdivision` is not
2-vertex-connected, demonstrating that its eternal equality is genuinely a consequence of the
general tight-class criterion rather than the minimally 2-connected theorem. -/
theorem not_isVertexConnected_two_oneSubdivision_counterexampleGraph :
    ¬counterexampleGraph.oneSubdivision.IsVertexConnected 2 := by
  intro h2
  exact (SimpleGraph.isVertexConnected_two_iff.mp h2).2.2 (.inl (.a 0))
    (isCutVertex_oneSubdivision_counterexampleGraph_support 0).1

/-! ### 3. Minimally 2-Connected Graphs -/

/-- Every finite minimally 2-connected graph belongs to the tight counting class $\mathcal{F}$. -/
theorem IsMinimallyTwoConnected.inTightClass {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) : InTightClass G :=
  (inTightClass_iff_induce_three_le_isAcyclic hG.connected hG.two_le_ncard_neighborSet).mpr
    hG.induce_three_le_degree_isAcyclic

/-- Every finite minimally 2-connected graph `G` satisfies $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$. -/
theorem IsMinimallyTwoConnected.ecvc_eq_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) : ecvc G = cvc G :=
  hG.inTightClass.ecvc_eq_cvc_iff_forall_isCycle_two_le_degree_two.mpr
    fun _ _ hc ↦ hG.two_le_ncard_degree_two_mem_isCycle hc

/-- Every finite minimally 2-connected graph `G` on `V` attains the tight counting formula
$\mathrm{cvc}(G) = 2|V| - |E(G)| - 1$. -/
theorem IsMinimallyTwoConnected.cvc_eq_tight_bound {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) :
    (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 :=
  hG.inTightClass.cvc_eq

/-- In any finite minimally 2-connected graph `G`, every minimum connected vertex cover is an
eternally winning configuration. -/
theorem IsMinimallyTwoConnected.isEternallyWinning_of_isMinConnectedVertexCover {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : IsMinimallyTwoConnected G)
    {S : Set V} (hS : IsMinConnectedVertexCover G S) :
    IsEternallyWinning G S :=
  hG.inTightClass.isEternallyWinning_of_isMinConnectedVertexCover hG.ecvc_eq_cvc hS

/-- Minimally 2-connected theorem: for any finite minimally 2-connected graph `G` on `V`,
$\mathrm{ecvc}(G) = \mathrm{cvc}(G) = 2|V| - |E(G)| - 1$, and every minimum connected vertex cover
of `G` is an eternally winning configuration. -/
theorem minimally_two_connected_ecvc_eq_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinimallyTwoConnected G) :
    ecvc G = cvc G ∧
      (cvc G : ℤ) = 2 * (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) - 1 ∧
      ∀ S : Set V, IsMinConnectedVertexCover G S → IsEternallyWinning G S :=
  ⟨hG.ecvc_eq_cvc, hG.cvc_eq_tight_bound,
    fun _ hS ↦ hG.isEternallyWinning_of_isMinConnectedVertexCover hS⟩

/-- Concrete specialization to the minimally 2-connected graph $K_{2,3}$:
$\mathrm{cvc}(K_{2,3}) = 3$ (`2 * 5 - 6 - 1`). -/
theorem cvc_completeBipartiteGraph_two_three :
    cvc (completeBipartiteGraph (Fin 2) (Fin 3)) = 3 := by
  have htight := isMinimallyTwoConnected_completeBipartiteGraph_two_three.cvc_eq_tight_bound
  have hV : Nat.card (Fin 2 ⊕ Fin 3) = 5 := by simp
  have hE : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet.ncard = 6 := by
    let f : Fin 2 × Fin 3 → Sym2 (Fin 2 ⊕ Fin 3) := fun p ↦ s(.inl p.1, .inr p.2)
    have hinj : Function.Injective f := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      rcases Sym2.eq_iff.mp h with ⟨hi, hj⟩ | ⟨hc, _⟩
      · exact Prod.ext (Sum.inl.inj hi) (Sum.inr.inj hj)
      · cases hc
    have himg : f '' Set.univ = (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet := by
      ext e
      simp only [Set.mem_image, Set.mem_univ, true_and, f]
      refine ⟨fun ⟨⟨i, j⟩, he⟩ ↦ he ▸ by simp, fun he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with i | j <;> rcases y with i' | j'
        · simp at he
        · exact ⟨(i, j'), rfl⟩
        · exact ⟨(i', j), Sym2.eq_swap⟩
        · simp at he
    rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
    simp
  rw [hV, hE] at htight
  omega

/-- Concrete specialization to the minimally 2-connected graph $K_{2,3}$:
$\mathrm{ecvc}(K_{2,3}) = 3$. -/
theorem ecvc_completeBipartiteGraph_two_three :
    ecvc (completeBipartiteGraph (Fin 2) (Fin 3)) = 3 :=
  isMinimallyTwoConnected_completeBipartiteGraph_two_three.ecvc_eq_cvc.trans
    cvc_completeBipartiteGraph_two_three

/-- Every minimum connected vertex cover of $K_{2,3}$ is eternally winning. -/
theorem forall_isMinConnectedVertexCover_isEternallyWinning_completeBipartiteGraph_two_three :
    ∀ S : Set (Fin 2 ⊕ Fin 3),
      IsMinConnectedVertexCover (completeBipartiteGraph (Fin 2) (Fin 3)) S →
      IsEternallyWinning (completeBipartiteGraph (Fin 2) (Fin 3)) S :=
  fun _ hS ↦
    isMinimallyTwoConnected_completeBipartiteGraph_two_three
      |>.isEternallyWinning_of_isMinConnectedVertexCover hS

/-- Explicit non-vacuity witness on $K_{2,3}$: the 3-vertex subset `{.inl 0, .inl 1, .inr 0}` is a
minimum connected vertex cover and hence an eternally winning configuration. -/
theorem isEternallyWinning_completeBipartiteGraph_two_three_witness :
    IsMinConnectedVertexCover (completeBipartiteGraph (Fin 2) (Fin 3))
        ({.inl 0, .inl 1, .inr 0} : Set (Fin 2 ⊕ Fin 3)) ∧
      IsEternallyWinning (completeBipartiteGraph (Fin 2) (Fin 3))
        ({.inl 0, .inl 1, .inr 0} : Set (Fin 2 ⊕ Fin 3)) := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  let S : Set (Fin 2 ⊕ Fin 3) := {.inl 0, .inl 1, .inr 0}
  have hvc : G.IsVertexCover S := by
    intro x y hadj
    rcases x with i | j <;> rcases y with i' | j'
    · simp [G] at hadj
    · fin_cases i <;> simp [S]
    · fin_cases i' <;> simp [S]
    · simp [G] at hadj
  have hconnS : (G.induce S).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨.inr 0, by simp [S]⟩, ?_⟩
    rintro ⟨x, rfl | rfl | rfl⟩
    · exact Adj.reachable (by simp [G])
    · exact Adj.reachable (by simp [G])
    · exact Reachable.rfl
  have hcardS : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
  have hmin : IsMinConnectedVertexCover G S :=
    (isMinConnectedVertexCover_iff_ncard_eq_cvc
      isMinimallyTwoConnected_completeBipartiteGraph_two_three.connected).mpr
      ⟨⟨hvc, hconnS⟩, hcardS.trans cvc_completeBipartiteGraph_two_three.symm⟩
  exact ⟨hmin,
    forall_isMinConnectedVertexCover_isEternallyWinning_completeBipartiteGraph_two_three S hmin⟩

end Papers.arxiv_2609_39103
