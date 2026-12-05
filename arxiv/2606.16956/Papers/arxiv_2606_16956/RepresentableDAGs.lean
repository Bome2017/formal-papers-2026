module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.SourceFactorizable
public import Papers.arxiv_2606_16956.QuiverReps
public import Papers.arxiv_2606_16956.GraphEncoding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Representable DAGs, Source-Factorizability, and Edge-Variable Weights

Formalizes Section 4.1 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`), under
standard Lean axioms.

## Main declarations

- `IsRepresentable`, `repDAGAssignment`, `isRepresentable_iff_exists_repOn_outSubgraph`:
  representable subgraphs on `U`, the representable DAG assignment $\mathcal{D}(U)$, and the
  outgoing-subgraph characterization when $\mathbf{U} \ge \mathbf{1}$.
- `sinks_of_mem_repGraphsTo`, `mem_sinkSet_repDAGAssignment`: sink characterization
  $\mathrm{Snk}(H) = U \setminus T$ and $\mathcal{D}_S(U) = \mathcal{D}(U) \cap
  \mathcal{R}_U((U \setminus S) \to U)$ for sinkless quivers.
- `stabilizingRepGraphs`, `stabilizingRepsDecomposeEquiv`,
  `stabilizingRepGraphsDecomposeEquiv`, `setWeight_stabilizingReps_eq_mul`,
  `card_stabilizingReps`: weight-preserving decomposition of $\mathrm{EC}_S(U)$ into
  $\mathcal{D}_S(U) \times \mathcal{R}(S)$.
- `attachingSetAt_repDAGAssignment_eq`, `isSourceFactorizable_repDAGAssignment`,
  `attachingSet_repDAGAssignment_eq`: source-factorizability of $\mathcal{D}$ and identification
  of $\mathcal{A}(T, U) = \mathcal{R}_U(T \to U \setminus T)$.
- `edgeLabeledGraph`, `edgeLabeledHom`, `setWeight_edgeLabeledHom`, `repGraphsToEquivPi`,
  `repGraphsToEquivProdEdgeLabeledHom`, `setWeight_repGraphsTo`, `setWeight_repGraphs`,
  `attachingWeight_repDAGAssignment`, `card_repGraphsTo`: arrow-by-arrow factorization of
  $w(\mathcal{R}_U(T \to S))$, $w(\mathcal{R}(S))$, and $A(T, U)$ in edge variables.

## Source correspondence

- `main.tex`: Section 4.1, Lemma
  `\label{lem:representations_decompose}`, and Lemma `\label{EC_is_source_factorizable}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Papers.arxiv_2606_16956

/-! ### Representable Subgraphs, `repDAGAssignment`, and Sink Characterization -/

section RepresentableGraphs

section BaseDefs

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- A subgraph `H` on `U` is representable if `H ∈ repGraphsTo U T U` for some `T ⊆ U`. -/
def IsRepresentable (U : Finset (RepVertex V)) (H : Subgraph (RepVertex V)) : Prop :=
  ∃ T ⊆ U, H ∈ repGraphsTo U T U

theorem isRepresentable_def (U : Finset (RepVertex V)) (H : Subgraph (RepVertex V)) :
    IsRepresentable U H = ∃ T ⊆ U, H ∈ repGraphsTo U T U := rfl

@[simp, grind =]
theorem isRepresentable_iff {U : Finset (RepVertex V)} {H : Subgraph (RepVertex V)} :
    IsRepresentable U H ↔ ∃ T ⊆ U, H ∈ repGraphsTo U T U := Iff.rfl

/-- The DAG assignment $\mathcal{D}(U) \subseteq \mathrm{DAG}(U)$ of representable directed
acyclic subgraphs on `U`. -/
noncomputable def repDAGAssignment (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] : DAGAssignment (RepVertex V) where
  assign U := @Finset.filter (Subgraph (RepVertex V)) (IsRepresentable U)
    (fun _ ↦ Classical.propDecidable _) (dagSubgraphs U)
  mem_dag _ _ h :=
    (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _ |>.1 h).1

theorem repDAGAssignment_def (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] :
    (repDAGAssignment V).assign = fun U ↦
      @Finset.filter (Subgraph (RepVertex V)) (IsRepresentable U)
        (fun _ ↦ Classical.propDecidable _) (dagSubgraphs U) := rfl

@[simp, grind =]
theorem mem_repDAGAssignment {U : Finset (RepVertex V)} {H : Subgraph (RepVertex V)} :
    H ∈ (repDAGAssignment V).assign U ↔ H ∈ dagSubgraphs U ∧ IsRepresentable U H := by
  rw [repDAGAssignment_def]
  exact @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _

end BaseDefs

/-- The outgoing subgraph $G(W)^\mathrm{out}_T$ equals the partial representation graph of the
restriction of `W` to `T`. -/
theorem outSubgraph_repGraph_eq_partialRepGraph {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)] {V : Q₀ → Type*} [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] {U T : Finset (RepVertex V)} (hTU : T ⊆ U) (W : RepOn V U) :
    (repGraph W).outSubgraph T =
      partialRepGraph (T := T) (U := U)
        (fun {a _} α u ↦ W.map α ⟨u.1, subset_iff_fiber_subset.1 hTU a u.2⟩) := by
  ext e <;> simp only [Subgraph.outSubgraph_verts, repGraph_verts, partialRepGraph_verts,
    Subgraph.mem_outSubgraph_edges, mem_repGraph_edges, mem_partialRepGraph_edges_of_subset hTU]
  exact ⟨fun ⟨⟨_, hW⟩, huT⟩ ↦ ⟨huT, hW⟩, fun ⟨huT, hW⟩ ↦ ⟨⟨hTU huT, hW⟩, huT⟩⟩

section SinkChar

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

theorem outSubgraph_repGraph_mem_repGraphsTo {U T : Finset (RepVertex V)} (hTU : T ⊆ U)
    (W : RepOn V U) :
    (repGraph W).outSubgraph T ∈ repGraphsTo U T U := by
  rw [outSubgraph_repGraph_eq_partialRepGraph hTU W, mem_repGraphsTo]
  exact ⟨hTU, Subset.rfl,
    fun {a _} α u ↦ W.map α ⟨u.1, subset_iff_fiber_subset.1 hTU a u.2⟩, rfl⟩

/-- When $\mathbf{U} \ge \mathbf{1}$, a graph `H` is representable on `U` iff
$H = G(W)^\mathrm{out}_T$ for some $W \in \mathrm{Rep}(Q, (U_a))$ and $T \subseteq U$. -/
theorem isRepresentable_iff_exists_repOn_outSubgraph {U : Finset (RepVertex V)}
    (hU : ∀ a : Q₀, 1 ≤ #(fiber U a)) (H : Subgraph (RepVertex V)) :
    IsRepresentable U H ↔
      ∃ (W : RepOn V U) (T : Finset (RepVertex V)),
        T ⊆ U ∧ H = (repGraph W).outSubgraph T := by
  constructor
  · rintro ⟨T, hTU, hH⟩
    obtain ⟨_, _, W₀, rfl⟩ := mem_repGraphsTo.1 hH
    choose d hd using fun b : Q₀ ↦ Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU b))
    let W : RepOn V U := ⟨fun {a b} α u ↦
      if huT : u.1 ∈ fiber T a then W₀ α ⟨u.1, huT⟩ else ⟨d b, hd b⟩⟩
    refine ⟨W, T, hTU, ?_⟩
    rw [outSubgraph_repGraph_eq_partialRepGraph hTU W]
    ext e <;> simp only [partialRepGraph_verts, mem_partialRepGraph_edges_of_subset hTU]
    exact exists_congr fun heT ↦ by simp only [W, dite_eq_left (mem_fiber.2 heT)]
  · rintro ⟨W, T, hTU, rfl⟩
    exact ⟨T, hTU, outSubgraph_repGraph_mem_repGraphsTo hTU W⟩

/-- If `Q₀` has no sinks and `H ∈ repGraphsTo U T S`, then `H.sinks = U \ T`. -/
theorem sinks_of_mem_repGraphsTo (hQ : IsSinkless Q₀) {U T S : Finset (RepVertex V)}
    {H : Subgraph (RepVertex V)} (hH : H ∈ repGraphsTo U T S) : H.sinks = U \ T := by
  obtain ⟨hTU, _, hverts, hedges, huniq⟩ := mem_repGraphsTo_iff.1 hH
  ext v; simp only [Subgraph.mem_sinks, hverts, Finset.mem_sdiff]
  refine ⟨fun ⟨hvU, hno⟩ ↦ ⟨hvU, fun hvT ↦ ?_⟩,
    fun ⟨hvU, hvT⟩ ↦ ⟨hvU, fun e he hl ↦ hvT (hl ▸ (hedges e he).1)⟩⟩
  obtain ⟨b, ⟨α⟩⟩ := hQ v.vertex
  obtain ⟨w, hw, _⟩ := huniq α ⟨v.elem, mem_fiber.2 hvT⟩
  exact hno ⟨⟨v.vertex, v.elem⟩, ⟨b, w.1⟩, α⟩ hw rfl

/-- Characterization of $\mathcal{D}_S(U)$ for sinkless quivers:
$H \in \mathcal{D}_S(U) \iff H$ is acyclic, $S \subseteq U$, and
$H \in \mathcal{R}_U((U \setminus S) \to U)$. -/
theorem mem_sinkSet_repDAGAssignment (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    {H : Subgraph (RepVertex V)} :
    H ∈ sinkSet (repDAGAssignment V) S U ↔
      H.IsAcyclic ∧ S ⊆ U ∧ H ∈ repGraphsTo U (U \ S) U := by
  rw [mem_sinkSet, mem_repDAGAssignment, mem_dagSubgraphs, isRepresentable_iff]
  constructor
  · rintro ⟨⟨⟨hacyc, _⟩, ⟨T, hTU, hrep⟩⟩, hsnk⟩
    have hT_snk := sinks_of_mem_repGraphsTo hQ hrep
    have hT_eq : T = U \ S := by rw [← hsnk, hT_snk, Finset.sdiff_sdiff_eq_self hTU]
    exact ⟨hacyc, by rw [← hsnk, hT_snk]; exact Finset.sdiff_subset, hT_eq ▸ hrep⟩
  · rintro ⟨hacyc, hSU, hrep⟩
    have hsnk : H.sinks = U \ (U \ S) := sinks_of_mem_repGraphsTo hQ hrep
    rw [Finset.sdiff_sdiff_eq_self hSU] at hsnk
    exact ⟨⟨⟨hacyc, Subgraph.onSet_iff.2 (mem_repGraphsTo_iff.1 hrep).2.2.1⟩,
      ⟨U \ S, Finset.sdiff_subset, hrep⟩⟩, hsnk⟩

/-- Equality $\mathcal{D}_{U \setminus T}(U) = \mathcal{D}(U) \cap \mathcal{R}_U(T \to U)$
for `T ⊆ U`. -/
theorem mem_sinkSet_sdiff_repDAGAssignment (hQ : IsSinkless Q₀) {T U : Finset (RepVertex V)}
    (hTU : T ⊆ U) {H : Subgraph (RepVertex V)} :
    H ∈ sinkSet (repDAGAssignment V) (U \ T) U ↔
      H ∈ (repDAGAssignment V).assign U ∧ H ∈ repGraphsTo U T U := by
  rw [mem_sinkSet_repDAGAssignment hQ, Finset.sdiff_sdiff_eq_self hTU, mem_repDAGAssignment,
    mem_dagSubgraphs, isRepresentable_iff]
  exact ⟨fun ⟨ha, _, hr⟩ ↦ ⟨⟨⟨ha, Subgraph.onSet_iff.2 (mem_repGraphsTo_iff.1 hr).2.2.1⟩,
      ⟨T, hTU, hr⟩⟩, hr⟩, fun ⟨⟨⟨ha, _⟩, _⟩, hr⟩ ↦ ⟨ha, Finset.sdiff_subset, hr⟩⟩

end SinkChar

end RepresentableGraphs

/-! ### Decomposition of Stabilizing Representations (Lemma `lem:representations_decompose`) -/

section StabilizingRepDecomposition

section Helpers

private def glueRepOn {Q₀ : Type*} [DecidableEq Q₀] [Quiver Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (W₁ : PartialRepMap V (U \ S) U)
    (W' : RepOn V S) : RepOn V U where
  map {a b} α u :=
    if huS : u.1 ∈ fiber S a then
      ⟨(W'.map α ⟨u.1, huS⟩).1, subset_iff_fiber_subset.1 hSU b (W'.map α ⟨u.1, huS⟩).2⟩
    else W₁ α ⟨u.1, (fiber_sdiff U S a).symm ▸ Finset.mem_sdiff.2 ⟨u.2, huS⟩⟩

private lemma restrict_repGraph_eq {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] {V : Q₀ → Type*} [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] {U S : Finset (RepVertex V)} (hSU : S ⊆ U) {W : RepOn V U}
    (hclosed : IsClosedUnder S W) :
    (repGraph W).restrict S = repGraph
      (⟨fun {a _} α u ↦
        ⟨(W.map α ⟨u.1, subset_iff_fiber_subset.1 hSU a u.2⟩).1,
         hclosed α ⟨u.1, subset_iff_fiber_subset.1 hSU a u.2⟩ u.2⟩⟩ : RepOn V S) := by
  ext e <;> simp only [Subgraph.restrict_verts, repGraph_verts, Subgraph.mem_restrict_edges,
    mem_repGraph_edges]
  exact ⟨fun ⟨⟨_, hW⟩, huS, _⟩ ↦ ⟨huS, hW⟩, fun ⟨huS, hW⟩ ↦ ⟨⟨hSU huS, hW⟩, huS,
    mem_fiber.1 (hW ▸ hclosed e.hom ⟨e.left.elem, mem_fiber.2 (hSU huS)⟩ (mem_fiber.2 huS))⟩⟩

private lemma isClosedUnder_glueRepOn {Q₀ : Type*} [DecidableEq Q₀] [Quiver Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (W₁ : PartialRepMap V (U \ S) U)
    (W' : RepOn V S) : IsClosedUnder S (glueRepOn hSU W₁ W') := by
  intro a b α u huS; simp only [glueRepOn, dite_eq_left huS]; exact (W'.map α ⟨u.1, huS⟩).2

private lemma repGraph_glueRepOn {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (W₁ : PartialRepMap V (U \ S) U)
    (W' : RepOn V S) :
    repGraph (glueRepOn hSU W₁ W') = (partialRepGraph W₁).disjointUnion (repGraph W') := by
  ext e <;> simp only [repGraph_verts, Subgraph.disjointUnion_verts, partialRepGraph_verts,
    Finset.union_eq_left.2 hSU, mem_repGraph_edges, Subgraph.disjointUnion_edges,
    Finset.mem_union, mem_partialRepGraph_edges_of_subset Finset.sdiff_subset]
  by_cases heS : e.left ∈ S
  · simp only [glueRepOn, dite_eq_left (mem_fiber.2 heS)]
    exact ⟨fun ⟨_, h⟩ ↦ Or.inr ⟨heS, h⟩, fun h ↦ h.elim
      (fun ⟨h1, _⟩ ↦ False.elim ((Finset.mem_sdiff.1 h1).2 heS)) fun ⟨_, h2⟩ ↦ ⟨hSU heS, h2⟩⟩
  · have hnf : e.left.elem ∉ fiber S e.left.vertex := fun h ↦ heS (mem_fiber.1 h)
    simp only [glueRepOn, dite_eq_right hnf]
    exact ⟨fun ⟨heU, h⟩ ↦ Or.inl ⟨Finset.mem_sdiff.2 ⟨heU, heS⟩, h⟩, fun h ↦ h.elim
      (fun ⟨h1, h2⟩ ↦ ⟨Finset.sdiff_subset h1, h2⟩) fun ⟨h1, _⟩ ↦ False.elim (heS h1)⟩

private lemma outSubgraph_disjointUnion_of_edges {Q₀ : Type*} [DecidableEq Q₀] [Quiver Q₀]
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] {V : Q₀ → Type*} [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) {H H' : Subgraph (RepVertex V)}
    (hHv : H.verts = U) (hH'v : H'.verts = S) (hHe : ∀ e ∈ H.edges, e.left ∈ U \ S) :
    (H.disjointUnion H').outSubgraph (U \ S) = H := by
  ext e <;> simp only [Subgraph.outSubgraph_verts, Subgraph.disjointUnion_verts, hHv, hH'v,
    Finset.union_eq_left.2 hSU, Subgraph.mem_outSubgraph_edges, Subgraph.disjointUnion_edges,
    Finset.mem_union]
  exact ⟨fun ⟨h, heD⟩ ↦ h.elim id fun heH' ↦
      False.elim ((Finset.mem_sdiff.1 heD).2 (hH'v ▸ H'.src_mem e heH')),
    fun heH ↦ ⟨Or.inl heH, hHe e heH⟩⟩

private lemma restrict_disjointUnion_of_edges {Q₀ : Type*} [DecidableEq Q₀] [Quiver Q₀]
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] {V : Q₀ → Type*} [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} {H H' : Subgraph (RepVertex V)}
    (hH'v : H'.verts = S) (hHe : ∀ e ∈ H.edges, e.left ∈ U \ S) :
    (H.disjointUnion H').restrict S = H' := by
  ext e <;> simp only [Subgraph.restrict_verts, hH'v, Subgraph.mem_restrict_edges,
    Subgraph.disjointUnion_edges, Finset.mem_union]
  exact ⟨fun ⟨h, heS, _⟩ ↦ h.elim
      (fun heH ↦ False.elim ((Finset.mem_sdiff.1 (hHe e heH)).2 heS)) id,
    fun heH' ↦ ⟨Or.inr heH', hH'v ▸ H'.src_mem e heH', hH'v ▸ H'.tgt_mem e heH'⟩⟩

end Helpers

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- The finite set $\{G(W) : W \in \mathrm{EC}_S(U)\}$ of representation graphs
stabilizing in `S`. -/
noncomputable def stabilizingRepGraphs (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (S U : Finset (RepVertex V)) : Finset (Subgraph (RepVertex V)) :=
  (stabilizingReps V S U).image repGraph

theorem stabilizingRepGraphs_def (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (S U : Finset (RepVertex V)) :
    stabilizingRepGraphs V S U = (stabilizingReps V S U).image repGraph := rfl

@[simp, grind =]
theorem mem_stabilizingRepGraphs {S U : Finset (RepVertex V)} {H : Subgraph (RepVertex V)} :
    H ∈ stabilizingRepGraphs V S U ↔
      ∃ W ∈ stabilizingReps V S U, repGraph W = H := by
  rw [stabilizingRepGraphs_def, Finset.mem_image]

/-- Canonical bijection $\mathrm{EC}_S(U) \simeq \{G(W) : W \in \mathrm{EC}_S(U)\}$. -/
noncomputable def stabilizingRepsEquivRepGraphs (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (S U : Finset (RepVertex V)) :
    ↥(stabilizingReps V S U) ≃ ↥(stabilizingRepGraphs V S U) :=
  Equiv.ofBijective
    (fun W ↦ ⟨repGraph W.1, mem_stabilizingRepGraphs.2 ⟨W.1, W.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (repGraph_injective (congrArg Subtype.val h)),
     fun ⟨_, hH⟩ ↦ let ⟨W, hW, h⟩ := mem_stabilizingRepGraphs.1 hH; ⟨⟨W, hW⟩, Subtype.ext h⟩⟩

@[simp]
theorem stabilizingRepsEquivRepGraphs_apply (S U : Finset (RepVertex V))
    (W : ↥(stabilizingReps V S U)) :
    (stabilizingRepsEquivRepGraphs V S U W).1 = repGraph W.1 := rfl

@[simp]
theorem repGraph_stabilizingRepsEquivRepGraphs_symm_apply (S U : Finset (RepVertex V))
    (H : ↥(stabilizingRepGraphs V S U)) :
    repGraph ((stabilizingRepsEquivRepGraphs V S U).symm H).1 = H.1 :=
  congrArg Subtype.val ((stabilizingRepsEquivRepGraphs V S U).apply_symm_apply H)

private lemma repGraph_eq_disjointUnion_of_stabilizing {S U : Finset (RepVertex V)} (hSU : S ⊆ U)
    {W : RepOn V U} (hW : W ∈ stabilizingReps V S U) :
    repGraph W = ((repGraph W).outSubgraph (U \ S)).disjointUnion ((repGraph W).restrict S) := by
  have htfae := (Subgraph.isSuccessorClosed_tfae
    (show S ⊆ (repGraph W).verts by rw [repGraph_verts]; exact hSU)).out 1 3
  rw [repGraph_verts] at htfae
  exact htfae.1 (mem_stabilizingReps_iff_repGraph.1 hW).1

private lemma exists_stabilizing_of_sink_and_rep (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) {H H' : Subgraph (RepVertex V)}
    (hH : H ∈ sinkSet (repDAGAssignment V) S U) (hH' : H' ∈ repGraphs S) :
    ∃ W ∈ stabilizingReps V S U,
      (repGraph W).outSubgraph (U \ S) = H ∧ (repGraph W).restrict S = H' := by
  obtain ⟨hHacyc, _, hHrep⟩ := (mem_sinkSet_repDAGAssignment hQ).1 hH
  have hHspec := mem_repGraphsTo_iff.1 hHrep
  have hH'spec := mem_repGraphsTo_iff.1 (repGraphs_def S ▸ hH')
  obtain ⟨_, hUU, W₁, hW₁⟩ := mem_repGraphsTo.1 hHrep
  obtain ⟨W', hW'⟩ := mem_repGraphs.1 hH'
  let W₁' : PartialRepMap V (U \ S) U :=
    fun α u ↦ ⟨(W₁ α u).1, mem_fiber.2 (hUU (mem_fiber.1 (W₁ α u).2))⟩
  let X := glueRepOn hSU W₁' W'
  have hX : repGraph X = H.disjointUnion H' := by rw [repGraph_glueRepOn hSU W₁' W', ← hW₁, hW']
  have hX_sc := isClosedUnder_iff_isSuccessorClosed.1 (isClosedUnder_glueRepOn hSU W₁' W')
  have hX_out : (repGraph X).outSubgraph (U \ S) = H :=
    hX ▸ outSubgraph_disjointUnion_of_edges hSU hHspec.2.2.1 hH'spec.2.2.1
      fun e he ↦ (hHspec.2.2.2.1 e he).1
  have hX_res : (repGraph X).restrict S = H' :=
    hX ▸ restrict_disjointUnion_of_edges hH'spec.2.2.1 fun e he ↦ (hHspec.2.2.2.1 e he).1
  exact ⟨X, mem_stabilizingReps_iff_repGraph.2 ⟨hX_sc,
    (Subgraph.isAcyclic_outSubgraph_iff_walks_eventually_in hX_sc).1 (by
      rw [repGraph_verts, hX_out]; exact hHacyc)⟩, hX_out, hX_res⟩

/-- **Lemma (`\label{lem:representations_decompose}`, representation form)**:
When `Q₀` has no sinks and `S ⊆ U`,
$\mathrm{EC}_S(U) \simeq \mathcal{D}_S(U) \times \mathcal{R}(S)$. -/
noncomputable def stabilizingRepsDecomposeEquiv (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    ↥(stabilizingReps V S U) ≃ ↥(sinkSet (repDAGAssignment V) S U) × ↥(repGraphs S) :=
  Equiv.ofBijective
    (fun W ↦
      have hstab := mem_stabilizingReps_iff_repGraph.1 W.2
      have hacyc : ((repGraph W.1).outSubgraph (U \ S)).IsAcyclic := by
        simpa only [repGraph_verts] using
          (Subgraph.isAcyclic_outSubgraph_iff_walks_eventually_in hstab.1).2 hstab.2
      ⟨⟨(repGraph W.1).outSubgraph (U \ S), (mem_sinkSet_repDAGAssignment hQ).2
          ⟨hacyc, hSU, outSubgraph_repGraph_mem_repGraphsTo Finset.sdiff_subset W.1⟩⟩,
        ⟨(repGraph W.1).restrict S, by
          rw [restrict_repGraph_eq hSU (isClosedUnder_iff_isSuccessorClosed.2 hstab.1)]
          exact repGraph_mem_repGraphs _⟩⟩)
    ⟨fun W₁ W₂ heq ↦ Subtype.ext <| repGraph_injective <| by
      have h1 : (repGraph W₁.1).outSubgraph (U \ S) = (repGraph W₂.1).outSubgraph (U \ S) :=
        congrArg (fun q ↦ q.1.1) heq
      have h2 : (repGraph W₁.1).restrict S = (repGraph W₂.1).restrict S :=
        congrArg (fun q ↦ q.2.1) heq
      rw [repGraph_eq_disjointUnion_of_stabilizing hSU W₁.2,
        repGraph_eq_disjointUnion_of_stabilizing hSU W₂.2, h1, h2],
     fun ⟨⟨_, hH⟩, ⟨_, hH'⟩⟩ ↦ by
      obtain ⟨X, hX, h1, h2⟩ := exists_stabilizing_of_sink_and_rep hQ hSU hH hH'
      exact ⟨⟨X, hX⟩, Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩⟩

@[simp]
theorem stabilizingRepsDecomposeEquiv_apply_fst (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (W : ↥(stabilizingReps V S U)) :
    (stabilizingRepsDecomposeEquiv hQ hSU W).1.1 = (repGraph W.1).outSubgraph (U \ S) := rfl

@[simp]
theorem stabilizingRepsDecomposeEquiv_apply_snd (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (W : ↥(stabilizingReps V S U)) :
    (stabilizingRepsDecomposeEquiv hQ hSU W).2.1 = (repGraph W.1).restrict S := rfl

@[simp]
theorem repGraph_stabilizingRepsDecomposeEquiv_symm_apply (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U)
    (p : ↥(sinkSet (repDAGAssignment V) S U) × ↥(repGraphs S)) :
    repGraph ((stabilizingRepsDecomposeEquiv hQ hSU).symm p).1 = p.1.1.disjointUnion p.2.1 := by
  have h1 := congrArg (fun q ↦ q.1.1) ((stabilizingRepsDecomposeEquiv hQ hSU).apply_symm_apply p)
  have h2 := congrArg (fun q ↦ q.2.1) ((stabilizingRepsDecomposeEquiv hQ hSU).apply_symm_apply p)
  simp only [stabilizingRepsDecomposeEquiv_apply_fst,
    stabilizingRepsDecomposeEquiv_apply_snd] at h1 h2
  rw [repGraph_eq_disjointUnion_of_stabilizing hSU
    ((stabilizingRepsDecomposeEquiv hQ hSU).symm p).2, h1, h2]

/-- **Lemma (`\label{lem:representations_decompose}`, subgraph form)**:
$\{G(W) : W \in \mathrm{EC}_S(U)\} \simeq \mathcal{D}_S(U) \times \mathcal{R}(S)$. -/
noncomputable def stabilizingRepGraphsDecomposeEquiv (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    ↥(stabilizingRepGraphs V S U) ≃
      ↥(sinkSet (repDAGAssignment V) S U) × ↥(repGraphs S) :=
  (stabilizingRepsEquivRepGraphs V S U).symm.trans (stabilizingRepsDecomposeEquiv hQ hSU)

@[simp]
theorem stabilizingRepGraphsDecomposeEquiv_apply_fst (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (H : ↥(stabilizingRepGraphs V S U)) :
    (stabilizingRepGraphsDecomposeEquiv hQ hSU H).1.1 = H.1.outSubgraph (U \ S) := by
  simp [stabilizingRepGraphsDecomposeEquiv]

@[simp]
theorem stabilizingRepGraphsDecomposeEquiv_apply_snd (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) (H : ↥(stabilizingRepGraphs V S U)) :
    (stabilizingRepGraphsDecomposeEquiv hQ hSU H).2.1 = H.1.restrict S := by
  simp [stabilizingRepGraphsDecomposeEquiv]

@[simp]
theorem stabilizingRepGraphsDecomposeEquiv_symm_apply (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U)
    (p : ↥(sinkSet (repDAGAssignment V) S U) × ↥(repGraphs S)) :
    ((stabilizingRepGraphsDecomposeEquiv hQ hSU).symm p).1 = p.1.1.disjointUnion p.2.1 := by
  simp [stabilizingRepGraphsDecomposeEquiv]

/-- **Lemma (`\label{lem:representations_decompose}`, weight identity)**:
$\sum_{W \in \mathrm{EC}_S(U)} w(G(W)) = w(\mathcal{D}_S(U)) \, w(\mathcal{R}(S))$. -/
theorem setWeight_stabilizingReps_eq_mul (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    ∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W) =
      setWeight (sinkSet (repDAGAssignment V) S U) * setWeight (repGraphs S) := by
  rw [setWeight_def, setWeight_def, Finset.sum_mul_sum,
    ← Finset.sum_coe_sort (stabilizingReps V S U),
    ← Finset.sum_coe_sort (sinkSet (repDAGAssignment V) S U)]
  simp_rw [← Finset.sum_coe_sort (repGraphs S)]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (stabilizingRepsDecomposeEquiv hQ hSU).symm _ _ fun p ↦ ?_).symm
  rw [repGraph_stabilizingRepsDecomposeEquiv_symm_apply]
  have hp1 := (mem_repGraphsTo_iff.1 ((mem_sinkSet_repDAGAssignment hQ).1 p.1.2).2.2).2.2.2.1
  have hp2_mem : p.2.1 ∈ repGraphsTo S S S := by rw [← repGraphs_def]; exact p.2.2
  have hp2 := (mem_repGraphsTo_iff.1 hp2_mem).2.2.2.1
  exact (graphWeight_disjointUnion (Finset.disjoint_left.2 fun e h1 h2 ↦
    (Finset.mem_sdiff.1 (hp1 e h1).1).2 (hp2 e h2).1)).symm

theorem setWeight_stabilizingRepGraphs (S U : Finset (RepVertex V)) :
    setWeight (stabilizingRepGraphs V S U) =
      ∑ W ∈ stabilizingReps V S U, graphWeight (repGraph W) := by
  rw [setWeight_def, stabilizingRepGraphs_def,
    Finset.sum_image (fun _ _ _ _ h ↦ repGraph_injective h)]

theorem card_stabilizingReps (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    #(stabilizingReps V S U) =
      #(sinkSet (repDAGAssignment V) S U) * #(repGraphs S) := by
  rw [← Fintype.card_coe, Fintype.card_congr (stabilizingRepsDecomposeEquiv hQ hSU),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]

end StabilizingRepDecomposition

/-! ### Source-Factorizability of `repDAGAssignment` (Lemma `EC_is_source_factorizable`) -/

section RepDAGSourceFactorizable

private lemma isAcyclic_of_edges_to_sdiff {V' : Type*} [Quiver V'] [DecidableEq V']
    {T U : Finset V'} {H : Subgraph V'} (hHe : ∀ e ∈ H.edges, e.left ∈ T ∧ e.right ∈ U \ T) :
    H.IsAcyclic := by
  refine Subgraph.isAcyclic_iff_bounded_walks.2 ⟨1, fun u v p ↦ ?_⟩
  match p with
  | .nil | .cons .nil _ => simp
  | .cons (.cons _ e₂) e₁ =>
    have hr := (hHe e₂.1 e₂.2.1).2
    rw [e₂.2.2.2.trans e₁.2.2.1.symm] at hr
    exact False.elim ((Finset.mem_sdiff.1 hr).2 (hHe e₁.1 e₁.2.1).1)

private lemma disjointUnion_walk_in_right {V' : Type*} [Quiver V'] [DecidableEq V']
    [∀ a b : V', DecidableEq (a ⟶ b)] {T U : Finset V'} {H' H : Subgraph V'}
    (hH'e : ∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) (hHv : H.verts = U \ T)
    {na nb : Subgraph.Node (H'.disjointUnion H)} (q : Quiver.Path na nb)
    (ha : na.val ∈ U \ T) :
    nb.val ∈ U \ T ∧ ∃ qH : H.Walk na.val nb.val, qH.length = q.length := by
  induction q with
  | nil => exact ⟨ha, .nil, rfl⟩
  | cons q' e ih =>
    obtain ⟨hx, qH, hqH⟩ := ih
    have he_mem : e.1 ∈ H.edges :=
      (Finset.mem_union.1 (Subgraph.disjointUnion_edges H' H ▸ e.2.1)).elim
        (fun he' ↦ False.elim ((Finset.mem_sdiff.1 hx).2 (e.2.2.1 ▸ (hH'e e.1 he').1))) id
    exact ⟨e.2.2.2 ▸ hHv ▸ H.tgt_mem e.1 he_mem,
      Quiver.Path.cons qH ⟨e.1, he_mem, e.2.2⟩, by simp [hqH]⟩

private lemma disjointUnion_isAcyclic_of_edges_to_sdiff {V' : Type*} [Quiver V'] [DecidableEq V']
    [∀ a b : V', DecidableEq (a ⟶ b)] {T U : Finset V'} {H' H : Subgraph V'}
    (hH'e : ∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T)
    (hHv : H.verts = U \ T) (hHa : H.IsAcyclic) :
    (H'.disjointUnion H).IsAcyclic := by
  intro v p; cases p with
  | nil => rfl
  | @cons w _ q_init e_last =>
    exfalso
    have hv_eq : v = e_last.1.right := e_last.2.2.2.symm
    have hv_sdiff : v ∈ U \ T := hv_eq ▸
      (Finset.mem_union.1 (Subgraph.disjointUnion_edges H' H ▸ e_last.2.1)).elim
        (fun he' ↦ (hH'e e_last.1 he').2) (fun he ↦ hHv ▸ H.tgt_mem e_last.1 he)
    obtain ⟨_, qH, hqH⟩ := disjointUnion_walk_in_right hH'e hHv (q_init.cons e_last) hv_sdiff
    have h0 := hHa v qH; simp only [Quiver.Path.length_cons] at hqH; omega

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

private lemma edgeless_mem_repDAGAssignment (U : Finset (RepVertex V)) :
    Subgraph.edgeless U ∈ (repDAGAssignment V).assign U :=
  mem_repDAGAssignment.2 ⟨edgeless_mem_dagSubgraphs U, ⟨∅, Finset.empty_subset U,
    mem_repGraphsTo_iff.2 ⟨Finset.empty_subset U, Subset.rfl, Subgraph.edgeless_verts U,
      fun _ he ↦ False.elim (Finset.notMem_empty _ (Subgraph.edgeless_edges U ▸ he)),
      fun _ u ↦ False.elim (Finset.notMem_empty _ (mem_fiber.1 u.2))⟩⟩⟩

private lemma restrict_sdiff_mem_repDAGAssignment {T U : Finset (RepVertex V)}
    {H : Subgraph (RepVertex V)} (hH : H ∈ nonSinkSourceSet (repDAGAssignment V) T U) :
    H.restrict (U \ T) ∈ (repDAGAssignment V).assign (U \ T) := by
  obtain ⟨hHU, hT⟩ := mem_nonSinkSourceSet.1 hH
  obtain ⟨hHdag, S, hSU, hSrep⟩ := mem_repDAGAssignment.1 hHU
  obtain ⟨_, _, _, hHedges, hHuniq⟩ := mem_repGraphsTo_iff.1 hSrep
  have hacyc : (H.restrict (U \ T)).IsAcyclic :=
    (mem_dagSubgraphs.1 hHdag).1.anti fun _ he ↦ (Subgraph.mem_restrict_edges.1 he).1
  refine mem_repDAGAssignment.2 ⟨mem_dagSubgraphs.2 ⟨hacyc, Subgraph.restrict_verts H _⟩,
    ⟨S \ T, Finset.sdiff_subset_sdiff hSU Subset.rfl, mem_repGraphsTo_iff.2
      ⟨Finset.sdiff_subset_sdiff hSU Subset.rfl, Subset.rfl, Subgraph.restrict_verts H _,
        fun e he ↦ ?_, fun {a b} α u ↦ ?_⟩⟩⟩
  · obtain ⟨heH, heL, heR⟩ := Subgraph.mem_restrict_edges.1 he
    exact ⟨Finset.mem_sdiff.2 ⟨(hHedges e heH).1, (Finset.mem_sdiff.1 heL).2⟩, heR⟩
  · obtain ⟨huS, huT⟩ := Finset.mem_sdiff.1 (mem_fiber.1 u.2)
    obtain ⟨v, hv, hv_uniq⟩ := hHuniq α ⟨u.1, mem_fiber.2 huS⟩
    have hv_not_T : (⟨b, v.1⟩ : RepVertex V) ∉ T := fun hvT ↦
      (Subgraph.mem_sources.1 (Finset.sdiff_subset (hT hvT))).2 _ hv rfl
    refine ⟨⟨v.1, mem_fiber.2 (Finset.mem_sdiff.2 ⟨mem_fiber.1 v.2, hv_not_T⟩)⟩,
      Subgraph.mem_restrict_edges.2 ⟨hv, Finset.mem_sdiff.2 ⟨hSU huS, huT⟩,
        Finset.mem_sdiff.2 ⟨mem_fiber.1 v.2, hv_not_T⟩⟩, fun v' hv' ↦ ?_⟩
    have hval := congrArg Subtype.val
      (hv_uniq ⟨v'.1, mem_fiber.2 (Finset.sdiff_subset (mem_fiber.1 v'.2))⟩
        (Subgraph.mem_restrict_edges.1 hv').1)
    exact Subtype.ext hval

/-- **Lemma**:
When `Q₀` has no sinks, `T ⊆ U`, and $H \in \mathcal{D}(U \setminus T)$, the attaching set
$\mathcal{A}_H(T, U)$ equals $\mathcal{R}_U(T \to U \setminus T)$. -/
theorem attachingSetAt_repDAGAssignment_eq (hQ : IsSinkless Q₀)
    {T U : Finset (RepVertex V)} (hTU : T ⊆ U) {H : Subgraph (RepVertex V)}
    (hH : H ∈ (repDAGAssignment V).assign (U \ T)) :
    attachingSetAt (repDAGAssignment V) H T U = repGraphsTo U T (U \ T) := by
  obtain ⟨hHdag, S, hSsub, hSrep⟩ := mem_repDAGAssignment.1 hH
  obtain ⟨hHacyc, _⟩ := mem_dagSubgraphs.1 hHdag
  obtain ⟨_, _, hHv, hHe, hHuniq⟩ := mem_repGraphsTo_iff.1 hSrep
  ext H'
  rw [mem_attachingSetAt, mem_dagSubgraphs, mem_nonSinkSourceSet, mem_repDAGAssignment,
    mem_dagSubgraphs, isRepresentable_iff]
  constructor
  · rintro ⟨⟨_, hH'on⟩, hH'e, ⟨_, S', _, hBrep⟩, hBnss⟩
    have hBsnk := sinks_of_mem_repGraphsTo hQ hBrep
    have hTS' : T ⊆ S' := fun u huT ↦ by
      have hns := (Finset.mem_sdiff.1 (hBnss huT)).2
      rw [hBsnk, Finset.mem_sdiff] at hns; push Not at hns; exact hns (hTU huT)
    obtain ⟨_, _, _, _, hBuniq⟩ := mem_repGraphsTo_iff.1 hBrep
    rw [mem_repGraphsTo_iff]
    refine ⟨hTU, Finset.sdiff_subset, Subgraph.onSet_iff.1 hH'on, hH'e, fun {a b} α u ↦ ?_⟩
    obtain ⟨v, hvB, hvB_uniq⟩ := hBuniq α ⟨u.1, mem_fiber.2 (hTS' (mem_fiber.1 u.2))⟩
    rw [Subgraph.disjointUnion_edges, Finset.mem_union] at hvB
    have hv_H' : (⟨⟨a, u.1⟩, ⟨b, v.1⟩, α⟩ : Quiver.Total (RepVertex V)) ∈ H'.edges :=
      hvB.elim id fun h2 ↦
        False.elim ((Finset.mem_sdiff.1 (hHv ▸ H.src_mem _ h2)).2 (mem_fiber.1 u.2))
    refine ⟨⟨v.1, mem_fiber.2 (hH'e _ hv_H').2⟩, hv_H', fun v' hv' ↦ ?_⟩
    have hval := congrArg Subtype.val (hvB_uniq
      ⟨v'.1, mem_fiber.2 (Finset.sdiff_subset (mem_fiber.1 v'.2))⟩
      (Subgraph.disjointUnion_edges H' H ▸ Finset.mem_union_left _ hv'))
    exact Subtype.ext hval
  · intro hH'
    obtain ⟨_, _, hH'v, hH'e, hH'uniq⟩ := mem_repGraphsTo_iff.1 hH'
    have hBv : (H'.disjointUnion H).verts = U := by
      rw [Subgraph.disjointUnion_verts, hH'v, hHv, Finset.union_eq_left.2 Finset.sdiff_subset]
    have hBrep : H'.disjointUnion H ∈ repGraphsTo U (T ∪ S) U := by
      rw [mem_repGraphsTo_iff]
      refine ⟨Finset.union_subset hTU (hSsub.trans Finset.sdiff_subset), Subset.rfl, hBv,
        fun e he ↦ ?_, fun {a b} α u ↦ ?_⟩
      · rw [Subgraph.disjointUnion_edges, Finset.mem_union] at he
        exact he.elim
          (fun h1 ↦ ⟨Finset.mem_union_left _ (hH'e e h1).1, Finset.sdiff_subset (hH'e e h1).2⟩)
          (fun h2 ↦ ⟨Finset.mem_union_right _ (hHe e h2).1, Finset.sdiff_subset (hHe e h2).2⟩)
      · have hu_un : u.1 ∈ fiber T a ∪ fiber S a := fiber_union T S a ▸ u.2
        rcases Finset.mem_union.1 hu_un with huT | huS
        · obtain ⟨v, hv, hv_uniq⟩ := hH'uniq α ⟨u.1, huT⟩
          refine ⟨⟨v.1, mem_fiber.2 (Finset.sdiff_subset (mem_fiber.1 v.2))⟩,
            Subgraph.disjointUnion_edges H' H ▸ Finset.mem_union_left _ hv, fun v' hv' ↦ ?_⟩
          rw [Subgraph.disjointUnion_edges, Finset.mem_union] at hv'
          rcases hv' with h1 | h2
          · have hval := congrArg Subtype.val (hv_uniq ⟨v'.1, mem_fiber.2 (hH'e _ h1).2⟩ h1)
            exact Subtype.ext hval
          · exact False.elim ((Finset.mem_sdiff.1 (hHv ▸ H.src_mem _ h2)).2 (mem_fiber.1 huT))
        · obtain ⟨v, hv, hv_uniq⟩ := hHuniq α ⟨u.1, huS⟩
          refine ⟨⟨v.1, mem_fiber.2 (Finset.sdiff_subset (mem_fiber.1 v.2))⟩,
            Subgraph.disjointUnion_edges H' H ▸ Finset.mem_union_right _ hv, fun v' hv' ↦ ?_⟩
          rw [Subgraph.disjointUnion_edges, Finset.mem_union] at hv'
          rcases hv' with h1 | h2
          · exact False.elim ((Finset.mem_sdiff.1 (hSsub (mem_fiber.1 huS))).2 (hH'e _ h1).1)
          · have hval := congrArg Subtype.val (hv_uniq ⟨v'.1, mem_fiber.2 (hHe _ h2).2⟩ h2)
            exact Subtype.ext hval
    refine ⟨⟨isAcyclic_of_edges_to_sdiff hH'e, Subgraph.onSet_iff.2 hH'v⟩, hH'e,
      ⟨⟨disjointUnion_isAcyclic_of_edges_to_sdiff hH'e hHv hHacyc, Subgraph.onSet_iff.2 hBv⟩,
        ⟨T ∪ S, Finset.union_subset hTU (hSsub.trans Finset.sdiff_subset), hBrep⟩⟩,
      fun u huT ↦ Subgraph.mem_nonSinkSources.2 ⟨hBv ▸ hTU huT, fun e he hright ↦ ?_, ?_⟩⟩
    · rw [Subgraph.disjointUnion_edges, Finset.mem_union] at he
      exact he.elim
        (fun h1 ↦ (Finset.mem_sdiff.1 (hH'e e h1).2).2 (hright ▸ huT))
        (fun h2 ↦ (Finset.mem_sdiff.1 (hHv ▸ H.tgt_mem e h2)).2 (hright ▸ huT))
    · obtain ⟨b, ⟨α⟩⟩ := hQ u.vertex
      obtain ⟨v, hv, _⟩ := hH'uniq α ⟨u.elem, mem_fiber.2 huT⟩
      exact ⟨⟨⟨u.vertex, u.elem⟩, ⟨b, v.1⟩, α⟩,
        Subgraph.disjointUnion_edges H' H ▸ Finset.mem_union_left _ hv, rfl⟩

/-- When `Q₀` has no sinks, the representable DAG assignment `repDAGAssignment V` is
source-factorizable. -/
theorem isSourceFactorizable_repDAGAssignment (hQ : IsSinkless Q₀) :
    IsSourceFactorizable (repDAGAssignment V) where
  leaf_deletion _ _ hH := restrict_sdiff_mem_repDAGAssignment hH
  dag_independence hTU H₁ hH₁ H₂ hH₂ := by
    rw [attachingSetAt_repDAGAssignment_eq hQ hTU hH₁,
      attachingSetAt_repDAGAssignment_eq hQ hTU hH₂]
  nontriviality U := edgeless_mem_repDAGAssignment U

/-- For `T ⊆ U` and sinkless `Q₀`, $\mathcal{A}(T, U) = \mathcal{R}_U(T \to U \setminus T)$. -/
theorem attachingSet_repDAGAssignment_eq (hQ : IsSinkless Q₀)
    {T U : Finset (RepVertex V)} (hTU : T ⊆ U) :
    attachingSet (repDAGAssignment V) T U = repGraphsTo U T (U \ T) := by
  rw [attachingSet_def]
  exact attachingSetAt_repDAGAssignment_eq hQ hTU
    ((isSourceFactorizable_repDAGAssignment hQ).nontriviality (U \ T))

end RepDAGSourceFactorizable

/-! ### Edge-Variable Weights and Cardinalities -/

section EdgeVariableWeights

private lemma repVertex_elem_heq {Q₀ : Type*} {V : Q₀ → Type*} {a b : Q₀} {x : V a} {y : V b}
    (h : (⟨a, x⟩ : RepVertex V) = ⟨b, y⟩) : HEq x y := by cases h; rfl

private lemma quiverTotal_hom_heq {Q₀ : Type*} [Quiver Q₀] {V : Q₀ → Type*}
    {A B C D : RepVertex V} {α : A ⟶ B} {β : C ⟶ D}
    (h : (⟨A, B, α⟩ : Quiver.Total (RepVertex V)) = ⟨C, D, β⟩) :
    A.vertex = C.vertex ∧ B.vertex = D.vertex ∧ HEq α β := by cases h; exact ⟨rfl, rfl, HEq.rfl⟩

section EdgeLabeledHomSection

variable {Q₀ : Type*} [DecidableEq Q₀] [Quiver Q₀] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- The `e`-labeled graph $f^{(\alpha)}$ on `U` associated to `f : T_{e.left} → S_{e.right}`. -/
def edgeLabeledGraph (U : Finset (RepVertex V)) {T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) (e : Quiver.Total Q₀)
    (f : ↥(fiber T e.left) → ↥(fiber S e.right)) : Subgraph (RepVertex V) where
  verts := U
  edges := (fiber T e.left).attach.image fun u ↦
    (⟨⟨e.left, u.1⟩, ⟨e.right, (f u).1⟩, e.hom⟩ : Quiver.Total (RepVertex V))
  src_mem _ he' := let ⟨u, _, h⟩ := Finset.mem_image.1 he'; h ▸ hTU (mem_fiber.1 u.2)
  tgt_mem _ he' := let ⟨u, _, h⟩ := Finset.mem_image.1 he'; h ▸ hSU (mem_fiber.1 (f u).2)

@[simp] theorem edgeLabeledGraph_verts (U : Finset (RepVertex V)) {T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) (e : Quiver.Total Q₀)
    (f : ↥(fiber T e.left) → ↥(fiber S e.right)) :
    (edgeLabeledGraph U hTU hSU e f).verts = U := rfl

theorem mem_edgeLabeledGraph_edges {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U)
    (e : Quiver.Total Q₀) (f : ↥(fiber T e.left) → ↥(fiber S e.right))
    {e' : Quiver.Total (RepVertex V)} :
    e' ∈ (edgeLabeledGraph U hTU hSU e f).edges ↔ ∃ u : ↥(fiber T e.left),
      (⟨⟨e.left, u.1⟩, ⟨e.right, (f u).1⟩, e.hom⟩ : Quiver.Total (RepVertex V)) = e' := by
  simp only [edgeLabeledGraph, Finset.mem_image, Finset.mem_attach, true_and]

theorem edgeLabeledGraph_injective {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U)
    (e : Quiver.Total Q₀) : Function.Injective (edgeLabeledGraph U hTU hSU e) := by
  intro f₁ f₂ heq; funext u
  have hmem : (⟨⟨e.left, u.1⟩, ⟨e.right, (f₁ u).1⟩, e.hom⟩ : Quiver.Total (RepVertex V)) ∈
      (edgeLabeledGraph U hTU hSU e f₂).edges :=
    heq ▸ (mem_edgeLabeledGraph_edges hTU hSU e f₁).2 ⟨u, rfl⟩
  obtain ⟨u', hu'⟩ := (mem_edgeLabeledGraph_edges hTU hSU e f₂).1 hmem
  have hu_eq : u' = u :=
    Subtype.ext (eq_of_heq (repVertex_elem_heq (congrArg Quiver.Total.left hu')))
  have hr_val : (f₂ u').1 = (f₁ u).1 :=
    eq_of_heq (repVertex_elem_heq (congrArg Quiver.Total.right hu'))
  subst hu_eq; exact Subtype.ext hr_val.symm

theorem disjoint_edges_edgeLabeledGraph {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U)
    {e₁ e₂ : Quiver.Total Q₀} (hne : e₁ ≠ e₂)
    (f₁ : ↥(fiber T e₁.left) → ↥(fiber S e₁.right))
    (f₂ : ↥(fiber T e₂.left) → ↥(fiber S e₂.right)) :
    Disjoint (edgeLabeledGraph U hTU hSU e₁ f₁).edges
      (edgeLabeledGraph U hTU hSU e₂ f₂).edges := Finset.disjoint_left.2 fun _ h1 h2 ↦ by
  obtain ⟨_, hu₁⟩ := (mem_edgeLabeledGraph_edges hTU hSU e₁ f₁).1 h1
  obtain ⟨_, hu₂⟩ := (mem_edgeLabeledGraph_edges hTU hSU e₂ f₂).1 h2
  cases e₁ with | mk l₁ r₁ hom₁ => cases e₂ with | mk l₂ r₂ hom₂ =>
  obtain ⟨hl, hr, hhom⟩ := quiverTotal_hom_heq (hu₁.trans hu₂.symm)
  dsimp at hl hr hhom; subst hl; subst hr
  exact hne (congrArg (Quiver.Total.mk l₁ r₁) (eq_of_heq hhom))

theorem graphWeight_edgeLabeledGraph {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U)
    (e : Quiver.Total Q₀) (f : ↥(fiber T e.left) → ↥(fiber S e.right)) :
    graphWeight (edgeLabeledGraph U hTU hSU e f) =
      ∏ u : ↥(fiber T e.left), MvPolynomial.X
        (⟨⟨e.left, u.1⟩, ⟨e.right, (f u).1⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [graphWeight_def]; simp only [edgeLabeledGraph]
  exact Finset.prod_image fun _ _ _ _ h ↦
    Subtype.ext (eq_of_heq (repVertex_elem_heq (congrArg Quiver.Total.left h)))

/-- The set of `e`-labeled hom-graphs $\mathrm{hom}(T_a, S_b)^{(e)}$ on `U`
(guarded to `∅` unless `T ⊆ U` and `S ⊆ U`). -/
noncomputable def edgeLabeledHom (U T S : Finset (RepVertex V)) (e : Quiver.Total Q₀) :
    Finset (Subgraph (RepVertex V)) := by
  classical
  exact if h : T ⊆ U ∧ S ⊆ U then
    (Finset.univ : Finset (↥(fiber T e.left) → ↥(fiber S e.right))).image
      (edgeLabeledGraph U h.1 h.2 e) else ∅

theorem mem_edgeLabeledHom {U T S : Finset (RepVertex V)} {e : Quiver.Total Q₀}
    {H : Subgraph (RepVertex V)} :
    H ∈ edgeLabeledHom U T S e ↔
      ∃ (hTU : T ⊆ U) (hSU : S ⊆ U) (f : ↥(fiber T e.left) → ↥(fiber S e.right)),
        H = edgeLabeledGraph U hTU hSU e f := by
  classical
  simp only [edgeLabeledHom]; split_ifs with h
  · exact Finset.mem_image.trans
      ⟨fun ⟨f, _, p⟩ ↦ ⟨h.1, h.2, f, p.symm⟩, fun ⟨_, _, f, p⟩ ↦ ⟨f, Finset.mem_univ f, p.symm⟩⟩
  · exact ⟨fun hm ↦ (Finset.notMem_empty _ hm).elim, fun ⟨h1, h2, _⟩ ↦ (h ⟨h1, h2⟩).elim⟩

/-- Bijection between `edgeLabeledHom U T S e` and
`↥(fiber T e.left) → ↥(fiber S e.right)`. -/
noncomputable def edgeLabeledHomEquiv {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U)
    (e : Quiver.Total Q₀) :
    ↥(edgeLabeledHom U T S e) ≃ (↥(fiber T e.left) → ↥(fiber S e.right)) :=
  (Equiv.ofBijective
    (fun f ↦ ⟨edgeLabeledGraph U hTU hSU e f, mem_edgeLabeledHom.2 ⟨hTU, hSU, f, rfl⟩⟩)
    ⟨fun _ _ h ↦ edgeLabeledGraph_injective hTU hSU e (congrArg Subtype.val h),
     fun ⟨_, hH⟩ ↦ let ⟨_, _, f, hf⟩ := mem_edgeLabeledHom.1 hH; ⟨f, Subtype.ext hf.symm⟩⟩).symm

@[simp] theorem edgeLabeledHomEquiv_symm_apply {U T S : Finset (RepVertex V)} (hTU : T ⊆ U)
    (hSU : S ⊆ U) (e : Quiver.Total Q₀) (f : ↥(fiber T e.left) → ↥(fiber S e.right)) :
    ((edgeLabeledHomEquiv hTU hSU e).symm f).1 = edgeLabeledGraph U hTU hSU e f := rfl

@[simp] theorem edgeLabeledGraph_edgeLabeledHomEquiv {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) (e : Quiver.Total Q₀) (H : ↥(edgeLabeledHom U T S e)) :
    edgeLabeledGraph U hTU hSU e (edgeLabeledHomEquiv hTU hSU e H) = H.1 :=
  congrArg Subtype.val ((edgeLabeledHomEquiv hTU hSU e).symm_apply_apply H)

/-- Equation `\eqref{weight_edge_labeled_hom}`:
$w(\mathrm{hom}(T_a, S_b)^{(\alpha)}) = \prod_{u \in T_a} \sum_{v \in S_b} x_{u, v}^{(\alpha)}$.
-/
theorem setWeight_edgeLabeledHom {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U)
    (e : Quiver.Total Q₀) :
    setWeight (edgeLabeledHom U T S e) =
      ∏ u ∈ fiber T e.left, ∑ v ∈ fiber S e.right,
        MvPolynomial.X (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [setWeight_def, ← Finset.sum_coe_sort (edgeLabeledHom U T S e),
    Fintype.sum_equiv (edgeLabeledHomEquiv hTU hSU e) _
      (fun f ↦ ∏ u : ↥(fiber T e.left), MvPolynomial.X
        (⟨⟨e.left, u.1⟩, ⟨e.right, (f u).1⟩, e.hom⟩ : Quiver.Total (RepVertex V)))
      fun H ↦ by rw [← edgeLabeledGraph_edgeLabeledHomEquiv hTU hSU e H,
        graphWeight_edgeLabeledGraph],
    ← Finset.prod_coe_sort (fiber T e.left)]
  simp_rw [← Finset.sum_coe_sort (fiber S e.right)]
  exact (Fintype.prod_sum (fun (u : ↥(fiber T e.left)) (v : ↥(fiber S e.right)) ↦
    MvPolynomial.X (⟨⟨e.left, u.1⟩, ⟨e.right, v.1⟩, e.hom⟩ : Quiver.Total (RepVertex V)))).symm

end EdgeLabeledHomSection

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Canonical bijection between $\mathcal{R}_U(T \to S)$ and the product of function spaces
$\prod_{e \in Q_1} (T_{e.\mathrm{left}} \to S_{e.\mathrm{right}})$. -/
noncomputable def repGraphsToEquivPi {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U) :
    ↥(repGraphsTo U T S) ≃ ∀ e : Quiver.Total Q₀, ↥(fiber T e.left) → ↥(fiber S e.right) :=
  (Equiv.ofBijective
    (fun f : ∀ e : Quiver.Total Q₀, ↥(fiber T e.left) → ↥(fiber S e.right) ↦
      ⟨partialRepGraph (T := T) (U := U) (fun {a b} α u ↦
        ⟨(f ⟨a, b, α⟩ u).1, mem_fiber.2 (hSU (mem_fiber.1 (f ⟨a, b, α⟩ u).2))⟩),
       mem_repGraphsTo.2 ⟨hTU, hSU, fun {a b} α u ↦ f ⟨a, b, α⟩ u, rfl⟩⟩)
    ⟨fun f₁ f₂ heq ↦ by
      have hsub : partialRepGraph (T := T) (U := U) (fun {a b} α u ↦
            ⟨(f₁ ⟨a, b, α⟩ u).1, mem_fiber.2 (hSU (mem_fiber.1 (f₁ ⟨a, b, α⟩ u).2))⟩) =
          partialRepGraph (T := T) (U := U) (fun {a b} α u ↦
            ⟨(f₂ ⟨a, b, α⟩ u).1, mem_fiber.2 (hSU (mem_fiber.1 (f₂ ⟨a, b, α⟩ u).2))⟩) :=
        congrArg Subtype.val heq
      have hinj := partialRepGraph_injective hTU hsub
      funext ⟨_, _, α⟩ u
      exact Subtype.ext (congrArg (fun W : PartialRepMap V T U ↦ (W α u).1) hinj),
     fun ⟨_, hH⟩ ↦ let ⟨_, _, W, h⟩ := mem_repGraphsTo.1 hH; ⟨fun e u ↦ W e.hom u, h ▸ rfl⟩⟩).symm

@[simp] theorem repGraphsToEquivPi_symm_apply {U T S : Finset (RepVertex V)} (hTU : T ⊆ U)
    (hSU : S ⊆ U) (f : ∀ e : Quiver.Total Q₀, ↥(fiber T e.left) → ↥(fiber S e.right)) :
    ((repGraphsToEquivPi hTU hSU).symm f).1 = partialRepGraph (T := T) (U := U) (fun {a b} α u ↦
      ⟨(f ⟨a, b, α⟩ u).1, mem_fiber.2 (hSU (mem_fiber.1 (f ⟨a, b, α⟩ u).2))⟩) := rfl

/-- Bijection $\mathcal{R}_U(T \to S) \simeq \prod_{e \in Q_1} \mathrm{hom}(T_{e.\mathrm{left}},
S_{e.\mathrm{right}})^{(e)}$. -/
noncomputable def repGraphsToEquivProdEdgeLabeledHom {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) :
    ↥(repGraphsTo U T S) ≃ ∀ e : Quiver.Total Q₀, ↥(edgeLabeledHom U T S e) :=
  (repGraphsToEquivPi hTU hSU).trans
    (Equiv.piCongrRight fun e ↦ (edgeLabeledHomEquiv hTU hSU e).symm)

theorem edges_repGraphsToEquivProdEdgeLabeledHom_symm {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) (g : ∀ e : Quiver.Total Q₀, ↥(edgeLabeledHom U T S e)) :
    ((repGraphsToEquivProdEdgeLabeledHom hTU hSU).symm g).1.edges =
      (Finset.univ : Finset (Quiver.Total Q₀)).biUnion fun e ↦ (g e).1.edges := by
  have hge (e : Quiver.Total Q₀) : (g e).1 =
      edgeLabeledGraph U hTU hSU e (edgeLabeledHomEquiv hTU hSU e (g e)) :=
    (edgeLabeledGraph_edgeLabeledHomEquiv hTU hSU e (g e)).symm
  change ((repGraphsToEquivPi hTU hSU).symm
    (fun e ↦ edgeLabeledHomEquiv hTU hSU e (g e))).1.edges = _
  rw [repGraphsToEquivPi_symm_apply]; ext e'
  simp only [mem_partialRepGraph_edges_of_subset hTU, Finset.mem_biUnion, Finset.mem_univ,
    true_and, hge, mem_edgeLabeledGraph_edges]
  refine ⟨fun ⟨heT, hf⟩ ↦ ⟨⟨e'.left.vertex, e'.right.vertex, e'.hom⟩,
      ⟨e'.left.elem, mem_fiber.2 heT⟩, ?_⟩, fun ⟨e, u, hu⟩ ↦ hu ▸ ⟨mem_fiber.1 u.2, rfl⟩⟩
  cases e' with | mk l r hom => cases l; cases r; dsimp at hf ⊢; rw [hf]

theorem graphWeight_repGraphsToEquivProdEdgeLabeledHom_symm {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) (g : ∀ e : Quiver.Total Q₀, ↥(edgeLabeledHom U T S e)) :
    graphWeight ((repGraphsToEquivProdEdgeLabeledHom hTU hSU).symm g).1 =
      ∏ e : Quiver.Total Q₀, graphWeight (g e).1 := by
  rw [graphWeight_def, edges_repGraphsToEquivProdEdgeLabeledHom_symm hTU hSU g,
    Finset.prod_biUnion]
  · rfl
  · intro e₁ _ e₂ _ hne; change Disjoint (g e₁).1.edges (g e₂).1.edges
    rw [← edgeLabeledGraph_edgeLabeledHomEquiv hTU hSU e₁ (g e₁),
      ← edgeLabeledGraph_edgeLabeledHomEquiv hTU hSU e₂ (g e₂)]
    exact disjoint_edges_edgeLabeledGraph hTU hSU hne _ _

theorem setWeight_repGraphsTo_eq_prod_edgeLabeledHom {U T S : Finset (RepVertex V)}
    (hTU : T ⊆ U) (hSU : S ⊆ U) :
    setWeight (repGraphsTo U T S) =
      ∏ e : Quiver.Total Q₀, setWeight (edgeLabeledHom U T S e) := by
  rw [setWeight_def, ← Finset.sum_coe_sort (repGraphsTo U T S),
    ← Fintype.sum_equiv (repGraphsToEquivProdEdgeLabeledHom hTU hSU).symm _ _ fun g ↦
      (graphWeight_repGraphsToEquivProdEdgeLabeledHom_symm hTU hSU g).symm]
  simp_rw [setWeight_def, ← Finset.sum_coe_sort (edgeLabeledHom U T S _)]
  exact (Fintype.prod_sum (fun (e : Quiver.Total Q₀) (H : ↥(edgeLabeledHom U T S e)) ↦
    graphWeight H.1)).symm

/-- Equation `\eqref{R_U(S,T)_weight_edges}`:
$w(\mathcal{R}_U(T \to S)) = \prod_{\alpha : a \to b} \prod_{u \in T_a} \sum_{v \in S_b}
x_{u, v}^{(\alpha)}$. -/
theorem setWeight_repGraphsTo {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U) :
    setWeight (repGraphsTo U T S) =
      ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber T e.left, ∑ v ∈ fiber S e.right,
        MvPolynomial.X (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [setWeight_repGraphsTo_eq_prod_edgeLabeledHom hTU hSU]
  exact Fintype.prod_congr _ _ fun e ↦ setWeight_edgeLabeledHom hTU hSU e

/-- Equation `\eqref{directed_rep_weight}`:
$w(\mathcal{R}(S)) = \prod_{\alpha : a \to b} \prod_{u \in S_a} \sum_{v \in S_b}
x_{u, v}^{(\alpha)}$. -/
theorem setWeight_repGraphs (S : Finset (RepVertex V)) :
    setWeight (repGraphs S) =
      ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber S e.left, ∑ v ∈ fiber S e.right,
        MvPolynomial.X (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [repGraphs_def, setWeight_repGraphsTo Subset.rfl Subset.rfl]

/-- Equation `\eqref{directed_attaching_weight}`:
$A(T, U) = \prod_{\alpha : a \to b} \prod_{u \in T_a} \sum_{v \in (U \setminus T)_b}
x_{u, v}^{(\alpha)}$ when `Q₀` has no sinks and `T ⊆ U`. -/
theorem attachingWeight_repDAGAssignment (hQ : IsSinkless Q₀) {T U : Finset (RepVertex V)}
    (hTU : T ⊆ U) :
    attachingWeight (repDAGAssignment V) T U =
      ∏ e : Quiver.Total Q₀, ∏ u ∈ fiber T e.left, ∑ v ∈ fiber (U \ T) e.right,
        MvPolynomial.X (⟨⟨e.left, u⟩, ⟨e.right, v⟩, e.hom⟩ : Quiver.Total (RepVertex V)) := by
  rw [attachingWeight_def, attachingSet_repDAGAssignment_eq hQ hTU,
    setWeight_repGraphsTo hTU Finset.sdiff_subset]

/-- Cardinality of $\mathcal{R}_U(T \to S)$ for `T, S ⊆ U`. -/
theorem card_repGraphsTo {U T S : Finset (RepVertex V)} (hTU : T ⊆ U) (hSU : S ⊆ U) :
    #(repGraphsTo U T S) =
      ∏ e : Quiver.Total Q₀, (#(fiber S e.right)) ^ (#(fiber T e.left)) := by
  rw [← Fintype.card_coe, Fintype.card_congr (repGraphsToEquivPi hTU hSU), Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_coe]

/-- Cardinality of the attaching set $\mathcal{A}(T, U)$ for `T ⊆ U` and sinkless `Q₀`. -/
theorem card_attachingSet_repDAGAssignment (hQ : IsSinkless Q₀)
    {T U : Finset (RepVertex V)} (hTU : T ⊆ U) :
    #(attachingSet (repDAGAssignment V) T U) =
      ∏ e : Quiver.Total Q₀, (#(fiber (U \ T) e.right)) ^ (#(fiber T e.left)) := by
  rw [attachingSet_repDAGAssignment_eq hQ hTU, card_repGraphsTo hTU Finset.sdiff_subset]

end EdgeVariableWeights

end Papers.arxiv_2606_16956
