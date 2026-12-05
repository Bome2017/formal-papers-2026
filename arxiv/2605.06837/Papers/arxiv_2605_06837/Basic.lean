module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong and Doubly Metric Dimension Foundations and ILP Formulations

This module formalizes the general graph-metric definitions, structural equivalences, and integer
linear programming (ILP) models from the introductory sections of Kratica, Čangalović, and
Kovačević-Vujčić, *The strong and doubly metric dimensions of Johnson and Kneser graphs*
(`arXiv:2605.06837v1`), under standard Lean axioms:

1. **Strong resolving sets and strong metric dimension**: `LiesOnShortestPath`, `StronglyResolves`,
   geodesic distance characterizations on connected graphs, `IsStrongResolvingSet`,
   `strongMetricDim`, `IsStrongMetricBasis`, metric-dimension comparison
   `metricDim_le_strongMetricDim`, and graph-isomorphism invariance.
2. **Gallai's identity, strong resolving graphs, and Oellermann--Peters-Fransen's theorem**:
   `vertexCoverNum_eq_card_sub_indepNum`, `MutuallyMaximallyDistant`, `strongResolvingGraph`,
   the set-level equivalence `isStrongResolvingSet_iff_isVertexCover`, and the dimension formulas
   `strongMetricDim_eq_vertexCoverNum` and `strongMetricDim_eq_card_sub_indepNum`.
3. **Doubly resolving sets, doubly metric dimension, and equidistant dimension**: `DoublyResolves`,
   `IsDoublyResolvingSet`, `doublyMetricDim`, `IsDoublyMetricBasis`, metric-dimension comparison
   `metricDim_le_doublyMetricDim`, resolving-plus-equidistant sufficient criterion
   `isDoublyResolvingSet_of_resolves_and_eq_dist`, `IsEquidistantSet`, `equidistantDim`, and
   graph-isomorphism invariance.
4. **Integer linear programming formulations**: binary linear models `strongILPMatrix`,
   `IsStrongILPFeasible`, `doublyILPMatrix`, and `IsDoublyILPFeasible` on `SimpleGraph (Fin n)`
   together with exact optimal-value equivalences `strongMetricDim_eq_sInf_ilp` and
   `doublyMetricDim_eq_sInf_ilp`.
5. **Concrete benchmark evaluations**: exact evaluations on `(⊤ : SimpleGraph (Fin 3))` confirming
   non-vacuity of the definitions and ILP models.

## Main declarations

* `Papers.arxiv_2605_06837.LiesOnShortestPath`, `Papers.arxiv_2605_06837.StronglyResolves`,
  `Papers.arxiv_2605_06837.IsStrongResolvingSet`, `Papers.arxiv_2605_06837.strongMetricDim`,
  `Papers.arxiv_2605_06837.IsStrongMetricBasis`,
  `Papers.arxiv_2605_06837.metricDim_le_strongMetricDim`.
* `Papers.arxiv_2605_06837.vertexCoverNum_eq_card_sub_indepNum`,
  `Papers.arxiv_2605_06837.MutuallyMaximallyDistant`,
  `Papers.arxiv_2605_06837.strongResolvingGraph`,
  `Papers.arxiv_2605_06837.isStrongResolvingSet_iff_isVertexCover`,
  `Papers.arxiv_2605_06837.strongMetricDim_eq_vertexCoverNum`,
  `Papers.arxiv_2605_06837.strongMetricDim_eq_card_sub_indepNum`.
* `Papers.arxiv_2605_06837.DoublyResolves`, `Papers.arxiv_2605_06837.IsDoublyResolvingSet`,
  `Papers.arxiv_2605_06837.doublyMetricDim`, `Papers.arxiv_2605_06837.IsDoublyMetricBasis`,
  `Papers.arxiv_2605_06837.metricDim_le_doublyMetricDim`,
  `Papers.arxiv_2605_06837.IsEquidistantSet`, `Papers.arxiv_2605_06837.equidistantDim`.
* `Papers.arxiv_2605_06837.strongILPMatrix`, `Papers.arxiv_2605_06837.IsStrongILPFeasible`,
  `Papers.arxiv_2605_06837.strongMetricDim_eq_sInf_ilp`,
  `Papers.arxiv_2605_06837.doublyILPMatrix`, `Papers.arxiv_2605_06837.IsDoublyILPFeasible`,
  `Papers.arxiv_2605_06837.doublyMetricDim_eq_sInf_ilp`.

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`):
  * Introductory definitions of strong resolving sets, $\beta_S(G)$, and $\beta(G) \le \beta_S(G)$:
    `LiesOnShortestPath`, `StronglyResolves`, `liesOnShortestPath_iff_dist`,
    `stronglyResolves_iff_dist`, `IsStrongResolvingSet`, `strongMetricDim`,
    `IsStrongMetricBasis`, `StronglyResolves.edist_ne`, `IsStrongResolvingSet.isMetricGenerator`,
    `metricDim_le_strongMetricDim`.
  * `\label{vc1a}`: `vertexCoverNum_eq_card_sub_indepNum`.
  * `\label{gsr1a}`: `MutuallyMaximallyDistant`, `mutuallyMaximallyDistant_iff_dist`,
    `mutuallyMaximallyDistant_of_edist_eq_ediam`, `mutuallyMaximallyDistant_of_dist_eq_diam`.
  * `\label{gsr1b}`: `strongResolvingGraph`, `strongResolvingGraph_adj`,
    `strongResolvingGraph_adj_iff_of_connected_nontrivial`, `strongResolvingGraphIso`.
  * `\label{gsr1}`: `isStrongResolvingSet_iff_isVertexCover`,
    `strongMetricDim_eq_vertexCoverNum`, `strongMetricDim_eq_card_sub_indepNum`.
  * Introductory definitions of doubly resolving sets $\psi(G)$, $\beta(G) \le \psi(G)$, and
    equidistant dimension $\mathrm{eqdim}(G)$: `DoublyResolves`, `IsDoublyResolvingSet`,
    `doublyMetricDim`, `IsDoublyMetricBasis`, `IsDoublyResolvingSet.isMetricGenerator`,
    `metricDim_le_doublyMetricDim`, `isDoublyResolvingSet_of_resolves_and_eq_dist`,
    `IsEquidistantSet`, `equidistantDim`.
  * `\label{ilpsp}`, `\label{ilpsk}`--`\label{ilpsk2}`: `strongILPMatrix`, `IsStrongILPFeasible`,
    `isStrongILPFeasible_iff_isStrongResolvingSet`, `strongMetricDim_eq_sInf_ilp`.
  * `\label{ilpdp}`, `\label{ilpdk}`--`\label{ilpdk2}`: `doublyILPMatrix`, `IsDoublyILPFeasible`,
    `doublyILP_binary_and_iff`, `isDoublyILPFeasible_iff_isDoublyResolvingSet`,
    `doublyMetricDim_eq_sInf_ilp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

/-! ### 1. Strong Resolving Sets and Strong Metric Dimension -/

section StrongMetricDimension

variable {V W : Type*}

/-- A vertex `x` lies on a shortest path between `a` and `b` in `G` if there is a path `p` from `a`
to `b` of extended length `G.edist a b` whose support contains `x`. -/
def LiesOnShortestPath (G : SimpleGraph V) (x a b : V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ (p.length : ℕ∞) = G.edist a b ∧ x ∈ p.support

/-- Definitional expansion of `LiesOnShortestPath`. -/
theorem liesOnShortestPath_def (G : SimpleGraph V) (x a b : V) :
    LiesOnShortestPath G x a b ↔
      ∃ p : G.Walk a b, p.IsPath ∧ (p.length : ℕ∞) = G.edist a b ∧ x ∈ p.support := Iff.rfl

/-- Symmetry of shortest-path membership with respect to the endpoints. -/
theorem LiesOnShortestPath.symm {G : SimpleGraph V} {x a b : V}
    (h : LiesOnShortestPath G x a b) : LiesOnShortestPath G x b a := by
  obtain ⟨p, hp, hlen, hx⟩ := h
  refine ⟨p.reverse, hp.reverse, ?_, by simpa [SimpleGraph.Walk.support_reverse] using hx⟩
  rw [SimpleGraph.Walk.length_reverse, hlen, SimpleGraph.edist_comm]

/-- Endpoint reversal equivalence for `LiesOnShortestPath`. -/
theorem liesOnShortestPath_comm (G : SimpleGraph V) (x a b : V) :
    LiesOnShortestPath G x a b ↔ LiesOnShortestPath G x b a :=
  ⟨LiesOnShortestPath.symm, LiesOnShortestPath.symm⟩

/-- A vertex `w` strongly resolves `u` and `v` in `G` if `u` lies on a shortest `v`--`w` path or
`v` lies on a shortest `u`--`w` path. -/
def StronglyResolves (G : SimpleGraph V) (w u v : V) : Prop :=
  LiesOnShortestPath G u v w ∨ LiesOnShortestPath G v u w

/-- Definitional expansion of `StronglyResolves`. -/
theorem stronglyResolves_def (G : SimpleGraph V) (w u v : V) :
    StronglyResolves G w u v ↔ LiesOnShortestPath G u v w ∨ LiesOnShortestPath G v u w := Iff.rfl

/-- Symmetry of `StronglyResolves` in the resolved pair `u, v`. -/
theorem StronglyResolves.symm {G : SimpleGraph V} {w u v : V}
    (h : StronglyResolves G w u v) : StronglyResolves G w v u :=
  Or.symm h

/-- Commutativity of `StronglyResolves` in `u` and `v`. -/
theorem stronglyResolves_comm (G : SimpleGraph V) (w u v : V) :
    StronglyResolves G w u v ↔ StronglyResolves G w v u :=
  or_comm

/-- On a connected graph, `x` lies on a shortest `a`--`b` path if and only if
`G.dist a x + G.dist x b = G.dist a b`. -/
theorem liesOnShortestPath_iff_dist {G : SimpleGraph V} (hconn : G.Connected) (x a b : V) :
    LiesOnShortestPath G x a b ↔ G.dist a x + G.dist x b = G.dist a b := by
  classical
  refine ⟨fun ⟨p, _, hlen, hx⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hp : p.length = G.dist a b :=
      Nat.cast_injective (hlen.trans (hconn a b).coe_dist_eq_edist.symm)
    let p₁ := p.takeUntil x hx
    let p₂ := p.dropUntil x hx
    have h1 : p₁.length = G.dist a x :=
      SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)
    have h2 : p₂.length = G.dist x b :=
      SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hx)
    have happ : p₁.length + p₂.length = p.length := by
      rw [← SimpleGraph.Walk.length_append, p.take_spec hx]
    omega
  · obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist a x
    obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist x b
    let p := p₁.append p₂
    have hp : p.length = G.dist a b := by
      rw [SimpleGraph.Walk.length_append, hp₁, hp₂, hsum]
    refine ⟨p, p.isPath_of_length_eq_dist hp, ?_, ?_⟩
    · rw [hp, (hconn a b).coe_dist_eq_edist]
    · exact (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)

/-- On a connected graph, `w` strongly resolves `u` and `v` if and only if
`G.dist v u + G.dist u w = G.dist v w` or `G.dist u v + G.dist v w = G.dist u w`. -/
theorem stronglyResolves_iff_dist {G : SimpleGraph V} (hconn : G.Connected) (w u v : V) :
    StronglyResolves G w u v ↔
      G.dist v u + G.dist u w = G.dist v w ∨ G.dist u v + G.dist v w = G.dist u w := by
  rw [stronglyResolves_def, liesOnShortestPath_iff_dist hconn, liesOnShortestPath_iff_dist hconn]

/-- On a connected graph, if `w` strongly resolves distinct vertices `u ≠ v`, then `w` resolves
`u` and `v` in extended distance (`G.edist w u ≠ G.edist w v`). -/
theorem StronglyResolves.edist_ne {G : SimpleGraph V} (hconn : G.Connected) {w u v : V}
    (hne : u ≠ v) (h : StronglyResolves G w u v) : G.edist w u ≠ G.edist w v := by
  rw [← (hconn w u).coe_dist_eq_edist, ← (hconn w v).coe_dist_eq_edist, Nat.cast_injective.ne_iff]
  have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne hne
  have hcomm_uv : G.dist v u = G.dist u v := SimpleGraph.dist_comm
  have hcomm_wu : G.dist u w = G.dist w u := SimpleGraph.dist_comm
  have hcomm_wv : G.dist v w = G.dist w v := SimpleGraph.dist_comm
  rcases (stronglyResolves_iff_dist hconn w u v).mp h with h1 | h2 <;> omega

/-- A vertex subset `S` is a *strong resolving set* of `G` if every pair of distinct vertices is
strongly resolved by some vertex in `S`. -/
def IsStrongResolvingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ w ∈ S, StronglyResolves G w u v

/-- Definitional expansion of `IsStrongResolvingSet`. -/
theorem isStrongResolvingSet_def (G : SimpleGraph V) (S : Set V) :
    IsStrongResolvingSet G S ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ w ∈ S, StronglyResolves G w u v := Iff.rfl

/-- Any superset of a strong resolving set is a strong resolving set. -/
theorem IsStrongResolvingSet.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : IsStrongResolvingSet G S) : IsStrongResolvingSet G T := fun _ _ huv ↦
  let ⟨w, hw, hres⟩ := hS huv
  ⟨w, hST hw, hres⟩

/-- On a connected graph, the entire vertex set `Set.univ` is a strong resolving set. -/
theorem isStrongResolvingSet_univ {G : SimpleGraph V} (hconn : G.Connected) :
    IsStrongResolvingSet G (Set.univ : Set V) := by
  intro u v _
  refine ⟨u, Set.mem_univ u, (stronglyResolves_iff_dist hconn u u v).mpr (Or.inl ?_)⟩
  simp

/-- Every strong resolving set of a connected graph is a metric generator (resolving set). -/
theorem IsStrongResolvingSet.isMetricGenerator {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : IsStrongResolvingSet G S) : G.IsMetricGenerator S := by
  intro u v huv
  obtain ⟨w, hw, hres⟩ := hS huv
  exact ⟨w, hw, hres.edist_ne hconn huv⟩

/-- The *strong metric dimension* $\beta_S(G)$ of a simple graph `G`, defined as the infimum of
cardinalities of finite strong resolving sets of `G`. -/
noncomputable def strongMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsStrongResolvingSet G (S : Set V)}

/-- Definitional expansion of `strongMetricDim`. -/
theorem strongMetricDim_def (G : SimpleGraph V) :
    strongMetricDim G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsStrongResolvingSet G (S : Set V)} := rfl

/-- A vertex subset `S` is a *strong metric basis* of `G` if `S` is finite, is a strong resolving
set of `G`, and has cardinality `strongMetricDim G`. -/
def IsStrongMetricBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ IsStrongResolvingSet G S ∧ S.ncard = strongMetricDim G

/-- Definitional expansion of `IsStrongMetricBasis`. -/
theorem isStrongMetricBasis_def (G : SimpleGraph V) (S : Set V) :
    IsStrongMetricBasis G S ↔
      S.Finite ∧ IsStrongResolvingSet G S ∧ S.ncard = strongMetricDim G := Iff.rfl

/-- Every finite connected graph admits a finite strong resolving set achieving
`strongMetricDim G`. -/
theorem exists_finset_card_eq_strongMetricDim [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ S : Finset V, S.card = strongMetricDim G ∧ IsStrongResolvingSet G (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsStrongResolvingSet G (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using isStrongResolvingSet_univ hconn⟩

/-- Any finite strong resolving set `S` gives the upper bound `strongMetricDim G ≤ S.card`. -/
theorem strongMetricDim_le_of_isStrongResolvingSet {G : SimpleGraph V} {S : Finset V}
    (hS : IsStrongResolvingSet G (S : Set V)) : strongMetricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Lower-bound criterion for `strongMetricDim`: on a finite connected graph, if every finite
strong resolving set has cardinality at least `m`, then `m ≤ strongMetricDim G`. -/
theorem le_strongMetricDim_of_forall [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {m : ℕ}
    (h : ∀ S : Finset V, IsStrongResolvingSet G (S : Set V) → m ≤ S.card) :
    m ≤ strongMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_strongMetricDim hconn
  exact hcard ▸ h S hS

/-- On any finite connected graph, the metric dimension is at most the strong metric dimension:
$\beta(G) \le \beta_S(G)$. -/
theorem metricDim_le_strongMetricDim [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.metricDim ≤ strongMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_strongMetricDim hconn
  exact (SimpleGraph.metricDim_le_of_isMetricGenerator (hS.isMetricGenerator hconn)).trans_eq hcard

private lemma iso_liesOnShortestPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {x a b : V} : LiesOnShortestPath H (f x) (f a) (f b) ↔ LiesOnShortestPath G x a b := by
  refine ⟨fun ⟨q, hq, hlen, hx⟩ ↦ ?_, fun ⟨p, hp, hlen, hx⟩ ↦ ?_⟩
  · let p : G.Walk a b := (q.map f.symm.toHom).copy (f.symm_apply_apply a) (f.symm_apply_apply b)
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hq.support_nodup.map f.symm.injective
    · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hlen, f.edist_eq]
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
      simpa using List.mem_map_of_mem (f := f.symm) hx
  · refine ⟨p.map f.toHom, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hp.support_nodup.map f.injective
    · rw [SimpleGraph.Walk.length_map, hlen, f.edist_eq]
    · rw [SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hx

private lemma iso_stronglyResolves_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {w u v : V} : StronglyResolves H (f w) (f u) (f v) ↔ StronglyResolves G w u v := by
  simp only [stronglyResolves_def, iso_liesOnShortestPath_iff f]

/-- Graph isomorphisms preserve strong resolving sets. -/
theorem iso_isStrongResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : IsStrongResolvingSet H (f '' S) ↔ IsStrongResolvingSet G S := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨w', ⟨w, hw, rfl⟩, hres⟩ := h (f.injective.ne huv)
    exact ⟨w, hw, (iso_stronglyResolves_iff f).mp hres⟩
  · obtain ⟨w, hw, hres⟩ := h (f.symm.injective.ne huv)
    refine ⟨f w, Set.mem_image_of_mem f hw, ?_⟩
    rw [← f.apply_symm_apply u, ← f.apply_symm_apply v]
    exact (iso_stronglyResolves_iff f).mpr hres

/-- Graph isomorphisms preserve the strong metric dimension. -/
theorem iso_strongMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    strongMetricDim G = strongMetricDim H := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact (iso_isStrongResolvingSet_iff f).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact (iso_isStrongResolvingSet_iff f.symm).mpr hT⟩

end StrongMetricDimension

/-! ### 2. Gallai's Identity, Strong Resolving Graph, and Oellermann--Peters-Fransen Theorem -/

section StrongResolvingGraph

variable {V W : Type*}

/-- Gallai's identity on any finite simple graph:
`G.vertexCoverNum.toNat = Fintype.card V - G.indepNum`. -/
theorem vertexCoverNum_eq_card_sub_indepNum [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat = Fintype.card V - G.indepNum := by
  have h := G.indepNum_add_vertexCoverNum
  omega

/-- Two vertices `u` and `v` of `G` are *mutually maximally distant* (`u MMD v`) if every neighbor
`w₁` of `u` satisfies `G.edist v w₁ ≤ G.edist u v` and every neighbor `w₂` of `v` satisfies
`G.edist u w₂ ≤ G.edist u v`. -/
def MutuallyMaximallyDistant (G : SimpleGraph V) (u v : V) : Prop :=
  (∀ w₁ ∈ G.neighborSet u, G.edist v w₁ ≤ G.edist u v) ∧
    (∀ w₂ ∈ G.neighborSet v, G.edist u w₂ ≤ G.edist u v)

/-- Definitional expansion of `MutuallyMaximallyDistant`. -/
theorem mutuallyMaximallyDistant_def (G : SimpleGraph V) (u v : V) :
    MutuallyMaximallyDistant G u v ↔
      (∀ w₁ ∈ G.neighborSet u, G.edist v w₁ ≤ G.edist u v) ∧
        (∀ w₂ ∈ G.neighborSet v, G.edist u w₂ ≤ G.edist u v) := Iff.rfl

/-- Symmetry of `MutuallyMaximallyDistant`. -/
theorem MutuallyMaximallyDistant.symm {G : SimpleGraph V} {u v : V}
    (h : MutuallyMaximallyDistant G u v) : MutuallyMaximallyDistant G v u :=
  ⟨fun w₂ hw₂ ↦ (h.2 w₂ hw₂).trans_eq SimpleGraph.edist_comm,
    fun w₁ hw₁ ↦ (h.1 w₁ hw₁).trans_eq SimpleGraph.edist_comm⟩

/-- Commutativity of `MutuallyMaximallyDistant`. -/
theorem mutuallyMaximallyDistant_comm (G : SimpleGraph V) (u v : V) :
    MutuallyMaximallyDistant G u v ↔ MutuallyMaximallyDistant G v u :=
  ⟨MutuallyMaximallyDistant.symm, MutuallyMaximallyDistant.symm⟩

/-- On a connected graph, `MutuallyMaximallyDistant` is equivalent to the natural-number distance
formulation `∀ w₁ ∈ G.neighborSet u, G.dist v w₁ ≤ G.dist u v` and
`∀ w₂ ∈ G.neighborSet v, G.dist u w₂ ≤ G.dist u v`. -/
theorem mutuallyMaximallyDistant_iff_dist {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    MutuallyMaximallyDistant G u v ↔
      (∀ w₁ ∈ G.neighborSet u, G.dist v w₁ ≤ G.dist u v) ∧
        (∀ w₂ ∈ G.neighborSet v, G.dist u w₂ ≤ G.dist u v) := by
  rw [mutuallyMaximallyDistant_def]
  refine and_congr (forall₂_congr fun w₁ _ ↦ ?_) (forall₂_congr fun w₂ _ ↦ ?_)
  · rw [← (hconn v w₁).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist, Nat.cast_le]
  · rw [← (hconn u w₂).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist, Nat.cast_le]

/-- A vertex `u` with at least one neighbor cannot be mutually maximally distant with itself. -/
theorem not_mutuallyMaximallyDistant_self {G : SimpleGraph V} {u : V}
    (h : (G.neighborSet u).Nonempty) : ¬ MutuallyMaximallyDistant G u u := by
  intro hmmd
  obtain ⟨w, hw⟩ := h
  have hle := hmmd.1 w hw
  rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hle
  exact G.ne_of_adj hw hle

/-- Any two vertices realizing the extended diameter `G.ediam` are mutually maximally distant. -/
theorem mutuallyMaximallyDistant_of_edist_eq_ediam {G : SimpleGraph V} {u v : V}
    (hdiam : G.edist u v = G.ediam) : MutuallyMaximallyDistant G u v :=
  ⟨fun _ _ ↦ hdiam ▸ SimpleGraph.edist_le_ediam, fun _ _ ↦ hdiam ▸ SimpleGraph.edist_le_ediam⟩

/-- On a finite connected graph, any two vertices at distance `G.diam` are mutually maximally
distant. -/
theorem mutuallyMaximallyDistant_of_dist_eq_diam [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (hdiam : G.dist u v = G.diam) :
    MutuallyMaximallyDistant G u v := by
  have : Nonempty V := hconn.nonempty
  have hne : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  rw [mutuallyMaximallyDistant_iff_dist hconn]
  exact ⟨fun _ _ ↦ hdiam ▸ SimpleGraph.dist_le_diam hne,
    fun _ _ ↦ hdiam ▸ SimpleGraph.dist_le_diam hne⟩

/-- The *strong resolving graph* $G_{\mathrm{SR}}$ on the same vertex set `V`, where distinct
vertices `u ≠ v` are adjacent iff they are mutually maximally distant in `G`. -/
def strongResolvingGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ MutuallyMaximallyDistant G u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `strongResolvingGraph G`. -/
theorem strongResolvingGraph_def (G : SimpleGraph V) (u v : V) :
    (strongResolvingGraph G).Adj u v ↔ u ≠ v ∧ MutuallyMaximallyDistant G u v := Iff.rfl

/-- Adjacency characterization for `strongResolvingGraph G`: two vertices are adjacent iff they
are distinct and mutually maximally distant in `G`. -/
@[simp, grind =]
theorem strongResolvingGraph_adj (G : SimpleGraph V) (u v : V) :
    (strongResolvingGraph G).Adj u v ↔ u ≠ v ∧ MutuallyMaximallyDistant G u v := Iff.rfl

/-- On a nontrivial connected graph, self-pairs are never mutually maximally distant, so adjacency
in `strongResolvingGraph G` is simply `MutuallyMaximallyDistant G u v`. -/
theorem strongResolvingGraph_adj_iff_of_connected_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    (strongResolvingGraph G).Adj u v ↔ MutuallyMaximallyDistant G u v := by
  rw [strongResolvingGraph_adj, and_iff_right_of_imp]
  rintro hmmd rfl
  obtain ⟨z, hz⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u z
  cases p with
  | nil => exact hz rfl
  | cons hadj _ => exact not_mutuallyMaximallyDistant_self ⟨_, hadj⟩ hmmd

/-- A graph isomorphism `G ≃g H` induces a graph isomorphism between strong resolving graphs
`strongResolvingGraph G ≃g strongResolvingGraph H`. -/
def strongResolvingGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    strongResolvingGraph G ≃g strongResolvingGraph H where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro u v
    change (f u ≠ f v ∧ MutuallyMaximallyDistant H (f u) (f v)) ↔
      (u ≠ v ∧ MutuallyMaximallyDistant G u v)
    rw [f.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [mutuallyMaximallyDistant_def, SimpleGraph.mem_neighborSet]
    refine and_congr ⟨fun h w₁ hw₁ ↦ ?_, fun h w₁' hw₁' ↦ ?_⟩
      ⟨fun h w₂ hw₂ ↦ ?_, fun h w₂' hw₂' ↦ ?_⟩
    · simpa using h (f w₁) (f.map_adj_iff.mpr hw₁)
    · obtain ⟨w₁, rfl⟩ := f.surjective w₁'
      simpa using h w₁ (f.map_adj_iff.mp hw₁')
    · simpa using h (f w₂) (f.map_adj_iff.mpr hw₂)
    · obtain ⟨w₂, rfl⟩ := f.surjective w₂'
      simpa using h w₂ (f.map_adj_iff.mp hw₂')

private lemma not_stronglyResolves_of_mmd {G : SimpleGraph V} (hconn : G.Connected) {u v w : V}
    (hmmd : MutuallyMaximallyDistant G u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    ¬ StronglyResolves G w u v := by
  rw [stronglyResolves_iff_dist hconn]
  rintro (h1 | h2)
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
    cases p with
    | nil => exact hwu.symm rfl
    | @cons _ w₁ _ hadj q =>
      have hm := (mutuallyMaximallyDistant_iff_dist hconn u v).mp hmmd
      have hvw₁ : G.dist v w₁ ≤ G.dist u v := hm.1 w₁ hadj
      have hvw : G.dist v w ≤ G.dist v w₁ + q.length :=
        (hconn.dist_triangle (v := w₁)).trans (Nat.add_le_add_left (SimpleGraph.dist_le q) _)
      have hplen : q.length + 1 = G.dist u w := by simpa using hp
      have hvu : G.dist v u = G.dist u v := SimpleGraph.dist_comm
      omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
    cases p with
    | nil => exact hwv.symm rfl
    | @cons _ w₂ _ hadj q =>
      have hm := (mutuallyMaximallyDistant_iff_dist hconn u v).mp hmmd
      have huw₂ : G.dist u w₂ ≤ G.dist u v := hm.2 w₂ hadj
      have huw : G.dist u w ≤ G.dist u w₂ + q.length :=
        (hconn.dist_triangle (v := w₂)).trans (Nat.add_le_add_left (SimpleGraph.dist_le q) _)
      have hplen : q.length + 1 = G.dist v w := by simpa using hp
      omega

/-- Set-level Oellermann--Peters-Fransen equivalence: on a finite connected graph `G`, a vertex set
`S` is a strong resolving set of `G` if and only if `S` is a vertex cover of
`strongResolvingGraph G`. -/
theorem isStrongResolvingSet_iff_isVertexCover [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (S : Set V) :
    IsStrongResolvingSet G S ↔ (strongResolvingGraph G).IsVertexCover S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hS u v hadj ↦ ?_, fun hvc u v huv ↦ ?_⟩
  · rw [strongResolvingGraph_adj] at hadj
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hwS, hres⟩ := hS hadj.1
    exact not_stronglyResolves_of_mmd hconn hadj.2
      (fun h ↦ hnot.1 (h ▸ hwS)) (fun h ↦ hnot.2 (h ▸ hwS)) hres
  · let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦
      G.dist p.1 u + G.dist u v + G.dist v p.2 = G.dist p.1 p.2
    obtain ⟨⟨x, y⟩, hxyP, hmax⟩ :=
      P.exists_max_image (fun p ↦ G.dist p.1 p.2) ⟨(u, v), by simp [P]⟩
    have hxy_eq : G.dist x u + G.dist u v + G.dist v y = G.dist x y :=
      (Finset.mem_filter.mp hxyP).2
    have huv_pos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
    have hxy_ne : x ≠ y := by
      intro hEq
      rw [hEq, SimpleGraph.dist_self] at hxy_eq
      omega
    have hmmd : MutuallyMaximallyDistant G x y := by
      rw [mutuallyMaximallyDistant_iff_dist hconn]
      refine ⟨fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
      · by_contra hlt
        push Not at hlt
        have hd_step : G.dist x w₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw₁
        have hd_tri : G.dist y w₁ ≤ G.dist y x + G.dist x w₁ := hconn.dist_triangle
        have hcomm_yx : G.dist y x = G.dist x y := SimpleGraph.dist_comm
        have hcomm_w₁y : G.dist w₁ y = G.dist y w₁ := SimpleGraph.dist_comm
        have hw₁u : G.dist w₁ u ≤ G.dist w₁ x + G.dist x u := hconn.dist_triangle
        have hcomm_w₁x : G.dist w₁ x = G.dist x w₁ := SimpleGraph.dist_comm
        have htri_all : G.dist w₁ y ≤ G.dist w₁ u + G.dist u y := hconn.dist_triangle
        have htri_uy : G.dist u y ≤ G.dist u v + G.dist v y := hconn.dist_triangle
        have hle_max := hmax (w₁, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        dsimp only at hle_max
        omega
      · by_contra hlt
        push Not at hlt
        have hd_step : G.dist y w₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw₂
        have hd_tri : G.dist x w₂ ≤ G.dist x y + G.dist y w₂ := hconn.dist_triangle
        have hvw₂ : G.dist v w₂ ≤ G.dist v y + G.dist y w₂ := hconn.dist_triangle
        have htri_all : G.dist x w₂ ≤ G.dist x v + G.dist v w₂ := hconn.dist_triangle
        have htri_xv : G.dist x v ≤ G.dist x u + G.dist u v := hconn.dist_triangle
        have hle_max := hmax (x, w₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        dsimp only at hle_max
        omega
    rcases hvc ((strongResolvingGraph_adj G x y).mpr ⟨hxy_ne, hmmd⟩) with hxS | hyS
    · refine ⟨x, hxS, (stronglyResolves_iff_dist hconn x u v).mpr (Or.inl ?_)⟩
      have htri_xv : G.dist x v ≤ G.dist x u + G.dist u v := hconn.dist_triangle
      have htri_xy : G.dist x y ≤ G.dist x v + G.dist v y := hconn.dist_triangle
      have hcomm_vu : G.dist v u = G.dist u v := SimpleGraph.dist_comm
      have hcomm_ux : G.dist u x = G.dist x u := SimpleGraph.dist_comm
      have hcomm_vx : G.dist v x = G.dist x v := SimpleGraph.dist_comm
      omega
    · refine ⟨y, hyS, (stronglyResolves_iff_dist hconn y u v).mpr (Or.inr ?_)⟩
      have htri_uy : G.dist u y ≤ G.dist u v + G.dist v y := hconn.dist_triangle
      have htri_xy : G.dist x y ≤ G.dist x u + G.dist u y := hconn.dist_triangle
      omega

/-- Oellermann--Peters-Fransen theorem: for any finite connected graph `G`,
$\beta_S(G) = \mathrm{vc}(G_{\mathrm{SR}})$. -/
theorem strongMetricDim_eq_vertexCoverNum [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    strongMetricDim G = (strongResolvingGraph G).vertexCoverNum.toNat := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hCenc, hC⟩ := (strongResolvingGraph G).vertexCoverNum_exists
    let S : Finset V := C.toFinset
    have hS : IsStrongResolvingSet G (S : Set V) := by
      rw [Set.coe_toFinset, isStrongResolvingSet_iff_isVertexCover hconn]
      exact hC
    have hle : strongMetricDim G ≤ S.card := strongMetricDim_le_of_isStrongResolvingSet hS
    have hcard : (S.card : ℕ∞) = (strongResolvingGraph G).vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hCenc]
    have htoNat : S.card = (strongResolvingGraph G).vertexCoverNum.toNat := by
      rw [← hcard, ENat.toNat_natCast]
    exact hle.trans_eq htoNat
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_strongMetricDim hconn
    have hvc : (strongResolvingGraph G).IsVertexCover (S : Set V) :=
      (isStrongResolvingSet_iff_isVertexCover hconn (S : Set V)).mp hS
    have hle : (strongResolvingGraph G).vertexCoverNum ≤ (S.card : ℕ∞) := by
      simpa using hvc.vertexCoverNum_le
    have htoNat := ENat.toNat_le_toNat hle (ENat.natCast_ne_top S.card)
    simpa [hcard] using htoNat

/-- Combined Oellermann--Peters-Fransen and Gallai formula for strong metric dimension: for any
finite connected graph `G`, $\beta_S(G) = |V(G)| - \mathrm{ind}(G_{\mathrm{SR}})$. -/
theorem strongMetricDim_eq_card_sub_indepNum [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    strongMetricDim G = Fintype.card V - (strongResolvingGraph G).indepNum := by
  rw [strongMetricDim_eq_vertexCoverNum hconn,
    vertexCoverNum_eq_card_sub_indepNum (strongResolvingGraph G)]

end StrongResolvingGraph

/-! ### 3. Doubly Resolving Sets, Doubly Metric Dimension, and Equidistant Dimension -/

section DoublyAndEquidistantDimension

variable {V W : Type*}

/-- Vertices `x, y` *doubly resolve* vertices `u, v` in `G` if
`d(u, x) - d(u, y) ≠ d(v, x) - d(v, y)` as integers. -/
def DoublyResolves (G : SimpleGraph V) (x y u v : V) : Prop :=
  (G.dist u x : ℤ) - (G.dist u y : ℤ) ≠ (G.dist v x : ℤ) - (G.dist v y : ℤ)

/-- Definitional expansion of `DoublyResolves`. -/
theorem doublyResolves_def (G : SimpleGraph V) (x y u v : V) :
    DoublyResolves G x y u v ↔
      (G.dist u x : ℤ) - (G.dist u y : ℤ) ≠ (G.dist v x : ℤ) - (G.dist v y : ℤ) := Iff.rfl

/-- Equivalent difference-across-vertices formulation of `DoublyResolves`:
`d(u, x) - d(v, x) ≠ d(u, y) - d(v, y)`. -/
theorem doublyResolves_iff_sub_ne (G : SimpleGraph V) (x y u v : V) :
    DoublyResolves G x y u v ↔
      (G.dist u x : ℤ) - (G.dist v x : ℤ) ≠ (G.dist u y : ℤ) - (G.dist v y : ℤ) := by
  rw [doublyResolves_def]; omega

/-- Subtraction-free natural-number characterization of `DoublyResolves`:
`G.dist u x + G.dist v y ≠ G.dist v x + G.dist u y`. -/
theorem doublyResolves_iff_add_ne (G : SimpleGraph V) (x y u v : V) :
    DoublyResolves G x y u v ↔ G.dist u x + G.dist v y ≠ G.dist v x + G.dist u y := by
  rw [doublyResolves_def]; omega

/-- Symmetry of `DoublyResolves` in the resolving pair `x, y`. -/
theorem DoublyResolves.symm_left {G : SimpleGraph V} {x y u v : V}
    (h : DoublyResolves G x y u v) : DoublyResolves G y x u v := by
  rw [doublyResolves_iff_add_ne] at h ⊢; omega

/-- Symmetry of `DoublyResolves` in the resolved pair `u, v`. -/
theorem DoublyResolves.symm_right {G : SimpleGraph V} {x y u v : V}
    (h : DoublyResolves G x y u v) : DoublyResolves G x y v u :=
  h.symm

/-- A vertex subset `D` is a *doubly resolving set* of `G` if every pair of distinct vertices is
doubly resolved by two vertices in `D`. -/
def IsDoublyResolvingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ x ∈ D, ∃ y ∈ D, DoublyResolves G x y u v

/-- Definitional expansion of `IsDoublyResolvingSet`. -/
theorem isDoublyResolvingSet_def (G : SimpleGraph V) (D : Set V) :
    IsDoublyResolvingSet G D ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ x ∈ D, ∃ y ∈ D, DoublyResolves G x y u v := Iff.rfl

/-- Any superset of a doubly resolving set is a doubly resolving set. -/
theorem IsDoublyResolvingSet.mono {G : SimpleGraph V} {D T : Set V} (hDT : D ⊆ T)
    (hD : IsDoublyResolvingSet G D) : IsDoublyResolvingSet G T := fun _ _ huv ↦
  let ⟨x, hx, y, hy, hres⟩ := hD huv
  ⟨x, hDT hx, y, hDT hy, hres⟩

/-- On a connected graph, `Set.univ` is a doubly resolving set. -/
theorem isDoublyResolvingSet_univ {G : SimpleGraph V} (hconn : G.Connected) :
    IsDoublyResolvingSet G (Set.univ : Set V) := by
  intro u v huv
  refine ⟨u, Set.mem_univ u, v, Set.mem_univ v, (doublyResolves_iff_add_ne G u v u v).mpr ?_⟩
  have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
  have hcomm : G.dist v u = G.dist u v := SimpleGraph.dist_comm
  simp only [SimpleGraph.dist_self]
  omega

/-- Sufficient condition for a doubly resolving set: if for every `u ≠ v` there exist `x ∈ D`
resolving `u, v` (`G.dist u x ≠ G.dist v x`) and `y ∈ D` equidistant to `u, v`
(`G.dist u y = G.dist v y`), then `D` is a doubly resolving set of `G`. -/
theorem isDoublyResolvingSet_of_resolves_and_eq_dist {G : SimpleGraph V} {D : Set V}
    (hres : ∀ ⦃u v : V⦄, u ≠ v → ∃ x ∈ D, G.dist u x ≠ G.dist v x)
    (heq : ∀ ⦃u v : V⦄, u ≠ v → ∃ y ∈ D, G.dist u y = G.dist v y) :
    IsDoublyResolvingSet G D := by
  intro u v huv
  obtain ⟨x, hx, hne⟩ := hres huv
  obtain ⟨y, hy, hdy⟩ := heq huv
  exact ⟨x, hx, y, hy, (doublyResolves_iff_add_ne G x y u v).mpr (by omega)⟩

/-- Every doubly resolving set of a connected graph is a metric generator (resolving set). -/
theorem IsDoublyResolvingSet.isMetricGenerator {G : SimpleGraph V} (hconn : G.Connected)
    {D : Set V} (hD : IsDoublyResolvingSet G D) : G.IsMetricGenerator D := by
  rw [hconn.isMetricGenerator_iff_dist]
  intro u v huv
  obtain ⟨x, hx, y, hy, hres⟩ := hD huv
  rw [doublyResolves_iff_add_ne] at hres
  by_cases hdx : G.dist x u ≠ G.dist x v
  · exact ⟨x, hx, hdx⟩
  · push Not at hdx
    refine ⟨y, hy, fun hdy ↦ hres ?_⟩
    have hux : G.dist u x = G.dist x u := SimpleGraph.dist_comm
    have hvx : G.dist v x = G.dist x v := SimpleGraph.dist_comm
    have huy : G.dist u y = G.dist y u := SimpleGraph.dist_comm
    have hvy : G.dist v y = G.dist y v := SimpleGraph.dist_comm
    omega

/-- The *doubly metric dimension* $\psi(G)$ of a simple graph `G`, defined as the infimum of
cardinalities of finite doubly resolving sets of `G`. -/
noncomputable def doublyMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ IsDoublyResolvingSet G (D : Set V)}

/-- Definitional expansion of `doublyMetricDim`. -/
theorem doublyMetricDim_def (G : SimpleGraph V) :
    doublyMetricDim G =
      sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ IsDoublyResolvingSet G (D : Set V)} := rfl

/-- A vertex subset `D` is a *doubly metric basis* of `G` if `D` is finite, is a doubly resolving
set of `G`, and has cardinality `doublyMetricDim G`. -/
def IsDoublyMetricBasis (G : SimpleGraph V) (D : Set V) : Prop :=
  D.Finite ∧ IsDoublyResolvingSet G D ∧ D.ncard = doublyMetricDim G

/-- Definitional expansion of `IsDoublyMetricBasis`. -/
theorem isDoublyMetricBasis_def (G : SimpleGraph V) (D : Set V) :
    IsDoublyMetricBasis G D ↔
      D.Finite ∧ IsDoublyResolvingSet G D ∧ D.ncard = doublyMetricDim G := Iff.rfl

/-- Every finite connected graph admits a finite doubly resolving set achieving
`doublyMetricDim G`. -/
theorem exists_finset_card_eq_doublyMetricDim [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ D : Finset V, D.card = doublyMetricDim G ∧ IsDoublyResolvingSet G (D : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ D : Finset V, D.card = k ∧ IsDoublyResolvingSet G (D : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using isDoublyResolvingSet_univ hconn⟩

/-- Any finite doubly resolving set `D` gives the upper bound `doublyMetricDim G ≤ D.card`. -/
theorem doublyMetricDim_le_of_isDoublyResolvingSet {G : SimpleGraph V} {D : Finset V}
    (hD : IsDoublyResolvingSet G (D : Set V)) : doublyMetricDim G ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, hD⟩

/-- Lower-bound criterion for `doublyMetricDim`: on a finite connected graph, if every finite
doubly resolving set has cardinality at least `m`, then `m ≤ doublyMetricDim G`. -/
theorem le_doublyMetricDim_of_forall [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {m : ℕ}
    (h : ∀ D : Finset V, IsDoublyResolvingSet G (D : Set V) → m ≤ D.card) :
    m ≤ doublyMetricDim G := by
  obtain ⟨D, hcard, hD⟩ := exists_finset_card_eq_doublyMetricDim hconn
  exact hcard ▸ h D hD

/-- On any finite connected graph, the metric dimension is at most the doubly metric dimension:
$\beta(G) \le \psi(G)$. -/
theorem metricDim_le_doublyMetricDim [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.metricDim ≤ doublyMetricDim G := by
  obtain ⟨D, hcard, hD⟩ := exists_finset_card_eq_doublyMetricDim hconn
  exact (SimpleGraph.metricDim_le_of_isMetricGenerator (hD.isMetricGenerator hconn)).trans_eq hcard

/-- Graph isomorphisms preserve doubly resolving sets. -/
theorem iso_isDoublyResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {D : Set V} : IsDoublyResolvingSet H (f '' D) ↔ IsDoublyResolvingSet G D := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, hy, rfl⟩, hres⟩ := h (f.injective.ne huv)
    exact ⟨x, hx, y, hy, by simpa [doublyResolves_def] using hres⟩
  · obtain ⟨x, hx, y, hy, hres⟩ := h (f.symm.injective.ne huv)
    refine ⟨f x, Set.mem_image_of_mem f hx, f y, Set.mem_image_of_mem f hy, ?_⟩
    rw [doublyResolves_def] at hres ⊢
    have hux : H.dist u (f x) = G.dist (f.symm u) x := by
      simpa using f.dist_eq (f.symm u) x
    have huy : H.dist u (f y) = G.dist (f.symm u) y := by
      simpa using f.dist_eq (f.symm u) y
    have hvx : H.dist v (f x) = G.dist (f.symm v) x := by
      simpa using f.dist_eq (f.symm v) x
    have hvy : H.dist v (f y) = G.dist (f.symm v) y := by
      simpa using f.dist_eq (f.symm v) y
    rw [hux, huy, hvx, hvy]
    exact hres

/-- Graph isomorphisms preserve the doubly metric dimension. -/
theorem iso_doublyMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    doublyMetricDim G = doublyMetricDim H := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨D, rfl, hD⟩
    exact ⟨D.image f, Finset.card_image_of_injective D f.injective,
      by rw [Finset.coe_image]; exact (iso_isDoublyResolvingSet_iff f).mpr hD⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact (iso_isDoublyResolvingSet_iff f.symm).mpr hT⟩

/-- A vertex subset `S` is a *distance-equalizer* (or *equidistant*) set of `G` if every pair of
distinct vertices outside `S` has equal extended distance to at least one vertex in `S`. -/
def IsEquidistantSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → ∃ w ∈ S, G.edist u w = G.edist v w

/-- Definitional expansion of `IsEquidistantSet`. -/
theorem isEquidistantSet_def (G : SimpleGraph V) (S : Set V) :
    IsEquidistantSet G S ↔
      ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → ∃ w ∈ S, G.edist u w = G.edist v w := Iff.rfl

/-- On a connected graph, `IsEquidistantSet` can be checked using natural-number `G.dist`. -/
theorem isEquidistantSet_iff_dist {G : SimpleGraph V} (hconn : G.Connected) (S : Set V) :
    IsEquidistantSet G S ↔
      ∀ ⦃u v : V⦄, u ∉ S → v ∉ S → u ≠ v → ∃ w ∈ S, G.dist u w = G.dist v w := by
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [← (hconn u w).coe_dist_eq_edist, ← (hconn v w).coe_dist_eq_edist, Nat.cast_inj]

/-- The full vertex set `Set.univ` is vacuously an equidistant set of `G`. -/
theorem isEquidistantSet_univ (G : SimpleGraph V) : IsEquidistantSet G (Set.univ : Set V) :=
  fun _ _ hu _ _ ↦ (hu (Set.mem_univ _)).elim

/-- The *equidistant dimension* $\mathrm{eqdim}(G)$ of a simple graph `G`, defined as the minimum
cardinality of a finite equidistant set of `G`. -/
noncomputable def equidistantDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEquidistantSet G (S : Set V)}

/-- Definitional expansion of `equidistantDim`. -/
theorem equidistantDim_def (G : SimpleGraph V) :
    equidistantDim G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEquidistantSet G (S : Set V)} := rfl

/-- Every finite simple graph admits a finite equidistant set achieving `equidistantDim G`. -/
theorem exists_finset_card_eq_equidistantDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = equidistantDim G ∧ IsEquidistantSet G (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEquidistantSet G (S : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using isEquidistantSet_univ G⟩

/-- Any finite equidistant set `S` gives the upper bound `equidistantDim G ≤ S.card`. -/
theorem equidistantDim_le_of_isEquidistantSet {G : SimpleGraph V} {S : Finset V}
    (hS : IsEquidistantSet G (S : Set V)) : equidistantDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Lower-bound criterion for `equidistantDim`: on a finite graph, if every finite equidistant set
has cardinality at least `m`, then `m ≤ equidistantDim G`. -/
theorem le_equidistantDim_of_forall [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : ∀ S : Finset V, IsEquidistantSet G (S : Set V) → m ≤ S.card) :
    m ≤ equidistantDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_equidistantDim G
  exact hcard ▸ h S hS

/-- Graph isomorphisms preserve equidistant sets. -/
theorem iso_isEquidistantSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : IsEquidistantSet H (f '' S) ↔ IsEquidistantSet G S := by
  refine ⟨fun h u v hu hv huv ↦ ?_, fun h u v hu hv huv ↦ ?_⟩
  · have hfu : f u ∉ f '' S := fun ⟨z, hz, hEq⟩ ↦ hu (f.injective hEq ▸ hz)
    have hfv : f v ∉ f '' S := fun ⟨z, hz, hEq⟩ ↦ hv (f.injective hEq ▸ hz)
    obtain ⟨w', ⟨w, hw, rfl⟩, hd⟩ := h hfu hfv (f.injective.ne huv)
    exact ⟨w, hw, by simpa using hd⟩
  · have hsu : f.symm u ∉ S := fun hs ↦ hu ⟨f.symm u, hs, f.apply_symm_apply u⟩
    have hsv : f.symm v ∉ S := fun hs ↦ hv ⟨f.symm v, hs, f.apply_symm_apply v⟩
    obtain ⟨w, hw, hd⟩ := h hsu hsv (f.symm.injective.ne huv)
    refine ⟨f w, Set.mem_image_of_mem f hw, ?_⟩
    rw [← f.apply_symm_apply u, ← f.apply_symm_apply v, f.edist_eq, f.edist_eq]
    exact hd

/-- Graph isomorphisms preserve the equidistant dimension. -/
theorem iso_equidistantDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    equidistantDim G = equidistantDim H := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact (iso_isEquidistantSet_iff f).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact (iso_isEquidistantSet_iff f.symm).mpr hT⟩

end DoublyAndEquidistantDimension

/-! ### 4. Integer Linear Programming Formulations -/

section ILPFormulations

/-- Coefficient matrix $A_{(u,v),i}$ for the strong metric dimension ILP model on `Fin n`: equals
`1` when `d(u, i) = d(u, v) + d(v, i)` or `d(v, i) = d(v, u) + d(u, i)`, and `0` otherwise. -/
noncomputable def strongILPMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (u v i : Fin n) : ℕ :=
  if G.dist u i = G.dist u v + G.dist v i ∨ G.dist v i = G.dist v u + G.dist u i then 1 else 0

/-- Definitional expansion of `strongILPMatrix`. -/
theorem strongILPMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) (u v i : Fin n) :
    strongILPMatrix G u v i =
      if G.dist u i = G.dist u v + G.dist v i ∨ G.dist v i = G.dist v u + G.dist u i
      then 1 else 0 := rfl

private lemma strongILPMatrix_eq_one_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (u v i : Fin n) :
    strongILPMatrix G u v i = 1 ↔ StronglyResolves G i u v := by
  rw [strongILPMatrix_def, stronglyResolves_iff_dist hconn]
  split_ifs with h
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases h with h1 | h2
    · exact Or.inr h1.symm
    · exact Or.inl h2.symm
  · refine ⟨fun h0 ↦ absurd h0 (by decide), fun hres ↦ (h ?_).elim⟩
    rcases hres with h1 | h2
    · exact Or.inr h1.symm
    · exact Or.inl h2.symm

/-- Feasibility predicate for the strong metric dimension ILP on `SimpleGraph (Fin n)`: binary
indicator variables `y : Fin n → ℕ` satisfying `1 ≤ ∑ i, strongILPMatrix G u v i * y i` for all
`u < v`. -/
def IsStrongILPFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, y i = 0 ∨ y i = 1) ∧
    ∀ u v : Fin n, u < v → 1 ≤ ∑ i : Fin n, strongILPMatrix G u v i * y i

/-- Definitional expansion of `IsStrongILPFeasible`. -/
theorem isStrongILPFeasible_def {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → ℕ) :
    IsStrongILPFeasible G y ↔
      (∀ i : Fin n, y i = 0 ∨ y i = 1) ∧
        ∀ u v : Fin n, u < v → 1 ≤ ∑ i : Fin n, strongILPMatrix G u v i * y i := Iff.rfl

/-- Bijection between feasible binary vectors `y` of the strong metric dimension ILP and strong
resolving sets `{i | y i = 1}` on a connected graph `G : SimpleGraph (Fin n)`. -/
theorem isStrongILPFeasible_iff_isStrongResolvingSet {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (y : Fin n → ℕ) :
    IsStrongILPFeasible G y ↔
      (∀ i : Fin n, y i = 0 ∨ y i = 1) ∧
        IsStrongResolvingSet G ((Finset.univ.filter fun i : Fin n ↦ y i = 1) : Set (Fin n)) := by
  refine ⟨fun ⟨hbin, hsum⟩ ↦ ⟨hbin, fun u v huv ↦ ?_⟩, fun ⟨hbin, hS⟩ ↦ ⟨hbin, fun u v huv ↦ ?_⟩⟩
  · have extract : ∀ a b : Fin n, a < b → ∃ i : Fin n, y i = 1 ∧ StronglyResolves G i a b := by
      intro a b hab
      obtain ⟨i, _, hi_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp (hsum a b hab))
      have hy1 : y i = 1 := by
        rcases hbin i with h0 | h1
        · simp [h0] at hi_ne
        · exact h1
      have hA1 : strongILPMatrix G a b i = 1 := by
        rw [strongILPMatrix_def] at hi_ne ⊢
        split_ifs at hi_ne ⊢ with h
        · rfl
        · simp at hi_ne
      exact ⟨i, hy1, (strongILPMatrix_eq_one_iff hconn a b i).mp hA1⟩
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · obtain ⟨i, hi, hres⟩ := extract u v hlt
      exact ⟨i, by simp [hi], hres⟩
    · exact (huv rfl).elim
    · obtain ⟨i, hi, hres⟩ := extract v u hgt
      exact ⟨i, by simp [hi], hres.symm⟩
  · obtain ⟨i, hiS, hres⟩ := hS huv.ne
    have hy1 : y i = 1 := by simpa using hiS
    have hA1 : strongILPMatrix G u v i = 1 := (strongILPMatrix_eq_one_iff hconn u v i).mpr hres
    have hterm : 1 ≤ strongILPMatrix G u v i * y i := by rw [hA1, hy1]
    exact hterm.trans
      (Finset.single_le_sum (f := fun j ↦ strongILPMatrix G u v j * y j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma sum_eq_card_filter_of_binary {n : ℕ} {y : Fin n → ℕ}
    (hbin : ∀ i : Fin n, y i = 0 ∨ y i = 1) :
    (∑ i : Fin n, y i) = (Finset.univ.filter fun i : Fin n ↦ y i = 1).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hbin i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact optimality equivalence for the strong metric dimension ILP: on a connected graph
`G : SimpleGraph (Fin n)`, `strongMetricDim G` equals the minimum objective value
`∑ i, y i` over all feasible binary vectors `y`. -/
theorem strongMetricDim_eq_sInf_ilp {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) :
    strongMetricDim G =
      sInf {k : ℕ | ∃ y : Fin n → ℕ, IsStrongILPFeasible G y ∧ (∑ i : Fin n, y i) = k} := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    let y : Fin n → ℕ := fun i ↦ if i ∈ S then 1 else 0
    have hbin : ∀ i : Fin n, y i = 0 ∨ y i = 1 := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [y, hi]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ y i = 1) = S := by ext i; simp [y]
    refine ⟨y, (isStrongILPFeasible_iff_isStrongResolvingSet hconn y).mpr
      ⟨hbin, by rwa [hfilt]⟩, ?_⟩
    rw [sum_eq_card_filter_of_binary hbin, hfilt]
  · rintro ⟨y, hfeas, rfl⟩
    obtain ⟨hbin, hS⟩ := (isStrongILPFeasible_iff_isStrongResolvingSet hconn y).mp hfeas
    exact ⟨Finset.univ.filter fun i : Fin n ↦ y i = 1,
      (sum_eq_card_filter_of_binary hbin).symm, hS⟩

/-- Coefficient matrix $A_{(u,v),(i,j)}$ for the doubly metric dimension ILP model on `Fin n`:
equals `1` when `d(u, i) - d(v, i) ≠ d(u, j) - d(v, j)` and `0` otherwise. -/
noncomputable def doublyILPMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (u v i j : Fin n) : ℕ :=
  if (G.dist u i : ℤ) - (G.dist v i : ℤ) ≠ (G.dist u j : ℤ) - (G.dist v j : ℤ) then 1 else 0

/-- Definitional expansion of `doublyILPMatrix`. -/
theorem doublyILPMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) (u v i j : Fin n) :
    doublyILPMatrix G u v i j =
      if (G.dist u i : ℤ) - (G.dist v i : ℤ) ≠ (G.dist u j : ℤ) - (G.dist v j : ℤ)
      then 1 else 0 := rfl

private lemma doublyILPMatrix_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v i j : Fin n) :
    doublyILPMatrix G u v i j = 1 ↔ DoublyResolves G i j u v := by
  rw [doublyILPMatrix_def, doublyResolves_iff_sub_ne]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hres ↦ (h hres).elim⟩

/-- Feasibility predicate for the doubly metric dimension ILP on `SimpleGraph (Fin n)`: binary
variables `x` (for `i < j`) and `y` satisfying the doubly-resolving covering inequalities and
McCormick linearization inequalities `(x i j : ℚ) ≤ (1 / 2) * y i + (1 / 2) * y j` and
`y i + y j - 1 ≤ x i j`. -/
def IsDoublyILPFeasible {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → Fin n → ℕ) (y : Fin n → ℕ) : Prop :=
  (∀ i j : Fin n, i < j → x i j = 0 ∨ x i j = 1) ∧
    (∀ k : Fin n, y k = 0 ∨ y k = 1) ∧
    (∀ u v : Fin n, u < v →
      1 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), doublyILPMatrix G u v i j * x i j) ∧
    (∀ i j : Fin n, i < j → (x i j : ℚ) ≤ (1 / 2 : ℚ) * y i + (1 / 2 : ℚ) * y j) ∧
    (∀ i j : Fin n, i < j → (y i : ℚ) + y j - 1 ≤ (x i j : ℚ))

/-- Definitional expansion of `IsDoublyILPFeasible`. -/
theorem isDoublyILPFeasible_def {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → Fin n → ℕ) (y : Fin n → ℕ) :
    IsDoublyILPFeasible G x y ↔
      (∀ i j : Fin n, i < j → x i j = 0 ∨ x i j = 1) ∧
        (∀ k : Fin n, y k = 0 ∨ y k = 1) ∧
        (∀ u v : Fin n, u < v →
          1 ≤ ∑ i : Fin n,
            ∑ j ∈ Finset.univ.filter (i < ·), doublyILPMatrix G u v i j * x i j) ∧
        (∀ i j : Fin n, i < j → (x i j : ℚ) ≤ (1 / 2 : ℚ) * y i + (1 / 2 : ℚ) * y j) ∧
        (∀ i j : Fin n, i < j → (y i : ℚ) + y j - 1 ≤ (x i j : ℚ)) := Iff.rfl

/-- For binary values `yi, yj ∈ {0, 1}`, the two linear inequalities
`xij ≤ (1/2) yi + (1/2) yj` and `yi + yj - 1 ≤ xij` force `xij = 1 ↔ yi = 1 ∧ yj = 1`. -/
theorem doublyILP_binary_and_iff {xij yi yj : ℕ}
    (hyi : yi = 0 ∨ yi = 1) (hyj : yj = 0 ∨ yj = 1)
    (hle : (xij : ℚ) ≤ (1 / 2 : ℚ) * yi + (1 / 2 : ℚ) * yj)
    (hge : (yi : ℚ) + yj - 1 ≤ (xij : ℚ)) :
    xij = 1 ↔ yi = 1 ∧ yj = 1 := by
  have h1 : (2 : ℚ) * xij ≤ yi + yj := by linarith
  have h2 : (yi : ℚ) + yj ≤ xij + 1 := by linarith
  have hnat1 : 2 * xij ≤ yi + yj := by exact_mod_cast h1
  have hnat2 : yi + yj ≤ xij + 1 := by exact_mod_cast h2
  omega

/-- Characterization of feasible solutions `(x, y)` of the doubly metric dimension ILP in terms of
doubly resolving sets `{k | y k = 1}`. -/
theorem isDoublyILPFeasible_iff_isDoublyResolvingSet {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → Fin n → ℕ) (y : Fin n → ℕ) :
    IsDoublyILPFeasible G x y ↔
      (∀ i j : Fin n, i < j → x i j = 0 ∨ x i j = 1) ∧
        (∀ k : Fin n, y k = 0 ∨ y k = 1) ∧
        (∀ i j : Fin n, i < j → (x i j = 1 ↔ y i = 1 ∧ y j = 1)) ∧
        IsDoublyResolvingSet G ((Finset.univ.filter fun k : Fin n ↦ y k = 1) : Set (Fin n)) := by
  refine ⟨fun ⟨hxbin, hybin, hcov, hle, hge⟩ ↦ ?_, fun ⟨hxbin, hybin, hxiff, hD⟩ ↦ ?_⟩
  · have hxiff : ∀ i j : Fin n, i < j → (x i j = 1 ↔ y i = 1 ∧ y j = 1) := fun i j hij ↦
      doublyILP_binary_and_iff (hybin i) (hybin j) (hle i j hij) (hge i j hij)
    refine ⟨hxbin, hybin, hxiff, fun u v huv ↦ ?_⟩
    have extract : ∀ a b : Fin n, a < b →
        ∃ i j : Fin n, y i = 1 ∧ y j = 1 ∧ DoublyResolves G i j a b := by
      intro a b hab
      obtain ⟨i, _, hi_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp (hcov a b hab))
      obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
      have hij : i < j := (Finset.mem_filter.mp hj_mem).2
      have hx1 : x i j = 1 := by
        rcases hxbin i j hij with h0 | h1
        · simp [h0] at hj_ne
        · exact h1
      have ⟨hyi, hyj⟩ := (hxiff i j hij).mp hx1
      have hA1 : doublyILPMatrix G a b i j = 1 := by
        rw [doublyILPMatrix_def] at hj_ne ⊢
        split_ifs at hj_ne ⊢ with h
        · rfl
        · simp at hj_ne
      exact ⟨i, j, hyi, hyj, (doublyILPMatrix_eq_one_iff G a b i j).mp hA1⟩
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · obtain ⟨i, j, hyi, hyj, hres⟩ := extract u v hlt
      exact ⟨i, by simp [hyi], j, by simp [hyj], hres⟩
    · exact (huv rfl).elim
    · obtain ⟨i, j, hyi, hyj, hres⟩ := extract v u hgt
      exact ⟨i, by simp [hyi], j, by simp [hyj], hres.symm_right⟩
  · refine ⟨hxbin, hybin, fun u v huv ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨a, haD, b, hbD, hres⟩ := hD huv.ne
      have hya : y a = 1 := by simpa using haD
      have hyb : y b = 1 := by simpa using hbD
      have hab_ne : a ≠ b := by
        rintro rfl; rw [doublyResolves_def] at hres; exact hres (by ring)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hx1 : x a b = 1 := (hxiff a b hlt).mpr ⟨hya, hyb⟩
        have hA1 : doublyILPMatrix G u v a b = 1 :=
          (doublyILPMatrix_eq_one_iff G u v a b).mpr hres
        have hmem_b : b ∈ Finset.univ.filter (a < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩
        have hinner : 1 ≤ ∑ j ∈ Finset.univ.filter (a < ·), doublyILPMatrix G u v a j * x a j :=
          (show 1 ≤ doublyILPMatrix G u v a b * x a b by rw [hA1, hx1]).trans
            (Finset.single_le_sum (f := fun j ↦ doublyILPMatrix G u v a j * x a j)
              (fun _ _ ↦ Nat.zero_le _) hmem_b)
        exact hinner.trans
          (Finset.single_le_sum
            (f := fun i ↦ ∑ j ∈ Finset.univ.filter (i < ·), doublyILPMatrix G u v i j * x i j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
      · exact (hab_ne rfl).elim
      · have hx1 : x b a = 1 := (hxiff b a hgt).mpr ⟨hyb, hya⟩
        have hA1 : doublyILPMatrix G u v b a = 1 :=
          (doublyILPMatrix_eq_one_iff G u v b a).mpr hres.symm_left
        have hmem_a : a ∈ Finset.univ.filter (b < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩
        have hinner : 1 ≤ ∑ j ∈ Finset.univ.filter (b < ·), doublyILPMatrix G u v b j * x b j :=
          (show 1 ≤ doublyILPMatrix G u v b a * x b a by rw [hA1, hx1]).trans
            (Finset.single_le_sum (f := fun j ↦ doublyILPMatrix G u v b j * x b j)
              (fun _ _ ↦ Nat.zero_le _) hmem_a)
        exact hinner.trans
          (Finset.single_le_sum
            (f := fun i ↦ ∑ j ∈ Finset.univ.filter (i < ·), doublyILPMatrix G u v i j * x i j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
    · have hiff := hxiff i j hij
      have hxb := hxbin i j hij
      have hyib := hybin i
      have hyjb := hybin j
      have hnat : 2 * x i j ≤ y i + y j := by omega
      have hq : (2 : ℚ) * (x i j : ℚ) ≤ (y i : ℚ) + (y j : ℚ) := by exact_mod_cast hnat
      linarith
    · have hiff := hxiff i j hij
      have hxb := hxbin i j hij
      have hyib := hybin i
      have hyjb := hybin j
      have hnat : y i + y j ≤ x i j + 1 := by omega
      have hq : (y i : ℚ) + (y j : ℚ) ≤ (x i j : ℚ) + 1 := by exact_mod_cast hnat
      linarith

/-- Exact optimality equivalence for the doubly metric dimension ILP: on a connected graph
`G : SimpleGraph (Fin n)`, `doublyMetricDim G` equals the minimum objective value
`∑ k, y k` over all feasible binary pairs `(x, y)`. -/
theorem doublyMetricDim_eq_sInf_ilp {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) :
    doublyMetricDim G =
      sInf {k : ℕ | ∃ (x : Fin n → Fin n → ℕ) (y : Fin n → ℕ),
        IsDoublyILPFeasible G x y ∧ (∑ k : Fin n, y k) = k} := by
  classical
  have toFeas : ∀ D : Finset (Fin n), IsDoublyResolvingSet G (D : Set (Fin n)) →
      ∃ (x : Fin n → Fin n → ℕ) (y : Fin n → ℕ),
        IsDoublyILPFeasible G x y ∧ (∑ k : Fin n, y k) = D.card := by
    intro D hD
    let y : Fin n → ℕ := fun i ↦ if i ∈ D then 1 else 0
    let x : Fin n → Fin n → ℕ := fun i j ↦ if i ∈ D ∧ j ∈ D then 1 else 0
    have hybin : ∀ i : Fin n, y i = 0 ∨ y i = 1 := fun i ↦ by
      by_cases hi : i ∈ D <;> simp [y, hi]
    have hxbin : ∀ i j : Fin n, i < j → x i j = 0 ∨ x i j = 1 := fun i j _ ↦ by
      by_cases hij : i ∈ D ∧ j ∈ D <;> simp [x, hij]
    have hxiff : ∀ i j : Fin n, i < j → (x i j = 1 ↔ y i = 1 ∧ y j = 1) := fun i j _ ↦ by
      simp [x, y]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ y i = 1) = D := by ext i; simp [y]
    refine ⟨x, y, (isDoublyILPFeasible_iff_isDoublyResolvingSet G x y).mpr
      ⟨hxbin, hybin, hxiff, by rwa [hfilt]⟩, ?_⟩
    rw [sum_eq_card_filter_of_binary hybin, hfilt]
  refine le_antisymm ?_ ?_
  · have hne : {k : ℕ | ∃ (x : Fin n → Fin n → ℕ) (y : Fin n → ℕ),
        IsDoublyILPFeasible G x y ∧ (∑ k : Fin n, y k) = k}.Nonempty := by
      obtain ⟨x, y, hfeas, hsum⟩ :=
        toFeas Finset.univ (by simpa using isDoublyResolvingSet_univ hconn)
      exact ⟨n, x, y, hfeas, by simpa using hsum⟩
    refine le_csInf hne ?_
    rintro k ⟨x, y, hfeas, rfl⟩
    obtain ⟨_, hybin, _, hD⟩ := (isDoublyILPFeasible_iff_isDoublyResolvingSet G x y).mp hfeas
    rw [sum_eq_card_filter_of_binary hybin]
    exact doublyMetricDim_le_of_isDoublyResolvingSet hD
  · obtain ⟨D, hcard, hD⟩ := exists_finset_card_eq_doublyMetricDim hconn
    obtain ⟨x, y, hfeas, hsum⟩ := toFeas D hD
    exact Nat.sInf_le ⟨x, y, hfeas, hsum.trans hcard⟩

end ILPFormulations

/-! ### 5. Concrete Benchmark Evaluations on Complete Graphs -/

section Benchmarks

private lemma connected_top_fin_three : (⊤ : SimpleGraph (Fin 3)).Connected :=
  SimpleGraph.connected_top

/-- On the complete graph `K₃ = (⊤ : SimpleGraph (Fin 3))`, the strong resolving graph coincides
with `K₃` itself because all pairs of distinct vertices lie at diameter `1`. -/
theorem strongResolvingGraph_top_fin_three :
    strongResolvingGraph (⊤ : SimpleGraph (Fin 3)) = ⊤ := by
  ext u v
  rw [strongResolvingGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  apply mutuallyMaximallyDistant_of_edist_eq_ediam
  rw [SimpleGraph.edist_top_of_ne huv, SimpleGraph.ediam_top]

/-- Benchmark evaluation: the strong metric dimension of `(⊤ : SimpleGraph (Fin 3))` is `2`. -/
theorem strongMetricDim_top_fin_three :
    strongMetricDim (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [strongMetricDim_eq_card_sub_indepNum connected_top_fin_three,
    strongResolvingGraph_top_fin_three, ← SimpleGraph.cliqueNum_compl, compl_top,
    SimpleGraph.cliqueNum_bot]
  simp

/-- Benchmark evaluation: the doubly metric dimension of `(⊤ : SimpleGraph (Fin 3))` is `2`. -/
theorem doublyMetricDim_top_fin_three :
    doublyMetricDim (⊤ : SimpleGraph (Fin 3)) = 2 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin 3) := {0, 1}
    have hcard : D.card = 2 := by decide
    refine (doublyMetricDim_le_of_isDoublyResolvingSet (D := D) ?_).trans_eq hcard
    intro u v huv
    refine ⟨0, by simp [D], 1, by simp [D], (doublyResolves_iff_add_ne _ 0 1 u v).mpr ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.dist_top]
  · refine le_doublyMetricDim_of_forall connected_top_fin_three fun D hD ↦ ?_
    by_contra hlt
    have hle : D.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨w, hw⟩
    have hex : ∃ u v : Fin 3, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
      fin_cases w
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨u, v, huv, _, _⟩ := hex
    obtain ⟨x, hx, y, hy, hres⟩ := hD huv
    have hxw : x = w := Finset.mem_singleton.mp (hw hx)
    have hyw : y = w := Finset.mem_singleton.mp (hw hy)
    subst hxw hyw
    rw [doublyResolves_iff_add_ne] at hres
    exact hres (Nat.add_comm _ _)

/-- Benchmark ILP evaluation: the strong and doubly metric dimension ILP infima on
`(⊤ : SimpleGraph (Fin 3))` both evaluate to `2`. -/
theorem ilp_optima_top_fin_three :
    sInf {k : ℕ | ∃ y : Fin 3 → ℕ,
        IsStrongILPFeasible (⊤ : SimpleGraph (Fin 3)) y ∧ (∑ i : Fin 3, y i) = k} = 2 ∧
      sInf {k : ℕ | ∃ (x : Fin 3 → Fin 3 → ℕ) (y : Fin 3 → ℕ),
        IsDoublyILPFeasible (⊤ : SimpleGraph (Fin 3)) x y ∧ (∑ k : Fin 3, y k) = k} = 2 :=
  ⟨(strongMetricDim_eq_sInf_ilp connected_top_fin_three).symm.trans strongMetricDim_top_fin_three,
    (doublyMetricDim_eq_sInf_ilp connected_top_fin_three).symm.trans doublyMetricDim_top_fin_three⟩

end Benchmarks

end Papers.arxiv_2605_06837
