module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Dart

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Bi-Oriented Flows, Primal Flow Formulation, and Canonical Tree Flows

This module formalizes the bi-oriented incidence operator, $(\mu, \nu)$-feasible flows, the
minimum-cost flow formulation of the shortest-path $1$-Wasserstein distance
$\mathcal{W}_G(\mu, \nu)$, the explicit cut-sum formula for the unique optimal flow on a tree,
and the canonical embedded tree flow $\mathsf{k}[T]$ on spanning trees of a finite connected
simple graph $G$.

## Main declarations

- `Papers.arxiv_2608_14839.biOrientedIncidence`: the bi-oriented vertex-dart incidence operator
  $B : \mathbb{R}^{E'} \to \mathbb{R}^V$.
- `Papers.arxiv_2608_14839.IsFeasibleFlow`: nonnegativity and conservation $B J = \mu - \nu$.
- `Papers.arxiv_2608_14839.graphTransportDist_eq_sInf_isFeasibleFlow`,
  `Papers.arxiv_2608_14839.exists_isFeasibleFlow_graphTransportDist_eq`: minimum-cost flow
  formulation of $\mathcal{W}_G(\mu, \nu)$.
- `Papers.arxiv_2608_14839.SpanningTree`, `Papers.arxiv_2608_14839.treeGraph`,
  `Papers.arxiv_2608_14839.treeTransportDist`, `Papers.arxiv_2608_14839.canonicalTreeFlow`:
  spanning trees, tree-restricted Wasserstein cost $\mathcal{W}_T(\mu, \nu)$, and canonical
  embedded tree flow $\mathsf{k}[T]$.
- `Papers.arxiv_2608_14839.isFeasibleFlow_tree_cost_ge_and_unique`,
  `Papers.arxiv_2608_14839.eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset`: uniqueness
  of the optimal tree flow and its cut-sum formula.
- `Papers.arxiv_2608_14839.sum_canonicalTreeFlow_eq_treeTransportDist`,
  `Papers.arxiv_2608_14839.graphTransportDist_le_treeTransportDist`,
  `Papers.arxiv_2608_14839.treeTransportDist_le_card_sub_one`: total cost identity, lower bound by
  $\mathcal{W}_G(\mu, \nu)$, and the $|V| - 1$ upper bound.

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839`):
  - `\eqref{eq:bi-oriented-edges}`: `SimpleGraph.Dart`.
  - `\label{lem:flow-formulation}`, `\eqref{eq:flow-formulation}`:
    `graphTransportDist_eq_sInf_isFeasibleFlow`, `exists_isFeasibleFlow_graphTransportDist_eq`.
  - `\label{lem:transport-on-trees-formula}`, `\eqref{eq:tree-flow-formula}`:
    `isFeasibleFlow_tree_cost_ge_and_unique`, `canonicalTreeFlow_apply_of_mem`.
  - `\label{def:canonical-embedding}`, `\eqref{eq:canonical-embedding}`,
    `\label{rmk:canonical-embedding}`: `canonicalTreeFlow`, `isFeasibleFlow_canonicalTreeFlow`,
    `eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset`,
    `sum_canonicalTreeFlow_eq_treeTransportDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

/-! ### 1. Bi-Oriented Incidence Matrix and Feasible Flows -/

section FeasibleFlows

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Canonical `Fintype` instance on `H.Dart` induced by `Dart.toProd : H.Dart → V × V`. -/
@[instance_reducible]
noncomputable def finDart (H : SimpleGraph V) : Fintype H.Dart :=
  @Fintype.ofFinite H.Dart (Finite.of_injective Dart.toProd Dart.toProd_injective)

/-- The bi-oriented vertex-dart incidence operator `B : (G.Dart → ℝ) →ₗ[ℝ] (V → ℝ)`, defined by
`(B J) v = ∑_{w ∈ N(v)} J(v, w) - ∑_{w ∈ N(v)} J(w, v)`. -/
noncomputable def biOrientedIncidence : (G.Dart → ℝ) →ₗ[ℝ] (V → ℝ) := by
  classical
  let _ : Fintype G.Dart := finDart G
  exact
    { toFun := fun J v ↦
        ∑ e : G.Dart, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * J e
      map_add' := fun J₁ J₂ ↦ by
        ext v
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c J ↦ by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring }

/-- Definitional evaluation of `biOrientedIncidence`. -/
theorem biOrientedIncidence_apply [DecidableEq V] [Fintype G.Dart]
    (J : G.Dart → ℝ) (v : V) :
    biOrientedIncidence G J v =
      ∑ e : G.Dart, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * J e := by
  classical
  unfold biOrientedIncidence
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr!

/-- Pairing `biOrientedIncidence G J` against any vertex potential `f : V → ℝ` equals the sum of
edge potential differences `(f e.fst - f e.snd) * J e` over all darts `e : G.Dart`. -/
theorem sum_mul_biOrientedIncidence [Fintype G.Dart] (f : V → ℝ) (J : G.Dart → ℝ) :
    ∑ v : V, f v * biOrientedIncidence G J v = ∑ e : G.Dart, (f e.fst - f e.snd) * J e := by
  classical
  simp only [biOrientedIncidence_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : e.fst ≠ e.snd := G.ne_of_adj e.adj
  have hterm : ∀ v : V,
      f v * ((if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * J e) =
        (if v = e.fst then f e.fst * J e else 0) +
          (if v = e.snd then -(f e.snd * J e) else 0) := fun v ↦ by
    by_cases hv1 : v = e.fst
    · subst hv1; simp [hne]
    · by_cases hv2 : v = e.snd
      · subst hv2; simp [Ne.symm hne]
      · have h1 : e.fst ≠ v := Ne.symm hv1
        have h2 : e.snd ≠ v := Ne.symm hv2
        simp [hv1, hv2, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A function `J : G.Dart → ℝ` is a `(μ, ν)`-feasible flow if `J e ≥ 0` for every dart `e` and
`biOrientedIncidence G J = μ - ν`. -/
def IsFeasibleFlow (μ ν : V → ℝ) (J : G.Dart → ℝ) : Prop :=
  (∀ e : G.Dart, 0 ≤ J e) ∧ biOrientedIncidence G J = μ - ν

/-- Definitional equation for `IsFeasibleFlow`. -/
theorem isFeasibleFlow_def (μ ν : V → ℝ) (J : G.Dart → ℝ) :
    IsFeasibleFlow G μ ν J = ((∀ e : G.Dart, 0 ≤ J e) ∧ biOrientedIncidence G J = μ - ν) :=
  rfl

/-- Characterization of `IsFeasibleFlow`. -/
@[simp, grind =]
theorem isFeasibleFlow_iff {μ ν : V → ℝ} {J : G.Dart → ℝ} :
    IsFeasibleFlow G μ ν J ↔ (∀ e : G.Dart, 0 ≤ J e) ∧ biOrientedIncidence G J = μ - ν :=
  Iff.rfl

/-- Every entry of a feasible flow is nonnegative. -/
theorem IsFeasibleFlow.nonneg {G : SimpleGraph V} {μ ν : V → ℝ} {J : G.Dart → ℝ}
    (hJ : IsFeasibleFlow G μ ν J) (e : G.Dart) : 0 ≤ J e :=
  hJ.1 e

/-- Flow conservation `biOrientedIncidence G J = μ - ν` for a feasible flow. -/
theorem IsFeasibleFlow.incidence_eq {G : SimpleGraph V} {μ ν : V → ℝ} {J : G.Dart → ℝ}
    (hJ : IsFeasibleFlow G μ ν J) : biOrientedIncidence G J = μ - ν :=
  hJ.2

/-- Weak flow-potential inequality: for any connected graph `G`, weight vectors `μ, ν`, and
`(μ, ν)`-feasible flow `J`, the shortest-path Wasserstein distance is bounded above by the total
flow `∑ e : G.Dart, J e`. -/
theorem graphTransportDist_le_sum_of_isFeasibleFlow [Fintype G.Dart] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) {J : G.Dart → ℝ}
    (hJ : IsFeasibleFlow G μ ν J) :
    G.graphTransportDist μ ν ≤ ∑ e : G.Dart, J e := by
  obtain ⟨f, hflip, hfeq⟩ := G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn hμ hν
  have hinc : ∀ x : V, μ x - ν x = biOrientedIncidence G J x := fun x ↦ by
    simpa [Pi.sub_apply] using (congrFun hJ.incidence_eq x).symm
  rw [← hfeq]
  simp_rw [hinc]
  rw [sum_mul_biOrientedIncidence]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hdiff : f e.fst - f e.snd ≤ 1 := (le_abs_self _).trans (hflip e.fst e.snd e.adj)
  nlinarith [hJ.nonneg e]

private noncomputable def walkDartCount {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : G.Dart) : ℕ := by
  classical
  exact p.darts.count e

omit [Fintype V] in
private lemma sum_walkDartCount_eq_length [Fintype G.Dart] {u v : V} (p : G.Walk u v) :
    ∑ e : G.Dart, (walkDartCount p e : ℝ) = (p.length : ℝ) := by
  classical
  have hnat : ∑ e : G.Dart, walkDartCount p e = p.darts.length := by
    have hcount : ∀ e : G.Dart, walkDartCount p e = p.darts.count e := fun e ↦ by
      unfold walkDartCount; congr
    simp_rw [hcount]
    rw [← List.sum_toFinset_count_eq_length p.darts]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    rw [List.mem_toFinset] at he
    exact List.count_eq_zero_of_not_mem he
  rw [← Nat.cast_sum, hnat, Walk.length_darts]

omit [Fintype V] in
private lemma sum_sub_mul_walkDartCount {G : SimpleGraph V} [Fintype G.Dart] {u v : V}
    (p : G.Walk u v) (f : V → ℝ) :
    ∑ e : G.Dart, (f e.fst - f e.snd) * (walkDartCount p e : ℝ) = f u - f v := by
  classical
  induction p with
  | nil =>
    have h0 : ∀ (w : V) (e : G.Dart), (walkDartCount (Walk.nil : G.Walk w w) e : ℝ) = 0 :=
      fun _ _ ↦ by unfold walkDartCount; simp
    simp [h0]
  | @cons a b c hab q ih =>
    let d₀ : G.Dart := ⟨(a, b), hab⟩
    have hcount : ∀ e : G.Dart,
        (walkDartCount (Walk.cons hab q) e : ℝ) =
          (if e = d₀ then (1 : ℝ) else 0) + (walkDartCount q e : ℝ) := fun e ↦ by
      have h1 : walkDartCount (Walk.cons hab q) e =
          (if e = d₀ then 1 else 0) + walkDartCount q e := by
        unfold walkDartCount
        rw [Walk.darts_cons, List.count_cons]
        by_cases he : e = d₀
        · subst he; simp [d₀, add_comm]
        · have hne : (d₀ == e) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
          simp [d₀, he, hne]
      rw [h1, Nat.cast_add]
      split_ifs <;> simp
    calc ∑ e : G.Dart, (f e.fst - f e.snd) * (walkDartCount (Walk.cons hab q) e : ℝ)
        = ∑ e : G.Dart, ((f e.fst - f e.snd) * (if e = d₀ then (1 : ℝ) else 0) +
            (f e.fst - f e.snd) * (walkDartCount q e : ℝ)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hcount e, mul_add]
      _ = (∑ e : G.Dart, if e = d₀ then (f e.fst - f e.snd) else 0) +
            ∑ e : G.Dart, (f e.fst - f e.snd) * (walkDartCount q e : ℝ) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> ring
      _ = (f a - f b) + (f b - f c) := by
          have hsingle : (∑ e : G.Dart, if e = d₀ then (f e.fst - f e.snd) else 0) =
              f a - f b := by
            rw [Finset.sum_ite_eq']
            simp [d₀]
          rw [hsingle, ih]
      _ = f a - f c := by ring

/-- **Primal existence**: on a connected finite graph `G`, there
exists a `(μ, ν)`-feasible flow `J` whose total flow equals `G.graphTransportDist μ ν`. -/
theorem exists_isFeasibleFlow_graphTransportDist_eq [Fintype G.Dart] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ∃ J : G.Dart → ℝ, IsFeasibleFlow G μ ν J ∧ ∑ e : G.Dart, J e = G.graphTransportDist μ ν := by
  classical
  obtain ⟨P, hP, hPcost⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq hμ hν
  let walkOf : ∀ x y : V, G.Walk x y := fun x y ↦ (hconn x y).exists_walk_length_eq_dist.choose
  have hwalk_len : ∀ x y : V, (walkOf x y).length = G.dist x y := fun x y ↦
    (hconn x y).exists_walk_length_eq_dist.choose_spec
  let J : G.Dart → ℝ := fun e ↦
    ∑ x : V, ∑ y : V, P x y * (walkDartCount (walkOf x y) e : ℝ)
  refine ⟨J, ⟨fun e ↦ ?_, ?_⟩, ?_⟩
  · refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    exact mul_nonneg (hP.nonneg x y) (Nat.cast_nonneg _)
  · ext v
    let δv : V → ℝ := fun z ↦ if z = v then 1 else 0
    have hpair : ∑ z : V, δv z * biOrientedIncidence G J z = biOrientedIncidence G J v := by
      simp [δv]
    rw [← hpair, sum_mul_biOrientedIncidence]
    have hswap : ∑ e : G.Dart, (δv e.fst - δv e.snd) * J e =
        ∑ x : V, ∑ y : V, P x y *
          ∑ e : G.Dart, (δv e.fst - δv e.snd) * (walkDartCount (walkOf x y) e : ℝ) := by
      simp only [J, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hswap]
    simp_rw [sum_sub_mul_walkDartCount]
    calc ∑ x : V, ∑ y : V, P x y * (δv x - δv y)
        = (∑ x : V, δv x * ∑ y : V, P x y) - (∑ y : V, δv y * ∑ x : V, P x y) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x : V, δv x * μ x) - (∑ y : V, δv y * ν y) := by
          congr 1
          · exact Finset.sum_congr rfl fun x _ ↦ by rw [hP.sum_snd x]
          · exact Finset.sum_congr rfl fun y _ ↦ by rw [hP.sum_fst y]
      _ = (μ - ν) v := by
          simp [δv, Pi.sub_apply]
  · have hsum_swap : ∑ e : G.Dart, J e =
        ∑ x : V, ∑ y : V, P x y * ∑ e : G.Dart, (walkDartCount (walkOf x y) e : ℝ) := by
      simp only [J]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
    calc ∑ e : G.Dart, J e
        = ∑ x : V, ∑ y : V, P x y * ∑ e : G.Dart, (walkDartCount (walkOf x y) e : ℝ) := hsum_swap
      _ = ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * P x y := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sum_walkDartCount_eq_length G (walkOf x y), hwalk_len x y, mul_comm]
      _ = G.graphTransportDist μ ν := hPcost

/-- **Minimum-cost flow formulation (`\label{lem:flow-formulation}`,
`\eqref{eq:flow-formulation}`)**: `G.graphTransportDist μ ν` is the minimum of
`∑ e : G.Dart, J e` over all `(μ, ν)`-feasible flows `J`. -/
theorem isLeast_isFeasibleFlow_cost [Fintype G.Dart] (hconn : G.Connected) {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    IsLeast {r : ℝ | ∃ J : G.Dart → ℝ, IsFeasibleFlow G μ ν J ∧ r = ∑ e : G.Dart, J e}
      (G.graphTransportDist μ ν) := by
  obtain ⟨J, hJ, hJeq⟩ := exists_isFeasibleFlow_graphTransportDist_eq G hconn hμ hν
  refine ⟨⟨J, hJ, hJeq.symm⟩, ?_⟩
  rintro r ⟨J', hJ', rfl⟩
  exact graphTransportDist_le_sum_of_isFeasibleFlow G hconn hμ hν hJ'

/-- Equation form of the minimum-cost flow formulation of `G.graphTransportDist μ ν`. -/
theorem graphTransportDist_eq_sInf_isFeasibleFlow [Fintype G.Dart] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    G.graphTransportDist μ ν =
      sInf {r : ℝ | ∃ J : G.Dart → ℝ, IsFeasibleFlow G μ ν J ∧ r = ∑ e : G.Dart, J e} :=
  (isLeast_isFeasibleFlow_cost G hconn hμ hν).csInf_eq.symm

end FeasibleFlows

/-! ### 2. Spanning Trees and Unique Optimal Tree Flows -/

section TreeBasics

variable {V : Type*} (G : SimpleGraph V)

/-- The subtype of finite spanning trees of `G`, represented by their edge finsets `T ⊆ E(G)`. -/
abbrev SpanningTree : Type _ :=
  {T : Finset (Sym2 V) // G.IsSpanningTree T}

/-- The underlying `SimpleGraph V` of a spanning tree `T : SpanningTree G`. -/
def treeGraph (T : SpanningTree G) : SimpleGraph V :=
  fromEdgeSet (T.1 : Set (Sym2 V))

/-- Definitional equation for `treeGraph`. -/
theorem treeGraph_def (T : SpanningTree G) :
    treeGraph G T = fromEdgeSet (T.1 : Set (Sym2 V)) :=
  rfl

/-- `treeGraph G T` is a spanning subgraph of `G`. -/
theorem treeGraph_le (T : SpanningTree G) : treeGraph G T ≤ G :=
  G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans T.2.1)

/-- `treeGraph G T` is a tree. -/
theorem isTree_treeGraph (T : SpanningTree G) : (treeGraph G T).IsTree :=
  T.2.2

/-- The edge set of `treeGraph G T` equals `(T.1 : Set (Sym2 V))`. -/
theorem edgeSet_treeGraph (T : SpanningTree G) :
    (treeGraph G T).edgeSet = (T.1 : Set (Sym2 V)) := by
  rw [treeGraph_def, edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (T.2.1 he)

/-- Adjacency in `treeGraph G T` is equivalent to `s(x, y) ∈ T.1`. -/
@[simp, grind =]
theorem treeGraph_adj_iff {T : SpanningTree G} {x y : V} :
    (treeGraph G T).Adj x y ↔ s(x, y) ∈ T.1 := by
  rw [← mem_edgeSet, edgeSet_treeGraph, Finset.mem_coe]

end TreeBasics

section SpanningTreeFlows

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The shortest-path $1$-Wasserstein distance `W_T(μ, ν)` computed along the spanning tree `T`. -/
noncomputable def treeTransportDist (μ ν : V → ℝ) (T : SpanningTree G) : ℝ :=
  (treeGraph G T).graphTransportDist μ ν

/-- Definitional equation for `treeTransportDist`. -/
theorem treeTransportDist_def (μ ν : V → ℝ) (T : SpanningTree G) :
    treeTransportDist G μ ν T = (treeGraph G T).graphTransportDist μ ν :=
  rfl

/-- Adding edges to a connected graph can only decrease or preserve shortest-path transport
distance (`W_G(μ, ν) ≤ W_T(μ, ν)`). -/
theorem graphTransportDist_le_treeTransportDist {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    G.graphTransportDist μ ν ≤ treeTransportDist G μ ν T := by
  obtain ⟨P, hP, hPcost⟩ :=
    (treeGraph G T).exists_isDiscreteCoupling_graphTransportDist_eq hμ hν
  rw [treeTransportDist_def, ← hPcost]
  refine (G.graphTransportDist_le_of_isDiscreteCoupling hP).trans ?_
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  obtain ⟨p, hp⟩ := ((isTree_treeGraph G T).connected x y).exists_walk_length_eq_dist
  have hdist : G.dist x y ≤ (treeGraph G T).dist x y := by
    rw [← hp, ← Walk.length_mapLe (treeGraph_le G T)]
    exact SimpleGraph.dist_le (p.mapLe (treeGraph_le G T))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdist) (hP.nonneg x y)

/-- The **canonical embedded tree flow** `k[T] : G.Dart → ℝ`,
assigning `max {∑_{z ∈ S_x} (μ z - ν z), 0}` to darts `(x, y)` with `s(x, y) ∈ T` (where `S_x`
is the `x`-side of `s(x, y)` in `T`) and `0` to non-tree darts. -/
noncomputable def canonicalTreeFlow (μ ν : V → ℝ) (T : SpanningTree G) (e : G.Dart) : ℝ := by
  classical
  exact if s(e.fst, e.snd) ∈ T.1 then
    max (∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)) 0
  else 0

/-- Evaluation of `canonicalTreeFlow` on a dart belonging to `T`. -/
theorem canonicalTreeFlow_apply_of_mem {μ ν : V → ℝ} {T : SpanningTree G} {e : G.Dart}
    (he : s(e.fst, e.snd) ∈ T.1) :
    canonicalTreeFlow G μ ν T e =
      max (∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)) 0 := by
  classical
  unfold canonicalTreeFlow
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn he)

/-- Evaluation of `canonicalTreeFlow` on a dart outside `T`. -/
theorem canonicalTreeFlow_apply_of_notMem {μ ν : V → ℝ} {T : SpanningTree G} {e : G.Dart}
    (he : s(e.fst, e.snd) ∉ T.1) :
    canonicalTreeFlow G μ ν T e = 0 := by
  classical
  unfold canonicalTreeFlow
  exact ite_eq_right_iff.mpr fun hm ↦ False.elim (he hm)

/-- Every entry of `canonicalTreeFlow` is nonnegative. -/
theorem canonicalTreeFlow_nonneg (μ ν : V → ℝ) (T : SpanningTree G) (e : G.Dart) :
    0 ≤ canonicalTreeFlow G μ ν T e := by
  classical
  unfold canonicalTreeFlow
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- On a tree edge `s(x, y) ∈ T.1` under weight vectors `μ, ν`, the two cut sums on `edgeSide x y`
and `edgeSide y x` are negatives of each other. -/
theorem sum_edgeSide_sub_neg {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) {x y : V} (hxy : s(x, y) ∈ T.1) :
    ∑ z ∈ (treeGraph G T).edgeSide y x, (μ z - ν z) =
      -(∑ z ∈ (treeGraph G T).edgeSide x y, (μ z - ν z)) := by
  classical
  have hadj : (treeGraph G T).Adj x y := (treeGraph_adj_iff G).mpr hxy
  have hbr : (treeGraph G T).IsBridge s(x, y) :=
    isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph G T).isAcyclic hadj
  have hcompl : ((treeGraph G T).edgeSide x y)ᶜ = (treeGraph G T).edgeSide y x :=
    hbr.compl_edgeSide (isTree_treeGraph G T).connected.preconnected
  have htot : ∑ z : V, (μ z - ν z) = 0 := by
    rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
  have hsplit := Finset.sum_add_sum_compl ((treeGraph G T).edgeSide x y) (fun z ↦ μ z - ν z)
  rw [hcompl, htot] at hsplit
  linarith

/-- Difference of opposite darts of `canonicalTreeFlow` on a tree edge equals the cut sum. -/
theorem canonicalTreeFlow_sub_symm {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) (e : G.Dart) (he : s(e.fst, e.snd) ∈ T.1) :
    canonicalTreeFlow G μ ν T e - canonicalTreeFlow G μ ν T e.symm =
      ∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z) := by
  have he' : s(e.symm.fst, e.symm.snd) ∈ T.1 := by simpa [Sym2.eq_swap] using he
  rw [canonicalTreeFlow_apply_of_mem G he, canonicalTreeFlow_apply_of_mem G he']
  change max (∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)) 0 -
      max (∑ z ∈ (treeGraph G T).edgeSide e.snd e.fst, (μ z - ν z)) 0 = _
  rw [sum_edgeSide_sub_neg G hμ hν T he]
  set s := ∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), zero_sub, neg_neg]

/-- Sum of opposite darts of `canonicalTreeFlow` on a tree edge equals the absolute cut sum. -/
theorem canonicalTreeFlow_add_symm {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) (e : G.Dart) (he : s(e.fst, e.snd) ∈ T.1) :
    canonicalTreeFlow G μ ν T e + canonicalTreeFlow G μ ν T e.symm =
      |∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)| := by
  have he' : s(e.symm.fst, e.symm.snd) ∈ T.1 := by simpa [Sym2.eq_swap] using he
  rw [canonicalTreeFlow_apply_of_mem G he, canonicalTreeFlow_apply_of_mem G he']
  change max (∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)) 0 +
      max (∑ z ∈ (treeGraph G T).edgeSide e.snd e.fst, (μ z - ν z)) 0 = _
  rw [sum_edgeSide_sub_neg G hμ hν T he]
  set s := ∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), abs_of_nonneg hs, add_zero]
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), abs_of_nonpos hs, zero_add]

/-- Every entry of `canonicalTreeFlow` is at most `1`. -/
theorem canonicalTreeFlow_le_one {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    (T : SpanningTree G) (e : G.Dart) :
    canonicalTreeFlow G μ ν T e ≤ 1 := by
  classical
  unfold canonicalTreeFlow
  split_ifs with he
  · refine max_le ?_ zero_le_one
    calc ∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)
        ≤ ∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, μ z :=
          Finset.sum_le_sum fun z _ ↦ sub_le_self _ (hν.nonneg z)
      _ ≤ ∑ z : V, μ z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ hμ.nonneg z
      _ = 1 := hμ.sum_eq_one
  · exact zero_le_one

private lemma disjoint_edgeSide_of_tree_adj_ne {H : SimpleGraph V} (hH : H.IsTree) {r y₁ y₂ : V}
    (hy₁ : H.Adj r y₁) (hy₂ : H.Adj r y₂) (hne : y₁ ≠ y₂) :
    Disjoint (H.edgeSide y₁ r) (H.edgeSide y₂ r) := by
  classical
  have hbr₁ : H.IsBridge s(y₁, r) := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hy₁.symm
  have hbr₁' : H.IsBridge s(r, y₁) := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hy₁
  have hbr₂ : H.IsBridge s(y₂, r) :=
    isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hy₂.symm
  have hcompl : (H.edgeSide y₁ r)ᶜ = H.edgeSide r y₁ :=
    hbr₁.compl_edgeSide hH.connected.preconnected
  have hy₂_notMem : y₂ ∉ H.edgeSide y₁ r := hbr₁.notMem_edgeSide_of_adj hy₂ hne.symm
  have hy₂_mem : y₂ ∈ H.edgeSide r y₁ ∩ H.edgeSide y₂ r :=
    Finset.mem_inter.mpr ⟨hcompl ▸ Finset.mem_compl.mpr hy₂_notMem, self_mem_edgeSide H y₂ r⟩
  have hsub : H.edgeSide y₂ r ⊆ H.edgeSide r y₁ := by
    refine (edgeSide_subset hy₂_mem fun a b hab hne_e ha ↦ ?_).trans Finset.inter_subset_left
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
    have hne_e' : s(a, b) ≠ s(r, y₁) := by
      rintro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hbr₂.notMem_edgeSide ha₂
      · exact hbr₁'.notMem_edgeSide ha₁
    exact Finset.mem_inter.mpr ⟨(hab.mem_edgeSide_iff hne_e').mp ha₁,
      (hab.mem_edgeSide_iff hne_e).mp ha₂⟩
  rw [← hcompl] at hsub
  exact Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ Finset.mem_compl.mp (hsub hz₂) hz₁

private lemma sum_tree_neighbor_edgeSide {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.IsTree) (r : V) (f : V → ℝ) :
    ∑ z : V, f z =
      f r + ∑ y : V, if H.Adj r y then ∑ z ∈ H.edgeSide y r, f z else 0 := by
  classical
  let N : Finset V := Finset.univ.filter (fun y ↦ H.Adj r y)
  let S : Finset V := Finset.biUnion N (fun y ↦ H.edgeSide y r)
  have hdisj : Set.PairwiseDisjoint (N : Set V) (fun y ↦ H.edgeSide y r) := by
    intro y₁ hy₁ y₂ hy₂ hne
    exact disjoint_edgeSide_of_tree_adj_ne hH (Finset.mem_filter.mp hy₁).2
      (Finset.mem_filter.mp hy₂).2 hne
  have hr_notMem : r ∉ S := by
    simp only [S, N, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨y, hy, hry⟩
    have hbr : H.IsBridge s(y, r) := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hy.symm
    exact hbr.notMem_edgeSide hry
  have huniv : insert r S = Finset.univ := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true, S, N, Finset.mem_biUnion,
      Finset.mem_filter, true_and]
    by_cases hzr : z = r
    · exact Or.inl hzr
    · right
      obtain ⟨y, hy, hzy⟩ := (hH.connected r z).exists_adj_mem_edgeSide hzr
      exact ⟨y, hy, hzy⟩
  have hfilter : (∑ y : V, if H.Adj r y then ∑ z ∈ H.edgeSide y r, f z else 0) =
      ∑ y ∈ N, ∑ z ∈ H.edgeSide y r, f z := by
    rw [← Finset.sum_filter]
  rw [hfilter]
  calc ∑ z : V, f z
      = ∑ z ∈ insert r S, f z := by rw [huniv]
    _ = f r + ∑ z ∈ S, f z := Finset.sum_insert hr_notMem
    _ = f r + ∑ y ∈ N, ∑ z ∈ H.edgeSide y r, f z := by rw [Finset.sum_biUnion hdisj]

/-- `canonicalTreeFlow G μ ν T` is a `(μ, ν)`-feasible flow on `G`. -/
theorem isFeasibleFlow_canonicalTreeFlow {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    IsFeasibleFlow G μ ν (canonicalTreeFlow G μ ν T) := by
  classical
  let _ : Fintype G.Dart := finDart G
  refine ⟨canonicalTreeFlow_nonneg G μ ν T, ?_⟩
  ext r
  rw [biOrientedIncidence_apply]
  let N : Finset V := Finset.univ.filter (fun y ↦ (treeGraph G T).Adj r y)
  let φ : G.Dart → ℝ := fun e ↦
    (if e.fst = r then (1 : ℝ) else if e.snd = r then -1 else 0) * canonicalTreeFlow G μ ν T e
  let outDart : ∀ y ∈ N, G.Dart := fun y hy ↦
    ⟨(r, y), treeGraph_le G T (Finset.mem_filter.mp hy).2⟩
  let inDart : ∀ y ∈ N, G.Dart := fun y hy ↦ (outDart y hy).symm
  let incSet : Finset G.Dart :=
    N.attach.biUnion fun y ↦ {outDart y.1 y.2, inDart y.1 y.2}
  have hsum_sub : ∑ e : G.Dart, φ e = ∑ e ∈ incSet, φ e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    by_cases heT : s(e.fst, e.snd) ∈ T.1
    · by_cases h1 : e.fst = r
      · exfalso; apply he
        have hy : e.snd ∈ N := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (treeGraph_adj_iff G).mpr (h1 ▸ heT)⟩
        refine Finset.mem_biUnion.mpr ⟨⟨e.snd, hy⟩, Finset.mem_attach _ _, ?_⟩
        apply Finset.mem_insert.mpr
        left
        cases e; cases h1; rfl
      · by_cases h2 : e.snd = r
        · exfalso; apply he
          have hy : e.fst ∈ N := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((treeGraph_adj_iff G).mpr (h2 ▸ heT)).symm⟩
          refine Finset.mem_biUnion.mpr ⟨⟨e.fst, hy⟩, Finset.mem_attach _ _, ?_⟩
          apply Finset.mem_insert.mpr
          right
          rw [Finset.mem_singleton]
          cases e; cases h2; rfl
        · simp [φ, h1, h2]
    · simp [φ, canonicalTreeFlow_apply_of_notMem G heT]
  have hpair : ∑ e : G.Dart, φ e =
      ∑ y ∈ N, -(∑ z ∈ (treeGraph G T).edgeSide y r, (μ z - ν z)) := by
    rw [hsum_sub, Finset.sum_biUnion]
    · rw [← Finset.sum_coe_sort N]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hne_dart : outDart y.1 y.2 ≠ inDart y.1 y.2 := fun h ↦
        G.ne_of_adj (outDart y.1 y.2).adj (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [Finset.sum_pair hne_dart]
      have hry_ne : r ≠ y.1 := G.ne_of_adj (outDart y.1 y.2).adj
      have hφ_out : φ (outDart y.1 y.2) = canonicalTreeFlow G μ ν T (outDart y.1 y.2) := by
        simp [φ, outDart]
      have hφ_in : φ (inDart y.1 y.2) = -canonicalTreeFlow G μ ν T (inDart y.1 y.2) := by
        simp [φ, inDart, outDart, Ne.symm hry_ne]
      rw [hφ_out, hφ_in, ← sub_eq_add_neg]
      have hmemT : s((outDart y.1 y.2).fst, (outDart y.1 y.2).snd) ∈ T.1 :=
        (treeGraph_adj_iff G).mp (Finset.mem_filter.mp y.2).2
      rw [canonicalTreeFlow_sub_symm G hμ hν T (outDart y.1 y.2) hmemT]
      have hneg := sum_edgeSide_sub_neg G hμ hν T hmemT
      have hneg' : ∑ z ∈ (treeGraph G T).edgeSide (outDart y.1 y.2).fst (outDart y.1 y.2).snd,
          (μ z - ν z) = -∑ z ∈ (treeGraph G T).edgeSide y.1 r, (μ z - ν z) := by
        dsimp [outDart] at hneg ⊢
        linarith
      exact hneg'
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d hda hdb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hda hdb
      rcases hda with rfl | rfl <;> rcases hdb with h | h
      · exact hab (Subtype.ext (congrArg (fun x : G.Dart ↦ x.snd) h))
      · exact G.ne_of_adj (outDart b.1 b.2).adj (congrArg (fun x : G.Dart ↦ x.fst) h)
      · exact G.ne_of_adj (outDart a.1 a.2).adj (congrArg (fun x : G.Dart ↦ x.fst) h).symm
      · exact hab (Subtype.ext (congrArg (fun x : G.Dart ↦ x.fst) h))
  change ∑ e : G.Dart, φ e = (μ - ν) r
  rw [hpair, Finset.sum_neg_distrib]
  have hpartition := sum_tree_neighbor_edgeSide (isTree_treeGraph G T) r (fun z ↦ μ z - ν z)
  have htot : ∑ z : V, (μ z - ν z) = 0 := by
    rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
  rw [htot] at hpartition
  have hfilter : (∑ y : V, if (treeGraph G T).Adj r y then
      ∑ z ∈ (treeGraph G T).edgeSide y r, (μ z - ν z) else 0) =
      ∑ y ∈ N, ∑ z ∈ (treeGraph G T).edgeSide y r, (μ z - ν z) := by
    rw [← Finset.sum_filter]
  rw [hfilter] at hpartition
  simp only [Pi.sub_apply]
  linarith

/-- Any `(μ, ν)`-feasible flow `J` on `G` supported on `T` satisfies `J e - J e.symm = cutSum(e)`
for every edge of `T`. -/
theorem isFeasibleFlow_sub_symm_eq_sum_edgeSide {μ ν : V → ℝ} {T : SpanningTree G}
    {J : G.Dart → ℝ} (hJ : IsFeasibleFlow G μ ν J)
    (hsupp : ∀ e : G.Dart, J e ≠ 0 → s(e.fst, e.snd) ∈ T.1)
    (e : G.Dart) (he : s(e.fst, e.snd) ∈ T.1) :
    J e - J e.symm = ∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z) := by
  classical
  let _ : Fintype G.Dart := finDart G
  let S : Finset V := (treeGraph G T).edgeSide e.fst e.snd
  let χ : V → ℝ := fun z ↦ if z ∈ S then 1 else 0
  have hleft : ∑ z : V, χ z * (μ - ν) z = ∑ z ∈ S, (μ z - ν z) := by
    simp [χ, Finset.sum_ite_mem]
  rw [← hleft, ← hJ.incidence_eq, sum_mul_biOrientedIncidence]
  have hadjT : (treeGraph G T).Adj e.fst e.snd := (treeGraph_adj_iff G).mpr he
  have hbr : (treeGraph G T).IsBridge s(e.fst, e.snd) :=
    isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph G T).isAcyclic hadjT
  have he_fst : e.fst ∈ S := self_mem_edgeSide (treeGraph G T) e.fst e.snd
  have he_snd : e.snd ∉ S := hbr.notMem_edgeSide
  have hne_dart : e ≠ e.symm := fun h ↦
    G.ne_of_adj e.adj (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hterm : ∀ d : G.Dart,
      (χ d.fst - χ d.snd) * J d =
        (if d = e then J e else 0) + (if d = e.symm then -J e.symm else 0) := fun d ↦ by
    by_cases hde : d = e
    · subst hde; simp [χ, he_fst, he_snd, hne_dart]
    · by_cases hdes : d = e.symm
      · subst hdes; simp [χ, he_fst, he_snd, Ne.symm hne_dart]
      · by_cases hdT : s(d.fst, d.snd) ∈ T.1
        · have hd_adj : (treeGraph G T).Adj d.fst d.snd := (treeGraph_adj_iff G).mpr hdT
          have hd_ne_edge : s(d.fst, d.snd) ≠ s(e.fst, e.snd) := by
            intro hsym
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hde (Dart.ext d e (Prod.ext h1 h2))
            · exact hdes (Dart.ext d e.symm (Prod.ext h1 h2))
          have hsame : d.fst ∈ S ↔ d.snd ∈ S := hd_adj.mem_edgeSide_iff hd_ne_edge
          have hχeq : χ d.fst = χ d.snd := by simp [χ, hsame]
          simp [hde, hdes, hχeq]
        · have hJd0 : J d = 0 := by_contra fun hnz ↦ hdT (hsupp d hnz)
          simp [hde, hdes, hJd0]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Uniqueness of canonical tree flow**: if `J` is a `(μ, ν)`-feasible flow supported on `T` that
never puts positive flow on both directions of an edge, then `J = canonicalTreeFlow G μ ν T`. -/
theorem eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset {μ ν : V → ℝ}
    {T : SpanningTree G} {J : G.Dart → ℝ} (hJ : IsFeasibleFlow G μ ν J)
    (hsupp : ∀ e : G.Dart, J e ≠ 0 → s(e.fst, e.snd) ∈ T.1)
    (horient : ∀ e : G.Dart, J e = 0 ∨ J e.symm = 0) :
    J = canonicalTreeFlow G μ ν T := by
  ext e
  by_cases he : s(e.fst, e.snd) ∈ T.1
  · rw [canonicalTreeFlow_apply_of_mem G he]
    have hdiff := isFeasibleFlow_sub_symm_eq_sum_edgeSide G hJ hsupp e he
    rcases horient e with h0 | h0s
    · rw [h0, zero_sub] at hdiff
      have hnn : 0 ≤ J e.symm := hJ.nonneg e.symm
      rw [h0, max_eq_right (by linarith)]
    · rw [h0s, sub_zero] at hdiff
      rw [← hdiff, max_eq_left (hJ.nonneg e)]
  · rw [canonicalTreeFlow_apply_of_notMem G he]
    by_contra hnz
    exact he (hsupp e hnz)

/-- **Optimal tree flow characterization**:
`canonicalTreeFlow G μ ν T` is the unique `(μ, ν)`-feasible flow supported on `T` attaining
total cost `treeTransportDist G μ ν T`. -/
theorem isFeasibleFlow_tree_cost_ge_and_unique [Fintype G.Dart] {μ ν : V → ℝ}
    (T : SpanningTree G) {J : G.Dart → ℝ} (hJ : IsFeasibleFlow G μ ν J)
    (hsupp : ∀ e : G.Dart, J e ≠ 0 → s(e.fst, e.snd) ∈ T.1) :
    ∑ e : G.Dart, canonicalTreeFlow G μ ν T e ≤ ∑ e : G.Dart, J e ∧
      (∑ e : G.Dart, J e = ∑ e : G.Dart, canonicalTreeFlow G μ ν T e →
        J = canonicalTreeFlow G μ ν T) := by
  have hpt : ∀ e : G.Dart, canonicalTreeFlow G μ ν T e ≤ J e := fun e ↦ by
    by_cases he : s(e.fst, e.snd) ∈ T.1
    · rw [canonicalTreeFlow_apply_of_mem G he]
      have hdiff := isFeasibleFlow_sub_symm_eq_sum_edgeSide G hJ hsupp e he
      refine max_le ?_ (hJ.nonneg e)
      linarith [hJ.nonneg e.symm]
    · rw [canonicalTreeFlow_apply_of_notMem G he]
      exact hJ.nonneg e
  refine ⟨Finset.sum_le_sum fun e _ ↦ hpt e, fun heq ↦ ?_⟩
  ext e
  have hsum0 : ∑ d : G.Dart, (J d - canonicalTreeFlow G μ ν T d) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hdiff0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ sub_nonneg.mpr (hpt d)).mp hsum0
    e (Finset.mem_univ e)
  exact sub_eq_zero.mp hdiff0

/-- The total flow `∑ e : G.Dart, canonicalTreeFlow G μ ν T e` equals
`treeTransportDist G μ ν T`. -/
theorem sum_canonicalTreeFlow_eq_treeTransportDist [Fintype G.Dart] {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    ∑ e : G.Dart, canonicalTreeFlow G μ ν T e = treeTransportDist G μ ν T := by
  classical
  let _ : Fintype (treeGraph G T).Dart := finDart (treeGraph G T)
  rw [treeTransportDist_def]
  let inc : (treeGraph G T).Dart → G.Dart :=
    fun d ↦ ⟨d.toProd, treeGraph_le G T d.adj⟩
  have hinc_inj : Function.Injective inc := fun d₁ d₂ h ↦
    Dart.ext d₁ d₂ (congrArg (fun d : G.Dart ↦ d.toProd) h)
  have sum_inc_eq : ∀ f : G.Dart → ℝ,
      (∀ e : G.Dart, s(e.fst, e.snd) ∉ T.1 → f e = 0) →
      ∑ e : G.Dart, f e = ∑ d : (treeGraph G T).Dart, f (inc d) := fun f hzero ↦ by
    have himg : ∑ e ∈ Finset.univ.image inc, f e = ∑ d : (treeGraph G T).Dart, f (inc d) :=
      Finset.sum_image fun _ _ _ _ h ↦ hinc_inj h
    rw [← himg]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    refine hzero e fun hmem ↦ he ?_
    exact Finset.mem_image.mpr ⟨⟨e.toProd, (treeGraph_adj_iff G).mpr hmem⟩,
      Finset.mem_univ _, by cases e; rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨JT, hJT, hJTcost⟩ :=
      exists_isFeasibleFlow_graphTransportDist_eq (treeGraph G T) (isTree_treeGraph G T).connected
        hμ hν
    let J : G.Dart → ℝ := fun e ↦
      if h : (treeGraph G T).Adj e.fst e.snd then JT ⟨e.toProd, h⟩ else 0
    have hJsupp : ∀ e : G.Dart, J e ≠ 0 → s(e.fst, e.snd) ∈ T.1 := fun e hnz ↦ by
      rw [← treeGraph_adj_iff G]
      by_contra hn
      exact hnz (dite_eq_right_iff.mpr fun h ↦ False.elim (hn h))
    have hJsum : ∑ e : G.Dart, J e = ∑ d : (treeGraph G T).Dart, JT d := by
      rw [sum_inc_eq J fun e hn ↦ dite_eq_right_iff.mpr fun h ↦
        False.elim (hn ((treeGraph_adj_iff G).mp h))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      change (if h : (treeGraph G T).Adj d.fst d.snd then JT ⟨d.toProd, h⟩ else 0) = JT d
      rw [dite_eq_left d.adj]
    have hJfeas : IsFeasibleFlow G μ ν J := by
      refine ⟨fun e ↦ ?_, ?_⟩
      · dsimp [J]
        split_ifs
        · exact hJT.nonneg _
        · exact le_rfl
      ext v
      have hinc_v : biOrientedIncidence G J v = biOrientedIncidence (treeGraph G T) JT v := by
        simp only [biOrientedIncidence_apply]
        rw [sum_inc_eq (fun e ↦ (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * J e)
          fun e hn ↦ by
            have hJ0 : J e = 0 := dite_eq_right_iff.mpr fun h ↦
              False.elim (hn ((treeGraph_adj_iff G).mp h))
            simp [hJ0]]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hJd : J (inc d) = JT d := by
          change (if h : (treeGraph G T).Adj d.fst d.snd then JT ⟨d.toProd, h⟩ else 0) = JT d
          rw [dite_eq_left d.adj]
        dsimp only [inc]
        rw [hJd]
      rw [hinc_v, hJT.incidence_eq]
    calc ∑ e : G.Dart, canonicalTreeFlow G μ ν T e
        ≤ ∑ e : G.Dart, J e := (isFeasibleFlow_tree_cost_ge_and_unique G T hJfeas hJsupp).1
      _ = ∑ d : (treeGraph G T).Dart, JT d := hJsum
      _ = (treeGraph G T).graphTransportDist μ ν := hJTcost
  · let JT : (treeGraph G T).Dart → ℝ := fun d ↦
      canonicalTreeFlow G μ ν T (inc d)
    have hJTfeas : IsFeasibleFlow (treeGraph G T) μ ν JT := by
      refine ⟨fun d ↦ canonicalTreeFlow_nonneg G μ ν T _, ?_⟩
      ext v
      have hcan_v := congrFun (isFeasibleFlow_canonicalTreeFlow G hμ hν T).incidence_eq v
      rw [← hcan_v]
      simp only [biOrientedIncidence_apply]
      rw [sum_inc_eq
        (fun e ↦ (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
          canonicalTreeFlow G μ ν T e)
        fun e hn ↦ by simp [canonicalTreeFlow_apply_of_notMem G hn]]
    have hJTsum : ∑ d : (treeGraph G T).Dart, JT d = ∑ e : G.Dart, canonicalTreeFlow G μ ν T e :=
      (sum_inc_eq (canonicalTreeFlow G μ ν T) fun _ hn ↦
        canonicalTreeFlow_apply_of_notMem G hn).symm
    rw [← hJTsum]
    exact graphTransportDist_le_sum_of_isFeasibleFlow (treeGraph G T)
      (isTree_treeGraph G T).connected hμ hν hJTfeas

/-- `treeTransportDist G μ ν T` is nonnegative. -/
theorem treeTransportDist_nonneg {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    0 ≤ treeTransportDist G μ ν T := by
  let _ : Fintype G.Dart := finDart G
  rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
  exact Finset.sum_nonneg fun e _ ↦ canonicalTreeFlow_nonneg G μ ν T e

/-- **Universal `|V| - 1` upper bound (`\label{thm:steepest-descent-convergence}` proof)**:
for every spanning tree `T` on `n` vertices and weight vectors `μ, ν`, `W_T(μ, ν) ≤ n - 1`. -/
theorem treeTransportDist_le_card_sub_one {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    treeTransportDist G μ ν T ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  let _ : Fintype G.Dart := finDart G
  let _ : Fintype (treeGraph G T).Dart := finDart (treeGraph G T)
  rw [← sum_canonicalTreeFlow_eq_treeTransportDist G hμ hν T]
  let inc : (treeGraph G T).Dart → G.Dart := fun d ↦ ⟨d.toProd, treeGraph_le G T d.adj⟩
  have hinc_inj : Function.Injective inc := fun d₁ d₂ h ↦
    Dart.ext d₁ d₂ (congrArg (fun d : G.Dart ↦ d.toProd) h)
  have hsum_img : ∑ e : G.Dart, canonicalTreeFlow G μ ν T e =
      ∑ d : (treeGraph G T).Dart, canonicalTreeFlow G μ ν T (inc d) := by
    have himg : ∑ e ∈ Finset.univ.image inc, canonicalTreeFlow G μ ν T e =
        ∑ d : (treeGraph G T).Dart, canonicalTreeFlow G μ ν T (inc d) :=
      Finset.sum_image fun _ _ _ _ h ↦ hinc_inj h
    rw [← himg]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hn : s(e.fst, e.snd) ∉ T.1 := fun hmem ↦ he <|
      Finset.mem_image.mpr ⟨⟨e.toProd, (treeGraph_adj_iff G).mpr hmem⟩,
        Finset.mem_univ _, by cases e; rfl⟩
    exact canonicalTreeFlow_apply_of_notMem G hn
  rw [hsum_img]
  let rep : T.1 → (treeGraph G T).Dart := fun e ↦
    ⟨e.1.out, by
      rw [treeGraph_adj_iff G]
      have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      rw [hout]
      exact e.2⟩
  have hpart : ∑ d : (treeGraph G T).Dart, canonicalTreeFlow G μ ν T (inc d) =
      ∑ e : T.1, (canonicalTreeFlow G μ ν T (inc (rep e)) +
        canonicalTreeFlow G μ ν T (inc (rep e)).symm) := by
    let pairFin : T.1 → Finset (treeGraph G T).Dart := fun e ↦ {rep e, (rep e).symm}
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset T.1) pairFin := by
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      have heq₁ : s(d.fst, d.snd) = e₁.1 := by
        simp only [pairFin, Finset.mem_insert, Finset.mem_singleton] at hd₁
        rcases hd₁ with rfl | rfl
        · exact Quot.out_eq e₁.1
        · rw [Sym2.eq_swap]; exact Quot.out_eq e₁.1
      have heq₂ : s(d.fst, d.snd) = e₂.1 := by
        simp only [pairFin, Finset.mem_insert, Finset.mem_singleton] at hd₂
        rcases hd₂ with rfl | rfl
        · exact Quot.out_eq e₂.1
        · rw [Sym2.eq_swap]; exact Quot.out_eq e₂.1
      exact hne (Subtype.ext (heq₁.symm.trans heq₂))
    have huniv : Finset.biUnion Finset.univ pairFin = Finset.univ := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, pairFin,
        Finset.mem_insert, Finset.mem_singleton]
      have hdT : s(d.fst, d.snd) ∈ T.1 := (treeGraph_adj_iff G).mp d.adj
      refine ⟨⟨s(d.fst, d.snd), hdT⟩, ?_⟩
      have hout : s((rep ⟨s(d.fst, d.snd), hdT⟩).fst, (rep ⟨s(d.fst, d.snd), hdT⟩).snd) =
          s(d.fst, d.snd) := Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Dart.ext d _ (Prod.ext h1.symm h2.symm)
      · right; exact Dart.ext d _ (Prod.ext h2.symm h1.symm)
    rw [← huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hne_d : rep e ≠ (rep e).symm := fun h ↦
      (treeGraph G T).ne_of_adj (rep e).adj (congrArg (fun d : (treeGraph G T).Dart ↦ d.fst) h)
    rw [Finset.sum_pair hne_d]
    rfl
  rw [hpart]
  have hle_sum : ∑ e : T.1, (canonicalTreeFlow G μ ν T (inc (rep e)) +
      canonicalTreeFlow G μ ν T (inc (rep e)).symm) ≤ ∑ _e : T.1, (1 : ℝ) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have heT : s((inc (rep e)).fst, (inc (rep e)).snd) ∈ T.1 := by
      have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      change s(e.1.out.1, e.1.out.2) ∈ T.1
      rw [hout]
      exact e.2
    rw [canonicalTreeFlow_add_symm G hμ hν T (inc (rep e)) heT]
    have hdiff := canonicalTreeFlow_sub_symm G hμ hν T (inc (rep e)) heT
    rw [← hdiff]
    have h1 := canonicalTreeFlow_nonneg G μ ν T (inc (rep e))
    have h2 := canonicalTreeFlow_nonneg G μ ν T (inc (rep e)).symm
    have h3 := canonicalTreeFlow_le_one G hμ hν T (inc (rep e))
    have h4 := canonicalTreeFlow_le_one G hμ hν T (inc (rep e)).symm
    rw [abs_le]
    constructor <;> linarith
  refine hle_sum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  have hcard : T.1.card + 1 = Fintype.card V := T.2.card_add_one
  have hcardR : (T.1.card : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hcard
  linarith

end SpanningTreeFlows

end Papers.arxiv_2608_14839
