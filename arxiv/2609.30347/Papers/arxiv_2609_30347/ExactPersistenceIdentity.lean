module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_30347.BulkExpansion
public import Papers.arxiv_2609_30347.FlagComplexHomology
public import Papers.arxiv_2609_30347.HyperbolicDisk

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Persistence Identity and Boundary Reduction on Triangulated Disks

Formalizes Sections 4.1, 4.2, and the bidirectional component–MST identity of Section 4.3 of
Treisman (`arXiv:2609.30347v1`), built on the genuine simplicial homology observables
(`bettiZero`, `bettiOne`, `euler_betti_relation`) from `FlagComplexHomology`:

1. **Exact persistence identity (`\label{sec:identity}`, `\eqref{eq:exact-identity}`)**: for any
   triangulated topological disk $D$ and edge thresholds $u_e \in [0, 1]$, the flag-complex
   filtration satisfies $\beta_2(p) = 0$ and $\beta_1(p) = \beta_0(p) - V + E(p) - F(p)$, with
   $$\int_0^1 \beta_0(p)\,dp = 1 + w_{\mathrm{MST}}, \qquad
     \int_0^1 \beta_1(p)\,dp = w_{\mathrm{MST}} - \sum_{e} u_e + \sum_{t} m_t,$$
   where $w_{\mathrm{MST}}$ is the total weight of a minimum spanning tree of $D$ and
   $m_t = \max_{e \in \partial t} u_e$.
2. **Expectation and boundary reduction (`\label{sec:boundary}`, `\eqref{eq:reduced-identity}`)**:
   under i.i.d. $\mathrm{Uniform}[0, 1]$ edge thresholds, $\mathbb{E}[u_e] = 1/2$ and
   $\mathbb{E}[m_t] = 3/4$, which together with $E_{\mathrm{tot}} = 3V - 3 - b$ and
   $F_{\mathrm{tot}} = 2V - 2 - b$ yields
   $$\mathbb{E}\!\left[\int_0^1 \beta_1(p)\,dp\right] =
     \mathbb{E}[w_{\mathrm{MST}}] - \frac{b}{4}.$$
3. **Bidirectional MST–component identity**: rewriting the $\beta_0$
   identity gives $w_{\mathrm{MST}} = \int_0^1 (\beta_0(p) - 1)\,dp$ pathwise and
   $\mathbb{E}[w_{\mathrm{MST}}] = \int_0^1 (\mathbb{E}[\beta_0(p)] - 1)\,dp$ in expectation.
4. **Hyperbolic disk boundary limit (`\label{sec:boundary}`, `\eqref{eq:h1-derived}`)**: for the
   $\{3, q\}$ disk sequence ($q \ge 7$), the boundary term $-b_N / (4 V_N)$ converges to
   $-1/4 + 1/(4\lambda(q))$ as $N \to \infty$, matching the boundary contribution in
   `h1Derived`.

## Main declarations

* `IsMinimumSpanningTree`, `minSpanningTree`, `mstWeight`,
  `isMinimumSpanningTree_minSpanningTree`, `mstWeight_eq_of_isMinimumSpanningTree`: minimum
  spanning tree and its weight on a `TriangulatedDisk`.
* `card_occupiedMSTEdges_add_bettiZero`, `integral_bettiZero_eq`, `integral_bettiOne_eq`,
  `mstWeight_eq_integral_bettiZero_sub_one`: exact pathwise persistence and bidirectional
  MST–component identities (`\eqref{eq:exact-identity}`).
* `uniformEdgeMeasure`, `extendThreshold`, `expected_extendThreshold`,
  `expected_triangleThreshold`, `expected_integral_bettiOne_eq`, `integrable_bettiZero_sub_one`,
  `expected_mstWeight_eq_integral_expected_bettiZero`: i.i.d. $\mathrm{Uniform}[0, 1]$
  expectation, reduced identity (`\eqref{eq:reduced-identity}`), and expected MST–component
  identity.
* `expectedH1PerVertex`, `expectedMSTPerVertex`, `expectedH1PerVertex_eq`,
  `tendsto_hyperbolicBoundaryTerm`, `ringWeighted_muDerived_eq`: specialization, asymptotic
  boundary limit on $\{3, q\}$ disks, and ring-weighted combination identity for `muDerived`.
* `ring1TestThresholds`, `hyperbolicDisk_ring1_persistence_witness`: non-degenerate
  joint-hypothesis persistence witness on `hyperbolicDisk 7 1`.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 4.1–4.3.

## Formalization notes

None.
-/

open MeasureTheory Filter Topology
open scoped Interval

public section

namespace Papers.arxiv_2609_30347

/-- Local decidable adjacency instance extracted from a `TriangulatedDisk`. -/
local instance instDecidableRelDiskAdjIdentity {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) : DecidableRel D.G.Adj :=
  D.decRel

section MinimumSpanningTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that `T` is a minimum spanning tree of `D.G` under edge weights `u`. -/
@[expose]
def IsMinimumSpanningTree (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (T : Finset (Sym2 V)) : Prop :=
  D.G.IsSpanningTree (T : Set (Sym2 V)) ∧
    ∀ T' : Finset (Sym2 V), D.G.IsSpanningTree (T' : Set (Sym2 V)) → ∑ e ∈ T, u e ≤ ∑ e ∈ T', u e

theorem isMinimumSpanningTree_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (T : Finset (Sym2 V)) :
    IsMinimumSpanningTree D u T =
      (D.G.IsSpanningTree (T : Set (Sym2 V)) ∧
        ∀ T' : Finset (Sym2 V), D.G.IsSpanningTree (T' : Set (Sym2 V)) →
          ∑ e ∈ T, u e ≤ ∑ e ∈ T', u e) := rfl

/-- List of edges of `D.G` sorted in nondecreasing order of edge threshold `u`. -/
@[expose]
noncomputable def sortedEdgesList (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    List (Sym2 V) :=
  D.G.edgeFinset.toList.mergeSort (fun a b ↦ decide (u a ≤ u b))

theorem sortedEdgesList_perm (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    (sortedEdgesList D u).Perm D.G.edgeFinset.toList :=
  List.mergeSort_perm _ _

theorem sortedEdgesList_nodup (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    (sortedEdgesList D u).Nodup :=
  (sortedEdgesList_perm D u).nodup_iff.mpr D.G.edgeFinset.nodup_toList

theorem sortedEdgesList_length (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    (sortedEdgesList D u).length = D.G.edgeFinset.card := by
  rw [(sortedEdgesList_perm D u).length_eq, Finset.length_toList]

theorem sortedEdgesList_pairwise (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    (sortedEdgesList D u).Pairwise (fun a b ↦ u a ≤ u b) := by
  have hp : (sortedEdgesList D u).Pairwise (fun a b ↦ decide (u a ≤ u b) = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total (u a) (u b) with h | h
        · simp [decide_eq_true h]
        · simp [decide_eq_true h])
      _
  exact hp.imp (fun h ↦ of_decide_eq_true h)

/-- Equivalence indexing the edges of `D.G` in nondecreasing order of `u`. -/
@[expose]
noncomputable def sortedEdgeEquiv (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    Fin D.G.edgeFinset.card ≃ ↥D.G.edgeFinset :=
  Equiv.ofBijective
    (fun i : Fin D.G.edgeFinset.card ↦
      (⟨(sortedEdgesList D u)[i.1]'(by rw [sortedEdgesList_length]; exact i.2),
        ((sortedEdgesList_perm D u).mem_iff.trans Finset.mem_toList).mp
          (List.getElem_mem _)⟩ : ↥D.G.edgeFinset))
    ⟨fun i j hij ↦ by
      have heq :
          (sortedEdgesList D u)[i.1]'(by rw [sortedEdgesList_length]; exact i.2) =
            (sortedEdgesList D u)[j.1]'(by rw [sortedEdgesList_length]; exact j.2) :=
        congrArg Subtype.val hij
      have hidx : i.1 = j.1 :=
        (List.Nodup.getElem_inj_iff (sortedEdgesList_nodup D u)).mp heq
      exact Fin.ext hidx,
    fun ⟨x, hx⟩ ↦ by
      have hmem : x ∈ sortedEdgesList D u :=
        ((sortedEdgesList_perm D u).mem_iff.trans Finset.mem_toList).mpr hx
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkx⟩
      refine ⟨⟨k, by rw [← sortedEdgesList_length D u]; exact hk⟩, ?_⟩
      exact Subtype.ext hkx⟩

private lemma sortedEdgeEquiv_apply (D : TriangulatedDisk V) (u : Sym2 V → ℝ)
    (i : Fin D.G.edgeFinset.card) :
    (sortedEdgeEquiv D u i).1 = (sortedEdgesList D u)[i.1]'(by
      rw [sortedEdgesList_length]; exact i.2) :=
  rfl

private lemma sortedEdgeEquiv_monotone (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    Monotone (fun i ↦ u (sortedEdgeEquiv D u i)) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · dsimp only
    rw [sortedEdgeEquiv_apply, sortedEdgeEquiv_apply]
    exact (List.pairwise_iff_getElem.mp (sortedEdgesList_pairwise D u)) i.1 j.1
      (by rw [sortedEdgesList_length]; exact i.2)
      (by rw [sortedEdgesList_length]; exact j.2) hlt

/-- Canonical Kruskal minimum spanning tree of a triangulated disk `D` under edge thresholds `u`. -/
@[expose]
noncomputable def minSpanningTree (D : TriangulatedDisk V) (u : Sym2 V → ℝ) : Finset (Sym2 V) :=
  D.G.kruskalFinset (sortedEdgeEquiv D u)

/-- Total weight $w_{\mathrm{MST}} = \sum_{e \in T} u_e$ of a minimum spanning tree of `D`. -/
@[expose]
noncomputable def mstWeight (D : TriangulatedDisk V) (u : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ minSpanningTree D u, u e

theorem mstWeight_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    mstWeight D u = ∑ e ∈ minSpanningTree D u, u e := rfl

theorem isMinimumSpanningTree_minSpanningTree (D : TriangulatedDisk V) (u : Sym2 V → ℝ) :
    IsMinimumSpanningTree D u (minSpanningTree D u) := by
  have hK := D.connected.kruskal_minimum_spanning_tree (sortedEdgeEquiv_monotone D u)
  exact ⟨hK.1, hK.2.2.2⟩

theorem mstWeight_eq_of_isMinimumSpanningTree {D : TriangulatedDisk V} {u : Sym2 V → ℝ}
    {T : Finset (Sym2 V)} (hT : IsMinimumSpanningTree D u T) :
    ∑ e ∈ T, u e = mstWeight D u := by
  have hK := isMinimumSpanningTree_minSpanningTree D u
  exact le_antisymm (hT.2 _ hK.1) (hK.2 _ hT.1)

/-- Cycle-property component equivalence: for any minimum spanning tree
$T$ of $D$, the thresholded tree $T_p = \{e \in T \mid u_e \le p\}$ and the occupied subgraph
$G_p$ have the same reachability relation, hence $V - \beta_0(p) = |T_p|$. -/
theorem occupiedMSTEdges_reachable_eq {D : TriangulatedDisk V} {u : Sym2 V → ℝ}
    {T : Finset (Sym2 V)} (hT : IsMinimumSpanningTree D u T) (p : ℝ) :
    (SimpleGraph.fromEdgeSet
      ((T.filter (fun e ↦ u e ≤ p) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable =
      (occupiedSubgraph D u p).Reachable := by
  ext x y
  constructor
  · intro h
    refine h.mono ?_
    apply SimpleGraph.fromEdgeSet_mono
    intro e he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he
    have heG : e ∈ D.G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hT.1.1 he.1)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨heG, he.2⟩)
  · intro h
    rcases h with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      have hadj' : s(a, b) ∈ occupiedEdgeFinset D u p ∧ a ≠ b := by
        simpa [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj] using hadj
      rcases hadj' with ⟨heOcc, hne⟩
      have heG : s(a, b) ∈ D.G.edgeFinset := (Finset.mem_filter.mp heOcc).1
      have hup : u s(a, b) ≤ p := (Finset.mem_filter.mp heOcc).2
      by_cases heT : s(a, b) ∈ T
      · apply SimpleGraph.Adj.reachable
        simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨⟨heT, hup⟩, hne⟩
      · have hcyc :=
          (SimpleGraph.spanning_tree_min_cost_iff_cycle_optimality u hT.1.1 hT.1.2).mp hT.2
        have hreachT : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Reachable a b :=
          hT.1.2.connected a b
        rcases hreachT.exists_isPath with ⟨q, hq⟩
        have heSdiff : s(a, b) ∈ D.G.edgeSet \ (T : Set (Sym2 V)) :=
          ⟨SimpleGraph.mem_edgeFinset.mp heG, by simpa using heT⟩
        have hq_le : ∀ f ∈ q.edges, u f ≤ u s(a, b) := hcyc heSdiff q hq
        have hq_sub : ∀ f ∈ q.edges,
            f ∈ ((T.filter (fun e ↦ u e ≤ p) : Finset (Sym2 V)) : Set (Sym2 V)) := by
          intro f hf
          have hfe : f ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet :=
            SimpleGraph.Walk.edges_subset_edgeSet q hf
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hfe
          simp only [Finset.coe_filter, Set.mem_ofPred_eq]
          exact ⟨hfe.1, (hq_le f hf).trans hup⟩
        have hwalk : (SimpleGraph.fromEdgeSet
            ((T.filter (fun e ↦ u e ≤ p) : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b := by
          refine q.transfer _ fun f hf ↦ ?_
          have hfe : f ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet :=
            SimpleGraph.Walk.edges_subset_edgeSet q hf
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hfe ⊢
          exact ⟨hq_sub f hf, hfe.2⟩
        exact hwalk.reachable

theorem card_occupiedMSTEdges_add_bettiZero {D : TriangulatedDisk V} {u : Sym2 V → ℝ}
    {T : Finset (Sym2 V)} (hT : IsMinimumSpanningTree D u T) (p : ℝ) :
    (T.filter (fun e ↦ u e ≤ p)).card + bettiZero D u p = Fintype.card V := by
  let Tp := T.filter (fun e ↦ u e ≤ p)
  have hTp_sub : (Tp : Set (Sym2 V)) ⊆ D.G.edgeSet := by
    intro e he
    exact hT.1.1 (Finset.mem_coe.mp (Finset.filter_subset _ T (Finset.mem_coe.mp he)))
  have hTp_acyc : (SimpleGraph.fromEdgeSet (Tp : Set (Sym2 V))).IsAcyclic := by
    refine hT.1.2.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono ?_)
    exact Finset.coe_subset.mpr (Finset.filter_subset _ T)
  have hreach := occupiedMSTEdges_reachable_eq hT p
  have hequiv :
      (SimpleGraph.fromEdgeSet (Tp : Set (Sym2 V))).ConnectedComponent ≃
        (occupiedSubgraph D u p).ConnectedComponent :=
    { toFun := Quot.lift (fun x ↦ (occupiedSubgraph D u p).connectedComponentMk x)
        (fun x y hr ↦ SimpleGraph.ConnectedComponent.eq.mpr (hreach ▸ hr))
      invFun := Quot.lift
        (fun x ↦ (SimpleGraph.fromEdgeSet (Tp : Set (Sym2 V))).connectedComponentMk x)
        (fun x y hr ↦ SimpleGraph.ConnectedComponent.eq.mpr (hreach.symm ▸ hr))
      left_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl }
  have hcard_eq :
      Nat.card (SimpleGraph.fromEdgeSet (Tp : Set (Sym2 V))).ConnectedComponent =
        bettiZero D u p := by
    rw [bettiZero_def]
    exact Nat.card_congr hequiv
  have hform :=
    SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype hTp_sub hTp_acyc
  rw [hcard_eq] at hform
  exact hform

end MinimumSpanningTree

section PathwiseIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma intervalIntegrable_indicator_le {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun p : ℝ ↦ if a ≤ p then (1 : ℝ) else 0) volume 0 1 := by
  rcases ha with ⟨ha₀, ha₁⟩
  have hint1 : IntervalIntegrable (fun p : ℝ ↦ if a ≤ p then (1 : ℝ) else 0) volume 0 a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Set.uIoc_of_le ha₀]
    change ∀ᵐ p ∂volume.restrict (Set.Ioc 0 a), (0 : ℝ) = if a ≤ p then 1 else 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ p ∂volume, p ≠ a := ae_iff.mpr (by simp)
    filter_upwards [hne] with p hp hmem
    have hlt : p < a := lt_of_le_of_ne hmem.2 hp
    exact (ite_eq_right (fun hle ↦ False.elim ((not_le.mpr hlt) hle))).symm
  have hint2 : IntervalIntegrable (fun p : ℝ ↦ if a ≤ p then (1 : ℝ) else 0) volume a 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    rw [Set.uIoc_of_le ha₁]
    change ∀ᵐ p ∂volume.restrict (Set.Ioc a 1), (1 : ℝ) = if a ≤ p then 1 else 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with p hmem
    simp [le_of_lt hmem.1]
  exact hint1.trans hint2

private lemma intervalIntegral_indicator_le {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p in (0 : ℝ)..1, (if a ≤ p then (1 : ℝ) else 0) = 1 - a := by
  rcases ha with ⟨ha₀, ha₁⟩
  have hint1 : IntervalIntegrable (fun p : ℝ ↦ if a ≤ p then (1 : ℝ) else 0) volume 0 a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Set.uIoc_of_le ha₀]
    change ∀ᵐ p ∂volume.restrict (Set.Ioc 0 a), (0 : ℝ) = if a ≤ p then 1 else 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ p ∂volume, p ≠ a := ae_iff.mpr (by simp)
    filter_upwards [hne] with p hp hmem
    have hlt : p < a := lt_of_le_of_ne hmem.2 hp
    exact (ite_eq_right (fun hle ↦ False.elim ((not_le.mpr hlt) hle))).symm
  have hint2 : IntervalIntegrable (fun p : ℝ ↦ if a ≤ p then (1 : ℝ) else 0) volume a 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    rw [Set.uIoc_of_le ha₁]
    change ∀ᵐ p ∂volume.restrict (Set.Ioc a 1), (1 : ℝ) = if a ≤ p then 1 else 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with p hmem
    simp [le_of_lt hmem.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h0 : ∫ p in (0 : ℝ)..a, (if a ≤ p then (1 : ℝ) else 0) = ∫ _p in (0 : ℝ)..a, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ha₀]
    have hne : ∀ᵐ p ∂volume, p ≠ a := ae_iff.mpr (by simp)
    filter_upwards [hne] with p hp hmem
    have hlt : p < a := lt_of_le_of_ne hmem.2 hp
    exact ite_eq_right (fun hle ↦ False.elim ((not_le.mpr hlt) hle))
  have h1 : ∫ p in a..1, (if a ≤ p then (1 : ℝ) else 0) = ∫ _p in a..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ha₁]
    filter_upwards with p hmem
    simp [le_of_lt hmem.1]
  rw [h0, h1]
  simp

private lemma intervalIntegral_filter_card {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p in (0 : ℝ)..1, ((s.filter (fun i ↦ f i ≤ p)).card : ℝ) = ∑ i ∈ s, (1 - f i) := by
  classical
  have hsum : ∀ p : ℝ, ((s.filter (fun i ↦ f i ≤ p)).card : ℝ) =
      ∑ i ∈ s, (if f i ≤ p then (1 : ℝ) else 0) := by
    intro p
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hsum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hf_a : f a ∈ Set.Icc (0 : ℝ) 1 := hf a (Finset.mem_insert_self a s')
    have hf_s' : ∀ i ∈ s', f i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_ins : (fun p : ℝ ↦ ∑ i ∈ insert a s', (if f i ≤ p then (1 : ℝ) else 0)) =
        fun p ↦ (if f a ≤ p then (1 : ℝ) else 0) +
          ∑ i ∈ s', (if f i ≤ p then (1 : ℝ) else 0) := by
      ext p
      exact Finset.sum_insert ha
    have hint_s' : IntervalIntegrable
        (fun p : ℝ ↦ ∑ i ∈ s', (if f i ≤ p then (1 : ℝ) else 0)) volume 0 1 := by
      have hfun : (fun p : ℝ ↦ ∑ i ∈ s', (if f i ≤ p then (1 : ℝ) else 0)) =
          ∑ i ∈ s', (fun p : ℝ ↦ if f i ≤ p then (1 : ℝ) else 0) := by
        ext p; rw [Finset.sum_apply]
      rw [hfun]
      exact IntervalIntegrable.sum s' fun i hi ↦ intervalIntegrable_indicator_le (hf_s' i hi)
    have ih' : ∫ p in (0 : ℝ)..1, ∑ i ∈ s', (if f i ≤ p then (1 : ℝ) else 0) =
        ∑ i ∈ s', (1 - f i) := by
      refine ih hf_s' fun p ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hsum_ins, intervalIntegral.integral_add (intervalIntegrable_indicator_le hf_a) hint_s',
      intervalIntegral_indicator_le hf_a, ih', Finset.sum_insert ha]

/-- Integrated occupied edge count:
$$\int_0^1 E(p)\,dp = \sum_{e \in E(G)} (1 - u_e).$$ -/
theorem integral_occupiedEdgeCount_eq (D : TriangulatedDisk V) {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p in (0 : ℝ)..1, (occupiedEdgeCount D u p : ℝ) = ∑ e ∈ D.G.edgeFinset, (1 - u e) :=
  intervalIntegral_filter_card D.G.edgeFinset u hu

/-- Integrated occupied face count:
$$\int_0^1 F(p)\,dp = \sum_{t \in F} (1 - m_t).$$ -/
theorem integral_occupiedFaceCount_eq (D : TriangulatedDisk V) {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p in (0 : ℝ)..1, (occupiedFaceCount D u p : ℝ) =
      ∑ t ∈ D.faces, (1 - triangleThreshold D u t) :=
  intervalIntegral_filter_card D.faces (triangleThreshold D u)
    (fun _ ht ↦ triangleThreshold_mem_Icc hu ht)

/-- Integrated $\beta_0$ curve:
$$\int_0^1 \beta_0(p)\,dp = 1 + w_{\mathrm{MST}}.$$ -/
theorem integral_bettiZero_eq (D : TriangulatedDisk V) {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p in (0 : ℝ)..1, (bettiZero D u p : ℝ) = 1 + mstWeight D u := by
  let T := minSpanningTree D u
  have hT := isMinimumSpanningTree_minSpanningTree D u
  have hT_sub : T ⊆ D.G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (hT.1.1 (Finset.mem_coe.mpr he))
  have hT_card : T.card = Fintype.card V - 1 := hT.1.card_eq
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr D.connected.nonempty
  have hfun : ∀ p : ℝ, (bettiZero D u p : ℝ) =
      (Fintype.card V : ℝ) - ((T.filter (fun e ↦ u e ≤ p)).card : ℝ) := by
    intro p
    have hnat := card_occupiedMSTEdges_add_bettiZero hT p
    have hcast : ((T.filter (fun e ↦ u e ≤ p)).card : ℝ) + (bettiZero D u p : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hnat
    linarith
  simp_rw [hfun]
  have hint_sub : IntervalIntegrable
      (fun p : ℝ ↦ ((T.filter (fun e ↦ u e ≤ p)).card : ℝ)) volume 0 1 := by
    have hsum : (fun p : ℝ ↦ ((T.filter (fun e ↦ u e ≤ p)).card : ℝ)) =
        ∑ e ∈ T, (fun p ↦ if u e ≤ p then (1 : ℝ) else 0) := by
      ext p
      rw [Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hsum]
    exact IntervalIntegrable.sum T fun e he ↦ intervalIntegrable_indicator_le (hu e (hT_sub he))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sub,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral_filter_card T u (fun e he ↦ hu e (hT_sub he)),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hT_card,
    Nat.cast_sub hV_pos, Nat.cast_one, mstWeight_def]
  ring

private lemma intervalIntegrable_bettiZero (D : TriangulatedDisk V) {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun p : ℝ ↦ (bettiZero D u p : ℝ)) volume 0 1 := by
  let T := minSpanningTree D u
  have hT := isMinimumSpanningTree_minSpanningTree D u
  have hT_sub : T ⊆ D.G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (hT.1.1 (Finset.mem_coe.mpr he))
  have hfun : (fun p : ℝ ↦ (bettiZero D u p : ℝ)) =
      fun p ↦ (Fintype.card V : ℝ) -
        (∑ e ∈ T, (fun q ↦ if u e ≤ q then (1 : ℝ) else 0)) p := by
    ext p
    rw [Finset.sum_apply]
    have hnat := card_occupiedMSTEdges_add_bettiZero hT p
    have hcast : ((T.filter (fun e ↦ u e ≤ p)).card : ℝ) + (bettiZero D u p : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hnat
    rw [Finset.card_filter, Nat.cast_sum] at hcast
    have hite : ∑ x ∈ T, ((if u x ≤ p then 1 else 0 : ℕ) : ℝ) =
        ∑ x ∈ T, (if u x ≤ p then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    linarith
  rw [hfun]
  exact intervalIntegrable_const.sub
    (IntervalIntegrable.sum T fun e he ↦ intervalIntegrable_indicator_le (hu e (hT_sub he)))

/-- **Exact persistence identity** (`\label{sec:identity}`, `\eqref{eq:exact-identity}`):
for every triangulated topological disk $D$ and edge thresholds $u_e \in [0, 1]$,
$$\int_0^1 \beta_1(p)\,dp = w_{\mathrm{MST}} - \sum_{e} u_e + \sum_{t} m_t.$$ -/
theorem integral_bettiOne_eq (D : TriangulatedDisk V) {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p in (0 : ℝ)..1, (bettiOne D u p : ℝ) =
      mstWeight D u - ∑ e ∈ D.G.edgeFinset, u e +
        ∑ t ∈ D.faces, triangleThreshold D u t := by
  have hint_b0 := intervalIntegrable_bettiZero D hu
  have hint_E : IntervalIntegrable (fun p : ℝ ↦ (occupiedEdgeCount D u p : ℝ)) volume 0 1 := by
    have hfun : (fun p : ℝ ↦ (occupiedEdgeCount D u p : ℝ)) =
        ∑ e ∈ D.G.edgeFinset, (fun p ↦ if u e ≤ p then (1 : ℝ) else 0) := by
      ext p
      rw [Finset.sum_apply, occupiedEdgeCount_def, occupiedEdgeFinset_def, Finset.card_filter,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hfun]
    exact IntervalIntegrable.sum D.G.edgeFinset fun e he ↦ intervalIntegrable_indicator_le (hu e he)
  have hint_F : IntervalIntegrable (fun p : ℝ ↦ (occupiedFaceCount D u p : ℝ)) volume 0 1 := by
    have hfun : (fun p : ℝ ↦ (occupiedFaceCount D u p : ℝ)) =
        ∑ t ∈ D.faces, (fun p ↦ if triangleThreshold D u t ≤ p then (1 : ℝ) else 0) := by
      ext p
      rw [Finset.sum_apply, occupiedFaceCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hfun]
    exact IntervalIntegrable.sum D.faces fun _ ht ↦
      intervalIntegrable_indicator_le (triangleThreshold_mem_Icc hu ht)
  have hcast : ∀ p : ℝ, (bettiOne D u p : ℝ) =
      ((bettiZero D u p : ℝ) - (Fintype.card V : ℝ) + (occupiedEdgeCount D u p : ℝ)) -
        (occupiedFaceCount D u p : ℝ) := by
    intro p
    have heuler_p :
        (bettiZero D u p : ℝ) - (bettiOne D u p : ℝ) =
          (Fintype.card V : ℝ) - (occupiedEdgeCount D u p : ℝ) +
            (occupiedFaceCount D u p : ℝ) := by
      exact_mod_cast euler_betti_relation D u p
    linarith
  simp_rw [hcast]
  rw [intervalIntegral.integral_sub
        ((hint_b0.sub intervalIntegrable_const).add hint_E) hint_F,
      intervalIntegral.integral_add
        (hint_b0.sub intervalIntegrable_const) hint_E,
      intervalIntegral.integral_sub hint_b0 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      integral_bettiZero_eq D hu, integral_occupiedEdgeCount_eq D hu,
      integral_occupiedFaceCount_eq D hu,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  have heuler : (Fintype.card V : ℝ) - (D.G.edgeFinset.card : ℝ) + (D.faces.card : ℝ) = 1 := by
    exact_mod_cast D.euler_eq_one
  linarith

/-- Bidirectional MST–component identity: rewriting the $\beta_0$
persistence identity expresses the minimum-spanning-tree weight as the integral of the excess
component count $\beta_0(p) - 1$:
$$w_{\mathrm{MST}} = \int_0^1 (\beta_0(p) - 1)\,dp.$$ -/
theorem mstWeight_eq_integral_bettiZero_sub_one (D : TriangulatedDisk V) {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) :
    mstWeight D u = ∫ p in (0 : ℝ)..1, ((bettiZero D u p : ℝ) - 1) := by
  have hint_b0 := intervalIntegrable_bettiZero D hu
  rw [intervalIntegral.integral_sub hint_b0 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    integral_bettiZero_eq D hu]
  ring

end PathwiseIdentities

section UniformExpectation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical product probability measure of i.i.d. $\mathrm{Uniform}[0, 1]$ occupation
thresholds on the edges of `D`. -/
noncomputable def uniformEdgeMeasure (D : TriangulatedDisk V) :
    Measure (↥D.G.edgeFinset → ℝ) :=
  Measure.pi (fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1))

theorem uniformEdgeMeasure_def (D : TriangulatedDisk V) :
    uniformEdgeMeasure D =
      Measure.pi (fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  unfold uniformEdgeMeasure; rfl

theorem uniformEdgeMeasure_univ_pi (D : TriangulatedDisk V)
    (s : ↥D.G.edgeFinset → Set ℝ) :
    uniformEdgeMeasure D (Set.univ.pi s) =
      ∏ e : ↥D.G.edgeFinset, (volume.restrict (Set.Icc (0 : ℝ) 1)) (s e) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  rw [uniformEdgeMeasure_def]
  exact MeasureTheory.Measure.pi_pi
    (fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) s

theorem uniformEdgeMeasure_pi_finset (D : TriangulatedDisk V)
    (S : Finset ↥D.G.edgeFinset) (s : ↥D.G.edgeFinset → Set ℝ) :
    uniformEdgeMeasure D ((S : Set ↥D.G.edgeFinset).pi s) =
      ∏ e ∈ S, (volume.restrict (Set.Icc (0 : ℝ) 1)) (s e) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  rw [uniformEdgeMeasure_def]
  exact MeasureTheory.Measure.pi_pi_finset
    (fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) s S

private instance instIsProbabilityMeasureUniformIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance instIsProbabilityMeasureUniformEdge (D : TriangulatedDisk V) :
    IsProbabilityMeasure (uniformEdgeMeasure D) := by
  unfold uniformEdgeMeasure
  infer_instance

/-- Extend an edge-indexed threshold tuple `ω : ↥D.G.edgeFinset → ℝ` by `0` outside
`D.G.edgeFinset`. -/
@[expose]
def extendThreshold (D : TriangulatedDisk V) (ω : ↥D.G.edgeFinset → ℝ) (e : Sym2 V) : ℝ :=
  if he : e ∈ D.G.edgeFinset then ω ⟨e, he⟩ else 0

theorem extendThreshold_of_mem {D : TriangulatedDisk V} (ω : ↥D.G.edgeFinset → ℝ)
    {e : Sym2 V} (he : e ∈ D.G.edgeFinset) :
    extendThreshold D ω e = ω ⟨e, he⟩ :=
  dite_eq_left he

theorem ae_extendThreshold_mem_Icc (D : TriangulatedDisk V) :
    ∀ᵐ ω ∂(uniformEdgeMeasure D),
      ∀ e ∈ D.G.edgeFinset, extendThreshold D ω e ∈ Set.Icc (0 : ℝ) 1 := by
  have hcoord : ∀ i : ↥D.G.edgeFinset,
      ∀ᵐ ω ∂(uniformEdgeMeasure D), ω i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have h1 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hmap : Measure.map (fun ω : ↥D.G.edgeFinset → ℝ ↦ ω i) (uniformEdgeMeasure D) =
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) i).map_eq
    rw [← hmap] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω e he
  rw [extendThreshold_of_mem ω he]
  exact hω ⟨e, he⟩

/-- Expected value $\mathbb{E}[u_e] = 1/2$ of each edge threshold under i.i.d.
$\mathrm{Uniform}[0, 1]$ weights. -/
theorem expected_extendThreshold (D : TriangulatedDisk V) {e : Sym2 V} (he : e ∈ D.G.edgeFinset) :
    ∫ ω, extendThreshold D ω e ∂(uniformEdgeMeasure D) = 1 / 2 := by
  have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ extendThreshold D ω e) =
      fun ω ↦ id (ω ⟨e, he⟩) := funext fun ω ↦ extendThreshold_of_mem ω he
  rw [hfun]
  unfold uniformEdgeMeasure
  have hce := MeasureTheory.integral_comp_eval
    (μ := fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
    (i := ⟨e, he⟩) (f := (id : ℝ → ℝ)) aestronglyMeasurable_id
  simp only [id_eq] at hce ⊢
  rw [hce]
  have hIoc : ∫ x : ℝ in Set.Icc (0 : ℝ) 1, x = ∫ x : ℝ in Set.Ioc (0 : ℝ) 1, x :=
    MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [hIoc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma triangleThreshold_eq_max_of_triple {D : TriangulatedDisk V} {t : Finset V}
    (ht : t ∈ D.faces) {e₁ e₂ e₃ : Sym2 V}
    (he₁ : e₁ ∈ D.G.edgeFinset) (he₂ : e₂ ∈ D.G.edgeFinset) (he₃ : e₃ ∈ D.G.edgeFinset)
    (htri : triangleEdges D t = {e₁, e₂, e₃}) (ω : ↥D.G.edgeFinset → ℝ) :
    triangleThreshold D (extendThreshold D ω) t =
      max (ω ⟨e₁, he₁⟩) (max (ω ⟨e₂, he₂⟩) (ω ⟨e₃, he₃⟩)) := by
  have hne := triangleEdges_nonempty ht
  apply le_antisymm
  · rw [triangleThreshold_le_iff ht]
    intro e he
    rw [htri] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [extendThreshold_of_mem ω he₁]; exact le_max_left _ _
    · rw [extendThreshold_of_mem ω he₂]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [extendThreshold_of_mem ω he₃]; exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [triangleThreshold_of_nonempty hne]
    have hmem_le : ∀ {e : Sym2 V} (heG : e ∈ D.G.edgeFinset), e ∈ triangleEdges D t →
        ω ⟨e, heG⟩ ≤ ((triangleEdges D t).image (extendThreshold D ω)).max' (hne.image _) := by
      intro e heG heT
      rw [← extendThreshold_of_mem ω heG]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ heT)
    refine max_le (hmem_le he₁ ?_) (max_le (hmem_le he₂ ?_) (hmem_le he₃ ?_)) <;>
      rw [htri] <;> simp

/-- Expected value $\mathbb{E}[m_t] = 3/4$ of the maximum of three i.i.d. $\mathrm{Uniform}[0, 1]$
edge thresholds on a triangular face $t$. -/
theorem expected_triangleThreshold (D : TriangulatedDisk V) {t : Finset V} (ht : t ∈ D.faces) :
    ∫ ω, triangleThreshold D (extendThreshold D ω) t ∂(uniformEdgeMeasure D) = 3 / 4 := by
  rcases exists_three_edges_of_mem_faces ht with
    ⟨e₁, e₂, e₃, h12, h13, h23, he₁, he₂, he₃, htri⟩
  let i₁ : ↥D.G.edgeFinset := ⟨e₁, he₁⟩
  let i₂ : ↥D.G.edgeFinset := ⟨e₂, he₂⟩
  let i₃ : ↥D.G.edgeFinset := ⟨e₃, he₃⟩
  let S : Finset ↥D.G.edgeFinset := {i₁, i₂, i₃}
  have hScard : S.card = 3 := by
    have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (congrArg Subtype.val h)
    have hi13 : i₁ ≠ i₃ := fun h ↦ h13 (congrArg Subtype.val h)
    have hi23 : i₂ ≠ i₃ := fun h ↦ h23 (congrArg Subtype.val h)
    simp [S, hi12, hi13, hi23]
  have hmax_iff : ∀ (ω : ↥D.G.edgeFinset → ℝ) (p : ℝ),
      triangleThreshold D (extendThreshold D ω) t ≤ p ↔
        ω ∈ (S : Set ↥D.G.edgeFinset).pi (fun _ ↦ Set.Iic p) := by
    intro ω p
    rw [triangleThreshold_le_iff ht p, htri]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      extendThreshold_of_mem ω he₁, extendThreshold_of_mem ω he₂, extendThreshold_of_mem ω he₃,
      Set.mem_pi, Finset.mem_coe, S, Set.mem_Iic]
    rfl
  have hmeas_m : Measurable (fun ω : ↥D.G.edgeFinset → ℝ ↦
      triangleThreshold D (extendThreshold D ω) t) := by
    have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦
        triangleThreshold D (extendThreshold D ω) t) =
        fun ω ↦ max (ω i₁) (max (ω i₂) (ω i₃)) :=
      funext (triangleThreshold_eq_max_of_triple ht he₁ he₂ he₃ htri)
    rw [hfun]
    exact (measurable_pi_apply i₁).max ((measurable_pi_apply i₂).max (measurable_pi_apply i₃))
  have hfin_uIoc : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le zero_le_one, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let f : ℝ → (↥D.G.edgeFinset → ℝ) → ℝ :=
    fun p ω ↦ if triangleThreshold D (extendThreshold D ω) t ≤ p then (1 : ℝ) else 0
  have hint_prod : Integrable (Function.uncurry f)
      ((volume.restrict (Ι (0 : ℝ) 1)).prod (uniformEdgeMeasure D)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · have hset : MeasurableSet
          {q : ℝ × (↥D.G.edgeFinset → ℝ) |
            triangleThreshold D (extendThreshold D q.2) t ≤ q.1} :=
        measurableSet_le (hmeas_m.comp measurable_snd) measurable_fst
      exact (measurable_const.indicator hset).aestronglyMeasurable
    · filter_upwards with q
      simp only [Function.uncurry, f, Real.norm_eq_abs]
      split_ifs <;> norm_num
  have hae_repr :
      (fun ω : ↥D.G.edgeFinset → ℝ ↦ triangleThreshold D (extendThreshold D ω) t)
        =ᵐ[uniformEdgeMeasure D]
        fun ω ↦ 1 - ∫ p in (0 : ℝ)..1, f p ω := by
    filter_upwards [ae_extendThreshold_mem_Icc D] with ω hω
    rw [intervalIntegral_indicator_le (triangleThreshold_mem_Icc hω ht)]
    ring
  have hint_right : Integrable (fun ω : ↥D.G.edgeFinset → ℝ ↦ ∫ p in (0 : ℝ)..1, f p ω)
      (uniformEdgeMeasure D) := by
    have hcongr : (fun ω ↦ ∫ x in Set.Ioc (0 : ℝ) 1, Function.uncurry f (x, ω)) =
        fun ω ↦ ∫ p in (0 : ℝ)..1, f p ω := by
      ext ω
      rw [intervalIntegral.integral_of_le zero_le_one]
      rfl
    have hsub := hint_prod.integral_prod_right
    rw [Set.uIoc_of_le zero_le_one] at hsub
    rwa [hcongr] at hsub
  rw [integral_congr_ae hae_repr,
    integral_sub (integrable_const (1 : ℝ)) hint_right,
    integral_const, probReal_univ, one_smul,
    ← MeasureTheory.intervalIntegral_integral_swap hint_prod]
  have hinner : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (∫ ω, f p ω ∂(uniformEdgeMeasure D)) = p ^ 3 := by
    intro p hp
    have hset_meas : MeasurableSet ((S : Set ↥D.G.edgeFinset).pi (fun _ ↦ Set.Iic p)) :=
      MeasurableSet.pi S.countable_toSet (fun _ _ ↦ measurableSet_Iic)
    have hind : (fun ω : ↥D.G.edgeFinset → ℝ ↦ f p ω) =
        ((S : Set ↥D.G.edgeFinset).pi (fun _ ↦ Set.Iic p)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hmem : ω ∈ (S : Set ↥D.G.edgeFinset).pi (fun _ ↦ Set.Iic p)
      · have hle := (hmax_iff ω p).mpr hmem
        simp [f, hle, hmem]
      · have hnle : ¬ triangleThreshold D (extendThreshold D ω) t ≤ p :=
          fun h ↦ hmem ((hmax_iff ω p).mp h)
        simp [f, hnle, hmem]
    rw [hind, integral_indicator hset_meas, integral_const, smul_eq_mul, mul_one,
      Measure.real, uniformEdgeMeasure, Measure.restrict_apply_univ,
      MeasureTheory.Measure.pi_pi_finset]
    have hcoord_meas : ∀ _i ∈ S,
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic p) = ENNReal.ofReal p := by
      intro _ _
      rw [Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨hx1, hx2, _⟩; exact ⟨hx2, hx1⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨hx2, hx1, hx2.trans hp.2⟩
      rw [hinter, Real.volume_Icc, sub_zero]
    rw [Finset.prod_congr rfl hcoord_meas, Finset.prod_const, hScard,
      ← ENNReal.ofReal_pow hp.1, ENNReal.toReal_ofReal (pow_nonneg hp.1 3)]
  have hcongr_p : ∫ p in (0 : ℝ)..1, (∫ ω, f p ω ∂(uniformEdgeMeasure D)) =
      ∫ p in (0 : ℝ)..1, p ^ 3 := by
    refine intervalIntegral.integral_congr ?_
    intro p hp
    rw [Set.uIcc_of_le zero_le_one] at hp
    exact hinner p hp
  rw [hcongr_p, integral_pow]
  norm_num

private lemma integrable_extendThreshold (D : TriangulatedDisk V) {e : Sym2 V}
    (he : e ∈ D.G.edgeFinset) :
    Integrable (fun ω : ↥D.G.edgeFinset → ℝ ↦ extendThreshold D ω e) (uniformEdgeMeasure D) := by
  have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ extendThreshold D ω e) =
      fun ω ↦ ω ⟨e, he⟩ := funext fun ω ↦ extendThreshold_of_mem ω he
  rw [hfun]
  refine Integrable.mono' (integrable_const (1 : ℝ)) (measurable_pi_apply _).aestronglyMeasurable ?_
  have hcoord : ∀ᵐ ω ∂(uniformEdgeMeasure D), ω ⟨e, he⟩ ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hmap : Measure.map (fun ω : ↥D.G.edgeFinset → ℝ ↦ ω ⟨e, he⟩) (uniformEdgeMeasure D) =
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : ↥D.G.edgeFinset ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) ⟨e, he⟩).map_eq
    rw [← hmap] at h1
    exact ae_of_ae_map (measurable_pi_apply _).aemeasurable h1
  filter_upwards [hcoord] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

private lemma integrable_triangleThreshold (D : TriangulatedDisk V) {t : Finset V}
    (ht : t ∈ D.faces) :
    Integrable (fun ω : ↥D.G.edgeFinset → ℝ ↦ triangleThreshold D (extendThreshold D ω) t)
      (uniformEdgeMeasure D) := by
  rcases exists_three_edges_of_mem_faces ht with
    ⟨e₁, e₂, e₃, _, _, _, he₁, he₂, he₃, htri⟩
  have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ triangleThreshold D (extendThreshold D ω) t) =
      fun ω ↦ max (extendThreshold D ω e₁)
        (max (extendThreshold D ω e₂) (extendThreshold D ω e₃)) := by
    ext ω
    rw [triangleThreshold_eq_max_of_triple ht he₁ he₂ he₃ htri,
      extendThreshold_of_mem ω he₁, extendThreshold_of_mem ω he₂, extendThreshold_of_mem ω he₃]
  rw [hfun]
  exact (integrable_extendThreshold D he₁).sup
    ((integrable_extendThreshold D he₂).sup (integrable_extendThreshold D he₃))

private lemma measurable_min_finset_sum
    (D : TriangulatedDisk V) :
    ∀ (s : Finset (Finset (Sym2 V))) (hs : s.Nonempty),
      Measurable (fun ω : ↥D.G.edgeFinset → ℝ ↦
        (s.image (fun T ↦ ∑ e ∈ T, extendThreshold D ω e)).min' (hs.image _)) := by
  have hmeas_tree : ∀ T : Finset (Sym2 V),
      Measurable (fun ω : ↥D.G.edgeFinset → ℝ ↦ ∑ e ∈ T, extendThreshold D ω e) := by
    intro T
    refine Finset.measurable_sum T fun e _ ↦ ?_
    by_cases he : e ∈ D.G.edgeFinset
    · have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ extendThreshold D ω e) =
          fun ω ↦ ω ⟨e, he⟩ := funext fun ω ↦ extendThreshold_of_mem ω he
      rw [hfun]
      exact measurable_pi_apply _
    · have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ extendThreshold D ω e) =
          fun _ ↦ (0 : ℝ) := funext fun ω ↦ dite_eq_right (fun h ↦ False.elim (he h))
      rw [hfun]
      exact measurable_const
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
  | @insert T S hTS ih =>
    intro hs
    by_cases hSne : S.Nonempty
    · have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦
          ((insert T S).image (fun T' ↦ ∑ e ∈ T', extendThreshold D ω e)).min'
            (hs.image _)) =
          fun ω ↦ min (∑ e ∈ T, extendThreshold D ω e)
            ((S.image (fun T' ↦ ∑ e ∈ T', extendThreshold D ω e)).min' (hSne.image _)) := by
        ext ω
        apply le_antisymm
        · refine le_min ?_ ?_
          · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self T S))
          · rw [Finset.le_min'_iff]
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨T', hT', rfl⟩
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hT'))
        · rw [Finset.le_min'_iff]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨T', hT', rfl⟩
          rcases Finset.mem_insert.mp hT' with rfl | hT'S
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _)
              (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hT'S))
      rw [hfun]
      exact (hmeas_tree T).min (ih hSne)
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦
          ((insert T S).image (fun T' ↦ ∑ e ∈ T', extendThreshold D ω e)).min'
            (hs.image _)) =
          fun ω ↦ ∑ e ∈ T, extendThreshold D ω e := by
        ext ω
        subst hSempty
        simp
      rw [hfun]
      exact hmeas_tree T

private lemma measurable_mstWeight (D : TriangulatedDisk V) :
    Measurable (fun ω : ↥D.G.edgeFinset → ℝ ↦ mstWeight D (extendThreshold D ω)) := by
  classical
  let trees : Finset (Finset (Sym2 V)) :=
    D.G.edgeFinset.powerset.filter (fun T ↦ D.G.IsSpanningTree (T : Set (Sym2 V)))
  have htrees_ne : trees.Nonempty := by
    refine ⟨minSpanningTree D 0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · intro e he
      exact SimpleGraph.mem_edgeFinset.mpr
        ((isMinimumSpanningTree_minSpanningTree D 0).1.1 (Finset.mem_coe.mpr he))
    · exact (isMinimumSpanningTree_minSpanningTree D 0).1
  have hrepr : (fun ω : ↥D.G.edgeFinset → ℝ ↦ mstWeight D (extendThreshold D ω)) =
      fun ω ↦ (trees.image (fun T ↦ ∑ e ∈ T, extendThreshold D ω e)).min' (htrees_ne.image _) := by
    ext ω
    apply le_antisymm
    · rw [Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨T, hT, rfl⟩
      exact (isMinimumSpanningTree_minSpanningTree D _).2 T (Finset.mem_filter.mp hT).2
    · apply Finset.min'_le
      refine Finset.mem_image.mpr ⟨minSpanningTree D (extendThreshold D ω), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro e he
        exact SimpleGraph.mem_edgeFinset.mpr
          ((isMinimumSpanningTree_minSpanningTree D _).1.1 (Finset.mem_coe.mpr he))
      · exact (isMinimumSpanningTree_minSpanningTree D _).1
  rw [hrepr]
  exact measurable_min_finset_sum D trees htrees_ne

theorem integrable_mstWeight (D : TriangulatedDisk V) :
    Integrable (fun ω : ↥D.G.edgeFinset → ℝ ↦ mstWeight D (extendThreshold D ω))
      (uniformEdgeMeasure D) := by
  refine Integrable.mono' (integrable_const (D.G.edgeFinset.card : ℝ))
    (measurable_mstWeight D).aestronglyMeasurable ?_
  filter_upwards [ae_extendThreshold_mem_Icc D] with ω hω
  have hT := isMinimumSpanningTree_minSpanningTree D (extendThreshold D ω)
  have hT_sub : minSpanningTree D (extendThreshold D ω) ⊆ D.G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (hT.1.1 (Finset.mem_coe.mpr he))
  have hnonneg : 0 ≤ mstWeight D (extendThreshold D ω) :=
    Finset.sum_nonneg fun e he ↦ (hω e (hT_sub he)).1
  have hle : mstWeight D (extendThreshold D ω) ≤ D.G.edgeFinset.card := by
    calc mstWeight D (extendThreshold D ω)
        ≤ ∑ _e ∈ minSpanningTree D (extendThreshold D ω), (1 : ℝ) :=
          Finset.sum_le_sum fun e he ↦ (hω e (hT_sub he)).2
      _ = ((minSpanningTree D (extendThreshold D ω)).card : ℝ) := by simp
      _ ≤ (D.G.edgeFinset.card : ℝ) := by exact_mod_cast Finset.card_le_card hT_sub
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle

private lemma integrable_sum_extendThreshold (D : TriangulatedDisk V) :
    ∀ s : Finset (Sym2 V), (∀ e ∈ s, e ∈ D.G.edgeFinset) →
      Integrable (fun ω : ↥D.G.edgeFinset → ℝ ↦ ∑ e ∈ s, extendThreshold D ω e)
        (uniformEdgeMeasure D) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s' ha ih =>
    intro hs
    have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ ∑ e ∈ insert a s', extendThreshold D ω e) =
        fun ω ↦ extendThreshold D ω a + ∑ e ∈ s', extendThreshold D ω e := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (integrable_extendThreshold D (hs a (Finset.mem_insert_self a s'))).add
      (ih fun e he ↦ hs e (Finset.mem_insert_of_mem he))

private lemma integral_sum_extendThreshold (D : TriangulatedDisk V) :
    ∀ s : Finset (Sym2 V), (∀ e ∈ s, e ∈ D.G.edgeFinset) →
      ∫ ω, (∑ e ∈ s, extendThreshold D ω e) ∂(uniformEdgeMeasure D) = (s.card : ℝ) * (1 / 2) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s' ha ih =>
    intro hs
    have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ ∑ e ∈ insert a s', extendThreshold D ω e) =
        fun ω ↦ extendThreshold D ω a + ∑ e ∈ s', extendThreshold D ω e := by
      ext ω; exact Finset.sum_insert ha
    have hs' : ∀ e ∈ s', e ∈ D.G.edgeFinset := fun e he ↦ hs e (Finset.mem_insert_of_mem he)
    rw [hfun, integral_add
        (integrable_extendThreshold D (hs a (Finset.mem_insert_self a s')))
        (integrable_sum_extendThreshold D s' hs'),
      expected_extendThreshold D (hs a (Finset.mem_insert_self a s')),
      ih hs', Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    ring

private lemma integrable_sum_triangleThreshold (D : TriangulatedDisk V) :
    ∀ s : Finset (Finset V), (∀ t ∈ s, t ∈ D.faces) →
      Integrable
        (fun ω : ↥D.G.edgeFinset → ℝ ↦ ∑ t ∈ s, triangleThreshold D (extendThreshold D ω) t)
        (uniformEdgeMeasure D) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s' ha ih =>
    intro hs
    have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦
        ∑ t ∈ insert a s', triangleThreshold D (extendThreshold D ω) t) =
        fun ω ↦ triangleThreshold D (extendThreshold D ω) a +
          ∑ t ∈ s', triangleThreshold D (extendThreshold D ω) t := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (integrable_triangleThreshold D (hs a (Finset.mem_insert_self a s'))).add
      (ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))

private lemma integral_sum_triangleThreshold (D : TriangulatedDisk V) :
    ∀ s : Finset (Finset V), (∀ t ∈ s, t ∈ D.faces) →
      ∫ ω, (∑ t ∈ s, triangleThreshold D (extendThreshold D ω) t) ∂(uniformEdgeMeasure D) =
        (s.card : ℝ) * (3 / 4) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s' ha ih =>
    intro hs
    have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦
        ∑ t ∈ insert a s', triangleThreshold D (extendThreshold D ω) t) =
        fun ω ↦ triangleThreshold D (extendThreshold D ω) a +
          ∑ t ∈ s', triangleThreshold D (extendThreshold D ω) t := by
      ext ω; exact Finset.sum_insert ha
    have hs' : ∀ t ∈ s', t ∈ D.faces := fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
    rw [hfun, integral_add
        (integrable_triangleThreshold D (hs a (Finset.mem_insert_self a s')))
        (integrable_sum_triangleThreshold D s' hs'),
      expected_triangleThreshold D (hs a (Finset.mem_insert_self a s')),
      ih hs', Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    ring

/-- **Reduced persistence identity in expectation** (`\label{sec:boundary}`,
`\eqref{eq:reduced-identity}`): for any triangulated topological disk $D$ with $b$ boundary edges
under i.i.d. $\mathrm{Uniform}[0, 1]$ edge thresholds,
$$\mathbb{E}\!\left[\int_0^1 \beta_1(p)\,dp\right] =
  \mathbb{E}[w_{\mathrm{MST}}] - \frac{b}{4}.$$ -/
theorem expected_integral_bettiOne_eq (D : TriangulatedDisk V) :
    ∫ ω, (∫ p in (0 : ℝ)..1, (bettiOne D (extendThreshold D ω) p : ℝ))
      ∂(uniformEdgeMeasure D) =
      (∫ ω, mstWeight D (extendThreshold D ω) ∂(uniformEdgeMeasure D)) -
        (D.boundaryEdges.card : ℝ) / 4 := by
  have hae : (fun ω : ↥D.G.edgeFinset → ℝ ↦
      ∫ p in (0 : ℝ)..1, (bettiOne D (extendThreshold D ω) p : ℝ)) =ᵐ[uniformEdgeMeasure D]
      fun ω ↦ mstWeight D (extendThreshold D ω) -
        ∑ e ∈ D.G.edgeFinset, extendThreshold D ω e +
        ∑ t ∈ D.faces, triangleThreshold D (extendThreshold D ω) t := by
    filter_upwards [ae_extendThreshold_mem_Icc D] with ω hω
    exact integral_bettiOne_eq D hω
  have hint_edges := integrable_sum_extendThreshold D D.G.edgeFinset (fun _ h ↦ h)
  have hint_faces := integrable_sum_triangleThreshold D D.faces (fun _ h ↦ h)
  have hsum_edges := integral_sum_extendThreshold D D.G.edgeFinset (fun _ h ↦ h)
  have hsum_faces := integral_sum_triangleThreshold D D.faces (fun _ h ↦ h)
  have h1 :
      ∫ ω, ((mstWeight D (extendThreshold D ω) -
          ∑ e ∈ D.G.edgeFinset, extendThreshold D ω e) +
          ∑ t ∈ D.faces, triangleThreshold D (extendThreshold D ω) t) ∂(uniformEdgeMeasure D) =
        (∫ ω, (mstWeight D (extendThreshold D ω) -
          ∑ e ∈ D.G.edgeFinset, extendThreshold D ω e) ∂(uniformEdgeMeasure D)) +
          ∫ ω, (∑ t ∈ D.faces, triangleThreshold D (extendThreshold D ω) t)
            ∂(uniformEdgeMeasure D) :=
    integral_add ((integrable_mstWeight D).sub hint_edges) hint_faces
  have h2 :
      ∫ ω, (mstWeight D (extendThreshold D ω) -
          ∑ e ∈ D.G.edgeFinset, extendThreshold D ω e) ∂(uniformEdgeMeasure D) =
        (∫ ω, mstWeight D (extendThreshold D ω) ∂(uniformEdgeMeasure D)) -
          ∫ ω, (∑ e ∈ D.G.edgeFinset, extendThreshold D ω e) ∂(uniformEdgeMeasure D) :=
    integral_sub (integrable_mstWeight D) hint_edges
  rw [integral_congr_ae hae, h1, h2, hsum_edges, hsum_faces]
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr D.connected.nonempty
  have hb_le_E : D.boundaryEdges.card ≤ D.G.edgeFinset.card :=
    Finset.card_le_card D.boundary_subset_edges
  have hE_int : (D.G.edgeFinset.card : ℤ) =
      3 * (Fintype.card V : ℤ) - 3 - (D.boundaryEdges.card : ℤ) := by
    have heuler := D.euler_eq_one
    have hnatE := D.edge_count_eq
    have hnatF := D.face_count_eq
    omega
  have hF_int : (D.faces.card : ℤ) =
      2 * (Fintype.card V : ℤ) - 2 - (D.boundaryEdges.card : ℤ) := by
    have heuler := D.euler_eq_one
    have hnatE := D.edge_count_eq
    have hnatF := D.face_count_eq
    omega
  have hE_real : (D.G.edgeFinset.card : ℝ) =
      3 * (Fintype.card V : ℝ) - 3 - (D.boundaryEdges.card : ℝ) := by
    exact_mod_cast hE_int
  have hF_real : (D.faces.card : ℝ) =
      2 * (Fintype.card V : ℝ) - 2 - (D.boundaryEdges.card : ℝ) := by
    exact_mod_cast hF_int
  rw [hE_real, hF_real]
  ring

private lemma bettiZero_pos (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    1 ≤ bettiZero D u p := by
  rw [bettiZero_def]
  obtain ⟨v₀⟩ := D.connected.nonempty
  have hneC : Nonempty (occupiedSubgraph D u p).ConnectedComponent :=
    ⟨(occupiedSubgraph D u p).connectedComponentMk v₀⟩
  have hsurj : Function.Surjective (occupiedSubgraph D u p).connectedComponentMk :=
    fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩
  have hfinC : Finite (occupiedSubgraph D u p).ConnectedComponent :=
    Finite.of_surjective _ hsurj
  exact Nat.card_pos

private lemma bettiZero_le_card (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    bettiZero D u p ≤ Fintype.card V := by
  rw [bettiZero_def]
  have hsurj : Function.Surjective (occupiedSubgraph D u p).connectedComponentMk :=
    fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩
  have hfinC : Finite (occupiedSubgraph D u p).ConnectedComponent :=
    Finite.of_surjective _ hsurj
  have hneV : Nonempty V := D.connected.nonempty
  have hposV : 0 < Nat.card V := Nat.card_pos
  have hle := Finite.card_le_of_surjective' hsurj (fun h ↦ absurd h hposV.ne')
  exact hle.trans_eq Nat.card_eq_fintype_card

private lemma norm_bettiZero_sub_one_le (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    ‖(bettiZero D u p : ℝ) - 1‖ ≤ (Fintype.card V : ℝ) := by
  have hpos : (1 : ℝ) ≤ (bettiZero D u p : ℝ) := by
    exact_mod_cast bettiZero_pos D u p
  have hle : (bettiZero D u p : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast bettiZero_le_card D u p
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

private lemma measurable_uncurry_bettiZero (D : TriangulatedDisk V) :
    Measurable (fun q : ℝ × (↥D.G.edgeFinset → ℝ) ↦
      (bettiZero D (extendThreshold D q.2) q.1 : ℝ)) := by
  let c (S : Finset (Sym2 V)) : ℝ :=
    (Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent : ℝ)
  have hmeasSet : ∀ S ∈ D.G.edgeFinset.powerset,
      MeasurableSet {q : ℝ × (↥D.G.edgeFinset → ℝ) |
        occupiedEdgeFinset D (extendThreshold D q.2) q.1 = S} := by
    intro S hS
    have hS_sub : S ⊆ D.G.edgeFinset := Finset.mem_powerset.mp hS
    have heq :
        {q : ℝ × (↥D.G.edgeFinset → ℝ) |
          occupiedEdgeFinset D (extendThreshold D q.2) q.1 = S} =
          ⋂ i : ↥D.G.edgeFinset,
            if i.1 ∈ S then {q : ℝ × (↥D.G.edgeFinset → ℝ) | q.2 i ≤ q.1}
            else {q : ℝ × (↥D.G.edgeFinset → ℝ) | q.1 < q.2 i} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hocc i
        by_cases hi : i.1 ∈ S
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]
          have hmem : i.1 ∈ occupiedEdgeFinset D (extendThreshold D q.2) q.1 := hocc ▸ hi
          rw [occupiedEdgeFinset_def, Finset.mem_filter,
            extendThreshold_of_mem q.2 i.2] at hmem
          exact hmem.2
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]
          by_contra! hle
          have hmem : i.1 ∈ occupiedEdgeFinset D (extendThreshold D q.2) q.1 := by
            rw [occupiedEdgeFinset_def, Finset.mem_filter, extendThreshold_of_mem q.2 i.2]
            exact ⟨i.2, hle⟩
          exact hi (hocc ▸ hmem)
      · intro hinter
        ext e
        by_cases heG : e ∈ D.G.edgeFinset
        · have hi := hinter ⟨e, heG⟩
          by_cases heS : e ∈ S
          · simp only [heS, ↓reduceIte, Set.mem_ofPred_eq] at hi
            rw [occupiedEdgeFinset_def, Finset.mem_filter, extendThreshold_of_mem q.2 heG]
            exact iff_of_true ⟨heG, hi⟩ heS
          · simp only [heS, ↓reduceIte, Set.mem_ofPred_eq] at hi
            rw [occupiedEdgeFinset_def, Finset.mem_filter, extendThreshold_of_mem q.2 heG]
            exact iff_of_false (fun h ↦ (not_le.mpr hi) h.2) heS
        · have hnotL : e ∉ occupiedEdgeFinset D (extendThreshold D q.2) q.1 :=
            fun h ↦ heG (occupiedEdgeFinset_subset D _ _ h)
          have hnotR : e ∉ S := fun h ↦ heG (hS_sub h)
          exact iff_of_false hnotL hnotR
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    · exact measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)
  have hrepr :
      (fun q : ℝ × (↥D.G.edgeFinset → ℝ) ↦
        (bettiZero D (extendThreshold D q.2) q.1 : ℝ)) =
      fun q ↦ ∑ S ∈ D.G.edgeFinset.powerset,
        {q' : ℝ × (↥D.G.edgeFinset → ℝ) |
          occupiedEdgeFinset D (extendThreshold D q'.2) q'.1 = S}.indicator
            (fun _ ↦ c S) q := by
    ext q
    let S₀ := occupiedEdgeFinset D (extendThreshold D q.2) q.1
    have hS₀ : S₀ ∈ D.G.edgeFinset.powerset :=
      Finset.mem_powerset.mpr (occupiedEdgeFinset_subset D _ _)
    symm
    rw [Finset.sum_eq_single S₀]
    · simp [S₀, c, bettiZero_def, occupiedSubgraph_def]
    · intro S _ hne
      rw [Set.indicator_of_notMem]
      intro h
      exact hne (Set.mem_ofPred_eq.mp h).symm
    · intro hnot
      exact False.elim (hnot hS₀)
  rw [hrepr]
  exact Finset.measurable_sum D.G.edgeFinset.powerset fun S hS ↦
    measurable_const.indicator (hmeasSet S hS)

private lemma integrable_bettiZero (D : TriangulatedDisk V) (p : ℝ) :
    Integrable
      (fun ω : ↥D.G.edgeFinset → ℝ ↦ (bettiZero D (extendThreshold D ω) p : ℝ))
      (uniformEdgeMeasure D) := by
  have hmeas : Measurable
      (fun ω : ↥D.G.edgeFinset → ℝ ↦ (bettiZero D (extendThreshold D ω) p : ℝ)) := by
    have hcomp :
        (fun ω : ↥D.G.edgeFinset → ℝ ↦ (bettiZero D (extendThreshold D ω) p : ℝ)) =
          (fun q : ℝ × (↥D.G.edgeFinset → ℝ) ↦
            (bettiZero D (extendThreshold D q.2) q.1 : ℝ)) ∘ Prod.mk p := by
      ext ω
      dsimp only [Function.comp_apply]
    rw [hcomp]
    exact (measurable_uncurry_bettiZero D).comp measurable_prodMk_left
  refine Integrable.mono' (integrable_const (Fintype.card V : ℝ)) hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  have hle : (bettiZero D (extendThreshold D ω) p : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast bettiZero_le_card D (extendThreshold D ω) p
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- Integrability of the excess component count $\beta_0(p) - 1$ under i.i.d.
$\mathrm{Uniform}[0, 1]$ edge thresholds. -/
theorem integrable_bettiZero_sub_one (D : TriangulatedDisk V) (p : ℝ) :
    Integrable
      (fun ω : ↥D.G.edgeFinset → ℝ ↦ (bettiZero D (extendThreshold D ω) p : ℝ) - 1)
      (uniformEdgeMeasure D) :=
  (integrable_bettiZero D p).sub (integrable_const (1 : ℝ))

/-- **Bidirectional MST–component identity in expectation**:
$$\mathbb{E}[w_{\mathrm{MST}}] = \int_0^1 (\mathbb{E}[\beta_0(p)] - 1)\,dp.$$ -/
theorem expected_mstWeight_eq_integral_expected_bettiZero (D : TriangulatedDisk V) :
    ∫ ω, mstWeight D (extendThreshold D ω) ∂(uniformEdgeMeasure D) =
      ∫ p in (0 : ℝ)..1,
        ((∫ ω, (bettiZero D (extendThreshold D ω) p : ℝ) ∂(uniformEdgeMeasure D)) - 1) := by
  have hfin_uIoc : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le zero_le_one, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let f : ℝ → (↥D.G.edgeFinset → ℝ) → ℝ :=
    fun p ω ↦ (bettiZero D (extendThreshold D ω) p : ℝ) - 1
  have hint_prod : Integrable (Function.uncurry f)
      ((volume.restrict (Ι (0 : ℝ) 1)).prod (uniformEdgeMeasure D)) := by
    refine Integrable.mono' (integrable_const (Fintype.card V : ℝ)) ?_ ?_
    · exact ((measurable_uncurry_bettiZero D).sub measurable_const).aestronglyMeasurable
    · filter_upwards with q
      exact norm_bettiZero_sub_one_le D (extendThreshold D q.2) q.1
  have hae : (fun ω : ↥D.G.edgeFinset → ℝ ↦ mstWeight D (extendThreshold D ω))
      =ᵐ[uniformEdgeMeasure D]
      fun ω ↦ ∫ p in (0 : ℝ)..1, f p ω := by
    filter_upwards [ae_extendThreshold_mem_Icc D] with ω hω
    exact mstWeight_eq_integral_bettiZero_sub_one D hω
  rw [integral_congr_ae hae, ← MeasureTheory.intervalIntegral_integral_swap hint_prod]
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  change (∫ ω, ((bettiZero D (extendThreshold D ω) p : ℝ) - 1) ∂(uniformEdgeMeasure D)) =
    (∫ ω, (bettiZero D (extendThreshold D ω) p : ℝ) ∂(uniformEdgeMeasure D)) - 1
  rw [integral_sub (integrable_bettiZero D p) (integrable_const (1 : ℝ)),
    integral_const, probReal_univ, one_smul]

end UniformExpectation

section HyperbolicDiskBoundaryLimit

/-- Expected total persistent $H_1$ per vertex on the $\{3, q\}$ hyperbolic disk of ring depth
$N$. -/
noncomputable def expectedH1PerVertex (q N : ℕ) (hq : 7 ≤ q) (hN : 1 ≤ N) : ℝ :=
  let D := hyperbolicDisk q N hq hN
  (∫ ω, (∫ p in (0 : ℝ)..1, (bettiOne D (extendThreshold D ω) p : ℝ))
    ∂(uniformEdgeMeasure D)) / (Fintype.card (HyperbolicDiskVertex q N) : ℝ)

theorem expectedH1PerVertex_def (q N : ℕ) (hq : 7 ≤ q) (hN : 1 ≤ N) :
    expectedH1PerVertex q N hq hN =
      (∫ ω, (∫ p in (0 : ℝ)..1,
          (bettiOne (hyperbolicDisk q N hq hN)
            (extendThreshold (hyperbolicDisk q N hq hN) ω) p : ℝ))
        ∂(uniformEdgeMeasure (hyperbolicDisk q N hq hN))) /
        (Fintype.card (HyperbolicDiskVertex q N) : ℝ) := by
  unfold expectedH1PerVertex; rfl

/-- Expected minimum-spanning-tree weight per vertex on the $\{3, q\}$ hyperbolic disk of ring
depth $N$. -/
noncomputable def expectedMSTPerVertex (q N : ℕ) (hq : 7 ≤ q) (hN : 1 ≤ N) : ℝ :=
  let D := hyperbolicDisk q N hq hN
  (∫ ω, mstWeight D (extendThreshold D ω) ∂(uniformEdgeMeasure D)) /
    (Fintype.card (HyperbolicDiskVertex q N) : ℝ)

theorem expectedMSTPerVertex_def (q N : ℕ) (hq : 7 ≤ q) (hN : 1 ≤ N) :
    expectedMSTPerVertex q N hq hN =
      (∫ ω, mstWeight (hyperbolicDisk q N hq hN)
          (extendThreshold (hyperbolicDisk q N hq hN) ω)
        ∂(uniformEdgeMeasure (hyperbolicDisk q N hq hN))) /
        (Fintype.card (HyperbolicDiskVertex q N) : ℝ) := by
  unfold expectedMSTPerVertex; rfl

/-- Exact per-vertex reduction on the $\{3, q\}$ hyperbolic disk of ring depth $N$
(`\label{sec:boundary}`, `\eqref{eq:reduced-identity}`):
$$\frac{\mathbb{E}\!\left[\int_0^1 \beta_1(p)\,dp\right]}{V_N} =
  \frac{\mathbb{E}[w_{\mathrm{MST}}]}{V_N} - \frac{r_N}{4 V_N}.$$ -/
theorem expectedH1PerVertex_eq (q N : ℕ) (hq : 7 ≤ q) (hN : 1 ≤ N) :
    expectedH1PerVertex q N hq hN =
      expectedMSTPerVertex q N hq hN -
        (ringCount q N : ℝ) / (4 * (diskVertexCount q N : ℝ)) := by
  unfold expectedH1PerVertex expectedMSTPerVertex
  dsimp only
  rw [expected_integral_bettiOne_eq (hyperbolicDisk q N hq hN),
    sub_div, card_hyperbolicDiskVertex]
  have hb : (hyperbolicDisk q N hq hN).boundaryEdges.card = ringCount q N := by
    change (hyperbolicDiskBoundary hq hN).card = ringCount q N
    exact card_hyperbolicDiskBoundary hq hN
  rw [hb]
  ring

/-- Asymptotic boundary contribution (`\label{sec:boundary}`, `\eqref{eq:h1-derived}`):
as the ring depth $N \to \infty$, the boundary correction $-b_N / (4 V_N)$ on the $\{3, q\}$
hyperbolic disk converges to $-\frac{1}{4} + \frac{1}{4 \lambda(q)}$. -/
theorem tendsto_hyperbolicBoundaryTerm {q : ℕ} (hq : 7 ≤ q) :
    Tendsto
      (fun N : ℕ ↦
        if hN : 1 ≤ N then
          -((hyperbolicDisk q N hq hN).boundaryEdges.card : ℝ) /
            (4 * (Fintype.card (HyperbolicDiskVertex q N) : ℝ))
        else 0)
      atTop (𝓝 (-1 / 4 + 1 / (4 * growthRate q))) := by
  have hlim :
      Tendsto (fun N : ℕ ↦ -(1 / 4 : ℝ) * ((ringCount q N : ℝ) / (diskVertexCount q N : ℝ)))
        atTop (𝓝 (-(1 / 4 : ℝ) * (1 - 1 / growthRate q))) :=
    (tendsto_boundary_fraction hq).const_mul (-(1 / 4 : ℝ))
  have hconst : -(1 / 4 : ℝ) * (1 - 1 / growthRate q) = -1 / 4 + 1 / (4 * growthRate q) := by
    ring
  rw [hconst] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [dite_eq_left hN, card_hyperbolicDiskVertex]
  have hb : (hyperbolicDisk q N hq hN).boundaryEdges.card = ringCount q N := by
    change (hyperbolicDiskBoundary hq hN).card = ringCount q N
    exact card_hyperbolicDiskBoundary hq hN
  rw [hb]
  ring

/-- Ring-weighted combination of $e$-type and $v$-type bulk MST weights equals `muDerived q`. -/
theorem ringWeighted_muDerived_eq {q : ℕ} (hq : growthRate q ≠ 0) :
    (1 - 1 / growthRate q) * muWheel (1 / growthRate q) +
      (1 / growthRate q) * (muWheel (1 / growthRate q) - bridgeCorrectionB1) = muDerived q := by
  rw [muDerived_apply]; refine mul_right_cancel₀ hq ?_
  linear_combination -bridgeCorrectionB1 * one_div_mul_cancel hq +
    div_mul_cancel₀ bridgeCorrectionB1 hq

end HyperbolicDiskBoundaryLimit

section JointWitness

/-- Non-degenerate edge threshold assignment on `hyperbolicDisk 7 1`: `1 / 4` on ring-1 rim edges
and `3 / 4` on central spoke edges. -/
@[expose] noncomputable def ring1TestThresholds : Sym2 (HyperbolicDiskVertex 7 1) → ℝ :=
  Sym2.lift ⟨fun u v ↦ match u, v with | .inr _, .inr _ => 1 / 4 | _, _ => 3 / 4,
    by rintro (_ | _) (_ | _) <;> rfl⟩

@[simp] theorem ring1TestThresholds_mk (u v : HyperbolicDiskVertex 7 1) :
    ring1TestThresholds s(u, v) =
      match u, v with | .inr _, .inr _ => 1 / 4 | _, _ => 3 / 4 := rfl

private abbrev E71 := Sym2 (HyperbolicDiskVertex 7 1)
private abbrev disk71 := hyperbolicDisk 7 1 (by decide) (by decide)
private abbrev vR (n : ℕ) (hn : n < ringCount 7 1 := by rw [ringCount_one]; omega) :
    HyperbolicDiskVertex 7 1 := .inr ⟨⟨0, by decide⟩, ⟨n, hn⟩⟩
private lemma vR_val_eq {a b : ℕ} {ha : a < ringCount 7 1} {hb : b < ringCount 7 1}
    (h : vR a ha = vR b hb) : a = b :=
  congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
private lemma vR_step_mem_bdry {i : ℕ} (hi : i + 1 < ringCount 7 1) :
    s(vR i (Nat.lt_of_succ_lt hi), vR (i + 1) hi) ∈ disk71.boundaryEdges := by
  refine Finset.mem_image.mpr ⟨⟨i, Nat.lt_of_succ_lt hi⟩, Finset.mem_univ _, ?_⟩
  congr 3; exact Fin.ext (Nat.mod_eq_of_lt hi)
private lemma vR_reachable {S : Finset E71}
    (hstep : ∀ i (hi : i + 1 < ringCount 7 1),
      s(vR i (Nat.lt_of_succ_lt hi), vR (i + 1) hi) ∈ S) :
    ∀ n (hn : n < ringCount 7 1),
      (SimpleGraph.fromEdgeSet (S : Set _)).Reachable (vR 0) (vR n hn)
  | 0, _ => .refl _
  | m + 1, hm => (vR_reachable hstep m (by omega)).trans <| SimpleGraph.Adj.reachable <|
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨hstep m hm, fun h ↦ absurd (vR_val_eq h) (by omega)⟩
private lemma ring1TestThresholds_bounds (e : E71) :
    1 / 4 ≤ ring1TestThresholds e ∧ ring1TestThresholds e ≤ 3 / 4 :=
  Sym2.ind (fun x y ↦ by rcases x with ⟨⟩ | _ <;> rcases y with ⟨⟩ | _ <;> simp <;> norm_num) e
private lemma disk71_counts : Fintype.card (HyperbolicDiskVertex 7 1) = 8 ∧
    disk71.boundaryEdges.card = 7 ∧ disk71.G.edgeFinset.card = 14 ∧ disk71.faces.card = 7 := by
  have hV : Fintype.card (HyperbolicDiskVertex 7 1) = 8 := by simp [ringCount_one]
  have hb : disk71.boundaryEdges.card = 7 :=
    (card_hyperbolicDiskBoundary (by decide) (by decide)).trans (ringCount_one 7)
  have := disk71.edge_count_eq; have := disk71.face_count_eq; refine ⟨hV, hb, ?_, ?_⟩ <;> omega
private lemma disk71_edge_bdry {e : E71} (he : e ∈ disk71.boundaryEdges) :
    ring1TestThresholds e = 1 / 4 := by rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; simp
private lemma disk71_edge_int {e : E71} (he : e ∈ disk71.G.edgeFinset)
    (hnb : e ∉ disk71.boundaryEdges) : ring1TestThresholds e = 3 / 4 := by
  induction e using Sym2.ind with | _ x y =>
  have hadj : (hyperbolicDiskGraph (N := 1) (by decide : 7 ≤ 7)).Adj x y :=
    SimpleGraph.mem_edgeFinset.mp he
  rcases x with ⟨⟩ | ⟨k₁, i₁⟩; · (rcases y with ⟨⟩ | _ <;> [exact absurd rfl hadj.ne; rfl])
  rcases y with ⟨⟩ | ⟨k₂, i₂⟩; · rfl
  obtain ⟨rfl, rfl⟩ : k₁ = ⟨0, by decide⟩ ∧ k₂ = ⟨0, by decide⟩ :=
    ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hadj
  simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at hadj
  exfalso; apply hnb; rcases hadj with h | h
  · exact Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _,
      by rw [show cyclicNext _ i₁ = i₂ from Fin.ext h]⟩
  · exact Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _,
      by rw [show cyclicNext _ i₂ = i₁ from Fin.ext h, Sym2.eq_swap]⟩
private lemma disk71_triangleThreshold_eq {t : Finset (HyperbolicDiskVertex 7 1)}
    (ht : t ∈ disk71.faces) : triangleThreshold disk71 ring1TestThresholds t = 3 / 4 := by
  have ht' := ht; have : IsEmpty (Fin (1 - 1)) := ⟨fun k ↦ absurd k.2 (by omega)⟩
  change t ∈ hyperbolicDiskFaces (N := 1) (by decide) (by decide) at ht
  rw [hyperbolicDiskFaces_def, Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty,
    centralDiskFaces_def] at ht
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  refine le_antisymm ((triangleThreshold_le_iff ht' _).mpr fun e _ ↦
    (ring1TestThresholds_bounds e).2) ?_
  rw [triangleThreshold_of_nonempty (triangleEdges_nonempty ht')]
  refine (show (3 / 4 : ℝ) = ring1TestThresholds s(.inl (), .inr ⟨⟨0, by decide⟩, i⟩) by
    simp).trans_le (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (mem_triangleEdges_iff.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr (adj_center_ring0 (q := 7) (N := 1) (by decide) (by decide)
        i), fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩)))
private lemma disk71_mst : ∃ T, IsMinimumSpanningTree disk71 ring1TestThresholds T ∧
    mstWeight disk71 ring1TestThresholds = 9 / 4 := by
  let spoke : E71 := s(.inl (), vR 0); let eDrop : E71 := s(vR 6, vR 0)
  let T₀ : Finset E71 := insert spoke (disk71.boundaryEdges.erase eDrop)
  have heDrop : eDrop ∈ disk71.boundaryEdges := Finset.mem_image.mpr
    ⟨⟨6, by rw [ringCount_one]; decide⟩, Finset.mem_univ _,
      by congr 3; exact Fin.ext (by simp [cyclicNext_val, ringCount_one])⟩
  have hspoke_not : spoke ∉ disk71.boundaryEdges.erase eDrop := fun h ↦ by
    have h14 := disk71_edge_bdry (Finset.erase_subset _ _ h); simp [spoke] at h14; norm_num at h14
  have hT₀_sub : (T₀ : Set E71) ⊆ disk71.G.edgeSet := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact adj_center_ring0 (q := 7) (N := 1) (by decide) (by decide)
        ⟨0, by rw [ringCount_one]; decide⟩
    · exact SimpleGraph.mem_edgeFinset.mp <|
        disk71.boundary_subset_edges (Finset.erase_subset _ _ he)
  have hfrom : ∀ v, (SimpleGraph.fromEdgeSet (T₀ : Set E71)).Reachable (.inl ()) v := by
    rintro (⟨⟩ | ⟨k, i⟩); · exact .refl _
    obtain rfl : k = ⟨0, by decide⟩ := Fin.ext (by omega)
    refine (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨Finset.mem_insert_self _ _, by simp⟩)).trans (vR_reachable (fun j hj ↦
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ ?_, vR_step_mem_bdry hj⟩)) i.1 i.2)
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact absurd (vR_val_eq h2) (by omega)
    · have := vR_val_eq h1; have := vR_val_eq h2; omega
  have hT₀_tree : disk71.G.IsSpanningTree (T₀ : Set E71) := by
    refine SimpleGraph.isSpanningTree_iff.mpr ⟨hT₀_sub,
      SimpleGraph.isTree_iff_connected_and_card.mpr
        ⟨⟨fun x y ↦ (hfrom x).symm.trans (hfrom y)⟩, ?_⟩⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he hd ↦
        disk71.G.not_isDiag_of_mem_edgeSet (hT₀_sub he) (Sym2.mem_diagSet.mp hd)),
      Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hspoke_not,
      Finset.card_erase_of_mem heDrop, disk71_counts.2.1, Nat.card_eq_fintype_card, disk71_counts.1]
  have hT₀_wt : ∑ e ∈ T₀, ring1TestThresholds e = 9 / 4 := by
    rw [Finset.sum_insert hspoke_not, Finset.sum_congr rfl fun e he ↦ disk71_edge_bdry
        (Finset.erase_subset _ _ he), Finset.sum_const, Finset.card_erase_of_mem heDrop,
      disk71_counts.2.1]; simp [spoke]; norm_num
  have hT₀_min : IsMinimumSpanningTree disk71 ring1TestThresholds T₀ := ⟨hT₀_tree, fun T' hT' ↦ by
    obtain ⟨w⟩ := hT'.2.connected (.inl ()) (vR 0)
    cases w with | @cons _ b _ hadj _ =>
      have heb : s(.inl (), b) ∈ T' := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
      have hle := Finset.sum_le_sum (s := T'.erase s(.inl (), b)) fun e _ ↦
        (ring1TestThresholds_bounds e).1
      rw [Finset.sum_const, Finset.card_erase_of_mem heb, hT'.card_eq, disk71_counts.1] at hle
      rw [hT₀_wt, ← Finset.add_sum_erase T' ring1TestThresholds heb]
      simp only [ring1TestThresholds_mk, nsmul_eq_mul] at hle ⊢; norm_num at hle; linarith⟩
  exact ⟨T₀, hT₀_min, (mstWeight_eq_of_isMinimumSpanningTree hT₀_min).symm.trans hT₀_wt⟩
private lemma disk71_bettiOne_half : bettiOne disk71 ring1TestThresholds (1 / 2) = 1 := by
  let H := occupiedSubgraph disk71 ring1TestThresholds (1 / 2)
  have hocc : occupiedEdgeFinset disk71 ring1TestThresholds (1 / 2) = disk71.boundaryEdges := by
    ext e; rw [occupiedEdgeFinset_def, Finset.mem_filter]
    exact ⟨fun ⟨he, hle⟩ ↦ by by_contra hnb; linarith [disk71_edge_int he hnb],
      fun hbd ↦ ⟨disk71.boundary_subset_edges hbd, by linarith [disk71_edge_bdry hbd]⟩⟩
  have hadj : ∀ {x y}, H.Adj x y → (match x with | .inl _ => false | .inr _ => true) =
      (match y with | .inl _ => false | .inr _ => true) := fun {x y} hxy ↦ by
    dsimp only [H] at hxy; rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
      hocc] at hxy
    have h14 := disk71_edge_bdry hxy.1
    rcases x with ⟨⟩ | _ <;> rcases y with ⟨⟩ | _ <;>
      simp only [ring1TestThresholds_mk] at h14 <;> first | (exfalso; linarith) | rfl
  have hequiv : H.ConnectedComponent ≃ Bool :=
    { toFun := Quot.lift (fun | .inl _ => false | .inr _ => true) fun _ _ hxy ↦ by
        obtain ⟨w⟩ := hxy; induction w with
        | nil => rfl | @cons _ _ _ h _ ih => exact (hadj h).trans ih
      invFun := fun b ↦ H.connectedComponentMk (if b then vR 0 else .inl ())
      left_inv := fun c ↦ c.ind (by
        rintro (⟨⟩ | ⟨k, i⟩); · rfl
        obtain rfl : k = ⟨0, by decide⟩ := Fin.ext (by omega)
        exact SimpleGraph.ConnectedComponent.eq.mpr
          (vR_reachable (fun _ hj ↦ hocc ▸ vR_step_mem_bdry hj) i.1 i.2))
      right_inv := fun b ↦ by cases b <;> rfl }
  have hF : occupiedFaceCount disk71 ring1TestThresholds (1 / 2) = 0 := by
    rw [occupiedFaceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t ht _ ↦ by linarith [disk71_triangleThreshold_eq ht]
  have heuler := euler_betti_relation disk71 ring1TestThresholds (1 / 2)
  rw [bettiZero_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_bool,
    occupiedEdgeCount_def, hocc, disk71_counts.1, disk71_counts.2.1, hF] at heuler; omega

/-- Joint witness on `hyperbolicDisk 7 1`: rim weight $1/4$ and spoke weight $3/4$ give
thresholds in $[0, 1]$, MST weight $9/4$, $\beta_1(1/2) = 1$, and $\int_0^1 \beta_1 = 1/2$. -/
theorem hyperbolicDisk_ring1_persistence_witness :
    let D := hyperbolicDisk 7 1 (by decide) (by decide)
    (∀ e ∈ D.G.edgeFinset, ring1TestThresholds e ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ T, IsMinimumSpanningTree D ring1TestThresholds T ∧
        mstWeight D ring1TestThresholds = 9 / 4) ∧
      bettiOne D ring1TestThresholds (1 / 2) = 1 ∧
      ∫ p in (0 : ℝ)..1, (bettiOne D ring1TestThresholds p : ℝ) = 1 / 2 := by
  have hu : ∀ e ∈ disk71.G.edgeFinset, ring1TestThresholds e ∈ Set.Icc (0 : ℝ) 1 := fun e _ ↦
    ⟨by linarith [ring1TestThresholds_bounds e], by linarith [ring1TestThresholds_bounds e]⟩
  refine ⟨hu, disk71_mst, disk71_bettiOne_half, ?_⟩
  rw [integral_bettiOne_eq disk71 hu, disk71_mst.choose_spec.2,
    ← Finset.sum_sdiff disk71.boundary_subset_edges, Finset.sum_congr rfl fun e he ↦
      disk71_edge_int (Finset.sdiff_subset he) (Finset.mem_sdiff.mp he).2,
    Finset.sum_congr rfl fun e he ↦ disk71_edge_bdry he, Finset.sum_congr rfl fun t ht ↦
      disk71_triangleThreshold_eq ht, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset disk71.boundary_subset_edges, disk71_counts.2.2.1,
    disk71_counts.2.1, disk71_counts.2.2.2]; norm_num

end JointWitness

end Papers.arxiv_2609_30347
