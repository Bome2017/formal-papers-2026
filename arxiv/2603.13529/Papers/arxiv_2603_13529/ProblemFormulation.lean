module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunal Garg and Xi Yu, "Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism", arXiv:2603.13529v1 (submitted 2026-03-13, updated 2026-03-17),
https://arxiv.org/abs/2603.13529. Original paper copyright (c) 2026 Kunal Garg and Xi Yu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2603_13529.DynamicsAndCosts

/-!
# Topology Reconfiguration and Problem 1 Feasibility

This module formalizes the topology reconfiguration graph and Problem 1
(`\label{prob: main problem}`) from Section 3 ("Problem formulation") of Kunal Garg and Xi Yu,
*"Hybrid topology control: a dynamic leader-based distributed edge-addition and deletion mechanism"*
(`IROS_main.tex`, lines 361–375, `\label{sec: Problem}`):

1. **Reconfigured graph `reconfigGraph`**:
   - `(G \ E_d) ∪ E_f` formalized on `SimpleGraph V` as `(G.deleteEdges E_d) ⊔ fromEdgeSet E_f`,
     with adjacency and edge-set characterizations.
2. **Problem 1 feasibility predicates `IsProblem1FeasibleAt` and `IsProblem1Feasible`**:
   - Instantaneous (`IsProblem1FeasibleAt`) and global-in-time (`IsProblem1Feasible` for $t \ge 0$
     with `Antitone C`) feasibility conditions requiring $E_d \subseteq E(G)$, $E_f \cap E(G) =
     \emptyset$, loop-freeness of $E_f$, connectivity of $G'$, total edge maintenance cost
     $\le C(t)$, and diameter $D(G') \le \tau_D$, together with projection lemmas and
     zero-modification feasibility (`isProblem1FeasibleAt_empty`, `isProblem1Feasible_empty`).
3. **Concrete non-degenerate geometric witnesses**:
   - `Papers.arxiv_2603_13529.cycleGraph_four_square_witness` and
     `Papers.arxiv_2603_13529.problem1_square_reconfig_witness`: a $4$-vertex unit-square
     network on `Fin 4` in $\mathbb{R}^3$ realizing `cycleGraph 4` at $R = 1$, $\rho_m = 1/2$,
     $c_{\max} = 1$, $\tau_D = 2$, demonstrating infeasible diagonal edges in `⊤` and Problem 1
     feasibility after deleting `E_d = {s(0, 2), s(1, 3)}`.

## Main declarations

- **Reconfiguration & Problem 1**:
  - `Papers.arxiv_2603_13529.reconfigGraph`, `Papers.arxiv_2603_13529.reconfigGraph_def`,
    `Papers.arxiv_2603_13529.reconfigGraph_adj`,
    `Papers.arxiv_2603_13529.reconfigGraph_empty_empty`,
    `Papers.arxiv_2603_13529.edgeSet_reconfigGraph`,
    `Papers.arxiv_2603_13529.edgeSet_reconfigGraph_of_disjoint`
  - `Papers.arxiv_2603_13529.IsProblem1FeasibleAt`,
    `Papers.arxiv_2603_13529.isProblem1FeasibleAt_def`,
    `Papers.arxiv_2603_13529.isProblem1FeasibleAt_iff`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.subset_edgeSet`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.disjoint_edgeSet`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.disjoint_diagSet`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.connected`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.cost_le`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.ediam_le`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.diam_le`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.ediam_le_toNat`,
    `Papers.arxiv_2603_13529.IsProblem1FeasibleAt.reconfig_le_commGraph`,
    `Papers.arxiv_2603_13529.isProblem1FeasibleAt_empty`
  - `Papers.arxiv_2603_13529.IsProblem1Feasible`,
    `Papers.arxiv_2603_13529.isProblem1Feasible_def`,
    `Papers.arxiv_2603_13529.isProblem1Feasible_iff`,
    `Papers.arxiv_2603_13529.IsProblem1Feasible.antitone_budget`,
    `Papers.arxiv_2603_13529.IsProblem1Feasible.base_connected`,
    `Papers.arxiv_2603_13529.IsProblem1Feasible.feasibleAt`,
    `Papers.arxiv_2603_13529.isProblem1Feasible_empty`
- **Concrete witnesses**:
  - `Papers.arxiv_2603_13529.cycleGraph_four_square_witness`,
    `Papers.arxiv_2603_13529.problem1_square_reconfig_witness`

## Source correspondence

Corresponds to `IROS_main.tex`, Section 3
(`\label{prob: main problem}`, lines 361–375):
- Lines 361–371 (`\label{prob: main problem}`):
  `reconfigGraph`, `IsProblem1FeasibleAt`, `IsProblem1Feasible`, `isProblem1FeasibleAt_empty`,
  `isProblem1Feasible_empty`, `cycleGraph_four_square_witness`, `problem1_square_reconfig_witness`.

## Formalization notes

Note that in Problem 1 (line 362), $\mathcal{E}_f$ must avoid self-loops
(`Disjoint E_f Sym2.diagSet`) in addition to $\mathcal{E}_f \cap \mathcal{E}(t) = \emptyset$, and
connectivity of $\mathcal{G}'(t)$ (commented out in line 366 of the LaTeX, but implied by
$D(\mathcal{G}'(t)) \le \tau_D < \infty$ and $c_T(\mathcal{G}'(t)) < \infty$) is stated explicitly
in `IsProblem1FeasibleAt` (see also `Papers/arxiv_2603_13529/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2603_13529

open SimpleGraph
open scoped ENNReal

/-! ### 1. Topology Reconfiguration and Problem 1 -/

section ProblemOne

/-- Reconfigured graph $(G \setminus E_d) \cup E_f$ formed by deleting edge set `E_d` and adding
edge set `E_f`. -/
def reconfigGraph {V : Type*} (G : SimpleGraph V) (E_d E_f : Set (Sym2 V)) : SimpleGraph V :=
  (G.deleteEdges E_d) ⊔ SimpleGraph.fromEdgeSet E_f

/-- Definitional unfolding of `reconfigGraph`. -/
theorem reconfigGraph_def {V : Type*} (G : SimpleGraph V) (E_d E_f : Set (Sym2 V)) :
    reconfigGraph G E_d E_f = (G.deleteEdges E_d) ⊔ SimpleGraph.fromEdgeSet E_f :=
  rfl

@[simp, grind =]
theorem reconfigGraph_adj {V : Type*} (G : SimpleGraph V) (E_d E_f : Set (Sym2 V)) (u v : V) :
    (reconfigGraph G E_d E_f).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ∉ E_d) ∨ (s(u, v) ∈ E_f ∧ u ≠ v) := by
  simp [reconfigGraph_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]

@[simp, grind =]
theorem reconfigGraph_empty_empty {V : Type*} (G : SimpleGraph V) :
    reconfigGraph G ∅ ∅ = G := by
  ext u v
  simp

/-- Edge set of `reconfigGraph G E_d E_f` equals `(G.edgeSet \ E_d) ∪ (E_f \ Sym2.diagSet)`. -/
theorem edgeSet_reconfigGraph {V : Type*} (G : SimpleGraph V) (E_d E_f : Set (Sym2 V)) :
    (reconfigGraph G E_d E_f).edgeSet = (G.edgeSet \ E_d) ∪ (E_f \ Sym2.diagSet) := by
  rw [reconfigGraph_def, edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet]

/-- When `E_f` contains no diagonal loops, the edge set of `reconfigGraph G E_d E_f` is
`(G.edgeSet \ E_d) ∪ E_f`. -/
theorem edgeSet_reconfigGraph_of_disjoint {V : Type*} (G : SimpleGraph V)
    (E_d : Set (Sym2 V)) {E_f : Set (Sym2 V)} (hdiag : Disjoint E_f Sym2.diagSet) :
    (reconfigGraph G E_d E_f).edgeSet = (G.edgeSet \ E_d) ∪ E_f := by
  rw [edgeSet_reconfigGraph, hdiag.sdiff_eq_left]

/-- Instantaneous feasibility predicate for Problem 1 (`\label{prob: main problem}`): deleting
`E_d ⊆ G.edgeSet` and adding `E_f` disjoint from `G.edgeSet` and `Sym2.diagSet` yields a connected
graph `G' = reconfigGraph G E_d E_f` whose total pairwise edge maintenance cost is at most `C` and
whose extended diameter satisfies `G'.ediam ≤ τD`. -/
def IsProblem1FeasibleAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax C : ℝ) (τD : ℕ∞)
    (E_d E_f : Set (Sym2 V)) : Prop :=
  E_d ⊆ G.edgeSet ∧
    Disjoint E_f G.edgeSet ∧
    Disjoint E_f Sym2.diagSet ∧
    let G' := reconfigGraph G E_d E_f
    G'.Connected ∧
      (let _ := Classical.decRel G'.Adj
      ∑ i : V, ∑ j : V, edgeCost G' p R ρₘ cMax i j ≤ ENNReal.ofReal C) ∧
      G'.ediam ≤ τD

/-- Definitional unfolding of `IsProblem1FeasibleAt`. -/
theorem isProblem1FeasibleAt_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax C : ℝ) (τD : ℕ∞)
    (E_d E_f : Set (Sym2 V)) :
    IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f =
      (E_d ⊆ G.edgeSet ∧
        Disjoint E_f G.edgeSet ∧
        Disjoint E_f Sym2.diagSet ∧
        (reconfigGraph G E_d E_f).Connected ∧
        (let _ := Classical.decRel (reconfigGraph G E_d E_f).Adj
        ∑ i : V, ∑ j : V,
          edgeCost (reconfigGraph G E_d E_f) p R ρₘ cMax i j ≤ ENNReal.ofReal C) ∧
        (reconfigGraph G E_d E_f).ediam ≤ τD) :=
  rfl

@[simp, grind =]
theorem isProblem1FeasibleAt_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax C : ℝ) (τD : ℕ∞)
    (E_d E_f : Set (Sym2 V)) :
    IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f ↔
      E_d ⊆ G.edgeSet ∧
        Disjoint E_f G.edgeSet ∧
        Disjoint E_f Sym2.diagSet ∧
        (reconfigGraph G E_d E_f).Connected ∧
        (let _ := Classical.decRel (reconfigGraph G E_d E_f).Adj
        ∑ i : V, ∑ j : V,
          edgeCost (reconfigGraph G E_d E_f) p R ρₘ cMax i j ≤ ENNReal.ofReal C) ∧
        (reconfigGraph G E_d E_f).ediam ≤ τD :=
  Iff.rfl

/-- Any feasible edge-deletion set satisfies `E_d ⊆ G.edgeSet`. -/
theorem IsProblem1FeasibleAt.subset_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) : E_d ⊆ G.edgeSet :=
  h.1

/-- Any feasible edge-addition set satisfies `Disjoint E_f G.edgeSet`. -/
theorem IsProblem1FeasibleAt.disjoint_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) : Disjoint E_f G.edgeSet :=
  h.2.1

/-- Any feasible edge-addition set avoids self-loops (`Disjoint E_f Sym2.diagSet`). -/
theorem IsProblem1FeasibleAt.disjoint_diagSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) : Disjoint E_f Sym2.diagSet :=
  h.2.2.1

/-- Feasibility implies that the reconfigured graph `reconfigGraph G E_d E_f` is connected. -/
theorem IsProblem1FeasibleAt.connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) :
    (reconfigGraph G E_d E_f).Connected :=
  h.2.2.2.1

/-- Feasibility implies the total edge maintenance cost bound on `reconfigGraph G E_d E_f`,
for any `DecidableRel` instance on the reconfigured graph. -/
theorem IsProblem1FeasibleAt.cost_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f)
    [DecidableRel (reconfigGraph G E_d E_f).Adj] :
    ∑ i : V, ∑ j : V, edgeCost (reconfigGraph G E_d E_f) p R ρₘ cMax i j ≤ ENNReal.ofReal C := by
  convert h.2.2.2.2.1 using 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact edgeCost_congr_decidable _ _ _ p R ρₘ cMax i j

/-- Feasibility implies the extended-diameter bound `(reconfigGraph G E_d E_f).ediam ≤ τD`. -/
theorem IsProblem1FeasibleAt.ediam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) :
    (reconfigGraph G E_d E_f).ediam ≤ τD :=
  h.2.2.2.2.2

/-- Feasibility implies that the natural-number diameter `(reconfigGraph G E_d E_f).diam` casted
to `ℕ∞` is at most `τD`. -/
theorem IsProblem1FeasibleAt.diam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) :
    ((reconfigGraph G E_d E_f).diam : ℕ∞) ≤ τD := by
  have hne_empty : Nonempty V := h.connected.nonempty
  have hed : (reconfigGraph G E_d E_f).ediam ≠ ⊤ :=
    (reconfigGraph G E_d E_f).connected_iff_ediam_ne_top.mp h.connected
  rw [(reconfigGraph G E_d E_f).natCast_diam_eq_ediam_iff.mpr hed]
  exact h.ediam_le

/-- Under `τD ≠ ⊤`, feasibility implies the `ℕ`-valued diameter bound
`(reconfigGraph G E_d E_f).diam ≤ τD.toNat`. -/
theorem IsProblem1FeasibleAt.ediam_le_toNat {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) (hτ : τD ≠ ⊤) :
    (reconfigGraph G E_d E_f).diam ≤ τD.toNat :=
  ENat.toNat_le_toNat h.ediam_le hτ

/-- Under $\rho_m R \le R$, feasibility guarantees that every edge of the reconfigured graph
`reconfigGraph G E_d E_f` lies within communication range `commGraph p R`. -/
theorem IsProblem1FeasibleAt.reconfig_le_commGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞} {E_d E_f : Set (Sym2 V)}
    (h : IsProblem1FeasibleAt G p R ρₘ cMax C τD E_d E_f) (hρR : ρₘ * R ≤ R) :
    reconfigGraph G E_d E_f ≤ commGraph p R := by
  classical
  have hlt : ∑ i : V, ∑ j : V, edgeCost (reconfigGraph G E_d E_f) p R ρₘ cMax i j < ⊤ :=
    (h.cost_le).trans_lt ENNReal.ofReal_lt_top
  rw [ENNReal.sum_lt_top] at hlt
  rw [le_commGraph_iff]
  intro i j hij
  have hij_lt : edgeCost (reconfigGraph G E_d E_f) p R ρₘ cMax i j < ⊤ := by
    have hi_lt := hlt i (Finset.mem_univ i)
    rw [ENNReal.sum_lt_top] at hi_lt
    exact hi_lt j (Finset.mem_univ j)
  exact (edgeCost_lt_top_iff (reconfigGraph G E_d E_f) p cMax hρR i j).mp hij_lt hij

/-- When the initial graph `G` is already connected, satisfies the cost budget `≤ ENNReal.ofReal C`,
and satisfies `G.ediam ≤ τD`, taking `E_d = ∅` and `E_f = ∅` is Problem 1 feasible. -/
theorem isProblem1FeasibleAt_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p : V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax C : ℝ} {τD : ℕ∞}
    (hconn : G.Connected)
    (hcost : ∑ i : V, ∑ j : V, edgeCost G p R ρₘ cMax i j ≤ ENNReal.ofReal C)
    (hdiam : G.ediam ≤ τD) :
    IsProblem1FeasibleAt G p R ρₘ cMax C τD ∅ ∅ := by
  refine ⟨Set.empty_subset _, disjoint_bot_left, disjoint_bot_left, ?_, ?_, ?_⟩
  · simpa using hconn
  · simp only [reconfigGraph_empty_empty]
    convert hcost
  · simpa using hdiam

/-- Global-in-time ($t \ge 0$) feasibility predicate for Problem 1 (`\label{prob: main problem}`):
given a time-varying base graph `G t`, agent positions `p t`, communication parameters
`(R, ρₘ, cMax)`, a monotonically decreasing cost budget `C : ℝ → ℝ` (`Antitone C`), and a
diameter threshold `τD : ℕ∞`, the time-indexed deletion/addition policy `(E_d t, E_f t)` keeps
`G t` connected and satisfies `IsProblem1FeasibleAt (G t) (p t) R ρₘ cMax (C t) τD (E_d t) (E_f t)`
for all $t \ge 0$. -/
def IsProblem1Feasible {V : Type*} [Fintype V] (G : ℝ → SimpleGraph V)
    (p : ℝ → V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (C : ℝ → ℝ) (τD : ℕ∞)
    (E_d E_f : ℝ → Set (Sym2 V)) : Prop :=
  Antitone C ∧
    ∀ t ≥ 0, (G t).Connected ∧
      IsProblem1FeasibleAt (G t) (p t) R ρₘ cMax (C t) τD (E_d t) (E_f t)

/-- Definitional unfolding of `IsProblem1Feasible`. -/
theorem isProblem1Feasible_def {V : Type*} [Fintype V] (G : ℝ → SimpleGraph V)
    (p : ℝ → V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (C : ℝ → ℝ) (τD : ℕ∞)
    (E_d E_f : ℝ → Set (Sym2 V)) :
    IsProblem1Feasible G p R ρₘ cMax C τD E_d E_f =
      (Antitone C ∧
        ∀ t ≥ 0, (G t).Connected ∧
          IsProblem1FeasibleAt (G t) (p t) R ρₘ cMax (C t) τD (E_d t) (E_f t)) :=
  rfl

@[simp, grind =]
theorem isProblem1Feasible_iff {V : Type*} [Fintype V] (G : ℝ → SimpleGraph V)
    (p : ℝ → V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ) (C : ℝ → ℝ) (τD : ℕ∞)
    (E_d E_f : ℝ → Set (Sym2 V)) :
    IsProblem1Feasible G p R ρₘ cMax C τD E_d E_f ↔
      Antitone C ∧
        ∀ t ≥ 0, (G t).Connected ∧
          IsProblem1FeasibleAt (G t) (p t) R ρₘ cMax (C t) τD (E_d t) (E_f t) :=
  Iff.rfl

/-- Problem 1 feasibility implies that the cost budget function `C` is `Antitone`. -/
theorem IsProblem1Feasible.antitone_budget {V : Type*} [Fintype V] {G : ℝ → SimpleGraph V}
    {p : ℝ → V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax : ℝ} {C : ℝ → ℝ} {τD : ℕ∞}
    {E_d E_f : ℝ → Set (Sym2 V)}
    (h : IsProblem1Feasible G p R ρₘ cMax C τD E_d E_f) : Antitone C :=
  h.1

/-- Problem 1 feasibility implies connectedness of the base graph `G t` at every $t \ge 0$. -/
theorem IsProblem1Feasible.base_connected {V : Type*} [Fintype V] {G : ℝ → SimpleGraph V}
    {p : ℝ → V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax : ℝ} {C : ℝ → ℝ} {τD : ℕ∞}
    {E_d E_f : ℝ → Set (Sym2 V)}
    (h : IsProblem1Feasible G p R ρₘ cMax C τD E_d E_f) {t : ℝ} (ht : 0 ≤ t) :
    (G t).Connected :=
  (h.2 t ht).1

/-- Problem 1 feasibility implies instantaneous feasibility at every $t \ge 0$. -/
theorem IsProblem1Feasible.feasibleAt {V : Type*} [Fintype V] {G : ℝ → SimpleGraph V}
    {p : ℝ → V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax : ℝ} {C : ℝ → ℝ} {τD : ℕ∞}
    {E_d E_f : ℝ → Set (Sym2 V)}
    (h : IsProblem1Feasible G p R ρₘ cMax C τD E_d E_f) {t : ℝ} (ht : 0 ≤ t) :
    IsProblem1FeasibleAt (G t) (p t) R ρₘ cMax (C t) τD (E_d t) (E_f t) :=
  (h.2 t ht).2

/-- When `C` is antitone and `G t` satisfies connectivity, cost budget, and diameter threshold at
all $t \ge 0$, the empty reconfiguration `(fun _ ↦ ∅, fun _ ↦ ∅)` is globally feasible for
Problem 1. -/
theorem isProblem1Feasible_empty {V : Type*} [Fintype V] {G : ℝ → SimpleGraph V}
    [∀ t, DecidableRel (G t).Adj] {p : ℝ → V → EuclideanSpace ℝ (Fin 3)} {R ρₘ cMax : ℝ}
    {C : ℝ → ℝ} {τD : ℕ∞} (hC : Antitone C)
    (hconn : ∀ t ≥ 0, (G t).Connected)
    (hcost : ∀ t ≥ 0, ∑ i : V, ∑ j : V, edgeCost (G t) (p t) R ρₘ cMax i j ≤ ENNReal.ofReal (C t))
    (hdiam : ∀ t ≥ 0, (G t).ediam ≤ τD) :
    IsProblem1Feasible G p R ρₘ cMax C τD (fun _ ↦ ∅) (fun _ ↦ ∅) :=
  ⟨hC, fun t ht ↦ ⟨hconn t ht, isProblem1FeasibleAt_empty (hconn t ht) (hcost t ht) (hdiam t ht)⟩⟩

end ProblemOne

/-! ### 2. Concrete Non-Degenerate Geometric Witnesses -/

section Witness

private noncomputable def unitSquarePos : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[0, 0, 0]
  | 1 => !₂[1, 0, 0]
  | 2 => !₂[1, 1, 0]
  | 3 => !₂[0, 1, 0]

private lemma dist_unitSquarePos_adj {i j : Fin 4} (hadj : (cycleGraph 4).Adj i j) :
    Dist.dist (unitSquarePos i) (unitSquarePos j) = 1 := by
  rw [EuclideanSpace.dist_eq]
  fin_cases i <;> fin_cases j <;> dsimp at hadj ⊢
  all_goals first
    | exact absurd hadj (by decide)
    | simp [unitSquarePos, Fin.sum_univ_three]

private lemma dist_unitSquarePos_diag_02 :
    Dist.dist (unitSquarePos 0) (unitSquarePos 2) = Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]
  simp [unitSquarePos, Fin.sum_univ_three]
  norm_num

private lemma dist_unitSquarePos_diag_13 :
    Dist.dist (unitSquarePos 1) (unitSquarePos 3) = Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]
  simp [unitSquarePos, Fin.sum_univ_three]
  norm_num

private lemma ediam_cycleGraph_four : (cycleGraph 4).ediam = 2 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · fin_cases u <;> fin_cases v
    · simp
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 0 1) Walk.nil)).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil))).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 0 3) Walk.nil)).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 1 0) Walk.nil)).trans (by decide)
    · simp
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 1 0)
        (Walk.cons (by decide : (cycleGraph 4).Adj 0 3) Walk.nil))).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 2 1)
        (Walk.cons (by decide : (cycleGraph 4).Adj 1 0) Walk.nil))).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 2 1) Walk.nil)).trans (by decide)
    · simp
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 2 3) Walk.nil)).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) Walk.nil)).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 3 0)
        (Walk.cons (by decide : (cycleGraph 4).Adj 0 1) Walk.nil))).trans (by decide)
    · exact (edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 3 2) Walk.nil)).trans (by decide)
    · simp
  · have h2 : (2 : ℕ∞) ≤ (cycleGraph 4).edist (0 : Fin 4) 2 := by
      refine le_of_not_gt fun hlt ↦ ?_
      have hlt' : (cycleGraph 4).edist (0 : Fin 4) 2 < ((1 : ℕ∞) + 1) := hlt
      have h1 : (cycleGraph 4).edist (0 : Fin 4) 2 ≤ 1 := Order.le_of_lt_add_one hlt'
      rw [edist_le_one_iff_adj_or_eq] at h1
      rcases h1 with h | h <;> exact absurd h (by decide)
    exact h2.trans edist_le_ediam

private lemma dist_unitSquarePos_not_adj {i j : Fin 4}
    (hne : i ≠ j) (hn : ¬ (cycleGraph 4).Adj i j) :
    Dist.dist (unitSquarePos i) (unitSquarePos j) = Real.sqrt 2 := by
  fin_cases i <;> fin_cases j <;> dsimp at hne hn ⊢
  all_goals first
    | exact absurd rfl hne
    | exact absurd (by decide : (cycleGraph 4).Adj _ _) hn
    | exact dist_unitSquarePos_diag_02
    | exact (_root_.dist_comm _ _).trans dist_unitSquarePos_diag_02
    | exact dist_unitSquarePos_diag_13
    | exact (_root_.dist_comm _ _).trans dist_unitSquarePos_diag_13

private lemma commGraph_unitSquarePos : commGraph unitSquarePos 1 = cycleGraph 4 := by
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  ext i j
  rw [commGraph_adj]
  by_cases hij : (cycleGraph 4).Adj i j
  · have hne : i ≠ j := (cycleGraph 4).ne_of_adj hij
    simp [hij, hne, dist_unitSquarePos_adj hij]
  · by_cases hne : i = j
    · subst hne; simp
    · simp only [hij, iff_false, not_and, not_le]
      intro _
      rw [dist_unitSquarePos_not_adj hne hij]
      exact hsqrt2

private lemma sum_edgeCost_cycleGraph_four :
    ∑ i : Fin 4, ∑ j : Fin 4, edgeCost (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 i j = 4 := by
  have hedge : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      edgeCost (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 i j = ENNReal.ofReal (1 / 2) := by
    intro i j hij
    have hd : Dist.dist (unitSquarePos i) (unitSquarePos j) = 1 := dist_unitSquarePos_adj hij
    rw [edgeCost_of_mul_lt_of_le unitSquarePos 1 hij (by rw [hd]; norm_num) (by rw [hd])]
    rw [hd]
    congr 1
    norm_num
  have hval : ∀ i j : Fin 4,
      edgeCost (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 i j =
        if (cycleGraph 4).Adj i j then ENNReal.ofReal (1 / 2) else 0 := by
    intro i j
    by_cases hij : (cycleGraph 4).Adj i j
    · simp only [hij, ↓reduceIte]
      exact hedge i j hij
    · simp [hij]
  simp_rw [hval]
  have h4 : (4 : ℝ≥0∞) = 8 * ENNReal.ofReal (1 / 2) := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h4, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four,
    show ¬(cycleGraph 4).Adj 0 0 by decide,
    show (cycleGraph 4).Adj 0 1 by decide,
    show ¬(cycleGraph 4).Adj 0 2 by decide,
    show (cycleGraph 4).Adj 0 3 by decide,
    show (cycleGraph 4).Adj 1 0 by decide,
    show ¬(cycleGraph 4).Adj 1 1 by decide,
    show (cycleGraph 4).Adj 1 2 by decide,
    show ¬(cycleGraph 4).Adj 1 3 by decide,
    show ¬(cycleGraph 4).Adj 2 0 by decide,
    show (cycleGraph 4).Adj 2 1 by decide,
    show ¬(cycleGraph 4).Adj 2 2 by decide,
    show (cycleGraph 4).Adj 2 3 by decide,
    show (cycleGraph 4).Adj 3 0 by decide,
    show ¬(cycleGraph 4).Adj 3 1 by decide,
    show (cycleGraph 4).Adj 3 2 by decide,
    show ¬(cycleGraph 4).Adj 3 3 by decide,
    ite_true, ite_false, zero_add, add_zero]
  ring

/-- Concrete $4$-vertex geometric witness on `Fin 4` placed at the corners of a unit square in
$\mathbb{R}^3$ (`R = 1`, `ρₘ = 1 / 2`, `cMax = 1`, `τD = 2`):
- the communication graph `commGraph p 1` equals `cycleGraph 4`,
- `0 < (cycleGraph 4).ascLapEigenvalue ⟨1, _⟩` and `(cycleGraph 4).ediam = 2 ≤ τD`,
- each cycle edge has cost `1 / 2`, giving total cost `4 < ⊤`,
- adding a diagonal edge (as in `⊤ : SimpleGraph (Fin 4)`) makes `totalGraphCost = ⊤`, and
- `IsProblem1FeasibleAt (cycleGraph 4) p 1 (1 / 2) 1 4 2 ∅ ∅` holds. -/
theorem cycleGraph_four_square_witness :
    let p : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0]]
    commGraph p 1 = cycleGraph 4 ∧
      0 < (cycleGraph 4).ascLapEigenvalue ⟨1, by decide⟩ ∧
      (cycleGraph 4).ediam = 2 ∧
      (cycleGraph 4).diam = 2 ∧
      totalGraphCost (cycleGraph 4) p 1 (1 / 2) 1 = 4 ∧
      totalGraphCost (cycleGraph 4) p 1 (1 / 2) 1 < ⊤ ∧
      totalGraphCost (⊤ : SimpleGraph (Fin 4)) p 1 (1 / 2) 1 = ⊤ ∧
      IsProblem1FeasibleAt (cycleGraph 4) p 1 (1 / 2) 1 4 2 ∅ ∅ := by
  intro p
  have hp : p = unitSquarePos := by
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  rw [hp]
  have hcomm : commGraph unitSquarePos 1 = cycleGraph 4 := commGraph_unitSquarePos
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hpos : 0 < (cycleGraph 4).ascLapEigenvalue ⟨1, by decide⟩ :=
    (ascLapEigenvalue_one_pos_iff_connected (cycleGraph 4)).mpr hconn
  have hediam : (cycleGraph 4).ediam = 2 := ediam_cycleGraph_four
  have hdiam : (cycleGraph 4).diam = 2 := by
    rw [diam, hediam]; rfl
  have htot : totalGraphCost (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 = 4 := by
    rw [totalGraphCost_eq_sum_of_connected hconn, sum_edgeCost_cycleGraph_four]
  have htot_lt : totalGraphCost (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 < ⊤ := by
    rw [htot]
    norm_num
  have htop_eq : totalGraphCost (⊤ : SimpleGraph (Fin 4)) unitSquarePos 1 (1 / 2) 1 = ⊤ := by
    by_contra hne
    have hlt : totalGraphCost (⊤ : SimpleGraph (Fin 4)) unitSquarePos 1 (1 / 2) 1 < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    have hle := ((totalGraphCost_lt_top_iff (⊤ : SimpleGraph (Fin 4)) (by norm_num)).mp hlt).2
    have hd : Dist.dist (unitSquarePos 0) (unitSquarePos 2) ≤ 1 :=
      dist_le_of_le_commGraph hle (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    rw [dist_unitSquarePos_diag_02] at hd
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hfeas : IsProblem1FeasibleAt (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 4 2 ∅ ∅ :=
    isProblem1FeasibleAt_empty hconn (by rw [sum_edgeCost_cycleGraph_four]; norm_num)
      (by rw [hediam])
  exact ⟨hcomm, hpos, hediam, hdiam, htot, htot_lt, htop_eq, hfeas⟩

/-- Concrete Problem 1 reconfiguration witness: starting from the complete graph `⊤` on the unit
square in $\mathbb{R}^3$ (which has infeasible diagonal edges of length $\sqrt{2} > 1$), deleting
the two diagonal edges `E_d = {s(0, 2), s(1, 3)}` yields `cycleGraph 4`, which is Problem 1
feasible (both at a single time and globally in time with constant budget $C(t) = 4$). -/
theorem problem1_square_reconfig_witness :
    let p : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0]]
    let E_d : Set (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}
    reconfigGraph (⊤ : SimpleGraph (Fin 4)) E_d ∅ = cycleGraph 4 ∧
      IsProblem1FeasibleAt (⊤ : SimpleGraph (Fin 4)) p 1 (1 / 2) 1 4 2 E_d ∅ ∧
      IsProblem1Feasible (fun _ ↦ cycleGraph 4) (fun _ ↦ p) 1 (1 / 2) 1 (fun _ ↦ 4) 2
        (fun _ ↦ ∅) (fun _ ↦ ∅) := by
  intro p E_d
  have hp : p = unitSquarePos := by
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  rw [hp]
  have hreconf : reconfigGraph (⊤ : SimpleGraph (Fin 4)) E_d ∅ = cycleGraph 4 := by
    ext i j
    rw [reconfigGraph_adj]
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [E_d, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        top_adj] <;> decide
  have hconn_cycle : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hfeas_at :
      IsProblem1FeasibleAt (⊤ : SimpleGraph (Fin 4)) unitSquarePos 1 (1 / 2) 1 4 2 E_d ∅ := by
    refine ⟨?_, disjoint_bot_left, disjoint_bot_left, ?_, ?_, ?_⟩
    · intro e he
      rcases he with rfl | rfl <;> simp [edgeSet_top, Sym2.mem_diagSet]
    · rw [hreconf]; exact hconn_cycle
    · rw [hreconf]
      convert (by rw [sum_edgeCost_cycleGraph_four]; norm_num :
        ∑ i : Fin 4, ∑ j : Fin 4,
          edgeCost (cycleGraph 4) unitSquarePos 1 (1 / 2) 1 i j ≤ ENNReal.ofReal 4) using 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact edgeCost_congr_decidable _ _ _ unitSquarePos 1 (1 / 2) 1 i j
    · rw [hreconf, ediam_cycleGraph_four]
  have hfeas_global :
      IsProblem1Feasible (fun _ ↦ cycleGraph 4) (fun _ ↦ unitSquarePos) 1 (1 / 2) 1
        (fun _ ↦ 4) 2 (fun _ ↦ ∅) (fun _ ↦ ∅) :=
    isProblem1Feasible_empty (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ hconn_cycle)
      (fun _ _ ↦ by rw [sum_edgeCost_cycleGraph_four]; norm_num)
      (fun _ _ ↦ by rw [ediam_cycleGraph_four])
  exact ⟨hreconf, hfeas_at, hfeas_global⟩

end Witness

end Papers.arxiv_2603_13529
