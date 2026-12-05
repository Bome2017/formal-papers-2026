module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Interface Network Definitions (`arXiv:2605.06899`, Section 2)

Core definitions for heterogeneous multi-interface wireless network problems
`Coverage` and `Connectivity` from Szyfelbein and Richer,
*Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks*
(`arXiv:2605.06899`, Section 2, `main.tex:146-159`, `236`, `338`).

## Main definitions

* `NetworkInstance`: a connected simple graph `G = (V, E)`, available interface sets
  `avail : V → Finset ι` covering every edge, and nonnegative heterogeneous costs
  `cost : ι → V → ℝ`.
* `ConnectivityInstance`: extends `NetworkInstance` with pairwise disjoint terminal groups
  `terminals : τ → Finset V`.
* `NetworkInstance.IsActiveAssignment`, `NetworkInstance.activeGraph`,
  `NetworkInstance.IsCoveringAssignment`, `ConnectivityInstance.IsConnectingAssignment`.
* `NetworkInstance.vertexCost`, `NetworkInstance.maxCost`, `NetworkInstance.coverageOpt`,
  `ConnectivityInstance.connectivityOpt`.
* `NetworkInstance.IsCheap`, `NetworkInstance.IsExpensive`, `cutEdges`,
  `IsTerminalSeparatingCut`.

## Main results

* `NetworkInstance.exists_optimal_coveringAssignment`,
  `ConnectivityInstance.exists_optimal_connectingAssignment`: exact attainment of `OPT`.
* `connectsTerminals_iff_forall_cutEdges_nonempty`: cut characterization of terminal-group
  connectivity.
* `card_le_edgeFinset_card_add_one`: every connected finite simple graph satisfies `n ≤ m + 1`.
-/

public section

namespace Papers.arxiv_2605_06899

/-- A multi-interface network instance: a connected simple graph `G = (V, E)`, a map assigning to
each vertex its finite set of available interfaces such that adjacent vertices share an interface,
and a nonnegative heterogeneous cost function `c : ι × V → ℝ`. -/
@[ext]
structure NetworkInstance (V ι : Type*) [DecidableEq ι] where
  /-- Underlying communication graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Standing assumption that `G` is connected (`main.tex:148`). -/
  connected : graph.Connected
  /-- Available interface set `λ(v)` for each vertex `v`. -/
  avail : V → Finset ι
  /-- Every edge `uv ∈ E` has at least one common available interface (`main.tex:148`). -/
  edge_avail : ∀ ⦃u v : V⦄, graph.Adj u v → (avail u ∩ avail v).Nonempty
  /-- Interface activation cost `c(i, v)`. -/
  cost : ι → V → ℝ
  /-- Costs are nonnegative. -/
  cost_nonneg : ∀ i v, 0 ≤ cost i v

/-- A `Connectivity` instance extends a `NetworkInstance` with a nonempty family of pairwise
disjoint terminal groups `U₁, …, Uₚ ⊆ V` (`main.tex:153`, `338`). -/
@[ext]
structure ConnectivityInstance (V ι τ : Type*) [DecidableEq V] [DecidableEq ι]
    extends NetworkInstance V ι where
  /-- Terminal groups `Uᵣ ⊆ V`. -/
  terminals : τ → Finset V
  /-- The terminal groups are pairwise disjoint (`main.tex:153`). -/
  terminals_disjoint : Pairwise fun r s ↦ Disjoint (terminals r) (terminals s)

section NetworkAPI

variable {V ι : Type*} [DecidableEq ι]

/-- An assignment `λ_A : V → 2^[k]` is active if `λ_A(v) ⊆ λ(v)` for every vertex `v`
(`main.tex:149`). -/
def NetworkInstance.IsActiveAssignment (inst : NetworkInstance V ι) (act : V → Finset ι) : Prop :=
  ∀ v, act v ⊆ inst.avail v

/-- Characterization of active assignments. -/
theorem NetworkInstance.isActiveAssignment_iff (inst : NetworkInstance V ι)
    (act : V → Finset ι) :
    inst.IsActiveAssignment act ↔ ∀ v, act v ⊆ inst.avail v :=
  Iff.rfl

/-- Subset extraction from an active assignment. -/
theorem NetworkInstance.IsActiveAssignment.subset {inst : NetworkInstance V ι}
    {act : V → Finset ι} (h : inst.IsActiveAssignment act) (v : V) :
    act v ⊆ inst.avail v :=
  h v

/-- The active subgraph `G_A` of `G` whose edges are the edges covered by `act`, i.e., edges `uv`
with `act u ∩ act v ≠ ∅` (`main.tex:149`). -/
def NetworkInstance.activeGraph (inst : NetworkInstance V ι) (act : V → Finset ι) :
    SimpleGraph V where
  Adj u v := inst.graph.Adj u v ∧ (act u ∩ act v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ inst.graph.loopless.irrefl _ h.1⟩

/-- Adjacency characterization of `activeGraph`. -/
theorem NetworkInstance.activeGraph_adj (inst : NetworkInstance V ι) (act : V → Finset ι)
    (u v : V) :
    (inst.activeGraph act).Adj u v ↔ inst.graph.Adj u v ∧ (act u ∩ act v).Nonempty :=
  Iff.rfl

/-- The active subgraph `G_A` is always a subgraph of `G`. -/
theorem NetworkInstance.activeGraph_le (inst : NetworkInstance V ι) (act : V → Finset ι) :
    inst.activeGraph act ≤ inst.graph :=
  fun _ _ h ↦ h.1

/-- Activating all available interfaces recovers the entire graph `G`. -/
theorem NetworkInstance.activeGraph_avail (inst : NetworkInstance V ι) :
    inst.activeGraph inst.avail = inst.graph := by
  ext u v
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inst.edge_avail h⟩⟩

/-- Monotonicity of `activeGraph` with respect to pointwise inclusion of interface assignments. -/
theorem NetworkInstance.activeGraph_mono (inst : NetworkInstance V ι) {act₁ act₂ : V → Finset ι}
    (h : ∀ v, act₁ v ⊆ act₂ v) :
    inst.activeGraph act₁ ≤ inst.activeGraph act₂ :=
  fun u v huv ↦ ⟨huv.1, huv.2.mono (Finset.inter_subset_inter (h u) (h v))⟩

/-- An assignment `act` is a covering assignment if it is active and `G_A = G` (`main.tex:151`). -/
def NetworkInstance.IsCoveringAssignment (inst : NetworkInstance V ι)
    (act : V → Finset ι) : Prop :=
  inst.IsActiveAssignment act ∧ inst.activeGraph act = inst.graph

/-- Edgewise characterization of covering assignments. -/
theorem NetworkInstance.isCoveringAssignment_iff (inst : NetworkInstance V ι)
    (act : V → Finset ι) :
    inst.IsCoveringAssignment act ↔
      inst.IsActiveAssignment act ∧ ∀ ⦃u v : V⦄, inst.graph.Adj u v → (act u ∩ act v).Nonempty := by
  constructor
  · rintro ⟨hact, hG⟩
    refine ⟨hact, fun u v huv ↦ ?_⟩
    have h' : (inst.activeGraph act).Adj u v := hG.symm ▸ huv
    exact h'.2
  · rintro ⟨hact, hcov⟩
    refine ⟨hact, ?_⟩
    ext u v
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcov h⟩⟩

/-- Activating all available interfaces is always a valid covering assignment. -/
theorem NetworkInstance.isCoveringAssignment_avail (inst : NetworkInstance V ι) :
    inst.IsCoveringAssignment inst.avail :=
  ⟨fun _ ↦ Finset.Subset.rfl, inst.activeGraph_avail⟩

/-- The cost incurred by vertex `v` under assignment `act`: `∑_{i ∈ act v} c(i, v)`
(`main.tex:156`). -/
def NetworkInstance.vertexCost (inst : NetworkInstance V ι) (act : V → Finset ι) (v : V) : ℝ :=
  ∑ i ∈ act v, inst.cost i v

/-- Sum formula for `vertexCost`. -/
theorem NetworkInstance.vertexCost_eq_sum (inst : NetworkInstance V ι) (act : V → Finset ι)
    (v : V) :
    inst.vertexCost act v = ∑ i ∈ act v, inst.cost i v := by
  rfl

/-- Vertex costs are always nonnegative. -/
theorem NetworkInstance.vertexCost_nonneg (inst : NetworkInstance V ι) (act : V → Finset ι)
    (v : V) :
    0 ≤ inst.vertexCost act v :=
  Finset.sum_nonneg fun i _ ↦ inst.cost_nonneg i v

/-- Cost of a single activated interface is bounded by the vertex's cost. -/
theorem NetworkInstance.cost_le_vertexCost (inst : NetworkInstance V ι) (act : V → Finset ι)
    {v : V} {i : ι} (hi : i ∈ act v) :
    inst.cost i v ≤ inst.vertexCost act v :=
  Finset.single_le_sum (fun j _ ↦ inst.cost_nonneg j v) hi

/-- Vertex cost is zero when no interfaces are activated at `v`. -/
theorem NetworkInstance.vertexCost_eq_zero_of_empty (inst : NetworkInstance V ι)
    {act : V → Finset ι} {v : V} (hv : act v = ∅) :
    inst.vertexCost act v = 0 := by
  simp [NetworkInstance.vertexCost, hv]

/-- Vertex cost is monotone in the activated interface set. -/
theorem NetworkInstance.vertexCost_mono (inst : NetworkInstance V ι) {act₁ act₂ : V → Finset ι}
    (h : ∀ v, act₁ v ⊆ act₂ v) (v : V) :
    inst.vertexCost act₁ v ≤ inst.vertexCost act₂ v :=
  Finset.sum_le_sum_of_subset_of_nonneg (h v) fun i _ _ ↦ inst.cost_nonneg i v

/-- Subadditivity of vertex cost under pointwise union of assignments. -/
theorem NetworkInstance.vertexCost_union_le (inst : NetworkInstance V ι)
    (act₁ act₂ : V → Finset ι) (v : V) :
    inst.vertexCost (fun w ↦ act₁ w ∪ act₂ w) v ≤
      inst.vertexCost act₁ v + inst.vertexCost act₂ v := by
  classical
  unfold NetworkInstance.vertexCost
  have hle : ∑ i ∈ act₁ v ∪ act₂ v, inst.cost i v + ∑ i ∈ act₁ v ∩ act₂ v, inst.cost i v =
      ∑ i ∈ act₁ v, inst.cost i v + ∑ i ∈ act₂ v, inst.cost i v :=
    Finset.sum_union_inter
  have hinter : 0 ≤ ∑ i ∈ act₁ v ∩ act₂ v, inst.cost i v :=
    Finset.sum_nonneg fun i _ ↦ inst.cost_nonneg i v
  linarith

/-- Total cost of activating all available interfaces at vertex `v`. -/
def NetworkInstance.vertexAvailCost (inst : NetworkInstance V ι) (v : V) : ℝ :=
  inst.vertexCost inst.avail v

/-- Sum formula for `vertexAvailCost`. -/
theorem NetworkInstance.vertexAvailCost_eq_sum (inst : NetworkInstance V ι) (v : V) :
    inst.vertexAvailCost v = ∑ i ∈ inst.avail v, inst.cost i v := by
  rfl

/-- A vertex `v` is *cheap* if `∑_{i ∈ λ(v)} c(i, v) < 1` (`main.tex:249`, `348`). -/
def NetworkInstance.IsCheap (inst : NetworkInstance V ι) (v : V) : Prop :=
  inst.vertexAvailCost v < 1

/-- Characterization of cheap vertices. -/
theorem NetworkInstance.isCheap_iff (inst : NetworkInstance V ι) (v : V) :
    inst.IsCheap v ↔ inst.vertexAvailCost v < 1 :=
  Iff.rfl

/-- A vertex `v` is *expensive* if `∑_{i ∈ λ(v)} c(i, v) ≥ 1` (`main.tex:250`, `349`). -/
def NetworkInstance.IsExpensive (inst : NetworkInstance V ι) (v : V) : Prop :=
  1 ≤ inst.vertexAvailCost v

/-- Characterization of expensive vertices. -/
theorem NetworkInstance.isExpensive_iff (inst : NetworkInstance V ι) (v : V) :
    inst.IsExpensive v ↔ 1 ≤ inst.vertexAvailCost v :=
  Iff.rfl

/-- A vertex is not cheap iff it is expensive. -/
theorem NetworkInstance.not_isCheap_iff_isExpensive (inst : NetworkInstance V ι) (v : V) :
    ¬inst.IsCheap v ↔ inst.IsExpensive v :=
  not_lt

/-- Every vertex is either cheap or expensive. -/
theorem NetworkInstance.isCheap_or_isExpensive (inst : NetworkInstance V ι) (v : V) :
    inst.IsCheap v ∨ inst.IsExpensive v :=
  lt_or_ge _ _

/-- A cheap vertex has active cost strictly less than `1` under any active assignment. -/
theorem NetworkInstance.vertexCost_lt_one_of_isCheap (inst : NetworkInstance V ι)
    {act : V → Finset ι} (hact : inst.IsActiveAssignment act) {v : V} (hv : inst.IsCheap v) :
    inst.vertexCost act v < 1 :=
  (inst.vertexCost_mono hact v).trans_lt hv

/-- The max-cost of an assignment `act` across all vertices: `max_{v ∈ V} cost(v, act)`
(`main.tex:158`). Because `inst.graph` is connected, `V` is nonempty. -/
def NetworkInstance.maxCost [Fintype V] (inst : NetworkInstance V ι) (act : V → Finset ι) : ℝ :=
  let _ : Nonempty V := inst.connected.nonempty
  Finset.univ.sup' Finset.univ_nonempty (inst.vertexCost act)

/-- Every vertex cost is bounded above by `maxCost`. -/
theorem NetworkInstance.vertexCost_le_maxCost [Fintype V] (inst : NetworkInstance V ι)
    (act : V → Finset ι) (v : V) :
    inst.vertexCost act v ≤ inst.maxCost act := by
  have : Nonempty V := inst.connected.nonempty
  exact Finset.le_sup' (f := inst.vertexCost act) (Finset.mem_univ v)

/-- `maxCost` is at most `B` iff every vertex cost is at most `B`. -/
theorem NetworkInstance.maxCost_le_iff [Fintype V] (inst : NetworkInstance V ι)
    (act : V → Finset ι) (B : ℝ) :
    inst.maxCost act ≤ B ↔ ∀ v, inst.vertexCost act v ≤ B := by
  have : Nonempty V := inst.connected.nonempty
  simp only [NetworkInstance.maxCost, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- `maxCost` is always nonnegative. -/
theorem NetworkInstance.maxCost_nonneg [Fintype V] (inst : NetworkInstance V ι)
    (act : V → Finset ι) :
    0 ≤ inst.maxCost act := by
  obtain ⟨v⟩ := inst.connected.nonempty
  exact (inst.vertexCost_nonneg act v).trans (inst.vertexCost_le_maxCost act v)

/-- `maxCost` is achieved at some vertex. -/
theorem NetworkInstance.exists_vertexCost_eq_maxCost [Fintype V] (inst : NetworkInstance V ι)
    (act : V → Finset ι) :
    ∃ v : V, inst.vertexCost act v = inst.maxCost act := by
  have : Nonempty V := inst.connected.nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (inst.vertexCost act)
  exact ⟨v, hv.symm⟩

/-- The set of all active assignments is finite when `V` is finite. -/
private theorem finite_isActiveAssignment [Finite V] (inst : NetworkInstance V ι) :
    {act : V → Finset ι | inst.IsActiveAssignment act}.Finite := by
  have hsub : {act : V → Finset ι | inst.IsActiveAssignment act} ⊆
      Set.pi Set.univ fun v ↦ ((inst.avail v).powerset : Set (Finset ι)) := by
    intro act hact v _
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hact v))
  exact (Set.Finite.pi fun v ↦ (inst.avail v).powerset.finite_toSet).subset hsub

/-- Every nonempty finite set of reals attains its infimum. -/
private theorem exists_eq_csInf_of_finite {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sInf s ∈ s := by
  classical
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  let m : ℝ := hfin.toFinset.min' hne'
  have hm : m ∈ s := (hfin.mem_toFinset).mp (Finset.min'_mem _ hne')
  have hleast : IsLeast s m :=
    ⟨hm, fun y hy ↦ Finset.min'_le _ y (hfin.mem_toFinset.mpr hy)⟩
  rw [hleast.csInf_eq]
  exact hm

/-- The optimal max-cost `OPT` for the `Coverage` problem (`main.tex:159`). -/
noncomputable def NetworkInstance.coverageOpt [Fintype V] (inst : NetworkInstance V ι) : ℝ :=
  sInf (inst.maxCost '' {act : V → Finset ι | inst.IsCoveringAssignment act})

/-- `coverageOpt` is at most the max-cost of any covering assignment. -/
theorem NetworkInstance.coverageOpt_le [Fintype V] (inst : NetworkInstance V ι)
    {act : V → Finset ι} (hcov : inst.IsCoveringAssignment act) :
    inst.coverageOpt ≤ inst.maxCost act := by
  have hfin : (inst.maxCost '' {a : V → Finset ι | inst.IsCoveringAssignment a}).Finite :=
    ((finite_isActiveAssignment inst).subset (t := {a | inst.IsCoveringAssignment a})
      fun _ h ↦ h.1).image inst.maxCost
  exact csInf_le hfin.bddBelow ⟨act, hcov, rfl⟩

/-- There exists an optimal covering assignment achieving `coverageOpt`. -/
theorem NetworkInstance.exists_optimal_coveringAssignment [Fintype V]
    (inst : NetworkInstance V ι) :
    ∃ act : V → Finset ι, inst.IsCoveringAssignment act ∧ inst.maxCost act = inst.coverageOpt := by
  have hfin : (inst.maxCost '' {a : V → Finset ι | inst.IsCoveringAssignment a}).Finite :=
    ((finite_isActiveAssignment inst).subset (t := {a | inst.IsCoveringAssignment a})
      fun _ h ↦ h.1).image inst.maxCost
  have hne : (inst.maxCost '' {a : V → Finset ι | inst.IsCoveringAssignment a}).Nonempty :=
    ⟨inst.maxCost inst.avail, inst.avail, inst.isCoveringAssignment_avail, rfl⟩
  obtain ⟨act, hcov, hopt⟩ := exists_eq_csInf_of_finite hfin hne
  exact ⟨act, hcov, hopt⟩

/-- `coverageOpt` is nonnegative. -/
theorem NetworkInstance.coverageOpt_nonneg [Fintype V] (inst : NetworkInstance V ι) :
    0 ≤ inst.coverageOpt := by
  obtain ⟨act, _, hopt⟩ := inst.exists_optimal_coveringAssignment
  rw [← hopt]
  exact inst.maxCost_nonneg act

/-- A `Coverage` instance is preprocessed if all available interface costs lie in `[0, 1]` and
`OPT ≥ 1/2` (`main.tex:234`). -/
def NetworkInstance.IsPreprocessedCoverage [Fintype V] (inst : NetworkInstance V ι) : Prop :=
  (∀ v, ∀ i ∈ inst.avail v, inst.cost i v ≤ 1) ∧ (1 : ℝ) / 2 ≤ inst.coverageOpt

/-- Characterization of preprocessed `Coverage` instances. -/
theorem NetworkInstance.isPreprocessedCoverage_iff [Fintype V] (inst : NetworkInstance V ι) :
    inst.IsPreprocessedCoverage ↔
      (∀ v, ∀ i ∈ inst.avail v, inst.cost i v ≤ 1) ∧ (1 : ℝ) / 2 ≤ inst.coverageOpt :=
  Iff.rfl

/-- The set of edges of a subgraph `H` covered by an assignment `act`, denoted `cov(act, H)`
(`main.tex:149`, `421`). -/
def coveredEdgesIn [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (act : V → Finset ι) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (act u ∩ act v).Nonempty,
      fun u v ↦ by simp only [Finset.inter_comm]⟩ e = true

/-- Membership characterization for `coveredEdgesIn`. -/
theorem mem_coveredEdgesIn_mk [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (act : V → Finset ι) (u v : V) :
    s(u, v) ∈ coveredEdgesIn H act ↔ H.Adj u v ∧ (act u ∩ act v).Nonempty := by
  simp only [coveredEdgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, decide_eq_true_eq]

/-- The set of edges of `G` covered by `act`, denoted `cov(act)` (`main.tex:149`). -/
def NetworkInstance.coveredEdges [Fintype V] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (act : V → Finset ι) : Finset (Sym2 V) :=
  coveredEdgesIn inst.graph act

/-- The edges of `activeGraph` coincide with `coveredEdges`. -/
theorem NetworkInstance.activeGraph_edgeFinset [Fintype V]
    (inst : NetworkInstance V ι) [DecidableRel inst.graph.Adj] (act : V → Finset ι)
    [DecidableRel (inst.activeGraph act).Adj] :
    (inst.activeGraph act).edgeFinset = inst.coveredEdges act := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, activeGraph_adj,
    NetworkInstance.coveredEdges, mem_coveredEdgesIn_mk]

end NetworkAPI

section ConnectivityAPI

variable {V ι τ : Type*}

/-- A spanning subgraph `H` connects every terminal group `Uᵣ` if all vertices in `Uᵣ` lie in the
same connected component of `H` (`main.tex:153`). -/
def ConnectsTerminals (H : SimpleGraph V) (terminals : τ → Finset V) : Prop :=
  ∀ r : τ, ∀ u ∈ terminals r, ∀ v ∈ terminals r, H.Reachable u v

/-- Unfolded characterization of `ConnectsTerminals`. -/
theorem connectsTerminals_iff (H : SimpleGraph V) (terminals : τ → Finset V) :
    ConnectsTerminals H terminals ↔
      ∀ r : τ, ∀ u ∈ terminals r, ∀ v ∈ terminals r, H.Reachable u v :=
  Iff.rfl

/-- Monotonicity of `ConnectsTerminals` with respect to subgraph inclusion. -/
theorem ConnectsTerminals.mono {H₁ H₂ : SimpleGraph V} {terminals : τ → Finset V}
    (h : ConnectsTerminals H₁ terminals) (hle : H₁ ≤ H₂) :
    ConnectsTerminals H₂ terminals :=
  fun r u hu v hv ↦ (h r u hu v hv).mono hle

/-- A connected graph connects every collection of terminal groups. -/
theorem ConnectsTerminals.of_connected {H : SimpleGraph V} (hH : H.Connected)
    (terminals : τ → Finset V) :
    ConnectsTerminals H terminals :=
  fun _ u _ v _ ↦ hH u v

/-- The cut `δ_H(S)`: edges of `H` with exactly one endpoint in `S` (`main.tex:342`). -/
def cutEdges [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)),
      fun u v ↦ by simp only [or_comm]⟩ e = true

/-- Membership characterization for `cutEdges`. -/
theorem mem_cutEdges_mk [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (u v : V) :
    s(u, v) ∈ cutEdges H S ↔ H.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, decide_eq_true_eq]

/-- `cutEdges` is invariant under taking complements. -/
theorem cutEdges_compl [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) :
    cutEdges H Sᶜ = cutEdges H S := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mem_cutEdges_mk, Finset.mem_compl]
  tauto

/-- A subset `S ⊆ V` is a `Uᵣ`-separating cut if both `S ∩ Uᵣ` and `(V \ S) ∩ Uᵣ` are nonempty
(`main.tex:351`). -/
def IsTerminalSeparatingCut [Fintype V] [DecidableEq V] (terminals : τ → Finset V) (r : τ)
    (S : Finset V) : Prop :=
  (S ∩ terminals r).Nonempty ∧ (Sᶜ ∩ terminals r).Nonempty

/-- Unfolded characterization of `IsTerminalSeparatingCut`. -/
theorem isTerminalSeparatingCut_iff [Fintype V] [DecidableEq V] (terminals : τ → Finset V)
    (r : τ) (S : Finset V) :
    IsTerminalSeparatingCut terminals r S ↔
      (∃ u ∈ terminals r, u ∈ S) ∧ (∃ v ∈ terminals r, v ∉ S) := by
  simp only [IsTerminalSeparatingCut, Finset.Nonempty, Finset.mem_inter, Finset.mem_compl]
  constructor
  · rintro ⟨⟨u, huS, hu⟩, ⟨v, hvS, hv⟩⟩
    exact ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
  · rintro ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
    exact ⟨⟨u, huS, hu⟩, ⟨v, hvS, hv⟩⟩

/-- Any walk from a vertex in `S` to a vertex outside `S` crosses an edge in `cutEdges H S`. -/
private theorem exists_cutEdge_of_walk [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset V} {u v : V} (p : H.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    (cutEdges H S).Nonempty := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
      by_cases hb : b ∈ S
      · exact ih hb hv
      · exact ⟨s(a, b), (mem_cutEdges_mk H S a b).mpr ⟨hab, Or.inl ⟨hu, hb⟩⟩⟩

/-- Cut characterization of terminal-group connectivity: `H` connects every terminal group `Uᵣ`
iff every `Uᵣ`-separating cut contains at least one edge of `H`. -/
theorem connectsTerminals_iff_forall_cutEdges_nonempty [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (terminals : τ → Finset V) :
    ConnectsTerminals H terminals ↔
      ∀ r S, IsTerminalSeparatingCut terminals r S → (cutEdges H S).Nonempty := by
  constructor
  · intro hconn r S hsep
    rw [isTerminalSeparatingCut_iff] at hsep
    obtain ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩ := hsep
    obtain ⟨p⟩ := hconn r u hu v hv
    exact exists_cutEdge_of_walk p huS hvS
  · intro hcut r u hu v hv
    classical
    by_contra hnr
    let S : Finset V := Finset.univ.filter (H.Reachable u)
    have hsep : IsTerminalSeparatingCut terminals r S := by
      rw [isTerminalSeparatingCut_iff]
      exact ⟨⟨u, hu, by simp [S]⟩, ⟨v, hv, by simp [S, hnr]⟩⟩
    obtain ⟨e, he⟩ := hcut r S hsep
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    rw [mem_cutEdges_mk] at hab
    rcases hab with ⟨hadj, ⟨haS, hbS⟩ | ⟨hbS, haS⟩⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
      exact hbS (haS.trans hadj.reachable)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
      exact haS (hbS.trans hadj.symm.reachable)

/-- An assignment `act` is a connecting assignment if it is active and `G_A` connects every
terminal group (`main.tex:153`). -/
def ConnectivityInstance.IsConnectingAssignment [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) (act : V → Finset ι) : Prop :=
  cinst.IsActiveAssignment act ∧ ConnectsTerminals (cinst.activeGraph act) cinst.terminals

/-- Characterization of connecting assignments. -/
theorem ConnectivityInstance.isConnectingAssignment_iff [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) (act : V → Finset ι) :
    cinst.IsConnectingAssignment act ↔
      cinst.IsActiveAssignment act ∧ ConnectsTerminals (cinst.activeGraph act) cinst.terminals :=
  Iff.rfl

/-- Activating all available interfaces is always a valid connecting assignment. -/
theorem ConnectivityInstance.isConnectingAssignment_avail [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) :
    cinst.IsConnectingAssignment cinst.avail := by
  refine ⟨fun _ ↦ Finset.Subset.rfl, ?_⟩
  rw [cinst.activeGraph_avail]
  exact ConnectsTerminals.of_connected cinst.connected cinst.terminals

/-- Every covering assignment is also a connecting assignment. -/
theorem ConnectivityInstance.isConnectingAssignment_of_covering [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) {act : V → Finset ι}
    (hcov : cinst.IsCoveringAssignment act) :
    cinst.IsConnectingAssignment act := by
  refine ⟨hcov.1, ?_⟩
  rw [hcov.2]
  exact ConnectsTerminals.of_connected cinst.connected cinst.terminals

/-- The optimal max-cost `OPT` for the `Connectivity` problem (`main.tex:159`). -/
noncomputable def ConnectivityInstance.connectivityOpt [Fintype V] [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) : ℝ :=
  sInf (cinst.maxCost '' {act : V → Finset ι | cinst.IsConnectingAssignment act})

/-- `connectivityOpt` is at most the max-cost of any connecting assignment. -/
theorem ConnectivityInstance.connectivityOpt_le [Fintype V] [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) {act : V → Finset ι}
    (hconn : cinst.IsConnectingAssignment act) :
    cinst.connectivityOpt ≤ cinst.maxCost act := by
  have hfin : (cinst.maxCost '' {a : V → Finset ι | cinst.IsConnectingAssignment a}).Finite :=
    ((finite_isActiveAssignment cinst.toNetworkInstance).subset
      (t := {a | cinst.IsConnectingAssignment a}) fun _ h ↦ h.1).image cinst.maxCost
  exact csInf_le hfin.bddBelow ⟨act, hconn, rfl⟩

/-- There exists an optimal connecting assignment achieving `connectivityOpt`. -/
theorem ConnectivityInstance.exists_optimal_connectingAssignment [Fintype V] [DecidableEq V]
    [DecidableEq ι] (cinst : ConnectivityInstance V ι τ) :
    ∃ act : V → Finset ι,
      cinst.IsConnectingAssignment act ∧ cinst.maxCost act = cinst.connectivityOpt := by
  have hfin : (cinst.maxCost '' {a : V → Finset ι | cinst.IsConnectingAssignment a}).Finite :=
    ((finite_isActiveAssignment cinst.toNetworkInstance).subset
      (t := {a | cinst.IsConnectingAssignment a}) fun _ h ↦ h.1).image cinst.maxCost
  have hne : (cinst.maxCost '' {a : V → Finset ι | cinst.IsConnectingAssignment a}).Nonempty :=
    ⟨cinst.maxCost cinst.avail, cinst.avail, cinst.isConnectingAssignment_avail, rfl⟩
  obtain ⟨act, hconn, hopt⟩ := exists_eq_csInf_of_finite hfin hne
  exact ⟨act, hconn, hopt⟩

/-- `connectivityOpt` is nonnegative. -/
theorem ConnectivityInstance.connectivityOpt_nonneg [Fintype V] [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) :
    0 ≤ cinst.connectivityOpt := by
  obtain ⟨act, _, hopt⟩ := cinst.exists_optimal_connectingAssignment
  rw [← hopt]
  exact cinst.maxCost_nonneg act

/-- A `Connectivity` instance is preprocessed if all available interface costs lie in `[0, 1]` and
`OPT ≥ 1/2` (`main.tex:336`). -/
def ConnectivityInstance.IsPreprocessedConnectivity [Fintype V] [DecidableEq V] [DecidableEq ι]
    (cinst : ConnectivityInstance V ι τ) : Prop :=
  (∀ v, ∀ i ∈ cinst.avail v, cinst.cost i v ≤ 1) ∧ (1 : ℝ) / 2 ≤ cinst.connectivityOpt

/-- Characterization of preprocessed `Connectivity` instances. -/
theorem ConnectivityInstance.isPreprocessedConnectivity_iff [Fintype V] [DecidableEq V]
    [DecidableEq ι] (cinst : ConnectivityInstance V ι τ) :
    cinst.IsPreprocessedConnectivity ↔
      (∀ v, ∀ i ∈ cinst.avail v, cinst.cost i v ≤ 1) ∧ (1 : ℝ) / 2 ≤ cinst.connectivityOpt :=
  Iff.rfl

/-- Every connected finite simple graph satisfies `n ≤ m + 1` (`main.tex:329`, `414`, `470`). -/
theorem card_le_edgeFinset_card_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hTle, hTtree⟩ := hG.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTle he
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  omega

end ConnectivityAPI

end Papers.arxiv_2605_06899
