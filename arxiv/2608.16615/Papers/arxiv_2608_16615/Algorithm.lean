module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaito Harada, Taisuke Izumi, "A Simple
   Algorithm for the Directed Multiple Source Replacement Paths Problem", arXiv:2608.16615,
   https://arxiv.org/abs/2608.16615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import Papers.arxiv_2608_16615.AuxGraph
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed MSRP Algorithm, Running-Time Analysis, and Main Theorem

This module formalizes the algorithm, running-time analysis, and main theorem of Harada and Izumi,
*A Simple Algorithm for the Directed Multiple Source Replacement Paths Problem* (`arXiv:2608.16615`,
Section 1 lines 228–231 and Section 3 lines 505–578):

- **Algorithm 1 (`alg:msrp`)**: given a directed graph `G` and source set `S ⊆ V`, sample
  multiscale landmarks `L`, run BFS from every landmark `r ∈ L`, and for each source `s ∈ S` build
  the auxiliary weighted digraph `H_s` and execute `Cslib.Algorithms.Lean.Dijkstra.dijkstra` from
  `z_s`, reading off `dist_{H_s}(z_s, q_{t, e})` for every state `(t, e)` (and `dist(s, t)` for
  non-tree edges).
- **Lemma 8 (`lem:running-time`)**: under any priority queue charging at most
  `C_pq · (⌊log₂ N⌋ + 1)` per queue operation (such as a binary heap, `C_pq = 1`), the total work
  of Algorithm 1 is `O((m √(σ n) + σ n²) (log₂ n)⁴) = Õ(m √(σ n) + σ n²)` with probability at
  least `1 - n^{-(c+1)}`.
- **Theorem 1 (`thm:main`)**: Algorithm 1 is a randomized Monte Carlo algorithm with deterministic
  one-sided error (`msrpOutput ≥ dist_{G \ e}(s, t)` for every sample `L`, source `s`, terminal
  `t`, and edge `e`) that simultaneously outputs exact replacement path distances for all
  `(s, t, e) ∈ S × V × (V × V)` and runs in `Õ(m √(σ n) + σ n²)` time with probability at least
  `1 - n^{-c}`.
- **Intended-domain witness (`witnessDigraph`, `witness_joint_nonvacuity`)**: concrete 4-vertex
  loopless directed graph with 2 sources (`σ = 2`, `n = 4`, `m = 4`), exhibiting a strict finite
  detour (`2 < 3 < ∞`), a cut-edge disconnection (`∞`), and a joint instantiation of Theorem 1.

## Main definitions

- `Papers.arxiv_2608_16615.dijkstraDistMap`: shortest-path distances computed by
  `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on a `ListInstance`.
- `Papers.arxiv_2608_16615.msrpStateOutput`, `Papers.arxiv_2608_16615.msrpOutput`: outputs of
  Algorithm 1 (`alg:msrp`).
- `Papers.arxiv_2608_16615.dijkstraCost`, `Papers.arxiv_2608_16615.msrpSourceRuntime`,
  `Papers.arxiv_2608_16615.msrpRuntime`, `Papers.arxiv_2608_16615.binaryHeapCharge`:
  end-to-end operation-level cost model of Algorithm 1.
- `Papers.arxiv_2608_16615.auxEdgeConst`, `Papers.arxiv_2608_16615.runtimeConst`: explicit
  constant factors independent of `G, n, m, S, σ`.

## Main results

- `Papers.arxiv_2608_16615.dijkstraDistMap_eq`: exactness of Dijkstra's client output.
- `Papers.arxiv_2608_16615.msrp_one_sided_error`: deterministic one-sided error guarantee.
- `Papers.arxiv_2608_16615.msrp_exact_of_farEvent`: exactness on all `(s, t, e)` under
  `FarDecompEvent`.
- `Papers.arxiv_2608_16615.msrp_running_time_of_sizeEvent` and
  `Papers.arxiv_2608_16615.msrp_running_time_whp`: Lemma 8 (`lem:running-time`).
- `Papers.arxiv_2608_16615.msrp_main_theorem` and
  `Papers.arxiv_2608_16615.msrp_main_theorem_binaryHeap`: Theorem 1 (`thm:main`).
- `Papers.arxiv_2608_16615.witness_joint_nonvacuity`: concrete intended-domain witness.
-/

public section

namespace Papers.arxiv_2608_16615

open Cslib.Algorithms.Dijkstra (ListInstance)
open Cslib.Algorithms.Lean.Dijkstra
open Cslib.DataStructure.PriorityQueue
open Cslib.Probability.PMF

/-! ### Algorithm 1 (`alg:msrp`): Directed MSRP via Dijkstra on `H_s` -/

/-- Key-bound parameter `K = n · maxWeight` for `Cslib.Algorithms.Lean.Dijkstra.spec`. -/
def dijkstraParamK (H : ListInstance) : ℕ :=
  H.n * H.maxWeight

/-- Value-bound parameter `V = n · maxWeight + 1` for `Cslib.Algorithms.Lean.Dijkstra.spec`. -/
def dijkstraParamV (H : ListInstance) : ℕ :=
  H.n * H.maxWeight + 1

/-- Final state after running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` from `H.source`. -/
def dijkstraFinalState (H : ListInstance) :
    (spec H.n (dijkstraParamK H) (dijkstraParamV H)).State :=
  (spec H.n (dijkstraParamK H) (dijkstraParamV H)).clientState (init H) (dijkstra H.source)

/-- Shortest-path distance table returned by Dijkstra's algorithm on `H`. -/
def dijkstraDistMap (H : ListInstance) (v : Fin H.n) : ℕ∞ :=
  optDistToENat ((dijkstraFinalState H).2.1 v)

/-- `dijkstraDistMap H v` equals the exact shortest-path distance `H.dist H.source v`. -/
theorem dijkstraDistMap_eq (H : ListInstance) (v : Fin H.n) :
    dijkstraDistMap H v = H.dist H.source v := by
  have hcorr := dijkstra_correct (K := dijkstraParamK H) (V := dijkstraParamV H)
    H le_rfl (Nat.lt_succ_self _)
  obtain ⟨dm, hs, hiff⟩ := hcorr.2
  have hdm : (dijkstraFinalState H).2.1 = dm := congrArg (fun st => st.2.1) hs
  unfold dijkstraDistMap
  rw [hdm]
  cases h : dm v with
  | some d =>
    exact ((hiff v d).mp h).symm
  | none =>
    change ⊤ = H.dist H.source v
    by_contra hne
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (Ne.symm hne)
    have hsome : dm v = some d := (hiff v d).mpr hd.symm
    rw [h] at hsome
    cases hsome

/-- State output of Algorithm 1 (`alg:msrp`, L517–520): the distance from `z_s` to state vertex
`q_{t, e}` computed by Dijkstra's algorithm on `H_s`. -/
noncomputable def msrpStateOutput {n σ : ℕ} (G : AdjDigraph n) (c : ℝ) (L : LandmarkSample n σ)
    (s : Fin n) (i : Fin (allStates G s).length) : ℕ∞ :=
  dijkstraDistMap (auxGraph G c L s) (stateVert G s i)

/-- Complete MSRP query output of Algorithm 1 (`alg:msrp`, L510–522): for any source `s`,
terminal `t`, and failed edge `e = (u, y)`, returns the Dijkstra output `dist_{H_s}(z_s, q_{t, e})`
when `(t, e)` is a state (`e ∈ π(s, t)`), and `dist(s, t)` otherwise (`e ∉ π(s, t)`). -/
noncomputable def msrpOutput {n σ : ℕ} (G : AdjDigraph n) (c : ℝ) (L : LandmarkSample n σ)
    (s t : Fin n) (e : Fin n × Fin n) : ℕ∞ :=
  if (bfs G s).parent e.2 = some e.1 then
    match stateTable G s t e.2 with
    | some i => msrpStateOutput G c L s i
    | none => optDistToENat ((bfs G s).dist t)
  else
    optDistToENat ((bfs G s).dist t)

/-- `msrpStateOutput` equals `(auxGraph G c L s).dist (zVert G s) (stateVert G s i)`. -/
theorem msrpStateOutput_eq_auxGraph_dist {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) (i : Fin (allStates G s).length) :
    msrpStateOutput G c L s i = (auxGraph G c L s).dist (zVert G s) (stateVert G s i) :=
  dijkstraDistMap_eq (auxGraph G c L s) (stateVert G s i)

/-- **Deterministic one-sided error (`arXiv:2608.16615`, Theorem 1, L230 & L577):** For every
landmark sample `L`, source `s`, terminal `t`, and edge `e`, Algorithm 1 never underestimates the
true replacement path distance: `dist_{G \ e}(s, t) ≤ msrpOutput G c L s t e`. -/
theorem msrp_one_sided_error {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c) (hn : 2 ≤ n)
    (hσ : 1 ≤ σ) (L : LandmarkSample n σ) (s t : Fin n) (e : Fin n × Fin n) :
    dist (deleteEdge G.toDigraph e) s t ≤ msrpOutput G c L s t e := by
  unfold msrpOutput
  by_cases hpar : (bfs G s).parent e.2 = some e.1
  · rw [ite_eq_left hpar]
    cases htbl : stateTable G s t e.2 with
    | none =>
      dsimp only
      have hnot_st : ¬ IsState G s t e := fun hst =>
        (stateTable_eq_none_iff G s t e.2).mp htbl hst.head_mem
      rw [optDistToENat_bfs, dist_deleteEdge_eq_of_not_isState G s t e hnot_st]
    | some i =>
      dsimp only
      have hi : (allStates G s)[i] = (t, e.2) := (stateTable_eq_some_iff G s t e.2 i).mp htbl
      have hpu : (bfs G s).parent (allStates G s)[i].2 = some e.1 := by rw [hi]; exact hpar
      have hge := auxGraph_dist_ge G hc hn hσ L s i hpu
      rw [hi] at hge
      rw [msrpStateOutput_eq_auxGraph_dist]
      simpa only [Prod.mk.eta] using hge
  · rw [ite_eq_right hpar]
    have hnot_st : ¬ IsState G s t e := fun hst => hpar hst.parent_eq
    rw [optDistToENat_bfs, dist_deleteEdge_eq_of_not_isState G s t e hnot_st]

/-- **Deterministic exactness under `FarDecompEvent`:** Whenever `L ∈ FarDecompEvent G c S`,
Algorithm 1 outputs the exact replacement path distance `dist_{G \ e}(s, t)` for every source
`s ∈ S`, terminal `t ∈ V`, and edge `e ∈ V × V`. -/
theorem msrp_exact_of_farEvent {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c) (hn : 2 ≤ n)
    {S : Finset (Fin n)} (hS : 1 ≤ S.card) {L : LandmarkSample n S.card}
    (hL : L ∈ FarDecompEvent G c S) {s : Fin n} (hs : s ∈ S) (t : Fin n) (e : Fin n × Fin n) :
    msrpOutput G c L s t e = dist (deleteEdge G.toDigraph e) s t := by
  unfold msrpOutput
  by_cases hpar : (bfs G s).parent e.2 = some e.1
  · rw [ite_eq_left hpar]
    cases htbl : stateTable G s t e.2 with
    | none =>
      dsimp only
      have hnot_st : ¬ IsState G s t e := fun hst =>
        (stateTable_eq_none_iff G s t e.2).mp htbl hst.head_mem
      rw [optDistToENat_bfs, dist_deleteEdge_eq_of_not_isState G s t e hnot_st]
    | some i =>
      dsimp only
      have hi : (allStates G s)[i] = (t, e.2) := (stateTable_eq_some_iff G s t e.2 i).mp htbl
      have hpu : (bfs G s).parent (allStates G s)[i].2 = some e.1 := by rw [hi]; exact hpar
      have heq := auxGraph_dist_eq_of_farEvent G hc hn hS hL hs i hpu
      rw [hi] at heq
      rw [msrpStateOutput_eq_auxGraph_dist]
      simpa only [Prod.mk.eta] using heq
  · rw [ite_eq_right hpar]
    have hnot_st : ¬ IsState G s t e := fun hst => hpar hst.parent_eq
    rw [optDistToENat_bfs, dist_deleteEdge_eq_of_not_isState G s t e hnot_st]

/-! ### Running-Time Model and Lemma 8 (`lem:running-time`) -/

/-- Exact operation-level cost of executing `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on `H` under
priority-queue cost function `pqCharge` (and unit cost per distance-map or graph query). -/
def dijkstraCost (H : ListInstance)
    (pqCharge : IndexedMinPQ.State H.n → IndexedMinPQ.Op H.n → ℕ) : ℕ :=
  (spec H.n (dijkstraParamK H) (dijkstraParamV H)).totalCost (charge pqCharge) (init H)
    ((spec H.n (dijkstraParamK H) (dijkstraParamV H)).clientHistory (init H) (dijkstra H.source))

/-- Concrete binary-heap priority-queue charge: `⌊log₂ N⌋ + 1` per queue operation. -/
def binaryHeapCharge (N : ℕ) : IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ :=
  fun _ _ => Nat.log 2 N + 1

/-- Per-source runtime of Algorithm 1 (`alg:msrp`, L515–521, and Lemma 8 proof, L555–564):
1. BFS from `s`: `(bfs G s).steps`;
2. Enumerating states and building the `n × n` state lookup table: `stateTableWork G s`;
3. Scanning candidate edges of `H_s`: `auxBuildScanWork G c L s`;
4. Initializing adjacency lists and inserting generated edges of `H_s`:
   `auxNumVerts G s + (auxGraph G c L s).m`;
5. Running Dijkstra's algorithm on `H_s`: `dijkstraCost (auxGraph G c L s) (pqCharge _)`;
6. Extracting the output distance for each state: `(allStates G s).length`. -/
noncomputable def msrpSourceRuntime {n σ : ℕ} (G : AdjDigraph n) (c : ℝ) (L : LandmarkSample n σ)
    (pqCharge : ∀ N : ℕ, IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ) (s : Fin n) : ℕ :=
  (bfs G s).steps +
    stateTableWork G s +
    auxBuildScanWork G c L s +
    auxNumVerts G s +
    (auxGraph G c L s).m +
    dijkstraCost (auxGraph G c L s) (pqCharge (auxGraph G c L s).n) +
    (allStates G s).length

/-- Total end-to-end runtime of Algorithm 1 (`alg:msrp`, Lemma 8 proof, L553–566):
1. Landmark sampling draws: `(maxLevel n S.card + 1) * n`;
2. Preprocessing BFS from every sampled landmark: `∑ r ∈ allLandmarks L, (bfs G r).steps`;
3. Per-source auxiliary graph construction, Dijkstra execution, and output extraction over `S`. -/
noncomputable def msrpRuntime {n : ℕ} (G : AdjDigraph n) (c : ℝ) (S : Finset (Fin n))
    (L : LandmarkSample n S.card)
    (pqCharge : ∀ N : ℕ, IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ) : ℕ :=
  (maxLevel n S.card + 1) * n +
    (∑ r ∈ allLandmarks L, (bfs G r).steps) +
    (∑ s ∈ S, msrpSourceRuntime G c L pqCharge s)

/-- Constant factor in Lemma 7 (`lem:edge-count`) depending only on `c`. -/
noncomputable def auxEdgeConst (c : ℝ) : ℝ :=
  1 + (c + 6) + 2 * (c + 6) * (3 * c + 7)

/-- Constant factor in Lemma 8 (`lem:running-time`) and Theorem 1 (`thm:main`) depending only on
`c` and the priority-queue constant `C_pq`. -/
noncomputable def runtimeConst (c : ℝ) (C_pq : ℕ) : ℝ :=
  2 + 4 * (3 * c + 7) + 9 + 2 * auxEdgeConst c +
    4 * (3 * (C_pq : ℝ) + 4) * (auxEdgeConst c + 1)

/-- `runtimeConst c C_pq` is strictly positive whenever `0 ≤ c`. -/
theorem runtimeConst_pos {c : ℝ} (hc : 0 ≤ c) (C_pq : ℕ) : 0 < runtimeConst c C_pq := by
  unfold runtimeConst auxEdgeConst
  positivity

/-- Helper: `dijkstraCost H pqCharge ≤ (3 * C_pq + 4) * (H.m + 1) * (Nat.log 2 H.n + 1)` whenever
every queue operation costs at most `C_pq * (Nat.log 2 H.n + 1)`. -/
private theorem dijkstraCost_le_of_log_charge (H : ListInstance)
    (pqCharge : IndexedMinPQ.State H.n → IndexedMinPQ.Op H.n → ℕ) {C_pq : ℕ}
    (hpq : ∀ q o, pqCharge q o ≤ C_pq * (Nat.log 2 H.n + 1)) :
    dijkstraCost H pqCharge ≤ (3 * C_pq + 4) * (H.m + 1) * (Nat.log 2 H.n + 1) := by
  let qMax : ℕ := C_pq * (Nat.log 2 H.n + 1)
  let rate : OpKind → ℕ
    | .insert => qMax
    | .extractMin => qMax
    | .decreaseKey => qMax
    | .inspect => 0
    | .distance => 1
    | .graph => 1
  have hcost : ∀ (s : (spec H.n (dijkstraParamK H) (dijkstraParamV H)).State)
      (o : (spec H.n (dijkstraParamK H) (dijkstraParamV H)).Op),
      kind o ≠ .inspect → charge pqCharge s o ≤ rate (kind o) := by
    intro s o ho
    rcases o with (_ | _ | _ | _ | _) | (_ | _)
    · exact absurd rfl ho
    · exact absurd rfl ho
    · exact hpq s.1 _
    · exact hpq s.1 _
    · exact hpq s.1 _
    · exact le_rfl
    · exact le_rfl
  have htot := totalCost_dijkstra_le (K := dijkstraParamK H) (V := dijkstraParamV H)
    H le_rfl (Nat.lt_succ_self _) (charge pqCharge) rate hcost
  have hrb : rateBound rate H.n H.m ≤
      (H.m + 1) * qMax + (H.m + 2) * qMax + H.m * qMax + (2 * H.m + 1) * 1 + (2 * H.m + 1) * 1 :=
    min_le_right _ _
  have hstep1 : dijkstraCost H pqCharge ≤ 3 * (H.m + 1) * qMax + 4 * (H.m + 1) := by
    unfold dijkstraCost
    have hlin : (H.m + 1) * qMax + (H.m + 2) * qMax + H.m * qMax +
        (2 * H.m + 1) * 1 + (2 * H.m + 1) * 1 ≤ 3 * (H.m + 1) * qMax + 4 * (H.m + 1) := by
      nlinarith
    exact (htot.trans hrb).trans hlin
  have hlog_ge1 : 1 ≤ Nat.log 2 H.n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h4 : 4 * (H.m + 1) ≤ 4 * (H.m + 1) * (Nat.log 2 H.n + 1) :=
    Nat.le_mul_of_pos_right _ hlog_ge1
  have h3 : 3 * (H.m + 1) * qMax = 3 * C_pq * (H.m + 1) * (Nat.log 2 H.n + 1) := by
    dsimp only [qMax]; ring
  calc
    dijkstraCost H pqCharge ≤ 3 * (H.m + 1) * qMax + 4 * (H.m + 1) := hstep1
    _ ≤ 3 * C_pq * (H.m + 1) * (Nat.log 2 H.n + 1) + 4 * (H.m + 1) * (Nat.log 2 H.n + 1) := by
      rw [h3]; exact Nat.add_le_add_left h4 _
    _ = (3 * C_pq + 4) * (H.m + 1) * (Nat.log 2 H.n + 1) := by ring

/-- Helper: `⌊log₂ (auxNumVerts G s)⌋ + 1 ≤ 4 * log₂ n` for `n ≥ 2`. -/
private theorem natLog_auxNumVerts_add_one_le {n : ℕ} (G : AdjDigraph n) (hn : 2 ≤ n) (s : Fin n) :
    ((Nat.log 2 (auxNumVerts G s) + 1 : ℕ) : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
  have hpos : 1 ≤ auxNumVerts G s := Nat.succ_le_of_lt (Fin.pos (zVert G s))
  have hle_sq : auxNumVerts G s ≤ 2 * (n * n) := by
    have h1 := auxNumVerts_le G s
    have h2 : 1 ≤ n * n := by nlinarith
    omega
  have hpow_nat : 2 ^ Nat.log 2 (auxNumVerts G s) ≤ 2 * (n * n) :=
    (Nat.pow_log_le_self 2 (by omega)).trans hle_sq
  have hpow_real : (2 : ℝ) ^ Nat.log 2 (auxNumVerts G s) ≤ 2 * (n : ℝ) ^ 2 := by
    have hcast : ((2 ^ Nat.log 2 (auxNumVerts G s) : ℕ) : ℝ) ≤ ((2 * (n * n) : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, sq] using hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hlog_le : (Nat.log 2 (auxNumVerts G s) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) ^ 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) h2n2_pos, Real.rpow_natCast]
    exact hpow_real
  have hlog_eq : Real.logb 2 (2 * (n : ℝ) ^ 2) = 1 + 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow]
    norm_num
  have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  push_cast
  linarith

/-- Helper: per-source runtime bound under `L ∈ LandmarkSizeEvent c n σ`. -/
private theorem msrpSourceRuntime_le_of_sizeEvent {n σ : ℕ} (G : AdjDigraph n) {c : ℝ}
    (hc : 0 ≤ c) (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hσn : σ ≤ n) {L : LandmarkSample n σ}
    (hL : L ∈ LandmarkSizeEvent c n σ)
    (pqCharge : ∀ N : ℕ, IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ) {C_pq : ℕ}
    (hpq : ∀ N q o, pqCharge N q o ≤ C_pq * (Nat.log 2 N + 1)) (s : Fin n) :
    (msrpSourceRuntime G c L pqCharge s : ℝ) ≤
      (9 + 2 * auxEdgeConst c + 4 * (3 * (C_pq : ℝ) + 4) * (auxEdgeConst c + 1)) *
        ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 4 := by
  set B : ℝ := (G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2
  set lg : ℝ := Real.logb 2 (n : ℝ)
  set A : ℝ := auxEdgeConst c
  have hlg1 : 1 ≤ lg := one_le_logb_two hn
  have hlg3 : 1 ≤ lg ^ 3 := by
    have hsq : 1 ≤ lg ^ 2 := by nlinarith
    nlinarith
  have hlg4 : 1 ≤ lg ^ 4 := by
    have h3 : 1 ≤ lg ^ 3 := hlg3
    nlinarith
  have hlg3_le4 : lg ^ 3 ≤ lg ^ 4 := by
    have : 0 ≤ lg ^ 3 := by positivity
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (σ : ℝ)) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    rw [one_le_div hσ_pos]
    exact_mod_cast hσn
  have hm_le : (G.numEdges : ℝ) ≤ (G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hsqrt_ge1
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have h1_le_nsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hB_ge_nsq : (n : ℝ) ^ 2 ≤ B := by
    have : 0 ≤ (G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) := by positivity
    dsimp only [B]; linarith
  have hB_ge1 : (1 : ℝ) ≤ B := h1_le_nsq.trans hB_ge_nsq
  have hB_nonneg : 0 ≤ B := by linarith
  have hA_nonneg : 0 ≤ A := by dsimp only [A, auxEdgeConst]; positivity
  -- Bound each of the 7 additive pieces in `msrpSourceRuntime`.
  have hbfs : ((bfs G s).steps : ℝ) ≤ 2 * B * lg ^ 4 := by
    have h1 : ((bfs G s).steps : ℝ) ≤ 2 * (n : ℝ) + (G.numEdges : ℝ) := by
      exact_mod_cast bfs_steps_le G s
    have h2 : 2 * (n : ℝ) + (G.numEdges : ℝ) ≤ 2 * B := by dsimp only [B]; linarith
    have h3 : 2 * B ≤ 2 * B * lg ^ 4 := by nlinarith
    linarith
  have htbl : (stateTableWork G s : ℝ) ≤ 4 * B * lg ^ 4 := by
    have h1 : (stateTableWork G s : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have := stateTableWork_le G s
      have hcast : (stateTableWork G s : ℝ) ≤ ((4 * (n * n) : ℕ) : ℝ) := by exact_mod_cast this
      simpa only [Nat.cast_mul, Nat.cast_ofNat, sq] using hcast
    nlinarith
  have hscan3 : (auxBuildScanWork G c L s : ℝ) ≤ A * B * lg ^ 3 :=
    auxBuildScanWork_le_of_sizeEvent G hc hn hσ hσn hL s
  have hscan : (auxBuildScanWork G c L s : ℝ) ≤ A * B * lg ^ 4 := by
    have hAB : 0 ≤ A * B := mul_nonneg hA_nonneg hB_nonneg
    calc
      (auxBuildScanWork G c L s : ℝ) ≤ A * B * lg ^ 3 := hscan3
      _ ≤ A * B * lg ^ 4 := mul_le_mul_of_nonneg_left hlg3_le4 hAB
  have hm3 : ((auxGraph G c L s).m : ℝ) ≤ A * B * lg ^ 3 :=
    (Nat.cast_le.mpr (auxGraph_m_le_scanWork G c L s)).trans hscan3
  have hm4 : ((auxGraph G c L s).m : ℝ) ≤ A * B * lg ^ 4 :=
    (Nat.cast_le.mpr (auxGraph_m_le_scanWork G c L s)).trans hscan
  have hverts : (auxNumVerts G s : ℝ) ≤ 2 * B * lg ^ 4 := by
    have h1 : (auxNumVerts G s : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      have hcast : (auxNumVerts G s : ℝ) ≤ ((n * n + 1 : ℕ) : ℝ) := by
        exact_mod_cast auxNumVerts_le G s
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, sq] using hcast
    nlinarith
  have hstates : ((allStates G s).length : ℝ) ≤ 1 * B * lg ^ 4 := by
    have hnat : (allStates G s).length ≤ n * n :=
      (length_allStates_le G s).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have h1 : ((allStates G s).length : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hcast : ((allStates G s).length : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul, sq] using hcast
    nlinarith
  have hdijk : (dijkstraCost (auxGraph G c L s) (pqCharge (auxGraph G c L s).n) : ℝ) ≤
      4 * (3 * (C_pq : ℝ) + 4) * (A + 1) * B * lg ^ 4 := by
    have hd_nat := dijkstraCost_le_of_log_charge (auxGraph G c L s)
      (pqCharge (auxGraph G c L s).n) (hpq (auxGraph G c L s).n)
    have hd_real : (dijkstraCost (auxGraph G c L s) (pqCharge (auxGraph G c L s).n) : ℝ) ≤
        (3 * (C_pq : ℝ) + 4) * (((auxGraph G c L s).m : ℝ) + 1) *
          ((Nat.log 2 (auxNumVerts G s) + 1 : ℕ) : ℝ) := by
      have hcast : (dijkstraCost (auxGraph G c L s) (pqCharge (auxGraph G c L s).n) : ℝ) ≤
          (((3 * C_pq + 4) * ((auxGraph G c L s).m + 1) *
            (Nat.log 2 (auxNumVerts G s) + 1) : ℕ) : ℝ) := by exact_mod_cast hd_nat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hcast
    have hm1_le : ((auxGraph G c L s).m : ℝ) + 1 ≤ (A + 1) * B * lg ^ 3 := by
      have h1B : (1 : ℝ) ≤ B * lg ^ 3 := by nlinarith
      linarith
    have hlog_le : ((Nat.log 2 (auxNumVerts G s) + 1 : ℕ) : ℝ) ≤ 4 * lg :=
      natLog_auxNumVerts_add_one_le G hn s
    have hC_nonneg : 0 ≤ 3 * (C_pq : ℝ) + 4 := by positivity
    calc
      (dijkstraCost (auxGraph G c L s) (pqCharge (auxGraph G c L s).n) : ℝ)
          ≤ (3 * (C_pq : ℝ) + 4) * (((auxGraph G c L s).m : ℝ) + 1) *
              ((Nat.log 2 (auxNumVerts G s) + 1 : ℕ) : ℝ) := hd_real
      _ ≤ (3 * (C_pq : ℝ) + 4) * ((A + 1) * B * lg ^ 3) * (4 * lg) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hm1_le hC_nonneg) hlog_le
              (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (3 * (C_pq : ℝ) + 4) * (A + 1) * B * lg ^ 4 := by ring
  have hunfold : (msrpSourceRuntime G c L pqCharge s : ℝ) =
      ((bfs G s).steps : ℝ) + (stateTableWork G s : ℝ) + (auxBuildScanWork G c L s : ℝ) +
      (auxNumVerts G s : ℝ) + ((auxGraph G c L s).m : ℝ) +
      (dijkstraCost (auxGraph G c L s) (pqCharge (auxGraph G c L s).n) : ℝ) +
      ((allStates G s).length : ℝ) := by
    unfold msrpSourceRuntime
    push_cast
    rfl
  rw [hunfold]
  linarith

/-- **Lemma 8 deterministic bound under `LandmarkSizeEvent` (`lem:running-time`,
`arXiv:2608.16615`, L548–567):** Whenever `L ∈ LandmarkSizeEvent c n S.card` and every priority
queue operation costs at most `C_pq · (⌊log₂ N⌋ + 1)`, the total running time of Algorithm 1 is
at most `runtimeConst c C_pq · (m √(σ n) + σ n²) · (log₂ n)⁴ = Õ(m √(σ n) + σ n²)`. -/
theorem msrp_running_time_of_sizeEvent {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : 1 ≤ S.card) {L : LandmarkSample n S.card}
    (hL : L ∈ LandmarkSizeEvent c n S.card)
    (pqCharge : ∀ N : ℕ, IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ) {C_pq : ℕ}
    (hpq : ∀ N q o, pqCharge N q o ≤ C_pq * (Nat.log 2 N + 1)) :
    (msrpRuntime G c S L pqCharge : ℝ) ≤
      runtimeConst c C_pq *
        ((G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) + (S.card : ℝ) * (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 4 := by
  have hσn : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  set T : ℝ := (G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) + (S.card : ℝ) * (n : ℝ) ^ 2
  set lg : ℝ := Real.logb 2 (n : ℝ)
  have hlg1 : 1 ≤ lg := one_le_logb_two hn
  have hlg4 : 1 ≤ lg ^ 4 := by
    have h2 : 1 ≤ lg ^ 2 := by nlinarith
    nlinarith
  have hlg_le4 : lg ≤ lg ^ 4 := by
    have h3 : 1 ≤ lg ^ 3 := by
      have h2 : 1 ≤ lg ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσ_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hσ_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hT_nonneg : 0 ≤ T := by dsimp only [T]; positivity
  -- Phase 1: Landmark sampling draws `(maxLevel + 1) * n ≤ 2 * T * lg⁴`.
  have hphase1 : (((maxLevel n S.card + 1) * n : ℕ) : ℝ) ≤ 2 * T * lg ^ 4 := by
    have hlev : ((maxLevel n S.card + 1 : ℕ) : ℝ) ≤ 2 * lg :=
      maxLevel_add_one_le_two_mul_logb hn hS hσn
    have hn_le_T : (n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ (S.card : ℝ) * (n : ℝ) ^ 2 := by nlinarith
      have h2 : 0 ≤ (G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) := by positivity
      dsimp only [T]; linarith
    have hcast : (((maxLevel n S.card + 1) * n : ℕ) : ℝ) =
        ((maxLevel n S.card + 1 : ℕ) : ℝ) * (n : ℝ) := by
      push_cast; rfl
    rw [hcast]
    calc
      ((maxLevel n S.card + 1 : ℕ) : ℝ) * (n : ℝ) ≤ (2 * lg) * T :=
        mul_le_mul hlev hn_le_T hn_pos.le (by positivity)
      _ = 2 * T * lg := by ring
      _ ≤ 2 * T * lg ^ 4 := by
        have : 0 ≤ 2 * T := by linarith
        exact mul_le_mul_of_nonneg_left hlg_le4 this
  -- Phase 2: Preprocessing BFS from all sampled landmarks `≤ 4 * (3 * c + 7) * T * lg⁴`.
  have hphase2 : ((∑ r ∈ allLandmarks L, (bfs G r).steps : ℕ) : ℝ) ≤
      4 * (3 * c + 7) * T * lg ^ 4 := by
    have hsum_nat : (∑ r ∈ allLandmarks L, (bfs G r).steps) ≤
        (allLandmarks L).card * (2 * n + G.numEdges) := by
      calc
        (∑ r ∈ allLandmarks L, (bfs G r).steps)
            ≤ ∑ _r ∈ allLandmarks L, (2 * n + G.numEdges) :=
              Finset.sum_le_sum fun r _ => bfs_steps_le G r
        _ = (allLandmarks L).card * (2 * n + G.numEdges) := by
              simp [Finset.sum_const, smul_eq_mul]
    have hsum_real : ((∑ r ∈ allLandmarks L, (bfs G r).steps : ℕ) : ℝ) ≤
        ((allLandmarks L).card : ℝ) * (2 * (n : ℝ) + (G.numEdges : ℝ)) := by
      have hcast : ((∑ r ∈ allLandmarks L, (bfs G r).steps : ℕ) : ℝ) ≤
          (((allLandmarks L).card * (2 * n + G.numEdges) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hcast
    have hcard := card_allLandmarks_le_of_sizeEvent hc hn hL
    have hsqrt_le : Real.sqrt ((S.card : ℝ) * (n : ℝ)) ≤ (S.card : ℝ) * (n : ℝ) := by
      have hsn_ge1 : (1 : ℝ) ≤ (S.card : ℝ) * (n : ℝ) := by nlinarith
      have hsq : (S.card : ℝ) * (n : ℝ) ≤ ((S.card : ℝ) * (n : ℝ)) ^ 2 := by nlinarith
      calc
        Real.sqrt ((S.card : ℝ) * (n : ℝ)) ≤ Real.sqrt (((S.card : ℝ) * (n : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
        _ = (S.card : ℝ) * (n : ℝ) := Real.sqrt_sq (by positivity)
    have hn_sqrt_le :
        (n : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) ≤ (S.card : ℝ) * (n : ℝ) ^ 2 := by
      calc
        (n : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) ≤ (n : ℝ) * ((S.card : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hn_pos.le
        _ = (S.card : ℝ) * (n : ℝ) ^ 2 := by ring
    have h2T :
        Real.sqrt ((S.card : ℝ) * (n : ℝ)) * (2 * (n : ℝ) + (G.numEdges : ℝ)) ≤ 2 * T := by
      have hm_nonneg : 0 ≤ (G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) := by positivity
      dsimp only [T]
      nlinarith
    have h3c_nonneg : 0 ≤ 2 * (3 * c + 7) := by positivity
    calc
      ((∑ r ∈ allLandmarks L, (bfs G r).steps : ℕ) : ℝ)
          ≤ ((allLandmarks L).card : ℝ) * (2 * (n : ℝ) + (G.numEdges : ℝ)) := hsum_real
      _ ≤ (2 * (3 * c + 7) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) * lg) *
            (2 * (n : ℝ) + (G.numEdges : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (3 * c + 7) *
            (Real.sqrt ((S.card : ℝ) * (n : ℝ)) * (2 * (n : ℝ) + (G.numEdges : ℝ))) * lg := by ring
      _ ≤ 2 * (3 * c + 7) * (2 * T) * lg :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2T h3c_nonneg) (by linarith)
      _ = 4 * (3 * c + 7) * T * lg := by ring
      _ ≤ 4 * (3 * c + 7) * T * lg ^ 4 :=
            mul_le_mul_of_nonneg_left hlg_le4 (by positivity)
  -- Phase 3: Per-source auxiliary graph construction + Dijkstra over `s ∈ S`.
  have hphase3 : ((∑ s ∈ S, msrpSourceRuntime G c L pqCharge s : ℕ) : ℝ) ≤
      (9 + 2 * auxEdgeConst c + 4 * (3 * (C_pq : ℝ) + 4) * (auxEdgeConst c + 1)) *
        T * lg ^ 4 := by
    set C_src : ℝ := 9 + 2 * auxEdgeConst c + 4 * (3 * (C_pq : ℝ) + 4) * (auxEdgeConst c + 1)
    have hσ_sqrt :
        (S.card : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) = Real.sqrt ((S.card : ℝ) * (n : ℝ)) := by
      calc
        (S.card : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ))
            = Real.sqrt ((S.card : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) := by
              rw [Real.sqrt_sq hσ_pos.le]
        _ = Real.sqrt ((S.card : ℝ) ^ 2 * ((n : ℝ) / (S.card : ℝ))) :=
              (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((S.card : ℝ) * (n : ℝ)) := by congr 1; field_simp
    have hσB :
        (S.card : ℝ) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) + (n : ℝ) ^ 2) =
          T := by
      dsimp only [T]
      calc
        (S.card : ℝ) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) + (n : ℝ) ^ 2)
            = (G.numEdges : ℝ) * ((S.card : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ))) +
                (S.card : ℝ) * (n : ℝ) ^ 2 := by ring
        _ = (G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) + (S.card : ℝ) * (n : ℝ) ^ 2 := by
              rw [hσ_sqrt]
    calc
      ((∑ s ∈ S, msrpSourceRuntime G c L pqCharge s : ℕ) : ℝ)
          = ∑ s ∈ S, (msrpSourceRuntime G c L pqCharge s : ℝ) := by push_cast; rfl
      _ ≤ ∑ _s ∈ S, C_src *
            ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) + (n : ℝ) ^ 2) * lg ^ 4 :=
            Finset.sum_le_sum fun s _ =>
              msrpSourceRuntime_le_of_sizeEvent G hc hn hS hσn hL pqCharge hpq s
      _ = (S.card : ℝ) * (C_src *
            ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) + (n : ℝ) ^ 2) * lg ^ 4) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = C_src * ((S.card : ℝ) *
            ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) + (n : ℝ) ^ 2)) *
            lg ^ 4 := by ring
      _ = C_src * T * lg ^ 4 := by rw [hσB]
  -- Combine all three phases.
  have hunfold : (msrpRuntime G c S L pqCharge : ℝ) =
      (((maxLevel n S.card + 1) * n : ℕ) : ℝ) +
      ((∑ r ∈ allLandmarks L, (bfs G r).steps : ℕ) : ℝ) +
      ((∑ s ∈ S, msrpSourceRuntime G c L pqCharge s : ℕ) : ℝ) := by
    unfold msrpRuntime
    push_cast
    rfl
  rw [hunfold]
  unfold runtimeConst
  linarith

/-- **Lemma 8 (`lem:running-time`, `arXiv:2608.16615`, L548–550):** With probability at least
`1 - n^{-(c+1)}` (and hence `≥ 1 - n^{-c}`), Algorithm 1 runs in time
`O((m √(σ n) + σ n²) (log₂ n)⁴) = Õ(m √(σ n) + σ n²)`. -/
theorem msrp_running_time_whp {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c) (hn : 2 ≤ n)
    (S : Finset (Fin n)) (hS : 1 ≤ S.card)
    (pqCharge : ∀ N : ℕ, IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ) {C_pq : ℕ}
    (hpq : ∀ N q o, pqCharge N q o ≤ C_pq * (Nat.log 2 N + 1)) :
    1 - (n : ℝ) ^ (-(c + 1)) ≤
      ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
        {L | (msrpRuntime G c S L pqCharge : ℝ) ≤
          runtimeConst c C_pq *
            ((G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) + (S.card : ℝ) * (n : ℝ) ^ 2) *
            (Real.logb 2 (n : ℝ)) ^ 4}).toReal :=
  (landmark_size_whp hc hn hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).trans
    (toOuterMeasure_toReal_mono _ fun _ hL =>
      msrp_running_time_of_sizeEvent G hc hn hS hL pqCharge hpq)

/-! ### Theorem 1 (`thm:main`): Main Theorem -/

/-- **Theorem 1 (`thm:main`, `arXiv:2608.16615`, L228–231 & L572–578):** For every confidence
parameter `c ≥ 0` and priority-queue log-overhead constant `C_pq`, there exists a universal
constant `C > 0` (independent of `G, n, m, S, σ`) such that for every `n ≥ 2`, every unweighted
directed graph `G` on `n` vertices, every nonempty source set `S ⊆ V`, and every priority queue
charging at most `C_pq · (⌊log₂ N⌋ + 1)` per queue operation, Algorithm 1 (`alg:msrp`):
1. has **deterministic one-sided error**: for every landmark sample `L`, source `s`, terminal `t`,
   and edge `e`, `dist_{G \ e}(s, t) ≤ msrpOutput G c L s t e`;
2. **simultaneously** outputs exact replacement path distances for all `s ∈ S`, `t ∈ V`, and
   `e ∈ V × V` and runs in at most `C · (m √(σ n) + σ n²) · (log₂ n)⁴ = Õ(m √(σ n) + σ n²)`
   time with probability at least `1 - n^{-c}`. -/
theorem msrp_main_theorem {c : ℝ} (hc : 0 ≤ c) (C_pq : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (G : AdjDigraph n) (S : Finset (Fin n)) (hS : 1 ≤ S.card)
        (pqCharge : ∀ N : ℕ, IndexedMinPQ.State N → IndexedMinPQ.Op N → ℕ),
        (∀ N q o, pqCharge N q o ≤ C_pq * (Nat.log 2 N + 1)) →
        (∀ (L : LandmarkSample n S.card) (s t : Fin n) (e : Fin n × Fin n),
          dist (deleteEdge G.toDigraph e) s t ≤ msrpOutput G c L s t e) ∧
        1 - (n : ℝ) ^ (-c) ≤
          ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
            {L | (∀ s ∈ S, ∀ (t : Fin n) (e : Fin n × Fin n),
                    msrpOutput G c L s t e = dist (deleteEdge G.toDigraph e) s t) ∧
                 (msrpRuntime G c S L pqCharge : ℝ) ≤
                   C * ((G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) +
                     (S.card : ℝ) * (n : ℝ) ^ 2) * (Real.logb 2 (n : ℝ)) ^ 4}).toReal := by
  refine ⟨runtimeConst c C_pq, runtimeConst_pos hc C_pq, ?_⟩
  intro n hn G S hS pqCharge hpq
  have hσn : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  refine ⟨fun L s t e => msrp_one_sided_error G hc hn hS L s t e, ?_⟩
  set p := landmarkPMF n S.card hS hσn
  set E₁ := LandmarkSizeEvent c n S.card
  set E₂ := FarDecompEvent G c S
  have hfail_union : (p.toOuterMeasure (E₁ ∩ E₂)ᶜ).toReal ≤ (n : ℝ) ^ (-c) := by
    have hcompl : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
    rw [hcompl]
    have hle_enn : p.toOuterMeasure (E₁ᶜ ∪ E₂ᶜ) ≤
        p.toOuterMeasure E₁ᶜ + p.toOuterMeasure E₂ᶜ :=
      MeasureTheory.measure_union_le E₁ᶜ E₂ᶜ
    have hne_top (A : Set (LandmarkSample n S.card)) : p.toOuterMeasure A ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
      exact p.toOuterMeasure.mono (Set.subset_univ A)
    have hle_real : (p.toOuterMeasure (E₁ᶜ ∪ E₂ᶜ)).toReal ≤
        (p.toOuterMeasure E₁ᶜ).toReal + (p.toOuterMeasure E₂ᶜ).toReal :=
      ENNReal.toReal_le_add hle_enn (hne_top E₁ᶜ) (hne_top E₂ᶜ)
    have hf1 : (p.toOuterMeasure E₁ᶜ).toReal ≤ (n : ℝ) ^ (-(c + 1)) :=
      landmark_size_fail_le hc hn hS hσn
    have hf2 : (p.toOuterMeasure E₂ᶜ).toReal ≤ (n : ℝ) ^ (-(c + 1)) :=
      far_decomp_fail_le G hc hn S hS
    have h2 : 2 * (n : ℝ) ^ (-(c + 1)) ≤ (n : ℝ) ^ (-c) := two_mul_rpow_neg_add_one_le hn
    linarith
  have hgood : 1 - (n : ℝ) ^ (-c) ≤ (p.toOuterMeasure (E₁ ∩ E₂)).toReal :=
    one_sub_le_toOuterMeasure_toReal_of_compl p (E₁ ∩ E₂) hfail_union
  refine hgood.trans (toOuterMeasure_toReal_mono p fun L hL => ?_)
  exact ⟨fun s hs t e => msrp_exact_of_farEvent G hc hn hS hL.2 hs t e,
    msrp_running_time_of_sizeEvent G hc hn hS hL.1 pqCharge hpq⟩

/-- **Theorem 1 (`thm:main`) instantiated with a binary-heap priority queue (`C_pq = 1`).** -/
theorem msrp_main_theorem_binaryHeap {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (G : AdjDigraph n) (S : Finset (Fin n)) (hS : 1 ≤ S.card),
        (∀ (L : LandmarkSample n S.card) (s t : Fin n) (e : Fin n × Fin n),
          dist (deleteEdge G.toDigraph e) s t ≤ msrpOutput G c L s t e) ∧
        1 - (n : ℝ) ^ (-c) ≤
          ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
            {L | (∀ s ∈ S, ∀ (t : Fin n) (e : Fin n × Fin n),
                    msrpOutput G c L s t e = dist (deleteEdge G.toDigraph e) s t) ∧
                 (msrpRuntime G c S L binaryHeapCharge : ℝ) ≤
                   C * ((G.numEdges : ℝ) * Real.sqrt ((S.card : ℝ) * (n : ℝ)) +
                     (S.card : ℝ) * (n : ℝ) ^ 2) * (Real.logb 2 (n : ℝ)) ^ 4}).toReal := by
  obtain ⟨C, hC_pos, hmain⟩ := msrp_main_theorem hc 1
  refine ⟨C, hC_pos, fun hn G S hS => hmain hn G S hS binaryHeapCharge ?_⟩
  intro N q o
  simp [binaryHeapCharge]

/-! ### Joint Non-Vacuity Intended-Domain Witness -/

/-- Concrete 4-vertex loopless directed graph with 4 arcs `0 → 1`, `0 → 2`, `1 → 3`, `2 → 1`:
- Shortest path `0 → 1 → 3` has length `2`;
- Deleting `(0, 1)` forces the finite detour `0 → 2 → 1 → 3` of length `3`;
- Deleting cut edge `(1, 3)` disconnects `0` from `3` (replacement distance `⊤`). -/
def witnessDigraph : AdjDigraph 4 where
  outAdj := ![([1, 2] : List (Fin 4)), [3], [1], []]
  inAdj := ![(([] : List (Fin 4))), [0, 2], [0], [1]]
  outAdj_nodup := fun u => by fin_cases u <;> decide
  inAdj_nodup := fun v => by fin_cases v <;> decide
  mem_inAdj_iff := fun u v => by fin_cases u <;> fin_cases v <;> decide

/-- Concrete multi-source set `S = {0, 2}` (`σ = 2`, strictly between `1` and `n = 4`). -/
def witnessSources : Finset (Fin 4) := {0, 2}

/-- Joint non-vacuity witness on intended-domain objects: `witnessDigraph` is a loopless,
genuinely directed 4-vertex, 4-edge graph with 2 sources exhibiting both a strict finite
replacement detour (`2 < 3 < ⊤`) and a disconnected edge failure (`⊤`), and Theorem 1
(`msrp_main_theorem_binaryHeap`) applies with positive success probability (`≥ 3/4`). -/
theorem witness_joint_nonvacuity :
    witnessDigraph.numEdges = 4 ∧
    witnessSources.card = 2 ∧
    (∀ u : Fin 4, ¬ witnessDigraph.toDigraph.Adj u u) ∧
    (witnessDigraph.toDigraph.Adj 0 1 ∧ ¬ witnessDigraph.toDigraph.Adj 1 0) ∧
    dist witnessDigraph.toDigraph 0 3 = 2 ∧
    dist (deleteEdge witnessDigraph.toDigraph (0, 1)) 0 3 = 3 ∧
    dist (deleteEdge witnessDigraph.toDigraph (1, 3)) 0 3 = ⊤ ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ (L : LandmarkSample 4 witnessSources.card) (s t : Fin 4) (e : Fin 4 × Fin 4),
        dist (deleteEdge witnessDigraph.toDigraph e) s t ≤
          msrpOutput witnessDigraph 1 L s t e) ∧
      (3 / 4 : ℝ) ≤
        ((landmarkPMF 4 witnessSources.card (by decide) (by decide)).toOuterMeasure
          {L | (∀ s ∈ witnessSources, ∀ (t : Fin 4) (e : Fin 4 × Fin 4),
                  msrpOutput witnessDigraph 1 L s t e =
                    dist (deleteEdge witnessDigraph.toDigraph e) s t) ∧
               (msrpRuntime witnessDigraph 1 witnessSources L binaryHeapCharge : ℝ) ≤
                 C * ((witnessDigraph.numEdges : ℝ) *
                     Real.sqrt ((witnessSources.card : ℝ) * (4 : ℝ)) +
                   (witnessSources.card : ℝ) * (4 : ℝ) ^ 2) *
                   (Real.logb 2 (4 : ℝ)) ^ 4}).toReal := by
  have hnum : witnessDigraph.numEdges = 4 := by
    rw [AdjDigraph.numEdges_eq_sum]
    decide
  have hcard : witnessSources.card = 2 := by decide
  have hloopless : ∀ u : Fin 4, ¬ witnessDigraph.toDigraph.Adj u u := by
    intro u
    rw [AdjDigraph.toDigraph_adj]
    fin_cases u <;> decide
  have hasym : witnessDigraph.toDigraph.Adj 0 1 ∧ ¬ witnessDigraph.toDigraph.Adj 1 0 := by
    rw [AdjDigraph.toDigraph_adj, AdjDigraph.toDigraph_adj]
    decide
  have hadj01 : witnessDigraph.toDigraph.Adj 0 1 := hasym.1
  have hadj02 : witnessDigraph.toDigraph.Adj 0 2 := by
    rw [AdjDigraph.toDigraph_adj]; decide
  have hadj21 : witnessDigraph.toDigraph.Adj 2 1 := by
    rw [AdjDigraph.toDigraph_adj]; decide
  have hadj13 : witnessDigraph.toDigraph.Adj 1 3 := by
    rw [AdjDigraph.toDigraph_adj]; decide
  have hdist03 : dist witnessDigraph.toDigraph 0 3 = 2 := by
    apply le_antisymm
    · exact dist_le_length (Walk.cons hadj01 (Walk.cons hadj13 Walk.nil))
    · cases hd : dist witnessDigraph.toDigraph 0 3 using ENat.recTopCoe with
      | top => simp
      | coe d =>
        obtain ⟨w, hw⟩ := exists_walk_of_dist_eq hd
        cases w with
        | cons h1 w1 =>
          cases w1 with
          | nil =>
            rw [AdjDigraph.toDigraph_adj] at h1
            exact absurd h1 (by decide)
          | cons h2 w2 =>
            simp only [Walk.length_cons] at hw
            exact_mod_cast (show 2 ≤ d by omega)
  have hdist_del01 : dist (deleteEdge witnessDigraph.toDigraph (0, 1)) 0 3 = 3 := by
    have h02' : (deleteEdge witnessDigraph.toDigraph (0, 1)).Adj 0 2 := ⟨hadj02, by decide⟩
    have h21' : (deleteEdge witnessDigraph.toDigraph (0, 1)).Adj 2 1 := ⟨hadj21, by decide⟩
    have h13' : (deleteEdge witnessDigraph.toDigraph (0, 1)).Adj 1 3 := ⟨hadj13, by decide⟩
    apply le_antisymm
    · exact dist_le_length (Walk.cons h02' (Walk.cons h21' (Walk.cons h13' Walk.nil)))
    · cases hd : dist (deleteEdge witnessDigraph.toDigraph (0, 1)) 0 3 using ENat.recTopCoe with
      | top => simp
      | coe d =>
        obtain ⟨w, hw⟩ := exists_walk_of_dist_eq hd
        cases w with
        | cons h1 w1 =>
          rename_i v₁
          have hv1 : v₁ = 2 := by
            rcases h1 with ⟨ha, hne⟩
            rw [AdjDigraph.toDigraph_adj] at ha
            fin_cases v₁
            · exact absurd ha (by decide)
            · exact absurd rfl hne
            · rfl
            · exact absurd ha (by decide)
          subst hv1
          cases w1 with
          | cons h2 w2 =>
            rename_i v₂
            have hv2 : v₂ = 1 := by
              rcases h2 with ⟨ha, _⟩
              rw [AdjDigraph.toDigraph_adj] at ha
              fin_cases v₂
              · exact absurd ha (by decide)
              · rfl
              · exact absurd ha (by decide)
              · exact absurd ha (by decide)
            subst hv2
            cases w2 with
            | cons h3 w3 =>
              simp only [Walk.length_cons] at hw
              exact_mod_cast (show 3 ≤ d by omega)
  have hdist_del13 : dist (deleteEdge witnessDigraph.toDigraph (1, 3)) 0 3 = ⊤ := by
    refine dist_eq_top_iff.mpr ⟨fun w => ?_⟩
    have hno_in : ∀ u : Fin 4, ¬ (deleteEdge witnessDigraph.toDigraph (1, 3)).Adj u 3 := by
      intro u ⟨ha, hne⟩
      rw [AdjDigraph.toDigraph_adj] at ha
      fin_cases u
      · exact absurd ha (by decide)
      · exact absurd rfl hne
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)
    have hreach : ∀ {a b : Fin 4} (p : Walk (deleteEdge witnessDigraph.toDigraph (1, 3)) a b),
        a ≠ 3 → b = 3 → False := by
      intro a b p ha hb
      induction p with
      | nil => exact ha hb
      | @cons x y z hxy rest ih =>
        by_cases hy : y = 3
        · subst hy; exact hno_in x hxy
        · exact ih hy hb
    exact hreach w (by decide) rfl
  obtain ⟨C, hC_pos, hmain⟩ := msrp_main_theorem_binaryHeap (c := 1) (by norm_num)
  obtain ⟨hone, hprob⟩ := hmain (by decide) witnessDigraph witnessSources (by decide)
  have h34 : (3 / 4 : ℝ) = 1 - (4 : ℝ) ^ (-(1 : ℝ)) := by norm_num
  refine ⟨hnum, hcard, hloopless, hasym, hdist03, hdist_del01, hdist_del13,
    C, hC_pos, hone, ?_⟩
  rw [Nat.cast_ofNat] at hprob
  rw [h34]
  exact hprob

end Papers.arxiv_2608_16615
