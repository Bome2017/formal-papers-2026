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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2605_06899.Defs
public import Papers.arxiv_2605_06899.KargerCutCount
public import Papers.arxiv_2605_06899.Preprocessing
public import Papers.arxiv_2605_06899.ProbabilisticTools
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connectivity LP, Algorithm `alg:3`, Cost Bounds, and Spanning Case (`arXiv:2605.06899`, Section 4)

Formalizes the LP relaxation (constraints (344)–(354)), Algorithm `alg:3` (`main.tex:361-384`),
the per-round and total cost bounds of Lemma 4.6 (`main.tex:456-474`), and the positive
spanning-connectivity (`U_r = V`) special case of Lemma 4.2 (`main.tex:391-415`) via Karger's
cut-counting lemma (`karger_alpha_min_cuts_bound`).

## Formalization notes

* **Lemma 4.6 (`main.tex:456-471`)**: as in Lemma 3.4, the preprocessed LP constraint
  `∑ c(i, v) x_{i,v} ≥ 1` on expensive vertices yields `M ≤ max OPT 1 ≤ 2 · OPT` rather than
  `M ≤ OPT`. We prove both the sharp LP bound `12 ln m · M` (`connectivity_alg3_round_cost_prob_lp`)
  and the repaired `24 ln m · OPT` bound (`connectivity_alg3_round_cost_prob`), together with the
  total `T · 12 ln m · M ≤ T · 24 ln m · OPT` bound (`connectivity_alg3_total_cost_prob`).
* **Spanning-connectivity special case of Lemma 4.2**: when a terminal group spans `V` (so there
  are no Steiner vertices outside the terminal group), every non-trivial cut has fractional value at
  least `1`, and Karger's lemma yields `Pr[H connected] ≥ 1 - n³ / (m⁴ - n m²)`
  (`connectivity_sampledSubgraph_spanning_prob`). In contrast, for general multi-group instances
  with Steiner vertices, Lemma 4.2, Lemma 4.4, Lemma 4.5, and Theorem 4.1 (`alg:3`) are false; see
  `ConnectivityRefutations.lean` for formal refutations under standard Lean axioms.

## Main definitions

* `ConnectivityLPFeasible`: LP relaxation of the preprocessed `Connectivity` problem
  (`main.tex:344-354`).
* `edgeSampleProb`, `sampledSubgraph`: sampled subgraph `H` of Algorithm `alg:3`.
* `alg3Rounds`, `alg3RoundAssignment`, `alg3Assignment`, `alg3PrefixAssignment`,
  `alg3UncoveredSubgraph`.
* `multiRoundMeasure`, `alg3JointMeasure`: product probability spaces for `T` independent threshold
  rounds and `(H, λ_A^1, …, λ_A^T)`.

## Main results

* `exists_connectivityLP_le_two_opt`, `connectivityLP_half_le`: preprocessed LP feasibility and
  `1/2 ≤ M`.
* `connectivity_alg3_round_cost_prob_lp`, `connectivity_alg3_round_cost_prob`: Lemma 4.6
  (`main.tex:456-471`, sharp LP and repaired `OPT` forms).
* `connectivity_alg3_total_cost_prob`: total `O(log² m) · OPT` cost bound (`main.tex:472-474`).
* `connectivity_sampledSubgraph_spanning_prob`: spanning-connectivity special case of Lemma 4.2.
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory Cslib.WeightedCut

section ConnectivityLP

variable {V ι τ : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- Feasibility for the preprocessed `Connectivity` LP relaxation (constraints (345)–(354),
`main.tex:344-354`). -/
structure ConnectivityLPFeasible (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (x : ι → V → ℝ) (y : Sym2 V → ℝ) (M : ℝ) : Prop where
  /-- Interface variables lie in `[0, 1]` (`main.tex:352`). -/
  x_bounds : ∀ v, ∀ i ∈ cinst.avail v, 0 ≤ x i v ∧ x i v ≤ 1
  /-- Edge variables lie in `[0, 1]` (`main.tex:353`). -/
  y_bounds : ∀ e ∈ cinst.graph.edgeFinset, 0 ≤ y e ∧ y e ≤ 1
  /-- Vertex fractional cost constraint (345): `∑_{i ∈ λ(v)} c(i, v) x_{i,v} ≤ M`. -/
  cost_le : ∀ v, ∑ i ∈ cinst.avail v, cinst.cost i v * x i v ≤ M
  /-- Edge coverage constraint (346): `∑_{i ∈ λ(u) ∩ λ(v)} min(x_{i,u}, x_{i,v}) ≥ y_{uv}`. -/
  edge_cov : ∀ ⦃u v : V⦄, cinst.graph.Adj u v →
    y s(u, v) ≤ ∑ i ∈ cinst.avail u ∩ cinst.avail v, min (x i u) (x i v)
  /-- Cheap-vertex constraint (348): `x_{i,v} = 1` whenever `∑ c(i,v) < 1`. -/
  cheap_eq_one : ∀ v, cinst.IsCheap v → ∀ i ∈ cinst.avail v, x i v = 1
  /-- Expensive-vertex constraint (349): `∑ c(i,v) x_{i,v} ≥ 1` whenever `∑ c(i,v) ≥ 1`. -/
  expensive_ge_one : ∀ v, cinst.IsExpensive v → 1 ≤ ∑ i ∈ cinst.avail v, cinst.cost i v * x i v
  /-- Cut constraint (351): `y(δ(S)) ≥ 1` for every terminal group `Uᵣ` and `Uᵣ`-separating cut
  `S`. -/
  cut_ge_one : ∀ r S, IsTerminalSeparatingCut cinst.terminals r S →
    1 ≤ ∑ e ∈ cutEdges cinst.graph S, y e

/-- For any preprocessed `Connectivity` instance (`OPT ≥ 1/2`), there exists a feasible LP solution
`(x, y, M)` with `M = max OPT 1 ≤ 2 · OPT`. -/
theorem exists_connectivityLP_le_two_opt (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (hpre : cinst.IsPreprocessedConnectivity) :
    ∃ x y, ConnectivityLPFeasible cinst x y (max cinst.connectivityOpt 1) ∧
      max cinst.connectivityOpt 1 ≤ 2 * cinst.connectivityOpt := by
  classical
  obtain ⟨act, hconn, hopt⟩ := cinst.exists_optimal_connectingAssignment
  have hconn_iff := (cinst.isConnectingAssignment_iff act).mp hconn
  let x := cinst.toNetworkInstance.liftToPreprocessedFractional act
  let y : Sym2 V → ℝ := fun e ↦ if e ∈ cinst.coveredEdges act then 1 else 0
  have hspec := cinst.toNetworkInstance.liftToPreprocessedFractional_spec hconn_iff.1
  refine ⟨x, y, ?_, ?_⟩
  · refine ⟨hspec.1, ?_, ?_, ?_, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
    · intro e _
      simp only [y]
      split_ifs <;> norm_num
    · intro v
      calc ∑ i ∈ cinst.avail v, cinst.cost i v * x i v
          ≤ max (cinst.vertexCost act v) 1 := hspec.2.2.2.2 v
        _ ≤ max (cinst.maxCost act) 1 := max_le_max_right 1 (cinst.vertexCost_le_maxCost act v)
        _ = max cinst.connectivityOpt 1 := by rw [hopt]
    · intro u v huv
      by_cases hcov : s(u, v) ∈ cinst.coveredEdges act
      · simp only [y, hcov, ↓reduceIte]
        rw [← cinst.activeGraph_edgeFinset act, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, cinst.activeGraph_adj] at hcov
        obtain ⟨i₀, hi₀⟩ := hcov.2
        have hi₀u : i₀ ∈ act u := (Finset.mem_inter.mp hi₀).1
        have hi₀v : i₀ ∈ act v := (Finset.mem_inter.mp hi₀).2
        have hi₀_av : i₀ ∈ cinst.avail u ∩ cinst.avail v :=
          Finset.mem_inter.mpr ⟨hconn_iff.1.subset u hi₀u, hconn_iff.1.subset v hi₀v⟩
        have hterm : min (x i₀ u) (x i₀ v) = 1 := by
          simp only [x]
          rw [hspec.2.1 u i₀ hi₀u, hspec.2.1 v i₀ hi₀v, min_self]
        calc (1 : ℝ) = min (x i₀ u) (x i₀ v) := hterm.symm
          _ ≤ ∑ i ∈ cinst.avail u ∩ cinst.avail v, min (x i u) (x i v) :=
              Finset.single_le_sum (fun i hi ↦ le_min
                (hspec.1 u i (Finset.mem_inter.mp hi).1).1
                (hspec.1 v i (Finset.mem_inter.mp hi).2).1) hi₀_av
      · simp only [y, hcov, ↓reduceIte]
        exact Finset.sum_nonneg fun i hi ↦ le_min
          (hspec.1 u i (Finset.mem_inter.mp hi).1).1
          (hspec.1 v i (Finset.mem_inter.mp hi).2).1
    · intro r S hsep
      have hcut_ne : (cutEdges (cinst.activeGraph act) S).Nonempty :=
        (connectsTerminals_iff_forall_cutEdges_nonempty (cinst.activeGraph act)
          cinst.terminals).mp hconn_iff.2 r S hsep
      obtain ⟨e₀, he₀⟩ := hcut_ne
      have he₀_sub : e₀ ∈ cutEdges cinst.graph S ∧ e₀ ∈ cinst.coveredEdges act := by
        refine Sym2.ind (fun a b hab ↦ ?_) e₀ he₀
        rw [mem_cutEdges_mk, cinst.activeGraph_adj] at hab
        refine ⟨(mem_cutEdges_mk cinst.graph S a b).mpr ⟨hab.1.1, hab.2⟩, ?_⟩
        rw [← cinst.activeGraph_edgeFinset act, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, cinst.activeGraph_adj]
        exact hab.1
      calc (1 : ℝ) = y e₀ := by simp [y, he₀_sub.2]
        _ ≤ ∑ e ∈ cutEdges cinst.graph S, y e :=
            Finset.single_le_sum (fun e _ ↦ by simp only [y]; split_ifs <;> norm_num) he₀_sub.1
  · have hhalf : (1 : ℝ) / 2 ≤ cinst.connectivityOpt :=
      (cinst.isPreprocessedConnectivity_iff).mp hpre |>.2
    exact max_le (by linarith) (by linarith)

/-- Every feasible solution `(x, y, M)` of the preprocessed `Connectivity` LP satisfies
`1/2 ≤ M` (provided `V` is nonempty, which follows from `cinst.connected`). -/
theorem connectivityLP_half_le (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (hpre : cinst.IsPreprocessedConnectivity)
    {x : ι → V → ℝ} {y : Sym2 V → ℝ} {M : ℝ}
    (hLP : ConnectivityLPFeasible cinst x y M) :
    (1 : ℝ) / 2 ≤ M := by
  by_cases hexp : ∃ v : V, cinst.IsExpensive v
  · obtain ⟨v, hv⟩ := hexp
    have h1 := hLP.expensive_ge_one v hv
    have h2 := hLP.cost_le v
    linarith
  · have hall_cheap : ∀ v : V, cinst.IsCheap v := fun v ↦
      (cinst.isCheap_or_isExpensive v).resolve_right fun hv ↦ hexp ⟨v, hv⟩
    have hopt_le : cinst.connectivityOpt ≤ M := by
      calc cinst.connectivityOpt ≤ cinst.maxCost cinst.avail :=
            cinst.connectivityOpt_le cinst.isConnectingAssignment_avail
        _ ≤ M := by
            rw [cinst.maxCost_le_iff]
            intro v
            rw [cinst.vertexCost_eq_sum]
            calc ∑ i ∈ cinst.avail v, cinst.cost i v
                = ∑ i ∈ cinst.avail v, cinst.cost i v * x i v :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    rw [hLP.cheap_eq_one v (hall_cheap v) i hi, mul_one]
              _ ≤ M := hLP.cost_le v
    have hhalf : (1 : ℝ) / 2 ≤ cinst.connectivityOpt :=
      (cinst.isPreprocessedConnectivity_iff).mp hpre |>.2
    linarith

end ConnectivityLP

section Algorithm3

variable {V ι : Type*}

/-- Edge sampling probability `p_e = min {1, 4 ln m · y_e}` in Algorithm `alg:3`
(`main.tex:366`). -/
noncomputable def edgeSampleProb (m : ℕ) (y : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  min 1 (4 * Real.log (m : ℝ) * y e)

/-- Formula for `edgeSampleProb`. -/
theorem edgeSampleProb_eq (m : ℕ) (y : Sym2 V → ℝ) (e : Sym2 V) :
    edgeSampleProb m y e = min 1 (4 * Real.log (m : ℝ) * y e) := by
  rfl

/-- Random sampled subgraph `H` of `G` in Algorithm `alg:3` (`main.tex:366-370`): edge `uv` of `G`
is included in `H` iff its uniform draw `ω s(u, v) ≤ p_{uv}`. -/
def sampledSubgraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (ω : Sym2 V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ω s(u, v) ≤ edgeSampleProb G.edgeFinset.card y s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Adjacency characterization for `sampledSubgraph`. -/
theorem sampledSubgraph_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (ω : Sym2 V → ℝ) (u v : V) :
    (sampledSubgraph G y ω).Adj u v ↔
      G.Adj u v ∧ ω s(u, v) ≤ edgeSampleProb G.edgeFinset.card y s(u, v) :=
  Iff.rfl

/-- `sampledSubgraph G y ω` is a spanning subgraph of `G`. -/
theorem sampledSubgraph_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (ω : Sym2 V → ℝ) :
    sampledSubgraph G y ω ≤ G :=
  fun _ _ h ↦ h.1

/-- Number of rounding iterations `T = ⌈2 ln m / (1 - 1/e)⌉` in Algorithm `alg:3`
(`main.tex:372`). -/
noncomputable def alg3Rounds (m : ℕ) : ℕ :=
  Nat.ceil (2 * Real.log (m : ℝ) / (1 - Real.exp (-1)))

/-- Formula for `alg3Rounds`. -/
theorem alg3Rounds_eq (m : ℕ) :
    alg3Rounds m = Nat.ceil (2 * Real.log (m : ℝ) / (1 - Real.exp (-1))) := by
  rfl

/-- Single-iteration threshold rounding `λ_A^j(v) = {i ∈ λ(v) : t_i ≤ 4 ln m · x_{i,v}}` of
Algorithm `alg:3` (`main.tex:379`). -/
noncomputable def alg3RoundAssignment [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (t : ι → ℝ) (v : V) : Finset ι :=
  have : DecidablePred (fun i : ι ↦ t i ≤ 4 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v) :=
    Classical.decPred _
  (inst.avail v).filter fun i ↦ t i ≤ 4 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v

/-- Membership characterization for `alg3RoundAssignment`. -/
theorem mem_alg3RoundAssignment [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (t : ι → ℝ) (v : V) (i : ι) :
    i ∈ alg3RoundAssignment inst x t v ↔
      i ∈ inst.avail v ∧ t i ≤ 4 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v := by
  classical
  simp [alg3RoundAssignment]

/-- Each single-round assignment `λ_A^j` is an active assignment. -/
theorem isActiveAssignment_alg3RoundAssignment [Fintype V] [DecidableEq ι]
    (inst : NetworkInstance V ι) [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (t : ι → ℝ) :
    inst.IsActiveAssignment (alg3RoundAssignment inst x t) := by
  rw [inst.isActiveAssignment_iff]
  intro v i hi
  exact ((mem_alg3RoundAssignment inst x t v i).mp hi).1

/-- Cumulative assignment after the first `k` iterations of Algorithm `alg:3`
(`main.tex:376-382`). -/
noncomputable def alg3PrefixAssignment [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ} (ts : Fin T → ι → ℝ)
    (k : ℕ) (v : V) : Finset ι :=
  (Finset.univ.filter fun j : Fin T ↦ j.1 < k).biUnion fun j ↦
    alg3RoundAssignment inst x (ts j) v

/-- Membership characterization for `alg3PrefixAssignment`. -/
theorem mem_alg3PrefixAssignment [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ} (ts : Fin T → ι → ℝ)
    (k : ℕ) (v : V) (i : ι) :
    i ∈ alg3PrefixAssignment inst x ts k v ↔
      ∃ j : Fin T, j.1 < k ∧ i ∈ alg3RoundAssignment inst x (ts j) v := by
  simp [alg3PrefixAssignment]

/-- Final assignment `λ_A = ⋃_{j=1}^T λ_A^j` returned by Algorithm `alg:3` after `T` iterations
(`main.tex:376-383`). -/
noncomputable def alg3Assignment [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ} (ts : Fin T → ι → ℝ)
    (v : V) : Finset ι :=
  Finset.univ.biUnion fun j : Fin T ↦ alg3RoundAssignment inst x (ts j) v

/-- Membership characterization for `alg3Assignment`. -/
theorem mem_alg3Assignment [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ} (ts : Fin T → ι → ℝ)
    (v : V) (i : ι) :
    i ∈ alg3Assignment inst x ts v ↔
      ∃ j : Fin T, i ∈ alg3RoundAssignment inst x (ts j) v := by
  simp [alg3Assignment]

/-- `alg3PrefixAssignment` at `k = T` coincides with `alg3Assignment`. -/
theorem alg3PrefixAssignment_eq_alg3Assignment [Fintype V] [DecidableEq ι]
    (inst : NetworkInstance V ι) [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ}
    (ts : Fin T → ι → ℝ) :
    alg3PrefixAssignment inst x ts T = alg3Assignment inst x ts := by
  funext v
  ext i
  simp [mem_alg3PrefixAssignment, mem_alg3Assignment, Fin.is_lt]

/-- `alg3Assignment` is always an active assignment. -/
theorem isActiveAssignment_alg3Assignment [Fintype V] [DecidableEq ι]
    (inst : NetworkInstance V ι) [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ}
    (ts : Fin T → ι → ℝ) :
    inst.IsActiveAssignment (alg3Assignment inst x ts) := by
  rw [inst.isActiveAssignment_iff]
  intro v i hi
  obtain ⟨j, hj⟩ := (mem_alg3Assignment inst x ts v i).mp hi
  exact ((mem_alg3RoundAssignment inst x (ts j) v i).mp hj).1

/-- Subgraph `H_{k+1}` of edges of `H` not yet covered before iteration `k + 1` (0-indexed `k`)
of Algorithm `alg:3` (`main.tex:418`). At `k = 0`, `H_1 = H`. -/
def alg3UncoveredSubgraph [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (y : Sym2 V → ℝ) {T : ℕ}
    (ω : Sym2 V → ℝ) (ts : Fin T → ι → ℝ) (k : ℕ) : SimpleGraph V where
  Adj u v := (sampledSubgraph inst.graph y ω).Adj u v ∧
    ¬(alg3PrefixAssignment inst x ts k u ∩ alg3PrefixAssignment inst x ts k v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun u h ↦ (sampledSubgraph inst.graph y ω).loopless.irrefl u h.1⟩

/-- Adjacency characterization for `alg3UncoveredSubgraph`. -/
theorem alg3UncoveredSubgraph_adj [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (y : Sym2 V → ℝ) {T : ℕ}
    (ω : Sym2 V → ℝ) (ts : Fin T → ι → ℝ) (k : ℕ) (u v : V) :
    (alg3UncoveredSubgraph inst x y ω ts k).Adj u v ↔
      (sampledSubgraph inst.graph y ω).Adj u v ∧
        ¬(alg3PrefixAssignment inst x ts k u ∩ alg3PrefixAssignment inst x ts k v).Nonempty :=
  Iff.rfl

/-- Before the first iteration (`k = 0`), `alg3UncoveredSubgraph` equals `sampledSubgraph`. -/
theorem alg3UncoveredSubgraph_zero [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (y : Sym2 V → ℝ) {T : ℕ}
    (ω : Sym2 V → ℝ) (ts : Fin T → ι → ℝ) :
    alg3UncoveredSubgraph inst x y ω ts 0 = sampledSubgraph inst.graph y ω := by
  ext u v
  simp [alg3UncoveredSubgraph_adj, alg3PrefixAssignment]

/-- Product probability measure for `T` independent rounds of uniform `[0, 1]` interface
thresholds. -/
noncomputable def multiRoundMeasure (T : ℕ) (ι : Type*) [Fintype ι] :
    Measure (Fin T → ι → ℝ) :=
  Measure.pi fun _ : Fin T ↦ thresholdMeasure ι

/-- Product expansion of `multiRoundMeasure`. -/
theorem multiRoundMeasure_eq_pi (T : ℕ) (ι : Type*) [Fintype ι] :
    multiRoundMeasure T ι = Measure.pi fun _ : Fin T ↦ thresholdMeasure ι := by
  rfl

/-- `multiRoundMeasure T ι` is a probability measure. -/
instance instIsProbabilityMeasureMultiRoundMeasure (T : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (multiRoundMeasure T ι) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `multiRoundMeasure T ι` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_multiRoundMeasure (T : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (multiRoundMeasure T ι) :=
  instIsProbabilityMeasureMultiRoundMeasure T ι

/-- Joint probability measure for `(H, λ_A^1, …, λ_A^T)` in Algorithm `alg:3`: independent edge
sampling on `Sym2 V` and `T` independent threshold rounds on `ι`. -/
noncomputable def alg3JointMeasure (V : Type*) [Fintype V]
    (T : ℕ) (ι : Type*) [Fintype ι] :
    Measure ((Sym2 V → ℝ) × (Fin T → ι → ℝ)) :=
  (thresholdMeasure (Sym2 V)).prod (multiRoundMeasure T ι)

/-- Product expansion of `alg3JointMeasure`. -/
theorem alg3JointMeasure_eq_prod (V : Type*) [Fintype V]
    (T : ℕ) (ι : Type*) [Fintype ι] :
    alg3JointMeasure V T ι = (thresholdMeasure (Sym2 V)).prod (multiRoundMeasure T ι) := by
  rfl

/-- `alg3JointMeasure V T ι` is a probability measure. -/
instance instIsProbabilityMeasureAlg3JointMeasure (V : Type*) [Fintype V]
    (T : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (alg3JointMeasure V T ι) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- `alg3JointMeasure V T ι` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_alg3JointMeasure (V : Type*) [Fintype V]
    (T : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (alg3JointMeasure V T ι) :=
  instIsProbabilityMeasureAlg3JointMeasure V T ι

/-- Subadditivity of a nonnegative sum over a finite `biUnion`. -/
private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hadd := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith

/-- Subadditivity of `vertexCost` over a finite union of interface assignments. -/
theorem vertexCost_alg3Assignment_le_sum [Fintype V] [DecidableEq ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) {T : ℕ} (ts : Fin T → ι → ℝ) (v : V) :
    inst.vertexCost (alg3Assignment inst x ts) v ≤
      ∑ j : Fin T, inst.vertexCost (alg3RoundAssignment inst x (ts j)) v := by
  rw [inst.vertexCost_eq_sum]
  calc ∑ i ∈ alg3Assignment inst x ts v, inst.cost i v
      ≤ ∑ j : Fin T, ∑ i ∈ alg3RoundAssignment inst x (ts j) v, inst.cost i v :=
        sum_biUnion_le_of_nonneg Finset.univ (fun j ↦ alg3RoundAssignment inst x (ts j) v)
          (fun i ↦ inst.cost i v) (fun i ↦ inst.cost_nonneg i v)
    _ = ∑ j : Fin T, inst.vertexCost (alg3RoundAssignment inst x (ts j)) v :=
        Finset.sum_congr rfl fun j _ ↦ (inst.vertexCost_eq_sum _ v).symm

end Algorithm3

section Lemma46CostBounds

variable {V ι τ : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] [Fintype ι]

omit [DecidableEq V] [Fintype ι] in
/-- Measurability of the single-round cost-exceedance event
`{t | B < vertexCost (alg3RoundAssignment inst x t) v}`. -/
private theorem measurableSet_alg3Round_cost_gt (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (B : ℝ) (v : V) :
    MeasurableSet {t : ι → ℝ | B < inst.vertexCost (alg3RoundAssignment inst x t) v} := by
  have hfun : (fun t : ι → ℝ ↦ inst.vertexCost (alg3RoundAssignment inst x t) v) =
      fun t ↦ ∑ i ∈ inst.avail v,
        if t i ≤ 4 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v then
          inst.cost i v else 0 := by
    funext t
    rw [inst.vertexCost_eq_sum]
    classical
    simp only [alg3RoundAssignment, Finset.sum_filter]
  rw [show {t : ι → ℝ | B < inst.vertexCost (alg3RoundAssignment inst x t) v} =
      (fun t : ι → ℝ ↦ inst.vertexCost (alg3RoundAssignment inst x t) v) ⁻¹' Set.Ioi B from rfl]
  refine measurableSet_Ioi.preimage ?_
  rw [hfun]
  refine Finset.measurable_sum (inst.avail v) fun i _ ↦ ?_
  have hset : MeasurableSet
      {t : ι → ℝ | t i ≤ 4 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v} :=
    measurableSet_Iic.preimage (measurable_pi_apply i)
  exact measurable_const.ite hset measurable_const

/-- Per-vertex, single-iteration cost tail bound for Algorithm `alg:3` (`main.tex:460-469`):
for any preprocessed `Connectivity` instance with `m ≥ 2` edges, feasible LP solution `(x, y, M)`,
and vertex `v`, `Pr[cost(v, λ_A^j) > 12 ln m · M] ≤ 1 / m⁴`. -/
private theorem connectivity_alg3_vertex_cost_bad_prob (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (hpre : cinst.IsPreprocessedConnectivity)
    {x : ι → V → ℝ} {y : Sym2 V → ℝ} {M : ℝ} (hLP : ConnectivityLPFeasible cinst x y M)
    (hm : 2 ≤ cinst.graph.edgeFinset.card) (v : V) :
    (thresholdMeasure ι).real
      {t : ι → ℝ | 12 * Real.log (cinst.graph.edgeFinset.card : ℝ) * M <
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v} ≤
      1 / (cinst.graph.edgeFinset.card : ℝ) ^ 4 := by
  classical
  set m : ℕ := cinst.graph.edgeFinset.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hM_half : (1 : ℝ) / 2 ≤ M := connectivityLP_half_le cinst hpre hLP
  rcases cinst.isCheap_or_isExpensive v with hcheap | hexp
  · have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogm_gt : (1 : ℝ) / 2 < Real.log (m : ℝ) :=
      hlog2.trans_le (Real.log_le_log (by norm_num) hm_ge2)
    have h1_le : (1 : ℝ) ≤ 12 * Real.log (m : ℝ) * M := by nlinarith
    have hemp : {t : ι → ℝ | 12 * Real.log (m : ℝ) * M <
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hact := isActiveAssignment_alg3RoundAssignment cinst.toNetworkInstance x t
      exact (cinst.vertexCost_lt_one_of_isCheap hact hcheap).le.trans h1_le
    rw [hemp, measureReal_empty]
    positivity
  · let X : ι → (ι → ℝ) → ℝ := fun i t ↦
      if i ∈ cinst.avail v ∧ t i ≤ 4 * Real.log (m : ℝ) * x i v then 1 else 0
    let w : ι → ℝ := fun i ↦ if i ∈ cinst.avail v then cinst.cost i v else 0
    have hcost_eq : ∀ t,
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v =
          ∑ i : ι, w i * X i t := by
      intro t
      rw [cinst.vertexCost_eq_sum]
      calc ∑ i ∈ alg3RoundAssignment cinst.toNetworkInstance x t v, cinst.cost i v
          = ∑ i ∈ cinst.avail v,
              if t i ≤ 4 * Real.log (m : ℝ) * x i v then cinst.cost i v else 0 := by
            rw [← Finset.sum_filter]
            rfl
        _ = ∑ i : ι, if i ∈ cinst.avail v then
              (if t i ≤ 4 * Real.log (m : ℝ) * x i v then cinst.cost i v else 0) else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : ι, w i * X i t := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h1 : i ∈ cinst.avail v <;>
              by_cases h2 : t i ≤ 4 * Real.log (m : ℝ) * x i v <;>
              simp [w, X, h1, h2]
    have hindep : iIndepFun X (thresholdMeasure ι) := by
      have hcoord := iIndepFun_thresholdCoord ι
      refine hcoord.comp (fun i r ↦
        if i ∈ cinst.avail v ∧ r ≤ 4 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0) fun i ↦ ?_
      by_cases hi : i ∈ cinst.avail v
      · simp only [hi, true_and]
        exact measurable_const.ite measurableSet_Iic measurable_const
      · simp only [hi, false_and, ↓reduceIte]
        exact measurable_const
    have hmeas : ∀ i, Measurable (X i) := fun i ↦ by
      by_cases hi : i ∈ cinst.avail v
      · have hset : MeasurableSet {t : ι → ℝ | t i ≤ 4 * Real.log (m : ℝ) * x i v} :=
          measurableSet_Iic.preimage (measurable_pi_apply i)
        have hfun : X i = fun t ↦ if t i ≤ 4 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0 := by
          funext t; simp [X, hi]
        rw [hfun]
        exact measurable_const.ite hset measurable_const
      · have hfun : X i = fun _ ↦ (0 : ℝ) := by funext t; simp [X, hi]
        rw [hfun]
        exact measurable_const
    have hX_range : ∀ i t, X i t ∈ Set.Icc (0 : ℝ) 1 := fun i t ↦ by
      simp only [X, Set.mem_Icc]
      split_ifs <;> norm_num
    have hw_range : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      simp only [w, Set.mem_Icc]
      split_ifs with hi
      · exact ⟨cinst.cost_nonneg i v, (cinst.isPreprocessedConnectivity_iff).mp hpre |>.1 v i hi⟩
      · exact ⟨le_rfl, zero_le_one⟩
    set μhat : ℝ := 4 * Real.log (m : ℝ) * ∑ i ∈ cinst.avail v, cinst.cost i v * x i v
    have hsum_ge1 : 1 ≤ ∑ i ∈ cinst.avail v, cinst.cost i v * x i v := hLP.expensive_ge_one v hexp
    have hμhat_ge : 4 * Real.log (m : ℝ) ≤ μhat := by nlinarith
    have hμhat_nonneg : 0 ≤ μhat := by linarith
    have hmean_le : ∫ t, (∑ i : ι, w i * X i t) ∂(thresholdMeasure ι) ≤ μhat := by
      have hint_term : ∀ i : ι, Integrable (fun t ↦ w i * X i t) (thresholdMeasure ι) := fun i ↦ by
        refine Integrable.const_mul ?_ (w i)
        by_cases hi : i ∈ cinst.avail v
        · have hfun : X i = fun t : ι → ℝ ↦
              if t i ≤ 4 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0 := by
            funext t; simp [X, hi]
          rw [hfun]
          exact integrable_threshold_indicator_le i _
        · have hfun : X i = fun _ ↦ (0 : ℝ) := by funext t; simp [X, hi]
          rw [hfun]
          exact integrable_const 0
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
      calc ∑ i : ι, ∫ t, w i * X i t ∂(thresholdMeasure ι)
          = ∑ i : ι, w i * ∫ t, X i t ∂(thresholdMeasure ι) :=
            Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        _ = ∑ i ∈ cinst.avail v,
              cinst.cost i v * min 1 (4 * Real.log (m : ℝ) * x i v) := by
            rw [← Finset.sum_subset (Finset.subset_univ (cinst.avail v)) (fun i _ hi ↦ by
              simp [w, hi])]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [w, hi, ↓reduceIte]
            congr 1
            have hXi : X i = fun t ↦ if t i ≤ 4 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0 := by
              funext t; simp [X, hi]
            rw [hXi]
            exact integral_threshold_indicator_le i
              (mul_nonneg (by positivity) (hLP.x_bounds v i hi).1)
        _ ≤ ∑ i ∈ cinst.avail v, cinst.cost i v * (4 * Real.log (m : ℝ) * x i v) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (min_le_right _ _) (cinst.cost_nonneg i v)
        _ = μhat := by
            simp only [μhat, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h3μ_le : 3 * μhat ≤ 12 * Real.log (m : ℝ) * M := by
      have hcostM := hLP.cost_le v
      nlinarith
    have hsub : {t : ι → ℝ | 12 * Real.log (m : ℝ) * M <
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v} ⊆
        {t : ι → ℝ | 3 * μhat ≤ ∑ i : ι, w i * X i t} := by
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht ⊢
      rw [← hcost_eq t]
      linarith
    have hchern := weighted_chernoff_three_mul_le_exp hindep hmeas hX_range hw_range
      hμhat_nonneg hmean_le
    calc (thresholdMeasure ι).real
          {t : ι → ℝ | 12 * Real.log (m : ℝ) * M <
            cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) v}
        ≤ (thresholdMeasure ι).real {t : ι → ℝ | 3 * μhat ≤ ∑ i : ι, w i * X i t} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-μhat) := hchern
      _ ≤ Real.exp (-(4 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hμhat_ge)
      _ = 1 / (m : ℝ) ^ 4 := by
          rw [Real.exp_neg,
            show 4 * Real.log (m : ℝ) = ((4 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
            mul_comm, Real.exp_mul, Real.exp_log hm_pos, Real.rpow_natCast, one_div]

/-- **Lemma 4.6 (sharp LP form, `main.tex:456-471`)**: for any preprocessed `Connectivity` instance
with `m ≥ 2` edges, any feasible LP solution `(x, y, M)`, and any `T : ℕ`, simultaneously for every
vertex `v ∈ V` and every iteration `j ∈ Fin T`, `cost(v, λ_A^j) ≤ 12 ln m · M` holds with
probability at least `1 - T · n / m⁴`. -/
theorem connectivity_alg3_round_cost_prob_lp (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (hpre : cinst.IsPreprocessedConnectivity)
    {x : ι → V → ℝ} {y : Sym2 V → ℝ} {M : ℝ} (hLP : ConnectivityLPFeasible cinst x y M)
    (hm : 2 ≤ cinst.graph.edgeFinset.card) (T : ℕ) :
    1 - (T : ℝ) * (Fintype.card V : ℝ) / (cinst.graph.edgeFinset.card : ℝ) ^ 4 ≤
      (multiRoundMeasure T ι).real
        {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
          cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
            12 * Real.log (cinst.graph.edgeFinset.card : ℝ) * M} := by
  set m : ℕ := cinst.graph.edgeFinset.card
  let badPair (p : Fin T × V) : Set (Fin T → ι → ℝ) :=
    (fun ts : Fin T → ι → ℝ ↦ ts p.1) ⁻¹'
      {t : ι → ℝ | 12 * Real.log (m : ℝ) * M <
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) p.2}
  have hcompl : {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
          12 * Real.log (m : ℝ) * M} =
      (⋃ p ∈ (Finset.univ : Finset (Fin T × V)), badPair p)ᶜ := by
    ext ts
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ,
      not_exists, badPair, Set.mem_preimage, not_lt, Prod.forall, true_imp_iff]
  have hmeas : ∀ p : Fin T × V, MeasurableSet (badPair p) := fun p ↦
    (measurableSet_alg3Round_cost_gt cinst.toNetworkInstance x
      (12 * Real.log (m : ℝ) * M) p.2).preimage (measurable_pi_apply p.1)
  have hunion_meas : MeasurableSet (⋃ p ∈ (Finset.univ : Finset (Fin T × V)), badPair p) :=
    MeasurableSet.biUnion Finset.univ.countable_toSet fun p _ ↦ hmeas p
  have hpair_prob : ∀ p : Fin T × V,
      (multiRoundMeasure T ι).real (badPair p) ≤ 1 / (m : ℝ) ^ 4 := by
    intro p
    have hmp : MeasurePreserving (fun ts : Fin T → ι → ℝ ↦ ts p.1)
        (multiRoundMeasure T ι) (thresholdMeasure ι) :=
      measurePreserving_eval (fun _ : Fin T ↦ thresholdMeasure ι) p.1
    have hbase := measurableSet_alg3Round_cost_gt cinst.toNetworkInstance x
      (12 * Real.log (m : ℝ) * M) p.2
    have heq : (multiRoundMeasure T ι).real (badPair p) =
        (thresholdMeasure ι).real {t : ι → ℝ | 12 * Real.log (m : ℝ) * M <
          cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x t) p.2} := by
      rw [measureReal_def, measureReal_def, hmp.measure_preimage hbase.nullMeasurableSet]
    rw [heq]
    exact connectivity_alg3_vertex_cost_bad_prob cinst hpre hLP hm p.2
  have hunion_le : (multiRoundMeasure T ι).real
      (⋃ p ∈ (Finset.univ : Finset (Fin T × V)), badPair p) ≤
      (T : ℝ) * (Fintype.card V : ℝ) / (m : ℝ) ^ 4 := by
    calc (multiRoundMeasure T ι).real
          (⋃ p ∈ (Finset.univ : Finset (Fin T × V)), badPair p)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin T × V)), (multiRoundMeasure T ι).real (badPair p) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin T × V)), (1 / (m : ℝ) ^ 4) :=
          Finset.sum_le_sum fun p _ ↦ hpair_prob p
      _ = ((Fintype.card (Fin T × V) : ℕ) : ℝ) * (1 / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (T : ℝ) * (Fintype.card V : ℝ) / (m : ℝ) ^ 4 := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
          ring
  rw [hcompl, probReal_compl_eq_one_sub hunion_meas]
  linarith

/-- **Lemma 4.6 (repaired `OPT` form, `main.tex:456-471`)**: when `M ≤ 2 · OPT` (in particular for
an optimal preprocessed LP solution, `exists_connectivityLP_le_two_opt`), simultaneously for all
`v ∈ V` and `j ∈ Fin T`, `cost(v, λ_A^j) ≤ 24 ln m · OPT` with probability at least
`1 - T · (m + 1) / m⁴`. -/
theorem connectivity_alg3_round_cost_prob (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (hpre : cinst.IsPreprocessedConnectivity)
    {x : ι → V → ℝ} {y : Sym2 V → ℝ} {M : ℝ} (hLP : ConnectivityLPFeasible cinst x y M)
    (hM : M ≤ 2 * cinst.connectivityOpt) (hm : 2 ≤ cinst.graph.edgeFinset.card) (T : ℕ) :
    1 - (T : ℝ) * ((cinst.graph.edgeFinset.card : ℝ) + 1) /
        (cinst.graph.edgeFinset.card : ℝ) ^ 4 ≤
      (multiRoundMeasure T ι).real
        {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
          cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
            24 * Real.log (cinst.graph.edgeFinset.card : ℝ) * cinst.connectivityOpt} := by
  set m : ℕ := cinst.graph.edgeFinset.card
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hbase := connectivity_alg3_round_cost_prob_lp cinst hpre hLP hm T
  have hn_le : (Fintype.card V : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast card_le_edgeFinset_card_add_one cinst.connected
  have hsub : {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
          12 * Real.log (m : ℝ) * M} ⊆
      {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
          24 * Real.log (m : ℝ) * cinst.connectivityOpt} := by
    intro ts hts j v
    exact (hts j v).trans (by nlinarith)
  have hfrac : (T : ℝ) * (Fintype.card V : ℝ) / (m : ℝ) ^ 4 ≤
      (T : ℝ) * ((m : ℝ) + 1) / (m : ℝ) ^ 4 := by
    gcongr
  calc 1 - (T : ℝ) * ((m : ℝ) + 1) / (m : ℝ) ^ 4
      ≤ 1 - (T : ℝ) * (Fintype.card V : ℝ) / (m : ℝ) ^ 4 := by linarith
    _ ≤ (multiRoundMeasure T ι).real
          {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
            cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
              12 * Real.log (m : ℝ) * M} := hbase
    _ ≤ (multiRoundMeasure T ι).real
          {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
            cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
              24 * Real.log (m : ℝ) * cinst.connectivityOpt} := measureReal_mono hsub

/-- **Total cost bound of Algorithm `alg:3` (`main.tex:472-474`)**: summing over all `T`
iterations, `maxCost (alg3Assignment ...) ≤ T · 12 ln m · M` with probability at least
`1 - T · (m + 1) / m⁴`. In particular, for `M ≤ 2 · OPT` and `T = alg3Rounds m`, the total cost
is `O(log² m) · OPT`. -/
theorem connectivity_alg3_total_cost_prob (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] (hpre : cinst.IsPreprocessedConnectivity)
    {x : ι → V → ℝ} {y : Sym2 V → ℝ} {M : ℝ} (hLP : ConnectivityLPFeasible cinst x y M)
    (hm : 2 ≤ cinst.graph.edgeFinset.card) (T : ℕ) :
    1 - (T : ℝ) * ((cinst.graph.edgeFinset.card : ℝ) + 1) /
        (cinst.graph.edgeFinset.card : ℝ) ^ 4 ≤
      (multiRoundMeasure T ι).real
        {ts : Fin T → ι → ℝ |
          cinst.maxCost (alg3Assignment cinst.toNetworkInstance x ts) ≤
            (T : ℝ) * (12 * Real.log (cinst.graph.edgeFinset.card : ℝ) * M)} := by
  set m : ℕ := cinst.graph.edgeFinset.card
  have hbase := connectivity_alg3_round_cost_prob_lp cinst hpre hLP hm T
  have hn_le : (Fintype.card V : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast card_le_edgeFinset_card_add_one cinst.connected
  have hfrac : (T : ℝ) * (Fintype.card V : ℝ) / (m : ℝ) ^ 4 ≤
      (T : ℝ) * ((m : ℝ) + 1) / (m : ℝ) ^ 4 := by
    gcongr
  have hsub : {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
        cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
          12 * Real.log (m : ℝ) * M} ⊆
      {ts : Fin T → ι → ℝ |
        cinst.maxCost (alg3Assignment cinst.toNetworkInstance x ts) ≤
          (T : ℝ) * (12 * Real.log (m : ℝ) * M)} := by
    intro ts hts
    simp only [Set.mem_ofPred_eq] at hts ⊢
    rw [cinst.maxCost_le_iff]
    intro v
    calc cinst.vertexCost (alg3Assignment cinst.toNetworkInstance x ts) v
        ≤ ∑ j : Fin T, cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v :=
          vertexCost_alg3Assignment_le_sum cinst.toNetworkInstance x ts v
      _ ≤ ∑ _j : Fin T, (12 * Real.log (m : ℝ) * M) :=
          Finset.sum_le_sum fun j _ ↦ hts j v
      _ = (T : ℝ) * (12 * Real.log (m : ℝ) * M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc 1 - (T : ℝ) * ((m : ℝ) + 1) / (m : ℝ) ^ 4
      ≤ 1 - (T : ℝ) * (Fintype.card V : ℝ) / (m : ℝ) ^ 4 := by linarith
    _ ≤ (multiRoundMeasure T ι).real
          {ts : Fin T → ι → ℝ | ∀ (j : Fin T) (v : V),
            cinst.vertexCost (alg3RoundAssignment cinst.toNetworkInstance x (ts j)) v ≤
              12 * Real.log (m : ℝ) * M} := hbase
    _ ≤ (multiRoundMeasure T ι).real
          {ts : Fin T → ι → ℝ |
            cinst.maxCost (alg3Assignment cinst.toNetworkInstance x ts) ≤
              (T : ℝ) * (12 * Real.log (m : ℝ) * M)} := measureReal_mono hsub

end Lemma46CostBounds

section SpanningSpecialCase

variable {V ι τ : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- Adjacency-induced real edge weight matrix `W_y u v = y s(u, v)` for `G.Adj u v` and `0`
otherwise. -/
private def edgeWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (u v : V) : ℝ :=
  if G.Adj u v then y s(u, v) else 0

omit [DecidableEq V] in
private theorem isRealWeightedGraph_edgeWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : Sym2 V → ℝ} (hy : ∀ e ∈ G.edgeFinset, 0 ≤ y e) :
    IsRealWeightedGraph (edgeWeightMatrix G y) := by
  rw [isRealWeightedGraph_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ by simp [edgeWeightMatrix]⟩
  · unfold edgeWeightMatrix
    split_ifs with h
    · exact hy s(u, v) (SimpleGraph.mem_edgeFinset.mpr h)
    · exact le_rfl
  · unfold edgeWeightMatrix
    by_cases h : G.Adj u v
    · simp [h, h.symm, Sym2.eq_swap]
    · have h' : ¬G.Adj v u := fun hvu ↦ h hvu.symm
      simp [h, h']

/-- The `Cslib.WeightedCut.cutWeight` of `edgeWeightMatrix G y` across a cut `C` equals the sum of
`y e` over the undirected cut edges `cutEdges G C`. -/
private theorem cutWeight_edgeWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (C : Finset V) :
    cutWeight (edgeWeightMatrix G y) C = ∑ e ∈ cutEdges G C, y e := by
  let P : Finset (V × V) := (C ×ˢ (Finset.univ \ C)).filter fun p ↦ G.Adj p.1 p.2
  have hleft : cutWeight (edgeWeightMatrix G y) C = ∑ p ∈ P, y s(p.1, p.2) := by
    unfold cutWeight
    rw [← Finset.sum_product']
    calc ∑ p ∈ C ×ˢ (Finset.univ \ C), edgeWeightMatrix G y p.1 p.2
        = ∑ p ∈ C ×ˢ (Finset.univ \ C), if G.Adj p.1 p.2 then y s(p.1, p.2) else 0 := rfl
      _ = ∑ p ∈ P, y s(p.1, p.2) := by rw [← Finset.sum_filter]
  rw [hleft]
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpm := Finset.mem_product.mp hpf.1
    exact (mem_cutEdges_mk G C p.1 p.2).mpr ⟨hpf.2, Or.inl ⟨hpm.1, (Finset.mem_sdiff.mp hpm.2).2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp1m := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
    have hp2m := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp1m.1) (Finset.mem_sdiff.mp hp2m.2).2
  · intro e he
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    rw [mem_cutEdges_mk] at hab
    rcases hab with ⟨hadj, ⟨haC, hbC⟩ | ⟨hbC, haC⟩⟩
    · refine ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨haC, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbC⟩⟩, hadj⟩, rfl⟩
    · refine ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hbC, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haC⟩⟩, hadj.symm⟩,
        Sym2.eq_swap⟩

/-- Graph connectivity characterization via non-trivial cuts on `|V| ≥ 2` vertices. -/
private theorem connected_iff_forall_nonTrivialCut_nonempty (hV : 2 ≤ Fintype.card V)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.Connected ↔ ∀ C : Finset V, IsNonTrivialCut C → (cutEdges H C).Nonempty := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro h C hC
    have hconn := ConnectsTerminals.of_connected h (fun _ : Unit ↦ (Finset.univ : Finset V))
    refine (connectsTerminals_iff_forall_cutEdges_nonempty H _).mp hconn () C ?_
    rw [isTerminalSeparatingCut_iff]
    obtain ⟨u, hu⟩ := hC.1
    obtain ⟨v, hv⟩ := (isNonTrivialCut_compl hC).1
    exact ⟨⟨u, Finset.mem_univ u, hu⟩, ⟨v, Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩⟩
  · intro hcut
    refine ⟨fun u v ↦ ?_⟩
    classical
    by_contra hnr
    let C : Finset V := Finset.univ.filter (H.Reachable u)
    have hC : IsNonTrivialCut C := by
      refine ⟨⟨u, by simp [C]⟩, ?_⟩
      intro huniv
      have hvC : v ∈ C := huniv ▸ Finset.mem_univ v
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hvC
      exact hnr hvC
    obtain ⟨e, he⟩ := hcut C hC
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    rw [mem_cutEdges_mk] at hab
    rcases hab with ⟨hadj, ⟨haC, hbC⟩ | ⟨hbC, haC⟩⟩
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at haC hbC
      exact hbC (haC.trans hadj.reachable)
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at haC hbC
      exact haC (hbC.trans hadj.symm.reachable)

/-- **Positive spanning-connectivity special case of Lemma 4.2 (`main.tex:391-415`)**:
when some terminal group spans all vertices (`cinst.terminals r₀ = Finset.univ`, so there are no
Steiner vertices), every non-trivial cut has fractional value at least `1`, and Karger's lemma
(`karger_alpha_min_cuts_bound`) implies that the sampled subgraph `H` is connected with probability
at least `1 - n³ / (m⁴ - n m²)` (which is `1 - O(1 / m)` as `m → ∞` since `n ≤ m + 1`). -/
theorem connectivity_sampledSubgraph_spanning_prob (cinst : ConnectivityInstance V ι τ)
    [DecidableRel cinst.graph.Adj] {x : ι → V → ℝ} {y : Sym2 V → ℝ} {M : ℝ}
    (hLP : ConnectivityLPFeasible cinst x y M)
    (hspan : ∃ r₀ : τ, cinst.terminals r₀ = Finset.univ)
    (hm : 2 ≤ cinst.graph.edgeFinset.card) :
    1 - (Fintype.card V : ℝ) ^ 3 /
        ((cinst.graph.edgeFinset.card : ℝ) ^ 4 -
          (Fintype.card V : ℝ) * (cinst.graph.edgeFinset.card : ℝ) ^ 2) ≤
      (thresholdMeasure (Sym2 V)).real
        {ω : Sym2 V → ℝ | (sampledSubgraph cinst.graph y ω).Connected} := by
  classical
  set m : ℕ := cinst.graph.edgeFinset.card
  set n : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hn_ge2 : 2 ≤ n := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < cinst.graph.edgeFinset.card)
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hadj : cinst.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
    have hne : u ≠ v := hadj.ne
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne, Finset.card_univ] at hcard
    exact hcard
  have hn_le_m1 : n ≤ m + 1 := card_le_edgeFinset_card_add_one cinst.connected
  have hn_lt_m2 : (n : ℝ) < (m : ℝ) ^ 2 := by
    have hnat : n < m * m := by nlinarith
    have : (n : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [pow_two] using this
  let W := edgeWeightMatrix cinst.graph y
  have hW : IsRealWeightedGraph W :=
    isRealWeightedGraph_edgeWeightMatrix cinst.graph fun e he ↦ (hLP.y_bounds e he).1
  obtain ⟨r₀, hr₀⟩ := hspan
  have hcut_ge1 : ∀ C : Finset V, IsNonTrivialCut C → 1 ≤ cutWeight W C := by
    intro C hC
    rw [cutWeight_edgeWeightMatrix]
    refine hLP.cut_ge_one r₀ C ?_
    rw [isTerminalSeparatingCut_iff, hr₀]
    obtain ⟨u, hu⟩ := hC.1
    obtain ⟨v, hv⟩ := (isNonTrivialCut_compl hC).1
    exact ⟨⟨u, Finset.mem_univ u, hu⟩, ⟨v, Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩⟩
  set lam : ℝ := realMinCut W
  have hlam_ge1 : 1 ≤ lam := (le_realMinCut_iff hn_ge2 W 1).mpr hcut_ge1
  have hlam_pos : 0 < lam := by linarith
  let badCut (C : Finset V) : Set (Sym2 V → ℝ) :=
    {ω : Sym2 V → ℝ | ∀ e ∈ cutEdges cinst.graph C, edgeSampleProb m y e < ω e}
  have hbad_meas : ∀ C : Finset V, MeasurableSet (badCut C) := fun C ↦ by
    have heq : badCut C = ⋂ e ∈ cutEdges cinst.graph C,
        {ω : Sym2 V → ℝ | edgeSampleProb m y e < ω e} := by
      ext ω; simp [badCut]
    rw [heq]
    exact MeasurableSet.biInter (cutEdges cinst.graph C).countable_toSet fun e _ ↦
      measurableSet_Ioi.preimage (measurable_pi_apply e)
  have hbad_prob : ∀ C : Finset V, IsNonTrivialCut C →
      (thresholdMeasure (Sym2 V)).real (badCut C) ≤
        Real.exp (-(4 * Real.log (m : ℝ) * cutWeight W C)) := by
    intro C _
    have hp_nn : ∀ e ∈ cutEdges cinst.graph C, 0 ≤ edgeSampleProb m y e := by
      intro e he
      have heG : e ∈ cinst.graph.edgeFinset := by
        refine Sym2.ind (fun u v huv ↦ ?_) e he
        exact SimpleGraph.mem_edgeFinset.mpr ((mem_cutEdges_mk cinst.graph C u v).mp huv).1
      exact le_min zero_le_one (mul_nonneg (by positivity) (hLP.y_bounds e heG).1)
    rw [thresholdMeasure_real_forall_gt (cutEdges cinst.graph C) hp_nn]
    by_cases hsat : ∃ e ∈ cutEdges cinst.graph C, 1 ≤ 4 * Real.log (m : ℝ) * y e
    · obtain ⟨e₀, he₀, hge1⟩ := hsat
      have hzero : max 0 (1 - edgeSampleProb m y e₀) = 0 := by
        rw [edgeSampleProb_eq, min_eq_left hge1, sub_self, max_self]
      rw [Finset.prod_eq_zero he₀ hzero]
      exact (Real.exp_pos _).le
    · push Not at hsat
      have hpeq : ∀ e ∈ cutEdges cinst.graph C,
          edgeSampleProb m y e = 4 * Real.log (m : ℝ) * y e := fun e he ↦ by
        rw [edgeSampleProb_eq, min_eq_right (hsat e he).le]
      calc ∏ e ∈ cutEdges cinst.graph C, max 0 (1 - edgeSampleProb m y e)
          ≤ ∏ e ∈ cutEdges cinst.graph C, Real.exp (-edgeSampleProb m y e) := by
            refine Finset.prod_le_prod₀ (fun e _ ↦ le_max_left _ _) fun e he ↦ ?_
            exact max_le (Real.exp_pos _).le
              (by linarith [Real.add_one_le_exp (-edgeSampleProb m y e)])
        _ = Real.exp (-∑ e ∈ cutEdges cinst.graph C, edgeSampleProb m y e) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ = Real.exp (-(4 * Real.log (m : ℝ) * cutWeight W C)) := by
            congr 2
            rw [cutWeight_edgeWeightMatrix, Finset.mul_sum]
            exact Finset.sum_congr rfl fun e he ↦ hpeq e he
  have hcompl : {ω : Sym2 V → ℝ | (sampledSubgraph cinst.graph y ω).Connected} =
      (⋃ C ∈ nonTrivialCuts V, badCut C)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, mem_nonTrivialCuts,
      not_exists, badCut]
    rw [connected_iff_forall_nonTrivialCut_nonempty hn_ge2]
    refine forall_congr' fun C ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨e, he⟩ hall
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      rw [mem_cutEdges_mk, sampledSubgraph_adj] at huv
      have heG : s(u, v) ∈ cutEdges cinst.graph C :=
        (mem_cutEdges_mk cinst.graph C u v).mpr ⟨huv.1.1, huv.2⟩
      exact absurd huv.1.2 (not_le.mpr (hall s(u, v) heG))
    · intro hnot
      push Not at hnot
      obtain ⟨e, he, hle⟩ := hnot
      refine ⟨e, ?_⟩
      refine Sym2.ind (fun u v huv hle' ↦ ?_) e he hle
      rw [mem_cutEdges_mk] at huv ⊢
      exact ⟨⟨huv.1, hle'⟩, huv.2⟩
  let bucketIdx (C : Finset V) : ℕ := Nat.floor (2 * (cutWeight W C / lam - 1))
  let K : ℕ := (nonTrivialCuts V).sup bucketIdx + 1
  let B (k : ℕ) : Finset (Finset V) :=
    (nonTrivialCuts V).filter fun C ↦ bucketIdx C = k
  have hcover : (⋃ C ∈ nonTrivialCuts V, badCut C) ⊆
      ⋃ k ∈ Finset.range K, ⋃ C ∈ B k, badCut C := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω ⊢
    obtain ⟨C, hC, hωC⟩ := hω
    have hk_lt : bucketIdx C < K :=
      Nat.lt_succ_of_le (Finset.le_sup (f := bucketIdx) hC)
    exact ⟨bucketIdx C, Finset.mem_range.mpr hk_lt, C,
      Finset.mem_filter.mpr ⟨hC, rfl⟩, hωC⟩
  have hB_bound : ∀ k : ℕ,
      ∑ C ∈ B k, (thresholdMeasure (Sym2 V)).real (badCut C) ≤
        ((n : ℝ) ^ 3 / (m : ℝ) ^ 4) * ((n : ℝ) / (m : ℝ) ^ 2) ^ k := by
    intro k
    have hB_sub : B k ⊆ alphaMinCuts W (((k : ℝ) + 3) / 2) := by
      intro C hC
      have hCf := Finset.mem_filter.mp hC
      have hCnt : IsNonTrivialCut C := mem_nonTrivialCuts.mp hCf.1
      rw [mem_alphaMinCuts]
      refine ⟨hCnt, ?_⟩
      have hratio_ge : 1 ≤ cutWeight W C / lam :=
        (one_le_div hlam_pos).mpr (realMinCut_le_cutWeight W hCnt)
      have hlt : 2 * (cutWeight W C / lam - 1) < (k : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one (2 * (cutWeight W C / lam - 1))
        have hidx : bucketIdx C = k := hCf.2
        simpa [bucketIdx, hidx] using hfl
      have hdiv_le : cutWeight W C / lam ≤ ((k : ℝ) + 3) / 2 := by linarith
      exact (div_le_iff₀ hlam_pos).mp hdiv_le
    have hB_card : ((B k).card : ℝ) ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ k := by
      have hα : (1 : ℝ) ≤ ((k : ℝ) + 3) / 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkarger := karger_alpha_min_cuts_bound hn_ge2 W hW hlam_pos hα
      have h2α : 2 * (((k : ℝ) + 3) / 2) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [h2α, Real.rpow_natCast] at hkarger
      calc ((B k).card : ℝ) ≤ ((alphaMinCuts W (((k : ℝ) + 3) / 2)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hB_sub
        _ ≤ (n : ℝ) ^ (k + 3) := hkarger
        _ = (n : ℝ) ^ 3 * (n : ℝ) ^ k := by rw [pow_add, mul_comm]
    have hB_prob : ∀ C ∈ B k,
        (thresholdMeasure (Sym2 V)).real (badCut C) ≤
          1 / ((m : ℝ) ^ 4 * ((m : ℝ) ^ 2) ^ k) := by
      intro C hC
      have hCf := Finset.mem_filter.mp hC
      have hCnt : IsNonTrivialCut C := mem_nonTrivialCuts.mp hCf.1
      have hratio_ge : 1 ≤ cutWeight W C / lam :=
        (one_le_div hlam_pos).mpr (realMinCut_le_cutWeight W hCnt)
      have hge_floor : (k : ℝ) ≤ 2 * (cutWeight W C / lam - 1) := by
        have hfl := Nat.floor_le (by linarith : 0 ≤ 2 * (cutWeight W C / lam - 1))
        have hidx : bucketIdx C = k := hCf.2
        simpa [bucketIdx, hidx] using hfl
      have hcut_ge : 1 + (k : ℝ) / 2 ≤ cutWeight W C := by
        have h1 : 1 + (k : ℝ) / 2 ≤ cutWeight W C / lam := by linarith
        have h2 : (1 + (k : ℝ) / 2) * lam ≤ cutWeight W C := (le_div_iff₀ hlam_pos).mp h1
        nlinarith
      calc (thresholdMeasure (Sym2 V)).real (badCut C)
          ≤ Real.exp (-(4 * Real.log (m : ℝ) * cutWeight W C)) := hbad_prob C hCnt
        _ ≤ Real.exp (-(((4 + 2 * k : ℕ) : ℝ) * Real.log (m : ℝ))) := by
            refine Real.exp_le_exp.mpr (neg_le_neg ?_)
            have hcast : ((4 + 2 * k : ℕ) : ℝ) = 4 * (1 + (k : ℝ) / 2) := by push_cast; ring
            rw [hcast]
            nlinarith
        _ = 1 / ((m : ℝ) ^ 4 * ((m : ℝ) ^ 2) ^ k) := by
            rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hm_pos, Real.rpow_natCast,
              pow_add, pow_mul, one_div]
    calc ∑ C ∈ B k, (thresholdMeasure (Sym2 V)).real (badCut C)
        ≤ ∑ _C ∈ B k, (1 / ((m : ℝ) ^ 4 * ((m : ℝ) ^ 2) ^ k)) := Finset.sum_le_sum hB_prob
      _ = ((B k).card : ℝ) * (1 / ((m : ℝ) ^ 4 * ((m : ℝ) ^ 2) ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 3 * (n : ℝ) ^ k) * (1 / ((m : ℝ) ^ 4 * ((m : ℝ) ^ 2) ^ k)) :=
          mul_le_mul_of_nonneg_right hB_card (by positivity)
      _ = ((n : ℝ) ^ 3 / (m : ℝ) ^ 4) * ((n : ℝ) / (m : ℝ) ^ 2) ^ k := by
          rw [div_pow]; ring
  set r : ℝ := (n : ℝ) / (m : ℝ) ^ 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := (div_lt_one (by positivity)).mpr hn_lt_m2
  have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hden : 0 < 1 - r := by linarith
    have hnum : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      field_simp [hden.ne', (show r - 1 ≠ 0 by linarith)]
      ring
    rw [hnum]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) hden.le
  have hunion_meas : MeasurableSet (⋃ C ∈ nonTrivialCuts V, badCut C) :=
    MeasurableSet.biUnion (nonTrivialCuts V).countable_toSet fun C _ ↦ hbad_meas C
  have hunion_le : (thresholdMeasure (Sym2 V)).real (⋃ C ∈ nonTrivialCuts V, badCut C) ≤
      (n : ℝ) ^ 3 / ((m : ℝ) ^ 4 - (n : ℝ) * (m : ℝ) ^ 2) := by
    calc (thresholdMeasure (Sym2 V)).real (⋃ C ∈ nonTrivialCuts V, badCut C)
        ≤ (thresholdMeasure (Sym2 V)).real
            (⋃ k ∈ Finset.range K, ⋃ C ∈ B k, badCut C) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ k ∈ Finset.range K, (thresholdMeasure (Sym2 V)).real (⋃ C ∈ B k, badCut C) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range K, ∑ C ∈ B k, (thresholdMeasure (Sym2 V)).real (badCut C) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range K, ((n : ℝ) ^ 3 / (m : ℝ) ^ 4) * r ^ k :=
          Finset.sum_le_sum fun k _ ↦ hB_bound k
      _ = ((n : ℝ) ^ 3 / (m : ℝ) ^ 4) * ∑ k ∈ Finset.range K, r ^ k := by
          rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) ^ 3 / (m : ℝ) ^ 4) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (n : ℝ) ^ 3 / ((m : ℝ) ^ 4 - (n : ℝ) * (m : ℝ) ^ 2) := by
          have hm4 : (m : ℝ) ^ 4 ≠ 0 := by positivity
          have hm2 : (m : ℝ) ^ 2 ≠ 0 := by positivity
          have hden1 : 1 - r ≠ 0 := by linarith
          have hden2 : (m : ℝ) ^ 4 - (n : ℝ) * (m : ℝ) ^ 2 ≠ 0 := by
            have : (n : ℝ) * (m : ℝ) ^ 2 < (m : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right hn_lt_m2 (by positivity)
            nlinarith
          simp only [r] at hden1 ⊢
          field_simp [hm4, hm2, hden1, hden2]
  rw [hcompl, probReal_compl_eq_one_sub hunion_meas]
  linarith

end SpanningSpecialCase

end Papers.arxiv_2605_06899
