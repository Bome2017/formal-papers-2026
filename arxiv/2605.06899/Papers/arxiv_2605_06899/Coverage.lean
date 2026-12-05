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

public import Papers.arxiv_2605_06899.Defs
public import Papers.arxiv_2605_06899.Preprocessing
public import Papers.arxiv_2605_06899.ProbabilisticTools
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Algorithms for the Coverage Problem (`arXiv:2605.06899`, Section 3)

Formalizes the LP relaxation, linearization, deterministic `k`-approximation algorithm
(Algorithm `alg:2` / Theorem 3.1, `main.tex:263-278`), and randomized `O(log m)`-approximation
algorithm (Algorithm `alg:1` / Theorem 3.2, Lemmas 3.3–3.4, `main.tex:284-332`) for the
heterogeneous min-max `Coverage` problem.

## Formalization notes

In Lemma 3.4 (`main.tex:318-330`), the preprocessed LP enforces `∑ c(i, v) x_{i,v} ≥ 1` on
expensive vertices, so the preprocessed LP optimum `M` satisfies `M ≤ max OPT 1 ≤ 2 · OPT`
rather than `M ≤ OPT`. We prove both the exact LP bound `6 ln m · M` (`coverage_logM_cost_prob_lp`)
and the repaired `12 ln m · OPT` bound (`coverage_logM_cost_prob`, preserving Theorem 3.2's
`O(log m)` guarantee); see `CoverageCounterexample.lean` for a counterexample showing that the
literal `6 ln m · OPT` bound fails with probability tending to `1` as `m → ∞`.

## Main definitions

* `CoverageLPFeasible`, `PreprocessedCoverageLPFeasible`, `LinearizedCoverageLPFeasible`.
* `kApproxRounding`, `logMRounding`, `k3CoverageInstance`.

## Main results

* `exists_linearizedCoverageLP_iff_coverageLP`: equivalence of linearized and `min`-form LPs.
* `coverage_k_approximation`: Theorem 3.1 (`main.tex:272-278`).
* `coverage_logM_feasible_prob`: Lemma 3.3 (`main.tex:301-315`).
* `coverage_logM_cost_prob_lp`, `coverage_logM_cost_prob`: Lemma 3.4 (`main.tex:318-330`, sharp
  repaired form).
* `coverage_logM_approximation`: Theorem 3.2 (`main.tex:296-298`).
* `coverage_nonvacuity_witness`: concrete non-degenerate witness on `K₃`.
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory

section CoverageLP

variable {V ι : Type*} [DecidableEq ι]

/-- Feasibility of a fractional solution `(x, M)` for the basic `Coverage` LP relaxation
(constraints (246), (247), and `x_{i,v} ∈ [0, 1]`, without the preprocessing constraint (248-251);
used for the warmup `k`-approximation as noted in `main.tex:261`). -/
structure CoverageLPFeasible (inst : NetworkInstance V ι) (x : ι → V → ℝ) (M : ℝ) : Prop where
  /-- Each fractional variable lies in `[0, 1]`. -/
  bounds : ∀ v, ∀ i ∈ inst.avail v, 0 ≤ x i v ∧ x i v ≤ 1
  /-- Vertex fractional cost constraint (246): `∑_{i ∈ λ(v)} c(i, v) x_{i,v} ≤ M`. -/
  cost_le : ∀ v, ∑ i ∈ inst.avail v, inst.cost i v * x i v ≤ M
  /-- Edge coverage constraint (247): `∑_{i ∈ λ(u) ∩ λ(v)} min(x_{i,u}, x_{i,v}) ≥ 1`. -/
  edge_cov : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
    1 ≤ ∑ i ∈ inst.avail u ∩ inst.avail v, min (x i u) (x i v)

/-- Feasibility for the preprocessed `Coverage` LP relaxation (constraints (245)-(252),
`main.tex:245-253`). -/
structure PreprocessedCoverageLPFeasible (inst : NetworkInstance V ι) (x : ι → V → ℝ) (M : ℝ) :
    Prop extends CoverageLPFeasible inst x M where
  /-- Cheap-vertex constraint (249): `x_{i,v} = 1` whenever `∑ c(i,v) < 1`. -/
  cheap_eq_one : ∀ v, inst.IsCheap v → ∀ i ∈ inst.avail v, x i v = 1
  /-- Expensive-vertex constraint (250): `∑ c(i,v) x_{i,v} ≥ 1` whenever `∑ c(i,v) ≥ 1`. -/
  expensive_ge_one : ∀ v, inst.IsExpensive v → 1 ≤ ∑ i ∈ inst.avail v, inst.cost i v * x i v

/-- Linearized `Coverage` LP relaxation with auxiliary edge-interface variables `z_{i, uv}`
(`main.tex:255`). -/
structure LinearizedCoverageLPFeasible (inst : NetworkInstance V ι)
    (x : ι → V → ℝ) (z : ι → Sym2 V → ℝ) (M : ℝ) : Prop where
  /-- Fractional bounds `x_{i,v} ∈ [0, 1]`. -/
  bounds : ∀ v, ∀ i ∈ inst.avail v, 0 ≤ x i v ∧ x i v ≤ 1
  /-- Vertex cost constraint (246). -/
  cost_le : ∀ v, ∑ i ∈ inst.avail v, inst.cost i v * x i v ≤ M
  /-- Linearization constraint `z_{i, uv} ≤ x_{i, u}` (`main.tex:255`). -/
  z_le_left : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
    ∀ i ∈ inst.avail u ∩ inst.avail v, z i s(u, v) ≤ x i u
  /-- Linearization constraint `z_{i, uv} ≤ x_{i, v}` (`main.tex:255`). -/
  z_le_right : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
    ∀ i ∈ inst.avail u ∩ inst.avail v, z i s(u, v) ≤ x i v
  /-- Linearized coverage constraint `∑_{i ∈ λ(u) ∩ λ(v)} z_{i, uv} ≥ 1` (`main.tex:255`). -/
  edge_cov : ∀ ⦃u v : V⦄, inst.graph.Adj u v →
    1 ≤ ∑ i ∈ inst.avail u ∩ inst.avail v, z i s(u, v)

/-- Equivalence of the linearized LP and the `min`-form LP (`main.tex:255`). -/
theorem exists_linearizedCoverageLP_iff_coverageLP (inst : NetworkInstance V ι)
    (x : ι → V → ℝ) (M : ℝ) :
    (∃ z : ι → Sym2 V → ℝ, LinearizedCoverageLPFeasible inst x z M) ↔
      CoverageLPFeasible inst x M := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨hz.bounds, hz.cost_le, fun u v huv ↦ ?_⟩
    exact (hz.edge_cov huv).trans (Finset.sum_le_sum fun i hi ↦
      le_min (hz.z_le_left huv i hi) (hz.z_le_right huv i hi))
  · intro hx
    refine ⟨fun i e ↦ Sym2.lift ⟨fun u v ↦ min (x i u) (x i v),
      fun u v ↦ min_comm _ _⟩ e, ?_⟩
    exact ⟨hx.bounds, hx.cost_le,
      fun _ _ _ _ _ ↦ min_le_left _ _,
      fun _ _ _ _ _ ↦ min_le_right _ _,
      fun _ _ huv ↦ hx.edge_cov huv⟩

/-- The basic `Coverage` LP relaxation has a feasible solution of value `OPT`. -/
theorem exists_coverageLP_le_opt [Fintype V] (inst : NetworkInstance V ι) :
    ∃ x : ι → V → ℝ, CoverageLPFeasible inst x inst.coverageOpt := by
  classical
  obtain ⟨act, hcov, hopt⟩ := inst.exists_optimal_coveringAssignment
  have hcov_iff := (inst.isCoveringAssignment_iff act).mp hcov
  refine ⟨fun i v ↦ if i ∈ act v then 1 else 0, ?_, ?_, ?_⟩
  · intro v i _
    split_ifs <;> norm_num
  · intro v
    have hsum : ∑ i ∈ inst.avail v, inst.cost i v * (if i ∈ act v then (1 : ℝ) else 0) =
        inst.vertexCost act v := by
      rw [inst.vertexCost_eq_sum]
      calc ∑ i ∈ inst.avail v, inst.cost i v * (if i ∈ act v then (1 : ℝ) else 0)
          = ∑ i ∈ inst.avail v, if i ∈ act v then inst.cost i v else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ = ∑ i ∈ (inst.avail v).filter (· ∈ act v), inst.cost i v := by
            rw [Finset.sum_filter]
        _ = ∑ i ∈ act v, inst.cost i v := by
            congr 1
            ext i
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hi ↦ hcov_iff.1.subset v hi
    rw [hsum, ← hopt]
    exact inst.vertexCost_le_maxCost act v
  · intro u v huv
    obtain ⟨i₀, hi₀⟩ := hcov_iff.2 huv
    have hi₀_u : i₀ ∈ act u := (Finset.mem_inter.mp hi₀).1
    have hi₀_v : i₀ ∈ act v := (Finset.mem_inter.mp hi₀).2
    have hi₀_av : i₀ ∈ inst.avail u ∩ inst.avail v :=
      Finset.mem_inter.mpr ⟨hcov_iff.1.subset u hi₀_u, hcov_iff.1.subset v hi₀_v⟩
    have hterm : (1 : ℝ) ≤
        min (if i₀ ∈ act u then (1 : ℝ) else 0) (if i₀ ∈ act v then (1 : ℝ) else 0) := by
      simp [hi₀_u, hi₀_v]
    refine hterm.trans (Finset.single_le_sum
      (f := fun i ↦ min (if i ∈ act u then (1 : ℝ) else 0) (if i ∈ act v then (1 : ℝ) else 0))
      (fun i _ ↦ ?_) hi₀_av)
    exact le_min (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

/-- For any preprocessed `Coverage` instance (`OPT ≥ 1/2`), the preprocessed LP relaxation admits a
feasible solution with objective value `M = max OPT 1 ≤ 2 · OPT`. -/
theorem exists_preprocessedCoverageLP_le_two_opt [Fintype V] (inst : NetworkInstance V ι)
    (hpre : inst.IsPreprocessedCoverage) :
    ∃ x : ι → V → ℝ,
      PreprocessedCoverageLPFeasible inst x (max inst.coverageOpt 1) ∧
      max inst.coverageOpt 1 ≤ 2 * inst.coverageOpt := by
  obtain ⟨act, hcov, hopt⟩ := inst.exists_optimal_coveringAssignment
  have hcov_iff := (inst.isCoveringAssignment_iff act).mp hcov
  obtain ⟨hbounds, hact1, hcheap, hexp, hcost⟩ :=
    inst.liftToPreprocessedFractional_spec hcov_iff.1
  refine ⟨inst.liftToPreprocessedFractional act, ⟨⟨hbounds, ?_, ?_⟩, hcheap, hexp⟩, ?_⟩
  · intro v
    refine (hcost v).trans (max_le_max_right 1 ?_)
    rw [← hopt]
    exact inst.vertexCost_le_maxCost act v
  · intro u v huv
    obtain ⟨i₀, hi₀⟩ := hcov_iff.2 huv
    have hi₀_u : i₀ ∈ act u := (Finset.mem_inter.mp hi₀).1
    have hi₀_v : i₀ ∈ act v := (Finset.mem_inter.mp hi₀).2
    have hi₀_av : i₀ ∈ inst.avail u ∩ inst.avail v :=
      Finset.mem_inter.mpr ⟨hcov_iff.1.subset u hi₀_u, hcov_iff.1.subset v hi₀_v⟩
    have hterm : (1 : ℝ) ≤ min (inst.liftToPreprocessedFractional act i₀ u)
        (inst.liftToPreprocessedFractional act i₀ v) := by
      rw [hact1 u i₀ hi₀_u, hact1 v i₀ hi₀_v, min_self]
    refine hterm.trans (Finset.single_le_sum
      (f := fun i ↦ min (inst.liftToPreprocessedFractional act i u)
        (inst.liftToPreprocessedFractional act i v))
      (fun i hi ↦ ?_) hi₀_av)
    exact le_min (hbounds u i (Finset.mem_inter.mp hi).1).1
      (hbounds v i (Finset.mem_inter.mp hi).2).1
  · have hhalf : (1 : ℝ) / 2 ≤ inst.coverageOpt := (inst.isPreprocessedCoverage_iff).mp hpre |>.2
    exact max_le (by linarith) (by linarith)

/-- Every feasible solution `(x, M)` to the preprocessed `Coverage` LP on a preprocessed instance
satisfies `1/2 ≤ M`. -/
theorem preprocessedCoverageLP_half_le [Fintype V] {inst : NetworkInstance V ι}
    (hpre : inst.IsPreprocessedCoverage) {x : ι → V → ℝ} {M : ℝ}
    (hLP : PreprocessedCoverageLPFeasible inst x M) :
    (1 : ℝ) / 2 ≤ M := by
  by_cases hex : ∃ v : V, inst.IsExpensive v
  · obtain ⟨v, hv⟩ := hex
    have h1 := hLP.expensive_ge_one v hv
    have h2 := hLP.cost_le v
    linarith
  · push Not at hex
    have hall_cheap : ∀ v, inst.IsCheap v := fun v ↦ by
      rcases inst.isCheap_or_isExpensive v with hc | he
      · exact hc
      · exact absurd he (hex v)
    have hmax_le : inst.maxCost inst.avail ≤ M := by
      rw [inst.maxCost_le_iff]
      intro v
      rw [inst.vertexCost_eq_sum]
      calc ∑ i ∈ inst.avail v, inst.cost i v
          = ∑ i ∈ inst.avail v, inst.cost i v * x i v :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hLP.cheap_eq_one v (hall_cheap v) i hi, mul_one]
        _ ≤ M := hLP.cost_le v
    have hopt_le : inst.coverageOpt ≤ inst.maxCost inst.avail :=
      inst.coverageOpt_le inst.isCoveringAssignment_avail
    have hhalf : (1 : ℝ) / 2 ≤ inst.coverageOpt := (inst.isPreprocessedCoverage_iff).mp hpre |>.2
    linarith

end CoverageLP

section KApproximation

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- Deterministic rounding of Algorithm `alg:2` (`main.tex:263-270`): activate interface `i` at
vertex `v` iff `x_{i,v} ≥ 1 / k`. -/
noncomputable def kApproxRounding (inst : NetworkInstance V ι) (x : ι → V → ℝ) (v : V) :
    Finset ι :=
  have : DecidablePred (fun i ↦ 1 / (Fintype.card ι : ℝ) ≤ x i v) := Classical.decPred _
  (inst.avail v).filter fun i ↦ 1 / (Fintype.card ι : ℝ) ≤ x i v

/-- **Theorem 3.1 (Warmup `k`-approximation, `main.tex:272-278`)**: for any feasible solution
`(x, M)` to the `Coverage` LP relaxation, `kApproxRounding inst x` is a covering assignment with
max-cost at most `k · M`. When `M ≤ OPT` (e.g., an optimal LP solution), this yields a
`k`-approximation without preprocessing. -/
theorem coverage_k_approximation (inst : NetworkInstance V ι) {x : ι → V → ℝ} {M : ℝ}
    (hLP : CoverageLPFeasible inst x M) :
    inst.IsCoveringAssignment (kApproxRounding inst x) ∧
      inst.maxCost (kApproxRounding inst x) ≤ (Fintype.card ι : ℝ) * M := by
  classical
  have hmem : ∀ v i, i ∈ kApproxRounding inst x v ↔
      i ∈ inst.avail v ∧ 1 / (Fintype.card ι : ℝ) ≤ x i v := fun v i ↦ by
    simp [kApproxRounding]
  have hcov : inst.IsCoveringAssignment (kApproxRounding inst x) := by
    rw [inst.isCoveringAssignment_iff, inst.isActiveAssignment_iff]
    refine ⟨fun v i hi ↦ ((hmem v i).mp hi).1, fun u v huv ↦ ?_⟩
    set S := inst.avail u ∩ inst.avail v
    have hsum : 1 ≤ ∑ i ∈ S, min (x i u) (x i v) := hLP.edge_cov huv
    have hS_ne : S.Nonempty := inst.edge_avail huv
    have hk_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨hS_ne.choose⟩
      exact_mod_cast hpos
    by_contra hemp
    have hall_lt : ∀ i ∈ S, min (x i u) (x i v) < 1 / (Fintype.card ι : ℝ) := by
      intro i hi
      by_contra hge
      push Not at hge
      have hiu : i ∈ kApproxRounding inst x u :=
        (hmem u i).mpr ⟨(Finset.mem_inter.mp hi).1, hge.trans (min_le_left _ _)⟩
      have hiv : i ∈ kApproxRounding inst x v :=
        (hmem v i).mpr ⟨(Finset.mem_inter.mp hi).2, hge.trans (min_le_right _ _)⟩
      exact hemp ⟨i, Finset.mem_inter.mpr ⟨hiu, hiv⟩⟩
    have hsum_lt : ∑ i ∈ S, min (x i u) (x i v) <
        ∑ _i ∈ S, (1 / (Fintype.card ι : ℝ)) := Finset.sum_lt_sum_of_nonempty hS_ne hall_lt
    have hcard_le : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_le_univ S
    have hrhs : ∑ _i ∈ S, (1 / (Fintype.card ι : ℝ)) ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hk_pos]
      exact hcard_le
    linarith
  refine ⟨hcov, ?_⟩
  rw [inst.maxCost_le_iff]
  intro v
  rw [inst.vertexCost_eq_sum]
  by_cases hk0 : Fintype.card ι = 0
  · have hemp : kApproxRounding inst x v = ∅ := by
      ext i
      exact absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)
    have hM0 : 0 ≤ M := by
      have := hLP.cost_le v
      have hnonneg : 0 ≤ ∑ i ∈ inst.avail v, inst.cost i v * x i v :=
        Finset.sum_nonneg fun i hi ↦ mul_nonneg (inst.cost_nonneg i v) (hLP.bounds v i hi).1
      linarith
    simp [hemp, hk0]
  · have hk_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      have : 0 < Fintype.card ι := Nat.pos_of_ne_zero hk0
      exact_mod_cast this
    calc ∑ i ∈ kApproxRounding inst x v, inst.cost i v
        ≤ ∑ i ∈ kApproxRounding inst x v,
            (Fintype.card ι : ℝ) * (inst.cost i v * x i v) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hxi : 1 / (Fintype.card ι : ℝ) ≤ x i v := ((hmem v i).mp hi).2
          have h1 : 1 ≤ (Fintype.card ι : ℝ) * x i v := by
            have := mul_le_mul_of_nonneg_left hxi hk_pos.le
            rwa [mul_one_div_cancel hk_pos.ne'] at this
          have hc : 0 ≤ inst.cost i v := inst.cost_nonneg i v
          nlinarith
      _ = (Fintype.card ι : ℝ) * ∑ i ∈ kApproxRounding inst x v, inst.cost i v * x i v := by
          rw [Finset.mul_sum]
      _ ≤ (Fintype.card ι : ℝ) * ∑ i ∈ inst.avail v, inst.cost i v * x i v := by
          refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ((hmem v i).mp hi).1) ?_
          intro i hi _
          exact mul_nonneg (inst.cost_nonneg i v) (hLP.bounds v i hi).1
      _ ≤ (Fintype.card ι : ℝ) * M := mul_le_mul_of_nonneg_left (hLP.cost_le v) hk_pos.le

/-- Corollary of Theorem 3.1: with an LP solution of value `≤ OPT`, `kApproxRounding` achieves cost
at most `k · OPT`. -/
theorem coverage_k_approximation_opt (inst : NetworkInstance V ι) {x : ι → V → ℝ} {M : ℝ}
    (hLP : CoverageLPFeasible inst x M) (hM : M ≤ inst.coverageOpt) :
    inst.IsCoveringAssignment (kApproxRounding inst x) ∧
      inst.maxCost (kApproxRounding inst x) ≤ (Fintype.card ι : ℝ) * inst.coverageOpt := by
  obtain ⟨hcov, hcost⟩ := coverage_k_approximation inst hLP
  exact ⟨hcov, hcost.trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))⟩

end KApproximation

section LogMApproximation

variable {V ι : Type*} [Fintype V] [DecidableEq ι]

/-- Randomized threshold rounding of Algorithm `alg:1` (`main.tex:284-294`): given thresholds
`t : ι → ℝ`, activate `i ∈ λ(v)` iff `2 ln m · x_{i,v} ≥ t_i`. -/
noncomputable def logMRounding (inst : NetworkInstance V ι) [DecidableRel inst.graph.Adj]
    (x : ι → V → ℝ) (t : ι → ℝ) (v : V) : Finset ι :=
  have : DecidablePred (fun i ↦ t i ≤ 2 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v) :=
    Classical.decPred _
  (inst.avail v).filter fun i ↦ t i ≤ 2 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v

/-- Membership characterization for `logMRounding`. -/
theorem mem_logMRounding (inst : NetworkInstance V ι) [DecidableRel inst.graph.Adj]
    (x : ι → V → ℝ) (t : ι → ℝ) (v : V) (i : ι) :
    i ∈ logMRounding inst x t v ↔
      i ∈ inst.avail v ∧ t i ≤ 2 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v := by
  classical
  simp [logMRounding]

/-- Measurability of the event that a fixed edge `uv` is uncovered by `logMRounding`. -/
private theorem measurableSet_edge_uncovered (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (u v : V) :
    MeasurableSet {t : ι → ℝ |
      ∀ i ∈ inst.avail u ∩ inst.avail v,
        2 * Real.log (inst.graph.edgeFinset.card : ℝ) * min (x i u) (x i v) < t i} := by
  have heq : {t : ι → ℝ | ∀ i ∈ inst.avail u ∩ inst.avail v,
      2 * Real.log (inst.graph.edgeFinset.card : ℝ) * min (x i u) (x i v) < t i} =
      ⋂ i ∈ inst.avail u ∩ inst.avail v,
        (fun t : ι → ℝ ↦ t i) ⁻¹'
          Set.Ioi (2 * Real.log (inst.graph.edgeFinset.card : ℝ) * min (x i u) (x i v)) := by
    ext t
    simp
  rw [heq]
  exact MeasurableSet.biInter (inst.avail u ∩ inst.avail v).countable_toSet fun i _ ↦
    measurableSet_Ioi.preimage (measurable_pi_apply i)

/-- Measurability of the per-vertex cost exceedance event for `logMRounding`. -/
private theorem measurableSet_vertex_cost_gt (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (x : ι → V → ℝ) (B : ℝ) (v : V) :
    MeasurableSet {t : ι → ℝ | B < inst.vertexCost (logMRounding inst x t) v} := by
  classical
  have hmeas_cost : Measurable fun t : ι → ℝ ↦ inst.vertexCost (logMRounding inst x t) v := by
    have hfun : (fun t : ι → ℝ ↦ inst.vertexCost (logMRounding inst x t) v) =
        fun t ↦ ∑ i ∈ inst.avail v,
          if t i ≤ 2 * Real.log (inst.graph.edgeFinset.card : ℝ) * x i v then
            inst.cost i v
          else 0 := by
      funext t
      rw [inst.vertexCost_eq_sum]
      change ∑ i ∈ (inst.avail v).filter _, inst.cost i v = _
      rw [Finset.sum_filter]
    rw [hfun]
    refine Finset.measurable_sum (inst.avail v) fun i _ ↦ ?_
    exact measurable_const.ite (measurableSet_Iic.preimage (measurable_pi_apply i)) measurable_const
  exact measurableSet_Ioi.preimage hmeas_cost

/-- **Lemma 3.3 (`main.tex:301-315`)**: for any feasible solution `(x, M)` to the `Coverage` LP on
a graph with `m ≥ 1` edges, `logMRounding` returns a covering assignment with probability at least
`1 - 1 / m`. -/
theorem coverage_logM_feasible_prob [Fintype ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] {x : ι → V → ℝ} {M : ℝ} (hLP : CoverageLPFeasible inst x M)
    (hm : 1 ≤ inst.graph.edgeFinset.card) :
    1 - 1 / (inst.graph.edgeFinset.card : ℝ) ≤
      (thresholdMeasure ι).real
        {t : ι → ℝ | inst.IsCoveringAssignment (logMRounding inst x t)} := by
  classical
  set m : ℕ := inst.graph.edgeFinset.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  let badEdge (e : Sym2 V) : Set (ι → ℝ) :=
    Sym2.lift ⟨fun u v ↦ {t : ι → ℝ |
      ∀ i ∈ inst.avail u ∩ inst.avail v,
        2 * Real.log (m : ℝ) * min (x i u) (x i v) < t i},
      fun u v ↦ by
        ext t
        simp only [Set.mem_ofPred_eq, Finset.inter_comm (inst.avail u), min_comm]⟩ e
  have hbad_meas : ∀ e ∈ inst.graph.edgeFinset, MeasurableSet (badEdge e) := fun e _ ↦
    Sym2.ind (fun u v ↦ measurableSet_edge_uncovered inst x u v) e
  have hbad_prob : ∀ e ∈ inst.graph.edgeFinset,
      (thresholdMeasure ι).real (badEdge e) ≤ 1 / (m : ℝ) ^ 2 := by
    intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hadj : inst.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
    change (thresholdMeasure ι).real {t : ι → ℝ | ∀ i ∈ inst.avail u ∩ inst.avail v,
      2 * Real.log (m : ℝ) * min (x i u) (x i v) < t i} ≤ 1 / (m : ℝ) ^ 2
    have ha_nonneg : ∀ i ∈ inst.avail u ∩ inst.avail v,
        0 ≤ 2 * Real.log (m : ℝ) * min (x i u) (x i v) := by
      intro i hi
      refine mul_nonneg (mul_nonneg (by norm_num) hlogm_nonneg) ?_
      exact le_min (hLP.bounds u i (Finset.mem_inter.mp hi).1).1
        (hLP.bounds v i (Finset.mem_inter.mp hi).2).1
    have hexp := thresholdMeasure_real_forall_gt_le_exp (inst.avail u ∩ inst.avail v) ha_nonneg
    refine hexp.trans ?_
    have hsum_ge : 2 * Real.log (m : ℝ) ≤
        ∑ i ∈ inst.avail u ∩ inst.avail v, 2 * Real.log (m : ℝ) * min (x i u) (x i v) := by
      rw [← Finset.mul_sum]
      calc 2 * Real.log (m : ℝ) = 2 * Real.log (m : ℝ) * 1 := (mul_one _).symm
        _ ≤ 2 * Real.log (m : ℝ) *
              ∑ i ∈ inst.avail u ∩ inst.avail v, min (x i u) (x i v) :=
            mul_le_mul_of_nonneg_left (hLP.edge_cov hadj) (by positivity)
    calc Real.exp (-∑ i ∈ inst.avail u ∩ inst.avail v,
            2 * Real.log (m : ℝ) * min (x i u) (x i v))
        ≤ Real.exp (-(2 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hsum_ge)
      _ = 1 / (m : ℝ) ^ 2 := by
          have h2 : 2 * Real.log (m : ℝ) = ((2 : ℕ) : ℝ) * Real.log (m : ℝ) := by norm_num
          rw [Real.exp_neg, h2, mul_comm, Real.exp_mul, Real.exp_log hm_pos, Real.rpow_natCast,
            one_div]
  have hcompl_eq : {t : ι → ℝ | inst.IsCoveringAssignment (logMRounding inst x t)} =
      (⋃ e ∈ inst.graph.edgeFinset, badEdge e)ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    rw [inst.isCoveringAssignment_iff, inst.isActiveAssignment_iff]
    constructor
    · rintro ⟨_, hcov⟩ e he
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      have hadj : inst.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
      obtain ⟨i, hi⟩ := hcov hadj
      have hiu := (mem_logMRounding inst x t u i).mp (Finset.mem_inter.mp hi).1
      have hiv := (mem_logMRounding inst x t v i).mp (Finset.mem_inter.mp hi).2
      change ¬∀ j ∈ inst.avail u ∩ inst.avail v,
        2 * Real.log (m : ℝ) * min (x j u) (x j v) < t j
      push Not
      refine ⟨i, Finset.mem_inter.mpr ⟨hiu.1, hiv.1⟩, ?_⟩
      rcases le_total (x i u) (x i v) with h | h
      · rw [min_eq_left h]; exact hiu.2
      · rw [min_eq_right h]; exact hiv.2
    · intro hnot
      refine ⟨fun v i hi ↦ ((mem_logMRounding inst x t v i).mp hi).1, fun u v huv ↦ ?_⟩
      have he : s(u, v) ∈ inst.graph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hnuv := hnot s(u, v) he
      change ¬∀ i ∈ inst.avail u ∩ inst.avail v,
        2 * Real.log (m : ℝ) * min (x i u) (x i v) < t i at hnuv
      push Not at hnuv
      obtain ⟨i, hi, hle⟩ := hnuv
      refine ⟨i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · refine (mem_logMRounding inst x t u i).mpr ⟨(Finset.mem_inter.mp hi).1, hle.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      · refine (mem_logMRounding inst x t v i).mpr ⟨(Finset.mem_inter.mp hi).2, hle.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hunion_meas : MeasurableSet (⋃ e ∈ inst.graph.edgeFinset, badEdge e) :=
    MeasurableSet.biUnion inst.graph.edgeFinset.countable_toSet hbad_meas
  have hunion_le : (thresholdMeasure ι).real (⋃ e ∈ inst.graph.edgeFinset, badEdge e) ≤
      1 / (m : ℝ) := by
    calc (thresholdMeasure ι).real (⋃ e ∈ inst.graph.edgeFinset, badEdge e)
        ≤ ∑ e ∈ inst.graph.edgeFinset, (thresholdMeasure ι).real (badEdge e) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _e ∈ inst.graph.edgeFinset, (1 / (m : ℝ) ^ 2) := Finset.sum_le_sum hbad_prob
      _ = (m : ℝ) * (1 / (m : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
  rw [hcompl_eq, probReal_compl_eq_one_sub hunion_meas]
  linarith

/-- Per-vertex cost tail bound for `logMRounding` (`main.tex:322-329`): for any preprocessed
instance with `m ≥ 2` edges, any feasible preprocessed LP solution `(x, M)`, and any vertex `v`,
`Pr[cost(v, λ_A) > 6 ln m · M] ≤ 1 / m²`. -/
private theorem coverage_logM_vertex_cost_bad_prob [Fintype ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (hpre : inst.IsPreprocessedCoverage)
    {x : ι → V → ℝ} {M : ℝ} (hLP : PreprocessedCoverageLPFeasible inst x M)
    (hm : 2 ≤ inst.graph.edgeFinset.card) (v : V) :
    (thresholdMeasure ι).real
      {t : ι → ℝ | 6 * Real.log (inst.graph.edgeFinset.card : ℝ) * M <
        inst.vertexCost (logMRounding inst x t) v} ≤
      1 / (inst.graph.edgeFinset.card : ℝ) ^ 2 := by
  classical
  set m : ℕ := inst.graph.edgeFinset.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hM_half : (1 : ℝ) / 2 ≤ M := preprocessedCoverageLP_half_le hpre hLP
  rcases inst.isCheap_or_isExpensive v with hcheap | hexp
  · have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogm_gt : (1 : ℝ) / 2 < Real.log (m : ℝ) :=
      hlog2.trans_le (Real.log_le_log (by norm_num) hm_ge2)
    have h1_le : (1 : ℝ) ≤ 6 * Real.log (m : ℝ) * M := by nlinarith
    have hemp : {t : ι → ℝ | 6 * Real.log (m : ℝ) * M <
        inst.vertexCost (logMRounding inst x t) v} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hact : inst.IsActiveAssignment (logMRounding inst x t) := by
        rw [inst.isActiveAssignment_iff]
        intro w i hi
        exact ((mem_logMRounding inst x t w i).mp hi).1
      exact (inst.vertexCost_lt_one_of_isCheap hact hcheap).le.trans h1_le
    rw [hemp, measureReal_empty]
    positivity
  · let X : ι → (ι → ℝ) → ℝ := fun i t ↦
      if i ∈ inst.avail v ∧ t i ≤ 2 * Real.log (m : ℝ) * x i v then 1 else 0
    let w : ι → ℝ := fun i ↦ if i ∈ inst.avail v then inst.cost i v else 0
    have hcost_eq : ∀ t, inst.vertexCost (logMRounding inst x t) v = ∑ i : ι, w i * X i t := by
      intro t
      rw [inst.vertexCost_eq_sum]
      calc ∑ i ∈ logMRounding inst x t v, inst.cost i v
          = ∑ i ∈ inst.avail v,
              if t i ≤ 2 * Real.log (m : ℝ) * x i v then inst.cost i v else 0 := by
            rw [← Finset.sum_filter]
            rfl
        _ = ∑ i : ι, if i ∈ inst.avail v then
              (if t i ≤ 2 * Real.log (m : ℝ) * x i v then inst.cost i v else 0) else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : ι, w i * X i t := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h1 : i ∈ inst.avail v <;>
              by_cases h2 : t i ≤ 2 * Real.log (m : ℝ) * x i v <;>
              simp [w, X, h1, h2]
    have hindep : iIndepFun X (thresholdMeasure ι) := by
      have hcoord := iIndepFun_thresholdCoord ι
      refine hcoord.comp (fun i r ↦
        if i ∈ inst.avail v ∧ r ≤ 2 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0) fun i ↦ ?_
      by_cases hi : i ∈ inst.avail v
      · simp only [hi, true_and]
        exact measurable_const.ite measurableSet_Iic measurable_const
      · simp only [hi, false_and, ↓reduceIte]
        exact measurable_const
    have hmeas : ∀ i, Measurable (X i) := fun i ↦ by
      by_cases hi : i ∈ inst.avail v
      · have hset : MeasurableSet {t : ι → ℝ | t i ≤ 2 * Real.log (m : ℝ) * x i v} :=
          measurableSet_Iic.preimage (measurable_pi_apply i)
        have hfun : X i = fun t ↦ if t i ≤ 2 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0 := by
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
      · exact ⟨inst.cost_nonneg i v, (inst.isPreprocessedCoverage_iff).mp hpre |>.1 v i hi⟩
      · exact ⟨le_rfl, zero_le_one⟩
    set μhat : ℝ := 2 * Real.log (m : ℝ) * ∑ i ∈ inst.avail v, inst.cost i v * x i v
    have hsum_ge1 : 1 ≤ ∑ i ∈ inst.avail v, inst.cost i v * x i v := hLP.expensive_ge_one v hexp
    have hμhat_ge : 2 * Real.log (m : ℝ) ≤ μhat := by nlinarith
    have hμhat_nonneg : 0 ≤ μhat := by linarith
    have hmean_le : ∫ t, (∑ i : ι, w i * X i t) ∂(thresholdMeasure ι) ≤ μhat := by
      have hint_term : ∀ i : ι, Integrable (fun t ↦ w i * X i t) (thresholdMeasure ι) := fun i ↦ by
        refine Integrable.const_mul ?_ (w i)
        by_cases hi : i ∈ inst.avail v
        · have hfun : X i = fun t : ι → ℝ ↦
              if t i ≤ 2 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0 := by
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
        _ = ∑ i ∈ inst.avail v,
              inst.cost i v * min 1 (2 * Real.log (m : ℝ) * x i v) := by
            rw [← Finset.sum_subset (Finset.subset_univ (inst.avail v)) (fun i _ hi ↦ by
              simp [w, hi])]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [w, hi, ↓reduceIte]
            congr 1
            have hXi : X i = fun t ↦ if t i ≤ 2 * Real.log (m : ℝ) * x i v then (1 : ℝ) else 0 := by
              funext t; simp [X, hi]
            rw [hXi]
            exact integral_threshold_indicator_le i
              (mul_nonneg (by positivity) (hLP.bounds v i hi).1)
        _ ≤ ∑ i ∈ inst.avail v, inst.cost i v * (2 * Real.log (m : ℝ) * x i v) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (min_le_right _ _) (inst.cost_nonneg i v)
        _ = μhat := by
            simp only [μhat, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h3μ_le : 3 * μhat ≤ 6 * Real.log (m : ℝ) * M := by
      have hcostM := hLP.cost_le v
      nlinarith
    have hsub : {t : ι → ℝ | 6 * Real.log (m : ℝ) * M <
        inst.vertexCost (logMRounding inst x t) v} ⊆
        {t : ι → ℝ | 3 * μhat ≤ ∑ i : ι, w i * X i t} := by
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht ⊢
      rw [← hcost_eq t]
      linarith
    have hchern := weighted_chernoff_three_mul_le_exp hindep hmeas hX_range hw_range
      hμhat_nonneg hmean_le
    calc (thresholdMeasure ι).real
          {t : ι → ℝ | 6 * Real.log (m : ℝ) * M < inst.vertexCost (logMRounding inst x t) v}
        ≤ (thresholdMeasure ι).real {t : ι → ℝ | 3 * μhat ≤ ∑ i : ι, w i * X i t} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-μhat) := hchern
      _ ≤ Real.exp (-(2 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hμhat_ge)
      _ = 1 / (m : ℝ) ^ 2 := by
          rw [Real.exp_neg,
            show 2 * Real.log (m : ℝ) = ((2 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
            mul_comm, Real.exp_mul, Real.exp_log hm_pos, Real.rpow_natCast, one_div]

/-- **Lemma 3.4 (sharp LP form, `main.tex:318-330`)**: for any preprocessed `Coverage` instance
with `m ≥ 2` edges and any feasible preprocessed LP solution `(x, M)`, `logMRounding` returns a
solution of max-cost at most `6 ln m · M` with probability at least `1 - n / m²`. -/
theorem coverage_logM_cost_prob_lp [Fintype ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (hpre : inst.IsPreprocessedCoverage)
    {x : ι → V → ℝ} {M : ℝ} (hLP : PreprocessedCoverageLPFeasible inst x M)
    (hm : 2 ≤ inst.graph.edgeFinset.card) :
    1 - (Fintype.card V : ℝ) / (inst.graph.edgeFinset.card : ℝ) ^ 2 ≤
      (thresholdMeasure ι).real
        {t : ι → ℝ | inst.maxCost (logMRounding inst x t) ≤
          6 * Real.log (inst.graph.edgeFinset.card : ℝ) * M} := by
  set m : ℕ := inst.graph.edgeFinset.card
  let badV (v : V) : Set (ι → ℝ) :=
    {t : ι → ℝ | 6 * Real.log (m : ℝ) * M < inst.vertexCost (logMRounding inst x t) v}
  have hcompl : {t : ι → ℝ | inst.maxCost (logMRounding inst x t) ≤
      6 * Real.log (m : ℝ) * M} = (⋃ v ∈ (Finset.univ : Finset V), badV v)ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ,
      not_exists, badV, not_lt, inst.maxCost_le_iff, true_imp_iff]
  have hunion_meas : MeasurableSet (⋃ v ∈ (Finset.univ : Finset V), badV v) :=
    MeasurableSet.biUnion Finset.univ.countable_toSet fun v _ ↦
      measurableSet_vertex_cost_gt inst x (6 * Real.log (m : ℝ) * M) v
  have hunion_le : (thresholdMeasure ι).real (⋃ v ∈ (Finset.univ : Finset V), badV v) ≤
      (Fintype.card V : ℝ) / (m : ℝ) ^ 2 := by
    calc (thresholdMeasure ι).real (⋃ v ∈ (Finset.univ : Finset V), badV v)
        ≤ ∑ v ∈ (Finset.univ : Finset V), (thresholdMeasure ι).real (badV v) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), (1 / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun v _ ↦ coverage_logM_vertex_cost_bad_prob inst hpre hLP hm v
      _ = (Fintype.card V : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hcompl, probReal_compl_eq_one_sub hunion_meas]
  linarith

/-- **Lemma 3.4 (repaired OPT form, `main.tex:318-330`)**: for any preprocessed `Coverage` instance
with `m ≥ 2` edges and any preprocessed LP solution `(x, M)` with `M ≤ 2 · OPT` (such as an optimal
preprocessed LP solution), `logMRounding` returns a solution of max-cost at most `12 ln m · OPT`
with probability at least `1 - (m + 1) / m²`. -/
theorem coverage_logM_cost_prob [Fintype ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (hpre : inst.IsPreprocessedCoverage)
    {x : ι → V → ℝ} {M : ℝ} (hLP : PreprocessedCoverageLPFeasible inst x M)
    (hM : M ≤ 2 * inst.coverageOpt) (hm : 2 ≤ inst.graph.edgeFinset.card) :
    1 - ((inst.graph.edgeFinset.card : ℝ) + 1) / (inst.graph.edgeFinset.card : ℝ) ^ 2 ≤
      (thresholdMeasure ι).real
        {t : ι → ℝ | inst.maxCost (logMRounding inst x t) ≤
          12 * Real.log (inst.graph.edgeFinset.card : ℝ) * inst.coverageOpt} := by
  set m : ℕ := inst.graph.edgeFinset.card
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hn_le : (Fintype.card V : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast card_le_edgeFinset_card_add_one inst.connected
  have hsub : {t : ι → ℝ | inst.maxCost (logMRounding inst x t) ≤ 6 * Real.log (m : ℝ) * M} ⊆
      {t : ι → ℝ | inst.maxCost (logMRounding inst x t) ≤
        12 * Real.log (m : ℝ) * inst.coverageOpt} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    nlinarith
  have h1 := coverage_logM_cost_prob_lp inst hpre hLP hm
  have h2 : (Fintype.card V : ℝ) / (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hn_le (by positivity)
  exact (by linarith : 1 - ((m : ℝ) + 1) / (m : ℝ) ^ 2 ≤
    1 - (Fintype.card V : ℝ) / (m : ℝ) ^ 2).trans (h1.trans (measureReal_mono hsub))

/-- **Theorem 3.2 (`main.tex:296-298`)**: Algorithm `alg:1` is an `O(log m)`-approximation
algorithm for the preprocessed `Coverage` problem that succeeds with high probability. Specifically,
for any preprocessed instance with `m ≥ 2` edges and any preprocessed LP solution `(x, M)` with
`M ≤ 2 · OPT` (in particular any optimal preprocessed LP solution), `logMRounding` simultaneously
produces a covering assignment and achieves max-cost at most `12 ln m · OPT` with probability at
least `1 - (2m + 1) / m²`. -/
theorem coverage_logM_approximation [Fintype ι] (inst : NetworkInstance V ι)
    [DecidableRel inst.graph.Adj] (hpre : inst.IsPreprocessedCoverage)
    {x : ι → V → ℝ} {M : ℝ} (hLP : PreprocessedCoverageLPFeasible inst x M)
    (hM : M ≤ 2 * inst.coverageOpt) (hm : 2 ≤ inst.graph.edgeFinset.card) :
    1 - (2 * (inst.graph.edgeFinset.card : ℝ) + 1) / (inst.graph.edgeFinset.card : ℝ) ^ 2 ≤
      (thresholdMeasure ι).real
        {t : ι → ℝ | inst.IsCoveringAssignment (logMRounding inst x t) ∧
          inst.maxCost (logMRounding inst x t) ≤
            12 * Real.log (inst.graph.edgeFinset.card : ℝ) * inst.coverageOpt} := by
  set m : ℕ := inst.graph.edgeFinset.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let A : Set (ι → ℝ) := {t | inst.IsCoveringAssignment (logMRounding inst x t)}
  let B : Set (ι → ℝ) :=
    {t | inst.maxCost (logMRounding inst x t) ≤ 12 * Real.log (m : ℝ) * inst.coverageOpt}
  have hA : 1 - 1 / (m : ℝ) ≤ (thresholdMeasure ι).real A :=
    coverage_logM_feasible_prob inst hLP.toCoverageLPFeasible (by omega)
  have hB : 1 - ((m : ℝ) + 1) / (m : ℝ) ^ 2 ≤ (thresholdMeasure ι).real B :=
    coverage_logM_cost_prob inst hpre hLP hM hm
  have hB_meas : MeasurableSet B := by
    have hcompl : B = (⋃ v ∈ (Finset.univ : Finset V),
        {t : ι → ℝ | 12 * Real.log (m : ℝ) * inst.coverageOpt <
          inst.vertexCost (logMRounding inst x t) v})ᶜ := by
      ext t
      simp only [B, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ,
        not_exists, not_lt, inst.maxCost_le_iff, true_imp_iff]
    rw [hcompl]
    exact (MeasurableSet.biUnion Finset.univ.countable_toSet fun v _ ↦
      measurableSet_vertex_cost_gt inst x _ v).compl
  have hAB : (thresholdMeasure ι).real A + (thresholdMeasure ι).real B - 1 ≤
      (thresholdMeasure ι).real (A ∩ B) := by
    have h1 : (thresholdMeasure ι).real (A ∪ B) ≤ 1 := by
      calc (thresholdMeasure ι).real (A ∪ B) ≤ (thresholdMeasure ι).real Set.univ :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have h2 : (thresholdMeasure ι).real (A ∪ B) + (thresholdMeasure ι).real (A ∩ B) =
        (thresholdMeasure ι).real A + (thresholdMeasure ι).real B :=
      measureReal_union_add_inter hB_meas
    linarith
  have harith : 1 - (2 * (m : ℝ) + 1) / (m : ℝ) ^ 2 =
      (1 - 1 / (m : ℝ)) + (1 - ((m : ℝ) + 1) / (m : ℝ) ^ 2) - 1 := by
    field_simp [hm_pos.ne']
    ring
  rw [harith]
  exact (by linarith : (1 - 1 / (m : ℝ)) + (1 - ((m : ℝ) + 1) / (m : ℝ) ^ 2) - 1 ≤
    (thresholdMeasure ι).real A + (thresholdMeasure ι).real B - 1).trans hAB

end LogMApproximation

section NonVacuityWitness

/-- Concrete non-degenerate `Coverage` instance on `K₃` (`Fin 3`, 3 edges, 2 interfaces `Fin 2`)
with heterogeneous costs witnessing joint satisfiability of `IsPreprocessedCoverage`,
`PreprocessedCoverageLPFeasible`, and the hypotheses of Theorems 3.1 and 3.2. -/
noncomputable def k3CoverageInstance : NetworkInstance (Fin 3) (Fin 2) where
  graph := ⊤
  connected := SimpleGraph.connected_top
  avail _ := Finset.univ
  edge_avail _ _ _ := ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  cost i v := if i = 0 then 1 else (if v = 0 then 1 else 1 / 2)
  cost_nonneg i v := by split_ifs <;> norm_num

/-- Non-vacuity witness for the `Coverage` results (Theorems 3.1 and 3.2, Lemmas 3.3 and 3.4):
`k3CoverageInstance` has 3 edges, `OPT = 1`, is preprocessed, and admits a feasible preprocessed
LP solution of objective value `1 ≤ 2 · OPT`. -/
theorem coverage_nonvacuity_witness :
    let inst := k3CoverageInstance
    inst.IsPreprocessedCoverage ∧
    (∃ x : Fin 2 → Fin 3 → ℝ,
      PreprocessedCoverageLPFeasible inst x 1 ∧
      (1 : ℝ) ≤ 2 * inst.coverageOpt) ∧
    ∀ [DecidableRel inst.graph.Adj], 2 ≤ inst.graph.edgeFinset.card := by
  intro inst
  have hgraph : inst.graph = ⊤ := rfl
  have hopt_eq : inst.coverageOpt = 1 := by
    apply le_antisymm
    · let act0 : Fin 3 → Finset (Fin 2) := fun _ ↦ {0}
      have hcov0 : inst.IsCoveringAssignment act0 := by
        rw [inst.isCoveringAssignment_iff, inst.isActiveAssignment_iff]
        exact ⟨fun _ _ _ ↦ Finset.mem_univ _, fun _ _ _ ↦ ⟨0, by simp [act0]⟩⟩
      calc inst.coverageOpt ≤ inst.maxCost act0 := inst.coverageOpt_le hcov0
        _ ≤ 1 := by
            rw [inst.maxCost_le_iff]
            intro v
            rw [inst.vertexCost_eq_sum]
            fin_cases v <;> simp [act0, inst, k3CoverageInstance]
    · obtain ⟨act, hcov, heq⟩ := inst.exists_optimal_coveringAssignment
      rw [← heq]
      have hcov_iff := (inst.isCoveringAssignment_iff act).mp hcov
      have hadj : inst.graph.Adj 0 1 := by
        rw [hgraph]; decide
      obtain ⟨i, hi⟩ := hcov_iff.2 hadj
      have hi0 : i ∈ act 0 := (Finset.mem_inter.mp hi).1
      have hle : inst.cost i 0 ≤ inst.maxCost act :=
        (inst.cost_le_vertexCost act hi0).trans (inst.vertexCost_le_maxCost act 0)
      have hcost1 : inst.cost i 0 = 1 := by
        fin_cases i <;> simp [inst, k3CoverageInstance]
      linarith
  have hpre : inst.IsPreprocessedCoverage := by
    rw [inst.isPreprocessedCoverage_iff]
    refine ⟨fun v i _ ↦ ?_, by linarith⟩
    fin_cases i <;> fin_cases v <;> simp [inst, k3CoverageInstance] <;> norm_num
  refine ⟨hpre, ⟨fun i _ ↦ if i = 0 then 1 else 0, ?_, by linarith⟩, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro _ i _
      fin_cases i <;> norm_num
    · intro v
      fin_cases v <;> simp [inst, k3CoverageInstance]
    · intro u v _
      simp [inst, k3CoverageInstance]
    · intro v hcheap
      have hvc : 1 ≤ inst.vertexAvailCost v := by
        rw [inst.vertexAvailCost_eq_sum]
        fin_cases v <;> simp [inst, k3CoverageInstance]
      have hlt := (inst.isCheap_iff v).mp hcheap
      linarith
    · intro v _
      fin_cases v <;> simp [inst, k3CoverageInstance]
  · intro _
    have hset : inst.graph.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, hgraph]
    rw [hset]
    decide

end NonVacuityWitness

end Papers.arxiv_2605_06899
