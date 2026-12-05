module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Guastalla, Jean-François Côté,
   Roberto Aringhieri, "The Stochastic Team Orienteering Problem", arXiv:2608.29119,
   https://arxiv.org/abs/2608.29119. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29119.Formulation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stochastic Team Orienteering Problem: Euclidean Instances and Witnesses

Euclidean STOP instances in $\mathbb{R}^2$ with arc mean $\mu_{ij} = t_{ij}$ and variance
$\sigma^2_{ij} = \sqrt{t_{ij}}$, proofs of the mean and variance triangle inequalities, a concrete
non-degenerate 4-vertex Euclidean benchmark instance witnessing `IsFeasibleFirstStage` with
strictly positive recourse, and counterexamples showing that `IsLiteralRelaxedFirstStage` does not
imply `SatisfiesDepotBoundary` or `SatisfiesSubtourElim`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29119.euclideanStopInstance`,
  `Papers.arxiv_2608_29119.euclideanStopInstance_meanTriangleIneq`,
  `Papers.arxiv_2608_29119.euclideanStopInstance_varTriangleIneq`,
  `Papers.arxiv_2608_29119.euclideanStopInstance_pos_customer_mean`
- `Papers.arxiv_2608_29119.benchmarkFin4Pos`,
  `Papers.arxiv_2608_29119.benchmarkFin4Stop`,
  `Papers.arxiv_2608_29119.benchmarkFin4Stop_isFeasibleRoute`,
  `Papers.arxiv_2608_29119.exists_isFeasibleFirstStage_pos_recourse`
- `Papers.arxiv_2608_29119.exists_literalRelaxedFirstStage_not_satisfiesDepotBoundary`,
  `Papers.arxiv_2608_29119.exists_literalRelaxedFirstStage_not_satisfiesSubtourElim`

## Source correspondence

`main.tex`.

## Formalization Notes

See `README.md#formalization-notes` for explicit depot-boundary conditions.
-/

public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2608_29119

/-! ### Section 1: Euclidean STOP Instances and Triangle Inequalities -/

section EuclideanInstances

/-- Construct a Euclidean STOP instance in $\mathbb{R}^2$ with $\mu_{ij} = \mathrm{dist}(p_i, p_j)$
and $\sigma^2_{ij} = \sqrt{\mathrm{dist}(p_i, p_j)}$. -/
noncomputable def euclideanStopInstance {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    StopInstance V where
  source := source
  sink := sink
  source_ne_sink := source_ne_sink
  profit := profit
  profit_nonneg := profit_nonneg
  μ i j := dist (pos i) (pos j)
  σSq i j := ⟨√(dist (pos i) (pos j)), Real.sqrt_nonneg _⟩
  Tmax := Tmax
  α := α
  fleetSize := fleetSize

lemma euclideanStopInstance_def {V : Type*} (source sink : V) (source_ne_sink : source ≠ sink)
    (profit : V → ℝ) (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α fleetSize =
      { source := source
        sink := sink
        source_ne_sink := source_ne_sink
        profit := profit
        profit_nonneg := profit_nonneg
        μ := fun i j ↦ dist (pos i) (pos j)
        σSq := fun i j ↦ ⟨√(dist (pos i) (pos j)), Real.sqrt_nonneg _⟩
        Tmax := Tmax
        α := α
        fleetSize := fleetSize } := by rfl

@[simp, grind =] theorem euclideanStopInstance_source {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).source = source := by rfl

@[simp, grind =] theorem euclideanStopInstance_sink {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).sink = sink := by rfl

@[simp, grind =] theorem euclideanStopInstance_profit {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) (k : V) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).profit k = profit k := by rfl

@[simp, grind =] theorem euclideanStopInstance_μ {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) (i j : V) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).μ i j = dist (pos i) (pos j) := by rfl

@[simp, grind =] theorem euclideanStopInstance_σSq {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) (i j : V) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).σSq i j = ⟨√(dist (pos i) (pos j)), Real.sqrt_nonneg _⟩ := by rfl

@[simp, grind =] theorem euclideanStopInstance_Tmax {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).Tmax = Tmax := by rfl

@[simp, grind =] theorem euclideanStopInstance_α {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).α = α := by rfl

@[simp, grind =] theorem euclideanStopInstance_fleetSize {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).fleetSize = fleetSize := by rfl

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Every Euclidean STOP instance satisfies the mean travel-time triangle inequality. -/
theorem euclideanStopInstance_meanTriangleIneq {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).MeanTriangleIneq := by
  rw [StopInstance.meanTriangleIneq_def]
  intro i j k _ _ _
  simp [dist_triangle]

/-- Every Euclidean STOP instance satisfies the variance triangle inequality via subadditivity
of `Real.sqrt`. -/
theorem euclideanStopInstance_varTriangleIneq {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).VarTriangleIneq := by
  rw [StopInstance.varTriangleIneq_def]
  intro i j k _ _ _
  change √(dist (pos i) (pos k)) ≤ √(dist (pos i) (pos j)) + √(dist (pos j) (pos k))
  exact (Real.sqrt_le_sqrt (dist_triangle (pos i) (pos j) (pos k))).trans
    (sqrt_add_le_sqrt_add_sqrt dist_nonneg dist_nonneg)

/-- All arc expected travel times in a Euclidean STOP instance are nonnegative. -/
theorem euclideanStopInstance_mu_nonneg {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) (i j : V) :
    0 ≤ (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).μ i j := dist_nonneg

/-- Diagonal arc expectations in a Euclidean STOP instance vanish. -/
theorem euclideanStopInstance_mu_diag {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) (i : V) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).μ i i = 0 := by simp

/-- Diagonal arc variances in a Euclidean STOP instance vanish. -/
theorem euclideanStopInstance_sigmaSq_diag {V : Type*} (source sink : V)
    (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (Tmax α : ℝ) (fleetSize : ℕ) (i : V) :
    (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).σSq i i = 0 := by
  apply NNReal.eq
  change √(dist (pos i) (pos i)) = 0
  simp

/-- When vertex positions are injective, every customer arc of a Euclidean STOP instance has
strictly positive expected travel time. -/
theorem euclideanStopInstance_pos_customer_mean {V : Type*} [Fintype V] [DecidableEq V]
    (source sink : V) (source_ne_sink : source ≠ sink) (profit : V → ℝ)
    (profit_nonneg : ∀ k : V, k ≠ source → k ≠ sink → 0 ≤ profit k)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (hpos : Function.Injective pos)
    (Tmax α : ℝ) (fleetSize : ℕ) :
    ∀ e ∈ (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
      fleetSize).customerArcFinset,
      0 < (euclideanStopInstance source sink source_ne_sink profit profit_nonneg pos Tmax α
        fleetSize).μ e.1 e.2 := by
  intro e he
  rw [StopInstance.mem_customerArcFinset_iff] at he
  exact dist_pos.mpr (hpos.ne he.1)

end EuclideanInstances

/-! ### Section 2: Concrete 4-Vertex Euclidean Benchmark Instance -/

section BenchmarkFin4

/-- Vertex coordinates in $\mathbb{R}^2$ for the 4-vertex Euclidean STOP benchmark. -/
noncomputable def benchmarkFin4Pos (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm <| match k with
    | 0 => ![0, 0]
    | 1 => ![1, 0]
    | 2 => ![1, 1]
    | 3 => ![2, 0]

lemma benchmarkFin4Pos_def (k : Fin 4) :
    benchmarkFin4Pos k = (EuclideanSpace.equiv (Fin 2) ℝ).symm (match k with
      | 0 => ![0, 0]
      | 1 => ![1, 0]
      | 2 => ![1, 1]
      | 3 => ![2, 0]) := by rfl

@[simp] theorem benchmarkFin4Pos_apply_0 (i : Fin 2) :
    benchmarkFin4Pos 0 i = (![0, 0] : Fin 2 → ℝ) i := by rfl

@[simp] theorem benchmarkFin4Pos_apply_1 (i : Fin 2) :
    benchmarkFin4Pos 1 i = (![1, 0] : Fin 2 → ℝ) i := by rfl

@[simp] theorem benchmarkFin4Pos_apply_2 (i : Fin 2) :
    benchmarkFin4Pos 2 i = (![1, 1] : Fin 2 → ℝ) i := by rfl

@[simp] theorem benchmarkFin4Pos_apply_3 (i : Fin 2) :
    benchmarkFin4Pos 3 i = (![2, 0] : Fin 2 → ℝ) i := by rfl

private lemma dist_euclidean2 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma benchmarkFin4Pos_injective : Function.Injective benchmarkFin4Pos := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd (congrArg (fun x ↦ (x 0, x 1)) h) (by simp)

/-- Concrete non-degenerate 4-vertex Euclidean STOP benchmark instance (`fleetSize = 2`,
`Tmax = 4`, `α = 1 / 2`, profits `10` and `15`). -/
noncomputable def benchmarkFin4Stop : StopInstance (Fin 4) :=
  euclideanStopInstance 0 3 (by decide)
    (fun k ↦ if k = 1 then 10 else if k = 2 then 15 else 0)
    (fun k _ _ ↦ by fin_cases k <;> norm_num)
    benchmarkFin4Pos 4 (1 / 2) 2

lemma benchmarkFin4Stop_def :
    benchmarkFin4Stop =
      euclideanStopInstance 0 3 (by decide)
        (fun k ↦ if k = 1 then 10 else if k = 2 then 15 else 0)
        (fun k _ _ ↦ by fin_cases k <;> norm_num)
        benchmarkFin4Pos 4 (1 / 2) 2 := by rfl

@[simp] theorem benchmarkFin4Stop_source : benchmarkFin4Stop.source = 0 := by rfl
@[simp] theorem benchmarkFin4Stop_sink : benchmarkFin4Stop.sink = 3 := by rfl
@[simp] theorem benchmarkFin4Stop_Tmax : benchmarkFin4Stop.Tmax = 4 := by rfl
@[simp] theorem benchmarkFin4Stop_α : benchmarkFin4Stop.α = 1 / 2 := by rfl
@[simp] theorem benchmarkFin4Stop_fleetSize : benchmarkFin4Stop.fleetSize = 2 := by rfl
@[simp] theorem benchmarkFin4Stop_profit (k : Fin 4) :
    benchmarkFin4Stop.profit k = if k = 1 then 10 else if k = 2 then 15 else 0 := by rfl
@[simp] theorem benchmarkFin4Stop_μ (i j : Fin 4) :
    benchmarkFin4Stop.μ i j = dist (benchmarkFin4Pos i) (benchmarkFin4Pos j) := by rfl
@[simp] theorem benchmarkFin4Stop_σSq (i j : Fin 4) :
    benchmarkFin4Stop.σSq i j =
      ⟨√(dist (benchmarkFin4Pos i) (benchmarkFin4Pos j)), Real.sqrt_nonneg _⟩ := by rfl

/-- The benchmark Euclidean instance satisfies the mean travel-time triangle inequality. -/
theorem benchmarkFin4Stop_meanTriangleIneq : benchmarkFin4Stop.MeanTriangleIneq := by
  rw [benchmarkFin4Stop_def]
  exact euclideanStopInstance_meanTriangleIneq _ _ _ _ _ _ _ _ _

/-- The benchmark Euclidean instance satisfies the variance triangle inequality. -/
theorem benchmarkFin4Stop_varTriangleIneq : benchmarkFin4Stop.VarTriangleIneq := by
  rw [benchmarkFin4Stop_def]
  exact euclideanStopInstance_varTriangleIneq _ _ _ _ _ _ _ _ _

private lemma benchmark_dist_01 : dist (benchmarkFin4Pos 0) (benchmarkFin4Pos 1) = 1 := by
  rw [dist_euclidean2]; simp

private lemma benchmark_dist_12 : dist (benchmarkFin4Pos 1) (benchmarkFin4Pos 2) = 1 := by
  rw [dist_euclidean2]; simp

private lemma benchmark_dist_23 : dist (benchmarkFin4Pos 2) (benchmarkFin4Pos 3) = √2 := by
  rw [dist_euclidean2]; simp; norm_num

private lemma benchmark_dist_02 : dist (benchmarkFin4Pos 0) (benchmarkFin4Pos 2) = √2 := by
  rw [dist_euclidean2]; simp; norm_num

private lemma benchmark_dist_03 : dist (benchmarkFin4Pos 0) (benchmarkFin4Pos 3) = 2 := by
  rw [dist_euclidean2]; simp

private lemma benchmark_dist_13 : dist (benchmarkFin4Pos 1) (benchmarkFin4Pos 3) = 1 := by
  rw [dist_euclidean2]; simp; norm_num

private lemma sqrt_two_le_two : √2 ≤ 2 := by
  rw [Real.sqrt_le_iff]; norm_num

/-- The route `[0, 1, 2, 3]` is chance-feasible in `benchmarkFin4Stop`. -/
theorem benchmarkFin4Stop_isFeasibleRoute : benchmarkFin4Stop.IsFeasibleRoute [0, 1, 2, 3] := by
  rw [StopInstance.isFeasibleRoute_iff]
  have hroute : benchmarkFin4Stop.IsRoute [0, 1, 2, 3] := by
    rw [StopInstance.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff]
    refine ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨hroute, ?_⟩
  rw [benchmarkFin4Stop_α, benchmarkFin4Stop.half_le_routeReliability_iff_routeMean_le]
  rw [benchmarkFin4Stop.routeMean_eq_list_sum hroute.nodup, benchmarkFin4Stop_Tmax]
  simp only [arcList_cons_cons, arcList_singleton, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, benchmarkFin4Stop_μ]
  rw [benchmark_dist_01, benchmark_dist_12, benchmark_dist_23]
  linarith [sqrt_two_le_two]

private noncomputable def benchmarkFin4Sol : FirstStageVars (Fin 4) where
  x e := if e = (0, 3) ∨ e = (0, 1) ∨ e = (1, 2) ∨ e = (2, 3) then 1 else 0
  y k := if k = 1 ∨ k = 2 then 1 else 0
  z e := if e = (0, 3) then 2 else if e = (0, 1) then 1
    else if e = (1, 2) then 2 else if e = (2, 3) then 2 + √2 else 0

private lemma sum_fullArcFinset_filter_fst_fin4 (k : Fin 4) (f : Fin 4 × Fin 4 → ℝ) :
    ∑ e ∈ (fullArcFinset (Fin 4)).filter (·.1 = k), f e =
      ∑ j : Fin 4, if j ≠ k then f (k, j) else 0 := by
  have h1 : ∑ e ∈ (fullArcFinset (Fin 4)).filter (·.1 = k), f e =
      ∑ j ∈ Finset.univ.erase k, f (k, j) := by
    refine (Finset.sum_bij (fun j _ ↦ (k, j)) ?_ ?_ ?_ ?_).symm
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨mem_fullArcFinset_iff.mpr (Finset.mem_erase.mp hj).1.symm, rfl⟩
    · intro _ _ _ _ h; exact (Prod.mk.inj h).2
    · rintro ⟨a, b⟩ h
      obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp h
      exact ⟨b, Finset.mem_erase.mpr ⟨(mem_fullArcFinset_iff.mp hfull).symm, Finset.mem_univ b⟩,
        rfl⟩
    · intro _ _; rfl
  have hf : Finset.univ.erase k = Finset.univ.filter (fun j : Fin 4 ↦ j ≠ k) := by
    ext j; simp
  rw [h1, hf, Finset.sum_filter]

private lemma sum_fullArcFinset_filter_snd_fin4 (k : Fin 4) (f : Fin 4 × Fin 4 → ℝ) :
    ∑ e ∈ (fullArcFinset (Fin 4)).filter (·.2 = k), f e =
      ∑ i : Fin 4, if i ≠ k then f (i, k) else 0 := by
  have h1 : ∑ e ∈ (fullArcFinset (Fin 4)).filter (·.2 = k), f e =
      ∑ i ∈ Finset.univ.erase k, f (i, k) := by
    refine (Finset.sum_bij (fun i _ ↦ (i, k)) ?_ ?_ ?_ ?_).symm
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨mem_fullArcFinset_iff.mpr (Finset.mem_erase.mp hi).1, rfl⟩
    · intro _ _ _ _ h; exact (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ h
      obtain ⟨hfull, rfl⟩ := Finset.mem_filter.mp h
      exact ⟨a, Finset.mem_erase.mpr ⟨mem_fullArcFinset_iff.mp hfull, Finset.mem_univ a⟩, rfl⟩
    · intro _ _; rfl
  have hf : Finset.univ.erase k = Finset.univ.filter (fun i : Fin 4 ↦ i ≠ k) := by
    ext i; simp
  rw [h1, hf, Finset.sum_filter]

private lemma benchmarkFin4Sol_literal :
    benchmarkFin4Stop.IsLiteralRelaxedFirstStage benchmarkFin4Sol := by
  rw [StopInstance.isLiteralRelaxedFirstStage_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StopInstance.satisfiesStartEnd_iff, benchmarkFin4Stop_source, benchmarkFin4Stop_sink,
      benchmarkFin4Stop_fleetSize]
    constructor
    · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]
      simp [benchmarkFin4Sol]
      norm_num
    · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]
      simp [benchmarkFin4Sol]
      norm_num
  · rw [StopInstance.satisfiesConnectivity_iff]
    intro k hk
    rw [StopInstance.mem_customers_iff, benchmarkFin4Stop_source, benchmarkFin4Stop_sink] at hk
    fin_cases k
    · exact absurd rfl hk.1
    · constructor
      · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]; simp [benchmarkFin4Sol]
      · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]; simp [benchmarkFin4Sol]
    · constructor
      · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]; simp [benchmarkFin4Sol]
      · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]; simp [benchmarkFin4Sol]
    · exact absurd rfl hk.2
  · rw [StopInstance.satisfiesFlowBalance_iff]
    intro k hk
    rw [StopInstance.mem_customers_iff, benchmarkFin4Stop_source, benchmarkFin4Stop_sink] at hk
    fin_cases k
    · exact absurd rfl hk.1
    · rw [sum_fullArcFinset_filter_fst_fin4, sum_fullArcFinset_filter_snd_fin4,
        sum_fullArcFinset_filter_fst_fin4]
      simp only [Fin.sum_univ_four, benchmarkFin4Sol, benchmarkFin4Stop_μ]
      simp [benchmark_dist_12]
      norm_num
    · rw [sum_fullArcFinset_filter_fst_fin4, sum_fullArcFinset_filter_snd_fin4,
        sum_fullArcFinset_filter_fst_fin4]
      simp only [Fin.sum_univ_four, benchmarkFin4Sol, benchmarkFin4Stop_μ]
      simp [benchmark_dist_23]
    · exact absurd rfl hk.2
  · rw [StopInstance.satisfiesFlowUB_iff]
    rintro ⟨i, j⟩ he
    rw [mem_fullArcFinset_iff] at he
    rw [benchmarkFin4Stop_Tmax, benchmarkFin4Stop_sink, benchmarkFin4Stop_μ]
    fin_cases i <;> fin_cases j <;> simp [benchmarkFin4Sol] at * <;>
      simp_all [benchmark_dist_13, benchmark_dist_23] <;>
      linarith [sqrt_two_le_two]
  · rw [StopInstance.satisfiesFlowLB_iff]
    rintro ⟨i, j⟩ he
    rw [mem_fullArcFinset_iff] at he
    rw [benchmarkFin4Stop_source, benchmarkFin4Stop_μ, benchmarkFin4Stop_μ]
    fin_cases i <;> fin_cases j <;> simp [benchmarkFin4Sol] at * <;>
      simp_all [benchmark_dist_01, benchmark_dist_12, benchmark_dist_23, benchmark_dist_02,
        benchmark_dist_03];
      linarith [sqrt_two_le_two]
  · rw [StopInstance.satisfiesDepotFlow_iff]
    intro k hk
    rw [StopInstance.mem_customers_iff, benchmarkFin4Stop_source, benchmarkFin4Stop_sink] at hk
    fin_cases k
    · exact absurd rfl hk.1
    · simp [benchmarkFin4Sol, benchmark_dist_01]
    · simp [benchmarkFin4Sol]
    · exact absurd rfl hk.2
  · rw [StopInstance.satisfiesIntDomains_iff]
    refine ⟨fun k _ ↦ ?_, fun ⟨i, j⟩ _ _ ↦ ?_, fun ⟨i, j⟩ _ ↦ ?_, 1, ?_⟩
    · fin_cases k <;> simp [benchmarkFin4Sol]
    · fin_cases i <;> fin_cases j <;> simp [benchmarkFin4Sol]
    · dsimp only [benchmarkFin4Sol]
      split_ifs <;> positivity
    · simp [benchmarkFin4Sol]

private lemma benchmarkFin4Sol_depotBoundary :
    benchmarkFin4Stop.SatisfiesDepotBoundary benchmarkFin4Sol := by
  rw [StopInstance.satisfiesDepotBoundary_iff]
  refine ⟨fun v ↦ ⟨?_, ?_, ?_⟩, fun k hk ↦ ?_⟩
  · fin_cases v <;> simp [benchmarkFin4Sol]
  · fin_cases v <;> simp [benchmarkFin4Sol]
  · fin_cases v <;> simp [benchmarkFin4Sol]
  · rw [StopInstance.mem_customers_iff, not_and_or, not_not, not_not] at hk
    rcases hk with rfl | rfl <;> simp [benchmarkFin4Sol]

private lemma benchmarkFin4Sol_activeRoutes_eq {r : List (Fin 4)}
    (hr : r ∈ benchmarkFin4Stop.activeRoutes benchmarkFin4Sol) : r = [0, 1, 2, 3] := by
  rw [StopInstance.mem_activeRoutes_iff, StopInstance.isNonEmptyRoute_iff,
    StopInstance.isRoute_iff, isDirectedPathFromTo_stopDigraph_iff] at hr
  obtain ⟨⟨⟨_, hnd, hhead, hlast⟩, hlen⟩, hx⟩ := hr
  match r with
  | [] | [_] | [_, _] => simp at hlen
  | a :: b :: c :: rest =>
    obtain rfl : a = 0 := by simpa using hhead
    have hxb : benchmarkFin4Sol.x (0, b) = 1 := hx (0, b) (by simp)
    have h0b : b = 1 ∨ b = 3 := by
      fin_cases b <;> simp [benchmarkFin4Sol] at hxb ⊢
    rcases h0b with rfl | rfl
    · have hxc : benchmarkFin4Sol.x (1, c) = 1 := hx (1, c) (by simp)
      obtain rfl : c = 2 := by fin_cases c <;> simp [benchmarkFin4Sol] at hxc ⊢
      cases rest with
      | nil => simp at hlast
      | cons d rest' =>
        have hxd : benchmarkFin4Sol.x (2, d) = 1 := hx (2, d) (by simp)
        obtain rfl : d = 3 := by fin_cases d <;> simp [benchmarkFin4Sol] at hxd ⊢
        cases rest' with
        | nil => rfl
        | cons e rest'' =>
          exfalso
          have hmem : (3 : Fin 4) ∈ e :: rest'' := by
            refine List.mem_of_getLast? ?_
            simpa [List.getLast?_cons_cons] using hlast
          have hnd3 := hnd.of_cons.of_cons.of_cons
          exact (List.nodup_cons.mp hnd3).1 hmem
    · exfalso
      have hmem : (3 : Fin 4) ∈ c :: rest := by
        refine List.mem_of_getLast? ?_
        simpa [List.getLast?_cons_cons] using hlast
      exact (List.nodup_cons.mp hnd.of_cons).1 hmem

/-- Non-vacuity witness: `benchmarkFin4Stop` admits a chance-constrained feasible first-stage
solution with strictly positive recourse. -/
theorem exists_isFeasibleFirstStage_pos_recourse :
    ∃ sol : FirstStageVars (Fin 4),
      benchmarkFin4Stop.IsFeasibleFirstStage sol ∧
        0 < benchmarkFin4Stop.firstStageRecourse sol := by
  have hsub : benchmarkFin4Stop.SatisfiesSubtourElim benchmarkFin4Sol := by
    refine benchmarkFin4Stop.satisfiesSubtourElim_of_pos_customer_mean benchmarkFin4Sol_literal
      benchmarkFin4Sol_depotBoundary ?_
    rw [benchmarkFin4Stop_def]
    exact euclideanStopInstance_pos_customer_mean _ _ _ _ _ _ benchmarkFin4Pos_injective _ _ _
  have hfeas : benchmarkFin4Stop.IsFeasibleFirstStage benchmarkFin4Sol := by
    rw [StopInstance.isFeasibleFirstStage_iff, StopInstance.isRelaxedFirstStage_iff,
      StopInstance.satisfiesChanceConstraints_iff]
    refine ⟨⟨benchmarkFin4Sol_literal, benchmarkFin4Sol_depotBoundary, hsub⟩, fun r hr ↦ ?_⟩
    rw [benchmarkFin4Sol_activeRoutes_eq hr]
    exact benchmarkFin4Stop_isFeasibleRoute
  refine ⟨benchmarkFin4Sol, hfeas, ?_⟩
  obtain ⟨hroute_0123, hrel_0123⟩ :=
    (StopInstance.isFeasibleRoute_iff _).mp benchmarkFin4Stop_isFeasibleRoute
  have hmem : [0, 1, 2, 3] ∈ benchmarkFin4Stop.activeRoutes benchmarkFin4Sol := by
    rw [StopInstance.mem_activeRoutes_iff, StopInstance.isNonEmptyRoute_iff]
    refine ⟨⟨hroute_0123, by decide⟩, fun e he ↦ ?_⟩
    simp only [arcFinset_cons_cons, arcFinset_singleton, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [benchmarkFin4Sol]
  rw [StopInstance.firstStageRecourse_def, StopInstance.solutionRecourse_def]
  have hle : benchmarkFin4Stop.routeRecourse [0, 1, 2, 3] ≤
      ∑ r ∈ benchmarkFin4Stop.activeRoutes benchmarkFin4Sol, benchmarkFin4Stop.routeRecourse r :=
    Finset.single_le_sum (fun r _ ↦ benchmarkFin4Stop.routeRecourse_nonneg r) hmem
  have hrel : (1 / 2 : ℝ) ≤ benchmarkFin4Stop.routeReliability [0, 1, 2, 3] := by
    simpa [benchmarkFin4Stop_α] using hrel_0123
  have hcust : benchmarkFin4Stop.customerFinset [0, 1, 2, 3] = {1, 2} := by
    ext k; fin_cases k <;> simp
  have hrec : 0 < benchmarkFin4Stop.routeRecourse [0, 1, 2, 3] := by
    rw [StopInstance.routeRecourse_def, hcust]
    have hsum_p : ∑ k ∈ ({1, 2} : Finset (Fin 4)), benchmarkFin4Stop.profit k = 25 := by
      rw [Finset.sum_pair (by decide)]
      norm_num
    rw [hsum_p]
    linarith
  linarith

end BenchmarkFin4

/-! ### Section 3: Counterexamples for Depot-Boundary and Positivity Hypotheses -/

section Counterexamples

private noncomputable def depotCounterInstance : StopInstance (Fin 4) :=
  euclideanStopInstance 0 3 (by decide) (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) benchmarkFin4Pos
    10 (1 / 2) 1

private def depotCounterSol : FirstStageVars (Fin 4) where
  x e := if e = (0, 3) ∨ e = (3, 1) ∨ e = (1, 0) then 1 else 0
  y k := if k = 1 then 1 else 0
  z e := if e = (0, 3) then 2 else if e = (3, 1) then 3 else if e = (1, 0) then 4 else 0

private lemma benchmark_dist_10 : dist (benchmarkFin4Pos 1) (benchmarkFin4Pos 0) = 1 := by
  rw [dist_comm, benchmark_dist_01]

private lemma benchmark_dist_31 : dist (benchmarkFin4Pos 3) (benchmarkFin4Pos 1) = 1 := by
  rw [dist_comm, benchmark_dist_13]

/-- `IsLiteralRelaxedFirstStage` does not imply `SatisfiesDepotBoundary`, even for a Euclidean STOP
instance with injective vertex positions and strictly positive arc expectations. -/
theorem exists_literalRelaxedFirstStage_not_satisfiesDepotBoundary :
    ∃ (I : StopInstance (Fin 4)) (sol : FirstStageVars (Fin 4)),
      I.IsLiteralRelaxedFirstStage sol ∧ ¬ I.SatisfiesDepotBoundary sol := by
  refine ⟨depotCounterInstance, depotCounterSol, ?_, ?_⟩
  · rw [StopInstance.isLiteralRelaxedFirstStage_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StopInstance.satisfiesStartEnd_iff]
      constructor
      · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]
        simp [depotCounterInstance, depotCounterSol]
      · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]
        simp [depotCounterInstance, depotCounterSol]
    · rw [StopInstance.satisfiesConnectivity_iff]
      intro k hk
      rw [StopInstance.mem_customers_iff] at hk
      fin_cases k
      · exact absurd rfl hk.1
      · constructor
        · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]; simp [depotCounterSol]
        · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]; simp [depotCounterSol]
      · constructor
        · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]; simp [depotCounterSol]
        · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]; simp [depotCounterSol]
      · exact absurd rfl hk.2
    · rw [StopInstance.satisfiesFlowBalance_iff]
      intro k hk
      rw [StopInstance.mem_customers_iff] at hk
      fin_cases k
      · exact absurd rfl hk.1
      · rw [sum_fullArcFinset_filter_fst_fin4, sum_fullArcFinset_filter_snd_fin4,
          sum_fullArcFinset_filter_fst_fin4]
        simp only [Fin.sum_univ_four, depotCounterSol, depotCounterInstance]
        simp [benchmark_dist_10]
        norm_num
      · rw [sum_fullArcFinset_filter_fst_fin4, sum_fullArcFinset_filter_snd_fin4,
          sum_fullArcFinset_filter_fst_fin4]
        simp [depotCounterSol]
      · exact absurd rfl hk.2
    · rw [StopInstance.satisfiesFlowUB_iff]
      rintro ⟨i, j⟩ he
      rw [mem_fullArcFinset_iff] at he
      fin_cases i <;> fin_cases j <;> simp [depotCounterSol, depotCounterInstance] at * <;>
        simp_all [benchmark_dist_13, benchmark_dist_03] <;> norm_num
    · rw [StopInstance.satisfiesFlowLB_iff]
      rintro ⟨i, j⟩ he
      rw [mem_fullArcFinset_iff] at he
      fin_cases i <;> fin_cases j <;> simp [depotCounterSol, depotCounterInstance] at * <;>
        simp_all [benchmark_dist_03, benchmark_dist_31, benchmark_dist_01, benchmark_dist_10] <;>
        norm_num
    · rw [StopInstance.satisfiesDepotFlow_iff]
      intro k hk
      rw [StopInstance.mem_customers_iff] at hk
      fin_cases k
      · exact absurd rfl hk.1
      · simp [depotCounterSol, depotCounterInstance]
      · simp [depotCounterSol, depotCounterInstance]
      · exact absurd rfl hk.2
    · rw [StopInstance.satisfiesIntDomains_iff]
      refine ⟨fun k _ ↦ ?_, fun ⟨i, j⟩ _ _ ↦ ?_, fun ⟨i, j⟩ _ ↦ ?_, 1, ?_⟩
      · fin_cases k <;> simp [depotCounterSol]
      · fin_cases i <;> fin_cases j <;> simp [depotCounterSol]
      · fin_cases i <;> fin_cases j <;> simp [depotCounterSol]
      · simp [depotCounterSol, depotCounterInstance]
  · rw [StopInstance.satisfiesDepotBoundary_iff]
    intro h
    have h10 := (h.1 1).1
    simp [depotCounterSol, depotCounterInstance] at h10

private noncomputable def subtourCounterPos (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm <| match k with
    | 0 => ![0, 0]
    | 1 => ![1, 0]
    | 2 => ![1, 0]
    | 3 => ![2, 0]

private noncomputable def subtourCounterInstance : StopInstance (Fin 4) :=
  euclideanStopInstance 0 3 (by decide) (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) subtourCounterPos
    4 (1 / 2) 1

private def subtourCounterSol : FirstStageVars (Fin 4) where
  x e := if e = (0, 3) ∨ e = (1, 2) ∨ e = (2, 1) then 1 else 0
  y k := if k = 1 ∨ k = 2 then 1 else 0
  z e := if e = (0, 3) then 2 else if e = (1, 2) then 1 else if e = (2, 1) then 1 else 0

private lemma subtour_dist_01 : dist (subtourCounterPos 0) (subtourCounterPos 1) = 1 := by
  rw [dist_euclidean2]; simp [subtourCounterPos]

private lemma subtour_dist_02 : dist (subtourCounterPos 0) (subtourCounterPos 2) = 1 := by
  rw [dist_euclidean2]; simp [subtourCounterPos]

private lemma subtour_dist_03 : dist (subtourCounterPos 0) (subtourCounterPos 3) = 2 := by
  rw [dist_euclidean2]; simp [subtourCounterPos]

private lemma subtour_dist_12 : dist (subtourCounterPos 1) (subtourCounterPos 2) = 0 := by
  rw [dist_euclidean2]; simp [subtourCounterPos]

private lemma subtour_dist_21 : dist (subtourCounterPos 2) (subtourCounterPos 1) = 0 := by
  rw [dist_comm, subtour_dist_12]

private lemma subtour_dist_13 : dist (subtourCounterPos 1) (subtourCounterPos 3) = 1 := by
  rw [dist_euclidean2]; simp [subtourCounterPos]; norm_num

private lemma subtour_dist_23 : dist (subtourCounterPos 2) (subtourCounterPos 3) = 1 := by
  rw [dist_euclidean2]; simp [subtourCounterPos]; norm_num

/-- `IsLiteralRelaxedFirstStage` together with `SatisfiesDepotBoundary` does not imply
`SatisfiesSubtourElim` when customer arcs can have zero expected travel time. -/
theorem exists_literalRelaxedFirstStage_not_satisfiesSubtourElim :
    ∃ (I : StopInstance (Fin 4)) (sol : FirstStageVars (Fin 4)),
      I.IsLiteralRelaxedFirstStage sol ∧ I.SatisfiesDepotBoundary sol ∧
        ¬ I.SatisfiesSubtourElim sol := by
  refine ⟨subtourCounterInstance, subtourCounterSol, ?_, ?_, ?_⟩
  · rw [StopInstance.isLiteralRelaxedFirstStage_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StopInstance.satisfiesStartEnd_iff]
      constructor
      · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]
        simp [subtourCounterInstance, subtourCounterSol]
      · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]
        simp [subtourCounterInstance, subtourCounterSol]
    · rw [StopInstance.satisfiesConnectivity_iff]
      intro k hk
      rw [StopInstance.mem_customers_iff] at hk
      fin_cases k
      · exact absurd rfl hk.1
      · constructor
        · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]; simp [subtourCounterSol]
        · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]; simp [subtourCounterSol]
      · constructor
        · rw [sum_fullArcFinset_filter_snd_fin4, Fin.sum_univ_four]; simp [subtourCounterSol]
        · rw [sum_fullArcFinset_filter_fst_fin4, Fin.sum_univ_four]; simp [subtourCounterSol]
      · exact absurd rfl hk.2
    · rw [StopInstance.satisfiesFlowBalance_iff]
      intro k hk
      rw [StopInstance.mem_customers_iff] at hk
      fin_cases k
      · exact absurd rfl hk.1
      · rw [sum_fullArcFinset_filter_fst_fin4, sum_fullArcFinset_filter_snd_fin4,
          sum_fullArcFinset_filter_fst_fin4]
        simp only [Fin.sum_univ_four, subtourCounterSol, subtourCounterInstance]
        simp [subtour_dist_12]
      · rw [sum_fullArcFinset_filter_fst_fin4, sum_fullArcFinset_filter_snd_fin4,
          sum_fullArcFinset_filter_fst_fin4]
        simp only [Fin.sum_univ_four, subtourCounterSol, subtourCounterInstance]
        simp [subtour_dist_21]
      · exact absurd rfl hk.2
    · rw [StopInstance.satisfiesFlowUB_iff]
      rintro ⟨i, j⟩ he
      rw [mem_fullArcFinset_iff] at he
      fin_cases i <;> fin_cases j <;> simp [subtourCounterSol, subtourCounterInstance] at * <;>
        simp_all [subtour_dist_13, subtour_dist_23] <;> norm_num
    · rw [StopInstance.satisfiesFlowLB_iff]
      rintro ⟨i, j⟩ he
      rw [mem_fullArcFinset_iff] at he
      fin_cases i <;> fin_cases j <;> simp [subtourCounterSol, subtourCounterInstance] at * <;>
        simp_all [subtour_dist_03, subtour_dist_01, subtour_dist_02, subtour_dist_12,
          subtour_dist_21]
    · rw [StopInstance.satisfiesDepotFlow_iff]
      intro k hk
      rw [StopInstance.mem_customers_iff] at hk
      fin_cases k
      · exact absurd rfl hk.1
      · simp [subtourCounterSol, subtourCounterInstance]
      · simp [subtourCounterSol, subtourCounterInstance]
      · exact absurd rfl hk.2
    · rw [StopInstance.satisfiesIntDomains_iff]
      refine ⟨fun k _ ↦ ?_, fun ⟨i, j⟩ _ _ ↦ ?_, fun ⟨i, j⟩ _ ↦ ?_, 1, ?_⟩
      · fin_cases k <;> simp [subtourCounterSol]
      · fin_cases i <;> fin_cases j <;> simp [subtourCounterSol]
      · fin_cases i <;> fin_cases j <;> simp [subtourCounterSol]
      · simp [subtourCounterSol, subtourCounterInstance]
  · rw [StopInstance.satisfiesDepotBoundary_iff]
    refine ⟨fun v ↦ ⟨?_, ?_, ?_⟩, fun k hk ↦ ?_⟩
    · fin_cases v <;> simp [subtourCounterSol, subtourCounterInstance]
    · fin_cases v <;> simp [subtourCounterSol, subtourCounterInstance]
    · fin_cases v <;> simp [subtourCounterSol]
    · rw [StopInstance.mem_customers_iff, not_and_or, not_not, not_not] at hk
      rcases hk with rfl | rfl <;> simp [subtourCounterSol, subtourCounterInstance]
  · rw [StopInstance.satisfiesSubtourElim_iff]
    intro h
    have hsub : ({1, 2} : Finset (Fin 4)) ⊆ subtourCounterInstance.customers := by
      intro k hk
      fin_cases k <;> simp [subtourCounterInstance] at hk ⊢
    have h12 := h {1, 2} hsub 1 (by simp)
    simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      Finset.sum_singleton, subtourCounterSol] at h12
    norm_num at h12

end Counterexamples

end Papers.arxiv_2608_29119
