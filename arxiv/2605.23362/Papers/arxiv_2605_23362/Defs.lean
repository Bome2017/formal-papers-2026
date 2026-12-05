module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Papers.arxiv_2605_23362.Model

import Mathlib.MeasureTheory.Function.Floor

/-!
# Allocation Objectives, Oracle Allocation, and IVWE / Est-IVWE Algorithms

Allocation objectives, oracle budget-share allocation, and estimation algorithms for
`arXiv:2605.23362v1` (*Instance-Optimal Estimation with Multiple LLM Judges on a Budget*):

1. **Allocation simplex, objectives, and oracle allocation (`003KnownUpper.tex`,
   `901Proof-Known.tex`)**: `allocSimplex`, `knapsackSimplex`, `budgetWeights`, `queryInfo`,
   `allocObjective`, `allocObjectiveENNReal`, `bernsteinTerm`, `bernsteinObjective`,
   `optimalJudge`, `minCostVar`, `allocExp`, `oracleAlloc`, `optimalAllocObj`, and `dualWhpIndex`.
2. **IVWE, Est-IVWE, and Est-IVWE-Gaussian (`003KnownUpper.tex`, `004UnknownUpper.tex`,
   `906Gaussian.tex`)**: `ivweCombine`, `histPairSum`, `histPairMean`, `histIvweEstimator`,
   `scheduleList`, `ivweAlgorithm`, `estIvweAlgorithm`, and `estIvweGaussianAlgorithm`.

## Source correspondence

- `003KnownUpper.tex`, `901Proof-Known.tex`: IVWE estimator (`ivweCombine`, `ivweAlgorithm`),
  allocation objective $\mathcal{A}_p$ (`allocObjective`, `allocObjectiveENNReal`), Bernstein
  objective $\mathcal{B}_p$ (`bernsteinObjective`), optimal judge $j^*(k)$ (`optimalJudge`),
  oracle allocation $\bm\omega^*$ (`oracleAlloc`), and optimal objective $\mathcal{A}_p^*$
  (`optimalAllocObj`).
- `004UnknownUpper.tex`: Algorithm 1 (`estIvweAlgorithm`, `phaseTwoPulls`, `phaseTwoHorizon`).
- `906Gaussian.tex`: Algorithm 2 (`estIvweGaussianAlgorithm`).

## Formalization notes

None in definitions; boundary convention $0^{-p/2} = +\infty$ on $\Lambda^{KJ}$ is made explicit
via `allocObjectiveENNReal`.
-/

public section

namespace Papers.arxiv_2605_23362

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 4. Allocation simplex, objectives $\mathcal{A}_p, \mathcal{B}_p$, and oracle allocation -/

/-- Full probability simplex `Λ^{KJ}` of nonnegative budget-share matrices summing to `1`. -/
def allocSimplex (K J : ℕ) : Set (Fin K → Fin J → ℝ) :=
  {ω | (∀ k j, 0 ≤ ω k j) ∧ ∑ k : Fin K, ∑ j : Fin J, ω k j = 1}

@[simp]
lemma mem_allocSimplex_iff {K J : ℕ} {ω : Fin K → Fin J → ℝ} :
    ω ∈ allocSimplex K J ↔ (∀ k j, 0 ≤ ω k j) ∧ ∑ k : Fin K, ∑ j : Fin J, ω k j = 1 := by rfl

/-- Knapsack budget-share set `{ω ≥ 0 : ∑_{k,j} ω_{k,j} ≤ 1}`. -/
def knapsackSimplex (K J : ℕ) : Set (Fin K → Fin J → ℝ) :=
  {ω | (∀ k j, 0 ≤ ω k j) ∧ ∑ k : Fin K, ∑ j : Fin J, ω k j ≤ 1}

@[simp]
lemma mem_knapsackSimplex_iff {K J : ℕ} {ω : Fin K → Fin J → ℝ} :
    ω ∈ knapsackSimplex K J ↔ (∀ k j, 0 ≤ ω k j) ∧ ∑ k : Fin K, ∑ j : Fin J, ω k j ≤ 1 := by rfl

lemma allocSimplex_subset_knapsackSimplex (K J : ℕ) :
    allocSimplex K J ⊆ knapsackSimplex K J := fun _ h ↦ ⟨h.1, h.2.le⟩

/-- Cost-weighted budget-share matrix `ω_{k,j} = c_j N_{k,j} / B` associated with pull counts `N`.
-/
noncomputable def budgetWeights {K J : ℕ} (c : Fin J → ℝ) (B : ℝ)
    (N : Fin K → Fin J → ℕ) (k : Fin K) (j : Fin J) : ℝ :=
  c j * (N k j : ℝ) / B

lemma budgetWeights_def {K J : ℕ} (c : Fin J → ℝ) (B : ℝ) (N : Fin K → Fin J → ℕ) :
    budgetWeights c B N = fun k j ↦ c j * (N k j : ℝ) / B := by rfl

@[simp]
lemma budgetWeights_apply {K J : ℕ} (c : Fin J → ℝ) (B : ℝ)
    (N : Fin K → Fin J → ℕ) (k : Fin K) (j : Fin J) :
    budgetWeights c B N k j = c j * (N k j : ℝ) / B := by rfl

/-- Normalized per-query inverse-variance weight `∑_j ω_{k,j} / (c_j σ_{k,j}^2)`. -/
noncomputable def queryInfo {K J : ℕ} (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (ω : Fin K → Fin J → ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin J, ω k j / (c j * (σ k j) ^ 2)

lemma queryInfo_def {K J : ℕ} (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (ω : Fin K → Fin J → ℝ) (k : Fin K) :
    queryInfo σ c ω k = ∑ j : Fin J, ω k j / (c j * (σ k j) ^ 2) := by rfl

/-- Real-valued allocation objective
`𝒜_p(ω; σ, c) = ‖(∑_j ω_{k,j} / (c_j σ_{k,j}^2))^{-1/2}‖_p^2`, valid for all `p ∈ [1, ∞]` on
interior allocations with `∀ k, 0 < queryInfo σ c ω k`. -/
noncomputable def allocObjective {K J : ℕ} (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (ω : Fin K → Fin J → ℝ) : ℝ :=
  ‖WithLp.toLp p (fun k : Fin K ↦ (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)))‖ ^ 2

lemma allocObjective_def {K J : ℕ} (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (ω : Fin K → Fin J → ℝ) :
    allocObjective p σ c ω =
      ‖WithLp.toLp p (fun k : Fin K ↦ (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)))‖ ^ 2 := by rfl

/-- Extended-nonnegative allocation objective `𝒜_p(ω; σ, c) ∈ ℝ≥0∞`, assigning `⊤` whenever
`queryInfo σ c ω k ≤ 0` for some query `k` (matching mathematical convention `0^{-p/2} = +∞` on
boundary points of `Λ^{KJ}`). -/
noncomputable def allocObjectiveENNReal {K J : ℕ} (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (ω : Fin K → Fin J → ℝ) : ℝ≥0∞ :=
  by classical exact
    if ∀ k : Fin K, 0 < queryInfo σ c ω k then ENNReal.ofReal (allocObjective p σ c ω) else ⊤

lemma allocObjectiveENNReal_of_pos {K J : ℕ} {p : ℝ≥0∞} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ} (h : ∀ k, 0 < queryInfo σ c ω k) :
    allocObjectiveENNReal p σ c ω = ENNReal.ofReal (allocObjective p σ c ω) := by
  classical simp [allocObjectiveENNReal, h]

lemma allocObjectiveENNReal_of_not_pos {K J : ℕ} {p : ℝ≥0∞} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ} (h : ¬ ∀ k, 0 < queryInfo σ c ω k) :
    allocObjectiveENNReal p σ c ω = ⊤ := by
  classical simp [allocObjectiveENNReal, h]

/-- Coordinatewise Bernstein scale term
`max_{j : ω_{k,j} > 0} (σ_{k,j}^2 ∑_{j'} ω_{k,j'} / (c_{j'} σ_{k,j'}^2))⁻¹` (zero if `[J]` is
empty or no `ω_{k,j} > 0`). -/
noncomputable def bernsteinTerm {K J : ℕ} (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (ω : Fin K → Fin J → ℝ) (k : Fin K) : ℝ :=
  by
    classical
    let S : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ 0 < ω k j
    exact if h : S.Nonempty then S.sup' h (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹) else 0

lemma bernsteinTerm_of_nonempty {K J : ℕ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} {k : Fin K}
    (h : (Finset.univ.filter fun j : Fin J ↦ 0 < ω k j).Nonempty) :
    bernsteinTerm σ c ω k =
      (Finset.univ.filter fun j : Fin J ↦ 0 < ω k j).sup' h
        (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹) := by
  classical
  simp [bernsteinTerm, h]

lemma bernsteinTerm_def {K J : ℕ} (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (ω : Fin K → Fin J → ℝ) (k : Fin K) :
    bernsteinTerm σ c ω k = by
      classical
      let S : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ 0 < ω k j
      exact if h : S.Nonempty then S.sup' h (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹)
        else 0 := by rfl

/-- Bernstein lower-order allocation functional `ℬ_p(ω; σ, c) = ‖bernsteinTerm σ c ω‖_p`. -/
noncomputable def bernsteinObjective {K J : ℕ} (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (ω : Fin K → Fin J → ℝ) : ℝ :=
  ‖WithLp.toLp p (bernsteinTerm σ c ω)‖

lemma bernsteinObjective_def {K J : ℕ} (p : ℝ≥0∞) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (ω : Fin K → Fin J → ℝ) :
    bernsteinObjective p σ c ω = ‖WithLp.toLp p (bernsteinTerm σ c ω)‖ := by rfl

private noncomputable def argminFinAux {J : ℕ} (f : Fin J → ℝ) : List (Fin J) → Fin J → Fin J
  | [], best => best
  | j :: js, best => argminFinAux f js (if f j < f best then j else best)

private lemma argminFinAux_le_init {J : ℕ} (f : Fin J → ℝ) :
    ∀ (l : List (Fin J)) (best : Fin J), f (argminFinAux f l best) ≤ f best
  | [], _ => le_rfl
  | j :: js, best => by
      dsimp [argminFinAux]
      refine (argminFinAux_le_init f js _).trans ?_
      split_ifs with h
      · exact h.le
      · exact le_rfl

private lemma argminFinAux_le_mem {J : ℕ} (f : Fin J → ℝ) :
    ∀ (l : List (Fin J)) (best j : Fin J), j ∈ l → f (argminFinAux f l best) ≤ f j
  | [], _, _, hj => nomatch hj
  | x :: xs, best, j, hj => by
      simp only [List.mem_cons] at hj
      dsimp [argminFinAux]
      rcases hj with rfl | hj
      · refine (argminFinAux_le_init f xs _).trans ?_
        split_ifs with h
        · exact le_rfl
        · exact not_lt.mp h
      · exact argminFinAux_le_mem f xs _ j hj

private lemma measurable_argminFinAux {α : Type*} [MeasurableSpace α] {J : ℕ}
    (f : α → Fin J → ℝ) (hf : ∀ j, Measurable fun a ↦ f a j) :
    ∀ (l : List (Fin J)) (best : α → Fin J), Measurable best →
      Measurable fun a ↦ argminFinAux (f a) l (best a)
  | [], best, hbest => hbest
  | j :: js, best, hbest => by
      dsimp [argminFinAux]
      refine measurable_argminFinAux f hf js _ ?_
      have hfb : Measurable fun a ↦ f a (best a) := by
        have heq : (fun a ↦ f a (best a)) =
            fun a ↦ ∑ i : Fin J, if best a = i then f a i else 0 := by
          ext a; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        exact Measurable.ite (hbest (MeasurableSet.singleton i)) (hf i) measurable_const
      exact Measurable.ite (measurableSet_lt (hf j) hfb) measurable_const hbest

/-- Optimal judge `j*(k) ∈ argmin_{j ∈ [J]} c_j σ_{k,j}^2` with deterministic smallest-index
tie-breaking, ensuring Borel measurability in `σ`. -/
noncomputable def optimalJudge {K J : ℕ} [NeZero J] (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (k : Fin K) : Fin J :=
  argminFinAux (fun j ↦ c j * (σ k j) ^ 2) (List.finRange J) 0

/-- For every judge `j`, `optimalJudge σ c k` achieves minimal cost-variance product
`c_j σ_{k,j}^2`. -/
lemma optimalJudge_minimal {K J : ℕ} [NeZero J] (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (k : Fin K) (j : Fin J) :
    c (optimalJudge σ c k) * (σ k (optimalJudge σ c k)) ^ 2 ≤ c j * (σ k j) ^ 2 :=
  argminFinAux_le_mem (fun i ↦ c i * (σ k i) ^ 2) (List.finRange J) 0 j (List.mem_finRange j)

/-- `optimalJudge` is Borel measurable as a function of the standard-deviation matrix `σ`. -/
lemma measurable_optimalJudge {K J : ℕ} [NeZero J] (c : Fin J → ℝ) (k : Fin K) :
    Measurable fun σ : Fin K → Fin J → ℝ ↦ optimalJudge σ c k := by
  refine measurable_argminFinAux (fun (σ : Fin K → Fin J → ℝ) (j : Fin J) ↦ c j * (σ k j) ^ 2)
    (fun j ↦ ?_) (List.finRange J) (fun _ ↦ 0) measurable_const
  have hcoord : Measurable fun σ : Fin K → Fin J → ℝ ↦ σ k j :=
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  exact measurable_const.mul (hcoord.pow_const 2)

/-- Minimal cost-variance product `min_{j ∈ [J]} c_j σ_{k,j}^2 = c_{j*(k)} σ_{k,j*(k)}^2` for
query `k`. -/
noncomputable def minCostVar {K J : ℕ} [NeZero J] (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (k : Fin K) : ℝ :=
  c (optimalJudge σ c k) * (σ k (optimalJudge σ c k)) ^ 2

lemma minCostVar_def {K J : ℕ} [NeZero J] (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (k : Fin K) :
    minCostVar σ c k = c (optimalJudge σ c k) * (σ k (optimalJudge σ c k)) ^ 2 := by rfl

lemma minCostVar_le {K J : ℕ} [NeZero J] (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) (k : Fin K) (j : Fin J) :
    minCostVar σ c k ≤ c j * (σ k j) ^ 2 :=
  optimalJudge_minimal σ c k j

lemma minCostVar_pos {K J : ℕ} [NeZero J] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (k : Fin K) :
    0 < minCostVar σ c k :=
  mul_pos (hc _) (sq_pos_of_pos (hσ k _))

lemma minCostVar_nonneg {K J : ℕ} [NeZero J] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hc : ∀ j, 0 ≤ c j) (k : Fin K) :
    0 ≤ minCostVar σ c k :=
  mul_nonneg (hc _) (sq_nonneg _)

lemma measurable_minCostVar {K J : ℕ} [NeZero J] (c : Fin J → ℝ) (k : Fin K) :
    Measurable fun σ : Fin K → Fin J → ℝ ↦ minCostVar σ c k := by
  have heq : (fun σ : Fin K → Fin J → ℝ ↦ minCostVar σ c k) =
      fun σ ↦ ∑ j : Fin J, if optimalJudge σ c k = j then c j * (σ k j) ^ 2 else 0 := by
    ext σ; simp [minCostVar]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hcoord : Measurable fun σ : Fin K → Fin J → ℝ ↦ σ k j :=
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  exact Measurable.ite (measurable_optimalJudge c k (MeasurableSet.singleton j))
    (measurable_const.mul (hcoord.pow_const 2)) measurable_const

/-- Exponent `p / (p + 2)` in the oracle allocation, equal to `1` when `p = ∞`. -/
noncomputable def allocExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 1 else p.toReal / (p.toReal + 2)

lemma allocExp_def (p : ℝ≥0∞) :
    allocExp p = if p = ⊤ then 1 else p.toReal / (p.toReal + 2) := by rfl

@[simp]
lemma allocExp_top : allocExp ⊤ = 1 := by simp [allocExp]

lemma allocExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    allocExp p = p.toReal / (p.toReal + 2) := by simp [allocExp, hp]

lemma allocExp_pos {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 < allocExp p := by
  by_cases htop : p = ⊤
  · simp [htop]
  · rw [allocExp_of_ne_top htop]
    have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    positivity

/-- Oracle budget-share allocation `ω*_{k,j}`. -/
noncomputable def oracleAlloc {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) (k : Fin K) (j : Fin J) : ℝ :=
  if j = optimalJudge σ c k then
    (minCostVar σ c k) ^ (allocExp p) /
      ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
  else 0

lemma oracleAlloc_def {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) :
    oracleAlloc p σ c = fun k j ↦
      if j = optimalJudge σ c k then
        (minCostVar σ c k) ^ (allocExp p) /
          ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
      else 0 := by rfl

@[simp]
lemma oracleAlloc_apply {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) (k : Fin K) (j : Fin J) :
    oracleAlloc p σ c k j =
      if j = optimalJudge σ c k then
        (minCostVar σ c k) ^ (allocExp p) /
          ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
      else 0 := by rfl

/-- Optimal allocation objective value
`𝒜_p*(σ, c) = (∑_k (c_{j*(k)} σ_{k,j*(k)}^2)^{p/(p+2)})^{(p+2)/p}` (equal to
`∑_k c_{j*(k)} σ_{k,j*(k)}^2` when `p = ∞`). -/
noncomputable def optimalAllocObj {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : ℝ :=
  (∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p)) ^ (1 / allocExp p)

lemma optimalAllocObj_def {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) :
    optimalAllocObj p σ c =
      (∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p)) ^ (1 / allocExp p) := by rfl

@[simp]
lemma optimalAllocObj_top {K J : ℕ} [NeZero J] (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) :
    optimalAllocObj ⊤ σ c = ∑ k : Fin K, minCostVar σ c k := by
  simp [optimalAllocObj]

/-- Dual exponent `2p / (2 - p)` appearing in the high-probability lower bound when `1 ≤ p < 2`. -/
noncomputable def dualWhpIndex (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * p.toReal / (2 - p.toReal))

lemma dualWhpIndex_def (p : ℝ≥0∞) :
    dualWhpIndex p = ENNReal.ofReal (2 * p.toReal / (2 - p.toReal)) := by rfl

/-! ### 5. IVWE, Est-IVWE, and Est-IVWE-Gaussian algorithms -/

/-- Inverse-variance weighted aggregation formula combining per-pair sample means `means k j`
with pull counts `N k j` and standard-deviation proxies `σ_proxy k j`. -/
noncomputable def ivweCombine {K J : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (means : Fin K → Fin J → ℝ) (k : Fin K) : ℝ :=
  (∑ j : Fin J, (N k j : ℝ) / (σ_proxy k j) ^ 2)⁻¹ *
    ∑ j : Fin J, (N k j : ℝ) * means k j / (σ_proxy k j) ^ 2

lemma ivweCombine_def {K J : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (means : Fin K → Fin J → ℝ) (k : Fin K) :
    ivweCombine N σ_proxy means k =
      (∑ j : Fin J, (N k j : ℝ) / (σ_proxy k j) ^ 2)⁻¹ *
        ∑ j : Fin J, (N k j : ℝ) * means k j / (σ_proxy k j) ^ 2 := by rfl

/-- When query `k` allocates positive pulls only to a single judge `j₀` with `σ_proxy k j₀ ≠ 0`,
`ivweCombine` reduces to `means k j₀` independent of `σ_proxy`. -/
lemma ivweCombine_single_judge {K J : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {means : Fin K → Fin J → ℝ} {k : Fin K} {j₀ : Fin J}
    (hpos : 0 < N k j₀) (hzero : ∀ j, j ≠ j₀ → N k j = 0) (hσ : σ_proxy k j₀ ≠ 0) :
    ivweCombine N σ_proxy means k = means k j₀ := by
  rw [ivweCombine_def, Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
  · have hN : (N k j₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hσ2 : (σ_proxy k j₀) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hN, hσ2]
  · intro j _ hj; simp [hzero j hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro j _ hj; simp [hzero j hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- Sum of observed scores for pair `(k, j)` along history `h`. -/
def histPairSum {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) : ℝ :=
  ∑ i : Fin t, if (h i).1 = QueryAct.query k j then (h i).2 else 0

/-- Empirical mean `ŝ_{k,j}` for pair `(k, j)` along history `h`, equal to `0` if `N_{k,j} = 0`. -/
noncomputable def histPairMean {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) : ℝ :=
  if pullCount h k j = 0 then 0 else histPairSum h k j / (pullCount h k j : ℝ)

/-- IVWE score estimator on history `h` with standard-deviation proxy `σ_proxy`. -/
noncomputable def histIvweEstimator {K J t : ℕ} (σ_proxy : Fin K → Fin J → ℝ)
    (h : Hist K J t) : Fin K → ℝ :=
  ivweCombine (pullCount h) σ_proxy (histPairMean h)

lemma measurable_histPairSum {K J t : ℕ} (k : Fin K) (j : Fin J) :
    Measurable fun h : Hist K J t ↦ histPairSum h k j := by
  unfold histPairSum
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hm1 : Measurable fun h : Hist K J t ↦ (h i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  have hm2 : Measurable fun h : Hist K J t ↦ (h i).2 :=
    measurable_snd.comp (measurable_pi_apply i)
  exact Measurable.ite (hm1 (MeasurableSet.singleton (QueryAct.query k j))) hm2 measurable_const

lemma measurable_histPairMean {K J t : ℕ} (k : Fin K) (j : Fin J) :
    Measurable fun h : Hist K J t ↦ histPairMean h k j := by
  unfold histPairMean
  exact Measurable.ite (measurable_pullCount k j (MeasurableSet.singleton 0))
    measurable_const
    ((measurable_histPairSum k j).div (measurable_from_top.comp (measurable_pullCount k j)))

lemma measurable_histIvweEstimator {K J t : ℕ} (σ_proxy : Fin K → Fin J → ℝ) :
    Measurable (histIvweEstimator σ_proxy : Hist K J t → Fin K → ℝ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  unfold histIvweEstimator ivweCombine
  refine Measurable.mul ?_ ?_
  · refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).inv
    exact (measurable_from_top.comp (measurable_pullCount k j)).div_const _
  · refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((measurable_from_top.comp (measurable_pullCount k j)).mul
      (measurable_histPairMean k j)).div_const _

/-- Deterministic round-by-round schedule listing each `(k, j)` with multiplicity `N k j`. -/
def scheduleList {K J : ℕ} (N : Fin K → Fin J → ℕ) : List (Fin K × Fin J) :=
  (List.finRange K).flatMap fun k ↦
    (List.finRange J).flatMap fun j ↦ List.replicate (N k j) (k, j)

/-- Action at step `s` of a deterministic schedule `N`, abstaining (`QueryAct.abstain`) once
exhausted. -/
def scheduledAction {K J : ℕ} (N : Fin K → Fin J → ℕ) (s : ℕ) : QueryAct K J :=
  match (scheduleList N)[s]? with
  | some (k, j) => QueryAct.query k j
  | none => QueryAct.abstain

/-- Fixed-allocation IVWE sequential algorithm over `T` rounds (`T ≥ ∑_{k,j} N_{k,j}`). -/
noncomputable def ivweAlgorithm {K J : ℕ} (N : Fin K → Fin J → ℕ)
    (σ : Fin K → Fin J → ℝ) (T : ℕ) : SequentialAlgorithm K J T where
  policy t := Kernel.deterministic (fun _ ↦ scheduledAction N t.1) measurable_const
  isMarkovPolicy _ := inferInstance
  estimator := Kernel.deterministic (histIvweEstimator σ) (measurable_histIvweEstimator σ)
  isMarkovEstimator := inferInstance

/-- Extract the `n`-th observation from Phase I of a two-phase algorithm where all `(k, j)` pairs
were queried in lexicographic blocks of length `N₀`. -/
def phaseOneSample {K J N₀ T₂ : ℕ} (h : Hist K J (K * J * N₀ + T₂))
    (k : Fin K) (j : Fin J) (n : Fin N₀) : ℝ :=
  (h ⟨(k.1 * J + j.1) * N₀ + n.1, by
    have hk : k.1 + 1 ≤ K := k.2
    have hj : j.1 + 1 ≤ J := j.2
    have hn : n.1 + 1 ≤ N₀ := n.2
    have h1 : k.1 * J + j.1 + 1 ≤ K * J := by nlinarith
    have h2 : (k.1 * J + j.1) * N₀ + n.1 + 1 ≤ K * J * N₀ := by nlinarith
    omega⟩).2

/-- Phase-I empirical unbiased sample standard deviation `σ̂_{k,j}` computed from the `N₀`
exploratory pulls of pair `(k, j)`. -/
noncomputable def phaseOneStdDev {K J N₀ T₂ : ℕ} (h : Hist K J (K * J * N₀ + T₂))
    (k : Fin K) (j : Fin J) : ℝ :=
  √(sampleSumSqDev (phaseOneSample h k j) / ((N₀ : ℝ) - 1))

lemma measurable_phaseOneStdDev {K J N₀ T₂ : ℕ} (k : Fin K) (j : Fin J) :
    Measurable fun h : Hist K J (K * J * N₀ + T₂) ↦ phaseOneStdDev h k j := by
  unfold phaseOneStdDev phaseOneSample
  refine (measurable_sampleSumSqDev.div_const _).sqrt.comp (measurable_pi_iff.mpr fun n ↦ ?_)
  exact measurable_snd.comp (measurable_pi_apply _)

/-- Slice out the Phase-II history suffix of length `T₂` from a `(K * J * N₀ + T₂)`-round
history. -/
def phaseTwoHist {K J N₀ T₂ : ℕ} (h : Hist K J (K * J * N₀ + T₂)) : Hist K J T₂ :=
  fun s ↦ h ⟨K * J * N₀ + s.1, by omega⟩

lemma measurable_phaseTwoHist {K J N₀ T₂ : ℕ} :
    Measurable (@phaseTwoHist K J N₀ T₂) :=
  measurable_pi_iff.mpr fun (s : Fin T₂) ↦
    measurable_pi_apply (⟨K * J * N₀ + s.1, by omega⟩ : Fin (K * J * N₀ + T₂))

/-- Prefix-extracted Phase-I standard deviation from any round `t ≥ K * J * N₀` history. -/
noncomputable def prefixPhaseOneStdDev {K J N₀ t : ℕ} (ht : K * J * N₀ ≤ t)
    (h : Hist K J t) (k : Fin K) (j : Fin J) : ℝ :=
  √(sampleSumSqDev (fun n : Fin N₀ ↦
    (h ⟨(k.1 * J + j.1) * N₀ + n.1, by
      have hk : k.1 + 1 ≤ K := k.2
      have hj : j.1 + 1 ≤ J := j.2
      have hn : n.1 + 1 ≤ N₀ := n.2
      have h1 : k.1 * J + j.1 + 1 ≤ K * J := by nlinarith
      have h2 : (k.1 * J + j.1) * N₀ + n.1 + 1 ≤ K * J * N₀ := by nlinarith
      omega⟩).2) / ((N₀ : ℝ) - 1))

lemma measurable_prefixPhaseOneStdDev {K J N₀ t : ℕ} (ht : K * J * N₀ ≤ t) :
    Measurable fun h : Hist K J t ↦ prefixPhaseOneStdDev ht h := by
  refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ ?_
  unfold prefixPhaseOneStdDev
  refine (measurable_sampleSumSqDev.div_const _).sqrt.comp (measurable_pi_iff.mpr fun n ↦ ?_)
  exact measurable_snd.comp (measurable_pi_apply _)

/-- Integer Phase-II pull counts `⌊B' * ω*_{k,j}(σ_proxy) / c_j⌋₊` given remaining budget `B'`. -/
noncomputable def phaseTwoPulls {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B' : ℝ) (σ_proxy : Fin K → Fin J → ℝ) (k : Fin K) (j : Fin J) : ℕ :=
  ⌊B' * oracleAlloc p σ_proxy c k j / c j⌋₊

lemma measurable_phaseTwoPulls {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ) (B' : ℝ) :
    Measurable (phaseTwoPulls p c B' : (Fin K → Fin J → ℝ) → Fin K → Fin J → ℕ) := by
  refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ ?_
  unfold phaseTwoPulls
  have hden : Measurable fun σ : Fin K → Fin J → ℝ ↦
      ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) :=
    Finset.measurable_sum Finset.univ fun k' _ ↦
      (measurable_minCostVar c k').pow_const (allocExp p)
  have hnum : Measurable fun σ : Fin K → Fin J → ℝ ↦
      (minCostVar σ c k) ^ (allocExp p) /
        ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) :=
    ((measurable_minCostVar c k).pow_const (allocExp p)).div hden
  have horacle : Measurable fun σ : Fin K → Fin J → ℝ ↦ oracleAlloc p σ c k j := by
    have heq : (fun σ : Fin K → Fin J → ℝ ↦ oracleAlloc p σ c k j) =
        fun σ ↦ if optimalJudge σ c k = j then
          (minCostVar σ c k) ^ (allocExp p) /
            ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
        else 0 := by
      ext σ; simp [oracleAlloc, eq_comm]
    rw [heq]
    exact Measurable.ite
      ((measurable_optimalJudge c k) (MeasurableSet.singleton j)) hnum measurable_const
  exact ((measurable_const.mul horacle).div_const (c j)).nat_floor

/-- Maximum number of Phase-II pulls `⌊(B - N₀ K ∑ c_j) / min_j c_j⌋₊` possible within remaining
budget. -/
noncomputable def phaseTwoHorizon (K : ℕ) {J : ℕ} [NeZero J] (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) : ℕ :=
  ⌊(B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j) /
    Finset.univ.inf' Finset.univ_nonempty c⌋₊

private lemma measurable_scheduledAction_comp {α : Type*} [MeasurableSpace α] {K J : ℕ}
    (N : α → Fin K → Fin J → ℕ) (hN : Measurable N) (s : ℕ) :
    Measurable fun a ↦ scheduledAction (N a) s :=
  (Measurable.of_discrete (f := fun M : Fin K → Fin J → ℕ ↦ scheduledAction M s)).comp hN

/-- Two-phase adaptive **Est-IVWE** sequential algorithm (Algorithm 1, `004UnknownUpper.tex`) with
exploratory pull count `N₀` per pair and optimistic standard-deviation shift `τ > 0`. -/
noncomputable def estIvweAlgorithm {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (τ : ℝ) :
    SequentialAlgorithm K J (K * J * N₀ + phaseTwoHorizon K c B N₀) where
  policy t :=
    if ht : t.1 < K * J * N₀ then
      Kernel.deterministic (fun _ ↦ scheduledAction (fun _ _ ↦ N₀) t.1) measurable_const
    else
      Kernel.deterministic
        (fun h ↦
          let σ_bar : Fin K → Fin J → ℝ :=
            fun k j ↦ τ + prefixPhaseOneStdDev (Nat.le_of_not_lt ht) h k j
          let B' : ℝ := B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j
          scheduledAction (phaseTwoPulls p c B' σ_bar) (t.1 - K * J * N₀))
        (by
          refine measurable_scheduledAction_comp _ ?_ (t.1 - K * J * N₀)
          refine (measurable_phaseTwoPulls p c _).comp ?_
          refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ ?_
          have hstd : Measurable fun h : Hist K J t ↦
              prefixPhaseOneStdDev (Nat.le_of_not_lt ht) h k j := by
            unfold prefixPhaseOneStdDev
            refine (measurable_sampleSumSqDev.div_const _).sqrt.comp
              (measurable_pi_iff.mpr fun n ↦ ?_)
            exact measurable_snd.comp (measurable_pi_apply _)
          exact measurable_const.add hstd)
  isMarkovPolicy t := by
    dsimp only
    split_ifs <;> infer_instance
  estimator :=
    Kernel.deterministic
      (fun h ↦
        let σ_bar : Fin K → Fin J → ℝ := fun k j ↦ τ + phaseOneStdDev h k j
        histIvweEstimator σ_bar (phaseTwoHist h))
      (by
        refine measurable_pi_iff.mpr fun k ↦ ?_
        unfold histIvweEstimator ivweCombine
        have hσ : ∀ j, Measurable fun h : Hist K J (K * J * N₀ + phaseTwoHorizon K c B N₀) ↦
            τ + phaseOneStdDev h k j :=
          fun j ↦ measurable_const.add (measurable_phaseOneStdDev k j)
        refine Measurable.mul ?_ ?_
        · refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).inv
          exact ((measurable_from_top.comp
            ((measurable_pullCount k j).comp measurable_phaseTwoHist))).div ((hσ j).pow_const 2)
        · refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
          exact (((measurable_from_top.comp
            ((measurable_pullCount k j).comp measurable_phaseTwoHist))).mul
              ((measurable_histPairMean k j).comp measurable_phaseTwoHist)).div
                ((hσ j).pow_const 2))
  isMarkovEstimator := inferInstance

/-- Two-phase adaptive **Est-IVWE-Gaussian** sequential algorithm (Algorithm 2, `906Gaussian.tex`),
which uses Phase-I empirical standard deviations directly (with positive fallback proxy `1` on the
zero-probability event `σ̂_{k,j} = 0` since single-judge IVWE cancels `σ_proxy`). -/
noncomputable def estIvweGaussianAlgorithm {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) :
    SequentialAlgorithm K J (K * J * N₀ + phaseTwoHorizon K c B N₀) where
  policy t :=
    if ht : t.1 < K * J * N₀ then
      Kernel.deterministic (fun _ ↦ scheduledAction (fun _ _ ↦ N₀) t.1) measurable_const
    else
      Kernel.deterministic
        (fun h ↦
          let σ_hat := prefixPhaseOneStdDev (Nat.le_of_not_lt ht) h
          let B' : ℝ := B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j
          scheduledAction (phaseTwoPulls p c B' σ_hat) (t.1 - K * J * N₀))
        (by
          refine measurable_scheduledAction_comp _ ?_ (t.1 - K * J * N₀)
          exact (measurable_phaseTwoPulls p c _).comp
            (measurable_prefixPhaseOneStdDev (Nat.le_of_not_lt ht)))
  isMarkovPolicy t := by
    dsimp only
    split_ifs <;> infer_instance
  estimator :=
    Kernel.deterministic
      (fun h ↦
        let σ_hat : Fin K → Fin J → ℝ := fun k j ↦
          if phaseOneStdDev h k j = 0 then 1 else phaseOneStdDev h k j
        histIvweEstimator σ_hat (phaseTwoHist h))
      (by
        refine measurable_pi_iff.mpr fun k ↦ ?_
        unfold histIvweEstimator ivweCombine
        have hσ : ∀ j, Measurable fun h : Hist K J (K * J * N₀ + phaseTwoHorizon K c B N₀) ↦
            if phaseOneStdDev h k j = 0 then (1 : ℝ) else phaseOneStdDev h k j :=
          fun j ↦ Measurable.ite
            ((measurable_phaseOneStdDev k j) (MeasurableSet.singleton 0))
            measurable_const (measurable_phaseOneStdDev k j)
        refine Measurable.mul ?_ ?_
        · refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).inv
          exact ((measurable_from_top.comp
            ((measurable_pullCount k j).comp measurable_phaseTwoHist))).div ((hσ j).pow_const 2)
        · refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
          exact (((measurable_from_top.comp
            ((measurable_pullCount k j).comp measurable_phaseTwoHist))).mul
              ((measurable_histPairMean k j).comp measurable_phaseTwoHist)).div
                ((hσ j).pow_const 2))
  isMarkovEstimator := inferInstance

lemma histPairSum_def {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) :
    histPairSum h k j = ∑ i : Fin t, if (h i).1 = QueryAct.query k j then (h i).2 else 0 := by
  rfl

lemma histPairMean_def {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) :
    histPairMean h k j =
      if pullCount h k j = 0 then 0 else histPairSum h k j / (pullCount h k j : ℝ) := by rfl

lemma histIvweEstimator_def {K J t : ℕ} (σ_proxy : Fin K → Fin J → ℝ) (h : Hist K J t) :
    histIvweEstimator σ_proxy h = ivweCombine (pullCount h) σ_proxy (histPairMean h) := by rfl

lemma histIvweEstimator_apply {K J t : ℕ} (σ_proxy : Fin K → Fin J → ℝ) (h : Hist K J t)
    (k : Fin K) :
    histIvweEstimator σ_proxy h k = ivweCombine (pullCount h) σ_proxy (histPairMean h) k := by rfl

lemma scheduleList_def {K J : ℕ} (N : Fin K → Fin J → ℕ) :
    scheduleList N = (List.finRange K).flatMap fun k ↦
      (List.finRange J).flatMap fun j ↦ List.replicate (N k j) (k, j) := by rfl

lemma scheduledAction_def {K J : ℕ} (N : Fin K → Fin J → ℕ) (s : ℕ) :
    scheduledAction N s = match (scheduleList N)[s]? with
      | some (k, j) => QueryAct.query k j
      | none => QueryAct.abstain := by rfl

lemma ivweAlgorithm_policy {K J : ℕ} (N : Fin K → Fin J → ℕ) (σ : Fin K → Fin J → ℝ)
    (T : ℕ) (t : Fin T) :
    (ivweAlgorithm N σ T).policy t =
      Kernel.deterministic (fun _ ↦ scheduledAction N t.1) measurable_const := by rfl

lemma ivweAlgorithm_estimator {K J : ℕ} (N : Fin K → Fin J → ℕ) (σ : Fin K → Fin J → ℝ)
    (T : ℕ) :
    (ivweAlgorithm N σ T).estimator =
      Kernel.deterministic (histIvweEstimator σ) (measurable_histIvweEstimator σ) := by rfl

lemma phaseOneSample_apply {K J N₀ T₂ : ℕ} (h : Hist K J (K * J * N₀ + T₂))
    (k : Fin K) (j : Fin J) (n : Fin N₀)
    (hlt : (k.1 * J + j.1) * N₀ + n.1 < K * J * N₀ + T₂) :
    phaseOneSample h k j n = (h ⟨(k.1 * J + j.1) * N₀ + n.1, hlt⟩).2 := by rfl

lemma phaseOneStdDev_def {K J N₀ T₂ : ℕ} (h : Hist K J (K * J * N₀ + T₂))
    (k : Fin K) (j : Fin J) :
    phaseOneStdDev h k j = √(sampleSumSqDev (phaseOneSample h k j) / ((N₀ : ℝ) - 1)) := by rfl

lemma phaseTwoHist_apply {K J N₀ T₂ : ℕ} (h : Hist K J (K * J * N₀ + T₂)) (s : Fin T₂) :
    phaseTwoHist h s = h ⟨K * J * N₀ + s.1, by omega⟩ := by rfl

lemma prefixPhaseOneStdDev_apply {K J N₀ t : ℕ} (ht : K * J * N₀ ≤ t) (h : Hist K J t)
    (k : Fin K) (j : Fin J) :
    prefixPhaseOneStdDev ht h k j = √(sampleSumSqDev (fun n : Fin N₀ ↦
      (h ⟨(k.1 * J + j.1) * N₀ + n.1, by
        have hk : k.1 + 1 ≤ K := k.2
        have hj : j.1 + 1 ≤ J := j.2
        have hn : n.1 + 1 ≤ N₀ := n.2
        have h1 : k.1 * J + j.1 + 1 ≤ K * J := by nlinarith
        have h2 : (k.1 * J + j.1) * N₀ + n.1 + 1 ≤ K * J * N₀ := by nlinarith
        omega⟩).2) / ((N₀ : ℝ) - 1)) := by rfl

lemma phaseTwoPulls_apply {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B' : ℝ) (σ_proxy : Fin K → Fin J → ℝ) (k : Fin K) (j : Fin J) :
    phaseTwoPulls p c B' σ_proxy k j = ⌊B' * oracleAlloc p σ_proxy c k j / c j⌋₊ := by rfl

lemma phaseTwoHorizon_def (K : ℕ) {J : ℕ} [NeZero J] (c : Fin J → ℝ) (B : ℝ) (N₀ : ℕ) :
    phaseTwoHorizon K c B N₀ =
      ⌊(B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j) /
        Finset.univ.inf' Finset.univ_nonempty c⌋₊ := by rfl

lemma estIvweAlgorithm_policy_phaseOne {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (τ : ℝ) {t : Fin (K * J * N₀ + phaseTwoHorizon K c B N₀)}
    (ht : t.1 < K * J * N₀) (h : Hist K J t) :
    (estIvweAlgorithm p c B N₀ τ).policy t h =
      Measure.dirac (scheduledAction (fun _ _ ↦ N₀) t.1) := by
  simp [estIvweAlgorithm, ht, Kernel.deterministic_apply]

lemma estIvweAlgorithm_policy_phaseTwo {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (τ : ℝ) {t : Fin (K * J * N₀ + phaseTwoHorizon K c B N₀)}
    (ht : ¬ t.1 < K * J * N₀) (h : Hist K J t) :
    (estIvweAlgorithm p c B N₀ τ).policy t h =
      Measure.dirac (scheduledAction (phaseTwoPulls p c
        (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
        (fun k j ↦ τ + prefixPhaseOneStdDev (Nat.le_of_not_lt ht) h k j))
        (t.1 - K * J * N₀)) := by
  simp [estIvweAlgorithm, ht, Kernel.deterministic_apply]

lemma estIvweAlgorithm_estimator_apply {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (τ : ℝ) (h : Hist K J (K * J * N₀ + phaseTwoHorizon K c B N₀)) :
    (estIvweAlgorithm p c B N₀ τ).estimator h =
      Measure.dirac (histIvweEstimator (fun k j ↦ τ + phaseOneStdDev h k j) (phaseTwoHist h)) := by
  simp [estIvweAlgorithm, Kernel.deterministic_apply]

lemma estIvweGaussianAlgorithm_policy_phaseOne {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) {t : Fin (K * J * N₀ + phaseTwoHorizon K c B N₀)}
    (ht : t.1 < K * J * N₀) (h : Hist K J t) :
    (estIvweGaussianAlgorithm p c B N₀).policy t h =
      Measure.dirac (scheduledAction (fun _ _ ↦ N₀) t.1) := by
  simp [estIvweGaussianAlgorithm, ht, Kernel.deterministic_apply]

lemma estIvweGaussianAlgorithm_policy_phaseTwo {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) {t : Fin (K * J * N₀ + phaseTwoHorizon K c B N₀)}
    (ht : ¬ t.1 < K * J * N₀) (h : Hist K J t) :
    (estIvweGaussianAlgorithm p c B N₀).policy t h =
      Measure.dirac (scheduledAction (phaseTwoPulls p c
        (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
        (prefixPhaseOneStdDev (Nat.le_of_not_lt ht) h))
        (t.1 - K * J * N₀)) := by
  simp [estIvweGaussianAlgorithm, ht, Kernel.deterministic_apply]

lemma estIvweGaussianAlgorithm_estimator_apply {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (h : Hist K J (K * J * N₀ + phaseTwoHorizon K c B N₀)) :
    (estIvweGaussianAlgorithm p c B N₀).estimator h =
      Measure.dirac (histIvweEstimator (fun k j ↦
        if phaseOneStdDev h k j = 0 then 1 else phaseOneStdDev h k j) (phaseTwoHist h)) := by
  simp [estIvweGaussianAlgorithm, Kernel.deterministic_apply]

end Papers.arxiv_2605_23362
