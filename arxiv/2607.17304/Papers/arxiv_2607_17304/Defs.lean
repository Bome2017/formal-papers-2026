module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. J. K. Timp, N. Yorke-Smith, A. R. M
   Wolfert, "Solving Highly Constrained Multi-Objective Decision Problems with the IMAP-IGS
   Preference-Guided Metaheuristic Framework", arXiv:2607.17304 (v1),
   https://arxiv.org/abs/2607.17304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.HigherMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CMODP Formulation, Nested Stakeholder Weights, Guarded $z$-Normalisation, and Linear Preferences

Core mathematical definitions and foundational APIs for `arXiv:2607.17304v1` under standard Lean
axioms, built on canonical multi-objective and empirical standardization carriers
(`Multiobjective.IsEfficient`, `ProbabilityTheory.sampleMean`, `ProbabilityTheory.centerVec`,
`ProbabilityTheory.sampleVariance`, and `ProbabilityTheory.sampleStdDev`).

## Main declarations

- `Papers.arxiv_2607_17304.feasibleSet`: constrained feasible decision space
  $S_f = \{x \in S \mid \forall n, g_n(x) \le 0 \wedge \forall e, h_e(x) = 0\}$.
- `Papers.arxiv_2607_17304.flatWeight`, `Papers.arxiv_2607_17304.IsNormalizedWeightMatrix`,
  `Papers.arxiv_2607_17304.IsNestedWeights`: nested stakeholder/objective weight structure
  $w_{k,i} = W_k \cdot w_{i \mid k}$ and benchmark stakeholder weight matrices.
- `Papers.arxiv_2607_17304.defaultRegDelta`, `Papers.arxiv_2607_17304.guardedStdDev`,
  `Papers.arxiv_2607_17304.poolZScore`: $\delta$-regularised standard deviation
  $\max(\sigma, \delta)$ ($\delta = 10^{-6}$) and pool-relative $z$-score, with zero-variance
  degeneracy vanishing, empirical mean zero, shift invariance, and positive scaling equivariance.
- `Papers.arxiv_2607_17304.imapAggregateVec`, `Papers.arxiv_2607_17304.imapAggregate`,
  `Papers.arxiv_2607_17304.IsImapOptimal`: per-$(k,i)$ $z$-normalised weighted-centroid IMAP
  affine aggregator $\mathbf{A}(\mathbf{x}) = \sum_{k,i} w_{k,i} z_{k,i}$ and pool-relative IMAP
  optimality.
- `Papers.arxiv_2607_17304.linearDecPref`, `Papers.arxiv_2607_17304.linearIncPref`: bounded
  affine stakeholder preference functions $p_{k,i} : [\ell_i, u_i] \to [0, 100]$ in opposing
  minimisation and maximisation directions, with complementarity $p_{\mathrm{dec}} +
  p_{\mathrm{inc}} = 100$ and exact opposing $z$-score antisymmetry $z_{\mathrm{inc}} =
  -z_{\mathrm{dec}}$.
- `Papers.arxiv_2607_17304.rescaleTo100`: $[0, 100]$ pool-relative min-max score rescaling for
  generation-local filtering and post-hoc $Z^*$ reporting.

## Source correspondence

From `arXiv:2607.17304v1`:

- `sections/3_problem_formulation.tex:9-18, 58-63`: `feasibleSet`,
  `mem_feasibleSet_iff`, `feasibleSet_subset`.
- `sections/3_problem_formulation.tex:37-42`: `flatWeight`,
  `IsNormalizedWeightMatrix`, `IsNestedWeights`, `IsNestedWeights.isNormalizedWeightMatrix`.
- `sections/3_problem_formulation.tex:98-108, 143-148` &
  `sections/5_experimental_setup.tex:96`: `biObjStakeholderWeights`, `biObjCondWeights`,
  `triObjStakeholderWeights`, `triObjCondWeights`, `isNestedWeights_biObj`,
  `isNestedWeights_triObj`.
- `sections/3_problem_formulation.tex:44-56`: `defaultRegDelta`, `guardedStdDev`, `poolZScore`,
  `poolZScore_of_sampleStdDev_eq_zero`, `poolZScore_const`, `sum_poolZScore`,
  `sampleMean_poolZScore`, `imapAggregateVec`, `imapAggregate`, `imapAggregate_of_const_scores`,
  `sum_imapAggregate`, `IsImapOptimal`.
- `sections/4_methodology.tex:6-13`:
  `linearDecPref`, `linearIncPref`, `linearDecPref_add_linearIncPref`,
  `poolZScore_linearIncPref_eq_neg`.
- `sections/4_methodology.tex:39` & `sections/5_experimental_setup.tex:116-118`: `rescaleTo100`,
  `rescaleTo100_mem_Icc`,
  `rescaleTo100_eq_100_of_isMax`, `rescaleTo100_strictMono_of_lt`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_17304

open ProbabilityTheory Multiobjective

/-! ### Feasible decision space of a constrained multi-objective decision problem -/

section FeasibleSet

variable {X ιg ιh : Type*}

/-- Feasible decision subset $S_f = \{x \in S \mid (\forall n, g_n(x) \le 0) \wedge
(\forall e, h_e(x) = 0)\}$ defined by inequality constraints `g` and equality constraints `h`
inside ambient decision space `S`. -/
def feasibleSet (S : Set X) (g : ιg → X → ℝ) (h : ιh → X → ℝ) : Set X :=
  {x ∈ S | (∀ n, g n x ≤ 0) ∧ ∀ e, h e x = 0}

/-- Unfolding lemma for `feasibleSet`. -/
lemma feasibleSet_def (S : Set X) (g : ιg → X → ℝ) (h : ιh → X → ℝ) :
    feasibleSet S g h = {x ∈ S | (∀ n, g n x ≤ 0) ∧ ∀ e, h e x = 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff {S : Set X} {g : ιg → X → ℝ} {h : ιh → X → ℝ} {x : X} :
    x ∈ feasibleSet S g h ↔ x ∈ S ∧ (∀ n, g n x ≤ 0) ∧ ∀ e, h e x = 0 := Iff.rfl

/-- Every feasible decision lies in the ambient decision space `S`. -/
lemma feasibleSet_subset (S : Set X) (g : ιg → X → ℝ) (h : ιh → X → ℝ) :
    feasibleSet S g h ⊆ S := fun _ hx ↦ hx.1

/-- When both constraint index types are empty, `feasibleSet S g h` coincides with `S`. -/
@[simp]
lemma feasibleSet_of_isEmpty [IsEmpty ιg] [IsEmpty ιh]
    (S : Set X) (g : ιg → X → ℝ) (h : ιh → X → ℝ) :
    feasibleSet S g h = S := by
  ext x
  simp [mem_feasibleSet_iff]

/-- Relaxing inequality constraint functions pointwise enlarges `feasibleSet`. -/
lemma feasibleSet_mono {S T : Set X} {g g' : ιg → X → ℝ} {h : ιh → X → ℝ}
    (hST : S ⊆ T) (hgg' : ∀ n x, x ∈ S → g' n x ≤ g n x) :
    feasibleSet S g h ⊆ feasibleSet T g' h :=
  fun x ⟨hxS, hxg, hxh⟩ ↦ ⟨hST hxS, fun n ↦ (hgg' n x hxS).trans (hxg n), hxh⟩

end FeasibleSet

/-! ### Nested stakeholder and intra-stakeholder objective weights -/

section NestedWeights

variable {κ ι : Type*}

/-- Flat stakeholder-objective weight matrix $w_{k,i} = W_k \cdot w_{i \mid k}$ induced by
inter-stakeholder importance weights `W` and conditional objective weights `wCond`. -/
def flatWeight (W : κ → ℝ) (wCond : κ → ι → ℝ) (k : κ) (i : ι) : ℝ :=
  W k * wCond k i

/-- Unfolding lemma for `flatWeight`. -/
lemma flatWeight_def (W : κ → ℝ) (wCond : κ → ι → ℝ) :
    flatWeight W wCond = fun k i ↦ W k * wCond k i := rfl

/-- Entrywise evaluation of `flatWeight`. -/
@[simp, grind =]
lemma flatWeight_apply (W : κ → ℝ) (wCond : κ → ι → ℝ) (k : κ) (i : ι) :
    flatWeight W wCond k i = W k * wCond k i := rfl

variable [Fintype κ] [Fintype ι]

/-- Predicate stating that flat stakeholder-objective weights `w : κ → ι → ℝ` are nonnegative and
sum to `1` across all `(k, i)` pairs. -/
def IsNormalizedWeightMatrix (w : κ → ι → ℝ) : Prop :=
  (∀ k i, 0 ≤ w k i) ∧ ∑ k, ∑ i, w k i = 1

/-- Unfolding lemma for `IsNormalizedWeightMatrix`. -/
lemma isNormalizedWeightMatrix_def (w : κ → ι → ℝ) :
    IsNormalizedWeightMatrix w = ((∀ k i, 0 ≤ w k i) ∧ ∑ k, ∑ i, w k i = 1) := rfl

/-- Characterization of `IsNormalizedWeightMatrix`. -/
@[simp, grind =]
lemma isNormalizedWeightMatrix_iff {w : κ → ι → ℝ} :
    IsNormalizedWeightMatrix w ↔ (∀ k i, 0 ≤ w k i) ∧ ∑ k, ∑ i, w k i = 1 := Iff.rfl

/-- Predicate stating that stakeholder importance weights `W` and intra-stakeholder objective
weights `wCond` lie in their respective probability simplices. -/
def IsNestedWeights (W : κ → ℝ) (wCond : κ → ι → ℝ) : Prop :=
  (∀ k, 0 ≤ W k) ∧ ∑ k, W k = 1 ∧ (∀ k i, 0 ≤ wCond k i) ∧ ∀ k, ∑ i, wCond k i = 1

/-- Unfolding lemma for `IsNestedWeights`. -/
lemma isNestedWeights_def (W : κ → ℝ) (wCond : κ → ι → ℝ) :
    IsNestedWeights W wCond =
      ((∀ k, 0 ≤ W k) ∧ ∑ k, W k = 1 ∧ (∀ k i, 0 ≤ wCond k i) ∧ ∀ k, ∑ i, wCond k i = 1) := rfl

/-- Characterization of `IsNestedWeights`. -/
@[simp, grind =]
lemma isNestedWeights_iff {W : κ → ℝ} {wCond : κ → ι → ℝ} :
    IsNestedWeights W wCond ↔
      (∀ k, 0 ≤ W k) ∧ ∑ k, W k = 1 ∧ (∀ k i, 0 ≤ wCond k i) ∧ ∀ k, ∑ i, wCond k i = 1 :=
  Iff.rfl

/-- Total double sum of `flatWeight W wCond` factors into `∑ k, W k * ∑ i, wCond k i`. -/
lemma sum_flatWeight (W : κ → ℝ) (wCond : κ → ι → ℝ) :
    ∑ k, ∑ i, flatWeight W wCond k i = ∑ k, W k * ∑ i, wCond k i := by
  simp only [flatWeight_apply, ← Finset.mul_sum]

/-- Nested simplex normalization implies flat normalisation $\sum_{k,i} w_{k,i} = 1$ with
entrywise nonnegativity. -/
theorem IsNestedWeights.isNormalizedWeightMatrix {W : κ → ℝ} {wCond : κ → ι → ℝ}
    (h : IsNestedWeights W wCond) : IsNormalizedWeightMatrix (flatWeight W wCond) := by
  rcases h with ⟨hW0, hW1, hw0, hw1⟩
  refine ⟨fun k i ↦ mul_nonneg (hW0 k) (hw0 k i), ?_⟩
  rw [sum_flatWeight]
  simp [hw1, hW1]

/-- Benchmark stakeholder importance weights $W = (0.3, 0.7)$ for bi-objective DAS-CMOP1--6 and
HVASP instances. -/
noncomputable def biObjStakeholderWeights : Fin 2 → ℝ := ![3 / 10, 7 / 10]

lemma biObjStakeholderWeights_def : biObjStakeholderWeights = ![3 / 10, 7 / 10] := rfl

/-- Benchmark conditional objective weights $w_{\cdot \mid k} = (0.5, 0.5)$ for bi-objective
DAS-CMOP1--6 and HVASP instances. -/
noncomputable def biObjCondWeights : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]

lemma biObjCondWeights_def : biObjCondWeights = fun _ ↦ ![1 / 2, 1 / 2] := rfl

/-- Benchmark stakeholder importance weights $W = (0.6, 0.4)$ for tri-objective DAS-CMOP7--9 and
MO-VRPTW instances. -/
noncomputable def triObjStakeholderWeights : Fin 2 → ℝ := ![3 / 5, 2 / 5]

lemma triObjStakeholderWeights_def : triObjStakeholderWeights = ![3 / 5, 2 / 5] := rfl

/-- Benchmark conditional objective weights $w_{\cdot \mid 1} = (1/3, 1/3, 1/3)$ and
$w_{\cdot \mid 2} = (0.2, 0.3, 0.5)$ for tri-objective DAS-CMOP7--9 and MO-VRPTW instances. -/
noncomputable def triObjCondWeights : Fin 2 → Fin 3 → ℝ :=
  ![![1 / 3, 1 / 3, 1 / 3], ![1 / 5, 3 / 10, 1 / 2]]

lemma triObjCondWeights_def :
    triObjCondWeights = ![![1 / 3, 1 / 3, 1 / 3], ![1 / 5, 3 / 10, 1 / 2]] := rfl

/-- Verification that the bi-objective benchmark weights satisfy `IsNestedWeights` and induce
normalized flat weights. -/
theorem isNestedWeights_biObj : IsNestedWeights biObjStakeholderWeights biObjCondWeights := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [biObjStakeholderWeights_def]
  · simp [biObjStakeholderWeights_def, Fin.sum_univ_two]; norm_num
  · intro k i; fin_cases k <;> fin_cases i <;> norm_num [biObjCondWeights_def]
  · intro k; fin_cases k <;> simp [biObjCondWeights_def, Fin.sum_univ_two] <;> norm_num

/-- Verification that the tri-objective benchmark weights satisfy `IsNestedWeights` and induce
normalized flat weights. -/
theorem isNestedWeights_triObj : IsNestedWeights triObjStakeholderWeights triObjCondWeights := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [triObjStakeholderWeights_def]
  · simp [triObjStakeholderWeights_def, Fin.sum_univ_two]; norm_num
  · intro k i; fin_cases k <;> fin_cases i <;> norm_num [triObjCondWeights_def]
  · intro k; fin_cases k <;> simp [triObjCondWeights_def, Fin.sum_univ_three] <;> norm_num

end NestedWeights

/-! ### Guarded standard deviation, pool-relative $z$-scores, and the IMAP affine aggregator -/

section ImapAggregator

/-- Default standard-deviation regularisation floor $\delta = 10^{-6}$. -/
noncomputable def defaultRegDelta : ℝ := (10 : ℝ)⁻¹ ^ 6

lemma defaultRegDelta_def : defaultRegDelta = (10 : ℝ)⁻¹ ^ 6 := rfl

/-- Positivity of `defaultRegDelta` ($10^{-6} > 0$). -/
theorem defaultRegDelta_pos : 0 < defaultRegDelta := by
  rw [defaultRegDelta_def]
  positivity

section PoolZScore

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Regularised empirical standard deviation $\max(\sigma(u), \delta)$ over a finite evaluation
pool `α`. -/
noncomputable def guardedStdDev (δ : ℝ) (u : α → ℝ) : ℝ :=
  max (sampleStdDev u) δ

/-- Unfolding lemma for `guardedStdDev`. -/
lemma guardedStdDev_def (δ : ℝ) (u : α → ℝ) :
    guardedStdDev δ u = max (sampleStdDev u) δ := rfl

/-- At $\delta = 0$, `guardedStdDev 0 u` coincides with `sampleStdDev u`. -/
@[simp, grind =]
lemma guardedStdDev_zero (u : α → ℝ) : guardedStdDev 0 u = sampleStdDev u :=
  max_eq_left (sampleStdDev_nonneg u)

/-- Unconditional nonnegativity of `guardedStdDev δ u` for all $\delta \in \mathbb{R}$. -/
lemma guardedStdDev_nonneg (δ : ℝ) (u : α → ℝ) : 0 ≤ guardedStdDev δ u :=
  (sampleStdDev_nonneg u).trans (le_max_left _ _)

/-- `sampleStdDev u` never exceeds `guardedStdDev δ u`. -/
lemma sampleStdDev_le_guardedStdDev (δ : ℝ) (u : α → ℝ) :
    sampleStdDev u ≤ guardedStdDev δ u := le_max_left _ _

/-- Strict positivity of `guardedStdDev δ u` whenever $0 < \delta$. -/
lemma guardedStdDev_pos_of_pos {δ : ℝ} (hδ : 0 < δ) (u : α → ℝ) :
    0 < guardedStdDev δ u := lt_of_lt_of_le hδ (le_max_right _ _)

/-- Strict positivity of `guardedStdDev δ u` whenever `0 < sampleStdDev u`. -/
lemma guardedStdDev_pos_of_sampleStdDev_pos (δ : ℝ) {u : α → ℝ} (hu : 0 < sampleStdDev u) :
    0 < guardedStdDev δ u := lt_of_lt_of_le hu (le_max_left _ _)

/-- Whenever $\delta \le \sigma(u)$, the regularisation floor is inactive and
`guardedStdDev δ u = sampleStdDev u`. -/
lemma guardedStdDev_eq_sampleStdDev {δ : ℝ} {u : α → ℝ} (h : δ ≤ sampleStdDev u) :
    guardedStdDev δ u = sampleStdDev u := max_eq_left h

/-- Shift invariance of `guardedStdDev`. -/
@[simp]
lemma guardedStdDev_add_const (δ : ℝ) (u : α → ℝ) (c : ℝ) :
    guardedStdDev δ (fun a ↦ u a + c) = guardedStdDev δ u := by
  simp [guardedStdDev_def]

/-- Reindexing invariance of `guardedStdDev`. -/
@[simp, grind =]
lemma guardedStdDev_comp_equiv (e : β ≃ α) (δ : ℝ) (u : α → ℝ) :
    guardedStdDev δ (u ∘ e) = guardedStdDev δ u := by
  simp [guardedStdDev_def]

/-- Sign invariance of `guardedStdDev`. -/
@[simp, grind =]
lemma guardedStdDev_neg (δ : ℝ) (u : α → ℝ) :
    guardedStdDev δ (-u) = guardedStdDev δ u := by
  simp [guardedStdDev_def]

/-- Positive homogeneity of `guardedStdDev`: scaling scores and floor by $c \ge 0$ scales
`guardedStdDev` by $c$. -/
lemma guardedStdDev_const_mul {c : ℝ} (hc : 0 ≤ c) (δ : ℝ) (u : α → ℝ) :
    guardedStdDev (c * δ) (fun a ↦ c * u a) = c * guardedStdDev δ u := by
  rw [guardedStdDev_def, sampleStdDev_const_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc,
    guardedStdDev_def]

/-- Regularised pool-relative $z$-score $(u_a - \bar{u}) / \max(\sigma(u), \delta)$ of pool
member `a : α`. -/
noncomputable def poolZScore (δ : ℝ) (u : α → ℝ) (a : α) : ℝ :=
  centerVec u a / guardedStdDev δ u

/-- Unfolding lemma for `poolZScore`. -/
lemma poolZScore_def (δ : ℝ) (u : α → ℝ) :
    poolZScore δ u = fun a ↦ centerVec u a / guardedStdDev δ u := rfl

/-- Pointwise evaluation of `poolZScore`. -/
@[grind =]
lemma poolZScore_apply (δ : ℝ) (u : α → ℝ) (a : α) :
    poolZScore δ u a = centerVec u a / guardedStdDev δ u := rfl

/-- At $\delta = 0$, `poolZScore 0 u a` equals the exact population $z$-score
`(u a - sampleMean u) / sampleStdDev u`. -/
@[simp]
lemma poolZScore_zero (u : α → ℝ) (a : α) :
    poolZScore 0 u a = centerVec u a / sampleStdDev u := by
  rw [poolZScore_apply, guardedStdDev_zero]

/-- Whenever $\delta \le \sigma(u)$, `poolZScore δ u a` coincides with the exact population
$z$-score `centerVec u a / sampleStdDev u`. -/
lemma poolZScore_eq_div_sampleStdDev {δ : ℝ} {u : α → ℝ} (h : δ ≤ sampleStdDev u) (a : α) :
    poolZScore δ u a = centerVec u a / sampleStdDev u := by
  rw [poolZScore_apply, guardedStdDev_eq_sampleStdDev h]

/-- Zero-variance gracefulness: whenever `sampleStdDev u = 0` (every pool member ties on the
dimension), `centerVec u a = 0` and `poolZScore δ u a = 0` for every $\delta \in \mathbb{R}$. -/
theorem poolZScore_of_sampleStdDev_eq_zero (δ : ℝ) {u : α → ℝ} (h0 : sampleStdDev u = 0)
    (a : α) : poolZScore δ u a = 0 := by
  have hconst : ∀ x y : α, u x = u y := (sampleStdDev_eq_zero_iff u).mp h0
  have hu : u = fun _ ↦ u a := funext fun b ↦ hconst b a
  have hc : centerVec u a = 0 := by
    conv_lhs => rw [hu]
    rw [centerVec_const, Pi.zero_apply]
  rw [poolZScore_apply, hc, zero_div]

/-- Constant-vector vanishing of `poolZScore`. -/
@[simp]
lemma poolZScore_const (δ c : ℝ) (a : α) :
    poolZScore δ (fun _ : α ↦ c) a = 0 :=
  poolZScore_of_sampleStdDev_eq_zero δ (sampleStdDev_const c) a

/-- Over an empty pool, `poolZScore` vanishes. -/
@[simp, grind =]
lemma poolZScore_of_isEmpty [IsEmpty α] (δ : ℝ) (u : α → ℝ) (a : α) :
    poolZScore δ u a = 0 := isEmptyElim a

/-- Reindexing equivariance of `poolZScore`. -/
@[simp, grind =]
lemma poolZScore_comp_equiv (e : β ≃ α) (δ : ℝ) (u : α → ℝ) (b : β) :
    poolZScore δ (u ∘ e) b = poolZScore δ u (e b) := by
  rw [poolZScore_apply, guardedStdDev_comp_equiv, centerVec_comp_equiv, Function.comp_apply,
    poolZScore_apply]

/-- Translation invariance of `poolZScore` on `[Nonempty α]` (and unconditionally via
`centerVec_add_const`). -/
@[simp]
theorem poolZScore_add_const (δ : ℝ) (u : α → ℝ) (c : ℝ) (a : α) :
    poolZScore δ (fun b ↦ u b + c) a = poolZScore δ u a := by
  rw [poolZScore_apply, centerVec_add_const, guardedStdDev_add_const, poolZScore_apply]

/-- Negating a score vector negates `poolZScore`. -/
@[simp, grind =]
theorem poolZScore_neg (δ : ℝ) (u : α → ℝ) (a : α) :
    poolZScore δ (-u) a = -poolZScore δ u a := by
  have hneg : centerVec (-u) a = -centerVec u a := by
    have h1 : (-u) = fun b ↦ (-1 : ℝ) * u b := funext fun _ ↦ by simp
    rw [h1, centerVec_const_mul]
    ring
  rw [poolZScore_apply, hneg, guardedStdDev_neg, neg_div, poolZScore_apply]

/-- Positive affine scale invariance of `poolZScore` when the floor scales correspondingly
($c > 0$). -/
theorem poolZScore_const_mul_scale {c : ℝ} (hc : 0 < c) (δ : ℝ) (u : α → ℝ) (a : α) :
    poolZScore (c * δ) (fun b ↦ c * u b) a = poolZScore δ u a := by
  rw [poolZScore_apply, centerVec_const_mul, guardedStdDev_const_mul hc.le,
    mul_div_mul_left _ _ hc.ne', poolZScore_apply]

/-- Exact positive affine invariance of unregularised ($\delta = 0$) `poolZScore`: for any $c > 0$
and $d \in \mathbb{R}$, $u \mapsto c u + d$ leaves `poolZScore 0` unchanged. -/
theorem poolZScore_zero_affine {c : ℝ} (hc : 0 < c) (d : ℝ) (u : α → ℝ) (a : α) :
    poolZScore 0 (fun b ↦ c * u b + d) a = poolZScore 0 u a := by
  rw [poolZScore_add_const]
  simpa using poolZScore_const_mul_scale hc 0 u a

/-- Exact positive affine invariance of $\delta$-guarded `poolZScore` above the regularisation
floor ($\delta \le \sigma(u)$ and $\delta \le c\,\sigma(u)$). -/
theorem poolZScore_affine_of_ge_delta {c δ : ℝ} (hc : 0 < c) (d : ℝ) {u : α → ℝ}
    (h1 : δ ≤ sampleStdDev u) (h2 : δ ≤ c * sampleStdDev u) (a : α) :
    poolZScore δ (fun b ↦ c * u b + d) a = poolZScore δ u a := by
  rw [poolZScore_add_const]
  have hsd : sampleStdDev (fun b ↦ c * u b) = c * sampleStdDev u := by
    rw [sampleStdDev_const_mul, abs_of_pos hc]
  rw [poolZScore_eq_div_sampleStdDev (hsd ▸ h2), poolZScore_eq_div_sampleStdDev h1,
    centerVec_const_mul, hsd, mul_div_mul_left _ _ hc.ne']

/-- Unconditional zero-sum property of `poolZScore` across the evaluation pool. -/
@[simp]
theorem sum_poolZScore (δ : ℝ) (u : α → ℝ) :
    ∑ a : α, poolZScore δ u a = 0 := by
  simp only [poolZScore_apply, ← Finset.sum_div, sum_centerVec, zero_div]

/-- Empirical mean of `poolZScore` across the evaluation pool is identically zero. -/
theorem sampleMean_poolZScore (δ : ℝ) (u : α → ℝ) :
    sampleMean (poolZScore δ u) = 0 := by
  rw [sampleMean_apply, sum_poolZScore, zero_div]

/-- Order preservation of `poolZScore`: for any $\delta \in \mathbb{R}$, $u_a \le u_b$ implies
`poolZScore δ u a ≤ poolZScore δ u b`. -/
theorem poolZScore_mono (δ : ℝ) (u : α → ℝ) {a b : α}
    (hab : u a ≤ u b) : poolZScore δ u a ≤ poolZScore δ u b := by
  rcases eq_or_lt_of_le (guardedStdDev_nonneg δ u) with h0 | hpos
  · have hsd0 : sampleStdDev u = 0 :=
      le_antisymm ((sampleStdDev_le_guardedStdDev δ u).trans h0.symm.le) (sampleStdDev_nonneg u)
    rw [poolZScore_of_sampleStdDev_eq_zero δ hsd0 a,
      poolZScore_of_sampleStdDev_eq_zero δ hsd0 b]
  · rw [poolZScore_apply, poolZScore_apply, div_le_div_iff_of_pos_right hpos,
      centerVec_apply, centerVec_apply]
    linarith

/-- Strict order preservation of `poolZScore`: for any $\delta \in \mathbb{R}$, $u_a < u_b$
implies both $\sigma(u) > 0$ and `poolZScore δ u a < poolZScore δ u b`. -/
theorem poolZScore_strictMono (δ : ℝ) (u : α → ℝ) {a b : α}
    (hab : u a < u b) : poolZScore δ u a < poolZScore δ u b := by
  have hsd_pos : 0 < sampleStdDev u :=
    (sampleStdDev_pos_iff u).mpr ⟨a, b, hab.ne⟩
  have hg_pos : 0 < guardedStdDev δ u := guardedStdDev_pos_of_sampleStdDev_pos δ hsd_pos
  rw [poolZScore_apply, poolZScore_apply, div_lt_div_iff_of_pos_right hg_pos,
    centerVec_apply, centerVec_apply]
  linarith

end PoolZScore

/-! ### IMAP weighted-centroid affine aggregator and pool-relative optimality -/

section ImapAggregate

variable {X κ ι α : Type*} [Fintype κ] [Fintype ι] [Fintype α]

/-- General CMODP affine aggregator $\mathbf{A}(\mathbf{x}) = \sum_{k,i} w_{k,i} z_{k,i}$ over a
finite evaluation pool `pool : α → X`, where each preference function $p_{k,i}$ maps the full
objective vector $F(\mathbf{x}) \in \mathbb{R}^\iota$ to a preference score. -/
noncomputable def imapAggregateVec (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → (ι → ℝ) → ℝ) (F : X → ι → ℝ) (pool : α → X) (a : α) : ℝ :=
  ∑ k, ∑ i, w k i * poolZScore δ (fun b ↦ p k i (F (pool b))) a

/-- Unfolding lemma for `imapAggregateVec`. -/
lemma imapAggregateVec_def (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → (ι → ℝ) → ℝ) (F : X → ι → ℝ) (pool : α → X) (a : α) :
    imapAggregateVec δ w p F pool a =
      ∑ k, ∑ i, w k i * poolZScore δ (fun b ↦ p k i (F (pool b))) a := rfl

/-- Coordinatewise IMAP affine aggregator $\mathbf{A}(\mathbf{x}) = \sum_{k,i} w_{k,i} z_{k,i}$
over a finite evaluation pool `pool : α → X`, where stakeholder $k$'s preference function on
dimension $i$ acts on the $i$-th objective value $f_i(\mathbf{x})$. -/
noncomputable def imapAggregate (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X) (a : α) : ℝ :=
  ∑ k, ∑ i, w k i * poolZScore δ (fun b ↦ p k i (F (pool b) i)) a

/-- Unfolding lemma for `imapAggregate`. -/
lemma imapAggregate_def (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X) (a : α) :
    imapAggregate δ w p F pool a =
      ∑ k, ∑ i, w k i * poolZScore δ (fun b ↦ p k i (F (pool b) i)) a := rfl

/-- Bridge expressing coordinatewise `imapAggregate` as a special case of `imapAggregateVec`. -/
lemma imapAggregate_eq_imapAggregateVec (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X) (a : α) :
    imapAggregate δ w p F pool a =
      imapAggregateVec δ w (fun k i y ↦ p k i (y i)) F pool a := rfl

/-- Pool-wide sum of `imapAggregate` vanishes unconditionally for any weights and preference
functions. -/
theorem sum_imapAggregate (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X) :
    ∑ a : α, imapAggregate δ w p F pool a = 0 := by
  simp only [imapAggregate_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_poolZScore, mul_zero]

/-- Degenerate-pool gracefulness: when all pool candidates receive identical preference scores on
every `(k, i)` pair, `imapAggregate` evaluates identically to `0` for every candidate. -/
theorem imapAggregate_of_const_scores (δ : ℝ) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X)
    (htie : ∀ k i b₁ b₂, p k i (F (pool b₁) i) = p k i (F (pool b₂) i)) (a : α) :
    imapAggregate δ w p F pool a = 0 := by
  simp only [imapAggregate_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have hsd0 : sampleStdDev (fun b ↦ p k i (F (pool b) i)) = 0 :=
    (sampleStdDev_eq_zero_iff _).mpr (htie k i)
  rw [poolZScore_of_sampleStdDev_eq_zero δ hsd0 a, mul_zero]

/-- General vector-preference IMAP optimality over a finite evaluation pool `pool : α → X` for
preference functions `p : κ → ι → (ι → ℝ) → ℝ` acting on the full objective vector. -/
def IsImapOptimalVec (δ : ℝ) (Sf : Set X) (w : κ → ι → ℝ)
    (p : κ → ι → (ι → ℝ) → ℝ) (F : X → ι → ℝ) (pool : α → X) (aStar : α) : Prop :=
  pool aStar ∈ Sf ∧
    ∀ b : α, pool b ∈ Sf →
      imapAggregateVec δ w p F pool b ≤ imapAggregateVec δ w p F pool aStar

/-- Unfolding lemma for `IsImapOptimalVec`. -/
lemma isImapOptimalVec_def (δ : ℝ) (Sf : Set X) (w : κ → ι → ℝ)
    (p : κ → ι → (ι → ℝ) → ℝ) (F : X → ι → ℝ) (pool : α → X) (aStar : α) :
    IsImapOptimalVec δ Sf w p F pool aStar =
      (pool aStar ∈ Sf ∧ ∀ b : α, pool b ∈ Sf →
        imapAggregateVec δ w p F pool b ≤ imapAggregateVec δ w p F pool aStar) := rfl

/-- Pool-relative IMAP optimality: pool index `aStar : α` is IMAP-optimal among feasible pool
members (`pool a ∈ Sf`) if `pool aStar ∈ Sf` and `imapAggregate` at `aStar` is at least as large
as at every feasible pool member. -/
def IsImapOptimal (δ : ℝ) (Sf : Set X) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X) (aStar : α) : Prop :=
  pool aStar ∈ Sf ∧
    ∀ b : α, pool b ∈ Sf →
      imapAggregate δ w p F pool b ≤ imapAggregate δ w p F pool aStar

/-- Unfolding lemma for `IsImapOptimal`. -/
lemma isImapOptimal_def (δ : ℝ) (Sf : Set X) (w : κ → ι → ℝ)
    (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (pool : α → X) (aStar : α) :
    IsImapOptimal δ Sf w p F pool aStar =
      (pool aStar ∈ Sf ∧ ∀ b : α, pool b ∈ Sf →
        imapAggregate δ w p F pool b ≤ imapAggregate δ w p F pool aStar) := rfl

/-- Coordinatewise `IsImapOptimal` is the specialization of `IsImapOptimalVec` to coordinatewise
preference functions. -/
lemma isImapOptimal_iff_isImapOptimalVec {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ}
    {p : κ → ι → ℝ → ℝ} {F : X → ι → ℝ} {pool : α → X} {aStar : α} :
    IsImapOptimal δ Sf w p F pool aStar ↔
      IsImapOptimalVec δ Sf w (fun k i y ↦ p k i (y i)) F pool aStar := Iff.rfl

/-- Characterization of `IsImapOptimal` via `IsMaxOn` on `pool ⁻¹' Sf`. -/
lemma isImapOptimal_iff_isMaxOn {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ}
    {p : κ → ι → ℝ → ℝ} {F : X → ι → ℝ} {pool : α → X} {aStar : α} :
    IsImapOptimal δ Sf w p F pool aStar ↔
      aStar ∈ pool ⁻¹' Sf ∧ IsMaxOn (imapAggregate δ w p F pool) (pool ⁻¹' Sf) aStar :=
  Iff.rfl

end ImapAggregate

end ImapAggregator

/-! ### Bounded linear stakeholder preference functions and $[0, 100]$ score rescaling -/

section LinearPreferences

/-- Linearly decreasing preference function $p(v) = 100 \cdot \frac{u - v}{u - \ell}$ for a
stakeholder aligned with objective minimisation over bounds $[\ell, u]$. -/
noncomputable def linearDecPref (l u v : ℝ) : ℝ :=
  100 * ((u - v) / (u - l))

/-- Unfolding lemma for `linearDecPref`. -/
lemma linearDecPref_def (l u v : ℝ) :
    linearDecPref l u v = 100 * ((u - v) / (u - l)) := rfl

/-- Linearly increasing preference function $p(v) = 100 \cdot \frac{v - \ell}{u - \ell}$ for a
stakeholder opposing objective minimisation (preferring higher values) over $[\ell, u]$. -/
noncomputable def linearIncPref (l u v : ℝ) : ℝ :=
  100 * ((v - l) / (u - l))

/-- Unfolding lemma for `linearIncPref`. -/
lemma linearIncPref_def (l u v : ℝ) :
    linearIncPref l u v = 100 * ((v - l) / (u - l)) := rfl

/-- At the lower bound $v = \ell < u$, `linearDecPref l u l = 100`. -/
@[simp]
lemma linearDecPref_left {l u : ℝ} (hlu : l < u) : linearDecPref l u l = 100 := by
  have hne : u - l ≠ 0 := sub_ne_zero.mpr hlu.ne'
  simp [linearDecPref_def, div_self hne]

/-- At the upper bound $v = u$, `linearDecPref l u u = 0`. -/
@[simp]
lemma linearDecPref_right (l u : ℝ) : linearDecPref l u u = 0 := by
  simp [linearDecPref_def]

/-- At the lower bound $v = \ell$, `linearIncPref l u l = 0`. -/
@[simp]
lemma linearIncPref_left (l u : ℝ) : linearIncPref l u l = 0 := by
  simp [linearIncPref_def]

/-- At the upper bound $v = u > \ell$, `linearIncPref l u u = 100`. -/
@[simp]
lemma linearIncPref_right {l u : ℝ} (hlu : l < u) : linearIncPref l u u = 100 := by
  have hne : u - l ≠ 0 := sub_ne_zero.mpr hlu.ne'
  simp [linearIncPref_def, div_self hne]

/-- Opposing linear preference functions sum identically to `100` across the entire real line
whenever $\ell < u$. -/
theorem linearDecPref_add_linearIncPref {l u : ℝ} (hlu : l < u) (v : ℝ) :
    linearDecPref l u v + linearIncPref l u v = 100 := by
  have hne : u - l ≠ 0 := sub_ne_zero.mpr hlu.ne'
  rw [linearDecPref_def, linearIncPref_def, ← mul_add, ← add_div]
  have hnum : u - v + (v - l) = u - l := by ring
  rw [hnum, div_self hne, mul_one]

/-- Rewriting `linearIncPref` as `100 - linearDecPref` when $\ell < u$. -/
lemma linearIncPref_eq_sub_linearDecPref {l u : ℝ} (hlu : l < u) (v : ℝ) :
    linearIncPref l u v = 100 - linearDecPref l u v := by
  linarith [linearDecPref_add_linearIncPref hlu v]

/-- For $\ell < u$, `linearDecPref l u` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_linearDecPref {l u : ℝ} (hlu : l < u) :
    StrictAnti (linearDecPref l u) := by
  intro x y hxy
  have hpos : 0 < u - l := sub_pos.mpr hlu
  rw [linearDecPref_def, linearDecPref_def]
  have hdiv : (u - y) / (u - l) < (u - x) / (u - l) :=
    div_lt_div_of_pos_right (by linarith) hpos
  linarith

/-- For $\ell < u$, `linearDecPref l u` is antitone (non-increasing) on $\mathbb{R}$. -/
theorem antitone_linearDecPref {l u : ℝ} (hlu : l < u) :
    Antitone (linearDecPref l u) := (strictAnti_linearDecPref hlu).antitone

/-- For $\ell < u$, `linearIncPref l u` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_linearIncPref {l u : ℝ} (hlu : l < u) :
    StrictMono (linearIncPref l u) := by
  intro x y hxy
  have hpos : 0 < u - l := sub_pos.mpr hlu
  rw [linearIncPref_def, linearIncPref_def]
  have hdiv : (x - l) / (u - l) < (y - l) / (u - l) :=
    div_lt_div_of_pos_right (by linarith) hpos
  linarith

/-- For $\ell < u$ and $v \in [\ell, u]$, both `linearDecPref l u v` and `linearIncPref l u v`
lie in $[0, 100]$. -/
theorem linearPref_mem_Icc {l u v : ℝ} (hlu : l < u) (hv : v ∈ Set.Icc l u) :
    linearDecPref l u v ∈ Set.Icc 0 100 ∧ linearIncPref l u v ∈ Set.Icc 0 100 := by
  rcases hv with ⟨hlv, hvu⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [linearDecPref_right] using antitone_linearDecPref hlu hvu
  · simpa [linearDecPref_left hlu] using antitone_linearDecPref hlu hlv
  · simpa [linearIncPref_left] using (strictMono_linearIncPref hlu).monotone hlv
  · simpa [linearIncPref_right hlu] using (strictMono_linearIncPref hlu).monotone hvu

/-- Exact opposing-stakeholder $z$-score antisymmetry: for $\ell < u$, reversing a linear
preference function from `linearDecPref` to `linearIncPref` negates `poolZScore` on every finite
evaluation pool and for every regularisation floor $\delta$. -/
theorem poolZScore_linearIncPref_eq_neg {α : Type*} [Fintype α] {l u : ℝ} (hlu : l < u)
    (δ : ℝ) (v : α → ℝ) (a : α) :
    poolZScore δ (fun b ↦ linearIncPref l u (v b)) a =
      -poolZScore δ (fun b ↦ linearDecPref l u (v b)) a := by
  have hfun :
      (fun b ↦ linearIncPref l u (v b)) =
        fun b ↦ (-linearDecPref l u (v b)) + 100 := by
    ext b
    rw [linearIncPref_eq_sub_linearDecPref hlu]
    ring
  rw [hfun, poolZScore_add_const]
  exact poolZScore_neg δ (fun b ↦ linearDecPref l u (v b)) a

end LinearPreferences

/-! ### Pool-relative $[0, 100]$ score rescaling ($Z^*$ and generation-local threshold scale) -/

section RescaleTo100

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Pool-relative min-max rescaling of a real score vector `s : α → ℝ` onto $[0, 100]$, assigning
`100` to every pool maximizer (including when all candidates tie at a common value). -/
noncomputable def rescaleTo100 (s : α → ℝ) (a : α) : ℝ :=
  let sMin := Finset.univ.inf' Finset.univ_nonempty s
  let sMax := Finset.univ.sup' Finset.univ_nonempty s
  if sMax = sMin then 100 else 100 * ((s a - sMin) / (sMax - sMin))

/-- Unfolding lemma for `rescaleTo100`. -/
lemma rescaleTo100_def (s : α → ℝ) (a : α) :
    rescaleTo100 s a =
      (let sMin := Finset.univ.inf' Finset.univ_nonempty s
       let sMax := Finset.univ.sup' Finset.univ_nonempty s
       if sMax = sMin then 100 else 100 * ((s a - sMin) / (sMax - sMin))) := rfl

/-- Every `rescaleTo100 s a` score lies in the closed interval $[0, 100]$. -/
theorem rescaleTo100_mem_Icc (s : α → ℝ) (a : α) :
    rescaleTo100 s a ∈ Set.Icc 0 100 := by
  rw [rescaleTo100_def]
  dsimp only
  set sMin := Finset.univ.inf' Finset.univ_nonempty s
  set sMax := Finset.univ.sup' Finset.univ_nonempty s
  have hmin : sMin ≤ s a := Finset.inf'_le s (Finset.mem_univ a)
  have hmax : s a ≤ sMax := Finset.le_sup' s (Finset.mem_univ a)
  split_ifs with heq
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos : 0 < sMax - sMin := sub_pos.mpr (lt_of_le_of_ne (hmin.trans hmax) (Ne.symm heq))
    refine ⟨mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hmin) hpos.le), ?_⟩
    have hle1 : (s a - sMin) / (sMax - sMin) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith)
    linarith

/-- Any candidate achieving the maximum score across the pool receives `rescaleTo100 s a = 100`. -/
theorem rescaleTo100_eq_100_of_isMax {s : α → ℝ} {a : α} (hmax : ∀ b, s b ≤ s a) :
    rescaleTo100 s a = 100 := by
  rw [rescaleTo100_def]
  dsimp only
  set sMin := Finset.univ.inf' Finset.univ_nonempty s
  set sMax := Finset.univ.sup' Finset.univ_nonempty s
  have haMax : sMax = s a :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty s fun b _ ↦ hmax b)
      (Finset.le_sup' s (Finset.mem_univ a))
  split_ifs with heq
  · rfl
  · have hne : sMax - sMin ≠ 0 := sub_ne_zero.mpr heq
    rw [← haMax, div_self hne, mul_one]

/-- Strict ranking preservation of `rescaleTo100`: whenever $s_a < s_b$,
`rescaleTo100 s a < rescaleTo100 s b`. -/
theorem rescaleTo100_strictMono_of_lt {s : α → ℝ} {a b : α} (hab : s a < s b) :
    rescaleTo100 s a < rescaleTo100 s b := by
  rw [rescaleTo100_def, rescaleTo100_def]
  dsimp only
  set sMin := Finset.univ.inf' Finset.univ_nonempty s
  set sMax := Finset.univ.sup' Finset.univ_nonempty s
  have hmin : sMin ≤ s a := Finset.inf'_le s (Finset.mem_univ a)
  have hmax : s b ≤ sMax := Finset.le_sup' s (Finset.mem_univ b)
  have hlt : sMin < sMax := lt_of_le_of_lt hmin (lt_of_lt_of_le hab hmax)
  simp only [hlt.ne', ↓reduceIte]
  have hpos : 0 < sMax - sMin := sub_pos.mpr hlt
  have hdiv : (s a - sMin) / (sMax - sMin) < (s b - sMin) / (sMax - sMin) :=
    div_lt_div_of_pos_right (by linarith) hpos
  linarith

/-- Weak ranking preservation of `rescaleTo100`: whenever $s_a \le s_b$,
`rescaleTo100 s a ≤ rescaleTo100 s b`. -/
theorem rescaleTo100_mono_of_le {s : α → ℝ} {a b : α} (hab : s a ≤ s b) :
    rescaleTo100 s a ≤ rescaleTo100 s b := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · rw [rescaleTo100_def, rescaleTo100_def, heq]
  · exact (rescaleTo100_strictMono_of_lt hlt).le

/-- On a non-tied pool (`s a < s c` for some `c`), any candidate achieving the minimum score
receives `rescaleTo100 s a = 0`. -/
theorem rescaleTo100_eq_zero_of_isMin_of_lt {s : α → ℝ} {a c : α}
    (hmin : ∀ b, s a ≤ s b) (hlt : s a < s c) :
    rescaleTo100 s a = 0 := by
  rw [rescaleTo100_def]
  dsimp only
  set sMin := Finset.univ.inf' Finset.univ_nonempty s
  set sMax := Finset.univ.sup' Finset.univ_nonempty s
  have haMin : sMin = s a :=
    le_antisymm (Finset.inf'_le s (Finset.mem_univ a))
      (Finset.le_inf' Finset.univ_nonempty s fun b _ ↦ hmin b)
  have hcMax : s c ≤ sMax := Finset.le_sup' s (Finset.mem_univ c)
  have hne : sMax ≠ s a := (lt_of_lt_of_le hlt hcMax).ne'
  simp [haMin, hne]

end RescaleTo100

end Papers.arxiv_2607_17304
