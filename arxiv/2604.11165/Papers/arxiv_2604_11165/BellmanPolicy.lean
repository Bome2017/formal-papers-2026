module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye
   Zheng, Lu Tian, Tianxi Cai, "Cost-optimal Sequential Testing via Doubly Robust Q-learning",
   arXiv:2604.11165 (v1), https://arxiv.org/abs/2604.11165. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11165.Setup
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Optimal Sequential Testing Policy, Contrast Functions, and Bellman Optimality

Formalizes the stage-wise value functions $Q_j^{\mathbf{d}}, Q_0^{\mathbf{d}}$, stage-wise contrast
functions $\Delta^*_{j^c \mid j}, \Delta^*_{j \mid 0}$, optimal continuation values
$Q_j^*, \widetilde{Q}_j^*$, optimal decision rules $\mathbf{d}^* = (d_0^*, d_1^*, d_2^*)$,
expected policy value $\mathcal{V}(\mathbf{d})$, and expected regret $\mathfrak{R}(\mathbf{d})$
from Section 2.2, Section 3, and Remark 4 of Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng,
Lu Tian, and Tianxi Cai, *Cost-optimal Sequential Testing via Doubly Robust Q-learning*,
`arXiv:2604.11165v1`.

## Main declarations

- `Papers.«arxiv-2604.11165».AdmissiblePolicy`: measurable sequential testing policies
  $\mathbf{d} = (d_0, d_1, d_2)$ respecting admissible actions $\mathcal{A}(s)$.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.contrastStarStage2` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.contrastStarStage1`: true stage-wise
  contrast functions $\Delta^*_{j^c \mid j}$ and $\Delta^*_{j \mid 0}$.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.optRuleStage2`,
  `Papers.«arxiv-2604.11165».SequentialTestingModel.optRuleStage0`, and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.optPolicy`: optimal Bellman rules
  $\mathbf{d}^*$.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.valueStage2_sub_optValue_ae_eq` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.valueStage0_optPolicy_le`: exact excess-loss
  decomposition and global Bellman optimality of $\mathbf{d}^*$.

## Source correspondence

- Section 2.2 (Bellman value functions, contrasts $\Delta^*_{j^c \mid j}, \Delta^*_{j \mid 0}$,
  optimal rules $d_j^*, d_0^*$, continuation value $Q_j^*$): `AdmissiblePolicy`,
  `valueStage2`, `valueStage0`, `contrastStarStage2`, `contrastStarStage1`, `optRuleStage2`,
  `optRuleStage0`, `optValueStage2`.
- Equation (8) (`eq:oracle_upq`): `oracleContinuation`, `condExp_oracleContinuation_ae_eq`.
- Section 3.2 (`subsec:policy_performance`) and Remark 4: `policyValue`, `expectedRegret`,
  `expectedRegret_nonneg`.
-/

namespace Papers.arxiv_2604_11165

open Filter MeasureTheory ProbabilityTheory

@[expose] public section

/-- Indicator function $\mathbb{I}(P) \in \{0, 1\} \subset \mathbb{R}$ of a decidable
proposition. -/
def indReal (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

@[simp] theorem indReal_pos (p : Prop) [Decidable p] (hp : p) : indReal p = 1 := by
  simp only [indReal, hp, ↓reduceIte]

@[simp] theorem indReal_neg (p : Prop) [Decidable p] (hp : ¬ p) : indReal p = 0 := by
  simp only [indReal, hp, ↓reduceIte]

theorem indReal_nonneg (p : Prop) [Decidable p] : 0 ≤ indReal p := by
  by_cases hp : p <;> simp [hp]

theorem indReal_le_one (p : Prop) [Decidable p] : indReal p ≤ 1 := by
  by_cases hp : p <;> simp [hp]

theorem indReal_eq_setIndicator {α : Type*} (s : Set α) [DecidablePred (· ∈ s)] (x : α) :
    indReal (x ∈ s) = s.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- Second-stage decision rule induced by thresholding a contrast function $\Delta$ at $0$:
$d_j(\mathbf{x}_j) = j^c \cdot \mathbb{I}(\Delta(\mathbf{x}_j) < 0)$ (Eq. 5). -/
noncomputable def thresholdRuleStage2 {Ω : Type*} (j : TestId) (Δ : Ω → ℝ) (ω : Ω) : Action := by
  classical
  exact if Δ ω < 0 then .acquire j.other else .stop

theorem thresholdRuleStage2_def {Ω : Type*} (j : TestId) (Δ : Ω → ℝ) :
    thresholdRuleStage2 j Δ = fun ω ↦ by
      classical
      exact if Δ ω < 0 then .acquire j.other else .stop := rfl

theorem thresholdRuleStage2_eq_acquire_iff {Ω : Type*} (j : TestId) (Δ : Ω → ℝ) (ω : Ω) :
    thresholdRuleStage2 j Δ ω = .acquire j.other ↔ Δ ω < 0 := by
  classical
  simp only [thresholdRuleStage2]
  split_ifs with h <;> simp [h]

theorem thresholdRuleStage2_eq_stop_iff {Ω : Type*} (j : TestId) (Δ : Ω → ℝ) (ω : Ω) :
    thresholdRuleStage2 j Δ ω = .stop ↔ 0 ≤ Δ ω := by
  classical
  simp only [thresholdRuleStage2]
  split_ifs with h <;> simp [h, not_lt.mp]

theorem thresholdRuleStage2_admissible {Ω : Type*} (j : TestId) (Δ : Ω → ℝ) (ω : Ω) :
    thresholdRuleStage2 j Δ ω = .stop ∨ thresholdRuleStage2 j Δ ω = .acquire j.other := by
  by_cases h : Δ ω < 0
  · right; exact (thresholdRuleStage2_eq_acquire_iff j Δ ω).mpr h
  · left; exact (thresholdRuleStage2_eq_stop_iff j Δ ω).mpr (not_lt.mp h)

/-- First-stage decision rule induced by pairwise comparison of contrasts $(\Delta_1, \Delta_2)$
with $0$ (Eq. 7): selects action $1$ when $\Delta_1 < 0 \wedge \Delta_1 \le \Delta_2$, action $2$
when $\Delta_2 < 0 \wedge \Delta_2 < \Delta_1$, and `stop` ($0$) when $0 \le \Delta_1 \wedge
\Delta_2$. -/
noncomputable def thresholdRuleStage0 {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) (ω : Ω) : Action := by
  classical
  exact if Δ₁ ω < 0 ∧ Δ₁ ω ≤ Δ₂ ω then .acquire .test1
    else if Δ₂ ω < 0 ∧ Δ₂ ω < Δ₁ ω then .acquire .test2
    else .stop

theorem thresholdRuleStage0_def {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) :
    thresholdRuleStage0 Δ₁ Δ₂ = fun ω ↦ by
      classical
      exact if Δ₁ ω < 0 ∧ Δ₁ ω ≤ Δ₂ ω then .acquire .test1
        else if Δ₂ ω < 0 ∧ Δ₂ ω < Δ₁ ω then .acquire .test2
        else .stop := rfl

theorem thresholdRuleStage0_eq_test1_of_lt {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) (ω : Ω)
    (h1 : Δ₁ ω < Δ₂ ω) (h0 : Δ₁ ω < 0) :
    thresholdRuleStage0 Δ₁ Δ₂ ω = .acquire .test1 := by
  classical
  simp [thresholdRuleStage0, h0, h1.le]

theorem thresholdRuleStage0_eq_test2_of_lt {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) (ω : Ω)
    (h2 : Δ₂ ω < Δ₁ ω) (h0 : Δ₂ ω < 0) :
    thresholdRuleStage0 Δ₁ Δ₂ ω = .acquire .test2 := by
  classical
  have hnot1 : ¬ (Δ₁ ω < 0 ∧ Δ₁ ω ≤ Δ₂ ω) := fun h ↦ not_le.mpr h2 h.2
  simp [thresholdRuleStage0, hnot1, h0, h2]

theorem thresholdRuleStage0_eq_stop_of_pos {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) (ω : Ω)
    (h1 : 0 < Δ₁ ω) (h2 : 0 < Δ₂ ω) :
    thresholdRuleStage0 Δ₁ Δ₂ ω = .stop := by
  classical
  have hnot1 : ¬ (Δ₁ ω < 0 ∧ Δ₁ ω ≤ Δ₂ ω) := fun h ↦ not_lt.mpr h1.le h.1
  have hnot2 : ¬ (Δ₂ ω < 0 ∧ Δ₂ ω < Δ₁ ω) := fun h ↦ not_lt.mpr h2.le h.1
  simp [thresholdRuleStage0, hnot1, hnot2]

/-- Action contrast value $v(a; \Delta_1, \Delta_2)$ at stage $0$ taking values $0$ at `stop`,
$\Delta_1$ at `acquire test1`, and $\Delta_2$ at `acquire test2`. -/
def stage0ActionValue (Δ₁ Δ₂ : ℝ) : Action → ℝ
  | .stop => 0
  | .acquire .test1 => Δ₁
  | .acquire .test2 => Δ₂

@[simp] theorem stage0ActionValue_stop (Δ₁ Δ₂ : ℝ) :
    stage0ActionValue Δ₁ Δ₂ .stop = 0 := rfl

@[simp] theorem stage0ActionValue_test1 (Δ₁ Δ₂ : ℝ) :
    stage0ActionValue Δ₁ Δ₂ (.acquire .test1) = Δ₁ := rfl

@[simp] theorem stage0ActionValue_test2 (Δ₁ Δ₂ : ℝ) :
    stage0ActionValue Δ₁ Δ₂ (.acquire .test2) = Δ₂ := rfl

/-- The stage-0 threshold rule attains the exact pointwise minimum `min 0 (min Δ₁ Δ₂)`. -/
theorem stage0ActionValue_thresholdRuleStage0 {Ω : Type*} (Δ₁ Δ₂ : Ω → ℝ) (ω : Ω) :
    stage0ActionValue (Δ₁ ω) (Δ₂ ω) (thresholdRuleStage0 Δ₁ Δ₂ ω) =
      min 0 (min (Δ₁ ω) (Δ₂ ω)) := by
  classical
  simp only [thresholdRuleStage0]
  split_ifs with h1 h2
  · rw [stage0ActionValue_test1, min_eq_left h1.2, min_eq_right h1.1.le]
  · rw [stage0ActionValue_test2, min_eq_right h2.2.le, min_eq_right h2.1.le]
  · have h01 : 0 ≤ Δ₁ ω := by
      by_contra hlt
      push Not at hlt
      by_cases hle : Δ₁ ω ≤ Δ₂ ω
      · exact h1 ⟨hlt, hle⟩
      · push Not at hle
        exact h2 ⟨hle.trans hlt, hle⟩
    have h02 : 0 ≤ Δ₂ ω := by
      by_contra hlt
      push Not at hlt
      exact h2 ⟨hlt, hlt.trans_le h01⟩
    rw [stage0ActionValue_stop, min_eq_left (le_min h01 h02)]

/-- Every action $a \in \{0, 1, 2\}$ has stage-0 contrast value at least `min 0 (min Δ₁ Δ₂)`. -/
theorem min_le_stage0ActionValue (Δ₁ Δ₂ : ℝ) (a : Action) :
    min 0 (min Δ₁ Δ₂) ≤ stage0ActionValue Δ₁ Δ₂ a := by
  cases a with
  | stop => exact min_le_left _ _
  | acquire j =>
    cases j
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- **Optimality gap bound for three-way thresholding**: for any estimated contrasts
$(\widehat{\Delta}_1, \widehat{\Delta}_2)$ and true contrasts $(\Delta_1^*, \Delta_2^*)$, the
excess true contrast value incurred by $\widehat{d}_0$ over $d_0^*$ is bounded by
$2(|\widehat{\Delta}_1 - \Delta_1^*| + |\widehat{\Delta}_2 - \Delta_2^*|)$. -/
theorem stage0_decision_regret_le {Ω : Type*} (Δhat₁ Δhat₂ Δstar₁ Δstar₂ : Ω → ℝ) (ω : Ω) :
    stage0ActionValue (Δstar₁ ω) (Δstar₂ ω) (thresholdRuleStage0 Δhat₁ Δhat₂ ω) -
      min 0 (min (Δstar₁ ω) (Δstar₂ ω)) ≤
    2 * (|Δhat₁ ω - Δstar₁ ω| + |Δhat₂ ω - Δstar₂ ω|) := by
  set ahat := thresholdRuleStage0 Δhat₁ Δhat₂ ω
  set astar := thresholdRuleStage0 Δstar₁ Δstar₂ ω
  have hstar : stage0ActionValue (Δstar₁ ω) (Δstar₂ ω) astar =
      min 0 (min (Δstar₁ ω) (Δstar₂ ω)) :=
    stage0ActionValue_thresholdRuleStage0 Δstar₁ Δstar₂ ω
  have hhat : stage0ActionValue (Δhat₁ ω) (Δhat₂ ω) ahat =
      min 0 (min (Δhat₁ ω) (Δhat₂ ω)) :=
    stage0ActionValue_thresholdRuleStage0 Δhat₁ Δhat₂ ω
  have hmin : stage0ActionValue (Δhat₁ ω) (Δhat₂ ω) ahat ≤
      stage0ActionValue (Δhat₁ ω) (Δhat₂ ω) astar := by
    rw [hhat]; exact min_le_stage0ActionValue _ _ astar
  have hdiff (a : Action) :
      |stage0ActionValue (Δhat₁ ω) (Δhat₂ ω) a - stage0ActionValue (Δstar₁ ω) (Δstar₂ ω) a| ≤
        |Δhat₁ ω - Δstar₁ ω| + |Δhat₂ ω - Δstar₂ ω| := by
    cases a with
    | stop =>
      simp only [stage0ActionValue_stop, sub_self, abs_zero]
      positivity
    | acquire j =>
      cases j
      · simp only [stage0ActionValue_test1]
        linarith [abs_nonneg (Δhat₂ ω - Δstar₂ ω)]
      · simp only [stage0ActionValue_test2]
        linarith [abs_nonneg (Δhat₁ ω - Δstar₁ ω)]
  have h1 := (abs_le.mp (hdiff ahat)).1
  have h2 := (abs_le.mp (hdiff astar)).2
  linarith

/-- An admissible sequential testing policy $\mathbf{d} = (d_0, d_1, d_2)$ adapted to the observed
feature filtrations $\sigma(\mathbf{X}_0), \sigma(\mathbf{X}_1), \sigma(\mathbf{X}_2)$ and
selecting actions from $\mathcal{A}(s) = \{0\} \cup (\{1, 2\} \setminus \{s\})$. -/
structure AdmissiblePolicy {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
    [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂) where
  /-- First-stage decision rule $d_0(\mathbf{X}_0) \in \{0, 1, 2\}$. -/
  d₀ : Ω → Action
  /-- Second-stage decision rule $d_1(\mathbf{X}_1) \in \{0, 2\}$ after acquiring test $1$. -/
  d₁ : Ω → Action
  /-- Second-stage decision rule $d_2(\mathbf{X}_2) \in \{0, 1\}$ after acquiring test $2$. -/
  d₂ : Ω → Action
  /-- $\sigma(\mathbf{X}_0)$-measurability of $d_0$. -/
  measurable_d₀ : Measurable[M.sigma0] d₀
  /-- $\sigma(\mathbf{X}_1)$-measurability of $d_1$. -/
  measurable_d₁ : Measurable[M.sigma1] d₁
  /-- $\sigma(\mathbf{X}_2)$-measurability of $d_2$. -/
  measurable_d₂ : Measurable[M.sigma2] d₂
  /-- Admissibility $d_1(\mathbf{X}_1) \in \{0, 2\}$. -/
  admissible_d₁ : ∀ ω, d₁ ω = .stop ∨ d₁ ω = .acquire .test2
  /-- Admissibility $d_2(\mathbf{X}_2) \in \{0, 1\}$. -/
  admissible_d₂ : ∀ ω, d₂ ω = .stop ∨ d₂ ω = .acquire .test1

namespace AdmissiblePolicy

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] {M : SequentialTestingModel Ω E₀ E₁ E₂}
  (d : AdmissiblePolicy M)

/-- Second-stage decision rule $d_j$ at intermediate state $j \in \{1, 2\}$. -/
def stage2 : TestId → Ω → Action
  | .test1 => d.d₁
  | .test2 => d.d₂

@[simp] theorem stage2_test1 : d.stage2 .test1 = d.d₁ := rfl

@[simp] theorem stage2_test2 : d.stage2 .test2 = d.d₂ := rfl

theorem measurable_stage2 (j : TestId) : Measurable[M.sigmaStage j] (d.stage2 j) := by
  cases j
  · exact d.measurable_d₁
  · exact d.measurable_d₂

theorem admissible_stage2 (j : TestId) (ω : Ω) :
    d.stage2 j ω = .stop ∨ d.stage2 j ω = .acquire j.other := by
  cases j
  · exact d.admissible_d₁ ω
  · exact d.admissible_d₂ ω

theorem stage2_ne_stop_iff (j : TestId) (ω : Ω) :
    d.stage2 j ω ≠ .stop ↔ d.stage2 j ω = .acquire j.other := by
  rcases d.admissible_stage2 j ω with h | h <;> simp [h]

end AdmissiblePolicy

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- Second-stage contrast label $T_{j^c \mid j} = \mathcal{E}_{12} - \mathcal{E}_j$ for
$j \in \{1, 2\}$. -/
def contrastLabelStage2 (j : TestId) (ω : Ω) : ℝ :=
  M.err12 ω - M.errStage j ω

theorem contrastLabelStage2_def (j : TestId) :
    M.contrastLabelStage2 j = fun ω ↦ M.err12 ω - M.errStage j ω := rfl

@[simp] theorem contrastLabelStage2_apply (j : TestId) (ω : Ω) :
    M.contrastLabelStage2 j ω = M.err12 ω - M.errStage j ω := rfl

theorem measurable_contrastLabelStage2 (j : TestId) :
    Measurable (M.contrastLabelStage2 j) :=
  M.measurable_err12.sub (M.measurable_errStage j)

theorem memLp_contrastLabelStage2 (j : TestId) :
    MemLp (M.contrastLabelStage2 j) 2 M.prob :=
  M.memLp_err12.sub (M.memLp_errStage j)

theorem integrable_contrastLabelStage2 (j : TestId) :
    Integrable (M.contrastLabelStage2 j) M.prob :=
  (M.memLp_contrastLabelStage2 j).integrable (by norm_num)

/-- True second-stage contrast function $\Delta^*_{j^c \mid j}(\mathbf{X}_j) =
\mathbb{E}[T_{j^c \mid j} \mid \mathbf{X}_j]$. -/
noncomputable def contrastStarStage2 (j : TestId) : Ω → ℝ :=
  M.prob[M.contrastLabelStage2 j | M.sigmaStage j]

theorem contrastStarStage2_def (j : TestId) :
    M.contrastStarStage2 j = M.prob[M.contrastLabelStage2 j | M.sigmaStage j] := rfl

theorem stronglyMeasurable_contrastStarStage2 (j : TestId) :
    StronglyMeasurable[M.sigmaStage j] (M.contrastStarStage2 j) :=
  stronglyMeasurable_condExp

theorem measurable_contrastStarStage2 (j : TestId) :
    Measurable[M.sigmaStage j] (M.contrastStarStage2 j) :=
  (M.stronglyMeasurable_contrastStarStage2 j).measurable

/-- Optimal second-stage decision rule $d_j^*(\mathbf{X}_j) =
j^c \cdot \mathbb{I}(\Delta^*_{j^c \mid j}(\mathbf{X}_j) < 0)$ (Eq. 3). -/
noncomputable def optRuleStage2 (j : TestId) : Ω → Action :=
  thresholdRuleStage2 j (M.contrastStarStage2 j)

theorem optRuleStage2_def (j : TestId) :
    M.optRuleStage2 j = thresholdRuleStage2 j (M.contrastStarStage2 j) := rfl

theorem measurable_optRuleStage2 (j : TestId) :
    Measurable[M.sigmaStage j] (M.optRuleStage2 j) := by
  classical
  have hmeas : Measurable[M.sigmaStage j] (M.contrastStarStage2 j) :=
    M.measurable_contrastStarStage2 j
  have hset : MeasurableSet[M.sigmaStage j] {ω | M.contrastStarStage2 j ω < 0} :=
    hmeas measurableSet_Iio
  exact Measurable.ite (hp := hset) measurable_const measurable_const

/-- Optimal second-stage continuation value $Q_j^*(\mathbf{X}_j) =
\mathbb{E}[\mathcal{E}_j \mid \mathbf{X}_j] + (0 \wedge \Delta^*_{j^c \mid j}(\mathbf{X}_j))$
(Eq. 4). -/
noncomputable def optValueStage2 (j : TestId) (ω : Ω) : ℝ :=
  M.prob[M.errStage j | M.sigmaStage j] ω + min 0 (M.contrastStarStage2 j ω)

theorem optValueStage2_def (j : TestId) :
    M.optValueStage2 j =
      fun ω ↦ M.prob[M.errStage j | M.sigmaStage j] ω + min 0 (M.contrastStarStage2 j ω) := rfl

@[simp] theorem optValueStage2_apply (j : TestId) (ω : Ω) :
    M.optValueStage2 j ω =
      M.prob[M.errStage j | M.sigmaStage j] ω + min 0 (M.contrastStarStage2 j ω) := rfl

theorem stronglyMeasurable_optValueStage2 (j : TestId) :
    StronglyMeasurable[M.sigmaStage j] (M.optValueStage2 j) := by
  rw [optValueStage2_def]
  exact (stronglyMeasurable_condExp (m := M.sigmaStage j) (m₀ := ‹MeasurableSpace Ω›)).add
    (measurable_const.min (M.measurable_contrastStarStage2 j)).stronglyMeasurable

/-- Oracle continuation value $\widetilde{Q}_j^* = \mathcal{E}_j +
(0 \wedge \Delta^*_{j^c \mid j}(\mathbf{X}_j))$ (Eq. 8). -/
noncomputable def oracleContinuation (j : TestId) (ω : Ω) : ℝ :=
  M.errStage j ω + min 0 (M.contrastStarStage2 j ω)

theorem oracleContinuation_def (j : TestId) :
    M.oracleContinuation j = fun ω ↦ M.errStage j ω + min 0 (M.contrastStarStage2 j ω) := rfl

@[simp] theorem oracleContinuation_apply (j : TestId) (ω : Ω) :
    M.oracleContinuation j ω = M.errStage j ω + min 0 (M.contrastStarStage2 j ω) := rfl

theorem measurable_oracleContinuation (j : TestId) :
    Measurable (M.oracleContinuation j) :=
  (M.measurable_errStage j).add
    (measurable_const.min ((M.measurable_contrastStarStage2 j).mono (M.sigmaStage_le j) le_rfl))

theorem integrable_oracleContinuation (j : TestId) :
    Integrable (M.oracleContinuation j) M.prob := by
  refine (M.integrable_errStage j).add ?_
  have hcs : Integrable (M.contrastStarStage2 j) M.prob := integrable_condExp
  exact (integrable_const (0 : ℝ)).inf hcs

/-- Identity $\mathbb{E}[\widetilde{Q}_j^* \mid \mathbf{X}_j] = Q_j^*(\mathbf{X}_j)$ almost
surely (Section 3, line 578). -/
theorem condExp_oracleContinuation_ae_eq (j : TestId) :
    M.prob[M.oracleContinuation j | M.sigmaStage j] =ᵐ[M.prob] M.optValueStage2 j := by
  have hmin_sm : StronglyMeasurable[M.sigmaStage j] (fun ω ↦ min 0 (M.contrastStarStage2 j ω)) :=
    (measurable_const.min (M.measurable_contrastStarStage2 j)).stronglyMeasurable
  have hmin_int : Integrable (fun ω ↦ min 0 (M.contrastStarStage2 j ω)) M.prob :=
    (integrable_const (0 : ℝ)).inf integrable_condExp
  rw [oracleContinuation_def]
  refine (condExp_add (M.integrable_errStage j) hmin_int (M.sigmaStage j)).trans ?_
  refine Filter.EventuallyEq.add Filter.EventuallyEq.rfl ?_
  exact Filter.EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable (M.sigmaStage_le j) hmin_sm hmin_int)

/-- First-stage contrast label $T_{j \mid 0} = Q_j^*(\mathbf{X}_j) - \mathcal{E}_0$ for
$j \in \{1, 2\}$. -/
noncomputable def contrastLabelStage1 (j : TestId) (ω : Ω) : ℝ :=
  M.optValueStage2 j ω - M.err0 ω

theorem contrastLabelStage1_def (j : TestId) :
    M.contrastLabelStage1 j = fun ω ↦ M.optValueStage2 j ω - M.err0 ω := rfl

@[simp] theorem contrastLabelStage1_apply (j : TestId) (ω : Ω) :
    M.contrastLabelStage1 j ω = M.optValueStage2 j ω - M.err0 ω := rfl

theorem measurable_contrastLabelStage1 (j : TestId) :
    Measurable (M.contrastLabelStage1 j) :=
  ((M.stronglyMeasurable_optValueStage2 j).measurable.mono (M.sigmaStage_le j) le_rfl).sub
    M.measurable_err0

theorem integrable_contrastLabelStage1 (j : TestId) :
    Integrable (M.contrastLabelStage1 j) M.prob := by
  have hq : Integrable (M.optValueStage2 j) M.prob :=
    integrable_condExp.add ((integrable_const (0 : ℝ)).inf integrable_condExp)
  exact hq.sub M.integrable_err0

/-- True first-stage contrast function $\Delta^*_{j \mid 0}(\mathbf{X}_0) =
\mathbb{E}[T_{j \mid 0} \mid \mathbf{X}_0]$ (Eq. 6). -/
noncomputable def contrastStarStage1 (j : TestId) : Ω → ℝ :=
  M.prob[M.contrastLabelStage1 j | M.sigma0]

theorem contrastStarStage1_def (j : TestId) :
    M.contrastStarStage1 j = M.prob[M.contrastLabelStage1 j | M.sigma0] := rfl

theorem stronglyMeasurable_contrastStarStage1 (j : TestId) :
    StronglyMeasurable[M.sigma0] (M.contrastStarStage1 j) :=
  stronglyMeasurable_condExp

theorem measurable_contrastStarStage1 (j : TestId) :
    Measurable[M.sigma0] (M.contrastStarStage1 j) :=
  (M.stronglyMeasurable_contrastStarStage1 j).measurable

/-- Tower representation $\Delta^*_{j \mid 0}(\mathbf{X}_0) =
\mathbb{E}[\widetilde{Q}_j^* - \mathcal{E}_0 \mid \mathbf{X}_0]$ almost surely (line 578). -/
theorem contrastStarStage1_ae_eq_oracle (j : TestId) :
    M.contrastStarStage1 j =ᵐ[M.prob]
      M.prob[fun ω ↦ M.oracleContinuation j ω - M.err0 ω | M.sigma0] := by
  rw [contrastStarStage1_def, contrastLabelStage1_def]
  have hq_int : Integrable (M.optValueStage2 j) M.prob :=
    integrable_condExp.add ((integrable_const (0 : ℝ)).inf integrable_condExp)
  refine (condExp_sub hq_int M.integrable_err0 M.sigma0).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (condExp_sub (M.integrable_oracleContinuation j) M.integrable_err0 M.sigma0).symm
  refine Filter.EventuallyEq.sub ?_ Filter.EventuallyEq.rfl
  have htower := condExp_condExp_of_le (μ := M.prob)
    (M.sigma0_le_sigmaStage j) (M.sigmaStage_le j) (f := M.oracleContinuation j)
  exact ((condExp_congr_ae (M.condExp_oracleContinuation_ae_eq j)).symm).trans htower

/-- Optimal first-stage decision rule $d_0^*(\mathbf{X}_0)$ (Eq. 5). -/
noncomputable def optRuleStage0 : Ω → Action :=
  thresholdRuleStage0 (M.contrastStarStage1 .test1) (M.contrastStarStage1 .test2)

theorem optRuleStage0_def :
    M.optRuleStage0 =
      thresholdRuleStage0 (M.contrastStarStage1 .test1) (M.contrastStarStage1 .test2) := rfl

theorem measurable_optRuleStage0 : Measurable[M.sigma0] M.optRuleStage0 := by
  classical
  have hm1 := M.measurable_contrastStarStage1 .test1
  have hm2 := M.measurable_contrastStarStage1 .test2
  have hs1 : MeasurableSet[M.sigma0]
      {ω | M.contrastStarStage1 .test1 ω < 0 ∧
        M.contrastStarStage1 .test1 ω ≤ M.contrastStarStage1 .test2 ω} :=
    (hm1 measurableSet_Iio).inter (measurableSet_le hm1 hm2)
  have hs2 : MeasurableSet[M.sigma0]
      {ω | M.contrastStarStage1 .test2 ω < 0 ∧
        M.contrastStarStage1 .test2 ω < M.contrastStarStage1 .test1 ω} :=
    (hm2 measurableSet_Iio).inter (measurableSet_lt hm2 hm1)
  exact Measurable.ite (hp := hs1) measurable_const
    (Measurable.ite (hp := hs2) measurable_const measurable_const)

/-- The optimal Bellman policy $\mathbf{d}^* = (d_0^*, d_1^*, d_2^*)$. -/
noncomputable def optPolicy : AdmissiblePolicy M where
  d₀ := M.optRuleStage0
  d₁ := M.optRuleStage2 .test1
  d₂ := M.optRuleStage2 .test2
  measurable_d₀ := M.measurable_optRuleStage0
  measurable_d₁ := M.measurable_optRuleStage2 .test1
  measurable_d₂ := M.measurable_optRuleStage2 .test2
  admissible_d₁ := thresholdRuleStage2_admissible .test1 _
  admissible_d₂ := thresholdRuleStage2_admissible .test2 _

/-- Second-stage policy value function $Q_j^{\mathbf{d}}(\mathbf{X}_j)$ (Eq. 2). -/
noncomputable def valueStage2 (d : AdmissiblePolicy M) (j : TestId) (ω : Ω) : ℝ := by
  classical
  exact M.prob[fun ω' ↦
    M.errStage j ω' * indReal (d.stage2 j ω' = .stop) +
      M.err12 ω' * indReal (d.stage2 j ω' = .acquire j.other) | M.sigmaStage j] ω

theorem valueStage2_def (d : AdmissiblePolicy M) (j : TestId) :
    M.valueStage2 d j = fun ω ↦ by
      classical
      exact M.prob[fun ω' ↦
        M.errStage j ω' * indReal (d.stage2 j ω' = .stop) +
          M.err12 ω' * indReal (d.stage2 j ω' = .acquire j.other) | M.sigmaStage j] ω := rfl

theorem stronglyMeasurable_valueStage2 (d : AdmissiblePolicy M) (j : TestId) :
    StronglyMeasurable[M.sigmaStage j] (M.valueStage2 d j) :=
  stronglyMeasurable_condExp

/-- Decomposition $Q_j^{\mathbf{d}}(\mathbf{X}_j) = \mathbb{E}[\mathcal{E}_j \mid \mathbf{X}_j]
+ \mathbb{I}(d_j(\mathbf{X}_j) = j^c) \Delta^*_{j^c \mid j}(\mathbf{X}_j)$ almost surely. -/
theorem valueStage2_ae_eq (d : AdmissiblePolicy M) (j : TestId) :
    M.valueStage2 d j =ᵐ[M.prob] fun ω ↦ by
      classical
      exact M.prob[M.errStage j | M.sigmaStage j] ω +
        indReal (d.stage2 j ω = .acquire j.other) * M.contrastStarStage2 j ω := by
  classical
  have hpoint :
      (fun ω' ↦ M.errStage j ω' * indReal (d.stage2 j ω' = .stop) +
        M.err12 ω' * indReal (d.stage2 j ω' = .acquire j.other)) =
      fun ω' ↦ M.errStage j ω' +
        indReal (d.stage2 j ω' = .acquire j.other) * M.contrastLabelStage2 j ω' := by
    ext ω'
    rcases d.admissible_stage2 j ω' with h | h <;> simp [h, contrastLabelStage2_apply]
  have hind_sm : StronglyMeasurable[M.sigmaStage j]
      (fun ω' ↦ indReal (d.stage2 j ω' = .acquire j.other)) := by
    have hset : MeasurableSet[M.sigmaStage j] {ω' | d.stage2 j ω' = .acquire j.other} :=
      d.measurable_stage2 j (measurableSet_singleton _)
    exact (Measurable.ite (hp := hset) measurable_const measurable_const).stronglyMeasurable
  have hind_bd : ∀ᵐ ω' ∂M.prob, ‖indReal (d.stage2 j ω' = .acquire j.other)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ω' ↦ by
      rw [Real.norm_of_nonneg (indReal_nonneg _)]
      exact indReal_le_one _
  have hprod_int : Integrable
      (fun ω' ↦ indReal (d.stage2 j ω' = .acquire j.other) *
        M.contrastLabelStage2 j ω') M.prob :=
    (M.integrable_contrastLabelStage2 j).bdd_mul
      (hind_sm.mono (M.sigmaStage_le j)).aestronglyMeasurable hind_bd
  rw [valueStage2_def, hpoint]
  refine (condExp_add (M.integrable_errStage j) hprod_int (M.sigmaStage j)).trans ?_
  refine Filter.EventuallyEq.add Filter.EventuallyEq.rfl ?_
  exact condExp_mul_of_stronglyMeasurable_left hind_sm hprod_int
    (M.integrable_contrastLabelStage2 j)

/-- **Exact second-stage excess-loss identity**:
$Q_j^{\mathbf{d}}(\mathbf{X}_j) - Q_j^*(\mathbf{X}_j) = |\Delta^*_{j^c \mid j}(\mathbf{X}_j)| \cdot
\mathbb{I}(d_j(\mathbf{X}_j) \neq d_j^*(\mathbf{X}_j))$ almost surely. -/
theorem valueStage2_sub_optValue_ae_eq (d : AdmissiblePolicy M) (j : TestId) :
    (fun ω ↦ M.valueStage2 d j ω - M.optValueStage2 j ω) =ᵐ[M.prob] fun ω ↦ by
      classical
      exact |M.contrastStarStage2 j ω| * indReal (d.stage2 j ω ≠ M.optRuleStage2 j ω) := by
  classical
  filter_upwards [M.valueStage2_ae_eq d j] with ω hω
  rw [hω, optValueStage2_apply]
  have heq : indReal (d.stage2 j ω = .acquire j.other) * M.contrastStarStage2 j ω -
      min 0 (M.contrastStarStage2 j ω) =
      |M.contrastStarStage2 j ω| * indReal (d.stage2 j ω ≠ M.optRuleStage2 j ω) := by
    by_cases hneg : M.contrastStarStage2 j ω < 0
    · have hopt : M.optRuleStage2 j ω = .acquire j.other :=
        (thresholdRuleStage2_eq_acquire_iff j _ ω).mpr hneg
      rw [min_eq_right hneg.le, abs_of_neg hneg, hopt]
      rcases d.admissible_stage2 j ω with h | h <;> simp [h]
    · have hnonneg : 0 ≤ M.contrastStarStage2 j ω := not_lt.mp hneg
      have hopt : M.optRuleStage2 j ω = .stop :=
        (thresholdRuleStage2_eq_stop_iff j _ ω).mpr hnonneg
      rw [min_eq_left hnonneg, abs_of_nonneg hnonneg, hopt]
      rcases d.admissible_stage2 j ω with h | h <;> simp [h]
  linarith

/-- Almost sure nonnegativity $Q_j^*(\mathbf{X}_j) \le Q_j^{\mathbf{d}}(\mathbf{X}_j)$. -/
theorem optValueStage2_le_valueStage2 (d : AdmissiblePolicy M) (j : TestId) :
    M.optValueStage2 j ≤ᵐ[M.prob] M.valueStage2 d j := by
  classical
  filter_upwards [M.valueStage2_sub_optValue_ae_eq d j] with ω hω
  have hnonneg : 0 ≤ |M.contrastStarStage2 j ω| * indReal (d.stage2 j ω ≠ M.optRuleStage2 j ω) :=
    mul_nonneg (abs_nonneg _) (indReal_nonneg _)
  linarith

/-- First-stage policy value function $Q_0^{\mathbf{d}}(\mathbf{X}_0)$ (Eq. 5). -/
noncomputable def valueStage0 (d : AdmissiblePolicy M) (ω : Ω) : ℝ := by
  classical
  exact M.prob[fun ω' ↦
    M.err0 ω' * indReal (d.d₀ ω' = .stop) +
      M.valueStage2 d .test1 ω' * indReal (d.d₀ ω' = .acquire .test1) +
      M.valueStage2 d .test2 ω' * indReal (d.d₀ ω' = .acquire .test2) | M.sigma0] ω

theorem valueStage0_def (d : AdmissiblePolicy M) :
    M.valueStage0 d = fun ω ↦ by
      classical
      exact M.prob[fun ω' ↦
        M.err0 ω' * indReal (d.d₀ ω' = .stop) +
          M.valueStage2 d .test1 ω' * indReal (d.d₀ ω' = .acquire .test1) +
          M.valueStage2 d .test2 ω' * indReal (d.d₀ ω' = .acquire .test2) | M.sigma0] ω := rfl

theorem integrable_valueStage2 (d : AdmissiblePolicy M) (j : TestId) :
    Integrable (M.valueStage2 d j) M.prob := integrable_condExp

/-- Decomposition of $Q_0^{\mathbf{d}}(\mathbf{X}_0)$ into baseline error, first-stage contrast
values, and second-stage continuation regret. -/
theorem valueStage0_ae_eq (d : AdmissiblePolicy M) :
    M.valueStage0 d =ᵐ[M.prob] fun ω ↦ by
      classical
      exact M.prob[M.err0 | M.sigma0] ω +
        stage0ActionValue (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω)
          (d.d₀ ω) +
        indReal (d.d₀ ω = .acquire .test1) *
          M.prob[fun ω' ↦ M.valueStage2 d .test1 ω' - M.optValueStage2 .test1 ω' | M.sigma0] ω +
        indReal (d.d₀ ω = .acquire .test2) *
          M.prob[fun ω' ↦ M.valueStage2 d .test2 ω' - M.optValueStage2 .test2 ω' | M.sigma0] ω := by
  classical
  have hpoint :
      (fun ω' ↦ M.err0 ω' * indReal (d.d₀ ω' = .stop) +
        M.valueStage2 d .test1 ω' * indReal (d.d₀ ω' = .acquire .test1) +
        M.valueStage2 d .test2 ω' * indReal (d.d₀ ω' = .acquire .test2)) =
      fun ω' ↦ M.err0 ω' +
        (indReal (d.d₀ ω' = .acquire .test1) * M.contrastLabelStage1 .test1 ω' +
          indReal (d.d₀ ω' = .acquire .test2) * M.contrastLabelStage1 .test2 ω') +
        (indReal (d.d₀ ω' = .acquire .test1) *
            (M.valueStage2 d .test1 ω' - M.optValueStage2 .test1 ω') +
          indReal (d.d₀ ω' = .acquire .test2) *
            (M.valueStage2 d .test2 ω' - M.optValueStage2 .test2 ω')) := by
    ext ω'
    cases h : d.d₀ ω' with
    | stop => simp
    | acquire j =>
      cases j <;> simp [contrastLabelStage1_apply]
  have hind_sm (a : Action) :
      StronglyMeasurable[M.sigma0] (fun ω' ↦ indReal (d.d₀ ω' = a)) := by
    have hset : MeasurableSet[M.sigma0] {ω' | d.d₀ ω' = a} :=
      d.measurable_d₀ (measurableSet_singleton a)
    exact (Measurable.ite (hp := hset) measurable_const measurable_const).stronglyMeasurable
  have hind_bd (a : Action) : ∀ᵐ ω' ∂M.prob, ‖indReal (d.d₀ ω' = a)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ω' ↦ by
      rw [Real.norm_of_nonneg (indReal_nonneg _)]; exact indReal_le_one _
  have hcl_int (j : TestId) : Integrable
      (fun ω' ↦ indReal (d.d₀ ω' = .acquire j) * M.contrastLabelStage1 j ω') M.prob :=
    (M.integrable_contrastLabelStage1 j).bdd_mul
      ((hind_sm _).mono M.sigma0_le).aestronglyMeasurable (hind_bd _)
  have hreg_int (j : TestId) : Integrable
      (fun ω' ↦ indReal (d.d₀ ω' = .acquire j) *
        (M.valueStage2 d j ω' - M.optValueStage2 j ω')) M.prob :=
    ((M.integrable_valueStage2 d j).sub (integrable_condExp.add
      ((integrable_const (0 : ℝ)).inf integrable_condExp))).bdd_mul
      ((hind_sm _).mono M.sigma0_le).aestronglyMeasurable (hind_bd _)
  rw [valueStage0_def, hpoint]
  have hadd1 := condExp_add (M.integrable_err0.add ((hcl_int .test1).add (hcl_int .test2)))
    ((hreg_int .test1).add (hreg_int .test2)) M.sigma0
  have hadd2 := condExp_add M.integrable_err0 ((hcl_int .test1).add (hcl_int .test2)) M.sigma0
  have hadd3 := condExp_add (hcl_int .test1) (hcl_int .test2) M.sigma0
  have hadd4 := condExp_add (hreg_int .test1) (hreg_int .test2) M.sigma0
  have hp1 := condExp_mul_of_stronglyMeasurable_left (hind_sm (.acquire .test1))
    (hcl_int .test1) (M.integrable_contrastLabelStage1 .test1)
  have hp2 := condExp_mul_of_stronglyMeasurable_left (hind_sm (.acquire .test2))
    (hcl_int .test2) (M.integrable_contrastLabelStage1 .test2)
  have hp3 := condExp_mul_of_stronglyMeasurable_left (hind_sm (.acquire .test1))
    (hreg_int .test1) ((M.integrable_valueStage2 d .test1).sub
      (integrable_condExp.add ((integrable_const (0 : ℝ)).inf integrable_condExp)))
  have hp4 := condExp_mul_of_stronglyMeasurable_left (hind_sm (.acquire .test2))
    (hreg_int .test2) ((M.integrable_valueStage2 d .test2).sub
      (integrable_condExp.add ((integrable_const (0 : ℝ)).inf integrable_condExp)))
  filter_upwards [hadd1, hadd2, hadd3, hadd4, hp1, hp2, hp3, hp4] with
    ω ha1 ha2 ha3 ha4 h1 h2 h3 h4
  dsimp only [Pi.add_apply, Pi.mul_apply] at ha1 ha2 ha3 ha4 h1 h2 h3 h4
  erw [ha1, ha2, ha3, ha4, h1, h2, h3, h4]
  have hact : indReal (d.d₀ ω = .acquire .test1) * M.contrastStarStage1 .test1 ω +
      indReal (d.d₀ ω = .acquire .test2) * M.contrastStarStage1 .test2 ω =
      stage0ActionValue (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω)
        (d.d₀ ω) := by
    cases h : d.d₀ ω with
    | stop => simp
    | acquire j => cases j <;> simp
  rw [contrastStarStage1_def, contrastStarStage1_def] at hact ⊢
  linarith

/-- Optimal Bellman value at state $0$: $Q_0^{\mathbf{d}^*}(\mathbf{X}_0) =
\mathbb{E}[\mathcal{E}_0 \mid \mathbf{X}_0] + (0 \wedge \Delta^*_{1 \mid 0}(\mathbf{X}_0) \wedge
\Delta^*_{2 \mid 0}(\mathbf{X}_0))$ almost surely. -/
theorem valueStage0_optPolicy_ae_eq :
    M.valueStage0 M.optPolicy =ᵐ[M.prob] fun ω ↦
      M.prob[M.err0 | M.sigma0] ω +
        min 0 (min (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω)) := by
  classical
  have hzero (j : TestId) :
      M.prob[fun ω' ↦ M.valueStage2 M.optPolicy j ω' - M.optValueStage2 j ω' | M.sigma0] =ᵐ[M.prob]
        0 := by
    have hae : (fun ω' ↦ M.valueStage2 M.optPolicy j ω' - M.optValueStage2 j ω') =ᵐ[M.prob] 0 := by
      filter_upwards [M.valueStage2_sub_optValue_ae_eq M.optPolicy j] with ω hω
      rw [hω]
      cases j <;> simp [optPolicy]
    exact (condExp_congr_ae hae).trans (Filter.EventuallyEq.of_eq condExp_zero)
  filter_upwards [M.valueStage0_ae_eq M.optPolicy, hzero .test1, hzero .test2] with ω h0 hz1 hz2
  rw [h0, hz1, hz2]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  change M.prob[M.err0 | M.sigma0] ω +
    stage0ActionValue (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω)
      (M.optRuleStage0 ω) = _
  rw [optRuleStage0_def, stage0ActionValue_thresholdRuleStage0]

/-- **Global Bellman optimality**: $Q_0^{\mathbf{d}^*}(\mathbf{X}_0) \le
Q_0^{\mathbf{d}}(\mathbf{X}_0)$ almost surely for every admissible policy $\mathbf{d}$. -/
theorem valueStage0_optPolicy_le (d : AdmissiblePolicy M) :
    M.valueStage0 M.optPolicy ≤ᵐ[M.prob] M.valueStage0 d := by
  classical
  have hnonneg (j : TestId) :
      (0 : Ω → ℝ) ≤ᵐ[M.prob]
        M.prob[fun ω' ↦ M.valueStage2 d j ω' - M.optValueStage2 j ω' | M.sigma0] := by
    refine condExp_nonneg ?_
    filter_upwards [M.optValueStage2_le_valueStage2 d j] with ω hω
    exact sub_nonneg.mpr hω
  filter_upwards [M.valueStage0_optPolicy_ae_eq, M.valueStage0_ae_eq d,
    hnonneg .test1, hnonneg .test2] with ω hopt hd hn1 hn2
  rw [hopt, hd]
  have hact := min_le_stage0ActionValue
    (M.contrastStarStage1 .test1 ω) (M.contrastStarStage1 .test2 ω) (d.d₀ ω)
  have ht1 : 0 ≤ indReal (d.d₀ ω = .acquire .test1) *
      M.prob[fun ω' ↦ M.valueStage2 d .test1 ω' - M.optValueStage2 .test1 ω' | M.sigma0] ω :=
    mul_nonneg (indReal_nonneg _) hn1
  have ht2 : 0 ≤ indReal (d.d₀ ω = .acquire .test2) *
      M.prob[fun ω' ↦ M.valueStage2 d .test2 ω' - M.optValueStage2 .test2 ω' | M.sigma0] ω :=
    mul_nonneg (indReal_nonneg _) hn2
  linarith

/-- Expected policy value $\mathcal{V}(\mathbf{d}) := \mathbb{E}[Q_0^{\mathbf{d}}(\mathbf{X}_0)]$
(Remark 4). -/
noncomputable def policyValue (d : AdmissiblePolicy M) : ℝ :=
  ∫ ω, M.valueStage0 d ω ∂M.prob

theorem policyValue_def (d : AdmissiblePolicy M) :
    M.policyValue d = ∫ ω, M.valueStage0 d ω ∂M.prob := rfl

/-- Expected regret $\mathfrak{R}(\mathbf{d}) :=
\mathbb{E}[Q_0^{\mathbf{d}}(\mathbf{X}_0) - Q_0^{\mathbf{d}^*}(\mathbf{X}_0)]$
(Section 3.2, `subsec:policy_performance`). -/
noncomputable def expectedRegret (d : AdmissiblePolicy M) : ℝ :=
  ∫ ω, (M.valueStage0 d ω - M.valueStage0 M.optPolicy ω) ∂M.prob

theorem expectedRegret_def (d : AdmissiblePolicy M) :
    M.expectedRegret d =
      ∫ ω, (M.valueStage0 d ω - M.valueStage0 M.optPolicy ω) ∂M.prob := rfl

theorem integrable_valueStage0 (d : AdmissiblePolicy M) :
    Integrable (M.valueStage0 d) M.prob := integrable_condExp

theorem expectedRegret_eq_sub (d : AdmissiblePolicy M) :
    M.expectedRegret d = M.policyValue d - M.policyValue M.optPolicy :=
  integral_sub (M.integrable_valueStage0 d) (M.integrable_valueStage0 M.optPolicy)

/-- Nonnegativity $\mathfrak{R}(\mathbf{d}) \ge 0$ of expected regret (Section 3.2). -/
theorem expectedRegret_nonneg (d : AdmissiblePolicy M) :
    0 ≤ M.expectedRegret d := by
  rw [expectedRegret_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [M.valueStage0_optPolicy_le d] with ω hω
  exact sub_nonneg.mpr hω

end SequentialTestingModel

end

end Papers.arxiv_2604_11165
