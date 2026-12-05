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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cost-Optimal Sequential Testing: Problem Setup and Identification Assumptions

Formalizes the two-stage sequential diagnostic testing setup, acquisition paths, information states,
cumulative costs, cost-augmented prediction losses, state-wise propensity scores, Sequential MAR
(Assumption 1), and Positivity (Assumption 2) from Section 2.1, Section 2.2, and Section 3 of
Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, and Tianxi Cai, *Cost-optimal Sequential
Testing via Doubly Robust Q-learning*, `arXiv:2604.11165v1`.

## Main declarations

- `Papers.«arxiv-2604.11165».TestId`, `Papers.«arxiv-2604.11165».Action`,
  `Papers.«arxiv-2604.11165».IsValidPath`, `Papers.«arxiv-2604.11165».InfoState`: discrete action
  and information-state spaces for two optional diagnostic tests.
- `Papers.«arxiv-2604.11165».SequentialTestingModel`: probability space, baseline and optional
  feature blocks, outcome, acquisition decisions, prediction models, and cost-augmented losses.
- `Papers.«arxiv-2604.11165».SequentialTestingModel.propensityStage0` and
  `Papers.«arxiv-2604.11165».SequentialTestingModel.propensityStage2`: state-wise acquisition
  propensity scores.
- `Papers.«arxiv-2604.11165».SequentialMAR`: sequential missing-at-random identification condition
  (`assump:id`).
- `Papers.«arxiv-2604.11165».Positivity`: uniform positivity / overlap condition
  (`assump:positivity`).

## Source correspondence

- Table 1 (`tab:info_states`) and Section 2.1 (`sec:problem`): `TestId`, `Action`, `IsValidPath`,
  `InfoState`, `stateOfPath`, `cumCost`, `SequentialTestingModel`.
- Equation (1) (`def:error`): `SequentialTestingModel.err0`, `err1`, `err2`, `err12`.
- Assumption 1 (`assump:id`): `SequentialMAR`.
- Assumption 2 (`assump:positivity`): `Positivity`.
-/

namespace Papers.arxiv_2604_11165

open MeasureTheory ProbabilityTheory

@[expose] public section

/-- Identifier for the two optional diagnostic test blocks $j \in \{1, 2\}$. -/
inductive TestId : Type
  | test1
  | test2
  deriving DecidableEq, Repr, Inhabited

instance : Fintype TestId where
  elems := {.test1, .test2}
  complete := by rintro ⟨⟩ <;> simp

instance : MeasurableSpace TestId := ⊤

instance : MeasurableSingletonClass TestId := ⟨fun _ ↦ trivial⟩

/-- The complementary test $j^c \in \{1, 2\} \setminus \{j\}$. -/
def TestId.other : TestId → TestId
  | .test1 => .test2
  | .test2 => .test1

@[simp] theorem TestId.other_test1 : TestId.test1.other = .test2 := rfl

@[simp] theorem TestId.other_test2 : TestId.test2.other = .test1 := rfl

@[simp] theorem TestId.other_other (j : TestId) : j.other.other = j := by
  cases j <;> rfl

@[simp] theorem TestId.other_ne_self (j : TestId) : j.other ≠ j := by
  cases j <;> decide

@[simp] theorem TestId.self_ne_other (j : TestId) : j ≠ j.other := by
  cases j <;> decide

/-- Every test identifier equals either `j` or `j.other`. -/
theorem TestId.eq_or_eq_other (j l : TestId) : l = j ∨ l = j.other := by
  cases j <;> cases l <;> simp

/-- Inequality with `j` is equivalent to equality with `j.other`. -/
theorem TestId.ne_iff_eq_other {j l : TestId} : l ≠ j ↔ l = j.other := by
  cases j <;> cases l <;> simp

/-- Numeric encoding $1, 2$ of the optional diagnostic tests. -/
def TestId.toNat : TestId → ℕ
  | .test1 => 1
  | .test2 => 2

/-- Sequential acquisition decision $S_k \in \{0, 1, 2\}$, where `stop` encodes $0$ (terminate) and
`acquire j` encodes acquiring test block $j \in \{1, 2\}$. -/
inductive Action : Type
  | stop
  | acquire (j : TestId)
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Action where
  elems := {.stop, .acquire .test1, .acquire .test2}
  complete := by rintro (_ | ⟨_ | _⟩) <;> simp

instance : MeasurableSpace Action := ⊤

instance : MeasurableSingletonClass Action := ⟨fun _ ↦ trivial⟩

/-- Numeric encoding $0, 1, 2$ of sequential testing actions. -/
def Action.toNat : Action → ℕ
  | .stop => 0
  | .acquire j => j.toNat

/-- Valid two-stage acquisition paths $\mathcal{P} = \{(0,0), (1,0), (2,0), (1,2), (2,1)\}$ with no
repeated tests and termination absorbing subsequent stages. -/
def IsValidPath : Action → Action → Prop
  | .stop, .stop => True
  | .acquire _, .stop => True
  | .acquire j, .acquire l => l = j.other
  | _, _ => False

@[simp] theorem isValidPath_stop_stop : IsValidPath .stop .stop ↔ True := Iff.rfl

@[simp] theorem isValidPath_stop_acquire (j : TestId) :
    IsValidPath .stop (.acquire j) ↔ False := Iff.rfl

@[simp] theorem isValidPath_acquire_stop (j : TestId) :
    IsValidPath (.acquire j) .stop ↔ True := Iff.rfl

@[simp] theorem isValidPath_acquire_acquire (j l : TestId) :
    IsValidPath (.acquire j) (.acquire l) ↔ l = j.other := Iff.rfl

/-- Information states $s \in \mathcal{S} = \{0, 1, 2, 12\}$ summarizing the observed feature
blocks (Table 1). -/
inductive InfoState : Type
  | s0
  | s1
  | s2
  | s12
  deriving DecidableEq, Repr, Inhabited

instance : Fintype InfoState where
  elems := {.s0, .s1, .s2, .s12}
  complete := by rintro ⟨⟩ <;> simp

instance : MeasurableSpace InfoState := ⊤

instance : MeasurableSingletonClass InfoState := ⟨fun _ ↦ trivial⟩

/-- Single-test information state corresponding to test $j \in \{1, 2\}$. -/
def InfoState.ofTestId : TestId → InfoState
  | .test1 => .s1
  | .test2 => .s2

@[simp] theorem InfoState.ofTestId_test1 : InfoState.ofTestId .test1 = .s1 := rfl

@[simp] theorem InfoState.ofTestId_test2 : InfoState.ofTestId .test2 = .s2 := rfl

/-- Map from acquisition paths $(S_1, S_2)$ to terminal information states $s \in \mathcal{S}$
(Table 1). -/
def stateOfPath : Action → Action → InfoState
  | .stop, _ => .s0
  | .acquire j, .stop => InfoState.ofTestId j
  | .acquire _, .acquire _ => .s12

@[simp] theorem stateOfPath_stop (s₂ : Action) : stateOfPath .stop s₂ = .s0 := rfl

@[simp] theorem stateOfPath_acquire_stop (j : TestId) :
    stateOfPath (.acquire j) .stop = InfoState.ofTestId j := rfl

@[simp] theorem stateOfPath_acquire_acquire (j l : TestId) :
    stateOfPath (.acquire j) (.acquire l) = .s12 := rfl

/-- Cumulative testing cost $C_s$ at information state $s \in \mathcal{S}$ with $C_0 = 0$,
$C_1 = c_1$, $C_2 = c_2$, and $C_{12} = c_1 + c_2$ (Table 1). -/
def cumCost (c₁ c₂ : ℝ) : InfoState → ℝ
  | .s0 => 0
  | .s1 => c₁
  | .s2 => c₂
  | .s12 => c₁ + c₂

@[simp] theorem cumCost_s0 (c₁ c₂ : ℝ) : cumCost c₁ c₂ .s0 = 0 := rfl

@[simp] theorem cumCost_s1 (c₁ c₂ : ℝ) : cumCost c₁ c₂ .s1 = c₁ := rfl

@[simp] theorem cumCost_s2 (c₁ c₂ : ℝ) : cumCost c₁ c₂ .s2 = c₂ := rfl

@[simp] theorem cumCost_s12 (c₁ c₂ : ℝ) : cumCost c₁ c₂ .s12 = c₁ + c₂ := rfl

/-- Generative probability model, feature blocks $(X_0, X_1, X_2)$, outcome $Y$, acquisition
variables $(S_1, S_2)$, state-wise predictive models $m_s$, loss $L$, and test costs $(c_1, c_2)$
for two-stage cost-optimal sequential testing. -/
structure SequentialTestingModel (Ω E₀ E₁ E₂ : Type*)
    [MeasurableSpace Ω] [MeasurableSpace E₀] [MeasurableSpace E₁] [MeasurableSpace E₂] where
  /-- Underlying population probability measure. -/
  prob : Measure Ω
  /-- `prob` is a probability measure. -/
  isProb : IsProbabilityMeasure prob
  /-- Baseline covariate block $X_0$ (observed at zero cost). -/
  X₀ : Ω → E₀
  /-- First optional diagnostic test block $X_1$. -/
  X₁ : Ω → E₁
  /-- Second optional diagnostic test block $X_2$. -/
  X₂ : Ω → E₂
  /-- Real-valued clinical outcome $Y$. -/
  Y : Ω → ℝ
  /-- First-stage acquisition decision $S_1 \in \{0, 1, 2\}$. -/
  S₁ : Ω → Action
  /-- Second-stage acquisition decision $S_2 \in \{0, 1, 2\}$. -/
  S₂ : Ω → Action
  /-- Measurability of $X_0$. -/
  measurable_X₀ : Measurable X₀
  /-- Measurability of $X_1$. -/
  measurable_X₁ : Measurable X₁
  /-- Measurability of $X_2$. -/
  measurable_X₂ : Measurable X₂
  /-- Measurability of $Y$. -/
  measurable_Y : Measurable Y
  /-- Measurability of $S_1$. -/
  measurable_S₁ : Measurable S₁
  /-- Measurability of $S_2$. -/
  measurable_S₂ : Measurable S₂
  /-- Almost sure path validity $(S_1, S_2) \in \mathcal{P}$. -/
  valid_path_ae : ∀ᵐ ω ∂prob, IsValidPath (S₁ ω) (S₂ ω)
  /-- Square integrability of the outcome $Y \in L^2(P)$. -/
  memLp_Y : MemLp Y 2 prob
  /-- Prediction loss function $L(y, \hat{y})$. -/
  loss : ℝ → ℝ → ℝ
  /-- Baseline state predictive model $m_0(\mathbf{x}_0)$. -/
  m₀ : E₀ → ℝ
  /-- State-$1$ predictive model $m_1(\mathbf{x}_1)$. -/
  m₁ : E₀ × E₁ → ℝ
  /-- State-$2$ predictive model $m_2(\mathbf{x}_2)$. -/
  m₂ : E₀ × E₂ → ℝ
  /-- Terminal state-$12$ predictive model $m_{12}(\mathbf{x}_{12})$. -/
  m₁₂ : (E₀ × E₁) × E₂ → ℝ
  /-- Cost $c_1$ of test block $1$. -/
  c₁ : ℝ
  /-- Cost $c_2$ of test block $2$. -/
  c₂ : ℝ
  /-- Measurability of cost-augmented loss $\mathcal{E}_0$. -/
  measurable_err0 : Measurable (fun ω ↦ loss (Y ω) (m₀ (X₀ ω)) + cumCost c₁ c₂ .s0)
  /-- Measurability of cost-augmented loss $\mathcal{E}_1$. -/
  measurable_err1 : Measurable (fun ω ↦ loss (Y ω) (m₁ (X₀ ω, X₁ ω)) + cumCost c₁ c₂ .s1)
  /-- Measurability of cost-augmented loss $\mathcal{E}_2$. -/
  measurable_err2 : Measurable (fun ω ↦ loss (Y ω) (m₂ (X₀ ω, X₂ ω)) + cumCost c₁ c₂ .s2)
  /-- Measurability of cost-augmented loss $\mathcal{E}_{12}$. -/
  measurable_err12 :
    Measurable (fun ω ↦ loss (Y ω) (m₁₂ ((X₀ ω, X₁ ω), X₂ ω)) + cumCost c₁ c₂ .s12)
  /-- Finite second moment $\mathbb{E}[\mathcal{E}_0^2] < \infty$. -/
  memLp_err0 : MemLp (fun ω ↦ loss (Y ω) (m₀ (X₀ ω)) + cumCost c₁ c₂ .s0) 2 prob
  /-- Finite second moment $\mathbb{E}[\mathcal{E}_1^2] < \infty$. -/
  memLp_err1 : MemLp (fun ω ↦ loss (Y ω) (m₁ (X₀ ω, X₁ ω)) + cumCost c₁ c₂ .s1) 2 prob
  /-- Finite second moment $\mathbb{E}[\mathcal{E}_2^2] < \infty$. -/
  memLp_err2 : MemLp (fun ω ↦ loss (Y ω) (m₂ (X₀ ω, X₂ ω)) + cumCost c₁ c₂ .s2) 2 prob
  /-- Finite second moment $\mathbb{E}[\mathcal{E}_{12}^2] < \infty$. -/
  memLp_err12 :
    MemLp (fun ω ↦ loss (Y ω) (m₁₂ ((X₀ ω, X₁ ω), X₂ ω)) + cumCost c₁ c₂ .s12) 2 prob

attribute [instance] SequentialTestingModel.isProb

namespace SequentialTestingModel

variable {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
  [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂)

/-- Baseline observed feature vector $\mathbf{X}_0 = X_0$. -/
def feat0 (ω : Ω) : E₀ := M.X₀ ω

theorem feat0_def : M.feat0 = M.X₀ := rfl

@[simp] theorem feat0_apply (ω : Ω) : M.feat0 ω = M.X₀ ω := rfl

/-- State-$1$ observed feature vector $\mathbf{X}_1 = (X_0, X_1)$. -/
def feat1 (ω : Ω) : E₀ × E₁ := (M.X₀ ω, M.X₁ ω)

theorem feat1_def : M.feat1 = fun ω ↦ (M.X₀ ω, M.X₁ ω) := rfl

@[simp] theorem feat1_apply (ω : Ω) : M.feat1 ω = (M.X₀ ω, M.X₁ ω) := rfl

/-- State-$2$ observed feature vector $\mathbf{X}_2 = (X_0, X_2)$. -/
def feat2 (ω : Ω) : E₀ × E₂ := (M.X₀ ω, M.X₂ ω)

theorem feat2_def : M.feat2 = fun ω ↦ (M.X₀ ω, M.X₂ ω) := rfl

@[simp] theorem feat2_apply (ω : Ω) : M.feat2 ω = (M.X₀ ω, M.X₂ ω) := rfl

/-- Terminal state-$12$ observed feature vector $\mathbf{X}_{12} = ((X_0, X_1), X_2)$. -/
def feat12 (ω : Ω) : (E₀ × E₁) × E₂ := ((M.X₀ ω, M.X₁ ω), M.X₂ ω)

theorem feat12_def : M.feat12 = fun ω ↦ ((M.X₀ ω, M.X₁ ω), M.X₂ ω) := rfl

@[simp] theorem feat12_apply (ω : Ω) : M.feat12 ω = ((M.X₀ ω, M.X₁ ω), M.X₂ ω) := rfl

theorem measurable_feat0 : Measurable M.feat0 := M.measurable_X₀

theorem measurable_feat1 : Measurable M.feat1 := M.measurable_X₀.prodMk M.measurable_X₁

theorem measurable_feat2 : Measurable M.feat2 := M.measurable_X₀.prodMk M.measurable_X₂

theorem measurable_feat12 : Measurable M.feat12 := M.measurable_feat1.prodMk M.measurable_X₂

/-- Cost-augmented loss $\mathcal{E}_0(Y, \mathbf{X}_0) = L(Y, m_0(\mathbf{X}_0)) + C_0$ (Eq. 1). -/
def err0 (ω : Ω) : ℝ := M.loss (M.Y ω) (M.m₀ (M.feat0 ω)) + cumCost M.c₁ M.c₂ .s0

theorem err0_def :
    M.err0 = fun ω ↦ M.loss (M.Y ω) (M.m₀ (M.feat0 ω)) + cumCost M.c₁ M.c₂ .s0 := rfl

@[simp] theorem err0_apply (ω : Ω) :
    M.err0 ω = M.loss (M.Y ω) (M.m₀ (M.feat0 ω)) + cumCost M.c₁ M.c₂ .s0 := rfl

/-- Cost-augmented loss $\mathcal{E}_1(Y, \mathbf{X}_1) = L(Y, m_1(\mathbf{X}_1)) + C_1$ (Eq. 1). -/
def err1 (ω : Ω) : ℝ := M.loss (M.Y ω) (M.m₁ (M.feat1 ω)) + cumCost M.c₁ M.c₂ .s1

theorem err1_def :
    M.err1 = fun ω ↦ M.loss (M.Y ω) (M.m₁ (M.feat1 ω)) + cumCost M.c₁ M.c₂ .s1 := rfl

@[simp] theorem err1_apply (ω : Ω) :
    M.err1 ω = M.loss (M.Y ω) (M.m₁ (M.feat1 ω)) + cumCost M.c₁ M.c₂ .s1 := rfl

/-- Cost-augmented loss $\mathcal{E}_2(Y, \mathbf{X}_2) = L(Y, m_2(\mathbf{X}_2)) + C_2$ (Eq. 1). -/
def err2 (ω : Ω) : ℝ := M.loss (M.Y ω) (M.m₂ (M.feat2 ω)) + cumCost M.c₁ M.c₂ .s2

theorem err2_def :
    M.err2 = fun ω ↦ M.loss (M.Y ω) (M.m₂ (M.feat2 ω)) + cumCost M.c₁ M.c₂ .s2 := rfl

@[simp] theorem err2_apply (ω : Ω) :
    M.err2 ω = M.loss (M.Y ω) (M.m₂ (M.feat2 ω)) + cumCost M.c₁ M.c₂ .s2 := rfl

/-- Cost-augmented loss $\mathcal{E}_{12}(Y, \mathbf{X}_{12}) = L(Y, m_{12}(\mathbf{X}_{12})) +
C_{12}$ (Eq. 1). -/
def err12 (ω : Ω) : ℝ := M.loss (M.Y ω) (M.m₁₂ (M.feat12 ω)) + cumCost M.c₁ M.c₂ .s12

theorem err12_def :
    M.err12 = fun ω ↦ M.loss (M.Y ω) (M.m₁₂ (M.feat12 ω)) + cumCost M.c₁ M.c₂ .s12 := rfl

@[simp] theorem err12_apply (ω : Ω) :
    M.err12 ω = M.loss (M.Y ω) (M.m₁₂ (M.feat12 ω)) + cumCost M.c₁ M.c₂ .s12 := rfl

/-- Cost-augmented loss $\mathcal{E}_j$ at intermediate state $j \in \{1, 2\}$. -/
def errStage : TestId → Ω → ℝ
  | .test1 => M.err1
  | .test2 => M.err2

@[simp] theorem errStage_test1 : M.errStage .test1 = M.err1 := rfl

@[simp] theorem errStage_test2 : M.errStage .test2 = M.err2 := rfl

theorem measurable_errStage (j : TestId) : Measurable (M.errStage j) := by
  cases j
  · exact M.measurable_err1
  · exact M.measurable_err2

theorem memLp_errStage (j : TestId) : MemLp (M.errStage j) 2 M.prob := by
  cases j
  · exact M.memLp_err1
  · exact M.memLp_err2

theorem integrable_Y : Integrable M.Y M.prob :=
  M.memLp_Y.integrable (by norm_num)

theorem integrable_err0 : Integrable M.err0 M.prob :=
  M.memLp_err0.integrable (by norm_num)

theorem integrable_err12 : Integrable M.err12 M.prob :=
  M.memLp_err12.integrable (by norm_num)

theorem integrable_errStage (j : TestId) : Integrable (M.errStage j) M.prob :=
  (M.memLp_errStage j).integrable (by norm_num)

/-- $\sigma$-algebra $\sigma(\mathbf{X}_0)$ generated by baseline covariates. -/
abbrev sigma0 : MeasurableSpace Ω :=
  MeasurableSpace.comap M.feat0 inferInstance

theorem sigma0_def : M.sigma0 = MeasurableSpace.comap M.feat0 inferInstance := rfl

/-- $\sigma$-algebra $\sigma(\mathbf{X}_1)$ generated by baseline and test-$1$ covariates. -/
abbrev sigma1 : MeasurableSpace Ω :=
  MeasurableSpace.comap M.feat1 inferInstance

theorem sigma1_def : M.sigma1 = MeasurableSpace.comap M.feat1 inferInstance := rfl

/-- $\sigma$-algebra $\sigma(\mathbf{X}_2)$ generated by baseline and test-$2$ covariates. -/
abbrev sigma2 : MeasurableSpace Ω :=
  MeasurableSpace.comap M.feat2 inferInstance

theorem sigma2_def : M.sigma2 = MeasurableSpace.comap M.feat2 inferInstance := rfl

/-- $\sigma$-algebra $\sigma(\mathbf{X}_{12})$ generated by all covariates. -/
abbrev sigma12 : MeasurableSpace Ω :=
  MeasurableSpace.comap M.feat12 inferInstance

theorem sigma12_def : M.sigma12 = MeasurableSpace.comap M.feat12 inferInstance := rfl

/-- $\sigma$-algebra $\sigma(\mathbf{X}_j)$ at intermediate state $j \in \{1, 2\}$. -/
abbrev sigmaStage : TestId → MeasurableSpace Ω
  | .test1 => M.sigma1
  | .test2 => M.sigma2

theorem sigmaStage_test1 : M.sigmaStage .test1 = M.sigma1 := rfl

theorem sigmaStage_test2 : M.sigmaStage .test2 = M.sigma2 := rfl

theorem sigma0_le_sigma1 : M.sigma0 ≤ M.sigma1 := by
  have hcomp : M.feat0 = Prod.fst ∘ M.feat1 := rfl
  rw [sigma0_def, sigma1_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

theorem sigma0_le_sigma2 : M.sigma0 ≤ M.sigma2 := by
  have hcomp : M.feat0 = Prod.fst ∘ M.feat2 := rfl
  rw [sigma0_def, sigma2_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

theorem sigma0_le_sigmaStage (j : TestId) : M.sigma0 ≤ M.sigmaStage j := by
  cases j
  · exact M.sigma0_le_sigma1
  · exact M.sigma0_le_sigma2

theorem sigma1_le_sigma12 : M.sigma1 ≤ M.sigma12 := by
  have hcomp : M.feat1 = Prod.fst ∘ M.feat12 := rfl
  rw [sigma1_def, sigma12_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

theorem sigma2_le_sigma12 : M.sigma2 ≤ M.sigma12 := by
  have hcomp : M.feat2 = (fun p : (E₀ × E₁) × E₂ ↦ (p.1.1, p.2)) ∘ M.feat12 := rfl
  rw [sigma2_def, sigma12_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).comap_le

theorem sigmaStage_le_sigma12 (j : TestId) : M.sigmaStage j ≤ M.sigma12 := by
  cases j
  · exact M.sigma1_le_sigma12
  · exact M.sigma2_le_sigma12

theorem sigma12_le : M.sigma12 ≤ ‹MeasurableSpace Ω› := M.measurable_feat12.comap_le

theorem sigma1_le : M.sigma1 ≤ ‹MeasurableSpace Ω› := M.measurable_feat1.comap_le

theorem sigma2_le : M.sigma2 ≤ ‹MeasurableSpace Ω› := M.measurable_feat2.comap_le

theorem sigmaStage_le (j : TestId) : M.sigmaStage j ≤ ‹MeasurableSpace Ω› := by
  cases j
  · exact M.sigma1_le
  · exact M.sigma2_le

theorem sigma0_le : M.sigma0 ≤ ‹MeasurableSpace Ω› := M.measurable_feat0.comap_le

/-- First-stage acquisition event $\{S_1 = a\}$ for $a \in \{0, 1, 2\}$. -/
def stage1Event (a : Action) : Set Ω := {ω | M.S₁ ω = a}

theorem stage1Event_def (a : Action) : M.stage1Event a = {ω | M.S₁ ω = a} := rfl

theorem measurableSet_stage1Event (a : Action) : MeasurableSet (M.stage1Event a) :=
  M.measurable_S₁ (measurableSet_singleton a)

/-- Ordered two-stage acquisition event $\{S_1 = j, S_2 = a\}$ for $j \in \{1, 2\}$. -/
def stage2Event (j : TestId) (a : Action) : Set Ω :=
  {ω | M.S₁ ω = .acquire j ∧ M.S₂ ω = a}

theorem stage2Event_def (j : TestId) (a : Action) :
    M.stage2Event j a = {ω | M.S₁ ω = .acquire j ∧ M.S₂ ω = a} := rfl

theorem measurableSet_stage2Event (j : TestId) (a : Action) : MeasurableSet (M.stage2Event j a) :=
  (M.measurable_S₁ (measurableSet_singleton _)).inter
    (M.measurable_S₂ (measurableSet_singleton a))

/-- Conditional probability measure $P(\cdot \mid S_1 = j)$ on the subpopulation that acquired test
$j \in \{1, 2\}$ first. -/
noncomputable def condMeasureStage1 (j : TestId) : Measure Ω :=
  ProbabilityTheory.cond M.prob (M.stage1Event (.acquire j))

theorem condMeasureStage1_def (j : TestId) :
    M.condMeasureStage1 j = ProbabilityTheory.cond M.prob (M.stage1Event (.acquire j)) := rfl

instance instIsFiniteMeasureCondMeasureStage1 (j : TestId) :
    IsFiniteMeasure (M.condMeasureStage1 j) := by
  rw [condMeasureStage1_def]; infer_instance

/-- Conditional probability measure $P(\cdot \mid S_1 = j, S_2 = a)$ on the ordered path
subpopulation. -/
noncomputable def condMeasurePath (j : TestId) (a : Action) : Measure Ω :=
  ProbabilityTheory.cond M.prob (M.stage2Event j a)

theorem condMeasurePath_def (j : TestId) (a : Action) :
    M.condMeasurePath j a = ProbabilityTheory.cond M.prob (M.stage2Event j a) := rfl

instance instIsFiniteMeasureCondMeasurePath (j : TestId) (a : Action) :
    IsFiniteMeasure (M.condMeasurePath j a) := by
  rw [condMeasurePath_def]; infer_instance

/-- True first-stage propensity score $\pi^*_{a \mid 0}(\mathbf{X}_0) = \Pr(S_1 = a \mid
\mathbf{X}_0)$ for $a \in \{0, 1, 2\}$. -/
noncomputable def propensityStage0 (a : Action) : Ω → ℝ :=
  M.prob[(M.stage1Event a).indicator (fun _ ↦ (1 : ℝ)) | M.sigma0]

theorem propensityStage0_def (a : Action) :
    M.propensityStage0 a =
      M.prob[(M.stage1Event a).indicator (fun _ ↦ (1 : ℝ)) | M.sigma0] := rfl

theorem stronglyMeasurable_propensityStage0 (a : Action) :
    StronglyMeasurable[M.sigma0] (M.propensityStage0 a) :=
  stronglyMeasurable_condExp

/-- True second-stage continuation propensity score $\pi^*_{j^c \mid j}(\mathbf{X}_j) =
\Pr(S_2 = j^c \mid S_1 = j, \mathbf{X}_j)$ for $j \in \{1, 2\}$. -/
noncomputable def propensityStage2 (j : TestId) : Ω → ℝ :=
  (M.condMeasureStage1 j)[{ω | M.S₂ ω = .acquire j.other}.indicator (fun _ ↦ (1 : ℝ)) |
    M.sigmaStage j]

theorem propensityStage2_def (j : TestId) :
    M.propensityStage2 j =
      (M.condMeasureStage1 j)[{ω | M.S₂ ω = .acquire j.other}.indicator (fun _ ↦ (1 : ℝ)) |
        M.sigmaStage j] := rfl

theorem stronglyMeasurable_propensityStage2 (j : TestId) :
    StronglyMeasurable[M.sigmaStage j] (M.propensityStage2 j) :=
  stronglyMeasurable_condExp

end SequentialTestingModel

/-- **Assumption 1 (Sequential MAR, `assump:id`)**: acquisition decisions depend only on the
previously observed history: $S_1 \perp\!\!\!\perp (X_1, X_2, Y) \mid \mathbf{X}_0$ and
$S_2 \perp\!\!\!\perp (X_{j^c}, Y) \mid (\mathbf{X}_j, S_1 = j)$ for $j \in \{1, 2\}$. -/
structure SequentialMAR {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace E₀] [MeasurableSpace E₁] [MeasurableSpace E₂]
    (M : SequentialTestingModel Ω E₀ E₁ E₂) : Prop where
  /-- First-stage conditional independence
  $S_1 \perp\!\!\!\perp (X_1, X_2, Y) \mid \mathbf{X}_0$. -/
  stage1_indep :
    CondIndepFun M.sigma0 M.sigma0_le M.S₁
      (fun ω ↦ (M.X₁ ω, M.X₂ ω, M.Y ω)) M.prob
  /-- Second-stage conditional independence $S_2 \perp\!\!\!\perp (X_2, Y) \mid (\mathbf{X}_1,
  S_1 = 1)$. -/
  stage2_indep_test1 :
    CondIndepFun M.sigma1 M.sigma1_le M.S₂
      (fun ω ↦ (M.X₂ ω, M.Y ω)) (M.condMeasureStage1 .test1)
  /-- Second-stage conditional independence $S_2 \perp\!\!\!\perp (X_1, Y) \mid (\mathbf{X}_2,
  S_1 = 2)$. -/
  stage2_indep_test2 :
    CondIndepFun M.sigma2 M.sigma2_le M.S₂
      (fun ω ↦ (M.X₁ ω, M.Y ω)) (M.condMeasureStage1 .test2)

/-- **Assumption 2 (Positivity, `assump:positivity`)**: there exists $\underline{c} \in (0, 1/2)$
such that all first- and second-stage action propensities lie almost surely in
$[\underline{c}, 1 - \underline{c}]$. -/
def Positivity {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₀]
    [MeasurableSpace E₁] [MeasurableSpace E₂] (M : SequentialTestingModel Ω E₀ E₁ E₂) : Prop :=
  ∃ c_underline : ℝ, 0 < c_underline ∧ c_underline < 1 / 2 ∧
    (∀ a : Action, ∀ᵐ ω ∂M.prob, c_underline ≤ M.propensityStage0 a ω ∧
      M.propensityStage0 a ω ≤ 1 - c_underline) ∧
    (∀ j : TestId, ∀ᵐ ω ∂M.condMeasureStage1 j, c_underline ≤ M.propensityStage2 j ω ∧
      M.propensityStage2 j ω ≤ 1 - c_underline)

end

end Papers.arxiv_2604_11165
