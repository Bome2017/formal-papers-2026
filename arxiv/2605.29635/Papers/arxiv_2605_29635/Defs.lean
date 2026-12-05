module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions and Assumptions for MoSSP (`arXiv:2605.29635`)

This module formalizes the core mathematical objects, criticality notions, and standing
assumptions of Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop
Stochastic Penalty Method for Nonconvex Constrained DC-Regularized Optimization"*
(`arXiv:2605.29635`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29635.moreauEnv`, `Papers.arxiv_2605_29635.proxOp`: real-parameter
  wrappers around `TauCeti.moreauEnvelope` and `TauCeti.proximalMap` on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2605_29635.IsWeaklyConvexEReal`, `Papers.arxiv_2605_29635.dcObj`,
  `Papers.arxiv_2605_29635.dmeSurrogate`: unconstrained difference-of-convex (DC) objective and
  its difference-of-Moreau-envelopes (DME) smoothing surrogate.
- `Papers.arxiv_2605_29635.IsDCCriticalPoint`, `Papers.arxiv_2605_29635.IsDCEpsCriticalPoint`,
  `Papers.arxiv_2605_29635.IsDCNearlyEpsCriticalPoint`: exact, `ε`-approximate, and nearly
  `ε`-approximate DC criticality conditions.
- `Papers.arxiv_2605_29635.primalObj`, `Papers.arxiv_2605_29635.primalInf`,
  `Papers.arxiv_2605_29635.quadPenalty`, `Papers.arxiv_2605_29635.penalizedConvexPart`,
  `Papers.arxiv_2605_29635.penalizedObj`, `Papers.arxiv_2605_29635.dmePenaltySurrogate`,
  `Papers.arxiv_2605_29635.potentialEReal`, `Papers.arxiv_2605_29635.potentialVal`:
  constrained DC-regularized problem `(P)`, quadratic penalty objective, DME surrogate, and
  DC-structured potential function `𝓛_{ρ, μ}`.
- `Papers.arxiv_2605_29635.IsStochasticEpsKKT`,
  `Papers.arxiv_2605_29635.IsStochasticEpsStationary`: stochastic `ε`-KKT and stochastic
  `ε`-stationary solution concepts on a probability space under standard Lean axioms.
- `Papers.arxiv_2605_29635.HasBoundedSmoothComponents`,
  `Papers.arxiv_2605_29635.IsUnbiasedBoundedVarOracle`,
  `Papers.arxiv_2605_29635.IsNonsingularAlongIterates`,
  `Papers.arxiv_2605_29635.IsMeanSquaredSmoothOracle`: standing problem and oracle assumptions.

## Source correspondence

- Problem `\label{Prob: primal problem with DC in one block}` (`sections/introduction.tex:3-7`):
  `primalObj`, `primalInf`, `feasibleSet`.
- Equations `\label{Eq: unconstrained DC problem}`,
  `\label{Eq: the DME smoothing problem}` (`sections/preliminaries.tex:71-95`):
  `dcObj`, `moreauEnv`, `proxOp`, `dmeSurrogate`.
- Definition `\label{Def: the definition of approximate point}`
  (`sections/preliminaries.tex:110-133`): `IsStochasticEpsKKT`, `IsStochasticEpsStationary`.
- Assumptions `\label{Ass: boundedness of c and f}`,
  `\label{Ass: constraints conditions}` (`sections/preliminaries.tex:137-164`) and
  `\label{Ass: the expected smoothness of f}` (`sections/algorithm.tex:249-257`):
  `HasBoundedSmoothComponents`, `IsUnbiasedBoundedVarOracle`, `IsNonsingularAlongIterates`,
  `IsMeanSquaredSmoothOracle`.
- Definitions `\label{subgradient and subdifferential}`, `\label{Def: epsilon-critical point 3}`
  (`sections/appendices/preliminaries.tex:2-66`): `IsRegularSubgradient`, `IsDCCriticalPoint`,
  `IsDCEpsCriticalPoint`, `IsDCNearlyEpsCriticalPoint`.

## Formalization notes

None in definitions; see `Papers/arxiv_2605_29635/README.md` under `## Formalization Notes` for
statement refinements in downstream modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open MeasureTheory ProbabilityTheory VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### Ambient Euclidean and Joint Spaces -/

/-- Euclidean primal space `ℝ^n` modeled canonically as `EuclideanSpace ℝ (Fin n)`. -/
abbrev PrimalSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Euclidean constraint codomain `ℝ^m` modeled canonically as `EuclideanSpace ℝ (Fin m)`. -/
abbrev ConstraintSpace (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Joint primal-auxiliary space `ℝ^n × ℝ^n` equipped with the Euclidean `ℓ₂` product norm
`‖(x, z)‖² = ‖x‖² + ‖z‖²`. -/
abbrev JointSpace (n : ℕ) : Type := WithLp 2 (PrimalSpace n × PrimalSpace n)

/-- Construct a joint primal-auxiliary pair `w = (x, z)` in `JointSpace n`. -/
def mkJoint {n : ℕ} (x z : PrimalSpace n) : JointSpace n :=
  WithLp.toLp 2 (x, z)

lemma mkJoint_def {n : ℕ} (x z : PrimalSpace n) :
    mkJoint x z = WithLp.toLp 2 (x, z) := by rfl

@[simp]
lemma mkJoint_fst {n : ℕ} (x z : PrimalSpace n) : (mkJoint x z).fst = x := by rfl

@[simp]
lemma mkJoint_snd {n : ℕ} (x z : PrimalSpace n) : (mkJoint x z).snd = z := by rfl

lemma norm_sub_joint_sq {n : ℕ} (w₁ w₂ : JointSpace n) :
    ‖w₁ - w₂‖ ^ 2 = ‖w₁.fst - w₂.fst‖ ^ 2 + ‖w₁.snd - w₂.snd‖ ^ 2 := by
  simpa using (WithLp.prod_norm_sq_eq_of_L2 (w₁ - w₂))

/-- Transpose Jacobian `∇c(x) := J_c(x)^⊤ : ℝ^m →L[ℝ] ℝ^n` realized as the Hilbert adjoint of
the Fréchet derivative `fderiv ℝ c x`. -/
def constraintAdjoint {n m : ℕ}
    (c : PrimalSpace n → ConstraintSpace m) (x : PrimalSpace n) :
    ConstraintSpace m →L[ℝ] PrimalSpace n :=
  ContinuousLinearMap.adjoint (fderiv ℝ c x)

lemma constraintAdjoint_def {n m : ℕ}
    (c : PrimalSpace n → ConstraintSpace m) (x : PrimalSpace n) :
    constraintAdjoint c x = ContinuousLinearMap.adjoint (fderiv ℝ c x) := by rfl

@[simp]
lemma norm_constraintAdjoint {n m : ℕ}
    (c : PrimalSpace n → ConstraintSpace m) (x : PrimalSpace n) :
    ‖constraintAdjoint c x‖ = ‖fderiv ℝ c x‖ := by
  exact ContinuousLinearMap.adjoint.norm_map (fderiv ℝ c x)

lemma inner_constraintAdjoint_left {n m : ℕ}
    (c : PrimalSpace n → ConstraintSpace m) (x : PrimalSpace n)
    (lam : ConstraintSpace m) (v : PrimalSpace n) :
    ⟪constraintAdjoint c x lam, v⟫ = ⟪lam, fderiv ℝ c x v⟫ := by
  simpa [constraintAdjoint] using ContinuousLinearMap.adjoint_inner_left (fderiv ℝ c x) v lam

/-! ### Subdifferentials, Moreau Envelopes, and Unconstrained DC Criticality -/

/-- Regular (Fréchet) subgradient condition for `φ : ℝ^n → ℝ ∪ {+∞}` at `x` with finite `φ(x)`:
`φ(y) ≥ φ(x) + ⟪v, y - x⟫ + o(‖y - x‖)` as `y → x`, matching
`VariationalAnalysis.innerFrechetSubdiff`. -/
def IsRegularSubgradient {n : ℕ} (φ : PrimalSpace n → EReal) (x v : PrimalSpace n) : Prop :=
  v ∈ VariationalAnalysis.innerFrechetSubdiff φ x

lemma isRegularSubgradient_def {n : ℕ} (φ : PrimalSpace n → EReal) (x v : PrimalSpace n) :
    IsRegularSubgradient φ x v ↔ v ∈ VariationalAnalysis.innerFrechetSubdiff φ x := by rfl

@[simp]
lemma isRegularSubgradient_iff {n : ℕ} {φ : PrimalSpace n → EReal} {x v : PrimalSpace n} :
    IsRegularSubgradient φ x v ↔ v ∈ VariationalAnalysis.innerFrechetSubdiff φ x := by rfl

/-- General (limiting) subdifferential `∂φ(x) ⊆ ℝ^n` of an extended-real function `φ`, using the
canonical `VariationalAnalysis.innerLimitingSubdiff`. -/
def generalSubdiff {n : ℕ} (φ : PrimalSpace n → EReal) (x : PrimalSpace n) :
    Set (PrimalSpace n) :=
  VariationalAnalysis.innerLimitingSubdiff φ x

lemma generalSubdiff_def {n : ℕ} (φ : PrimalSpace n → EReal) (x : PrimalSpace n) :
    generalSubdiff φ x = VariationalAnalysis.innerLimitingSubdiff φ x := by rfl

@[simp]
lemma mem_generalSubdiff_iff {n : ℕ} {φ : PrimalSpace n → EReal} {x v : PrimalSpace n} :
    v ∈ generalSubdiff φ x ↔ v ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by rfl

/-- Real-valued lift `x ↦ (g x : EReal)` for finite-valued functions on `ℝ^n`. -/
def realToEReal {n : ℕ} (g : PrimalSpace n → ℝ) (x : PrimalSpace n) : EReal :=
  (g x : EReal)

@[simp]
lemma realToEReal_apply {n : ℕ} (g : PrimalSpace n → ℝ) (x : PrimalSpace n) :
    realToEReal g x = (g x : EReal) := by rfl

/-- Extended-real `m_φ`-weak convexity: `φ(x) + (m_φ / 2) ‖x‖²` has convex epigraph. -/
def IsWeaklyConvexEReal {n : ℕ} (m_φ : ℝ) (φ : PrimalSpace n → EReal) : Prop :=
  Convex ℝ (VariationalAnalysis.epigraph fun x ↦ φ x + ((m_φ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))

lemma isWeaklyConvexEReal_def {n : ℕ} (m_φ : ℝ) (φ : PrimalSpace n → EReal) :
    IsWeaklyConvexEReal m_φ φ ↔
      Convex ℝ (VariationalAnalysis.epigraph fun x ↦ φ x + ((m_φ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rfl

/-- Moreau envelope `𝓜_{μ φ}(z)` for parameter `μ > 0` via `TauCeti.moreauEnvelope`. -/
def moreauEnv {n : ℕ} (μ : ℝ) (φ : PrimalSpace n → EReal)
    (z : PrimalSpace n) : ℝ :=
  TauCeti.moreauEnvelope φ μ.toNNReal z

lemma moreauEnv_def {n : ℕ} (μ : ℝ) (φ : PrimalSpace n → EReal) (z : PrimalSpace n) :
    moreauEnv μ φ z = TauCeti.moreauEnvelope φ μ.toNNReal z := by rfl

/-- Proximal operator `prox_{μ φ}(z)` for parameter `μ > 0` via `TauCeti.proximalMap`. -/
def proxOp {n : ℕ} (μ : ℝ) (φ : PrimalSpace n → EReal)
    (z : PrimalSpace n) : PrimalSpace n :=
  TauCeti.proximalMap φ μ.toNNReal z

lemma proxOp_def {n : ℕ} (μ : ℝ) (φ : PrimalSpace n → EReal) (z : PrimalSpace n) :
    proxOp μ φ z = TauCeti.proximalMap φ μ.toNNReal z := by rfl

/-- Unconstrained DC objective `Ψ(x) := φ(x) - g(x)` using the inf-addition convention
`(+∞) - g(x) = +∞` outside `dom φ`. -/
def dcObj {n : ℕ} (φ g : PrimalSpace n → EReal) (x : PrimalSpace n) : EReal :=
  if φ x = ⊤ then ⊤ else φ x - g x

lemma dcObj_def {n : ℕ} (φ g : PrimalSpace n → EReal) (x : PrimalSpace n) :
    dcObj φ g x = if φ x = ⊤ then ⊤ else φ x - g x := by rfl

@[simp]
lemma dcObj_of_eq_top {n : ℕ} {φ g : PrimalSpace n → EReal} {x : PrimalSpace n} (hx : φ x = ⊤) :
    dcObj φ g x = ⊤ := by
  simp [dcObj, hx]

@[simp]
lemma dcObj_coe {n : ℕ} (φ g : PrimalSpace n → ℝ) (x : PrimalSpace n) :
    dcObj (realToEReal φ) (realToEReal g) x = ((φ x - g x : ℝ) : EReal) := by
  simp [dcObj, realToEReal, EReal.coe_sub]

/-- Difference-of-Moreau-Envelopes (DME) smooth surrogate
`Ψ_μ(z) := 𝓜_{μ φ}(z) - 𝓜_{μ g}(z)`. -/
def dmeSurrogate {n : ℕ} (μ : ℝ) (φ g : PrimalSpace n → EReal)
    (z : PrimalSpace n) : ℝ :=
  moreauEnv μ φ z - moreauEnv μ g z

lemma dmeSurrogate_def {n : ℕ} (μ : ℝ) (φ g : PrimalSpace n → EReal) (z : PrimalSpace n) :
    dmeSurrogate μ φ g z = moreauEnv μ φ z - moreauEnv μ g z := by rfl

@[simp]
lemma dmeSurrogate_apply {n : ℕ} (μ : ℝ) (φ g : PrimalSpace n → EReal) (z : PrimalSpace n) :
    dmeSurrogate μ φ g z = moreauEnv μ φ z - moreauEnv μ g z := by rfl

/-- Solution set `𝒳_Ψ := argmin_x Ψ(x)` of finite global minimizers of `Ψ = φ - g`. -/
def dcSolutionSet {n : ℕ} (φ g : PrimalSpace n → EReal) : Set (PrimalSpace n) :=
  {x | dcObj φ g x ≠ ⊥ ∧ dcObj φ g x ≠ ⊤ ∧ ∀ y, dcObj φ g x ≤ dcObj φ g y}

lemma mem_dcSolutionSet_iff {n : ℕ} {φ g : PrimalSpace n → EReal} {x : PrimalSpace n} :
    x ∈ dcSolutionSet φ g ↔
      dcObj φ g x ≠ ⊥ ∧ dcObj φ g x ≠ ⊤ ∧ ∀ y, dcObj φ g x ≤ dcObj φ g y := by rfl

/-- Optimal value `Ψ̂ := inf_x Ψ(x)` in `EReal`. -/
def dcOptimalValue {n : ℕ} (φ g : PrimalSpace n → EReal) : EReal :=
  sInf (Set.range (dcObj φ g))

lemma dcOptimalValue_def {n : ℕ} (φ g : PrimalSpace n → EReal) :
    dcOptimalValue φ g = sInf (Set.range (dcObj φ g)) := by rfl

/-- Solution set `𝒳_{Ψ_μ} := argmin_z Ψ_μ(z)` of global minimizers of the DME surrogate `Ψ_μ`. -/
def dmeSolutionSet {n : ℕ} (μ : ℝ) (φ g : PrimalSpace n → EReal) : Set (PrimalSpace n) :=
  {z | ∀ w, dmeSurrogate μ φ g z ≤ dmeSurrogate μ φ g w}

lemma mem_dmeSolutionSet_iff {n : ℕ} {μ : ℝ} {φ g : PrimalSpace n → EReal} {z : PrimalSpace n} :
    z ∈ dmeSolutionSet μ φ g ↔ ∀ w, dmeSurrogate μ φ g z ≤ dmeSurrogate μ φ g w := by rfl

/-- Optimal value `Ψ̂_μ := inf_z Ψ_μ(z)` in `EReal` so unbounded-below cases are represented
faithfully without `Real.sInf` junk values. -/
def dmeOptimalValue {n : ℕ} (μ : ℝ) (φ g : PrimalSpace n → EReal) : EReal :=
  sInf (Set.range fun z ↦ ((dmeSurrogate μ φ g z : ℝ) : EReal))

lemma dmeOptimalValue_def {n : ℕ} (μ : ℝ) (φ g : PrimalSpace n → EReal) :
    dmeOptimalValue μ φ g = sInf (Set.range fun z ↦ ((dmeSurrogate μ φ g z : ℝ) : EReal)) := by
  rfl

/-- Exact DC critical point: `0 ∈ ∂φ(x̄) - ∂g(x̄)`, equivalently `(∂φ(x̄) ∩ ∂g(x̄)).Nonempty`. -/
def IsDCCriticalPoint {n : ℕ} (φ g : PrimalSpace n → EReal) (xBar : PrimalSpace n) : Prop :=
  (0 : PrimalSpace n) ∈ generalSubdiff φ xBar - generalSubdiff g xBar

lemma isDCCriticalPoint_def {n : ℕ} (φ g : PrimalSpace n → EReal) (xBar : PrimalSpace n) :
    IsDCCriticalPoint φ g xBar ↔
      (0 : PrimalSpace n) ∈ generalSubdiff φ xBar - generalSubdiff g xBar := by rfl

/-- Two-point `ε`-critical point of `Ψ = φ - g` with explicit auxiliary point `yBar`:
there exists `uBar ∈ ∂φ(xBar) - ∂g(yBar)` with `max {‖uBar‖, ‖xBar - yBar‖} ≤ ε`. -/
def IsDCEpsCriticalPointWith {n : ℕ} (φ g : PrimalSpace n → EReal) (ε : ℝ)
    (xBar yBar : PrimalSpace n) : Prop :=
  ∃ uBar ∈ generalSubdiff φ xBar - generalSubdiff g yBar,
    max ‖uBar‖ ‖xBar - yBar‖ ≤ ε

lemma isDCEpsCriticalPointWith_def {n : ℕ} (φ g : PrimalSpace n → EReal) (ε : ℝ)
    (xBar yBar : PrimalSpace n) :
    IsDCEpsCriticalPointWith φ g ε xBar yBar ↔
      ∃ uBar ∈ generalSubdiff φ xBar - generalSubdiff g yBar,
        max ‖uBar‖ ‖xBar - yBar‖ ≤ ε := by rfl

/-- Two-point `ε`-critical point of `Ψ = φ - g`: there exist `yBar` and
`uBar ∈ ∂φ(xBar) - ∂g(yBar)` such that `max {‖uBar‖, ‖xBar - yBar‖} ≤ ε`. -/
def IsDCEpsCriticalPoint {n : ℕ} (φ g : PrimalSpace n → EReal) (ε : ℝ)
    (xBar : PrimalSpace n) : Prop :=
  ∃ yBar, IsDCEpsCriticalPointWith φ g ε xBar yBar

lemma isDCEpsCriticalPoint_def {n : ℕ} (φ g : PrimalSpace n → EReal) (ε : ℝ)
    (xBar : PrimalSpace n) :
    IsDCEpsCriticalPoint φ g ε xBar ↔
      ∃ yBar, IsDCEpsCriticalPointWith φ g ε xBar yBar := by rfl

/-- Nearly `ε`-critical point of `Ψ = φ - g`: there exist `y₁, y₂` and
`uBar ∈ ∂φ(y₁) - ∂g(y₂)` such that `max {‖uBar‖, ‖xBar - y₁‖, ‖xBar - y₂‖} ≤ ε`. -/
def IsDCNearlyEpsCriticalPoint {n : ℕ} (φ g : PrimalSpace n → EReal) (ε : ℝ)
    (xBar : PrimalSpace n) : Prop :=
  ∃ y₁ y₂ : PrimalSpace n, ∃ uBar ∈ generalSubdiff φ y₁ - generalSubdiff g y₂,
    max ‖uBar‖ (max ‖xBar - y₁‖ ‖xBar - y₂‖) ≤ ε

lemma isDCNearlyEpsCriticalPoint_def {n : ℕ} (φ g : PrimalSpace n → EReal) (ε : ℝ)
    (xBar : PrimalSpace n) :
    IsDCNearlyEpsCriticalPoint φ g ε xBar ↔
      ∃ y₁ y₂ : PrimalSpace n, ∃ uBar ∈ generalSubdiff φ y₁ - generalSubdiff g y₂,
        max ‖uBar‖ (max ‖xBar - y₁‖ ‖xBar - y₂‖) ≤ ε := by rfl

/-! ### Constrained DC-Regularized Problem, Penalty Surrogates, and Potential Function -/

/-- Primal objective `F(x) := f(x) + h(x) - g(x)` valued in `EReal`. -/
def primalObj {n : ℕ} (f : PrimalSpace n → ℝ) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (x : PrimalSpace n) : EReal :=
  ((f x - g x : ℝ) : EReal) + h x

lemma primalObj_def {n : ℕ} (f : PrimalSpace n → ℝ) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (x : PrimalSpace n) :
    primalObj f h g x = ((f x - g x : ℝ) : EReal) + h x := by rfl

@[simp]
lemma primalObj_apply {n : ℕ} (f : PrimalSpace n → ℝ) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (x : PrimalSpace n) :
    primalObj f h g x = ((f x - g x : ℝ) : EReal) + h x := by rfl

/-- Global infimum `F* := inf_{x ∈ ℝ^n} F(x)` as a real number when `primalObj` is proper and
bounded from below (`sInf (range F) ≠ ⊥`). -/
def primalInf {n : ℕ} (f : PrimalSpace n → ℝ) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) : ℝ :=
  (sInf (Set.range (primalObj f h g))).toReal

lemma primalInf_def {n : ℕ} (f : PrimalSpace n → ℝ) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) :
    primalInf f h g = (sInf (Set.range (primalObj f h g))).toReal := by rfl

/-- Feasible set `{x ∈ ℝ^n | c(x) = 0}` of the equality-constrained problem. -/
def feasibleSet {n m : ℕ} (c : PrimalSpace n → ConstraintSpace m) : Set (PrimalSpace n) :=
  {x | c x = 0}

@[simp]
lemma mem_feasibleSet_iff {n m : ℕ} {c : PrimalSpace n → ConstraintSpace m} {x : PrimalSpace n} :
    x ∈ feasibleSet c ↔ c x = 0 := by rfl

/-- Smooth quadratic-penalty part `Q_ρ(x) := f(x) + (ρ / 2) ‖c(x)‖²`. -/
def quadPenalty {n m : ℕ} (f : PrimalSpace n → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (ρ : ℝ) (x : PrimalSpace n) : ℝ :=
  f x + ρ / 2 * ‖c x‖ ^ 2

lemma quadPenalty_def {n m : ℕ} (f : PrimalSpace n → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (ρ : ℝ) (x : PrimalSpace n) :
    quadPenalty f c ρ x = f x + ρ / 2 * ‖c x‖ ^ 2 := by rfl

@[simp]
lemma quadPenalty_apply {n m : ℕ} (f : PrimalSpace n → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (ρ : ℝ) (x : PrimalSpace n) :
    quadPenalty f c ρ x = f x + ρ / 2 * ‖c x‖ ^ 2 := by rfl

/-- Composite penalized first DC component `ψ_ρ(x) := Q_ρ(x) + h(x)`. -/
def penalizedConvexPart {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal) (ρ : ℝ)
    (x : PrimalSpace n) : EReal :=
  (quadPenalty f c ρ x : EReal) + h x

lemma penalizedConvexPart_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal) (ρ : ℝ)
    (x : PrimalSpace n) :
    penalizedConvexPart f c h ρ x = (quadPenalty f c ρ x : EReal) + h x := by rfl

/-- Quadratically penalized DC objective `F_ρ(x) := ψ_ρ(x) - g(x) = Q_ρ(x) + h(x) - g(x)`. -/
def penalizedObj {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ : ℝ) (x : PrimalSpace n) : EReal :=
  ((quadPenalty f c ρ x - g x : ℝ) : EReal) + h x

lemma penalizedObj_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ : ℝ) (x : PrimalSpace n) :
    penalizedObj f c h g ρ x = ((quadPenalty f c ρ x - g x : ℝ) : EReal) + h x := by rfl

/-- DME-smoothed penalized surrogate `F_{ρ, μ}(z) := 𝓜_{μ ψ_ρ}(z) - 𝓜_{μ g}(z)`. -/
def dmePenaltySurrogate {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ : ℝ) (z : PrimalSpace n) : ℝ :=
  dmeSurrogate μ (penalizedConvexPart f c h ρ) (realToEReal g) z

lemma dmePenaltySurrogate_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ : ℝ) (z : PrimalSpace n) :
    dmePenaltySurrogate f c h g ρ μ z =
      dmeSurrogate μ (penalizedConvexPart f c h ρ) (realToEReal g) z := by rfl

/-- Normalized smoothness constant `L̃ := ρ₀⁻¹ L_f + G² + C L_c` for the quadratic penalty. -/
def tildeL (ρ₀ L_f G C L_c : ℝ) : ℝ :=
  ρ₀⁻¹ * L_f + G ^ 2 + C * L_c

lemma tildeL_def (ρ₀ L_f G C L_c : ℝ) :
    tildeL ρ₀ L_f G C L_c = ρ₀⁻¹ * L_f + G ^ 2 + C * L_c := by rfl

/-- Smoothness constant `L_ρ := ρ L̃` of `Q_ρ` for `ρ ≥ ρ₀ > 0`. -/
def penaltySmoothConst (ρ ρ₀ L_f G C L_c : ℝ) : ℝ :=
  ρ * tildeL ρ₀ L_f G C L_c

lemma penaltySmoothConst_def (ρ ρ₀ L_f G C L_c : ℝ) :
    penaltySmoothConst ρ ρ₀ L_f G C L_c = ρ * tildeL ρ₀ L_f G C L_c := by rfl

/-- Extended-real DC-structured potential function
`𝓛_{ρ, μ}(x, z) := Q_ρ(x) + h(x) + ‖x - z‖² / (2μ) - 𝓜_{μ g}(z)`. -/
def potentialEReal {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ : ℝ) (w : JointSpace n) : EReal :=
  ((quadPenalty f c ρ w.fst + ‖w.fst - w.snd‖ ^ 2 / (2 * μ) -
      moreauEnv μ (realToEReal g) w.snd : ℝ) : EReal) + h w.fst

lemma potentialEReal_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ : ℝ) (w : JointSpace n) :
    potentialEReal f c h g ρ μ w =
      ((quadPenalty f c ρ w.fst + ‖w.fst - w.snd‖ ^ 2 / (2 * μ) -
          moreauEnv μ (realToEReal g) w.snd : ℝ) : EReal) + h w.fst := by rfl

/-- Finite real-valued potential `𝓛_{ρ, μ}(x, z)` on `dom h` (in particular on all algorithm
iterates whenever `x⁰ ∈ dom h`). -/
def potentialVal {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ : ℝ) (w : JointSpace n) : ℝ :=
  quadPenalty f c ρ w.fst + (h w.fst).toReal + ‖w.fst - w.snd‖ ^ 2 / (2 * μ) -
    moreauEnv μ (realToEReal g) w.snd

lemma potentialVal_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ρ μ : ℝ) (w : JointSpace n) :
    potentialVal f c h g ρ μ w =
      quadPenalty f c ρ w.fst + (h w.fst).toReal + ‖w.fst - w.snd‖ ^ 2 / (2 * μ) -
        moreauEnv μ (realToEReal g) w.snd := by rfl

/-- Uniform potential lower bound `𝓛* := F* - G² μ̄ / 2`. -/
def potentialLowerBound {n : ℕ} (f : PrimalSpace n → ℝ)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ) (G μBar : ℝ) : ℝ :=
  primalInf f h g - G ^ 2 * μBar / 2

lemma potentialLowerBound_def {n : ℕ} (f : PrimalSpace n → ℝ)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ) (G μBar : ℝ) :
    potentialLowerBound f h g G μBar = primalInf f h g - G ^ 2 * μBar / 2 := by rfl

/-! ### Approximate Stochastic KKT and Stationary Points -/

/-- Pointwise KKT-type subdifferential inclusion
`ū ∈ ∇f(x̄) + ∇c(x̄) λ̄ + ∂h(x̄) - ∂g(ȳ)`. -/
def InKKTInclusionAt {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (xBar yBar uBar : PrimalSpace n)
    (lamBar : ConstraintSpace m) : Prop :=
  ∃ vh ∈ generalSubdiff h xBar, ∃ vg ∈ generalSubdiff (realToEReal g) yBar,
    uBar = ∇ f xBar + constraintAdjoint c xBar lamBar + vh - vg

lemma inKKTInclusionAt_def {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (xBar yBar uBar : PrimalSpace n)
    (lamBar : ConstraintSpace m) :
    InKKTInclusionAt f c h g xBar yBar uBar lamBar ↔
      ∃ vh ∈ generalSubdiff h xBar, ∃ vg ∈ generalSubdiff (realToEReal g) yBar,
        uBar = ∇ f xBar + constraintAdjoint c xBar lamBar + vh - vg := by rfl

/-- Stochastic `ε`-KKT point on a probability space `(Ω₀, P₀)`, including `IsProbabilityMeasure P₀`
and explicit `Integrable` witnesses so Bochner expectations cannot hold via totalized zeros. -/
def IsStochasticEpsKKT {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ε : ℝ) (xBar : Ω₀ → PrimalSpace n) : Prop :=
  IsProbabilityMeasure P₀ ∧
    ∃ (uBar yBar : Ω₀ → PrimalSpace n) (lamBar : Ω₀ → ConstraintSpace m),
      Integrable (fun ω ↦ ‖uBar ω‖ ^ 2) P₀ ∧
      Integrable (fun ω ↦ ‖xBar ω - yBar ω‖ ^ 2) P₀ ∧
      Integrable (fun ω ↦ ‖c (xBar ω)‖ ^ 2) P₀ ∧
      (∀ᵐ ω ∂P₀, InKKTInclusionAt f c h g (xBar ω) (yBar ω) (uBar ω) (lamBar ω)) ∧
      max (∫ ω, ‖uBar ω‖ ^ 2 ∂P₀) (∫ ω, ‖xBar ω - yBar ω‖ ^ 2 ∂P₀) ≤ ε ^ 2 ∧
      (∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀) ≤ ε ^ 2

lemma isStochasticEpsKKT_def {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ε : ℝ) (xBar : Ω₀ → PrimalSpace n) :
    IsStochasticEpsKKT P₀ f c h g ε xBar ↔
      IsProbabilityMeasure P₀ ∧
        ∃ (uBar yBar : Ω₀ → PrimalSpace n) (lamBar : Ω₀ → ConstraintSpace m),
          Integrable (fun ω ↦ ‖uBar ω‖ ^ 2) P₀ ∧
          Integrable (fun ω ↦ ‖xBar ω - yBar ω‖ ^ 2) P₀ ∧
          Integrable (fun ω ↦ ‖c (xBar ω)‖ ^ 2) P₀ ∧
          (∀ᵐ ω ∂P₀, InKKTInclusionAt f c h g (xBar ω) (yBar ω) (uBar ω) (lamBar ω)) ∧
          max (∫ ω, ‖uBar ω‖ ^ 2 ∂P₀) (∫ ω, ‖xBar ω - yBar ω‖ ^ 2 ∂P₀) ≤ ε ^ 2 ∧
          (∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀) ≤ ε ^ 2 := by rfl

/-- Stochastic `ε`-stationary point on a probability space `(Ω₀, P₀)`, controlling criticality
and infeasible stationarity `𝔼[‖∇c(x̄) c(x̄)‖²] ≤ ε²`. -/
def IsStochasticEpsStationary {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ε : ℝ) (xBar : Ω₀ → PrimalSpace n) : Prop :=
  IsProbabilityMeasure P₀ ∧
    ∃ (uBar yBar : Ω₀ → PrimalSpace n) (lamBar : Ω₀ → ConstraintSpace m),
      Integrable (fun ω ↦ ‖uBar ω‖ ^ 2) P₀ ∧
      Integrable (fun ω ↦ ‖xBar ω - yBar ω‖ ^ 2) P₀ ∧
      Integrable (fun ω ↦ ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2) P₀ ∧
      (∀ᵐ ω ∂P₀, InKKTInclusionAt f c h g (xBar ω) (yBar ω) (uBar ω) (lamBar ω)) ∧
      max (∫ ω, ‖uBar ω‖ ^ 2 ∂P₀) (∫ ω, ‖xBar ω - yBar ω‖ ^ 2 ∂P₀) ≤ ε ^ 2 ∧
      (∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀) ≤ ε ^ 2

lemma isStochasticEpsStationary_def {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (ε : ℝ) (xBar : Ω₀ → PrimalSpace n) :
    IsStochasticEpsStationary P₀ f c h g ε xBar ↔
      IsProbabilityMeasure P₀ ∧
        ∃ (uBar yBar : Ω₀ → PrimalSpace n) (lamBar : Ω₀ → ConstraintSpace m),
          Integrable (fun ω ↦ ‖uBar ω‖ ^ 2) P₀ ∧
          Integrable (fun ω ↦ ‖xBar ω - yBar ω‖ ^ 2) P₀ ∧
          Integrable (fun ω ↦ ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2) P₀ ∧
          (∀ᵐ ω ∂P₀, InKKTInclusionAt f c h g (xBar ω) (yBar ω) (uBar ω) (lamBar ω)) ∧
          max (∫ ω, ‖uBar ω‖ ^ 2 ∂P₀) (∫ ω, ‖xBar ω - yBar ω‖ ^ 2 ∂P₀) ≤ ε ^ 2 ∧
          (∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀) ≤ ε ^ 2 := by rfl

/-! ### Standing Problem and Stochastic Oracle Assumptions -/

/-- Standing regularity, convexity, finite-infimum, and bounded-smoothness hypotheses on the
components `(f, c, h, g)` of the constrained DC-regularized problem. -/
structure HasBoundedSmoothComponents {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal)
    (g : PrimalSpace n → ℝ) (L_f L_c C G : ℝ) : Prop where
  /-- Properness of `h : ℝ^n → ℝ ∪ {+∞}`. -/
  proper_h : TauCeti.IsProper h
  /-- Lower semicontinuity (closedness) of `h`. -/
  lsc_h : LowerSemicontinuous h
  /-- Convexity of the epigraph of `h`. -/
  convex_h : Convex ℝ (VariationalAnalysis.epigraph h)
  /-- Convexity of finite-valued `g : ℝ^n → ℝ`. -/
  convex_g : ConvexOn ℝ Set.univ g
  /-- Nonemptiness of the feasible set `{x | c(x) = 0}`. -/
  feasible_nonempty : (feasibleSet c).Nonempty
  /-- Finite lower bound `F* := inf_x F(x) > -∞`. -/
  primal_bddBelow : sInf (Set.range (primalObj f h g)) ≠ ⊥
  /-- Nonnegativity of `L_f`. -/
  nonneg_Lf : 0 ≤ L_f
  /-- Nonnegativity of `L_c`. -/
  nonneg_Lc : 0 ≤ L_c
  /-- Positivity of the constraint bound `C > 0`. -/
  pos_C : 0 < C
  /-- Positivity of the gradient, subgradient, and Jacobian bound `G > 0`. -/
  pos_G : 0 < G
  /-- Differentiability of `f` on `ℝ^n`. -/
  diff_f : Differentiable ℝ f
  /-- `L_f`-Lipschitz continuity of `∇f`. -/
  lip_grad_f : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L_f * ‖x - y‖
  /-- Differentiability of `c` on `ℝ^n`. -/
  diff_c : Differentiable ℝ c
  /-- `L_c`-Lipschitz continuity of the transpose Jacobian `∇c`. -/
  lip_adj_c : ∀ x y, ‖constraintAdjoint c x - constraintAdjoint c y‖ ≤ L_c * ‖x - y‖
  /-- Uniform bound `‖∇f(x)‖ ≤ G`. -/
  bound_grad_f : ∀ x, ‖∇ f x‖ ≤ G
  /-- Uniform bound `sup_{v_h ∈ ∂h(x)} ‖v_h‖ ≤ G`. -/
  bound_subdiff_h : ∀ x, ∀ vh ∈ generalSubdiff h x, ‖vh‖ ≤ G
  /-- Uniform bound `sup_{v_g ∈ ∂g(x)} ‖v_g‖ ≤ G`. -/
  bound_subdiff_g : ∀ x, ∀ vg ∈ generalSubdiff (realToEReal g) x, ‖vg‖ ≤ G
  /-- Uniform bound `‖∇c(x)‖ ≤ G`. -/
  bound_adj_c : ∀ x, ‖constraintAdjoint c x‖ ≤ G
  /-- Uniform bound `‖c(x)‖ ≤ C`. -/
  bound_c : ∀ x, ‖c x‖ ≤ C

/-- Unbiasedness and bounded-variance stochastic gradient oracle condition for
`f̃ : ℝ^n → Ξ → ℝ` under sample law `ν`. -/
structure IsUnbiasedBoundedVarOracle {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (tf : PrimalSpace n → Ξ → ℝ)
    (f : PrimalSpace n → ℝ) (σ : ℝ) : Prop where
  /-- Positivity of the variance parameter `σ > 0`. -/
  pos_sigma : 0 < σ
  /-- Joint Borel measurability of the sample gradient `(x, ξ) ↦ ∇_x f̃(x, ξ)`. -/
  measurable_grad : Measurable (Function.uncurry fun x ξ ↦ ∇ (fun y ↦ tf y ξ) x)
  /-- Square-integrability of `ξ ↦ ∇_x f̃(x, ξ)` at every primal point `x`. -/
  memLp_grad : ∀ x, MemLp (fun ξ ↦ ∇ (fun y ↦ tf y ξ) x) 2 ν
  /-- Unbiasedness `𝔼_ξ[∇f̃(x, ξ)] = ∇f(x)`. -/
  unbiased : ∀ x, ∫ ξ, ∇ (fun y ↦ tf y ξ) x ∂ν = ∇ f x
  /-- Variance bound `𝔼_ξ[‖∇f̃(x, ξ) - ∇f(x)‖²] ≤ σ²`. -/
  var_le : ∀ x, ∫ ξ, ‖∇ (fun y ↦ tf y ξ) x - ∇ f x‖ ^ 2 ∂ν ≤ σ ^ 2

/-- Constraint nonsingularity condition along a deterministic sequence `{x^k}`:
`‖∇c(x^k) c(x^k)‖ ≥ δ ‖c(x^k)‖` for all `k ≥ 0`. -/
def IsNonsingularDetSeq {n m : ℕ} (c : PrimalSpace n → ConstraintSpace m)
    (xSeq : ℕ → PrimalSpace n) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ k, δ * ‖c (xSeq k)‖ ≤ ‖constraintAdjoint c (xSeq k) (c (xSeq k))‖

lemma isNonsingularDetSeq_def {n m : ℕ} (c : PrimalSpace n → ConstraintSpace m)
    (xSeq : ℕ → PrimalSpace n) (δ : ℝ) :
    IsNonsingularDetSeq c xSeq δ ↔
      0 < δ ∧ ∀ k, δ * ‖c (xSeq k)‖ ≤ ‖constraintAdjoint c (xSeq k) (c (xSeq k))‖ := by rfl

/-- Constraint nonsingularity condition along a stochastic iterate sequence `{x^k}`:
`‖∇c(x^k) c(x^k)‖ ≥ δ ‖c(x^k)‖` almost surely for all `k ≥ 0`. -/
def IsNonsingularAlongIterates {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : PrimalSpace n → ConstraintSpace m) (xSeq : ℕ → Ω → PrimalSpace n) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ k, ∀ᵐ ω ∂P, δ * ‖c (xSeq k ω)‖ ≤ ‖constraintAdjoint c (xSeq k ω) (c (xSeq k ω))‖

lemma isNonsingularAlongIterates_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : PrimalSpace n → ConstraintSpace m) (xSeq : ℕ → Ω → PrimalSpace n) (δ : ℝ) :
    IsNonsingularAlongIterates P c xSeq δ ↔
      0 < δ ∧ ∀ k, ∀ᵐ ω ∂P,
        δ * ‖c (xSeq k ω)‖ ≤ ‖constraintAdjoint c (xSeq k ω) (c (xSeq k ω))‖ := by rfl

/-- Mean-squared smoothness condition on the sample function `f̃` under law `ν`. -/
structure IsMeanSquaredSmoothOracle {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (tf : PrimalSpace n → Ξ → ℝ) (L_f : ℝ) : Prop where
  /-- Nonnegativity of `L_f`. -/
  nonneg_Lf : 0 ≤ L_f
  /-- Almost-everywhere differentiability of `x ↦ f̃(x, ξ)`. -/
  ae_diff : ∀ᵐ ξ ∂ν, Differentiable ℝ (fun x ↦ tf x ξ)
  /-- Integrability of the squared sample-gradient difference for all `x, y`. -/
  integrable_diff_sq : ∀ x y,
    Integrable (fun ξ ↦ ‖∇ (fun z ↦ tf z ξ) x - ∇ (fun z ↦ tf z ξ) y‖ ^ 2) ν
  /-- Mean-squared Lipschitz bound `𝔼_ξ[‖∇f̃(x, ξ) - ∇f̃(y, ξ)‖²] ≤ L_f² ‖x - y‖²`. -/
  mean_sq_lip : ∀ x y,
    ∫ ξ, ‖∇ (fun z ↦ tf z ξ) x - ∇ (fun z ↦ tf z ξ) y‖ ^ 2 ∂ν ≤ L_f ^ 2 * ‖x - y‖ ^ 2


end Papers.arxiv_2605_29635

end
