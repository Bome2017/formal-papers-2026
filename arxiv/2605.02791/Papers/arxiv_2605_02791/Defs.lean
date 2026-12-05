module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Sobolev.GraphStep.Basic

import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Definitions, Standing Assumptions, and Operators for Risk-Averse Ensemble Control

Foundational carriers, assumptions, and functional-analytic operators for the risk-averse
ensemble optimal control problem of Scagliotti and Surowiec (`arXiv:2605.02791`), proved under
standard Lean axioms:

* Canonical Euclidean and Bochner spaces `StateVec`, `ControlVec`, `ControlLp`, `ControlDualLp`,
  `EnsembleLp`, and the Bochner-Sobolev graph space `BochnerW1q` (`TauCeti.WeakDerivStep`).
* Weak sequential convergence `WeakTendsto` and weak closedness `IsWeaklyClosed` via `WeakSpace`.
* Banach-space $L^q$-Carathéodory and $L^q$-Lipschitz predicates (`IsLqCaratheodory`,
  `IsLqLipschitz`).
* Standing data assumptions: vector-field regularity (`FieldAssumptions`, `SmoothFieldAssumptions`),
  Cauchy initial data (`InitialDataAssumption`), admissible tracking integrands
  (`AdmissibleIntegrandAssumptions`), convex monotone risk measures (`RiskMeasureAssumptions`), and
  integral control costs (`ControlCostAssumptions`).
* Radon-measure Bochner integration operator `radonIntegralCLM` (proving boundedness and linearity),
  running control cost `runningCost`, full objective `ensembleObjective`, directional derivatives,
  Bouligand tangent cone `posTangentConeAt` sequential characterization, normal cone
  `controlNormalCone`, and subdifferentials `riskSubdifferential` and `runningCostSubdifferential`.

## Main declarations

* `Papers.arxiv_2605_02791.ControlLp`, `Papers.arxiv_2605_02791.ControlDualLp`,
  `Papers.arxiv_2605_02791.EnsembleLp`, `Papers.arxiv_2605_02791.BochnerW1q`
* `Papers.arxiv_2605_02791.IsLqCaratheodory`, `Papers.arxiv_2605_02791.IsLqLipschitz`
* `Papers.arxiv_2605_02791.FieldAssumptions`, `Papers.arxiv_2605_02791.InitialDataAssumption`,
  `Papers.arxiv_2605_02791.AdmissibleIntegrandAssumptions`,
  `Papers.arxiv_2605_02791.RiskMeasureAssumptions`,
  `Papers.arxiv_2605_02791.ControlCostAssumptions`,
  `Papers.arxiv_2605_02791.SmoothFieldAssumptions`
* `Papers.arxiv_2605_02791.radonIntegralCLM`, `Papers.arxiv_2605_02791.runningCost`,
  `Papers.arxiv_2605_02791.riskSubdifferential`,
  `Papers.arxiv_2605_02791.runningCostSubdifferential`,
  `Papers.arxiv_2605_02791.controlNormalCone`,
  `Papers.arxiv_2605_02791.mem_posTangentConeAt_iff_seq`

## Source correspondence

* `main.tex` (`arXiv:2605.02791`):
  * `\label{ass:fields}`: `FieldAssumptionsWith`, `FieldAssumptions`
  * `\label{ass:cauchy}`: `InitialDataAssumption`
  * `\label{ass:risk_ingred}`: `AdmissibleIntegrandAssumptions`
  * `\label{lem:bochner_operator}`, `\label{eq:def_integr_op}`: `radonIntegralCLM`,
    `norm_radonIntegralCLM_apply_le`, `norm_radonIntegralCLM_le`
  * `\label{ass:sigma_1}`: `RiskMeasureAssumptions`
  * `\label{ass:running_cost}`, `\label{eq:growth_f}`: `ControlCostAssumptions`
  * `\label{eq:def_functional}`: `runningCost`, `ensembleObjective`
  * `\label{ass:fields_C1}`: `SmoothFieldAssumptionsWith`, `SmoothFieldAssumptions`
  * Section 6 cones & subdifferentials (`main.tex:1157, 1176, 1180`):
    `mem_posTangentConeAt_iff_seq`, `controlNormalCone`, `riskSubdifferential`,
    `runningCostSubdifferential`
  * `\label{def:carath}`: `IsLqCaratheodory`, `IsLqLipschitz`

## Formalization notes

* In `\label{ass:fields}` (`main.tex:218`), $|F_i(1, \theta)| \le C$ is a typographical slip for
  boundedness at the origin $|F_i(0, \theta)| \le C$ (explicitly cited as boundedness at the origin
  at `main.tex:230` and `main.tex:298`); `FieldAssumptionsWith` formalizes `‖F i 0 θ‖ ≤ C`. See
  `README.md#formalization-notes` and `QuantumAndErrata.lean` for counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff Pointwise

/-! ### Canonical Euclidean, Bochner, and Weak-Topology Spaces -/

/-- Euclidean state space $\mathbb{R}^n$ modeled as `EuclideanSpace ℝ (Fin n)`. -/
abbrev StateVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Euclidean control-input space $\mathbb{R}^k$ modeled as `EuclideanSpace ℝ (Fin k)`. -/
abbrev ControlVec (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- Lebesgue measure restricted to the compact control horizon $[0, T]$. -/
abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)

/-- Conjugate Lebesgue exponent $p' = p / (p - 1)$. -/
@[expose] def conjugateExp (p : ℝ) : ℝ := p / (p - 1)

@[simp, grind =]
theorem conjugateExp_apply (p : ℝ) : conjugateExp p = p / (p - 1) := by rfl

/-- Bochner control space $L^q([0, T], \mathbb{R}^k)$. -/
abbrev ControlLp (T : ℝ) (k : ℕ) (q : ℝ) : Type :=
  Lp (ControlVec k) (ENNReal.ofReal q) (timeMeasure T)

/-- Dual Bochner control space $L^{q'}([0, T], \mathbb{R}^k)$ with $q' = q / (q - 1)$. -/
abbrev ControlDualLp (T : ℝ) (k : ℕ) (q : ℝ) : Type :=
  Lp (ControlVec k) (ENNReal.ofReal (conjugateExp q)) (timeMeasure T)

/-- Ensemble state Bochner space $L^p_\mu(\Theta, \mathbb{R}^n)$. -/
abbrev EnsembleLp (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) (n : ℕ) (p : ℝ) :
    Type _ :=
  Lp (StateVec n) (ENNReal.ofReal p) μ

/-- Bochner-Sobolev space $W^{1,q}((0, T), E)$ over a real Banach space $E$, realized canonically
via `TauCeti.WeakDerivStep` on the open interval $(0, T)$. -/
abbrev BochnerW1q (T : ℝ) (q : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fact (1 ≤ ENNReal.ofReal q)] :
    Type _ :=
  TauCeti.WeakDerivStep volume ⟨Ioo 0 T, isOpen_Ioo⟩ (ENNReal.ofReal q)
    (ContinuousLinearMap.id ℝ (Lp E (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))))

/-- Totalized projection of an `α → E` function into `Lp E p μ`, returning `h.toLp g` when
`MemLp g p μ` holds and `0` otherwise. -/
def toLpOrZero {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure α) (g : α → E) : Lp E p μ :=
  let _ := Classical.propDecidable
  if h : MemLp g p μ then h.toLp g else 0

theorem toLpOrZero_def {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure α) (g : α → E) :
    toLpOrZero p μ g =
      (let _ := Classical.propDecidable; if h : MemLp g p μ then h.toLp g else 0) := by rfl

@[simp]
theorem toLpOrZero_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} {g : α → E} (hg : MemLp g p μ) :
    toLpOrZero p μ g = hg.toLp g := by
  classical
  simp [toLpOrZero_def, hg]

theorem coeFn_toLpOrZero {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} {g : α → E} (hg : MemLp g p μ) :
    (toLpOrZero p μ g : α → E) =ᵐ[μ] g := by
  rw [toLpOrZero_of_memLp hg]
  exact hg.coeFn_toLp

/-- Coordinate $\ell^1$-$L^1$ control norm $\int_{[0, T]} \sum_{i=1}^k |u_i(t)|\,dt$. -/
def controlCoordL1 (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) : ℝ :=
  ∫ t in Icc 0 T, ∑ i : Fin k, |u t i|

theorem controlCoordL1_def (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) :
    controlCoordL1 T u = ∫ t in Icc 0 T, ∑ i : Fin k, |u t i| := by rfl

@[simp, grind =]
theorem controlCoordL1_apply (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) :
    controlCoordL1 T u = ∫ t in Icc 0 T, ∑ i : Fin k, |u t i| := by rfl

/-- Bochner $L^1([0, T], \mathbb{R}^k)$ norm $\int_{[0, T]} \|u(t)\|_2\,dt$. -/
def controlBochnerL1 (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) : ℝ :=
  ∫ t in Icc 0 T, ‖u t‖

theorem controlBochnerL1_def (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) :
    controlBochnerL1 T u = ∫ t in Icc 0 T, ‖u t‖ := by rfl

@[simp, grind =]
theorem controlBochnerL1_apply (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) :
    controlBochnerL1 T u = ∫ t in Icc 0 T, ‖u t‖ := by rfl

/-- Euclidean gradient $\nabla_x g(x) \in \mathbb{R}^n$ of a scalar map
$g : \mathbb{R}^n \to \mathbb{R}$, identified with `fderiv ℝ g x` via
`InnerProductSpace.toDual`. -/
def stateGrad {n : ℕ} (g : StateVec n → ℝ) (x : StateVec n) : StateVec n :=
  (InnerProductSpace.toDual ℝ (StateVec n)).symm (fderiv ℝ g x)

theorem stateGrad_def {n : ℕ} (g : StateVec n → ℝ) (x : StateVec n) :
    stateGrad g x = (InnerProductSpace.toDual ℝ (StateVec n)).symm (fderiv ℝ g x) := by rfl

@[simp, grind =]
theorem inner_stateGrad_left {n : ℕ} (g : StateVec n → ℝ) (x v : StateVec n) :
    ⟪stateGrad g x, v⟫_ℝ = fderiv ℝ g x v := by
  rw [stateGrad_def, InnerProductSpace.toDual_symm_apply]

@[simp, grind =]
theorem inner_stateGrad_right {n : ℕ} (g : StateVec n → ℝ) (x v : StateVec n) :
    ⟪v, stateGrad g x⟫_ℝ = fderiv ℝ g x v := by
  rw [real_inner_comm, inner_stateGrad_left]

@[simp, grind =]
theorem norm_stateGrad {n : ℕ} (g : StateVec n → ℝ) (x : StateVec n) :
    ‖stateGrad g x‖ = ‖fderiv ℝ g x‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem norm_stateGrad_sub {n : ℕ} (g₁ g₂ : StateVec n → ℝ) (x₁ x₂ : StateVec n) :
    ‖stateGrad g₁ x₁ - stateGrad g₂ x₂‖ = ‖fderiv ℝ g₁ x₁ - fderiv ℝ g₂ x₂‖ := by
  rw [stateGrad_def, stateGrad_def, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Weak sequential convergence $u_m \rightharpoonup u_\infty$ in a real normed space $E$. -/
def WeakTendsto {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (uSeq : ℕ → E) (uInf : E) : Prop :=
  Tendsto (fun m ↦ toWeakSpace ℝ E (uSeq m)) atTop (𝓝 (toWeakSpace ℝ E uInf))

theorem weakTendsto_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (uSeq : ℕ → E) (uInf : E) :
    WeakTendsto uSeq uInf =
      Tendsto (fun m ↦ toWeakSpace ℝ E (uSeq m)) atTop (𝓝 (toWeakSpace ℝ E uInf)) := by rfl

@[simp, grind =]
theorem weakTendsto_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {uSeq : ℕ → E} {uInf : E} :
    WeakTendsto uSeq uInf ↔
      Tendsto (fun m ↦ toWeakSpace ℝ E (uSeq m)) atTop (𝓝 (toWeakSpace ℝ E uInf)) := by rfl

theorem Tendsto.weakTendsto {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {uSeq : ℕ → E} {uInf : E} (h : Tendsto uSeq atTop (𝓝 uInf)) :
    WeakTendsto uSeq uInf := by
  rw [weakTendsto_iff]
  exact ((toWeakSpaceCLM ℝ E).continuous.tendsto uInf).comp h

/-- A subset $U \subseteq E$ is weakly closed if its image in `WeakSpace ℝ E` is closed. -/
def IsWeaklyClosed {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) : Prop :=
  IsClosed (toWeakSpace ℝ E '' U)

theorem isWeaklyClosed_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) :
    IsWeaklyClosed U = IsClosed (toWeakSpace ℝ E '' U) := by rfl

@[simp, grind =]
theorem isWeaklyClosed_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} :
    IsWeaklyClosed U ↔ IsClosed (toWeakSpace ℝ E '' U) := by rfl

theorem IsWeaklyClosed.mem_of_weakTendsto {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsWeaklyClosed U) {uSeq : ℕ → E} {uInf : E}
    (hmem : ∀ m, uSeq m ∈ U) (hw : WeakTendsto uSeq uInf) : uInf ∈ U := by
  have himg : toWeakSpace ℝ E uInf ∈ toWeakSpace ℝ E '' U :=
    hU.mem_of_tendsto hw (Eventually.of_forall fun m ↦ mem_image_of_mem _ (hmem m))
  rcases himg with ⟨z, hzU, hzeq⟩
  exact (toWeakSpace ℝ E).injective hzeq ▸ hzU

/-! ### Banach-Space $L^q$-Carathéodory and $L^q$-Lipschitz Vector Fields -/

/-- A time-dependent Banach-space vector field $F : [0, T] \times E \to E$ is
**$L^q$-Carathéodory** on $[0, T]$ if $y \mapsto F(t, y)$ is continuous for a.e. $t \in [0, T]$,
$t \mapsto F(t, y)$ is Bochner measurable on $[0, T]$ for every $y \in E$, and on every norm ball
$\|y\| \le c$ ($c > 0$) there exists an $L^q([0, T], \mathbb{R}_+)$ majorant $h_c$. -/
def IsLqCaratheodory {E : Type*} [NormedAddCommGroup E] (T q : ℝ) (F : ℝ → E → E) : Prop :=
  (∀ᵐ t ∂timeMeasure T, Continuous (fun y ↦ F t y)) ∧
  (∀ y : E, AEStronglyMeasurable (fun t ↦ F t y) (timeMeasure T)) ∧
  (∀ c : ℝ, 0 < c → ∃ h_c : ℝ → ℝ,
    (∀ᵐ t ∂timeMeasure T, 0 ≤ h_c t) ∧
    MemLp h_c (ENNReal.ofReal q) (timeMeasure T) ∧
    ∀ y : E, ‖y‖ ≤ c → ∀ᵐ t ∂timeMeasure T, ‖F t y‖ ≤ h_c t)

theorem isLqCaratheodory_def {E : Type*} [NormedAddCommGroup E] (T q : ℝ) (F : ℝ → E → E) :
    IsLqCaratheodory T q F =
      ((∀ᵐ t ∂timeMeasure T, Continuous (fun y ↦ F t y)) ∧
      (∀ y : E, AEStronglyMeasurable (fun t ↦ F t y) (timeMeasure T)) ∧
      (∀ c : ℝ, 0 < c → ∃ h_c : ℝ → ℝ,
        (∀ᵐ t ∂timeMeasure T, 0 ≤ h_c t) ∧
        MemLp h_c (ENNReal.ofReal q) (timeMeasure T) ∧
        ∀ y : E, ‖y‖ ≤ c → ∀ᵐ t ∂timeMeasure T, ‖F t y‖ ≤ h_c t)) := by rfl

@[simp, grind =]
theorem isLqCaratheodory_iff {E : Type*} [NormedAddCommGroup E] {T q : ℝ} {F : ℝ → E → E} :
    IsLqCaratheodory T q F ↔
      (∀ᵐ t ∂timeMeasure T, Continuous (fun y ↦ F t y)) ∧
      (∀ y : E, AEStronglyMeasurable (fun t ↦ F t y) (timeMeasure T)) ∧
      (∀ c : ℝ, 0 < c → ∃ h_c : ℝ → ℝ,
        (∀ᵐ t ∂timeMeasure T, 0 ≤ h_c t) ∧
        MemLp h_c (ENNReal.ofReal q) (timeMeasure T) ∧
        ∀ y : E, ‖y‖ ≤ c → ∀ᵐ t ∂timeMeasure T, ‖F t y‖ ≤ h_c t) := by rfl

/-- A Banach-space vector field $F : [0, T] \times E \to E$ is **$L^q$-Lipschitz** on $[0, T]$ if
it is $L^q$-Carathéodory and admits a non-negative Lipschitz modulus $\ell \in L^q([0, T])$ with
$\|F(t, y) - F(t, y')\|_E \le \ell(t) \|y - y'\|_E$ for a.e. $t \in [0, T]$. -/
def IsLqLipschitz {E : Type*} [NormedAddCommGroup E] (T q : ℝ) (F : ℝ → E → E) : Prop :=
  IsLqCaratheodory T q F ∧
  ∃ ℓ : ℝ → ℝ, (∀ᵐ t ∂timeMeasure T, 0 ≤ ℓ t) ∧
    MemLp ℓ (ENNReal.ofReal q) (timeMeasure T) ∧
    ∀ᵐ t ∂timeMeasure T, ∀ y y' : E, ‖F t y - F t y'‖ ≤ ℓ t * ‖y - y'‖

theorem isLqLipschitz_def {E : Type*} [NormedAddCommGroup E] (T q : ℝ) (F : ℝ → E → E) :
    IsLqLipschitz T q F =
      (IsLqCaratheodory T q F ∧
      ∃ ℓ : ℝ → ℝ, (∀ᵐ t ∂timeMeasure T, 0 ≤ ℓ t) ∧
        MemLp ℓ (ENNReal.ofReal q) (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ y y' : E, ‖F t y - F t y'‖ ≤ ℓ t * ‖y - y'‖) := by rfl

@[simp, grind =]
theorem isLqLipschitz_iff {E : Type*} [NormedAddCommGroup E] {T q : ℝ} {F : ℝ → E → E} :
    IsLqLipschitz T q F ↔
      IsLqCaratheodory T q F ∧
      ∃ ℓ : ℝ → ℝ, (∀ᵐ t ∂timeMeasure T, 0 ≤ ℓ t) ∧
        MemLp ℓ (ENNReal.ofReal q) (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ y y' : E, ‖F t y - F t y'‖ ≤ ℓ t * ‖y - y'‖ := by rfl

/-! ### Standing Data Assumptions -/

/-- Quantitative vector-field hypothesis with explicit constants $L > 0$ and $C > 0$: each
$F_i : \mathbb{R}^n \times \Theta \to \mathbb{R}^n$ is jointly Borel measurable, $L$-Lipschitz in
its state variable $\mu$-a.e., and bounded at the origin by $C$ $\mu$-a.e. -/
def FieldAssumptionsWith {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) (L C : ℝ) : Prop :=
  0 < L ∧ 0 < C ∧
  (∀ i : Fin k, Measurable (Function.uncurry (F i))) ∧
  (∀ᵐ θ ∂μ, ∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖F i x₁ θ - F i x₂ θ‖ ≤ L * ‖x₁ - x₂‖) ∧
  (∀ᵐ θ ∂μ, ∀ i : Fin k, ‖F i 0 θ‖ ≤ C)

theorem fieldAssumptionsWith_def {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) (L C : ℝ) :
    FieldAssumptionsWith F μ L C =
      (0 < L ∧ 0 < C ∧
      (∀ i : Fin k, Measurable (Function.uncurry (F i))) ∧
      (∀ᵐ θ ∂μ, ∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖F i x₁ θ - F i x₂ θ‖ ≤ L * ‖x₁ - x₂‖) ∧
      (∀ᵐ θ ∂μ, ∀ i : Fin k, ‖F i 0 θ‖ ≤ C)) := by rfl

@[simp, grind =]
theorem fieldAssumptionsWith_iff {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} {L C : ℝ} :
    FieldAssumptionsWith F μ L C ↔
      0 < L ∧ 0 < C ∧
      (∀ i : Fin k, Measurable (Function.uncurry (F i))) ∧
      (∀ᵐ θ ∂μ, ∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖F i x₁ θ - F i x₂ θ‖ ≤ L * ‖x₁ - x₂‖) ∧
      (∀ᵐ θ ∂μ, ∀ i : Fin k, ‖F i 0 θ‖ ≤ C) := by rfl

/-- Standing vector-field assumption (`\label{ass:fields}`): existence of $L, C > 0$ satisfying
`FieldAssumptionsWith F μ L C`. -/
def FieldAssumptions {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) : Prop :=
  ∃ L C : ℝ, FieldAssumptionsWith F μ L C

theorem fieldAssumptions_def {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) :
    FieldAssumptions F μ = ∃ L C : ℝ, FieldAssumptionsWith F μ L C := by rfl

@[simp, grind =]
theorem fieldAssumptions_iff {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} :
    FieldAssumptions F μ ↔ ∃ L C : ℝ, FieldAssumptionsWith F μ L C := by rfl

theorem FieldAssumptionsWith.fieldAssumptions {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} {L C : ℝ}
    (h : FieldAssumptionsWith F μ L C) : FieldAssumptions F μ := ⟨L, C, h⟩

/-- Standing initial-data integrability assumption (`\label{ass:cauchy}`): $1 < p_0 < \infty$ and
$x_0 \in L^{p_0}_\mu(\Theta, \mathbb{R}^n)$. -/
def InitialDataAssumption {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (x₀ : Θ → StateVec n) (μ : Measure Θ) (p₀ : ℝ) : Prop :=
  1 < p₀ ∧ MemLp x₀ (ENNReal.ofReal p₀) μ

theorem initialDataAssumption_def {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (x₀ : Θ → StateVec n) (μ : Measure Θ) (p₀ : ℝ) :
    InitialDataAssumption x₀ μ p₀ = (1 < p₀ ∧ MemLp x₀ (ENNReal.ofReal p₀) μ) := by rfl

@[simp, grind =]
theorem initialDataAssumption_iff {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    {x₀ : Θ → StateVec n} {μ : Measure Θ} {p₀ : ℝ} :
    InitialDataAssumption x₀ μ p₀ ↔ 1 < p₀ ∧ MemLp x₀ (ENNReal.ofReal p₀) μ := by rfl

/-- Standing admissible integrand assumptions (`\label{ass:risk_ingred}`) for
$a : [0, T] \times \mathbb{R}^n \times \Theta \to \mathbb{R}$ with $p_0 > 4$ and
$p_1 \in (2, p_0 / 2]$. -/
def AdmissibleIntegrandAssumptions {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (T : ℝ) (μ : Measure Θ) (p₀ p₁ : ℝ) (a : ℝ → StateVec n → Θ → ℝ) : Prop :=
  4 < p₀ ∧ 2 < p₁ ∧ p₁ ≤ p₀ / 2 ∧
  (∃ c_a : ℝ, ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n, c_a ≤ a t x θ) ∧
  (∀ᵐ θ ∂μ, Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦ a p.1.1 p.2 θ)) ∧
  (∀ t ∈ Icc 0 T, ∀ x : StateVec n, Measurable (fun θ ↦ a t x θ)) ∧
  (∀ᵐ θ ∂μ, (∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ a t x θ)) ∧
    Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦ fderiv ℝ (fun y ↦ a p.1.1 y θ) p.2)) ∧
  (∀ t ∈ Icc 0 T, ∀ x : StateVec n, Measurable (fun θ ↦ fderiv ℝ (fun y ↦ a t y θ) x)) ∧
  (∃ (C_lip : ℝ) (g_lip : Θ → ℝ), 0 < C_lip ∧ (∀ᵐ θ ∂μ, 0 ≤ g_lip θ) ∧
    MemLp g_lip (ENNReal.ofReal (conjugateExp p₁)) μ ∧
    ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x y : StateVec n,
      |a t x θ - a t y θ| ≤
        ((C_lip * ‖x‖ ^ (p₁ - 1) + g_lip θ) + (C_lip * ‖y‖ ^ (p₁ - 1) + g_lip θ)) * ‖x - y‖) ∧
  Integrable (fun θ ↦ sSup ((fun t ↦ |a t 0 θ|) '' Icc 0 T)) μ ∧
  (∃ (C_der : ℝ) (g_der : Θ → ℝ), 0 < C_der ∧ (∀ᵐ θ ∂μ, 0 ≤ g_der θ) ∧
    MemLp g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ ∧
    ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x y : StateVec n,
      ‖fderiv ℝ (fun z ↦ a t z θ) x - fderiv ℝ (fun z ↦ a t z θ) y‖ ≤
        ((C_der * ‖x‖ ^ (p₁ - 2) + g_der θ) + (C_der * ‖y‖ ^ (p₁ - 2) + g_der θ)) * ‖x - y‖) ∧
  MemLp (fun θ ↦ sSup ((fun t ↦ ‖fderiv ℝ (fun z ↦ a t z θ) 0‖) '' Icc 0 T))
    (ENNReal.ofReal (conjugateExp p₁)) μ

theorem admissibleIntegrandAssumptions_def {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (T : ℝ) (μ : Measure Θ) (p₀ p₁ : ℝ) (a : ℝ → StateVec n → Θ → ℝ) :
    AdmissibleIntegrandAssumptions T μ p₀ p₁ a =
      (4 < p₀ ∧ 2 < p₁ ∧ p₁ ≤ p₀ / 2 ∧
      (∃ c_a : ℝ, ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n, c_a ≤ a t x θ) ∧
      (∀ᵐ θ ∂μ, Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦ a p.1.1 p.2 θ)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : StateVec n, Measurable (fun θ ↦ a t x θ)) ∧
      (∀ᵐ θ ∂μ, (∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ a t x θ)) ∧
        Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
          fderiv ℝ (fun y ↦ a p.1.1 y θ) p.2)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : StateVec n, Measurable (fun θ ↦ fderiv ℝ (fun y ↦ a t y θ) x)) ∧
      (∃ (C_lip : ℝ) (g_lip : Θ → ℝ), 0 < C_lip ∧ (∀ᵐ θ ∂μ, 0 ≤ g_lip θ) ∧
        MemLp g_lip (ENNReal.ofReal (conjugateExp p₁)) μ ∧
        ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x y : StateVec n,
          |a t x θ - a t y θ| ≤
            ((C_lip * ‖x‖ ^ (p₁ - 1) + g_lip θ) +
              (C_lip * ‖y‖ ^ (p₁ - 1) + g_lip θ)) * ‖x - y‖) ∧
      Integrable (fun θ ↦ sSup ((fun t ↦ |a t 0 θ|) '' Icc 0 T)) μ ∧
      (∃ (C_der : ℝ) (g_der : Θ → ℝ), 0 < C_der ∧ (∀ᵐ θ ∂μ, 0 ≤ g_der θ) ∧
        MemLp g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ ∧
        ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x y : StateVec n,
          ‖fderiv ℝ (fun z ↦ a t z θ) x - fderiv ℝ (fun z ↦ a t z θ) y‖ ≤
            ((C_der * ‖x‖ ^ (p₁ - 2) + g_der θ) +
              (C_der * ‖y‖ ^ (p₁ - 2) + g_der θ)) * ‖x - y‖) ∧
      MemLp (fun θ ↦ sSup ((fun t ↦ ‖fderiv ℝ (fun z ↦ a t z θ) 0‖) '' Icc 0 T))
        (ENNReal.ofReal (conjugateExp p₁)) μ) := by rfl

@[simp, grind =]
theorem admissibleIntegrandAssumptions_iff {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    {T : ℝ} {μ : Measure Θ} {p₀ p₁ : ℝ} {a : ℝ → StateVec n → Θ → ℝ} :
    AdmissibleIntegrandAssumptions T μ p₀ p₁ a ↔
      4 < p₀ ∧ 2 < p₁ ∧ p₁ ≤ p₀ / 2 ∧
      (∃ c_a : ℝ, ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n, c_a ≤ a t x θ) ∧
      (∀ᵐ θ ∂μ, Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦ a p.1.1 p.2 θ)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : StateVec n, Measurable (fun θ ↦ a t x θ)) ∧
      (∀ᵐ θ ∂μ, (∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ a t x θ)) ∧
        Continuous (fun p : Icc (0 : ℝ) T × StateVec n ↦
          fderiv ℝ (fun y ↦ a p.1.1 y θ) p.2)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : StateVec n, Measurable (fun θ ↦ fderiv ℝ (fun y ↦ a t y θ) x)) ∧
      (∃ (C_lip : ℝ) (g_lip : Θ → ℝ), 0 < C_lip ∧ (∀ᵐ θ ∂μ, 0 ≤ g_lip θ) ∧
        MemLp g_lip (ENNReal.ofReal (conjugateExp p₁)) μ ∧
        ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x y : StateVec n,
          |a t x θ - a t y θ| ≤
            ((C_lip * ‖x‖ ^ (p₁ - 1) + g_lip θ) +
              (C_lip * ‖y‖ ^ (p₁ - 1) + g_lip θ)) * ‖x - y‖) ∧
      Integrable (fun θ ↦ sSup ((fun t ↦ |a t 0 θ|) '' Icc 0 T)) μ ∧
      (∃ (C_der : ℝ) (g_der : Θ → ℝ), 0 < C_der ∧ (∀ᵐ θ ∂μ, 0 ≤ g_der θ) ∧
        MemLp g_der (ENNReal.ofReal (p₁ / (p₁ - 2))) μ ∧
        ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x y : StateVec n,
          ‖fderiv ℝ (fun z ↦ a t z θ) x - fderiv ℝ (fun z ↦ a t z θ) y‖ ≤
            ((C_der * ‖x‖ ^ (p₁ - 2) + g_der θ) +
              (C_der * ‖y‖ ^ (p₁ - 2) + g_der θ)) * ‖x - y‖) ∧
      MemLp (fun θ ↦ sSup ((fun t ↦ ‖fderiv ℝ (fun z ↦ a t z θ) 0‖) '' Icc 0 T))
        (ENNReal.ofReal (conjugateExp p₁)) μ := by rfl

/-- Constant random variable $c \in L^1_\mu(\Theta, \mathbb{R})$ on a finite-measure space. -/
def constL1 {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ] (c : ℝ) :
    Lp ℝ 1 μ :=
  Lp.const 1 μ c

theorem constL1_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ] (c : ℝ) :
    constL1 μ c = Lp.const 1 μ c := by rfl

@[simp]
theorem coeFn_constL1 {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ] (c : ℝ) :
    (constL1 μ c : Θ → ℝ) =ᵐ[μ] Function.const Θ c :=
  Lp.coeFn_const 1 μ c

/-- Standing minimal assumptions on the risk measure
$\mathcal{R} : L^1_\mu(\Theta) \to (-\infty, +\infty]$ (`\label{ass:sigma_1}`): properness (never
$-\infty$, finite somewhere), convexity, $\mu$-a.e. monotonicity, finiteness on deterministic
constants, lower semi-continuity, and non-empty interior of its effective domain. -/
def RiskMeasureAssumptions {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    (R : Lp ℝ 1 μ → EReal) : Prop :=
  (∀ W : Lp ℝ 1 μ, R W ≠ ⊥) ∧
  (∃ W₀ : Lp ℝ 1 μ, R W₀ < ⊤) ∧
  (∀ (W₁ W₂ : Lp ℝ 1 μ) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
    R (lam • W₁ + (1 - lam) • W₂) ≤ (lam : EReal) * R W₁ + ((1 - lam : ℝ) : EReal) * R W₂) ∧
  (∀ W₁ W₂ : Lp ℝ 1 μ, (W₂ : Θ → ℝ) ≤ᵐ[μ] (W₁ : Θ → ℝ) → R W₂ ≤ R W₁) ∧
  (∀ c : ℝ, R (constL1 μ c) < ⊤) ∧
  LowerSemicontinuous R ∧
  (interior {W : Lp ℝ 1 μ | R W < ⊤}).Nonempty

theorem riskMeasureAssumptions_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasure μ] (R : Lp ℝ 1 μ → EReal) :
    RiskMeasureAssumptions μ R =
      ((∀ W : Lp ℝ 1 μ, R W ≠ ⊥) ∧
      (∃ W₀ : Lp ℝ 1 μ, R W₀ < ⊤) ∧
      (∀ (W₁ W₂ : Lp ℝ 1 μ) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
        R (lam • W₁ + (1 - lam) • W₂) ≤ (lam : EReal) * R W₁ + ((1 - lam : ℝ) : EReal) * R W₂) ∧
      (∀ W₁ W₂ : Lp ℝ 1 μ, (W₂ : Θ → ℝ) ≤ᵐ[μ] (W₁ : Θ → ℝ) → R W₂ ≤ R W₁) ∧
      (∀ c : ℝ, R (constL1 μ c) < ⊤) ∧
      LowerSemicontinuous R ∧
      (interior {W : Lp ℝ 1 μ | R W < ⊤}).Nonempty) := by rfl

@[simp, grind =]
theorem riskMeasureAssumptions_iff {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] {R : Lp ℝ 1 μ → EReal} :
    RiskMeasureAssumptions μ R ↔
      (∀ W : Lp ℝ 1 μ, R W ≠ ⊥) ∧
      (∃ W₀ : Lp ℝ 1 μ, R W₀ < ⊤) ∧
      (∀ (W₁ W₂ : Lp ℝ 1 μ) (lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
        R (lam • W₁ + (1 - lam) • W₂) ≤ (lam : EReal) * R W₁ + ((1 - lam : ℝ) : EReal) * R W₂) ∧
      (∀ W₁ W₂ : Lp ℝ 1 μ, (W₂ : Θ → ℝ) ≤ᵐ[μ] (W₁ : Θ → ℝ) → R W₂ ≤ R W₁) ∧
      (∀ c : ℝ, R (constL1 μ c) < ⊤) ∧
      LowerSemicontinuous R ∧
      (interior {W : Lp ℝ 1 μ | R W < ⊤}).Nonempty := by rfl

/-- Standing assumptions on the integral control running cost integrand
$f : [0, T] \times \mathbb{R}^k \to \mathbb{R}$ (`\label{ass:running_cost}`). -/
def ControlCostAssumptions {k : ℕ} (T q : ℝ) (f : ℝ → ControlVec k → ℝ) : Prop :=
  1 < q ∧
  (∀ v : ControlVec k, AEStronglyMeasurable (fun t ↦ f t v) (timeMeasure T)) ∧
  (∀ᵐ t ∂timeMeasure T, Continuous (f t) ∧ ConvexOn ℝ univ (f t)) ∧
  (∃ (gMinus : ℝ → ℝ) (C' : ℝ), 0 < C' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ gMinus t) ∧
    Integrable gMinus (timeMeasure T) ∧
    ∀ᵐ t ∂timeMeasure T, ∀ v : ControlVec k, C' * ‖v‖ ^ q - gMinus t ≤ f t v) ∧
  (∃ (v' : ControlVec k) (gPlus : ℝ → ℝ), (∀ᵐ t ∂timeMeasure T, 0 ≤ gPlus t) ∧
    Integrable gPlus (timeMeasure T) ∧
    ∀ᵐ t ∂timeMeasure T, |f t v'| ≤ gPlus t) ∧
  (∃ (C'' : ℝ) (h : ℝ → ℝ), 0 < C'' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ h t) ∧
    Integrable h (timeMeasure T) ∧
    ∀ᵐ t ∂timeMeasure T, ∀ v : ControlVec k, f t v ≤ h t + C'' * ‖v‖ ^ q)

theorem controlCostAssumptions_def {k : ℕ} (T q : ℝ) (f : ℝ → ControlVec k → ℝ) :
    ControlCostAssumptions T q f =
      (1 < q ∧
      (∀ v : ControlVec k, AEStronglyMeasurable (fun t ↦ f t v) (timeMeasure T)) ∧
      (∀ᵐ t ∂timeMeasure T, Continuous (f t) ∧ ConvexOn ℝ univ (f t)) ∧
      (∃ (gMinus : ℝ → ℝ) (C' : ℝ), 0 < C' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ gMinus t) ∧
        Integrable gMinus (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ v : ControlVec k, C' * ‖v‖ ^ q - gMinus t ≤ f t v) ∧
      (∃ (v' : ControlVec k) (gPlus : ℝ → ℝ), (∀ᵐ t ∂timeMeasure T, 0 ≤ gPlus t) ∧
        Integrable gPlus (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, |f t v'| ≤ gPlus t) ∧
      (∃ (C'' : ℝ) (h : ℝ → ℝ), 0 < C'' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ h t) ∧
        Integrable h (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ v : ControlVec k, f t v ≤ h t + C'' * ‖v‖ ^ q)) := by rfl

@[simp, grind =]
theorem controlCostAssumptions_iff {k : ℕ} {T q : ℝ} {f : ℝ → ControlVec k → ℝ} :
    ControlCostAssumptions T q f ↔
      1 < q ∧
      (∀ v : ControlVec k, AEStronglyMeasurable (fun t ↦ f t v) (timeMeasure T)) ∧
      (∀ᵐ t ∂timeMeasure T, Continuous (f t) ∧ ConvexOn ℝ univ (f t)) ∧
      (∃ (gMinus : ℝ → ℝ) (C' : ℝ), 0 < C' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ gMinus t) ∧
        Integrable gMinus (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ v : ControlVec k, C' * ‖v‖ ^ q - gMinus t ≤ f t v) ∧
      (∃ (v' : ControlVec k) (gPlus : ℝ → ℝ), (∀ᵐ t ∂timeMeasure T, 0 ≤ gPlus t) ∧
        Integrable gPlus (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, |f t v'| ≤ gPlus t) ∧
      (∃ (C'' : ℝ) (h : ℝ → ℝ), 0 < C'' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ h t) ∧
        Integrable h (timeMeasure T) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ v : ControlVec k, f t v ≤ h t + C'' * ‖v‖ ^ q) := by rfl

/-- Quantitative $C^{1,1}$ smoothness assumption on the vector fields $F_1, \dots, F_k$ with
explicit Jacobian Lipschitz constant $L' > 0$ (`\label{ass:fields_C1}`). -/
def SmoothFieldAssumptionsWith {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) (L' : ℝ) : Prop :=
  0 < L' ∧
  (∀ (i : Fin k) (θ : Θ), ContDiff ℝ 1 (fun x ↦ F i x θ)) ∧
  (∀ i : Fin k, Measurable (fun p : StateVec n × Θ ↦ fderiv ℝ (fun x ↦ F i x p.2) p.1)) ∧
  (∀ᵐ θ ∂μ, ∀ (i : Fin k) (x₁ x₂ : StateVec n),
    ‖fderiv ℝ (fun x ↦ F i x θ) x₁ - fderiv ℝ (fun x ↦ F i x θ) x₂‖ ≤ L' * ‖x₁ - x₂‖)

theorem smoothFieldAssumptionsWith_def {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) (L' : ℝ) :
    SmoothFieldAssumptionsWith F μ L' =
      (0 < L' ∧
      (∀ (i : Fin k) (θ : Θ), ContDiff ℝ 1 (fun x ↦ F i x θ)) ∧
      (∀ i : Fin k, Measurable (fun p : StateVec n × Θ ↦ fderiv ℝ (fun x ↦ F i x p.2) p.1)) ∧
      (∀ᵐ θ ∂μ, ∀ (i : Fin k) (x₁ x₂ : StateVec n),
        ‖fderiv ℝ (fun x ↦ F i x θ) x₁ - fderiv ℝ (fun x ↦ F i x θ) x₂‖ ≤
          L' * ‖x₁ - x₂‖)) := by rfl

@[simp, grind =]
theorem smoothFieldAssumptionsWith_iff {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} {L' : ℝ} :
    SmoothFieldAssumptionsWith F μ L' ↔
      0 < L' ∧
      (∀ (i : Fin k) (θ : Θ), ContDiff ℝ 1 (fun x ↦ F i x θ)) ∧
      (∀ i : Fin k, Measurable (fun p : StateVec n × Θ ↦ fderiv ℝ (fun x ↦ F i x p.2) p.1)) ∧
      (∀ᵐ θ ∂μ, ∀ (i : Fin k) (x₁ x₂ : StateVec n),
        ‖fderiv ℝ (fun x ↦ F i x θ) x₁ - fderiv ℝ (fun x ↦ F i x θ) x₂‖ ≤
          L' * ‖x₁ - x₂‖) := by rfl

/-- Standing $C^{1,1}$ smoothness assumption (`\label{ass:fields_C1}`): existence of $L' > 0$
satisfying `SmoothFieldAssumptionsWith F μ L'`. -/
def SmoothFieldAssumptions {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) : Prop :=
  ∃ L' : ℝ, SmoothFieldAssumptionsWith F μ L'

theorem smoothFieldAssumptions_def {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    (F : Fin k → StateVec n → Θ → StateVec n) (μ : Measure Θ) :
    SmoothFieldAssumptions F μ = ∃ L' : ℝ, SmoothFieldAssumptionsWith F μ L' := by rfl

@[simp, grind =]
theorem smoothFieldAssumptions_iff {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} :
    SmoothFieldAssumptions F μ ↔ ∃ L' : ℝ, SmoothFieldAssumptionsWith F μ L' := by rfl

theorem SmoothFieldAssumptionsWith.smoothFieldAssumptions {Θ : Type*} [MeasurableSpace Θ]
    {n k : ℕ} {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} {L' : ℝ}
    (h : SmoothFieldAssumptionsWith F μ L') : SmoothFieldAssumptions F μ := ⟨L', h⟩

/-! ### Radon-Measure Bochner Integral Operator (Lemma 3.2, `\label{lem:bochner_operator}`) -/

section RadonIntegralOperator

/-- Zero-extension of a continuous path $W \in C^0([0, T], E)$ from $[0, T]$ to $\mathbb{R}$. -/
def extendZeroIcc {E : Type*} [NormedAddCommGroup E] (T : ℝ) (W : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    E :=
  let _ := Classical.propDecidable
  if ht : t ∈ Icc 0 T then W ⟨t, ht⟩ else 0

theorem extendZeroIcc_def {E : Type*} [NormedAddCommGroup E] (T : ℝ) (W : C(Icc (0 : ℝ) T, E))
    (t : ℝ) :
    extendZeroIcc T W t =
      (let _ := Classical.propDecidable; if ht : t ∈ Icc 0 T then W ⟨t, ht⟩ else 0) := by rfl

@[simp]
theorem extendZeroIcc_of_mem {E : Type*} [NormedAddCommGroup E] {T : ℝ} (W : C(Icc (0 : ℝ) T, E))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    extendZeroIcc T W t = W ⟨t, ht⟩ := by
  classical
  simp [extendZeroIcc_def, ht]

@[simp]
theorem extendZeroIcc_add {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (W₁ W₂ : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    extendZeroIcc T (W₁ + W₂) t = extendZeroIcc T W₁ t + extendZeroIcc T W₂ t := by
  classical
  by_cases ht : t ∈ Icc 0 T <;> simp [extendZeroIcc_def, ht]

@[simp]
theorem extendZeroIcc_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (c : ℝ)
    (W : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    extendZeroIcc T (c • W) t = c • extendZeroIcc T W t := by
  classical
  by_cases ht : t ∈ Icc 0 T <;> simp [extendZeroIcc_def, ht]

theorem norm_extendZeroIcc_le {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (W : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    ‖extendZeroIcc T W t‖ ≤ ‖W‖ := by
  classical
  by_cases ht : t ∈ Icc 0 T
  · simp only [extendZeroIcc_of_mem W ht]
    exact W.norm_coe_le_norm ⟨t, ht⟩
  · simp [extendZeroIcc_def, ht]

theorem integrableOn_extendZeroIcc {E : Type*} [NormedAddCommGroup E] (T : ℝ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (W : C(Icc (0 : ℝ) T, E)) :
    IntegrableOn (extendZeroIcc T W) (Icc 0 T) ν := by
  by_cases hT : 0 ≤ T
  · have hmeas : AEStronglyMeasurable (extendZeroIcc T W) (ν.restrict (Icc 0 T)) := by
      refine (W.continuous.Icc_extend' (h := hT)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [IccExtend_of_mem hT W ht, extendZeroIcc_of_mem W ht]
    exact Integrable.of_bound hmeas ‖W‖ (Eventually.of_forall (norm_extendZeroIcc_le T W))
  · have hemp : Icc (0 : ℝ) T = ∅ := Icc_eq_empty hT
    simp [IntegrableOn, hemp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Boundedness and linearity of the Radon-measure Bochner integral operator
$\langle \nu, \cdot \rangle : C^0([0, T], E) \to E$ (`\label{lem:bochner_operator}`,
`\label{eq:def_integr_op}`), applied to $E = L^1_\mu(\Theta, \mathbb{R})$. -/
def radonIntegralCLM (T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    C(Icc (0 : ℝ) T, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun W ↦ ∫ t in Icc 0 T, extendZeroIcc T W t ∂ν
      map_add' := fun W₁ W₂ ↦ by
        simp_rw [extendZeroIcc_add]
        exact integral_add (integrableOn_extendZeroIcc T ν W₁)
          (integrableOn_extendZeroIcc T ν W₂)
      map_smul' := fun c W ↦ by
        simp_rw [extendZeroIcc_smul]
        exact integral_smul c (extendZeroIcc T W) }
    (ν.real (Icc 0 T))
    (fun W ↦ by
      calc ‖∫ t in Icc 0 T, extendZeroIcc T W t ∂ν‖
        _ ≤ ∫ t in Icc 0 T, ‖extendZeroIcc T W t‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Icc 0 T, ‖W‖ ∂ν :=
            integral_mono (integrableOn_extendZeroIcc T ν W).norm (integrable_const ‖W‖)
              (norm_extendZeroIcc_le T W)
        _ = ν.real (Icc 0 T) * ‖W‖ := by
            rw [setIntegral_const, smul_eq_mul])

@[simp, grind =]
theorem radonIntegralCLM_apply (T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (W : C(Icc (0 : ℝ) T, E)) :
    radonIntegralCLM T ν W = ∫ t in Icc 0 T, extendZeroIcc T W t ∂ν := by rfl

theorem radonIntegralCLM_eq_setIntegral {T : ℝ} (hT : 0 ≤ T) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (W : C(Icc (0 : ℝ) T, E)) :
    radonIntegralCLM T ν W = ∫ t in Icc 0 T, IccExtend hT W t ∂ν := by
  rw [radonIntegralCLM_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [extendZeroIcc_of_mem W ht, IccExtend_of_mem hT W ht]

/-- Operator-norm bound $\|\langle \nu, W \rangle\|_E \le \nu([0, T]) \|W\|_{C^0([0, T], E)}$
(`\label{lem:bochner_operator}`). -/
theorem norm_radonIntegralCLM_apply_le (T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (W : C(Icc (0 : ℝ) T, E)) :
    ‖radonIntegralCLM T ν W‖ ≤ ν.real (Icc 0 T) * ‖W‖ :=
  (ContinuousLinearMap.le_opNorm _ W).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ measureReal_nonneg _)
      (norm_nonneg W))

/-- Norm bound $\|\langle \nu, \cdot \rangle\|_{\mathcal{L}(C^0([0, T], E), E)} \le \nu([0, T])$
(`\label{lem:bochner_operator}`). -/
theorem norm_radonIntegralCLM_le (T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ‖radonIntegralCLM (E := E) T ν‖ ≤ ν.real (Icc 0 T) :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

end RadonIntegralOperator

/-! ### Running Control Cost, Full Objective, Cones, and Subdifferentials -/

/-- Integral running control cost $\rho(u) = \int_{[0, T]} f(t, u(t))\,dt$ on
$L^q([0, T], \mathbb{R}^k)$. -/
def runningCost {k : ℕ} (T : ℝ) (q : ℝ) (f : ℝ → ControlVec k → ℝ) (u : ControlLp T k q) : ℝ :=
  ∫ t, f t (u t) ∂timeMeasure T

theorem runningCost_def {k : ℕ} (T : ℝ) (q : ℝ) (f : ℝ → ControlVec k → ℝ)
    (u : ControlLp T k q) :
    runningCost T q f u = ∫ t, f t (u t) ∂timeMeasure T := by rfl

@[simp, grind =]
theorem runningCost_apply {k : ℕ} (T : ℝ) (q : ℝ) (f : ℝ → ControlVec k → ℝ)
    (u : ControlLp T k q) :
    runningCost T q f u = ∫ t, f t (u t) ∂timeMeasure T := by rfl

/-- Full risk-averse ensemble control objective
$\mathcal{I}(u) = \mathcal{R}(\mathcal{J}_u) + \alpha \rho(u) \in (-\infty, +\infty]$
(`\label{eq:def_functional}`). -/
def ensembleObjective {Θ : Type*} [MeasurableSpace Θ] {k : ℕ}
    (T q : ℝ) (μ : Measure Θ) (R : Lp ℝ 1 μ → EReal) (J : ControlLp T k q → Lp ℝ 1 μ)
    (f : ℝ → ControlVec k → ℝ) (α : ℝ) (u : ControlLp T k q) : EReal :=
  R (J u) + ((α * runningCost T q f u : ℝ) : EReal)

theorem ensembleObjective_def {Θ : Type*} [MeasurableSpace Θ] {k : ℕ}
    (T q : ℝ) (μ : Measure Θ) (R : Lp ℝ 1 μ → EReal) (J : ControlLp T k q → Lp ℝ 1 μ)
    (f : ℝ → ControlVec k → ℝ) (α : ℝ) (u : ControlLp T k q) :
    ensembleObjective T q μ R J f α u =
      R (J u) + ((α * runningCost T q f u : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem ensembleObjective_apply {Θ : Type*} [MeasurableSpace Θ] {k : ℕ}
    (T q : ℝ) (μ : Measure Θ) (R : Lp ℝ 1 μ → EReal) (J : ControlLp T k q → Lp ℝ 1 μ)
    (f : ℝ → ControlVec k → ℝ) (α : ℝ) (u : ControlLp T k q) :
    ensembleObjective T q μ R J f α u =
      R (J u) + ((α * runningCost T q f u : ℝ) : EReal) := by rfl

/-- Right-sided Gâteaux directional derivative
$\rho'(u^\star; \delta u) =
  \lim_{\tau \downarrow 0} \frac{\rho(u^\star + \tau \delta u) - \rho(u^\star)}{\tau}$
of a real-valued functional on a normed space. -/
def directionalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → ℝ) (uStar d : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun τ : ℝ ↦ (ρ (uStar + τ • d) - ρ uStar) / τ)

theorem directionalDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : E → ℝ) (uStar d : E) :
    directionalDeriv ρ uStar d =
      limUnder (𝓝[>] (0 : ℝ)) (fun τ : ℝ ↦ (ρ (uStar + τ • d) - ρ uStar) / τ) := by rfl

theorem Tendsto.directionalDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : E → ℝ} {uStar d : E} {L : ℝ}
    (h : Tendsto (fun τ : ℝ ↦ (ρ (uStar + τ • d) - ρ uStar) / τ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    directionalDeriv ρ uStar d = L :=
  h.limUnder_eq

/-- Equivalence between Mathlib's `posTangentConeAt U uStar` (`tangentConeAt ℝ≥0 U uStar`) and the
sequential Bouligand tangent-cone definition in `main.tex:1157` at any point `uStar ∈ U` of a real
normed space. -/
theorem mem_posTangentConeAt_iff_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {uStar d : E} (hu : uStar ∈ U) :
    d ∈ posTangentConeAt U uStar ↔
      ∃ (dSeq : ℕ → E) (τSeq : ℕ → ℝ),
        Tendsto dSeq atTop (𝓝 d) ∧
        (∀ m, 0 < τSeq m) ∧
        Tendsto τSeq atTop (𝓝 0) ∧
        (∀ m, uStar + τSeq m • dSeq m ∈ U) := by
  constructor
  · intro hd
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨fun _ ↦ 0, fun m ↦ 1 / ((m : ℝ) + 1), tendsto_const_nhds,
        fun m ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun m ↦ by simpa⟩
    · have hd_cl : ClusterPt d ((⊤ : Filter ℝ≥0) • 𝓝[(uStar + ·) ⁻¹' U] (0 : E)) := by
        simpa only [posTangentConeAt, tangentConeAt_def, mem_ofPred_eq] using hd
      have hseq : ∀ m : ℕ, ∃ (c : ℝ≥0) (y : E),
          ‖y‖ < 1 / ((m : ℝ) + 1) ∧ uStar + y ∈ U ∧ ‖c • y - d‖ < 1 / ((m : ℝ) + 1) := by
        intro m
        have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
        have hB1 : Metric.ball d (1 / ((m : ℝ) + 1)) ∈ 𝓝 d := Metric.ball_mem_nhds d hε
        have hB0 : {y : E | ‖y‖ < 1 / ((m : ℝ) + 1) ∧ uStar + y ∈ U} ∈ 𝓝[(uStar + ·) ⁻¹' U] 0 := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Metric.ball 0 (1 / ((m : ℝ) + 1)), Metric.ball_mem_nhds 0 hε, fun y hy ↦ ?_⟩
          exact ⟨by simpa using hy.1, hy.2⟩
        have hsmul : Set.image2 (· • ·) (univ : Set ℝ≥0)
            {y : E | ‖y‖ < 1 / ((m : ℝ) + 1) ∧ uStar + y ∈ U} ∈
            (⊤ : Filter ℝ≥0) • 𝓝[(uStar + ·) ⁻¹' U] 0 := by
          rw [← map₂_smul]
          exact image2_mem_map₂ univ_mem hB0
        rcases @Filter.nonempty_of_mem _ _ hd_cl _ (inter_mem_inf hB1 hsmul) with
          ⟨z, hzB, c, _, y, ⟨hy0, hyU⟩, rfl⟩
        exact ⟨c, y, hy0, hyU, by simpa [dist_eq_norm] using hzB⟩
      choose c y hy_norm hy_mem hcy_dist using hseq
      have hy_tend : Tendsto y atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ by simpa using (hy_norm m).le) tendsto_one_div_add_atTop_nhds_zero_nat
      have hcy_tend : Tendsto (fun m ↦ c m • y m) atTop (𝓝 d) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ (hcy_dist m).le) tendsto_one_div_add_atTop_nhds_zero_nat
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hcy_pos : ∀ᶠ m in atTop, ‖d‖ / 2 < ‖c m • y m‖ :=
        hcy_tend.norm.eventually (Ioi_mem_nhds (half_lt_self hd_pos))
      obtain ⟨M, hM⟩ := eventually_atTop.mp hcy_pos
      let c' : ℕ → ℝ≥0 := fun m ↦ c (m + M)
      let y' : ℕ → E := fun m ↦ y (m + M)
      have hc'_pos : ∀ m, 0 < (c' m : ℝ) := by
        intro m
        have hlt : 0 < ‖c' m • y' m‖ := (half_pos hd_pos).trans (hM (m + M) (Nat.le_add_left M m))
        rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c' m))] at hlt
        exact pos_of_mul_pos_left hlt (norm_nonneg _)
      refine ⟨fun m ↦ c' m • y' m, fun m ↦ (c' m : ℝ)⁻¹,
        hcy_tend.comp (tendsto_add_atTop_nat M), fun m ↦ inv_pos.mpr (hc'_pos m), ?_, fun m ↦ ?_⟩
      · have hnorm_inv : ∀ m, (c' m : ℝ)⁻¹ ≤ ‖y' m‖ / (‖d‖ / 2) := by
          intro m
          have h1 : ‖d‖ / 2 < ‖c' m • y' m‖ := hM (m + M) (Nat.le_add_left M m)
          rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c' m))] at h1
          rw [inv_eq_one_div, div_le_div_iff₀ (hc'_pos m) (half_pos hd_pos)]
          linarith
        refine squeeze_zero (fun m ↦ inv_nonneg.mpr (c' m).2) hnorm_inv ?_
        simpa [zero_div] using ((hy_tend.comp (tendsto_add_atTop_nat M)).norm).div_const (‖d‖ / 2)
      · have heq : ((c' m : ℝ)⁻¹) • (c' m • y' m) = y' m := by
          rw [NNReal.smul_def, smul_smul, inv_mul_cancel₀ (hc'_pos m).ne', one_smul]
        rw [heq]
        exact hy_mem (m + M)
  · rintro ⟨dSeq, τSeq, hd_tend, hτ_pos, hτ_tend, hmem⟩
    let cSeq : ℕ → ℝ≥0 := fun m ↦ Real.toNNReal (τSeq m)⁻¹
    refine mem_tangentConeAt_of_seq atTop cSeq (fun m ↦ τSeq m • dSeq m)
      ?_ (Eventually.of_forall hmem) ?_
    · simpa using hτ_tend.smul hd_tend
    · refine hd_tend.congr fun m ↦ ?_
      change dSeq m = (cSeq m : ℝ) • (τSeq m • dSeq m)
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hτ_pos m).le), smul_smul,
        inv_mul_cancel₀ (hτ_pos m).ne', one_smul]

/-- Integral duality pairing
$\langle W, \vartheta \rangle = \int_\Theta \vartheta(\theta) W(\theta)\,d\mu(\theta)$
between $L^1_\mu(\Theta, \mathbb{R})$ and $L^\infty_\mu(\Theta, \mathbb{R})$. -/
def riskPairing {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [SigmaFinite μ] :
    Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ ⊤ μ →ₗ[ℝ] ℝ where
  toFun W :=
    { toFun := fun ϑ ↦ Lp.toDual ℝ μ ⊤ 1 ϑ W
      map_add' := fun ϑ₁ ϑ₂ ↦ by simp [map_add]
      map_smul' := fun c ϑ ↦ by simp [map_smul] }
  map_add' W₁ W₂ := by ext ϑ; simp [map_add]
  map_smul' c W := by ext ϑ; simp [map_smul]

@[simp, grind =]
theorem riskPairing_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [SigmaFinite μ]
    (W : Lp ℝ 1 μ) (ϑ : Lp ℝ ⊤ μ) :
    riskPairing μ W ϑ = ∫ θ, ϑ θ * W θ ∂μ :=
  Lp.toDual_apply ϑ W

/-- Convex subdifferential $\partial \mathcal{R}(W) \subseteq L^\infty_\mu(\Theta, \mathbb{R})$ of
an extended-real risk measure $\mathcal{R} : L^1_\mu(\Theta) \to \overline{\mathbb{R}}$, defined via
`TauCeti.subdifferential` and `riskPairing`. -/
def riskSubdifferential {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [SigmaFinite μ]
    (R : Lp ℝ 1 μ → EReal) (W : Lp ℝ 1 μ) : Set (Lp ℝ ⊤ μ) :=
  TauCeti.subdifferential (riskPairing μ) R W

theorem riskSubdifferential_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [SigmaFinite μ]
    (R : Lp ℝ 1 μ → EReal) (W : Lp ℝ 1 μ) :
    riskSubdifferential μ R W = TauCeti.subdifferential (riskPairing μ) R W := by rfl

@[simp, grind =]
theorem mem_riskSubdifferential_iff {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [SigmaFinite μ]
    {R : Lp ℝ 1 μ → EReal} {W : Lp ℝ 1 μ} {ϑ : Lp ℝ ⊤ μ} :
    ϑ ∈ riskSubdifferential μ R W ↔
      R W ≠ ⊥ ∧ R W ≠ ⊤ ∧
      ∀ W' : Lp ℝ 1 μ, R W + ((∫ θ, ϑ θ * (W' - W) θ ∂μ : ℝ) : EReal) ≤ R W' := by
  rw [riskSubdifferential_def, TauCeti.mem_subdifferential_iff]
  simp only [riskPairing_apply]

section ControlDuality

/-- Helper synthesizing `Fact (1 ≤ ENNReal.ofReal q)` from `1 < q`. -/
theorem fact_one_le_ofReal_of_one_lt {q : ℝ} (hq : 1 < q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨ENNReal.one_le_ofReal.mpr hq.le⟩

/-- Helper synthesizing `Fact (1 ≤ ENNReal.ofReal (conjugateExp q))` from `1 < q`. -/
theorem fact_one_le_ofReal_conjugateExp {q : ℝ} (hq : 1 < q) :
    Fact (1 ≤ ENNReal.ofReal (conjugateExp q)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by
    rw [conjugateExp_apply, le_div_iff₀ (sub_pos.mpr hq)]
    linarith)⟩

/-- Hölder conjugacy between `ENNReal.ofReal q` and `ENNReal.ofReal (conjugateExp q)` for
$1 < q < \infty$. -/
theorem holderConjugate_ofReal_conjugateExp {q : ℝ} (hq : 1 < q) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (conjugateExp q)) := by
  have hq0 : 0 < q := by linarith
  have hq'1 : 1 < conjugateExp q := by
    rw [conjugateExp_apply, one_lt_div (sub_pos.mpr hq)]
    linarith
  have hq'0 : 0 < conjugateExp q := by linarith
  rw [ENNReal.holderConjugate_iff]
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hq'0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hq'0.le)]
  have hsum : q⁻¹ + (conjugateExp q)⁻¹ = 1 := by
    rw [conjugateExp_apply]
    have h1 : q ≠ 0 := hq0.ne'
    have h2 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
    field_simp [h1, h2]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- Continuous bilinear integral duality pairing
$\langle u, w \rangle = \int_{[0, T]} \langle u(t), w(t) \rangle\,dt$ between
$L^q([0, T], \mathbb{R}^k)$ and $L^{q'}([0, T], \mathbb{R}^k)$ for $1 < q < \infty$. -/
def controlPairingCLM (T : ℝ) (k : ℕ) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))] :
    ControlLp T k q →L[ℝ] ControlDualLp T k q →L[ℝ] ℝ :=
  have _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (conjugateExp q)) :=
    holderConjugate_ofReal_conjugateExp hq
  ContinuousLinearMap.lpPairing (timeMeasure T)
    (ENNReal.ofReal q) (ENNReal.ofReal (conjugateExp q)) (innerSL ℝ)

@[simp, grind =]
theorem controlPairingCLM_apply (T : ℝ) (k : ℕ) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))]
    (u : ControlLp T k q) (w : ControlDualLp T k q) :
    controlPairingCLM T k hq u w = ∫ t, ⟪u t, w t⟫_ℝ ∂timeMeasure T := by
  have _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (conjugateExp q)) :=
    holderConjugate_ofReal_conjugateExp hq
  change ((ContinuousLinearMap.lpPairing (timeMeasure T)
    (ENNReal.ofReal q) (ENNReal.ofReal (conjugateExp q)) (innerSL ℝ)) u) w = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rfl

/-- Linear bilinear form underlying `controlPairingCLM`. -/
def controlPairing (T : ℝ) (k : ℕ) {q : ℝ} (hq : 1 < q) :
    ControlLp T k q →ₗ[ℝ] ControlDualLp T k q →ₗ[ℝ] ℝ :=
  have _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_of_one_lt hq
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp q)) := fact_one_le_ofReal_conjugateExp hq
  { toFun := fun u ↦ (controlPairingCLM T k hq u).toLinearMap
    map_add' := fun u₁ u₂ ↦ by
      ext w
      change controlPairingCLM T k hq (u₁ + u₂) w =
        controlPairingCLM T k hq u₁ w + controlPairingCLM T k hq u₂ w
      simp
    map_smul' := fun c u ↦ by
      ext w
      change controlPairingCLM T k hq (c • u) w = c * controlPairingCLM T k hq u w
      simp }

@[simp, grind =]
theorem controlPairing_apply (T : ℝ) (k : ℕ) {q : ℝ} (hq : 1 < q)
    (u : ControlLp T k q) (w : ControlDualLp T k q) :
    controlPairing T k hq u w = ∫ t, ⟪u t, w t⟫_ℝ ∂timeMeasure T := by
  have _ : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_of_one_lt hq
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp q)) := fact_one_le_ofReal_conjugateExp hq
  exact controlPairingCLM_apply T k hq u w

/-- Convex subdifferential $\partial \rho(u^\star) \subseteq L^{q'}([0, T], \mathbb{R}^k)$ of the
integral control cost $\rho$, defined via `TauCeti.subdifferential` and `controlPairing`. -/
def runningCostSubdifferential {k : ℕ} (T : ℝ) {q : ℝ} (hq : 1 < q)
    (f : ℝ → ControlVec k → ℝ) (uStar : ControlLp T k q) : Set (ControlDualLp T k q) :=
  TauCeti.subdifferential (controlPairing T k hq)
    (fun u ↦ ((runningCost T q f u : ℝ) : EReal)) uStar

theorem runningCostSubdifferential_def {k : ℕ} (T : ℝ) {q : ℝ} (hq : 1 < q)
    (f : ℝ → ControlVec k → ℝ) (uStar : ControlLp T k q) :
    runningCostSubdifferential T hq f uStar =
      TauCeti.subdifferential (controlPairing T k hq)
        (fun u ↦ ((runningCost T q f u : ℝ) : EReal)) uStar := by rfl

@[simp, grind =]
theorem mem_runningCostSubdifferential_iff {k : ℕ} {T q : ℝ} (hq : 1 < q)
    {f : ℝ → ControlVec k → ℝ} {uStar : ControlLp T k q} {η : ControlDualLp T k q} :
    η ∈ runningCostSubdifferential T hq f uStar ↔
      ∀ u : ControlLp T k q,
        runningCost T q f uStar + ∫ t, ⟪(u - uStar) t, η t⟫_ℝ ∂timeMeasure T ≤
          runningCost T q f u := by
  rw [runningCostSubdifferential_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [controlPairing_apply]

/-- Convex-analysis normal cone $N_{\mathcal{U}}(u^\star) \subseteq L^{q'}([0, T], \mathbb{R}^k)$
(`main.tex:1176`): elements $w \in L^{q'}([0, T], \mathbb{R}^k)$ satisfying
$\langle w, u - u^\star \rangle \le 0$ for every $u \in \mathcal{U}$. -/
def controlNormalCone (T : ℝ) (k : ℕ) (q : ℝ)
    (U : Set (ControlLp T k q)) (uStar : ControlLp T k q) : Set (ControlDualLp T k q) :=
  {w | ∀ u ∈ U, ∫ t, ⟪w t, (u - uStar) t⟫_ℝ ∂timeMeasure T ≤ 0}

theorem controlNormalCone_def (T : ℝ) (k : ℕ) (q : ℝ)
    (U : Set (ControlLp T k q)) (uStar : ControlLp T k q) :
    controlNormalCone T k q U uStar =
      {w | ∀ u ∈ U, ∫ t, ⟪w t, (u - uStar) t⟫_ℝ ∂timeMeasure T ≤ 0} := by rfl

@[simp, grind =]
theorem mem_controlNormalCone_iff {T : ℝ} {k : ℕ} {q : ℝ}
    {U : Set (ControlLp T k q)} {uStar : ControlLp T k q} {w : ControlDualLp T k q} :
    w ∈ controlNormalCone T k q U uStar ↔
      ∀ u ∈ U, ∫ t, ⟪w t, (u - uStar) t⟫_ℝ ∂timeMeasure T ≤ 0 := by rfl

end ControlDuality

end Papers.arxiv_2605_02791
