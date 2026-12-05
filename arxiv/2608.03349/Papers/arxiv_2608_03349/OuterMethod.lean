module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bertolazzi, Alberto De Marchi,
   Davide Stocco, "Dynamic Proximal Point Method for Unconstrained Minimization",
   arXiv:2608.03349, https://arxiv.org/abs/2608.03349v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03349.InnerSolver

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Outer Dynamic Proximal Point Method, Invariants, and Monotone Descent

This module formalizes the outer dynamic proximal point loop from Sections 2 and 3.3, Algorithm 1,
and Table 1 of Enrico Bertolazzi, Alberto De Marchi, and Davide Stocco, "Dynamic Proximal Point
Method for Unconstrained Minimization" (`arXiv:2608.03349v1`), on `EuclideanSpace ℝ (Fin n)`:

1. **Outer stationarity test**: `outerStationarityTest`, matching `0 < n` and
   `l1VecNorm (gradient f x) / n < tauOuter`, together with its zero-gradient lemma.
2. **Outer configuration and Table 1 instantiation**: `OuterParams`, `OuterParams.WellFormed`,
   dot-projection lemmas, `table1OuterParams`, and `table1OuterParams_wellFormed`.
3. **Outer state machine**: `OuterStatus`, `OuterState`, `OuterState.Invariant`,
   `initOuterState`, `classifyInnerOutcome`, `outerStep`, `outerRunAux`, and `outerRun`.
4. **Invariant preservation and proximal descent theorems**: `outerStep_invariant`,
   `outerRun_invariant`, `outerStep_obj_le`, `outerStep_obj_lt_of_ne`, `outerRun_obj_le`, and
   `outerRun_obj_lt_of_ne`.
5. **Concrete `Fin 2` witness**: `outerRun_quadratic_fin2_witness` on the non-diagonal
   positive definite quadratic objective $f(x_0, x_1) = x_0^2 + x_0 x_1 + x_1^2$ from $(1, 1)$
   with `table1OuterParams`.

## Main declarations

- `Papers.arxiv_2608_03349.outerStationarityTest`,
  `Papers.arxiv_2608_03349.outerStationarityTest_zero_grad`.
- `Papers.arxiv_2608_03349.OuterParams`, `Papers.arxiv_2608_03349.OuterParams.WellFormed`,
  `Papers.arxiv_2608_03349.table1OuterParams`,
  `Papers.arxiv_2608_03349.table1OuterParams_wellFormed`.
- `Papers.arxiv_2608_03349.OuterStatus`, `Papers.arxiv_2608_03349.OuterState`,
  `Papers.arxiv_2608_03349.OuterState.Invariant`, `Papers.arxiv_2608_03349.initOuterState`,
  `Papers.arxiv_2608_03349.classifyInnerOutcome`, `Papers.arxiv_2608_03349.outerStep`,
  `Papers.arxiv_2608_03349.outerRunAux`, `Papers.arxiv_2608_03349.outerRun`.
- `Papers.arxiv_2608_03349.outerStep_invariant`,
  `Papers.arxiv_2608_03349.outerRun_invariant`,
  `Papers.arxiv_2608_03349.outerStep_obj_le`,
  `Papers.arxiv_2608_03349.outerStep_obj_lt_of_ne`,
  `Papers.arxiv_2608_03349.outerRun_obj_le`.
- `Papers.arxiv_2608_03349.outerRun_quadratic_fin2_witness`.

## Source correspondence

- `arxiv_v1.tex`:
  - Section 2 and Algorithm 1 (`alg:algo-base`): `OuterStatus`, `OuterState`, `initOuterState`,
    `outerStep`, `outerRunAux`, `outerRun`.
  - Section 3.3 (`sec:check:convergence`, `eq:outer-stationarity`): `outerStationarityTest`,
    `classifyInnerOutcome`, outer termination and stagnation counters in `outerStep`.
  - Table 1 (`tab:values`) and Section 4.1: `OuterParams`, `table1OuterParams`.

## Formalization Notes

None within the scope of this module.
-/

@[expose] public section

open Matrix
open scoped BigOperators ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2608_03349

/-! ### 1. Outer stationarity test -/

section OuterStationarity

/-- Outer stationarity criterion `0 < n ∧ l1VecNorm (gradient f x) / n < tauOuter`. -/
noncomputable def outerStationarityTest {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (tauOuter : ℝ) : Prop :=
  0 < n ∧ l1VecNorm (gradient f x) / (n : ℝ) < tauOuter

/-- Definitional unfolding of `outerStationarityTest`. -/
theorem outerStationarityTest_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (tauOuter : ℝ) :
    outerStationarityTest f x tauOuter =
      (0 < n ∧ l1VecNorm (gradient f x) / (n : ℝ) < tauOuter) := rfl

/-- Logical equivalence characterization of `outerStationarityTest`. -/
@[simp, grind =] theorem outerStationarityTest_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (tauOuter : ℝ) :
    outerStationarityTest f x tauOuter ↔
      0 < n ∧ l1VecNorm (gradient f x) / (n : ℝ) < tauOuter := Iff.rfl

/-- A point with vanishing objective gradient satisfies `outerStationarityTest` whenever `0 < n`
and `0 < tauOuter`. -/
theorem outerStationarityTest_zero_grad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {tauOuter : ℝ}
    (hgrad : gradient f x = 0) (hn : 0 < n) (htau : 0 < tauOuter) :
    outerStationarityTest f x tauOuter := by
  rw [outerStationarityTest_iff, hgrad, l1VecNorm_zero, zero_div]
  exact ⟨hn, htau⟩

/-- Failing `outerStationarityTest` under `0 < n` and `0 < tauOuter` forces a nonzero gradient. -/
theorem gradient_ne_zero_of_not_outerStationarityTest {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {tauOuter : ℝ} (hn : 0 < n) (htau : 0 < tauOuter)
    (hnot : ¬ outerStationarityTest f x tauOuter) : gradient f x ≠ 0 := by
  intro h0
  exact hnot (outerStationarityTest_zero_grad h0 hn htau)

end OuterStationarity

/-! ### 2. Outer configuration and benchmark instantiation -/

section OuterConfiguration

/-- Algorithmic parameters for the outer dynamic proximal point method. -/
structure OuterParams where
  /-- Inner solver parameter configuration. -/
  inner : InnerParams
  /-- Outer proximal scalar weight-update parameter configuration. -/
  weight : WeightUpdateParams
  /-- Outer normalized $\ell_1$ gradient stationarity tolerance. -/
  tauOuter : ℝ
  /-- Strictly positive lower safeguarding bound for adaptive diagonal weights. -/
  epsMin : ℝ
  /-- Initial scalar proximal regularization weight. -/
  cxInit : ℝ
  /-- Number of consecutive scaled-converged outer steps permitting outer termination. -/
  nScaled : ℕ
  /-- Number of consecutive stagnated inner solves triggering outer stagnation termination. -/
  nStagnationOuter : ℕ
  /-- Maximum number of outer iterations. -/
  ellMax : ℕ

/-- Admissibility conditions on an `OuterParams` configuration. -/
def OuterParams.WellFormed (p : OuterParams) : Prop :=
  p.inner.WellFormed ∧ p.weight.WellFormed ∧ 0 < p.tauOuter ∧ 0 < p.epsMin ∧
    p.weight.cxmin ≤ p.cxInit ∧ p.cxInit ≤ p.weight.cxmax ∧ 0 < p.nScaled ∧
    0 < p.nStagnationOuter ∧ 0 < p.ellMax

/-- Equivalence characterization of `OuterParams.WellFormed`. -/
theorem OuterParams.WellFormed_def (p : OuterParams) :
    p.WellFormed ↔
      p.inner.WellFormed ∧ p.weight.WellFormed ∧ 0 < p.tauOuter ∧ 0 < p.epsMin ∧
        p.weight.cxmin ≤ p.cxInit ∧ p.cxInit ≤ p.weight.cxmax ∧ 0 < p.nScaled ∧
        0 < p.nStagnationOuter ∧ 0 < p.ellMax := Iff.rfl

namespace OuterParams.WellFormed

/-- Inner solver parameter configuration is well-formed. -/
theorem inner_wellFormed {p : OuterParams} (hp : p.WellFormed) : p.inner.WellFormed := hp.1

/-- Weight-update parameter configuration is well-formed. -/
theorem weight_wellFormed {p : OuterParams} (hp : p.WellFormed) : p.weight.WellFormed := hp.2.1

/-- Positivity of `tauOuter`. -/
theorem tauOuter_pos {p : OuterParams} (hp : p.WellFormed) : 0 < p.tauOuter := hp.2.2.1

/-- Positivity of `epsMin`. -/
theorem epsMin_pos {p : OuterParams} (hp : p.WellFormed) : 0 < p.epsMin := hp.2.2.2.1

/-- Lower bound `p.weight.cxmin ≤ p.cxInit`. -/
theorem cxInit_ge {p : OuterParams} (hp : p.WellFormed) : p.weight.cxmin ≤ p.cxInit :=
  hp.2.2.2.2.1

/-- Upper bound `p.cxInit ≤ p.weight.cxmax`. -/
theorem cxInit_le {p : OuterParams} (hp : p.WellFormed) : p.cxInit ≤ p.weight.cxmax :=
  hp.2.2.2.2.2.1

/-- Strict positivity of `cxInit`. -/
theorem cxInit_pos {p : OuterParams} (hp : p.WellFormed) : 0 < p.cxInit :=
  lt_of_lt_of_le hp.weight_wellFormed.cxmin_pos hp.cxInit_ge

/-- Positivity of `nScaled`. -/
theorem nScaled_pos {p : OuterParams} (hp : p.WellFormed) : 0 < p.nScaled :=
  hp.2.2.2.2.2.2.1

/-- Positivity of `nStagnationOuter`. -/
theorem nStagnationOuter_pos {p : OuterParams} (hp : p.WellFormed) : 0 < p.nStagnationOuter :=
  hp.2.2.2.2.2.2.2.1

/-- Positivity of `ellMax`. -/
theorem ellMax_pos {p : OuterParams} (hp : p.WellFormed) : 0 < p.ellMax :=
  hp.2.2.2.2.2.2.2.2

end OuterParams.WellFormed

/-- Benchmark outer configuration using the experimental table tolerances (`tauOuter = 10^-10`,
`cxInit = 10^-18`, `nScaled = 5`, `nStagnationOuter = 3`) paired with representative safeguarding
floor `epsMin = 10^-12` and outer iteration budget `ellMax = 1000`. -/
noncomputable def table1OuterParams : OuterParams where
  inner := table1InnerParams
  weight := table1WeightParams
  tauOuter := (1e-10 : ℝ)
  epsMin := (1e-12 : ℝ)
  cxInit := (1e-18 : ℝ)
  nScaled := 5
  nStagnationOuter := 3
  ellMax := 1000

/-- The benchmark configuration `table1OuterParams` satisfies `OuterParams.WellFormed`. -/
theorem table1OuterParams_wellFormed : table1OuterParams.WellFormed := by
  have hcxmin : table1WeightParams.cxmin = (1e-18 : ℝ) := rfl
  have hcxmax : table1WeightParams.cxmax = (1e10 : ℝ) := rfl
  refine ⟨table1InnerParams_wellFormed, table1WeightParams_wellFormed, ?_⟩
  dsimp [table1OuterParams]
  rw [hcxmin, hcxmax]
  norm_num

end OuterConfiguration

/-! ### 3. Outer state and transition machine -/

section OuterMachine

/-- Termination status of the outer dynamic proximal point loop. -/
inductive OuterStatus where
  /-- Outer loop is still running. -/
  | running
  /-- Terminated successfully by outer stationarity and inner convergence criteria. -/
  | converged
  /-- Terminated after consecutive stagnated inner solves. -/
  | stagnated
  /-- Reached the outer iteration limit while still running. -/
  | maxIterReached
  deriving DecidableEq, Repr

/-- State carried across outer iterations of the dynamic proximal point method. -/
structure OuterState (n : ℕ) where
  /-- Current outer iterate. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current proximal anchor point. -/
  xBar : EuclideanSpace ℝ (Fin n)
  /-- Current positive diagonal scaling weights. -/
  w : Fin n → ℝ
  /-- Current scalar proximal regularization weight. -/
  cx : ℝ
  /-- Consecutive outer iterations with scaled inner convergence. -/
  scaledConvCount : ℕ
  /-- Consecutive outer iterations with stagnated inner solves. -/
  stagnCount : ℕ
  /-- Consecutive outer iterations with strict unscaled inner convergence. -/
  convPatternStreak : ℕ
  /-- Current outer execution status. -/
  status : OuterStatus

/-- Structural invariant maintained at every outer step under well-formed parameters. -/
def OuterState.Invariant {n : ℕ} (p : OuterParams) (st : OuterState n) : Prop :=
  st.xBar = st.x ∧ p.weight.cxmin ≤ st.cx ∧ st.cx ≤ p.weight.cxmax ∧
    (∀ i : Fin n, p.epsMin ≤ st.w i)

/-- Definitional unfolding of `OuterState.Invariant`. -/
theorem OuterState.Invariant_def {n : ℕ} (p : OuterParams) (st : OuterState n) :
    st.Invariant p =
      (st.xBar = st.x ∧ p.weight.cxmin ≤ st.cx ∧ st.cx ≤ p.weight.cxmax ∧
        (∀ i : Fin n, p.epsMin ≤ st.w i)) := rfl

/-- Logical equivalence characterization of `OuterState.Invariant`. -/
@[simp, grind =] theorem OuterState.Invariant_iff {n : ℕ} (p : OuterParams) (st : OuterState n) :
    st.Invariant p ↔
      st.xBar = st.x ∧ p.weight.cxmin ≤ st.cx ∧ st.cx ≤ p.weight.cxmax ∧
        (∀ i : Fin n, p.epsMin ≤ st.w i) := Iff.rfl

namespace OuterState.Invariant

/-- Anchor equals current iterate under `OuterState.Invariant`. -/
theorem xBar_eq {n : ℕ} {p : OuterParams} {st : OuterState n} (hst : st.Invariant p) :
    st.xBar = st.x := hst.1

/-- Lower weight bound under `OuterState.Invariant`. -/
theorem cxmin_le_cx {n : ℕ} {p : OuterParams} {st : OuterState n} (hst : st.Invariant p) :
    p.weight.cxmin ≤ st.cx := hst.2.1

/-- Upper weight bound under `OuterState.Invariant`. -/
theorem cx_le_cxmax {n : ℕ} {p : OuterParams} {st : OuterState n} (hst : st.Invariant p) :
    st.cx ≤ p.weight.cxmax := hst.2.2.1

/-- Diagonal weight safeguarding lower bound under `OuterState.Invariant`. -/
theorem epsMin_le_w {n : ℕ} {p : OuterParams} {st : OuterState n} (hst : st.Invariant p)
    (i : Fin n) : p.epsMin ≤ st.w i := hst.2.2.2 i

/-- Strict positivity of the scalar proximal weight `st.cx`. -/
theorem cx_pos {n : ℕ} {p : OuterParams} {st : OuterState n}
    (hst : st.Invariant p) (hp : p.WellFormed) : 0 < st.cx :=
  lt_of_lt_of_le hp.weight_wellFormed.cxmin_pos hst.cxmin_le_cx

/-- Strict positivity of every diagonal scaling weight `st.w i`. -/
theorem w_pos {n : ℕ} {p : OuterParams} {st : OuterState n}
    (hst : st.Invariant p) (hp : p.WellFormed) (i : Fin n) : 0 < st.w i :=
  lt_of_lt_of_le hp.epsMin_pos (hst.epsMin_le_w i)

/-- Positive definiteness of the diagonal scaling matrix `diagWeightMatrix st.w`. -/
theorem diagWeightMatrix_posDef {n : ℕ} {p : OuterParams} {st : OuterState n}
    (hst : st.Invariant p) (hp : p.WellFormed) : (diagWeightMatrix st.w).PosDef :=
  (_root_.Papers.arxiv_2608_03349.diagWeightMatrix_posDef st.w).mpr (hst.w_pos hp)

end OuterState.Invariant

/-- Initial outer state at starting point `x0` with adaptive diagonal scaling and `cxInit`. -/
noncomputable def initOuterState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (x0 : EuclideanSpace ℝ (Fin n)) : OuterState n where
  x := x0
  xBar := x0
  w := adaptiveWeight (Optimization.hessianMatrix f x0) p.epsMin
  cx := p.cxInit
  scaledConvCount := 0
  stagnCount := 0
  convPatternStreak := 0
  status := .running

/-- Definitional unfolding of `initOuterState`. -/
theorem initOuterState_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    initOuterState f p x0 =
      { x := x0
        xBar := x0
        w := adaptiveWeight (Optimization.hessianMatrix f x0) p.epsMin
        cx := p.cxInit
        scaledConvCount := 0
        stagnCount := 0
        convPatternStreak := 0
        status := .running } := rfl

/-- Initial iterate equals `x0`. -/
@[simp, grind =] theorem initOuterState_x {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : OuterParams) (x0 : EuclideanSpace ℝ (Fin n)) :
    (initOuterState f p x0).x = x0 := rfl

/-- Initial anchor equals `x0`. -/
@[simp, grind =] theorem initOuterState_xBar {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : OuterParams) (x0 : EuclideanSpace ℝ (Fin n)) :
    (initOuterState f p x0).xBar = x0 := rfl

/-- Initial diagonal weights equal `adaptiveWeight (Optimization.hessianMatrix f x0) p.epsMin`. -/
@[simp, grind =] theorem initOuterState_w {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : OuterParams) (x0 : EuclideanSpace ℝ (Fin n)) :
    (initOuterState f p x0).w = adaptiveWeight (Optimization.hessianMatrix f x0) p.epsMin := rfl

/-- Initial scalar proximal weight equals `p.cxInit`. -/
@[simp, grind =] theorem initOuterState_cx {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : OuterParams) (x0 : EuclideanSpace ℝ (Fin n)) :
    (initOuterState f p x0).cx = p.cxInit := rfl

/-- Initial outer status is `.running`. -/
@[simp, grind =] theorem initOuterState_status {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : OuterParams) (x0 : EuclideanSpace ℝ (Fin n)) :
    (initOuterState f p x0).status = .running := rfl

/-- The initial outer state satisfies `OuterState.Invariant` whenever `p.WellFormed`. -/
theorem initOuterState_invariant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) (x0 : EuclideanSpace ℝ (Fin n)) :
    (initOuterState f p x0).Invariant p :=
  ⟨rfl, hp.cxInit_ge, hp.cxInit_le, fun i ↦ le_adaptiveWeight_epsMin _ _ i⟩

/-- Map an inner solver result and normalized merit variation `eta` to an `InnerSolveOutcome`
for outer weight adaptation. -/
noncomputable def classifyInnerOutcome {n : ℕ} (res : InnerResult n) (eta : ℝ) :
    InnerSolveOutcome := by
  classical
  exact match res.status with
    | .unscaledConverged => .unscaledConv
    | .scaledConverged => .scaledConv
    | .stalled | .smallSteps | .maxIterations =>
        if 0 < res.acceptedSteps then .limitedProgress else .interrupted
    | .stagnated => if eta < 0 then .mildFailure else .severeFailure
    | .lineSearchFailed => if eta < 0 then .mildFailure else .severeFailure

/-- Definitional unfolding of `classifyInnerOutcome`. -/
theorem classifyInnerOutcome_def {n : ℕ} (res : InnerResult n) (eta : ℝ) :
    classifyInnerOutcome res eta = by
      classical
      exact match res.status with
        | .unscaledConverged => .unscaledConv
        | .scaledConverged => .scaledConv
        | .stalled | .smallSteps | .maxIterations =>
            if 0 < res.acceptedSteps then .limitedProgress else .interrupted
        | .stagnated => if eta < 0 then .mildFailure else .severeFailure
        | .lineSearchFailed => if eta < 0 then .mildFailure else .severeFailure := rfl

/-- Outcome classification on `.unscaledConverged`. -/
theorem classifyInnerOutcome_unscaledConverged {n : ℕ} {res : InnerResult n}
    (h : res.status = .unscaledConverged) (eta : ℝ) :
    classifyInnerOutcome res eta = .unscaledConv := by
  classical
  rw [classifyInnerOutcome_def, h]

/-- Outcome classification on `.scaledConverged`. -/
theorem classifyInnerOutcome_scaledConverged {n : ℕ} {res : InnerResult n}
    (h : res.status = .scaledConverged) (eta : ℝ) :
    classifyInnerOutcome res eta = .scaledConv := by
  classical
  rw [classifyInnerOutcome_def, h]

/-- Single outer transition step of the dynamic proximal point method. -/
noncomputable def outerStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (st : OuterState n) : OuterState n := by
  classical
  exact if st.status ≠ .running then st
    else
      let res := innerSolve f st.xBar st.w st.cx p.inner st.x
      let mNew := proximalMerit f st.xBar st.w st.cx res.iterate
      let mOld := proximalMerit f st.xBar st.w st.cx st.x
      let eta := meritVariation mNew mOld
      let rNew := l1VecNorm (innerResidual f st.xBar st.w st.cx res.iterate)
      let rOld := l1VecNorm (innerResidual f st.xBar st.w st.cx st.x)
      let rho := residualReductionRatio rNew rOld
      let outcome := classifyInnerOutcome res eta
      if ¬ res.status.isAccepted then
        { x := st.x
          xBar := st.x
          w := st.w
          cx := updateCx p.weight outcome 0 eta rho st.cx
          scaledConvCount := 0
          stagnCount := 0
          convPatternStreak := 0
          status := .running }
      else
        let xNext := res.iterate
        let xBarNext := res.iterate
        let wNext := adaptiveWeight (Optimization.hessianMatrix f xNext) p.epsMin
        let streakNext :=
          if res.status = .unscaledConverged then st.convPatternStreak + 1 else 0
        let cxNext := updateCx p.weight outcome streakNext eta rho st.cx
        let scaledNext :=
          if res.status = .scaledConverged then st.scaledConvCount + 1 else 0
        let stagnNext :=
          if res.status = .stagnated then st.stagnCount + 1 else 0
        let statusNext :=
          if outerStationarityTest f xNext p.tauOuter ∧
              (res.status = .unscaledConverged ∨ p.nScaled ≤ scaledNext) then
            .converged
          else if p.nStagnationOuter ≤ stagnNext then
            .stagnated
          else
            .running
        { x := xNext
          xBar := xBarNext
          w := wNext
          cx := cxNext
          scaledConvCount := scaledNext
          stagnCount := stagnNext
          convPatternStreak := streakNext
          status := statusNext }

/-- Definitional unfolding of `outerStep`. -/
theorem outerStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (st : OuterState n) :
    outerStep f p st = by
      classical
      exact if st.status ≠ .running then st
        else
          let res := innerSolve f st.xBar st.w st.cx p.inner st.x
          let mNew := proximalMerit f st.xBar st.w st.cx res.iterate
          let mOld := proximalMerit f st.xBar st.w st.cx st.x
          let eta := meritVariation mNew mOld
          let rNew := l1VecNorm (innerResidual f st.xBar st.w st.cx res.iterate)
          let rOld := l1VecNorm (innerResidual f st.xBar st.w st.cx st.x)
          let rho := residualReductionRatio rNew rOld
          let outcome := classifyInnerOutcome res eta
          if ¬ res.status.isAccepted then
            { x := st.x
              xBar := st.x
              w := st.w
              cx := updateCx p.weight outcome 0 eta rho st.cx
              scaledConvCount := 0
              stagnCount := 0
              convPatternStreak := 0
              status := .running }
          else
            let xNext := res.iterate
            let xBarNext := res.iterate
            let wNext := adaptiveWeight (Optimization.hessianMatrix f xNext) p.epsMin
            let streakNext :=
              if res.status = .unscaledConverged then st.convPatternStreak + 1 else 0
            let cxNext := updateCx p.weight outcome streakNext eta rho st.cx
            let scaledNext :=
              if res.status = .scaledConverged then st.scaledConvCount + 1 else 0
            let stagnNext :=
              if res.status = .stagnated then st.stagnCount + 1 else 0
            let statusNext :=
              if outerStationarityTest f xNext p.tauOuter ∧
                  (res.status = .unscaledConverged ∨ p.nScaled ≤ scaledNext) then
                .converged
              else if p.nStagnationOuter ≤ stagnNext then
                .stagnated
              else
                .running
            { x := xNext
              xBar := xBarNext
              w := wNext
              cx := cxNext
              scaledConvCount := scaledNext
              stagnCount := stagnNext
              convPatternStreak := streakNext
              status := statusNext } := rfl

/-- Once outer execution is no longer `.running`, `outerStep` is a no-op. -/
theorem outerStep_of_ne_running {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    {st : OuterState n} (hne : st.status ≠ .running) : outerStep f p st = st := by
  classical
  rw [outerStep_def]
  exact ite_eq_left hne

/-- Bounded recursive runner executing up to `rem` outer steps and marking `.maxIterReached`
if still `.running` once `rem` reaches `0`. -/
noncomputable def outerRunAux {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams) :
    ℕ → OuterState n → OuterState n
  | 0, st => if st.status = .running then { st with status := .maxIterReached } else st
  | rem + 1, st => outerRunAux f p rem (outerStep f p st)

/-- Base case unfolding of `outerRunAux` at `rem = 0`. -/
theorem outerRunAux_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (st : OuterState n) :
    outerRunAux f p 0 st =
      if st.status = .running then { st with status := .maxIterReached } else st := rfl

/-- Step unfolding of `outerRunAux` at `rem + 1`. -/
theorem outerRunAux_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (rem : ℕ) (st : OuterState n) :
    outerRunAux f p (rem + 1) st = outerRunAux f p rem (outerStep f p st) := rfl

/-- Once `st.status ≠ .running`, `outerRunAux` returns `st` unchanged for any remaining budget. -/
theorem outerRunAux_of_ne_running {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams) :
    ∀ (rem : ℕ) {st : OuterState n}, st.status ≠ .running → outerRunAux f p rem st = st
  | 0, st, hne => by rw [outerRunAux_zero]; exact ite_eq_right fun h ↦ absurd h hne
  | rem + 1, st, hne => by
      rw [outerRunAux_succ, outerStep_of_ne_running f p hne]
      exact outerRunAux_of_ne_running f p rem hne

/-- Full outer dynamic proximal point run starting from `x0` with budget `p.ellMax`. -/
noncomputable def outerRun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (x0 : EuclideanSpace ℝ (Fin n)) : OuterState n :=
  outerRunAux f p p.ellMax (initOuterState f p x0)

/-- Definitional unfolding of `outerRun`. -/
theorem outerRun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    outerRun f p x0 = outerRunAux f p p.ellMax (initOuterState f p x0) := rfl

end OuterMachine

/-! ### 4. Invariants and proximal descent theorems -/

section InvariantsAndDescent

/-- `outerStep` preserves `OuterState.Invariant` whenever `p.WellFormed`. -/
theorem outerStep_invariant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    {st : OuterState n} (hp : p.WellFormed) (hst : st.Invariant p) :
    (outerStep f p st).Invariant p := by
  classical
  by_cases hrun : st.status = .running
  · rw [outerStep_def, ite_eq_right (not_not.mpr hrun)]
    dsimp only
    by_cases hacc : (innerSolve f st.xBar st.w st.cx p.inner st.x).status.isAccepted
    · rw [ite_eq_right (not_not.mpr (by simpa using hacc))]
      exact ⟨rfl,
        (updateCx_mem_Icc hp.weight_wellFormed _ _ _ _ _).1,
        (updateCx_mem_Icc hp.weight_wellFormed _ _ _ _ _).2,
        fun i ↦ le_adaptiveWeight_epsMin _ _ i⟩
    · rw [ite_eq_left (by simpa using hacc)]
      exact ⟨rfl,
        (updateCx_mem_Icc hp.weight_wellFormed _ _ _ _ _).1,
        (updateCx_mem_Icc hp.weight_wellFormed _ _ _ _ _).2,
        hst.epsMin_le_w⟩
  · rw [outerStep_of_ne_running f p hrun]
    exact hst

/-- `outerRunAux` preserves `OuterState.Invariant` whenever `p.WellFormed`. -/
theorem outerRunAux_invariant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) :
    ∀ (rem : ℕ) {st : OuterState n}, st.Invariant p → (outerRunAux f p rem st).Invariant p
  | 0, st, hst => by
      rw [outerRunAux_zero]
      split_ifs
      · exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2⟩
      · exact hst
  | rem + 1, st, hst => by
      rw [outerRunAux_succ]
      exact outerRunAux_invariant f hp rem (outerStep_invariant f hp hst)

/-- `outerRun` always ends in a state satisfying `OuterState.Invariant` whenever `p.WellFormed`. -/
theorem outerRun_invariant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) (x0 : EuclideanSpace ℝ (Fin n)) :
    (outerRun f p x0).Invariant p := by
  rw [outerRun_def]
  exact outerRunAux_invariant f hp p.ellMax (initOuterState_invariant f hp x0)

/-- `outerRunAux` always terminates in a non-running status. -/
theorem outerRunAux_status_ne_running {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : OuterParams) :
    ∀ (rem : ℕ) (st : OuterState n), (outerRunAux f p rem st).status ≠ .running
  | 0, st => by
      rw [outerRunAux_zero]
      split_ifs with h
      · simp
      · exact h
  | rem + 1, st => by
      rw [outerRunAux_succ]
      exact outerRunAux_status_ne_running f p rem (outerStep f p st)

/-- `outerRun` always terminates in a non-running status (`.converged`, `.stagnated`, or
`.maxIterReached`). -/
theorem outerRun_status_ne_running {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : OuterParams)
    (x0 : EuclideanSpace ℝ (Fin n)) : (outerRun f p x0).status ≠ .running := by
  rw [outerRun_def]
  exact outerRunAux_status_ne_running f p p.ellMax (initOuterState f p x0)

/-- Proximal monotonicity: every outer step produces nonincreasing objective value `f`. -/
theorem outerStep_obj_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    {st : OuterState n} (hp : p.WellFormed) (hst : st.Invariant p) :
    f (outerStep f p st).x ≤ f st.x := by
  classical
  by_cases hrun : st.status = .running
  · rw [outerStep_def, ite_eq_right (not_not.mpr hrun)]
    dsimp only
    by_cases hacc : (innerSolve f st.xBar st.w st.cx p.inner st.x).status.isAccepted
    · rw [ite_eq_right (not_not.mpr (by simpa using hacc))]
      dsimp only
      set res := innerSolve f st.xBar st.w st.cx p.inner st.x
      have h1 : f res.iterate ≤ proximalMerit f st.xBar st.w st.cx res.iterate :=
        le_proximalMerit f st.xBar (hst.cx_pos hp).le (fun i ↦ (hst.w_pos hp i).le) res.iterate
      have h2 : proximalMerit f st.xBar st.w st.cx res.iterate ≤
          proximalMerit f st.xBar st.w st.cx st.x :=
        innerSolve_merit_le f st.xBar st.w st.cx hp.inner_wellFormed st.x
      have h3 : proximalMerit f st.xBar st.w st.cx st.x = f st.x := by
        rw [hst.xBar_eq, proximalMerit_anchor]
      exact (h1.trans h2).trans_eq h3
    · rw [ite_eq_left (by simpa using hacc)]
  · rw [outerStep_of_ne_running f p hrun]

/-- Strict proximal objective decrease: whenever an outer step moves to a distinct iterate,
the objective `f` decreases strictly. -/
theorem outerStep_obj_lt_of_ne {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    {st : OuterState n} (hp : p.WellFormed) (hst : st.Invariant p)
    (hne : (outerStep f p st).x ≠ st.x) :
    f (outerStep f p st).x < f st.x := by
  classical
  by_cases hrun : st.status = .running
  · rw [outerStep_def, ite_eq_right (not_not.mpr hrun)] at hne ⊢
    dsimp only at hne ⊢
    by_cases hacc : (innerSolve f st.xBar st.w st.cx p.inner st.x).status.isAccepted
    · rw [ite_eq_right (not_not.mpr (by simpa using hacc))] at hne ⊢
      dsimp only at hne ⊢
      set res := innerSolve f st.xBar st.w st.cx p.inner st.x
      have hne' : res.iterate ≠ st.xBar := by simpa only [hst.xBar_eq] using hne
      have h1 : f res.iterate < proximalMerit f st.xBar st.w st.cx res.iterate :=
        lt_proximalMerit_of_ne f st.xBar (hst.cx_pos hp) (hst.w_pos hp) hne'
      have h2 : proximalMerit f st.xBar st.w st.cx res.iterate ≤
          proximalMerit f st.xBar st.w st.cx st.x :=
        innerSolve_merit_le f st.xBar st.w st.cx hp.inner_wellFormed st.x
      have h3 : proximalMerit f st.xBar st.w st.cx st.x = f st.x := by
        rw [hst.xBar_eq, proximalMerit_anchor]
      exact (h1.trans_le h2).trans_eq h3
    · rw [ite_eq_left (by simpa using hacc)] at hne
      exact absurd rfl hne
  · rw [outerStep_of_ne_running f p hrun] at hne
    exact absurd rfl hne

/-- Objective monotonicity across `outerRunAux`. -/
theorem outerRunAux_obj_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) :
    ∀ (rem : ℕ) {st : OuterState n}, st.Invariant p →
      f (outerRunAux f p rem st).x ≤ f st.x
  | 0, st, _ => by rw [outerRunAux_zero]; split_ifs <;> exact le_rfl
  | rem + 1, st, hst => by
      rw [outerRunAux_succ]
      exact (outerRunAux_obj_le f hp rem (outerStep_invariant f hp hst)).trans
        (outerStep_obj_le f hp hst)

/-- Global proximal monotonicity: `outerRun` returns an iterate with objective value at most
`f x0`. -/
theorem outerRun_obj_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) (x0 : EuclideanSpace ℝ (Fin n)) :
    f (outerRun f p x0).x ≤ f x0 := by
  rw [outerRun_def]
  exact outerRunAux_obj_le f hp p.ellMax (initOuterState_invariant f hp x0)

/-- Strict objective decrease across `outerRunAux` whenever the final iterate differs from `st.x`.
-/
theorem outerRunAux_obj_lt_of_ne {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) :
    ∀ (rem : ℕ) {st : OuterState n}, st.Invariant p →
      (outerRunAux f p rem st).x ≠ st.x → f (outerRunAux f p rem st).x < f st.x
  | 0, st, _, hne => by
      rw [outerRunAux_zero] at hne
      split_ifs at hne <;> exact absurd rfl hne
  | rem + 1, st, hst, hne => by
      rw [outerRunAux_succ] at hne ⊢
      by_cases hstep : (outerStep f p st).x = st.x
      · have hne' : (outerRunAux f p rem (outerStep f p st)).x ≠ (outerStep f p st).x := by
          simpa only [hstep] using hne
        exact (outerRunAux_obj_lt_of_ne f hp rem (outerStep_invariant f hp hst) hne').trans_eq
          (congrArg f hstep)
      · exact (outerRunAux_obj_le f hp rem (outerStep_invariant f hp hst)).trans_lt
          (outerStep_obj_lt_of_ne f hp hst hstep)

/-- Strict global objective decrease: whenever `outerRun` moves away from `x0`, the final
objective value is strictly less than `f x0`. -/
theorem outerRun_obj_lt_of_ne {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : OuterParams}
    (hp : p.WellFormed) (x0 : EuclideanSpace ℝ (Fin n))
    (hne : (outerRun f p x0).x ≠ x0) :
    f (outerRun f p x0).x < f x0 := by
  rw [outerRun_def] at hne ⊢
  exact outerRunAux_obj_lt_of_ne f hp p.ellMax (initOuterState_invariant f hp x0) hne

end InvariantsAndDescent

/-! ### 5. Concrete `Fin 2` witness -/

section Witnesses

private lemma outerRun_quadratic_fin2_core
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x0 xStar : EuclideanSpace ℝ (Fin 2))
    (hf : f = fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 + x.ofLp 1 ^ 2)
    (hx0 : x0 = WithLp.toLp 2 ![1, 1])
    (hxStar : xStar = WithLp.toLp 2
      ![(1e-18 : ℝ) / (3 + (1e-18 : ℝ)), (1e-18 : ℝ) / (3 + (1e-18 : ℝ))]) :
    let res := outerRun f table1OuterParams x0
    res.status = .converged ∧ res.x = xStar ∧ linftyVecNorm res.x < (1e-18 : ℝ) ∧
      outerStationarityTest f res.x table1OuterParams.tauOuter ∧ f res.x < f x0 := by
  dsimp only
  let c : ℝ := (1e-18 : ℝ)
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f ((2 * x.ofLp 0 + x.ofLp 1) • p0 + (x.ofLp 0 + 2 * x.ofLp 1) • p1) x := by
    intro x
    rw [hf]
    have h0 := (p0.hasFDerivAt (x := x)).pow 2
    have h01 := (p0.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
    have h1 := (p1.hasFDerivAt (x := x)).pow 2
    refine ((h0.fun_add h01).fun_add h1).congr_fderiv ?_
    ext v
    simp [p0, p1]
    ring
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf]
    exact (((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2).add
      ((p0.contDiff (n := (⊤ : WithTop ℕ∞))).mul
        (p1.contDiff (n := (⊤ : WithTop ℕ∞))))).add
      ((p1.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient f x = WithLp.toLp 2 ![2 * x.ofLp 0 + x.ofLp 1, x.ofLp 0 + 2 * x.ofLp 1] := by
    intro x
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hf_fderiv x).congr_fderiv ?_)).gradient
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    simp [p0, p1]
    ring
  have hf_hess : ∀ x : EuclideanSpace ℝ (Fin 2),
      Optimization.hessianMatrix f x = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
    intro x
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ((2 : ℝ) • p0 + p1).smulRight p0 + (p0 + (2 : ℝ) • p1).smulRight p1
    have hfun : fderiv ℝ f = L := by
      ext y v
      rw [(hf_fderiv y).fderiv]
      simp [L, p0, p1]
    have hL : HasFDerivAt (fderiv ℝ f) L x := hfun ▸ L.hasFDerivAt
    ext j k
    rw [Optimization.hessianMatrix_apply, hL.fderiv]
    fin_cases j <;> fin_cases k <;> simp [L, p0, p1]
  have hepsMin : table1OuterParams.epsMin = (1e-12 : ℝ) := rfl
  have hcxInit : table1OuterParams.cxInit = c := rfl
  have htauOuter : table1OuterParams.tauOuter = (1e-10 : ℝ) := rfl
  have hellMax : table1OuterParams.ellMax = 999 + 1 := rfl
  have hinner_eq : table1OuterParams.inner = table1InnerParams := rfl
  have hw0 : adaptiveWeight (Optimization.hessianMatrix f x0) table1OuterParams.epsMin = w := by
    ext i
    rw [adaptiveWeight_apply, rowAbsSum_apply, diagEntry_apply, hf_hess x0, hepsMin]
    fin_cases i <;> simp [Fin.sum_univ_two, w] <;> norm_num
  have hF0 : innerResidual f x0 w c x0 = WithLp.toLp 2 ![3, 3] := by
    rw [innerResidual_eq ((hf_fderiv x0).differentiableAt), hf_grad x0]
    ext i
    fin_cases i <;> simp [hx0, w, diagWeightMatrix_def] <;> norm_num
  have hFStar : innerResidual f x0 w c xStar = 0 := by
    rw [innerResidual_eq ((hf_fderiv xStar).differentiableAt), hf_grad xStar]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, diagWeightMatrix_def, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [hxStar, hx0, w, c] <;> field_simp <;> ring
  have hc_pos : (0 : ℝ) < c := by norm_num [c]
  have hJ0_dom : StrictDiagDomCond (Optimization.hessianMatrix f x0) w c := by
    rw [strictDiagDomCond_iff]
    intro i
    rw [hf_hess x0, Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [Fin.sum_univ_two, w] <;> linarith
  have hJ0_pd : (innerHessian f w c x0).PosDef :=
    innerHessian_posDef ((hf_cd.of_le le_top).contDiffAt) hJ0_dom
  have hF0_ne : innerResidual f x0 w c x0 ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    rw [hF0] at h0'
    norm_num at h0'
  have hd_eq : xStar - x0 = WithLp.toLp 2 ![-(3 / (3 + c)), -(3 / (3 + c))] := by
    ext i
    fin_cases i <;> simp [hxStar, hx0, c] <;> field_simp <;> ring
  have hJ0_mul : (innerHessian f w c x0) *ᵥ (xStar - x0).ofLp =
      -(innerResidual f x0 w c x0).ofLp := by
    rw [innerHessian_apply, regHessian_def, hf_hess x0, hF0]
    ext i
    fin_cases i <;>
      simp [hx0, hxStar, w, c, diagWeightMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hd0 : selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
      (innerResidual f x0 w c x0) = xStar - x0 := by
    rw [selectSearchDirection_eq_newtonStep_of_posDef _ hJ0_pd hF0_ne]
    exact newtonStep_eq_of_mulVec hJ0_pd.isUnit hJ0_mul
  have hinner_d0 : ⟪innerResidual f x0 w c x0,
      selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
        (innerResidual f x0 w c x0)⟫_ℝ = -(18 / (3 + c)) := by
    rw [hd0, hd_eq, hF0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hM0 : proximalMerit f x0 w c x0 = 3 := by
    rw [proximalMerit_anchor, hf, hx0]
    norm_num
  have hMStar : proximalMerit f x0 w c xStar = 3 * c / (3 + c) := by
    rw [proximalMerit_apply, weightedNormSq_apply, Fin.sum_univ_two, hf, hxStar, hx0]
    simp only [w, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have htauInner : table1InnerParams.tauInner = (1e-12 : ℝ) := rfl
  have htauScaled : table1InnerParams.tauScaled = (1e-16 : ℝ) := rfl
  have hc1 : table1InnerParams.c1 = (1e-4 : ℝ) := rfl
  have hsMin : table1InnerParams.sMin = (1e-20 : ℝ) := rfl
  have hjMax : table1InnerParams.jMax = 199 + 1 := rfl
  have hnMax : table1InnerParams.nMax = 19 + 1 := rfl
  have h19 : (19 : ℕ) = 18 + 1 := rfl
  have htauSmall : table1InnerParams.tauSmall = (1e-12 : ℝ) := rfl
  have hnStag : table1InnerParams.nStagnation = 3 := rfl
  have hnSmall : table1InnerParams.nSmall = 3 := rfl
  have hnot1 : ¬ innerUnscaledConverged (innerResidual f x0 w c x0)
      table1InnerParams.tauInner := by
    rw [innerUnscaledConverged_iff, hF0, l1VecNorm_apply, Fin.sum_univ_two, htauInner]
    norm_num
  have hJ0_x0 : (innerHessian f w c x0) *ᵥ x0.ofLp = ![3 + c, 3 + c] := by
    rw [innerHessian_apply, regHessian_def, hf_hess x0]
    ext i
    fin_cases i <;>
      simp [hx0, w, diagWeightMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hnot2 : ¬ innerScaledConverged (innerHessian f w c x0) x0
      (innerResidual f x0 w c x0) table1InnerParams.tauScaled := by
    rw [innerScaledConverged_iff, hF0, Fin.sum_univ_two, convScale_apply, convScale_apply,
      hJ0_x0, htauScaled]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c]
    norm_num
  have harm0 : satisfiesArmijo (proximalMerit f x0 w c) (innerResidual f x0 w c x0) x0
      (selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
        (innerResidual f x0 w c x0)) table1InnerParams.c1 1 := by
    rw [satisfiesArmijo_iff, hinner_d0, one_smul, hd0, add_sub_cancel, hMStar, hM0, hc1]
    norm_num [c]
  have hls0 : backtrackLineSearch (proximalMerit f x0 w c) (innerResidual f x0 w c x0) x0
      (selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
        (innerResidual f x0 w c x0))
      table1InnerParams.c1 table1InnerParams.beta table1InnerParams.sMin
      table1InnerParams.jMax = some 1 := by
    classical
    rw [backtrackLineSearch_def, hjMax, backtrackLineSearchAux_succ]
    have hsmin : ¬ (1 : ℝ) < table1InnerParams.sMin := by rw [hsMin]; norm_num
    rw [ite_eq_right hsmin, ite_eq_left harm0]
  have hdesc0 : ⟪innerResidual f x0 w c x0, selectSearchDirection table1InnerParams.epsGrad
      (innerHessian f w c x0) (innerResidual f x0 w c x0)⟫_ℝ < 0 := by
    rw [hinner_d0]; norm_num [c]
  have hstep_eq : x0 + (1 : ℝ) • selectSearchDirection table1InnerParams.epsGrad
      (innerHessian f w c x0) (innerResidual f x0 w c x0) = xStar := by
    rw [one_smul, hd0, add_sub_cancel]
  have hprod : isProductiveStep (innerResidual f x0 w c xStar)
      (innerResidual f x0 w c x0) table1InnerParams.gamma := by
    rw [isProductiveStep_iff, hFStar, unscaledResidual_def, l1VecNorm_zero]
    exact mul_nonneg table1InnerParams_wellFormed.gamma_pos.le (unscaledResidual_nonneg _)
  have hnot_small : ¬ isSmallStep x0 ((1 : ℝ) • selectSearchDirection table1InnerParams.epsGrad
      (innerHessian f w c x0) (innerResidual f x0 w c x0)) table1InnerParams.tauSmall := by
    rw [isSmallStep_iff, one_smul, hd0, hd_eq, htauSmall]
    have hnorm_x0 : linftyVecNorm x0 = 1 := by simp [linftyVecNorm_def, hx0, Fin.univ_succ]
    have hnorm_d : linftyVecNorm (WithLp.toLp 2 ![-(3 / (3 + c)), -(3 / (3 + c))]) =
        3 / (3 + c) := by
      simp only [linftyVecNorm_def, Fin.univ_succ, Nat.zero_lt_succ, ↓reduceDIte]
      norm_num [c]
    rw [hnorm_x0, hnorm_d]
    norm_num [c]
  have hconv1 : innerUnscaledConverged (innerResidual f x0 w c xStar)
      table1InnerParams.tauInner := by
    rw [hFStar]
    exact innerUnscaledConverged_zero (by decide) table1InnerParams_wellFormed.tauInner_pos
  have hn_stag : ¬ table1InnerParams.nStagnation ≤ 0 := by rw [hnStag]; decide
  have hn_small : ¬ table1InnerParams.nSmall ≤ 0 := by rw [hnSmall]; decide
  have hinner_res : innerSolve f x0 w c table1InnerParams x0 =
      ⟨xStar, .unscaledConverged, 1⟩ := by
    rw [innerSolve_def, hnMax, innerSolveAux_succ,
      innerSolveStep_of_lineSearch f x0 w c table1InnerParams _ x0 0 0 0
        hnot1 hnot2 hdesc0 hls0 (hstep_eq ▸ hprod) hnot_small hn_stag hn_small,
      hstep_eq, h19, innerSolveAux_succ,
      innerSolveStep_of_unscaledConverged f x0 w c table1InnerParams _ xStar 1 0 0 hconv1]
  have hstat_star : outerStationarityTest f xStar table1OuterParams.tauOuter := by
    rw [outerStationarityTest_iff, hf_grad xStar, l1VecNorm_apply, Fin.sum_univ_two, htauOuter]
    simp only [hxStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [c]
  have hst1_status :
      (outerStep f table1OuterParams (initOuterState f table1OuterParams x0)).status =
        .converged := by
    classical
    rw [outerStep_def, ite_eq_right (not_not.mpr (initOuterState_status f table1OuterParams x0))]
    dsimp only
    simp only [initOuterState_xBar, initOuterState_w, hw0, initOuterState_cx, hcxInit,
      initOuterState_x, hinner_eq, hinner_res]
    have hacc : (⟨xStar, .unscaledConverged, 1⟩ : InnerResult 2).status.isAccepted = true := rfl
    rw [ite_eq_right (not_not.mpr (by simpa using hacc))]
    dsimp only
    rw [ite_eq_left ⟨hstat_star, Or.inl trivial⟩]
  have hst1_x :
      (outerStep f table1OuterParams (initOuterState f table1OuterParams x0)).x = xStar := by
    classical
    rw [outerStep_def, ite_eq_right (not_not.mpr (initOuterState_status f table1OuterParams x0))]
    dsimp only
    simp only [initOuterState_xBar, initOuterState_w, hw0, initOuterState_cx, hcxInit,
      initOuterState_x, hinner_eq, hinner_res]
    have hacc : (⟨xStar, .unscaledConverged, 1⟩ : InnerResult 2).status.isAccepted = true := rfl
    rw [ite_eq_right (not_not.mpr (by simpa using hacc))]
  have hrun_eq : outerRun f table1OuterParams x0 =
      outerStep f table1OuterParams (initOuterState f table1OuterParams x0) := by
    rw [outerRun_def, hellMax, outerRunAux_succ]
    exact outerRunAux_of_ne_running f table1OuterParams 999 (by simp [hst1_status])
  have hx_eq : (outerRun f table1OuterParams x0).x = xStar := by rw [hrun_eq, hst1_x]
  have hlinf : linftyVecNorm (outerRun f table1OuterParams x0).x < (1e-18 : ℝ) := by
    rw [hx_eq, hxStar]
    simp only [linftyVecNorm_def, Fin.univ_succ, Nat.zero_lt_succ, ↓reduceDIte]
    norm_num [c]
  have hobj_lt : f (outerRun f table1OuterParams x0).x < f x0 := by
    rw [hx_eq, hf, hxStar, hx0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [c]
  exact ⟨by rw [hrun_eq, hst1_status], hx_eq, hlinf, hx_eq ▸ hstat_star, hobj_lt⟩

/-- Concrete `Fin 2` benchmark witness for `outerRun` with `table1OuterParams` on the
non-diagonal positive definite quadratic objective $f(x_0, x_1) = x_0^2 + x_0 x_1 + x_1^2$
starting from $x_0 = (1, 1)$: in one outer iteration (and one inner Newton step), `outerRun`
terminates with status `.converged` at $(c_0 / (3 + c_0), c_0 / (3 + c_0))$ where
$c_0 = 10^{-18}$, satisfies `outerStationarityTest`, has `linftyVecNorm res.x < 10^{-18}`, and
strictly decreases the objective `f res.x < f x0`. -/
theorem outerRun_quadratic_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 + x.ofLp 1 ^ 2
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let c : ℝ := (1e-18 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c / (3 + c), c / (3 + c)]
    let res := outerRun f table1OuterParams x0
    res.status = .converged ∧ res.x = xStar ∧ linftyVecNorm res.x < (1e-18 : ℝ) ∧
      outerStationarityTest f res.x table1OuterParams.tauOuter ∧ f res.x < f x0 :=
  outerRun_quadratic_fin2_core _ _ _ rfl rfl rfl

end Witnesses

end Papers.arxiv_2608_03349
