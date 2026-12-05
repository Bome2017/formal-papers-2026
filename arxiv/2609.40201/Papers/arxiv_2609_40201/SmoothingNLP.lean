module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minsen Yuan, Amanuel Adane, James Humann,
   Yue Yu, "Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile
   Charging Support", arXiv:2609.40201 (v1), https://arxiv.org/abs/2609.40201v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40201.Defs
public import Papers.arxiv_2609_40201.MINLP
public import Papers.arxiv_2609_40201.PowerSoftmin
public import PaperLib.Optimization.BoxProjection.MaxSmoothing
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2609_40201.PowerSoftminBounds

/-!
# Nonlinear Smoothing, Smooth NLP Reformulation, and Homotopy Algorithm

Smooth inequality-violation penalty $\psi_\delta$, nonsmooth lifted-norm disjunctive
reformulation, smooth power-softmin nonlinear program (`Optimization.NonlinearProgram`), $C^1$
differentiability on `TrajectorySpace N d`, Theorem 1 residual bounds, $p \to \infty$ asymptotics,
homotopy continuation schedule, and benchmark non-vacuity from Sections III-B and IV-A of Yuan,
Adane, Humann, and Yu (`arXiv:2609.40201v1`).

## Source correspondence

Anchored to `method/method.tex` (lines 71–191) and
`numerical/numerical.tex` (line 56):

* Eqs. (98)–(102): `smoothViolationScalar`, `smoothViolationVec`,
  `contDiff_one_smoothViolationScalar`, `contDiff_one_smoothViolationVec`.
* Eq. `\eqref{eqn: nonsmooth constr}`: `TrajectoryProblem.taskLiftedNorms`,
  `TrajectoryProblem.modeLiftedNorms`, `TrajectoryProblem.IsNonsmoothDisjunctiveFeasible`,
  `TrajectoryProblem.IsNonsmoothFeasible`, `TrajectoryProblem.isNonsmoothDisjunctiveFeasible_iff`,
  `TrajectoryProblem.IsNonsmoothFeasible.isGeneralOCPFeasible`,
  `TrajectoryProblem.nonsmooth_modeResidual_le_of_isDisjunctiveFeasible`.
* Eq. `\eqref{opt: NLP}` and line 157: `TrajectoryProblem.taskNLPConstraint`,
  `TrajectoryProblem.modeNLPConstraint`, `TrajectoryProblem.IsSmoothNLPEqFeasible`,
  `TrajectoryProblem.IsNLPFeasible`, `TrajectoryProblem.toSmoothNLP`,
  `TrajectoryProblem.contDiff_one_toSmoothNLP`,
  `TrajectoryProblem.IsSmoothNLPEqFeasible.disjunctive_residual_bounds`,
  `TrajectoryProblem.tendsto_taskNLPConstraint_atTop`,
  `TrajectoryProblem.tendsto_modeNLPConstraint_atTop`.
* Algorithm `\label{alg:homotopy}` and Section IV-A: `HomotopyConfig`, `homotopyEps`,
  `homotopyPower`, `homotopyRun`, `homotopy_eventually_const`, `numericalHomotopyConfig`,
  `isNonsmoothFeasible_planarBenchmarkTrajectory`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2609_40201

/-! ### 1. Smooth inequality-violation penalty `ψ_δ` -/

/-- Scalar Huber-type `C^1` smooth inequality-violation penalty
`ψ_δ(y) = BoxProjection.huberMaxZeroSmoothing y δ`. -/
def smoothViolationScalar (δ y : ℝ) : ℝ := BoxProjection.huberMaxZeroSmoothing y δ

/-- Definitional formula for `smoothViolationScalar`. -/
theorem smoothViolationScalar_def (δ y : ℝ) :
    smoothViolationScalar δ y = BoxProjection.huberMaxZeroSmoothing y δ := by rfl

/-- On `y ≤ -δ` with `0 < δ`, `ψ_δ(y) = 0`. -/
theorem smoothViolationScalar_of_le_neg {δ y : ℝ} (hδ : 0 < δ) (hy : y ≤ -δ) :
    smoothViolationScalar δ y = 0 := by
  rw [smoothViolationScalar_def, BoxProjection.huberMaxZeroSmoothing_def]
  split_ifs with hgt
  · exact max_eq_left (by linarith)
  · rw [le_antisymm hy (abs_le.mp (not_lt.mp hgt)).1]; ring

/-- On `-δ < y ≤ δ`, `ψ_δ(y) = (y + δ)^2 / (4 δ)`. -/
theorem smoothViolationScalar_of_Ioc {δ y : ℝ} (hlo : -δ < y) (hhi : y ≤ δ) :
    smoothViolationScalar δ y = (y + δ) ^ 2 / (4 * δ) := by
  rw [smoothViolationScalar_def, BoxProjection.huberMaxZeroSmoothing_def,
    ite_eq_right (not_lt.mpr (abs_le.mpr ⟨hlo.le, hhi⟩))]

/-- On `δ < y` with `0 < δ`, `ψ_δ(y) = y`. -/
theorem smoothViolationScalar_of_gt {δ y : ℝ} (hδ : 0 < δ) (hy : δ < y) :
    smoothViolationScalar δ y = y := by
  rw [smoothViolationScalar_def, BoxProjection.huberMaxZeroSmoothing_def,
    ite_eq_left (lt_of_lt_of_le hy (le_abs_self y)), max_eq_right (by linarith)]

/-- Nonnegativity of `smoothViolationScalar δ y` for `0 < δ`. -/
theorem smoothViolationScalar_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    0 ≤ smoothViolationScalar δ y := by
  rcases le_or_gt y (-δ) with hy1 | hy1
  · rw [smoothViolationScalar_of_le_neg hδ hy1]
  · rcases le_or_gt y δ with hy2 | hy2
    · rw [smoothViolationScalar_of_Ioc hy1 hy2]; positivity
    · rw [smoothViolationScalar_of_gt hδ hy2]; linarith

/-- For `0 < δ`, `y ≤ smoothViolationScalar δ y` holds for all `y : ℝ`. -/
theorem le_smoothViolationScalar {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    y ≤ smoothViolationScalar δ y := by
  rcases le_or_gt y (-δ) with hy1 | hy1
  · rw [smoothViolationScalar_of_le_neg hδ hy1]; linarith
  · rcases le_or_gt y δ with hy2 | hy2
    · rw [smoothViolationScalar_of_Ioc hy1 hy2, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (y - δ)]
    · rw [smoothViolationScalar_of_gt hδ hy2]

@[simp, grind =]
theorem smoothViolationScalar_eq_zero_iff {δ y : ℝ} (hδ : 0 < δ) :
    smoothViolationScalar δ y = 0 ↔ y ≤ -δ := by
  refine ⟨fun hzero ↦ ?_, smoothViolationScalar_of_le_neg hδ⟩
  by_contra! hy1
  rcases le_or_gt y δ with hy2 | hy2
  · rw [smoothViolationScalar_of_Ioc hy1 hy2] at hzero
    have hyδ : 0 < y + δ := by linarith
    have hpos : 0 < (y + δ) ^ 2 / (4 * δ) := by positivity
    linarith
  · rw [smoothViolationScalar_of_gt hδ hy2] at hzero; linarith

/-- Uniform `δ / 4` approximation bound `|ψ_δ(y) - max y 0| ≤ δ / 4` for `0 < δ`. -/
theorem abs_smoothViolationScalar_sub_posPart_le {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    |smoothViolationScalar δ y - max y 0| ≤ δ / 4 := by
  rw [smoothViolationScalar_def]
  simpa only [one_div, inv_mul_eq_div] using BoxProjection.abs_huberMaxZeroSmoothing_sub_max_le y hδ

/-- Exact derivative of `smoothViolationScalar δ` for `0 < δ`. -/
theorem hasDerivAt_smoothViolationScalar {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    HasDerivAt (smoothViolationScalar δ)
      (if y ≤ -δ then 0 else if y ≤ δ then (y + δ) / (2 * δ) else 1) y := by
  rw [funext (smoothViolationScalar_def δ)]
  exact BoxProjection.hasDerivAt_huberMaxZeroSmoothing hδ y

/-- For `0 < δ`, the derivative of `smoothViolationScalar δ` lies in `[0, 1]`. -/
theorem deriv_smoothViolationScalar_mem_Icc {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    deriv (smoothViolationScalar δ) y ∈ Icc (0 : ℝ) 1 := by
  rw [funext (smoothViolationScalar_def δ)]
  exact BoxProjection.deriv_huberMaxZeroSmoothing_mem_Icc hδ y

/-- Continuous differentiability (`C^1`) of `smoothViolationScalar δ` for `0 < δ`. -/
theorem contDiff_one_smoothViolationScalar {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothViolationScalar δ) := by
  rw [funext (smoothViolationScalar_def δ)]
  exact BoxProjection.isMaxZeroSmoothingWith_huberMaxZeroSmoothing.2.1 δ hδ

/-- Vector-valued smooth inequality-violation penalty applying `smoothViolationScalar δ`
coordinatewise on `EuclideanSpace ℝ (Fin l)`. -/
def smoothViolationVec {l : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun m : Fin l ↦ smoothViolationScalar δ (y m))

/-- Definitional formula for `smoothViolationVec`. -/
theorem smoothViolationVec_def {l : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin l)) :
    smoothViolationVec δ y = WithLp.toLp 2 (fun m : Fin l ↦ smoothViolationScalar δ (y m)) := by
  rfl

@[simp, grind =]
theorem smoothViolationVec_apply {l : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin l)) (m : Fin l) :
    smoothViolationVec δ y m = smoothViolationScalar δ (y m) := by rfl

/-- Squared Euclidean norm formula for `smoothViolationVec`. -/
theorem norm_smoothViolationVec_sq {l : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin l)) :
    ‖smoothViolationVec δ y‖ ^ 2 = ∑ m : Fin l, (smoothViolationScalar δ (y m)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [smoothViolationVec_apply]

@[simp, grind =]
theorem smoothViolationVec_eq_zero_iff {l : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin l)} :
    smoothViolationVec δ y = 0 ↔ ∀ m : Fin l, y m ≤ -δ := by
  refine ⟨fun h m ↦ ?_, fun hy ↦ ?_⟩
  · have hm : smoothViolationVec δ y m = 0 := by rw [h]; rfl
    rwa [smoothViolationVec_apply, smoothViolationScalar_eq_zero_iff hδ] at hm
  · ext m; rw [smoothViolationVec_apply, smoothViolationScalar_of_le_neg hδ (hy m)]; rfl

/-- Continuous differentiability (`C^1`) of `smoothViolationVec δ` on `EuclideanSpace ℝ (Fin l)`
for `0 < δ`. -/
theorem contDiff_one_smoothViolationVec {l : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothViolationVec (l := l) δ) := by
  refine contDiff_piLp' 2 fun m ↦ ?_
  rw [show (fun x : EuclideanSpace ℝ (Fin l) ↦ smoothViolationVec δ x m) =
      smoothViolationScalar δ ∘ (fun x : EuclideanSpace ℝ (Fin l) ↦ x m) from
    funext fun x ↦ smoothViolationVec_apply δ x m]
  exact (contDiff_one_smoothViolationScalar hδ).comp (contDiff_piLp_apply (p := 2) (i := m))

/-! ### 2. Nonsmooth lifted-norm disjunctive reformulation `\eqref{eqn: nonsmooth constr}` -/

namespace TrajectoryProblem

/-- Lifted positive residual vector `[‖r_k - a_i‖_2^2 + ε^2]^{1/2}` across timestamps `k ∈ Fin N`
for task `i ∈ Fin τ`. -/
def taskLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (ε : ℝ)
    (x : UAVTrajectory N d) (i : Fin τ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun k : Fin N ↦ √(‖x.pos k - P.taskLoc i‖ ^ 2 + ε ^ 2))

/-- Definitional formula for `TrajectoryProblem.taskLiftedNorms`. -/
theorem taskLiftedNorms_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (ε : ℝ)
    (x : UAVTrajectory N d) (i : Fin τ) :
    P.taskLiftedNorms ε x i =
      WithLp.toLp 2 (fun k : Fin N ↦ √(‖x.pos k - P.taskLoc i‖ ^ 2 + ε ^ 2)) := by rfl

@[simp, grind =]
theorem taskLiftedNorms_apply {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (ε : ℝ)
    (x : UAVTrajectory N d) (i : Fin τ) (k : Fin N) :
    P.taskLiftedNorms ε x i k = √(‖x.pos k - P.taskLoc i‖ ^ 2 + ε ^ 2) := by rfl

/-- Lifted positive residual vector for segment `k ∈ Fin (N - 1)`: `j.castSucc` measures charging
residual on region `j` using `smoothViolationVec δ`, and `Fin.last J` measures `√(c_k^2 + ε^2)`.
-/
def modeLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ ε : ℝ)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) : EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (√((x.chargeDur k) ^ 2 + ε ^ 2)) (fun j : Fin J ↦
    √((x.chargeDur k - x.stepDur k) ^ 2 +
      ‖smoothViolationVec δ
        (P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k))‖ ^ 2 +
      ε ^ 2)))

/-- Definitional formula for `TrajectoryProblem.modeLiftedNorms`. -/
theorem modeLiftedNorms_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ ε : ℝ)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    P.modeLiftedNorms δ ε x k =
      WithLp.toLp 2 (Fin.lastCases (√((x.chargeDur k) ^ 2 + ε ^ 2)) (fun j : Fin J ↦
        √((x.chargeDur k - x.stepDur k) ^ 2 +
          ‖smoothViolationVec δ (P.chargeConstr j (x.pos (stepStart k))
            (x.pos (stepEnd k)) (x.stepDur k))‖ ^ 2 + ε ^ 2))) := by rfl

@[simp, grind =]
theorem modeLiftedNorms_castSucc {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ ε : ℝ)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) (j : Fin J) :
    P.modeLiftedNorms δ ε x k j.castSucc =
      √((x.chargeDur k - x.stepDur k) ^ 2 +
        ‖smoothViolationVec δ
          (P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k))‖ ^ 2 +
        ε ^ 2) := by rw [modeLiftedNorms_def]; simp

@[simp, grind =]
theorem modeLiftedNorms_last {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ ε : ℝ)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    P.modeLiftedNorms δ ε x k (Fin.last J) = √((x.chargeDur k) ^ 2 + ε ^ 2) := by
  rw [modeLiftedNorms_def]; simp

/-- Every entry of `taskLiftedNorms` is strictly positive whenever `ε ≠ 0`. -/
theorem isPositiveOrthant_taskLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    {ε : ℝ} (hε : ε ≠ 0) (x : UAVTrajectory N d) (i : Fin τ) :
    IsPositiveOrthant (P.taskLiftedNorms ε x i) := by
  rw [isPositiveOrthant_iff]; intro k; rw [taskLiftedNorms_apply]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε; exact Real.sqrt_pos.2 (by positivity)

/-- Every entry of `modeLiftedNorms` is strictly positive whenever `ε ≠ 0`. -/
theorem isPositiveOrthant_modeLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (δ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    IsPositiveOrthant (P.modeLiftedNorms δ ε x k) := by
  rw [isPositiveOrthant_iff]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  refine Fin.lastCases ?_ fun j ↦ ?_
  · rw [modeLiftedNorms_last]; exact Real.sqrt_pos.2 (by positivity)
  · rw [modeLiftedNorms_castSucc]; exact Real.sqrt_pos.2 (by positivity)

/-- Every coordinate of `taskLiftedNorms` is at least `ε` for `0 ≤ ε`. -/
theorem le_taskLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) {ε : ℝ}
    (hε : 0 ≤ ε) (x : UAVTrajectory N d) (i : Fin τ) (k : Fin N) :
    ε ≤ P.taskLiftedNorms ε x i k := by
  rw [taskLiftedNorms_apply]; conv_lhs => rw [← Real.sqrt_sq hε]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Every coordinate of `modeLiftedNorms` is at least `ε` for `0 ≤ ε`. -/
theorem le_modeLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    ∀ j : Fin (J + 1), ε ≤ P.modeLiftedNorms δ ε x k j := by
  refine Fin.lastCases ?_ fun j ↦ ?_
  · rw [modeLiftedNorms_last]; conv_lhs => rw [← Real.sqrt_sq hε]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · rw [modeLiftedNorms_castSucc]; conv_lhs => rw [← Real.sqrt_sq hε]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))

/-- Lower bound `ε ≤ coordMin (P.taskLiftedNorms ε x i)` for `0 ≤ ε`. -/
theorem le_coordMin_taskLiftedNorms {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) {ε : ℝ} (hε : 0 ≤ ε) (x : UAVTrajectory N d) (i : Fin τ) :
    ε ≤ coordMin (P.taskLiftedNorms ε x i) :=
  le_coordMin_iff.2 fun k ↦ P.le_taskLiftedNorms hε x i k

/-- Lower bound `ε ≤ coordMin (P.modeLiftedNorms δ ε x k)` for `0 ≤ ε`. -/
theorem le_coordMin_modeLiftedNorms {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    ε ≤ coordMin (P.modeLiftedNorms δ ε x k) :=
  le_coordMin_iff.2 fun j ↦ P.le_modeLiftedNorms δ hε x k j

/-- Nonsmooth lifted-norm disjunctive feasibility `\eqref{eqn: nonsmooth constr}`. -/
def IsNonsmoothDisjunctiveFeasible {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε : ℝ) (x : UAVTrajectory N d) : Prop :=
  (∀ i : Fin τ, coordMin (P.taskLiftedNorms ε x i) = ε) ∧
    ∀ k : Fin (N - 1), coordMin (P.modeLiftedNorms δ ε x k) = ε

/-- Definitional formula for `TrajectoryProblem.IsNonsmoothDisjunctiveFeasible`. -/
theorem isNonsmoothDisjunctiveFeasible_def {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε : ℝ) (x : UAVTrajectory N d) :
    P.IsNonsmoothDisjunctiveFeasible δ ε x =
      ((∀ i : Fin τ, coordMin (P.taskLiftedNorms ε x i) = ε) ∧
        ∀ k : Fin (N - 1), coordMin (P.modeLiftedNorms δ ε x k) = ε) := by rfl

@[simp, grind =]
theorem isNonsmoothDisjunctiveFeasible_iff_coordMin {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} {x : UAVTrajectory N d} :
    P.IsNonsmoothDisjunctiveFeasible δ ε x ↔
      (∀ i : Fin τ, coordMin (P.taskLiftedNorms ε x i) = ε) ∧
        ∀ k : Fin (N - 1), coordMin (P.modeLiftedNorms δ ε x k) = ε := by exact Iff.rfl

/-- Full feasibility of the nonsmooth lifted-norm reformulation. -/
def IsNonsmoothFeasible {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε : ℝ) (x : UAVTrajectory N d) : Prop :=
  P.IsSmoothFeasible x ∧ P.IsNonsmoothDisjunctiveFeasible δ ε x

/-- Definitional formula for `TrajectoryProblem.IsNonsmoothFeasible`. -/
theorem isNonsmoothFeasible_def {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε : ℝ) (x : UAVTrajectory N d) :
    P.IsNonsmoothFeasible δ ε x =
      (P.IsSmoothFeasible x ∧ P.IsNonsmoothDisjunctiveFeasible δ ε x) := by rfl

@[simp, grind =]
theorem isNonsmoothFeasible_iff {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} {x : UAVTrajectory N d} :
    P.IsNonsmoothFeasible δ ε x ↔
      P.IsSmoothFeasible x ∧ P.IsNonsmoothDisjunctiveFeasible δ ε x := by exact Iff.rfl

private lemma sqrt_add_sq_eq_iff {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    √(a + ε ^ 2) = ε ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [zero_add, Real.sqrt_sq hε]⟩
  have h1 := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by positivity)] at h1; linarith

/-- Exact characterization of `IsNonsmoothDisjunctiveFeasible` for `0 < δ` and `0 < ε`:
all tasks are visited and every segment either discharges (`c_k = 0`) or charges on some region
`j` with `δ`-strict interior margin `g_j ≤ -δ`. -/
theorem isNonsmoothDisjunctiveFeasible_iff {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {x : UAVTrajectory N d} :
    P.IsNonsmoothDisjunctiveFeasible δ ε x ↔
      P.VisitsAllTasks x ∧
        ∀ k : Fin (N - 1),
          (∃ j : Fin J, x.chargeDur k = x.stepDur k ∧
            ∀ m : Fin l,
              P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ -δ) ∨
            x.chargeDur k = 0 := by
  rw [isNonsmoothDisjunctiveFeasible_iff_coordMin, visitsAllTasks_iff]
  refine and_congr (forall_congr' fun i ↦ ⟨?_, ?_⟩) (forall_congr' fun k ↦ ⟨?_, ?_⟩)
  · intro hmin; obtain ⟨k, hk⟩ := exists_eq_coordMin (P.taskLiftedNorms ε x i)
    rw [hmin, taskLiftedNorms_apply, sqrt_add_sq_eq_iff (sq_nonneg _) hε.le,
      sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine le_antisymm ((coordMin_le _ k).trans_eq ?_) (P.le_coordMin_taskLiftedNorms hε.le x i)
    rw [taskLiftedNorms_apply, hk, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hε.le]
  · intro hmin; obtain ⟨j₀, hj₀⟩ := exists_eq_coordMin (P.modeLiftedNorms δ ε x k)
    rw [hmin] at hj₀; revert hj₀
    refine Fin.lastCases (fun hlast ↦ Or.inr ?_) (fun j hj ↦ Or.inl ?_) j₀
    · rwa [modeLiftedNorms_last, sqrt_add_sq_eq_iff (sq_nonneg _) hε.le, sq_eq_zero_iff] at hlast
    · set g := P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k)
      rw [modeLiftedNorms_castSucc, sqrt_add_sq_eq_iff (by positivity) hε.le] at hj
      have hdur : (x.chargeDur k - x.stepDur k) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖smoothViolationVec δ g‖]) (sq_nonneg _)
      have hvec : ‖smoothViolationVec δ g‖ ^ 2 = 0 := by linarith
      rw [sq_eq_zero_iff, norm_eq_zero, smoothViolationVec_eq_zero_iff hδ] at hvec
      exact ⟨j, sub_eq_zero.mp (sq_eq_zero_iff.mp hdur), hvec⟩
  · rintro (⟨j, hdur, hreg⟩ | hc0)
    · refine le_antisymm ((coordMin_le _ j.castSucc).trans_eq ?_)
        (P.le_coordMin_modeLiftedNorms δ hε.le x k)
      rw [modeLiftedNorms_castSucc, hdur, sub_self, zero_pow two_ne_zero, zero_add,
        (smoothViolationVec_eq_zero_iff hδ).2 hreg, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq hε.le]
    · refine le_antisymm ((coordMin_le _ (Fin.last J)).trans_eq ?_)
        (P.le_coordMin_modeLiftedNorms δ hε.le x k)
      rw [modeLiftedNorms_last, hc0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le]

/-- Soundness of the nonsmooth lifted-norm disjunctive reformulation for `0 < δ` and `0 < ε`. -/
theorem IsNonsmoothDisjunctiveFeasible.isDisjunctiveFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} {x : UAVTrajectory N d}
    (hδ : 0 < δ) (hε : 0 < ε) (h : P.IsNonsmoothDisjunctiveFeasible δ ε x) :
    P.IsDisjunctiveFeasible x := by
  rw [isNonsmoothDisjunctiveFeasible_iff hδ hε] at h
  refine ⟨h.1, fun k ↦ ?_⟩
  rcases h.2 k with ⟨j, hdur, hreg⟩ | hc0
  · exact Or.inl ⟨j, hdur, fun m ↦ (hreg m).trans (by linarith)⟩
  · exact Or.inr hc0

/-- Soundness of the full nonsmooth reformulation: `IsNonsmoothFeasible` implies
`IsGeneralOCPFeasible` for `0 < δ` and `0 < ε`. -/
theorem IsNonsmoothFeasible.isGeneralOCPFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} {x : UAVTrajectory N d}
    (hδ : 0 < δ) (hε : 0 < ε) (h : P.IsNonsmoothFeasible δ ε x) :
    P.IsGeneralOCPFeasible x :=
  ⟨h.1, h.2.isDisjunctiveFeasible hδ hε⟩

/-- Completeness under `δ`-strict interior charging margins. -/
theorem isNonsmoothDisjunctiveFeasible_of_strict_margin {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} {x : UAVTrajectory N d}
    (hδ : 0 < δ) (hε : 0 < ε) (hTasks : P.VisitsAllTasks x)
    (hModes : ∀ k : Fin (N - 1),
      (∃ j : Fin J, x.chargeDur k = x.stepDur k ∧
        ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤ -δ) ∨
        x.chargeDur k = 0) :
    P.IsNonsmoothDisjunctiveFeasible δ ε x :=
  (isNonsmoothDisjunctiveFeasible_iff hδ hε).2 ⟨hTasks, hModes⟩

/-- Quantitative `O(δ)` boundary residual bound: for any `IsDisjunctiveFeasible` trajectory `x`,
every task residual equals `ε` and every mode residual satisfies
`ε ≤ coordMin (modeLiftedNorms P δ ε x k) ≤ √((l : ℝ) * (δ / 4)^2 + ε^2)`. -/
theorem nonsmooth_modeResidual_le_of_isDisjunctiveFeasible {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε : ℝ} {x : UAVTrajectory N d}
    (hδ : 0 < δ) (hε : 0 < ε) (h : P.IsDisjunctiveFeasible x) :
    (∀ i : Fin τ, coordMin (P.taskLiftedNorms ε x i) = ε) ∧
      ∀ k : Fin (N - 1),
        ε ≤ coordMin (P.modeLiftedNorms δ ε x k) ∧
          coordMin (P.modeLiftedNorms δ ε x k) ≤ √((l : ℝ) * (δ / 4) ^ 2 + ε ^ 2) := by
  refine ⟨fun i ↦ ?_, fun k ↦ ⟨P.le_coordMin_modeLiftedNorms δ hε.le x k, ?_⟩⟩
  · obtain ⟨k, hk⟩ := h.1 i
    refine le_antisymm ((coordMin_le _ k).trans_eq ?_) (P.le_coordMin_taskLiftedNorms hε.le x i)
    rw [taskLiftedNorms_apply, hk, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hε.le]
  · rcases h.2 k with ⟨j, hdur, hreg⟩ | hc0
    · set g := P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k)
      have hnorm_le : ‖smoothViolationVec δ g‖ ^ 2 ≤ (l : ℝ) * (δ / 4) ^ 2 := by
        rw [norm_smoothViolationVec_sq]
        calc ∑ m : Fin l, (smoothViolationScalar δ (g m)) ^ 2
            ≤ ∑ _m : Fin l, (δ / 4) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
              have hbd := abs_smoothViolationScalar_sub_posPart_le hδ (g m)
              rw [max_eq_right (hreg m), sub_zero,
                abs_of_nonneg (smoothViolationScalar_nonneg hδ _)] at hbd
              exact (sq_le_sq₀ (smoothViolationScalar_nonneg hδ _) (by positivity)).2 hbd
          _ = (l : ℝ) * (δ / 4) ^ 2 := by simp
      refine (coordMin_le _ j.castSucc).trans ?_
      rw [modeLiftedNorms_castSucc, hdur, sub_self, zero_pow two_ne_zero, zero_add]
      exact Real.sqrt_le_sqrt (by linarith)
    · refine (coordMin_le _ (Fin.last J)).trans ?_
      rw [modeLiftedNorms_last, hc0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le]
      conv_lhs => rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (Nat.cast_nonneg l) (sq_nonneg (δ / 4))])

/-! ### 3. Smooth power-softmin NLP `\eqref{opt: NLP}` and `Optimization.NonlinearProgram` -/

/-- Smooth power-softmin task-visitation equality constraint residual `φ_p(taskLiftedNorms) - ε`.
-/
def taskNLPConstraint {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (ε p : ℝ)
    (x : UAVTrajectory N d) (i : Fin τ) : ℝ :=
  powerSoftmin p (P.taskLiftedNorms ε x i) - ε

/-- Definitional formula for `TrajectoryProblem.taskNLPConstraint`. -/
theorem taskNLPConstraint_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (ε p : ℝ)
    (x : UAVTrajectory N d) (i : Fin τ) :
    P.taskNLPConstraint ε p x i = powerSoftmin p (P.taskLiftedNorms ε x i) - ε := by rfl

/-- Smooth power-softmin mode-disjunction equality constraint residual
`φ_p(modeLiftedNorms) - ε`. -/
def modeNLPConstraint {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) : ℝ :=
  powerSoftmin p (P.modeLiftedNorms δ ε x k) - ε

/-- Definitional formula for `TrajectoryProblem.modeNLPConstraint`. -/
theorem modeNLPConstraint_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ)
    (x : UAVTrajectory N d) (k : Fin (N - 1)) :
    P.modeNLPConstraint δ ε p x k = powerSoftmin p (P.modeLiftedNorms δ ε x k) - ε := by rfl

/-- Exact satisfaction of the smooth power-softmin equality constraints. -/
def IsSmoothNLPEqFeasible {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (δ ε p : ℝ) (x : UAVTrajectory N d) : Prop :=
  (∀ i : Fin τ, P.taskNLPConstraint ε p x i = 0) ∧
    ∀ k : Fin (N - 1), P.modeNLPConstraint δ ε p x k = 0

/-- Definitional formula for `TrajectoryProblem.IsSmoothNLPEqFeasible`. -/
theorem isSmoothNLPEqFeasible_def {N d τ J l : ℕ} (P : TrajectoryProblem N d τ J l)
    (δ ε p : ℝ) (x : UAVTrajectory N d) :
    P.IsSmoothNLPEqFeasible δ ε p x =
      ((∀ i : Fin τ, P.taskNLPConstraint ε p x i = 0) ∧
        ∀ k : Fin (N - 1), P.modeNLPConstraint δ ε p x k = 0) := by rfl

@[simp, grind =]
theorem isSmoothNLPEqFeasible_iff {N d τ J l : ℕ} {P : TrajectoryProblem N d τ J l}
    {δ ε p : ℝ} {x : UAVTrajectory N d} :
    P.IsSmoothNLPEqFeasible δ ε p x ↔
      (∀ i : Fin τ, P.taskNLPConstraint ε p x i = 0) ∧
        ∀ k : Fin (N - 1), P.modeNLPConstraint δ ε p x k = 0 := by exact Iff.rfl

/-- Full feasibility of the smooth power-softmin NLP `\eqref{opt: NLP}`. -/
def IsNLPFeasible {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l)
    (δ ε p : ℝ) (x : UAVTrajectory N d) : Prop :=
  P.IsSmoothFeasible x ∧ P.IsSmoothNLPEqFeasible δ ε p x

/-- Definitional formula for `TrajectoryProblem.IsNLPFeasible`. -/
theorem isNLPFeasible_def {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l)
    (δ ε p : ℝ) (x : UAVTrajectory N d) :
    P.IsNLPFeasible δ ε p x = (P.IsSmoothFeasible x ∧ P.IsSmoothNLPEqFeasible δ ε p x) := by rfl

@[simp, grind =]
theorem isNLPFeasible_iff {N d τ J l : ℕ} [NeZero N] {P : TrajectoryProblem N d τ J l}
    {δ ε p : ℝ} {x : UAVTrajectory N d} :
    P.IsNLPFeasible δ ε p x ↔
      P.IsSmoothFeasible x ∧ P.IsSmoothNLPEqFeasible δ ε p x := by exact Iff.rfl

/-- Equality-constraint index type for the smooth NLP `\eqref{opt: NLP}`. -/
inductive SmoothNLPEqIdx (N d τ : ℕ) : Type
  | initPos (j : Fin d) | finalPos (j : Fin d) | initEnergy
  | batteryDyn (k : Fin (N - 1)) | taskCompl (i : Fin τ) | modeCompl (k : Fin (N - 1))
  deriving DecidableEq

/-- Inequality-constraint index type for the smooth NLP `\eqref{opt: NLP}` (`0 ≤ ineqCon`). -/
inductive SmoothNLPIneqIdx (N : ℕ) : Type
  | speed (k : Fin (N - 1)) | energyMin (k : Fin (N - 1)) | energyMax (k : Fin (N - 1))
  | stepDurMin (k : Fin (N - 1)) | stepDurMax (k : Fin (N - 1))
  deriving DecidableEq

instance (N d τ : ℕ) : Fintype (SmoothNLPEqIdx N d τ) :=
  Fintype.ofEquiv (Fin d ⊕ Fin d ⊕ Unit ⊕ Fin (N - 1) ⊕ Fin τ ⊕ Fin (N - 1))
    { toFun
        | Sum.inl j => .initPos j | Sum.inr (Sum.inl j) => .finalPos j
        | Sum.inr (Sum.inr (Sum.inl ())) => .initEnergy
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .batteryDyn k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .taskCompl i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) => .modeCompl k
      invFun
        | .initPos j => Sum.inl j | .finalPos j => Sum.inr (Sum.inl j)
        | .initEnergy => Sum.inr (Sum.inr (Sum.inl ()))
        | .batteryDyn k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
        | .taskCompl i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | .modeCompl k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
      left_inv x := by rcases x with _ | _ | ⟨⟩ | _ | _ | _ <;> rfl
      right_inv x := by cases x <;> rfl }

instance (N : ℕ) : Fintype (SmoothNLPIneqIdx N) :=
  Fintype.ofEquiv (Fin (N - 1) ⊕ Fin (N - 1) ⊕ Fin (N - 1) ⊕ Fin (N - 1) ⊕ Fin (N - 1))
    { toFun
        | Sum.inl k => .speed k | Sum.inr (Sum.inl k) => .energyMin k
        | Sum.inr (Sum.inr (Sum.inl k)) => .energyMax k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .stepDurMin k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .stepDurMax k
      invFun
        | .speed k => Sum.inl k | .energyMin k => Sum.inr (Sum.inl k)
        | .energyMax k => Sum.inr (Sum.inr (Sum.inl k))
        | .stepDurMin k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
        | .stepDurMax k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
      left_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Smooth nonlinear program `\eqref{opt: NLP}` instantiated as an `Optimization.NonlinearProgram`
over `TrajectorySpace N d`, using smooth squared velocity constraints
`(v_d s_k)^2 - ‖r_{k+1} - r_k‖^2 ≥ 0`. -/
def toSmoothNLP {N d τ J l : ℕ} [NeZero N] (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) :
    Optimization.NonlinearProgram (TrajectorySpace N d)
      (SmoothNLPEqIdx N d τ) (SmoothNLPIneqIdx N) where
  obj v := (UAVTrajectory.ofSpace v).missionTime
  eqCon
    | .initPos j, v => (UAVTrajectory.ofSpace v).pos 0 j - P.initPos j
    | .finalPos j, v => (UAVTrajectory.ofSpace v).pos (lastTimestamp N) j - P.finalPos j
    | .initEnergy, v => (UAVTrajectory.ofSpace v).energy 0 - P.eMax
    | .batteryDyn k, v =>
        (UAVTrajectory.ofSpace v).energy (stepEnd k) -
          unifiedBatteryStep P.chargeMap P.dischargeMap
            ((UAVTrajectory.ofSpace v).energy (stepStart k))
            ((UAVTrajectory.ofSpace v).stepDur k) ((UAVTrajectory.ofSpace v).chargeDur k)
    | .taskCompl i, v => P.taskNLPConstraint ε p (UAVTrajectory.ofSpace v) i
    | .modeCompl k, v => P.modeNLPConstraint δ ε p (UAVTrajectory.ofSpace v) k
  ineqCon
    | .speed k, v =>
        (P.maxSpeed * (UAVTrajectory.ofSpace v).stepDur k) ^ 2 -
          ‖(UAVTrajectory.ofSpace v).pos (stepEnd k) -
            (UAVTrajectory.ofSpace v).pos (stepStart k)‖ ^ 2
    | .energyMin k, v => (UAVTrajectory.ofSpace v).energy (stepEnd k) - P.eMin
    | .energyMax k, v => P.eMax - (UAVTrajectory.ofSpace v).energy (stepEnd k)
    | .stepDurMin k, v => (UAVTrajectory.ofSpace v).stepDur k - P.sMin
    | .stepDurMax k, v => P.sMax - (UAVTrajectory.ofSpace v).stepDur k

@[simp, grind =] theorem toSmoothNLP_obj {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).obj v = (UAVTrajectory.ofSpace v).missionTime := by rfl

@[simp, grind =] theorem toSmoothNLP_eqCon_initPos {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (j : Fin d) (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).eqCon (.initPos j) v =
      (UAVTrajectory.ofSpace v).pos 0 j - P.initPos j := by rfl

@[simp, grind =] theorem toSmoothNLP_eqCon_finalPos {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (j : Fin d) (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).eqCon (.finalPos j) v =
      (UAVTrajectory.ofSpace v).pos (lastTimestamp N) j - P.finalPos j := by rfl

@[simp, grind =] theorem toSmoothNLP_eqCon_initEnergy {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).eqCon .initEnergy v =
      (UAVTrajectory.ofSpace v).energy 0 - P.eMax := by rfl

@[simp, grind =] theorem toSmoothNLP_eqCon_batteryDyn {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).eqCon (.batteryDyn k) v =
      (UAVTrajectory.ofSpace v).energy (stepEnd k) -
        unifiedBatteryStep P.chargeMap P.dischargeMap
          ((UAVTrajectory.ofSpace v).energy (stepStart k))
          ((UAVTrajectory.ofSpace v).stepDur k) ((UAVTrajectory.ofSpace v).chargeDur k) := by rfl

@[simp, grind =] theorem toSmoothNLP_eqCon_taskCompl {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (i : Fin τ) (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).eqCon (.taskCompl i) v =
      P.taskNLPConstraint ε p (UAVTrajectory.ofSpace v) i := by rfl

@[simp, grind =] theorem toSmoothNLP_eqCon_modeCompl {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).eqCon (.modeCompl k) v =
      P.modeNLPConstraint δ ε p (UAVTrajectory.ofSpace v) k := by rfl

@[simp, grind =] theorem toSmoothNLP_ineqCon_speed {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).ineqCon (.speed k) v =
      (P.maxSpeed * (UAVTrajectory.ofSpace v).stepDur k) ^ 2 -
        ‖(UAVTrajectory.ofSpace v).pos (stepEnd k) -
          (UAVTrajectory.ofSpace v).pos (stepStart k)‖ ^ 2 := by rfl

@[simp, grind =] theorem toSmoothNLP_ineqCon_energyMin {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).ineqCon (.energyMin k) v =
      (UAVTrajectory.ofSpace v).energy (stepEnd k) - P.eMin := by rfl

@[simp, grind =] theorem toSmoothNLP_ineqCon_energyMax {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).ineqCon (.energyMax k) v =
      P.eMax - (UAVTrajectory.ofSpace v).energy (stepEnd k) := by rfl

@[simp, grind =] theorem toSmoothNLP_ineqCon_stepDurMin {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).ineqCon (.stepDurMin k) v =
      (UAVTrajectory.ofSpace v).stepDur k - P.sMin := by rfl

@[simp, grind =] theorem toSmoothNLP_ineqCon_stepDurMax {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) (δ ε p : ℝ) (k : Fin (N - 1))
    (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).ineqCon (.stepDurMax k) v =
      P.sMax - (UAVTrajectory.ofSpace v).stepDur k := by rfl

/-- Any smooth-feasible trajectory satisfies all inequality constraints of `P.toSmoothNLP δ ε p`.
-/
theorem IsSmoothFeasible.toSmoothNLP_ineqCon_nonneg {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {x : UAVTrajectory N d} (h : P.IsSmoothFeasible x)
    (δ ε p : ℝ) (j : SmoothNLPIneqIdx N) :
    0 ≤ (P.toSmoothNLP δ ε p).ineqCon j x.toSpace := by
  rw [isSmoothFeasible_iff] at h
  rcases h with ⟨_, _, _, hSpd, hEn, hDur, _⟩
  cases j with
  | speed k =>
    rw [toSmoothNLP_ineqCon_speed, UAVTrajectory.ofSpace_toSpace, sub_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hSpd k))).2 (hSpd k)
  | energyMin k => simp [(hEn k).1]
  | energyMax k => simp [(hEn k).2]
  | stepDurMin k => simp [(hDur k).1]
  | stepDurMax k => simp [(hDur k).2]

/-- Exact equivalence between feasibility of `P.toSmoothNLP` and `P.IsNLPFeasible` when
`0 ≤ P.maxSpeed` and `0 ≤ P.sMin`. -/
theorem toSmoothNLP_isFeasible_iff {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} (hvd : 0 ≤ P.maxSpeed) (hsMin : 0 ≤ P.sMin)
    (δ ε p : ℝ) (v : TrajectorySpace N d) :
    (P.toSmoothNLP δ ε p).IsFeasible v ↔ P.IsNLPFeasible δ ε p (UAVTrajectory.ofSpace v) := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isNLPFeasible_iff, isSmoothFeasible_iff,
    isSmoothNLPEqFeasible_iff]
  constructor
  · rintro ⟨hEq, hIneq⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · ext j; simpa [sub_eq_zero] using hEq (.initPos j)
    · ext j; simpa [sub_eq_zero] using hEq (.finalPos j)
    · simpa [sub_eq_zero] using hEq .initEnergy
    · intro k
      have hs0 : 0 ≤ (UAVTrajectory.ofSpace v).stepDur k :=
        hsMin.trans (sub_nonneg.1 (by simpa using hIneq (.stepDurMin k)))
      exact (speed_le_iff_norm_sq_le hvd hs0).2 (sub_nonneg.1 (by simpa using hIneq (.speed k)))
    · exact fun k ↦ ⟨sub_nonneg.1 (by simpa using hIneq (.energyMin k)),
        sub_nonneg.1 (by simpa using hIneq (.energyMax k))⟩
    · exact fun k ↦ ⟨sub_nonneg.1 (by simpa using hIneq (.stepDurMin k)),
        sub_nonneg.1 (by simpa using hIneq (.stepDurMax k))⟩
    · exact fun k ↦ sub_eq_zero.1 (by simpa using hEq (.batteryDyn k))
    · exact fun i ↦ by simpa using hEq (.taskCompl i)
    · exact fun k ↦ by simpa using hEq (.modeCompl k)
  · rintro ⟨⟨hr0, hrf, he0, hSpd, hEn, hDur, hDyn⟩, hTask, hMode⟩
    refine ⟨fun idx ↦ ?_, fun j ↦ ?_⟩
    · cases idx with
      | initPos j => simp [hr0]
      | finalPos j => simp [hrf]
      | initEnergy => simp [he0]
      | batteryDyn k => simp [hDyn k]
      | taskCompl i => simp [hTask i]
      | modeCompl k => simp [hMode k]
    · have hSm : P.IsSmoothFeasible (UAVTrajectory.ofSpace v) :=
        isSmoothFeasible_iff.2 ⟨hr0, hrf, he0, hSpd, hEn, hDur, hDyn⟩
      simpa only [UAVTrajectory.toSpace_ofSpace] using hSm.toSmoothNLP_ineqCon_nonneg δ ε p j

private lemma cd_pos {N d : ℕ} (k : Fin N) :
    ContDiff ℝ 1 (fun v : TrajectorySpace N d ↦ (UAVTrajectory.ofSpace v).pos k) :=
  (UAVTrajectory.contDiff_ofSpace_pos_apply k).of_le le_top

private lemma cd_energy {N d : ℕ} (k : Fin N) :
    ContDiff ℝ 1 (fun v : TrajectorySpace N d ↦ (UAVTrajectory.ofSpace v).energy k) :=
  (UAVTrajectory.contDiff_ofSpace_energy_apply k).of_le le_top

private lemma cd_stepDur {N d : ℕ} (k : Fin (N - 1)) :
    ContDiff ℝ 1 (fun v : TrajectorySpace N d ↦ (UAVTrajectory.ofSpace v).stepDur k) :=
  (UAVTrajectory.contDiff_ofSpace_stepDur_apply k).of_le le_top

private lemma cd_chargeDur {N d : ℕ} (k : Fin (N - 1)) :
    ContDiff ℝ 1 (fun v : TrajectorySpace N d ↦ (UAVTrajectory.ofSpace v).chargeDur k) :=
  (UAVTrajectory.contDiff_ofSpace_chargeDur_apply k).of_le le_top

private lemma contDiff_norm_sq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {n : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun v : E ↦ ‖f v‖ ^ 2) := by
  rw [show (fun v : E ↦ ‖f v‖ ^ 2) = fun v : E ↦ ∑ j : Fin m, (f v j) ^ 2 from
    funext fun v ↦ EuclideanSpace.real_norm_sq_eq (f v)]
  exact ContDiff.sum fun j _ ↦ ((contDiff_piLp_apply (p := 2) (i := j)).comp hf).pow 2

private lemma contDiff_one_taskLiftedNorms {N d τ J l : ℕ}
    (P : TrajectoryProblem N d τ J l) {ε : ℝ} (hε : 0 < ε) (i : Fin τ) :
    ContDiff ℝ 1 (fun v : TrajectorySpace N d ↦
      P.taskLiftedNorms ε (UAVTrajectory.ofSpace v) i) := by
  refine contDiff_piLp' 2 fun k ↦ ?_
  rw [show (fun v : TrajectorySpace N d ↦ P.taskLiftedNorms ε (UAVTrajectory.ofSpace v) i k) =
      fun v ↦ √(‖(UAVTrajectory.ofSpace v).pos k - P.taskLoc i‖ ^ 2 + ε ^ 2) from
    funext fun v ↦ P.taskLiftedNorms_apply ε (UAVTrajectory.ofSpace v) i k]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
  exact ((contDiff_norm_sq_comp ((cd_pos k).sub contDiff_const)).add contDiff_const).sqrt
    fun _ ↦ by positivity

private lemma contDiff_one_modeLiftedNorms {N d τ J l : ℕ}
    (P : TrajectoryProblem N d τ J l)
    (hg : ∀ j : Fin J, ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        P.chargeConstr j q.1 q.2.1 q.2.2))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (k : Fin (N - 1)) :
    ContDiff ℝ 1 (fun v : TrajectorySpace N d ↦
      P.modeLiftedNorms δ ε (UAVTrajectory.ofSpace v) k) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
  refine contDiff_piLp' 2 (Fin.lastCases ?_ fun j ↦ ?_)
  · rw [show (fun v : TrajectorySpace N d ↦
        P.modeLiftedNorms δ ε (UAVTrajectory.ofSpace v) k (Fin.last J)) =
        fun v ↦ √(((UAVTrajectory.ofSpace v).chargeDur k) ^ 2 + ε ^ 2) from
      funext fun v ↦ P.modeLiftedNorms_last δ ε (UAVTrajectory.ofSpace v) k]
    exact (((cd_chargeDur k).pow 2).add contDiff_const).sqrt fun _ ↦ by positivity
  · rw [show (fun v : TrajectorySpace N d ↦
        P.modeLiftedNorms δ ε (UAVTrajectory.ofSpace v) k j.castSucc) =
        fun v ↦ √(((UAVTrajectory.ofSpace v).chargeDur k -
            (UAVTrajectory.ofSpace v).stepDur k) ^ 2 +
          ‖smoothViolationVec δ (P.chargeConstr j ((UAVTrajectory.ofSpace v).pos (stepStart k))
            ((UAVTrajectory.ofSpace v).pos (stepEnd k))
            ((UAVTrajectory.ofSpace v).stepDur k))‖ ^ 2 + ε ^ 2) from
      funext fun v ↦ P.modeLiftedNorms_castSucc δ ε (UAVTrajectory.ofSpace v) k j]
    have hpsi := (contDiff_one_smoothViolationVec hδ).comp
      ((hg j).comp ((cd_pos (stepStart k)).prodMk ((cd_pos (stepEnd k)).prodMk (cd_stepDur k))))
    exact ((((cd_chargeDur k).sub (cd_stepDur k)).pow 2).add (contDiff_norm_sq_comp hpsi) |>.add
      contDiff_const).sqrt fun _ ↦ by positivity

/-- Continuous differentiability (`C^1`) of every objective, equality constraint, and inequality
constraint function in `P.toSmoothNLP δ ε p` on `TrajectorySpace N d` whenever `chargeMap`,
`dischargeMap`, and `chargeConstr` are `C^1` and `0 < δ`, `0 < ε`. -/
theorem contDiff_one_toSmoothNLP {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l}
    (hfc : ContDiff ℝ 1 (Function.uncurry P.chargeMap))
    (hfd : ContDiff ℝ 1 (Function.uncurry P.dischargeMap))
    (hg : ∀ j : Fin J, ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        P.chargeConstr j q.1 q.2.1 q.2.2))
    {δ ε p : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ContDiff ℝ 1 (P.toSmoothNLP δ ε p).obj ∧
      (∀ i : SmoothNLPEqIdx N d τ, ContDiff ℝ 1 ((P.toSmoothNLP δ ε p).eqCon i)) ∧
      ∀ j : SmoothNLPIneqIdx N, ContDiff ℝ 1 ((P.toSmoothNLP δ ε p).ineqCon j) := by
  refine ⟨UAVTrajectory.contDiff_missionTime_ofSpace.of_le le_top, ?_, ?_⟩
  · rintro (j | j | ⟨⟩ | k | i | k)
    · exact ((contDiff_piLp_apply (p := 2) (i := j)).comp (cd_pos 0)).sub contDiff_const
    · exact ((contDiff_piLp_apply (p := 2) (i := j)).comp
        (cd_pos (lastTimestamp N))).sub contDiff_const
    · exact (cd_energy 0).sub contDiff_const
    · exact (cd_energy (stepEnd k)).sub ((contDiff_unifiedBatteryStep hfc hfd).comp
        ((cd_energy (stepStart k)).prodMk ((cd_stepDur k).prodMk (cd_chargeDur k))))
    · refine (contDiff_iff_contDiffAt.2 fun v ↦ ?_).sub contDiff_const
      exact ((contDiffAt_powerSoftmin
        (P.isPositiveOrthant_taskLiftedNorms hε.ne' (UAVTrajectory.ofSpace v) i)).of_le
          le_top).comp v (contDiff_one_taskLiftedNorms P hε i).contDiffAt
    · refine (contDiff_iff_contDiffAt.2 fun v ↦ ?_).sub contDiff_const
      exact ((contDiffAt_powerSoftmin
        (P.isPositiveOrthant_modeLiftedNorms δ hε.ne' (UAVTrajectory.ofSpace v) k)).of_le
          le_top).comp v (contDiff_one_modeLiftedNorms P hg hδ hε k).contDiffAt
  · rintro (k | k | k | k | k)
    · exact ((contDiff_const.mul (cd_stepDur k)).pow 2).sub
        (contDiff_norm_sq_comp ((cd_pos (stepEnd k)).sub (cd_pos (stepStart k))))
    · exact (cd_energy (stepEnd k)).sub contDiff_const
    · exact contDiff_const.sub (cd_energy (stepEnd k))
    · exact (cd_stepDur k).sub contDiff_const
    · exact contDiff_const.sub (cd_stepDur k)

/-- Quantitative task-visitation residual bound from Theorem 1. -/
theorem task_dist_le_of_taskNLPConstraint_le {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {ε p tol : ℝ} {x : UAVTrajectory N d} {i : Fin τ}
    (hε : 0 < ε) (hp : 0 < p) (ht : P.taskNLPConstraint ε p x i ≤ tol) :
    ∃ k : Fin N, ‖x.pos k - P.taskLoc i‖ ≤ √(((N : ℝ) ^ (1 / p) * (ε + tol)) ^ 2 - ε ^ 2) := by
  rw [taskNLPConstraint_def] at ht
  have hmin_le : coordMin (P.taskLiftedNorms ε x i) ≤ (N : ℝ) ^ (1 / p) * (ε + tol) :=
    (coordMin_le_dim_rpow_mul_powerSoftmin hp
      (P.isPositiveOrthant_taskLiftedNorms hε.ne' x i)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  obtain ⟨k, hk⟩ := exists_eq_coordMin (P.taskLiftedNorms ε x i)
  have hsqrt_le : √(‖x.pos k - P.taskLoc i‖ ^ 2 + ε ^ 2) ≤ (N : ℝ) ^ (1 / p) * (ε + tol) := by
    rwa [← taskLiftedNorms_apply P ε x i k, hk]
  have hsq : ‖x.pos k - P.taskLoc i‖ ^ 2 + ε ^ 2 ≤ ((N : ℝ) ^ (1 / p) * (ε + tol)) ^ 2 := by
    have h1 := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hsqrt_le)).2 hsqrt_le
    rwa [Real.sq_sqrt (by positivity)] at h1
  refine ⟨k, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (x.pos k - P.taskLoc i))]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Quantitative mode-disjunction residual bound from Theorem 1. -/
theorem mode_residual_of_modeNLPConstraint_le {N d τ J l : ℕ}
    {P : TrajectoryProblem N d τ J l} {δ ε p tol : ℝ} {x : UAVTrajectory N d} {k : Fin (N - 1)}
    (hδ : 0 < δ) (hε : 0 < ε) (hp : 0 < p) (hm : P.modeNLPConstraint δ ε p x k ≤ tol) :
    (∃ j : Fin J,
        |x.chargeDur k - x.stepDur k| ≤
          √((((J + 1 : ℕ) : ℝ) ^ (1 / p) * (ε + tol)) ^ 2 - ε ^ 2) ∧
        ∀ m : Fin l,
          P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤
            √((((J + 1 : ℕ) : ℝ) ^ (1 / p) * (ε + tol)) ^ 2 - ε ^ 2)) ∨
      |x.chargeDur k| ≤ √((((J + 1 : ℕ) : ℝ) ^ (1 / p) * (ε + tol)) ^ 2 - ε ^ 2) := by
  rw [modeNLPConstraint_def] at hm
  set R : ℝ := ((J + 1 : ℕ) : ℝ) ^ (1 / p) * (ε + tol)
  have hmin_le : coordMin (P.modeLiftedNorms δ ε x k) ≤ R :=
    (coordMin_le_dim_rpow_mul_powerSoftmin hp
      (P.isPositiveOrthant_modeLiftedNorms δ hε.ne' x k)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg (J + 1)) _))
  obtain ⟨j₀, hj₀⟩ := exists_eq_coordMin (P.modeLiftedNorms δ ε x k)
  have hj₀_le : P.modeLiftedNorms δ ε x k j₀ ≤ R := hj₀.symm ▸ hmin_le
  revert hj₀_le
  refine Fin.lastCases (fun hlast ↦ Or.inr ?_) (fun j hcast ↦ Or.inl ?_) j₀
  · rw [modeLiftedNorms_last] at hlast
    have hsq : (x.chargeDur k) ^ 2 + ε ^ 2 ≤ R ^ 2 := by
      have h1 := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hlast)).2 hlast
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  · set g := P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k)
    rw [modeLiftedNorms_castSucc] at hcast
    have hsq : (x.chargeDur k - x.stepDur k) ^ 2 + ‖smoothViolationVec δ g‖ ^ 2 +
        ε ^ 2 ≤ R ^ 2 := by
      have h1 := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hcast)).2 hcast
      rwa [Real.sq_sqrt (by positivity)] at h1
    refine ⟨j, ?_, fun m ↦ ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖smoothViolationVec δ g‖])
    · have hvec_le : ‖smoothViolationVec δ g‖ ≤ √(R ^ 2 - ε ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.chargeDur k - x.stepDur k)])
      have hcoord_le : smoothViolationScalar δ (g m) ≤ ‖smoothViolationVec δ g‖ := by
        calc smoothViolationScalar δ (g m)
            ≤ |smoothViolationVec δ g m| := by rw [smoothViolationVec_apply]; exact le_abs_self _
          _ = ‖smoothViolationVec δ g m‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖smoothViolationVec δ g‖ := PiLp.norm_apply_le _ m
      exact (le_smoothViolationScalar hδ _).trans (hcoord_le.trans hvec_le)

/-- Disjunctive residual bounds at exact smooth NLP equality feasibility (`tol = 0`). -/
theorem IsSmoothNLPEqFeasible.disjunctive_residual_bounds {N d τ J l : ℕ} [NeZero N]
    {P : TrajectoryProblem N d τ J l} {δ ε p : ℝ} {x : UAVTrajectory N d}
    (hδ : 0 < δ) (hε : 0 < ε) (hp : 0 < p) (h : P.IsSmoothNLPEqFeasible δ ε p x) :
    (∀ i : Fin τ,
        ∃ k : Fin N, ‖x.pos k - P.taskLoc i‖ ≤ √(((N : ℝ) ^ (1 / p) * ε) ^ 2 - ε ^ 2)) ∧
      ∀ k : Fin (N - 1),
        (∃ j : Fin J,
            |x.chargeDur k - x.stepDur k| ≤
              √((((J + 1 : ℕ) : ℝ) ^ (1 / p) * ε) ^ 2 - ε ^ 2) ∧
            ∀ m : Fin l,
              P.chargeConstr j (x.pos (stepStart k)) (x.pos (stepEnd k)) (x.stepDur k) m ≤
                √((((J + 1 : ℕ) : ℝ) ^ (1 / p) * ε) ^ 2 - ε ^ 2)) ∨
          |x.chargeDur k| ≤ √((((J + 1 : ℕ) : ℝ) ^ (1 / p) * ε) ^ 2 - ε ^ 2) :=
  ⟨fun i ↦ by simpa only [add_zero] using P.task_dist_le_of_taskNLPConstraint_le hε hp (h.1 i).le,
   fun k ↦ by
     simpa only [add_zero] using P.mode_residual_of_modeNLPConstraint_le hδ hε hp (h.2 k).le⟩

/-- Pointwise asymptotic convergence of `taskNLPConstraint` to `coordMin (taskLiftedNorms) - ε`
as `p → ∞`. -/
theorem tendsto_taskNLPConstraint_atTop {N d τ J l : ℕ} [NeZero N]
    (P : TrajectoryProblem N d τ J l) {ε : ℝ} (hε : ε ≠ 0) (x : UAVTrajectory N d) (i : Fin τ) :
    Tendsto (fun p : ℝ ↦ P.taskNLPConstraint ε p x i) atTop
      (𝓝 (coordMin (P.taskLiftedNorms ε x i) - ε)) := by
  rw [funext fun p ↦ P.taskNLPConstraint_def ε p x i]
  exact (tendsto_powerSoftmin_coordMin_atTop
    (P.isPositiveOrthant_taskLiftedNorms hε x i)).sub_const ε

/-- Pointwise asymptotic convergence of `modeNLPConstraint` to `coordMin (modeLiftedNorms) - ε`
as `p → ∞`. -/
theorem tendsto_modeNLPConstraint_atTop {N d τ J l : ℕ}
    (P : TrajectoryProblem N d τ J l) (δ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : UAVTrajectory N d)
    (k : Fin (N - 1)) :
    Tendsto (fun p : ℝ ↦ P.modeNLPConstraint δ ε p x k) atTop
      (𝓝 (coordMin (P.modeLiftedNorms δ ε x k) - ε)) := by
  rw [funext fun p ↦ P.modeNLPConstraint_def δ ε p x k]
  exact (tendsto_powerSoftmin_coordMin_atTop
    (P.isPositiveOrthant_modeLiftedNorms δ hε x k)).sub_const ε

end TrajectoryProblem

/-! ### 4. Homotopy method and benchmark non-vacuity -/

/-- Configuration parameters for Algorithm 1 (homotopy continuation). -/
@[ext]
structure HomotopyConfig where
  /-- Initial smoothing parameter `ε⁰`. -/
  epsInit : ℝ
  /-- Initial power parameter `p⁰`. -/
  pInit : ℝ
  /-- Multiplicative power-growth factor `α > 1`. -/
  alpha : ℝ
  /-- Multiplicative smoothing-decay factor `β ∈ (0, 1)`. -/
  beta : ℝ
  /-- Minimum smoothing threshold `ε_min`. -/
  epsMin : ℝ
  /-- Maximum power threshold `p_max`. -/
  pMax : ℝ
  /-- Number of homotopy stages `L`. -/
  stages : ℕ

/-- Smoothing parameter `ε` at stage `ℓ` (0-indexed: stage `0` uses `epsInit`). -/
def homotopyEps (cfg : HomotopyConfig) : ℕ → ℝ
  | 0 => cfg.epsInit
  | ℓ + 1 => max (cfg.beta * homotopyEps cfg ℓ) cfg.epsMin

@[simp, grind =] theorem homotopyEps_zero (cfg : HomotopyConfig) :
    homotopyEps cfg 0 = cfg.epsInit := by rfl

@[simp, grind =] theorem homotopyEps_succ (cfg : HomotopyConfig) (ℓ : ℕ) :
    homotopyEps cfg (ℓ + 1) = max (cfg.beta * homotopyEps cfg ℓ) cfg.epsMin := by rfl

/-- Power parameter `p` at stage `ℓ` (0-indexed: stage `0` uses `pInit`). -/
def homotopyPower (cfg : HomotopyConfig) : ℕ → ℝ
  | 0 => cfg.pInit
  | ℓ + 1 => min (cfg.alpha * homotopyPower cfg ℓ) cfg.pMax

@[simp, grind =] theorem homotopyPower_zero (cfg : HomotopyConfig) :
    homotopyPower cfg 0 = cfg.pInit := by rfl

@[simp, grind =] theorem homotopyPower_succ (cfg : HomotopyConfig) (ℓ : ℕ) :
    homotopyPower cfg (ℓ + 1) = min (cfg.alpha * homotopyPower cfg ℓ) cfg.pMax := by rfl

private def homotopyRunAux {N d : ℕ}
    (step : ℝ → ℝ → TrajectorySpace N d → TrajectorySpace N d)
    (cfg : HomotopyConfig) : ℕ → TrajectorySpace N d → TrajectorySpace N d
  | 0, x => x
  | m + 1, x => step (homotopyEps cfg m) (homotopyPower cfg m) (homotopyRunAux step cfg m x)

/-- Execution of `cfg.stages` homotopy continuation stages (Algorithm 1).
-/
def homotopyRun {N d : ℕ} (step : ℝ → ℝ → TrajectorySpace N d → TrajectorySpace N d)
    (cfg : HomotopyConfig) (x₀ : TrajectorySpace N d) : TrajectorySpace N d :=
  homotopyRunAux step cfg cfg.stages x₀

/-- Definitional unfolding of `homotopyRun` when `cfg.stages = 0`. -/
theorem homotopyRun_zero {N d : ℕ}
    (step : ℝ → ℝ → TrajectorySpace N d → TrajectorySpace N d)
    (cfg : HomotopyConfig) (h0 : cfg.stages = 0) (x₀ : TrajectorySpace N d) :
    homotopyRun step cfg x₀ = x₀ := by rw [homotopyRun, h0]; rfl

private lemma homotopyEps_with_stages (cfg : HomotopyConfig) (s : ℕ) :
    homotopyEps { cfg with stages := s } = homotopyEps cfg := by
  ext ℓ; induction ℓ with | zero => rfl | succ k ih => simp [ih]

private lemma homotopyPower_with_stages (cfg : HomotopyConfig) (s : ℕ) :
    homotopyPower { cfg with stages := s } = homotopyPower cfg := by
  ext ℓ; induction ℓ with | zero => rfl | succ k ih => simp [ih]

/-- One-stage unrolling of `homotopyRun` when `cfg.stages = m + 1`. -/
theorem homotopyRun_stages_succ {N d : ℕ}
    (step : ℝ → ℝ → TrajectorySpace N d → TrajectorySpace N d)
    (cfg : HomotopyConfig) (m : ℕ) (x₀ : TrajectorySpace N d) :
    homotopyRun step { cfg with stages := m + 1 } x₀ =
      step (homotopyEps cfg m) (homotopyPower cfg m)
        (homotopyRun step { cfg with stages := m } x₀) := by
  have haux : ∀ k : ℕ, homotopyRunAux step { cfg with stages := m + 1 } k x₀ =
      homotopyRunAux step { cfg with stages := m } k x₀ := by
    intro k; induction k with
    | zero => rfl
    | succ r ih =>
      simp only [homotopyRunAux, ih, homotopyEps_with_stages, homotopyPower_with_stages]
  rw [homotopyRun, homotopyRun]; dsimp only
  rw [homotopyRunAux, homotopyEps_with_stages, homotopyPower_with_stages, haux m]

/-- Lower bound `cfg.epsMin ≤ homotopyEps cfg ℓ` whenever `cfg.epsMin ≤ cfg.epsInit`. -/
theorem homotopyEps_ge_epsMin (cfg : HomotopyConfig) (hInit : cfg.epsMin ≤ cfg.epsInit) :
    ∀ ℓ : ℕ, cfg.epsMin ≤ homotopyEps cfg ℓ
  | 0 => hInit
  | ℓ + 1 => by simp [homotopyEps_succ]

/-- Closed-form clamped geometric decay `homotopyEps cfg ℓ = max (cfg.beta ^ ℓ * cfg.epsInit)
cfg.epsMin`. -/
theorem homotopyEps_eq_max (cfg : HomotopyConfig) (hβ0 : 0 ≤ cfg.beta) (hβ1 : cfg.beta ≤ 1)
    (hmin : 0 ≤ cfg.epsMin) (hInit : cfg.epsMin ≤ cfg.epsInit) (ℓ : ℕ) :
    homotopyEps cfg ℓ = max (cfg.beta ^ ℓ * cfg.epsInit) cfg.epsMin := by
  induction ℓ with
  | zero => rw [homotopyEps_zero, pow_zero, one_mul, max_eq_left hInit]
  | succ k ih =>
    rw [homotopyEps_succ, ih, mul_max_of_nonneg _ _ hβ0, max_assoc,
      max_eq_right (mul_le_of_le_one_left hmin hβ1), pow_succ', mul_assoc]

/-- Antitonicity of the homotopy smoothing schedule `homotopyEps cfg`. -/
theorem homotopyEps_antitone (cfg : HomotopyConfig) (hβ1 : cfg.beta ≤ 1)
    (hmin : 0 ≤ cfg.epsMin) (hInit : cfg.epsMin ≤ cfg.epsInit) :
    Antitone (homotopyEps cfg) := by
  refine antitone_nat_of_succ_le fun ℓ ↦ ?_
  have hge : 0 ≤ homotopyEps cfg ℓ := hmin.trans (homotopyEps_ge_epsMin cfg hInit ℓ)
  rw [homotopyEps_succ]
  exact max_le (mul_le_of_le_one_left hge hβ1) (homotopyEps_ge_epsMin cfg hInit ℓ)

/-- Upper bound `homotopyPower cfg ℓ ≤ cfg.pMax` whenever `cfg.pInit ≤ cfg.pMax`. -/
theorem homotopyPower_le_pMax (cfg : HomotopyConfig) (hInit : cfg.pInit ≤ cfg.pMax) :
    ∀ ℓ : ℕ, homotopyPower cfg ℓ ≤ cfg.pMax
  | 0 => hInit
  | ℓ + 1 => by simp [homotopyPower_succ]

/-- Closed-form clamped geometric growth `homotopyPower cfg ℓ = min (cfg.alpha ^ ℓ * cfg.pInit)
cfg.pMax`. -/
theorem homotopyPower_eq_min (cfg : HomotopyConfig) (hα : 1 ≤ cfg.alpha) (hp0 : 0 ≤ cfg.pInit)
    (hInit : cfg.pInit ≤ cfg.pMax) (ℓ : ℕ) :
    homotopyPower cfg ℓ = min (cfg.alpha ^ ℓ * cfg.pInit) cfg.pMax := by
  induction ℓ with
  | zero => rw [homotopyPower_zero, pow_zero, one_mul, min_eq_left hInit]
  | succ k ih =>
    rw [homotopyPower_succ, ih, mul_min_of_nonneg _ _ (zero_le_one.trans hα), min_assoc,
      min_eq_right (le_mul_of_one_le_left (hp0.trans hInit) hα), pow_succ', mul_assoc]

/-- Monotonicity of the homotopy power schedule `homotopyPower cfg`. -/
theorem homotopyPower_monotone (cfg : HomotopyConfig) (hα : 1 ≤ cfg.alpha) (hp0 : 0 ≤ cfg.pInit)
    (hInit : cfg.pInit ≤ cfg.pMax) :
    Monotone (homotopyPower cfg) := by
  refine monotone_nat_of_le_succ fun ℓ ↦ ?_
  have hnonneg : 0 ≤ homotopyPower cfg ℓ := by
    rw [homotopyPower_eq_min cfg hα hp0 hInit ℓ]
    exact le_min (mul_nonneg (pow_nonneg (zero_le_one.trans hα) ℓ) hp0) (hp0.trans hInit)
  rw [homotopyPower_succ]
  exact le_min (le_mul_of_one_le_left hnonneg hα) (homotopyPower_le_pMax cfg hInit ℓ)

/-- Finite-stage clamping: when `0 < epsMin ≤ epsInit`, `0 ≤ beta < 1`, `1 < alpha`, and
`0 < pInit ≤ pMax`, the homotopy schedule reaches `(epsMin, pMax)` in finitely many stages. -/
theorem homotopy_eventually_const (cfg : HomotopyConfig) (hmin : 0 < cfg.epsMin)
    (hEpsInit : cfg.epsMin ≤ cfg.epsInit) (hβ0 : 0 ≤ cfg.beta) (hβ1 : cfg.beta < 1)
    (hα : 1 < cfg.alpha) (hp0 : 0 < cfg.pInit) (hpInit : cfg.pInit ≤ cfg.pMax) :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      homotopyEps cfg ℓ = cfg.epsMin ∧ homotopyPower cfg ℓ = cfg.pMax := by
  have heps_tend : Tendsto (fun ℓ : ℕ ↦ cfg.beta ^ ℓ * cfg.epsInit) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const cfg.epsInit
  have hpow_tend : Tendsto (fun ℓ : ℕ ↦ cfg.alpha ^ ℓ * cfg.pInit) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hα).atTop_mul_const hp0
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (heps_tend.eventually (Iic_mem_nhds hmin))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (hpow_tend.eventually (Ici_mem_atTop cfg.pMax))
  refine ⟨max L₁ L₂, fun ℓ hℓ ↦ ⟨?_, ?_⟩⟩
  · rw [homotopyEps_eq_max cfg hβ0 hβ1.le hmin.le hEpsInit ℓ,
      max_eq_right (hL₁ ℓ ((le_max_left L₁ L₂).trans hℓ))]
  · rw [homotopyPower_eq_min cfg hα.le hp0.le hpInit ℓ,
      min_eq_right (hL₂ ℓ ((le_max_right L₁ L₂).trans hℓ))]

/-- Section IV-A homotopy schedule from `numerical/numerical.tex` (`ε⁰ = 0.2`, `p⁰ = 2`, `α = 1.2`,
`β = 0.6`, `ε_min = 5 × 10⁻⁴`, `p_max = 12`). -/
def numericalHomotopyConfig (L : ℕ) : HomotopyConfig where
  epsInit := 1 / 5
  pInit := 2
  alpha := 6 / 5
  beta := 3 / 5
  epsMin := 1 / 2000
  pMax := 12
  stages := L

/-- Definitional formula for `numericalHomotopyConfig`. -/
theorem numericalHomotopyConfig_def (L : ℕ) :
    numericalHomotopyConfig L =
      { epsInit := 1 / 5, pInit := 2, alpha := 6 / 5, beta := 3 / 5,
        epsMin := 1 / 2000, pMax := 12, stages := L } := by rfl

/-- The Section IV-A homotopy schedule saturates at `(5 × 10⁻⁴, 12)` by stage `12`. -/
theorem numericalHomotopyConfig_clamps_at_12 (L ℓ : ℕ) (hℓ : 12 ≤ ℓ) :
    homotopyEps (numericalHomotopyConfig L) ℓ = 1 / 2000 ∧
      homotopyPower (numericalHomotopyConfig L) ℓ = 12 := by
  set cfg := numericalHomotopyConfig L
  have hβ0 : 0 ≤ cfg.beta := by norm_num [cfg, numericalHomotopyConfig_def]
  have hβ1 : cfg.beta ≤ 1 := by norm_num [cfg, numericalHomotopyConfig_def]
  have hmin : 0 ≤ cfg.epsMin := by norm_num [cfg, numericalHomotopyConfig_def]
  have hEps : cfg.epsMin ≤ cfg.epsInit := by norm_num [cfg, numericalHomotopyConfig_def]
  have hα : 1 ≤ cfg.alpha := by norm_num [cfg, numericalHomotopyConfig_def]
  have hp0 : 0 ≤ cfg.pInit := by norm_num [cfg, numericalHomotopyConfig_def]
  have hpI : cfg.pInit ≤ cfg.pMax := by norm_num [cfg, numericalHomotopyConfig_def]
  have heps12 : homotopyEps cfg 12 = 1 / 2000 := by
    rw [homotopyEps_eq_max cfg hβ0 hβ1 hmin hEps 12]
    change max ((3 / 5 : ℝ) ^ 12 * (1 / 5)) (1 / 2000) = 1 / 2000
    rw [max_eq_right]; norm_num
  have hpow12 : homotopyPower cfg 12 = 12 := by
    rw [homotopyPower_eq_min cfg hα hp0 hpI 12]
    change min ((6 / 5 : ℝ) ^ 12 * 2) 12 = 12
    rw [min_eq_right]; norm_num
  refine ⟨le_antisymm ((homotopyEps_antitone cfg hβ1 hmin hEps hℓ).trans_eq heps12)
      (homotopyEps_ge_epsMin cfg hEps ℓ),
    le_antisymm (homotopyPower_le_pMax cfg hpI ℓ)
      (hpow12.symm.trans_le (homotopyPower_monotone cfg hα hp0 hpI hℓ))⟩

/-- Concrete non-vacuity on `planarMissionBenchmark`: `planarBenchmarkTrajectory` is feasible for
`IsNonsmoothFeasible δ ε` whenever `0 < δ ≤ 1` and `0 < ε`. -/
theorem isNonsmoothFeasible_planarBenchmarkTrajectory {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) :
    planarMissionBenchmark.IsNonsmoothFeasible δ ε planarBenchmarkTrajectory := by
  refine ⟨isGeneralOCPFeasible_planarBenchmarkTrajectory.1, ?_⟩
  rw [TrajectoryProblem.isNonsmoothDisjunctiveFeasible_iff hδ0 hε]
  refine ⟨isGeneralOCPFeasible_planarBenchmarkTrajectory.2.1, fun k ↦ ?_⟩
  fin_cases k
  · right; change (0 : ℝ) = 0; rfl
  · left; refine ⟨0, by change (1 : ℝ) = 1; rfl, fun m ↦ ?_⟩
    change (WithLp.toLp 2
      ![‖planarPt 1 0 - planarPt 1 0‖ - 1, ‖planarPt 1 0 - planarPt 1 0‖ - 1,
        ‖planarPt 1 0 - planarPt 1 0‖ - 1]) m ≤ -δ
    rw [sub_self, norm_zero]
    fin_cases m <;> simp <;> linarith

/-- Non-vacuity of `toSmoothNLP` inequality constraints on `planarBenchmarkTrajectory`. -/
theorem toSmoothNLP_ineqCon_nonneg_planarBenchmarkTrajectory (δ ε p : ℝ)
    (j : TrajectoryProblem.SmoothNLPIneqIdx 3) :
    0 ≤ (planarMissionBenchmark.toSmoothNLP δ ε p).ineqCon j
      planarBenchmarkTrajectory.toSpace :=
  isGeneralOCPFeasible_planarBenchmarkTrajectory.1.toSmoothNLP_ineqCon_nonneg δ ε p j

/-- Nonpositivity and asymptotic exactness of `taskNLPConstraint` and `modeNLPConstraint` on
`planarBenchmarkTrajectory`. -/
theorem smoothNLP_residuals_planarBenchmarkTrajectory {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) :
    (∀ p : ℝ, 0 < p →
        planarMissionBenchmark.taskNLPConstraint ε p planarBenchmarkTrajectory 0 ≤ 0) ∧
      (∀ (k : Fin 2) (p : ℝ), 0 < p →
        planarMissionBenchmark.modeNLPConstraint δ ε p planarBenchmarkTrajectory k ≤ 0) ∧
      Tendsto (fun p : ℝ ↦ planarMissionBenchmark.taskNLPConstraint ε p
        planarBenchmarkTrajectory 0) atTop (𝓝 0) ∧
      ∀ k : Fin 2, Tendsto (fun p : ℝ ↦ planarMissionBenchmark.modeNLPConstraint δ ε p
        planarBenchmarkTrajectory k) atTop (𝓝 0) := by
  have hNon := isNonsmoothFeasible_planarBenchmarkTrajectory hδ0 hδ1 hε
  have hTaskMin : coordMin (planarMissionBenchmark.taskLiftedNorms ε planarBenchmarkTrajectory 0) =
      ε := hNon.2.1 0
  have hModeMin : ∀ k : Fin 2,
      coordMin (planarMissionBenchmark.modeLiftedNorms δ ε planarBenchmarkTrajectory k) = ε :=
    hNon.2.2
  refine ⟨fun p hp ↦ ?_, fun k p hp ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [TrajectoryProblem.taskNLPConstraint_def, sub_nonpos]
    exact (powerSoftmin_le_coordMin hp (planarMissionBenchmark.isPositiveOrthant_taskLiftedNorms
      hε.ne' planarBenchmarkTrajectory 0)).trans_eq hTaskMin
  · rw [TrajectoryProblem.modeNLPConstraint_def, sub_nonpos]
    exact (powerSoftmin_le_coordMin hp (planarMissionBenchmark.isPositiveOrthant_modeLiftedNorms δ
      hε.ne' planarBenchmarkTrajectory k)).trans_eq (hModeMin k)
  · simpa only [hTaskMin, sub_self] using
      planarMissionBenchmark.tendsto_taskNLPConstraint_atTop hε.ne' planarBenchmarkTrajectory 0
  · simpa only [hModeMin k, sub_self] using
      planarMissionBenchmark.tendsto_modeNLPConstraint_atTop δ hε.ne' planarBenchmarkTrajectory k

/-- Concrete end-to-end homotopy non-vacuity check on `planarBenchmarkTrajectory` under the
13-stage Section IV-A homotopy schedule. -/
theorem homotopyRun_planarBenchmarkTrajectory_isNonsmoothFeasible :
    let cfg := numericalHomotopyConfig 13
    let vOut := homotopyRun (fun _ _ v ↦ v) cfg planarBenchmarkTrajectory.toSpace
    homotopyEps cfg 12 = 1 / 2000 ∧ homotopyPower cfg 12 = 12 ∧
      planarMissionBenchmark.IsNonsmoothFeasible (1 / 2) (homotopyEps cfg 12)
        (UAVTrajectory.ofSpace vOut) := by
  intro cfg vOut
  have hclamp := numericalHomotopyConfig_clamps_at_12 13 12 le_rfl
  have hid : ∀ m : ℕ, homotopyRunAux (fun _ _ (v : TrajectorySpace 3 2) ↦ v) cfg m
      planarBenchmarkTrajectory.toSpace = planarBenchmarkTrajectory.toSpace := by
    intro m; induction m with | zero => rfl | succ r ih => exact ih
  refine ⟨hclamp.1, hclamp.2, ?_⟩
  rw [show vOut = planarBenchmarkTrajectory.toSpace from hid cfg.stages,
    UAVTrajectory.ofSpace_toSpace, hclamp.1]
  exact isNonsmoothFeasible_planarBenchmarkTrajectory (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2609_40201
