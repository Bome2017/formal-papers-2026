module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries

/-!
# Problem Setup, Proposed FAR-SIGN Algorithm, and Standing Assumptions

This module formalizes Section 2.1–2.3 (along with the asynchronous two-timescale drift
representation and fundamental signum, smoothness, finite-difference, and directional-robustness
lemmas from Appendices A.1 and B) of `arXiv:2605.09337v1`:

1. **$\ell^1$ norm and coordinatewise signum calculus on `EuclideanSpace ℝ (Fin k)`**
   (`l1Norm`, `vecSgn`): $\ell^1$ norm properties, Euclidean-to-$\ell^1$ norm comparison bounds,
   coordinatewise signum vector `vecSgn`, exact pairing `⟪v, vecSgn (-v)⟫ = -‖v‖₁`, and the
   coordinatewise sign-perturbation inequality
   `⟪u, vecSgn (-y) - vecSgn (-u)⟫ ≤ 2 ‖y - u‖₁`.
2. **Worker direction dictionaries $A^{(w)} = [a_1^{(w)} \dots a_m^{(w)}]$**
   (`WorkerDictionary`, `dictTranspose`, `dictApply`, `IsDictionaryBound`, `canonicalDictBound`):
   transpose $(A^{(w)})^\top x$, linear action $A^{(w)} y$, exact adjoint identity
   `⟪dictApply A w y, x⟫ = ⟪y, dictTranspose A w x⟫`, and dictionary norm bounds.
3. **Smooth coercive objective functions** (`stationarySet`, `IsSmoothCoerciveObjective`,
   `centralDiffBias`): $C^2$ coercive $L$-smooth objectives on `EuclideanSpace ℝ (Fin d)`,
   quadratic upper bound (`apply_le_quadratic`), compactness of sublevel sets, existence of global
   minimizers and stationary points, the central finite-difference bias bound
   `|centralDiffBias f gradf x a lam| ≤ L * lam * ‖a‖ ^ 2`, and a concrete quadratic witness.
4. **Two-timescale step-size and perturbation schedules** (`IsStepSizeSchedule`,
   `IsZerothOrderStepSizeSchedule`): standing step-size hypotheses and polynomial schedule
   verification (`isZerothOrderStepSizeSchedule_poly`,
   `isZerothOrderStepSizeSchedule_remark_example`).
5. **Directional robustness condition and benchmark measurement designs**
   (`SatisfiesDirectionalRobustness`, `HasDirectionalMargin`, `fullCoordDict`,
   `fourWorkerScalarDict`): strict $\ell^1$ dominance of honest workers over any subset of size at
   most $|\mathcal{A}|$, compactness proof of uniform positive margin $\eta > 0$ on the unit sphere,
   full-coordinate identity observation design for $2 |\mathcal{A}| < N$, and the 4-worker scalar
   observation design in $\mathbb{R}^2$ for $|\mathcal{A}| \le 1$.
6. **FAR-SIGN Algorithm and asynchronous two-timescale drift representation**
   (`farSignStepX`, `farSignStepY`, `asyncFastDrift`, `asyncSlowDrift`): event-driven signed
   directional updates and single-pair asynchronous fast/slow drift vectors.

## Main declarations

* `Papers.arxiv_2605_09337.l1Norm`, `Papers.arxiv_2605_09337.vecSgn`,
  `Papers.arxiv_2605_09337.mul_scalarSgn_neg_sub_le_two_abs`,
  `Papers.arxiv_2605_09337.inner_vecSgn_neg_sub_le_two_l1Norm`.
* `Papers.arxiv_2605_09337.WorkerDictionary`, `Papers.arxiv_2605_09337.dictTranspose`,
  `Papers.arxiv_2605_09337.dictApply`, `Papers.arxiv_2605_09337.IsDictionaryBound`,
  `Papers.arxiv_2605_09337.canonicalDictBound`.
* `Papers.arxiv_2605_09337.stationarySet`,
  `Papers.arxiv_2605_09337.IsSmoothCoerciveObjective`,
  `Papers.arxiv_2605_09337.IsSmoothCoerciveObjective.apply_le_quadratic`,
  `Papers.arxiv_2605_09337.centralDiffBias`,
  `Papers.arxiv_2605_09337.IsSmoothCoerciveObjective.abs_centralDiffBias_le`.
* `Papers.arxiv_2605_09337.IsStepSizeSchedule`,
  `Papers.arxiv_2605_09337.IsZerothOrderStepSizeSchedule`,
  `Papers.arxiv_2605_09337.isZerothOrderStepSizeSchedule_poly`,
  `Papers.arxiv_2605_09337.isZerothOrderStepSizeSchedule_remark_example`.
* `Papers.arxiv_2605_09337.SatisfiesDirectionalRobustness`,
  `Papers.arxiv_2605_09337.HasDirectionalMargin`,
  `Papers.arxiv_2605_09337.SatisfiesDirectionalRobustness.exists_hasDirectionalMargin`,
  `Papers.arxiv_2605_09337.satisfiesDirectionalRobustness_fullCoord`,
  `Papers.arxiv_2605_09337.satisfiesDirectionalRobustness_fourWorkerScalar`.
* `Papers.arxiv_2605_09337.farSignStepX`, `Papers.arxiv_2605_09337.farSignStepY`,
  `Papers.arxiv_2605_09337.asyncFastDrift`, `Papers.arxiv_2605_09337.asyncSlowDrift`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Section 2.1–2.2 and Algorithm 1 (`\label{alg:R-SIGN_Pseudocode}`, lines 359–477), plus
    Appendix A.1 (`\label{eq:slow time scaleA}`–`\label{asynslowr}`, lines 3095–3130):
    `WorkerDictionary`, `dictTranspose`, `dictApply`, `farSignStepX`, `farSignStepY`,
    `asyncFastDrift`, `asyncSlowDrift`.
  * Assumption 1 (`\label{L-Smooth}`, lines 550–556), equation (`\label{properties of gradient}`,
    lines 3363–3409), and equation (`\label{smoothness-1}`, line 4370):
    `stationarySet`, `IsSmoothCoerciveObjective`, `IsSmoothCoerciveObjective.apply_le_quadratic`,
    `centralDiffBias`, `IsSmoothCoerciveObjective.abs_centralDiffBias_le`.
  * Assumption 4 (`\label{Step-sizeA}`, lines 606–617) and Remark 2.1 (lines 619–628):
    `IsStepSizeSchedule`, `IsZerothOrderStepSizeSchedule`,
    `isZerothOrderStepSizeSchedule_poly`, `isZerothOrderStepSizeSchedule_remark_example`.
  * Assumption 6 (`\label{fawzi-condn}`, lines 652–661) and Remark 2.2 (lines 686–703):
    `SatisfiesDirectionalRobustness`, `HasDirectionalMargin`,
    `SatisfiesDirectionalRobustness.exists_hasDirectionalMargin`,
    `satisfiesDirectionalRobustness_fullCoord`,
    `satisfiesDirectionalRobustness_fourWorkerScalar`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Metric Set
open scoped Topology InnerProductSpace NNReal

namespace Papers.arxiv_2605_09337

/-! ### 1. $\ell^1$ Norm and Coordinatewise Signum Calculus on `EuclideanSpace ℝ (Fin k)` -/

/-- The $\ell^1$ norm `‖v‖₁ = ∑ i, |v i|` on `EuclideanSpace ℝ (Fin k)`. -/
def l1Norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin k, |v i|

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    l1Norm v = ∑ i : Fin k, |v i| := rfl

@[simp, grind =]
theorem l1Norm_zero {k : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  simp [l1Norm]

@[simp, grind =]
theorem l1Norm_neg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

/-- The $\ell^1$ norm is nonnegative. -/
theorem l1Norm_nonneg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- The $\ell^1$ norm vanishes if and only if the vector is zero. -/
@[simp, grind =]
theorem l1Norm_eq_zero_iff {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} :
    l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (v i))]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩
  ext i
  exact abs_eq_zero.mp (h i (Finset.mem_univ i))

/-- The $\ell^1$ norm is strictly positive if and only if the vector is nonzero. -/
theorem l1Norm_pos_iff {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} :
    0 < l1Norm v ↔ v ≠ 0 := by
  constructor
  · intro hpos h0
    rw [h0, l1Norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact lt_of_le_of_ne (l1Norm_nonneg v) fun h0 ↦ hne (l1Norm_eq_zero_iff.mp h0.symm)

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Difference triangle inequality for `l1Norm`. -/
theorem l1Norm_sub_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    l1Norm (u - v) ≤ l1Norm u + l1Norm v := by
  simpa [sub_eq_add_neg] using l1Norm_add_le u (-v)

/-- Absolute homogeneity of `l1Norm` under scalar multiplication. -/
theorem l1Norm_smul {k : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    l1Norm (c • v) = |c| * l1Norm v := by
  rw [l1Norm_def, l1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [abs_mul]

/-- The $\ell^1$ norm on `EuclideanSpace ℝ (Fin k)` is continuous. -/
theorem continuous_l1Norm {k : ℕ} : Continuous (l1Norm : EuclideanSpace ℝ (Fin k) → ℝ) := by
  unfold l1Norm
  fun_prop

/-- The Euclidean $\ell^2$ norm is bounded above by the $\ell^1$ norm: `‖v‖ ≤ l1Norm v`. -/
theorem norm_le_l1Norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : ‖v‖ ≤ l1Norm v := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨l1Norm_nonneg v, ?_⟩
  rw [l1Norm_def, sq]
  calc ∑ i : Fin k, ‖v i‖ ^ 2
      = ∑ i : Fin k, |v i| * |v i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq]
    _ ≤ ∑ i : Fin k, |v i| * (∑ j : Fin k, |v j|) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg (v i))
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) hi
    _ = (∑ i : Fin k, |v i|) * (∑ j : Fin k, |v j|) := by
        rw [← Finset.sum_mul]

/-- Coordinatewise signum vector on `EuclideanSpace ℝ (Fin k)` using `ODE.scalarSgn`. -/
noncomputable def vecSgn {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ ODE.scalarSgn (v i))

/-- Definitional expansion of `vecSgn`. -/
theorem vecSgn_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecSgn v = WithLp.toLp 2 (fun i ↦ ODE.scalarSgn (v i)) := rfl

@[simp, grind =]
theorem vecSgn_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    vecSgn v i = ODE.scalarSgn (v i) := rfl

@[simp, grind =]
theorem vecSgn_zero {k : ℕ} : vecSgn (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  ext i
  simp [vecSgn]

@[simp, grind =]
theorem vecSgn_neg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : vecSgn (-v) = -vecSgn v := by
  ext i
  simp [vecSgn]

/-- `vecSgn v` is a canonical selection of the Filippov set-valued signum
`ODE.euclideanSetValuedSgn v`. -/
theorem vecSgn_mem_euclideanSetValuedSgn {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    vecSgn v ∈ ODE.euclideanSetValuedSgn v := fun i ↦
  ODE.scalarSgn_mem_setValuedSgn (v i)

/-- Every coordinate of `vecSgn v` has absolute value at most `1`. -/
theorem abs_vecSgn_apply_le_one {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |vecSgn v i| ≤ 1 :=
  ODE.abs_scalarSgn_le_one (v i)

/-- The Euclidean norm of `vecSgn v` on `EuclideanSpace ℝ (Fin k)` is at most `√k`. -/
theorem norm_vecSgn_le_sqrt {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖vecSgn v‖ ≤ Real.sqrt k := by
  simpa using ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn
    (vecSgn_mem_euclideanSetValuedSgn v)

/-- Exact inner product identity `⟪v, vecSgn v⟫ = l1Norm v`. -/
@[simp, grind =]
theorem inner_vecSgn_self {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ v (vecSgn v) = l1Norm v :=
  ODE.inner_of_mem_euclideanSetValuedSgn (vecSgn_mem_euclideanSetValuedSgn v)

/-- Exact negative signum pairing `⟪v, vecSgn (-v)⟫ = -l1Norm v`. -/
@[grind =]
theorem inner_vecSgn_neg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ v (vecSgn (-v)) = -l1Norm v := by
  rw [vecSgn_neg, inner_neg_right, inner_vecSgn_self]

/-- Cauchy–Schwarz bound between the $\ell^1$ and $\ell^2$ norms:
`l1Norm v ≤ √k * ‖v‖`. -/
theorem l1Norm_le_sqrt_mul_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    l1Norm v ≤ Real.sqrt k * ‖v‖ := by
  calc l1Norm v
      = inner ℝ v (vecSgn v) := (inner_vecSgn_self v).symm
    _ ≤ ‖v‖ * ‖vecSgn v‖ := real_inner_le_norm v (vecSgn v)
    _ ≤ ‖v‖ * Real.sqrt k :=
        mul_le_mul_of_nonneg_left (norm_vecSgn_le_sqrt v) (norm_nonneg v)
    _ = Real.sqrt k * ‖v‖ := mul_comm _ _

/-- Any vector `ξ` with coordinates in `[-1, 1]` pairs with `v` by at most `l1Norm v` in absolute
value. -/
theorem abs_inner_le_l1Norm_of_abs_le_one {k : ℕ} {v ξ : EuclideanSpace ℝ (Fin k)}
    (hξ : ∀ i, |ξ i| ≤ 1) :
    |inner ℝ v ξ| ≤ l1Norm v := by
  rw [PiLp.inner_apply, l1Norm_def]
  calc |∑ i : Fin k, inner ℝ (v i) (ξ i)|
      ≤ ∑ i : Fin k, |inner ℝ (v i) (ξ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, |v i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmul : |inner ℝ (v i) (ξ i)| = |v i| * |ξ i| := by
          simp [RCLike.inner_apply, abs_mul, mul_comm]
        rw [hmul]
        exact mul_le_of_le_one_right (abs_nonneg (v i)) (hξ i)

/-- Scalar sign perturbation inequality: for all real `a, b`,
`a * (ODE.scalarSgn (-b) - ODE.scalarSgn (-a)) ≤ 2 * |b - a|`. -/
theorem mul_scalarSgn_neg_sub_le_two_abs (a b : ℝ) :
    a * (ODE.scalarSgn (-b) - ODE.scalarSgn (-a)) ≤ 2 * |b - a| := by
  have h1 : a * (ODE.scalarSgn (-b) - ODE.scalarSgn (-a)) = |a| - a * ODE.scalarSgn b := by
    rw [ODE.scalarSgn_neg, ODE.scalarSgn_neg]
    have ha := ODE.mul_scalarSgn_eq_abs a
    linarith
  rw [h1]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg ha, ODE.scalarSgn_of_neg hb]
    have := abs_nonneg (b - a)
    linarith
  · rw [abs_of_neg ha, ODE.scalarSgn_zero, zero_sub, abs_neg, abs_of_neg ha]
    linarith
  · rw [abs_of_neg ha, ODE.scalarSgn_of_pos hb, abs_of_pos (sub_pos.mpr (ha.trans hb))]
    linarith
  · simp [abs_nonneg b]
  · simp
  · simp [abs_nonneg b]
  · rw [abs_of_pos ha, ODE.scalarSgn_of_neg hb, abs_of_neg (sub_neg.mpr (hb.trans ha))]
    linarith
  · rw [abs_of_pos ha, ODE.scalarSgn_zero, zero_sub, abs_neg, abs_of_pos ha]
    linarith
  · rw [abs_of_pos ha, ODE.scalarSgn_of_pos hb]
    have := abs_nonneg (b - a)
    linarith

/-- Vector sign perturbation inequality: for all `u, y : EuclideanSpace ℝ (Fin k)`,
`⟪u, vecSgn (-y) - vecSgn (-u)⟫ ≤ 2 * l1Norm (y - u)`. -/
theorem inner_vecSgn_neg_sub_le_two_l1Norm {k : ℕ} (u y : EuclideanSpace ℝ (Fin k)) :
    inner ℝ u (vecSgn (-y) - vecSgn (-u)) ≤ 2 * l1Norm (y - u) := by
  rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := mul_scalarSgn_neg_sub_le_two_abs (u i) (y i)
  simpa [RCLike.inner_apply, mul_comm] using h

/-! ### 2. Worker Direction Dictionaries $A^{(w)} \in \mathbb{R}^{d \times m}$ -/

/-- Family of direction dictionaries
$A^{(w)} = [a_1^{(w)} \dots a_m^{(w)}] \in \mathbb{R}^{d \times m}$ across $N$ workers. -/
abbrev WorkerDictionary (d N m : ℕ) :=
  Fin N → Fin m → EuclideanSpace ℝ (Fin d)

/-- Transpose dictionary action $(A^{(w)})^\top x \in \mathbb{R}^m$ with coordinates
`⟪a_j^{(w)}, x⟫`. -/
noncomputable def dictTranspose {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ inner ℝ (A w j) x)

/-- Definitional expansion of `dictTranspose`. -/
theorem dictTranspose_def {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    dictTranspose A w x = WithLp.toLp 2 (fun j ↦ inner ℝ (A w j) x) := rfl

/-- Coordinate projection formula for `dictTranspose`. -/
@[simp, grind =]
theorem dictTranspose_apply {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    dictTranspose A w x j = inner ℝ (A w j) x := rfl

/-- `dictTranspose` vanishes at `0`. -/
@[simp, grind =]
theorem dictTranspose_zero {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N) :
    dictTranspose A w 0 = 0 := by
  ext j
  simp [dictTranspose]

/-- Additivity of `dictTranspose`. -/
theorem dictTranspose_add {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dictTranspose A w (x + y) = dictTranspose A w x + dictTranspose A w y := by
  ext j
  simp [dictTranspose, inner_add_right]

/-- Subtraction compatibility of `dictTranspose`. -/
theorem dictTranspose_sub {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dictTranspose A w (x - y) = dictTranspose A w x - dictTranspose A w y := by
  ext j
  simp [dictTranspose, inner_sub_right]

/-- Scalar homogeneity of `dictTranspose`. -/
theorem dictTranspose_smul {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dictTranspose A w (c • x) = c • dictTranspose A w x := by
  ext j
  simp [dictTranspose, inner_smul_right]

/-- Negation compatibility of `dictTranspose`. -/
theorem dictTranspose_neg {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    dictTranspose A w (-x) = -dictTranspose A w x := by
  ext j
  simp [dictTranspose]

/-- Continuous linear map packaging `dictTranspose A w`. -/
noncomputable def dictTransposeCLM {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := dictTranspose A w
      map_add' := dictTranspose_add A w
      map_smul' := dictTranspose_smul A w }

@[simp, grind =]
theorem dictTransposeCLM_apply {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    dictTransposeCLM A w x = dictTranspose A w x := rfl

/-- Continuity of `dictTranspose A w`. -/
theorem continuous_dictTranspose {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N) :
    Continuous (dictTranspose A w) :=
  (dictTransposeCLM A w).continuous

/-- Forward dictionary action $A^{(w)} y = \sum_{j=1}^m y_j a_j^{(w)} \in \mathbb{R}^d$. -/
def dictApply {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin m, y j • A w j

/-- Definitional expansion of `dictApply`. -/
theorem dictApply_def {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (y : EuclideanSpace ℝ (Fin m)) :
    dictApply A w y = ∑ j : Fin m, y j • A w j := rfl

/-- `dictApply` vanishes at `0`. -/
@[simp, grind =]
theorem dictApply_zero {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N) :
    dictApply A w 0 = 0 := by
  simp [dictApply]

/-- Additivity of `dictApply`. -/
theorem dictApply_add {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (u v : EuclideanSpace ℝ (Fin m)) :
    dictApply A w (u + v) = dictApply A w u + dictApply A w v := by
  simp [dictApply, add_smul, Finset.sum_add_distrib]

/-- Subtraction compatibility of `dictApply`. -/
theorem dictApply_sub {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (u v : EuclideanSpace ℝ (Fin m)) :
    dictApply A w (u - v) = dictApply A w u - dictApply A w v := by
  simp [dictApply, sub_smul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `dictApply`. -/
theorem dictApply_smul {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    dictApply A w (c • y) = c • dictApply A w y := by
  rw [dictApply_def, dictApply_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_smul]

/-- Negation compatibility of `dictApply`. -/
theorem dictApply_neg {d N m : ℕ} (A : WorkerDictionary d N m) (w : Fin N)
    (y : EuclideanSpace ℝ (Fin m)) :
    dictApply A w (-y) = -dictApply A w y := by
  simpa using dictApply_smul A w (-1) y

/-- Adjoint identity `⟪A^{(w)} y, x⟫ = ⟪y, (A^{(w)})^\top x⟫`. -/
theorem inner_dictApply_eq_inner_dictTranspose {d N m : ℕ} (A : WorkerDictionary d N m)
    (w : Fin N) (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (dictApply A w y) x = inner ℝ y (dictTranspose A w x) := by
  rw [dictApply_def, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]
  simp [RCLike.inner_apply, mul_comm]

/-- Symmetric adjoint identity `⟪x, A^{(w)} y⟫ = ⟪(A^{(w)})^\top x, y⟫`. -/
theorem inner_eq_inner_dictTranspose_of_dictApply {d N m : ℕ} (A : WorkerDictionary d N m)
    (w : Fin N) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x (dictApply A w y) = inner ℝ (dictTranspose A w x) y := by
  rw [real_inner_comm, inner_dictApply_eq_inner_dictTranspose, real_inner_comm]

/-- Uniform dictionary bound constant $\bar{A} > 0$ bounding all column norms `‖a_j^{(w)}‖ ≤ A_bar`
and transpose operator norms `‖(A^{(w)})^\top x‖ ≤ A_bar * ‖x‖`. -/
def IsDictionaryBound {d N m : ℕ} (A : WorkerDictionary d N m) (A_bar : ℝ) : Prop :=
  0 < A_bar ∧ (∀ w j, ‖A w j‖ ≤ A_bar) ∧ (∀ w x, ‖dictTranspose A w x‖ ≤ A_bar * ‖x‖)

/-- Definitional expansion of `IsDictionaryBound`. -/
theorem isDictionaryBound_def {d N m : ℕ} (A : WorkerDictionary d N m) (A_bar : ℝ) :
    IsDictionaryBound A A_bar =
      (0 < A_bar ∧ (∀ w j, ‖A w j‖ ≤ A_bar) ∧
        (∀ w x, ‖dictTranspose A w x‖ ≤ A_bar * ‖x‖)) := rfl

@[simp, grind =]
theorem isDictionaryBound_iff {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ} :
    IsDictionaryBound A A_bar ↔
      0 < A_bar ∧ (∀ w j, ‖A w j‖ ≤ A_bar) ∧
        (∀ w x, ‖dictTranspose A w x‖ ≤ A_bar * ‖x‖) := Iff.rfl

/-- Positivity of the dictionary bound constant. -/
theorem IsDictionaryBound.pos {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar) : 0 < A_bar := hA.1

/-- Columnwise norm bound `‖A w j‖ ≤ A_bar`. -/
theorem IsDictionaryBound.norm_col_le {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar) (w : Fin N) (j : Fin m) :
    ‖A w j‖ ≤ A_bar := hA.2.1 w j

/-- Transpose norm bound `‖dictTranspose A w x‖ ≤ A_bar * ‖x‖`. -/
theorem IsDictionaryBound.norm_dictTranspose_le {d N m : ℕ} {A : WorkerDictionary d N m}
    {A_bar : ℝ} (hA : IsDictionaryBound A A_bar) (w : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ‖dictTranspose A w x‖ ≤ A_bar * ‖x‖ := hA.2.2 w x

/-- Under `IsDictionaryBound A A_bar`, `‖A^{(w)} (vecSgn v)‖ ≤ m * A_bar`. -/
theorem norm_dictApply_vecSgn_le {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar) (w : Fin N) (v : EuclideanSpace ℝ (Fin m)) :
    ‖dictApply A w (vecSgn v)‖ ≤ (m : ℝ) * A_bar := by
  rw [dictApply_def]
  calc ‖∑ j : Fin m, vecSgn v j • A w j‖
      ≤ ∑ j : Fin m, ‖vecSgn v j • A w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, A_bar := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |vecSgn v j| * ‖A w j‖
            ≤ 1 * A_bar := mul_le_mul (abs_vecSgn_apply_le_one v j) (hA.norm_col_le w j)
              (norm_nonneg _) zero_le_one
          _ = A_bar := one_mul A_bar
    _ = (m : ℝ) * A_bar := by simp

/-- Canonical positive dictionary bound `1 + ∑ w, ∑ j, ‖A w j‖` for any `WorkerDictionary`. -/
noncomputable def canonicalDictBound {d N m : ℕ} (A : WorkerDictionary d N m) : ℝ :=
  1 + ∑ w : Fin N, ∑ j : Fin m, ‖A w j‖

/-- Every `WorkerDictionary` satisfies `IsDictionaryBound` with `canonicalDictBound A`. -/
theorem isDictionaryBound_canonicalDictBound {d N m : ℕ} (A : WorkerDictionary d N m) :
    IsDictionaryBound A (canonicalDictBound A) := by
  have hsum_nonneg : 0 ≤ ∑ w : Fin N, ∑ j : Fin m, ‖A w j‖ :=
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (A w j)
  have hrow_le : ∀ w : Fin N, ∑ j : Fin m, ‖A w j‖ ≤ canonicalDictBound A := fun w ↦ by
    have h1 : ∑ j : Fin m, ‖A w j‖ ≤ ∑ w' : Fin N, ∑ j : Fin m, ‖A w' j‖ :=
      Finset.single_le_sum (fun w' _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (A w' j))
        (Finset.mem_univ w)
    rw [canonicalDictBound]
    linarith
  refine ⟨by rw [canonicalDictBound]; linarith, fun w j ↦ ?_, fun w x ↦ ?_⟩
  · have hj : ‖A w j‖ ≤ ∑ j' : Fin m, ‖A w j'‖ :=
      Finset.single_le_sum (fun j' _ ↦ norm_nonneg (A w j')) (Finset.mem_univ j)
    exact hj.trans (hrow_le w)
  · calc ‖dictTranspose A w x‖
        ≤ l1Norm (dictTranspose A w x) := norm_le_l1Norm _
      _ = ∑ j : Fin m, |inner ℝ (A w j) x| := rfl
      _ ≤ ∑ j : Fin m, ‖A w j‖ * ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm (A w j) x
      _ = (∑ j : Fin m, ‖A w j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ canonicalDictBound A * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hrow_le w) (norm_nonneg x)

/-! ### 3. Smooth Coercive Objective Function and Finite-Difference Bias -/

/-- Set of stationary points $\mathcal{X}^\star = \{x \in \mathbb{R}^d : \nabla f(x) = 0\}$. -/
def stationarySet {d : ℕ}
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | gradf x = 0}

/-- Definitional expansion of `stationarySet`. -/
theorem stationarySet_def {d : ℕ}
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stationarySet gradf = {x | gradf x = 0} := rfl

@[simp, grind =]
theorem mem_stationarySet_iff {d : ℕ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stationarySet gradf ↔ gradf x = 0 := Iff.rfl

/-- Standing objective function assumption: $f : \mathbb{R}^d \to \mathbb{R}$ is $C^2$, coercive,
and $L$-smooth with gradient `gradf` and smoothness constant $L > 0$. -/
structure IsSmoothCoerciveObjective {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ) : Prop where
  /-- Positivity of the smoothness constant $L > 0$. -/
  L_pos : 0 < L
  /-- Twice continuous differentiability of $f$. -/
  contDiff_two : ContDiff ℝ 2 f
  /-- Exact gradient relation $\nabla f = \mathrm{gradf}$ everywhere. -/
  hasGradientAt : ∀ x, HasGradientAt f (gradf x) x
  /-- Coercivity $\lim_{\|x\| \to \infty} f(x) = +\infty$. -/
  coercive : Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) atTop
  /-- Global $L$-Lipschitz continuity of $\nabla f$. -/
  lipschitz_grad : ∀ x y, ‖gradf x - gradf y‖ ≤ L * ‖x - y‖

namespace IsSmoothCoerciveObjective

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}

/-- Continuity of $f$ under `IsSmoothCoerciveObjective`. -/
theorem continuous_f (hf : IsSmoothCoerciveObjective f gradf L) : Continuous f :=
  hf.contDiff_two.continuous

/-- `gradf` is `LipschitzWith (Real.toNNReal L)`. -/
theorem lipschitzWith_gradf (hf : IsSmoothCoerciveObjective f gradf L) :
    LipschitzWith (Real.toNNReal L) gradf := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hf.L_pos.le, dist_eq_norm, dist_eq_norm]
  exact hf.lipschitz_grad x y

/-- Continuity of `gradf` under `IsSmoothCoerciveObjective`. -/
theorem continuous_gradf (hf : IsSmoothCoerciveObjective f gradf L) : Continuous gradf :=
  hf.lipschitzWith_gradf.continuous

/-- The stationary point set `stationarySet gradf` is closed. -/
theorem isClosed_stationarySet (hf : IsSmoothCoerciveObjective f gradf L) :
    IsClosed (stationarySet gradf) :=
  isClosed_eq hf.continuous_gradf continuous_const

/-- Directional derivative of `t ↦ f (x + t • v)` along a line segment. -/
theorem hasDerivAt_line (hf : IsSmoothCoerciveObjective f gradf L)
    (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (inner ℝ (gradf (x + t • v)) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add x
  have hfg : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (gradf (x + t • v))) (x + t • v) :=
    (hf.hasGradientAt (x + t • v)).hasFDerivAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using!
    hfg.comp_hasDerivAt t hline

/-- Standard $L$-smoothness quadratic upper bound:
`f y ≤ f x + ⟪gradf x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem apply_le_quadratic (hf : IsSmoothCoerciveObjective f gradf L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + inner ℝ (gradf x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let v := y - x
  let φ : ℝ → ℝ := fun t ↦
    f x + t * inner ℝ (gradf x) v + (L / 2) * ‖v‖ ^ 2 * t ^ 2 - f (x + t • v)
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (inner ℝ (gradf x) v + L * ‖v‖ ^ 2 * t - inner ℝ (gradf (x + t • v)) v) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * inner ℝ (gradf x) v)
        (inner ℝ (gradf x) v) t := by
      simpa using ((hasDerivAt_id t).mul_const (inner ℝ (gradf x) v)).const_add (f x)
    have h2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖v‖ ^ 2 * s ^ 2) (L * ‖v‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * t ^ (2 - 1) * 1) t :=
        HasDerivAt.fun_pow (hasDerivAt_id t) 2
      convert hp.const_mul ((L / 2) * ‖v‖ ^ 2) using 1
      ring
    exact (h1.add h2).sub (hf.hasDerivAt_line x v t)
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hinner :
        inner ℝ (gradf (x + t • v)) v - inner ℝ (gradf x) v ≤ L * ‖v‖ ^ 2 * t := by
      calc inner ℝ (gradf (x + t • v)) v - inner ℝ (gradf x) v
          = inner ℝ (gradf (x + t • v) - gradf x) v := (inner_sub_left _ _ _).symm
        _ ≤ ‖gradf (x + t • v) - gradf x‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖(x + t • v) - x‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hf.lipschitz_grad _ _) (norm_nonneg v)
        _ = L * ‖v‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
            ring
    linarith
  have h01 : φ 0 ≤ φ 1 :=
    hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = f x + inner ℝ (gradf x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 - f y := by
    simp [φ, v]
  linarith

/-- Every sublevel set `{x | f x ≤ c}` of a smooth coercive objective is compact. -/
theorem isCompact_sublevel (hf : IsSmoothCoerciveObjective f gradf L) (c : ℝ) :
    IsCompact {x | f x ≤ c} := by
  have hc : f ⁻¹' Set.Ici (c + 1) ∈ cocompact (EuclideanSpace ℝ (Fin d)) :=
    hf.coercive (Ici_mem_atTop (c + 1))
  obtain ⟨K, hK_compact, hK_sub⟩ := mem_cocompact.mp hc
  refine hK_compact.of_isClosed_subset (isClosed_le hf.continuous_f continuous_const) fun x hx ↦ ?_
  by_contra hxK
  have hge : c + 1 ≤ f x := hK_sub hxK
  have hle : f x ≤ c := Set.mem_ofPred_eq.mp hx
  linarith

/-- Every smooth coercive objective attains a global minimum on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isGlobalMin (hf : IsSmoothCoerciveObjective f gradf L) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∀ x, f x₀ ≤ f x := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | f x ≤ f 0}
  have hS_compact : IsCompact S := hf.isCompact_sublevel (f 0)
  have hS_ne : S.Nonempty := ⟨0, show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
    hS_compact.exists_isMinOn hS_ne hf.continuous_f.continuousOn
  have hx₀_le0 : f x₀ ≤ f 0 := Set.mem_ofPred_eq.mp hx₀S
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : f x ≤ f 0
  · exact hx₀_min hx
  · exact hx₀_le0.trans (le_of_not_ge hx)

/-- The range of a smooth coercive objective is bounded below. -/
theorem bddBelow_range (hf : IsSmoothCoerciveObjective f gradf L) :
    BddBelow (Set.range f) := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_isGlobalMin
  exact ⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ x⟩

/-- Global lower bound `sInf (Set.range f) ≤ f x` for a smooth coercive objective. -/
theorem sInf_range_le (hf : IsSmoothCoerciveObjective f gradf L)
    (x : EuclideanSpace ℝ (Fin d)) :
    sInf (Set.range f) ≤ f x :=
  csInf_le hf.bddBelow_range (Set.mem_range_self x)

/-- At any global minimizer `x₀` of `f`, the gradient `gradf x₀` vanishes. -/
theorem gradf_eq_zero_of_isGlobalMin (hf : IsSmoothCoerciveObjective f gradf L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ x, f x₀ ≤ f x) :
    gradf x₀ = 0 := by
  have hlocal : IsLocalMin (fun t : ℝ ↦ f (x₀ + t • gradf x₀)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (x₀ + t • gradf x₀)
  have hderiv0 : inner ℝ (gradf x₀) (gradf x₀) = 0 := by
    have hd := hf.hasDerivAt_line x₀ (gradf x₀) 0
    simpa using IsLocalMin.hasDerivAt_eq_zero hlocal hd
  exact inner_self_eq_zero.mp hderiv0

/-- The stationary point set `stationarySet gradf` of a smooth coercive objective is nonempty. -/
theorem stationarySet_nonempty (hf : IsSmoothCoerciveObjective f gradf L) :
    (stationarySet gradf).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_isGlobalMin
  exact ⟨x₀, hf.gradf_eq_zero_of_isGlobalMin hx₀⟩

end IsSmoothCoerciveObjective

/-- Central finite-difference directional derivative bias
`[f(x + λ a) - f(x - λ a)] / (2 λ) - ⟪a, ∇f(x)⟫`. -/
noncomputable def centralDiffBias {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) : ℝ :=
  (f (x + lam • a) - f (x - lam • a)) / (2 * lam) - inner ℝ a (gradf x)

/-- Definitional expansion of `centralDiffBias`. -/
theorem centralDiffBias_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    centralDiffBias f gradf x a lam =
      (f (x + lam • a) - f (x - lam • a)) / (2 * lam) - inner ℝ a (gradf x) := rfl

/-- Sharp central finite-difference bias bound: under $L$-smoothness, for `0 < lam`,
`|centralDiffBias f gradf x a lam| ≤ (L / 2) * lam * ‖a‖ ^ 2`. -/
theorem IsSmoothCoerciveObjective.abs_centralDiffBias_le_half {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    (x a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    |centralDiffBias f gradf x a lam| ≤ (L / 2) * lam * ‖a‖ ^ 2 := by
  let h : ℝ → ℝ := fun t ↦
    f (x + t • a) - f (x - t • a) - t * (2 * inner ℝ a (gradf x))
  have h_deriv : ∀ t : ℝ, HasDerivAt h
      (inner ℝ (gradf (x + t • a)) a + inner ℝ (gradf (x - t • a)) a -
        2 * inner ℝ a (gradf x)) t := by
    intro t
    have hplus : HasDerivAt (fun s : ℝ ↦ f (x + s • a)) (inner ℝ (gradf (x + t • a)) a) t :=
      hf.hasDerivAt_line x a t
    have hminus : HasDerivAt (fun s : ℝ ↦ f (x - s • a)) (-inner ℝ (gradf (x - t • a)) a) t := by
      have heq : (fun s : ℝ ↦ f (x - s • a)) = (fun s : ℝ ↦ f (x + s • (-a))) := by
        ext s; simp [sub_eq_add_neg]
      rw [heq]
      convert hf.hasDerivAt_line x (-a) t using 1
      simp [sub_eq_add_neg]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * (2 * inner ℝ a (gradf x)))
        (2 * inner ℝ a (gradf x)) t := by
      simpa using (hasDerivAt_id t).mul_const (2 * inner ℝ a (gradf x))
    convert (hplus.sub hminus).sub hlin using 1
    ring
  have h_deriv_abs : ∀ t ≥ 0,
      |inner ℝ (gradf (x + t • a)) a + inner ℝ (gradf (x - t • a)) a -
        2 * inner ℝ a (gradf x)| ≤ 2 * L * ‖a‖ ^ 2 * t := by
    intro t ht
    have hrew :
        inner ℝ (gradf (x + t • a)) a + inner ℝ (gradf (x - t • a)) a -
          2 * inner ℝ a (gradf x) =
        inner ℝ (gradf (x + t • a) - gradf x) a +
          inner ℝ (gradf (x - t • a) - gradf x) a := by
      rw [inner_sub_left, inner_sub_left, real_inner_comm a (gradf x)]
      ring
    rw [hrew]
    calc |inner ℝ (gradf (x + t • a) - gradf x) a +
            inner ℝ (gradf (x - t • a) - gradf x) a|
        ≤ |inner ℝ (gradf (x + t • a) - gradf x) a| +
            |inner ℝ (gradf (x - t • a) - gradf x) a| := abs_add_le _ _
      _ ≤ ‖gradf (x + t • a) - gradf x‖ * ‖a‖ +
            ‖gradf (x - t • a) - gradf x‖ * ‖a‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (L * ‖(x + t • a) - x‖) * ‖a‖ + (L * ‖(x - t • a) - x‖) * ‖a‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hf.lipschitz_grad _ _) (norm_nonneg a))
            (mul_le_mul_of_nonneg_right (hf.lipschitz_grad _ _) (norm_nonneg a))
      _ = 2 * L * ‖a‖ ^ 2 * t := by
          rw [add_sub_cancel_left, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg ht]
          ring
  have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ L * ‖a‖ ^ 2 * s ^ 2)
      (2 * L * ‖a‖ ^ 2 * t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * t ^ (2 - 1) * 1) t :=
      HasDerivAt.fun_pow (hasDerivAt_id t) 2
    convert hp.const_mul (L * ‖a‖ ^ 2) using 1; ring
  have hmono_bound : ∀ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1), σ * h lam ≤ L * ‖a‖ ^ 2 * lam ^ 2 := by
    intro σ hσ
    let φ : ℝ → ℝ := fun s ↦ L * ‖a‖ ^ 2 * s ^ 2 - σ * h s
    have hmono : MonotoneOn φ (Set.Icc 0 lam) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 lam)
        (fun t _ ↦ ((hquad_deriv t).sub ((h_deriv t).const_mul σ)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hquad_deriv t).sub ((h_deriv t).const_mul σ)).hasDerivWithinAt) fun t ht ↦ ?_
      have habs := abs_le.mp (h_deriv_abs t (interior_subset ht).1)
      rcases hσ with rfl | rfl <;> linarith
    have h0 : φ 0 ≤ φ lam :=
      hmono (Set.left_mem_Icc.mpr hlam.le) (Set.right_mem_Icc.mpr hlam.le) hlam.le
    have hφ0 : φ 0 = 0 := by simp [φ, h]
    linarith
  have hupper : h lam ≤ L * ‖a‖ ^ 2 * lam ^ 2 := by
    simpa using hmono_bound 1 (Or.inl rfl)
  have hlower : -(L * ‖a‖ ^ 2 * lam ^ 2) ≤ h lam := by
    have := hmono_bound (-1) (Or.inr rfl)
    linarith
  have hbias_eq : centralDiffBias f gradf x a lam = h lam / (2 * lam) := by
    rw [centralDiffBias_def, sub_div]
    have h2 : 2 * lam ≠ 0 := by positivity
    dsimp [h]
    field_simp [h2]
  rw [hbias_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * lam), div_le_iff₀ (by positivity)]
  have habs_h : |h lam| ≤ L * ‖a‖ ^ 2 * lam ^ 2 := abs_le.mpr ⟨hlower, hupper⟩
  linarith

/-- Central finite-difference bias bound matching equation:
`|centralDiffBias f gradf x a lam| ≤ L * lam * ‖a‖ ^ 2`. -/
theorem IsSmoothCoerciveObjective.abs_centralDiffBias_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    (x a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    |centralDiffBias f gradf x a lam| ≤ L * lam * ‖a‖ ^ 2 := by
  refine (hf.abs_centralDiffBias_le_half x a hlam).trans ?_
  have hnonneg : 0 ≤ L * lam * ‖a‖ ^ 2 :=
    mul_nonneg (mul_nonneg hf.L_pos.le hlam.le) (sq_nonneg ‖a‖)
  linarith

/-- Concrete non-vacuity witness: the quadratic objective $f(x) = \frac{L}{2} \|x\|^2$ with
gradient $\nabla f(x) = L x$ ($L > 0$) satisfies `IsSmoothCoerciveObjective`. -/
theorem isSmoothCoerciveObjective_quadratic {d : ℕ} {L : ℝ} (hL : 0 < L) :
    IsSmoothCoerciveObjective
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (L / 2) * ‖x‖ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ L • x) L where
  L_pos := hL
  contDiff_two := (contDiff_const (c := L / 2)).smul (contDiff_norm_sq ℝ)
  hasGradientAt x := by
    have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv.const_mul (L / 2) using 1
    ext v
    simp [two_nsmul]
    ring
  coercive := by
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      tendsto_norm_cocompact_atTop
    have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
    exact Tendsto.const_mul_atTop (half_pos hL) hsq
  lipschitz_grad x y := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL]

/-! ### 4. Two-Timescale Step-Size and Perturbation Schedules -/

/-- Two-timescale step-size assumptions:
positive sequences $\alpha_n, \beta_n > 0$ such that $\sum_n \alpha_n = \sum_n \beta_n = \infty$,
$\sum_n (\alpha_n^2 + \beta_n^2) < \infty$, $\alpha_n / \beta_n \to 0$, and
$\sum_n \alpha_n^2 / \beta_n < \infty$. -/
structure IsStepSizeSchedule (α β : ℕ → ℝ) : Prop where
  /-- Positivity of fast-timescale step sizes $\alpha_n > 0$. -/
  α_pos : ∀ n, 0 < α n
  /-- Positivity of slow-timescale step sizes $\beta_n > 0$. -/
  β_pos : ∀ n, 0 < β n
  /-- Divergence $\sum_n \alpha_n = \infty$. -/
  not_summable_α : ¬ Summable α
  /-- Divergence $\sum_n \beta_n = \infty$. -/
  not_summable_β : ¬ Summable β
  /-- Square-summability $\sum_n (\alpha_n^2 + \beta_n^2) < \infty$. -/
  summable_sq_add : Summable (fun n ↦ α n ^ 2 + β n ^ 2)
  /-- Timescale separation $\alpha_n / \beta_n \to 0$. -/
  tendsto_ratio_zero : Tendsto (fun n ↦ α n / β n) atTop (𝓝 0)
  /-- Cross-timescale summability $\sum_n \alpha_n^2 / \beta_n < \infty$. -/
  summable_sq_div : Summable (fun n ↦ α n ^ 2 / β n)

namespace IsStepSizeSchedule

variable {α β : ℕ → ℝ}

/-- Square-summability $\sum_n \alpha_n^2 < \infty$. -/
theorem summable_α_sq (h : IsStepSizeSchedule α β) : Summable (fun n ↦ α n ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ sq_nonneg (α n))
    (fun n ↦ le_add_of_nonneg_right (sq_nonneg (β n))) h.summable_sq_add

/-- Square-summability $\sum_n \beta_n^2 < \infty$. -/
theorem summable_β_sq (h : IsStepSizeSchedule α β) : Summable (fun n ↦ β n ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ sq_nonneg (β n))
    (fun n ↦ le_add_of_nonneg_left (sq_nonneg (α n))) h.summable_sq_add

/-- The fast step-size sequence $\alpha_n$ satisfies `ProbabilityTheory.IsRobbinsMonroStepSize`. -/
theorem isRobbinsMonroStepSize_α (h : IsStepSizeSchedule α β) :
    ProbabilityTheory.IsRobbinsMonroStepSize α :=
  ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr
    ⟨fun n ↦ (h.α_pos n).le, h.not_summable_α, h.summable_α_sq⟩

/-- The slow step-size sequence $\beta_n$ satisfies `ProbabilityTheory.IsRobbinsMonroStepSize`. -/
theorem isRobbinsMonroStepSize_β (h : IsStepSizeSchedule α β) :
    ProbabilityTheory.IsRobbinsMonroStepSize β :=
  ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr
    ⟨fun n ↦ (h.β_pos n).le, h.not_summable_β, h.summable_β_sq⟩

/-- Vanishing $\alpha_n \to 0$. -/
theorem tendsto_α_zero (h : IsStepSizeSchedule α β) : Tendsto α atTop (𝓝 0) :=
  h.isRobbinsMonroStepSize_α.tendsto_zero

/-- Vanishing $\beta_n \to 0$. -/
theorem tendsto_β_zero (h : IsStepSizeSchedule α β) : Tendsto β atTop (𝓝 0) :=
  h.isRobbinsMonroStepSize_β.tendsto_zero

/-- Positive constant rescaling of a two-timescale step-size schedule preserves
`IsStepSizeSchedule`. -/
theorem const_mul (h : IsStepSizeSchedule α β) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsStepSizeSchedule (fun n ↦ c₁ * α n) (fun n ↦ c₂ * β n) where
  α_pos n := mul_pos hc₁ (h.α_pos n)
  β_pos n := mul_pos hc₂ (h.β_pos n)
  not_summable_α := (h.isRobbinsMonroStepSize_α.const_mul hc₁).not_summable
  not_summable_β := (h.isRobbinsMonroStepSize_β.const_mul hc₂).not_summable
  summable_sq_add :=
    ((h.isRobbinsMonroStepSize_α.const_mul hc₁).summable_sq).add
      ((h.isRobbinsMonroStepSize_β.const_mul hc₂).summable_sq)
  tendsto_ratio_zero := by
    have h1 : (fun n ↦ (c₁ * α n) / (c₂ * β n)) = fun n ↦ (c₁ / c₂) * (α n / β n) := by
      ext n; ring
    rw [h1]
    simpa using h.tendsto_ratio_zero.const_mul (c₁ / c₂)
  summable_sq_div := by
    have h1 : (fun n ↦ (c₁ * α n) ^ 2 / (c₂ * β n)) =
        fun n ↦ (c₁ ^ 2 / c₂) * (α n ^ 2 / β n) := by
      ext n; ring
    rw [h1]
    exact h.summable_sq_div.mul_left (c₁ ^ 2 / c₂)

end IsStepSizeSchedule

/-- Two-timescale step-size and perturbation-radius schedule for the zeroth-order setting
(`\label{Step-sizeA}`, lines 606–617). -/
structure IsZerothOrderStepSizeSchedule (α β lam : ℕ → ℝ) : Prop extends
    IsStepSizeSchedule α β where
  /-- Positivity of the finite-difference perturbation radius $\lambda_n > 0$. -/
  lam_pos : ∀ n, 0 < lam n
  /-- Variance-damping summability $\sum_n \beta_n^2 / \lambda_n^2 < \infty$. -/
  summable_β_sq_div_lam_sq : Summable (fun n ↦ β n ^ 2 / lam n ^ 2)
  /-- Bias-damping summability $\sum_n \beta_n \lambda_n < \infty$. -/
  summable_β_mul_lam : Summable (fun n ↦ β n * lam n)

/-- Helper identity for powers of `polyStepSize 1 1 p n = 1 / (n + 1) ^ p`. -/
private theorem polyStepSize_one_eq_rpow (p : ℝ) (n : ℕ) :
    ProbabilityTheory.polyStepSize 1 1 p n = ((n : ℝ) + 1) ^ (-p) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [ProbabilityTheory.polyStepSize_apply, one_div, ← Real.rpow_neg hpos.le]

/-- Verification of Remark 2.1 (lines 619–628): the polynomial schedules
$\alpha_n = 1 / (n + 1)^a$, $\beta_n = 1 / (n + 1)^b$, $\lambda_n = 1 / (n + 1)^p$ satisfy
`IsZerothOrderStepSizeSchedule` whenever $1/2 < b < a \le 1$, $1 < b + p$, $1/2 < b - p$, and
$1 < 2a - b$. -/
theorem isZerothOrderStepSizeSchedule_poly {a b p : ℝ}
    (hb : 1 / 2 < b) (hba : b < a) (ha : a ≤ 1)
    (hbp_add : 1 < b + p) (hbp_sub : 1 / 2 < b - p) (h2ab : 1 < 2 * a - b) :
    IsZerothOrderStepSizeSchedule
      (ProbabilityTheory.polyStepSize 1 1 a)
      (ProbabilityTheory.polyStepSize 1 1 b)
      (ProbabilityTheory.polyStepSize 1 1 p) := by
  have hrm_α : ProbabilityTheory.IsRobbinsMonroStepSize (ProbabilityTheory.polyStepSize 1 1 a) :=
    (ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos).mpr
      ⟨hb.trans hba, ha⟩
  have hrm_β : ProbabilityTheory.IsRobbinsMonroStepSize (ProbabilityTheory.polyStepSize 1 1 b) :=
    (ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos).mpr
      ⟨hb, hba.le.trans ha⟩
  refine
    { α_pos := ProbabilityTheory.polyStepSize_pos one_pos one_pos
      β_pos := ProbabilityTheory.polyStepSize_pos one_pos one_pos
      not_summable_α := hrm_α.not_summable
      not_summable_β := hrm_β.not_summable
      summable_sq_add := hrm_α.summable_sq.add hrm_β.summable_sq
      tendsto_ratio_zero := ?_
      summable_sq_div := ?_
      lam_pos := ProbabilityTheory.polyStepSize_pos one_pos one_pos
      summable_β_sq_div_lam_sq := ?_
      summable_β_mul_lam := ?_ }
  · have hrew : (fun n ↦ ProbabilityTheory.polyStepSize 1 1 a n /
        ProbabilityTheory.polyStepSize 1 1 b n) =
        fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(a - b)) := by
      ext n
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      rw [polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow, ← Real.rpow_sub hpos]
      ring_nf
    rw [hrew]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < a - b)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  · have hrew : (fun n ↦ ProbabilityTheory.polyStepSize 1 1 a n ^ 2 /
        ProbabilityTheory.polyStepSize 1 1 b n) =
        ProbabilityTheory.polyStepSize 1 1 (2 * a - b) := by
      ext n
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      rw [polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow,
        ← Real.rpow_two, ← Real.rpow_mul hpos.le, ← Real.rpow_sub hpos]
      ring_nf
    rw [hrew, ProbabilityTheory.summable_polyStepSize_iff one_pos one_pos]
    exact h2ab
  · have hrew : (fun n ↦ ProbabilityTheory.polyStepSize 1 1 b n ^ 2 /
        ProbabilityTheory.polyStepSize 1 1 p n ^ 2) =
        ProbabilityTheory.polyStepSize 1 1 (2 * (b - p)) := by
      ext n
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      rw [polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow,
        ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le,
        ← Real.rpow_sub hpos]
      ring_nf
    rw [hrew, ProbabilityTheory.summable_polyStepSize_iff one_pos one_pos]
    linarith
  · have hrew : (fun n ↦ ProbabilityTheory.polyStepSize 1 1 b n *
        ProbabilityTheory.polyStepSize 1 1 p n) =
        ProbabilityTheory.polyStepSize 1 1 (b + p) := by
      ext n
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      rw [polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow, polyStepSize_one_eq_rpow,
        ← Real.rpow_add hpos]
      ring_nf
    rw [hrew, ProbabilityTheory.summable_polyStepSize_iff one_pos one_pos]
    exact hbp_add

/-- Concrete numerical witness from Remark 2.1 (line 626):
$a = 0.91$, $b = 0.8$, $p = 0.25$ satisfies `IsZerothOrderStepSizeSchedule`. -/
theorem isZerothOrderStepSizeSchedule_remark_example :
    IsZerothOrderStepSizeSchedule
      (ProbabilityTheory.polyStepSize 1 1 (91 / 100))
      (ProbabilityTheory.polyStepSize 1 1 (4 / 5))
      (ProbabilityTheory.polyStepSize 1 1 (1 / 4)) :=
  isZerothOrderStepSizeSchedule_poly (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### 5. Directional Robustness Condition and Benchmark Designs -/

/-- Directional robustness condition (`\label{fawzi-condn}`, lines 652–661): for every worker
subset $S \subseteq [N]$ with $|S| \le |\mathcal{A}|$ and every nonzero $x \in \mathbb{R}^d$,
$\sum_{w \in S} \|(A^{(w)})^\top x\|_1 < \sum_{w \in S^c} \|(A^{(w)})^\top x\|_1$. -/
def SatisfiesDirectionalRobustness {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ A_adv.card →
    ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∑ w ∈ S, l1Norm (dictTranspose A w x) < ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x)

/-- Definitional expansion of `SatisfiesDirectionalRobustness`. -/
theorem satisfiesDirectionalRobustness_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) :
    SatisfiesDirectionalRobustness A A_adv =
      (∀ S : Finset (Fin N), S.card ≤ A_adv.card →
        ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
          ∑ w ∈ S, l1Norm (dictTranspose A w x) < ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x)) :=
  rfl

/-- Quantitative $\ell^1$ directional margin $\eta > 0$: for all $S \subseteq [N]$ with
$|S| \le |\mathcal{A}|$ and all $x \in \mathbb{R}^d$,
$\eta \|x\|_1 \le \sum_{w \in S^c} \|(A^{(w)})^\top x\|_1 - \sum_{w \in S} \|(A^{(w)})^\top x\|_1$.
-/
def HasDirectionalMargin {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (η : ℝ) : Prop :=
  0 < η ∧ ∀ S : Finset (Fin N), S.card ≤ A_adv.card →
    ∀ x : EuclideanSpace ℝ (Fin d),
      η * l1Norm x ≤
        ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x) - ∑ w ∈ S, l1Norm (dictTranspose A w x)

/-- Definitional expansion of `HasDirectionalMargin`. -/
theorem hasDirectionalMargin_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (η : ℝ) :
    HasDirectionalMargin A A_adv η =
      (0 < η ∧ ∀ S : Finset (Fin N), S.card ≤ A_adv.card →
        ∀ x : EuclideanSpace ℝ (Fin d),
          η * l1Norm x ≤
            ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x) -
              ∑ w ∈ S, l1Norm (dictTranspose A w x)) := rfl

/-- Any positive directional margin `HasDirectionalMargin A A_adv η` implies
`SatisfiesDirectionalRobustness A A_adv`. -/
theorem HasDirectionalMargin.satisfiesDirectionalRobustness {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)} {η : ℝ}
    (hη : HasDirectionalMargin A A_adv η) :
    SatisfiesDirectionalRobustness A A_adv := by
  intro S hS x hx
  have hpos : 0 < η * l1Norm x := mul_pos hη.1 (l1Norm_pos_iff.mpr hx)
  have hle := hη.2 S hS x
  linarith

/-- Under `SatisfiesDirectionalRobustness A A_adv`, the stacked dictionary matrix $A$ has full
column rank: `(∀ w, (A^{(w)})^\top x = 0) ↔ x = 0`. -/
theorem SatisfiesDirectionalRobustness.dictTranspose_eq_zero_iff {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hA : SatisfiesDirectionalRobustness A A_adv) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ w, dictTranspose A w x = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx w ↦ by simp [hx]⟩
  by_contra hx
  have hlt := hA ∅ (Nat.zero_le _) x hx
  simp [h] at hlt

/-- For a fixed subset $S \subseteq [N]$ satisfying the directional robustness inequality on
$\mathbb{R}^d \setminus \{0\}$ (`0 < d`), compactness of the unit sphere yields a uniform positive
margin $\eta_S > 0$. -/
private theorem exists_margin_of_subset {d N m : ℕ} (hd : 0 < d)
    (A : WorkerDictionary d N m) (S : Finset (Fin N))
    (hS : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∑ w ∈ S, l1Norm (dictTranspose A w x) < ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x)) :
    ∃ η > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      η * l1Norm x ≤
        ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x) - ∑ w ∈ S, l1Norm (dictTranspose A w x) := by
  let gap : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x) - ∑ w ∈ S, l1Norm (dictTranspose A w x)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ gap x / l1Norm x
  have hgap_cont : Continuous gap := by
    have hsum_cont : ∀ T : Finset (Fin N),
        Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ w ∈ T, l1Norm (dictTranspose A w x) := fun T ↦ by
      have hterm : ∀ w ∈ T, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          l1Norm (dictTranspose A w x) := fun w _ ↦
        continuous_l1Norm.comp (continuous_dictTranspose A w)
      fun_prop
    exact (hsum_cont Sᶜ).sub (hsum_cont S)
  have hgap_smul : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ c →
      gap (c • x) = c * gap x := by
    intro c x hc
    simp only [gap, dictTranspose_smul, l1Norm_smul, abs_of_nonneg hc, ← Finset.mul_sum, mul_sub]
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hK_compact : IsCompact K := isCompact_sphere 0 1
  have hK_ne : K.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
    simp [K]
  have hq_cont : ContinuousOn q K := by
    refine hgap_cont.continuousOn.div continuous_l1Norm.continuousOn fun x hx ↦ ?_
    have hnorm : ‖x‖ = 1 := by simpa [K] using hx
    have hpos : 0 < l1Norm x := by
      calc (0 : ℝ) < 1 := one_pos
        _ = ‖x‖ := hnorm.symm
        _ ≤ l1Norm x := norm_le_l1Norm x
    exact hpos.ne'
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_compact.exists_isMinOn hK_ne hq_cont
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [K] using hx₀K
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₀_norm
    norm_num at hx₀_norm
  have hq_pos : 0 < q x₀ :=
    div_pos (sub_pos.mpr (hS x₀ hx₀_ne)) (l1Norm_pos_iff.mpr hx₀_ne)
  refine ⟨q x₀, hq_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have huK : u ∈ K := by
      simp [K, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hle : q x₀ ≤ q u := hx₀_min huK
    have hqu : q u = gap x / l1Norm x := by
      dsimp [q, u]
      rw [hgap_smul ‖x‖⁻¹ x (inv_nonneg.mpr hnorm_pos.le), l1Norm_smul,
        abs_of_pos (inv_pos.mpr hnorm_pos),
        mul_div_mul_left _ _ (inv_ne_zero hnorm_pos.ne')]
    rw [hqu, le_div_iff₀ (l1Norm_pos_iff.mpr hx)] at hle
    exact hle

/-- On `EuclideanSpace ℝ (Fin d)` with `0 < d`, `SatisfiesDirectionalRobustness A A_adv` implies the
existence of a uniform directional margin $\eta > 0$ (`HasDirectionalMargin A A_adv η`), as used in
Lemma B.8 (line 4508). -/
theorem SatisfiesDirectionalRobustness.exists_hasDirectionalMargin {d N m : ℕ} (hd : 0 < d)
    {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
    (hA : SatisfiesDirectionalRobustness A A_adv) :
    ∃ η > 0, HasDirectionalMargin A A_adv η := by
  classical
  let ℱ : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun S : Finset (Fin N) ↦ S.card ≤ A_adv.card
  have hℱ_ne : ℱ.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le _⟩⟩
  have hex : ∀ S : Finset (Fin N), ∃ η : ℝ, 0 < η ∧
      (S ∈ ℱ → ∀ x : EuclideanSpace ℝ (Fin d),
        η * l1Norm x ≤
          ∑ w ∈ Sᶜ, l1Norm (dictTranspose A w x) - ∑ w ∈ S, l1Norm (dictTranspose A w x)) := by
    intro S
    by_cases hS : S ∈ ℱ
    · have hScard : S.card ≤ A_adv.card := (Finset.mem_filter.mp hS).2
      obtain ⟨η, hη_pos, hη_le⟩ := exists_margin_of_subset hd A S (hA S hScard)
      exact ⟨η, hη_pos, fun _ ↦ hη_le⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hS h)⟩
  choose η_of hη_pos hη_le using hex
  let η : ℝ := (ℱ.image η_of).min' (hℱ_ne.image η_of)
  have hη_pos_all : 0 < η := by
    have hmem : η ∈ ℱ.image η_of := Finset.min'_mem (ℱ.image η_of) (hℱ_ne.image η_of)
    obtain ⟨S₀, _, hmin⟩ := Finset.mem_image.mp hmem
    rw [← hmin]
    exact hη_pos S₀
  refine ⟨η, hη_pos_all, hη_pos_all, fun S hS x ↦ ?_⟩
  have hS_mem : S ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hle : η ≤ η_of S :=
    Finset.min'_le (ℱ.image η_of) (η_of S) (Finset.mem_image_of_mem η_of hS_mem)
  exact (mul_le_mul_of_nonneg_right hle (l1Norm_nonneg x)).trans (hη_le S hS_mem x)

/-- Full-coordinate identity dictionary $A^{(w)} = I_d$ from Remark 2.2(1) (lines 690–692). -/
noncomputable def fullCoordDict (d N : ℕ) : WorkerDictionary d N d :=
  fun _ j ↦ EuclideanSpace.single j (1 : ℝ)

/-- Definitional expansion of `fullCoordDict`. -/
theorem fullCoordDict_def (d N : ℕ) :
    fullCoordDict d N = fun _ j ↦ EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem fullCoordDict_apply (d N : ℕ) (w : Fin N) (j : Fin d) :
    fullCoordDict d N w j = EuclideanSpace.single j (1 : ℝ) := rfl

@[grind =]
theorem dictTranspose_fullCoordDict (d N : ℕ) (w : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    dictTranspose (fullCoordDict d N) w x = x := by
  ext j
  simp [dictTranspose, fullCoordDict, EuclideanSpace.inner_single_left]

/-- Remark 2.2(1): full-coordinate observations $A^{(w)} = I_d$ satisfy `HasDirectionalMargin` with
explicit margin $\eta = N - 2 |\mathcal{A}| > 0$ whenever $2 |\mathcal{A}| < N$. -/
theorem hasDirectionalMargin_fullCoord {d N : ℕ} {A_adv : Finset (Fin N)}
    (hadv : 2 * A_adv.card < N) :
    HasDirectionalMargin (fullCoordDict d N) A_adv ((N : ℝ) - 2 * (A_adv.card : ℝ)) := by
  have hη : 0 < (N : ℝ) - 2 * (A_adv.card : ℝ) := by
    have : (2 * A_adv.card : ℝ) < (N : ℝ) := by exact_mod_cast hadv
    linarith
  refine ⟨hη, fun S hS x ↦ ?_⟩
  simp only [dictTranspose_fullCoordDict, Finset.sum_const, nsmul_eq_mul]
  have hcard : S.card + Sᶜ.card = N := by
    simp [Finset.card_add_card_compl S]
  have hSc : (N : ℝ) - 2 * (A_adv.card : ℝ) ≤ (Sᶜ.card : ℝ) - (S.card : ℝ) := by
    have h1 : (S.card : ℝ) + (Sᶜ.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
    have h2 : (S.card : ℝ) ≤ (A_adv.card : ℝ) := by exact_mod_cast hS
    linarith
  calc ((N : ℝ) - 2 * (A_adv.card : ℝ)) * l1Norm x
      ≤ ((Sᶜ.card : ℝ) - (S.card : ℝ)) * l1Norm x :=
        mul_le_mul_of_nonneg_right hSc (l1Norm_nonneg x)
    _ = (Sᶜ.card : ℝ) * l1Norm x - (S.card : ℝ) * l1Norm x := sub_mul _ _ _

/-- Remark 2.2(1): full-coordinate observations $A^{(w)} = I_d$ satisfy
`SatisfiesDirectionalRobustness` whenever $2 |\mathcal{A}| < N$. -/
theorem satisfiesDirectionalRobustness_fullCoord {d N : ℕ} {A_adv : Finset (Fin N)}
    (hadv : 2 * A_adv.card < N) :
    SatisfiesDirectionalRobustness (fullCoordDict d N) A_adv :=
  (hasDirectionalMargin_fullCoord hadv).satisfiesDirectionalRobustness

/-- The 4-worker single-direction ($m = 1$) dictionary in $\mathbb{R}^2$ from Remark 2.2(2)
(lines 693–701):
$A^{(0)} = [2, 0]^\top$, $A^{(1)} = [0, 2]^\top$, $A^{(2)} = [1, 2]^\top$,
$A^{(3)} = [-2, 1]^\top$. -/
def fourWorkerScalarDict : WorkerDictionary 2 4 1 :=
  fun w _ ↦ WithLp.toLp 2 (match w with
    | ⟨0, _⟩ => ![2, 0]
    | ⟨1, _⟩ => ![0, 2]
    | ⟨2, _⟩ => ![1, 2]
    | ⟨3, _⟩ => ![-2, 1])

/-- Coordinate expansion of `l1Norm (dictTranspose fourWorkerScalarDict w x)` for each of the four
workers $w \in \mathrm{Fin}\,4$. -/
private theorem l1Norm_dictTranspose_fourWorkerScalarDict
    (x : EuclideanSpace ℝ (Fin 2)) :
    l1Norm (dictTranspose fourWorkerScalarDict 0 x) = |2 * x 0| ∧
      l1Norm (dictTranspose fourWorkerScalarDict 1 x) = |2 * x 1| ∧
      l1Norm (dictTranspose fourWorkerScalarDict 2 x) = |x 0 + 2 * x 1| ∧
      l1Norm (dictTranspose fourWorkerScalarDict 3 x) = |-2 * x 0 + x 1| := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [l1Norm_def, Fin.sum_univ_one, dictTranspose_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [fourWorkerScalarDict, RCLike.inner_apply, mul_comm]

/-- Core four-term $\ell^1$ dominance inequality for the 4-worker scalar dictionary on
$\mathbb{R}^2 \setminus \{0\}$. -/
private theorem fourWorkerScalar_dominance {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (w : Fin 4) :
    2 * l1Norm (dictTranspose fourWorkerScalarDict w x) <
      ∑ u : Fin 4, l1Norm (dictTranspose fourWorkerScalarDict u x) := by
  obtain ⟨h0, h1, h2, h3⟩ := l1Norm_dictTranspose_fourWorkerScalarDict x
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  have habs_pos : 0 < |x 0| + |x 1| := by
    rcases hx_ne with hne | hne
    · linarith [abs_pos.mpr hne, abs_nonneg (x 1)]
    · linarith [abs_nonneg (x 0), abs_pos.mpr hne]
  have ht0 : |2 * x 0| = 2 * |x 0| := by rw [abs_mul, abs_of_pos two_pos]
  have ht1 : |2 * x 1| = 2 * |x 1| := by rw [abs_mul, abs_of_pos two_pos]
  have ineq0 : 2 * |x 0| ≤ |-2 * x 0 + x 1| + |x 1| := by
    have h := abs_add_le (-2 * x 0 + x 1) (-x 1)
    have heq : -2 * x 0 + x 1 + -x 1 = -(2 * x 0) := by ring
    rw [heq, abs_neg, ht0, abs_neg] at h
    exact h
  have ineq1 : 2 * |x 1| ≤ |x 0 + 2 * x 1| + |x 0| := by
    have h := abs_add_le (x 0 + 2 * x 1) (-x 0)
    have heq : x 0 + 2 * x 1 + -x 0 = 2 * x 1 := by ring
    rw [heq, ht1, abs_neg] at h
    exact h
  have ineq2 : |x 0 + 2 * x 1| ≤ |x 0| + 2 * |x 1| := by
    have h := abs_add_le (x 0) (2 * x 1)
    rwa [ht1] at h
  have ineq3 : |-2 * x 0 + x 1| ≤ 2 * |x 0| + |x 1| := by
    have h := abs_add_le (-(2 * x 0)) (x 1)
    have heq : -(2 * x 0) + x 1 = -2 * x 0 + x 1 := by ring
    rwa [heq, abs_neg, ht0] at h
  have hpos2 : 0 < |x 1| + |x 0 + 2 * x 1| := by
    by_contra hle
    have h1_0 : |x 1| = 0 := by linarith [abs_nonneg (x 1), abs_nonneg (x 0 + 2 * x 1)]
    have h2_0 : |x 0 + 2 * x 1| = 0 := by linarith [abs_nonneg (x 1), abs_nonneg (x 0 + 2 * x 1)]
    have hx1 : x 1 = 0 := abs_eq_zero.mp h1_0
    have hx0 : x 0 = 0 := by
      have := abs_eq_zero.mp h2_0
      linarith
    simp [hx0, hx1] at habs_pos
  have hpos3 : 0 < |x 0| + |-2 * x 0 + x 1| := by
    by_contra hle
    have h0_0 : |x 0| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (-2 * x 0 + x 1)]
    have h3_0 : |-2 * x 0 + x 1| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (-2 * x 0 + x 1)]
    have hx0 : x 0 = 0 := abs_eq_zero.mp h0_0
    have hx1 : x 1 = 0 := by
      have := abs_eq_zero.mp h3_0
      linarith
    simp [hx0, hx1] at habs_pos
  fin_cases w
  · change 2 * l1Norm (dictTranspose fourWorkerScalarDict 0 x) < _
    rw [h0]; linarith
  · change 2 * l1Norm (dictTranspose fourWorkerScalarDict 1 x) < _
    rw [h1]; linarith
  · change 2 * l1Norm (dictTranspose fourWorkerScalarDict 2 x) < _
    rw [h2]; linarith
  · change 2 * l1Norm (dictTranspose fourWorkerScalarDict 3 x) < _
    rw [h3]; linarith

/-- Remark 2.2(2) (lines 693–701): in the 4-worker setting ($N = 4, d = 2, m = 1$) with at most one
adversarial worker ($|\mathcal{A}| \le 1$), `fourWorkerScalarDict` satisfies
`SatisfiesDirectionalRobustness`. -/
theorem satisfiesDirectionalRobustness_fourWorkerScalar {A_adv : Finset (Fin 4)}
    (hadv : A_adv.card ≤ 1) :
    SatisfiesDirectionalRobustness fourWorkerScalarDict A_adv := by
  intro S hS x hx
  have hScard : S.card ≤ 1 := hS.trans hadv
  have hsplit :
      (∑ u : Fin 4, l1Norm (dictTranspose fourWorkerScalarDict u x)) =
        (∑ u ∈ S, l1Norm (dictTranspose fourWorkerScalarDict u x)) +
          ∑ u ∈ Sᶜ, l1Norm (dictTranspose fourWorkerScalarDict u x) := by
    rw [← Finset.sum_add_sum_compl S]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, Finset.compl_empty]
    have hdom := fourWorkerScalar_dominance hx 0
    have hnonneg : 0 ≤ l1Norm (dictTranspose fourWorkerScalarDict 0 x) := l1Norm_nonneg _
    linarith
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    have hdom := fourWorkerScalar_dominance hx w
    rw [hsplit, Finset.sum_singleton] at hdom
    rw [Finset.sum_singleton]
    linarith

/-! ### 6. FAR-SIGN Algorithm and Asynchronous Drift -/

/-- Event-driven signed directional update of the parameter iterate $x_n$ in Algorithm 1
(`\label{alg:R-SIGN_Pseudocode}`, lines 449–458):
$x_{n+1} = x_n + \alpha_n \sum_{l \in \mathcal{W}_n} \sum_{i \in \mathcal{I}_n^{(l)}}
a_i^{(l)} \mathrm{sign}(-y_n^{(l)}(i))$. -/
noncomputable def farSignStepX {d N m : ℕ} (A : WorkerDictionary d N m)
    (W_n : Finset (Fin N)) (I_n : Fin N → Finset (Fin m))
    (α_n : ℝ) (x_n : EuclideanSpace ℝ (Fin d))
    (y_n : Fin N → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  x_n + α_n • ∑ l ∈ W_n, ∑ i ∈ I_n l, ODE.scalarSgn (-y_n l i) • A l i

/-- Definitional expansion of `farSignStepX`. -/
theorem farSignStepX_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (W_n : Finset (Fin N)) (I_n : Fin N → Finset (Fin m))
    (α_n : ℝ) (x_n : EuclideanSpace ℝ (Fin d))
    (y_n : Fin N → EuclideanSpace ℝ (Fin m)) :
    farSignStepX A W_n I_n α_n x_n y_n =
      x_n + α_n • ∑ l ∈ W_n, ∑ i ∈ I_n l, ODE.scalarSgn (-y_n l i) • A l i := rfl

/-- Event-driven moving-average update of the auxiliary directional estimates $y_n^{(l)}(i)$ in
Algorithm 1 (`\label{alg:R-SIGN_Pseudocode}`, lines 463–473):
$y_{n+1}^{(l)}(i) = y_n^{(l)}(i) + \beta_n (Y_i^{(l)} - y_n^{(l)}(i))$ for
$l \in \mathcal{W}_n, i \in \mathcal{I}_n^{(l)}$, and $y_n^{(l)}(i)$ otherwise. -/
def farSignStepY {N m : ℕ} (W_n : Finset (Fin N)) (I_n : Fin N → Finset (Fin m))
    (β_n : ℝ) (y_n Y_n : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦
    if w ∈ W_n ∧ j ∈ I_n w then y_n w j + β_n * (Y_n w j - y_n w j) else y_n w j)

/-- Definitional expansion of `farSignStepY`. -/
theorem farSignStepY_def {N m : ℕ} (W_n : Finset (Fin N)) (I_n : Fin N → Finset (Fin m))
    (β_n : ℝ) (y_n Y_n : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) :
    farSignStepY W_n I_n β_n y_n Y_n w =
      WithLp.toLp 2 (fun j ↦
        if w ∈ W_n ∧ j ∈ I_n w then y_n w j + β_n * (Y_n w j - y_n w j) else y_n w j) := rfl

@[simp, grind =]
theorem farSignStepY_apply {N m : ℕ} (W_n : Finset (Fin N)) (I_n : Fin N → Finset (Fin m))
    (β_n : ℝ) (y_n Y_n : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) (j : Fin m) :
    farSignStepY W_n I_n β_n y_n Y_n w j =
      if w ∈ W_n ∧ j ∈ I_n w then y_n w j + β_n * (Y_n w j - y_n w j) else y_n w j := rfl

/-- Asynchronous fast-timescale ($y$-update) drift vector $\widetilde{h}^{(w)}(n) \in \mathbb{R}^m$
when worker $l \in [N]$ and direction $i \in [m]$ arrive (`\label{AFOhwnr}`, lines 3115–3120):
$\widetilde{h}^{(w)}(n)(j) = m N (Y^{(w)}(j) - y^{(w)}(j)) \mathbf{1}_{\{w = l, j = i\}}$. -/
def asyncFastDrift {N m : ℕ} (Y y : Fin N → EuclideanSpace ℝ (Fin m))
    (l : Fin N) (i : Fin m) (w : Fin N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ if w = l ∧ j = i then (m : ℝ) * (N : ℝ) * (Y w j - y w j) else 0)

/-- Definitional expansion of `asyncFastDrift`. -/
theorem asyncFastDrift_def {N m : ℕ} (Y y : Fin N → EuclideanSpace ℝ (Fin m))
    (l : Fin N) (i : Fin m) (w : Fin N) :
    asyncFastDrift Y y l i w =
      WithLp.toLp 2 (fun j ↦ if w = l ∧ j = i then (m : ℝ) * (N : ℝ) * (Y w j - y w j) else 0) :=
  rfl

@[simp, grind =]
theorem asyncFastDrift_apply {N m : ℕ} (Y y : Fin N → EuclideanSpace ℝ (Fin m))
    (l : Fin N) (i : Fin m) (w : Fin N) (j : Fin m) :
    asyncFastDrift Y y l i w j =
      if w = l ∧ j = i then (m : ℝ) * (N : ℝ) * (Y w j - y w j) else 0 := rfl

/-- Asynchronous slow-timescale ($x$-update) drift vector $\widetilde{g}(n) \in \mathbb{R}^d$ when
worker $l \in [N]$ and direction $i \in [m]$ arrive (`\label{asynslowr}`, lines 3124–3128):
$\widetilde{g}(n) = N m \, a_i^{(l)} \mathrm{sign}(-y^{(l)}(i))$. -/
noncomputable def asyncSlowDrift {d N m : ℕ} (A : WorkerDictionary d N m)
    (y : Fin N → EuclideanSpace ℝ (Fin m)) (l : Fin N) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  ((m : ℝ) * (N : ℝ) * ODE.scalarSgn (-y l i)) • A l i

/-- Definitional expansion of `asyncSlowDrift`. -/
theorem asyncSlowDrift_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (y : Fin N → EuclideanSpace ℝ (Fin m)) (l : Fin N) (i : Fin m) :
    asyncSlowDrift A y l i = ((m : ℝ) * (N : ℝ) * ODE.scalarSgn (-y l i)) • A l i := rfl

/-- Uniform norm bound `‖asyncSlowDrift A y l i‖ ≤ m * N * A_bar` under `IsDictionaryBound A A_bar`.
-/
theorem norm_asyncSlowDrift_le {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar) (y : Fin N → EuclideanSpace ℝ (Fin m))
    (l : Fin N) (i : Fin m) :
    ‖asyncSlowDrift A y l i‖ ≤ (m : ℝ) * (N : ℝ) * A_bar := by
  rw [asyncSlowDrift_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    Nat.abs_cast, Nat.abs_cast]
  calc (m : ℝ) * (N : ℝ) * |ODE.scalarSgn (-y l i)| * ‖A l i‖
      = (m : ℝ) * (N : ℝ) * (|ODE.scalarSgn (-y l i)| * ‖A l i‖) := by ring
    _ ≤ (m : ℝ) * (N : ℝ) * (1 * A_bar) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (ODE.abs_scalarSgn_le_one _) (hA.norm_col_le l i)
          (norm_nonneg _) zero_le_one
    _ = (m : ℝ) * (N : ℝ) * A_bar := by ring

/-- Summing `asyncFastDrift Y y l i w` over all pairs `(l, i) ∈ Fin N × Fin m` recovers
`(m * N) • (Y w - y w)`, matching the uniform-arrival conditional expectation step in lines
3328–3358. -/
theorem sum_asyncFastDrift {N m : ℕ} (Y y : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) :
    (∑ l : Fin N, ∑ i : Fin m, asyncFastDrift Y y l i w) =
      ((m : ℝ) * (N : ℝ)) • (Y w - y w) := by
  ext j
  have hcoord :
      (∑ l : Fin N, ∑ i : Fin m, asyncFastDrift Y y l i w) j =
        ∑ l : Fin N, ∑ i : Fin m, asyncFastDrift Y y l i w j := by
    simp [Finset.sum_apply]
  rw [hcoord]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · simp
  · intro l _ hlw
    simp [hlw.symm]
  · intro hw
    exact False.elim (hw (Finset.mem_univ w))

/-- Summing `asyncSlowDrift A y l i` over all pairs `(l, i) ∈ Fin N × Fin m` recovers
`(m * N) • ∑ w, dictApply A w (vecSgn (-y w))`, matching Lemma B.3 (lines 4046–4080). -/
theorem sum_asyncSlowDrift {d N m : ℕ} (A : WorkerDictionary d N m)
    (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    (∑ l : Fin N, ∑ i : Fin m, asyncSlowDrift A y l i) =
      ((m : ℝ) * (N : ℝ)) • ∑ w : Fin N, dictApply A w (vecSgn (-y w)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dictApply_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [asyncSlowDrift_def, vecSgn_apply, smul_smul]
  simp

/-- For a single arriving worker-direction pair $\mathcal{W}_n = \{l\}$,
$\mathcal{I}_n^{(l)} = \{i\}$, the rescaled slow step `x_n + (α_n / (m * N)) • asyncSlowDrift`
coincides with `farSignStepX`. -/
theorem farSignStepX_singleton {d N m : ℕ} (hm : 0 < m) (hN : 0 < N)
    (A : WorkerDictionary d N m) (l : Fin N) (i : Fin m)
    (α_n : ℝ) (x_n : EuclideanSpace ℝ (Fin d))
    (y_n : Fin N → EuclideanSpace ℝ (Fin m)) :
    farSignStepX A {l} (fun _ ↦ {i}) α_n x_n y_n =
      x_n + (α_n / ((m : ℝ) * (N : ℝ))) • asyncSlowDrift A y_n l i := by
  have hmN : (m : ℝ) * (N : ℝ) ≠ 0 := by positivity
  rw [farSignStepX, Finset.sum_singleton, Finset.sum_singleton, asyncSlowDrift_def,
    smul_smul, smul_smul]
  congr 2
  field_simp [hmN]

/-- For a single arriving worker-direction pair $\mathcal{W}_n = \{l\}$,
$\mathcal{I}_n^{(l)} = \{i\}$, the rescaled fast step `y_n w + (β_n / (m * N)) • asyncFastDrift`
coincides with `farSignStepY`. -/
theorem farSignStepY_singleton {N m : ℕ} (hm : 0 < m) (hN : 0 < N)
    (l : Fin N) (i : Fin m) (β_n : ℝ) (y_n Y_n : Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N) :
    farSignStepY {l} (fun _ ↦ {i}) β_n y_n Y_n w =
      y_n w + (β_n / ((m : ℝ) * (N : ℝ))) • asyncFastDrift Y_n y_n l i w := by
  have hmN : (m : ℝ) * (N : ℝ) ≠ 0 := by positivity
  ext j
  simp only [farSignStepY_apply, Finset.mem_singleton, PiLp.add_apply, PiLp.smul_apply,
    asyncFastDrift_apply, smul_eq_mul]
  split_ifs with h
  · field_simp [hmN]
  · ring

end Papers.arxiv_2605_09337
