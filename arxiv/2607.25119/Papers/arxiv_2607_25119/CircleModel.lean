module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshed Gal, Eldad Haber, Uri Ascher,
   "Score-Based Stabilization for Time-Dependent Problems", arXiv:2607.25119 (v1),
   https://arxiv.org/abs/2607.25119v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_25119.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Unit-Circle Harmonic Oscillator and Forward-Euler Spiral Drift

Concrete formalization of the planar harmonic oscillator model on `EuclideanSpace ℝ (Fin 2)` for
`arXiv:2607.25119v1` under standard Lean axioms: skew-symmetric generator `A = [[0, -1], [1, 0]]`,
unit-circle manifold `{x ∈ ℝ² : ‖x‖² = 1}` with exact residual `|‖x‖ - 1|`, norm-preserving
rotation flow, uncorrected forward-Euler polar decomposition, discrete radius growth `√(1 + h²)`,
outward spiral divergence, and unconditional `h²` local truncation error bound.

## Main declarations

* `Papers.arxiv_2607_25119.circleInit`, `Papers.arxiv_2607_25119.circleGen`,
  `Papers.arxiv_2607_25119.unitCircleManifold`,
  `Papers.arxiv_2607_25119.constraintResidual_unitCircleManifold`:
  canonical unit vector, skew-symmetric generator, unit-circle manifold, and residual `|‖x‖ - 1|`.
* `Papers.arxiv_2607_25119.circleFlow`, `Papers.arxiv_2607_25119.hasDerivAt_circleFlow`,
  `Papers.arxiv_2607_25119.mapsTo_circleFlow_unitCircleManifold`:
  exact planar rotation flow solving `dx / dt = A x` and preserving Euclidean norm and `M`.
* `Papers.arxiv_2607_25119.circleEulerStep`,
  `Papers.arxiv_2607_25119.circleEulerStep_eq_smul_circleFlow`,
  `Papers.arxiv_2607_25119.norm_circleEulerStep`,
  `Papers.arxiv_2607_25119.tendsto_constraintResidual_iterate_circleEulerStep`,
  `Papers.arxiv_2607_25119.norm_circleEulerStep_sub_circleFlow_le_of_mem`:
  forward-Euler step `(I + h A) x`, polar form, radius growth, spiral divergence, and `h²` defect.

## Source correspondence

Read against `main.tex` (`arXiv:2607.25119v1`):

* `\label{sec:simple-example}`, `\label{eq:circle-ode}`: `circleInit`, `circleGen`,
  `inner_circleGen_self`, `norm_circleGen`, `circleFlow`, `circleFlow_add`,
  `hasDerivAt_circleFlow`, `norm_circleFlow`, `mapsTo_circleFlow_unitCircleManifold`.
* `\label{eq:circle-manifold}`: `unitCircleManifold`, `mem_unitCircleManifold_iff_norm`,
  `unitCircleManifold_eq_sphere`, `constraintResidual_unitCircleManifold`.
* `\label{eq:circle-euler}`: `circleEulerStep`, `circleEulerStep_eq_smul_circleFlow`,
  `norm_circleEulerStep`, `norm_iterate_circleEulerStep`, `tendsto_norm_iterate_circleEulerStep`,
  `tendsto_constraintResidual_iterate_circleEulerStep`, `lipschitzWith_circleEulerStep`,
  `norm_circleEulerStep_sub_circleFlow_le_of_mem`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_25119

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Skew-symmetric planar generator and canonical unit point -/

/-- Canonical initial unit vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def circleInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional formula for `circleInit`. -/
theorem circleInit_def : circleInit = WithLp.toLp 2 ![1, 0] := by rfl

@[simp, grind =] theorem circleInit_apply_zero : circleInit 0 = 1 := by rfl
@[simp, grind =] theorem circleInit_apply_one : circleInit 1 = 0 := by rfl

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_eq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Euclidean norm of `circleInit` is `1`. -/
@[simp, grind =]
theorem norm_circleInit : ‖circleInit‖ = 1 := by
  have hsq : ‖circleInit‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_coords]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private def circleGenLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_neg]

/-- Continuous skew-symmetric linear generator `A x = (-x₂, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def circleGen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  circleGenLinear.mkContinuous 1 fun x ↦ by
    have hsq : ‖circleGenLinear x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      change (-x 1) ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2; ring
    rw [one_mul, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

/-- Coordinatewise characterization of `circleGen`. -/
theorem circleGen_def (x : EuclideanSpace ℝ (Fin 2)) :
    circleGen x = WithLp.toLp 2 ![-x 1, x 0] := by rfl

@[simp, grind =] theorem circleGen_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    circleGen x 0 = -x 1 := by rfl

@[simp, grind =] theorem circleGen_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    circleGen x 1 = x 0 := by rfl

/-- Orthogonality `⟪A x, x⟫ = 0` reflecting skew-symmetry of `circleGen`. -/
@[simp, grind =]
theorem inner_circleGen_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪circleGen x, x⟫ = 0 := by
  rw [inner_eq_coords, circleGen_apply_zero, circleGen_apply_one]; ring

/-- Orthogonality `⟪x, A x⟫ = 0` of any state `x` with `circleGen x`. -/
@[simp, grind =]
theorem inner_self_circleGen (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, circleGen x⟫ = 0 := by
  rw [real_inner_comm, inner_circleGen_self]

/-- Applying `circleGen` twice negates the vector: `A (A x) = -x`. -/
@[simp, grind =]
theorem circleGen_circleGen (x : EuclideanSpace ℝ (Fin 2)) : circleGen (circleGen x) = -x := by
  ext i; fin_cases i <;> simp

/-- Isometric norm preservation `‖A x‖ = ‖x‖` for `circleGen`. -/
@[simp, grind =]
theorem norm_circleGen (x : EuclideanSpace ℝ (Fin 2)) : ‖circleGen x‖ = ‖x‖ := by
  have hsq : ‖circleGen x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords, circleGen_apply_zero, circleGen_apply_one]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal Pythagorean identity `‖a • x + b • A x‖² = (a² + b²) ‖x‖²`. -/
theorem norm_smul_add_smul_circleGen_sq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖a • x + b • circleGen x‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_circleGen, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_self_circleGen]
  ring_nf; rw [sq_abs, sq_abs]; ring

/-- Norm formula `‖a • x + b • A x‖ = √(a² + b²) ‖x‖` for linear combinations of `x` and `A x`. -/
theorem norm_smul_add_smul_circleGen (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖a • x + b • circleGen x‖ = Real.sqrt (a ^ 2 + b ^ 2) * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (a • x + b • circleGen x)), norm_smul_add_smul_circleGen_sq,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg x)]

/-! ### Unit-circle manifold and exact metric distance residual -/

/-- Unit-circle manifold `M = {x ∈ ℝ² : ‖x‖² = 1}` of admissible harmonic-oscillator states. -/
def unitCircleManifold : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ^ 2 = 1}

/-- Definitional formula for `unitCircleManifold`. -/
theorem unitCircleManifold_def : unitCircleManifold = {x | ‖x‖ ^ 2 = 1} := by rfl

@[simp, grind =] theorem mem_unitCircleManifold_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCircleManifold ↔ ‖x‖ ^ 2 = 1 := by rfl

/-- Membership in `unitCircleManifold` is equivalent to `‖x‖ = 1`. -/
theorem mem_unitCircleManifold_iff_norm {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCircleManifold ↔ ‖x‖ = 1 := by
  rw [mem_unitCircleManifold_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  nlinarith [norm_nonneg x]

/-- Identification of `unitCircleManifold` with the metric unit sphere `Metric.sphere 0 1`. -/
theorem unitCircleManifold_eq_sphere :
    unitCircleManifold = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x; rw [mem_unitCircleManifold_iff_norm, mem_sphere_zero_iff_norm]

/-- The canonical basis vector `circleInit` lies on `unitCircleManifold`. -/
theorem circleInit_mem_unitCircleManifold : circleInit ∈ unitCircleManifold := by
  rw [mem_unitCircleManifold_iff_norm, norm_circleInit]

/-- Nonemptiness of `unitCircleManifold`. -/
theorem unitCircleManifold_nonempty : unitCircleManifold.Nonempty :=
  ⟨circleInit, circleInit_mem_unitCircleManifold⟩

/-- Exact metric distance identity `dist(x, M) = |‖x‖ - 1|` for all `x ∈ ℝ²` (including `x = 0`). -/
theorem constraintResidual_unitCircleManifold (x : EuclideanSpace ℝ (Fin 2)) :
    constraintResidual unitCircleManifold x = |‖x‖ - 1| := by
  rw [constraintResidual_apply]
  refine le_antisymm ?_ ?_
  · by_cases hx : x = 0
    · subst hx
      exact (Metric.infDist_le_dist_of_mem circleInit_mem_unitCircleManifold).trans_eq (by simp)
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      have hu : u ∈ unitCircleManifold := by
        rw [mem_unitCircleManifold_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hdist : dist x u = |‖x‖ - 1| := by
        have hsub : x - u = (1 - ‖x‖⁻¹) • x := by dsimp only [u]; rw [sub_smul, one_smul]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← abs_of_pos hpos, ← abs_mul,
          sub_mul, one_mul, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      exact (Metric.infDist_le_dist_of_mem hu).trans_eq hdist
  · refine (Metric.le_infDist unitCircleManifold_nonempty).mpr fun u hu ↦ ?_
    have hu1 : ‖u‖ = 1 := mem_unitCircleManifold_iff_norm.mp hu
    rw [← hu1, dist_eq_norm]
    exact abs_norm_sub_norm_le x u

/-! ### Exact harmonic rotation flow -/

/-- Exact planar rotation flow `Φ_t(x) = cos(t) x + sin(t) A x` of `dx / dt = A x`. -/
def circleFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos t • x + Real.sin t • circleGen x

/-- Unapplied characterization of `circleFlow`. -/
theorem circleFlow_def (t : ℝ) :
    circleFlow t = fun x ↦ Real.cos t • x + Real.sin t • circleGen x := by rfl

@[simp, grind =] theorem circleFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFlow t x = Real.cos t • x + Real.sin t • circleGen x := by rfl

/-- At `t = 0`, `circleFlow 0` acts as the identity map. -/
theorem circleFlow_zero (x : EuclideanSpace ℝ (Fin 2)) : circleFlow 0 x = x := by
  simp

/-- Homogeneity `circleFlow t (c • x) = c • circleFlow t x` with respect to real scalars. -/
theorem circleFlow_smul (t c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFlow t (c • x) = c • circleFlow t x := by
  rw [circleFlow_apply, circleFlow_apply, map_smul, smul_add, smul_comm (Real.cos t) c,
    smul_comm (Real.sin t) c]

/-- Linearity of `circleFlow t` over subtraction. -/
theorem circleFlow_sub (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    circleFlow t (x - y) = circleFlow t x - circleFlow t y := by
  rw [circleFlow_apply, circleFlow_apply, circleFlow_apply, map_sub, smul_sub, smul_sub]; abel

/-- One-parameter group property `circleFlow (s + t) x = circleFlow s (circleFlow t x)`. -/
theorem circleFlow_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFlow (s + t) x = circleFlow s (circleFlow t x) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Time-derivative law `d/dt (circleFlow t x) = circleGen (circleFlow t x)` solving
`dx / dt = A x`. -/
theorem hasDerivAt_circleFlow (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun τ ↦ circleFlow τ x) (circleGen (circleFlow t x)) t := by
  have hd : HasDerivAt (fun τ ↦ Real.cos τ • x + Real.sin τ • circleGen x)
      ((-Real.sin t) • x + Real.cos t • circleGen x) t :=
    ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const (circleGen x))
  refine hd.congr_deriv ?_
  rw [circleFlow_apply, map_add, map_smul, map_smul, circleGen_circleGen, smul_neg, neg_smul,
    add_comm]

/-- Euclidean norm conservation `‖circleFlow t x‖ = ‖x‖` along the exact harmonic flow. -/
theorem norm_circleFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖circleFlow t x‖ = ‖x‖ := by
  rw [circleFlow_apply, norm_smul_add_smul_circleGen, Real.cos_sq_add_sin_sq, Real.sqrt_one,
    one_mul]

/-- Isometric distance preservation `‖circleFlow t x - circleFlow t y‖ = ‖x - y‖`. -/
theorem norm_circleFlow_sub (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖circleFlow t x - circleFlow t y‖ = ‖x - y‖ := by
  rw [← circleFlow_sub, norm_circleFlow]

/-- Any initial state on `unitCircleManifold` remains on `unitCircleManifold` for all times `t`. -/
theorem circleFlow_mem_unitCircleManifold {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCircleManifold) (t : ℝ) : circleFlow t x ∈ unitCircleManifold := by
  rw [mem_unitCircleManifold_iff_norm] at hx ⊢; rw [norm_circleFlow, hx]

/-- Exact invariance `Set.MapsTo (circleFlow t) unitCircleManifold unitCircleManifold`. -/
theorem mapsTo_circleFlow_unitCircleManifold (t : ℝ) :
    Set.MapsTo (circleFlow t) unitCircleManifold unitCircleManifold :=
  fun _ hx ↦ circleFlow_mem_unitCircleManifold hx t

/-! ### Forward-Euler predictor, spiral divergence, and second-order local truncation error -/

/-- Forward-Euler discretization `G_h(x) = (I + h A) x = x + h • A x` of `dx / dt = A x`. -/
def circleEulerStep (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  forwardEulerStep circleGen h x

/-- Unapplied characterization of `circleEulerStep` via `forwardEulerStep`. -/
theorem circleEulerStep_def (h : ℝ) : circleEulerStep h = forwardEulerStep circleGen h := by rfl

@[simp, grind =] theorem circleEulerStep_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleEulerStep h x = x + h • circleGen x := by rw [circleEulerStep, forwardEulerStep_apply]

/-- Homogeneity `circleEulerStep h (c • x) = c • circleEulerStep h x`. -/
theorem circleEulerStep_smul (h c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleEulerStep h (c • x) = c • circleEulerStep h x := by
  rw [circleEulerStep_apply, circleEulerStep_apply, map_smul, smul_add, smul_comm h c]

/-- Polar decomposition `circleEulerStep h x = √(1 + h²) • circleFlow (arctan h) x`. -/
theorem circleEulerStep_eq_smul_circleFlow (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleEulerStep h x = Real.sqrt (1 + h ^ 2) • circleFlow (Real.arctan h) x := by
  have hne : Real.sqrt (1 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [circleFlow_apply, smul_add, smul_smul, smul_smul, Real.cos_arctan, Real.sin_arctan,
    mul_one_div_cancel hne, mul_div_cancel₀ _ hne, one_smul, circleEulerStep_apply]

/-- Iterated polar formula
`(circleEulerStep h)^[k] x = (√(1 + h²)^k) • circleFlow (k * arctan h) x`. -/
theorem iterate_circleEulerStep_eq_smul_circleFlow (h : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (circleEulerStep h)^[k] x =
      (Real.sqrt (1 + h ^ 2) ^ k) • circleFlow ((k : ℝ) * Real.arctan h) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, circleEulerStep_smul, circleEulerStep_eq_smul_circleFlow,
      smul_smul, ← pow_succ, ← circleFlow_add, Nat.cast_add, Nat.cast_one,
      show Real.arctan h + (k : ℝ) * Real.arctan h = ((k : ℝ) + 1) * Real.arctan h by ring]

/-- Exact one-step discrete radius growth `‖(I + h A) x‖ = √(1 + h²) ‖x‖`. -/
theorem norm_circleEulerStep (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circleEulerStep h x‖ = Real.sqrt (1 + h ^ 2) * ‖x‖ := by
  simpa using norm_smul_add_smul_circleGen 1 h x

/-- Exact `k`-step discrete radius growth `‖(I + h A)^k x‖ = √(1 + h²)^k ‖x‖`. -/
theorem norm_iterate_circleEulerStep (h : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(circleEulerStep h)^[k] x‖ = Real.sqrt (1 + h ^ 2) ^ k * ‖x‖ := by
  rw [iterate_circleEulerStep_eq_smul_circleFlow, norm_smul, norm_circleFlow,
    Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) k)]

/-- For `0 < h` and `x ∈ unitCircleManifold`, `‖(circleEulerStep h)^[k] x‖ → +∞` as `k → ∞`. -/
theorem tendsto_norm_iterate_circleEulerStep {h : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitCircleManifold) :
    Tendsto (fun k : ℕ ↦ ‖(circleEulerStep h)^[k] x‖) atTop atTop := by
  have hgt : 1 < Real.sqrt (1 + h ^ 2) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + h ^ 2) :=
        Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (sq_pos_of_pos hh))
  have hnorm : ∀ k : ℕ, ‖(circleEulerStep h)^[k] x‖ = Real.sqrt (1 + h ^ 2) ^ k := fun k ↦ by
    rw [norm_iterate_circleEulerStep, mem_unitCircleManifold_iff_norm.mp hx, mul_one]
  simp_rw [hnorm]; exact tendsto_pow_atTop_atTop_of_one_lt hgt

/-- Outward spiral divergence: for `0 < h` and `x ∈ unitCircleManifold`, the manifold distance
residual `constraintResidual unitCircleManifold ((circleEulerStep h)^[k] x)` diverges to `+∞`. -/
theorem tendsto_constraintResidual_iterate_circleEulerStep {h : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitCircleManifold) :
    Tendsto (fun k : ℕ ↦ constraintResidual unitCircleManifold ((circleEulerStep h)^[k] x))
      atTop atTop := by
  have hsub : Tendsto (fun k : ℕ ↦ ‖(circleEulerStep h)^[k] x‖ + (-1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (tendsto_norm_iterate_circleEulerStep hh hx)
  refine tendsto_atTop_mono (fun k ↦ ?_) hsub
  rw [constraintResidual_unitCircleManifold, ← sub_eq_add_neg]; exact le_abs_self _

/-- Exact pairwise distance scaling `‖G_h x - G_h y‖ = √(1 + h²) ‖x - y‖` for `circleEulerStep`. -/
theorem norm_circleEulerStep_sub (h : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖circleEulerStep h x - circleEulerStep h y‖ = Real.sqrt (1 + h ^ 2) * ‖x - y‖ := by
  have hlin : circleEulerStep h x - circleEulerStep h y = circleEulerStep h (x - y) := by
    rw [circleEulerStep_apply, circleEulerStep_apply, circleEulerStep_apply, map_sub, smul_sub]
    abel
  rw [hlin, norm_circleEulerStep]

/-- Global `√(1 + h²)`-Lipschitz continuity of `circleEulerStep h`. -/
theorem lipschitzWith_circleEulerStep (h : ℝ) :
    LipschitzWith (Real.sqrt (1 + h ^ 2)).toNNReal (circleEulerStep h) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      norm_circleEulerStep_sub]

/-- Restriction of `lipschitzWith_circleEulerStep` to any subset `U`. -/
theorem lipschitzOnWith_circleEulerStep (h : ℝ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    LipschitzOnWith (Real.sqrt (1 + h ^ 2)).toNNReal (circleEulerStep h) U :=
  (lipschitzWith_circleEulerStep h).lipschitzOnWith

private lemma one_sub_cos_sq_add_sub_sin_sq_le (h : ℝ) :
    (1 - Real.cos h) ^ 2 + (h - Real.sin h) ^ 2 ≤ (1 / 2) * h ^ 4 := by
  let G : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 4 - ((1 - Real.cos t) ^ 2 + (t - Real.sin t) ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt G (2 * t * (t ^ 2 - (1 - Real.cos t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 4) ((1 / 2) * ((4 : ℕ) * t ^ 3)) t :=
      (hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos s) ^ 2)
        ((2 : ℕ) * (1 - Real.cos t) ^ 1 * - -Real.sin t) t :=
      HasDerivAt.pow ((Real.hasDerivAt_cos t).const_sub 1) 2
    have h3 : HasDerivAt (fun s : ℝ ↦ (s - Real.sin s) ^ 2)
        ((2 : ℕ) * (t - Real.sin t) ^ 1 * (1 - Real.cos t)) t :=
      HasDerivAt.pow ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)) 2
    exact (h1.sub (h2.add h3)).congr_deriv (by push_cast; ring)
  have hdiff : Differentiable ℝ G := fun t ↦ (hderiv t).differentiableAt
  have hmono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hderiv t).deriv]
    have hcos : 1 - Real.cos t ≤ t ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := t), sq_nonneg t]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hcos)
  have h0 : (0 : ℝ) ≤ G |h| := by
    have hG0 : G 0 = 0 := by simp [G]
    rw [← hG0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg h)) (abs_nonneg h)
  have heven : G |h| = G h := by
    rcases le_or_gt 0 h with hh | hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg hh]; dsimp only [G]; rw [Real.cos_neg, Real.sin_neg]; ring
  rw [heven] at h0; dsimp only [G] at h0; linarith

/-- Squared local truncation bound `‖G_h x - Φ_h x‖² ≤ (1 / 2) h⁴ ‖x‖²` for all `h` and `x`. -/
theorem norm_circleEulerStep_sub_circleFlow_sq_le (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖circleEulerStep h x - circleFlow h x‖ ^ 2 ≤ (1 / 2) * h ^ 4 * ‖x‖ ^ 2 := by
  have hdiff : circleEulerStep h x - circleFlow h x =
      (1 - Real.cos h) • x + (h - Real.sin h) • circleGen x := by
    rw [circleEulerStep_apply, circleFlow_apply, sub_smul, one_smul, sub_smul]; abel
  rw [hdiff, norm_smul_add_smul_circleGen_sq]
  exact mul_le_mul_of_nonneg_right (one_sub_cos_sq_add_sub_sin_sq_le h) (sq_nonneg ‖x‖)

/-- Unconditional second-order local truncation error `‖G_h u - Φ_h u‖ ≤ h²` on
`unitCircleManifold` for every step size `h : ℝ`. -/
theorem norm_circleEulerStep_sub_circleFlow_le_of_mem {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitCircleManifold) (h : ℝ) :
    ‖circleEulerStep h u - circleFlow h u‖ ≤ h ^ 2 := by
  have hsq := norm_circleEulerStep_sub_circleFlow_sq_le h u
  rw [mem_unitCircleManifold_iff.mp hu, mul_one] at hsq
  have hle : ‖circleEulerStep h u - circleFlow h u‖ ^ 2 ≤ (h ^ 2) ^ 2 := by
    nlinarith [pow_nonneg (sq_nonneg h) 2]
  exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg h)).mp hle

end Papers.arxiv_2607_25119
