module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Shuo Lu, Wei Guo, Xinghui
   Zhong, "Physics-Guided Conditional Flow Matching with Energy Regularization for Robust PDE
   Inverse Problems", arXiv:2609.15536, https://arxiv.org/abs/2609.15536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics and PDE Inverse Problem Benchmarks

This module formalizes the quantitative evaluation metrics (`L2RE`, `L1RE`, `MSE`, `MAE`), the
noise-distribution variance normalizations, and the analytical ground-truth solutions and PDE
residuals for the five inverse-problem benchmarks (`PInv`, `NSInv`, `HInv`, `BInv`, `WInv`) in
Section 5 of `arXiv:2609.15536`.

## Main declarations

* `l2RelError`, `l1RelError`, `mseError`, `maeError`: grid-based relative and absolute error
  metrics, together with nonnegativity, zero-on-diagonal, positive-scaling invariance, and
  MSE/MAE norm equivalence bounds.
* `laplacianVariance_of_scaled` and `uniformSymmVariance_of_scaled`: variance normalization
  identities for Laplacian (`b = σ / √2`) and symmetric uniform (`Unif(-√3 σ, √3 σ)`) noise.
* `pinvExactState`, `pinvExactCoeff`, `pinvSource`, `pinvResidual`, and `pinv_exact_solution`:
  2D variable-coefficient Poisson inverse problem and exact PDE verification.
* `nsInvMomentumXResidual`, `nsInvMomentumYResidual`, `nsInvDivResidual`, and
  `nsInv_const_velocity_zero_pressure`: 2D incompressible Navier--Stokes residual system.
* `hinvExactState`, `hinvExactCoeff`, `hinvSource`, `hinvResidual`, `hinv_exact_solution`, and
  `hinv_coeff_boundary`: 2D variable-coefficient parabolic heat equation benchmark.
* `binvExactState`, `binvResidual`, and `binv_exact_solution`: 1D viscous Burgers traveling-wave
  benchmark (`ν = 0.1`) with initial and Dirichlet boundary verifications.
* `winvExactState`, `winvResidual`, and `winv_exact_solution`: 1D wave equation benchmark with
  initial displacement, zero initial velocity, and homogeneous Dirichlet boundary conditions.
-/

public section

namespace Papers.arxiv_2609_15536

/-! ### Evaluation Metrics -/

/-- Relative `L^2` error `‖qHat - qStar‖₂ / ‖qStar‖₂` on an `n`-point grid. -/
noncomputable def l2RelError {n : ℕ} (qHat qStar : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ j : Fin n, (qHat j - qStar j) ^ 2) / (∑ j : Fin n, (qStar j) ^ 2))

/-- Unfolding lemma for `l2RelError`. -/
theorem l2RelError_def {n : ℕ} (qHat qStar : Fin n → ℝ) :
    l2RelError qHat qStar =
      Real.sqrt ((∑ j : Fin n, (qHat j - qStar j) ^ 2) / (∑ j : Fin n, (qStar j) ^ 2)) := by
  unfold l2RelError; rfl

/-- Relative `L^1` error `‖qHat - qStar‖₁ / ‖qStar‖₁` on an `n`-point grid. -/
noncomputable def l1RelError {n : ℕ} (qHat qStar : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, |qHat j - qStar j|) / (∑ j : Fin n, |qStar j|)

/-- Unfolding lemma for `l1RelError`. -/
theorem l1RelError_def {n : ℕ} (qHat qStar : Fin n → ℝ) :
    l1RelError qHat qStar = (∑ j : Fin n, |qHat j - qStar j|) / (∑ j : Fin n, |qStar j|) := by
  unfold l1RelError; rfl

/-- Mean squared error `(1 / n) ∑ j, (qHat j - qStar j)^2` on an `n`-point grid. -/
noncomputable def mseError {n : ℕ} (qHat qStar : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, (qHat j - qStar j) ^ 2

/-- Unfolding lemma for `mseError`. -/
theorem mseError_def {n : ℕ} (qHat qStar : Fin n → ℝ) :
    mseError qHat qStar = (1 / (n : ℝ)) * ∑ j : Fin n, (qHat j - qStar j) ^ 2 := by
  unfold mseError; rfl

/-- Maximum absolute error `max_{j} |qHat j - qStar j|` on a nonempty `n`-point grid. -/
def maeError {n : ℕ} [NeZero n] (qHat qStar : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |qHat j - qStar j|)

/-- Unfolding lemma for `maeError`. -/
theorem maeError_def {n : ℕ} [NeZero n] (qHat qStar : Fin n → ℝ) :
    maeError qHat qStar =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |qHat j - qStar j|) := by
  unfold maeError; rfl

/-- Relative `L^2` error is always nonnegative. -/
theorem l2RelError_nonneg {n : ℕ} (qHat qStar : Fin n → ℝ) : 0 ≤ l2RelError qHat qStar := by
  rw [l2RelError_def]
  exact Real.sqrt_nonneg _

/-- Relative `L^1` error is always nonnegative. -/
theorem l1RelError_nonneg {n : ℕ} (qHat qStar : Fin n → ℝ) : 0 ≤ l1RelError qHat qStar := by
  rw [l1RelError_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Mean squared error is always nonnegative. -/
theorem mseError_nonneg {n : ℕ} (qHat qStar : Fin n → ℝ) : 0 ≤ mseError qHat qStar := by
  rw [mseError_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Maximum absolute error is always nonnegative. -/
theorem maeError_nonneg {n : ℕ} [NeZero n] (qHat qStar : Fin n → ℝ) : 0 ≤ maeError qHat qStar := by
  rw [maeError_def]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun j : Fin n ↦ |qHat j - qStar j|) (Finset.mem_univ (0 : Fin n)))

/-- Relative `L^2` error vanishes when the prediction equals the ground truth. -/
@[simp] theorem l2RelError_self {n : ℕ} (qStar : Fin n → ℝ) : l2RelError qStar qStar = 0 := by
  simp [l2RelError_def]

/-- Relative `L^1` error vanishes when the prediction equals the ground truth. -/
@[simp] theorem l1RelError_self {n : ℕ} (qStar : Fin n → ℝ) : l1RelError qStar qStar = 0 := by
  simp [l1RelError_def]

/-- Mean squared error vanishes when the prediction equals the ground truth. -/
@[simp] theorem mseError_self {n : ℕ} (qStar : Fin n → ℝ) : mseError qStar qStar = 0 := by
  simp [mseError_def]

/-- Maximum absolute error vanishes when the prediction equals the ground truth. -/
@[simp] theorem maeError_self {n : ℕ} [NeZero n] (qStar : Fin n → ℝ) :
    maeError qStar qStar = 0 := by
  apply le_antisymm _ (maeError_nonneg qStar qStar)
  rw [maeError_def]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  simp

/-- Relative `L^2` error is invariant under positive scalar rescaling. -/
theorem l2RelError_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (qHat qStar : Fin n → ℝ) :
    l2RelError (fun j ↦ c * qHat j) (fun j ↦ c * qStar j) = l2RelError qHat qStar := by
  simp only [l2RelError_def]
  have hnum :
      (∑ j : Fin n, (c * qHat j - c * qStar j) ^ 2) =
        c ^ 2 * ∑ j : Fin n, (qHat j - qStar j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hden : (∑ j : Fin n, (c * qStar j) ^ 2) = c ^ 2 * ∑ j : Fin n, (qStar j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (sq_pos_of_pos hc).ne']

/-- Relative `L^1` error is invariant under positive scalar rescaling. -/
theorem l1RelError_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (qHat qStar : Fin n → ℝ) :
    l1RelError (fun j ↦ c * qHat j) (fun j ↦ c * qStar j) = l1RelError qHat qStar := by
  simp only [l1RelError_def]
  have hnum :
      (∑ j : Fin n, |c * qHat j - c * qStar j|) = c * ∑ j : Fin n, |qHat j - qStar j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos hc]
  have hden : (∑ j : Fin n, |c * qStar j|) = c * ∑ j : Fin n, |qStar j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos hc]
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-- Mean squared error is bounded above by the square of the maximum absolute error. -/
theorem mseError_le_sq_maeError {n : ℕ} [NeZero n] (qHat qStar : Fin n → ℝ) :
    mseError qHat qStar ≤ (maeError qHat qStar) ^ 2 := by
  rw [mseError_def]
  have hsum : ∑ j : Fin n, (qHat j - qStar j) ^ 2 ≤ (n : ℝ) * (maeError qHat qStar) ^ 2 := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (qHat j - qStar j) ^ 2 ≤ (maeError qHat qStar) ^ 2 := by
      intro j hj
      rw [← sq_abs, maeError_def]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin n ↦ |qHat i - qStar i|) hj) 2
    calc
      ∑ j : Fin n, (qHat j - qStar j) ^ 2 ≤ ∑ _j : Fin n, (maeError qHat qStar) ^ 2 :=
        Finset.sum_le_sum hterm
      _ = (n : ℝ) * (maeError qHat qStar) ^ 2 := by simp
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc
    (1 / (n : ℝ)) * ∑ j : Fin n, (qHat j - qStar j) ^ 2 ≤
        (1 / (n : ℝ)) * ((n : ℝ) * (maeError qHat qStar) ^ 2) := by gcongr
    _ = (maeError qHat qStar) ^ 2 := by field_simp [hn]

/-- The square of the maximum absolute error is bounded above by `n * MSE`. -/
theorem sq_maeError_le_mul_mseError {n : ℕ} [NeZero n] (qHat qStar : Fin n → ℝ) :
    (maeError qHat qStar) ^ 2 ≤ (n : ℝ) * mseError qHat qStar := by
  rw [mseError_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmul : (n : ℝ) * ((1 / (n : ℝ)) * ∑ j : Fin n, (qHat j - qStar j) ^ 2) =
      ∑ j : Fin n, (qHat j - qStar j) ^ 2 := by
    field_simp [hn]
  rw [hmul, maeError_def]
  obtain ⟨j₀, hj₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ |qHat j - qStar j|)
  rw [hmax, sq_abs]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (qHat i - qStar i)) hj₀

/-! ### Noise Distribution Variance Identities -/

/-- A zero-mean Laplace distribution with scale `b = σ / √2` has variance `2 b² = σ²`. -/
theorem laplacianVariance_of_scaled (σ : ℝ) : 2 * (σ / Real.sqrt 2) ^ 2 = σ ^ 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq]
  ring

/-- A symmetric uniform distribution `Unif(-√3 σ, √3 σ)` has variance `σ²`. -/
theorem uniformSymmVariance_of_scaled (σ : ℝ) :
    ((Real.sqrt 3 * σ - (-Real.sqrt 3 * σ)) ^ 2) / 12 = σ ^ 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    ((Real.sqrt 3 * σ - (-Real.sqrt 3 * σ)) ^ 2) / 12 =
        (4 * (Real.sqrt 3 ^ 2) * σ ^ 2) / 12 := by ring
    _ = (4 * 3 * σ ^ 2) / 12 := by rw [hsq]
    _ = σ ^ 2 := by ring

/-! ### Poisson Inverse Problem (PInv) -/

/-- Ground-truth state `u(x, y) = sin(π x) sin(π y)` for `PInv`. -/
noncomputable def pinvExactState (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Unfolding lemma for `pinvExactState`. -/
theorem pinvExactState_def (x y : ℝ) :
    pinvExactState x y = Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by
  unfold pinvExactState; rfl

/-- Denominator `1 + x² + y² + (x - 1)² + (y - 1)²` of the `PInv` diffusion field. -/
def pinvDenom (x y : ℝ) : ℝ :=
  1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2

/-- Unfolding lemma for `pinvDenom`. -/
theorem pinvDenom_def (x y : ℝ) :
    pinvDenom x y = 1 + x ^ 2 + y ^ 2 + (x - 1) ^ 2 + (y - 1) ^ 2 := by
  unfold pinvDenom; rfl

/-- Ground-truth diffusion coefficient `a(x, y) = (pinvDenom x y)⁻¹` for `PInv`. -/
noncomputable def pinvExactCoeff (x y : ℝ) : ℝ :=
  (pinvDenom x y)⁻¹

/-- Unfolding lemma for `pinvExactCoeff`. -/
theorem pinvExactCoeff_def (x y : ℝ) : pinvExactCoeff x y = (pinvDenom x y)⁻¹ := by
  unfold pinvExactCoeff; rfl

/-- Manufactured source term `f(x, y)` for `PInv`. -/
noncomputable def pinvSource (x y : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) / pinvDenom x y +
    (2 * Real.pi * ((2 * x - 1) * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
      (2 * y - 1) * Real.sin (Real.pi * x) * Real.cos (Real.pi * y))) / (pinvDenom x y) ^ 2

/-- Unfolding lemma for `pinvSource`. -/
theorem pinvSource_def (x y : ℝ) :
    pinvSource x y =
      (2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) / pinvDenom x y +
        (2 * Real.pi * ((2 * x - 1) * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
          (2 * y - 1) * Real.sin (Real.pi * x) * Real.cos (Real.pi * y))) /
          (pinvDenom x y) ^ 2 := by
  unfold pinvSource; rfl

/-- Strong-form elliptic residual `-∇ · (a ∇u) - f` for `PInv`. -/
noncomputable def pinvResidual (u a f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -deriv (fun s ↦ a s y * deriv (fun r ↦ u r y) s) x -
    deriv (fun t ↦ a x t * deriv (fun r ↦ u x r) t) y - f x y

/-- Unfolding lemma for `pinvResidual`. -/
theorem pinvResidual_def (u a f : ℝ → ℝ → ℝ) (x y : ℝ) :
    pinvResidual u a f x y =
      -deriv (fun s ↦ a s y * deriv (fun r ↦ u r y) s) x -
        deriv (fun t ↦ a x t * deriv (fun r ↦ u x r) t) y - f x y := by
  unfold pinvResidual; rfl

/-- The `PInv` denominator is bounded below by `1` everywhere on `ℝ²`. -/
theorem one_le_pinvDenom (x y : ℝ) : 1 ≤ pinvDenom x y := by
  rw [pinvDenom_def]
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (y - 1)]

/-- The `PInv` denominator is strictly positive everywhere on `ℝ²`. -/
theorem pinvDenom_pos (x y : ℝ) : 0 < pinvDenom x y :=
  lt_of_lt_of_le zero_lt_one (one_le_pinvDenom x y)

private lemma hasDerivAt_sin_k_mul (k x : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  exact ((Real.hasDerivAt_sin (k * x)).comp x h1).congr_deriv (by ring)

private lemma hasDerivAt_cos_k_mul (k x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  exact ((Real.hasDerivAt_cos (k * x)).comp x h1).congr_deriv (by ring)

private lemma deriv_pinvExactState_x (s y : ℝ) :
    deriv (fun r ↦ pinvExactState r y) s =
      Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * y) := by
  have h : HasDerivAt (fun r ↦ pinvExactState r y)
      (Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * y)) s := by
    simp only [pinvExactState_def]
    exact (hasDerivAt_sin_k_mul Real.pi s).mul_const _
  exact h.deriv

private lemma deriv_pinvExactState_y (x t : ℝ) :
    deriv (fun r ↦ pinvExactState x r) t =
      Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * t) := by
  have h : HasDerivAt (fun r ↦ pinvExactState x r)
      (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * t)) t := by
    simp only [pinvExactState_def]
    exact ((hasDerivAt_sin_k_mul Real.pi t).const_mul (Real.sin (Real.pi * x))).congr_deriv
      (by ring)
  exact h.deriv

private lemma hasDerivAt_pinvDenom_x (x y : ℝ) :
    HasDerivAt (fun s ↦ pinvDenom s y) (2 * (2 * x - 1)) x := by
  simp only [pinvDenom_def]
  have hx2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
    have hsq : (fun s : ℝ ↦ s ^ 2) = (fun s : ℝ ↦ s * s) := by ext s; ring
    rw [hsq]
    exact ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_deriv (by dsimp; ring)
  have hx1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (x - 1)) x := by
    have hsq : (fun s : ℝ ↦ (s - 1) ^ 2) = (fun s : ℝ ↦ (s - 1) * (s - 1)) := by ext s; ring
    have hs : HasDerivAt (fun s : ℝ ↦ s - 1) 1 x := (hasDerivAt_id x).sub_const 1
    rw [hsq]
    exact (hs.mul hs).congr_deriv (by ring)
  have hsum := (((hasDerivAt_const x (1 : ℝ)).add hx2).add_const (y ^ 2)).add hx1
  exact (hsum.add_const ((y - 1) ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_pinvDenom_y (x y : ℝ) :
    HasDerivAt (fun t ↦ pinvDenom x t) (2 * (2 * y - 1)) y := by
  simp only [pinvDenom_def]
  have hy2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    have hsq : (fun t : ℝ ↦ t ^ 2) = (fun t : ℝ ↦ t * t) := by ext t; ring
    rw [hsq]
    exact ((hasDerivAt_id y).mul (hasDerivAt_id y)).congr_deriv (by dsimp; ring)
  have hy1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (y - 1)) y := by
    have hsq : (fun t : ℝ ↦ (t - 1) ^ 2) = (fun t : ℝ ↦ (t - 1) * (t - 1)) := by ext t; ring
    have ht : HasDerivAt (fun t : ℝ ↦ t - 1) 1 y := (hasDerivAt_id y).sub_const 1
    rw [hsq]
    exact (ht.mul ht).congr_deriv (by ring)
  have hsum := (((hasDerivAt_const y (1 + x ^ 2)).add hy2).add_const ((x - 1) ^ 2)).add hy1
  exact hsum.congr_deriv (by ring)

private lemma deriv_pinvFlux_x (x y : ℝ) :
    deriv (fun s ↦ pinvExactCoeff s y * deriv (fun r ↦ pinvExactState r y) s) x =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) / pinvDenom x y -
        (2 * Real.pi * (2 * x - 1) * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) /
          (pinvDenom x y) ^ 2 := by
  have hfn :
      (fun s ↦ pinvExactCoeff s y * deriv (fun r ↦ pinvExactState r y) s) =
        (fun s ↦ (pinvDenom s y)⁻¹) *
          (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * y)) := by
    ext s
    simp [pinvExactCoeff_def, deriv_pinvExactState_x]
  rw [hfn]
  have hne : pinvDenom x y ≠ 0 := (pinvDenom_pos x y).ne'
  have ha : HasDerivAt (fun s ↦ (pinvDenom s y)⁻¹)
      (-(2 * (2 * x - 1)) / (pinvDenom x y) ^ 2) x :=
    (hasDerivAt_pinvDenom_x x y).inv hne
  have hu : HasDerivAt (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * y))
      (Real.pi * (-Real.pi * Real.sin (Real.pi * x)) * Real.sin (Real.pi * y)) x :=
    ((hasDerivAt_cos_k_mul Real.pi x).const_mul Real.pi).mul_const (Real.sin (Real.pi * y))
  rw [(ha.mul hu).deriv]
  field_simp [hne]
  ring

private lemma deriv_pinvFlux_y (x y : ℝ) :
    deriv (fun t ↦ pinvExactCoeff x t * deriv (fun r ↦ pinvExactState x r) t) y =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) / pinvDenom x y -
        (2 * Real.pi * (2 * y - 1) * Real.sin (Real.pi * x) * Real.cos (Real.pi * y)) /
          (pinvDenom x y) ^ 2 := by
  have hfn :
      (fun t ↦ pinvExactCoeff x t * deriv (fun r ↦ pinvExactState x r) t) =
        (fun t ↦ (pinvDenom x t)⁻¹) *
          (fun t ↦ Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * t)) := by
    ext t
    simp [pinvExactCoeff_def, deriv_pinvExactState_y]
  rw [hfn]
  have hne : pinvDenom x y ≠ 0 := (pinvDenom_pos x y).ne'
  have ha : HasDerivAt (fun t ↦ (pinvDenom x t)⁻¹)
      (-(2 * (2 * y - 1)) / (pinvDenom x y) ^ 2) y :=
    (hasDerivAt_pinvDenom_y x y).inv hne
  have hu : HasDerivAt (fun t ↦ Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * t))
      ((Real.pi * Real.sin (Real.pi * x)) * (-Real.pi * Real.sin (Real.pi * y))) y :=
    (hasDerivAt_cos_k_mul Real.pi y).const_mul (Real.pi * Real.sin (Real.pi * x))
  rw [(ha.mul hu).deriv]
  field_simp [hne]
  ring

/-- The ground-truth pair `(pinvExactState, pinvExactCoeff)` satisfies the `PInv` PDE everywhere. -/
theorem pinv_exact_solution (x y : ℝ) :
    pinvResidual pinvExactState pinvExactCoeff pinvSource x y = 0 := by
  rw [pinvResidual_def, deriv_pinvFlux_x, deriv_pinvFlux_y, pinvSource_def]
  have hne : pinvDenom x y ≠ 0 := (pinvDenom_pos x y).ne'
  field_simp [hne]
  ring

/-! ### Navier--Stokes Inverse Problem (NSInv) -/

/-- `x`-momentum residual `u_t + β₁ (u u_x + v u_y) + p_x - β₂ (u_{xx} + u_{yy})` for `NSInv`. -/
noncomputable def nsInvMomentumXResidual (β₁ β₂ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  deriv (fun τ ↦ u x y τ) t +
    β₁ * (u x y t * deriv (fun s ↦ u s y t) x + v x y t * deriv (fun r ↦ u x r t) y) +
    deriv (fun s ↦ p s y t) x -
    β₂ * (deriv (fun s ↦ deriv (fun r ↦ u r y t) s) x +
      deriv (fun r ↦ deriv (fun s ↦ u x s t) r) y)

/-- Unfolding lemma for `nsInvMomentumXResidual`. -/
theorem nsInvMomentumXResidual_def (β₁ β₂ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nsInvMomentumXResidual β₁ β₂ u v p x y t =
      deriv (fun τ ↦ u x y τ) t +
        β₁ * (u x y t * deriv (fun s ↦ u s y t) x + v x y t * deriv (fun r ↦ u x r t) y) +
        deriv (fun s ↦ p s y t) x -
        β₂ * (deriv (fun s ↦ deriv (fun r ↦ u r y t) s) x +
          deriv (fun r ↦ deriv (fun s ↦ u x s t) r) y) := by
  unfold nsInvMomentumXResidual; rfl

/-- `y`-momentum residual `v_t + β₁ (u v_x + v v_y) + p_y - β₂ (v_{xx} + v_{yy})` for `NSInv`. -/
noncomputable def nsInvMomentumYResidual (β₁ β₂ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  deriv (fun τ ↦ v x y τ) t +
    β₁ * (u x y t * deriv (fun s ↦ v s y t) x + v x y t * deriv (fun r ↦ v x r t) y) +
    deriv (fun r ↦ p x r t) y -
    β₂ * (deriv (fun s ↦ deriv (fun r ↦ v r y t) s) x +
      deriv (fun r ↦ deriv (fun s ↦ v x s t) r) y)

/-- Unfolding lemma for `nsInvMomentumYResidual`. -/
theorem nsInvMomentumYResidual_def (β₁ β₂ : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nsInvMomentumYResidual β₁ β₂ u v p x y t =
      deriv (fun τ ↦ v x y τ) t +
        β₁ * (u x y t * deriv (fun s ↦ v s y t) x + v x y t * deriv (fun r ↦ v x r t) y) +
        deriv (fun r ↦ p x r t) y -
        β₂ * (deriv (fun s ↦ deriv (fun r ↦ v r y t) s) x +
          deriv (fun r ↦ deriv (fun s ↦ v x s t) r) y) := by
  unfold nsInvMomentumYResidual; rfl

/-- Incompressibility divergence residual `u_x + v_y` for `NSInv`. -/
noncomputable def nsInvDivResidual (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ u s y t) x + deriv (fun r ↦ v x r t) y

/-- Unfolding lemma for `nsInvDivResidual`. -/
theorem nsInvDivResidual_def (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    nsInvDivResidual u v x y t = deriv (fun s ↦ u s y t) x + deriv (fun r ↦ v x r t) y := by
  unfold nsInvDivResidual; rfl

/-- Any uniform velocity `(u₀, v₀)` and uniform pressure `p₀` satisfy all three `NSInv` PDEs. -/
theorem nsInv_const_velocity_zero_pressure (β₁ β₂ u₀ v₀ p₀ x y t : ℝ) :
    nsInvMomentumXResidual β₁ β₂ (fun _ _ _ ↦ u₀) (fun _ _ _ ↦ v₀)
        (fun _ _ _ ↦ p₀) x y t = 0 ∧
      nsInvMomentumYResidual β₁ β₂ (fun _ _ _ ↦ u₀) (fun _ _ _ ↦ v₀)
        (fun _ _ _ ↦ p₀) x y t = 0 ∧
      nsInvDivResidual (fun _ _ _ ↦ u₀) (fun _ _ _ ↦ v₀) x y t = 0 := by
  simp [nsInvMomentumXResidual_def, nsInvMomentumYResidual_def, nsInvDivResidual_def]

/-! ### Heat Inverse Problem (HInv) -/

/-- Ground-truth state `u(x, y, t) = exp(-t) sin(π x) sin(π y)` for `HInv`. -/
noncomputable def hinvExactState (x y t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Unfolding lemma for `hinvExactState`. -/
theorem hinvExactState_def (x y t : ℝ) :
    hinvExactState x y t = Real.exp (-t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by
  unfold hinvExactState; rfl

/-- Ground-truth diffusion coefficient `a(x, y) = 2 + sin(π x) sin(π y)` for `HInv`. -/
noncomputable def hinvExactCoeff (x y : ℝ) : ℝ :=
  2 + Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Unfolding lemma for `hinvExactCoeff`. -/
theorem hinvExactCoeff_def (x y : ℝ) :
    hinvExactCoeff x y = 2 + Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by
  unfold hinvExactCoeff; rfl

/-- Manufactured forcing term `f(x, y, t)` for `HInv`. -/
noncomputable def hinvSource (x y t : ℝ) : ℝ :=
  ((4 * Real.pi ^ 2 - 1) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) +
    Real.pi ^ 2 * (2 * Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 -
      Real.cos (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 -
      Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * y) ^ 2)) * Real.exp (-t)

/-- Unfolding lemma for `hinvSource`. -/
theorem hinvSource_def (x y t : ℝ) :
    hinvSource x y t =
      ((4 * Real.pi ^ 2 - 1) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) +
        Real.pi ^ 2 * (2 * Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 -
          Real.cos (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 -
          Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * y) ^ 2)) * Real.exp (-t) := by
  unfold hinvSource; rfl

/-- Strong-form parabolic residual `u_t - ∇ · (a ∇u) - f` for `HInv`. -/
noncomputable def hinvResidual (u : ℝ → ℝ → ℝ → ℝ) (a : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  deriv (fun τ ↦ u x y τ) t -
    deriv (fun s ↦ a s y * deriv (fun r ↦ u r y t) s) x -
    deriv (fun r ↦ a x r * deriv (fun s ↦ u x s t) r) y - f x y t

/-- Unfolding lemma for `hinvResidual`. -/
theorem hinvResidual_def (u : ℝ → ℝ → ℝ → ℝ) (a : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    hinvResidual u a f x y t =
      deriv (fun τ ↦ u x y τ) t -
        deriv (fun s ↦ a s y * deriv (fun r ↦ u r y t) s) x -
        deriv (fun r ↦ a x r * deriv (fun s ↦ u x s t) r) y - f x y t := by
  unfold hinvResidual; rfl

private lemma deriv_hinvExactState_t (x y t : ℝ) :
    deriv (fun τ ↦ hinvExactState x y τ) t =
      -Real.exp (-t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have h : HasDerivAt (fun τ ↦ hinvExactState x y τ)
      (-Real.exp (-t) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) t := by
    simp only [hinvExactState_def]
    exact (hexp.mul_const _).mul_const _
  exact h.deriv

private lemma deriv_hinvExactState_x (s y t : ℝ) :
    deriv (fun r ↦ hinvExactState r y t) s =
      Real.exp (-t) * (Real.pi * Real.cos (Real.pi * s)) * Real.sin (Real.pi * y) := by
  have h : HasDerivAt (fun r ↦ hinvExactState r y t)
      (Real.exp (-t) * (Real.pi * Real.cos (Real.pi * s)) * Real.sin (Real.pi * y)) s := by
    simp only [hinvExactState_def]
    exact ((hasDerivAt_sin_k_mul Real.pi s).const_mul (Real.exp (-t))).mul_const _
  exact h.deriv

private lemma deriv_hinvExactState_y (x r t : ℝ) :
    deriv (fun s ↦ hinvExactState x s t) r =
      Real.exp (-t) * Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * r)) := by
  have h : HasDerivAt (fun s ↦ hinvExactState x s t)
      (Real.exp (-t) * Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * r))) r := by
    simp only [hinvExactState_def]
    exact (hasDerivAt_sin_k_mul Real.pi r).const_mul (Real.exp (-t) * Real.sin (Real.pi * x))
  exact h.deriv

private lemma deriv_hinvFlux_x (x y t : ℝ) :
    deriv (fun s ↦ hinvExactCoeff s y * deriv (fun r ↦ hinvExactState r y t) s) x =
      (-2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) +
        Real.pi ^ 2 * (Real.cos (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 -
          Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2)) * Real.exp (-t) := by
  have hfn :
      (fun s ↦ hinvExactCoeff s y * deriv (fun r ↦ hinvExactState r y t) s) =
        (fun s ↦ 2 + Real.sin (Real.pi * s) * Real.sin (Real.pi * y)) *
          (fun s ↦
            Real.exp (-t) * (Real.pi * Real.cos (Real.pi * s)) * Real.sin (Real.pi * y)) := by
    ext s
    simp [hinvExactCoeff_def, deriv_hinvExactState_x]
  rw [hfn]
  have ha : HasDerivAt (fun s ↦ 2 + Real.sin (Real.pi * s) * Real.sin (Real.pi * y))
      (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) x := by
    simpa using ((hasDerivAt_sin_k_mul Real.pi x).mul_const (Real.sin (Real.pi * y))).const_add 2
  have hu : HasDerivAt
      (fun s ↦ Real.exp (-t) * (Real.pi * Real.cos (Real.pi * s)) * Real.sin (Real.pi * y))
      (Real.exp (-t) * (Real.pi * (-Real.pi * Real.sin (Real.pi * x))) *
        Real.sin (Real.pi * y)) x :=
    (((hasDerivAt_cos_k_mul Real.pi x).const_mul Real.pi).const_mul (Real.exp (-t))).mul_const _
  rw [(ha.mul hu).deriv]
  ring

private lemma deriv_hinvFlux_y (x y t : ℝ) :
    deriv (fun r ↦ hinvExactCoeff x r * deriv (fun s ↦ hinvExactState x s t) r) y =
      (-2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) +
        Real.pi ^ 2 * (Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * y) ^ 2 -
          Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2)) * Real.exp (-t) := by
  have hfn :
      (fun r ↦ hinvExactCoeff x r * deriv (fun s ↦ hinvExactState x s t) r) =
        (fun r ↦ 2 + Real.sin (Real.pi * x) * Real.sin (Real.pi * r)) *
          (fun r ↦
            Real.exp (-t) * Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * r))) := by
    ext r
    simp [hinvExactCoeff_def, deriv_hinvExactState_y]
  rw [hfn]
  have ha : HasDerivAt (fun r ↦ 2 + Real.sin (Real.pi * x) * Real.sin (Real.pi * r))
      (Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * y))) y := by
    simpa using ((hasDerivAt_sin_k_mul Real.pi y).const_mul (Real.sin (Real.pi * x))).const_add 2
  have hu : HasDerivAt
      (fun r ↦ Real.exp (-t) * Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * r)))
      ((Real.exp (-t) * Real.sin (Real.pi * x)) * (Real.pi * (-Real.pi * Real.sin (Real.pi * y))))
      y :=
    ((hasDerivAt_cos_k_mul Real.pi y).const_mul Real.pi).const_mul
      (Real.exp (-t) * Real.sin (Real.pi * x))
  rw [(ha.mul hu).deriv]
  ring

/-- The ground-truth pair `(hinvExactState, hinvExactCoeff)` satisfies the `HInv` PDE everywhere. -/
theorem hinv_exact_solution (x y t : ℝ) :
    hinvResidual hinvExactState hinvExactCoeff hinvSource x y t = 0 := by
  rw [hinvResidual_def, deriv_hinvExactState_t, deriv_hinvFlux_x, deriv_hinvFlux_y,
    hinvSource_def]
  ring

/-- The `HInv` diffusion coefficient equals `2` along the boundary `∂([-1, 1]²)`. -/
theorem hinv_coeff_boundary {x y : ℝ} (h : x = -1 ∨ x = 1 ∨ y = -1 ∨ y = 1) :
    hinvExactCoeff x y = 2 := by
  rw [hinvExactCoeff_def]
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-! ### Burgers Inverse Problem (BInv) -/

/-- Traveling-wave exact solution `u(x, t) = 0.5 - 0.5 tanh(2.5 (x - 0.5 t))` for `BInv`. -/
noncomputable def binvExactState (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t))

/-- Unfolding lemma for `binvExactState`. -/
theorem binvExactState_def (x t : ℝ) :
    binvExactState x t =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) := by
  unfold binvExactState; rfl

/-- Strong-form viscous Burgers residual `u_t + u u_x - ν u_{xx}` for `BInv`. -/
noncomputable def binvResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ u x τ) t + u x t * deriv (fun s ↦ u s t) x -
    ν * deriv (fun s ↦ deriv (fun r ↦ u r t) s) x

/-- Unfolding lemma for `binvResidual`. -/
theorem binvResidual_def (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    binvResidual ν u x t =
      deriv (fun τ ↦ u x τ) t + u x t * deriv (fun s ↦ u s t) x -
        ν * deriv (fun s ↦ deriv (fun r ↦ u r t) s) x := by
  unfold binvResidual; rfl

private lemma hasDerivAt_tanh_real (z : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  have hcosh : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have hdiv : HasDerivAt (Real.sinh / Real.cosh)
      ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z :=
    (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hcosh
  have hfn : Real.sinh / Real.cosh = Real.tanh := by
    ext w
    exact (Real.tanh_eq_sinh_div_cosh w).symm
  rw [hfn] at hdiv
  refine hdiv.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]

private lemma deriv_binvExactState_t (x t : ℝ) :
    deriv (fun τ ↦ binvExactState x τ) t =
      (5 / 8 : ℝ) * (1 - Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 2) := by
  have harg : HasDerivAt (fun τ : ℝ ↦ (5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * τ)) (-5 / 4 : ℝ) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x - (1 / 2 : ℝ) * τ) (-(1 / 2 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).const_sub x
    exact (h1.const_mul (5 / 2 : ℝ)).congr_deriv (by ring)
  have h : HasDerivAt (fun τ ↦ binvExactState x τ)
      ((5 / 8 : ℝ) * (1 - Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 2)) t := by
    simp only [binvExactState_def]
    exact (((hasDerivAt_tanh_real _).comp t harg).const_mul (1 / 2 : ℝ)).const_sub
      (1 / 2 : ℝ) |>.congr_deriv (by ring)
  exact h.deriv

private lemma deriv_binvExactState_x (s t : ℝ) :
    deriv (fun r ↦ binvExactState r t) s =
      -(5 / 4 : ℝ) * (1 - Real.tanh ((5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)) ^ 2) := by
  have harg : HasDerivAt (fun r : ℝ ↦ (5 / 2 : ℝ) * (r - (1 / 2 : ℝ) * t)) (5 / 2 : ℝ) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - (1 / 2 : ℝ) * t) 1 s :=
      (hasDerivAt_id s).sub_const ((1 / 2 : ℝ) * t)
    simpa using h1.const_mul (5 / 2 : ℝ)
  have h : HasDerivAt (fun r ↦ binvExactState r t)
      (-(5 / 4 : ℝ) * (1 - Real.tanh ((5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)) ^ 2)) s := by
    simp only [binvExactState_def]
    exact (((hasDerivAt_tanh_real _).comp s harg).const_mul (1 / 2 : ℝ)).const_sub
      (1 / 2 : ℝ) |>.congr_deriv (by ring)
  exact h.deriv

private lemma deriv2_binvExactState_x (x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ binvExactState r t) s) x =
      (25 / 4 : ℝ) * Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) *
        (1 - Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 2) := by
  have hfn : (fun s ↦ deriv (fun r ↦ binvExactState r t) s) =
      (fun s ↦ -(5 / 4 : ℝ) * (1 - Real.tanh ((5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)) ^ 2)) := by
    ext s
    exact deriv_binvExactState_x s t
  rw [hfn]
  have harg : HasDerivAt (fun s : ℝ ↦ (5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)) (5 / 2 : ℝ) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * t) 1 x :=
      (hasDerivAt_id x).sub_const ((1 / 2 : ℝ) * t)
    simpa using h1.const_mul (5 / 2 : ℝ)
  have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh ((5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)))
      ((1 - Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 2) * (5 / 2 : ℝ)) x :=
    (hasDerivAt_tanh_real _).comp x harg
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.tanh ((5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)) ^ 2)
      (2 * Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 1 *
        ((1 - Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 2) * (5 / 2 : ℝ))) x :=
    htanh.pow 2
  have hfull : HasDerivAt
      (fun s : ℝ ↦ -(5 / 4 : ℝ) * (1 - Real.tanh ((5 / 2 : ℝ) * (s - (1 / 2 : ℝ) * t)) ^ 2))
      ((25 / 4 : ℝ) * Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) *
        (1 - Real.tanh ((5 / 2 : ℝ) * (x - (1 / 2 : ℝ) * t)) ^ 2)) x :=
    ((hsq.const_sub (1 : ℝ)).const_mul (-(5 / 4 : ℝ))).congr_deriv (by ring)
  exact hfull.deriv

/-- `binvExactState` satisfies the 1D viscous Burgers equation with viscosity `ν = 1 / 10`. -/
theorem binv_exact_solution (x t : ℝ) :
    binvResidual (1 / 10 : ℝ) binvExactState x t = 0 := by
  rw [binvResidual_def, deriv_binvExactState_t, deriv_binvExactState_x, deriv2_binvExactState_x,
    binvExactState_def]
  ring

/-- Initial profile `u(x, 0) = 0.5 - 0.5 tanh(2.5 x)` for `BInv`. -/
theorem binvExactState_initial (x : ℝ) :
    binvExactState x 0 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((5 / 2 : ℝ) * x) := by
  rw [binvExactState_def]
  ring_nf

/-- Left Dirichlet boundary value `u(-1, t)` for `BInv`. -/
theorem binvExactState_left (t : ℝ) :
    binvExactState (-1) t =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((5 / 2 : ℝ) * (-1 - (1 / 2 : ℝ) * t)) := by
  rw [binvExactState_def]

/-- Right Dirichlet boundary value `u(1, t)` for `BInv`. -/
theorem binvExactState_right (t : ℝ) :
    binvExactState 1 t =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((5 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * t)) := by
  rw [binvExactState_def]

/-! ### One-Dimensional Wave Inverse Problem (WInv) -/

/-- Standing-wave exact solution `u(x, t) = sin(π x) cos(c π t) + (1/2) sin(4 π x) cos(4 c π t)`. -/
noncomputable def winvExactState (c x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.cos (c * Real.pi * t) +
    (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * t)

/-- Unfolding lemma for `winvExactState`. -/
theorem winvExactState_def (c x t : ℝ) :
    winvExactState c x t =
      Real.sin (Real.pi * x) * Real.cos (c * Real.pi * t) +
        (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * t) := by
  unfold winvExactState; rfl

/-- Strong-form 1D wave residual `u_{tt} - c² u_{xx}` for `WInv`. -/
noncomputable def winvResidual (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ deriv (fun s ↦ u x s) τ) t -
    c ^ 2 * deriv (fun s ↦ deriv (fun r ↦ u r t) s) x

/-- Unfolding lemma for `winvResidual`. -/
theorem winvResidual_def (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    winvResidual c u x t =
      deriv (fun τ ↦ deriv (fun s ↦ u x s) τ) t -
        c ^ 2 * deriv (fun s ↦ deriv (fun r ↦ u r t) s) x := by
  unfold winvResidual; rfl

private lemma deriv_winvExactState_t (c x τ : ℝ) :
    deriv (fun s ↦ winvExactState c x s) τ =
      -(c * Real.pi) * Real.sin (Real.pi * x) * Real.sin (c * Real.pi * τ) -
        2 * c * Real.pi * Real.sin (4 * Real.pi * x) * Real.sin (4 * c * Real.pi * τ) := by
  have h1 : HasDerivAt (fun s ↦ Real.sin (Real.pi * x) * Real.cos (c * Real.pi * s))
      (Real.sin (Real.pi * x) * (-(c * Real.pi) * Real.sin (c * Real.pi * τ))) τ :=
    (hasDerivAt_cos_k_mul (c * Real.pi) τ).const_mul (Real.sin (Real.pi * x))
  have h2 : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * s))
      (((1 / 2 : ℝ) * Real.sin (4 * Real.pi * x)) *
        (-(4 * c * Real.pi) * Real.sin (4 * c * Real.pi * τ))) τ :=
    (hasDerivAt_cos_k_mul (4 * c * Real.pi) τ).const_mul ((1 / 2 : ℝ) * Real.sin (4 * Real.pi * x))
  have h : HasDerivAt (fun s ↦ winvExactState c x s)
      (-(c * Real.pi) * Real.sin (Real.pi * x) * Real.sin (c * Real.pi * τ) -
        2 * c * Real.pi * Real.sin (4 * Real.pi * x) * Real.sin (4 * c * Real.pi * τ)) τ := by
    simp only [winvExactState_def]
    exact (h1.add h2).congr_deriv (by ring)
  exact h.deriv

private lemma deriv2_winvExactState_t (c x t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ winvExactState c x s) τ) t =
      -(c ^ 2 * Real.pi ^ 2) * Real.sin (Real.pi * x) * Real.cos (c * Real.pi * t) -
        8 * c ^ 2 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * t) := by
  have hfn : (fun τ ↦ deriv (fun s ↦ winvExactState c x s) τ) =
      (fun τ ↦ -(c * Real.pi) * Real.sin (Real.pi * x) * Real.sin (c * Real.pi * τ) -
        2 * c * Real.pi * Real.sin (4 * Real.pi * x) * Real.sin (4 * c * Real.pi * τ)) := by
    ext τ
    exact deriv_winvExactState_t c x τ
  rw [hfn]
  have h1 : HasDerivAt
      (fun τ ↦ -(c * Real.pi) * Real.sin (Real.pi * x) * Real.sin (c * Real.pi * τ))
      ((-(c * Real.pi) * Real.sin (Real.pi * x)) * (c * Real.pi * Real.cos (c * Real.pi * t))) t :=
    (hasDerivAt_sin_k_mul (c * Real.pi) t).const_mul (-(c * Real.pi) * Real.sin (Real.pi * x))
  have h2 : HasDerivAt
      (fun τ ↦ 2 * c * Real.pi * Real.sin (4 * Real.pi * x) * Real.sin (4 * c * Real.pi * τ))
      ((2 * c * Real.pi * Real.sin (4 * Real.pi * x)) *
        (4 * c * Real.pi * Real.cos (4 * c * Real.pi * t))) t :=
    (hasDerivAt_sin_k_mul (4 * c * Real.pi) t).const_mul
      (2 * c * Real.pi * Real.sin (4 * Real.pi * x))
  have h : HasDerivAt
      (fun τ ↦ -(c * Real.pi) * Real.sin (Real.pi * x) * Real.sin (c * Real.pi * τ) -
        2 * c * Real.pi * Real.sin (4 * Real.pi * x) * Real.sin (4 * c * Real.pi * τ))
      (-(c ^ 2 * Real.pi ^ 2) * Real.sin (Real.pi * x) * Real.cos (c * Real.pi * t) -
        8 * c ^ 2 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * t)) t :=
    (h1.sub h2).congr_deriv (by ring)
  exact h.deriv

private lemma deriv_winvExactState_x (c s t : ℝ) :
    deriv (fun r ↦ winvExactState c r t) s =
      Real.pi * Real.cos (Real.pi * s) * Real.cos (c * Real.pi * t) +
        2 * Real.pi * Real.cos (4 * Real.pi * s) * Real.cos (4 * c * Real.pi * t) := by
  have h1 : HasDerivAt (fun r ↦ Real.sin (Real.pi * r) * Real.cos (c * Real.pi * t))
      ((Real.pi * Real.cos (Real.pi * s)) * Real.cos (c * Real.pi * t)) s :=
    (hasDerivAt_sin_k_mul Real.pi s).mul_const (Real.cos (c * Real.pi * t))
  have h2 : HasDerivAt
      (fun r ↦ (1 / 2 : ℝ) * Real.sin (4 * Real.pi * r) * Real.cos (4 * c * Real.pi * t))
      (((1 / 2 : ℝ) * (4 * Real.pi * Real.cos (4 * Real.pi * s))) *
        Real.cos (4 * c * Real.pi * t)) s :=
    ((hasDerivAt_sin_k_mul (4 * Real.pi) s).const_mul (1 / 2 : ℝ)).mul_const
      (Real.cos (4 * c * Real.pi * t))
  have h : HasDerivAt (fun r ↦ winvExactState c r t)
      (Real.pi * Real.cos (Real.pi * s) * Real.cos (c * Real.pi * t) +
        2 * Real.pi * Real.cos (4 * Real.pi * s) * Real.cos (4 * c * Real.pi * t)) s := by
    simp only [winvExactState_def]
    exact (h1.add h2).congr_deriv (by ring)
  exact h.deriv

private lemma deriv2_winvExactState_x (c x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ winvExactState c r t) s) x =
      -(Real.pi ^ 2) * Real.sin (Real.pi * x) * Real.cos (c * Real.pi * t) -
        8 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * t) := by
  have hfn : (fun s ↦ deriv (fun r ↦ winvExactState c r t) s) =
      (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.cos (c * Real.pi * t) +
        2 * Real.pi * Real.cos (4 * Real.pi * s) * Real.cos (4 * c * Real.pi * t)) := by
    ext s
    exact deriv_winvExactState_x c s t
  rw [hfn]
  have h1 : HasDerivAt
      (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.cos (c * Real.pi * t))
      ((Real.pi * (-Real.pi * Real.sin (Real.pi * x))) * Real.cos (c * Real.pi * t)) x :=
    ((hasDerivAt_cos_k_mul Real.pi x).const_mul Real.pi).mul_const (Real.cos (c * Real.pi * t))
  have h2 : HasDerivAt
      (fun s ↦ 2 * Real.pi * Real.cos (4 * Real.pi * s) * Real.cos (4 * c * Real.pi * t))
      ((2 * Real.pi * (-(4 * Real.pi) * Real.sin (4 * Real.pi * x))) *
        Real.cos (4 * c * Real.pi * t)) x :=
    ((hasDerivAt_cos_k_mul (4 * Real.pi) x).const_mul (2 * Real.pi)).mul_const
      (Real.cos (4 * c * Real.pi * t))
  have h : HasDerivAt
      (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.cos (c * Real.pi * t) +
        2 * Real.pi * Real.cos (4 * Real.pi * s) * Real.cos (4 * c * Real.pi * t))
      (-(Real.pi ^ 2) * Real.sin (Real.pi * x) * Real.cos (c * Real.pi * t) -
        8 * Real.pi ^ 2 * Real.sin (4 * Real.pi * x) * Real.cos (4 * c * Real.pi * t)) x :=
    (h1.add h2).congr_deriv (by ring)
  exact h.deriv

/-- `winvExactState c` satisfies the 1D wave equation `u_{tt} - c² u_{xx} = 0` for all `c`. -/
theorem winv_exact_solution (c x t : ℝ) :
    winvResidual c (winvExactState c) x t = 0 := by
  rw [winvResidual_def, deriv2_winvExactState_t, deriv2_winvExactState_x]
  ring

/-- Initial displacement `u(x, 0) = sin(π x) + (1/2) sin(4 π x)` for `WInv`. -/
theorem winvExactState_initial (c x : ℝ) :
    winvExactState c x 0 = Real.sin (Real.pi * x) + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) := by
  simp [winvExactState_def]

/-- Zero initial velocity `u_t(x, 0) = 0` for `WInv`. -/
theorem winvExactState_initial_vel (c x : ℝ) :
    deriv (fun τ ↦ winvExactState c x τ) 0 = 0 := by
  simp [deriv_winvExactState_t]

/-- Left homogeneous Dirichlet boundary condition `u(0, t) = 0` for `WInv`. -/
theorem winvExactState_left (c t : ℝ) : winvExactState c 0 t = 0 := by
  simp [winvExactState_def]

/-- Right homogeneous Dirichlet boundary condition `u(1, t) = 0` for `WInv`. -/
theorem winvExactState_right (c t : ℝ) : winvExactState c 1 t = 0 := by
  have h4 : Real.sin (4 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  simp [winvExactState_def, h4]

end Papers.arxiv_2609_15536

end
