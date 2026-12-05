module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Zaupa, Mikael Johansson, "An
   Adaptive Multi-Parameter ADMM Algorithm for Embedded MPC", arXiv:2609.12992 (v1),
   https://arxiv.org/abs/2609.12992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_12992.AdaptivePenalty

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Calculus.Gradient

/-!
# Post-Identification Optimality Slicing, Averaged Hessian Calculus, and Error Recursion

This module formalizes the first part of the proof of Theorem 1
(`\label{thm:superlinear_convergence}`, Eqs. `(18)`–`(23)`, lines 408–481) from
`arXiv:2609.12992v1`:

1. **Active and Inactive Coordinate Slicing**: Orthogonal projections `activeSlice`
   ($v_{\mathbb{A}}$) and `inactiveSlice` ($v_{\mathbb{I}}$) onto the active and inactive index
   sets $\mathbb{A}$ and $\mathbb{I}$, Pythagorean decomposition
   $\|v\|^2 = \|v_{\mathbb{A}}\|^2 + \|v_{\mathbb{I}}\|^2$, and commutation with `diagSmul`.
2. **First-Order Optimality and Sliced Gradient-Error Identity (Eqs. `(18)`–`(21)`)**:
   - Derivation of the $w$-update stationarity condition
     $\nabla f(w^{(k+1)}) + y^{(k)} + \rho^{(k)} (w^{(k+1)} - z^{(k)}) = 0$
     (`\label{eq:w_optimality}`) from `IsAdmmWUpdate`.
   - Active/inactive slicing Eq. `(19)` (`\label{eq:w_opt_manipulation_1}`) and active dual
     stationarity $\nabla_{w_{\mathbb{A}}} f(w^{(k+1)}) + y_{\mathbb{A}}^{(k+1)} = 0$ in Eq. `(20)`
     (`\label{eq:w_opt_manipulation_2}`).
   - Combined gradient-error relation Eq. `(21)` (`\label{eq:gradients_errors}`):
     $\nabla f(w^{(k+1)}) + \rho^{(k)} e^{(k+1)} =
     (\nabla_{w_{\mathbb{A}}} f(w^{(k)}), \rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)})$.
3. **Averaged Hessian $H^{(k)}$, Spectral Bounds Eq. `(22)`, and Error Recursion Eq. `(23)`**:
   - Fundamental Theorem of Calculus along the line segment
     $\tau \mapsto \tau w^\star + (1 - \tau) w^{(k)}$ in $\mathcal{N} = \overline{B}(w^\star, r)$:
     $\nabla f(w^{(k)}) = \nabla f(w^\star) + H^{(k)} e^{(k)}$ where
     $H^{(k)} = \int_0^1 \nabla^2 f(\tau w^\star + (1 - \tau) w^{(k)})\, d\tau$.
   - Uniform spectral bounds $m_{\min} I \preceq H^{(k)} \preceq M_{\max} I$ with
     $0 < m_{\min} < M_{\max}$ (`\label{eq:H_bounds}`) derived from $\mathcal{C}^2$ regularity and
     pointwise positive-definiteness $\nabla^2 f(w) \succ 0$ on the compact closed ball
     $\mathcal{N}$.
   - Block decomposition $H_{\mathbb{A},\mathbb{A}}^{(k)}, H_{\mathbb{A},\mathbb{I}}^{(k)},
     H_{\mathbb{I},\mathbb{A}}^{(k)}, H_{\mathbb{I},\mathbb{I}}^{(k)}$ and cancellation of
     $\nabla f(w^\star)$ yielding the error recursion Eq. `(23)` (`\label{eq:error_recursion}`).

## Main declarations

- `Papers.«arxiv-2609.12992».activeSlice`, `Papers.«arxiv-2609.12992».inactiveSlice`,
  `Papers.«arxiv-2609.12992».activeSlice_add_inactiveSlice`,
  `Papers.«arxiv-2609.12992».norm_sq_eq_activeSlice_add_inactiveSlice`.
- `Papers.«arxiv-2609.12992».admmPrimalError`,
  `Papers.«arxiv-2609.12992».admmWUpdate_first_order_optimality`,
  `Papers.«arxiv-2609.12992».w_opt_manipulation_1`,
  `Papers.«arxiv-2609.12992».w_opt_manipulation_2`,
  `Papers.«arxiv-2609.12992».gradients_errors_relation`.
- `Papers.«arxiv-2609.12992».averagedHessian`,
  `Papers.«arxiv-2609.12992».gradient_eq_add_averagedHessian`,
  `Papers.«arxiv-2609.12992».averagedHessian_isSymmetric`,
  `Papers.«arxiv-2609.12992».exists_averagedHessian_spectral_bounds`,
  `Papers.«arxiv-2609.12992».hessianBlockAA`, `Papers.«arxiv-2609.12992».hessianBlockAI`,
  `Papers.«arxiv-2609.12992».hessianBlockIA`, `Papers.«arxiv-2609.12992».hessianBlockII`,
  `Papers.«arxiv-2609.12992».admm_error_recursion`,
  `Papers.«arxiv-2609.12992».admm_error_recursion_active`,
  `Papers.«arxiv-2609.12992».admm_error_recursion_inactive`.

## Source correspondence

- `main.tex`, lines 411–443 (`\label{eq:w_optimality}`,
  `\label{eq:w_opt_manipulation_1}`, `\label{eq:w_opt_manipulation_2}`,
  `\label{eq:gradients_errors}`): `admmWUpdate_first_order_optimality`, `w_opt_manipulation_1`,
  `w_opt_manipulation_2`, `gradients_errors_relation`.
- `main.tex`, lines 444–481 (Eq. `(22a)`, `\label{eq:H_bounds}`,
  `\label{eq:error_recursion}`): `averagedHessian`, `gradient_eq_add_averagedHessian`,
  `exists_averagedHessian_spectral_bounds`, `admm_error_recursion`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12992

open Filter Matrix MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

/-! ### Active and Inactive Coordinate Slicing ($\mathbb{A}$ and $\mathbb{I}$) -/

section ActiveInactiveSlicing

variable {m : Type*}

/-- Orthogonal coordinate projection $v_{\mathbb{A}}$ onto the active constraint set
$\mathbb{A} = \{i \mid y_i^\star \neq 0\}$ (lines 416–425). -/
noncomputable def activeSlice (yStar v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ if yStar i ≠ 0 then v i else 0)

theorem activeSlice_def (yStar v : EuclideanSpace ℝ m) :
    activeSlice yStar v = WithLp.toLp 2 (fun i ↦ if yStar i ≠ 0 then v i else 0) :=
  rfl

@[simp, grind =]
theorem activeSlice_apply (yStar v : EuclideanSpace ℝ m) (i : m) :
    activeSlice yStar v i = if yStar i ≠ 0 then v i else 0 :=
  rfl

theorem activeSlice_apply_of_active {yStar : EuclideanSpace ℝ m} (v : EuclideanSpace ℝ m)
    {i : m} (hi : i ∈ activeSet yStar) :
    activeSlice yStar v i = v i := by
  simp [mem_activeSet_iff.mp hi]

theorem activeSlice_apply_of_inactive {yStar : EuclideanSpace ℝ m} (v : EuclideanSpace ℝ m)
    {i : m} (hi : i ∈ inactiveSet yStar) :
    activeSlice yStar v i = 0 := by
  simp [mem_inactiveSet_iff.mp hi]

@[simp, grind =]
theorem activeSlice_zero (yStar : EuclideanSpace ℝ m) :
    activeSlice yStar 0 = 0 := by
  ext i; simp

theorem activeSlice_add (yStar u v : EuclideanSpace ℝ m) :
    activeSlice yStar (u + v) = activeSlice yStar u + activeSlice yStar v := by
  ext i; by_cases h : yStar i ≠ 0 <;> simp [h]

theorem activeSlice_sub (yStar u v : EuclideanSpace ℝ m) :
    activeSlice yStar (u - v) = activeSlice yStar u - activeSlice yStar v := by
  ext i; by_cases h : yStar i ≠ 0 <;> simp [h]

theorem activeSlice_smul (yStar : EuclideanSpace ℝ m) (c : ℝ) (v : EuclideanSpace ℝ m) :
    activeSlice yStar (c • v) = c • activeSlice yStar v := by
  ext i; by_cases h : yStar i ≠ 0 <;> simp [h]

@[simp, grind =]
theorem activeSlice_idem (yStar v : EuclideanSpace ℝ m) :
    activeSlice yStar (activeSlice yStar v) = activeSlice yStar v := by
  ext i; by_cases h : yStar i ≠ 0 <;> simp [h]

theorem activeSlice_diagSmul (yStar : EuclideanSpace ℝ m) (ρ : m → ℝ) (v : EuclideanSpace ℝ m) :
    activeSlice yStar (diagSmul ρ v) = diagSmul ρ (activeSlice yStar v) := by
  ext i; by_cases h : yStar i ≠ 0 <;> simp [h]

/-- Orthogonal coordinate projection $v_{\mathbb{I}}$ onto the inactive constraint set
$\mathbb{I} = \{i \mid y_i^\star = 0\}$ (lines 416–425). -/
noncomputable def inactiveSlice (yStar v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ if yStar i = 0 then v i else 0)

theorem inactiveSlice_def (yStar v : EuclideanSpace ℝ m) :
    inactiveSlice yStar v = WithLp.toLp 2 (fun i ↦ if yStar i = 0 then v i else 0) :=
  rfl

@[simp, grind =]
theorem inactiveSlice_apply (yStar v : EuclideanSpace ℝ m) (i : m) :
    inactiveSlice yStar v i = if yStar i = 0 then v i else 0 :=
  rfl

theorem inactiveSlice_apply_of_inactive {yStar : EuclideanSpace ℝ m} (v : EuclideanSpace ℝ m)
    {i : m} (hi : i ∈ inactiveSet yStar) :
    inactiveSlice yStar v i = v i := by
  simp [mem_inactiveSet_iff.mp hi]

theorem inactiveSlice_apply_of_active {yStar : EuclideanSpace ℝ m} (v : EuclideanSpace ℝ m)
    {i : m} (hi : i ∈ activeSet yStar) :
    inactiveSlice yStar v i = 0 := by
  simp [mem_activeSet_iff.mp hi]

@[simp, grind =]
theorem inactiveSlice_zero (yStar : EuclideanSpace ℝ m) :
    inactiveSlice yStar 0 = 0 := by
  ext i; simp

theorem inactiveSlice_add (yStar u v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (u + v) = inactiveSlice yStar u + inactiveSlice yStar v := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

theorem inactiveSlice_sub (yStar u v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (u - v) = inactiveSlice yStar u - inactiveSlice yStar v := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

theorem inactiveSlice_smul (yStar : EuclideanSpace ℝ m) (c : ℝ) (v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (c • v) = c • inactiveSlice yStar v := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

@[simp, grind =]
theorem inactiveSlice_idem (yStar v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (inactiveSlice yStar v) = inactiveSlice yStar v := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

@[simp, grind =]
theorem activeSlice_inactiveSlice (yStar v : EuclideanSpace ℝ m) :
    activeSlice yStar (inactiveSlice yStar v) = 0 := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

@[simp, grind =]
theorem inactiveSlice_activeSlice (yStar v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (activeSlice yStar v) = 0 := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

theorem inactiveSlice_diagSmul (yStar : EuclideanSpace ℝ m) (ρ : m → ℝ) (v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (diagSmul ρ v) = diagSmul ρ (inactiveSlice yStar v) := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

/-- Direct-sum decomposition $v = v_{\mathbb{A}} + v_{\mathbb{I}}$. -/
theorem activeSlice_add_inactiveSlice (yStar v : EuclideanSpace ℝ m) :
    activeSlice yStar v + inactiveSlice yStar v = v := by
  ext i; by_cases h : yStar i = 0 <;> simp [h]

/-- Orthogonality $\langle u_{\mathbb{A}}, v_{\mathbb{I}} \rangle = 0$ of active and inactive
slices. -/
theorem inner_activeSlice_inactiveSlice [Fintype m] (yStar u v : EuclideanSpace ℝ m) :
    ⟪activeSlice yStar u, inactiveSlice yStar v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h : yStar i = 0 <;> simp [h]

/-- Symmetry of `activeSlice` with respect to the Euclidean inner product:
$\langle u_{\mathbb{A}}, v \rangle = \langle u_{\mathbb{A}}, v_{\mathbb{A}} \rangle =
\langle u, v_{\mathbb{A}} \rangle$. -/
theorem inner_activeSlice_left [Fintype m] (yStar u v : EuclideanSpace ℝ m) :
    ⟪activeSlice yStar u, v⟫_ℝ = ⟪activeSlice yStar u, activeSlice yStar v⟫_ℝ := by
  conv_lhs => rw [← activeSlice_add_inactiveSlice yStar v]
  rw [inner_add_right, inner_activeSlice_inactiveSlice, add_zero]

theorem inner_activeSlice_right [Fintype m] (yStar u v : EuclideanSpace ℝ m) :
    ⟪u, activeSlice yStar v⟫_ℝ = ⟪activeSlice yStar u, activeSlice yStar v⟫_ℝ := by
  rw [real_inner_comm, inner_activeSlice_left, real_inner_comm]

theorem inner_inactiveSlice_left [Fintype m] (yStar u v : EuclideanSpace ℝ m) :
    ⟪inactiveSlice yStar u, v⟫_ℝ = ⟪inactiveSlice yStar u, inactiveSlice yStar v⟫_ℝ := by
  conv_lhs => rw [← activeSlice_add_inactiveSlice yStar v]
  have h0 : ⟪inactiveSlice yStar u, activeSlice yStar v⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_activeSlice_inactiveSlice]
  rw [inner_add_right, h0, zero_add]

theorem inner_inactiveSlice_right [Fintype m] (yStar u v : EuclideanSpace ℝ m) :
    ⟪u, inactiveSlice yStar v⟫_ℝ = ⟪inactiveSlice yStar u, inactiveSlice yStar v⟫_ℝ := by
  rw [real_inner_comm, inner_inactiveSlice_left, real_inner_comm]

/-- Pythagorean decomposition $\|v\|^2 = \|v_{\mathbb{A}}\|^2 + \|v_{\mathbb{I}}\|^2$. -/
theorem norm_sq_eq_activeSlice_add_inactiveSlice [Fintype m] (yStar v : EuclideanSpace ℝ m) :
    ‖v‖ ^ 2 = ‖activeSlice yStar v‖ ^ 2 + ‖inactiveSlice yStar v‖ ^ 2 := by
  conv_lhs => rw [← activeSlice_add_inactiveSlice yStar v]
  rw [norm_add_sq_real, inner_activeSlice_inactiveSlice, mul_zero, add_zero]

theorem norm_activeSlice_le [Fintype m] (yStar v : EuclideanSpace ℝ m) :
    ‖activeSlice yStar v‖ ≤ ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_eq_activeSlice_add_inactiveSlice yStar v]
  linarith [sq_nonneg ‖inactiveSlice yStar v‖]

theorem norm_inactiveSlice_le [Fintype m] (yStar v : EuclideanSpace ℝ m) :
    ‖inactiveSlice yStar v‖ ≤ ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_eq_activeSlice_add_inactiveSlice yStar v]
  linarith [sq_nonneg ‖activeSlice yStar v‖]

theorem norm_le_activeSlice_add_inactiveSlice [Fintype m] (yStar v : EuclideanSpace ℝ m) :
    ‖v‖ ≤ ‖activeSlice yStar v‖ + ‖inactiveSlice yStar v‖ := by
  conv_lhs => rw [← activeSlice_add_inactiveSlice yStar v]
  exact norm_add_le _ _

end ActiveInactiveSlicing

/-! ### First-Order Optimality and Sliced Gradient-Error Identity (Eqs. `(18)`–`(21)`) -/

section OptimalitySlicing

variable {m : Type*}

/-- Primal error vector $e^{(k)} = w^{(k)} - w^\star$ (line 435). -/
noncomputable def admmPrimalError (wStar w : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  w - wStar

theorem admmPrimalError_def (wStar w : EuclideanSpace ℝ m) :
    admmPrimalError wStar w = w - wStar :=
  rfl

@[simp, grind =]
theorem admmPrimalError_apply (wStar w : EuclideanSpace ℝ m) (i : m) :
    admmPrimalError wStar w i = w i - wStar i :=
  rfl

@[simp, grind =]
theorem admmPrimalError_self (wStar : EuclideanSpace ℝ m) :
    admmPrimalError wStar wStar = 0 :=
  sub_self wStar

/-- Gradient of the quadratic penalty term
$w \mapsto \frac{1}{2} \|w - z + \rho^{-1} y\|_\rho^2$ with $G = I$: at every $w$, the penalty
term has gradient $y + \rho (w - z)$. -/
theorem hasGradientAt_diagWeightedNormSq_id [Fintype m] [DecidableEq m]
    {ρ : m → ℝ} (hρ : ∀ i, ρ i ≠ 0) (z y w : EuclideanSpace ℝ m) :
    HasGradientAt
      (fun u : EuclideanSpace ℝ m ↦
        (1 / 2) * diagWeightedNormSq ρ
          (WithLp.toLp 2 ((1 : Matrix m m ℝ) *ᵥ u.ofLp) - z + invDiagSmul ρ y))
      (y + diagSmul ρ (w - z)) w := by
  have hfun :
      (fun u : EuclideanSpace ℝ m ↦
        (1 / 2) * diagWeightedNormSq ρ
          (WithLp.toLp 2 ((1 : Matrix m m ℝ) *ᵥ u.ofLp) - z + invDiagSmul ρ y)) =
      ∑ i : m,
        fun u : EuclideanSpace ℝ m ↦
          ((ρ i / 2) * (u i - z i) ^ 2 + y i * (u i - z i) +
            (1 / 2) * ρ i * ((ρ i)⁻¹ * y i) ^ 2) := by
    ext u
    rw [Finset.sum_apply, diagWeightedNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hρ i
    simp only [one_mulVec, PiLp.add_apply, PiLp.sub_apply, invDiagSmul_apply]
    field_simp [hi]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  let L : m → EuclideanSpace ℝ m →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hcoord : ∀ i : m,
      HasFDerivAt
        (fun u : EuclideanSpace ℝ m ↦
          (ρ i / 2) * (u i - z i) ^ 2 + y i * (u i - z i) +
            (1 / 2) * ρ i * ((ρ i)⁻¹ * y i) ^ 2)
        ((y i + ρ i * (w i - z i)) • L i) w := fun i ↦ by
    have hL : HasFDerivAt (fun u : EuclideanSpace ℝ m ↦ u i - z i) (L i) w :=
      (L i).hasFDerivAt.sub_const (z i)
    have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ m ↦ (u i - z i) ^ 2)
        ((2 * (w i - z i)) • L i) w := by
      have hmul :
          HasFDerivAt (fun u : EuclideanSpace ℝ m ↦ (u i - z i) * (u i - z i))
            ((w i - z i) • L i + (w i - z i) • L i) w :=
        hL.mul hL
      simp only [sq]
      refine hmul.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have h1 := (hsq.const_mul (ρ i / 2)).add (hL.const_mul (y i))
    have h2 := h1.add_const ((1 / 2) * ρ i * ((ρ i)⁻¹ * y i) ^ 2)
    refine h2.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  refine hsum.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, sum_apply,
    smul_apply, L, smul_eq_mul,
    PiLp.inner_apply, PiLp.add_apply, diagSmul_apply, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (y i + ρ i * (w i - z i)) * v i = v i * (y i + ρ i * (w i - z i))
  ring

/-- **Eq. `(18)` (`\label{eq:w_optimality}`, lines 411–415)**: First-order optimality condition for
the ADMM $w$-update with $G = I$: if $w^{(k+1)}$ minimizes the $w$-subproblem objective and $f$ is
differentiable at $w^{(k+1)}$, then
$\nabla f(w^{(k+1)}) + y^{(k)} + \rho^{(k)} (w^{(k+1)} - z^{(k)}) = 0$. -/
theorem admmWUpdate_first_order_optimality [Fintype m] [DecidableEq m]
    {f : EuclideanSpace ℝ m → ℝ} {ρ : m → ℝ} (hρ : ∀ i, ρ i ≠ 0)
    {z y wNext : EuclideanSpace ℝ m}
    (hmin : IsAdmmWUpdate f (1 : Matrix m m ℝ) ρ z y wNext)
    (hdiff : DifferentiableAt ℝ f wNext) :
    ∇ f wNext + y + diagSmul ρ (wNext - z) = 0 := by
  have hgrad_f : HasFDerivAt f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (∇ f wNext)) wNext :=
    hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
  have hgrad_pen :
      HasFDerivAt
        (fun u : EuclideanSpace ℝ m ↦
          (1 / 2) * diagWeightedNormSq ρ
            (WithLp.toLp 2 ((1 : Matrix m m ℝ) *ᵥ u.ofLp) - z + invDiagSmul ρ y))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (y + diagSmul ρ (wNext - z))) wNext :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_diagWeightedNormSq_id hρ z y wNext)
  have hgrad_obj :
      HasFDerivAt (admmWSubproblemObj f (1 : Matrix m m ℝ) ρ z y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)
          (∇ f wNext + (y + diagSmul ρ (wNext - z)))) wNext := by
    rw [map_add]
    exact hgrad_f.add hgrad_pen
  have hloc : IsLocalMin (admmWSubproblemObj f (1 : Matrix m m ℝ) ρ z y) wNext :=
    Filter.Eventually.of_forall hmin
  have hfderiv_zero :
      fderiv ℝ (admmWSubproblemObj f (1 : Matrix m m ℝ) ρ z y) wNext = 0 :=
    hloc.fderiv_eq_zero
  have hfderiv_eq := hgrad_obj.fderiv
  rw [hfderiv_zero] at hfderiv_eq
  have hzero : ∇ f wNext + (y + diagSmul ρ (wNext - z)) = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)).injective
      (hfderiv_eq.symm.trans (map_zero _).symm)
  rwa [← add_assoc] at hzero

/-- **Eq. `(19)` (`\label{eq:w_opt_manipulation_1}`, lines 416–427)**: Slicing the $w$-optimality
condition Eq. `(18)` with respect to $\mathbb{A}$ and $\mathbb{I}$ using
$z_{\mathbb{A}}^{(k)} = z_{\mathbb{A}}^\star$, $z_{\mathbb{I}}^{(k)} = w_{\mathbb{I}}^{(k)}$, and
$y_{\mathbb{I}}^{(k)} = 0$. -/
theorem w_opt_manipulation_1
    {zStar yStar gradNext wNext w z y : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hopt : gradNext + y + diagSmul ρ (wNext - z) = 0)
    (hzA : ∀ i ∈ activeSet yStar, z i = zStar i)
    (hzI : ∀ i ∈ inactiveSet yStar, z i = w i)
    (hyI : ∀ i ∈ inactiveSet yStar, y i = 0) :
    gradNext + activeSlice yStar y +
      activeSlice yStar (diagSmul ρ (wNext - zStar)) +
      inactiveSlice yStar (diagSmul ρ (wNext - w)) = 0 := by
  ext i
  have hi_opt : (gradNext + y + diagSmul ρ (wNext - z)) i = 0 := by rw [hopt]; rfl
  simp only [PiLp.add_apply, PiLp.zero_apply, activeSlice_apply, inactiveSlice_apply,
    diagSmul_apply, PiLp.sub_apply] at hi_opt ⊢
  by_cases h : yStar i = 0
  · have hiI : i ∈ inactiveSet yStar := h
    simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    rw [hzI i hiI, hyI i hiI] at hi_opt
    linarith
  · have hiA : i ∈ activeSet yStar := h
    simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, add_zero]
    rw [hzA i hiA] at hi_opt
    linarith

/-- **Eq. `(20)` (`\label{eq:w_opt_manipulation_2}`, lines 428–434)**: Under $z_{\mathbb{A}}^{(k)} =
z_{\mathbb{A}}^{(k+1)}$ and the dual update
$y^{(k+1)} = y^{(k)} + \rho^{(k)} (w^{(k+1)} - z^{(k+1)})$, Eq. `(18)` is equivalent on active
coordinates to $\nabla_{w_{\mathbb{A}}} f(w^{(k+1)}) + y_{\mathbb{A}}^{(k+1)} = 0$. -/
theorem w_opt_manipulation_2 [Fintype m] [DecidableEq m]
    {yStar gradNext wNext zNext z y yNext : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hopt : gradNext + y + diagSmul ρ (wNext - z) = 0)
    (hyNext : yNext = admmYUpdate (1 : Matrix m m ℝ) ρ wNext zNext y)
    (hzA_eq : ∀ i ∈ activeSet yStar, z i = zNext i) :
    activeSlice yStar gradNext + activeSlice yStar yNext = 0 := by
  ext i
  simp only [PiLp.add_apply, PiLp.zero_apply, activeSlice_apply]
  by_cases h : yStar i = 0
  · simp [h]
  · have hiA : i ∈ activeSet yStar := h
    have hi_opt : (gradNext + y + diagSmul ρ (wNext - z)) i = 0 := by rw [hopt]; rfl
    simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, hyNext, admmYUpdate_apply,
      one_mulVec]
    simp only [PiLp.add_apply, diagSmul_apply, PiLp.sub_apply] at hi_opt
    rw [hzA_eq i hiA] at hi_opt
    linarith

/-- **Eq. `(21)` (`\label{eq:gradients_errors}`, lines 435–443)**: Combining Eqs. `(19)` and `(20)`
with $w^\star = z^\star$ and $e^{(k)} = w^{(k)} - w^\star$ yields
$\nabla f(w^{(k+1)}) + \rho^{(k)} e^{(k+1)} =
(\nabla_{w_{\mathbb{A}}} f(w^{(k)}), \rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)})$. -/
theorem gradients_errors_relation
    {wStar zStar yStar gradNext gradCurr wNext w z y : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hwzStar : wStar = zStar)
    (hopt : gradNext + y + diagSmul ρ (wNext - z) = 0)
    (hzA : ∀ i ∈ activeSet yStar, z i = zStar i)
    (hzI : ∀ i ∈ inactiveSet yStar, z i = w i)
    (hyI : ∀ i ∈ inactiveSet yStar, y i = 0)
    (hyA_prev : activeSlice yStar gradCurr + activeSlice yStar y = 0) :
    gradNext + diagSmul ρ (admmPrimalError wStar wNext) =
      activeSlice yStar gradCurr +
        inactiveSlice yStar (diagSmul ρ (admmPrimalError wStar w)) := by
  have h19 := w_opt_manipulation_1 (zStar := zStar) hopt hzA hzI hyI
  subst hwzStar
  ext i
  have h19_i :
      (gradNext + activeSlice yStar y +
        activeSlice yStar (diagSmul ρ (wNext - wStar)) +
        inactiveSlice yStar (diagSmul ρ (wNext - w))) i = 0 := by
    rw [h19]; rfl
  have hyA_i : (activeSlice yStar gradCurr + activeSlice yStar y) i = 0 := by
    rw [hyA_prev]; rfl
  simp only [PiLp.add_apply, activeSlice_apply, inactiveSlice_apply,
    diagSmul_apply, PiLp.sub_apply, admmPrimalError_apply] at h19_i hyA_i ⊢
  by_cases h : yStar i = 0
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, zero_add] at h19_i ⊢
    linarith
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, add_zero] at h19_i hyA_i ⊢
    linarith

end OptimalitySlicing

/-! ### Averaged Hessian $H^{(k)}$, Spectral Bounds Eq. `(22)`, and Error Recursion Eq. `(23)` -/

section AveragedHessianAndErrorRecursion

variable {m : Type*}

/-- The averaged Hessian continuous linear operator
$H(w) = \int_0^1 \nabla^2 f(\tau w^\star + (1 - \tau) w)\, d\tau$ from Eq. `(22a)` (lines 446–450),
defined via the interval integral of the Hessian operator `fderiv ℝ (∇ f)`. -/
noncomputable def averagedHessian [Fintype m] (f : EuclideanSpace ℝ m → ℝ)
    (wStar w : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  ∫ τ in (0 : ℝ)..1, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w)

theorem averagedHessian_def [Fintype m] (f : EuclideanSpace ℝ m → ℝ)
    (wStar w : EuclideanSpace ℝ m) :
    averagedHessian f wStar w =
      ∫ τ in (0 : ℝ)..1, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) :=
  rfl

/-- Convexity of the closed ball $\mathcal{N} = \overline{B}(w^\star, r)$ ensures that for any
$w \in \mathcal{N}$ and $\tau \in [0, 1]$, the segment point
$\tau w^\star + (1 - \tau) w$ lies in $\mathcal{N}$. -/
theorem segment_mem_closedBall [Fintype m] {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hw : w ∈ Metric.closedBall wStar r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    τ • wStar + (1 - τ) • w ∈ Metric.closedBall wStar r := by
  have hr : 0 ≤ r := le_trans dist_nonneg (Metric.mem_closedBall.mp hw)
  have hwStar : wStar ∈ Metric.closedBall wStar r := Metric.mem_closedBall_self hr
  exact (convex_closedBall wStar r) hwStar hw hτ.1 (sub_nonneg.mpr hτ.2) (add_sub_cancel τ 1)

/-- Continuity of the Hessian `fderiv ℝ (∇ f)` along the segment
$\tau \mapsto \tau w^\star + (1 - \tau) w$ when $f$ is $\mathcal{C}^2$ on
$\mathcal{N} = \overline{B}(w^\star, r)$. -/
theorem continuousOn_fderiv_gradient_segment [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hw : w ∈ Metric.closedBall wStar r) :
    ContinuousOn
      (fun τ : ℝ ↦ fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w)) (Icc (0 : ℝ) 1) := by
  have hcont_ball :
      ContinuousOn (fderiv ℝ (∇ f)) (Metric.closedBall wStar r) :=
    fun x hx ↦ ((hf x hx).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
  have hseg_cont :
      Continuous (fun τ : ℝ ↦ τ • wStar + (1 - τ) • w) :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  exact hcont_ball.comp hseg_cont.continuousOn fun τ hτ ↦ segment_mem_closedBall hw hτ

/-- Interval integrability of the Hessian along the segment from $w$ to $w^\star$. -/
theorem intervalIntegrable_fderiv_gradient_segment [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hw : w ∈ Metric.closedBall wStar r) :
    IntervalIntegrable
      (fun τ : ℝ ↦ fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w)) volume 0 1 :=
  (continuousOn_fderiv_gradient_segment hf hw).intervalIntegrable_of_Icc zero_le_one

/-- Pointwise evaluation of `averagedHessian` inside the interval integral. -/
theorem averagedHessian_apply [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hw : w ∈ Metric.closedBall wStar r) (v : EuclideanSpace ℝ m) :
    averagedHessian f wStar w v =
      ∫ τ in (0 : ℝ)..1, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v :=
  ContinuousLinearMap.intervalIntegral_apply
    (intervalIntegrable_fderiv_gradient_segment hf hw) v

/-- Inner product with `averagedHessian` pulls inside the interval integral. -/
theorem inner_averagedHessian_apply [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hw : w ∈ Metric.closedBall wStar r) (u v : EuclideanSpace ℝ m) :
    ⟪u, averagedHessian f wStar w v⟫_ℝ =
      ∫ τ in (0 : ℝ)..1, ⟪u, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v⟫_ℝ := by
  rw [averagedHessian_apply hf hw v]
  have hint :
      IntervalIntegrable
        (fun τ : ℝ ↦ fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v) volume 0 1 := by
    have hcont :
        ContinuousOn
          (fun τ : ℝ ↦ fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v) (Icc (0 : ℝ) 1) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m) v).continuous.comp_continuousOn
        (continuousOn_fderiv_gradient_segment hf hw))
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  exact ((innerSL ℝ u).intervalIntegral_comp_comm hint).symm

/-- **Eq. `(22a)` (lines 446–451)**: By the Fundamental Theorem of Calculus along the segment
$\tau \mapsto \tau w^\star + (1 - \tau) w$, for any $w \in \mathcal{N}$ where $f$ is
$\mathcal{C}^2$ on $\mathcal{N} = \overline{B}(w^\star, r)$,
$\nabla f(w) = \nabla f(w^\star) + H(w) (w - w^\star)$. -/
theorem gradient_eq_add_averagedHessian [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hw : w ∈ Metric.closedBall wStar r) :
    ∇ f w = ∇ f wStar + averagedHessian f wStar w (w - wStar) := by
  rw [averagedHessian_apply hf hw (w - wStar)]
  let γ : ℝ → EuclideanSpace ℝ m := fun t ↦ (1 - t) • wStar + t • w
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall wStar r := fun t ht ↦ by
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have hmem := segment_mem_closedBall hw h1t
    simpa [γ, sub_sub_cancel] using hmem
  have hderiv :
      ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ∇ f (γ s))
          (fderiv ℝ (∇ f) (γ t) (w - wStar)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hgrad_c1 : ContDiffAt ℝ 1 (∇ f) (γ t) :=
      (hf (γ t) (hγ_mem t ht)).gradient_right (m := 1) (by norm_num)
    have hfderiv : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) (γ t)) (γ t) :=
      (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt
    have hγ_deriv : HasDerivAt γ (w - wStar) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • wStar) (-wStar) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const wStar
      have h2 : HasDerivAt (fun s : ℝ ↦ s • w) w t := by
        simpa using (hasDerivAt_id t).smul_const w
      have h12 : HasDerivAt γ (-wStar + w) t := h1.add h2
      rwa [neg_add_eq_sub] at h12
    exact hfderiv.comp_hasDerivAt t hγ_deriv
  have hint_γ :
      IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (∇ f) (γ t) (w - wStar)) volume 0 1 := by
    have hcont_t :
        ContinuousOn (fun t : ℝ ↦ fderiv ℝ (∇ f) (γ t) (w - wStar)) (Icc (0 : ℝ) 1) := by
      have hsub : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
      have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
        fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
      have hcomp :
          ContinuousOn (fun t : ℝ ↦ fderiv ℝ (∇ f) (γ t)) (Icc (0 : ℝ) 1) := by
        refine ((continuousOn_fderiv_gradient_segment hf hw).comp hsub.continuousOn hmaps).congr ?_
        intro t _
        simp [γ, sub_sub_cancel]
      exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m)
        (w - wStar)).continuous.comp_continuousOn hcomp
    exact hcont_t.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_γ
  have hγ1 : γ 1 = w := by simp [γ]
  have hγ0 : γ 0 = wStar := by simp [γ]
  rw [hγ1, hγ0] at hftc
  have hswap :
      (∫ τ in (0 : ℝ)..1, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) (w - wStar)) =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (∇ f) (γ t) (w - wStar) := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left
        (fun τ : ℝ ↦ fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) (w - wStar)) (1 : ℝ)
        (a := 0) (b := 1)
    simpa [γ, sub_sub_cancel] using hcomp.symm
  rw [hswap, hftc, add_sub_cancel]

/-- Symmetry of the averaged Hessian $H(w)$ with respect to the Euclidean inner product:
$\langle H(w) u, v \rangle = \langle u, H(w) v \rangle$. -/
theorem averagedHessian_isSymmetric [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar w : EuclideanSpace ℝ m} {r : ℝ}
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hw : w ∈ Metric.closedBall wStar r) (u v : EuclideanSpace ℝ m) :
    ⟪averagedHessian f wStar w u, v⟫_ℝ = ⟪u, averagedHessian f wStar w v⟫_ℝ := by
  rw [real_inner_comm, inner_averagedHessian_apply hf hw v u,
    inner_averagedHessian_apply hf hw u v]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hτ
  set x := τ • wStar + (1 - τ) • w
  have hx : x ∈ Metric.closedBall wStar r := segment_mem_closedBall hw hτ
  have hfx : ContDiffAt ℝ 2 f x := hf x hx
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hfx.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hH : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) x :=
    ((hfx.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient hev hH u v
  simpa [real_inner_comm] using hsymm

/-- **Eq. `(22b)` (`\label{eq:H_bounds}`, lines 452–456)**: Under the assumptions of Theorem 1
($f$ is $\mathcal{C}^2$ on the closed ball $\mathcal{N} = \overline{B}(w^\star, r)$ with
$r \ge 0$, and $\nabla^2 f(x) \succ 0$ for all $x \in \mathcal{N}$), there exist constants
$0 < m_{\min} < M_{\max}$ such that for every $w \in \mathcal{N}$ and every vector $v$,
$m_{\min} \|v\|^2 \le \langle v, H(w) v \rangle \le M_{\max} \|v\|^2$ and
$\|H(w) v\| \le M_{\max} \|v\|$. -/
theorem exists_averagedHessian_spectral_bounds [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {wStar : EuclideanSpace ℝ m} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hpos : ∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ) :
    ∃ mMin MMax : ℝ, 0 < mMin ∧ mMin < MMax ∧
      ∀ w ∈ Metric.closedBall wStar r, ∀ v : EuclideanSpace ℝ m,
        mMin * ‖v‖ ^ 2 ≤ ⟪v, averagedHessian f wStar w v⟫_ℝ ∧
        ⟪v, averagedHessian f wStar w v⟫_ℝ ≤ MMax * ‖v‖ ^ 2 ∧
        ‖averagedHessian f wStar w v‖ ≤ MMax * ‖v‖ := by
  classical
  by_cases hne : Nonempty m
  · obtain ⟨i₀⟩ := hne
    set B := Metric.closedBall wStar r
    set S := Metric.sphere (0 : EuclideanSpace ℝ m) 1
    set K := B ×ˢ S
    have hB_comp : IsCompact B := isCompact_closedBall wStar r
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hK_comp : IsCompact K := hB_comp.prod hS_comp
    have hwStar_B : wStar ∈ B := Metric.mem_closedBall_self hr
    let e₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
    have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [e₀]
    have he₀_S : e₀ ∈ S := by
      have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
      simpa [S] using he₀_norm
    have hB_ne : B.Nonempty := ⟨wStar, hwStar_B⟩
    have hK_ne : K.Nonempty := ⟨(wStar, e₀), hwStar_B, he₀_S⟩
    have hH_cont : ContinuousOn (fderiv ℝ (∇ f)) B :=
      fun x hx ↦ ((hf x hx).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
    let q : EuclideanSpace ℝ m × EuclideanSpace ℝ m → ℝ :=
      fun p ↦ ⟪p.2, fderiv ℝ (∇ f) p.1 p.2⟫_ℝ
    have hq_cont : ContinuousOn q K := by
      have hmaps_K : MapsTo Prod.fst K B := fun _ hp ↦ hp.1
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ m × EuclideanSpace ℝ m ↦
          fderiv ℝ (∇ f) p.1 p.2) K :=
        (hH_cont.comp continuous_fst.continuousOn hmaps_K).clm_apply
          continuous_snd.continuousOn
      exact continuous_snd.continuousOn.inner h1
    obtain ⟨pMin, hpMin_K, hpMin_le⟩ := hK_comp.exists_isMinOn hK_ne hq_cont
    have hpMin_S : ‖pMin.2‖ = 1 := by simpa [S] using hpMin_K.2
    have hpMin_ne : pMin.2 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hpMin_S; norm_num at hpMin_S
    set mMin : ℝ := q pMin
    have hmMin_pos : 0 < mMin := hpos pMin.1 hpMin_K.1 pMin.2 hpMin_ne
    obtain ⟨xMax, hxMax_B, hxMax_ge⟩ :=
      hB_comp.exists_isMaxOn hB_ne hH_cont.norm
    set MMax : ℝ := max ‖fderiv ℝ (∇ f) xMax‖ (mMin + 1)
    have hmM_lt : mMin < MMax := lt_of_lt_of_le (lt_add_one mMin) (le_max_right _ _)
    have hMMax_pos : 0 < MMax := hmMin_pos.trans hmM_lt
    have hpoint_low : ∀ x ∈ B, ∀ v : EuclideanSpace ℝ m,
        mMin * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ := by
      intro x hx v
      by_cases hv : v = 0
      · simp [hv]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℝ m := ‖v‖⁻¹ • v
        have hu_S : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hmin_u : mMin ≤ q (x, u) := isMinOn_iff.mp hpMin_le (x, u) ⟨hx, hu_S⟩
        have hqu : q (x, u) = (‖v‖ ^ 2)⁻¹ * ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ := by
          dsimp only [q, u]
          rw [ContinuousLinearMap.map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hqu] at hmin_u
        have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnorm_pos
        calc
          mMin * ‖v‖ ^ 2 ≤ ((‖v‖ ^ 2)⁻¹ * ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_u hsq_pos.le
          _ = ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ := by
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul]
    have hpoint_norm : ∀ x ∈ B, ∀ v : EuclideanSpace ℝ m,
        ‖fderiv ℝ (∇ f) x v‖ ≤ MMax * ‖v‖ := by
      intro x hx v
      have hle_max : ‖fderiv ℝ (∇ f) x‖ ≤ MMax :=
        (isMaxOn_iff.mp hxMax_ge x hx).trans (le_max_left _ _)
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ f) x) v).trans
        (mul_le_mul_of_nonneg_right hle_max (norm_nonneg v))
    have hpoint_high : ∀ x ∈ B, ∀ v : EuclideanSpace ℝ m,
        ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ ≤ MMax * ‖v‖ ^ 2 := by
      intro x hx v
      calc
        ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ ≤ ‖v‖ * ‖fderiv ℝ (∇ f) x v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (MMax * ‖v‖) := mul_le_mul_of_nonneg_left (hpoint_norm x hx v) (norm_nonneg v)
        _ = MMax * ‖v‖ ^ 2 := by ring
    refine ⟨mMin, MMax, hmMin_pos, hmM_lt, fun w hw v ↦ ?_⟩
    have hint_inner : ∀ u : EuclideanSpace ℝ m,
        IntervalIntegrable
          (fun τ : ℝ ↦ ⟪u, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v⟫_ℝ) volume 0 1 := by
      intro u
      have hcont :
          ContinuousOn
            (fun τ : ℝ ↦ ⟪u, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v⟫_ℝ) (Icc (0 : ℝ) 1) :=
        continuousOn_const.inner
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m) v).continuous.comp_continuousOn
            (continuousOn_fderiv_gradient_segment hf hw))
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_averagedHessian_apply hf hw v v]
      have hmono :=
        intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_const (c := mMin * ‖v‖ ^ 2)) (hint_inner v) fun τ hτ ↦
          hpoint_low (τ • wStar + (1 - τ) • w) (segment_mem_closedBall hw hτ) v
      simpa using hmono
    · rw [inner_averagedHessian_apply hf hw v v]
      have hmono :=
        intervalIntegral.integral_mono_on zero_le_one
          (hint_inner v) (intervalIntegrable_const (c := MMax * ‖v‖ ^ 2)) fun τ hτ ↦
          hpoint_high (τ • wStar + (1 - τ) • w) (segment_mem_closedBall hw hτ) v
      simpa using hmono
    · set u := averagedHessian f wStar w v
      by_cases hu : ‖u‖ = 0
      · rw [hu]
        exact mul_nonneg hMMax_pos.le (norm_nonneg v)
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
        have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * (MMax * ‖v‖) := by
          rw [← real_inner_self_eq_norm_sq, inner_averagedHessian_apply hf hw u v]
          have hmono :=
            intervalIntegral.integral_mono_on zero_le_one
              (hint_inner u) (intervalIntegrable_const (c := ‖u‖ * (MMax * ‖v‖))) fun τ hτ ↦ by
              calc
                ⟪u, fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v⟫_ℝ ≤
                    ‖u‖ * ‖fderiv ℝ (∇ f) (τ • wStar + (1 - τ) • w) v‖ :=
                  real_inner_le_norm _ _
                _ ≤ ‖u‖ * (MMax * ‖v‖) :=
                  mul_le_mul_of_nonneg_left
                    (hpoint_norm _ (segment_mem_closedBall hw hτ) v) (norm_nonneg u)
          simpa using hmono
        rw [sq] at hsq
        exact le_of_mul_le_mul_left hsq hu_pos
  · have : IsEmpty m := not_nonempty_iff.mp hne
    refine ⟨1, 2, zero_lt_one, one_lt_two, fun w _ v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]

/-! ### Block Decomposition of $H^{(k)}$ and Error Recursion Eq. `(23)` -/

/-- Active-active block $H_{\mathbb{A},\mathbb{A}} v = (H v_{\mathbb{A}})_{\mathbb{A}}$
(line 459). -/
noncomputable def hessianBlockAA (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  activeSlice yStar (H (activeSlice yStar v))

theorem hessianBlockAA_def (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) :
    hessianBlockAA yStar H v = activeSlice yStar (H (activeSlice yStar v)) :=
  rfl

/-- Active-inactive block $H_{\mathbb{A},\mathbb{I}} v = (H v_{\mathbb{I}})_{\mathbb{A}}$
(line 459). -/
noncomputable def hessianBlockAI (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  activeSlice yStar (H (inactiveSlice yStar v))

theorem hessianBlockAI_def (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) :
    hessianBlockAI yStar H v = activeSlice yStar (H (inactiveSlice yStar v)) :=
  rfl

/-- Inactive-active block $H_{\mathbb{I},\mathbb{A}} v = (H v_{\mathbb{A}})_{\mathbb{I}}$
(line 460). -/
noncomputable def hessianBlockIA (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  inactiveSlice yStar (H (activeSlice yStar v))

theorem hessianBlockIA_def (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) :
    hessianBlockIA yStar H v = inactiveSlice yStar (H (activeSlice yStar v)) :=
  rfl

/-- Inactive-inactive block $H_{\mathbb{I},\mathbb{I}} v = (H v_{\mathbb{I}})_{\mathbb{I}}$
(line 460). -/
noncomputable def hessianBlockII (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  inactiveSlice yStar (H (inactiveSlice yStar v))

theorem hessianBlockII_def (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) :
    hessianBlockII yStar H v = inactiveSlice yStar (H (inactiveSlice yStar v)) :=
  rfl

theorem activeSlice_map_eq_hessianBlockAA_add_AI (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) :
    activeSlice yStar (H v) = hessianBlockAA yStar H v + hessianBlockAI yStar H v := by
  conv_lhs => rw [← activeSlice_add_inactiveSlice yStar v]
  rw [map_add, activeSlice_add, hessianBlockAA_def, hessianBlockAI_def]

theorem inactiveSlice_map_eq_hessianBlockIA_add_II (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (H v) = hessianBlockIA yStar H v + hessianBlockII yStar H v := by
  conv_lhs => rw [← activeSlice_add_inactiveSlice yStar v]
  rw [map_add, inactiveSlice_add, hessianBlockIA_def, hessianBlockII_def]

/-- **Eq. `(23)` (`\label{eq:error_recursion}`, lines 464–481)**: Using the mean-value expansion
$\nabla f(w^{(k)}) = \nabla f(w^\star) + H^{(k)} e^{(k)}$ and the stationarity consequence
$\nabla_{w_{\mathbb{I}}} f(w^\star) = 0$, the $\nabla f(w^\star)$ terms in Eq. `(21)` cancel out,
yielding the error recursion
$(H^{(k+1)} + \rho^{(k)}) e^{(k+1)} =
(H_{\mathbb{A},\mathbb{A}}^{(k)} e_{\mathbb{A}}^{(k)} +
H_{\mathbb{A},\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)},
\rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)})$. -/
theorem admm_error_recursion [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hsol : IsBoxAdmmSolution (∇ f) a b wStar zStar yStar)
    {r : ℝ} (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    {wNext w z y : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hwNext : wNext ∈ Metric.closedBall wStar r)
    (hw : w ∈ Metric.closedBall wStar r)
    (hopt : ∇ f wNext + y + diagSmul ρ (wNext - z) = 0)
    (hzA : ∀ i ∈ activeSet yStar, z i = zStar i)
    (hzI : ∀ i ∈ inactiveSet yStar, z i = w i)
    (hyI : ∀ i ∈ inactiveSet yStar, y i = 0)
    (hyA_prev : activeSlice yStar (∇ f w) + activeSlice yStar y = 0) :
    averagedHessian f wStar wNext (admmPrimalError wStar wNext) +
        diagSmul ρ (admmPrimalError wStar wNext) =
      hessianBlockAA yStar (averagedHessian f wStar w) (admmPrimalError wStar w) +
        hessianBlockAI yStar (averagedHessian f wStar w) (admmPrimalError wStar w) +
        inactiveSlice yStar (diagSmul ρ (admmPrimalError wStar w)) := by
  have h21 := gradients_errors_relation hsol.1 hopt hzA hzI hyI hyA_prev
  have hftc_next := gradient_eq_add_averagedHessian hf hwNext
  have hftc_curr := gradient_eq_add_averagedHessian hf hw
  rw [← admmPrimalError_def] at hftc_next hftc_curr
  have hgradStar_active : activeSlice yStar (∇ f wStar) = ∇ f wStar := by
    ext i
    simp only [activeSlice_apply]
    by_cases h : yStar i = 0
    · have hiI : i ∈ inactiveSet yStar := h
      simp [h, hsol.gradF_eq_zero_of_inactive hiI]
    · simp [h]
  rw [hftc_next, hftc_curr, activeSlice_add, hgradStar_active,
    activeSlice_map_eq_hessianBlockAA_add_AI] at h21
  ext i
  have h21_i := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) h21
  simp only [PiLp.add_apply] at h21_i ⊢
  linarith

/-- Active-coordinate block of the error recursion Eq. `(23)` (`\label{eq:error_recursion}`). -/
theorem admm_error_recursion_active
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    hessianBlockAA yStar HNext eNext + hessianBlockAI yStar HNext eNext +
        activeSlice yStar (diagSmul ρ eNext) =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e := by
  have hslice := congrArg (activeSlice yStar) hrec
  have hLHS :
      activeSlice yStar (HNext eNext + diagSmul ρ eNext) =
        hessianBlockAA yStar HNext eNext + hessianBlockAI yStar HNext eNext +
          activeSlice yStar (diagSmul ρ eNext) := by
    rw [activeSlice_add, activeSlice_map_eq_hessianBlockAA_add_AI]
  have hRHS :
      activeSlice yStar
        (hessianBlockAA yStar H e + hessianBlockAI yStar H e +
          inactiveSlice yStar (diagSmul ρ e)) =
        hessianBlockAA yStar H e + hessianBlockAI yStar H e := by
    rw [activeSlice_add, activeSlice_inactiveSlice, add_zero, activeSlice_add,
      hessianBlockAA_def, activeSlice_idem, hessianBlockAI_def, activeSlice_idem]
  rwa [hLHS, hRHS] at hslice

/-- Inactive-coordinate block of the error recursion Eq. `(23)` (`\label{eq:error_recursion}`). -/
theorem admm_error_recursion_inactive
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    hessianBlockIA yStar HNext eNext + hessianBlockII yStar HNext eNext +
        inactiveSlice yStar (diagSmul ρ eNext) =
      inactiveSlice yStar (diagSmul ρ e) := by
  have hslice := congrArg (inactiveSlice yStar) hrec
  rw [inactiveSlice_add, inactiveSlice_map_eq_hessianBlockIA_add_II,
    inactiveSlice_add, inactiveSlice_add, hessianBlockAA_def, inactiveSlice_activeSlice,
    hessianBlockAI_def, inactiveSlice_activeSlice, add_zero, zero_add,
    inactiveSlice_idem] at hslice
  exact hslice

end AveragedHessianAndErrorRecursion

end Papers.arxiv_2609_12992
