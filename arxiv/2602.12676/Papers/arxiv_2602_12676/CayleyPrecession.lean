module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12676.EuclideanCross
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous Linear Precession and Crank--Nicolson Cayley Propagator

Under standard Lean axioms, this module formalizes continuous and Crank--Nicolson discrete
linear gyromagnetic precession from Section 3 of Changjian Xie, *"Semi-implicit Structure
Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.12676v1`), built on
`Papers.arxiv_2602_12676.EuclideanCross`.

For constant $a \in \mathbb{R}^3$, $m'(t) = -m(t) \times a$ preserves $\|m(t)\|_2$, and its
Crank--Nicolson step $(\Delta t)^{-1}(m^{n+1} - m^n) = -\frac{1}{2}(m^{n+1} + m^n) \times a$
rewrites ($\Delta t \neq 0$) as $M_+ m^{n+1} = M_- m^n$ with $M_\pm = I \mp \beta \hat{a}$,
$\beta = \Delta t / 2$, and $S := \mathrm{det}(M_\pm) = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2) \ge 1$.
Hence $A = M_+^{-1} M_- \in \mathrm{SO}(3)$, $\|A\|_2 = 1$, and $m^{n+1} = A m^n$ is unique.

## Main declarations (in `Papers.arxiv_2602_12676`)

* `IsLinearPrecessionSolution`, `norm_eq_of_isLinearPrecessionSolution`: continuous precession
  ODE and Euclidean norm conservation.
* `IsCrankNicolsonPrecessionStep`, `inner_add_crankNicolsonPrecession`,
  `norm_eq_of_isCrankNicolsonPrecessionStep`: Crank--Nicolson step and norm conservation.
* `cnLhsMatrix`, `cnRhsMatrix`, `cnCayleyScale`, `cnCayleyMatrix`, `rodriguesCayleyMatrix`,
  `cnCayleyMatrix_eq_rodriguesCayleyMatrix`, `cnCayleyMatrix_mem_specialOrthogonalGroup`,
  `l2_opNorm_cnCayleyMatrix`: $3 \times 3$ propagator $A = M_+^{-1} M_- \in \mathrm{SO}(3)$,
  Rodrigues--Cayley formula, and unit spectral norm.
* `cnPrecessionUpdate`, `existsUnique_isCrankNicolsonPrecessionStep`: closed-form update map and
  unique solvability for $\Delta t \neq 0$.
* `cnLhsMatrix_inv_apply`, `paperDisplayedCayleyMatrix`,
  `paperDisplayedCayleyMatrix_ne_cnCayleyMatrix`, `paperDisplayedCayleyMatrix_not_norm_preserving`,
  `l2_opNorm_paperDisplayedCayleyMatrix_ne_one`, `det_cnCayleyMatrix_ne_cnCayleyScale`: inverse of
  $M_+$ and discrepancy witnesses for the displayed Section 3 entrywise formula.

## Source correspondence

* Continuous linear precession ODE (`draft1_simulation_v1.tex`, Section 3, lines 183--185):
  `IsLinearPrecessionSolution`, `norm_eq_of_isLinearPrecessionSolution`.
* Crank--Nicolson step, $3 \times 3$ system, Rodrigues--Cayley matrix $A = M_+^{-1} M_-$, and
  $\|A\|_2 = 1$ (`draft1_simulation_v1.tex`, Section 3, lines 189--254):
  `IsCrankNicolsonPrecessionStep`, `cnLhsMatrix`, `cnRhsMatrix`, `cnCayleyMatrix`,
  `rodriguesCayleyMatrix`, `cnCayleyMatrix_eq_rodriguesCayleyMatrix`,
  `cnCayleyMatrix_mem_specialOrthogonalGroup`, `l2_opNorm_cnCayleyMatrix`,
  `existsUnique_isCrankNicolsonPrecessionStep`.

## Formalization Notes

* In `arXiv:2602.12676v1` (`draft1_simulation_v1.tex`, Section 3, lines 245--253), the displayed
  entrywise matrix for $A = M_+^{-1} M_-$ writes diagonal $(1 + \beta^2 a_i^2)/S$ and off-diagonal
  $(\mp 2 \beta a_k + \beta^2 a_i a_j)/S$ instead of `rodriguesCayleyMatrix`, and line 253 writes
  $\mathrm{det}(A) = S$ instead of $\mathrm{det}(M_\pm) = S$. Witnessed at $\Delta t = 2$,
  $a = (0, 0, 1)^\mathsf{T}$ by `paperDisplayedCayleyMatrix_ne_cnCayleyMatrix`,
  `paperDisplayedCayleyMatrix_not_norm_preserving`,
  `l2_opNorm_paperDisplayedCayleyMatrix_ne_one`, and `det_cnCayleyMatrix_ne_cnCayleyScale`.
-/

public section

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_12676

/-! ### 1. Continuous linear precession and Crank--Nicolson precession step -/

/-- Predicate asserting that $m : \mathbb{R} \to \mathbb{R}^3$ solves the linear gyromagnetic
precession equation $m'(t) = -m(t) \times a$ on all of $\mathbb{R}$. -/
def IsLinearPrecessionSolution (a : EuclideanSpace ℝ (Fin 3))
    (m : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧ deriv m t = -euclidCross (m t) a

theorem isLinearPrecessionSolution_def (a : EuclideanSpace ℝ (Fin 3))
    (m : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLinearPrecessionSolution a m =
      ∀ t : ℝ, DifferentiableAt ℝ m t ∧ deriv m t = -euclidCross (m t) a := by rfl

@[simp, grind =]
theorem isLinearPrecessionSolution_iff (a : EuclideanSpace ℝ (Fin 3))
    (m : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLinearPrecessionSolution a m ↔
      ∀ t : ℝ, DifferentiableAt ℝ m t ∧ deriv m t = -euclidCross (m t) a := by rfl

/-- **Exact norm conservation for continuous linear precession**: any global differentiable
solution of $m'(t) = -m(t) \times a$ has constant Euclidean norm $\|m(t)\|_2 = \|m(s)\|_2$. -/
theorem norm_eq_of_isLinearPrecessionSolution {a : EuclideanSpace ℝ (Fin 3)}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} (hm : IsLinearPrecessionSolution a m) (s t : ℝ) :
    ‖m t‖ = ‖m s‖ := by
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun r ↦ ‖m r‖ ^ 2) 0 τ := fun τ ↦ by
    obtain ⟨hdiff, hdt⟩ := (isLinearPrecessionSolution_iff a m).mp hm τ
    have hmτ : HasDerivAt m (-euclidCross (m τ) a) τ := hdt ▸ hdiff.hasDerivAt
    have hsq : (fun r ↦ ‖m r‖ ^ 2) = fun r ↦ ⟪m r, m r⟫_ℝ :=
      funext fun r ↦ (real_inner_self_eq_norm_sq (m r)).symm
    rw [hsq]
    convert hmτ.inner ℝ hmτ using 1
    simp
  have hconst : ‖m t‖ ^ 2 = ‖m s‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
      (fun τ ↦ (hderiv τ).deriv) t s
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- Predicate asserting that $(m_{\mathrm{prev}}, m_{\mathrm{next}})$ satisfies one Crank--Nicolson
step of the linear precession equation with step size $\Delta t$:
$(\Delta t)^{-1} (m_{\mathrm{next}} - m_{\mathrm{prev}}) =
-\frac{1}{2}(m_{\mathrm{next}} + m_{\mathrm{prev}}) \times a$. -/
def IsCrankNicolsonPrecessionStep (dt : ℝ) (a mPrev mNext : EuclideanSpace ℝ (Fin 3)) : Prop :=
  dt⁻¹ • (mNext - mPrev) = -euclidCross ((2 : ℝ)⁻¹ • (mNext + mPrev)) a

theorem isCrankNicolsonPrecessionStep_def (dt : ℝ) (a mPrev mNext : EuclideanSpace ℝ (Fin 3)) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext =
      (dt⁻¹ • (mNext - mPrev) = -euclidCross ((2 : ℝ)⁻¹ • (mNext + mPrev)) a) := by rfl

@[simp, grind =]
theorem isCrankNicolsonPrecessionStep_iff (dt : ℝ) (a mPrev mNext : EuclideanSpace ℝ (Fin 3)) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      dt⁻¹ • (mNext - mPrev) = -euclidCross ((2 : ℝ)⁻¹ • (mNext + mPrev)) a := by rfl

/-- Orthogonality between the midpoint sum $m_{\mathrm{next}} + m_{\mathrm{prev}}$ and the
discrete time difference $(\Delta t)^{-1}(m_{\mathrm{next}} - m_{\mathrm{prev}})$ along a
Crank--Nicolson precession step. -/
theorem inner_add_crankNicolsonPrecession (dt : ℝ) {a mPrev mNext : EuclideanSpace ℝ (Fin 3)}
    (h : IsCrankNicolsonPrecessionStep dt a mPrev mNext) :
    ⟪mNext + mPrev, dt⁻¹ • (mNext - mPrev)⟫_ℝ = 0 := by
  rw [(isCrankNicolsonPrecessionStep_iff dt a mPrev mNext).mp h, euclidCross_smul_left,
    inner_neg_right, inner_smul_right, inner_euclidCross_self_left, mul_zero, neg_zero]

/-- **Unconditional Euclidean norm preservation** for any Crank--Nicolson precession step with
nonzero step size $\Delta t \neq 0$: $\|m_{\mathrm{next}}\|_2 = \|m_{\mathrm{prev}}\|_2$. -/
theorem norm_eq_of_isCrankNicolsonPrecessionStep {dt : ℝ} (hdt : dt ≠ 0)
    {a mPrev mNext : EuclideanSpace ℝ (Fin 3)}
    (h : IsCrankNicolsonPrecessionStep dt a mPrev mNext) :
    ‖mNext‖ = ‖mPrev‖ := by
  have hinner := inner_add_crankNicolsonPrecession dt h
  rw [inner_smul_right, mul_eq_zero, inv_eq_zero] at hinner
  have hzero : ⟪mNext + mPrev, mNext - mPrev⟫_ℝ = 0 := hinner.resolve_left hdt
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm mPrev mNext,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hzero
  have hsq : ‖mNext‖ ^ 2 = ‖mPrev‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### 2. Compact $3 \times 3$ linear system and Rodrigues--Cayley propagator -/

/-- Left-hand $3 \times 3$ Crank--Nicolson precession matrix
$M_+ = I - \frac{\Delta t}{2} \hat{a}$. -/
noncomputable def cnLhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, (1 / 2) * dt * a 2, -((1 / 2) * dt * a 1)],
      ![-((1 / 2) * dt * a 2), 1, (1 / 2) * dt * a 0],
      ![(1 / 2) * dt * a 1, -((1 / 2) * dt * a 0), 1]]

theorem cnLhsMatrix_def (dt : ℝ) (a : Fin 3 → ℝ) :
    cnLhsMatrix dt a =
      Matrix.of
        ![![1, (1 / 2) * dt * a 2, -((1 / 2) * dt * a 1)],
          ![-((1 / 2) * dt * a 2), 1, (1 / 2) * dt * a 0],
          ![(1 / 2) * dt * a 1, -((1 / 2) * dt * a 0), 1]] := by rfl

/-- Right-hand $3 \times 3$ Crank--Nicolson precession matrix
$M_- = I + \frac{\Delta t}{2} \hat{a}$. -/
noncomputable def cnRhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, -((1 / 2) * dt * a 2), (1 / 2) * dt * a 1],
      ![(1 / 2) * dt * a 2, 1, -((1 / 2) * dt * a 0)],
      ![-((1 / 2) * dt * a 1), (1 / 2) * dt * a 0, 1]]

theorem cnRhsMatrix_def (dt : ℝ) (a : Fin 3 → ℝ) :
    cnRhsMatrix dt a =
      Matrix.of
        ![![1, -((1 / 2) * dt * a 2), (1 / 2) * dt * a 1],
          ![(1 / 2) * dt * a 2, 1, -((1 / 2) * dt * a 0)],
          ![-((1 / 2) * dt * a 1), (1 / 2) * dt * a 0, 1]] := by rfl

/-- Representation of `cnLhsMatrix` as $I - \frac{\Delta t}{2} \hat{a}$ via
`TauCeti.crossProductMatrix`. -/
theorem cnLhsMatrix_eq_one_sub_smul_crossProductMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    cnLhsMatrix dt a = 1 - (dt / 2) • TauCeti.crossProductMatrix ℝ a := by
  rw [TauCeti.crossProductMatrix_apply, cnLhsMatrix_def]
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    · dsimp [of_apply]; try simp only [Matrix.cons_val]
      ring

/-- Representation of `cnRhsMatrix` as $I + \frac{\Delta t}{2} \hat{a}$ via
`TauCeti.crossProductMatrix`. -/
theorem cnRhsMatrix_eq_one_add_smul_crossProductMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    cnRhsMatrix dt a = 1 + (dt / 2) • TauCeti.crossProductMatrix ℝ a := by
  rw [TauCeti.crossProductMatrix_apply, cnRhsMatrix_def]
  ext i j
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    · dsimp [of_apply]; try simp only [Matrix.cons_val]
      ring

@[simp]
theorem transpose_cnLhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (cnLhsMatrix dt a)ᵀ = cnRhsMatrix dt a := by
  rw [cnLhsMatrix_eq_one_sub_smul_crossProductMatrix,
    cnRhsMatrix_eq_one_add_smul_crossProductMatrix, transpose_sub, transpose_one,
    transpose_smul, TauCeti.transpose_crossProductMatrix, smul_neg, sub_neg_eq_add]

@[simp]
theorem transpose_cnRhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (cnRhsMatrix dt a)ᵀ = cnLhsMatrix dt a := by
  rw [← transpose_cnLhsMatrix, transpose_transpose]

/-- Explicit coordinate vector of $M_- m$, matching the right-hand column vector of the compact
Crank--Nicolson linear system. -/
theorem cnRhsMatrix_mulVec_coord (dt : ℝ) (a m : Fin 3 → ℝ) :
    cnRhsMatrix dt a *ᵥ m =
      ![m 0 + (1 / 2) * dt * (a 1 * m 2 - a 2 * m 1),
        m 1 + (1 / 2) * dt * (a 2 * m 0 - a 0 * m 2),
        m 2 + (1 / 2) * dt * (a 0 * m 1 - a 1 * m 0)] := by
  rw [cnRhsMatrix_eq_one_add_smul_crossProductMatrix, add_mulVec, one_mulVec, smul_mulVec,
    TauCeti.crossProductMatrix_mulVec, cross_apply]
  ext i
  fin_cases i <;>
    · dsimp [Pi.add_apply, Pi.smul_apply]; ring

/-- Equivalence for $\Delta t \neq 0$ between the Crank--Nicolson precession step and the compact
$3 \times 3$ matrix equation $M_+ m_{\mathrm{next}} = M_- m_{\mathrm{prev}}$. -/
theorem isCrankNicolsonPrecessionStep_iff_cnLhsMatrix_mulVec {dt : ℝ} (hdt : dt ≠ 0)
    (a mPrev mNext : EuclideanSpace ℝ (Fin 3)) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      cnLhsMatrix dt (WithLp.ofLp a) *ᵥ WithLp.ofLp mNext =
        cnRhsMatrix dt (WithLp.ofLp a) *ᵥ WithLp.ofLp mPrev := by
  rw [isCrankNicolsonPrecessionStep_iff, cnLhsMatrix_eq_one_sub_smul_crossProductMatrix,
    cnRhsMatrix_eq_one_add_smul_crossProductMatrix, sub_mulVec, add_mulVec, one_mulVec,
    one_mulVec, smul_mulVec, smul_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, ← (WithLp.ofLp_injective 2).eq_iff,
    ← (smul_right_injective (Fin 3 → ℝ) hdt).eq_iff]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_neg, ofLp_euclidCross,
    WithLp.ofLp_add, smul_smul, mul_inv_cancel₀ hdt, one_smul]
  rw [cross_anticomm, map_smul, map_add, smul_smul, ← div_eq_mul_inv, smul_add,
    ← sub_eq_zero (a := WithLp.ofLp mNext - WithLp.ofLp mPrev),
    ← sub_eq_zero (a := WithLp.ofLp mNext - (dt / 2) • (WithLp.ofLp a ⨯₃ WithLp.ofLp mNext))]
  have heq :
      WithLp.ofLp mNext - (dt / 2) • (WithLp.ofLp a ⨯₃ WithLp.ofLp mNext) -
          (WithLp.ofLp mPrev + (dt / 2) • (WithLp.ofLp a ⨯₃ WithLp.ofLp mPrev)) =
        WithLp.ofLp mNext - WithLp.ofLp mPrev -
          ((dt / 2) • (WithLp.ofLp a ⨯₃ WithLp.ofLp mNext) +
            (dt / 2) • (WithLp.ofLp a ⨯₃ WithLp.ofLp mPrev)) := by
    abel
  rw [heq]

/-- Determinant scale factor $S = 1 + (\Delta t / 2)^2 (a_1^2 + a_2^2 + a_3^2)$ of the
Crank--Nicolson system matrices $M_+$ and $M_-$. -/
noncomputable def cnCayleyScale (dt : ℝ) (a : Fin 3 → ℝ) : ℝ :=
  1 + (dt / 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)

theorem cnCayleyScale_def (dt : ℝ) (a : Fin 3 → ℝ) :
    cnCayleyScale dt a = 1 + (dt / 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by rfl

/-- Exact determinant $\mathrm{det}(M_+) = 1 + (\Delta t / 2)^2 (a_1^2 + a_2^2 + a_3^2)$. -/
@[simp]
theorem det_cnLhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (cnLhsMatrix dt a).det = cnCayleyScale dt a := by
  rw [det_fin_three, cnLhsMatrix_def, cnCayleyScale_def]
  simp only [of_apply, Matrix.cons_val]
  ring

/-- Exact determinant $\mathrm{det}(M_-) = 1 + (\Delta t / 2)^2 (a_1^2 + a_2^2 + a_3^2)$. -/
@[simp]
theorem det_cnRhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (cnRhsMatrix dt a).det = cnCayleyScale dt a := by
  rw [← transpose_cnLhsMatrix, det_transpose, det_cnLhsMatrix]

/-- Lower bound $1 \le S$ on `cnCayleyScale`. -/
theorem one_le_cnCayleyScale (dt : ℝ) (a : Fin 3 → ℝ) :
    1 ≤ cnCayleyScale dt a := by
  rw [cnCayleyScale_def]
  have hsum : 0 ≤ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by positivity
  nlinarith [sq_nonneg (dt / 2)]

/-- Strict positivity $0 < S$ of `cnCayleyScale` for all $\Delta t$ and $a$. -/
theorem cnCayleyScale_pos (dt : ℝ) (a : Fin 3 → ℝ) :
    0 < cnCayleyScale dt a :=
  lt_of_lt_of_le zero_lt_one (one_le_cnCayleyScale dt a)

/-- Unconditional invertibility of $M_+$ for all step sizes $\Delta t \in \mathbb{R}$ and vectors
$a \in \mathbb{R}^3$. -/
theorem isUnit_cnLhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    IsUnit (cnLhsMatrix dt a) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_cnLhsMatrix]
  exact (cnCayleyScale_pos dt a).ne'.isUnit

private lemma isUnit_cnRhsMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    IsUnit (cnRhsMatrix dt a) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_cnRhsMatrix]
  exact (cnCayleyScale_pos dt a).ne'.isUnit

/-- The Cayley propagator matrix $A = M_+^{-1} M_-$ governing one Crank--Nicolson precession
step. -/
noncomputable def cnCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (cnLhsMatrix dt a)⁻¹ * cnRhsMatrix dt a

theorem cnCayleyMatrix_def (dt : ℝ) (a : Fin 3 → ℝ) :
    cnCayleyMatrix dt a = (cnLhsMatrix dt a)⁻¹ * cnRhsMatrix dt a := by rfl

/-- Explicit repaired entrywise Rodrigues--Cayley rotation matrix with scale
$S = 1 + \beta^2 (a_1^2 + a_2^2 + a_3^2)$ and $\beta = \Delta t / 2$. -/
noncomputable def rodriguesCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let β := dt / 2
  (cnCayleyScale dt a)⁻¹ • Matrix.of
    ![![1 + β ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2),
        -2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1,
        2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2],
      ![2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1,
        1 + β ^ 2 * (a 1 ^ 2 - a 0 ^ 2 - a 2 ^ 2),
        -2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2],
      ![-2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2,
        2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2,
        1 + β ^ 2 * (a 2 ^ 2 - a 0 ^ 2 - a 1 ^ 2)]]

theorem rodriguesCayleyMatrix_def (dt : ℝ) (a : Fin 3 → ℝ) :
    rodriguesCayleyMatrix dt a =
      let β := dt / 2
      (cnCayleyScale dt a)⁻¹ • Matrix.of
        ![![1 + β ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2),
            -2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1,
            2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2],
          ![2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1,
            1 + β ^ 2 * (a 1 ^ 2 - a 0 ^ 2 - a 2 ^ 2),
            -2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2],
          ![-2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2,
            2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2,
            1 + β ^ 2 * (a 2 ^ 2 - a 0 ^ 2 - a 1 ^ 2)]] := by rfl

/-- **Exact Rodrigues--Cayley entrywise formula**: $M_+^{-1} M_-$ equals
`rodriguesCayleyMatrix`. -/
theorem cnCayleyMatrix_eq_rodriguesCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    cnCayleyMatrix dt a = rodriguesCayleyMatrix dt a := by
  have hdet : IsUnit (cnLhsMatrix dt a).det :=
    (Matrix.isUnit_iff_isUnit_det (cnLhsMatrix dt a)).mp (isUnit_cnLhsMatrix dt a)
  suffices hmul : cnLhsMatrix dt a * rodriguesCayleyMatrix dt a = cnRhsMatrix dt a by
    rw [cnCayleyMatrix_def, ← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  have hS : cnCayleyScale dt a ≠ 0 := (cnCayleyScale_pos dt a).ne'
  ext i j
  rw [rodriguesCayleyMatrix_def]
  dsimp only
  rw [mul_smul_comm, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ hS, cnCayleyScale_def, cnLhsMatrix_def, cnRhsMatrix_def]
  fin_cases i <;> fin_cases j <;>
    · dsimp [of_apply]; simp only [Matrix.cons_val]; ring

private lemma cnLhsMatrix_mul_cnRhsMatrix_comm (dt : ℝ) (a : Fin 3 → ℝ) :
    cnLhsMatrix dt a * cnRhsMatrix dt a = cnRhsMatrix dt a * cnLhsMatrix dt a := by
  rw [cnLhsMatrix_eq_one_sub_smul_crossProductMatrix,
    cnRhsMatrix_eq_one_add_smul_crossProductMatrix]
  simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm]
  module

/-- Right orthogonality identity $A A^\mathsf{T} = I$ for the Cayley propagator
$A = M_+^{-1} M_-$. -/
@[simp]
theorem cnCayleyMatrix_mul_transpose (dt : ℝ) (a : Fin 3 → ℝ) :
    cnCayleyMatrix dt a * (cnCayleyMatrix dt a)ᵀ = 1 := by
  have hdetL : IsUnit (cnLhsMatrix dt a).det :=
    (Matrix.isUnit_iff_isUnit_det (cnLhsMatrix dt a)).mp (isUnit_cnLhsMatrix dt a)
  have hdetR : IsUnit (cnRhsMatrix dt a).det :=
    (Matrix.isUnit_iff_isUnit_det (cnRhsMatrix dt a)).mp (isUnit_cnRhsMatrix dt a)
  rw [cnCayleyMatrix_def, transpose_mul, transpose_cnRhsMatrix, transpose_nonsing_inv,
    transpose_cnLhsMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc (cnRhsMatrix dt a),
    ← cnLhsMatrix_mul_cnRhsMatrix_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdetR, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetL]

/-- Left orthogonality identity $A^\mathsf{T} A = I$ for the Cayley propagator
$A = M_+^{-1} M_-$. -/
@[simp]
theorem transpose_mul_cnCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (cnCayleyMatrix dt a)ᵀ * cnCayleyMatrix dt a = 1 :=
  mul_eq_one_comm.mp (cnCayleyMatrix_mul_transpose dt a)

/-- Exact unit determinant $\mathrm{det}(A) = 1$ of the Cayley propagator $A = M_+^{-1} M_-$. -/
@[simp]
theorem det_cnCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (cnCayleyMatrix dt a).det = 1 := by
  rw [cnCayleyMatrix_def, det_mul, det_nonsing_inv, det_cnLhsMatrix, det_cnRhsMatrix,
    Ring.inverse_eq_inv', inv_mul_cancel₀ (cnCayleyScale_pos dt a).ne']

/-- The Cayley propagator $A = M_+^{-1} M_-$ is a proper rotation in $\mathrm{SO}(3)$ for all
$\Delta t \in \mathbb{R}$ and $a \in \mathbb{R}^3$. -/
theorem cnCayleyMatrix_mem_specialOrthogonalGroup (dt : ℝ) (a : Fin 3 → ℝ) :
    cnCayleyMatrix dt a ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨cnCayleyMatrix_mul_transpose dt a, det_cnCayleyMatrix dt a⟩

open scoped Matrix.Norms.L2Operator in
/-- **Unconditional spectral $2$-norm stability**: $\|A\|_2 = 1$ in the Euclidean operator norm for
every step size $\Delta t \in \mathbb{R}$ and vector $a \in \mathbb{R}^3$. -/
theorem l2_opNorm_cnCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    ‖cnCayleyMatrix dt a‖ = 1 := by
  have hsq : ‖cnCayleyMatrix dt a‖ ^ 2 = 1 ^ 2 := by
    rw [sq, one_pow, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      conjTranspose_eq_transpose_of_trivial, transpose_mul_cnCayleyMatrix, CStarRing.norm_one]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Closed-form Crank--Nicolson precession update $m_{\mathrm{next}} = A m_{\mathrm{prev}}$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cnPrecessionUpdate (dt : ℝ) (a mPrev : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (cnCayleyMatrix dt (WithLp.ofLp a) *ᵥ WithLp.ofLp mPrev)

theorem cnPrecessionUpdate_def (dt : ℝ) (a mPrev : EuclideanSpace ℝ (Fin 3)) :
    cnPrecessionUpdate dt a mPrev =
      WithLp.toLp 2 (cnCayleyMatrix dt (WithLp.ofLp a) *ᵥ WithLp.ofLp mPrev) := by rfl

@[simp, grind =]
theorem ofLp_cnPrecessionUpdate (dt : ℝ) (a mPrev : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (cnPrecessionUpdate dt a mPrev) =
      cnCayleyMatrix dt (WithLp.ofLp a) *ᵥ WithLp.ofLp mPrev := by rfl

/-- Exact Euclidean norm preservation $\|A m_{\mathrm{prev}}\|_2 = \|m_{\mathrm{prev}}\|_2$ for
`cnPrecessionUpdate`. -/
@[simp]
theorem norm_cnPrecessionUpdate (dt : ℝ) (a mPrev : EuclideanSpace ℝ (Fin 3)) :
    ‖cnPrecessionUpdate dt a mPrev‖ = ‖mPrev‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_dotProduct_ofLp, norm_sq_eq_dotProduct_ofLp, ofLp_cnPrecessionUpdate,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_mul_cnCayleyMatrix,
    one_mulVec]

/-- Because $A \in \mathrm{SO}(3)$, `cnPrecessionUpdate` commutes with `euclidCross`. -/
theorem euclidCross_cnPrecessionUpdate (dt : ℝ) (a u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (cnPrecessionUpdate dt a u) (cnPrecessionUpdate dt a v) =
      cnPrecessionUpdate dt a (euclidCross u v) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_euclidCross, ofLp_cnPrecessionUpdate, ofLp_cnPrecessionUpdate, ofLp_cnPrecessionUpdate,
    ofLp_euclidCross,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
      (cnCayleyMatrix_mem_specialOrthogonalGroup dt (WithLp.ofLp a))]

/-- For $\Delta t \neq 0$, `cnPrecessionUpdate dt a mPrev` satisfies the Crank--Nicolson precession
step from `mPrev`. -/
theorem isCrankNicolsonPrecessionStep_cnPrecessionUpdate {dt : ℝ} (hdt : dt ≠ 0)
    (a mPrev : EuclideanSpace ℝ (Fin 3)) :
    IsCrankNicolsonPrecessionStep dt a mPrev (cnPrecessionUpdate dt a mPrev) := by
  have hdet : IsUnit (cnLhsMatrix dt (WithLp.ofLp a)).det :=
    (Matrix.isUnit_iff_isUnit_det (cnLhsMatrix dt (WithLp.ofLp a))).mp
      (isUnit_cnLhsMatrix dt (WithLp.ofLp a))
  rw [isCrankNicolsonPrecessionStep_iff_cnLhsMatrix_mulVec hdt, ofLp_cnPrecessionUpdate,
    cnCayleyMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul]

/-- Characterization of the Crank--Nicolson precession step for $\Delta t \neq 0$:
$m_{\mathrm{next}}$ solves the step if and only if $m_{\mathrm{next}} = A m_{\mathrm{prev}}$. -/
theorem isCrankNicolsonPrecessionStep_iff_eq_cnPrecessionUpdate {dt : ℝ} (hdt : dt ≠ 0)
    (a mPrev mNext : EuclideanSpace ℝ (Fin 3)) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      mNext = cnPrecessionUpdate dt a mPrev := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isCrankNicolsonPrecessionStep_cnPrecessionUpdate hdt a mPrev⟩
  have hdet : IsUnit (cnLhsMatrix dt (WithLp.ofLp a)).det :=
    (Matrix.isUnit_iff_isUnit_det (cnLhsMatrix dt (WithLp.ofLp a))).mp
      (isUnit_cnLhsMatrix dt (WithLp.ofLp a))
  have hmat := (isCrankNicolsonPrecessionStep_iff_cnLhsMatrix_mulVec hdt a mPrev mNext).mp h
  apply WithLp.ofLp_injective 2
  rw [ofLp_cnPrecessionUpdate, cnCayleyMatrix_def, ← mulVec_mulVec, ← hmat, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- **Unconditional unique solvability** of each Crank--Nicolson linear precession step for every
nonzero step size $\Delta t \neq 0$, field vector $a$, and previous state $m_{\mathrm{prev}}$. -/
theorem existsUnique_isCrankNicolsonPrecessionStep {dt : ℝ} (hdt : dt ≠ 0)
    (a mPrev : EuclideanSpace ℝ (Fin 3)) :
    ∃! mNext, IsCrankNicolsonPrecessionStep dt a mPrev mNext := by
  refine ⟨cnPrecessionUpdate dt a mPrev,
    isCrankNicolsonPrecessionStep_cnPrecessionUpdate hdt a mPrev, fun mNext h ↦ ?_⟩
  exact (isCrankNicolsonPrecessionStep_iff_eq_cnPrecessionUpdate hdt a mPrev mNext).mp h

/-! ### 3. Entrywise inverse of $M_+$ and discrepancy analysis for the displayed formula -/

/-- Entrywise formula for $M_+^{-1} = \frac{1}{S}(I + \beta \hat{a} + \beta^2 a a^\mathsf{T})$ with
$\beta = \Delta t / 2$ and $S = 1 + \beta^2 (a_1^2 + a_2^2 + a_3^2)$. -/
theorem cnLhsMatrix_inv_apply (dt : ℝ) (a : Fin 3 → ℝ) (i j : Fin 3) :
    (cnLhsMatrix dt a)⁻¹ i j =
      (cnCayleyScale dt a)⁻¹ *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          (dt / 2) * TauCeti.crossProductMatrix ℝ a i j +
          (dt / 2) ^ 2 * a i * a j) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦
    (1 : Matrix (Fin 3) (Fin 3) ℝ) r c +
      (dt / 2) * TauCeti.crossProductMatrix ℝ a r c +
      (dt / 2) ^ 2 * a r * a c
  suffices hinv : (cnLhsMatrix dt a)⁻¹ = (cnCayleyScale dt a)⁻¹ • M by
    rw [hinv, Matrix.smul_apply, smul_eq_mul]
    rfl
  apply Matrix.inv_eq_right_inv
  have hS : cnCayleyScale dt a ≠ 0 := (cnCayleyScale_pos dt a).ne'
  ext r c
  rw [mul_smul_comm, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ hS, cnCayleyScale_def, cnLhsMatrix_def]
  dsimp only [M, of_apply]
  rw [TauCeti.crossProductMatrix_apply]
  fin_cases r <;> fin_cases c <;>
    · dsimp [Matrix.one_apply, of_apply]; simp only [Matrix.cons_val]; ring

/-- The $3 \times 3$ matrix with diagonal entries $(1 + \beta^2 a_i^2) / S$ and off-diagonal
entries $(\mp 2 \beta a_k + \beta^2 a_i a_j) / S$, where $\beta = \Delta t / 2$ and
$S = 1 + \beta^2 (a_1^2 + a_2^2 + a_3^2)$. -/
noncomputable def paperDisplayedCayleyMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let β := dt / 2
  (cnCayleyScale dt a)⁻¹ • Matrix.of
    ![![1 + β ^ 2 * a 0 ^ 2, -2 * β * a 2 + β ^ 2 * a 0 * a 1,
        2 * β * a 1 + β ^ 2 * a 0 * a 2],
      ![2 * β * a 2 + β ^ 2 * a 0 * a 1, 1 + β ^ 2 * a 1 ^ 2,
        -2 * β * a 0 + β ^ 2 * a 1 * a 2],
      ![-2 * β * a 1 + β ^ 2 * a 0 * a 2, 2 * β * a 0 + β ^ 2 * a 1 * a 2,
        1 + β ^ 2 * a 2 ^ 2]]

theorem paperDisplayedCayleyMatrix_def (dt : ℝ) (a : Fin 3 → ℝ) :
    paperDisplayedCayleyMatrix dt a =
      let β := dt / 2
      (cnCayleyScale dt a)⁻¹ • Matrix.of
        ![![1 + β ^ 2 * a 0 ^ 2, -2 * β * a 2 + β ^ 2 * a 0 * a 1,
            2 * β * a 1 + β ^ 2 * a 0 * a 2],
          ![2 * β * a 2 + β ^ 2 * a 0 * a 1, 1 + β ^ 2 * a 1 ^ 2,
            -2 * β * a 0 + β ^ 2 * a 1 * a 2],
          ![-2 * β * a 1 + β ^ 2 * a 0 * a 2, 2 * β * a 0 + β ^ 2 * a 1 * a 2,
            1 + β ^ 2 * a 2 ^ 2]] := by rfl

/-- At positive time step $\Delta t = 2 > 0$ and nonzero vector $a = (0, 0, 1)^\mathsf{T}$, the
displayed $3 \times 3$ matrix `paperDisplayedCayleyMatrix` differs from the true Cayley propagator
$A = M_+^{-1} M_-$. -/
theorem paperDisplayedCayleyMatrix_ne_cnCayleyMatrix :
    paperDisplayedCayleyMatrix 2 ![0, 0, 1] ≠ cnCayleyMatrix 2 ![0, 0, 1] := by
  rw [cnCayleyMatrix_eq_rodriguesCayleyMatrix]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [paperDisplayedCayleyMatrix_def, rodriguesCayleyMatrix_def,
    cnCayleyScale_def] at h00

private lemma norm_sq_paperDisplayedCayleyMatrix_e0 :
    ‖WithLp.toLp 2 (paperDisplayedCayleyMatrix 2 ![0, 0, 1] *ᵥ ![1, 0, 0])‖ ^ 2 = 5 / 4 := by
  rw [norm_sq_eq_dotProduct_ofLp]
  norm_num [paperDisplayedCayleyMatrix_def, cnCayleyScale_def, Matrix.mulVec, vec3_dotProduct]

private lemma norm_sq_e0 :
    ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
  rw [norm_sq_eq_dotProduct_ofLp]
  norm_num [vec3_dotProduct]

/-- At positive time step $\Delta t = 2 > 0$ and $a = (0, 0, 1)^\mathsf{T}$,
`paperDisplayedCayleyMatrix` fails to preserve the Euclidean norm of the unit magnetization vector
$e_1 = (1, 0, 0)^\mathsf{T}$. -/
theorem paperDisplayedCayleyMatrix_not_norm_preserving :
    ‖WithLp.toLp 2 (paperDisplayedCayleyMatrix 2 ![0, 0, 1] *ᵥ ![1, 0, 0])‖ ≠
      ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ := by
  intro h
  have hsq : ‖WithLp.toLp 2 (paperDisplayedCayleyMatrix 2 ![0, 0, 1] *ᵥ ![1, 0, 0])‖ ^ 2 =
      ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by rw [h]
  rw [norm_sq_paperDisplayedCayleyMatrix_e0, norm_sq_e0] at hsq
  norm_num at hsq

open scoped Matrix.Norms.L2Operator in
/-- At positive time step $\Delta t = 2 > 0$ and $a = (0, 0, 1)^\mathsf{T}$, the spectral $2$-norm
of `paperDisplayedCayleyMatrix` is strictly greater than $1$, hence not equal to $1$. -/
theorem l2_opNorm_paperDisplayedCayleyMatrix_ne_one :
    ‖paperDisplayedCayleyMatrix 2 ![0, 0, 1]‖ ≠ 1 := by
  intro hnorm
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he0 : ‖e0‖ = 1 := by
    have hsq := norm_sq_e0
    nlinarith [norm_nonneg e0]
  have hle : ‖WithLp.toLp 2 (paperDisplayedCayleyMatrix 2 ![0, 0, 1] *ᵥ ![1, 0, 0])‖ ≤
      ‖paperDisplayedCayleyMatrix 2 ![0, 0, 1]‖ * ‖e0‖ :=
    Matrix.l2_opNorm_mulVec (paperDisplayedCayleyMatrix 2 ![0, 0, 1]) e0
  rw [hnorm, he0, mul_one] at hle
  have hsq_le : ‖WithLp.toLp 2 (paperDisplayedCayleyMatrix 2 ![0, 0, 1] *ᵥ ![1, 0, 0])‖ ^ 2 ≤
      1 ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr hle
  rw [norm_sq_paperDisplayedCayleyMatrix_e0] at hsq_le
  norm_num at hsq_le

/-- At positive time step $\Delta t = 2 > 0$ and $a = (0, 0, 1)^\mathsf{T}$, the determinant
$\mathrm{det}(A) = 1$ of the Cayley propagator does not equal the scale factor
$S = 1 + \beta^2 (a_1^2 + a_2^2 + a_3^2) = 2$. -/
theorem det_cnCayleyMatrix_ne_cnCayleyScale :
    (cnCayleyMatrix 2 ![0, 0, 1]).det ≠ cnCayleyScale 2 ![0, 0, 1] := by
  rw [det_cnCayleyMatrix]
  norm_num [cnCayleyScale_def]

end Papers.arxiv_2602_12676
