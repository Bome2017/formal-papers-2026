module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.CayleyHamilton
public import Papers.arxiv_2601_16122.ExponentialIntegrator

/-!
# Implicit Time-Integration Schemes for the Canonical LLG Equation

This module formalizes the skew-symmetric resolvent identities, backward Euler scheme, post-step
radial renormalization, and implicit midpoint rule for the canonical Landau-Lifshitz-Gilbert (LLG)
equation (`arXiv:2601.16122v1`, §3), under standard Lean axioms:
* skew-symmetric resolvents $(1 - \bm{A})^{-1}$ and the closed-form axial resolvent inverse
  (`inv_one_sub_axialMatrix`),
* backward Euler norm balance and strict shrinkage (`backwardEulerResidual`), post-step
  renormalization (`normalizeVec`), and the mismatch of the printed duplicated-$\Delta t$
  right-hand side (`printedBE1aRHS`), and
* the printed vs. standard implicit midpoint rule (`midpointAvg`, `midpointLLGMatrix`,
  `printedMidpointResidual`, `midpointResidual`), the norm-loss counterexample for the printed
  form, unconditional norm preservation for the standard midpoint rule, and its equivalence with
  the orthogonal Cayley transform.

## Main declarations

* `Papers.arxiv_2601_16122.norm_one_sub_skew_sq`,
  `Papers.arxiv_2601_16122.isUnit_one_sub_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.one_sub_skew_toEuclideanLin_eq_iff`,
  `Papers.arxiv_2601_16122.one_sub_axialMatrix_mul_resolvent`,
  `Papers.arxiv_2601_16122.resolvent_mul_one_sub_axialMatrix`,
  `Papers.arxiv_2601_16122.inv_one_sub_axialMatrix`.
* `Papers.arxiv_2601_16122.backwardEulerResidual`,
  `Papers.arxiv_2601_16122.norm_sq_eq_of_backwardEulerResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_le_of_backwardEulerResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_lt_of_backwardEulerResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_le_norm_add_norm_backwardEulerResidual`,
  `Papers.arxiv_2601_16122.printedBE1aRHS`,
  `Papers.arxiv_2601_16122.printedBE1aRHS_eq_backwardEuler_iff`,
  `Papers.arxiv_2601_16122.printedBE1aRHS_ne_backwardEuler`,
  `Papers.arxiv_2601_16122.printedBE1aRHS_ne_backwardEuler_witness`,
  `Papers.arxiv_2601_16122.normalizeVec`, `Papers.arxiv_2601_16122.norm_normalizeVec`,
  `Papers.arxiv_2601_16122.backwardEulerResidual_normalizeVec_zero_damping`,
  `Papers.arxiv_2601_16122.backwardEulerResidual_normalizeVec_ne_zero`.
* `Papers.arxiv_2601_16122.midpointAvg`, `Papers.arxiv_2601_16122.midpointLLGMatrix`,
  `Papers.arxiv_2601_16122.transpose_midpointLLGMatrix`,
  `Papers.arxiv_2601_16122.printedMidpointResidual`,
  `Papers.arxiv_2601_16122.printedMidpointResidual_zero_damping_const_field`,
  `Papers.arxiv_2601_16122.norm_sq_eq_of_printedMidpointResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_le_of_printedMidpointResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_lt_of_printedMidpointResidual_eq_zero`,
  `Papers.arxiv_2601_16122.printedMidpointResidual_not_norm_preserving`,
  `Papers.arxiv_2601_16122.midpointResidual`,
  `Papers.arxiv_2601_16122.midpointResidual_eq_cayley_linear`,
  `Papers.arxiv_2601_16122.norm_eq_of_midpointResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_eq_one_of_midpointResidual_eq_zero`,
  `Papers.arxiv_2601_16122.abs_norm_sq_sub_norm_sq_le_midpointResidual`,
  `Papers.arxiv_2601_16122.midpointResidual_eq_zero_iff_orthCayley`.

## Source correspondence

* `sec_magnetic_field_equations.tex` (lines 335–381):
  - Backward Euler , ,  and midpoint rule
    , : `norm_one_sub_skew_sq`,
    `isUnit_one_sub_of_transpose_eq_neg`, `one_sub_skew_toEuclideanLin_eq_iff`,
    `one_sub_axialMatrix_mul_resolvent`, `resolvent_mul_one_sub_axialMatrix`,
    `inv_one_sub_axialMatrix`, `backwardEulerResidual`,
    `norm_sq_eq_of_backwardEulerResidual_eq_zero`, `norm_le_of_backwardEulerResidual_eq_zero`,
    `norm_lt_of_backwardEulerResidual_eq_zero`, `norm_le_norm_add_norm_backwardEulerResidual`,
    `printedBE1aRHS`, `printedBE1aRHS_eq_backwardEuler_iff`, `printedBE1aRHS_ne_backwardEuler`,
    `printedBE1aRHS_ne_backwardEuler_witness`, `normalizeVec`, `norm_normalizeVec`,
    `backwardEulerResidual_normalizeVec_zero_damping`,
    `backwardEulerResidual_normalizeVec_ne_zero`, `midpointAvg`, `midpointLLGMatrix`,
    `transpose_midpointLLGMatrix`, `printedMidpointResidual`,
    `printedMidpointResidual_zero_damping_const_field`,
    `norm_sq_eq_of_printedMidpointResidual_eq_zero`, `norm_le_of_printedMidpointResidual_eq_zero`,
    `norm_lt_of_printedMidpointResidual_eq_zero`,
    `printedMidpointResidual_not_norm_preserving`, `midpointResidual`,
    `midpointResidual_eq_cayley_linear`, `norm_eq_of_midpointResidual_eq_zero`,
    `norm_eq_one_of_midpointResidual_eq_zero`, `abs_norm_sq_sub_norm_sq_le_midpointResidual`,
    `midpointResidual_eq_zero_iff_orthCayley`.

## Formalization Notes

* In `sec_magnetic_field_equations.tex` (line 349,
  `arXiv:2601.16122v1`),  writes
  $\bm{m}_{n+1} \approx \bm{m}_n + \Delta t \, \bm{W}_{n+1}^{\Delta t} \bm{m}_{n+1}$
  (`printedBE1aRHS`), duplicating the $\Delta t$ factor already absorbed into
  $\bm{W}_{n+1}^{\Delta t} = \Delta t \, \bm{W}_{n+1}$. We formalize the
  exact agreement iff `printedBE1aRHS_eq_backwardEuler_iff`, mismatch
  `printedBE1aRHS_ne_backwardEuler`, and concrete unit-sphere witness
  `printedBE1aRHS_ne_backwardEuler_witness`, while `backwardEulerResidual` follows
  and  (`(\bm{1} - \bm{W}_{n+1}^{\Delta t})\bm{m}_{n+1} - \bm{m}_n`).
* In `sec_magnetic_field_equations.tex` (lines 364 and 377,
  `arXiv:2601.16122v1`), the midpoint velocity and residual apply $\bm{W}_{n+1/2}$ to $\bm{m}_{n+1}$
  rather than $\bm{m}_{n+1/2} = \frac{1}{2}(\bm{m}_{n+1} + \bm{m}_n)$, giving
  $\bm{R}_{MR} := (\bm{1} - \bm{W}^{\Delta t}_{n+1/2}) \bm{m}_{n+1} - \bm{m}_n$, which exhibits
  general-damping norm shrinkage (`norm_sq_eq_of_printedMidpointResidual_eq_zero`,
  `norm_le_of_printedMidpointResidual_eq_zero`, `norm_lt_of_printedMidpointResidual_eq_zero`). For
  $\alpha = 0$ and constant $\bm{H}^{\mathrm{eff}}$, this printed residual reduces to backward Euler
  (`printedMidpointResidual_zero_damping_const_field`) and strictly shrinks the norm under undamped
  precession (`printedMidpointResidual_not_norm_preserving`), unlike the norm-preserving midpoint
  rule of Bartels and Prohl (2007) and `sec_examples.tex` (lines 299–327). Evaluating the rate at
  $\bm{m}_{n+1/2}$ gives `midpointResidual`, preserving $\|\bm{m}_{n+1}\| = \|\bm{m}_n\|$
  unconditionally (`norm_eq_of_midpointResidual_eq_zero`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

/-! ### Skew-Symmetric Resolvents, Backward Euler, and Post-Step Renormalization -/

/-- Pythagorean norm identity $\|(1 - \bm{A}) \bm{v}\|^2 = \|\bm{v}\|^2 + \|\bm{A} \bm{v}\|^2$ when
$\bm{A}^T = -\bm{A}$. -/
theorem norm_one_sub_skew_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(1 - A).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 + ‖A.toEuclideanLin v‖ ^ 2 := by
  have horth : ⟪v, -A.toEuclideanLin v⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_self_toEuclideanLin_of_transpose_eq_neg hA, neg_zero]
  calc
    ‖(1 - A).toEuclideanLin v‖ ^ 2 = ‖v + (-A.toEuclideanLin v)‖ ^ 2 := by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, sub_eq_add_neg]
    _ = ‖v‖ ^ 2 + ‖-A.toEuclideanLin v‖ ^ 2 := by
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    _ = ‖v‖ ^ 2 + ‖A.toEuclideanLin v‖ ^ 2 := by rw [norm_neg]

/-- Invertibility of $1 - \bm{A}$ for any skew-symmetric $3 \times 3$ matrix
$\bm{A}^T = -\bm{A}$. -/
theorem isUnit_one_sub_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 - A) :=
  Matrix.isUnit_one_sub_of_mem_skewAdjoint (Matrix.mem_skewAdjoint_matrix_iff.mpr hA)

/-- Linear system inversion equivalence $(1 - \bm{A}) \bm{u} = \bm{v} \iff
\bm{u} = (1 - \bm{A})^{-1} \bm{v}$ when $\bm{A}^T = -\bm{A}$. -/
theorem one_sub_skew_toEuclideanLin_eq_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A)
    {u v : EuclideanSpace ℝ (Fin 3)} :
    (1 - A).toEuclideanLin u = v ↔ u = (1 - A)⁻¹.toEuclideanLin v := by
  have hd : IsUnit (1 - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_transpose_eq_neg hA)
  exact ⟨fun h ↦ by
      rw [← h, ← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hd, toEuclideanLin_one_apply],
    fun h ↦ by
      rw [h, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hd, toEuclideanLin_one_apply]⟩

private lemma axialMatrix_mul_outerMatrix_self (w : EuclideanSpace ℝ (Fin 3)) :
    axialMatrix w * outerMatrix w w = 0 := by
  refine matrix_fin_three_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three];
      simp only [axialMatrix_zero_zero, axialMatrix_zero_one, axialMatrix_zero_two,
        axialMatrix_one_zero, axialMatrix_one_one, axialMatrix_one_two, axialMatrix_two_zero,
        axialMatrix_two_one, axialMatrix_two_two, outerMatrix_apply, Matrix.zero_apply]; ring)

private lemma outerMatrix_self_mul_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    outerMatrix w w * axialMatrix w = 0 := by
  refine matrix_fin_three_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three];
      simp only [axialMatrix_zero_zero, axialMatrix_zero_one, axialMatrix_zero_two,
        axialMatrix_one_zero, axialMatrix_one_one, axialMatrix_one_two, axialMatrix_two_zero,
        axialMatrix_two_one, axialMatrix_two_two, outerMatrix_apply, Matrix.zero_apply]; ring)

/-- Right inverse identity $(1 - \bm{\Omega}_{[\bm{w}]}) \cdot (1 + \|\bm{w}\|^2)^{-1}
(1 + \bm{\Omega}_{[\bm{w}]} + \bm{w} \otimes \bm{w}) = \bm{1}$. -/
theorem one_sub_axialMatrix_mul_resolvent (w : EuclideanSpace ℝ (Fin 3)) :
    (1 - axialMatrix w) * ((1 + ‖w‖ ^ 2)⁻¹ • (1 + axialMatrix w + outerMatrix w w)) = 1 := by
  have hne : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have hprod : (1 - axialMatrix w) * (1 + axialMatrix w + outerMatrix w w) =
      (1 + ‖w‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, ← sq,
      axialMatrix_mul_outerMatrix_self, axialMatrix_sq_eq_outer_sub_norm_sq]; module
  rw [Matrix.mul_smul, hprod, inv_smul_smul₀ hne]

/-- Left inverse identity $(1 + \|\bm{w}\|^2)^{-1}
(1 + \bm{\Omega}_{[\bm{w}]} + \bm{w} \otimes \bm{w}) (1 - \bm{\Omega}_{[\bm{w}]}) = \bm{1}$. -/
theorem resolvent_mul_one_sub_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    ((1 + ‖w‖ ^ 2)⁻¹ • (1 + axialMatrix w + outerMatrix w w)) * (1 - axialMatrix w) = 1 := by
  have hne : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have hprod : (1 + axialMatrix w + outerMatrix w w) * (1 - axialMatrix w) =
      (1 + ‖w‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, ← sq,
      outerMatrix_self_mul_axialMatrix, axialMatrix_sq_eq_outer_sub_norm_sq]; module
  rw [Matrix.smul_mul, hprod, inv_smul_smul₀ hne]

/-- Closed-form inverse $(1 - \bm{\Omega}_{[\bm{w}]})^{-1} = (1 + \|\bm{w}\|^2)^{-1}
(1 + \bm{\Omega}_{[\bm{w}]} + \bm{w} \otimes \bm{w})$. -/
theorem inv_one_sub_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    (1 - axialMatrix w)⁻¹ = (1 + ‖w‖ ^ 2)⁻¹ • (1 + axialMatrix w + outerMatrix w w) :=
  Matrix.inv_eq_right_inv (one_sub_axialMatrix_mul_resolvent w)

/-- Backward Euler residual
$\bm{R}_{\mathrm{BE}} = (1 - \bm{W}_{n+1}^{\Delta t}) \bm{m}_{n+1} - \bm{m}_n$. -/
def backwardEulerResidual (γ α Δt : ℝ) (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext - mCurr

/-- Definitional unfolding of `backwardEulerResidual`. -/
theorem backwardEulerResidual_def (γ α Δt : ℝ) (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    backwardEulerResidual γ α Δt HNext mNext mCurr =
      (1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext - mCurr := by rfl

/-- Coordinate evaluation of `backwardEulerResidual`. -/
@[simp, grind =] theorem backwardEulerResidual_apply (γ α Δt : ℝ)
    (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    backwardEulerResidual γ α Δt HNext mNext mCurr i =
      ((1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext) i - mCurr i := by rfl

/-- Vanishing characterization of `backwardEulerResidual`. -/
@[simp, grind =] theorem backwardEulerResidual_eq_zero_iff {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)} :
    backwardEulerResidual γ α Δt HNext mNext mCurr = 0 ↔
      (1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext = mCurr := by
  rw [backwardEulerResidual_def, sub_eq_zero]

/-- Equivalence with $\bm{m}_{n+1} = \bm{m}_n + \Delta t \, \bm{W}_{n+1} \bm{m}_{n+1}$. -/
theorem backwardEulerResidual_eq_zero_iff_update {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)} :
    backwardEulerResidual γ α Δt HNext mNext mCurr = 0 ↔
      mNext = mCurr + Δt • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext := by
  rw [backwardEulerResidual_eq_zero_iff, discreteLLGMatrix_def, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_iff_eq_add]

/-- Printed right-hand side of , writing
$\bm{m}_n + \Delta t \, \bm{W}_{n+1}^{\Delta t} \bm{m}_{n+1}$ with a duplicated $\Delta t$
factor relative to  and . -/
def printedBE1aRHS (γ α Δt : ℝ) (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mCurr + Δt • (discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext

/-- Definitional unfolding of `printedBE1aRHS`. -/
theorem printedBE1aRHS_def (γ α Δt : ℝ) (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    printedBE1aRHS γ α Δt HNext mNext mCurr =
      mCurr + Δt • (discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext := by rfl

/-- Coordinate evaluation of `printedBE1aRHS`. -/
@[simp, grind =] theorem printedBE1aRHS_apply (γ α Δt : ℝ)
    (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    printedBE1aRHS γ α Δt HNext mNext mCurr i =
      mCurr i + Δt * ((discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext) i := by rfl

/-- Exact characterization of when the printed right-hand side of  agrees with
the backward Euler update $\bm{m}_n + \Delta t \, \bm{W}_{n+1} \bm{m}_{n+1}$: this happens if and
only if $\Delta t = 0$, $\Delta t = 1$, or $\bm{W}_{n+1}\bm{m}_{n+1} = \bm{0}$. -/
theorem printedBE1aRHS_eq_backwardEuler_iff (γ α Δt : ℝ)
    (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    printedBE1aRHS γ α Δt HNext mNext mCurr =
        mCurr + Δt • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext ↔
      Δt = 0 ∨ Δt = 1 ∨ (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext = 0 := by
  rw [printedBE1aRHS_def, discreteLLGMatrix_def, map_smul, LinearMap.smul_apply, smul_smul,
    add_left_cancel_iff, ← sub_eq_zero, ← sub_smul, smul_eq_zero]
  have hfac : Δt * Δt - Δt = Δt * (Δt - 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, or_assoc]

/-- Whenever $\Delta t \ne 0$, $\Delta t \ne 1$, and $\bm{W}_{n+1}\bm{m}_{n+1} \ne \bm{0}$,
the printed right-hand side of  differs from the backward Euler right-hand side
$\bm{m}_n + \Delta t \, \bm{W}_{n+1} \bm{m}_{n+1}$. -/
theorem printedBE1aRHS_ne_backwardEuler {γ α Δt : ℝ} {HNext mNext : EuclideanSpace ℝ (Fin 3)}
    (hΔt0 : Δt ≠ 0) (hΔt1 : Δt ≠ 1)
    (hvel : (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext ≠ 0)
    (mCurr : EuclideanSpace ℝ (Fin 3)) :
    printedBE1aRHS γ α Δt HNext mNext mCurr ≠
      mCurr + Δt • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext := by
  intro heq
  rw [printedBE1aRHS_def, discreteLLGMatrix_def, map_smul, LinearMap.smul_apply, smul_smul] at heq
  have hsmul :
      (Δt * Δt) • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext =
        Δt • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext :=
    add_left_cancel heq
  have hzero : (Δt * Δt - Δt) • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext = 0 := by
    rw [sub_smul, hsmul, sub_self]
  rcases smul_eq_zero.mp hzero with hcoeff | hv
  · exact absurd (show Δt * (Δt - 1) = 0 by linarith) (mul_ne_zero hΔt0 (sub_ne_zero.mpr hΔt1))
  · exact hvel hv

/-- Concrete unit-sphere witness for `printedBE1aRHS_ne_backwardEuler`: for
$\bm{m}_{n+1} = [1, 0, 0]^T$, $\bm{H}_{n+1} = [0, 0, H_3]^T$ ($H_3 > 0$), $\gamma > 0$,
$\Delta t > 0$, and $\Delta t \ne 1$, `printedBE1aRHS` differs from the backward Euler update. -/
theorem printedBE1aRHS_ne_backwardEuler_witness {γ α Δt H₃ : ℝ} (hγ : 0 < γ) (hΔt : 0 < Δt)
    (hΔt1 : Δt ≠ 1) (hH : 0 < H₃) (mCurr : EuclideanSpace ℝ (Fin 3)) :
    let mNext := vec3 1 0 0
    let HNext := vec3 0 0 H₃
    ‖mNext‖ = 1 ∧
      printedBE1aRHS γ α Δt HNext mNext mCurr ≠
        mCurr + Δt • (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext := by
  intro mNext HNext
  have hm : ‖mNext‖ = 1 := by simp [mNext, norm_vec3]
  have hcross : crossVec mNext HNext ≠ 0 := by
    intro hc
    have h1 : crossVec mNext HNext 1 = -H₃ := by simp [mNext, HNext]
    rw [hc, PiLp.zero_apply] at h1
    linarith
  have hvel : (canonicalLLGMatrix γ α HNext mNext).toEuclideanLin mNext ≠ 0 := fun h0 ↦
    hcross ((toEuclideanLin_canonicalLLGMatrix_eq_zero_iff hγ.ne' α HNext mNext).mp h0)
  exact ⟨hm, printedBE1aRHS_ne_backwardEuler hΔt.ne' hΔt1 hvel mCurr⟩

/-- Squared-norm balance of backward Euler: $\bm{R}_{\mathrm{BE}} = \bm{0} \implies
\|\bm{m}_n\|^2 = \|\bm{m}_{n+1}\|^2 + \|\bm{W}_{n+1}^{\Delta t} \bm{m}_{n+1}\|^2$. -/
theorem norm_sq_eq_of_backwardEulerResidual_eq_zero {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : backwardEulerResidual γ α Δt HNext mNext mCurr = 0) :
    ‖mCurr‖ ^ 2 =
      ‖mNext‖ ^ 2 + ‖(discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext‖ ^ 2 := by
  rw [← backwardEulerResidual_eq_zero_iff.mp h]
  exact norm_one_sub_skew_sq (transpose_discreteLLGMatrix γ α Δt HNext mNext) mNext

/-- Monotonic norm non-increase of backward Euler:
$\bm{R}_{\mathrm{BE}} = \bm{0} \implies \|\bm{m}_{n+1}\| \le \|\bm{m}_n\|$. -/
theorem norm_le_of_backwardEulerResidual_eq_zero {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : backwardEulerResidual γ α Δt HNext mNext mCurr = 0) : ‖mNext‖ ≤ ‖mCurr‖ := by
  have hsq : ‖mNext‖ ^ 2 ≤ ‖mCurr‖ ^ 2 := by
    rw [norm_sq_eq_of_backwardEulerResidual_eq_zero h]
    linarith [sq_nonneg ‖(discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext‖]
  nlinarith [norm_nonneg mNext, norm_nonneg mCurr]

/-- Strict norm shrinkage of backward Euler whenever
$\bm{W}_{n+1}^{\Delta t} \bm{m}_{n+1} \ne \bm{0}$. -/
theorem norm_lt_of_backwardEulerResidual_eq_zero {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : backwardEulerResidual γ α Δt HNext mNext mCurr = 0)
    (hvel : (discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext ≠ 0) :
    ‖mNext‖ < ‖mCurr‖ := by
  have hpos : 0 < ‖(discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hvel)
  have hsq : ‖mNext‖ ^ 2 < ‖mCurr‖ ^ 2 := by
    rw [norm_sq_eq_of_backwardEulerResidual_eq_zero h]; linarith
  nlinarith [norm_nonneg mNext, norm_nonneg mCurr]

/-- Residual-tolerance norm stability bound for backward Euler (, line 358):
$\|\bm{m}_{n+1}\| \le \|\bm{m}_n\| + \|\bm{R}_{\mathrm{BE}}\|$. -/
theorem norm_le_norm_add_norm_backwardEulerResidual (γ α Δt : ℝ)
    (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    ‖mNext‖ ≤ ‖mCurr‖ + ‖backwardEulerResidual γ α Δt HNext mNext mCurr‖ := by
  have hsq : ‖mNext‖ ^ 2 ≤
      ‖(1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext‖ ^ 2 := by
    rw [norm_one_sub_skew_sq (transpose_discreteLLGMatrix γ α Δt HNext mNext) mNext]
    linarith [sq_nonneg ‖(discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext‖]
  have hle : ‖mNext‖ ≤ ‖(1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext‖ := by
    nlinarith [norm_nonneg mNext,
      norm_nonneg ((1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext)]
  have hsplit : (1 - discreteLLGMatrix γ α Δt HNext mNext).toEuclideanLin mNext =
      mCurr + backwardEulerResidual γ α Δt HNext mNext mCurr := by
    rw [backwardEulerResidual_def, add_sub_cancel]
  rw [hsplit] at hle
  exact hle.trans (norm_add_le mCurr _)

/-- Post-step radial projection `normalizeVec v = ‖v‖⁻¹ • v` onto the unit sphere. -/
def normalizeVec (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v

/-- Definitional unfolding of `normalizeVec`. -/
theorem normalizeVec_def (v : EuclideanSpace ℝ (Fin 3)) : normalizeVec v = ‖v‖⁻¹ • v := by rfl

/-- Coordinate evaluation of `normalizeVec`. -/
@[simp, grind =] theorem normalizeVec_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    normalizeVec v i = ‖v‖⁻¹ * v i := by rfl

/-- `normalizeVec` maps zero to zero. -/
@[simp, grind =] theorem normalizeVec_zero : normalizeVec 0 = 0 := by simp [normalizeVec_def]

/-- For every nonzero vector $\bm{v} \ne \bm{0}$, `normalizeVec v` has unit norm. -/
theorem norm_normalizeVec {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ‖normalizeVec v‖ = 1 := by
  rw [normalizeVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Exact undamped backward Euler residual after post-step renormalization:
$\bm{R}_{\mathrm{BE}}(\tilde{\bm{m}} / \|\tilde{\bm{m}}\|) =
(\|\tilde{\bm{m}}\|^{-1} - 1) \bm{m}_n$. -/
theorem backwardEulerResidual_normalizeVec_zero_damping {γ Δt : ℝ}
    {HNext mTilde mCurr : EuclideanSpace ℝ (Fin 3)}
    (hres : backwardEulerResidual γ 0 Δt HNext mTilde mCurr = 0) :
    backwardEulerResidual γ 0 Δt HNext (normalizeVec mTilde) mCurr =
      (‖mTilde‖⁻¹ - 1) • mCurr := by
  have heq := backwardEulerResidual_eq_zero_iff.mp hres
  have hgen : discreteLLGMatrix γ 0 Δt HNext (normalizeVec mTilde) =
      discreteLLGMatrix γ 0 Δt HNext mTilde := by
    rw [discreteLLGMatrix_zero_damping, discreteLLGMatrix_zero_damping]
  rw [backwardEulerResidual_def, hgen, normalizeVec_def, map_smul, heq, sub_smul, one_smul]

/-- Post-step renormalization restores unit length for any nontrivial backward Euler step, but at
$\alpha = 0$ the renormalized vector violates the converged backward Euler residual equation. -/
theorem backwardEulerResidual_normalizeVec_ne_zero {γ α Δt : ℝ}
    {HNext mTilde mCurr : EuclideanSpace ℝ (Fin 3)}
    (hres : backwardEulerResidual γ α Δt HNext mTilde mCurr = 0) (hmCurr : ‖mCurr‖ = 1)
    (hvel : (discreteLLGMatrix γ α Δt HNext mTilde).toEuclideanLin mTilde ≠ 0) :
    mTilde ≠ 0 ∧ ‖normalizeVec mTilde‖ = 1 ∧
      (α = 0 → backwardEulerResidual γ 0 Δt HNext (normalizeVec mTilde) mCurr ≠ 0) := by
  have hmTilde : mTilde ≠ 0 := fun h0 ↦ hvel (by rw [h0, map_zero])
  refine ⟨hmTilde, norm_normalizeVec hmTilde, fun hα ↦ ?_⟩
  subst hα
  have hlt : ‖mTilde‖ < 1 := by
    simpa only [hmCurr] using norm_lt_of_backwardEulerResidual_eq_zero hres hvel
  have hinv_gt : 1 < ‖mTilde‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hmTilde)).mpr hlt
  have hCurr_ne : mCurr ≠ 0 := fun hc ↦ by rw [hc, norm_zero] at hmCurr; norm_num at hmCurr
  rw [backwardEulerResidual_normalizeVec_zero_damping hres]
  exact smul_ne_zero (by linarith) hCurr_ne

/-! ### Printed vs. Repaired Implicit Midpoint Rule and Cayley-Transform Bridge -/

/-- Midpoint average $(\bullet)_{n+1/2} = \frac{1}{2}(\bullet_{n+1} + \bullet_n)$. -/
def midpointAvg (uNext uCurr : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (uNext + uCurr)

/-- Definitional unfolding of `midpointAvg`. -/
theorem midpointAvg_def (uNext uCurr : EuclideanSpace ℝ (Fin 3)) :
    midpointAvg uNext uCurr = (1 / 2 : ℝ) • (uNext + uCurr) := by rfl

/-- Coordinate evaluation of `midpointAvg`. -/
@[simp, grind =] theorem midpointAvg_apply (uNext uCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    midpointAvg uNext uCurr i = (1 / 2 : ℝ) * (uNext i + uCurr i) := by rfl

/-- Midpoint average of a vector with itself. -/
@[simp, grind =] theorem midpointAvg_self (u : EuclideanSpace ℝ (Fin 3)) :
    midpointAvg u u = u := by ext i; simp only [midpointAvg_apply]; ring

/-- Connection between `midpointAvg` and the $\xi = 1/2$ time-level interpolation `xiInterp`. -/
theorem midpointAvg_eq_xiInterp_half (uNext uCurr : EuclideanSpace ℝ (Fin 3)) :
    midpointAvg uNext uCurr = xiInterp (1 / 2) uCurr uNext := by
  ext i; simp only [midpointAvg_apply, xiInterp_apply]; ring

/-- Time-discretized midpoint LLG generator matrix
$\bm{W}_{n+1/2}^{\Delta t} = \bm{W}^{\Delta t}(\bm{H}_{n+1/2}^{\mathrm{eff}}, \bm{m}_{n+1/2})$. -/
def midpointLLGMatrix (γ α Δt : ℝ) (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  discreteLLGMatrix γ α Δt (midpointAvg HNext HCurr) (midpointAvg mNext mCurr)

/-- Definitional unfolding of `midpointLLGMatrix`. -/
theorem midpointLLGMatrix_def (γ α Δt : ℝ) (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr =
      discreteLLGMatrix γ α Δt (midpointAvg HNext HCurr) (midpointAvg mNext mCurr) := by rfl

/-- Entrywise evaluation of `midpointLLGMatrix`. -/
@[simp, grind =] theorem midpointLLGMatrix_apply (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr i j =
      discreteLLGMatrix γ α Δt (midpointAvg HNext HCurr) (midpointAvg mNext mCurr) i j := by rfl

/-- Skew-symmetry of `midpointLLGMatrix`. -/
@[simp, grind =] theorem transpose_midpointLLGMatrix (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    (midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr)ᵀ =
      -midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr := by
  rw [midpointLLGMatrix_def, transpose_discreteLLGMatrix]

/-- Connection between `midpointLLGMatrix` and the $\xi = 1/2$ exponential generator
`expXiLLGMatrix`. -/
theorem midpointLLGMatrix_eq_expXiLLGMatrix_half (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr =
      expXiLLGMatrix γ α Δt (1 / 2) HCurr HNext mCurr mNext := by
  rw [midpointLLGMatrix_def, expXiLLGMatrix_def, midpointAvg_eq_xiInterp_half,
    midpointAvg_eq_xiInterp_half]

/-- Printed midpoint residual
$\bm{R}_{MR}^{\mathrm{printed}} = (1 - \bm{W}_{n+1/2}^{\Delta t}) \bm{m}_{n+1} - \bm{m}_n$. -/
def printedMidpointResidual (γ α Δt : ℝ) (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext - mCurr

/-- Definitional unfolding of `printedMidpointResidual`. -/
theorem printedMidpointResidual_def (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    printedMidpointResidual γ α Δt HNext HCurr mNext mCurr =
      (1 - midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext - mCurr := by rfl

/-- Coordinate evaluation of `printedMidpointResidual`. -/
@[simp, grind =] theorem printedMidpointResidual_apply (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    printedMidpointResidual γ α Δt HNext HCurr mNext mCurr i =
      ((1 - midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext) i -
        mCurr i := by rfl

/-- Vanishing characterization of `printedMidpointResidual`. -/
@[simp, grind =] theorem printedMidpointResidual_eq_zero_iff {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)} :
    printedMidpointResidual γ α Δt HNext HCurr mNext mCurr = 0 ↔
      (1 - midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext = mCurr := by
  rw [printedMidpointResidual_def, sub_eq_zero]

/-- For $\alpha = 0$ and constant field $\bm{H}$, `printedMidpointResidual` equals
`backwardEulerResidual`. -/
theorem printedMidpointResidual_zero_damping_const_field (γ Δt : ℝ)
    (H mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    printedMidpointResidual γ 0 Δt H H mNext mCurr =
      backwardEulerResidual γ 0 Δt H mNext mCurr := by
  rw [printedMidpointResidual_def, backwardEulerResidual_def, midpointLLGMatrix_def,
    midpointAvg_self, discreteLLGMatrix_zero_damping, discreteLLGMatrix_zero_damping]

/-- General-damping squared-norm balance of the printed midpoint residual
(, , lines 362–379):
$\bm{R}_{MR}^{\mathrm{printed}} = \bm{0} \implies
\|\bm{m}_n\|^2 = \|\bm{m}_{n+1}\|^2 + \|\bm{W}_{n+1/2}^{\Delta t} \bm{m}_{n+1}\|^2$. -/
theorem norm_sq_eq_of_printedMidpointResidual_eq_zero {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : printedMidpointResidual γ α Δt HNext HCurr mNext mCurr = 0) :
    ‖mCurr‖ ^ 2 =
      ‖mNext‖ ^ 2 +
        ‖(midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext‖ ^ 2 := by
  have heq := printedMidpointResidual_eq_zero_iff.mp h
  calc
    ‖mCurr‖ ^ 2 =
        ‖(1 - midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext‖ ^ 2 := by
      rw [heq]
    _ = ‖mNext‖ ^ 2 +
        ‖(midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext‖ ^ 2 :=
      norm_one_sub_skew_sq (transpose_midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr) mNext

/-- General-damping monotonic norm non-increase of the printed midpoint residual:
$\bm{R}_{MR}^{\mathrm{printed}} = \bm{0} \implies \|\bm{m}_{n+1}\| \le \|\bm{m}_n\|$. -/
theorem norm_le_of_printedMidpointResidual_eq_zero {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : printedMidpointResidual γ α Δt HNext HCurr mNext mCurr = 0) : ‖mNext‖ ≤ ‖mCurr‖ := by
  have hsq : ‖mNext‖ ^ 2 ≤ ‖mCurr‖ ^ 2 := by
    rw [norm_sq_eq_of_printedMidpointResidual_eq_zero h]
    linarith [sq_nonneg
      ‖(midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext‖]
  nlinarith [norm_nonneg mNext, norm_nonneg mCurr]

/-- General-damping strict norm shrinkage of the printed midpoint residual whenever
$\bm{W}_{n+1/2}^{\Delta t} \bm{m}_{n+1} \ne \bm{0}$. -/
theorem norm_lt_of_printedMidpointResidual_eq_zero {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : printedMidpointResidual γ α Δt HNext HCurr mNext mCurr = 0)
    (hvel :
      (midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext ≠ 0) :
    ‖mNext‖ < ‖mCurr‖ := by
  have hpos :
      0 < ‖(midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hvel)
  have hsq : ‖mNext‖ ^ 2 < ‖mCurr‖ ^ 2 := by
    rw [norm_sq_eq_of_printedMidpointResidual_eq_zero h]; linarith
  nlinarith [norm_nonneg mNext, norm_nonneg mCurr]

/-- Counterexample showing `printedMidpointResidual` strictly shrinks unit norm under undamped
precession: for $\bm{m}_0 = [1, 0, 0]^T$, $\bm{H} = [0, 0, H_3]^T$ ($H_3 > 0$), $\gamma > 0$,
$\Delta t > 0$, and $\alpha = 0$, the unique solution $\bm{m}_1$ satisfies
$\|\bm{m}_1\|^2 = (1 + (\gamma \Delta t H_3)^2)^{-1} < 1$, hence $\|\bm{m}_1\| \ne 1$. -/
theorem printedMidpointResidual_not_norm_preserving {γ Δt H₃ : ℝ} (hγ : 0 < γ) (hΔt : 0 < Δt)
    (hH : 0 < H₃) :
    let m₀ := vec3 1 0 0
    let H := vec3 0 0 H₃
    ‖m₀‖ = 1 ∧
      (∃! m₁ : EuclideanSpace ℝ (Fin 3), printedMidpointResidual γ 0 Δt H H m₁ m₀ = 0) ∧
      ∀ m₁ : EuclideanSpace ℝ (Fin 3),
        printedMidpointResidual γ 0 Δt H H m₁ m₀ = 0 →
          ‖m₁‖ ^ 2 = (1 + (γ * Δt * H₃) ^ 2)⁻¹ ∧ ‖m₁‖ ^ 2 < 1 ∧ ‖m₁‖ ≠ 1 := by
  intro m₀ H
  have hm₀ : ‖m₀‖ = 1 := by simp [m₀, norm_vec3]
  set ω := γ * Δt * H₃; set w := vec3 0 0 ω
  have hω_pos : 0 < ω := mul_pos (mul_pos hγ hΔt) hH
  have hgen : ∀ v : EuclideanSpace ℝ (Fin 3), discreteLLGMatrix γ 0 Δt H v = axialMatrix w := by
    intro v; rw [discreteLLGMatrix_zero_damping, ← axialMatrix_smul]; congr 1
    rw [smul_vec3]; simp only [mul_zero]; congr 1; ring
  have hsol_iff : ∀ m₁ : EuclideanSpace ℝ (Fin 3),
      printedMidpointResidual γ 0 Δt H H m₁ m₀ = 0 ↔ m₁ = (1 + ω ^ 2)⁻¹ • vec3 1 ω 0 := by
    intro m₁
    rw [printedMidpointResidual_zero_damping_const_field, backwardEulerResidual_eq_zero_iff,
      hgen m₁, one_sub_skew_toEuclideanLin_eq_iff (transpose_axialMatrix w),
      inv_one_sub_axialMatrix]
    have hw_sq : ‖w‖ ^ 2 = ω ^ 2 := by rw [norm_vec3_sq]; ring
    have hact : (1 + axialMatrix w + outerMatrix w w).toEuclideanLin m₀ = vec3 1 ω 0 := by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, toEuclideanLin_one_apply,
        toEuclideanLin_axialMatrix, toEuclideanLin_outerMatrix]
      have hinner : ⟪w, m₀⟫_ℝ = 0 := by simp [w, m₀]
      have hcross : crossVec w m₀ = vec3 0 ω 0 := ext_fin_three (by simp [w, m₀])
        (by simp [w, m₀]) (by simp [w, m₀])
      rw [hinner, zero_smul, add_zero, hcross, vec3_add]; simp
    rw [hw_sq, map_smul, LinearMap.smul_apply, hact]
  refine ⟨hm₀, ⟨(1 + ω ^ 2)⁻¹ • vec3 1 ω 0, (hsol_iff _).mpr rfl, fun y hy ↦ (hsol_iff y).mp hy⟩,
    fun m₁ hm₁ ↦ ?_⟩
  have hden_gt : 1 < 1 + ω ^ 2 := by linarith [sq_pos_of_pos hω_pos]
  have hden_pos : 0 < 1 + ω ^ 2 := by linarith
  have hsq : ‖m₁‖ ^ 2 = (1 + ω ^ 2)⁻¹ := by
    rw [(hsol_iff m₁).mp hm₁, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_vec3_sq]
    field_simp [hden_pos.ne']; ring
  have hlt : (1 + ω ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hden_gt
  refine ⟨hsq, hsq ▸ hlt, fun h1 ↦ ?_⟩; rw [h1, one_pow] at hsq; linarith

/-- Standard implicit midpoint residual
$\bm{R}_{MR} = \bm{m}_{n+1} - \bm{m}_n - \bm{W}_{n+1/2}^{\Delta t} \bm{m}_{n+1/2}$. -/
def midpointResidual (γ α Δt : ℝ) (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mNext - mCurr -
    (midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin (midpointAvg mNext mCurr)

/-- Definitional unfolding of `midpointResidual`. -/
theorem midpointResidual_def (γ α Δt : ℝ) (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    midpointResidual γ α Δt HNext HCurr mNext mCurr = mNext - mCurr -
      (midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin
        (midpointAvg mNext mCurr) := by rfl

/-- Coordinate evaluation of `midpointResidual`. -/
@[simp, grind =] theorem midpointResidual_apply (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    midpointResidual γ α Δt HNext HCurr mNext mCurr i = mNext i - mCurr i -
      ((midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin
        (midpointAvg mNext mCurr)) i := by rfl

/-- Vanishing characterization of `midpointResidual`. -/
@[simp, grind =] theorem midpointResidual_eq_zero_iff {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)} :
    midpointResidual γ α Δt HNext HCurr mNext mCurr = 0 ↔ mNext - mCurr =
      (midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin
        (midpointAvg mNext mCurr) := by
  rw [midpointResidual_def, sub_eq_zero]

/-- Symmetric Cayley linear form of `midpointResidual`:
$(1 - \frac{1}{2} \bm{W}_{n+1/2}^{\Delta t}) \bm{m}_{n+1} -
(1 + \frac{1}{2} \bm{W}_{n+1/2}^{\Delta t}) \bm{m}_n$. -/
theorem midpointResidual_eq_cayley_linear (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    midpointResidual γ α Δt HNext HCurr mNext mCurr =
      (1 - (1 / 2 : ℝ) • midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin mNext -
        (1 + (1 / 2 : ℝ) • midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin
          mCurr := by
  simp only [midpointResidual_def, midpointAvg_def, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply]
  module

/-- Unconditional exact Euclidean norm preservation of the implicit midpoint rule:
$\bm{R}_{MR} = \bm{0} \implies \|\bm{m}_{n+1}\| = \|\bm{m}_n\|$. -/
theorem norm_eq_of_midpointResidual_eq_zero {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : midpointResidual γ α Δt HNext HCurr mNext mCurr = 0) : ‖mNext‖ = ‖mCurr‖ := by
  have heq := midpointResidual_eq_zero_iff.mp h
  have horth : ⟪mNext - mCurr, midpointAvg mNext mCurr⟫_ℝ = 0 := by
    rw [heq]
    exact inner_toEuclideanLin_of_transpose_eq_neg
      (transpose_midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr) (midpointAvg mNext mCurr)
  have hdiff :
      ⟪mNext - mCurr, midpointAvg mNext mCurr⟫_ℝ = (1 / 2 : ℝ) * (‖mNext‖ ^ 2 - ‖mCurr‖ ^ 2) := by
    rw [midpointAvg_def, inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm mCurr mNext]; ring
  exact (sq_eq_sq₀ (norm_nonneg mNext) (norm_nonneg mCurr)).mp (by linarith)

/-- Unit-sphere preservation of the implicit midpoint rule. -/
theorem norm_eq_one_of_midpointResidual_eq_zero {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : midpointResidual γ α Δt HNext HCurr mNext mCurr = 0) (hm : ‖mCurr‖ = 1) : ‖mNext‖ = 1 := by
  rw [norm_eq_of_midpointResidual_eq_zero h, hm]

/-- Residual-tolerance squared-norm stability bound for the implicit midpoint rule
(, line 380):
$\bigl|\|\bm{m}_{n+1}\|^2 - \|\bm{m}_n\|^2\bigr| \le
2 \, \|\bm{R}_{MR}\| \, \|\bm{m}_{n+1/2}\|$. -/
theorem abs_norm_sq_sub_norm_sq_le_midpointResidual (γ α Δt : ℝ)
    (HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    |‖mNext‖ ^ 2 - ‖mCurr‖ ^ 2| ≤
      2 * ‖midpointResidual γ α Δt HNext HCurr mNext mCurr‖ * ‖midpointAvg mNext mCurr‖ := by
  have horth :
      ⟪(midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr).toEuclideanLin
          (midpointAvg mNext mCurr),
        midpointAvg mNext mCurr⟫_ℝ = 0 :=
    inner_toEuclideanLin_of_transpose_eq_neg
      (transpose_midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr) (midpointAvg mNext mCurr)
  have hdiff :
      ⟪mNext - mCurr, midpointAvg mNext mCurr⟫_ℝ = (1 / 2 : ℝ) * (‖mNext‖ ^ 2 - ‖mCurr‖ ^ 2) := by
    rw [midpointAvg_def, inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm mCurr mNext]; ring
  have hinner :
      ⟪midpointResidual γ α Δt HNext HCurr mNext mCurr, midpointAvg mNext mCurr⟫_ℝ =
        (1 / 2 : ℝ) * (‖mNext‖ ^ 2 - ‖mCurr‖ ^ 2) := by
    rw [midpointResidual_def, inner_sub_left, horth, sub_zero, hdiff]
  have hsq :
      ‖mNext‖ ^ 2 - ‖mCurr‖ ^ 2 =
        2 * ⟪midpointResidual γ α Δt HNext HCurr mNext mCurr, midpointAvg mNext mCurr⟫_ℝ := by
    linarith
  rw [hsq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

/-- Equivalence between `midpointResidual = 0` and the orthogonal Cayley transform update
$\bm{m}_{n+1} = \mathrm{Cay}\bigl(-\frac{1}{2} \bm{W}_{n+1/2}^{\Delta t}\bigr) \bm{m}_n$. -/
theorem midpointResidual_eq_zero_iff_orthCayley {γ α Δt : ℝ}
    {HNext HCurr mNext mCurr : EuclideanSpace ℝ (Fin 3)} :
    midpointResidual γ α Δt HNext HCurr mNext mCurr = 0 ↔ mNext =
      (Matrix.orthCayley (-(1 / 2 : ℝ) •
        midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr)).toEuclideanLin mCurr := by
  set W := midpointLLGMatrix γ α Δt HNext HCurr mNext mCurr
  have hskew : ((1 / 2 : ℝ) • W)ᵀ = -((1 / 2 : ℝ) • W) := by
    rw [Matrix.transpose_smul, transpose_midpointLLGMatrix, smul_neg]
  have hcay : Matrix.orthCayley (-(1 / 2 : ℝ) • W) =
      (1 - (1 / 2 : ℝ) • W)⁻¹ * (1 + (1 / 2 : ℝ) • W) := by
    rw [Matrix.orthCayley_eq_inv_mul, neg_smul, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [midpointResidual_eq_cayley_linear, sub_eq_zero, one_sub_skew_toEuclideanLin_eq_iff hskew,
    ← toEuclideanLin_mul_apply, hcay]

end Papers.arxiv_2601_16122
