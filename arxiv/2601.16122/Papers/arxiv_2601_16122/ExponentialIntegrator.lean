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

public import Papers.arxiv_2601_16122.CanonicalLLG
public import Papers.arxiv_2601_16122.RodriguesExponential

/-!
# Exponential Integrators for the Canonical Landau-Lifshitz-Gilbert Equation

This module formalizes the time-discretized canonical skew-symmetric Landau-Lifshitz-Gilbert
(LLG) generator and exponential time-stepping schemes (`arXiv:2601.16122v1`, §3), under standard
Lean axioms:
* the time-discretized generator $\bm{W}^{\Delta t} = \Delta t \, \bm{W}$ and axial vector
  $\bm{w}^{\Delta t}$ (`discreteLLGMatrix`, `discreteLLGVector`), together with their exact
  Rodrigues expansion and Taylor-regularized approximation error bound,
* the generalized exponential update $\bm{m}_{n+1} = \exp(\bm{W}_{n+\xi}^{\Delta t}) \bm{m}_n$
  (`expXiUpdate`) and implicit exponential residual `expResidual`, together with exact
  $\mathrm{SO}(3)$ norm conservation and residual-tolerance stability, and
* the $\xi$-interpolated exponential scheme (`xiInterp`, `expXiLLGMatrix`, `expXiLLGUpdate`)
  covering explicit ($\xi = 0$), averaged midpoint ($\xi = 1/2$), and implicit ($\xi = 1$)
  exponential updates.

## Main declarations

* `Papers.arxiv_2601_16122.discreteLLGMatrix`, `Papers.arxiv_2601_16122.discreteLLGVector`,
  `Papers.arxiv_2601_16122.transpose_discreteLLGMatrix`,
  `Papers.arxiv_2601_16122.discreteLLGMatrix_zero_damping`,
  `Papers.arxiv_2601_16122.exp_discreteLLGMatrix`,
  `Papers.arxiv_2601_16122.toEuclideanLin_exp_discreteLLGMatrix`,
  `Papers.arxiv_2601_16122.norm_toEuclideanLin_exp_discreteLLGMatrix_sub_regularized_le`.
* `Papers.arxiv_2601_16122.expXiUpdate`, `Papers.arxiv_2601_16122.norm_expXiUpdate_eq`,
  `Papers.arxiv_2601_16122.expResidual`,
  `Papers.arxiv_2601_16122.norm_eq_of_expResidual_eq_zero`,
  `Papers.arxiv_2601_16122.norm_eq_one_of_expResidual_eq_zero`,
  `Papers.arxiv_2601_16122.abs_norm_sub_norm_le_of_norm_expResidual_le`,
  `Papers.arxiv_2601_16122.abs_norm_sub_norm_le_norm_expResidual`.
* `Papers.arxiv_2601_16122.xiInterp`, `Papers.arxiv_2601_16122.xiInterp_zero`,
  `Papers.arxiv_2601_16122.xiInterp_one`, `Papers.arxiv_2601_16122.xiInterp_half`,
  `Papers.arxiv_2601_16122.expXiLLGMatrix`,
  `Papers.arxiv_2601_16122.transpose_expXiLLGMatrix`,
  `Papers.arxiv_2601_16122.expXiLLGMatrix_zero`, `Papers.arxiv_2601_16122.expXiLLGMatrix_half`,
  `Papers.arxiv_2601_16122.expXiLLGMatrix_one`, `Papers.arxiv_2601_16122.expXiLLGUpdate`,
  `Papers.arxiv_2601_16122.expXiLLGUpdate_eq_expXiUpdate`,
  `Papers.arxiv_2601_16122.norm_expXiLLGUpdate_eq`,
  `Papers.arxiv_2601_16122.expXiLLGUpdate_zero_eq`,
  `Papers.arxiv_2601_16122.expXiLLGUpdate_half_eq`,
  `Papers.arxiv_2601_16122.expXiLLGUpdate_one_eq`,
  `Papers.arxiv_2601_16122.expResidual_eq_zero_iff_expXiLLGUpdate`.

## Source correspondence

* `sec_magnetic_field_equations.tex` (lines 154–176, 257–259,
  296–309):
  - $\xi$-interpolated exponential updates ,
    , and discrete generator  (lines 154–176):
    `discreteLLGMatrix`, `discreteLLGVector`, `transpose_discreteLLGMatrix`,
    `discreteLLGMatrix_zero_damping`, `expXiUpdate`, `norm_expXiUpdate_eq`, `xiInterp`,
    `expXiLLGMatrix`, `expXiLLGUpdate`, `expXiLLGUpdate_eq_expXiUpdate`,
    `norm_expXiLLGUpdate_eq`, `expXiLLGUpdate_zero_eq`, `expXiLLGUpdate_half_eq`,
    `expXiLLGUpdate_one_eq`.
  - Rodrigues exponential  (lines 257–259) and Taylor-regularized
    approximation  (lines 306–309) for `discreteLLGMatrix`:
    `exp_discreteLLGMatrix`, `toEuclideanLin_exp_discreteLLGMatrix`,
    `norm_toEuclideanLin_exp_discreteLLGMatrix_sub_regularized_le`.
  - Implicit exponential residual  (lines 296–302): `expResidual`,
    `norm_eq_of_expResidual_eq_zero`, `norm_eq_one_of_expResidual_eq_zero`,
    `abs_norm_sub_norm_le_of_norm_expResidual_le`, `abs_norm_sub_norm_le_norm_expResidual`,
    `expResidual_eq_zero_iff_expXiLLGUpdate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Nat

namespace Papers.arxiv_2601_16122

/-! ### Time-Discretized Canonical LLG Generator and Implicit Exponential Residual -/

/-- Time-discretized canonical LLG generator
$\bm{W}^{\Delta t}(\bm{m}, \bm{H}) = \Delta t \, \bm{W}(\bm{m}, \bm{H})$. -/
def discreteLLGMatrix (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Δt • canonicalLLGMatrix γ α H m

/-- Definitional unfolding of `discreteLLGMatrix`. -/
theorem discreteLLGMatrix_def (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    discreteLLGMatrix γ α Δt H m = Δt • canonicalLLGMatrix γ α H m := by rfl

/-- Entrywise evaluation of `discreteLLGMatrix`. -/
@[simp, grind =] theorem discreteLLGMatrix_apply (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : discreteLLGMatrix γ α Δt H m i j = Δt * canonicalLLGMatrix γ α H m i j := by
  rfl

/-- Expansion $\bm{W}^{\Delta t} = \beta \Delta t (\bm{\Omega}_{[\bm{H}]} -
\alpha \, \bm{\Omega}_{[\bm{H} \times \bm{m}]})$. -/
theorem discreteLLGMatrix_eq_llgBeta (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    discreteLLGMatrix γ α Δt H m =
      (llgBeta γ α * Δt) • (axialMatrix H - α • axialMatrix (crossVec H m)) := by
  rw [discreteLLGMatrix_def, canonicalLLGMatrix_def, smul_smul, mul_comm]

/-- Time-discretized canonical axial vector $\bm{w}^{\Delta t} = \Delta t \, \bm{w}$. -/
def discreteLLGVector (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Δt • canonicalLLGVector γ α H m

/-- Definitional unfolding of `discreteLLGVector`. -/
theorem discreteLLGVector_def (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    discreteLLGVector γ α Δt H m = Δt • canonicalLLGVector γ α H m := by rfl

/-- Coordinate evaluation of `discreteLLGVector`. -/
@[simp, grind =] theorem discreteLLGVector_apply (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : discreteLLGVector γ α Δt H m i = Δt * canonicalLLGVector γ α H m i := by rfl

/-- Axial-matrix representation $\bm{W}^{\Delta t} = \bm{\Omega}_{[\bm{w}^{\Delta t}]}$. -/
theorem discreteLLGMatrix_eq_axialMatrix (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    discreteLLGMatrix γ α Δt H m = axialMatrix (discreteLLGVector γ α Δt H m) := by
  rw [discreteLLGMatrix_def, discreteLLGVector_def, canonicalLLGMatrix_eq_axialMatrix,
    axialMatrix_smul]

/-- Skew-symmetry of `discreteLLGMatrix`: $(\bm{W}^{\Delta t})^T = -\bm{W}^{\Delta t}$. -/
@[simp, grind =] theorem transpose_discreteLLGMatrix (γ α Δt : ℝ)
    (H m : EuclideanSpace ℝ (Fin 3)) :
    (discreteLLGMatrix γ α Δt H m)ᵀ = -discreteLLGMatrix γ α Δt H m := by
  rw [discreteLLGMatrix_eq_axialMatrix, transpose_axialMatrix]

/-- In the undamped limit $\alpha = 0$,
`discreteLLGMatrix γ 0 Δt H m = (Δt * γ) • axialMatrix H`. -/
theorem discreteLLGMatrix_zero_damping (γ Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    discreteLLGMatrix γ 0 Δt H m = (Δt * γ) • axialMatrix H := by
  rw [discreteLLGMatrix_def, canonicalLLGMatrix_zero_damping, smul_smul]

/-- Exact Rodrigues exponential expansion for `discreteLLGMatrix`:
$\exp(\bm{W}^{\Delta t}) = \bm{1} + \alpha_1(\|\bm{w}^{\Delta t}\|) \bm{W}^{\Delta t} +
\alpha_2(\|\bm{w}^{\Delta t}\|) (\bm{W}^{\Delta t})^2$. -/
theorem exp_discreteLLGMatrix (γ α Δt : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (discreteLLGMatrix γ α Δt H m) =
      1 + rodriguesAlpha1 ‖discreteLLGVector γ α Δt H m‖ • discreteLLGMatrix γ α Δt H m +
        rodriguesAlpha2 ‖discreteLLGVector γ α Δt H m‖ • (discreteLLGMatrix γ α Δt H m) ^ 2 := by
  rw [discreteLLGMatrix_eq_axialMatrix, exp_axialMatrix]

/-- Euclidean vector action of the Rodrigues matrix exponential $\exp(\bm{W}^{\Delta t})$:
$\exp(\bm{W}^{\Delta t}) \bm{m}_n = \bm{m}_n + \alpha_1(\|\bm{w}^{\Delta t}\|)
(\bm{w}^{\Delta t} \times \bm{m}_n) + \alpha_2(\|\bm{w}^{\Delta t}\|)
\bigl(\bm{w}^{\Delta t} \times (\bm{w}^{\Delta t} \times \bm{m}_n)\bigr)$. -/
theorem toEuclideanLin_exp_discreteLLGMatrix (γ α Δt : ℝ)
    (H m mCurr : EuclideanSpace ℝ (Fin 3)) :
    (NormedSpace.exp (discreteLLGMatrix γ α Δt H m)).toEuclideanLin mCurr =
      mCurr +
        rodriguesAlpha1 ‖discreteLLGVector γ α Δt H m‖ •
          crossVec (discreteLLGVector γ α Δt H m) mCurr +
        rodriguesAlpha2 ‖discreteLLGVector γ α Δt H m‖ •
          crossVec (discreteLLGVector γ α Δt H m)
            (crossVec (discreteLLGVector γ α Δt H m) mCurr) := by
  rw [discreteLLGMatrix_eq_axialMatrix, toEuclideanLin_exp_axialMatrix]

/-- Uniform matrix-action error bound for the Taylor-regularized exponential approximation of
`discreteLLGMatrix`. -/
theorem norm_toEuclideanLin_exp_discreteLLGMatrix_sub_regularized_le {ε : ℝ} (hε : 0 < ε)
    (γ α Δt : ℝ) (H m mCurr : EuclideanSpace ℝ (Fin 3)) :
    ‖(NormedSpace.exp (discreteLLGMatrix γ α Δt H m) -
        regularizedExpAxial ε (discreteLLGVector γ α Δt H m)).toEuclideanLin mCurr‖ ≤
      (ε ^ 8 / (9)! * ‖discreteLLGVector γ α Δt H m‖ +
        ε ^ 3 / (8)! * ‖discreteLLGVector γ α Δt H m‖ ^ 2) * ‖mCurr‖ := by
  rw [discreteLLGMatrix_eq_axialMatrix]
  exact norm_toEuclideanLin_exp_sub_regularizedExpAxial_le hε (discreteLLGVector γ α Δt H m) mCurr

/-- Generalized exponential update $\bm{m}_{n+1} = \exp(\bm{W}_{n+\xi}^{\Delta t}) \bm{m}_n$. -/
def expXiUpdate (W_xi : Matrix (Fin 3) (Fin 3) ℝ) (mCurr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (NormedSpace.exp W_xi).toEuclideanLin mCurr

/-- Definitional unfolding of `expXiUpdate`. -/
theorem expXiUpdate_def (W_xi : Matrix (Fin 3) (Fin 3) ℝ) (mCurr : EuclideanSpace ℝ (Fin 3)) :
    expXiUpdate W_xi mCurr = (NormedSpace.exp W_xi).toEuclideanLin mCurr := by rfl

/-- Coordinate evaluation of `expXiUpdate`. -/
@[simp, grind =] theorem expXiUpdate_apply (W_xi : Matrix (Fin 3) (Fin 3) ℝ)
    (mCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    expXiUpdate W_xi mCurr i = ((NormedSpace.exp W_xi).toEuclideanLin mCurr) i := by rfl

/-- Exact Euclidean norm preservation of `expXiUpdate` whenever $\bm{W}_{n+\xi}^T = -\bm{W}_{n+\xi}$
(covering explicit $\xi = 0$, midpoint $\xi = 1/2$, and implicit $\xi = 1$). -/
theorem norm_expXiUpdate_eq {W_xi : Matrix (Fin 3) (Fin 3) ℝ} (hW : W_xiᵀ = -W_xi)
    (mCurr : EuclideanSpace ℝ (Fin 3)) : ‖expXiUpdate W_xi mCurr‖ = ‖mCurr‖ := by
  rw [expXiUpdate_def]; exact norm_toEuclideanLin_exp_of_transpose_eq_neg hW mCurr

/-- Implicit exponential integrator residual
$\bm{R}_{\mathrm{exp}} = \bm{m}_{n+1} - \exp(\bm{W}_{n+1}^{\Delta t}) \bm{m}_n$. -/
def expResidual (γ α Δt : ℝ) (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mNext - (NormedSpace.exp (discreteLLGMatrix γ α Δt HNext mNext)).toEuclideanLin mCurr

/-- Definitional unfolding of `expResidual`. -/
theorem expResidual_def (γ α Δt : ℝ) (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    expResidual γ α Δt HNext mNext mCurr =
      mNext - (NormedSpace.exp (discreteLLGMatrix γ α Δt HNext mNext)).toEuclideanLin mCurr := by
  rfl

/-- Coordinate evaluation of `expResidual`. -/
@[simp, grind =] theorem expResidual_apply (γ α Δt : ℝ)
    (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    expResidual γ α Δt HNext mNext mCurr i = mNext i -
      ((NormedSpace.exp (discreteLLGMatrix γ α Δt HNext mNext)).toEuclideanLin mCurr) i := by rfl

/-- Vanishing of `expResidual` is equivalent to
$\bm{m}_{n+1} = \exp(\bm{W}_{n+1}^{\Delta t}) \bm{m}_n$. -/
@[simp, grind =] theorem expResidual_eq_zero_iff {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)} :
    expResidual γ α Δt HNext mNext mCurr = 0 ↔
      mNext = (NormedSpace.exp (discreteLLGMatrix γ α Δt HNext mNext)).toEuclideanLin mCurr := by
  rw [expResidual_def, sub_eq_zero]

/-- Exact norm conservation of the implicit exponential LLG integrator:
$\bm{R}_{\mathrm{exp}} = \bm{0} \implies \|\bm{m}_{n+1}\| = \|\bm{m}_n\|$. -/
theorem norm_eq_of_expResidual_eq_zero {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : expResidual γ α Δt HNext mNext mCurr = 0) : ‖mNext‖ = ‖mCurr‖ := by
  rw [expResidual_eq_zero_iff.mp h]
  exact norm_toEuclideanLin_exp_of_transpose_eq_neg
    (transpose_discreteLLGMatrix γ α Δt HNext mNext) mCurr

/-- Unit-sphere preservation of the implicit exponential LLG integrator. -/
theorem norm_eq_one_of_expResidual_eq_zero {γ α Δt : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : expResidual γ α Δt HNext mNext mCurr = 0) (hm : ‖mCurr‖ = 1) : ‖mNext‖ = 1 := by
  rw [norm_eq_of_expResidual_eq_zero h, hm]

/-- Residual-tolerance stability: $\|\bm{R}_{\mathrm{exp}}\| \le \mathrm{tol} \implies
\bigl|\|\bm{m}_{n+1}\| - \|\bm{m}_n\|\bigr| \le \mathrm{tol}$. -/
theorem abs_norm_sub_norm_le_of_norm_expResidual_le {γ α Δt tol : ℝ}
    {HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)}
    (h : ‖expResidual γ α Δt HNext mNext mCurr‖ ≤ tol) : |‖mNext‖ - ‖mCurr‖| ≤ tol := by
  set u := (NormedSpace.exp (discreteLLGMatrix γ α Δt HNext mNext)).toEuclideanLin mCurr
  have hu : ‖u‖ = ‖mCurr‖ := norm_toEuclideanLin_exp_of_transpose_eq_neg
    (transpose_discreteLLGMatrix γ α Δt HNext mNext) mCurr
  rw [← hu]; exact (abs_norm_sub_norm_le mNext u).trans h

/-- Parameter-free residual norm stability:
$\bigl|\|\bm{m}_{n+1}\| - \|\bm{m}_n\|\bigr| \le \|\bm{R}_{\mathrm{exp}}\|$. -/
theorem abs_norm_sub_norm_le_norm_expResidual (γ α Δt : ℝ)
    (HNext mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    |‖mNext‖ - ‖mCurr‖| ≤ ‖expResidual γ α Δt HNext mNext mCurr‖ :=
  abs_norm_sub_norm_le_of_norm_expResidual_le le_rfl

/-! ### $\xi$-Interpolated Exponential LLG Scheme -/

/-- Linear time-level interpolation $(\bullet)_{n+\xi} = (1 - \xi)\bullet_n + \xi\bullet_{n+1}$
between current and next time levels. -/
def xiInterp (ξ : ℝ) (uCurr uNext : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - ξ) • uCurr + ξ • uNext

/-- Definitional unfolding of `xiInterp`. -/
theorem xiInterp_def (ξ : ℝ) (uCurr uNext : EuclideanSpace ℝ (Fin 3)) :
    xiInterp ξ uCurr uNext = (1 - ξ) • uCurr + ξ • uNext := by rfl

/-- Coordinate evaluation of `xiInterp`. -/
@[simp, grind =] theorem xiInterp_apply (ξ : ℝ) (uCurr uNext : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : xiInterp ξ uCurr uNext i = (1 - ξ) * uCurr i + ξ * uNext i := by rfl

/-- At $\xi = 0$, `xiInterp` returns the current-step vector `uCurr`. -/
@[simp, grind =] theorem xiInterp_zero (uCurr uNext : EuclideanSpace ℝ (Fin 3)) :
    xiInterp 0 uCurr uNext = uCurr := by
  ext i; simp only [xiInterp_apply]; ring

/-- At $\xi = 1$, `xiInterp` returns the next-step vector `uNext`. -/
@[simp, grind =] theorem xiInterp_one (uCurr uNext : EuclideanSpace ℝ (Fin 3)) :
    xiInterp 1 uCurr uNext = uNext := by
  ext i; simp only [xiInterp_apply]; ring

/-- At $\xi = 1/2$, `xiInterp` returns the midpoint average
$\frac{1}{2}(\bm{u}_n + \bm{u}_{n+1})$. -/
@[grind =] theorem xiInterp_half (uCurr uNext : EuclideanSpace ℝ (Fin 3)) :
    xiInterp (1 / 2) uCurr uNext = (1 / 2 : ℝ) • (uCurr + uNext) := by
  ext i; simp only [xiInterp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Simp-normal form of `xiInterp_half` at $\xi = 2^{-1}$. -/
@[simp] theorem xiInterp_inv_two (uCurr uNext : EuclideanSpace ℝ (Fin 3)) :
    xiInterp (2⁻¹ : ℝ) uCurr uNext = (2⁻¹ : ℝ) • (uCurr + uNext) := by
  simpa only [one_div] using xiInterp_half uCurr uNext

/-- $\xi$-interpolated time-discretized canonical LLG generator matrix
$\bm{W}_{n+\xi}^{\Delta t} = \bm{W}^{\Delta t}(\bm{H}_{n+\xi}^{\mathrm{eff}}, \bm{m}_{n+\xi})$. -/
def expXiLLGMatrix (γ α Δt ξ : ℝ) (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  discreteLLGMatrix γ α Δt (xiInterp ξ HCurr HNext) (xiInterp ξ mCurr mNext)

/-- Definitional unfolding of `expXiLLGMatrix`. -/
theorem expXiLLGMatrix_def (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext =
      discreteLLGMatrix γ α Δt (xiInterp ξ HCurr HNext) (xiInterp ξ mCurr mNext) := by rfl

/-- Entrywise evaluation of `expXiLLGMatrix`. -/
@[simp, grind =] theorem expXiLLGMatrix_apply (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext i j =
      discreteLLGMatrix γ α Δt (xiInterp ξ HCurr HNext) (xiInterp ξ mCurr mNext) i j := by rfl

/-- Skew-symmetry of `expXiLLGMatrix`:
$(\bm{W}_{n+\xi}^{\Delta t})^T = -\bm{W}_{n+\xi}^{\Delta t}$. -/
@[simp, grind =] theorem transpose_expXiLLGMatrix (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    (expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext)ᵀ =
      -expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext := by
  rw [expXiLLGMatrix_def, transpose_discreteLLGMatrix]

/-- Explicit exponential Euler specialization ($\xi = 0$):
$\bm{W}_{n+0}^{\Delta t} = \bm{W}_n^{\Delta t}$. -/
@[simp, grind =] theorem expXiLLGMatrix_zero (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGMatrix γ α Δt 0 HCurr HNext mCurr mNext =
      discreteLLGMatrix γ α Δt HCurr mCurr := by
  rw [expXiLLGMatrix_def, xiInterp_zero, xiInterp_zero]

/-- Averaged exponential midpoint specialization ($\xi = 1/2$):
$\bm{W}_{n+1/2}^{\Delta t} = \bm{W}^{\Delta t}\bigl(\frac{1}{2}(\bm{H}_n + \bm{H}_{n+1}),
\frac{1}{2}(\bm{m}_n + \bm{m}_{n+1})\bigr)$. -/
@[grind =] theorem expXiLLGMatrix_half (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGMatrix γ α Δt (1 / 2) HCurr HNext mCurr mNext =
      discreteLLGMatrix γ α Δt
        ((1 / 2 : ℝ) • (HCurr + HNext)) ((1 / 2 : ℝ) • (mCurr + mNext)) := by
  rw [expXiLLGMatrix_def, xiInterp_half, xiInterp_half]

/-- Simp-normal form of `expXiLLGMatrix_half` at $\xi = 2^{-1}$. -/
@[simp] theorem expXiLLGMatrix_inv_two (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGMatrix γ α Δt (2⁻¹ : ℝ) HCurr HNext mCurr mNext =
      discreteLLGMatrix γ α Δt
        ((2⁻¹ : ℝ) • (HCurr + HNext)) ((2⁻¹ : ℝ) • (mCurr + mNext)) := by
  simpa only [one_div] using expXiLLGMatrix_half γ α Δt HCurr HNext mCurr mNext

/-- Implicit exponential Euler specialization ($\xi = 1$):
$\bm{W}_{n+1}^{\Delta t} = \bm{W}^{\Delta t}(\bm{H}_{n+1}^{\mathrm{eff}}, \bm{m}_{n+1})$. -/
@[simp, grind =] theorem expXiLLGMatrix_one (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGMatrix γ α Δt 1 HCurr HNext mCurr mNext =
      discreteLLGMatrix γ α Δt HNext mNext := by
  rw [expXiLLGMatrix_def, xiInterp_one, xiInterp_one]

/-- $\xi$-interpolated exponential LLG update
$\exp(\bm{W}_{n+\xi}^{\Delta t}) \bm{m}_n$. -/
def expXiLLGUpdate (γ α Δt ξ : ℝ) (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (NormedSpace.exp (expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext)).toEuclideanLin mCurr

/-- Definitional unfolding of `expXiLLGUpdate`. -/
theorem expXiLLGUpdate_def (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGUpdate γ α Δt ξ HCurr HNext mCurr mNext =
      (NormedSpace.exp (expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext)).toEuclideanLin
        mCurr := by rfl

/-- Coordinate evaluation of `expXiLLGUpdate`. -/
@[simp, grind =] theorem expXiLLGUpdate_apply (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    expXiLLGUpdate γ α Δt ξ HCurr HNext mCurr mNext i =
      ((NormedSpace.exp (expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext)).toEuclideanLin
        mCurr) i := by rfl

/-- Characterization of `expXiLLGUpdate` in terms of `expXiUpdate` applied to
`expXiLLGMatrix`. -/
theorem expXiLLGUpdate_eq_expXiUpdate (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGUpdate γ α Δt ξ HCurr HNext mCurr mNext =
      expXiUpdate (expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext) mCurr := by
  rw [expXiLLGUpdate_def, expXiUpdate_def]

/-- Exact Euclidean norm preservation of `expXiLLGUpdate` for every $\xi \in \mathbb{R}$. -/
theorem norm_expXiLLGUpdate_eq (γ α Δt ξ : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    ‖expXiLLGUpdate γ α Δt ξ HCurr HNext mCurr mNext‖ = ‖mCurr‖ := by
  rw [expXiLLGUpdate_def]
  exact norm_toEuclideanLin_exp_of_transpose_eq_neg
    (transpose_expXiLLGMatrix γ α Δt ξ HCurr HNext mCurr mNext) mCurr

/-- At $\xi = 0$, `expXiLLGUpdate` reduces to the explicit exponential Euler update
$\exp(\bm{W}_n^{\Delta t}) \bm{m}_n$. -/
@[simp, grind =] theorem expXiLLGUpdate_zero_eq (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGUpdate γ α Δt 0 HCurr HNext mCurr mNext =
      (NormedSpace.exp (discreteLLGMatrix γ α Δt HCurr mCurr)).toEuclideanLin mCurr := by
  rw [expXiLLGUpdate_def, expXiLLGMatrix_zero]

/-- At $\xi = 1/2$, `expXiLLGUpdate` reduces to the averaged exponential midpoint update
$\exp(\bm{W}_{n+1/2}^{\Delta t}) \bm{m}_n$. -/
@[grind =] theorem expXiLLGUpdate_half_eq (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGUpdate γ α Δt (1 / 2) HCurr HNext mCurr mNext =
      (NormedSpace.exp (discreteLLGMatrix γ α Δt
        ((1 / 2 : ℝ) • (HCurr + HNext)) ((1 / 2 : ℝ) • (mCurr + mNext)))).toEuclideanLin mCurr := by
  rw [expXiLLGUpdate_def, expXiLLGMatrix_half]

/-- At $\xi = 1$, `expXiLLGUpdate` reduces to the implicit exponential Euler update
$\exp(\bm{W}_{n+1}^{\Delta t}) \bm{m}_n$. -/
@[simp, grind =] theorem expXiLLGUpdate_one_eq (γ α Δt : ℝ)
    (HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)) :
    expXiLLGUpdate γ α Δt 1 HCurr HNext mCurr mNext =
      (NormedSpace.exp (discreteLLGMatrix γ α Δt HNext mNext)).toEuclideanLin mCurr := by
  rw [expXiLLGUpdate_def, expXiLLGMatrix_one]

/-- Vanishing of `expResidual` is equivalent to the $\xi = 1$ fixed-point equation
$\bm{m}_{n+1} = \mathrm{expXiLLGUpdate}(\gamma, \alpha, \Delta t, 1, \bm{H}_n, \bm{H}_{n+1},
\bm{m}_n, \bm{m}_{n+1})$. -/
theorem expResidual_eq_zero_iff_expXiLLGUpdate {γ α Δt : ℝ}
    {HCurr HNext mCurr mNext : EuclideanSpace ℝ (Fin 3)} :
    expResidual γ α Δt HNext mNext mCurr = 0 ↔
      mNext = expXiLLGUpdate γ α Δt 1 HCurr HNext mCurr mNext := by
  rw [expResidual_eq_zero_iff, expXiLLGUpdate_one_eq]

end Papers.arxiv_2601_16122
