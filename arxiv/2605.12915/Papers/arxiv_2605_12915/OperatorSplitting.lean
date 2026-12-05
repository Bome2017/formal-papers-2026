module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Linearized 2D Euler Symbols, Operator Splitting Defects, and Unitary Stability

Operator-splitting and Fourier-symbol analysis for Duraisamy (`arXiv:2605.12915v1`), contrasting
the baseline additive Roe--Barsukow (RB) point update against the Transported Acoustic Increment
(RB-TAI) multiplicative update on the frozen linearized 2D compressible Euler system:

1. **Frozen linearized 2D primitive Euler & acoustic matrices, commutativity, and unitarity**:
   `linAcousticMatX`, `linAcousticMatY`, `linEulerMatX`, `linEulerMatY`, `linEulerDirMat`,
   `advFourierSymbol`, `acousticFourierSymbol`, and `symmetrizerMat`. We prove exact commutativity
   $[A(\mathbf{k}), C(\mathbf{k})] = 0$, exponential factorization, real symmetry of the conjugated
   acoustic matrices, skew-Hermitianity of the symmetrized Fourier generators, and unitarity of the
   advective, acoustic, and composite propagators.
2. **Additive RB vs. transported RB-TAI splitting in Banach algebras and frozen Euler symbols**:
   `additiveSplitOp` ($E_B(\tau) = e^{\tau A} + e^{\tau C} - 1$), `transportedSplitOp`
   ($E_{\mathrm{tr}}(\tau) = e^{\tau A} + e^{\tau A}(e^{\tau C} - 1) = e^{\tau A} e^{\tau C}$),
   and `exactSplitOp` ($E_{\mathrm{ex}}(\tau) = e^{\tau(A + C)}$). We establish exactness of
   `transportedSplitOp` for commuting generators (and directly on the 2D Euler Fourier symbols),
   the additive cross-term defect $-(e^{\tau A} - 1)(e^{\tau C} - 1)$, general non-commuting
   second derivatives $-(AC + CA)$ vs. $[A, C] = AC - CA$, $O(\tau^2)$ and $O(\tau^3)$ remainder
   bounds, order-2 sharpness barriers, and a $2 \times 2$ matrix non-commuting witness.
3. **Unitary composition stability, copropagating Fourier amplification, and single Euler branch**:
   Unitary and linear-isometry norm preservation for multiplicative splitting vs. strict modulus
   amplification $|e^{-i\alpha} + e^{-i\beta} - 1| > 1$ (with $\sqrt{5}$ witness at
   $\alpha = \beta = \pi/2$) on copropagating Fourier modes, together with the single acoustic
   Euler branch expansion $\omega_0(\mathbf{k}) s c_0 K \Delta t^2 + O(\Delta t^3)$ and its
   $\Theta(h^2)$ order barrier under acoustic CFL scaling $\Delta t = \nu h$.

## Main declarations

- **Linearized Euler matrices & Fourier symbols**: `linAcousticMatX`, `linAcousticMatY`,
  `linEulerMatX`, `linEulerMatY`, `linEulerDirMat`, `linAcousticGenerator_mulVec`,
  `linEulerGenerator_mulVec`, `advFourierSymbol`, `acousticFourierSymbol`,
  `advFourierSymbol_add_acousticFourierSymbol`, `commute_advFourierSymbol_acousticFourierSymbol`,
  `exp_add_advFourierSymbol_acousticFourierSymbol`, `symmetrizerMat`, `symmetrizerInvMat`,
  `isUnit_symmetrizerMat`, `isSymm_symmetrizer_linAcousticMatX`,
  `isSymm_symmetrizer_linAcousticMatY`, `conjTranspose_advFourierSymbol`,
  `conjTranspose_symmetrizer_acousticFourierSymbol`, `exp_conjTranspose_mul_self_eq_one`,
  `exp_advFourierSymbol_unitary`, `exp_symmetrizer_acousticFourierSymbol_unitary`,
  `exp_symmetrizer_eulerFourierSymbol_unitary`.
- **Operator splitting & defects**: `additiveSplitOp`, `transportedSplitOp`, `exactSplitOp`,
  `transportedSplitOp_eq_mul`, `transportedSplitOp_eq_exactSplitOp_of_commute`,
  `additiveSplitOp_sub_exactSplitOp_of_commute`, `transportedSplitOp_eulerFourierSymbol_eq_exact`,
  `transportedSplitOp_eulerFourierSymbol_eq_reverse_mul`,
  `additiveSplitOp_eulerFourierSymbol_sub_exact`, `isBigO_exp_smul_sub_quadratic`,
  `isBigO_exp_smul_sub_cubic`, `additiveSplitOp_sub_exactSplitOp_isBigO`,
  `additiveSplitOp_sub_exactSplitOp_commute_isBigO`, `additiveSplitOp_sub_exactSplitOp_isBigO_sq`,
  `transportedSplitOp_sub_exactSplitOp_isBigO`, `transportedSplitOp_sub_exactSplitOp_isBigO_sq`,
  `iteratedDeriv_two_additiveSplitOp_sub_exactSplitOp_zero`,
  `iteratedDeriv_two_transportedSplitOp_sub_exactSplitOp_zero`,
  `not_isLittleO_additiveSplitOp_sub_exactSplitOp`,
  `not_isLittleO_transportedSplitOp_sub_exactSplitOp`,
  `additiveTransportedSplit_noncommuting_witness`.
- **Unitary stability & Fourier branch analysis**: `unitary_mul_mem`, `norm_unitary_mul_pow_le`,
  `norm_unitary_mul_pow`, `transportedSplitOp_mem_unitary`, `norm_transportedSplitOp_pow_le`,
  `norm_transportedSplitOp_pow`, `norm_comp_linearIsometry_apply`,
  `norm_comp_toContinuousLinearMap_pow_le`, `norm_comp_toContinuousLinearMap_pow`,
  `additiveFourierFactor`, `transportedFourierFactor`, `exactFourierFactor`,
  `transportedFourierFactor_eq_exact`, `additiveFourierFactor_sub_exact`,
  `norm_sq_additiveFourierFactor`, `norm_transportedFourierFactor`,
  `norm_transportedFourierFactor_pow`, `norm_exactFourierFactor`,
  `one_lt_norm_additiveFourierFactor`, `norm_additiveFourierFactor_pi_div_two`,
  `tendsto_norm_additiveFourierFactor_pow_atTop`, `deriv_additiveFourierFactor_sub_exact_zero`,
  `iteratedDeriv_two_additiveFourierFactor_sub_exact_zero`,
  `additiveFourierFactor_sub_exact_isBigO`, `eulerAcousticBranch_additiveDefect_isBigO`,
  `additiveFourierFactor_sub_exact_hyperbolic_isBigO`,
  `additiveFourierFactor_sub_exact_hyperbolic_isBigO_sq`,
  `not_isLittleO_additiveFourierFactor_sub_exact_hyperbolic`.

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 3.2 (L470–557): frozen linearized 2D primitive Euler generators and additive RB cross
    defect
  - Section 4.1 (L1039–1078): transported operator
    factorization and non-commuting commutator defect
  - Section 4.2 (L1237–1329): single-branch Fourier splitting defect and $\Theta(h^2)$ barrier
  - Section 5.1 (L1440–1487): symmetrized unitary composition vs.
    additive amplification

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open Asymptotics Filter Topology
open scoped Matrix Nat

/-! ### 1. Frozen Linearized 2D Euler Matrices, Fourier Symbols, and Weighted Unitarity -/

section LinearizedMatrices

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-- Frozen $x$-direction linearized acoustic matrix $M_x^{\mathrm{ac}}$ in primitive variables
$(\rho', u', v', p')^T$. -/
def linAcousticMatX (ρ₀ c₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ρ₀ | 1, 3 => 1 / ρ₀ | 3, 1 => ρ₀ * c₀ ^ 2 | _, _ => 0

/-- Definitional equation for `linAcousticMatX`. -/
theorem linAcousticMatX_def (ρ₀ c₀ : ℝ) :
    linAcousticMatX ρ₀ c₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => ρ₀ | 1, 3 => 1 / ρ₀ | 3, 1 => ρ₀ * c₀ ^ 2 | _, _ => 0 := by rfl

/-- Frozen $y$-direction linearized acoustic matrix $M_y^{\mathrm{ac}}$ in primitive variables
$(\rho', u', v', p')^T$. -/
def linAcousticMatY (ρ₀ c₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => ρ₀ | 2, 3 => 1 / ρ₀ | 3, 2 => ρ₀ * c₀ ^ 2 | _, _ => 0

/-- Definitional equation for `linAcousticMatY`. -/
theorem linAcousticMatY_def (ρ₀ c₀ : ℝ) :
    linAcousticMatY ρ₀ c₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => ρ₀ | 2, 3 => 1 / ρ₀ | 3, 2 => ρ₀ * c₀ ^ 2 | _, _ => 0 := by rfl

/-- Frozen $x$-direction linearized primitive Euler matrix $u_0 I_4 + M_x^{\mathrm{ac}}$. -/
def linEulerMatX (ρ₀ u₀ c₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  u₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + linAcousticMatX ρ₀ c₀

/-- Definitional equation for `linEulerMatX`. -/
theorem linEulerMatX_def (ρ₀ u₀ c₀ : ℝ) :
    linEulerMatX ρ₀ u₀ c₀ = u₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + linAcousticMatX ρ₀ c₀ := by rfl

/-- Frozen $y$-direction linearized primitive Euler matrix $v_0 I_4 + M_y^{\mathrm{ac}}$. -/
def linEulerMatY (ρ₀ v₀ c₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  v₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + linAcousticMatY ρ₀ c₀

/-- Definitional equation for `linEulerMatY`. -/
theorem linEulerMatY_def (ρ₀ v₀ c₀ : ℝ) :
    linEulerMatY ρ₀ v₀ c₀ = v₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + linAcousticMatY ρ₀ c₀ := by rfl

/-- Directional linearized primitive Euler matrix $k_x A_x + k_y A_y$. -/
def linEulerDirMat (ρ₀ u₀ v₀ c₀ kx ky : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kx • linEulerMatX ρ₀ u₀ c₀ + ky • linEulerMatY ρ₀ v₀ c₀

/-- Definitional equation for `linEulerDirMat`. -/
theorem linEulerDirMat_def (ρ₀ u₀ v₀ c₀ kx ky : ℝ) :
    linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky =
      kx • linEulerMatX ρ₀ u₀ c₀ + ky • linEulerMatY ρ₀ v₀ c₀ := by rfl

@[simp, grind =]
theorem linAcousticMatX_mulVec (ρ₀ c₀ : ℝ) (w : Fin 4 → ℝ) :
    linAcousticMatX ρ₀ c₀ *ᵥ w = ![ρ₀ * w 1, w 3 / ρ₀, 0, ρ₀ * c₀ ^ 2 * w 1] := by
  ext i; fin_cases i <;>
    simp [linAcousticMatX, Matrix.mulVec, dotProduct, Fin.sum_univ_four, div_eq_mul_inv, mul_comm]

@[simp, grind =]
theorem linAcousticMatY_mulVec (ρ₀ c₀ : ℝ) (w : Fin 4 → ℝ) :
    linAcousticMatY ρ₀ c₀ *ᵥ w = ![ρ₀ * w 2, 0, w 3 / ρ₀, ρ₀ * c₀ ^ 2 * w 2] := by
  ext i; fin_cases i <;>
    simp [linAcousticMatY, Matrix.mulVec, dotProduct, Fin.sum_univ_four, div_eq_mul_inv, mul_comm]

@[simp, grind =]
theorem linEulerMatX_mulVec (ρ₀ u₀ c₀ : ℝ) (w : Fin 4 → ℝ) :
    linEulerMatX ρ₀ u₀ c₀ *ᵥ w =
      ![u₀ * w 0 + ρ₀ * w 1, u₀ * w 1 + w 3 / ρ₀, u₀ * w 2,
        u₀ * w 3 + ρ₀ * c₀ ^ 2 * w 1] := by
  ext i; fin_cases i <;> simp [linEulerMatX, Matrix.add_mulVec, Matrix.smul_mulVec]

@[simp, grind =]
theorem linEulerMatY_mulVec (ρ₀ v₀ c₀ : ℝ) (w : Fin 4 → ℝ) :
    linEulerMatY ρ₀ v₀ c₀ *ᵥ w =
      ![v₀ * w 0 + ρ₀ * w 2, v₀ * w 1, v₀ * w 2 + w 3 / ρ₀,
        v₀ * w 3 + ρ₀ * c₀ ^ 2 * w 2] := by
  ext i; fin_cases i <;> simp [linEulerMatY, Matrix.add_mulVec, Matrix.smul_mulVec]

@[simp, grind =]
theorem linEulerDirMat_mulVec (ρ₀ u₀ v₀ c₀ kx ky : ℝ) (w : Fin 4 → ℝ) :
    linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ w =
      ![(u₀ * kx + v₀ * ky) * w 0 + ρ₀ * (kx * w 1 + ky * w 2),
        (u₀ * kx + v₀ * ky) * w 1 + (kx * w 3) / ρ₀,
        (u₀ * kx + v₀ * ky) * w 2 + (ky * w 3) / ρ₀,
        (u₀ * kx + v₀ * ky) * w 3 + ρ₀ * c₀ ^ 2 * (kx * w 1 + ky * w 2)] := by
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    (simp only [linEulerDirMat, Matrix.add_mulVec, Matrix.smul_mulVec, linEulerMatX_mulVec,
      linEulerMatY_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp; ring)

/-- Frozen acoustic spatial generator $C\mathbf{w} = -(\rho_0(u'_x + v'_y), p'_x/\rho_0,
p'_y/\rho_0, \rho_0 c_0^2(u'_x + v'_y))^T$ matching Section 3.2 of the paper. -/
theorem linAcousticGenerator_mulVec (ρ₀ c₀ : ℝ) (wx wy : Fin 4 → ℝ) :
    -(linAcousticMatX ρ₀ c₀ *ᵥ wx + linAcousticMatY ρ₀ c₀ *ᵥ wy) =
      -![ρ₀ * (wx 1 + wy 2), wx 3 / ρ₀, wy 3 / ρ₀, ρ₀ * c₀ ^ 2 * (wx 1 + wy 2)] := by
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    (simp only [linAcousticMatX_mulVec, linAcousticMatY_mulVec, Pi.neg_apply, Pi.add_apply];
      dsimp; ring)

/-- Frozen linearized primitive Euler spatial operator $(A + C)\mathbf{w}$ splits into scalar
advection $-(u_0 \mathbf{w}_x + v_0 \mathbf{w}_y)$ plus $C\mathbf{w}$
(Sec. 3.2, `\label{eq:lin-rho}`--`\label{eq:lin-p}`, L483--506). -/
theorem linEulerGenerator_mulVec (ρ₀ u₀ v₀ c₀ : ℝ) (wx wy : Fin 4 → ℝ) :
    -(linEulerMatX ρ₀ u₀ c₀ *ᵥ wx + linEulerMatY ρ₀ v₀ c₀ *ᵥ wy) =
      -(u₀ • wx + v₀ • wy) - (linAcousticMatX ρ₀ c₀ *ᵥ wx + linAcousticMatY ρ₀ c₀ *ᵥ wy) := by
  rw [linEulerMatX_def, linEulerMatY_def, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]; abel

/-- Complex Fourier advection generator symbol $A(\mathbf{k}) = -i (u_0 k_x + v_0 k_y) I_4$. -/
def advFourierSymbol (u₀ v₀ kx ky : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I * (u₀ * kx + v₀ * ky : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- Complex Fourier acoustic generator symbol
$C(\mathbf{k}) = -i (k_x M_x^{\mathrm{ac}} + k_y M_y^{\mathrm{ac}})$. -/
def acousticFourierSymbol (ρ₀ c₀ kx ky : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I * kx) • (linAcousticMatX ρ₀ c₀).map Complex.ofReal +
    (-Complex.I * ky) • (linAcousticMatY ρ₀ c₀).map Complex.ofReal

/-- Definitional equation for `advFourierSymbol`. -/
theorem advFourierSymbol_def (u₀ v₀ kx ky : ℝ) :
    advFourierSymbol u₀ v₀ kx ky =
      (-Complex.I * (u₀ * kx + v₀ * ky : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rfl

/-- Definitional equation for `acousticFourierSymbol`. -/
theorem acousticFourierSymbol_def (ρ₀ c₀ kx ky : ℝ) :
    acousticFourierSymbol ρ₀ c₀ kx ky =
      (-Complex.I * kx) • (linAcousticMatX ρ₀ c₀).map Complex.ofReal +
        (-Complex.I * ky) • (linAcousticMatY ρ₀ c₀).map Complex.ofReal := by rfl

/-- Sum of the advective and acoustic Fourier symbols equals $-i (k_x A_x + k_y A_y)$. -/
theorem advFourierSymbol_add_acousticFourierSymbol (ρ₀ u₀ v₀ c₀ kx ky : ℝ) :
    advFourierSymbol u₀ v₀ kx ky + acousticFourierSymbol ρ₀ c₀ kx ky =
      (-Complex.I) • (linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky).map Complex.ofReal := by
  ext i j
  simp only [advFourierSymbol_def, acousticFourierSymbol_def, linEulerDirMat_def, linEulerMatX_def,
    linEulerMatY_def, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  split_ifs <;> simp <;> ring

/-- The frozen Fourier advection and acoustic generator symbols commute. -/
theorem commute_advFourierSymbol_acousticFourierSymbol (ρ₀ u₀ v₀ c₀ kx ky : ℝ) :
    Commute (advFourierSymbol u₀ v₀ kx ky) (acousticFourierSymbol ρ₀ c₀ kx ky) := by
  rw [advFourierSymbol_def]
  exact (Commute.one_left (acousticFourierSymbol ρ₀ c₀ kx ky)).smul_left _

/-- Exact multiplicative factorization $\exp(\tau(A(\mathbf{k}) + C(\mathbf{k}))) =
\exp(\tau A(\mathbf{k})) \exp(\tau C(\mathbf{k}))$ for all $\tau \in \mathbb{C}$. -/
theorem exp_add_advFourierSymbol_acousticFourierSymbol (ρ₀ u₀ v₀ c₀ kx ky : ℝ) (τ : ℂ) :
    NormedSpace.exp (τ • (advFourierSymbol u₀ v₀ kx ky + acousticFourierSymbol ρ₀ c₀ kx ky)) =
      NormedSpace.exp (τ • advFourierSymbol u₀ v₀ kx ky) *
        NormedSpace.exp (τ • acousticFourierSymbol ρ₀ c₀ kx ky) := by
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _
    ((commute_advFourierSymbol_acousticFourierSymbol ρ₀ u₀ v₀ c₀ kx ky).smul_left τ |>.smul_right τ)

/-- Entropy-acoustic symmetrizer mapping $(\rho', u', v', p')^T$ to
$(\rho' - p'/c_0^2, u', v', p'/(\rho_0 c_0))^T$. -/
def symmetrizerMat (ρ₀ c₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 3 => -(1 / c₀ ^ 2) | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 / (ρ₀ * c₀)
    | _, _ => 0

/-- Definitional equation for `symmetrizerMat`. -/
theorem symmetrizerMat_def (ρ₀ c₀ : ℝ) :
    symmetrizerMat ρ₀ c₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 3 => -(1 / c₀ ^ 2) | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 / (ρ₀ * c₀)
      | _, _ => 0 := by rfl

/-- Explicit inverse of `symmetrizerMat`. -/
def symmetrizerInvMat (ρ₀ c₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 3 => ρ₀ / c₀ | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => ρ₀ * c₀ | _, _ => 0

/-- Definitional equation for `symmetrizerInvMat`. -/
theorem symmetrizerInvMat_def (ρ₀ c₀ : ℝ) :
    symmetrizerInvMat ρ₀ c₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 3 => ρ₀ / c₀ | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => ρ₀ * c₀ | _, _ => 0 := by rfl

/-- Right-inverse identity `symmetrizerMat ρ₀ c₀ * symmetrizerInvMat ρ₀ c₀ = 1`. -/
theorem symmetrizerMat_mul_inv {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    symmetrizerMat ρ₀ c₀ * symmetrizerInvMat ρ₀ c₀ = 1 := by
  ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [symmetrizerMat, symmetrizerInvMat, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hρ, hc] <;> ring

/-- Left-inverse identity `symmetrizerInvMat ρ₀ c₀ * symmetrizerMat ρ₀ c₀ = 1`. -/
theorem symmetrizerInvMat_mul {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    symmetrizerInvMat ρ₀ c₀ * symmetrizerMat ρ₀ c₀ = 1 := by
  ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [symmetrizerMat, symmetrizerInvMat, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hρ, hc] <;> ring

/-- `symmetrizerMat ρ₀ c₀` is invertible whenever `ρ₀ ≠ 0` and `c₀ ≠ 0`. -/
theorem isUnit_symmetrizerMat {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    IsUnit (symmetrizerMat ρ₀ c₀) :=
  ⟨⟨symmetrizerMat ρ₀ c₀, symmetrizerInvMat ρ₀ c₀,
    symmetrizerMat_mul_inv hρ hc, symmetrizerInvMat_mul hρ hc⟩, rfl⟩

/-- Explicit formula for `(symmetrizerMat ρ₀ c₀)⁻¹`. -/
theorem symmetrizerMat_inv_eq {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    (symmetrizerMat ρ₀ c₀)⁻¹ = symmetrizerInvMat ρ₀ c₀ :=
  Matrix.inv_eq_right_inv (symmetrizerMat_mul_inv hρ hc)

/-- Under `symmetrizerMat`, `linAcousticMatX` is real symmetric. -/
theorem isSymm_symmetrizer_linAcousticMatX {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    (symmetrizerMat ρ₀ c₀ * linAcousticMatX ρ₀ c₀ * (symmetrizerMat ρ₀ c₀)⁻¹).IsSymm := by
  rw [symmetrizerMat_inv_eq hρ hc]
  ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [symmetrizerMat, symmetrizerInvMat, linAcousticMatX, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply] <;>
    field_simp [hρ, hc] <;> ring

/-- Under `symmetrizerMat`, `linAcousticMatY` is real symmetric. -/
theorem isSymm_symmetrizer_linAcousticMatY {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    (symmetrizerMat ρ₀ c₀ * linAcousticMatY ρ₀ c₀ * (symmetrizerMat ρ₀ c₀)⁻¹).IsSymm := by
  rw [symmetrizerMat_inv_eq hρ hc]
  ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [symmetrizerMat, symmetrizerInvMat, linAcousticMatY, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply] <;>
    field_simp [hρ, hc] <;> ring

private lemma conjTranspose_ofReal_smul_isSymm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (r : ℝ) :
    ((-Complex.I * r) • M.map Complex.ofReal)ᴴ = -((-Complex.I * r) • M.map Complex.ofReal) := by
  have hH : (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply, hM.apply j i]
  rw [Matrix.conjTranspose_smul, hH]; simp [neg_smul]

/-- The complex Fourier advection symbol is skew-Hermitian. -/
theorem conjTranspose_advFourierSymbol (u₀ v₀ kx ky : ℝ) :
    (advFourierSymbol u₀ v₀ kx ky)ᴴ = -advFourierSymbol u₀ v₀ kx ky := by
  rw [advFourierSymbol_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp [neg_smul]

/-- Conjugated by `symmetrizerMat`, the Fourier acoustic symbol is skew-Hermitian. -/
theorem conjTranspose_symmetrizer_acousticFourierSymbol {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0)
    (kx ky : ℝ) :
    let S : Matrix (Fin 4) (Fin 4) ℂ := (symmetrizerMat ρ₀ c₀).map Complex.ofReal
    let Sinv : Matrix (Fin 4) (Fin 4) ℂ := (symmetrizerInvMat ρ₀ c₀).map Complex.ofReal
    let B : Matrix (Fin 4) (Fin 4) ℂ := S * acousticFourierSymbol ρ₀ c₀ kx ky * Sinv
    Bᴴ = -B := by
  intro S Sinv B
  have hmap_mul : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hBx : S * (linAcousticMatX ρ₀ c₀).map Complex.ofReal * Sinv =
      (symmetrizerMat ρ₀ c₀ * linAcousticMatX ρ₀ c₀ * (symmetrizerMat ρ₀ c₀)⁻¹).map
        Complex.ofReal := by rw [symmetrizerMat_inv_eq hρ hc]; simp only [S, Sinv, hmap_mul]
  have hBy : S * (linAcousticMatY ρ₀ c₀).map Complex.ofReal * Sinv =
      (symmetrizerMat ρ₀ c₀ * linAcousticMatY ρ₀ c₀ * (symmetrizerMat ρ₀ c₀)⁻¹).map
        Complex.ofReal := by rw [symmetrizerMat_inv_eq hρ hc]; simp only [S, Sinv, hmap_mul]
  have hB : B = (-Complex.I * kx) •
      (symmetrizerMat ρ₀ c₀ * linAcousticMatX ρ₀ c₀ * (symmetrizerMat ρ₀ c₀)⁻¹).map
        Complex.ofReal + (-Complex.I * ky) •
      (symmetrizerMat ρ₀ c₀ * linAcousticMatY ρ₀ c₀ * (symmetrizerMat ρ₀ c₀)⁻¹).map
        Complex.ofReal := by
    dsimp [B]; rw [acousticFourierSymbol_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hBx, hBy]
  rw [hB, Matrix.conjTranspose_add,
    conjTranspose_ofReal_smul_isSymm (isSymm_symmetrizer_linAcousticMatX hρ hc) kx,
    conjTranspose_ofReal_smul_isSymm (isSymm_symmetrizer_linAcousticMatY hρ hc) ky, neg_add]

/-- Every skew-Hermitian $4 \times 4$ complex matrix `B` (`Bᴴ = -B`) generates a unitary matrix
exponential `(exp (τ • B))ᴴ * exp (τ • B) = 1` for every real time step `τ : ℝ`. -/
theorem exp_conjTranspose_mul_self_eq_one {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : Bᴴ = -B)
    (τ : ℝ) :
    (NormedSpace.exp ((τ : ℂ) • B))ᴴ * NormedSpace.exp ((τ : ℂ) • B) = 1 := by
  have hconj : ((τ : ℂ) • B)ᴴ = -((τ : ℂ) • B) := by
    rw [Matrix.conjTranspose_smul, hB]; simp [smul_neg]
  rw [← Matrix.exp_conjTranspose, hconj, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

/-- Unitarity of the Fourier advection propagator $\exp(\tau A(\mathbf{k}))$ for real `τ`. -/
theorem exp_advFourierSymbol_unitary (u₀ v₀ kx ky τ : ℝ) :
    (NormedSpace.exp ((τ : ℂ) • advFourierSymbol u₀ v₀ kx ky))ᴴ *
      NormedSpace.exp ((τ : ℂ) • advFourierSymbol u₀ v₀ kx ky) = 1 :=
  exp_conjTranspose_mul_self_eq_one (conjTranspose_advFourierSymbol u₀ v₀ kx ky) τ

/-- Unitarity of the symmetrized Fourier acoustic propagator for real `τ`. -/
theorem exp_symmetrizer_acousticFourierSymbol_unitary {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0)
    (kx ky τ : ℝ) :
    let S : Matrix (Fin 4) (Fin 4) ℂ := (symmetrizerMat ρ₀ c₀).map Complex.ofReal
    let Sinv : Matrix (Fin 4) (Fin 4) ℂ := (symmetrizerInvMat ρ₀ c₀).map Complex.ofReal
    let B : Matrix (Fin 4) (Fin 4) ℂ := S * acousticFourierSymbol ρ₀ c₀ kx ky * Sinv
    (NormedSpace.exp ((τ : ℂ) • B))ᴴ * NormedSpace.exp ((τ : ℂ) • B) = 1 :=
  exp_conjTranspose_mul_self_eq_one (conjTranspose_symmetrizer_acousticFourierSymbol hρ hc kx ky) τ

/-- Unitarity of the multiplicative RB-TAI product of the advective and symmetrized acoustic
matrix exponentials on the frozen 2D Euler Fourier system
(Section 5.1, L1442--1446). -/
theorem exp_symmetrizer_eulerFourierSymbol_unitary {ρ₀ c₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0)
    (u₀ v₀ kx ky τ : ℝ) :
    let S : Matrix (Fin 4) (Fin 4) ℂ := (symmetrizerMat ρ₀ c₀).map Complex.ofReal
    let Sinv : Matrix (Fin 4) (Fin 4) ℂ := (symmetrizerInvMat ρ₀ c₀).map Complex.ofReal
    let Uadv : Matrix (Fin 4) (Fin 4) ℂ := NormedSpace.exp ((τ : ℂ) • advFourierSymbol u₀ v₀ kx ky)
    let Uac : Matrix (Fin 4) (Fin 4) ℂ :=
      NormedSpace.exp ((τ : ℂ) • (S * acousticFourierSymbol ρ₀ c₀ kx ky * Sinv))
    (Uac * Uadv)ᴴ * (Uac * Uadv) = 1 := by
  intro S Sinv Uadv Uac
  rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Uacᴴ Uac Uadv,
    exp_symmetrizer_acousticFourierSymbol_unitary hρ hc kx ky τ, one_mul]
  exact exp_advFourierSymbol_unitary u₀ v₀ kx ky τ

end LinearizedMatrices

/-! ### 2. Additive RB vs. Transported RB-TAI Operator Splitting in Banach Algebras -/

section SplitOps

variable {𝒜 : Type*} [Ring 𝒜] [TopologicalSpace 𝒜] [IsTopologicalRing 𝒜] [Module ℝ 𝒜]

/-- Additive Roe--Barsukow operator-splitting propagator $E_B(\tau) = \exp(\tau A) + \exp(\tau C)
- 1$. -/
def additiveSplitOp (A C : 𝒜) (τ : ℝ) : 𝒜 :=
  NormedSpace.exp (τ • A) + NormedSpace.exp (τ • C) - 1

/-- Definitional equation for `additiveSplitOp`. -/
theorem additiveSplitOp_def (A C : 𝒜) (τ : ℝ) :
    additiveSplitOp A C τ = NormedSpace.exp (τ • A) + NormedSpace.exp (τ • C) - 1 := by rfl
@[simp, grind =] theorem additiveSplitOp_zero (A C : 𝒜) : additiveSplitOp A C 0 = 1 := by
  rw [additiveSplitOp_def, zero_smul, zero_smul, NormedSpace.exp_zero, add_sub_cancel_right]
@[simp, grind =] theorem additiveSplitOp_zero_left (C : 𝒜) (τ : ℝ) :
    additiveSplitOp 0 C τ = NormedSpace.exp (τ • C) := by
  rw [additiveSplitOp_def, smul_zero, NormedSpace.exp_zero, add_comm 1, add_sub_cancel_right]
@[simp, grind =] theorem additiveSplitOp_zero_right (A : 𝒜) (τ : ℝ) :
    additiveSplitOp A 0 τ = NormedSpace.exp (τ • A) := by
  rw [additiveSplitOp_def, smul_zero, NormedSpace.exp_zero, add_sub_cancel_right]

/-- Symmetry of `additiveSplitOp` in its two generators. -/
theorem additiveSplitOp_comm (A C : 𝒜) (τ : ℝ) :
    additiveSplitOp A C τ = additiveSplitOp C A τ := by
  rw [additiveSplitOp_def, additiveSplitOp_def, add_comm (NormedSpace.exp (τ • A))]

/-- Transported acoustic-increment (RB-TAI) propagator
$E_{\mathrm{tr}}(\tau) = \exp(\tau A) + \exp(\tau A)(\exp(\tau C) - 1)$. -/
def transportedSplitOp (A C : 𝒜) (τ : ℝ) : 𝒜 :=
  NormedSpace.exp (τ • A) + NormedSpace.exp (τ • A) * (NormedSpace.exp (τ • C) - 1)

/-- Definitional equation for `transportedSplitOp`. -/
theorem transportedSplitOp_def (A C : 𝒜) (τ : ℝ) :
    transportedSplitOp A C τ =
      NormedSpace.exp (τ • A) + NormedSpace.exp (τ • A) * (NormedSpace.exp (τ • C) - 1) := by rfl
@[simp, grind =] theorem transportedSplitOp_zero (A C : 𝒜) : transportedSplitOp A C 0 = 1 := by
  rw [transportedSplitOp_def, zero_smul, zero_smul, NormedSpace.exp_zero, sub_self, mul_zero,
    add_zero]
@[simp, grind =] theorem transportedSplitOp_zero_left (C : 𝒜) (τ : ℝ) :
    transportedSplitOp 0 C τ = NormedSpace.exp (τ • C) := by
  rw [transportedSplitOp_def, smul_zero, NormedSpace.exp_zero, one_mul, add_sub_cancel]
@[simp, grind =] theorem transportedSplitOp_zero_right (A : 𝒜) (τ : ℝ) :
    transportedSplitOp A 0 τ = NormedSpace.exp (τ • A) := by
  rw [transportedSplitOp_def, smul_zero, NormedSpace.exp_zero, sub_self, mul_zero, add_zero]

/-- Exact unsplit evolution propagator $E_{\mathrm{ex}}(\tau) = \exp(\tau(A + C))$. -/
def exactSplitOp (A C : 𝒜) (τ : ℝ) : 𝒜 := NormedSpace.exp (τ • (A + C))

/-- Definitional equation for `exactSplitOp`. -/
theorem exactSplitOp_def (A C : 𝒜) (τ : ℝ) :
    exactSplitOp A C τ = NormedSpace.exp (τ • (A + C)) := by rfl
@[simp, grind =] theorem exactSplitOp_zero (A C : 𝒜) : exactSplitOp A C 0 = 1 := by
  rw [exactSplitOp_def, zero_smul, NormedSpace.exp_zero]
@[simp, grind =] theorem exactSplitOp_zero_left (C : 𝒜) (τ : ℝ) :
    exactSplitOp 0 C τ = NormedSpace.exp (τ • C) := by rw [exactSplitOp_def, zero_add]
@[simp, grind =] theorem exactSplitOp_zero_right (A : 𝒜) (τ : ℝ) :
    exactSplitOp A 0 τ = NormedSpace.exp (τ • A) := by rw [exactSplitOp_def, add_zero]

/-- Symmetry of `exactSplitOp` in its two generators. -/
theorem exactSplitOp_comm (A C : 𝒜) (τ : ℝ) : exactSplitOp A C τ = exactSplitOp C A τ := by
  rw [exactSplitOp_def, exactSplitOp_def, add_comm A C]

/-- Algebraic factorization identity:
`transportedSplitOp` collapses to the Lie--Trotter product $\exp(\tau A)\exp(\tau C)$. -/
theorem transportedSplitOp_eq_mul (A C : 𝒜) (τ : ℝ) :
    transportedSplitOp A C τ = NormedSpace.exp (τ • A) * NormedSpace.exp (τ • C) := by
  rw [transportedSplitOp_def, mul_sub, mul_one, add_sub_cancel]

end SplitOps

section CommutingSplit

/-- Exactness of the transported RB-TAI split for commuting generators in a real Banach algebra:
`transportedSplitOp A C τ = exactSplitOp A C τ` whenever `Commute A C`. -/
theorem transportedSplitOp_eq_exactSplitOp_of_commute {𝒜 : Type*} [NormedRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A C : 𝒜} (hAC : Commute A C) (τ : ℝ) :
    transportedSplitOp A C τ = exactSplitOp A C τ := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℝ 𝒜
  rw [transportedSplitOp_eq_mul, exactSplitOp_def, smul_add]
  exact (NormedSpace.exp_add_of_commute ((hAC.smul_left τ).smul_right τ)).symm

/-- Exact algebraic cross-term defect factorization of the additive RB split for commuting
generators:
$(\exp(\tau A) + \exp(\tau C) - 1) - \exp(\tau(A + C)) = -(\exp(\tau A) - 1)(\exp(\tau C) - 1)$. -/
theorem additiveSplitOp_sub_exactSplitOp_of_commute {𝒜 : Type*} [NormedRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A C : 𝒜} (hAC : Commute A C) (τ : ℝ) :
    additiveSplitOp A C τ - exactSplitOp A C τ =
      -(NormedSpace.exp (τ • A) - 1) * (NormedSpace.exp (τ • C) - 1) := by
  rw [additiveSplitOp_def, ← transportedSplitOp_eq_exactSplitOp_of_commute hAC τ,
    transportedSplitOp_eq_mul]; noncomm_ring

private lemma real_smul_eq_complex_smul_matrix (τ : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    τ • M = (τ : ℂ) • M := by ext i j; simp [Complex.real_smul]

/-- **Frozen 2D Euler Fourier-symbol exactness of RB-TAI**: because the advective and acoustic
Fourier symbols commute, `transportedSplitOp` equals `exactSplitOp` identically for every
wavevector `(kx, ky)` and time step `τ : ℝ`
(Section 4.1, L1059--1070). -/
theorem transportedSplitOp_eulerFourierSymbol_eq_exact (ρ₀ u₀ v₀ c₀ kx ky τ : ℝ) :
    transportedSplitOp (advFourierSymbol u₀ v₀ kx ky) (acousticFourierSymbol ρ₀ c₀ kx ky) τ =
      exactSplitOp (advFourierSymbol u₀ v₀ kx ky) (acousticFourierSymbol ρ₀ c₀ kx ky) τ := by
  rw [transportedSplitOp_eq_mul, exactSplitOp_def, real_smul_eq_complex_smul_matrix,
    real_smul_eq_complex_smul_matrix, real_smul_eq_complex_smul_matrix,
    exp_add_advFourierSymbol_acousticFourierSymbol]

/-- Reverse-order Lie--Trotter factorization $E_{\mathrm{tr}}(\tau) = e^{\tau C(\mathbf{k})}
e^{\tau A(\mathbf{k})}$ on the frozen 2D Euler Fourier symbols
(Section 5.1, L1442--1446). -/
theorem transportedSplitOp_eulerFourierSymbol_eq_reverse_mul (ρ₀ u₀ v₀ c₀ kx ky τ : ℝ) :
    transportedSplitOp (advFourierSymbol u₀ v₀ kx ky) (acousticFourierSymbol ρ₀ c₀ kx ky) τ =
      NormedSpace.exp (τ • acousticFourierSymbol ρ₀ c₀ kx ky) *
        NormedSpace.exp (τ • advFourierSymbol u₀ v₀ kx ky) := by
  rw [transportedSplitOp_eulerFourierSymbol_eq_exact, exactSplitOp_comm,
    exactSplitOp_def, real_smul_eq_complex_smul_matrix, smul_add,
    Matrix.exp_add_of_commute _ _
      ((commute_advFourierSymbol_acousticFourierSymbol ρ₀ u₀ v₀ c₀ kx ky).symm.smul_left
        (τ : ℂ) |>.smul_right (τ : ℂ)),
    ← real_smul_eq_complex_smul_matrix, ← real_smul_eq_complex_smul_matrix]

/-- Exact multiplicative cross-term defect of the additive RB split on the frozen 2D Euler
Fourier symbols. -/
theorem additiveSplitOp_eulerFourierSymbol_sub_exact (ρ₀ u₀ v₀ c₀ kx ky τ : ℝ) :
    additiveSplitOp (advFourierSymbol u₀ v₀ kx ky) (acousticFourierSymbol ρ₀ c₀ kx ky) τ -
      exactSplitOp (advFourierSymbol u₀ v₀ kx ky) (acousticFourierSymbol ρ₀ c₀ kx ky) τ =
      -(NormedSpace.exp (τ • advFourierSymbol u₀ v₀ kx ky) - 1) *
        (NormedSpace.exp (τ • acousticFourierSymbol ρ₀ c₀ kx ky) - 1) := by
  rw [additiveSplitOp_def, ← transportedSplitOp_eulerFourierSymbol_eq_exact,
    transportedSplitOp_eq_mul]; noncomm_ring

end CommutingSplit

/-! ### 3. General Non-Commuting Second-Order Splitting Defects and Sharpness Barriers -/

section AsymptoticsAndDerivatives

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

omit [CompleteSpace 𝒜] in
private lemma tendsto_smul_const_zero (X : 𝒜) : Tendsto (fun τ : ℝ ↦ τ • X) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous fun τ : ℝ ↦ τ • X := by fun_prop
  simpa only [zero_smul] using (hcont.continuousAt (x := 0)).tendsto

omit [CompleteSpace 𝒜] in
private lemma isBigO_norm_smul_pow (X : 𝒜) (k : ℕ) :
    (fun τ : ℝ ↦ ‖τ • X‖ ^ k) =O[𝓝 0] fun τ ↦ τ ^ k := by
  refine IsBigO.of_bound (‖X‖ ^ k) (Eventually.of_forall fun τ ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
    mul_pow, mul_comm (|τ| ^ k), norm_pow, Real.norm_eq_abs]

omit [CompleteSpace 𝒜] in
private lemma isBigO_quadratic_trunc_one (X : 𝒜) :
    (fun τ : ℝ ↦ (1 : 𝒜) + τ • X + (τ ^ 2 / 2 : ℝ) • X ^ 2) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
  have hcont : Continuous fun τ : ℝ ↦ (1 : 𝒜) + τ • X + (τ ^ 2 / 2 : ℝ) • X ^ 2 := by fun_prop
  exact hcont.continuousAt.isBigO

omit [CompleteSpace 𝒜] in
private lemma isBigO_pow_smul_cube (k : ℕ) (hk : 3 ≤ k) (X : 𝒜) :
    (fun τ : ℝ ↦ τ ^ k • X) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
  refine IsBigO.of_bound ‖X‖ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  rw [norm_smul, norm_pow, norm_pow, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg τ) hτ.le hk) (norm_nonneg X)

/-- Third-order remainder bound $\exp(\tau X) - (1 + \tau X + \frac{\tau^2}{2} X^2) = O(\tau^3)$. -/
theorem isBigO_exp_smul_sub_quadratic (X : 𝒜) :
    (fun τ : ℝ ↦ NormedSpace.exp (τ • X) - (1 + τ • X + (τ ^ 2 / 2 : ℝ) • X ^ 2)) =O[𝓝 0]
      fun τ ↦ τ ^ 3 := by
  have hcomp := (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := 𝒜)).comp_tendsto
    (tendsto_smul_const_zero X)
  dsimp only [Function.comp_def] at hcomp
  simp_rw [smul_pow, smul_smul, ← div_eq_inv_mul] at hcomp
  exact hcomp.trans (isBigO_norm_smul_pow X 3)

/-- Fourth-order remainder bound $\exp(\tau X) - (1 + \tau X + \frac{\tau^2}{2} X^2 +
\frac{\tau^3}{6} X^3) = O(\tau^4)$ (Section 3.2 Taylor expansions). -/
theorem isBigO_exp_smul_sub_cubic (X : 𝒜) :
    (fun τ : ℝ ↦ NormedSpace.exp (τ • X) -
      (1 + τ • X + (τ ^ 2 / 2 : ℝ) • X ^ 2 + (τ ^ 3 / 6 : ℝ) • X ^ 3)) =O[𝓝 0] fun τ ↦ τ ^ 4 := by
  have hps4 : ∀ x : 𝒜, (NormedSpace.expSeries ℝ 𝒜).partialSum 4 x =
      1 + x + (2⁻¹ : ℝ) • x ^ 2 + (6⁻¹ : ℝ) • x ^ 3 := fun x ↦ by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      NormedSpace.expSeries_apply_eq, Nat.factorial]
  have h4 : (fun x : 𝒜 ↦ NormedSpace.exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2 + (6⁻¹ : ℝ) • x ^ 3)) =O[
      𝓝 (0 : 𝒜)] fun x ↦ ‖x‖ ^ 4 := by
    simpa only [zero_add, hps4] using
      (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := 𝒜)).isBigO_sub_partialSum_pow 4
  have hcomp := h4.comp_tendsto (tendsto_smul_const_zero X)
  dsimp only [Function.comp_def] at hcomp
  simp_rw [smul_pow, smul_smul, ← div_eq_inv_mul] at hcomp
  exact hcomp.trans (isBigO_norm_smul_pow X 4)

/-- Leading symmetric second-order defect of the additive RB split as $\tau \to 0$:
$E_B(\tau) - E_{\mathrm{ex}}(\tau) + \frac{\tau^2}{2}(A C + C A) = O(\tau^3)$. -/
theorem additiveSplitOp_sub_exactSplitOp_isBigO (A C : 𝒜) :
    (fun τ : ℝ ↦
      additiveSplitOp A C τ - exactSplitOp A C τ + (τ ^ 2 / 2 : ℝ) • (A * C + C * A)) =O[𝓝 0]
      fun τ ↦ τ ^ 3 := by
  have hsum := ((isBigO_exp_smul_sub_quadratic A).add
    (isBigO_exp_smul_sub_quadratic C)).sub (isBigO_exp_smul_sub_quadratic (A + C))
  refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [additiveSplitOp_def, exactSplitOp_def, sq, add_mul, mul_add, smul_add]; abel

/-- Commuting specialization $E_B(\tau) - E_{\mathrm{ex}}(\tau) + \tau^2 A C = O(\tau^3)$
(Section 3.2). -/
theorem additiveSplitOp_sub_exactSplitOp_commute_isBigO {A C : 𝒜} (hAC : Commute A C) :
    (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ + τ ^ 2 • (A * C)) =O[𝓝 0]
      fun τ ↦ τ ^ 3 := by
  have heq : (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ + τ ^ 2 • (A * C)) =
      fun τ : ℝ ↦
        additiveSplitOp A C τ - exactSplitOp A C τ + (τ ^ 2 / 2 : ℝ) • (A * C + C * A) := by
    ext τ; rw [← hAC.eq, ← two_smul ℝ (A * C), smul_smul, div_mul_cancel₀ _ two_ne_zero]
  rw [heq]; exact additiveSplitOp_sub_exactSplitOp_isBigO A C

private lemma isBigO_exp_smul_one (X : 𝒜) :
    (fun τ : ℝ ↦ NormedSpace.exp (τ • X)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
  have hcont : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • X) := by
    let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℝ 𝒜
    exact NormedSpace.exp_continuous.comp
      (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ X))
  exact hcont.continuousAt.isBigO

/-- Leading commutator second-order defect of the transported RB-TAI split as $\tau \to 0$:
$E_{\mathrm{tr}}(\tau) - E_{\mathrm{ex}}(\tau) - \frac{\tau^2}{2}(A C - C A) = O(\tau^3)$
(Section 4.1). -/
theorem transportedSplitOp_sub_exactSplitOp_isBigO (A C : 𝒜) :
    (fun τ : ℝ ↦
      transportedSplitOp A C τ - exactSplitOp A C τ - (τ ^ 2 / 2 : ℝ) • (A * C - C * A)) =O[𝓝 0]
      fun τ ↦ τ ^ 3 := by
  have h1 : (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *
      (NormedSpace.exp (τ • C) - (1 + τ • C + (τ ^ 2 / 2 : ℝ) • C ^ 2))) =O[𝓝 0]
      fun τ ↦ τ ^ 3 := by
    simpa only [one_mul] using (isBigO_exp_smul_one A).mul (isBigO_exp_smul_sub_quadratic C)
  have h2 : (fun τ : ℝ ↦
      (NormedSpace.exp (τ • A) - (1 + τ • A + (τ ^ 2 / 2 : ℝ) • A ^ 2)) *
        (1 + τ • C + (τ ^ 2 / 2 : ℝ) • C ^ 2)) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
    simpa only [mul_one] using
      (isBigO_exp_smul_sub_quadratic A).mul (isBigO_quadratic_trunc_one C)
  have h3 := isBigO_pow_smul_cube 3 le_rfl ((1 / 2 : ℝ) • (A * C ^ 2 + A ^ 2 * C))
  have h4 := isBigO_pow_smul_cube 4 (by norm_num) ((1 / 4 : ℝ) • (A ^ 2 * C ^ 2))
  have htot := (((h1.add h2).sub (isBigO_exp_smul_sub_quadratic (A + C))).add h3).add h4
  refine htot.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  let PA : 𝒜 := 1 + τ • A + (τ ^ 2 / 2 : ℝ) • A ^ 2
  let PC : 𝒜 := 1 + τ • C + (τ ^ 2 / 2 : ℝ) • C ^ 2
  have hcancel : NormedSpace.exp (τ • A) * (NormedSpace.exp (τ • C) - PC) +
      (NormedSpace.exp (τ • A) - PA) * PC =
      NormedSpace.exp (τ • A) * NormedSpace.exp (τ • C) - PA * PC := by noncomm_ring
  have hprod : PA * PC = ((1 : 𝒜) + τ • (A + C) + (τ ^ 2 / 2 : ℝ) • (A + C) ^ 2) +
      (τ ^ 2 / 2 : ℝ) • (A * C - C * A) + (τ ^ 3 : ℝ) • ((1 / 2 : ℝ) • (A * C ^ 2 + A ^ 2 * C)) +
      (τ ^ 4 : ℝ) • ((1 / 4 : ℝ) • (A ^ 2 * C ^ 2)) := by
    dsimp only [PA, PC]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_mul, mul_one]
    rw [sq (A + C), add_mul, mul_add, mul_add, show A * A = A ^ 2 from (sq A).symm,
      show C * C = C ^ 2 from (sq C).symm, smul_add, smul_add, smul_add, smul_sub,
      show (τ * (τ ^ 2 / 2) : ℝ) = τ ^ 3 * (1 / 2) by ring,
      show ((τ ^ 2 / 2) * τ : ℝ) = τ ^ 3 * (1 / 2) by ring,
      show ((τ ^ 2 / 2) * (τ ^ 2 / 2) : ℝ) = τ ^ 4 * (1 / 4) by ring,
      show (τ * τ : ℝ) = τ ^ 2 by ring]
    rw [show τ ^ 2 • (A * C) = (τ ^ 2 / 2 : ℝ) • (A * C) + (τ ^ 2 / 2 : ℝ) • (A * C) by
      rw [← add_smul]; congr 1; ring]
    abel
  change NormedSpace.exp (τ • A) * (NormedSpace.exp (τ • C) - PC) +
      (NormedSpace.exp (τ • A) - PA) * PC -
      (NormedSpace.exp (τ • (A + C)) - (1 + τ • (A + C) + (τ ^ 2 / 2 : ℝ) • (A + C) ^ 2)) +
      (τ ^ 3 : ℝ) • ((1 / 2 : ℝ) • (A * C ^ 2 + A ^ 2 * C)) +
      (τ ^ 4 : ℝ) • ((1 / 4 : ℝ) • (A ^ 2 * C ^ 2)) =
    transportedSplitOp A C τ - exactSplitOp A C τ - (τ ^ 2 / 2 : ℝ) • (A * C - C * A)
  rw [hcancel, hprod, transportedSplitOp_eq_mul, exactSplitOp_def]; abel

private lemma isLittleO_cube_sq : (fun τ : ℝ ↦ τ ^ 3) =o[𝓝 0] fun τ : ℝ ↦ τ ^ 2 := by
  rw [isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  rw [norm_pow, norm_pow, Real.norm_eq_abs, pow_succ, mul_comm (|τ| ^ 2)]
  exact mul_le_mul_of_nonneg_right hτ.le (sq_nonneg |τ|)

omit [CompleteSpace 𝒜] in
private lemma isBigO_sq_div_two_smul (X : 𝒜) :
    (fun τ : ℝ ↦ (τ ^ 2 / 2 : ℝ) • X) =O[𝓝 0] fun τ ↦ τ ^ 2 := by
  refine IsBigO.of_bound (‖X‖ / 2) (Eventually.of_forall fun τ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg τ) zero_le_two),
    norm_pow, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

/-- One-step $O(\tau^2)$ defect bound `additiveSplitOp A C τ - exactSplitOp A C τ = O(τ ^ 2)`. -/
theorem additiveSplitOp_sub_exactSplitOp_isBigO_sq (A C : 𝒜) :
    (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) =O[𝓝 0] fun τ ↦ τ ^ 2 := by
  have htot := ((additiveSplitOp_sub_exactSplitOp_isBigO A C).trans
    isLittleO_cube_sq.isBigO).sub (isBigO_sq_div_two_smul (A * C + C * A))
  refine htot.congr' (Eventually.of_forall fun _ ↦ add_sub_cancel_right _ _)
    (Eventually.of_forall fun _ ↦ rfl)

/-- One-step $O(\tau^2)$ defect bound `transportedSplitOp A C τ - exactSplitOp A C τ = O(τ ^ 2)`. -/
theorem transportedSplitOp_sub_exactSplitOp_isBigO_sq (A C : 𝒜) :
    (fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) =O[𝓝 0] fun τ ↦ τ ^ 2 := by
  have htot := ((transportedSplitOp_sub_exactSplitOp_isBigO A C).trans
    isLittleO_cube_sq.isBigO).add (isBigO_sq_div_two_smul (A * C - C * A))
  refine htot.congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_exp_smul (X : 𝒜) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X)) (NormedSpace.exp (τ • X) * X) τ := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℝ 𝒜; exact hasDerivAt_exp_smul_const X τ

private lemma hasDerivAt_exp_smul_mul (X Y : 𝒜) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X) * Y) (NormedSpace.exp (τ • X) * (X * Y)) τ := by
  simpa only [mul_assoc] using (hasDerivAt_exp_smul X τ).mul_const Y

/-- First derivative at $\tau = 0$ of the additive RB splitting defect vanishes. -/
theorem hasDerivAt_additiveSplitOp_sub_exactSplitOp_zero (A C : 𝒜) :
    HasDerivAt (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) 0 0 := by
  have hadd : HasDerivAt (fun τ : ℝ ↦ additiveSplitOp A C τ) (A + C) 0 := by
    simpa only [additiveSplitOp_def, zero_smul, NormedSpace.exp_zero, one_mul, sub_zero] using
      ((hasDerivAt_exp_smul A 0).fun_add (hasDerivAt_exp_smul C 0)).fun_sub
        (hasDerivAt_const (0 : ℝ) (1 : 𝒜))
  simpa only [exactSplitOp_def, zero_smul, NormedSpace.exp_zero, one_mul, sub_self] using
    hadd.fun_sub (hasDerivAt_exp_smul (A + C) 0)

/-- First derivative at $\tau = 0$ of the additive RB splitting defect equals `0`. -/
theorem deriv_additiveSplitOp_sub_exactSplitOp_zero (A C : 𝒜) :
    deriv (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) 0 = 0 :=
  (hasDerivAt_additiveSplitOp_sub_exactSplitOp_zero A C).deriv

/-- Second derivative at $\tau = 0$ of the additive RB splitting defect equals `-(A * C + C * A)`,
matching $-\frac{\tau^2}{2}(AC + CA) + O(\tau^3)$ (Section 3.2). -/
theorem iteratedDeriv_two_additiveSplitOp_sub_exactSplitOp_zero (A C : 𝒜) :
    iteratedDeriv 2 (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) 0 =
      -(A * C + C * A) := by
  have hd : deriv (fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) =
      fun τ ↦ NormedSpace.exp (τ • A) * A + NormedSpace.exp (τ • C) * C -
        NormedSpace.exp (τ • (A + C)) * (A + C) := by
    ext τ
    exact (((hasDerivAt_exp_smul A τ).fun_add (hasDerivAt_exp_smul C τ)).fun_sub
      (hasDerivAt_const τ (1 : 𝒜))).fun_sub (hasDerivAt_exp_smul (A + C) τ) |>.deriv.trans
      (by rw [sub_zero])
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  have hd2 := ((hasDerivAt_exp_smul_mul A A 0).fun_add (hasDerivAt_exp_smul_mul C C 0)).fun_sub
    (hasDerivAt_exp_smul_mul (A + C) (A + C) 0)
  rw [hd2.deriv]; simp only [zero_smul, NormedSpace.exp_zero, one_mul, add_mul, mul_add]; abel

/-- First derivative at $\tau = 0$ of the transported RB-TAI splitting defect vanishes. -/
theorem hasDerivAt_transportedSplitOp_sub_exactSplitOp_zero (A C : 𝒜) :
    HasDerivAt (fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) 0 0 := by
  have htr : HasDerivAt (fun τ : ℝ ↦ transportedSplitOp A C τ) (A + C) 0 := by
    simpa only [transportedSplitOp_eq_mul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
      using (hasDerivAt_exp_smul A 0).fun_mul (hasDerivAt_exp_smul C 0)
  simpa only [exactSplitOp_def, zero_smul, NormedSpace.exp_zero, one_mul, sub_self] using
    htr.fun_sub (hasDerivAt_exp_smul (A + C) 0)

/-- First derivative at $\tau = 0$ of the transported RB-TAI splitting defect equals `0`. -/
theorem deriv_transportedSplitOp_sub_exactSplitOp_zero (A C : 𝒜) :
    deriv (fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) 0 = 0 :=
  (hasDerivAt_transportedSplitOp_sub_exactSplitOp_zero A C).deriv

/-- Second derivative at $\tau = 0$ of the transported RB-TAI splitting defect equals the
commutator `A * C - C * A`, matching $\frac{\tau^2}{2}[A, C] + O(\tau^3)$ (Section 4.1). -/
theorem iteratedDeriv_two_transportedSplitOp_sub_exactSplitOp_zero (A C : 𝒜) :
    iteratedDeriv 2 (fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) 0 =
      A * C - C * A := by
  have hd : deriv (fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) =
      fun τ ↦ (NormedSpace.exp (τ • A) * A) * NormedSpace.exp (τ • C) +
        NormedSpace.exp (τ • A) * (NormedSpace.exp (τ • C) * C) -
        NormedSpace.exp (τ • (A + C)) * (A + C) := by
    ext τ
    have htr : HasDerivAt (fun s : ℝ ↦ transportedSplitOp A C s)
        ((NormedSpace.exp (τ • A) * A) * NormedSpace.exp (τ • C) +
          NormedSpace.exp (τ • A) * (NormedSpace.exp (τ • C) * C)) τ := by
      simpa only [transportedSplitOp_eq_mul] using
        (hasDerivAt_exp_smul A τ).fun_mul (hasDerivAt_exp_smul C τ)
    exact (htr.fun_sub (hasDerivAt_exp_smul (A + C) τ)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  have ht1 := (hasDerivAt_exp_smul_mul A A 0).fun_mul (hasDerivAt_exp_smul C 0)
  have ht2 := (hasDerivAt_exp_smul A 0).fun_mul (hasDerivAt_exp_smul_mul C C 0)
  rw [((ht1.fun_add ht2).fun_sub (hasDerivAt_exp_smul_mul (A + C) (A + C) 0)).deriv]
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, add_mul, mul_add]; abel

private lemma not_isLittleO_sq_of_sq_smul_sub_isBigO_cube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {v : E} (hv : v ≠ 0)
    (hf : (fun τ : ℝ ↦ f τ - τ ^ 2 • v) =O[𝓝 0] fun τ ↦ τ ^ 3) :
    ¬ (f =o[𝓝 0] fun τ : ℝ ↦ τ ^ 2) := by
  intro ho
  have hv_o : (fun τ : ℝ ↦ τ ^ 2 • v) =o[𝓝 0] fun τ : ℝ ↦ τ ^ 2 := by
    simpa only [sub_sub_cancel] using ho.sub (hf.trans_isLittleO isLittleO_cube_sq)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hv_o.bound (half_pos hv_pos))
  let τ : ℝ := r / 2; have hτ_pos : 0 < τ := half_pos hr_pos
  have hineq := hr (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact half_lt_self hr_pos)
  change ‖τ ^ 2 • v‖ ≤ ‖v‖ / 2 * ‖τ ^ 2‖ at hineq
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)] at hineq
  have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos; nlinarith

/-- **Order-2 non-vanishing sharpness of the additive RB split**: if $A C + C A \ne 0$, then
`additiveSplitOp A C τ - exactSplitOp A C τ` cannot be $o(\tau^2)$ as $\tau \to 0$. -/
theorem not_isLittleO_additiveSplitOp_sub_exactSplitOp {A C : 𝒜} (hAC : A * C + C * A ≠ 0) :
    ¬ ((fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) =o[𝓝 0] fun τ ↦ τ ^ 2) := by
  have hv : -(2⁻¹ : ℝ) • (A * C + C * A) ≠ 0 := by
    rw [neg_smul, neg_ne_zero]; exact smul_ne_zero (by norm_num) hAC
  refine not_isLittleO_sq_of_sq_smul_sub_isBigO_cube hv ?_
  have heq : (fun τ : ℝ ↦
      additiveSplitOp A C τ - exactSplitOp A C τ - τ ^ 2 • (-(2⁻¹ : ℝ) • (A * C + C * A))) =
      fun τ ↦
        additiveSplitOp A C τ - exactSplitOp A C τ + (τ ^ 2 / 2 : ℝ) • (A * C + C * A) := by
    ext τ; rw [smul_smul, show τ ^ 2 * -(2⁻¹ : ℝ) = -(τ ^ 2 / 2) by ring, neg_smul, sub_neg_eq_add]
  rw [heq]; exact additiveSplitOp_sub_exactSplitOp_isBigO A C

/-- **Order-2 non-vanishing sharpness of the transported RB-TAI split**: if
$[A, C] = A C - C A \ne 0$, then `transportedSplitOp A C τ - exactSplitOp A C τ` is not $o(\tau^2)$
as $\tau \to 0$. -/
theorem not_isLittleO_transportedSplitOp_sub_exactSplitOp {A C : 𝒜} (hAC : A * C - C * A ≠ 0) :
    ¬ ((fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) =o[𝓝 0] fun τ ↦ τ ^ 2) := by
  have hv : (2⁻¹ : ℝ) • (A * C - C * A) ≠ 0 := smul_ne_zero (by norm_num) hAC
  refine not_isLittleO_sq_of_sq_smul_sub_isBigO_cube hv ?_
  have heq : (fun τ : ℝ ↦
      transportedSplitOp A C τ - exactSplitOp A C τ - τ ^ 2 • ((2⁻¹ : ℝ) • (A * C - C * A))) =
      fun τ ↦
        transportedSplitOp A C τ - exactSplitOp A C τ - (τ ^ 2 / 2 : ℝ) • (A * C - C * A) := by
    ext τ; rw [smul_smul, div_eq_mul_inv]
  rw [heq]; exact transportedSplitOp_sub_exactSplitOp_isBigO A C

/-- Explicit non-commuting $2 \times 2$ real matrix witness (`MA = !![0, 0; 1, 0]`,
`MC = !![0, 1; 0, 0]`) and continuous linear operators on `ℝ × ℝ`, witnessing simultaneously
$AC + CA \ne 0$, $AC - CA \ne 0$, and strict order-2 sharpness of both splitting schemes. -/
theorem additiveTransportedSplit_noncommuting_witness :
    let MA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let MC : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, 1)
    let C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1, 0)
    MA * MC + MC * MA ≠ 0 ∧ MA * MC - MC * MA ≠ 0 ∧
      A * C + C * A ≠ 0 ∧ A * C - C * A ≠ 0 ∧
      ¬ ((fun τ : ℝ ↦ additiveSplitOp A C τ - exactSplitOp A C τ) =o[𝓝 0] fun τ ↦ τ ^ 2) ∧
      ¬ ((fun τ : ℝ ↦ transportedSplitOp A C τ - exactSplitOp A C τ) =o[𝓝 0] fun τ ↦ τ ^ 2) := by
  intro MA MC A C
  have hMA_sum : (MA * MC + MC * MA) 0 0 ≠ 0 := by simp [MA, MC]
  have hMA_diff : (MA * MC - MC * MA) 0 0 ≠ 0 := by simp [MA, MC]
  have h1 : (A * C + C * A) (1, 0) ≠ 0 := by simp [A, C, ContinuousLinearMap.mul_def]
  have h2 : (A * C - C * A) (1, 0) ≠ 0 := by simp [A, C, ContinuousLinearMap.mul_def]
  have hMsum : MA * MC + MC * MA ≠ 0 := fun h ↦ hMA_sum (by rw [h]; rfl)
  have hMdiff : MA * MC - MC * MA ≠ 0 := fun h ↦ hMA_diff (by rw [h]; rfl)
  have hsum : A * C + C * A ≠ 0 := fun h ↦ h1 (by rw [h]; rfl)
  have hdiff : A * C - C * A ≠ 0 := fun h ↦ h2 (by rw [h]; rfl)
  exact ⟨hMsum, hMdiff, hsum, hdiff, not_isLittleO_additiveSplitOp_sub_exactSplitOp hsum,
    not_isLittleO_transportedSplitOp_sub_exactSplitOp hdiff⟩

end AsymptoticsAndDerivatives

/-! ### 4. Unitary Composition Stability vs. Copropagating Fourier Additive Amplification -/

section UnitaryStability

/-- Product of two unitary elements in a star-monoid remains unitary. -/
theorem unitary_mul_mem {𝒜 : Type*} [Monoid 𝒜] [StarMul 𝒜] {U V : 𝒜}
    (hU : U ∈ unitary 𝒜) (hV : V ∈ unitary 𝒜) : U * V ∈ unitary 𝒜 :=
  Submonoid.mul_mem (unitary 𝒜) hU hV

private lemma norm_mem_unitary_pow_le {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    {u : 𝒜} (hu : u ∈ unitary 𝒜) (n : ℕ) : ‖u ^ n‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝒜 with _ | _
  · rw [Subsingleton.elim (u ^ n) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary (Submonoid.pow_mem (unitary 𝒜) hu n)).le

/-- Every power of a product of unitary elements in a unital $C^*$-ring has norm at most `1`. -/
theorem norm_unitary_mul_pow_le {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    {U V : 𝒜} (hU : U ∈ unitary 𝒜) (hV : V ∈ unitary 𝒜) (n : ℕ) : ‖(U * V) ^ n‖ ≤ 1 :=
  norm_mem_unitary_pow_le (unitary_mul_mem hU hV) n

/-- Every power of a product of unitary elements in a nontrivial unital $C^*$-ring has norm `1`. -/
theorem norm_unitary_mul_pow {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [Nontrivial 𝒜] {U V : 𝒜} (hU : U ∈ unitary 𝒜) (hV : V ∈ unitary 𝒜) (n : ℕ) :
    ‖(U * V) ^ n‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Submonoid.pow_mem (unitary 𝒜) (unitary_mul_mem hU hV) n)

private lemma smul_mem_skewAdjoint {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℝ 𝒜]
    [StarModule ℝ 𝒜] {A : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (τ : ℝ) : τ • A ∈ skewAdjoint 𝒜 := by
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp hA, smul_neg]

/-- For skew-adjoint generators $A, C \in \mathrm{skewAdjoint}(\mathcal{A})$ in a Banach
$*$-algebra over $\mathbb{R}$, `transportedSplitOp A C τ` is unitary for every $\tau$
(Section 5.1). -/
theorem transportedSplitOp_mem_unitary {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜]
    [ContinuousStar 𝒜] [NormedAlgebra ℝ 𝒜] [StarModule ℝ 𝒜] [CompleteSpace 𝒜]
    {A C : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hC : C ∈ skewAdjoint 𝒜) (τ : ℝ) :
    transportedSplitOp A C τ ∈ unitary 𝒜 := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℝ 𝒜
  rw [transportedSplitOp_eq_mul]
  exact unitary_mul_mem
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (smul_mem_skewAdjoint hA τ))
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (smul_mem_skewAdjoint hC τ))

/-- Every iterate `(transportedSplitOp A C τ) ^ n` of skew-adjoint generators in a unital
$C^*$-algebra over $\mathbb{R}$ has norm at most `1`. -/
theorem norm_transportedSplitOp_pow_le {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜]
    [CStarRing 𝒜] [ContinuousStar 𝒜] [NormedAlgebra ℝ 𝒜] [StarModule ℝ 𝒜] [CompleteSpace 𝒜]
    {A C : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hC : C ∈ skewAdjoint 𝒜) (τ : ℝ) (n : ℕ) :
    ‖(transportedSplitOp A C τ) ^ n‖ ≤ 1 :=
  norm_mem_unitary_pow_le (transportedSplitOp_mem_unitary hA hC τ) n

/-- Every iterate `(transportedSplitOp A C τ) ^ n` of skew-adjoint generators in a nontrivial
unital $C^*$-algebra over $\mathbb{R}$ has exact unit norm `1`. -/
theorem norm_transportedSplitOp_pow {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [ContinuousStar 𝒜] [NormedAlgebra ℝ 𝒜] [StarModule ℝ 𝒜] [CompleteSpace 𝒜] [Nontrivial 𝒜]
    {A C : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hC : C ∈ skewAdjoint 𝒜) (τ : ℝ) (n : ℕ) :
    ‖(transportedSplitOp A C τ) ^ n‖ = 1 :=
  CStarRing.norm_of_mem_unitary
    (Submonoid.pow_mem (unitary 𝒜) (transportedSplitOp_mem_unitary hA hC τ) n)

section LinearIsometryStability

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Composition of two linear isometries preserves vector norms identically. -/
theorem norm_comp_linearIsometry_apply (U V : E →ₗᵢ[𝕜] E) (x : E) : ‖(U.comp V) x‖ = ‖x‖ :=
  (U.comp V).norm_map x

private lemma linearIsometry_pow_toContinuousLinearMap (f : E →ₗᵢ[𝕜] E) (n : ℕ) :
    (f.toContinuousLinearMap) ^ n = (f ^ n).toContinuousLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, LinearIsometry.one_def, LinearIsometry.id_toContinuousLinearMap,
      ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]; ext x
    simp [ContinuousLinearMap.mul_def, LinearIsometry.mul_def]

/-- Every iterate of the composition of two linear isometries has operator norm at most `1`. -/
theorem norm_comp_toContinuousLinearMap_pow_le (U V : E →ₗᵢ[𝕜] E) (n : ℕ) :
    ‖((U.comp V).toContinuousLinearMap) ^ n‖ ≤ 1 := by
  rw [linearIsometry_pow_toContinuousLinearMap]
  exact ((U.comp V) ^ n).norm_toContinuousLinearMap_le

/-- On any nontrivial normed space, every iterate of the composition of two linear isometries has
exact operator norm `1`. -/
theorem norm_comp_toContinuousLinearMap_pow [Nontrivial E] (U V : E →ₗᵢ[𝕜] E) (n : ℕ) :
    ‖((U.comp V).toContinuousLinearMap) ^ n‖ = 1 := by
  rw [linearIsometry_pow_toContinuousLinearMap]; exact ((U.comp V) ^ n).norm_toContinuousLinearMap

end LinearIsometryStability

end UnitaryStability

/-! ### 5. Scalar Fourier Factors, Copropagating Amplification, and Single Euler Acoustic Branch -/

section FourierModes

/-- Scalar amplification factor $e^{-i\alpha} + e^{-i\beta} - 1$ of the additive RB split. -/
def additiveFourierFactor (α β : ℝ) : ℂ :=
  Complex.exp (-Complex.I * α) + Complex.exp (-Complex.I * β) - 1

/-- Definitional equation for `additiveFourierFactor`. -/
theorem additiveFourierFactor_def (α β : ℝ) :
    additiveFourierFactor α β =
      Complex.exp (-Complex.I * α) + Complex.exp (-Complex.I * β) - 1 := by rfl
@[simp, grind =] theorem additiveFourierFactor_zero_left (β : ℝ) :
    additiveFourierFactor 0 β = Complex.exp (-Complex.I * β) := by simp [additiveFourierFactor_def]
@[simp, grind =] theorem additiveFourierFactor_zero_right (α : ℝ) :
    additiveFourierFactor α 0 = Complex.exp (-Complex.I * α) := by simp [additiveFourierFactor_def]

/-- Scalar amplification factor $e^{-i\alpha} + e^{-i\alpha}(e^{-i\beta} - 1)$ of RB-TAI. -/
def transportedFourierFactor (α β : ℝ) : ℂ :=
  Complex.exp (-Complex.I * α) + Complex.exp (-Complex.I * α) * (Complex.exp (-Complex.I * β) - 1)

/-- Definitional equation for `transportedFourierFactor`. -/
theorem transportedFourierFactor_def (α β : ℝ) :
    transportedFourierFactor α β = Complex.exp (-Complex.I * α) +
      Complex.exp (-Complex.I * α) * (Complex.exp (-Complex.I * β) - 1) := by rfl
@[simp, grind =] theorem transportedFourierFactor_zero_left (β : ℝ) :
    transportedFourierFactor 0 β = Complex.exp (-Complex.I * β) := by
  simp [transportedFourierFactor_def]
@[simp, grind =] theorem transportedFourierFactor_zero_right (α : ℝ) :
    transportedFourierFactor α 0 = Complex.exp (-Complex.I * α) := by
  simp [transportedFourierFactor_def]

/-- Exact scalar Fourier phase factor $e^{-i(\alpha + \beta)}$ for the unsplit frozen evolution. -/
def exactFourierFactor (α β : ℝ) : ℂ := Complex.exp (-Complex.I * (α + β))

/-- Definitional equation for `exactFourierFactor`. -/
theorem exactFourierFactor_def (α β : ℝ) :
    exactFourierFactor α β = Complex.exp (-Complex.I * (α + β)) := by rfl
@[simp, grind =] theorem exactFourierFactor_zero_left (β : ℝ) :
    exactFourierFactor 0 β = Complex.exp (-Complex.I * β) := by simp [exactFourierFactor_def]
@[simp, grind =] theorem exactFourierFactor_zero_right (α : ℝ) :
    exactFourierFactor α 0 = Complex.exp (-Complex.I * α) := by simp [exactFourierFactor_def]

/-- Multiplicative reduction of `transportedFourierFactor`. -/
theorem transportedFourierFactor_eq_mul (α β : ℝ) :
    transportedFourierFactor α β = Complex.exp (-Complex.I * α) * Complex.exp (-Complex.I * β) := by
  rw [transportedFourierFactor_def]; ring

/-- Exact phase-identity agreement of the RB-TAI split on any scalar Fourier mode (Section 4.2):
$e^{-i\alpha}(1 + e^{-i\beta} - 1) = e^{-i(\alpha + \beta)}$. -/
theorem transportedFourierFactor_eq_exact (α β : ℝ) :
    transportedFourierFactor α β = exactFourierFactor α β := by
  rw [transportedFourierFactor_eq_mul, exactFourierFactor_def, ← Complex.exp_add]; congr 1; ring

/-- Exact algebraic phase defect factorization of the additive RB Fourier factor (Section 4.2):
`additiveFourierFactor α β - exactFourierFactor α β = (e^{-iα} - 1)(1 - e^{-iβ})`. -/
theorem additiveFourierFactor_sub_exact (α β : ℝ) :
    additiveFourierFactor α β - exactFourierFactor α β =
      (Complex.exp (-Complex.I * α) - 1) * (1 - Complex.exp (-Complex.I * β)) := by
  rw [additiveFourierFactor_def, ← transportedFourierFactor_eq_exact,
    transportedFourierFactor_eq_mul]; ring

/-- **Exact trigonometric amplification modulus identity** for the additive RB split:
$|e^{-i\alpha} + e^{-i\beta} - 1|^2 = 1 + 8 \sin(\alpha/2) \sin(\beta/2) \cos((\alpha-\beta)/2)$. -/
theorem norm_sq_additiveFourierFactor (α β : ℝ) :
    ‖additiveFourierFactor α β‖ ^ 2 =
      1 + 8 * Real.sin (α / 2) * Real.sin (β / 2) * Real.cos ((α - β) / 2) := by
  have hexp : ∀ θ : ℝ, Complex.exp (-Complex.I * θ) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := fun θ ↦ by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  rw [additiveFourierFactor_def, hexp α, hexp β]
  have hre : ((Real.cos α : ℂ) - Real.sin α * Complex.I +
      ((Real.cos β : ℂ) - Real.sin β * Complex.I) - 1).re = Real.cos α + Real.cos β - 1 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him : ((Real.cos α : ℂ) - Real.sin α * Complex.I +
      ((Real.cos β : ℂ) - Real.sin β * Complex.I) - 1).im = -(Real.sin α + Real.sin β) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  set x : ℝ := α / 2; set y : ℝ := β / 2
  have hc2 : ∀ t : ℝ, Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := fun t ↦ by
    rw [Real.cos_two_mul', Real.cos_sq']; ring
  rw [show (α - β) / 2 = x - y by ring, show α = 2 * x by ring, show β = 2 * y by ring,
    hc2 x, hc2 y, Real.sin_two_mul, Real.sin_two_mul, Real.cos_sub]
  linear_combination 4 * Real.sin x ^ 2 * Real.cos_sq' x + 4 * Real.sin y ^ 2 * Real.cos_sq' y

/-- Unitarity of the transported Fourier amplification factor for all phase shifts `α, β : ℝ`. -/
theorem norm_transportedFourierFactor (α β : ℝ) : ‖transportedFourierFactor α β‖ = 1 := by
  rw [transportedFourierFactor_eq_mul, norm_mul,
    show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Every iterate of the transported Fourier amplification factor has exact modulus `1`. -/
theorem norm_transportedFourierFactor_pow (α β : ℝ) (n : ℕ) :
    ‖(transportedFourierFactor α β) ^ n‖ = 1 := by
  rw [norm_pow, norm_transportedFourierFactor, one_pow]

/-- Unitarity of the exact Fourier phase factor for all `α, β : ℝ`. -/
theorem norm_exactFourierFactor (α β : ℝ) : ‖exactFourierFactor α β‖ = 1 := by
  rw [← transportedFourierFactor_eq_exact, norm_transportedFourierFactor]

/-- **Strict amplification instability on copropagating Fourier modes**: whenever
`α, β ∈ (0, 2π)` satisfy `|α - β| < π`, `1 < ‖additiveFourierFactor α β‖`. -/
theorem one_lt_norm_additiveFourierFactor_of_abs_sub_lt_pi {α β : ℝ} (hα0 : 0 < α)
    (hα : α < 2 * Real.pi) (hβ0 : 0 < β) (hβ : β < 2 * Real.pi) (hdiff : |α - β| < Real.pi) :
    1 < ‖additiveFourierFactor α β‖ := by
  have hsα : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsβ : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos ((α - β) / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩
  have hsq : 1 < ‖additiveFourierFactor α β‖ ^ 2 := by
    rw [norm_sq_additiveFourierFactor]; nlinarith [mul_pos (mul_pos hsα hsβ) hc]
  nlinarith [norm_nonneg (additiveFourierFactor α β)]

/-- **Strict amplification instability on `(0, π) × (0, π)`**: whenever `0 < α < π` and
`0 < β < π`, the additive amplification factor has modulus strictly greater than `1`. -/
theorem one_lt_norm_additiveFourierFactor {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) : 1 < ‖additiveFourierFactor α β‖ :=
  one_lt_norm_additiveFourierFactor_of_abs_sub_lt_pi hα0 (by linarith [Real.pi_pos]) hβ0
    (by linarith [Real.pi_pos]) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Iterates of the additive Fourier factor diverge exponentially to `+∞` whenever
`α, β ∈ (0, 2π)` and `|α - β| < π`. -/
theorem tendsto_norm_additiveFourierFactor_pow_atTop_of_abs_sub_lt_pi {α β : ℝ} (hα0 : 0 < α)
    (hα : α < 2 * Real.pi) (hβ0 : 0 < β) (hβ : β < 2 * Real.pi) (hdiff : |α - β| < Real.pi) :
    Tendsto (fun n : ℕ ↦ ‖(additiveFourierFactor α β) ^ n‖) atTop atTop := by
  simp_rw [norm_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_norm_additiveFourierFactor_of_abs_sub_lt_pi hα0 hα hβ0 hβ hdiff)

/-- Iterates of the additive Fourier factor diverge exponentially to `+∞` on every mode
`0 < α < π`, `0 < β < π`, contrasting with `norm_transportedFourierFactor_pow`. -/
theorem tendsto_norm_additiveFourierFactor_pow_atTop {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) :
    Tendsto (fun n : ℕ ↦ ‖(additiveFourierFactor α β) ^ n‖) atTop atTop := by
  simp_rw [norm_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_norm_additiveFourierFactor hα0 hαπ hβ0 hβπ)

/-- Explicit witness at `α = β = π / 2`: `‖additiveFourierFactor (π / 2) (π / 2)‖ = √5 > 1`. -/
theorem norm_additiveFourierFactor_pi_div_two :
    ‖additiveFourierFactor (Real.pi / 2) (Real.pi / 2)‖ = Real.sqrt 5 ∧
      1 < ‖additiveFourierFactor (Real.pi / 2) (Real.pi / 2)‖ := by
  have hsq : ‖additiveFourierFactor (Real.pi / 2) (Real.pi / 2)‖ ^ 2 = 5 := by
    rw [norm_sq_additiveFourierFactor, sub_self, zero_div, Real.cos_zero,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    linear_combination 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hnorm : ‖additiveFourierFactor (Real.pi / 2) (Real.pi / 2)‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨hnorm, ?_⟩
  rw [hnorm, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma additiveFourierFactor_eq_additiveSplitOp (a b τ : ℝ) :
    additiveFourierFactor (a * τ) (b * τ) =
      additiveSplitOp ((-Complex.I * (a : ℂ)) : ℂ) ((-Complex.I * (b : ℂ)) : ℂ) τ := by
  rw [additiveFourierFactor_def, additiveSplitOp_def, Complex.exp_eq_exp_ℂ, Complex.real_smul,
    Complex.real_smul]
  congr 2 <;> congr 1 <;> (push_cast; ring)

private lemma exactFourierFactor_eq_exactSplitOp (a b τ : ℝ) :
    exactFourierFactor (a * τ) (b * τ) =
      exactSplitOp ((-Complex.I * (a : ℂ)) : ℂ) ((-Complex.I * (b : ℂ)) : ℂ) τ := by
  rw [exactFourierFactor_def, exactSplitOp_def, Complex.exp_eq_exp_ℂ, Complex.real_smul]
  congr 1; push_cast; ring

/-- First derivative at $\Delta t = 0$ of the single acoustic branch additive defect vanishes. -/
theorem deriv_additiveFourierFactor_sub_exact_zero (ω₀ s c₀ K : ℝ) :
    deriv (fun τ : ℝ ↦
      additiveFourierFactor (ω₀ * τ) (s * c₀ * K * τ) -
        exactFourierFactor (ω₀ * τ) (s * c₀ * K * τ)) 0 = 0 := by
  simp_rw [additiveFourierFactor_eq_additiveSplitOp, exactFourierFactor_eq_exactSplitOp]
  exact deriv_additiveSplitOp_sub_exactSplitOp_zero _ _

/-- Second derivative at $\Delta t = 0$ of the single acoustic branch additive defect equals
$2 \omega_0 s c_0 K$, matching $\omega_0 s c_0 K \Delta t^2 + O(\Delta t^3)$ in Section 4.2. -/
theorem iteratedDeriv_two_additiveFourierFactor_sub_exact_zero (ω₀ s c₀ K : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦
      additiveFourierFactor (ω₀ * τ) (s * c₀ * K * τ) -
        exactFourierFactor (ω₀ * τ) (s * c₀ * K * τ)) 0 =
      ((2 * ω₀ * (s * c₀ * K) : ℝ) : ℂ) := by
  simp_rw [additiveFourierFactor_eq_additiveSplitOp, exactFourierFactor_eq_exactSplitOp]
  rw [iteratedDeriv_two_additiveSplitOp_sub_exactSplitOp_zero]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast; linear_combination -2 * (ω₀ : ℂ) * (s : ℂ) * (c₀ : ℂ) * (K : ℂ) * hI

/-- **Exact second-order Fourier branch defect** for an acoustic branch with advection frequency
`ω₀`, branch sign `s`, sound speed `c₀`, and wavenumber norm `K` (Section 4.2). -/
theorem additiveFourierFactor_sub_exact_isBigO (ω₀ s c₀ K : ℝ) :
    (fun τ : ℝ ↦ additiveFourierFactor (ω₀ * τ) (s * c₀ * K * τ) -
      exactFourierFactor (ω₀ * τ) (s * c₀ * K * τ) -
      ((ω₀ * (s * c₀ * K) * τ ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun τ ↦ τ ^ 3 := by
  let A : ℂ := -Complex.I * (ω₀ : ℂ); let C : ℂ := -Complex.I * ((s * c₀ * K : ℝ) : ℂ)
  have hcomm := additiveSplitOp_sub_exactSplitOp_commute_isBigO (Commute.all A C)
  refine hcomm.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [additiveFourierFactor_eq_additiveSplitOp, exactFourierFactor_eq_exactSplitOp]
  have hprod : τ ^ 2 • (A * C) = -((ω₀ * (s * c₀ * K) * τ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.real_smul]; dsimp only [A, C]
    rw [show ((τ ^ 2 : ℝ) : ℂ) * ((-Complex.I * ω₀) * (-Complex.I * (s * c₀ * K : ℝ))) =
        Complex.I ^ 2 * ((ω₀ * (s * c₀ * K) * τ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.I_sq, neg_one_mul]
  rw [hprod, ← sub_eq_add_neg]

/-- **2D Euler single acoustic branch specialization** with convective frequency
$\omega_0(\mathbf{k}) = u_0 k_x + v_0 k_y$ and acoustic phase $\beta = s c_0 K \Delta t$
(Section 4.2). -/
theorem eulerAcousticBranch_additiveDefect_isBigO (u₀ v₀ kx ky s c₀ K : ℝ) :
    (fun τ : ℝ ↦ additiveFourierFactor ((u₀ * kx + v₀ * ky) * τ) (s * c₀ * K * τ) -
      exactFourierFactor ((u₀ * kx + v₀ * ky) * τ) (s * c₀ * K * τ) -
      (((u₀ * kx + v₀ * ky) * (s * c₀ * K) * τ ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun τ ↦ τ ^ 3 :=
  additiveFourierFactor_sub_exact_isBigO (u₀ * kx + v₀ * ky) s c₀ K

/-- **Hyperbolic scaling $O(h^3)$ remainder expansion** under $\Delta t = \nu h$:
leading $h^2$ term $\omega_0 s c_0 K \nu^2 h^2$ up to $O(h^3)$ as $h \to 0$. -/
theorem additiveFourierFactor_sub_exact_hyperbolic_isBigO (ω₀ s c₀ K ν : ℝ) :
    (fun h : ℝ ↦ additiveFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
      exactFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
      ((ω₀ * (s * c₀ * K) * ν ^ 2 * h ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hcont : Continuous fun h : ℝ ↦ ν * h := by fun_prop
  have hcomp := (additiveFourierFactor_sub_exact_isBigO ω₀ s c₀ K).comp_tendsto
    (by simpa only [mul_zero] using (hcont.continuousAt (x := 0)).tendsto)
  dsimp only [Function.comp_def] at hcomp
  have hmul : (fun h : ℝ ↦ (ν * h) ^ 3) =O[𝓝 0] fun h ↦ h ^ 3 := by
    refine IsBigO.of_bound (|ν| ^ 3) (Eventually.of_forall fun h ↦ ?_)
    rw [mul_pow, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs]
  refine (hcomp.trans hmul).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; push_cast; ring_nf

/-- Under acoustic CFL scaling $\Delta t = \nu h$, the additive RB Fourier defect is $O(h^2)$. -/
theorem additiveFourierFactor_sub_exact_hyperbolic_isBigO_sq (ω₀ s c₀ K ν : ℝ) :
    (fun h : ℝ ↦ additiveFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
      exactFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h))) =O[𝓝 0] fun h ↦ h ^ 2 := by
  have hlead : (fun h : ℝ ↦ ((ω₀ * (s * c₀ * K) * ν ^ 2 * h ^ 2 : ℝ) : ℂ)) =O[𝓝 0]
      fun h ↦ h ^ 2 := by
    refine IsBigO.of_bound |ω₀ * (s * c₀ * K) * ν ^ 2| (Eventually.of_forall fun h ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_pow, Real.norm_eq_abs, abs_pow]
  have htot := ((additiveFourierFactor_sub_exact_hyperbolic_isBigO ω₀ s c₀ K ν).trans
    isLittleO_cube_sq.isBigO).add hlead
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [sub_add_cancel]

/-- **Hyperbolic-scaling $\Theta(h^2)$ barrier**: whenever `ω₀ ≠ 0`, `s ≠ 0`, `c₀ ≠ 0`, `K ≠ 0`,
and `ν ≠ 0`, the additive RB Fourier defect under $\Delta t = \nu h$ is not $o(h^2)$ as
$h \to 0$ (Section 4.2). -/
theorem not_isLittleO_additiveFourierFactor_sub_exact_hyperbolic {ω₀ s c₀ K ν : ℝ}
    (hω : ω₀ ≠ 0) (hs : s ≠ 0) (hc : c₀ ≠ 0) (hK : K ≠ 0) (hν : ν ≠ 0) :
    ¬ ((fun h : ℝ ↦ additiveFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
      exactFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h))) =o[𝓝 0] fun h ↦ h ^ 2) := by
  have hc_ne : ((ω₀ * (s * c₀ * K) * ν ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero hω (mul_ne_zero (mul_ne_zero hs hc) hK))
      (pow_ne_zero 2 hν)
  refine not_isLittleO_sq_of_sq_smul_sub_isBigO_cube hc_ne ?_
  have heq : (fun h : ℝ ↦
      additiveFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
        exactFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
        h ^ 2 • ((ω₀ * (s * c₀ * K) * ν ^ 2 : ℝ) : ℂ)) =
      fun h ↦ additiveFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
        exactFourierFactor (ω₀ * (ν * h)) (s * c₀ * K * (ν * h)) -
        ((ω₀ * (s * c₀ * K) * ν ^ 2 * h ^ 2 : ℝ) : ℂ) := by
    ext h; rw [Complex.real_smul]; push_cast; ring
  rw [heq]; exact additiveFourierFactor_sub_exact_hyperbolic_isBigO ω₀ s c₀ K ν

end FourierModes

end Papers.arxiv_2605_12915
