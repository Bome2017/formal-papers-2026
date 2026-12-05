module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clark Taylor, "Improved Representation of
   Matrix Lie Group Operations through Tensor Notation", arXiv:2606.10289 (v1),
   https://arxiv.org/abs/2606.10289. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2606_10289.LieGroupEstimation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# $\mathrm{SO}(3)$ Library Implementation: Basis Tensor, Rodrigues $\Exp$, $\Log$, and Derivatives

This module formalizes Appendix A of Clark N. Taylor, *Improved Representation of
Matrix Lie Group Operations through Tensor Notation* (`arXiv:2606.10289v1`):

1. **The $\mathfrak{so}(3)$ Skew-Symmetric Basis Tensor $\mathcal{B}$**:
   - The $3 \times 3 \times 3$ basis tensor `so3Basis` (Equation (32)), skew-symmetry
     `transpose_so3Basis`, Gram matrix `basisGramMatrix_so3Basis` ($P_{ij} = 2\delta_{ij}$),
     linear independence `linearIndependent_so3Basis`, and Gram-matrix invertibility
     `isUnit_basisGramMatrix_so3Basis`.
   - The $\mathfrak{so}(3)$ hat matrix `so3Hat` ($\bm{S} = \mathcal{B}_{ijk}\vvec_i$), its explicit
     $3 \times 3$ skew-symmetric form `so3Hat_eq_explicit`, its square `so3Hat_sq_eq_explicit`,
     Euclidean rotation angle `so3Theta` ($\theta = \sqrt{\vvec_i\vvec_i}$), and the
     Cayley–Hamilton cubic identity `so3Hat_cube` ($\bm{S}^3 = -\theta^2 \bm{S}$).
2. **Closed-Form Rodrigues Formula for $\Exp$ and $\mathrm{SO}(3)$ Membership**
   (Appendix A.1):
   - The Rodrigues matrix `so3Rodrigues` ($\bm{I} + \frac{\sin\theta}{\theta}\bm{S} +
     \frac{1-\cos\theta}{\theta^2}\bm{S}^2$) and the identity
     `lieExp_so3Basis_eq_so3Rodrigues` proving $\Exp(\vvec) = \exp(\mathcal{B}_{ijk}\vvec_i) =
     \bm{I} + \frac{\sin\theta}{\theta}\bm{S} + \frac{1-\cos\theta}{\theta^2}\bm{S}^2$
     (Equation (33) `\label{eq:deriveExpSO3}`).
   - The full $3 \times 3$ entrywise closed-form matrix `so3FullExpMatrix` and the theorem
     `lieExp_so3Basis_eq_so3FullExpMatrix` (Equation (34) `\label{eq:fullExpSO3}`).
   - Special orthogonal group membership `lieExp_so3Basis_mem_specialOrthogonalGroup` proving
     $\Exp(\vvec) \in \mathrm{SO}(3)$ ($\Exp(\vvec)^\top \Exp(\vvec) = \bm{I}$ and
     $\det(\Exp(\vvec)) = 1$).
3. **Closed-Form $\Log$ Identities: Off-Diagonal Contraction and Near-$\pi$ Diagonal Extraction**
   (Appendix A.2):
   - Off-diagonal basis contraction `sum_so3Basis_mul_lieExp`:
     $\mathcal{B}_{ijk}\Exp(\vvec)_{jk} = 2\frac{\sin\theta}{\theta}\vvec_i$ (Equation (35)).
   - Trace identity `trace_lieExp_so3Basis`:
     $\mathrm{tr}(\Exp(\vvec)) = 3 - 2(1 - \cos\theta) = 1 + 2\cos\theta$.
   - Off-diagonal inversion formula `so3_log_offDiag_formula`:
     when $\sin\theta \ne 0$,
     $\vvec_i = \frac{\theta}{2\sin\theta}\mathcal{B}_{ijk}\Exp(\vvec)_{jk}$
     (Equation (36)).
   - Near-$\pi$ diagonal extraction vector `so3DiagLogVec`:
     $\bm{s}_i = \frac{2\V_{ii} + (1 - \mathrm{tr}(\V))}{3 - \mathrm{tr}(\V)} =
     \frac{\vvec_i^2}{\theta^2}$ (`so3DiagLogVec_lieExp`, Equation (37)), and magnitude recovery
     $\theta\sqrt{\bm{s}_i} = |\vvec_i|$ (`so3Theta_mul_sqrt_so3DiagLogVec`).
4. **Exact 3D Derivative Tensor $\partial\Exp(\vvec)_{jk}/\partial\vvec_i$** (Appendix A.3):
   - Partial derivatives of $\theta = \sqrt{\vvec_i\vvec_i}$ (`hasDerivAt_so3Theta`),
     $\bm{S}_{jk} = \vvec_i\mathcal{B}_{ijk}$ (`hasDerivAt_so3Hat`),
     $(\bm{S}^2)_{jl} = \bm{S}_{jk}\bm{S}_{kl}$ (`hasDerivAt_so3Hat_sq`), and $\exp(\bm{S})$ with
     respect to $\theta$ (`so3ExpDerivTheta`, `hasDerivAt_sinc`,
     `hasDerivAt_one_sub_cos_div_sq`).
   - Complete 3D derivative tensor `so3ExpDerivTensor` and the main theorem
     `hasDerivAt_lieExp_so3Basis` proving Equation (38) for all $\vvec \ne 0$.
5. **Canonical-Carrier Bridge to `PaperLib.Geometry.Euclidean.RodriguesRotation`**:
   - Identification of `so3Hat` with `TauCeti.crossProductMatrix ℝ`
     (`so3Hat_eq_crossProductMatrix`), `so3Rodrigues` with `Matrix.rodrigues`
     (`so3Rodrigues_eq_rodrigues`), and `lieExp so3Basis` with `Matrix.angleVectorRot`
     (`lieExp_so3Basis_eq_angleVectorRot`).
   - Surjectivity of $\Exp$ from the closed ball $\{\vvec \mid \theta(\vvec) \le \pi\}$ onto
     $\mathrm{SO}(3)$ (`exists_lieExp_so3Basis_eq`) and injectivity on the open ball
     $\{\vvec \mid \theta(\vvec) < \pi\}$ (`lieExp_so3Basis_injOn_openBall`).
6. **Two-Branch $\mathrm{SO}(3)$ Logarithm `so3Log` and Local/Global Inversion**
   (Appendix A.2):
   - Trace angle recovery `so3LogAngle` (`so3LogAngle_lieExp`), off-diagonal contraction vector
     `so3OffDiagVec`, and the explicit two-branch logarithm `so3Log` combining the off-diagonal
     formula (Equation (36)) and the near-$\pi$ diagonal magnitude-and-sign formula
     (Equation (37)).
   - Exact left-inverse `so3Log_lieExp` on $\{\vvec \mid \theta(\vvec) < \pi\}$, neighborhood
     eventual-equality `so3Log_lieExp_eventually`, and right-inverse `lieExp_so3Log` on
     $\{\V \in \mathrm{SO}(3) \mid -1 < \mathrm{tr}(\V)\}$.
7. **Total Derivative Matrix, Fréchet Derivative, Gram Invertibility, and Curve Chain Rule**:
   - Total directional derivative matrices `so3ExpDerivMatrix` (extending `so3ExpDerivTensor` to
     $\vvec = 0$ via `so3Basis`), global Fréchet derivative `hasFDerivAt_lieExp_so3Basis`,
     linear independence `linearIndependent_so3ExpDerivMatrix` and Gram-matrix invertibility
     `isUnit_derivGramMatrix_so3ExpDerivMatrix` for all $\vvec$ with
     $\vvec = 0 \lor \cos\theta(\vvec) \ne 1$ (in particular $\theta(\vvec) < \pi$), and the
     end-to-end analytic curve derivative `hasDerivAt_so3Log_comp_curve` via
     `logDerivPseudoInverse`.

## Main declarations

- `Papers.arxiv_2606_10289.so3Basis`, `Papers.arxiv_2606_10289.basisGramMatrix_so3Basis`,
  `Papers.arxiv_2606_10289.linearIndependent_so3Basis`, `Papers.arxiv_2606_10289.so3Hat`,
  `Papers.arxiv_2606_10289.so3Theta`, `Papers.arxiv_2606_10289.so3Hat_cube`
- `Papers.arxiv_2606_10289.so3Rodrigues`,
  `Papers.arxiv_2606_10289.lieExp_so3Basis_eq_so3Rodrigues`,
  `Papers.arxiv_2606_10289.so3FullExpMatrix`,
  `Papers.arxiv_2606_10289.lieExp_so3Basis_eq_so3FullExpMatrix`,
  `Papers.arxiv_2606_10289.lieExp_so3Basis_mem_specialOrthogonalGroup`
- `Papers.arxiv_2606_10289.sum_so3Basis_mul_lieExp`,
  `Papers.arxiv_2606_10289.trace_lieExp_so3Basis`,
  `Papers.arxiv_2606_10289.so3_log_offDiag_formula`,
  `Papers.arxiv_2606_10289.so3DiagLogVec`,
  `Papers.arxiv_2606_10289.so3DiagLogVec_lieExp`,
  `Papers.arxiv_2606_10289.so3Theta_mul_sqrt_so3DiagLogVec`
- `Papers.arxiv_2606_10289.hasDerivAt_so3Theta`,
  `Papers.arxiv_2606_10289.hasDerivAt_so3Hat`,
  `Papers.arxiv_2606_10289.hasDerivAt_so3Hat_sq`,
  `Papers.arxiv_2606_10289.so3ExpDerivTheta`,
  `Papers.arxiv_2606_10289.so3ExpDerivTensor`,
  `Papers.arxiv_2606_10289.hasDerivAt_lieExp_so3Basis`
- `Papers.arxiv_2606_10289.so3Hat_eq_crossProductMatrix`,
  `Papers.arxiv_2606_10289.so3Rodrigues_eq_rodrigues`,
  `Papers.arxiv_2606_10289.lieExp_so3Basis_eq_angleVectorRot`,
  `Papers.arxiv_2606_10289.exists_lieExp_so3Basis_eq`,
  `Papers.arxiv_2606_10289.lieExp_so3Basis_injOn_openBall`
- `Papers.arxiv_2606_10289.so3LogAngle`,
  `Papers.arxiv_2606_10289.so3LogAngle_lieExp`,
  `Papers.arxiv_2606_10289.so3OffDiagVec`,
  `Papers.arxiv_2606_10289.so3Log`,
  `Papers.arxiv_2606_10289.so3Log_lieExp`,
  `Papers.arxiv_2606_10289.so3Log_lieExp_eventually`,
  `Papers.arxiv_2606_10289.lieExp_so3Log`,
  `Papers.arxiv_2606_10289.lieExp_so3Basis_eq_iff_eq_so3Log`
- `Papers.arxiv_2606_10289.so3ExpDerivMatrix`,
  `Papers.arxiv_2606_10289.hasFDerivAt_lieExp_so3Basis`,
  `Papers.arxiv_2606_10289.linearIndependent_so3ExpDerivMatrix`,
  `Papers.arxiv_2606_10289.isUnit_derivGramMatrix_so3ExpDerivMatrix`,
  `Papers.arxiv_2606_10289.hasDerivAt_so3Log_comp_curve`,
  `Papers.arxiv_2606_10289.hasDerivAt_so3Log_comp_curve_eq_deriv`,
  `Papers.arxiv_2606_10289.hasDerivAt_so3Log_comp_curve_zero`
-/

public section

open Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2606_10289

/-! ### 1. The $\mathfrak{so}(3)$ Skew-Symmetric Basis Tensor and Hat Matrix -/

/-- The standard 3-element skew-symmetric basis tensor `B` for the Lie algebra `so(3)` from
Appendix A, Equation (32):
`B_0 = [[0, 0, 0], [0, 0, -1], [0, 1, 0]]`,
`B_1 = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]`,
`B_2 = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]`. -/
@[expose] def so3Basis (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  match i with
  | 0 => Matrix.of ![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]]
  | 1 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
  | 2 => Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Definitional unfolding of `so3Basis`. -/
theorem so3Basis_def (i : Fin 3) :
    so3Basis i =
      match i with
      | 0 => Matrix.of ![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]]
      | 1 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
      | 2 => Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] :=
  rfl

/-- Each slice `so3Basis i` is skew-symmetric: `(so3Basis i)ᵀ = -so3Basis i`. -/
theorem transpose_so3Basis (i : Fin 3) :
    (so3Basis i)ᵀ = -so3Basis i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [so3Basis_def, Matrix.of_apply]

/-- The basis Gram matrix of `so3Basis` is `2 • I_3` (`P_{ij} = 2 δ_{ij}`). -/
theorem basisGramMatrix_so3Basis :
    basisGramMatrix so3Basis = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisGramMatrix_apply, so3Basis_def, Fin.sum_univ_three] <;>
    norm_num

/-- The 3 slices of `so3Basis` are linearly independent over `ℝ`. -/
theorem linearIndependent_so3Basis :
    LinearIndependent ℝ so3Basis := by
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have h21 := congrFun (congrFun hv 2) 1
  have h02 := congrFun (congrFun hv 0) 2
  have h10 := congrFun (congrFun hv 1) 0
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    so3Basis_def, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero,
    zero_add] at h21 h02 h10
  fin_cases i
  · exact h21
  · exact h02
  · exact h10

/-- The basis Gram matrix `basisGramMatrix so3Basis` is invertible. -/
theorem isUnit_basisGramMatrix_so3Basis :
    IsUnit (basisGramMatrix so3Basis) :=
  isUnit_basisGramMatrix_of_linearIndependent linearIndependent_so3Basis

/-- The `so(3)` hat matrix `S = B_{ijk} v_i = lieHat so3Basis v`. -/
@[expose] def so3Hat (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  lieHat so3Basis v

/-- Definitional unfolding of `so3Hat`. -/
theorem so3Hat_def (v : Fin 3 → ℝ) :
    so3Hat v = lieHat so3Basis v :=
  rfl

/-- Explicit $3 \times 3$ matrix representation of `so3Hat v`:
`[[0, -v_2, v_1], [v_2, 0, -v_0], [-v_1, v_0, 0]]`. -/
theorem so3Hat_eq_explicit (v : Fin 3 → ℝ) :
    so3Hat v = Matrix.of ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [so3Hat_def, lieHat_apply, so3Basis_def, Fin.sum_univ_three, Matrix.of_apply]

@[simp]
theorem so3Hat_zero : so3Hat 0 = 0 := by
  simp [so3Hat_def]

@[simp]
theorem so3Hat_smul (a : ℝ) (v : Fin 3 → ℝ) :
    so3Hat (a • v) = a • so3Hat v := by
  simp [so3Hat_def]

/-- `so3Hat v` is skew-symmetric: `(so3Hat v)ᵀ = -so3Hat v`. -/
theorem transpose_so3Hat (v : Fin 3 → ℝ) :
    (so3Hat v)ᵀ = -so3Hat v := by
  ext j k
  rw [so3Hat_eq_explicit]
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.of_apply]

/-- Every skew-symmetric matrix `so3Hat v` has trace zero. -/
@[simp]
theorem trace_so3Hat (v : Fin 3 → ℝ) :
    (so3Hat v).trace = 0 := by
  rw [so3Hat_eq_explicit]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- Explicit $3 \times 3$ formula for `(so3Hat v) ^ 2`:
`[[-(v_1^2 + v_2^2), v_0 v_1, v_0 v_2],`
` [v_0 v_1, -(v_0^2 + v_2^2), v_1 v_2],`
` [v_0 v_2, v_1 v_2, -(v_0^2 + v_1^2)]]`. -/
theorem so3Hat_sq_eq_explicit (v : Fin 3 → ℝ) :
    so3Hat v ^ 2 =
      Matrix.of
        ![![-(v 1 ^ 2 + v 2 ^ 2), v 0 * v 1, v 0 * v 2],
          ![v 0 * v 1, -(v 0 ^ 2 + v 2 ^ 2), v 1 * v 2],
          ![v 0 * v 2, v 1 * v 2, -(v 0 ^ 2 + v 1 ^ 2)]] := by
  ext j k
  rw [sq, Matrix.mul_apply, so3Hat_eq_explicit]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_three, Matrix.of_apply] <;>
    ring

/-- The rotation angle `θ = ‖v‖ = √(v_0^2 + v_1^2 + v_2^2)` of an `so(3)` vector `v : Fin 3 → ℝ`. -/
@[expose] noncomputable def so3Theta (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, v i ^ 2)

/-- Definitional unfolding of `so3Theta`. -/
theorem so3Theta_def (v : Fin 3 → ℝ) :
    so3Theta v = Real.sqrt (∑ i : Fin 3, v i ^ 2) :=
  rfl

/-- `so3Theta v` is always nonnegative. -/
theorem so3Theta_nonneg (v : Fin 3 → ℝ) :
    0 ≤ so3Theta v :=
  Real.sqrt_nonneg _

@[simp]
theorem so3Theta_zero : so3Theta 0 = 0 := by
  simp [so3Theta_def]

/-- `so3Theta v ^ 2 = ∑ i : Fin 3, v i ^ 2 = v_0^2 + v_1^2 + v_2^2`. -/
theorem so3Theta_sq (v : Fin 3 → ℝ) :
    so3Theta v ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [so3Theta_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- `so3Theta v = 0` if and only if `v = 0`. -/
theorem so3Theta_eq_zero_iff (v : Fin 3 → ℝ) :
    so3Theta v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin 3, v i ^ 2 = 0 := by
      rw [← so3Theta_sq, h, sq, mul_zero]
    rw [Fin.sum_univ_three] at hsq
    have h0 := sq_nonneg (v 0)
    have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2)
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact sq_eq_zero_iff.mp (by linarith)
  · rintro rfl
    exact so3Theta_zero

/-- For any nonzero vector `v ≠ 0`, `0 < so3Theta v`. -/
theorem so3Theta_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < so3Theta v :=
  lt_of_le_of_ne (so3Theta_nonneg v) (Ne.symm ((so3Theta_eq_zero_iff v).not.mpr hv))

/-- Cayley–Hamilton cubic identity for `so3Hat v`:
`(so3Hat v) ^ 3 = -(so3Theta v ^ 2) • so3Hat v`. -/
theorem so3Hat_cube (v : Fin 3 → ℝ) :
    so3Hat v ^ 3 = -(so3Theta v ^ 2) • so3Hat v := by
  have hpow : so3Hat v ^ 3 = so3Hat v ^ 2 * so3Hat v := by
    rw [pow_succ, sq]
  rw [hpow, so3Theta_sq, Fin.sum_univ_three, so3Hat_sq_eq_explicit, so3Hat_eq_explicit]
  ext j k
  rw [Matrix.mul_apply]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_three, Matrix.of_apply] <;>
    ring

/-! ### 2. Rodrigues' Rotation Formula for $\Exp(\vvec)$ and $\mathrm{SO}(3)$ Membership -/

/-- The Rodrigues rotation matrix expression
`I + (sin θ / θ) • S + ((1 - cos θ) / θ^2) • S^2` from Equation (33). -/
@[expose] noncomputable def so3Rodrigues (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (Real.sin (so3Theta v) / so3Theta v) • so3Hat v +
    ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 2) • so3Hat v ^ 2

/-- Definitional unfolding of `so3Rodrigues`. -/
theorem so3Rodrigues_def (v : Fin 3 → ℝ) :
    so3Rodrigues v =
      1 + (Real.sin (so3Theta v) / so3Theta v) • so3Hat v +
        ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 2) • so3Hat v ^ 2 :=
  rfl

@[simp]
theorem so3Rodrigues_zero : so3Rodrigues 0 = 1 := by
  simp [so3Rodrigues_def]

/-- **Rodrigues' rotation formula (Equation (33) `\label{eq:deriveExpSO3}`).**
For every vector `v : Fin 3 → ℝ`, the matrix exponential `lieExp so3Basis v = exp(B_{ijk} v_i)`
equals `I + (sin θ / θ) • S + ((1 - cos θ) / θ^2) • S^2`, where `S = so3Hat v` and
`θ = so3Theta v`. -/
theorem lieExp_so3Basis_eq_so3Rodrigues (v : Fin 3 → ℝ) :
    lieExp so3Basis v = so3Rodrigues v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · set θ := so3Theta v with hθ_def
    have hθ_pos : 0 < θ := so3Theta_pos_of_ne_zero hv
    have hθ : θ ≠ 0 := ne_of_gt hθ_pos
    have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
    set S := so3Hat v with hS_def
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      1 + (Real.sin (t * θ) / θ) • S + ((1 - Real.cos (t * θ)) / θ ^ 2) • S ^ 2
    let R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      Real.cos (t * θ) • S + (Real.sin (t * θ) / θ) • S ^ 2
    have hR_deriv : ∀ t : ℝ, HasDerivAt R (R' t) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by
        have h1 := (hasDerivAt_id t).mul_const θ
        dsimp only [id] at h1
        have hval : 1 * θ = θ := one_mul θ
        rwa [hval] at h1
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * θ) / θ) (Real.cos (t * θ)) t := by
        have h1 := (Real.hasDerivAt_sin (t * θ)).comp t hlin
        have h2 := h1.div_const θ
        have hval : Real.cos (t * θ) * θ / θ = Real.cos (t * θ) := mul_div_cancel_right₀ _ hθ
        rwa [hval] at h2
      have hcos : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos (s * θ)) / θ ^ 2)
          (Real.sin (t * θ) / θ) t := by
        have h1 := ((Real.hasDerivAt_cos (t * θ)).comp t hlin).const_sub 1
        have h2 := h1.div_const (θ ^ 2)
        have hval : -(-Real.sin (t * θ) * θ) / θ ^ 2 = Real.sin (t * θ) / θ := by
          field_simp [hθ]
        rwa [hval] at h2
      have hterm1 := (hsin.smul_const S).const_add (1 : Matrix (Fin 3) (Fin 3) ℝ)
      have hterm2 := hcos.smul_const (S ^ 2)
      exact hterm1.add hterm2
    have hSR : ∀ t : ℝ, S * R t = R' t := by
      intro t
      dsimp [R, R']
      have hS3 : S * S ^ 2 = -(θ ^ 2) • S := by
        rw [← pow_succ', hS_def, hθ_def, so3Hat_cube]
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
        ← sq, hS3]
      ext j k
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hcoeff :
          (1 - Real.cos (t * θ)) / θ ^ 2 * (-(θ ^ 2) * S j k) =
            -(1 - Real.cos (t * θ)) * S j k := by
        calc (1 - Real.cos (t * θ)) / θ ^ 2 * (-(θ ^ 2) * S j k)
            = -(((1 - Real.cos (t * θ)) / θ ^ 2 * θ ^ 2) * S j k) := by ring
          _ = -(1 - Real.cos (t * θ)) * S j k := by
            rw [div_mul_cancel₀ _ hθ2]
            ring
      rw [hcoeff]
      ring
    set g : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ exp (t • -S) * R t with hg_def
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-S) t
      have hprod := hexp.fun_mul (hR_deriv t)
      have hzero : exp (t • -S) * -S * R t + exp (t • -S) * R' t = 0 := by
        rw [Matrix.mul_assoc, Matrix.neg_mul, hSR t, Matrix.mul_neg, neg_add_cancel]
      rw [hg_def, ← hzero]
      exact hprod
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) 1 0
    have hg0 : g 0 = 1 := by
      simp [hg_def, R]
    have hg1 : exp (-S) * so3Rodrigues v = 1 := by
      rw [hg0] at hconst
      rw [so3Rodrigues_def, ← hθ_def, ← hS_def]
      simpa only [hg_def, one_smul, R, one_mul] using hconst
    calc lieExp so3Basis v
        = exp S * (exp (-S) * so3Rodrigues v) := by
          rw [hg1, Matrix.mul_one, lieExp_def, hS_def, so3Hat_def]
      _ = so3Rodrigues v := Matrix.exp_mul_exp_neg_mul S (so3Rodrigues v)

/-- The explicit $3 \times 3$ rotation matrix from Equation (34). -/
@[expose] noncomputable def so3FullExpMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θ := so3Theta v
  let a := Real.sin θ / θ
  let b := (1 - Real.cos θ) / θ ^ 2
  Matrix.of
    ![![1 - b * (v 1 ^ 2 + v 2 ^ 2), -a * v 2 + b * (v 0 * v 1), a * v 1 + b * (v 0 * v 2)],
      ![a * v 2 + b * (v 0 * v 1), 1 - b * (v 0 ^ 2 + v 2 ^ 2), -a * v 0 + b * (v 1 * v 2)],
      ![-a * v 1 + b * (v 0 * v 2), a * v 0 + b * (v 1 * v 2), 1 - b * (v 0 ^ 2 + v 1 ^ 2)]]

/-- **Full $3 \times 3$ entrywise formula for $\Exp(\vvec)$
(Equation (34) `\label{eq:fullExpSO3}`).**
`lieExp so3Basis v` equals the explicit $3 \times 3$ matrix `so3FullExpMatrix v`. -/
theorem lieExp_so3Basis_eq_so3FullExpMatrix (v : Fin 3 → ℝ) :
    lieExp so3Basis v = so3FullExpMatrix v := by
  rw [lieExp_so3Basis_eq_so3Rodrigues, so3Rodrigues_def, so3FullExpMatrix,
    so3Hat_sq_eq_explicit, so3Hat_eq_explicit]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.of_apply] <;>
    ring

/-- The transpose of `lieExp so3Basis v` is `lieExp so3Basis (-v)`. -/
theorem transpose_lieExp_so3Basis (v : Fin 3 → ℝ) :
    (lieExp so3Basis v)ᵀ = lieExp so3Basis (-v) := by
  rw [lieExp_def, lieExp_def, ← Matrix.exp_transpose]
  congr 1
  have hneg : lieHat so3Basis (-v) = -so3Hat v := by
    simpa [so3Hat_def] using lieHat_smul so3Basis (-1 : ℝ) v
  rw [← so3Hat_def, transpose_so3Hat, hneg]

/-- `lieExp so3Basis v` is an orthogonal matrix: `(lieExp so3Basis v)ᵀ * lieExp so3Basis v = 1`
and `lieExp so3Basis v * (lieExp so3Basis v)ᵀ = 1`. -/
theorem lieExp_so3Basis_mem_orthogonalGroup (v : Fin 3 → ℝ) :
    lieExp so3Basis v ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h := lieExp_neg_mul_lieExp so3Basis (-v)
  simpa only [star_trivial, transpose_lieExp_so3Basis, neg_neg] using h

/-- Every matrix `lieExp so3Basis v` has determinant `1`. -/
theorem det_lieExp_so3Basis (v : Fin 3 → ℝ) :
    (lieExp so3Basis v).det = 1 := by
  rw [lieExp_def, ← so3Hat_def, Matrix.det_exp, trace_so3Hat, NormedSpace.exp_zero]

/-- **Every matrix `lieExp so3Basis v` belongs to the special orthogonal group
$\mathrm{SO}(3)$.** -/
theorem lieExp_so3Basis_mem_specialOrthogonalGroup (v : Fin 3 → ℝ) :
    lieExp so3Basis v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨lieExp_so3Basis_mem_orthogonalGroup v, det_lieExp_so3Basis v⟩

/-! ### 3. Closed-Form $\Log$ Identities: Off-Diagonal and Near-$\pi$ Diagonal Formulas -/

/-- **Equation (35): Off-diagonal basis contraction of $\Exp(\vvec)$.**
Contracting the `so(3)` basis tensor `so3Basis` with `lieExp so3Basis v` recovers
`2 * (sin θ / θ) * v_i`: `B_{ijk} Exp(v)_{jk} = 2 (sin θ / θ) v_i`. -/
theorem sum_so3Basis_mul_lieExp (v : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j : Fin 3, ∑ k : Fin 3, so3Basis i j k * lieExp so3Basis v j k) =
      2 * (Real.sin (so3Theta v) / so3Theta v) * v i := by
  rw [lieExp_so3Basis_eq_so3FullExpMatrix, so3FullExpMatrix]
  fin_cases i <;>
    simp [so3Basis_def, Fin.sum_univ_three, Matrix.of_apply] <;>
    ring

/-- **Trace identity for $\Exp(\vvec)$ (Appendix A.2).**
For every vector `v : Fin 3 → ℝ`, `trace (lieExp so3Basis v) = 1 + 2 * cos (so3Theta v)`
(equivalently `3 - 2 * (1 - cos (so3Theta v))`). -/
theorem trace_lieExp_so3Basis (v : Fin 3 → ℝ) :
    (lieExp so3Basis v).trace = 1 + 2 * Real.cos (so3Theta v) := by
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.trace, Matrix.diag]
    norm_num
  · have hθ : so3Theta v ≠ 0 := ne_of_gt (so3Theta_pos_of_ne_zero hv)
    have hθ2 : so3Theta v ^ 2 ≠ 0 := pow_ne_zero 2 hθ
    have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = so3Theta v ^ 2 := by
      simpa only [Fin.sum_univ_three] using (so3Theta_sq v).symm
    rw [lieExp_so3Basis_eq_so3FullExpMatrix, so3FullExpMatrix]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hring :
        1 - (1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 * (v 1 ^ 2 + v 2 ^ 2) +
          (1 - (1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 * (v 0 ^ 2 + v 2 ^ 2)) +
          (1 - (1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) =
        3 - 2 * ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 *
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
      ring
    rw [hring, hsum, div_mul_cancel₀ _ hθ2]
    ring

/-- **Equation (36): Off-diagonal $\Log$ recovery formula.**
Whenever `sin (so3Theta v) ≠ 0`, `v_i = (θ / (2 * sin θ)) * B_{ijk} Exp(v)_{jk}`. -/
theorem so3_log_offDiag_formula {v : Fin 3 → ℝ}
    (hsin : Real.sin (so3Theta v) ≠ 0) (i : Fin 3) :
    v i =
      (so3Theta v / (2 * Real.sin (so3Theta v))) *
        ∑ j : Fin 3, ∑ k : Fin 3, so3Basis i j k * lieExp so3Basis v j k := by
  have hθ : so3Theta v ≠ 0 := fun h ↦ hsin (by simp [h])
  rw [sum_so3Basis_mul_lieExp]
  field_simp [hsin, hθ]

/-- The near-$\pi$ diagonal extraction vector
`s_i(V) = (2 * V_{ii} + (1 - trace V)) / (3 - trace V)` from Equation (37) (Appendix A.2). -/
@[expose] noncomputable def so3DiagLogVec (V : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : ℝ :=
  (2 * V i i + (1 - V.trace)) / (3 - V.trace)

/-- Definitional unfolding of `so3DiagLogVec`. -/
theorem so3DiagLogVec_def (V : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    so3DiagLogVec V i = (2 * V i i + (1 - V.trace)) / (3 - V.trace) :=
  rfl

/-- **Equation (37): Near-$\pi$ diagonal identity for $\Log(\V)$.**
Whenever `cos (so3Theta v) ≠ 1` (so `3 - trace(Exp(v)) = 2 * (1 - cos θ) ≠ 0`),
`so3DiagLogVec (lieExp so3Basis v) i = v_i^2 / θ^2`. -/
theorem so3DiagLogVec_lieExp {v : Fin 3 → ℝ}
    (hcos : Real.cos (so3Theta v) ≠ 1) (i : Fin 3) :
    so3DiagLogVec (lieExp so3Basis v) i = v i ^ 2 / so3Theta v ^ 2 := by
  have hθ : so3Theta v ≠ 0 := fun h ↦ hcos (by simp [h])
  have hθ2 : so3Theta v ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  have h1sub : 1 - Real.cos (so3Theta v) ≠ 0 := sub_ne_zero.mpr (Ne.symm hcos)
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = so3Theta v ^ 2 := by
    simpa only [Fin.sum_univ_three] using (so3Theta_sq v).symm
  rw [so3DiagLogVec_def, trace_lieExp_so3Basis, lieExp_so3Basis_eq_so3FullExpMatrix,
    so3FullExpMatrix]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
    have hnum :
        2 * (1 - (1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 * (v 1 ^ 2 + v 2 ^ 2)) +
          (1 - (1 + 2 * Real.cos (so3Theta v))) =
        2 * (1 - Real.cos (so3Theta v)) *
          (1 - (v 1 ^ 2 + v 2 ^ 2) / so3Theta v ^ 2) := by
      ring
    have hden : 3 - (1 + 2 * Real.cos (so3Theta v)) = 2 * (1 - Real.cos (so3Theta v)) := by ring
    rw [hnum, hden, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h1sub)]
    rw [one_sub_div hθ2, ← hsum]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hnum :
        2 * (1 - (1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 * (v 0 ^ 2 + v 2 ^ 2)) +
          (1 - (1 + 2 * Real.cos (so3Theta v))) =
        2 * (1 - Real.cos (so3Theta v)) *
          (1 - (v 0 ^ 2 + v 2 ^ 2) / so3Theta v ^ 2) := by
      ring
    have hden : 3 - (1 + 2 * Real.cos (so3Theta v)) = 2 * (1 - Real.cos (so3Theta v)) := by ring
    rw [hnum, hden, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h1sub)]
    rw [one_sub_div hθ2, ← hsum]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hnum :
        2 * (1 - (1 - Real.cos (so3Theta v)) / so3Theta v ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) +
          (1 - (1 + 2 * Real.cos (so3Theta v))) =
        2 * (1 - Real.cos (so3Theta v)) *
          (1 - (v 0 ^ 2 + v 1 ^ 2) / so3Theta v ^ 2) := by
      ring
    have hden : 3 - (1 + 2 * Real.cos (so3Theta v)) = 2 * (1 - Real.cos (so3Theta v)) := by ring
    rw [hnum, hden, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h1sub)]
    rw [one_sub_div hθ2, ← hsum]
    ring

/-- Taking the square root of `so3DiagLogVec (lieExp so3Basis v) i` and multiplying by
`so3Theta v` recovers `|v i|` whenever `cos (so3Theta v) ≠ 1`. -/
theorem so3Theta_mul_sqrt_so3DiagLogVec {v : Fin 3 → ℝ}
    (hcos : Real.cos (so3Theta v) ≠ 1) (i : Fin 3) :
    so3Theta v * Real.sqrt (so3DiagLogVec (lieExp so3Basis v) i) = |v i| := by
  have hθ : so3Theta v ≠ 0 := fun h ↦ hcos (by simp [h])
  rw [so3DiagLogVec_lieExp hcos i, Real.sqrt_div (sq_nonneg (v i)),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (so3Theta_nonneg v), mul_div_cancel₀ _ hθ]

/-! ### 4. Exact 3D Derivative Tensor $\partial\Exp(\vvec)_{jk}/\partial\vvec_i$ (Appendix A.3) -/

/-- Partial derivative of `θ = √(v_l v_l)` with respect to `v_i`:
`∂θ/∂v_i = v_i / θ` for every `v ≠ 0`. -/
theorem hasDerivAt_so3Theta {v : Fin 3 → ℝ} (hv : v ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ so3Theta (v + t • Pi.single i 1))
      (v i / so3Theta v) 0 := by
  let e : Fin 3 → ℝ := Pi.single i 1
  have hθ : so3Theta v ≠ 0 := ne_of_gt (so3Theta_pos_of_ne_zero hv)
  have hsq_pos : 0 < ∑ l : Fin 3, (v + (0 : ℝ) • e) l ^ 2 := by
    simp only [zero_smul, add_zero, ← so3Theta_sq]
    exact sq_pos_of_ne_zero hθ
  have hinner :
      HasDerivAt (fun t : ℝ ↦ ∑ l : Fin 3, (v + t • e) l ^ 2)
        (2 * v i) 0 := by
    have hsum :
        HasDerivAt (fun t : ℝ ↦ ∑ l : Fin 3, (v l + t * e l) ^ 2)
          (∑ l : Fin 3, 2 * (v l + 0 * e l) ^ (2 - 1) * (1 * e l)) 0 := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ v l + t * e l) (1 * e l) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (e l)).const_add (v l)
      exact hlin.fun_pow 2
    have hval :
        (∑ l : Fin 3, 2 * (v l + 0 * e l) ^ (2 - 1) * (1 * e l)) = 2 * v i := by
      simp [e, Pi.single_apply]
    rw [hval] at hsum
    exact hsum
  have hsqrt := hinner.sqrt (ne_of_gt hsq_pos)
  have hval :
      2 * v i / (2 * Real.sqrt (∑ l : Fin 3, (v + (0 : ℝ) • e) l ^ 2)) =
        v i / so3Theta v := by
    have h0 : (∑ l : Fin 3, (v + (0 : ℝ) • e) l ^ 2) = ∑ l : Fin 3, v l ^ 2 := by
      simp
    rw [h0, ← so3Theta_def]
    exact mul_div_mul_left (v i) (so3Theta v) two_ne_zero
  rwa [hval] at hsqrt

/-- Partial derivative of `S_{jk} = v_i B_{ijk}` with respect to `v_i`:
`∂S_{jk}/∂v_i = B_{ijk}`. -/
theorem hasDerivAt_so3Hat (v : Fin 3 → ℝ) (i j k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ so3Hat (v + t • Pi.single i 1) j k)
      (so3Basis i j k) 0 := by
  have hexpand :
      (fun t : ℝ ↦ so3Hat (v + t • Pi.single i 1) j k) =
        fun t : ℝ ↦ so3Hat v j k + t * so3Basis i j k := by
    funext t
    rw [so3Hat_def, lieHat_add, lieHat_smul, lieHat_single, one_smul]
    rfl
  rw [hexpand]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (so3Basis i j k)).const_add (so3Hat v j k)
  dsimp only [id] at h1
  have hval : 1 * so3Basis i j k = so3Basis i j k := one_mul _
  rwa [hval] at h1

/-- Partial derivative of `(S^2)_{jl} = S_{jk} S_{kl}` with respect to `v_i`:
`∂(S^2)_{jl}/∂v_i = B_{ijk} S_{kl} + S_{jk} B_{ikl}` (Equation (38)). -/
theorem hasDerivAt_so3Hat_sq (v : Fin 3 → ℝ) (i j l : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ (so3Hat (v + t • Pi.single i 1) ^ 2) j l)
      (∑ k : Fin 3, (so3Basis i j k * so3Hat v k l + so3Hat v j k * so3Basis i k l)) 0 := by
  have hexpand :
      (fun t : ℝ ↦ (so3Hat (v + t • Pi.single i 1) ^ 2) j l) =
        fun t : ℝ ↦ ∑ k : Fin 3,
          so3Hat (v + t • Pi.single i 1) j k * so3Hat (v + t • Pi.single i 1) k l := by
    funext t
    rw [sq, Matrix.mul_apply]
  rw [hexpand]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have h1 := (hasDerivAt_so3Hat v i j k).fun_mul (hasDerivAt_so3Hat v i k l)
  simpa only [zero_smul, add_zero] using h1

/-- Derivative of `x ↦ sin x / x` at `θ ≠ 0`: `cos θ / θ - sin θ / θ^2`. -/
theorem hasDerivAt_sinc {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.sin x / x)
      (Real.cos θ / θ - Real.sin θ / θ ^ 2) θ := by
  have h := (Real.hasDerivAt_sin θ).fun_div (hasDerivAt_id θ) hθ
  dsimp only [id] at h
  have hval :
      (Real.cos θ * θ - Real.sin θ * 1) / θ ^ 2 =
        Real.cos θ / θ - Real.sin θ / θ ^ 2 := by
    rw [sub_div, mul_one, sq, mul_div_mul_right _ _ hθ, ← sq]
  rwa [hval] at h

/-- Derivative of `x ↦ (1 - cos x) / x^2` at `θ ≠ 0`:
`sin θ / θ^2 - 2 * ((1 - cos θ) / θ^3)`. -/
theorem hasDerivAt_one_sub_cos_div_sq {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2)
      (Real.sin θ / θ ^ 2 - 2 * ((1 - Real.cos θ) / θ ^ 3)) θ := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (Real.sin θ) θ := by
    simpa only [neg_neg] using (Real.hasDerivAt_cos θ).const_sub 1
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * θ) θ := by
    have h1 := (hasDerivAt_id θ).fun_pow 2
    dsimp only [id] at h1
    have hval : (2 : ℕ) * θ ^ (2 - 1) * 1 = 2 * θ := by ring
    rwa [hval] at h1
  have hdiv := hnum.fun_div hden (pow_ne_zero 2 hθ)
  have hval :
      (Real.sin θ * θ ^ 2 - (1 - Real.cos θ) * (2 * θ)) / (θ ^ 2) ^ 2 =
        Real.sin θ / θ ^ 2 - 2 * ((1 - Real.cos θ) / θ ^ 3) := by
    field_simp [hθ]
  rwa [hval] at hdiv

/-- The matrix `∂exp(S)/∂θ` from Equation (38):
`((cos θ / θ - sin θ / θ^2) • S) + ((sin θ / θ^2 - 2 * ((1 - cos θ) / θ^3)) • S^2)`. -/
@[expose] noncomputable def so3ExpDerivTheta (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θ := so3Theta v
  ((Real.cos θ / θ - Real.sin θ / θ ^ 2) • so3Hat v) +
    ((Real.sin θ / θ ^ 2 - 2 * ((1 - Real.cos θ) / θ ^ 3)) • so3Hat v ^ 2)

/-- Definitional unfolding of `so3ExpDerivTheta`. -/
theorem so3ExpDerivTheta_def (v : Fin 3 → ℝ) :
    so3ExpDerivTheta v =
      ((Real.cos (so3Theta v) / so3Theta v - Real.sin (so3Theta v) / so3Theta v ^ 2) •
        so3Hat v) +
      ((Real.sin (so3Theta v) / so3Theta v ^ 2 -
        2 * ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 3)) • so3Hat v ^ 2) :=
  rfl

/-- The complete 3D derivative tensor `∂Exp(v)_{jk}/∂v_i` from Equation (38):
`(∂exp(S)_{jk}/∂θ) (∂θ/∂v_i) + (sin θ / θ) B_{ijk} + ((1 - cos θ) / θ^2) (∂(S^2)_{jk}/∂v_i)`. -/
@[expose] noncomputable def so3ExpDerivTensor (v : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  let θ := so3Theta v
  so3ExpDerivTheta v j k * (v i / θ) +
    (Real.sin θ / θ) * so3Basis i j k +
    ((1 - Real.cos θ) / θ ^ 2) *
      ∑ l : Fin 3, (so3Basis i j l * so3Hat v l k + so3Hat v j l * so3Basis i l k)

/-- Definitional unfolding of `so3ExpDerivTensor`. -/
theorem so3ExpDerivTensor_def (v : Fin 3 → ℝ) (i j k : Fin 3) :
    so3ExpDerivTensor v i j k =
      so3ExpDerivTheta v j k * (v i / so3Theta v) +
        (Real.sin (so3Theta v) / so3Theta v) * so3Basis i j k +
        ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 2) *
          ∑ l : Fin 3, (so3Basis i j l * so3Hat v l k + so3Hat v j l * so3Basis i l k) :=
  rfl

/-- **Exact 3D derivative tensor of $\Exp(\vvec)$ on $\mathrm{SO}(3)$ (Equation (38)).**
For every nonzero vector `v ≠ 0` and indices `i j k : Fin 3`, the partial derivative of
`Exp(v)_{jk} = lieExp so3Basis v j k` with respect to `v_i` is `so3ExpDerivTensor v i j k`. -/
theorem hasDerivAt_lieExp_so3Basis {v : Fin 3 → ℝ} (hv : v ≠ 0) (i j k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ lieExp so3Basis (v + t • Pi.single i 1) j k)
      (so3ExpDerivTensor v i j k) 0 := by
  have hθ : so3Theta v ≠ 0 := ne_of_gt (so3Theta_pos_of_ne_zero hv)
  have heq :
      (fun t : ℝ ↦ lieExp so3Basis (v + t • Pi.single i 1) j k) =
        fun t : ℝ ↦
          (1 : Matrix (Fin 3) (Fin 3) ℝ) j k +
            ((Real.sin (so3Theta (v + t • Pi.single i 1)) /
                so3Theta (v + t • Pi.single i 1)) *
              so3Hat (v + t • Pi.single i 1) j k +
            ((1 - Real.cos (so3Theta (v + t • Pi.single i 1))) /
                so3Theta (v + t • Pi.single i 1) ^ 2) *
              (so3Hat (v + t • Pi.single i 1) ^ 2) j k) := by
    funext t
    rw [lieExp_so3Basis_eq_so3Rodrigues, so3Rodrigues_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc]
  rw [heq]
  have hθ_deriv := hasDerivAt_so3Theta hv i
  have hsinc :
      HasDerivAt
        (fun t : ℝ ↦
          Real.sin (so3Theta (v + t • Pi.single i 1)) / so3Theta (v + t • Pi.single i 1))
        ((Real.cos (so3Theta v) / so3Theta v - Real.sin (so3Theta v) / so3Theta v ^ 2) *
          (v i / so3Theta v)) 0 := by
    have hsinc0 : HasDerivAt (fun x : ℝ ↦ Real.sin x / x)
        (Real.cos (so3Theta v) / so3Theta v - Real.sin (so3Theta v) / so3Theta v ^ 2)
        (so3Theta (v + (0 : ℝ) • Pi.single i 1)) := by
      simpa only [zero_smul, add_zero] using hasDerivAt_sinc hθ
    exact hsinc0.comp 0 hθ_deriv
  have hcos_div :
      HasDerivAt
        (fun t : ℝ ↦
          (1 - Real.cos (so3Theta (v + t • Pi.single i 1))) /
            so3Theta (v + t • Pi.single i 1) ^ 2)
        ((Real.sin (so3Theta v) / so3Theta v ^ 2 -
          2 * ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 3)) *
          (v i / so3Theta v)) 0 := by
    have hcos0 : HasDerivAt (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2)
        (Real.sin (so3Theta v) / so3Theta v ^ 2 -
          2 * ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 3))
        (so3Theta (v + (0 : ℝ) • Pi.single i 1)) := by
      simpa only [zero_smul, add_zero] using hasDerivAt_one_sub_cos_div_sq hθ
    exact hcos0.comp 0 hθ_deriv
  have hterm1 := hsinc.fun_mul (hasDerivAt_so3Hat v i j k)
  have hterm2 := hcos_div.fun_mul (hasDerivAt_so3Hat_sq v i j k)
  have hsum := (hterm1.fun_add hterm2).const_add ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k)
  have hval :
      ((Real.cos (so3Theta v) / so3Theta v - Real.sin (so3Theta v) / so3Theta v ^ 2) *
          (v i / so3Theta v) * so3Hat (v + (0 : ℝ) • Pi.single i 1) j k +
        Real.sin (so3Theta (v + (0 : ℝ) • Pi.single i 1)) /
          so3Theta (v + (0 : ℝ) • Pi.single i 1) * so3Basis i j k) +
      ((Real.sin (so3Theta v) / so3Theta v ^ 2 -
          2 * ((1 - Real.cos (so3Theta v)) / so3Theta v ^ 3)) *
          (v i / so3Theta v) * (so3Hat (v + (0 : ℝ) • Pi.single i 1) ^ 2) j k +
        (1 - Real.cos (so3Theta (v + (0 : ℝ) • Pi.single i 1))) /
          so3Theta (v + (0 : ℝ) • Pi.single i 1) ^ 2 *
          ∑ l : Fin 3, (so3Basis i j l * so3Hat v l k + so3Hat v j l * so3Basis i l k)) =
      so3ExpDerivTensor v i j k := by
    simp only [zero_smul, add_zero, so3ExpDerivTensor_def, so3ExpDerivTheta_def,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [hval] at hsum

/-! ### 5. Canonical-Carrier Bridge to `PaperLib.Geometry.Euclidean.RodriguesRotation` -/

/-- `so3Hat v` coincides identically with `TauCeti.crossProductMatrix ℝ v`. -/
theorem so3Hat_eq_crossProductMatrix (v : Fin 3 → ℝ) :
    so3Hat v = TauCeti.crossProductMatrix ℝ v := by
  rw [so3Hat_eq_explicit, TauCeti.crossProductMatrix_apply]

/-- Multiplication by `so3Hat u` on the left acts as the 3D cross product `u ⨯₃ v`. -/
theorem so3Hat_mulVec_eq_cross (u v : Fin 3 → ℝ) : so3Hat u *ᵥ v = u ⨯₃ v := by
  rw [so3Hat_eq_crossProductMatrix, TauCeti.crossProductMatrix_mulVec]

/-- Every rotation vector `v` lies in the kernel of `so3Hat v`: `so3Hat v *ᵥ v = 0`. -/
@[simp]
theorem so3Hat_mulVec_self (v : Fin 3 → ℝ) : so3Hat v *ᵥ v = 0 := by
  rw [so3Hat_mulVec_eq_cross, cross_self]

/-- Every rotation vector `v` lies in the kernel of `so3Hat v ^ 2`: `(so3Hat v ^ 2) *ᵥ v = 0`. -/
@[simp]
theorem so3Hat_sq_mulVec_self (v : Fin 3 → ℝ) : so3Hat v ^ 2 *ᵥ v = 0 := by
  rw [pow_two, ← Matrix.mulVec_mulVec, so3Hat_mulVec_self, Matrix.mulVec_zero]

/-- Every rotation vector `v` is fixed by `lieExp so3Basis v`: `Exp(v) *ᵥ v = v`. -/
@[simp]
theorem lieExp_so3Basis_mulVec_self (v : Fin 3 → ℝ) : lieExp so3Basis v *ᵥ v = v := by
  rw [lieExp_so3Basis_eq_so3Rodrigues, so3Rodrigues_def, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    so3Hat_mulVec_self, so3Hat_sq_mulVec_self, smul_zero, smul_zero, add_zero, add_zero]

/-- For every vector `v : Fin 3 → ℝ`, `so3Rodrigues v` equals `Matrix.rodrigues (θ⁻¹ • v) θ`
with `θ = so3Theta v`. -/
theorem so3Rodrigues_eq_rodrigues (v : Fin 3 → ℝ) :
    so3Rodrigues v = Matrix.rodrigues ((so3Theta v)⁻¹ • v) (so3Theta v) := by
  set θ := so3Theta v
  rw [so3Rodrigues_def, Matrix.rodrigues_def, ← so3Hat_eq_crossProductMatrix, so3Hat_smul]
  have h1 : Real.sin θ • (θ⁻¹ • so3Hat v) = (Real.sin θ / θ) • so3Hat v := by
    rw [smul_smul, div_eq_mul_inv]
  have hsc : (1 - Real.cos θ) * θ⁻¹ * θ⁻¹ = (1 - Real.cos θ) / θ ^ 2 := by ring
  have h2 :
      (1 - Real.cos θ) • ((θ⁻¹ • so3Hat v) * (θ⁻¹ • so3Hat v)) =
        ((1 - Real.cos θ) / θ ^ 2) • so3Hat v ^ 2 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← sq, hsc]
  rw [h1, h2]

private lemma unit_smul_so3Theta {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((so3Theta v)⁻¹ • v) ⬝ᵥ ((so3Theta v)⁻¹ • v) = 1 := by
  set θ := so3Theta v
  have hθ_pos : 0 < θ := so3Theta_pos_of_ne_zero hv
  have hsum : ∑ i : Fin 3, v i ^ 2 = θ ^ 2 := (so3Theta_sq v).symm
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have hring :
      θ⁻¹ * v 0 * (θ⁻¹ * v 0) + θ⁻¹ * v 1 * (θ⁻¹ * v 1) + θ⁻¹ * v 2 * (θ⁻¹ * v 2) =
        (θ⁻¹) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
  rw [Fin.sum_univ_three] at hsum
  rw [hring, hsum]
  field_simp [hθ_pos.ne']

/-- **Canonical-carrier equivalence with `Matrix.angleVectorRot`.**
For every vector `v : Fin 3 → ℝ`, `lieExp so3Basis v` equals `Matrix.angleVectorRot v`. -/
theorem lieExp_so3Basis_eq_angleVectorRot (v : Fin 3 → ℝ) :
    lieExp so3Basis v = Matrix.angleVectorRot v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · set θ := so3Theta v
    set n : Fin 3 → ℝ := θ⁻¹ • v
    have hθ_pos : 0 < θ := so3Theta_pos_of_ne_zero hv
    have hn : n ⬝ᵥ n = 1 := unit_smul_so3Theta hv
    have hvn : θ • n = v := smul_inv_smul₀ hθ_pos.ne' v
    rw [lieExp_so3Basis_eq_so3Rodrigues, so3Rodrigues_eq_rodrigues v,
      ← Matrix.angleVectorRot_smul hn hθ_pos.le, hvn]

/-- For any unit axis `n` (`n ⬝ᵥ n = 1`) and angle `0 ≤ t`, `lieExp so3Basis (t • n)` equals
`Matrix.rodrigues n t`. -/
theorem lieExp_so3Basis_smul_eq_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    lieExp so3Basis (t • n) = Matrix.rodrigues n t := by
  rw [lieExp_so3Basis_eq_angleVectorRot, Matrix.angleVectorRot_smul hn ht]

/-- **Surjectivity of $\Exp : \overline{B}_\pi(0) \to \mathrm{SO}(3)$.**
Every special orthogonal matrix `R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` has a rotation
vector `v : Fin 3 → ℝ` with `so3Theta v ≤ π` and `lieExp so3Basis v = R`. -/
theorem exists_lieExp_so3Basis_eq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, so3Theta v ≤ Real.pi ∧
      lieExp so3Basis v = (R : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨v, hv_sq, hv_eq⟩ := Matrix.exists_angleVectorRot_eq R
  refine ⟨v, ?_, ?_⟩
  · have hdot : ∑ i : Fin 3, v i ^ 2 = v ⬝ᵥ v := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [so3Theta_def, hdot, ← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_le_sqrt hv_sq
  · rw [lieExp_so3Basis_eq_angleVectorRot, hv_eq]

/-- **Injectivity of $\Exp$ on the open ball $B_\pi(0) = \{v \mid \theta(v) < \pi\}$.** -/
theorem lieExp_so3Basis_injOn_openBall :
    Set.InjOn (lieExp so3Basis) {v : Fin 3 → ℝ | so3Theta v < Real.pi} := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hdot : ∀ v : Fin 3 → ℝ, so3Theta v < Real.pi → v ⬝ᵥ v < Real.pi ^ 2 := by
    intro v hv
    have hsum : v ⬝ᵥ v = so3Theta v ^ 2 := by
      rw [so3Theta_sq]
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hsum]
    nlinarith [so3Theta_nonneg v, Real.pi_pos]
  rw [lieExp_so3Basis_eq_angleVectorRot, lieExp_so3Basis_eq_angleVectorRot] at heq
  exact Matrix.angleVectorRot_injOn_openBall (hdot v₁ hv₁) (hdot v₂ hv₂) heq

/-! ### 6. Two-Branch $\mathrm{SO}(3)$ Logarithm `so3Log` and Local/Global Inversion -/

/-- Rotation angle extracted from the trace of a $3 \times 3$ matrix `V`:
`θ(V) = arccos((trace(V) - 1) / 2)`. -/
@[expose] noncomputable def so3LogAngle (V : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.arccos ((V.trace - 1) / 2)

/-- Definitional unfolding of `so3LogAngle`. -/
theorem so3LogAngle_def (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3LogAngle V = Real.arccos ((V.trace - 1) / 2) :=
  rfl

@[simp]
theorem so3LogAngle_one : so3LogAngle 1 = 0 := by
  have htr : ((1 : Matrix (Fin 3) (Fin 3) ℝ).trace - 1) / 2 = 1 := by
    simp [Matrix.trace, Matrix.diag]
    norm_num
  rw [so3LogAngle_def, htr, Real.arccos_one]

/-- For every vector `v : Fin 3 → ℝ` with `so3Theta v ≤ π`,
`so3LogAngle (lieExp so3Basis v) = so3Theta v`. -/
theorem so3LogAngle_lieExp {v : Fin 3 → ℝ} (hv : so3Theta v ≤ Real.pi) :
    so3LogAngle (lieExp so3Basis v) = so3Theta v := by
  rw [so3LogAngle_def, trace_lieExp_so3Basis]
  have harg : (1 + 2 * Real.cos (so3Theta v) - 1) / 2 = Real.cos (so3Theta v) := by ring
  rw [harg, Real.arccos_cos (so3Theta_nonneg v) hv]

/-- Off-diagonal contraction vector `w_i(V) = B_{ijk} V_{jk}` used in `so3Log`
(Equations (35)–(37)). -/
@[expose] noncomputable def so3OffDiagVec (V : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, so3Basis i j k * V j k

/-- Definitional unfolding of `so3OffDiagVec`. -/
theorem so3OffDiagVec_def (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3OffDiagVec V = fun i ↦ ∑ j : Fin 3, ∑ k : Fin 3, so3Basis i j k * V j k :=
  rfl

@[simp]
theorem so3OffDiagVec_apply (V : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    so3OffDiagVec V i = ∑ j : Fin 3, ∑ k : Fin 3, so3Basis i j k * V j k :=
  rfl

/-- `so3OffDiagVec (lieExp so3Basis v) i = 2 * (sin θ / θ) * v_i`. -/
theorem so3OffDiagVec_lieExp (v : Fin 3 → ℝ) (i : Fin 3) :
    so3OffDiagVec (lieExp so3Basis v) i = 2 * (Real.sin (so3Theta v) / so3Theta v) * v i :=
  sum_so3Basis_mul_lieExp v i

/-- Explicit two-branch $\mathrm{SO}(3)$ logarithm `Log(V)` (Appendix A.2, Equations (36)–(37)):
- When `trace(V) ≥ 3` (`θ = 0`, i.e., `V = I`), returns `0`.
- When `0 < trace(V) < 3` (off-diagonal branch, Equation (36)), returns
  `(θ / (2 * sin θ)) * B_{ijk} V_{jk}`.
- When `trace(V) ≤ 0` (near-`π` diagonal branch, Equation (37)), recovers magnitudes
  `θ * √(s_i(V))` from `so3DiagLogVec V` and signs from `B_{ijk} V_{jk}`. -/
@[expose] noncomputable def so3Log (V : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : ℝ :=
  let θ := so3LogAngle V
  if 3 ≤ V.trace then 0
  else if 0 < V.trace then (θ / (2 * Real.sin θ)) * so3OffDiagVec V i
  else (if 0 ≤ so3OffDiagVec V i then (1 : ℝ) else -1) * (θ * Real.sqrt (so3DiagLogVec V i))

/-- Definitional unfolding of `so3Log`. -/
theorem so3Log_def (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Log V = fun i ↦
      let θ := so3LogAngle V
      if 3 ≤ V.trace then 0
      else if 0 < V.trace then (θ / (2 * Real.sin θ)) * so3OffDiagVec V i
      else (if 0 ≤ so3OffDiagVec V i then (1 : ℝ) else -1) *
        (θ * Real.sqrt (so3DiagLogVec V i)) := rfl

/-- Componentwise unfolding of `so3Log`. -/
theorem so3Log_apply (V : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    so3Log V i =
      let θ := so3LogAngle V
      if 3 ≤ V.trace then 0
      else if 0 < V.trace then (θ / (2 * Real.sin θ)) * so3OffDiagVec V i
      else (if 0 ≤ so3OffDiagVec V i then (1 : ℝ) else -1) *
        (θ * Real.sqrt (so3DiagLogVec V i)) := rfl

@[simp]
theorem so3Log_one : so3Log 1 = 0 := by
  ext i
  have htr : (3 : ℝ) ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ).trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [so3Log_apply, ite_eq_left_iff.mpr (fun h ↦ absurd htr h)]
  rfl

/-- **Exact left-inverse property of `so3Log` on the open ball $\{v \mid \theta(v) < \pi\}$.**
Both branches of `so3Log` recover `v` identically from `lieExp so3Basis v` whenever
`so3Theta v < π`. -/
theorem so3Log_lieExp {v : Fin 3 → ℝ} (hv : so3Theta v < Real.pi) :
    so3Log (lieExp so3Basis v) = v := by
  ext i
  by_cases hv0 : v = 0
  · subst hv0; simp
  · set V := lieExp so3Basis v
    set θ := so3Theta v
    have hθ_pos : 0 < θ := so3Theta_pos_of_ne_zero hv0
    have hθ_eq : so3LogAngle V = θ := so3LogAngle_lieExp hv.le
    have hcos_lt : Real.cos θ < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hv.le hθ_pos
    have htr_lt : V.trace < 3 := by rw [trace_lieExp_so3Basis]; linarith
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hv
    rw [so3Log_apply, hθ_eq]
    dsimp only
    split_ifs with h1 h2 h3
    · linarith
    · rw [so3OffDiagVec_apply]; exact (so3_log_offDiag_formula hsin_pos.ne' i).symm
    · have hc : 0 < 2 * (Real.sin θ / θ) := by positivity
      have h3' : 0 ≤ 2 * (Real.sin θ / θ) * v i := by rwa [← so3OffDiagVec_lieExp v i]
      have hvi : 0 ≤ v i := nonneg_of_mul_nonneg_right h3' hc
      rw [so3Theta_mul_sqrt_so3DiagLogVec hcos_lt.ne i, one_mul, abs_of_nonneg hvi]
    · have hc : 0 < 2 * (Real.sin θ / θ) := by positivity
      have h3' : 2 * (Real.sin θ / θ) * v i < 0 := by
        rw [← so3OffDiagVec_lieExp v i]; exact not_le.mp h3
      have hvi : v i < 0 := neg_of_mul_neg_right h3' hc.le
      rw [so3Theta_mul_sqrt_so3DiagLogVec hcos_lt.ne i, abs_of_neg hvi, neg_one_mul, neg_neg]

/-- Continuity of the Euclidean rotation angle `so3Theta : (Fin 3 → ℝ) → ℝ`. -/
theorem continuous_so3Theta : Continuous so3Theta :=
  Real.continuous_sqrt.comp (by fun_prop)

/-- **Local left-inverse property in neighborhoods.**
For every `v : Fin 3 → ℝ` with `so3Theta v < π`, `so3Log (lieExp so3Basis u) = u` holds
eventually for `u` near `v`. -/
theorem so3Log_lieExp_eventually {v : Fin 3 → ℝ} (hv : so3Theta v < Real.pi) :
    ∀ᶠ u in nhds v, so3Log (lieExp so3Basis u) = u := by
  filter_upwards [(isOpen_Iio.preimage continuous_so3Theta).mem_nhds hv] with u hu
  exact so3Log_lieExp hu

private lemma exists_lieExp_openBall_of_trace_gt_neg_one
    {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < V.trace) :
    ∃ v : Fin 3 → ℝ, so3Theta v < Real.pi ∧ lieExp so3Basis v = V := by
  obtain ⟨v, hv_le, hv_eq⟩ := exists_lieExp_so3Basis_eq ⟨V, hV⟩
  change lieExp so3Basis v = V at hv_eq
  refine ⟨v, ?_, hv_eq⟩
  by_contra hnot
  have hpi : so3Theta v = Real.pi := le_antisymm hv_le (not_lt.mp hnot)
  have htr_eq : V.trace = -1 := by
    rw [← hv_eq, trace_lieExp_so3Basis, hpi, Real.cos_pi]; ring
  linarith

/-- **Right-inverse property of `so3Log` on $\mathrm{SO}(3) \setminus \{\mathrm{tr}(\V) = -1\}$.**
For every special orthogonal matrix `V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` with
`-1 < V.trace`, `lieExp so3Basis (so3Log V) = V`. -/
theorem lieExp_so3Log {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < V.trace) :
    lieExp so3Basis (so3Log V) = V := by
  obtain ⟨v, hv_lt, hv_eq⟩ := exists_lieExp_openBall_of_trace_gt_neg_one hV htr
  rw [← hv_eq, so3Log_lieExp hv_lt]

/-- For every `V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` with `-1 < V.trace`, `so3Log V` lies
in the open ball `{v | so3Theta v < π}`. -/
theorem so3Theta_so3Log_lt_pi {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < V.trace) :
    so3Theta (so3Log V) < Real.pi := by
  obtain ⟨v, hv_lt, hv_eq⟩ := exists_lieExp_openBall_of_trace_gt_neg_one hV htr
  rwa [← hv_eq, so3Log_lieExp hv_lt]

/-- Exact bijection equivalence `Exp(v) = V ↔ v = Log(V)` between `{v | so3Theta v < π}` and
`{V ∈ SO(3) | -1 < V.trace}`. -/
theorem lieExp_so3Basis_eq_iff_eq_so3Log
    {v : Fin 3 → ℝ} (hv : so3Theta v < Real.pi) {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < V.trace) :
    lieExp so3Basis v = V ↔ v = so3Log V :=
  ⟨by rintro rfl; exact (so3Log_lieExp hv).symm, by rintro rfl; exact lieExp_so3Log hV htr⟩

/-! ### 7. Total Derivative Matrix, Fréchet Derivative, Gram Invertibility, and Curve Chain Rule -/

/-- Total directional derivative matrices `∂Exp(v)/∂v_i` for `i : Fin 3`, extending
`so3ExpDerivTensor v` to `v = 0` via `(∂Exp(d)/∂d_i)|_{d=0} = so3Basis i`. -/
@[expose] noncomputable def so3ExpDerivMatrix (v : Fin 3 → ℝ) (i : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if v = 0 then so3Basis i else Matrix.of (so3ExpDerivTensor v i)

/-- Definitional unfolding of `so3ExpDerivMatrix`. -/
theorem so3ExpDerivMatrix_def (v : Fin 3 → ℝ) :
    so3ExpDerivMatrix v =
      fun i ↦ if v = 0 then so3Basis i else Matrix.of (so3ExpDerivTensor v i) := rfl

@[simp]
theorem so3ExpDerivMatrix_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    so3ExpDerivMatrix v i = if v = 0 then so3Basis i else Matrix.of (so3ExpDerivTensor v i) :=
  rfl

@[simp]
theorem so3ExpDerivMatrix_zero : so3ExpDerivMatrix 0 = so3Basis := by ext i j k; simp

theorem so3ExpDerivMatrix_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) (i : Fin 3) :
    so3ExpDerivMatrix v i = Matrix.of (so3ExpDerivTensor v i) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hv

/-- Entrywise partial derivative of `lieExp so3Basis` at any `v : Fin 3 → ℝ` (including `v = 0`),
given by `so3ExpDerivMatrix v i j k`. -/
theorem hasDerivAt_lieExp_so3Basis_total (v : Fin 3 → ℝ) (i j k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ lieExp so3Basis (v + t • Pi.single i 1) j k)
      (so3ExpDerivMatrix v i j k) 0 := by
  by_cases hv : v = 0
  · subst hv
    simpa only [zero_add, so3ExpDerivMatrix_zero] using hasDerivAt_lieExp_zero so3Basis i j k
  · simpa only [so3ExpDerivMatrix_of_ne_zero hv, Matrix.of_apply] using
      hasDerivAt_lieExp_so3Basis hv i j k

/-- **Global Fréchet derivative of `lieExp so3Basis`.**
For every `v : Fin 3 → ℝ` (including `v = 0`), `lieExp so3Basis` has Fréchet derivative
`(tensorSynthesizeLinear (so3ExpDerivMatrix v)).toContinuousLinearMap` at `v`. -/
theorem hasFDerivAt_lieExp_so3Basis (v : Fin 3 → ℝ) :
    HasFDerivAt (lieExp so3Basis)
      (tensorSynthesizeLinear (so3ExpDerivMatrix v)).toContinuousLinearMap v :=
  hasFDerivAt_of_differentiableAt_of_hasDerivAt_single
    (differentiable_lieExp so3Basis v) (hasDerivAt_lieExp_so3Basis_total v)

private lemma so3Hat_ne_zero_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : so3Hat v ≠ 0 := by
  intro h; apply hv; ext i
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  simp only [so3Hat_eq_explicit, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h01 h02 h12
  fin_cases i
  · exact neg_eq_zero.mp h12
  · exact h02
  · exact neg_eq_zero.mp h01

private lemma hasDerivAt_lieExp_so3Basis_line_entry (v w : Fin 3 → ℝ) (j k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ lieExp so3Basis (v + t • w) j k)
      (tensorSynthesize (so3ExpDerivMatrix v) w j k) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  let e : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ j k
      cont := continuous_id.matrix_elem j k }
  have hExp0 :
      HasFDerivAt (lieExp so3Basis)
        (tensorSynthesizeLinear (so3ExpDerivMatrix v)).toContinuousLinearMap
        (v + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_lieExp_so3Basis v
  exact (e.hasFDerivAt.comp (v + (0 : ℝ) • w) hExp0).comp_hasDerivAt (0 : ℝ) hline

private lemma lieExp_so3Basis_mulVec_eq_self_of_synth_eq_zero {v w : Fin 3 → ℝ}
    (hw : tensorSynthesize (so3ExpDerivMatrix v) w = 0) :
    lieExp so3Basis v *ᵥ w = w := by
  have hx : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  ext j
  have hprod :
      HasDerivAt (fun t : ℝ ↦ (lieExp so3Basis (v + t • w) *ᵥ (v + t • w)) j)
        (∑ k : Fin 3, ((0 : ℝ) * v k + lieExp so3Basis v j k * w k)) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hMj : HasDerivAt (fun t : ℝ ↦ lieExp so3Basis (v + t • w) j k) 0 0 := by
      simpa only [hw, Matrix.zero_apply] using hasDerivAt_lieExp_so3Basis_line_entry v w j k
    have hxk : HasDerivAt (fun t : ℝ ↦ (v + t • w) k) (w k) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hx
    simpa only [zero_smul, add_zero] using hMj.fun_mul hxk
  have hself :
      HasDerivAt (fun t : ℝ ↦ (lieExp so3Basis (v + t • w) *ᵥ (v + t • w)) j) (w j) 0 := by
    have heq :
        (fun t : ℝ ↦ (lieExp so3Basis (v + t • w) *ᵥ (v + t • w)) j) =
          fun t : ℝ ↦ (v + t • w) j := by
      funext t; rw [lieExp_so3Basis_mulVec_self]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hx
  simpa [Matrix.mulVec, dotProduct] using hprod.unique hself

private lemma radial_synth_eq_zero_imp {v : Fin 3 → ℝ} (hv : v ≠ 0) {c : ℝ}
    (hc : tensorSynthesize (so3ExpDerivMatrix v) (c • v) = 0) : c = 0 := by
  set S := so3Hat v
  have hexp :
      ∀ t : ℝ, lieExp so3Basis (v + t • (c • v)) =
        NormedSpace.exp S * NormedSpace.exp (t • (c • S)) := by
    intro t
    simp only [lieExp_def, lieHat_add, lieHat_smul, ← so3Hat_def]
    have hcomm : Commute S (t • (c • S)) := (Commute.refl S).smul_right (t * c) |> fun h ↦ by
      simpa [smul_smul] using h
    exact Matrix.exp_add_of_commute S (t • (c • S)) hcomm
  have hmul_zero : NormedSpace.exp S * (c • S) = 0 := by
    ext j k
    have h0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (c • S) 0
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
    let e : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      { toLinearMap := Matrix.entryLinearMap ℝ ℝ j k
        cont := continuous_id.matrix_elem j k }
    have hentry :
        HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp S * NormedSpace.exp (t • (c • S))) j k)
          ((NormedSpace.exp S * (c • S)) j k) 0 :=
      e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0.const_mul (NormedSpace.exp S))
    have hline :
        HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp S * NormedSpace.exp (t • (c • S))) j k) 0 0 := by
      have hfun :
          (fun t : ℝ ↦ lieExp so3Basis (v + t • (c • v)) j k) =
            fun t : ℝ ↦ (NormedSpace.exp S * NormedSpace.exp (t • (c • S))) j k := by
        funext t; rw [hexp t]
      have h' := hasDerivAt_lieExp_so3Basis_line_entry v (c • v) j k
      rwa [hfun, hc, Matrix.zero_apply] at h'
    exact hentry.unique hline
  have hsmul_zero : c • S = 0 := (Matrix.isUnit_exp S).mul_right_eq_zero.mp hmul_zero
  exact (smul_eq_zero.mp hsmul_zero).resolve_right (so3Hat_ne_zero_of_ne_zero hv)

/-- **Linear independence of the $\mathrm{SO}(3)$ directional derivative matrices.**
For every `v : Fin 3 → ℝ` with `v = 0 ∨ cos (so3Theta v) ≠ 1` (in particular for all
`so3Theta v < 2π`, and hence all `so3Theta v < π`), the 3 matrices `so3ExpDerivMatrix v i` are
linearly independent over `ℝ`. -/
theorem linearIndependent_so3ExpDerivMatrix {v : Fin 3 → ℝ}
    (hv : v = 0 ∨ Real.cos (so3Theta v) ≠ 1) :
    LinearIndependent ℝ (so3ExpDerivMatrix v) := by
  rcases hv with rfl | hcos
  · rw [so3ExpDerivMatrix_zero]; exact linearIndependent_so3Basis
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hcos
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hsynth : tensorSynthesize (so3ExpDerivMatrix v) w = 0 := by
      simpa only [tensorSynthesize_def] using hw
    have hfix : lieExp so3Basis v *ᵥ w = w :=
      lieExp_so3Basis_mulVec_eq_self_of_synth_eq_zero hsynth
    set θ := so3Theta v
    set n : Fin 3 → ℝ := θ⁻¹ • v
    have hn : n ⬝ᵥ n = 1 := unit_smul_so3Theta hv0
    have hrod : Matrix.rodrigues n θ *ᵥ w = w := by
      rwa [← so3Rodrigues_eq_rodrigues v, ← lieExp_so3Basis_eq_so3Rodrigues]
    obtain ⟨c, rfl⟩ := (Matrix.rodrigues_mulVec_eq_self_iff hn hcos w).mp hrod
    have hcv : c • n = (c * θ⁻¹) • v := by simp only [n, smul_smul]
    rw [hcv] at hsynth ⊢
    have hc0 : c * θ⁻¹ = 0 := radial_synth_eq_zero_imp hv0 hsynth
    rw [hc0, zero_smul]
    intro i; rfl

private lemma or_cos_ne_one_of_lt_pi {v : Fin 3 → ℝ} (hv : so3Theta v < Real.pi) :
    v = 0 ∨ Real.cos (so3Theta v) ≠ 1 := by
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  · refine Or.inr (ne_of_lt ?_)
    have hpos := so3Theta_pos_of_ne_zero hv0
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hv.le hpos

/-- Linear independence of `so3ExpDerivMatrix v` on the open ball `{v | so3Theta v < π}`. -/
theorem linearIndependent_so3ExpDerivMatrix_of_lt_pi {v : Fin 3 → ℝ}
    (hv : so3Theta v < Real.pi) : LinearIndependent ℝ (so3ExpDerivMatrix v) :=
  linearIndependent_so3ExpDerivMatrix (or_cos_ne_one_of_lt_pi hv)

/-- **Invertibility of the $\mathrm{SO}(3)$ forward-derivative Gram matrix.**
For every `v : Fin 3 → ℝ` with `v = 0 ∨ cos (so3Theta v) ≠ 1` (in particular for all
`so3Theta v < π`), `derivGramMatrix (so3ExpDerivMatrix v)` is invertible (`IsUnit`). -/
theorem isUnit_derivGramMatrix_so3ExpDerivMatrix {v : Fin 3 → ℝ}
    (hv : v = 0 ∨ Real.cos (so3Theta v) ≠ 1) :
    IsUnit (derivGramMatrix (so3ExpDerivMatrix v)) :=
  isUnit_basisGramMatrix_of_linearIndependent (linearIndependent_so3ExpDerivMatrix hv)

/-- Invertibility of `derivGramMatrix (so3ExpDerivMatrix v)` on the open ball
`{v | so3Theta v < π}`. -/
theorem isUnit_derivGramMatrix_so3ExpDerivMatrix_of_lt_pi {v : Fin 3 → ℝ}
    (hv : so3Theta v < Real.pi) : IsUnit (derivGramMatrix (so3ExpDerivMatrix v)) :=
  isUnit_derivGramMatrix_so3ExpDerivMatrix (or_cos_ne_one_of_lt_pi hv)

/-- Closed-form pseudo-inverse tensor `logDerivPseudoInverse so3Basis i k l = (1 / 2) * B_{ijk}`
at the identity `v = 0`. -/
theorem logDerivPseudoInverse_so3Basis (i k l : Fin 3) :
    logDerivPseudoInverse so3Basis i k l = (1 / 2 : ℝ) * so3Basis i k l := by
  rw [logDerivPseudoInverse_apply, derivGramMatrix_def, basisGramMatrix_so3Basis]
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    apply Matrix.inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [hinv]
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- **End-to-end analytic curve derivative theorem for $\mathrm{SO}(3)$ $\Log$.**
For any rotation vector `d : Fin 3 → ℝ` in the open ball `so3Theta d < π`, if a matrix curve
`F : ℝ → Matrix (Fin 3) (Fin 3) ℝ` agrees near `0` with `lieExp so3Basis ∘ γ` for a curve
`γ : ℝ → (Fin 3 → ℝ)` with `γ 0 = d` and `HasDerivAt γ γ' 0`, and `HasDerivAt F F' 0`, then each
coordinate `t ↦ so3Log (F t) i` has derivative at `0` given by the pseudo-inverse tensor
contraction `∑ k, ∑ l, logDerivPseudoInverse (so3ExpDerivMatrix d) i k l * F' k l`. -/
theorem hasDerivAt_so3Log_comp_curve
    {d : Fin 3 → ℝ} (hd : so3Theta d < Real.pi)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → (Fin 3 → ℝ)} {γ' : Fin 3 → ℝ}
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0)
    (hF : ∀ᶠ t in nhds (0 : ℝ), F t = lieExp so3Basis (γ t))
    (hF' : HasDerivAt F F' 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ so3Log (F t) i)
      (∑ k : Fin 3, ∑ l : Fin 3,
        logDerivPseudoInverse (so3ExpDerivMatrix d) i k l * F' k l) 0 :=
  hasDerivAt_log_comp_curve_of_hasDerivAt (hasFDerivAt_lieExp_so3Basis d)
    (isUnit_derivGramMatrix_so3ExpDerivMatrix_of_lt_pi hd) (so3Log_lieExp_eventually hd)
    hγ0 hγ hF hF' i

/-- Derivative-operator form of `hasDerivAt_so3Log_comp_curve` expressed directly in terms of
`deriv F 0`. -/
theorem hasDerivAt_so3Log_comp_curve_eq_deriv
    {d : Fin 3 → ℝ} (hd : so3Theta d < Real.pi)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {γ : ℝ → (Fin 3 → ℝ)} {γ' : Fin 3 → ℝ}
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0)
    (hF : ∀ᶠ t in nhds (0 : ℝ), F t = lieExp so3Basis (γ t)) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ so3Log (F t) i)
      (∑ k : Fin 3, ∑ l : Fin 3,
        logDerivPseudoInverse (so3ExpDerivMatrix d) i k l * deriv F 0 k l) 0 :=
  hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse (hasFDerivAt_lieExp_so3Basis d)
    (isUnit_derivGramMatrix_so3ExpDerivMatrix_of_lt_pi hd) (so3Log_lieExp_eventually hd)
    hγ0 hγ hF i

/-- At the identity `d = 0`, `hasDerivAt_so3Log_comp_curve` simplifies to the Lie algebra
projection `lieVee so3Basis F' i = (1 / 2) * ∑ k, ∑ l, B_{ikl} F'_{kl}`. -/
theorem hasDerivAt_so3Log_comp_curve_zero
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → (Fin 3 → ℝ)} {γ' : Fin 3 → ℝ}
    (hγ0 : γ 0 = 0) (hγ : HasDerivAt γ γ' 0)
    (hF : ∀ᶠ t in nhds (0 : ℝ), F t = lieExp so3Basis (γ t))
    (hF' : HasDerivAt F F' 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ so3Log (F t) i) (lieVee so3Basis F' i) 0 := by
  have hd : so3Theta (0 : Fin 3 → ℝ) < Real.pi := by rw [so3Theta_zero]; exact Real.pi_pos
  have h := hasDerivAt_so3Log_comp_curve hd hγ0 hγ hF hF' i
  rwa [so3ExpDerivMatrix_zero, sum_logDerivPseudoInverse_eq_lieVee] at h

end Papers.arxiv_2606_10289
