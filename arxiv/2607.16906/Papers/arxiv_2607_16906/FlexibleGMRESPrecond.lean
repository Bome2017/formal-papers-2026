module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfei Xiang, "Neural operator
   preconditioning from mixed dataset for the Helmholtz equations: Application to transcranial
   ultrasound", arXiv:2607.16906, https://arxiv.org/abs/2607.16906. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES

/-!
# Nonlinear Preconditioned Flexible GMRES and Relative Backward Error

Formalizes the mathematical core of the nonlinearly preconditioned Flexible GMRES (CNN-FGMRES)
algorithm from Yanfei Xiang, *Neural operator preconditioning from mixed dataset for the Helmholtz
equations: Application to transcranial ultrasound* (`arXiv:2607.16906`, `headct.tex`):

1. **Nonlinear preconditioned search-direction basis and mixed-precision operators**:
   `nonlinearPrecondBasis` forming `Z_m = [M_0(v_0), ..., M_{m-1}(v_{m-1})]` on
   `EuclideanSpace 𝕜 I`, bridging to `Matrix.varPrecondBasis` when `M j = (B j).toEuclideanLin`,
   together with parametric operator specialization (`paramPrecondOp`) and mixed-precision
   low/high-precision casting (`mixedPrecPrecondOp`), which fails linearity whenever rounding or
   activation nonlinearity breaks homogeneity.
2. **Constructive Modified Gram–Schmidt (MGS) nonlinear-preconditioned Arnoldi iteration**:
   step-by-step recursive orthonormalization (`nlArnoldiVec`, `nlArnoldiDir`, `nlArnoldiColCoeff`,
   `nlArnoldiRes`, `nlArnoldiSubdiag`, `nlArnoldiV`, `nlArnoldiZ`, `nlArnoldiH`), unconditional
   rectangular upper-Hessenberg structure and algebraic generalized Arnoldi identity
   `A * Z_m = V_{m+1} * H_m`, non-breakdown orthonormality and `Matrix.IsFlexibleArnoldi`
   realization, MGS/CGS coefficient coincidence, initial residual identity, and inner/cycle FGMRES
   optimality (`nlFgmresCycle`).
3. **Uniqueness of the FGMRES minimizer and iterate under full column rank of `Z_m`**:
   injectivity of `H.toEuclideanLin`, invertibility of `Hᴴ * H`, explicit normal-equation formula
   for `Matrix.fgmresCoeff`, and `ExistsUnique` minimization over both coefficients and search
   iterates `x_0 + Z_m y` when `A` is invertible and the columns of `Z_m` are linearly
   independent.
4. **Relative backward error and restarted cycle monotonicity**:
   `relBackwardError A b u = ‖A.linearResidual b u‖ / ‖b‖`, coincidence with
   `Matrix.normwiseBackwardError A b u 0 ‖b‖`, scale invariance, single-cycle and inner-step
   monotonicity, multi-cycle restarted monotonicity across `l` restarts of cycle length `m`
   (total budget `l * m`, e.g. `m = 512`, `l ∈ {1, 10}`), stopping-criterion persistence
   (`η_b ≤ tol`), and constructive `nlFgmresCycle` decay.
5. **Non-vacuity witness on `Fin 3`**:
   exhibits a non-identity invertible `3 × 3` real system, nonzero right-hand side, and genuinely
   nonlinear preconditioner (`M (2 • v) ≠ 2 • M v`) attaining `IsFlexibleArnoldi` at `m = 2`,
   full column rank of `Z_2`, unique FGMRES minimization, and relative backward error strictly below
   `10⁻¹²`.

## Main declarations

- `nonlinearPrecondBasis`, `nonlinearPrecondBasis_toEuclideanLin_eq_varPrecondBasis`,
  `paramPrecondOp`, `mixedPrecPrecondOp`, `not_isLinearMap_mixedPrecPrecondOp_of_exists`.
- `nlArnoldiVec`, `nlArnoldiDir`, `nlArnoldiColCoeff`, `nlArnoldiRes`, `nlArnoldiSubdiag`,
  `nlArnoldiV`, `nlArnoldiZ`, `nlArnoldiH`, `isRectUpperHessenberg_nlArnoldiH`,
  `mul_nlArnoldiZ_eq`, `orthonormal_nlArnoldiVec`, `isUnitaryCols_nlArnoldiV`,
  `isFlexibleArnoldi_nlArnoldi`, `eq_norm_smul_nlArnoldiV_single_zero`, `nlFgmresCycle`.
- `isFlexibleArnoldi_injective_toEuclideanLin_hessenberg`,
  `isFlexibleArnoldi_isUnit_conjTranspose_mul_self`,
  `isFlexibleArnoldi_existsUnique_norm_linearResidual_le`,
  `isFlexibleArnoldi_existsUnique_fgmresUpdate_minimizer`.
- `relBackwardError`, `relBackwardError_eq_zero_iff`, `relBackwardError_le_iff`,
  `relBackwardError_smul`, `relBackwardError_fgmresUpdate_le_initial`,
  `relBackwardError_fgmresUpdate_le_prefix`, `antitone_relBackwardError_of_fgmresUpdate_step`,
  `relBackwardError_restarted_cycle_bound`.
- `exists_nlArnoldi_flexible_unique_relBackwardError_lt_fin_three`.

## Source correspondence

- `headct.tex`:
  - Section 2.2, Eq. `\label{eq:generalizedArnoldi}` and Algorithm `\label{alg:nn-fgmres}`:
    `nonlinearPrecondBasis`, `nlArnoldiVec`, `nlArnoldiDir`, `nlArnoldiColCoeff`,
    `nlArnoldiSubdiag`, `nlArnoldiV`, `nlArnoldiZ`, `nlArnoldiH`, `isFlexibleArnoldi_nlArnoldi`,
    `nlFgmresCycle`.
  - Section 2.2 (uniqueness under full rank of `Z_k`):
    `isFlexibleArnoldi_injective_toEuclideanLin_hessenberg`,
    `isFlexibleArnoldi_isUnit_conjTranspose_mul_self`,
    `isFlexibleArnoldi_existsUnique_norm_linearResidual_le`,
    `isFlexibleArnoldi_existsUnique_fgmresUpdate_minimizer`.
  - Section 3, Eqs. `\label{eq:nns_pre}` and `\label{eq:nn_operator}`, mixed-precision
    preconditioning: `paramPrecondOp`, `mixedPrecPrecondOp`,
    `not_isLinearMap_mixedPrecPrecondOp_of_exists`.
  - Section 4, Eq. `\label{eq:BEb}` and restarted cycle budget `l * m`:
    `relBackwardError`, `relBackwardError_le_iff`, `antitone_relBackwardError_of_fgmresUpdate_step`,
    `relBackwardError_restarted_cycle_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16906

open scoped Matrix ComplexOrder InnerProductSpace

/-! ### 1. Nonlinear Preconditioned Search-Direction Basis and Mixed-Precision Operators -/

section NonlinearBasis

private lemma toEuclideanLin_single_eq_col {I J 𝕜 : Type*} [Fintype J] [DecidableEq J]
    [RCLike 𝕜] (V : Matrix I J 𝕜) (j : J) :
    V.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun i ↦ V i j) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

section BasisCore
variable {I 𝕜 : Type*} [RCLike 𝕜]

/-- The nonlinearly preconditioned search-direction matrix `Z ∈ M_{I × m}(𝕜)` whose `j`-th column
is `M j (V *ᵥ e_j)`, generalizing `Matrix.varPrecondBasis` to arbitrary nonlinear operators
`M j : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I`. -/
def nonlinearPrecondBasis {m : ℕ} (M : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    (V : Matrix I (Fin (m + 1)) 𝕜) : Matrix I (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ (M j (V.toEuclideanLin (EuclideanSpace.single j.castSucc 1))).ofLp i

/-- Definitional expansion of `nonlinearPrecondBasis`. -/
theorem nonlinearPrecondBasis_def {m : ℕ} (M : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    (V : Matrix I (Fin (m + 1)) 𝕜) :
    nonlinearPrecondBasis M V =
      Matrix.of fun i j ↦ (M j (V.toEuclideanLin (EuclideanSpace.single j.castSucc 1))).ofLp i :=
  by rfl

/-- Entrywise evaluation of `nonlinearPrecondBasis`. -/
@[simp, grind =]
theorem nonlinearPrecondBasis_apply {m : ℕ} (M : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    (V : Matrix I (Fin (m + 1)) 𝕜) (i : I) (j : Fin m) :
    nonlinearPrecondBasis M V i j =
      (M j (V.toEuclideanLin (EuclideanSpace.single j.castSucc 1))).ofLp i :=
  by rfl

/-- Applying the zero preconditioner at every step produces the zero search-direction matrix. -/
@[simp, grind =]
theorem nonlinearPrecondBasis_zero_left {m : ℕ} (V : Matrix I (Fin (m + 1)) 𝕜) :
    nonlinearPrecondBasis (fun (_ : Fin m) (_ : EuclideanSpace 𝕜 I) ↦ (0 : EuclideanSpace 𝕜 I)) V =
      0 := by
  ext i j
  simp

/-- Unpreconditioned identity choice `M j = id` recovers the leading `m` columns `V.firstCols`. -/
theorem nonlinearPrecondBasis_id {m : ℕ} (V : Matrix I (Fin (m + 1)) 𝕜) :
    nonlinearPrecondBasis (fun _ : Fin m ↦ id) V = V.firstCols := by
  ext i j
  rw [nonlinearPrecondBasis_apply, id_eq, toEuclideanLin_single_eq_col, Matrix.firstCols_apply]

/-- Prefix restriction of `nonlinearPrecondBasis` to the first `k ≤ m` columns agrees with forming
`nonlinearPrecondBasis` on the leading `k` preconditioners and `k + 1` basis columns. -/
theorem submatrix_nonlinearPrecondBasis {k m : ℕ} (hkm : k ≤ m)
    (M : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (V : Matrix I (Fin (m + 1)) 𝕜) :
    (nonlinearPrecondBasis M V).submatrix id (Fin.castLE hkm) =
      nonlinearPrecondBasis (fun j : Fin k ↦ M (Fin.castLE hkm j))
        (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm))) := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, nonlinearPrecondBasis_apply]
  have hcol :
      V.toEuclideanLin (EuclideanSpace.single (Fin.castLE hkm j).castSucc 1) =
        (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm))).toEuclideanLin
          (EuclideanSpace.single j.castSucc 1) := by
    rw [toEuclideanLin_single_eq_col, toEuclideanLin_single_eq_col]
    rfl
  rw [hcol]

end BasisCore

section VarPrecondBridge
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- When each step preconditioner `M j` is the Euclidean linear map `(B j).toEuclideanLin` of a
matrix `B j`, `nonlinearPrecondBasis` coincides with `Matrix.varPrecondBasis`. -/
theorem nonlinearPrecondBasis_toEuclideanLin_eq_varPrecondBasis {m : ℕ}
    (B : Fin m → Matrix I I 𝕜) (V : Matrix I (Fin (m + 1)) 𝕜) :
    nonlinearPrecondBasis (fun j v ↦ (B j).toEuclideanLin v) V = Matrix.varPrecondBasis B V := by
  ext i j
  rw [nonlinearPrecondBasis_apply, toEuclideanLin_single_eq_col, Matrix.varPrecondBasis_apply]
  rfl

/-- Pointwise equality form relating `nonlinearPrecondBasis` to `Matrix.varPrecondBasis` whenever
`∀ j v, M j v = (B j).toEuclideanLin v`. -/
theorem nonlinearPrecondBasis_eq_varPrecondBasis_of_forall {m : ℕ}
    {M : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {B : Fin m → Matrix I I 𝕜}
    (hM : ∀ (j : Fin m) (v : EuclideanSpace 𝕜 I), M j v = (B j).toEuclideanLin v)
    (V : Matrix I (Fin (m + 1)) 𝕜) :
    nonlinearPrecondBasis M V = Matrix.varPrecondBasis B V := by
  have hfun : M = fun j v ↦ (B j).toEuclideanLin v := funext₂ hM
  rw [hfun, nonlinearPrecondBasis_toEuclideanLin_eq_varPrecondBasis]

end VarPrecondBridge

section MixedPrecisionOps

/-- Parametric neural-operator preconditioner specialization `v ↦ N v params`, fixing physical
parameters such as the velocity and damping fields while acting on Krylov basis vectors. -/
def paramPrecondOp {I 𝕜 P : Type*} (N : EuclideanSpace 𝕜 I → P → EuclideanSpace 𝕜 I) (params : P) :
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I :=
  fun v ↦ N v params

/-- Definitional expansion of `paramPrecondOp`. -/
theorem paramPrecondOp_def {I 𝕜 P : Type*} (N : EuclideanSpace 𝕜 I → P → EuclideanSpace 𝕜 I)
    (params : P) : paramPrecondOp N params = fun v ↦ N v params := by rfl

/-- Evaluation of `paramPrecondOp`. -/
@[simp, grind =]
theorem paramPrecondOp_apply {I 𝕜 P : Type*} (N : EuclideanSpace 𝕜 I → P → EuclideanSpace 𝕜 I)
    (params : P) (v : EuclideanSpace 𝕜 I) : paramPrecondOp N params v = N v params := by rfl

/-- Mixed-precision preconditioner composition `v ↦ castUp (N_low (castDown v))` modeling
lower-precision inference embedded within higher-precision Krylov orthogonalization. -/
def mixedPrecPrecondOp {I 𝕜 V_low : Type*} (castDown : EuclideanSpace 𝕜 I → V_low)
    (N_low : V_low → V_low) (castUp : V_low → EuclideanSpace 𝕜 I) :
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I :=
  fun v ↦ castUp (N_low (castDown v))

/-- Definitional expansion of `mixedPrecPrecondOp`. -/
theorem mixedPrecPrecondOp_def {I 𝕜 V_low : Type*} (castDown : EuclideanSpace 𝕜 I → V_low)
    (N_low : V_low → V_low) (castUp : V_low → EuclideanSpace 𝕜 I) :
    mixedPrecPrecondOp castDown N_low castUp = fun v ↦ castUp (N_low (castDown v)) := by rfl

/-- Evaluation of `mixedPrecPrecondOp`. -/
@[simp, grind =]
theorem mixedPrecPrecondOp_apply {I 𝕜 V_low : Type*} (castDown : EuclideanSpace 𝕜 I → V_low)
    (N_low : V_low → V_low) (castUp : V_low → EuclideanSpace 𝕜 I) (v : EuclideanSpace 𝕜 I) :
    mixedPrecPrecondOp castDown N_low castUp v = castUp (N_low (castDown v)) := by rfl

/-- Whenever a mixed-precision preconditioner fails scalar homogeneity at some `(c, v)`, no
`𝕜`-linear map coincides with it, reflecting the nonlinearity induced by precision casting or
nonlinear activation functions. -/
theorem not_isLinearMap_mixedPrecPrecondOp_of_exists {I 𝕜 V_low : Type*} [RCLike 𝕜]
    (castDown : EuclideanSpace 𝕜 I → V_low) (N_low : V_low → V_low)
    (castUp : V_low → EuclideanSpace 𝕜 I)
    (hnonhom : ∃ (c : 𝕜) (v : EuclideanSpace 𝕜 I),
      mixedPrecPrecondOp castDown N_low castUp (c • v) ≠
        c • mixedPrecPrecondOp castDown N_low castUp v) :
    ¬ ∃ L : EuclideanSpace 𝕜 I →ₗ[𝕜] EuclideanSpace 𝕜 I,
      ∀ v : EuclideanSpace 𝕜 I, mixedPrecPrecondOp castDown N_low castUp v = L v := by
  rintro ⟨L, hL⟩
  rcases hnonhom with ⟨c, v, hne⟩
  apply hne
  rw [hL (c • v), hL v, map_smul]

end MixedPrecisionOps

end NonlinearBasis

/-! ### 2. Constructive MGS Nonlinear-Preconditioned Arnoldi Iteration -/

section NonlinearArnoldi
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Constructive Modified Gram–Schmidt nonlinear-preconditioned Arnoldi basis sequence `(v_r)`,
starting from `v_0 = ‖r₀‖⁻¹ • r₀` and updating `v_{r+1} = ‖res_r‖⁻¹ • res_r` where `res_r` is
the MGS residual of `A (M r v_r)` against `(v_0, ..., v_r)`. -/
noncomputable def nlArnoldiVec (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (‖r₀‖ : 𝕜)⁻¹ • r₀
  | r + 1 =>
    let res := InnerProductSpace.mgsFinalRes 𝕜
      (fun s : Fin (r + 1) ↦ nlArnoldiVec A M r₀ s)
      (A.toEuclideanLin (M r (nlArnoldiVec A M r₀ r)))
    (‖res‖ : 𝕜)⁻¹ • res
termination_by k => k
decreasing_by all_goals omega

/-- Preconditioned search direction `z_r = M r (v_r)` generated at step `r`. -/
noncomputable def nlArnoldiDir (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    EuclideanSpace 𝕜 I :=
  M r (nlArnoldiVec A M r₀ r)

/-- Definitional expansion of `nlArnoldiDir`. -/
theorem nlArnoldiDir_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    nlArnoldiDir A M r₀ r = M r (nlArnoldiVec A M r₀ r) := by rfl

/-- Modified Gram–Schmidt projection column `h_{·, r} : Fin (r + 1) → 𝕜` orthogonalizing
`A z_r` against `(v_0, ..., v_r)`. -/
noncomputable def nlArnoldiColCoeff (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    Fin (r + 1) → 𝕜 :=
  InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (r + 1) ↦ nlArnoldiVec A M r₀ s)
    (A.toEuclideanLin (nlArnoldiDir A M r₀ r))

/-- Definitional expansion of `nlArnoldiColCoeff`. -/
theorem nlArnoldiColCoeff_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    nlArnoldiColCoeff A M r₀ r =
      InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (r + 1) ↦ nlArnoldiVec A M r₀ s)
        (A.toEuclideanLin (nlArnoldiDir A M r₀ r)) := by rfl

/-- Coordinatewise evaluation of `nlArnoldiColCoeff`. -/
@[simp, grind =]
theorem nlArnoldiColCoeff_apply (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ)
    (s : Fin (r + 1)) :
    nlArnoldiColCoeff A M r₀ r s =
      InnerProductSpace.mgsCoeff 𝕜 (fun t : Fin (r + 1) ↦ nlArnoldiVec A M r₀ t)
        (A.toEuclideanLin (nlArnoldiDir A M r₀ r)) s := by rfl

/-- Unnormalized MGS residual `res_r` of `A z_r` orthogonalized against `(v_0, ..., v_r)`. -/
noncomputable def nlArnoldiRes (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    EuclideanSpace 𝕜 I :=
  InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (r + 1) ↦ nlArnoldiVec A M r₀ s)
    (A.toEuclideanLin (nlArnoldiDir A M r₀ r))

/-- Definitional expansion of `nlArnoldiRes`. -/
theorem nlArnoldiRes_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    nlArnoldiRes A M r₀ r =
      InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (r + 1) ↦ nlArnoldiVec A M r₀ s)
        (A.toEuclideanLin (nlArnoldiDir A M r₀ r)) := by rfl

/-- Subdiagonal norm `h_{r+1, r} = ‖res_r‖` at step `r` of nonlinear-preconditioned Arnoldi. -/
noncomputable def nlArnoldiSubdiag (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) : ℝ :=
  ‖nlArnoldiRes A M r₀ r‖

/-- Definitional expansion of `nlArnoldiSubdiag`. -/
theorem nlArnoldiSubdiag_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    nlArnoldiSubdiag A M r₀ r = ‖nlArnoldiRes A M r₀ r‖ := by rfl

/-- Every nonlinear-preconditioned Arnoldi subdiagonal entry is nonnegative. -/
theorem nlArnoldiSubdiag_nonneg (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    0 ≤ nlArnoldiSubdiag A M r₀ r := norm_nonneg _

/-- `nlArnoldiSubdiag A M r₀ r = 0` if and only if `nlArnoldiRes A M r₀ r = 0`. -/
theorem nlArnoldiSubdiag_eq_zero_iff {A : Matrix I I 𝕜}
    {M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {r : ℕ} :
    nlArnoldiSubdiag A M r₀ r = 0 ↔ nlArnoldiRes A M r₀ r = 0 := norm_eq_zero

/-- Initial basis vector `v_0 = ‖r₀‖⁻¹ • r₀`. -/
@[simp, grind =]
theorem nlArnoldiVec_zero (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) :
    nlArnoldiVec A M r₀ 0 = (‖r₀‖ : 𝕜)⁻¹ • r₀ := by
  rw [nlArnoldiVec]

/-- Stepwise basis vector recurrence `v_{r+1} = h_{r+1, r}⁻¹ • res_r`. -/
@[simp, grind =]
theorem nlArnoldiVec_succ (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    nlArnoldiVec A M r₀ (r + 1) = (nlArnoldiSubdiag A M r₀ r : 𝕜)⁻¹ • nlArnoldiRes A M r₀ r := by
  rw [nlArnoldiVec]
  rfl

/-- Matrix `V_{m+1} ∈ M_{I × (m+1)}(𝕜)` whose columns are `v_0, ..., v_m`. -/
noncomputable def nlArnoldiV (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    Matrix I (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i r ↦ (nlArnoldiVec A M r₀ r).ofLp i

/-- Definitional expansion of `nlArnoldiV`. -/
theorem nlArnoldiV_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    nlArnoldiV A M r₀ m =
      Matrix.of fun (i : I) (r : Fin (m + 1)) ↦ (nlArnoldiVec A M r₀ r).ofLp i := by rfl

/-- Entrywise evaluation of `nlArnoldiV`. -/
@[simp, grind =]
theorem nlArnoldiV_apply (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (i : I) (r : Fin (m + 1)) :
    nlArnoldiV A M r₀ m i r = (nlArnoldiVec A M r₀ r).ofLp i := by rfl

/-- Acting with `nlArnoldiV A M r₀ m` on standard basis vector `e_r` yields `nlArnoldiVec`. -/
@[simp, grind =]
theorem toEuclideanLin_nlArnoldiV_single (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (r : Fin (m + 1)) :
    (nlArnoldiV A M r₀ m).toEuclideanLin (EuclideanSpace.single r 1) = nlArnoldiVec A M r₀ r := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

/-- Matrix `Z_m ∈ M_{I × m}(𝕜)` whose columns are the nonlinearly preconditioned search
directions `z_0, ..., z_{m-1}`. -/
noncomputable def nlArnoldiZ (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    Matrix I (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ (nlArnoldiDir A M r₀ j).ofLp i

/-- Definitional expansion of `nlArnoldiZ`. -/
theorem nlArnoldiZ_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    nlArnoldiZ A M r₀ m =
      Matrix.of fun (i : I) (j : Fin m) ↦ (nlArnoldiDir A M r₀ j).ofLp i := by rfl

/-- Entrywise evaluation of `nlArnoldiZ`. -/
@[simp, grind =]
theorem nlArnoldiZ_apply (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (i : I) (j : Fin m) :
    nlArnoldiZ A M r₀ m i j = (nlArnoldiDir A M r₀ j).ofLp i := by rfl

/-- `nlArnoldiZ` is precisely `nonlinearPrecondBasis` applied to `nlArnoldiV`. -/
theorem nlArnoldiZ_eq_nonlinearPrecondBasis (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    nlArnoldiZ A M r₀ m =
      nonlinearPrecondBasis (fun j : Fin m ↦ M j) (nlArnoldiV A M r₀ m) := by
  ext i j
  rw [nlArnoldiZ_apply, nlArnoldiDir_def, nonlinearPrecondBasis_apply,
    toEuclideanLin_nlArnoldiV_single, Fin.val_castSucc]

/-- Acting with `nlArnoldiZ A M r₀ m` on `e_j` yields `nlArnoldiDir A M r₀ j`. -/
@[simp, grind =]
theorem toEuclideanLin_nlArnoldiZ_single (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (j : Fin m) :
    (nlArnoldiZ A M r₀ m).toEuclideanLin (EuclideanSpace.single j 1) = nlArnoldiDir A M r₀ j := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

/-- Rectangular `(m + 1) × m` upper-Hessenberg matrix `H_m` produced by `m` steps of
nonlinear-preconditioned MGS Arnoldi. -/
noncomputable def nlArnoldiH (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  Matrix.of fun s c ↦
    if h : (s : ℕ) ≤ (c : ℕ) then nlArnoldiColCoeff A M r₀ c ⟨s, Nat.lt_succ_of_le h⟩
    else if (s : ℕ) = (c : ℕ) + 1 then (nlArnoldiSubdiag A M r₀ c : 𝕜)
    else 0

/-- Definitional expansion of `nlArnoldiH`. -/
theorem nlArnoldiH_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    nlArnoldiH A M r₀ m = Matrix.of fun (s : Fin (m + 1)) (c : Fin m) ↦
      if h : (s : ℕ) ≤ (c : ℕ) then nlArnoldiColCoeff A M r₀ c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (nlArnoldiSubdiag A M r₀ c : 𝕜)
      else 0 := by rfl

/-- Entrywise evaluation of `nlArnoldiH`. -/
theorem nlArnoldiH_apply (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (s : Fin (m + 1)) (c : Fin m) :
    nlArnoldiH A M r₀ m s c =
      if h : (s : ℕ) ≤ (c : ℕ) then nlArnoldiColCoeff A M r₀ c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (nlArnoldiSubdiag A M r₀ c : 𝕜)
      else 0 := by rfl

/-- Upper-triangular entries `(s ≤ c)` of `nlArnoldiH` equal `nlArnoldiColCoeff`. -/
theorem nlArnoldiH_apply_of_le (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) {m : ℕ}
    {s : Fin (m + 1)} {c : Fin m} (h : (s : ℕ) ≤ (c : ℕ)) :
    nlArnoldiH A M r₀ m s c = nlArnoldiColCoeff A M r₀ c ⟨s, Nat.lt_succ_of_le h⟩ := by
  simp [nlArnoldiH_apply, h]

/-- Subdiagonal entries `(s = c + 1)` of `nlArnoldiH` equal `(nlArnoldiSubdiag : 𝕜)`. -/
theorem nlArnoldiH_apply_subdiag (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) {m : ℕ}
    {s : Fin (m + 1)} {c : Fin m} (h : (s : ℕ) = (c : ℕ) + 1) :
    nlArnoldiH A M r₀ m s c = (nlArnoldiSubdiag A M r₀ c : 𝕜) := by
  simp [nlArnoldiH_apply, h]

/-- Entries strictly below the first subdiagonal `(c + 1 < s)` of `nlArnoldiH` vanish. -/
theorem nlArnoldiH_apply_of_gt_succ (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) {m : ℕ}
    {s : Fin (m + 1)} {c : Fin m} (h : (c : ℕ) + 1 < (s : ℕ)) :
    nlArnoldiH A M r₀ m s c = 0 := by
  have hnot : ¬ (s : ℕ) ≤ (c : ℕ) := by omega
  have hne : (s : ℕ) ≠ (c : ℕ) + 1 := by omega
  simp [nlArnoldiH_apply, hnot, hne]

/-- Prefix restriction of `nlArnoldiV` to `k + 1 ≤ m + 1` columns. -/
theorem submatrix_nlArnoldiV (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) {k m : ℕ}
    (hkm : k ≤ m) :
    (nlArnoldiV A M r₀ m).submatrix id (Fin.castLE (Nat.succ_le_succ hkm)) =
      nlArnoldiV A M r₀ k := by
  ext i r
  simp [nlArnoldiV_apply]

/-- Prefix restriction of `nlArnoldiZ` to `k ≤ m` columns. -/
theorem submatrix_nlArnoldiZ (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) {k m : ℕ}
    (hkm : k ≤ m) :
    (nlArnoldiZ A M r₀ m).submatrix id (Fin.castLE hkm) = nlArnoldiZ A M r₀ k := by
  ext i j
  simp [nlArnoldiZ_apply]

/-- Prefix restriction of `nlArnoldiH` to its leading `(k + 1) × k` block for `k ≤ m`. -/
theorem submatrix_nlArnoldiH (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) {k m : ℕ}
    (hkm : k ≤ m) :
    (nlArnoldiH A M r₀ m).submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm) =
      nlArnoldiH A M r₀ k := by
  ext s c
  simp [nlArnoldiH_apply]

/-- Unconditional rectangular upper-Hessenberg property of `nlArnoldiH`. -/
theorem isRectUpperHessenberg_nlArnoldiH (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    (nlArnoldiH A M r₀ m).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]
  intro s c hsc
  exact nlArnoldiH_apply_of_gt_succ A M r₀ hsc

private lemma subdiag_smul_nlArnoldiVec_succ (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    (nlArnoldiSubdiag A M r₀ r : 𝕜) • nlArnoldiVec A M r₀ (r + 1) = nlArnoldiRes A M r₀ r := by
  rw [nlArnoldiVec_succ]
  rcases eq_or_ne (nlArnoldiRes A M r₀ r) 0 with h0 | hne
  · simp [h0, nlArnoldiSubdiag_def]
  · have hnorm : (nlArnoldiSubdiag A M r₀ r : 𝕜) ≠ 0 := by
      rw [nlArnoldiSubdiag_def, RCLike.ofReal_ne_zero, norm_ne_zero_iff]
      exact hne
    exact smul_inv_smul₀ hnorm _

/-- Unconditional vector-form generalized Arnoldi step identity:
`A z_r = ∑_{s=0}^r h_{s, r} v_s + h_{r+1, r} v_{r+1}`. -/
theorem toEuclideanLin_nlArnoldiDir_eq (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (r : ℕ) :
    A.toEuclideanLin (nlArnoldiDir A M r₀ r) =
      (∑ s : Fin (r + 1), nlArnoldiColCoeff A M r₀ r s • nlArnoldiVec A M r₀ s) +
        (nlArnoldiSubdiag A M r₀ r : 𝕜) • nlArnoldiVec A M r₀ (r + 1) := by
  rw [subdiag_smul_nlArnoldiVec_succ, nlArnoldiColCoeff_def, nlArnoldiRes_def,
    ← InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes]

/-- Unconditional matrix-form generalized Arnoldi relation:
`A * nlArnoldiZ A M r₀ m = nlArnoldiV A M r₀ m * nlArnoldiH A M r₀ m`. -/
theorem mul_nlArnoldiZ_eq (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    A * nlArnoldiZ A M r₀ m = nlArnoldiV A M r₀ m * nlArnoldiH A M r₀ m := by
  ext i c
  have hcol : (A * nlArnoldiZ A M r₀ m) i c =
      (A.toEuclideanLin (nlArnoldiDir A M r₀ c)).ofLp i := by
    simp [Matrix.mul_apply, Matrix.mulVec, _root_.dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, nlArnoldiZ_apply]
  have hsum_ofLp :
      (∑ s : Fin (c + 1), nlArnoldiColCoeff A M r₀ c s • nlArnoldiVec A M r₀ s).ofLp i =
        ∑ s : Fin (c + 1), nlArnoldiColCoeff A M r₀ c s * (nlArnoldiVec A M r₀ s).ofLp i := by
    change (WithLp.linearEquiv 2 𝕜 (I → 𝕜)
      (∑ s : Fin (c + 1), nlArnoldiColCoeff A M r₀ c s • nlArnoldiVec A M r₀ s)) i = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hcol, toEuclideanLin_nlArnoldiDir_eq]
  simp only [PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hcm : (c : ℕ) + 2 ≤ m + 1 := Nat.succ_le_succ c.isLt
  have hrhs_split :
      ∑ s : Fin (m + 1), nlArnoldiV A M r₀ m i s * nlArnoldiH A M r₀ m s c =
        ∑ s : Fin (c + 2),
          nlArnoldiV A M r₀ m i (Fin.castLE hcm s) *
            nlArnoldiH A M r₀ m (Fin.castLE hcm s) c := by
    symm
    refine Finset.sum_of_injOn (Fin.castLE hcm)
      (fun a _ b _ hab ↦ Fin.castLE_injective _ hab)
      (fun _ _ ↦ Finset.mem_univ _) (fun s _ hs ↦ ?_) (fun _ _ ↦ rfl)
    have hgt : (c : ℕ) + 1 < (s : ℕ) := by
      by_contra hnot
      exact hs ⟨⟨s.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [nlArnoldiH_apply_of_gt_succ A M r₀ hgt, mul_zero]
  conv_rhs => rw [hrhs_split, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsle : ((Fin.castLE hcm s.castSucc : Fin (m + 1)) : ℕ) ≤ (c : ℕ) :=
      Nat.lt_succ_iff.mp s.2
    have hfin : (⟨((Fin.castLE hcm s.castSucc : Fin (m + 1)) : ℕ),
        Nat.lt_succ_of_le hsle⟩ : Fin ((c : ℕ) + 1)) = s := Fin.ext rfl
    rw [nlArnoldiV_apply, nlArnoldiH_apply_of_le A M r₀ hsle, hfin, Fin.val_castLE,
      Fin.val_castSucc, mul_comm]
  · have hlast : ((Fin.castLE hcm (Fin.last (c + 1)) : Fin (m + 1)) : ℕ) = (c : ℕ) + 1 := rfl
    rw [nlArnoldiV_apply, nlArnoldiH_apply_subdiag A M r₀ hlast, hlast, mul_comm]

private lemma orthonormal_nlArnoldiVec_aux (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I)
    (hr₀ : r₀ ≠ 0) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → nlArnoldiSubdiag A M r₀ j ≠ 0) →
      Orthonormal 𝕜 (fun i : Fin (k + 1) ↦ nlArnoldiVec A M r₀ i)
  | 0, _ => by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · rw [Fin.eq_zero i]
      change ‖nlArnoldiVec A M r₀ 0‖ = 1
      rw [nlArnoldiVec_zero]
      exact norm_smul_inv_norm hr₀
    · exact absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl) hij
  | k + 1, hsub => by
    have hprev : Orthonormal 𝕜 (fun i : Fin (k + 1) ↦ nlArnoldiVec A M r₀ i) :=
      orthonormal_nlArnoldiVec_aux A M r₀ hr₀ k fun j hj ↦ hsub j (Nat.lt_succ_of_lt hj)
    have hsub_k : nlArnoldiSubdiag A M r₀ k ≠ 0 := hsub k (Nat.lt_succ_self k)
    have hres_ne : nlArnoldiRes A M r₀ k ≠ 0 :=
      mt nlArnoldiSubdiag_eq_zero_iff.mpr hsub_k
    have hlast_norm : ‖nlArnoldiVec A M r₀ (k + 1)‖ = 1 := by
      rw [nlArnoldiVec_succ, nlArnoldiSubdiag_def]
      exact norm_smul_inv_norm hres_ne
    have hlast_orth : ∀ s : Fin (k + 1),
        inner 𝕜 (nlArnoldiVec A M r₀ s) (nlArnoldiVec A M r₀ (k + 1)) = 0 := fun s ↦ by
      rw [nlArnoldiVec_succ, inner_smul_right, nlArnoldiRes_def,
        InnerProductSpace.inner_mgsFinalRes_eq_zero hprev _ s, mul_zero]
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · cases i using Fin.lastCases with
      | cast s => exact hprev.1 s
      | last => simpa using hlast_norm
    · cases i using Fin.lastCases with
      | cast s =>
        cases j using Fin.lastCases with
        | cast t =>
          exact hprev.2 fun hst ↦ hij (congrArg Fin.castSucc hst)
        | last =>
          simpa using hlast_orth s
      | last =>
        cases j using Fin.lastCases with
        | cast t =>
          rw [← inner_conj_symm]
          simpa using congrArg (starRingEnd 𝕜) (hlast_orth t)
        | last =>
          exact absurd rfl hij

/-- Under non-breakdown (`r₀ ≠ 0` and `∀ j : Fin m, nlArnoldiSubdiag A M r₀ j ≠ 0`), the
nonlinear-preconditioned Arnoldi basis vectors `(v_0, ..., v_m)` are orthonormal in
`EuclideanSpace 𝕜 I`. -/
theorem orthonormal_nlArnoldiVec {A : Matrix I I 𝕜}
    {M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : r₀ ≠ 0) (hsub : ∀ j : Fin m, nlArnoldiSubdiag A M r₀ j ≠ 0) :
    Orthonormal 𝕜 (fun i : Fin (m + 1) ↦ nlArnoldiVec A M r₀ i) :=
  orthonormal_nlArnoldiVec_aux A M r₀ hr₀ m fun j hj ↦ hsub ⟨j, hj⟩

/-- Under non-breakdown, `nlArnoldiV A M r₀ m` has unitary columns (`Vᴴ * V = 1`). -/
theorem isUnitaryCols_nlArnoldiV {A : Matrix I I 𝕜}
    {M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : r₀ ≠ 0) (hsub : ∀ j : Fin m, nlArnoldiSubdiag A M r₀ j ≠ 0) :
    (nlArnoldiV A M r₀ m).IsUnitaryCols := by
  have horth := orthonormal_iff_ite.mp (orthonormal_nlArnoldiVec hr₀ hsub)
  rw [Matrix.isUnitaryCols_iff]
  ext r s
  have hcol := inner_matrix_col_col (𝕜 := 𝕜) (nlArnoldiV A M r₀ m) (nlArnoldiV A M r₀ m) r s
  have htr : WithLp.toLp 2 ((nlArnoldiV A M r₀ m)ᵀ r) = nlArnoldiVec A M r₀ r := by
    ext i
    rfl
  have hts : WithLp.toLp 2 ((nlArnoldiV A M r₀ m)ᵀ s) = nlArnoldiVec A M r₀ s := by
    ext i
    rfl
  rw [htr, hts, horth r s] at hcol
  simpa [Matrix.one_apply] using hcol.symm

/-- **MGS/CGS coefficient coincidence**: under non-breakdown, the MGS coefficient
`nlArnoldiColCoeff A M r₀ j s` agrees with the direct inner product `⟨v_s, A z_j⟩` for every
`j : Fin m` and `s : Fin (j + 1)`. -/
theorem nlArnoldiColCoeff_eq_inner {A : Matrix I I 𝕜}
    {M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : r₀ ≠ 0) (hsub : ∀ j : Fin m, nlArnoldiSubdiag A M r₀ j ≠ 0)
    (j : Fin m) (s : Fin (j + 1)) :
    nlArnoldiColCoeff A M r₀ j s =
      inner 𝕜 (nlArnoldiVec A M r₀ s) (A.toEuclideanLin (nlArnoldiDir A M r₀ j)) := by
  have horth_j : Orthonormal 𝕜 (fun t : Fin (j + 1) ↦ nlArnoldiVec A M r₀ t) :=
    orthonormal_nlArnoldiVec hr₀ fun t ↦ hsub ⟨t.1, lt_trans t.2 j.2⟩
  rw [nlArnoldiColCoeff_def]
  exact InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth_j.2 _ s

/-- **Generalized Arnoldi realization**: under non-breakdown (`r₀ ≠ 0` and
`∀ j : Fin m, nlArnoldiSubdiag A M r₀ j ≠ 0`), the constructed triple `(Z_m, V_{m+1}, H_m)`
satisfies `A.IsFlexibleArnoldi Z_m V_{m+1} H_m` (`A Z_m = V_{m+1} H_m`, `V_{m+1}ᴴ V_{m+1} = 1`,
and `H_m` rectangular upper Hessenberg). -/
theorem isFlexibleArnoldi_nlArnoldi {A : Matrix I I 𝕜}
    {M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : r₀ ≠ 0) (hsub : ∀ j : Fin m, nlArnoldiSubdiag A M r₀ j ≠ 0) :
    A.IsFlexibleArnoldi (nlArnoldiZ A M r₀ m) (nlArnoldiV A M r₀ m) (nlArnoldiH A M r₀ m) :=
  Matrix.isFlexibleArnoldi_iff.mpr
    ⟨isUnitaryCols_nlArnoldiV hr₀ hsub,
      isRectUpperHessenberg_nlArnoldiH A M r₀ m,
      mul_nlArnoldiZ_eq A M r₀ m⟩

/-- **Initial residual identity**: whenever `r₀ ≠ 0`, `r₀ = ‖r₀‖ • (V_{m+1} e_0)`. -/
theorem eq_norm_smul_nlArnoldiV_single_zero (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {r₀ : EuclideanSpace 𝕜 I} (m : ℕ)
    (hr₀ : r₀ ≠ 0) :
    r₀ = (‖r₀‖ : 𝕜) • (nlArnoldiV A M r₀ m).toEuclideanLin (EuclideanSpace.single 0 1) := by
  have hnorm : (‖r₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₀)
  rw [toEuclideanLin_nlArnoldiV_single, Fin.val_zero, nlArnoldiVec_zero, smul_smul,
    mul_inv_cancel₀ hnorm, one_smul]

/-- Single-cycle nonlinear-preconditioned FGMRES update from initial guess `x₀`. -/
noncomputable def nlFgmresCycle (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    EuclideanSpace 𝕜 I :=
  let r₀ := A.linearResidual b x₀
  Matrix.fgmresUpdate x₀ (nlArnoldiZ A M r₀ m) (nlArnoldiH A M r₀ m) (‖r₀‖ : 𝕜)

/-- Definitional expansion of `nlFgmresCycle`. -/
theorem nlFgmresCycle_def (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    nlFgmresCycle A M b x₀ m =
      let r₀ := A.linearResidual b x₀
      Matrix.fgmresUpdate x₀ (nlArnoldiZ A M r₀ m) (nlArnoldiH A M r₀ m) (‖r₀‖ : 𝕜) := by rfl

/-- When the initial residual vanishes, `nlFgmresCycle` keeps `x₀` fixed. -/
@[simp, grind =]
theorem nlFgmresCycle_of_linearResidual_eq_zero {A : Matrix I I 𝕜}
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b x₀ : EuclideanSpace 𝕜 I} (m : ℕ)
    (hr₀ : A.linearResidual b x₀ = 0) :
    nlFgmresCycle A M b x₀ m = x₀ := by
  simp [nlFgmresCycle_def, hr₀]

/-- Bridge from `nlFgmresCycle` to the flexible residual identity for `r₀ = A.linearResidual b x₀`.
-/
theorem linearResidual_eq_norm_smul_nlArnoldiV (A : Matrix I I 𝕜)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    let r₀ := A.linearResidual b x₀
    b - A.toEuclideanLin x₀ =
      (‖r₀‖ : 𝕜) • (nlArnoldiV A M r₀ m).toEuclideanLin (EuclideanSpace.single 0 1) := by
  intro r₀
  by_cases hr₀ : r₀ = 0
  · rw [hr₀, norm_zero, RCLike.ofReal_zero, zero_smul]
    exact Matrix.linearResidual_def A b x₀ ▸ hr₀
  · rw [← Matrix.linearResidual_def A b x₀]
    exact eq_norm_smul_nlArnoldiV_single_zero A M m hr₀

/-- Under non-breakdown from `r₀ = A.linearResidual b x₀ ≠ 0`, `nlFgmresCycle A M b x₀ m` attains
the minimal residual norm over `x₀ + range (nlArnoldiZ A M r₀ m)`. -/
theorem isLeast_norm_linearResidual_nlFgmresCycle {A : Matrix I I 𝕜}
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : A.linearResidual b x₀ ≠ 0)
    (hsub : ∀ j : Fin m, nlArnoldiSubdiag A M (A.linearResidual b x₀) j ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let Z := nlArnoldiZ A M r₀ m
    IsLeast
      (Set.range fun y : EuclideanSpace 𝕜 (Fin m) ↦
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖)
      ‖A.linearResidual b (nlFgmresCycle A M b x₀ m)‖ :=
  (isFlexibleArnoldi_nlArnoldi hr₀ hsub).isLeast_norm_linearResidual_fgmresUpdate
    (linearResidual_eq_norm_smul_nlArnoldiV A M b x₀ m)

end NonlinearArnoldi

/-! ### 3. Uniqueness of the FGMRES Minimizer and Iterate Under Full Column Rank -/

section MinimizerUniqueness

/-- If the columns of `Z : Matrix I (Fin m) 𝕜` are linearly independent in `EuclideanSpace 𝕜 I`,
then `Z.toEuclideanLin` is injective. -/
theorem injective_toEuclideanLin_of_linearIndependent_single {I 𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜}
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1))) :
    Function.Injective Z.toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hy_decomp : y = ∑ j : Fin m, y.ofLp j • EuclideanSpace.single j 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  have hZy : ∑ j : Fin m, y.ofLp j • Z.toEuclideanLin (EuclideanSpace.single j 1) = 0 := by
    calc ∑ j : Fin m, y.ofLp j • Z.toEuclideanLin (EuclideanSpace.single j 1)
        = Z.toEuclideanLin (∑ j : Fin m, y.ofLp j • EuclideanSpace.single j 1) := by
          simp only [map_sum, map_smul]
      _ = Z.toEuclideanLin y := by rw [← hy_decomp]
      _ = 0 := hy
  have hcoord : ∀ j : Fin m, y.ofLp j = 0 := (Fintype.linearIndependent_iff.mp hZ) y.ofLp hZy
  apply WithLp.ofLp_injective 2
  ext j
  exact hcoord j

section RankUniqueness
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma injective_toEuclideanLin_of_isUnit {A : Matrix I I 𝕜} (hA : IsUnit A) :
    Function.Injective A.toEuclideanLin := fun x y hxy ↦ by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv (v : EuclideanSpace 𝕜 I) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have h' := congr_arg A⁻¹.toEuclideanLin hxy
  rwa [hinv x, hinv y] at h'

private lemma mulVec_injective_of_toEuclideanLin_injective {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : Function.Injective H.toEuclideanLin) :
    Function.Injective H.mulVec := by
  intro x₁ x₂ hx
  have hlin : H.toEuclideanLin (WithLp.toLp 2 x₁) = H.toEuclideanLin (WithLp.toLp 2 x₂) := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hx
  exact congrArg WithLp.ofLp (hH hlin)

/-- **Full column rank of the Hessenberg matrix**: if `A.IsFlexibleArnoldi Z V H`, `IsUnit A`, and
the columns of `Z` are linearly independent, then `H.toEuclideanLin` is injective. -/
theorem isFlexibleArnoldi_injective_toEuclideanLin_hessenberg {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1))) :
    Function.Injective H.toEuclideanLin := by
  have hZinj : Function.Injective Z.toEuclideanLin :=
    injective_toEuclideanLin_of_linearIndependent_single hZ
  have hAinj : Function.Injective A.toEuclideanLin := injective_toEuclideanLin_of_isUnit hA
  have hAZ_eq : A * Z = V * H := (Matrix.isFlexibleArnoldi_iff.mp h).2.2
  intro y₁ y₂ hy
  have hAZ (y : EuclideanSpace 𝕜 (Fin m)) :
      A.toEuclideanLin (Z.toEuclideanLin y) = V.toEuclideanLin (H.toEuclideanLin y) := by
    have hcomp : (A * Z).toEuclideanLin y = (V * H).toEuclideanLin y := by rw [hAZ_eq]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  apply hZinj
  apply hAinj
  rw [hAZ y₁, hAZ y₂, hy]

/-- **Invertibility of the FGMRES normal-equations matrix**: if `A.IsFlexibleArnoldi Z V H`,
`IsUnit A`, and the columns of `Z` are linearly independent, then `IsUnit (Hᴴ * H)`. -/
theorem isFlexibleArnoldi_isUnit_conjTranspose_mul_self {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1))) :
    IsUnit (Hᴴ * H) :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective H).mpr
    (mulVec_injective_of_toEuclideanLin_injective
      (isFlexibleArnoldi_injective_toEuclideanLin_hessenberg h hA hZ))

/-- When `Z` has linearly independent columns and `IsUnit A`, `fgmresCoeff H β` satisfies the
closed-form normal-equations formula `(Hᴴ * H)⁻¹ * Hᴴ * (β • e₀)`. -/
theorem isFlexibleArnoldi_fgmresCoeff_eq_inv_conjTranspose_mul_self {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1)))
    (β : 𝕜) :
    Matrix.fgmresCoeff H β =
      (Hᴴ * H)⁻¹.toEuclideanLin (Hᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)) := by
  have hHmul : Function.Injective H.mulVec :=
    mulVec_injective_of_toEuclideanLin_injective
      (isFlexibleArnoldi_injective_toEuclideanLin_hessenberg h hA hZ)
  rw [Matrix.fgmresCoeff_def, Matrix.pinv_eq_of_mulVec_injective hHmul]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Uniqueness characterization of the FGMRES coefficient minimizer**: if
`A.IsFlexibleArnoldi Z V H`, `IsUnit A`, `Z` has linearly independent columns, and
`b - A x₀ = β • V e₀`, then `y` minimizes `‖A.linearResidual b (x₀ + Z y)‖` if and only if
`y = fgmresCoeff H β`. -/
theorem isFlexibleArnoldi_forall_norm_linearResidual_le_iff_eq_fgmresCoeff {A : Matrix I I 𝕜}
    {m : ℕ} {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1)))
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    (∀ y' : EuclideanSpace 𝕜 (Fin m),
      ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ ≤
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖) ↔
      y = Matrix.fgmresCoeff H β := by
  have hunit : IsUnit (Hᴴ * H) := isFlexibleArnoldi_isUnit_conjTranspose_mul_self h hA hZ
  have hinj : Function.Injective (Hᴴ * H).toEuclideanLin :=
    injective_toEuclideanLin_of_isUnit hunit
  have hmin_coeff :
      ∀ y' : EuclideanSpace 𝕜 (Fin m),
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin (Matrix.fgmresCoeff H β))‖ ≤
          ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖ := by
    intro y'
    simpa only [← Matrix.fgmresUpdate_def] using h.norm_linearResidual_fgmresUpdate_le hres₀ y'
  have hnorm_eq :
      (Hᴴ * H).toEuclideanLin (Matrix.fgmresCoeff H β) =
        Hᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1) :=
    (h.forall_norm_linearResidual_le_iff_normal_eq hres₀ (Matrix.fgmresCoeff H β)).mp hmin_coeff
  rw [h.forall_norm_linearResidual_le_iff_normal_eq hres₀ y, ← hnorm_eq]
  exact ⟨fun heq ↦ hinj heq, fun heq ↦ congrArg (Hᴴ * H).toEuclideanLin heq⟩

/-- **Existence and uniqueness of the FGMRES coefficient minimizer**: under `A.IsFlexibleArnoldi`,
`IsUnit A`, and linear independence of the columns of `Z`, there exists a unique minimizer
`y : EuclideanSpace 𝕜 (Fin m)` of `‖A.linearResidual b (x₀ + Z y)‖` (namely `fgmresCoeff H β`). -/
theorem isFlexibleArnoldi_existsUnique_norm_linearResidual_le {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1)))
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ∃! y : EuclideanSpace 𝕜 (Fin m),
      ∀ y' : EuclideanSpace 𝕜 (Fin m),
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ ≤
          ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖ :=
  ⟨Matrix.fgmresCoeff H β,
    fun y' ↦ by
      simpa only [← Matrix.fgmresUpdate_def] using h.norm_linearResidual_fgmresUpdate_le hres₀ y',
    fun y hy ↦
      (isFlexibleArnoldi_forall_norm_linearResidual_le_iff_eq_fgmresCoeff h hA hZ hres₀ y).mp hy⟩

/-- **Uniqueness of the FGMRES iterate**: every minimizer `x = x₀ + Z y` in the affine search space
coincides with `Matrix.fgmresUpdate x₀ Z H β`. -/
theorem isFlexibleArnoldi_eq_fgmresUpdate_of_forall_norm_linearResidual_le {A : Matrix I I 𝕜}
    {m : ℕ} {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1)))
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {x : EuclideanSpace 𝕜 I} (hx_mem : ∃ y : EuclideanSpace 𝕜 (Fin m), x = x₀ + Z.toEuclideanLin y)
    (hx_min : ∀ y' : EuclideanSpace 𝕜 (Fin m),
      ‖A.linearResidual b x‖ ≤ ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖) :
    x = Matrix.fgmresUpdate x₀ Z H β := by
  rcases hx_mem with ⟨y, rfl⟩
  have hy : y = Matrix.fgmresCoeff H β :=
    (isFlexibleArnoldi_forall_norm_linearResidual_le_iff_eq_fgmresCoeff h hA hZ hres₀ y).mp hx_min
  rw [hy, Matrix.fgmresUpdate_def]

/-- **Existence and uniqueness of the FGMRES iterate**: under `A.IsFlexibleArnoldi`, `IsUnit A`,
and linear independence of the columns of `Z`, `Matrix.fgmresUpdate x₀ Z H β` is the unique vector
in `x₀ + range(Z)` minimizing the residual norm `‖A.linearResidual b x‖`. -/
theorem isFlexibleArnoldi_existsUnique_fgmresUpdate_minimizer {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H) (hA : IsUnit A)
    (hZ : LinearIndependent 𝕜 (fun j : Fin m ↦ Z.toEuclideanLin (EuclideanSpace.single j 1)))
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ∃! x : EuclideanSpace 𝕜 I,
      (∃ y : EuclideanSpace 𝕜 (Fin m), x = x₀ + Z.toEuclideanLin y) ∧
        ∀ y' : EuclideanSpace 𝕜 (Fin m),
          ‖A.linearResidual b x‖ ≤ ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖ :=
  ⟨Matrix.fgmresUpdate x₀ Z H β,
    ⟨⟨Matrix.fgmresCoeff H β, Matrix.fgmresUpdate_def x₀ Z H β⟩,
      h.norm_linearResidual_fgmresUpdate_le hres₀⟩,
    fun _ ⟨hx_mem, hx_min⟩ ↦
      isFlexibleArnoldi_eq_fgmresUpdate_of_forall_norm_linearResidual_le h hA hZ hres₀
        hx_mem hx_min⟩

/-- Specialization of FGMRES iterate uniqueness directly to `nlFgmresCycle` under non-breakdown,
`IsUnit A`, and linear independence of `nlArnoldiZ A M r₀ m`. -/
theorem nlFgmresCycle_existsUnique_minimizer {A : Matrix I I 𝕜} (hA : IsUnit A)
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b x₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : A.linearResidual b x₀ ≠ 0)
    (hsub : ∀ j : Fin m, nlArnoldiSubdiag A M (A.linearResidual b x₀) j ≠ 0)
    (hZ : LinearIndependent 𝕜 fun j : Fin m ↦
      (nlArnoldiZ A M (A.linearResidual b x₀) m).toEuclideanLin (EuclideanSpace.single j 1)) :
    let r₀ := A.linearResidual b x₀
    let Z := nlArnoldiZ A M r₀ m
    ∃! x : EuclideanSpace 𝕜 I,
      (∃ y : EuclideanSpace 𝕜 (Fin m), x = x₀ + Z.toEuclideanLin y) ∧
        ∀ y' : EuclideanSpace 𝕜 (Fin m),
          ‖A.linearResidual b x‖ ≤ ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖ :=
  isFlexibleArnoldi_existsUnique_fgmresUpdate_minimizer (isFlexibleArnoldi_nlArnoldi hr₀ hsub) hA hZ
    (linearResidual_eq_norm_smul_nlArnoldiV A M b x₀ m)

end RankUniqueness

end MinimizerUniqueness

/-! ### 4. Relative Backward Error and Restarted Cycle Monotonicity -/

section RelBackwardError
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The relative normwise backward error `η_b(u) = ‖A u - b‖ / ‖b‖ = ‖A.linearResidual b u‖ / ‖b‖`
with respect to the right-hand side `b`. Evaluates to `0` when `b = 0`. -/
noncomputable def relBackwardError (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) : ℝ :=
  ‖A.linearResidual b u‖ / ‖b‖

/-- Definitional expansion of `relBackwardError`. -/
theorem relBackwardError_def (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) :
    relBackwardError A b u = ‖A.linearResidual b u‖ / ‖b‖ := by rfl

/-- Equivalent `‖A u - b‖ / ‖b‖` representation of `relBackwardError`. -/
theorem relBackwardError_eq_norm_sub_div (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) :
    relBackwardError A b u = ‖A.toEuclideanLin u - b‖ / ‖b‖ := by
  rw [relBackwardError_def, Matrix.linearResidual_def, norm_sub_rev]

/-- Coincidence with the Rigal–Gaches normwise backward error `Matrix.normwiseBackwardError` at
weights `α = 0` and `β = ‖b‖`. -/
theorem relBackwardError_eq_normwiseBackwardError (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) :
    relBackwardError A b u = A.normwiseBackwardError b u 0 ‖b‖ := by
  by_cases hb : b = 0
  · subst hb
    simp [relBackwardError_def, Matrix.normwiseBackwardError_def]
  · have hpos : 0 < (0 : ℝ) * ‖u‖ + ‖b‖ := by
      simpa using norm_pos_iff.mpr hb
    rw [relBackwardError_def, Matrix.linearResidual_def, A.normwiseBackwardError_of_pos b u hpos,
      zero_mul, zero_add]

/-- The relative backward error is unconditionally nonnegative. -/
theorem relBackwardError_nonneg (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) :
    0 ≤ relBackwardError A b u :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact solutions have zero relative backward error. -/
@[simp, grind =]
theorem relBackwardError_self (A : Matrix I I 𝕜) (u : EuclideanSpace 𝕜 I) :
    relBackwardError A (A.toEuclideanLin u) u = 0 := by
  simp [relBackwardError_def]

/-- For nonzero `b`, the zero vector `u = 0` has relative backward error `1`. -/
theorem relBackwardError_zero_right (A : Matrix I I 𝕜) {b : EuclideanSpace 𝕜 I} (hb : b ≠ 0) :
    relBackwardError A b 0 = 1 := by
  rw [relBackwardError_def, Matrix.linearResidual_zero_right]
  exact div_self (norm_ne_zero_iff.mpr hb)

/-- For nonzero `b`, `relBackwardError A b u = 0` if and only if `A u = b`. -/
theorem relBackwardError_eq_zero_iff {A : Matrix I I 𝕜} {b u : EuclideanSpace 𝕜 I}
    (hb : b ≠ 0) :
    relBackwardError A b u = 0 ↔ A.toEuclideanLin u = b := by
  rw [relBackwardError_def, div_eq_zero_iff, norm_eq_zero, Matrix.linearResidual_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (norm_ne_zero_iff.mpr hb), Or.inl⟩

/-- Stopping criterion equivalence: for nonzero `b`, `relBackwardError A b u ≤ tol` if and only
if `‖A.linearResidual b u‖ ≤ tol * ‖b‖`. -/
theorem relBackwardError_le_iff {A : Matrix I I 𝕜} {b u : EuclideanSpace 𝕜 I} (hb : b ≠ 0)
    {tol : ℝ} :
    relBackwardError A b u ≤ tol ↔ ‖A.linearResidual b u‖ ≤ tol * ‖b‖ :=
  div_le_iff₀ (norm_pos_iff.mpr hb)

/-- Scale invariance of `relBackwardError` under simultaneous nonzero scalar scaling of `(b, u)`. -/
theorem relBackwardError_smul (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) {c : 𝕜}
    (hc : c ≠ 0) :
    relBackwardError A (c • b) (c • u) = relBackwardError A b u := by
  have hres : A.linearResidual (c • b) (c • u) = c • A.linearResidual b u := by
    rw [Matrix.linearResidual_def, Matrix.linearResidual_def, map_smul, smul_sub]
  rw [relBackwardError_def, relBackwardError_def, hres, norm_smul, norm_smul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)

/-- Scale invariance of `relBackwardError` under simultaneous nonzero scalar scaling of `(A, b)`. -/
theorem relBackwardError_smul_matrix (A : Matrix I I 𝕜) (b u : EuclideanSpace 𝕜 I) {c : 𝕜}
    (hc : c ≠ 0) :
    relBackwardError (c • A) (c • b) u = relBackwardError A b u := by
  have hres : (c • A).linearResidual (c • b) u = c • A.linearResidual b u := by
    rw [Matrix.linearResidual_def, Matrix.linearResidual_def]
    have hsm : (c • A).toEuclideanLin u = c • A.toEuclideanLin u := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, _root_.dotProduct,
        Finset.mul_sum]
    rw [hsm, smul_sub]
  rw [relBackwardError_def, relBackwardError_def, hres, norm_smul, norm_smul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)

/-- Optimality of `fgmresUpdate` for `relBackwardError`: `relBackwardError` at the FGMRES iterate
is bounded by `relBackwardError` at every candidate `x₀ + Z y`. -/
theorem relBackwardError_fgmresUpdate_le {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    relBackwardError A b (Matrix.fgmresUpdate x₀ Z H β) ≤
      relBackwardError A b (x₀ + Z.toEuclideanLin y) :=
  div_le_div_of_nonneg_right (h.norm_linearResidual_fgmresUpdate_le hres₀ y) (norm_nonneg b)

/-- Single-cycle non-increase of relative backward error:
`relBackwardError A b (fgmresUpdate x₀ Z H β) ≤ relBackwardError A b x₀`. -/
theorem relBackwardError_fgmresUpdate_le_initial {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    relBackwardError A b (Matrix.fgmresUpdate x₀ Z H β) ≤ relBackwardError A b x₀ :=
  div_le_div_of_nonneg_right (h.norm_linearResidual_fgmresUpdate_le_initial hres₀) (norm_nonneg b)

/-- Inner-iteration relative backward error monotonicity: for every `k ≤ m`, the `m`-step FGMRES
update achieves a relative backward error at most that of the `k`-step prefix update. -/
theorem relBackwardError_fgmresUpdate_le_prefix {A : Matrix I I 𝕜} {k m : ℕ} (hkm : k ≤ m)
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    relBackwardError A b (Matrix.fgmresUpdate x₀ Z H β) ≤
      relBackwardError A b
        (Matrix.fgmresUpdate x₀ (Z.submatrix id (Fin.castLE hkm))
          (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) β) :=
  div_le_div_of_nonneg_right
    (h.norm_linearResidual_fgmresUpdate_le_prefix hkm hres₀) (norm_nonneg b)

/-- **Multi-cycle restarted FGMRES relative backward error monotonicity**: any sequence of
restarted iterates generated by successive flexible Arnoldi decompositions has antitone relative
backward errors. -/
theorem antitone_relBackwardError_of_fgmresUpdate_step
    {A : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I}
    {m : ℕ → ℕ} {Z : ∀ q, Matrix I (Fin (m q)) 𝕜}
    {V : ∀ q, Matrix I (Fin (m q + 1)) 𝕜} {H : ∀ q, Matrix (Fin (m q + 1)) (Fin (m q)) 𝕜}
    {β : ℕ → 𝕜}
    (hflex : ∀ q, A.IsFlexibleArnoldi (Z q) (V q) (H q))
    (hres : ∀ q, b - A.toEuclideanLin (x q) =
      β q • (V q).toEuclideanLin (EuclideanSpace.single 0 1))
    (hstep : ∀ q, x (q + 1) = Matrix.fgmresUpdate (x q) (Z q) (H q) (β q)) :
    Antitone fun q ↦ relBackwardError A b (x q) := by
  intro q₁ q₂ hq
  exact div_le_div_of_nonneg_right
    (Matrix.antitone_norm_linearResidual_of_fgmresUpdate_step hflex hres hstep hq)
    (norm_nonneg b)

/-- **Restarted FGMRES(`m`) cycle and inner-step backward error theorem**: for a fixed cycle
length `m` and restart count `l` (total iteration budget `l * m`, e.g. `m = 512`, `l ∈ {1, 10}`),
defining the inner iterate at cycle `q` and step `r ≤ m` (cumulative step `q * m + r`) via prefix
projections of `(Z q, H q)`:
1. Within each cycle `q`, `relBackwardError` is antitone in the inner step `r ≤ m`;
2. Across restart cycles, `relBackwardError A b (x q)` is antitone, so the terminal iterate `x l`
   after `l * m` iterations satisfies `relBackwardError A b (x l) ≤ relBackwardError A b (x 0)`;
3. Once the stopping criterion `relBackwardError A b · ≤ tol` is reached at any step `(q, r)` with
   `r ≤ m`, every subsequent inner step `r' ∈ [r, m]` in cycle `q` and every subsequent cycle
   `q' ≥ q + 1` preserves `relBackwardError ≤ tol`. -/
theorem relBackwardError_restarted_cycle_bound
    {A : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I} (m l : ℕ)
    {x : ℕ → EuclideanSpace 𝕜 I}
    {Z : ℕ → Matrix I (Fin m) 𝕜} {V : ℕ → Matrix I (Fin (m + 1)) 𝕜}
    {H : ℕ → Matrix (Fin (m + 1)) (Fin m) 𝕜} {β : ℕ → 𝕜}
    (hflex : ∀ q, A.IsFlexibleArnoldi (Z q) (V q) (H q))
    (hres : ∀ q, b - A.toEuclideanLin (x q) =
      β q • (V q).toEuclideanLin (EuclideanSpace.single 0 1))
    (hstep : ∀ q, x (q + 1) = Matrix.fgmresUpdate (x q) (Z q) (H q) (β q)) :
    let innerIterate : ℕ → (r : ℕ) → r ≤ m → EuclideanSpace 𝕜 I := fun q _ hr ↦
      Matrix.fgmresUpdate (x q) ((Z q).submatrix id (Fin.castLE hr))
        ((H q).submatrix (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE hr)) (β q)
    (∀ q r₁ r₂ (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m), r₁ ≤ r₂ →
      relBackwardError A b (innerIterate q r₂ hr₂) ≤
        relBackwardError A b (innerIterate q r₁ hr₁)) ∧
    (Antitone fun q ↦ relBackwardError A b (x q)) ∧
    relBackwardError A b (x l) ≤ relBackwardError A b (x 0) ∧
    (∀ (tol : ℝ) (q r : ℕ) (hr : r ≤ m),
      relBackwardError A b (innerIterate q r hr) ≤ tol →
        (∀ r' (hr' : r' ≤ m), r ≤ r' → relBackwardError A b (innerIterate q r' hr') ≤ tol) ∧
        ∀ q', q < q' → relBackwardError A b (x q') ≤ tol) := by
  intro innerIterate
  have hinner : ∀ q r₁ r₂ (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m), r₁ ≤ r₂ →
      relBackwardError A b (innerIterate q r₂ hr₂) ≤
        relBackwardError A b (innerIterate q r₁ hr₁) := by
    intro q r₁ r₂ hr₁ hr₂ h12
    have hflex₂ : A.IsFlexibleArnoldi ((Z q).submatrix id (Fin.castLE hr₂))
        ((V q).submatrix id (Fin.castLE (Nat.succ_le_succ hr₂)))
        ((H q).submatrix (Fin.castLE (Nat.succ_le_succ hr₂)) (Fin.castLE hr₂)) :=
      (hflex q).prefix hr₂
    have hres₂ : b - A.toEuclideanLin (x q) =
        β q • ((V q).submatrix id (Fin.castLE (Nat.succ_le_succ hr₂))).toEuclideanLin
          (EuclideanSpace.single 0 1) := by
      have hv0 : ((V q).submatrix id (Fin.castLE (Nat.succ_le_succ hr₂))).toEuclideanLin
          (EuclideanSpace.single 0 1) = (V q).toEuclideanLin (EuclideanSpace.single 0 1) := by
        rw [toEuclideanLin_single_eq_col, toEuclideanLin_single_eq_col]
        rfl
      rw [hv0, hres q]
    have hle := relBackwardError_fgmresUpdate_le_prefix h12 hflex₂ hres₂
    have hZ_sub : ((Z q).submatrix id (Fin.castLE hr₂)).submatrix id (Fin.castLE h12) =
        (Z q).submatrix id (Fin.castLE hr₁) := by
      ext i j
      rfl
    have hH_sub : ((H q).submatrix (Fin.castLE (Nat.succ_le_succ hr₂)) (Fin.castLE hr₂)).submatrix
        (Fin.castLE (Nat.succ_le_succ h12)) (Fin.castLE h12) =
        (H q).submatrix (Fin.castLE (Nat.succ_le_succ hr₁)) (Fin.castLE hr₁) := by
      ext i j
      rfl
    simpa only [innerIterate, hZ_sub, hH_sub] using hle
  have hanti : Antitone fun q ↦ relBackwardError A b (x q) :=
    antitone_relBackwardError_of_fgmresUpdate_step hflex hres hstep
  have hterm : relBackwardError A b (x l) ≤ relBackwardError A b (x 0) := hanti (Nat.zero_le l)
  refine ⟨hinner, hanti, hterm, fun tol q r hr htol ↦ ?_⟩
  refine ⟨fun r' hr' hrr' ↦ (hinner q r r' hr hr' hrr').trans htol, fun q' hqq' ↦ ?_⟩
  have hq_succ : x (q + 1) = innerIterate q m le_rfl := by
    have hZ_id : (Z q).submatrix id (Fin.castLE le_rfl) = Z q := by ext i j; rfl
    have hH_id : (H q).submatrix (Fin.castLE (Nat.succ_le_succ le_rfl)) (Fin.castLE le_rfl) =
        H q := by ext i j; rfl
    rw [hstep q]
    simp only [innerIterate, hZ_id, hH_id]
  have hcycle_le : relBackwardError A b (x (q + 1)) ≤ tol := by
    rw [hq_succ]
    exact (hinner q r m hr le_rfl hr).trans htol
  exact (hanti hqq').trans hcycle_le

/-- Concrete `m = 512`, `l ∈ {1, 10}` budget specialization (`maxIts = l * 512`)
cycle-end decay for restarted FGMRES. -/
theorem relBackwardError_restarted_512_cycle_le {A : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I}
    {l : ℕ} (hl : l = 1 ∨ l = 10)
    {x : ℕ → EuclideanSpace 𝕜 I}
    {Z : ℕ → Matrix I (Fin 512) 𝕜} {V : ℕ → Matrix I (Fin 513) 𝕜}
    {H : ℕ → Matrix (Fin 513) (Fin 512) 𝕜} {β : ℕ → 𝕜}
    (hflex : ∀ q, A.IsFlexibleArnoldi (Z q) (V q) (H q))
    (hres : ∀ q, b - A.toEuclideanLin (x q) =
      β q • (V q).toEuclideanLin (EuclideanSpace.single 0 1))
    (hstep : ∀ q, x (q + 1) = Matrix.fgmresUpdate (x q) (Z q) (H q) (β q)) :
    (l * 512 = 512 ∨ l * 512 = 5120) ∧
      relBackwardError A b (x l) ≤ relBackwardError A b (x 0) := by
  refine ⟨hl.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), ?_⟩
  exact (relBackwardError_restarted_cycle_bound 512 l hflex hres hstep).2.2.1

/-- Single-cycle relative backward error non-increase for `nlFgmresCycle`. -/
theorem relBackwardError_nlFgmresCycle_le {A : Matrix I I 𝕜}
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) {m : ℕ}
    (hsub : A.linearResidual b x₀ ≠ 0 →
      ∀ j : Fin m, nlArnoldiSubdiag A M (A.linearResidual b x₀) j ≠ 0) :
    relBackwardError A b (nlFgmresCycle A M b x₀ m) ≤ relBackwardError A b x₀ := by
  by_cases hr₀ : A.linearResidual b x₀ = 0
  · rw [nlFgmresCycle_of_linearResidual_eq_zero M m hr₀]
  · exact relBackwardError_fgmresUpdate_le_initial
      (isFlexibleArnoldi_nlArnoldi hr₀ (hsub hr₀))
      (linearResidual_eq_norm_smul_nlArnoldiV A M b x₀ m)

/-- Multi-cycle restarted relative backward error monotonicity for iterates of `nlFgmresCycle`. -/
theorem antitone_relBackwardError_nlFgmresCycle {A : Matrix I I 𝕜}
    (M : ℕ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) {m : ℕ}
    (hsub : ∀ q : ℕ,
      let xq := (fun x ↦ nlFgmresCycle A M b x m)^[q] x₀
      A.linearResidual b xq ≠ 0 →
        ∀ j : Fin m, nlArnoldiSubdiag A M (A.linearResidual b xq) j ≠ 0) :
    Antitone fun q ↦ relBackwardError A b ((fun x ↦ nlFgmresCycle A M b x m)^[q] x₀) := by
  refine antitone_nat_of_succ_le fun q ↦ ?_
  rw [Function.iterate_succ_apply']
  exact relBackwardError_nlFgmresCycle_le M b _ (hsub q)

/-- Parametric mixed-precision specialization of single-cycle backward error decay: embedding a
parametric low-precision neural operator `N_low (·, params)` via `(castDown, castUp)` into
high-precision `nlFgmresCycle` yields non-increasing relative backward error. -/
theorem relBackwardError_nlFgmresCycle_mixedPrec_le {A : Matrix I I 𝕜} {V_low P : Type*}
    (castDown : EuclideanSpace 𝕜 I → V_low) (N_low : V_low → P → V_low)
    (castUp : V_low → EuclideanSpace 𝕜 I) (params : P) (b x₀ : EuclideanSpace 𝕜 I) {m : ℕ}
    (hsub : A.linearResidual b x₀ ≠ 0 → ∀ j : Fin m,
      nlArnoldiSubdiag A (fun _ ↦ mixedPrecPrecondOp castDown (fun v ↦ N_low v params) castUp)
        (A.linearResidual b x₀) j ≠ 0) :
    relBackwardError A b
      (nlFgmresCycle A (fun _ ↦ mixedPrecPrecondOp castDown (fun v ↦ N_low v params) castUp)
        b x₀ m) ≤
      relBackwardError A b x₀ :=
  relBackwardError_nlFgmresCycle_le _ b x₀ hsub

end RelBackwardError

/-! ### 5. Concrete `Fin 3` Non-Vacuity Witness with Genuinely Nonlinear Preconditioner -/

section FinThreeWitness

private lemma finThree_toEuclideanLin_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (M.toEuclideanLin v).ofLp i = ∑ j : Fin 3, M i j * v.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, _root_.dotProduct]

private lemma norm_finThree_single_mul {k : Fin 3} {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = c := by
  rw [norm_smul, Real.norm_of_nonneg hc, PiLp.norm_single, norm_one, mul_one]

/-- **Concrete `Fin 3` non-vacuity witness for nonlinear-preconditioned FGMRES**: exhibits a
non-identity invertible matrix `A : Matrix (Fin 3) (Fin 3) ℝ`, nonzero right-hand side `b`, and
genuinely nonlinear preconditioner `M` (`∃ v, M (2 • v) ≠ 2 • M v`) such that `m = 2` steps of
`nlArnoldi` proceed without breakdown, yield `IsFlexibleArnoldi` with full column rank `Z_2`,
admit a unique FGMRES minimizer and iterate, and strictly reduce `relBackwardError` from `1` to
strictly below `10⁻¹²`. -/
theorem exists_nlArnoldi_flexible_unique_relBackwardError_lt_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      A ≠ 1 ∧ IsUnit A ∧ b ≠ 0 ∧ (∃ v : EuclideanSpace ℝ (Fin 3), M (2 • v) ≠ 2 • M v) ∧
      (∀ j : Fin 2, nlArnoldiSubdiag A (fun _ ↦ M) b j ≠ 0) ∧
      A.IsFlexibleArnoldi (nlArnoldiZ A (fun _ ↦ M) b 2)
        (nlArnoldiV A (fun _ ↦ M) b 2) (nlArnoldiH A (fun _ ↦ M) b 2) ∧
      LinearIndependent ℝ (fun j : Fin 2 ↦
        (nlArnoldiZ A (fun _ ↦ M) b 2).toEuclideanLin (EuclideanSpace.single j 1)) ∧
      IsUnit ((nlArnoldiH A (fun _ ↦ M) b 2)ᴴ * nlArnoldiH A (fun _ ↦ M) b 2) ∧
      (∃! y : EuclideanSpace ℝ (Fin 2), ∀ y' : EuclideanSpace ℝ (Fin 2),
        ‖A.linearResidual b (0 + (nlArnoldiZ A (fun _ ↦ M) b 2).toEuclideanLin y)‖ ≤
          ‖A.linearResidual b (0 + (nlArnoldiZ A (fun _ ↦ M) b 2).toEuclideanLin y')‖) ∧
      relBackwardError A b
        (Matrix.fgmresUpdate 0 (nlArnoldiZ A (fun _ ↦ M) b 2)
          (nlArnoldiH A (fun _ ↦ M) b 2) (‖b‖ : ℝ)) < (10 : ℝ)⁻¹ ^ 12 ∧
      relBackwardError A b
        (Matrix.fgmresUpdate 0 (nlArnoldiZ A (fun _ ↦ M) b 2)
          (nlArnoldiH A (fun _ ↦ M) b 2) (‖b‖ : ℝ)) < relBackwardError A b 0 := by
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 13
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 1, 1]]
  let Ainv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![1, -1, 1]]
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v ↦
    Ainv.toEuclideanLin v + WithLp.toLp 2 ![0, (v.ofLp 2) ^ 2, ε * (v.ofLp 0) ^ 2]
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < (10 : ℝ)⁻¹ ^ 12 := by norm_num [ε]
  have hε_lt_one : ε < 1 := by norm_num [ε]
  have hAne1 : A ≠ 1 := fun h ↦ by
    have h10 := congr_fun (congr_fun h 1) 0
    simp [A] at h10
  have hAAinv : A * Ainv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hAinvA : Ainv * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hAunit : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
  have hbne : b ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [b, EuclideanSpace.single] at h0
  have hM_nonlin : M (2 • b) ≠ 2 • M b := fun h ↦ by
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    have h2_lhs : (M (2 • b)).ofLp 2 = 2 + 4 * ε := by
      simp [M, Ainv, b, finThree_toEuclideanLin_apply, EuclideanSpace.single]
      ring
    have h2_rhs : (2 • M b).ofLp 2 = 2 + 2 * ε := by
      simp [M, Ainv, b, finThree_toEuclideanLin_apply, EuclideanSpace.single]
    rw [h2_lhs, h2_rhs] at h2
    linarith
  have hbnorm : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hv0 : nlArnoldiVec A (fun _ ↦ M) b 0 = b := by
    rw [nlArnoldiVec_zero, hbnorm]
    simp
  have hz0 : nlArnoldiDir A (fun _ ↦ M) b 0 = WithLp.toLp 2 ![1, -1, 1 + ε] := by
    rw [nlArnoldiDir_def, hv0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [M, Ainv, b, finThree_toEuclideanLin_apply, EuclideanSpace.single]
  have hw0 : A.toEuclideanLin (nlArnoldiDir A (fun _ ↦ M) b 0) =
      b + ε • e2 := by
    rw [hz0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [A, b, e2, EuclideanSpace.single]
  have hres0 : nlArnoldiRes A (fun _ ↦ M) b 0 = ε • e2 := by
    have hcoeff0 : nlArnoldiColCoeff A (fun _ ↦ M) b 0 0 = 1 := by
      rw [nlArnoldiColCoeff_apply, InnerProductSpace.mgsCoeff_def, show (0 : Fin 1).castSucc = 0
        from rfl, InnerProductSpace.mgsRes_zero, Fin.val_zero, hv0, hw0, inner_add_right,
        inner_smul_right]
      have hbb : inner ℝ b b = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [b, EuclideanSpace.single]
      have hbe2 : inner ℝ b e2 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [b, e2, EuclideanSpace.single]
      rw [hbb, hbe2, mul_zero, add_zero]
    rw [nlArnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
    change A.toEuclideanLin (nlArnoldiDir A (fun _ ↦ M) b 0) -
      nlArnoldiColCoeff A (fun _ ↦ M) b 0 0 • nlArnoldiVec A (fun _ ↦ M) b 0 = ε • e2
    rw [hw0, hcoeff0, one_smul, hv0, add_sub_cancel_left]
  have hsub0 : nlArnoldiSubdiag A (fun _ ↦ M) b 0 = ε := by
    rw [nlArnoldiSubdiag_def, hres0]
    exact norm_finThree_single_mul hε_pos.le
  have hv1 : nlArnoldiVec A (fun _ ↦ M) b 1 = e2 := by
    rw [nlArnoldiVec_succ, hsub0, hres0, smul_smul, RCLike.ofReal_real_eq_id, id_eq,
      inv_mul_cancel₀ hε_pos.ne', one_smul]
  have hz1 : nlArnoldiDir A (fun _ ↦ M) b 1 = WithLp.toLp 2 ![0, 1, 1] := by
    rw [nlArnoldiDir_def, hv1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [M, Ainv, e2, finThree_toEuclideanLin_apply, EuclideanSpace.single]
  have hw1 : A.toEuclideanLin (nlArnoldiDir A (fun _ ↦ M) b 1) = e1 + (2 : ℝ) • e2 := by
    rw [hz1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [A, e1, e2, EuclideanSpace.single]
    norm_num
  have hres1 : nlArnoldiRes A (fun _ ↦ M) b 1 = e1 := by
    have hv01 : Orthonormal ℝ (fun s : Fin 2 ↦ nlArnoldiVec A (fun _ ↦ M) b s) :=
      orthonormal_nlArnoldiVec hbne fun j ↦ by
        fin_cases j
        dsimp only [Fin.isValue]
        rw [hsub0]
        exact hε_pos.ne'
    have hc0 : nlArnoldiColCoeff A (fun _ ↦ M) b 1 0 = 0 := by
      rw [nlArnoldiColCoeff_def,
        InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hv01.2 _ 0,
        Fin.val_zero, hv0, hw1, inner_add_right, inner_smul_right]
      have hbe1 : inner ℝ b e1 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [b, e1, EuclideanSpace.single]
      have hbe2 : inner ℝ b e2 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [b, e2, EuclideanSpace.single]
      rw [hbe1, hbe2, mul_zero, add_zero]
    have hc1 : nlArnoldiColCoeff A (fun _ ↦ M) b 1 1 = 2 := by
      rw [nlArnoldiColCoeff_def,
        InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hv01.2 _ 1,
        Fin.val_one, hv1, hw1, inner_add_right, inner_smul_right]
      have he21 : inner ℝ e2 e1 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [e1, e2, EuclideanSpace.single]
      have he22 : inner ℝ e2 e2 = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [e2, EuclideanSpace.single]
      rw [he21, he22, mul_one, zero_add]
    rw [nlArnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_two]
    change A.toEuclideanLin (nlArnoldiDir A (fun _ ↦ M) b 1) -
      (nlArnoldiColCoeff A (fun _ ↦ M) b 1 0 • nlArnoldiVec A (fun _ ↦ M) b 0 +
        nlArnoldiColCoeff A (fun _ ↦ M) b 1 1 • nlArnoldiVec A (fun _ ↦ M) b 1) = e1
    rw [hw1, hc0, hc1, zero_smul, zero_add, hv1, add_sub_cancel_right]
  have hsub1 : nlArnoldiSubdiag A (fun _ ↦ M) b 1 = 1 := by
    rw [nlArnoldiSubdiag_def, hres1]
    simp [e1, PiLp.norm_single]
  have hsub_all : ∀ j : Fin 2, nlArnoldiSubdiag A (fun _ ↦ M) b j ≠ 0 := fun j ↦ by
    fin_cases j
    · dsimp only [Fin.isValue]; rw [hsub0]; exact hε_pos.ne'
    · dsimp only [Fin.isValue]; rw [hsub1]; exact one_ne_zero
  have hflex : A.IsFlexibleArnoldi (nlArnoldiZ A (fun _ ↦ M) b 2)
      (nlArnoldiV A (fun _ ↦ M) b 2) (nlArnoldiH A (fun _ ↦ M) b 2) :=
    isFlexibleArnoldi_nlArnoldi hbne hsub_all
  have hZli : LinearIndependent ℝ (fun j : Fin 2 ↦
      (nlArnoldiZ A (fun _ ↦ M) b 2).toEuclideanLin (EuclideanSpace.single j 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc0 := congr_fun (congr_arg WithLp.ofLp hc) 0
    have hc1 := congr_fun (congr_arg WithLp.ofLp hc) 1
    simp only [Fin.sum_univ_two, toEuclideanLin_nlArnoldiZ_single, Fin.val_zero, Fin.val_one,
      hz0, hz1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero, Pi.zero_apply] at hc0 hc1
    have hc0_eq : c 0 = 0 := by linarith
    have hc1_eq : c 1 = 0 := by linarith
    fin_cases j
    · exact hc0_eq
    · exact hc1_eq
  have hunitH : IsUnit ((nlArnoldiH A (fun _ ↦ M) b 2)ᴴ * nlArnoldiH A (fun _ ↦ M) b 2) :=
    isFlexibleArnoldi_isUnit_conjTranspose_mul_self hflex hAunit hZli
  have hres₀ : b - A.toEuclideanLin 0 =
      (‖b‖ : ℝ) • (nlArnoldiV A (fun _ ↦ M) b 2).toEuclideanLin (EuclideanSpace.single 0 1) := by
    simpa using linearResidual_eq_norm_smul_nlArnoldiV A (fun _ ↦ M) b 0 2
  have huniq := isFlexibleArnoldi_existsUnique_norm_linearResidual_le hflex hAunit hZli hres₀
  have hbe_test :
      relBackwardError A b
        ((nlArnoldiZ A (fun _ ↦ M) b 2).toEuclideanLin (EuclideanSpace.single 0 1)) = ε := by
    rw [relBackwardError_def, hbnorm, div_one, Matrix.linearResidual_def,
      toEuclideanLin_nlArnoldiZ_single, Fin.val_zero, hw0, sub_add_cancel_left, norm_neg]
    exact norm_finThree_single_mul hε_pos.le
  have hbe_le :
      relBackwardError A b (Matrix.fgmresUpdate 0 (nlArnoldiZ A (fun _ ↦ M) b 2)
        (nlArnoldiH A (fun _ ↦ M) b 2) (‖b‖ : ℝ)) ≤ ε := by
    have hle := relBackwardError_fgmresUpdate_le hflex hres₀ (EuclideanSpace.single 0 1)
    rw [zero_add] at hle
    exact hle.trans_eq hbe_test
  have hbe_lt_tol :
      relBackwardError A b (Matrix.fgmresUpdate 0 (nlArnoldiZ A (fun _ ↦ M) b 2)
        (nlArnoldiH A (fun _ ↦ M) b 2) (‖b‖ : ℝ)) < (10 : ℝ)⁻¹ ^ 12 :=
    lt_of_le_of_lt hbe_le hε_lt
  have hbe_lt_init :
      relBackwardError A b (Matrix.fgmresUpdate 0 (nlArnoldiZ A (fun _ ↦ M) b 2)
        (nlArnoldiH A (fun _ ↦ M) b 2) (‖b‖ : ℝ)) < relBackwardError A b 0 := by
    rw [relBackwardError_zero_right A hbne]
    exact lt_of_le_of_lt hbe_le hε_lt_one
  exact ⟨A, b, M, hAne1, hAunit, hbne, ⟨b, hM_nonlin⟩, hsub_all, hflex, hZli, hunitH, huniq,
    hbe_lt_tol, hbe_lt_init⟩

end FinThreeWitness

end Papers.arxiv_2607_16906
