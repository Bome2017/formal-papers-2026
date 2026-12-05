module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Michael O'Neil,
   "Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree", arXiv:2608.11462,
   https://arxiv.org/abs/2608.11462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2608_11462.HadamardFmmReduction
public import Papers.arxiv_2608_11462.MaternAndVecchiaCholesky
public import Papers.arxiv_2608_11462.ScaleAndQRReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Projected Preconditioners, PCG Condition Number Bounds, and Matérn–TPS Asymptotics

Formalization of the preconditioning and condition-number analysis in Section 2.2 of Geoga and
O'Neil (2026), *Linear-cost Polyharmonic Spline Interpolation of Arbitrary Degree*
(`arXiv:2608.11462`):

1. **Projected preconditioners**: `exactProjectedPrecond`, `vecchiaCholeskyPrecond`,
   `vecchiaProjectedPrecond`, prefix recovery, and positive definiteness.
2. **Symmetrically preconditioned operator**: `symmPrecondOp`, `pcgCondNumber`, symmetry, scalar
   invariance, and submultiplicativity (`pcgCondNumber_mul_le`).
3. **Projected PCG condition-number chain**: Rayleigh compression, Cholesky conditioning
   identity, and `pcgCondNumber_projected_le` / `pcgCondNumber_projected_maternOne_le`.
4. **Matérn-1 vs. TPS error and scaling**: `maternOneRemMatrix`, polynomial mismatch
   annihilation, spectral norm and Bauer–Fike perturbation bounds, and joint domain–lengthscale
   invariance (`pcgCondNumber_maternOne_smul_nodes`).
5. **Non-vacuity witness**: `exists_projected_pcgCondNumber_witness`.

## Main declarations

* `exactProjectedPrecond`, `vecchiaCholeskyPrecond`, `vecchiaProjectedPrecond`, `posDef_*`.
* `symmPrecondOp`, `pcgCondNumber`, `pcgCondNumber_comm`, `pcgCondNumber_smul_*`,
  `pcgCondNumber_mul_le`.
* `pcgCondNumber_inv_projected_le`, `pcgCondNumber_cholesky_sq`, `pcgCondNumber_projected_le`,
  `pcgCondNumber_projected_maternOne_le`.
* `maternOneProfile_sub_tps_eq`, `maternOneRemMatrix`, `maternOneMatrix_sub_tps_eq`,
  `projected_maternOneMatrix_sub_eq`, `l2_opNorm_maternOneRemMatrix_le`,
  `l2_opNorm_projected_maternOne_sub_le`, `exists_eigenvalue_projected_maternOne_sub_le`,
  `pcgCondNumber_projected_smul_nodes`, `pcgCondNumber_maternOne_smul_nodes`.
* `exists_projected_pcgCondNumber_witness`.

## Source correspondence

* Section 2.2: `\eqref{eq:matern_pre}`,
  $P_{\mathrm{exact}} = Q_\perp^\top \Sigma^{-1} Q_\perp$,
  $P_{\mathrm{Vecchia}} = Q_\perp^\top \tilde{T} \tilde{T}^\top Q_\perp$, and
  $\kappa(M_\perp P_{\mathrm{Vecchia}}) \le \kappa(M_\perp P_{\mathrm{exact}})
  \kappa(P_{\mathrm{exact}}^{-1} P_{\mathrm{Vecchia}}) \le \kappa(M_\perp P_{\mathrm{exact}})
  \kappa(T^{-1} \tilde{T})^2$.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2608_11462

/-! ### 1. Projected Matérn and Vecchia Preconditioners -/

section ProjectedPreconditioners

/-- Exact null-space projected preconditioner
$P_{\mathrm{exact}} = Q_\perp^\top \Sigma^{-1} Q_\perp$. -/
noncomputable def exactProjectedPrecond {n K : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (Q_perp : Matrix (Fin n) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Q_perpᵀ * Sigma⁻¹ * Q_perp

/-- Definitional formula for `exactProjectedPrecond`. -/
theorem exactProjectedPrecond_def {n K : ℕ}
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    exactProjectedPrecond Sigma Q_perp = Q_perpᵀ * Sigma⁻¹ * Q_perp := rfl

/-- Entry formula for `exactProjectedPrecond`. -/
@[simp, grind =]
theorem exactProjectedPrecond_apply {n K : ℕ}
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (Q_perp : Matrix (Fin n) (Fin K) ℝ) (i j : Fin K) :
    exactProjectedPrecond Sigma Q_perp i j = (Q_perpᵀ * Sigma⁻¹ * Q_perp) i j := rfl

/-- Cholesky-factored null-space projected preconditioner
$P_{\tilde{T}} = Q_\perp^\top (\tilde{T} \tilde{T}^\top) Q_\perp$. -/
def vecchiaCholeskyPrecond {n K : ℕ} (T_tilde : Matrix (Fin n) (Fin n) ℝ)
    (Q_perp : Matrix (Fin n) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Q_perpᵀ * (T_tilde * T_tildeᵀ) * Q_perp

/-- Definitional formula for `vecchiaCholeskyPrecond`. -/
theorem vecchiaCholeskyPrecond_def {n K : ℕ}
    (T_tilde : Matrix (Fin n) (Fin n) ℝ) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    vecchiaCholeskyPrecond T_tilde Q_perp = Q_perpᵀ * (T_tilde * T_tildeᵀ) * Q_perp := rfl

/-- Entry formula for `vecchiaCholeskyPrecond`. -/
@[simp, grind =]
theorem vecchiaCholeskyPrecond_apply {n K : ℕ}
    (T_tilde : Matrix (Fin n) (Fin n) ℝ) (Q_perp : Matrix (Fin n) (Fin K) ℝ) (i j : Fin K) :
    vecchiaCholeskyPrecond T_tilde Q_perp i j = (Q_perpᵀ * (T_tilde * T_tildeᵀ) * Q_perp) i j := rfl

/-- Gram factorization $Q_\perp^\top (\tilde{T} \tilde{T}^\top) Q_\perp =
(\tilde{T}^\top Q_\perp)^\top (\tilde{T}^\top Q_\perp)$. -/
theorem vecchiaCholeskyPrecond_eq_gram {n K : ℕ}
    (T_tilde : Matrix (Fin n) (Fin n) ℝ) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    vecchiaCholeskyPrecond T_tilde Q_perp = (T_tildeᵀ * Q_perp)ᵀ * (T_tildeᵀ * Q_perp) := by
  rw [vecchiaCholeskyPrecond_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Vecchia null-space projected preconditioner
$P_{\mathrm{Vecchia}} = Q_\perp^\top (\tilde{U} \tilde{U}^\top) Q_\perp$. -/
noncomputable def vecchiaProjectedPrecond {n K : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := vecchiaCholeskyPrecond (vecchiaInvCholesky Sigma σ) Q_perp

/-- Definitional formula for `vecchiaProjectedPrecond`. -/
theorem vecchiaProjectedPrecond_def {n K : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    vecchiaProjectedPrecond Sigma σ Q_perp =
      vecchiaCholeskyPrecond (vecchiaInvCholesky Sigma σ) Q_perp := rfl

/-- Explicit block-product expansion of `vecchiaProjectedPrecond`. -/
theorem vecchiaProjectedPrecond_eq {n K : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Finset (Fin n)) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    vecchiaProjectedPrecond Sigma σ Q_perp =
      Q_perpᵀ * (vecchiaInvCholesky Sigma σ * (vecchiaInvCholesky Sigma σ)ᵀ) * Q_perp := rfl

/-- Under `prefixIndices`, `vecchiaProjectedPrecond` recovers `exactProjectedPrecond`. -/
theorem vecchiaProjectedPrecond_prefixIndices_eq {n K : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (Q_perp : Matrix (Fin n) (Fin K) ℝ) :
    vecchiaProjectedPrecond Sigma prefixIndices Q_perp = exactProjectedPrecond Sigma Q_perp := by
  rw [vecchiaProjectedPrecond_eq, exactProjectedPrecond_def,
    vecchiaInvCholesky_prefixIndices_eq, ← inv_eq_exactInvCholesky_mul_transpose hSigma]

/-- Strict positive definiteness of `exactProjectedPrecond Sigma Q_perp`. -/
theorem posDef_exactProjectedPrecond {n K : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hQp : Q_perpᵀ.HasFullRowRank) :
    (exactProjectedPrecond Sigma Q_perp).PosDef := by
  rw [exactProjectedPrecond_def]
  simpa only [Matrix.transpose_transpose] using hQp.posDef_mul_inv_mul_transpose hSigma

/-- Strict positive definiteness of `vecchiaCholeskyPrecond T_tilde Q_perp`. -/
theorem posDef_vecchiaCholeskyPrecond {n K : ℕ} {T_tilde : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T_tilde) {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hQp : Q_perpᵀ.HasFullRowRank) :
    (vecchiaCholeskyPrecond T_tilde Q_perp).PosDef := by
  rw [vecchiaCholeskyPrecond_def]
  simpa only [Matrix.transpose_transpose] using
    hQp.posDef_mul_mul_transpose (Matrix.posDef_self_mul_transpose_of_isUnit hT)

/-- Strict positive definiteness of `vecchiaProjectedPrecond Sigma σ Q_perp`. -/
theorem posDef_vecchiaProjectedPrecond {n K : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {σ : Fin n → Finset (Fin n)} (hσ : ∀ j, ∀ i ∈ σ j, i < j)
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hQp : Q_perpᵀ.HasFullRowRank) :
    (vecchiaProjectedPrecond Sigma σ Q_perp).PosDef :=
  posDef_vecchiaCholeskyPrecond (isUnit_vecchiaInvCholesky hSigma hσ) hQp

end ProjectedPreconditioners

/-! ### 2. Symmetrically Preconditioned Operator and PCG Condition Number -/

section SymmPreconditionedOperator

/-- Symmetrically preconditioned operator $P^{1/2} A P^{1/2}$. -/
noncomputable def symmPrecondOp {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := CFC.sqrt P * A * CFC.sqrt P

/-- Definitional formula for `symmPrecondOp`. -/
theorem symmPrecondOp_def {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) :
    symmPrecondOp A P = CFC.sqrt P * A * CFC.sqrt P := rfl

private lemma cfcSqrt_transpose_real {K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ) :
    (CFC.sqrt P)ᵀ = CFC.sqrt P := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq

private lemma cfcSqrt_inv_transpose_real {K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ) :
    (CFC.sqrt P)⁻¹ᵀ = (CFC.sqrt P)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, cfcSqrt_transpose_real]

private lemma isUnit_cfcSqrt {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P

private lemma cfcSqrt_inv_mul_self_mul_inv {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹ = 1 := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hP)
  set S := CFC.sqrt P
  rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  calc S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul S hunit, Matrix.mul_nonsing_inv S hunit, Matrix.mul_one]

private lemma cfcSqrt_mul_inv_mul_cfcSqrt {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : P.PosDef) : CFC.sqrt P * P⁻¹ * CFC.sqrt P = 1 := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hP)
  set S := CFC.sqrt P
  have hinv : P⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  calc S * P⁻¹ * S = (S * S⁻¹) * (S⁻¹ * S) := by rw [hinv]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv S hunit, Matrix.nonsing_inv_mul S hunit, Matrix.mul_one]

private lemma minEigenvalue_of_isEmpty {I : Type*} [Fintype I] [IsEmpty I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) : hA.minEigenvalue = 0 := by
  rw [Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

private lemma posDef_spectralCond_congr {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A = B) :
    hA.spectralCond = hB.spectralCond := by subst h; rfl

/-- Symmetry of `symmPrecondOp A P` whenever `A` is symmetric. -/
theorem isSymm_symmPrecondOp {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsSymm)
    (P : Matrix (Fin K) (Fin K) ℝ) : (symmPrecondOp A P).IsSymm := by
  rw [symmPrecondOp_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    cfcSqrt_transpose_real, hA.eq, Matrix.mul_assoc]

/-- Positive definiteness of `symmPrecondOp A P` when both `A` and `P` are positive definite. -/
theorem posDef_symmPrecondOp {K : ℕ} {A P : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) (hP : P.PosDef) : (symmPrecondOp A P).PosDef := by
  rw [symmPrecondOp_def]
  have hconj : (CFC.sqrt P)ᴴ * A * CFC.sqrt P = CFC.sqrt P * A * CFC.sqrt P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_real]
  exact hconj ▸ hA.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_cfcSqrt hP))

/-- Complete characterization of positive definiteness of `symmPrecondOp A P`:
`(symmPrecondOp A P).PosDef ↔ A.PosDef ∧ P.PosDef`. -/
@[simp, grind =]
theorem posDef_symmPrecondOp_iff {K : ℕ} {A P : Matrix (Fin K) (Fin K) ℝ} :
    (symmPrecondOp A P).PosDef ↔ A.PosDef ∧ P.PosDef := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hP⟩ ↦ posDef_symmPrecondOp hA hP⟩
  by_cases hK : K = 0
  · subst hK
    exact ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i ↦ Fin.elim0 i)
        (fun _ hv ↦ (hv (funext fun i ↦ Fin.elim0 i)).elim),
      Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i ↦ Fin.elim0 i)
        (fun _ hv ↦ (hv (funext fun i ↦ Fin.elim0 i)).elim)⟩
  · have : NeZero K := ⟨hK⟩
    have hP_nonneg : 0 ≤ P := by
      by_contra hnot
      have hsym0 : symmPrecondOp A P = 0 := by
        rw [symmPrecondOp_def, CFC.sqrt_of_not_nonneg hnot, Matrix.zero_mul, Matrix.zero_mul]
      have hpos := h.dotProduct_mulVec_pos
        (show (fun _ : Fin K ↦ (1 : ℝ)) ≠ 0 from fun h1 ↦ one_ne_zero (congrFun h1 0))
      rw [hsym0, Matrix.zero_mulVec, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hS_inj : Function.Injective (CFC.sqrt P).mulVec := fun x y hxy ↦ by
      rw [← sub_eq_zero]; by_contra hne
      have hpos := h.dotProduct_mulVec_pos hne
      have hmul0 : (CFC.sqrt P) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have h0 : (symmPrecondOp A P) *ᵥ (x - y) = 0 := by
        rw [symmPrecondOp_def, ← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
      rw [h0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hS_unit : IsUnit (CFC.sqrt P) := Matrix.mulVec_injective_iff_isUnit.mp hS_inj
    have hP_eq : (CFC.sqrt P)ᴴ * 1 * CFC.sqrt P = P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_real, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self P hP_nonneg]
    have hP_pd : P.PosDef := hP_eq ▸ Matrix.PosDef.one.conjTranspose_mul_mul_same hS_inj
    have hSinv_unit : IsUnit (CFC.sqrt P)⁻¹ := by
      obtain ⟨u, hu⟩ := hS_unit
      exact ⟨u⁻¹, (Matrix.inv_eq_right_inv
        (by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one])).symm⟩
    have hA_eq : (CFC.sqrt P)⁻¹ᴴ * symmPrecondOp A P * (CFC.sqrt P)⁻¹ = A := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_inv_transpose_real,
        symmPrecondOp_def]
      calc (CFC.sqrt P)⁻¹ * (CFC.sqrt P * A * CFC.sqrt P) * (CFC.sqrt P)⁻¹
          = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * A * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = A := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mul, Matrix.mul_one]
    exact ⟨hA_eq ▸ h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hSinv_unit),
      hP_pd⟩

/-- The preconditioned conjugate gradient (PCG) effective spectral condition number
$\kappa_2(P^{1/2} A P^{1/2})$ for positive-definite `A` and `P` (defaulting to `0` outside the
positive-definite cone). -/
noncomputable def pcgCondNumber {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) : ℝ := by
  classical exact if h : (symmPrecondOp A P).PosDef then h.spectralCond else 0

private lemma pcgCondNumber_of_posDef {K : ℕ} {A P : Matrix (Fin K) (Fin K) ℝ}
    (h : (symmPrecondOp A P).PosDef) : pcgCondNumber A P = h.spectralCond := dite_eq_left h

private lemma pcgCondNumber_of_not_posDef {K : ℕ} {A P : Matrix (Fin K) (Fin K) ℝ}
    (h : ¬ (symmPrecondOp A P).PosDef) : pcgCondNumber A P = 0 := dite_eq_right h

/-- Expansion of `pcgCondNumber A P` as `(posDef_symmPrecondOp hA hP).spectralCond`. -/
theorem pcgCondNumber_eq_spectralCond {K : ℕ} {A P : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) (hP : P.PosDef) :
    pcgCondNumber A P = (posDef_symmPrecondOp hA hP).spectralCond :=
  pcgCondNumber_of_posDef (posDef_symmPrecondOp hA hP)

/-- Nonnegativity of `pcgCondNumber A P`. -/
theorem pcgCondNumber_nonneg {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ pcgCondNumber A P := by
  by_cases h : (symmPrecondOp A P).PosDef
  · rw [pcgCondNumber_of_posDef h]
    by_cases hK : K = 0
    · subst hK; rw [Matrix.PosDef.spectralCond_def, minEigenvalue_of_isEmpty, div_zero]
    · have : NeZero K := ⟨hK⟩; exact div_nonneg h.maxEigenvalue_pos.le h.isSymm_minEigenvalue_pos.le
  · rw [pcgCondNumber_of_not_posDef h]

/-- Lower bound `1 ≤ pcgCondNumber A P` on `[NeZero K]` when `A` and `P` are positive definite. -/
theorem one_le_pcgCondNumber {K : ℕ} [NeZero K] {A P : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) (hP : P.PosDef) : 1 ≤ pcgCondNumber A P := by
  rw [pcgCondNumber_eq_spectralCond hA hP]; exact (posDef_symmPrecondOp hA hP).one_le_spectralCond

section L2CondBridge

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_fin_zero (M : Matrix (Fin 0) (Fin 0) ℝ) : ‖M‖ = 0 := by
  refine le_antisymm ?_ (norm_nonneg M); rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ ?_
  rw [show x = 0 from Subsingleton.elim x 0, map_zero, norm_zero, mul_zero]

/-- For real symmetric positive-definite `M`, `hM.spectralCond = M.l2CondNumber`. -/
theorem PosDef.spectralCond_eq_l2CondNumber {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) : hM.spectralCond = M.l2CondNumber := by
  by_cases hK : K = 0
  · subst hK; rw [Matrix.PosDef.spectralCond_def, minEigenvalue_of_isEmpty, div_zero,
      Matrix.l2CondNumber_def, l2_opNorm_fin_zero M, zero_mul]
  · have : NeZero K := ⟨hK⟩
    rw [Matrix.PosDef.spectralCond_def, div_eq_mul_inv, ← hM.maxEigenvalue_inv,
      hM.posSemidef.maxEigenvalue_eq_l2_opNorm, hM.inv.posSemidef.maxEigenvalue_eq_l2_opNorm]
    change ‖M‖ * ‖M⁻¹‖ = M.l2CondNumber; rw [Matrix.l2CondNumber_def]

/-- Under `Matrix.Norms.L2Operator`, `pcgCondNumber A P = (symmPrecondOp A P).l2CondNumber`. -/
theorem pcgCondNumber_eq_l2CondNumber {K : ℕ} {A P : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) (hP : P.PosDef) :
    pcgCondNumber A P = (symmPrecondOp A P).l2CondNumber := by
  rw [pcgCondNumber_eq_spectralCond hA hP,
    PosDef.spectralCond_eq_l2CondNumber (posDef_symmPrecondOp hA hP)]

private lemma l2CondNumber_self_mul_transpose {K : ℕ} (X : Matrix (Fin K) (Fin K) ℝ) :
    (X * Xᵀ).l2CondNumber = X.l2CondNumber ^ 2 := by
  by_cases hX : IsUnit X
  · have hnorm1 : ‖X * Xᵀ‖ = ‖X‖ * ‖X‖ := by
      have h1 : ‖X * Xᵀ‖ = ‖(Xᵀ)ᴴ * Xᵀ‖ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [h1, Matrix.l2_opNorm_conjTranspose_mul_self,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    have hnorm2 : ‖(X * Xᵀ)⁻¹‖ = ‖X⁻¹‖ * ‖X⁻¹‖ := by
      rw [Matrix.mul_inv_rev, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose_mul_self]
    rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hnorm1, hnorm2]; ring
  · have hdet0 : X.det = 0 := by
      by_contra hne; exact hX ((Matrix.isUnit_iff_isUnit_det X).mpr (Ne.isUnit hne))
    have hXXt0 : (X * Xᵀ).det = 0 := by rw [Matrix.det_mul, Matrix.det_transpose, hdet0, mul_zero]
    rw [Matrix.l2CondNumber_eq_zero_of_det_eq_zero hXXt0,
      Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdet0, zero_pow two_ne_zero]

private lemma l2CondNumber_transpose_mul_self {K : ℕ} (X : Matrix (Fin K) (Fin K) ℝ) :
    (Xᵀ * X).l2CondNumber = X.l2CondNumber ^ 2 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (l2CondNumber_self_mul_transpose Xᵀ).trans
      (by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2CondNumber_conjTranspose])

end L2CondBridge

/-- Symmetry of the PCG condition number: `pcgCondNumber A P = pcgCondNumber P A`. -/
theorem pcgCondNumber_comm {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) :
    pcgCondNumber A P = pcgCondNumber P A := by
  by_cases h : A.PosDef ∧ P.PosDef
  · obtain ⟨hA, hP⟩ := h
    let L : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt P * CFC.sqrt A
    have hL : IsUnit L := (isUnit_cfcSqrt hP).mul (isUnit_cfcSqrt hA)
    have hLLt : L * Lᵀ = symmPrecondOp A P := by
      rw [symmPrecondOp_def, Matrix.transpose_mul, cfcSqrt_transpose_real, cfcSqrt_transpose_real]
      calc (CFC.sqrt P * CFC.sqrt A) * (CFC.sqrt A * CFC.sqrt P)
          = CFC.sqrt P * (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt P := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt P * A * CFC.sqrt P := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    have hLtL : Lᵀ * L = symmPrecondOp P A := by
      rw [symmPrecondOp_def, Matrix.transpose_mul, cfcSqrt_transpose_real, cfcSqrt_transpose_real]
      calc (CFC.sqrt A * CFC.sqrt P) * (CFC.sqrt P * CFC.sqrt A)
          = CFC.sqrt A * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt A := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt A * P * CFC.sqrt A := by rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    rw [pcgCondNumber_eq_spectralCond hA hP, pcgCondNumber_eq_spectralCond hP hA,
      ← posDef_spectralCond_congr (Matrix.posDef_self_mul_transpose_of_isUnit hL)
        (posDef_symmPrecondOp hA hP) hLLt,
      ← posDef_spectralCond_congr (Matrix.posDef_transpose_mul_self_of_isUnit hL)
        (posDef_symmPrecondOp hP hA) hLtL,
      Matrix.PosDef.spectralCond_mul_transpose_self_eq hL]
  · have h1 : ¬ (symmPrecondOp A P).PosDef := by rwa [posDef_symmPrecondOp_iff]
    have h2 : ¬ (symmPrecondOp P A).PosDef := by rw [posDef_symmPrecondOp_iff, and_comm]; exact h
    rw [pcgCondNumber_of_not_posDef h1, pcgCondNumber_of_not_posDef h2]

/-- Exact inverse cancellation: for positive definite `A` on `[NeZero K]`,
`pcgCondNumber A⁻¹ A = 1`. -/
theorem pcgCondNumber_inv_self {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) : pcgCondNumber A⁻¹ A = 1 := by
  rw [pcgCondNumber_eq_spectralCond hA.inv hA]
  have h1 : symmPrecondOp A⁻¹ A = (1 : Matrix (Fin K) (Fin K) ℝ) := by
    rw [symmPrecondOp_def, cfcSqrt_mul_inv_mul_cfcSqrt hA]
  refine le_antisymm ?_ (posDef_symmPrecondOp hA.inv hA).one_le_spectralCond
  simpa using (posDef_symmPrecondOp hA.inv hA).spectralCond_le_of_rayleigh_bounds zero_lt_one
    (fun c ↦ by rw [h1, Matrix.one_mulVec, one_mul])
    (fun c ↦ by rw [h1, Matrix.one_mulVec, one_mul])

/-- Positive scalar scaling invariance in the first argument: for `0 < c`,
`pcgCondNumber (c • A) P = pcgCondNumber A P`. -/
theorem pcgCondNumber_smul_left {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) {c : ℝ}
    (hc : 0 < c) : pcgCondNumber (c • A) P = pcgCondNumber A P := by
  have hsym : symmPrecondOp (c • A) P = c • symmPrecondOp A P := by
    rw [symmPrecondOp_def, symmPrecondOp_def, Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : (symmPrecondOp A P).PosDef
  · have hc_pd : (symmPrecondOp (c • A) P).PosDef := hsym ▸ h.smul hc
    rw [pcgCondNumber_of_posDef hc_pd, pcgCondNumber_of_posDef h]
    by_cases hK : K = 0
    · subst hK; rw [Matrix.PosDef.spectralCond_def, Matrix.PosDef.spectralCond_def,
        minEigenvalue_of_isEmpty, minEigenvalue_of_isEmpty, div_zero, div_zero]
    · have : NeZero K := ⟨hK⟩
      rw [posDef_spectralCond_congr hc_pd (h.smul hc) hsym, h.spectralCond_smul hc]
  · have hnot : ¬ (symmPrecondOp (c • A) P).PosDef := fun hpd ↦ by
      have hinv : symmPrecondOp A P = c⁻¹ • (c • symmPrecondOp A P) := by
        rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact h (hinv ▸ (hsym ▸ hpd).smul (inv_pos.mpr hc))
    rw [pcgCondNumber_of_not_posDef hnot, pcgCondNumber_of_not_posDef h]

/-- Positive scalar scaling invariance in the second argument: for `0 < c`,
`pcgCondNumber A (c • P) = pcgCondNumber A P`. -/
theorem pcgCondNumber_smul_right {K : ℕ} (A P : Matrix (Fin K) (Fin K) ℝ) {c : ℝ}
    (hc : 0 < c) : pcgCondNumber A (c • P) = pcgCondNumber A P := by
  rw [pcgCondNumber_comm, pcgCondNumber_smul_left P A hc, pcgCondNumber_comm]

/-- **Submultiplicative PCG preconditioning chain**: for positive-definite `A`, `P₁`, `P₂`,
$$\kappa_2(P_2^{1/2} A P_2^{1/2}) \le
  \kappa_2(P_1^{1/2} A P_1^{1/2}) \, \kappa_2(P_2^{1/2} P_1^{-1} P_2^{1/2}).$$ -/
theorem pcgCondNumber_mul_le {K : ℕ} {A P₁ P₂ : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    pcgCondNumber A P₂ ≤ pcgCondNumber A P₁ * pcgCondNumber P₁⁻¹ P₂ := by
  open scoped Matrix.Norms.L2Operator in
  let X : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt P₂ * (CFC.sqrt P₁)⁻¹
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hP₁)
  have hcong : symmPrecondOp A P₂ = X * symmPrecondOp A P₁ * Xᵀ := by
    rw [symmPrecondOp_def, symmPrecondOp_def, Matrix.transpose_mul, cfcSqrt_inv_transpose_real,
      cfcSqrt_transpose_real]
    calc CFC.sqrt P₂ * A * CFC.sqrt P₂
        = CFC.sqrt P₂ * (((CFC.sqrt P₁)⁻¹ * CFC.sqrt P₁) * A *
            (CFC.sqrt P₁ * (CFC.sqrt P₁)⁻¹)) * CFC.sqrt P₂ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = X * (CFC.sqrt P₁ * A * CFC.sqrt P₁) * ((CFC.sqrt P₁)⁻¹ * CFC.sqrt P₂) := by
          simp only [X, Matrix.mul_assoc]
  have hXXt : X * Xᵀ = symmPrecondOp P₁⁻¹ P₂ := by
    rw [symmPrecondOp_def, Matrix.transpose_mul, cfcSqrt_inv_transpose_real, cfcSqrt_transpose_real,
      show P₁⁻¹ = (CFC.sqrt P₁)⁻¹ * (CFC.sqrt P₁)⁻¹ from by
        rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P₁ hP₁.posSemidef.nonneg]]
    simp only [X, Matrix.mul_assoc]
  rw [pcgCondNumber_eq_l2CondNumber hA hP₂, pcgCondNumber_eq_l2CondNumber hA hP₁,
    pcgCondNumber_eq_l2CondNumber hP₁.inv hP₂, hcong, ← hXXt, l2CondNumber_self_mul_transpose X]
  calc (X * symmPrecondOp A P₁ * Xᵀ).l2CondNumber
      ≤ (X * symmPrecondOp A P₁).l2CondNumber * Xᵀ.l2CondNumber := Matrix.l2CondNumber_mul_le _ _
    _ ≤ (X.l2CondNumber * (symmPrecondOp A P₁).l2CondNumber) * Xᵀ.l2CondNumber :=
        mul_le_mul_of_nonneg_right (Matrix.l2CondNumber_mul_le _ _) (Matrix.l2CondNumber_nonneg _)
    _ = (symmPrecondOp A P₁).l2CondNumber * X.l2CondNumber ^ 2 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2CondNumber_conjTranspose]; ring

end SymmPreconditionedOperator

/-! ### 3. Projected PCG Condition-Number Chain -/

section ProjectedConditionNumberChain

private lemma quadForm_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    dotProduct (A *ᵥ x) (B *ᵥ (A *ᵥ x)) = dotProduct x ((Aᵀ * B * A) *ᵥ x) := by
  calc dotProduct (A *ᵥ x) (B *ᵥ (A *ᵥ x))
      = dotProduct (x ᵥ* Aᵀ) (B *ᵥ (A *ᵥ x)) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct x (Aᵀ *ᵥ (B *ᵥ (A *ᵥ x))) := (Matrix.dotProduct_mulVec x Aᵀ _).symm
    _ = dotProduct x ((Aᵀ * B * A) *ᵥ x) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Subspace Rayleigh compression bound**: compressing `Sigma⁻¹` and `T̃ T̃ᵀ` along a
full-column-rank matrix `Q_perp` does not increase the relative PCG condition number:
$$\kappa_2(P_{\mathrm{exact}}^{-1/2} P_{\tilde{T}} P_{\mathrm{exact}}^{-1/2}) \le
  \kappa_2(\Sigma^{1/2} (\tilde{T} \tilde{T}^\top) \Sigma^{1/2}).$$ -/
theorem pcgCondNumber_inv_projected_le {n K : ℕ} {Sigma T_tilde : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (hT : IsUnit T_tilde) {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hQp : Q_perpᵀ.HasFullRowRank) :
    pcgCondNumber (exactProjectedPrecond Sigma Q_perp)⁻¹
        (vecchiaCholeskyPrecond T_tilde Q_perp) ≤
      pcgCondNumber Sigma (T_tilde * T_tildeᵀ) := by
  let M_tilde : Matrix (Fin n) (Fin n) ℝ := T_tilde * T_tildeᵀ
  have hMt : M_tilde.PosDef := Matrix.posDef_self_mul_transpose_of_isUnit hT
  let P_ex := exactProjectedPrecond Sigma Q_perp; let P_ch := vecchiaCholeskyPrecond T_tilde Q_perp
  have hPex : P_ex.PosDef := posDef_exactProjectedPrecond hSigma hQp
  have hPch : P_ch.PosDef := posDef_vecchiaCholeskyPrecond hT hQp
  rw [pcgCondNumber_comm P_ex⁻¹ P_ch, pcgCondNumber_comm Sigma M_tilde,
    pcgCondNumber_eq_spectralCond hPch hPex.inv, pcgCondNumber_eq_spectralCond hMt hSigma]
  by_cases hK : K = 0
  · subst hK; rw [Matrix.PosDef.spectralCond_def, minEigenvalue_of_isEmpty, div_zero]
    by_cases hn : n = 0
    · subst hn; rw [Matrix.PosDef.spectralCond_def, minEigenvalue_of_isEmpty, div_zero]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact div_nonneg (posDef_symmPrecondOp hMt hSigma).maxEigenvalue_pos.le
        (posDef_symmPrecondOp hMt hSigma).isSymm_minEigenvalue_pos.le
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn : n = 0 := by omega
      subst hn
      obtain ⟨x, hx⟩ := (Matrix.hasFullRowRank_iff_surjective_mulVec.mp hQp) (fun _ ↦ 1)
      have h0 := congrFun hx ⟨0, hK_pos⟩; simp at h0
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩; have : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
    let H := symmPrecondOp M_tilde Sigma
    have hH : H.PosDef := posDef_symmPrecondOp hMt hSigma
    have hquad : ∀ v : Fin K → ℝ,
        let u : Fin K → ℝ := (CFC.sqrt P_ex)⁻¹ *ᵥ v
        let z : Fin n → ℝ := (CFC.sqrt Sigma)⁻¹ *ᵥ (Q_perp *ᵥ u)
        dotProduct v (symmPrecondOp P_ch P_ex⁻¹ *ᵥ v) = dotProduct z (H *ᵥ z) ∧
          dotProduct v v = dotProduct z z := by
      intro v u z
      have hSP_eq : (CFC.sqrt P_ex)⁻¹ = CFC.sqrt P_ex⁻¹ := by
        rw [hPex.posSemidef.inv_sqrt, Matrix.nonsing_inv_eq_ringInverse]
      have hQz : CFC.sqrt Sigma *ᵥ z = Q_perp *ᵥ u := by
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hSigma)
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      refine ⟨?_, ?_⟩
      · rw [symmPrecondOp_def, ← hSP_eq]
        nth_rewrite 1 [← cfcSqrt_inv_transpose_real P_ex]
        rw [← quadForm_mulVec (CFC.sqrt P_ex)⁻¹ P_ch v]
        change dotProduct u (vecchiaCholeskyPrecond T_tilde Q_perp *ᵥ u) = _
        rw [vecchiaCholeskyPrecond_def, ← quadForm_mulVec Q_perp (T_tilde * T_tildeᵀ) u, ← hQz,
          quadForm_mulVec (CFC.sqrt Sigma) (T_tilde * T_tildeᵀ) z, cfcSqrt_transpose_real]
        rfl
      · have h1 : dotProduct v v = dotProduct u (P_ex *ᵥ u) := by
          calc dotProduct v v
              = dotProduct v (((CFC.sqrt P_ex)⁻¹ * P_ex * (CFC.sqrt P_ex)⁻¹) *ᵥ v) := by
                rw [cfcSqrt_inv_mul_self_mul_inv hPex, Matrix.one_mulVec]
            _ = dotProduct v (((CFC.sqrt P_ex)⁻¹ᵀ * P_ex * (CFC.sqrt P_ex)⁻¹) *ᵥ v) := by
                nth_rewrite 1 [← cfcSqrt_inv_transpose_real P_ex]; rfl
            _ = dotProduct u (P_ex *ᵥ u) := (quadForm_mulVec (CFC.sqrt P_ex)⁻¹ P_ex v).symm
        rw [h1]
        change dotProduct u (exactProjectedPrecond Sigma Q_perp *ᵥ u) = _
        rw [exactProjectedPrecond_def, ← quadForm_mulVec Q_perp Sigma⁻¹ u, ← hQz,
          quadForm_mulVec (CFC.sqrt Sigma) Sigma⁻¹ z, cfcSqrt_transpose_real,
          cfcSqrt_mul_inv_mul_cfcSqrt hSigma, Matrix.one_mulVec]
    refine (posDef_symmPrecondOp hPch hPex.inv).spectralCond_le_of_rayleigh_bounds
      hH.isSymm_minEigenvalue_pos (fun v ↦ ?_) (fun v ↦ ?_)
    · obtain ⟨hq1, hq2⟩ := hquad v
      rw [hq1, hq2]; exact hH.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le _
    · obtain ⟨hq1, hq2⟩ := hquad v
      rw [hq1, hq2]; exact hH.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul _

/-- Subspace Rayleigh compression specialized to the Vecchia inverse Cholesky factor:
$$\kappa_2(P_{\mathrm{exact}}^{-1/2} P_{\mathrm{Vecchia}} P_{\mathrm{exact}}^{-1/2}) \le
  \kappa_2(\Sigma^{1/2} (\tilde{U} \tilde{U}^\top) \Sigma^{1/2}).$$ -/
theorem pcgCondNumber_inv_exactProjectedPrecond_vecchia_le {n K : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {σ : Fin n → Finset (Fin n)} (hσ : ∀ j, ∀ i ∈ σ j, i < j)
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hQp : Q_perpᵀ.HasFullRowRank) :
    pcgCondNumber (exactProjectedPrecond Sigma Q_perp)⁻¹
        (vecchiaProjectedPrecond Sigma σ Q_perp) ≤
      pcgCondNumber Sigma (vecchiaInvCholesky Sigma σ * (vecchiaInvCholesky Sigma σ)ᵀ) :=
  pcgCondNumber_inv_projected_le hSigma (isUnit_vecchiaInvCholesky hSigma hσ) hQp

/-- Exact inverse-Cholesky condition-number identity on the full space:
$$\kappa_2(\Sigma^{1/2} (\tilde{U} \tilde{U}^\top) \Sigma^{1/2}) =
  \kappa_2(U^{-1} \tilde{U})^2.$$ -/
theorem pcgCondNumber_cholesky_sq {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {σ : Fin n → Finset (Fin n)} (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    open scoped Matrix.Norms.L2Operator in
    pcgCondNumber Sigma (vecchiaInvCholesky Sigma σ * (vecchiaInvCholesky Sigma σ)ᵀ) =
      ((exactInvCholesky Sigma)⁻¹ * vecchiaInvCholesky Sigma σ).l2CondNumber ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let T := exactInvCholesky Sigma; let T_tilde := vecchiaInvCholesky Sigma σ
  let M_tilde := T_tilde * T_tildeᵀ
  have hMt : M_tilde.PosDef :=
    Matrix.posDef_self_mul_transpose_of_isUnit (isUnit_vecchiaInvCholesky hSigma hσ)
  let W : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Sigma * T_tilde
  let Z : Matrix (Fin n) (Fin n) ℝ := T⁻¹ * T_tilde
  have hWWt : W * Wᵀ = symmPrecondOp M_tilde Sigma := by
    rw [symmPrecondOp_def, Matrix.transpose_mul, cfcSqrt_transpose_real]
    simp only [W, M_tilde, Matrix.mul_assoc]
  have hWtW_eq : Wᵀ * W = Zᵀ * Z := by
    have hSigma_eq : Sigma = Tᵀ⁻¹ * T⁻¹ := by
      rw [← Matrix.mul_inv_rev, ← inv_eq_exactInvCholesky_mul_transpose hSigma,
        Matrix.nonsing_inv_nonsing_inv Sigma
          ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit)]
    rw [Matrix.transpose_mul, cfcSqrt_transpose_real, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv]
    calc T_tildeᵀ * CFC.sqrt Sigma * (CFC.sqrt Sigma * T_tilde)
        = T_tildeᵀ * (CFC.sqrt Sigma * CFC.sqrt Sigma) * T_tilde := by simp only [Matrix.mul_assoc]
      _ = T_tildeᵀ * (Tᵀ⁻¹ * T⁻¹) * T_tilde := by
          rw [CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg, hSigma_eq]
      _ = T_tildeᵀ * Tᵀ⁻¹ * (T⁻¹ * T_tilde) := by simp only [Matrix.mul_assoc]
  rw [pcgCondNumber_comm Sigma M_tilde, pcgCondNumber_eq_l2CondNumber hMt hSigma, ← hWWt,
    l2CondNumber_self_mul_transpose W, ← l2CondNumber_transpose_mul_self W, hWtW_eq,
    l2CondNumber_transpose_mul_self Z]

/-- **Projected PCG condition-number bound (general positive-definite preconditioner)**:
1. $\kappa(M_\perp P_{\mathrm{Vecchia}}) \le
   \kappa(M_\perp P_{\mathrm{exact}}) \, \kappa(P_{\mathrm{exact}}^{-1} P_{\mathrm{Vecchia}})$,
2. $\kappa(P_{\mathrm{exact}}^{-1} P_{\mathrm{Vecchia}}) \le
   \kappa(\Sigma (\tilde{U} \tilde{U}^\top))$,
3. $\kappa(\Sigma (\tilde{U} \tilde{U}^\top)) = \kappa_2(U^{-1} \tilde{U})^2$, and
4. $\kappa(M_\perp P_{\mathrm{Vecchia}}) \le
   \kappa(M_\perp P_{\mathrm{exact}}) \, \kappa_2(U^{-1} \tilde{U})^2$. -/
theorem pcgCondNumber_projected_le {n d deg S K : ℕ} (hdeg : 1 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp)
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {σ : Fin n → Finset (Fin n)} (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    open scoped Matrix.Norms.L2Operator in
    let M_perp := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp
    let P_exact := exactProjectedPrecond Sigma Q_perp
    let U_tilde := vecchiaInvCholesky Sigma σ
    let P_vecchia := vecchiaProjectedPrecond Sigma σ Q_perp
    (pcgCondNumber M_perp P_vecchia ≤
        pcgCondNumber M_perp P_exact * pcgCondNumber P_exact⁻¹ P_vecchia) ∧
      (pcgCondNumber P_exact⁻¹ P_vecchia ≤ pcgCondNumber Sigma (U_tilde * U_tildeᵀ)) ∧
      (pcgCondNumber Sigma (U_tilde * U_tildeᵀ) =
        ((exactInvCholesky Sigma)⁻¹ * U_tilde).l2CondNumber ^ 2) ∧
      (pcgCondNumber M_perp P_vecchia ≤ pcgCondNumber M_perp P_exact *
        ((exactInvCholesky Sigma)⁻¹ * U_tilde).l2CondNumber ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  have hQp : Q_perpᵀ.HasFullRowRank := hqr.hasFullRowRank_q_perp_transpose
  have hM_perp := posDef_projectedTpsMatrix hdeg hx hQp
    (q_perp_transpose_mul_polyEvalMatrix_eq_zero e hqr)
  have h1 := pcgCondNumber_mul_le hM_perp (posDef_exactProjectedPrecond hSigma hQp)
    (posDef_vecchiaProjectedPrecond hSigma hσ hQp)
  have h2 := pcgCondNumber_inv_exactProjectedPrecond_vecchia_le hSigma hσ hQp
  have h3 := pcgCondNumber_cholesky_sq hSigma hσ
  exact ⟨h1, h2, h3, h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3)
    (pcgCondNumber_nonneg _ _))⟩

/-- **Projected PCG condition-number bound for the Matérn-1 preconditioner**. -/
theorem pcgCondNumber_projected_maternOne_le {n d deg S K : ℕ} (hdeg : 1 ≤ deg)
    {α : ℝ} (hα : 0 < α) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (e : Fin S ≃ MvPolynomial.PrincipalLattice d deg)
    {Q : Matrix (Fin n) (Fin S) ℝ} {R : Matrix (Fin S) (Fin S) ℝ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix d deg x).submatrix id e) Q R Q_perp)
    {σ : Fin n → Finset (Fin n)} (hσ : ∀ j, ∀ i ∈ σ j, i < j) :
    open scoped Matrix.Norms.L2Operator in
    let Sigma := maternOneMatrix α x
    let M_perp := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp
    let P_exact := exactProjectedPrecond Sigma Q_perp
    let U_tilde := vecchiaInvCholesky Sigma σ
    let P_vecchia := vecchiaProjectedPrecond Sigma σ Q_perp
    (pcgCondNumber M_perp P_vecchia ≤
        pcgCondNumber M_perp P_exact * pcgCondNumber P_exact⁻¹ P_vecchia) ∧
      (pcgCondNumber P_exact⁻¹ P_vecchia ≤ pcgCondNumber Sigma (U_tilde * U_tildeᵀ)) ∧
      (pcgCondNumber Sigma (U_tilde * U_tildeᵀ) =
        ((exactInvCholesky Sigma)⁻¹ * U_tilde).l2CondNumber ^ 2) ∧
      (pcgCondNumber M_perp P_vecchia ≤ pcgCondNumber M_perp P_exact *
        ((exactInvCholesky Sigma)⁻¹ * U_tilde).l2CondNumber ^ 2) :=
  pcgCondNumber_projected_le hdeg hx e hqr (posDef_maternOneMatrix hα hx) hσ

end ProjectedConditionNumberChain

/-! ### 4. Small-Argument Matérn-1 vs. Thin-Plate Spline Error and Domain Scaling -/

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

private lemma opNorm_toEuclideanLin_le_of_entry_abs_le {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B) (hE : ∀ i j : Fin n, |E i j| ≤ B) :
    ‖(toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap E‖ ≤ (n : ℝ) * B := by
  refine (Matrix.opNorm_toEuclideanLin_le_frobenius_norm E).trans ?_
  rw [Matrix.frobenius_norm_def]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖E i j‖ ^ (2 : ℝ) ≤ ((n : ℝ) * B) ^ (2 : ℝ) := by
    calc ∑ i : Fin n, ∑ j : Fin n, ‖E i j‖ ^ (2 : ℝ)
        ≤ ∑ _ : Fin n, ∑ _ : Fin n, B ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]; exact Real.rpow_le_rpow (abs_nonneg _) (hE i j) zero_le_two
      _ = ((n : ℝ) * B) ^ (2 : ℝ) := by
          simp [Finset.sum_const, Real.mul_rpow (Nat.cast_nonneg n) hB]; ring
  calc (∑ i : Fin n, ∑ j : Fin n, ‖E i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (((n : ℝ) * B) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) hsum (by norm_num)
    _ = (n : ℝ) * B := by
        rw [← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg n) hB),
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

end FrobeniusBridge

section MaternTPSAsymptotics

open scoped Matrix.Norms.L2Operator

/-- Exact algebraic decomposition separating the Matérn-1 radial profile into constant,
quadratic, thin-plate spline, and $O((\alpha r)^4 \log(\alpha r))$ remainder terms for
$\alpha > 0$ and $r \ge 0$. -/
theorem maternOneProfile_sub_tps_eq {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    maternOneProfile α r -
        (1 + (maternOneAsympConst + (1 / 2) * Real.log (α / 2)) * α ^ 2 * r ^ 2 +
          (α ^ 2 / 2) * tpsProfile r) =
      maternOneProfile α r -
        (1 + maternOneAsympConst * (α * r) ^ 2 +
          ((α * r) ^ 2 / 2) * Real.log ((α * r) / 2)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [maternOneProfile_zero_right]
  · rw [tpsProfile_eq, show (α * r) / 2 = (α / 2) * r by ring,
      Real.log_mul (div_pos hα two_pos).ne' hr_pos.ne']; ring

/-- The $n \times n$ small-argument Matérn-1 remainder matrix $E_{\mathrm{rem}}(\alpha)$ whose
$(i, j)$ entry is $\phi_\alpha(r_{ij}) - (1 + c_M (\alpha r_{ij})^2 +
\frac{(\alpha r_{ij})^2}{2} \log\frac{\alpha r_{ij}}{2})$. -/
noncomputable def maternOneRemMatrix {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let z := α * ‖x i - x j‖
    maternOneProfile α ‖x i - x j‖ -
      (1 + maternOneAsympConst * z ^ 2 + (z ^ 2 / 2) * Real.log (z / 2))

/-- Definitional formula for `maternOneRemMatrix`. -/
theorem maternOneRemMatrix_def {d n : ℕ} (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    maternOneRemMatrix α x = Matrix.of fun i j ↦
      let z := α * ‖x i - x j‖
      maternOneProfile α ‖x i - x j‖ -
        (1 + maternOneAsympConst * z ^ 2 + (z ^ 2 / 2) * Real.log (z / 2)) := rfl

/-- Entry formula for `maternOneRemMatrix`. -/
@[simp, grind =]
theorem maternOneRemMatrix_apply {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    maternOneRemMatrix α x i j =
      maternOneProfile α ‖x i - x j‖ -
        (1 + maternOneAsympConst * (α * ‖x i - x j‖) ^ 2 +
          ((α * ‖x i - x j‖) ^ 2 / 2) * Real.log ((α * ‖x i - x j‖) / 2)) := rfl

/-- Diagonal entries of `maternOneRemMatrix α x` vanish identically. -/
theorem maternOneRemMatrix_diag {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : maternOneRemMatrix α x i i = 0 := by
  simp [maternOneRemMatrix_apply, maternOneProfile_zero_right]

/-- Symmetry of `maternOneRemMatrix α x`. -/
theorem isSymm_maternOneRemMatrix {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : (maternOneRemMatrix α x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, maternOneRemMatrix_apply, norm_sub_rev]

/-- Matrix decomposition of `maternOneMatrix α x` into the rank-1 constant matrix, squared-distance
matrix, scaled thin-plate spline matrix $(\alpha^2 / 2) M$, and `maternOneRemMatrix α x`. -/
theorem maternOneMatrix_sub_tps_eq {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    maternOneMatrix α x -
        (Matrix.of (fun _ _ ↦ (1 : ℝ)) +
          ((maternOneAsympConst + (1 / 2) * Real.log (α / 2)) * α ^ 2) • sqDistMatrix d x +
          (α ^ 2 / 2) • RadialBasis.phsKernelMatrix 2 x) =
      maternOneRemMatrix α x := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    maternOneMatrix_apply, maternOneKernel_def, sqDistMatrix_apply,
    RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def, ← tpsProfile_def,
    smul_eq_mul, maternOneRemMatrix_apply]
  exact maternOneProfile_sub_tps_eq hα (norm_nonneg (x i - x j))

/-- **Annihilation of the polynomial mismatch under `Q_perp` projection**: when `1 ≤ deg` and
`Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0`,
$$Q_\perp^\top K_\alpha Q_\perp - \frac{\alpha^2}{2} Q_\perp^\top M Q_\perp =
  Q_\perp^\top E_{\mathrm{rem}}(\alpha) Q_\perp.$$ -/
theorem projected_maternOneMatrix_sub_eq {n K d deg : ℕ} (hdeg : 1 ≤ deg)
    {α : ℝ} (hα : 0 < α) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) :
    Q_perpᵀ * maternOneMatrix α x * Q_perp -
        (α ^ 2 / 2) • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) =
      Q_perpᵀ * maternOneRemMatrix α x * Q_perp := by
  have hconst : Q_perpᵀ * Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) * Q_perp = 0 := by
    rw [show Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) = sqDistPowMatrix d 0 x by ext i j; simp]
    exact transpose_mul_sqDistPowMatrix_mul_eq_zero (Nat.zero_le deg) hperp
  have hsq : Q_perpᵀ * sqDistMatrix d x * Q_perp = 0 := by
    rw [sqDistMatrix_def]; exact transpose_mul_sqDistPowMatrix_mul_eq_zero hdeg hperp
  have hproj := congrArg (fun M ↦ Q_perpᵀ * M * Q_perp) (maternOneMatrix_sub_tps_eq hα x)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul] at hproj
  rw [hconst, hsq, smul_zero, zero_add, zero_add] at hproj; exact hproj

private lemma rpow_four_mul_one_add_abs_log_mono {z₁ z₂ : ℝ}
    (hz₁ : 0 ≤ z₁) (h12 : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    z₁ ^ 4 * (1 + |Real.log z₁|) ≤ z₂ ^ 4 * (1 + |Real.log z₂|) := by
  rcases hz₁.eq_or_lt with rfl | hz₁_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; positivity
  · have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hz₁_pos h12
    rw [abs_of_nonpos (Real.log_nonpos hz₁ (h12.trans hz₂)),
      abs_of_nonpos (Real.log_nonpos hz₂_pos.le hz₂)]
    set u : ℝ := z₂ / z₁
    have hu_ge : 1 ≤ u := (one_le_div hz₁_pos).mpr h12
    have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge
    have hz₂_eq : z₂ = u * z₁ := (div_mul_cancel₀ z₂ hz₁_pos.ne').symm
    have hlog_u_le : Real.log u ≤ u ^ 4 - 1 := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : u ≤ u ^ 4 := by
        calc u = u * 1 := (mul_one u).symm
          _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu_ge) hu_pos.le
          _ = u ^ 4 := by ring
      linarith
    have h1_sub_log_ge : 1 + Real.log u ≤ 1 - Real.log z₁ := by
      have hlog_zu : Real.log u + Real.log z₁ ≤ 0 := by
        rw [← Real.log_mul hu_pos.ne' hz₁_pos.ne']
        exact Real.log_nonpos (mul_pos hu_pos hz₁_pos).le (hz₂_eq ▸ hz₂)
      linarith
    have hkey : u ^ 4 * Real.log u ≤ (u ^ 4 - 1) * (1 - Real.log z₁) :=
      calc u ^ 4 * Real.log u ≤ (u ^ 4 - 1) * (1 + Real.log u) := by nlinarith
        _ ≤ (u ^ 4 - 1) * (1 - Real.log z₁) :=
            mul_le_mul_of_nonneg_left h1_sub_log_ge (sub_nonneg.mpr (one_le_pow₀ hu_ge))
    have hdiv_le : 1 - Real.log z₁ ≤ u ^ 4 * (1 - Real.log z₂) := by
      rw [hz₂_eq, Real.log_mul hu_pos.ne' hz₁_pos.ne']; linarith
    calc z₁ ^ 4 * (1 - Real.log z₁) ≤ z₁ ^ 4 * (u ^ 4 * (1 - Real.log z₂)) :=
          mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg hz₁ 4)
      _ = z₂ ^ 4 * (1 - Real.log z₂) := by rw [hz₂_eq]; ring

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {n K : ℕ}
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hQp : Q_perpᵀ * Q_perp = 1) : ‖Q_perp‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ ≤ 1 := by
    by_cases hK : K = 0
    · subst hK; rw [show (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 from Subsingleton.elim _ _, norm_zero]
      exact zero_le_one
    · have : NeZero K := ⟨hK⟩; rw [norm_one]
  have hsq : ‖Q_perp‖ * ‖Q_perp‖ ≤ 1 := by
    calc ‖Q_perp‖ * ‖Q_perp‖ = ‖Q_perpᴴ * Q_perp‖ :=
          (Matrix.l2_opNorm_conjTranspose_mul_self Q_perp).symm
      _ = ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQp]
      _ ≤ 1 := h1
  nlinarith [norm_nonneg Q_perp]

/-- **Spectral operator-norm bound on `maternOneRemMatrix α x`**:
$$\|E_{\mathrm{rem}}(\alpha)\|_2 \le C \, n \, (\alpha R)^4 (1 + |\log(\alpha R)|).$$ -/
theorem l2_opNorm_maternOneRemMatrix_le :
    ∃ C > 0, ∀ {d n : ℕ} {α R : ℝ}, 0 < α → α * R ≤ 1 →
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i j, ‖x i - x j‖ ≤ R) →
        ‖maternOneRemMatrix α x‖ ≤
          C * (n : ℝ) * (α * R) ^ 4 * (1 + |Real.log (α * R)|) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_mul_besselK1_sub_approx_le
  refine ⟨C, hC_pos, fun {d n} {α R} hα hαR x hR ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; simp [l2_opNorm_fin_zero]
  · let B : ℝ := C * (α * R) ^ 4 * (1 + |Real.log (α * R)|)
    have hB_nn : 0 ≤ B := by positivity
    have hEntry : ∀ i j : Fin n, |maternOneRemMatrix α x i j| ≤ B := fun i j ↦ by
      rcases eq_or_lt_of_le (norm_nonneg (x i - x j)) with hr0 | hr_pos
      · rw [maternOneRemMatrix_apply, ← hr0, maternOneProfile_zero_right]; simpa using hB_nn
      · have hz_pos : 0 < α * ‖x i - x j‖ := mul_pos hα hr_pos
        have hz_le : α * ‖x i - x j‖ ≤ α * R := mul_le_mul_of_nonneg_left (hR i j) hα.le
        have hm_eq : maternOneProfile α ‖x i - x j‖ =
            (α * ‖x i - x j‖) * besselK1 (α * ‖x i - x j‖) := by
          rw [maternOneProfile_def, ite_eq_right (not_le.mpr hr_pos)]
        rw [maternOneRemMatrix_apply, hm_eq]
        have h1 := hC (α * ‖x i - x j‖) ⟨hz_pos, hz_le.trans hαR⟩
        have h2 := rpow_four_mul_one_add_abs_log_mono hz_pos.le hz_le hαR
        have h3 : C * (α * ‖x i - x j‖) ^ 4 * (1 + |Real.log (α * ‖x i - x j‖)|) ≤ B := by
          dsimp only [B]; rw [mul_assoc C, mul_assoc C]
          exact mul_le_mul_of_nonneg_left h2 hC_pos.le
        exact h1.trans h3
    rw [Matrix.l2_opNorm_def]
    exact (opNorm_toEuclideanLin_le_of_entry_abs_le _ hB_nn hEntry).trans_eq
      (by dsimp only [B]; ring)

/-- **Spectral operator-norm bound on the projected Matérn-1 vs. TPS discrepancy**:
$$\left\| Q_\perp^\top K_\alpha Q_\perp - \frac{\alpha^2}{2} Q_\perp^\top M Q_\perp \right\|_2 \le
  C \, n \, (\alpha R)^4 (1 + |\log(\alpha R)|).$$ -/
theorem l2_opNorm_projected_maternOne_sub_le :
    ∃ C > 0, ∀ {n K d deg : ℕ} {α R : ℝ}, 1 ≤ deg → 0 < α → α * R ≤ 1 →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (Q_perp : Matrix (Fin n) (Fin K) ℝ),
        Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0 → Q_perpᵀ * Q_perp = 1 →
        (∀ i j, ‖x i - x j‖ ≤ R) →
        ‖Q_perpᵀ * maternOneMatrix α x * Q_perp -
            (α ^ 2 / 2) • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)‖ ≤
          C * (n : ℝ) * (α * R) ^ 4 * (1 + |Real.log (α * R)|) := by
  obtain ⟨C, hC_pos, hRem⟩ := l2_opNorm_maternOneRemMatrix_le
  refine ⟨C, hC_pos, fun {n K d deg} {α R} hdeg hα hαR x Q_perp hperp hQp hR ↦ ?_⟩
  rw [projected_maternOneMatrix_sub_eq hdeg hα x hperp]
  have hQ_le : ‖Q_perp‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self_eq_one hQp
  have hQT_le : ‖Q_perpᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hQ_le
  calc ‖Q_perpᵀ * maternOneRemMatrix α x * Q_perp‖
      ≤ (‖Q_perpᵀ‖ * ‖maternOneRemMatrix α x‖) * ‖Q_perp‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖maternOneRemMatrix α x‖) * 1 := by gcongr
    _ ≤ C * (n : ℝ) * (α * R) ^ 4 * (1 + |Real.log (α * R)|) := by
        simpa using hRem hα hαR x hR

/-- **Maximum-pairwise-distance form of `l2_opNorm_maternOneRemMatrix_le`**. -/
theorem l2_opNorm_maternOneRemMatrix_sup_le :
    ∃ C > 0, ∀ {d n : ℕ} [NeZero n] {α : ℝ}, 0 < α →
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i j, α * ‖x i - x j‖ ≤ 1) →
        let rMax := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖)
        ‖maternOneRemMatrix α x‖ ≤ C * (n : ℝ) * (α * rMax) ^ 4 * (1 + |Real.log (α * rMax)|) := by
  obtain ⟨C, hC_pos, hRem⟩ := l2_opNorm_maternOneRemMatrix_le
  refine ⟨C, hC_pos, fun {d n} _ {α} hα x hdist ↦ ?_⟩
  obtain ⟨⟨i₀, j₀⟩, -, hij₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖)
  exact hRem hα (hij₀ ▸ hdist i₀ j₀) x
    fun i j ↦ Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, j))

/-- **Maximum-pairwise-distance form of `l2_opNorm_projected_maternOne_sub_le`**. -/
theorem l2_opNorm_projected_maternOne_sub_sup_le :
    ∃ C > 0, ∀ {n K d deg : ℕ} [NeZero n] {α : ℝ}, 1 ≤ deg → 0 < α →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (Q_perp : Matrix (Fin n) (Fin K) ℝ),
        Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0 → Q_perpᵀ * Q_perp = 1 →
        (∀ i j, α * ‖x i - x j‖ ≤ 1) →
        let rMax := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖)
        ‖Q_perpᵀ * maternOneMatrix α x * Q_perp -
            (α ^ 2 / 2) • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)‖ ≤
          C * (n : ℝ) * (α * rMax) ^ 4 * (1 + |Real.log (α * rMax)|) := by
  obtain ⟨C, hC_pos, hProj⟩ := l2_opNorm_projected_maternOne_sub_le
  refine ⟨C, hC_pos, fun {n K d deg} _ {α} hdeg hα x Q_perp hperp hQp hdist ↦ ?_⟩
  obtain ⟨⟨i₀, j₀⟩, -, hij₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖)
  exact hProj hdeg hα (hij₀ ▸ hdist i₀ j₀) x Q_perp hperp hQp
    fun i j ↦ Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, j))

/-- **Bauer–Fike eigenvalue perturbation bound for the projected Matérn-1 matrix**:
every real eigenvalue $\mu$ of $Q_\perp^\top K_\alpha Q_\perp$ lies within
$C \, n \, (\alpha R)^4 (1 + |\log(\alpha R)|)$ of an eigenvalue of
$\frac{\alpha^2}{2} Q_\perp^\top M Q_\perp$. -/
theorem exists_eigenvalue_projected_maternOne_sub_le :
    ∃ C > 0, ∀ {n K d deg : ℕ} {α R : ℝ}, 1 ≤ deg → 0 < α → α * R ≤ 1 →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (Q_perp : Matrix (Fin n) (Fin K) ℝ),
        Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0 → Q_perpᵀ * Q_perp = 1 →
        (∀ i j, ‖x i - x j‖ ≤ R) →
        let A_tps : Matrix (Fin K) (Fin K) ℝ :=
          (α ^ 2 / 2) • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)
        ∀ {μ : ℝ}, Module.End.HasEigenvalue
            (Matrix.toLin' (Q_perpᵀ * maternOneMatrix α x * Q_perp)) μ →
          ∃ lam : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A_tps) lam ∧
            |μ - lam| ≤ C * (n : ℝ) * (α * R) ^ 4 * (1 + |Real.log (α * R)|) := by
  obtain ⟨C, hC_pos, hProj⟩ := l2_opNorm_projected_maternOne_sub_le
  refine ⟨C, hC_pos, fun {n K d deg} {α R} hdeg hα hαR x Q_perp hperp hQp hR {μ} hμ ↦ ?_⟩
  let A_tps : Matrix (Fin K) (Fin K) ℝ :=
    (α ^ 2 / 2) • (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)
  by_cases hK : K = 0
  · subst hK; obtain ⟨v, _, hv_ne⟩ := hμ.exists_hasEigenvector
    exact (hv_ne (funext fun i ↦ Fin.elim0 i)).elim
  · have : NeZero K := ⟨hK⟩
    have hM_symm : (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (RadialBasis.isSymm_phsKernelMatrix 2 x).eq, Matrix.mul_assoc]
    have hA_herm : A_tps.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (hM_symm.smul (α ^ 2 / 2))
    let U : Matrix (Fin K) (Fin K) ℝ := hA_herm.eigenvectorUnitary
    have hU_mem := hA_herm.eigenvectorUnitary.2
    have hspec : A_tps = U * Matrix.diagonal hA_herm.eigenvalues * U⁻¹ := by
      have hst := hA_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply,
        (Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hU_mem)).symm] at hst
      simpa [U, RCLike.ofReal_real_eq_id] using hst
    have hsum : A_tps + (Q_perpᵀ * maternOneMatrix α x * Q_perp - A_tps) =
        Q_perpᵀ * maternOneMatrix α x * Q_perp := by simp
    obtain ⟨i, hi⟩ := Matrix.exists_norm_sub_le_l2_opNorm_of_mem_unitaryGroup_of_hasEigenvalue
      hU_mem hspec (hsum ▸ hμ)
    have heig_i : Module.End.HasEigenvalue (Matrix.toLin' A_tps) (hA_herm.eigenvalues i) := by
      have hvec : hA_herm.eigenvectorBasis i ≠ 0 := fun h0 ↦ by
        have hn1 := hA_herm.eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at hn1; exact one_ne_zero hn1.symm
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hA_herm.mulVec_eigenvectorBasis i),
          fun h0 ↦ hvec (WithLp.ofLp_injective 2 h0)⟩
    exact ⟨hA_herm.eigenvalues i, heig_i,
      (Real.norm_eq_abs _ ▸ hi).trans (hProj hdeg hα hαR x Q_perp hperp hQp hR)⟩

/-- **Domain-scaling invariance of the projected PHS PCG condition number**: for even $\ell > 0$
with $\ell / 2 \le \mathrm{deg}$, $Q_\perp^\top B = 0$, and $\rho > 0$, rescaling
$x_j \mapsto \rho x_j$ leaves the projected PHS PCG condition number invariant. -/
theorem pcgCondNumber_projected_smul_nodes {n K d ℓ deg : ℕ} (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) (P : Matrix (Fin K) (Fin K) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ (fun j ↦ ρ • x j) * Q_perp) P =
      pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix ℓ x * Q_perp) P := by
  rw [projectedPhsKernelMatrix_smul hℓ hdeg hperp hρ]
  exact pcgCondNumber_smul_left _ P (pow_pos hρ ℓ)

/-- **Domain-scaling invariance of the projected thin-plate spline ($\ell = 2$) PCG condition
number** under $x_j \mapsto \rho x_j$ ($\rho > 0$). -/
theorem pcgCondNumber_tps_smul_nodes {n K d deg : ℕ} (hdeg : 1 ≤ deg)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {Q_perp : Matrix (Fin n) (Fin K) ℝ}
    (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0) (P : Matrix (Fin K) (Fin K) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ ρ • x j) * Q_perp) P =
      pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp) P :=
  pcgCondNumber_projected_smul_nodes (by decide : 0 < 2) hdeg hperp P hρ

/-- **Joint node–lengthscale invariance of the Matérn-1 kernel matrix**: for $\rho > 0$,
`maternOneMatrix (α / ρ) (fun j ↦ ρ • x j) = maternOneMatrix α x`. -/
theorem maternOneMatrix_smul_nodes {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    maternOneMatrix (α / ρ) (fun j ↦ ρ • x j) = maternOneMatrix α x := by
  ext i j
  simp only [maternOneMatrix_apply, maternOneKernel_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hρ.le, maternOneProfile_def]
  rcases le_or_gt ‖x i - x j‖ 0 with hle | hgt
  · have hr0 : ‖x i - x j‖ = 0 := le_antisymm hle (norm_nonneg _); simp [hr0]
  · have hpos : 0 < ρ * ‖x i - x j‖ := mul_pos hρ hgt
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_right (not_le.mpr hgt),
      show (α / ρ) * (ρ * ‖x i - x j‖) = α * ‖x i - x j‖ by field_simp [hρ.ne']]

/-- Joint node–lengthscale invariance of `exactProjectedPrecond (maternOneMatrix α x) Q_perp`. -/
theorem exactProjectedPrecond_maternOne_smul_nodes {n K d : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (Q_perp : Matrix (Fin n) (Fin K) ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    exactProjectedPrecond (maternOneMatrix (α / ρ) (fun j ↦ ρ • x j)) Q_perp =
      exactProjectedPrecond (maternOneMatrix α x) Q_perp := by
  rw [maternOneMatrix_smul_nodes α x hρ]

/-- Joint node–lengthscale invariance of `vecchiaProjectedPrecond (maternOneMatrix α x) σ Q_perp`.
-/
theorem vecchiaProjectedPrecond_maternOne_smul_nodes {n K d : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Finset (Fin n))
    (Q_perp : Matrix (Fin n) (Fin K) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    vecchiaProjectedPrecond (maternOneMatrix (α / ρ) (fun j ↦ ρ • x j)) σ Q_perp =
      vecchiaProjectedPrecond (maternOneMatrix α x) σ Q_perp := by
  rw [maternOneMatrix_smul_nodes α x hρ]

/-- **Joint domain-scaling and lengthscale-tuning invariance of the Matérn-1 and Vecchia
preconditioned TPS systems** under $x_j \mapsto \rho x_j$ and $\alpha \mapsto \alpha / \rho$. -/
theorem pcgCondNumber_maternOne_smul_nodes {n K d deg : ℕ} (hdeg : 1 ≤ deg) (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Finset (Fin n))
    {Q_perp : Matrix (Fin n) (Fin K) ℝ} (hperp : Q_perpᵀ * RadialBasis.polyEvalMatrix d deg x = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ ρ • x j) * Q_perp)
        (exactProjectedPrecond (maternOneMatrix (α / ρ) (fun j ↦ ρ • x j)) Q_perp) =
      pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)
        (exactProjectedPrecond (maternOneMatrix α x) Q_perp) ∧
    pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 (fun j ↦ ρ • x j) * Q_perp)
        (vecchiaProjectedPrecond (maternOneMatrix (α / ρ) (fun j ↦ ρ • x j)) σ Q_perp) =
      pcgCondNumber (Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp)
        (vecchiaProjectedPrecond (maternOneMatrix α x) σ Q_perp) := by
  rw [exactProjectedPrecond_maternOne_smul_nodes α x Q_perp hρ,
    vecchiaProjectedPrecond_maternOne_smul_nodes α x σ Q_perp hρ]
  exact ⟨pcgCondNumber_tps_smul_nodes hdeg hperp _ hρ,
    pcgCondNumber_tps_smul_nodes hdeg hperp _ hρ⟩

end MaternTPSAsymptotics

/-! ### 5. Concrete Non-Vacuity and Condition-Number Separation Witness -/

section Witness

open scoped Matrix.Norms.L2Operator

private def witnessLatEquiv : Fin 3 ≃ MvPolynomial.PrincipalLattice 2 1 where
  toFun := ![⟨fun _ ↦ 0, by simp⟩, ⟨![1, 0], by simp⟩, ⟨![0, 1], by simp⟩]
  invFun α := if α.1 0 = 1 then 1 else if α.1 1 = 1 then 2 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv α := by
    have hle := α.2; rw [Fin.sum_univ_two] at hle
    ext j; dsimp only
    split_ifs with h0 h1
    · have : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h0, this]
    · have : α.1 0 = 0 := by omega
      fin_cases j <;> simp [this, h1]
    · have h0' : α.1 0 = 0 := by omega
      have h1' : α.1 1 = 0 := by omega
      fin_cases j <;> simp [h0', h1']

private def witnessNodes5 : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![
  WithLp.toLp 2 ![-10, 3], WithLp.toLp 2 ![10, 3],
  WithLp.toLp 2 ![-10, -7], WithLp.toLp 2 ![10, -7], WithLp.toLp 2 ![0, 8]]

private def witnessSparseSets : Fin 5 → Finset (Fin 5) := ![∅, {0}, {1}, {2}, {3}]

private lemma witnessSparseSets_lt : ∀ j : Fin 5, ∀ i ∈ witnessSparseSets j, i < j :=
  fun j i hi ↦ by
    fin_cases j
    · simp [witnessSparseSets] at hi
    · change i ∈ ({0} : Finset (Fin 5)) at hi; rw [Finset.mem_singleton] at hi; subst hi; decide
    · change i ∈ ({1} : Finset (Fin 5)) at hi; rw [Finset.mem_singleton] at hi; subst hi; decide
    · change i ∈ ({2} : Finset (Fin 5)) at hi; rw [Finset.mem_singleton] at hi; subst hi; decide
    · change i ∈ ({3} : Finset (Fin 5)) at hi; rw [Finset.mem_singleton] at hi; subst hi; decide

private lemma witnessNodes5_injective : Function.Injective witnessNodes5 := by
  intro i j hij
  have h0 : witnessNodes5 i 0 = witnessNodes5 j 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 : witnessNodes5 i 1 = witnessNodes5 j 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> dsimp [witnessNodes5] at h0 h1 <;>
    first | (norm_num at h0; done) | (norm_num at h1; done) | rfl

private lemma witnessNodes5_unisolvent : RadialBasis.IsPolyUnisolventOn 2 1 witnessNodes5 := by
  rw [RadialBasis.isPolyUnisolventOn_iff]
  intro p hp hvan
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  have hsum_eq : ∀ z, (c.sum fun α r ↦ r • RadialBasis.euclideanMonomial 2 α.1) z =
      c (witnessLatEquiv 0) * RadialBasis.euclideanMonomial 2 (witnessLatEquiv 0).1 z +
      c (witnessLatEquiv 1) * RadialBasis.euclideanMonomial 2 (witnessLatEquiv 1).1 z +
      c (witnessLatEquiv 2) * RadialBasis.euclideanMonomial 2 (witnessLatEquiv 2).1 z := by
    intro z
    rw [Finsupp.sum, Finset.sum_apply, Finset.sum_subset (Finset.subset_univ c.support)
      (fun α _ hα ↦ by simp [Finsupp.notMem_support_iff.mp hα]),
      ← Equiv.sum_comp witnessLatEquiv, Fin.sum_univ_three]
    simp [smul_eq_mul, add_assoc]
  have hv0 := hvan 0; have hv1 := hvan 1; have hv2 := hvan 2
  rw [hsum_eq (witnessNodes5 0)] at hv0
  rw [hsum_eq (witnessNodes5 1)] at hv1; rw [hsum_eq (witnessNodes5 2)] at hv2
  have hx00 : witnessNodes5 0 0 = -10 := rfl; have hx01 : witnessNodes5 0 1 = 3 := rfl
  have hx10 : witnessNodes5 1 0 = 10 := rfl; have hx11 : witnessNodes5 1 1 = 3 := rfl
  have hx20 : witnessNodes5 2 0 = -10 := rfl; have hx21 : witnessNodes5 2 1 = -7 := rfl
  have e00 : (witnessLatEquiv 0).1 0 = 0 := rfl; have e01 : (witnessLatEquiv 0).1 1 = 0 := rfl
  have e10 : (witnessLatEquiv 1).1 0 = 1 := rfl; have e11 : (witnessLatEquiv 1).1 1 = 0 := rfl
  have e20 : (witnessLatEquiv 2).1 0 = 0 := rfl; have e21 : (witnessLatEquiv 2).1 1 = 1 := rfl
  simp only [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two,
    hx00, hx01, hx10, hx11, hx20, hx21, e00, e01, e10, e11, e20, e21] at hv0 hv1 hv2
  have hc0 : c (witnessLatEquiv 0) = 0 := by linarith
  have hc1 : c (witnessLatEquiv 1) = 0 := by linarith
  have hc2 : c (witnessLatEquiv 2) = 0 := by linarith
  ext z; rw [hsum_eq z, hc0, hc1, hc2]; simp

private lemma witnessNodes5_lift_vec {Q : Matrix (Fin 5) (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    {Q_perp : Matrix (Fin 5) (Fin 2) ℝ}
    (hqr : IsThinQRComplement
      ((RadialBasis.polyEvalMatrix 2 1 witnessNodes5).submatrix id witnessLatEquiv) Q R Q_perp)
    {q : Fin 5 → ℝ}
    (hqB : ((RadialBasis.polyEvalMatrix 2 1 witnessNodes5).submatrix id
      witnessLatEquiv)ᵀ *ᵥ q = 0) :
    let u : Fin 2 → ℝ := Q_perpᵀ *ᵥ q
    Q_perp *ᵥ u = q ∧ dotProduct u u = dotProduct q q ∧
      dotProduct u ((Q_perpᵀ * RadialBasis.phsKernelMatrix 2 witnessNodes5 * Q_perp) *ᵥ u) =
        dotProduct q (RadialBasis.phsKernelMatrix 2 witnessNodes5 *ᵥ q) := by
  intro u
  have hR_unit_T : IsUnit Rᵀ := by
    obtain ⟨v, hv⟩ := hqr.isUnit_r; subst hv
    exact ⟨⟨v.1ᵀ, v.2ᵀ, by rw [← Matrix.transpose_mul, v.4, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, v.3, Matrix.transpose_one]⟩, rfl⟩
  rcases hqr with ⟨hB, -, -, -, -, -, hcomp⟩
  have hQhq : Qᵀ *ᵥ q = 0 := by
    have hRT : Rᵀ *ᵥ (Qᵀ *ᵥ q) = 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hB]; exact hqB
    exact Matrix.mulVec_injective_iff_isUnit.mpr hR_unit_T
      (hRT.trans (Matrix.mulVec_zero Rᵀ).symm)
  have hQu : Q_perp *ᵥ u = q := by
    calc Q_perp *ᵥ u = Q *ᵥ (Qᵀ *ᵥ q) + Q_perp *ᵥ (Q_perpᵀ *ᵥ q) := by
          rw [hQhq, Matrix.mulVec_zero, zero_add]
      _ = (Q * Qᵀ + Q_perp * Q_perpᵀ) *ᵥ q := by
          rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = q := by rw [hcomp, Matrix.one_mulVec]
  have hu_dot : dotProduct u u = dotProduct q q := by
    have h1 : Q_perpᵀ *ᵥ q = q ᵥ* Q_perp := by
      rw [← Matrix.vecMul_transpose Q_perpᵀ q, Matrix.transpose_transpose]
    change dotProduct (Q_perpᵀ *ᵥ q) u = dotProduct q q
    rw [h1, ← Matrix.dotProduct_mulVec, hQu]
  exact ⟨hQu, hu_dot,
    by rw [← quadForm_mulVec Q_perp (RadialBasis.phsKernelMatrix 2 witnessNodes5) u, hQu]⟩

private lemma witness_log_bounds :
    2.2 < 5 * Real.log 5 - 8 * Real.log 2 ∧
      44 * Real.log 2 - 30 * Real.log 5 + 13 * Real.log 13 < 18 := by
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h98_lo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have h98_hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have h109_lo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  have h109_hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  have h87_hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
  have h9180_hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 91 / 80)
  have h54_eq : Real.log (5 / 4) = Real.log (9 / 8) + Real.log (10 / 9) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog5_eq : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = 2 ^ 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h138_eq : Real.log (13 / 8) =
      Real.log (5 / 4) + Real.log (8 / 7) + Real.log (91 / 80) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog13_eq : Real.log 13 = 3 * Real.log 2 + Real.log (13 / 8) := by
    rw [show (13 : ℝ) = 2 ^ 3 * (13 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  norm_num at h98_lo h98_hi h109_lo h109_hi h87_hi h9180_hi; exact ⟨by linarith, by linarith⟩

private lemma witness_tps_entry_eq (i j : Fin 5) :
    RadialBasis.phsKernelMatrix 2 witnessNodes5 i j =
      (‖witnessNodes5 i - witnessNodes5 j‖ ^ 2 / 2) *
        Real.log (‖witnessNodes5 i - witnessNodes5 j‖ ^ 2) := by
  rw [RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_def, ← tpsProfile_def,
    tpsProfile_eq]
  rcases eq_or_lt_of_le (norm_nonneg (witnessNodes5 i - witnessNodes5 j)) with hr0 | _
  · simp [← hr0]
  · rw [Real.log_pow, Nat.cast_ofNat]; ring

private lemma witness_norm_sq_eq (i j : Fin 5) :
    ‖witnessNodes5 i - witnessNodes5 j‖ ^ 2 =
      (witnessNodes5 i 0 - witnessNodes5 j 0) ^ 2 +
        (witnessNodes5 i 1 - witnessNodes5 j 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply]

private lemma integrableOn_exp_neg_sub_div {a : ℝ} (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-t - a / t)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t - a / t)) (Set.Ioi 0) := fun _ ht ↦
    ContinuousAt.continuousWithinAt (Real.continuous_exp.continuousAt.comp
      (continuousAt_id.neg.sub (continuousAt_const.div continuousAt_id (ne_of_gt ht))))
  refine (integrableOn_exp_neg_Ioi 0).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by linarith [div_nonneg ha ht.le])

private lemma maternOneMatrix_one_le_one {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) : maternOneMatrix 1 x i j ≤ 1 := by
  rw [maternOneMatrix_apply, maternOneKernel_def, maternOneProfile_def]
  split_ifs with h
  · exact le_rfl
  · have hr : 0 < ‖x i - x j‖ := lt_of_not_ge h
    rw [one_mul, mul_besselK1_eq_integral hr,
      show (fun t : ℝ ↦ Real.exp (-t - ‖x i - x j‖ ^ 2 / (4 * t))) =
        fun t : ℝ ↦ Real.exp (-t - (‖x i - x j‖ ^ 2 / 4) / t) from by ext t; congr 1; ring]
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - (‖x i - x j‖ ^ 2 / 4) / t)
        ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) :=
          MeasureTheory.setIntegral_mono_on (integrableOn_exp_neg_sub_div (by positivity))
            (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi fun t ht ↦
              Real.exp_le_exp.mpr (by linarith [div_nonneg (by positivity :
                0 ≤ ‖x i - x j‖ ^ 2 / 4) ht.le])
      _ = 1 := integral_exp_neg_Ioi_zero

private lemma witness_maternOne_entry_eq {i j : Fin 5} {r : ℝ} (hr0 : 0 < r)
    (hr : ‖witnessNodes5 i - witnessNodes5 j‖ = r) :
    maternOneMatrix 1 witnessNodes5 i j =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - (r ^ 2 / 4) / t) := by
  rw [maternOneMatrix_apply, maternOneKernel_def, maternOneProfile_def,
    ite_eq_right (not_le.mpr (hr ▸ hr0)), hr, one_mul, mul_besselK1_eq_integral hr0]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 1; ring

private lemma witness_maternOne_entry_gap :
    let Sigma := maternOneMatrix 1 witnessNodes5
    Sigma 0 1 * Sigma 1 2 < Sigma 0 2 := by
  intro Sigma
  have h01_norm : ‖witnessNodes5 0 - witnessNodes5 1‖ = 20 := by
    have hsq : ‖witnessNodes5 0 - witnessNodes5 1‖ ^ 2 = 20 ^ 2 := by
      rw [witness_norm_sq_eq]; simp [witnessNodes5]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
  have h02_norm : ‖witnessNodes5 0 - witnessNodes5 2‖ = 10 := by
    have hsq : ‖witnessNodes5 0 - witnessNodes5 2‖ ^ 2 = 10 ^ 2 := by
      rw [witness_norm_sq_eq]; simp [witnessNodes5]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
  have hSigma01 : Sigma 0 1 = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - 100 / t) := by
    simpa [Sigma, show (20 : ℝ) ^ 2 / 4 = 100 by norm_num] using
      witness_maternOne_entry_eq (by norm_num) h01_norm
  have hSigma02 : Sigma 0 2 = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - 25 / t) := by
    simpa [Sigma, show (10 : ℝ) ^ 2 / 4 = 25 by norm_num] using
      witness_maternOne_entry_eq (by norm_num) h02_norm
  have hSigma12_le := maternOneMatrix_one_le_one witnessNodes5 1 2
  have hSigma01_nn : 0 ≤ Sigma 0 1 :=
    hSigma01 ▸ MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hSigma01_int := integrableOn_exp_neg_sub_div (by norm_num : (0 : ℝ) ≤ 100)
  have hSigma01_le : Sigma 0 1 ≤ 23 * Real.exp (-20) := by
    rw [hSigma01, ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 22),
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hSigma01_int.mono_set Set.Ioc_subset_Ioi_self)
        (hSigma01_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    have hpart1 :
        ∫ t in Set.Ioc (0 : ℝ) 22, Real.exp (-t - 100 / t) ≤ 22 * Real.exp (-20) := by
      refine (MeasureTheory.setIntegral_mono_on (hSigma01_int.mono_set Set.Ioc_subset_Ioi_self)
        (MeasureTheory.integrableOn_const (C := Real.exp (-20)) (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun t ht ↦ Real.exp_le_exp.mpr ?_).trans_eq (by simp [smul_eq_mul])
      have hid : t + 100 / t = 20 + (t - 10) ^ 2 / t := by field_simp [ht.1.ne']; ring
      linarith [div_nonneg (sq_nonneg (t - 10)) ht.1.le]
    have hpart2 : ∫ t in Set.Ioi (22 : ℝ), Real.exp (-t - 100 / t) ≤ Real.exp (-20) := by
      refine (MeasureTheory.setIntegral_mono_on
        (hSigma01_int.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 22)))
        ((integrableOn_exp_neg_Ioi 0).mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 22)))
        measurableSet_Ioi fun t ht ↦ Real.exp_le_exp.mpr (by
          have ht0 : (0 : ℝ) < t := lt_trans (by norm_num) ht
          linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 100) ht0.le])).trans ?_
      simpa using (integral_exp_neg_Ioi (22 : ℝ)).trans_le (Real.exp_le_exp.mpr (by norm_num))
    linarith
  have hSigma02_int := integrableOn_exp_neg_sub_div (by norm_num : (0 : ℝ) ≤ 25)
  have hSigma02_ge : 2 * Real.exp (-12.25) ≤ Sigma 0 2 := by
    rw [hSigma02]
    have hsub : Set.Ioc (4 : ℝ) 6 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ lt_trans (by norm_num) ht.1
    refine le_trans ?_ (MeasureTheory.setIntegral_mono_set hSigma02_int
      (MeasureTheory.ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hsub.eventuallySubset)
    refine le_trans (by simp [smul_eq_mul]; norm_num) (MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (C := Real.exp (-49 / 4)) (hs := measure_Ioc_lt_top.ne))
      (hSigma02_int.mono_set hsub) measurableSet_Ioc fun t ht ↦ Real.exp_le_exp.mpr ?_)
    have h1 : t ≤ 6 := ht.2
    have h2 : 25 / t ≤ 25 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht.1.le
    linarith
  have hexp_cmp : 23 * Real.exp (-20) < 2 * Real.exp (-12.25) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h32 : (32 : ℝ) ≤ Real.exp 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
        show (5 : ℝ) = ↑(5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ zero_le_two h2e 5
    calc 23 * Real.exp (-20) < 32 * Real.exp (-20) :=
          mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)
      _ ≤ Real.exp 5 * Real.exp (-20) := mul_le_mul_of_nonneg_right h32 (Real.exp_pos _).le
      _ = Real.exp (-15) := by rw [← Real.exp_add]; norm_num
      _ < 2 * Real.exp (-12.25) := by
          linarith [Real.exp_lt_exp.mpr (by norm_num : (-15 : ℝ) < -12.25),
            Real.exp_pos (-12.25)]
  calc Sigma 0 1 * Sigma 1 2 ≤ Sigma 0 1 * 1 := mul_le_mul_of_nonneg_left hSigma12_le hSigma01_nn
    _ = Sigma 0 1 := mul_one _
    _ ≤ 23 * Real.exp (-20) := hSigma01_le
    _ < 2 * Real.exp (-12.25) := hexp_cmp
    _ ≤ Sigma 0 2 := hSigma02_ge

private lemma witness_projected_cond_gt_one {Q : Matrix (Fin 5) (Fin 3) ℝ}
    {R : Matrix (Fin 3) (Fin 3) ℝ} {Q_perp : Matrix (Fin 5) (Fin 2) ℝ}
    (hqr : IsThinQRComplement
      ((RadialBasis.polyEvalMatrix 2 1 witnessNodes5).submatrix id witnessLatEquiv) Q R Q_perp) :
    1 < (posDef_projectedTpsMatrix le_rfl witnessNodes5_injective
      hqr.hasFullRowRank_q_perp_transpose
      (q_perp_transpose_mul_polyEvalMatrix_eq_zero witnessLatEquiv hqr)).spectralCond := by
  set hM_perp := posDef_projectedTpsMatrix le_rfl witnessNodes5_injective
    hqr.hasFullRowRank_q_perp_transpose
    (q_perp_transpose_mul_polyEvalMatrix_eq_zero witnessLatEquiv hqr)
  let q₀ : Fin 5 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2, 0]
  let q₁ : Fin 5 → ℝ := ![1 / 2, 1 / 2, -1 / 6, -1 / 6, -2 / 3]
  have hq₀_B : ((RadialBasis.polyEvalMatrix 2 1 witnessNodes5).submatrix id
      witnessLatEquiv)ᵀ *ᵥ q₀ = 0 := by
    ext s; fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, witnessLatEquiv,
      RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, witnessNodes5, q₀] <;> norm_num
  have hq₁_B : ((RadialBasis.polyEvalMatrix 2 1 witnessNodes5).submatrix id
      witnessLatEquiv)ᵀ *ᵥ q₁ = 0 := by
    ext s; fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, witnessLatEquiv,
      RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, witnessNodes5, q₁] <;> norm_num
  obtain ⟨-, hu₀_norm, hu₀_quad⟩ := witnessNodes5_lift_vec hqr hq₀_B
  obtain ⟨-, hu₁_norm, hu₁_quad⟩ := witnessNodes5_lift_vec hqr hq₁_B
  have hq₀_norm : dotProduct q₀ q₀ = 1 := by simp [dotProduct, Fin.sum_univ_five, q₀]; norm_num
  have hq₁_norm : dotProduct q₁ q₁ = 1 := by simp [dotProduct, Fin.sum_univ_five, q₁]; norm_num
  have h400 : Real.log 400 = 4 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (400 : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h100 : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h500 : Real.log 500 = 2 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have hq₀_val : dotProduct q₀ (RadialBasis.phsKernelMatrix 2 witnessNodes5 *ᵥ q₀) =
      250 * Real.log 5 - 400 * Real.log 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, witness_tps_entry_eq,
      witness_norm_sq_eq]
    simp only [witnessNodes5, q₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.toLp_apply]
    norm_num; rw [h400, h100, h500]; ring
  have hq₁_val : dotProduct q₁ (RadialBasis.phsKernelMatrix 2 witnessNodes5 *ᵥ q₁) =
      (2200 * Real.log 2 - 1500 * Real.log 5 + 650 * Real.log 13) / 9 := by
    have h125 : Real.log 125 = 3 * Real.log 5 := by
      rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h325 : Real.log 325 = 2 * Real.log 5 + Real.log 13 := by
      rw [show (325 : ℝ) = 5 ^ 2 * 13 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, witness_tps_entry_eq,
      witness_norm_sq_eq]
    simp only [witnessNodes5, q₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.toLp_apply]
    norm_num; rw [h400, h100, h500, h125, h325]; ring
  obtain ⟨hlog_lo, hlog_hi⟩ := witness_log_bounds
  have hmin_le : hM_perp.isHermitian.isSymm.minEigenvalue < 100 := by
    have hray := hM_perp.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (Q_perpᵀ *ᵥ q₁)
    rw [hu₁_norm, hq₁_norm, mul_one, hu₁_quad, hq₁_val] at hray; linarith
  have hmax_ge : 110 < hM_perp.isHermitian.isSymm.maxEigenvalue := by
    have hray := hM_perp.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul (Q_perpᵀ *ᵥ q₀)
    rw [hu₀_norm, hq₀_norm, mul_one, hu₀_quad, hq₀_val] at hray; linarith
  rw [Matrix.PosDef.spectralCond_def, one_lt_div hM_perp.isSymm_minEigenvalue_pos]; linarith

private lemma witness_sparse_vecchia_gap :
    let Sigma := maternOneMatrix 1 witnessNodes5
    1 < ((exactInvCholesky Sigma)⁻¹ * vecchiaInvCholesky Sigma witnessSparseSets).l2CondNumber := by
  intro Sigma
  have hSigma : Sigma.PosDef := posDef_maternOneMatrix zero_lt_one witnessNodes5_injective
  let U := vecchiaInvCholesky Sigma witnessSparseSets; let Z := (exactInvCholesky Sigma)⁻¹ * U
  have hU_unit := isUnit_vecchiaInvCholesky hSigma witnessSparseSets_lt
  have hTinv_unit : IsUnit (exactInvCholesky Sigma)⁻¹ := by
    obtain ⟨u, hu⟩ := isUnit_exactInvCholesky hSigma
    exact ⟨u⁻¹, (Matrix.inv_eq_right_inv
      (by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one])).symm⟩
  have hZ_unit := hTinv_unit.mul hU_unit
  refine lt_of_le_of_ne (Matrix.one_le_l2CondNumber hZ_unit) (fun heq ↦ ?_)
  let G : Matrix (Fin 5) (Fin 5) ℝ := Uᵀ * Sigma * U
  have hG_eq : G = Zᵀ * Z := by
    have hSigma_eq : Sigma = (exactInvCholesky Sigma)ᵀ⁻¹ * (exactInvCholesky Sigma)⁻¹ := by
      rw [← Matrix.mul_inv_rev, ← inv_eq_exactInvCholesky_mul_transpose hSigma,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit)]
    dsimp only [G, Z]; rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    conv_lhs => rw [hSigma_eq]
    simp only [Matrix.mul_assoc]
  have hG_pd : G.PosDef := hG_eq ▸ Matrix.posDef_transpose_mul_self_of_isUnit hZ_unit
  have hG_cond : hG_pd.spectralCond = 1 := by
    rw [PosDef.spectralCond_eq_l2CondNumber hG_pd, hG_eq, l2CondNumber_transpose_mul_self Z,
      ← heq, one_pow]
  have hG_quad : ∀ v : Fin 5 → ℝ,
      dotProduct v (G *ᵥ v) = hG_pd.isHermitian.isSymm.minEigenvalue * dotProduct v v := by
    have heig :
        hG_pd.isHermitian.isSymm.maxEigenvalue = hG_pd.isHermitian.isSymm.minEigenvalue := by
      rw [Matrix.PosDef.spectralCond_def,
        div_eq_one_iff_eq hG_pd.isSymm_minEigenvalue_pos.ne'] at hG_cond; exact hG_cond
    exact fun v ↦ le_antisymm
      (heig ▸ hG_pd.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v)
      (hG_pd.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v)
  have hG_diag0 : G 0 0 = 1 :=
    diag_vecchiaInvCholesky_transpose_mul_mul hSigma witnessSparseSets_lt 0
  have hμ1 : hG_pd.isHermitian.isSymm.minEigenvalue = 1 := by
    have h0 := hG_quad (Pi.single 0 1)
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, hG_diag0] at h0; exact h0.symm
  have hG02_zero : G 0 2 = 0 := by
    have h02 := hG_quad (Pi.single 0 1 + Pi.single 2 1)
    have h0 := hG_quad (Pi.single 0 1); have h2 := hG_quad (Pi.single 2 1)
    have hsym : G 2 0 = G 0 2 := (hG_pd.isHermitian.isSymm.apply 2 0).symm
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, hμ1, hsym] at h02 h0 h2; linarith
  have hc2_pos := vecchiaCondVariance_pos hSigma (witnessSparseSets_lt 2)
  have hSigma_diag : ∀ k : Fin 5, Sigma k k = 1 := fun k ↦ by
    simp [Sigma, maternOneMatrix_apply, maternOneKernel_self]
  have hsub1 : principalSubmatrix Sigma (witnessSparseSets 2) = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    change a ∈ ({1} : Finset (Fin 5)) at ha; change b ∈ ({1} : Finset (Fin 5)) at hb
    rw [Finset.mem_singleton] at ha hb; subst ha hb; simp [principalSubmatrix_apply, hSigma_diag 1]
  have hw2 : vecchiaWeights Sigma witnessSparseSets 2 ⟨1, by simp [witnessSparseSets]⟩ =
      Sigma 1 2 := by rw [vecchiaWeights_def, hsub1, inv_one, Matrix.one_mulVec]
  have hempty : IsEmpty (witnessSparseSets 0) := ⟨fun ⟨_, h⟩ ↦ by simp [witnessSparseSets] at h⟩
  have hcv0 : vecchiaCondVariance Sigma witnessSparseSets 0 = 1 := by
    simp [vecchiaCondVariance_def, hSigma_diag 0]
  have hcol0 : ∀ a : Fin 5, U a 0 = if a = 0 then 1 else 0 := fun a ↦ by
    fin_cases a; · simp [U, vecchiaInvCholesky_def, hcv0]
    all_goals simp [U, vecchiaInvCholesky_def, witnessSparseSets]
  have hcol2 : ∀ b : Fin 5, U b 2 =
      if b = 2 then (Real.sqrt (vecchiaCondVariance Sigma witnessSparseSets 2))⁻¹
      else if b = 1 then
        -(Real.sqrt (vecchiaCondVariance Sigma witnessSparseSets 2))⁻¹ * Sigma 1 2
      else 0 := fun b ↦ by
    fin_cases b
    · simp [U, vecchiaInvCholesky_def, witnessSparseSets]
    · simpa [U, vecchiaInvCholesky_def, witnessSparseSets] using Or.inl hw2
    · simp [U, vecchiaInvCholesky_def]
    · simp [U, vecchiaInvCholesky_def, witnessSparseSets]
    · simp [U, vecchiaInvCholesky_def, witnessSparseSets]
  have hG02_eq : G 0 2 = (Real.sqrt (vecchiaCondVariance Sigma witnessSparseSets 2))⁻¹ *
      (Sigma 0 2 - Sigma 0 1 * Sigma 1 2) := by
    simp [G, Matrix.mul_apply, Fin.sum_univ_five, hcol0, hcol2]; ring
  linarith [mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc2_pos))
    (sub_pos.mpr witness_maternOne_entry_gap)]

/-- **Concrete non-vacuity and condition-number separation witness**: on the 5-node unisolvent 2D
configuration `witnessNodes5` (`K = 5 - 3 = 2`), with $\Sigma = \mathrm{maternOneMatrix}\ 1\ x$:
1. $M_\perp$, $P_{\mathrm{exact}}$, and $P_{\mathrm{Vecchia}}$ are strictly positive definite;
2. The projected TPS matrix has nontrivial condition number $1 < \kappa_2(M_\perp)$;
3. At `σ = prefixIndices`, $P_{\mathrm{Vecchia}} = P_{\mathrm{exact}}$ and
   $\kappa_2(U^{-1} \tilde{U}) = 1$;
4. For nearest-neighbor $\sigma_{\mathrm{sparse}} = ![\emptyset, \{0\}, \{1\}, \{2\}, \{3\}]$,
   there is a strict approximation gap $1 < \kappa_2(U^{-1} \tilde{U})$. -/
theorem exists_projected_pcgCondNumber_witness :
    ∃ (x : Fin 5 → EuclideanSpace ℝ (Fin 2)) (e : Fin 3 ≃ MvPolynomial.PrincipalLattice 2 1)
      (Q : Matrix (Fin 5) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
      (Q_perp : Matrix (Fin 5) (Fin 2) ℝ) (hx : Function.Injective x)
      (hqr : IsThinQRComplement ((RadialBasis.polyEvalMatrix 2 1 x).submatrix id e) Q R Q_perp),
      RadialBasis.IsPolyUnisolventOn 2 1 x ∧
      let Sigma := maternOneMatrix 1 x
      let M_perp := Q_perpᵀ * RadialBasis.phsKernelMatrix 2 x * Q_perp
      let P_exact := exactProjectedPrecond Sigma Q_perp
      let σ_sparse : Fin 5 → Finset (Fin 5) := ![∅, {0}, {1}, {2}, {3}]
      let P_vecchia := vecchiaProjectedPrecond Sigma σ_sparse Q_perp
      M_perp.PosDef ∧ P_exact.PosDef ∧ P_vecchia.PosDef ∧
        1 < (posDef_projectedTpsMatrix le_rfl hx hqr.hasFullRowRank_q_perp_transpose
          (q_perp_transpose_mul_polyEvalMatrix_eq_zero e hqr)).spectralCond ∧
        vecchiaProjectedPrecond Sigma prefixIndices Q_perp = P_exact ∧
        ((exactInvCholesky Sigma)⁻¹ * vecchiaInvCholesky Sigma prefixIndices).l2CondNumber = 1 ∧
        1 < ((exactInvCholesky Sigma)⁻¹ * vecchiaInvCholesky Sigma σ_sparse).l2CondNumber ∧
        pcgCondNumber M_perp P_vecchia ≤ pcgCondNumber M_perp P_exact *
          ((exactInvCholesky Sigma)⁻¹ * vecchiaInvCholesky Sigma σ_sparse).l2CondNumber ^ 2 := by
  obtain ⟨Q, R, Q_perp, hqr⟩ :=
    exists_isThinQRComplement_polyEvalMatrix witnessLatEquiv witnessNodes5_unisolvent
  have hQp := hqr.hasFullRowRank_q_perp_transpose
  have hSigma := posDef_maternOneMatrix zero_lt_one witnessNodes5_injective
  have hM_perp := posDef_projectedTpsMatrix le_rfl witnessNodes5_injective
    hQp (q_perp_transpose_mul_polyEvalMatrix_eq_zero witnessLatEquiv hqr)
  have hP_exact := posDef_exactProjectedPrecond hSigma hQp
  have hP_vecchia := posDef_vecchiaProjectedPrecond hSigma witnessSparseSets_lt hQp
  have hprefix_cond : ((exactInvCholesky (maternOneMatrix 1 witnessNodes5))⁻¹ *
      vecchiaInvCholesky (maternOneMatrix 1 witnessNodes5) prefixIndices).l2CondNumber = 1 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_exactInvCholesky hSigma)
    rw [vecchiaInvCholesky_prefixIndices_eq, Matrix.nonsing_inv_mul _ hdet,
      Matrix.l2CondNumber_one]
  exact ⟨witnessNodes5, witnessLatEquiv, Q, R, Q_perp, witnessNodes5_injective,
    hqr, witnessNodes5_unisolvent, hM_perp, hP_exact, hP_vecchia,
    witness_projected_cond_gt_one hqr, vecchiaProjectedPrecond_prefixIndices_eq hSigma Q_perp,
    hprefix_cond, witness_sparse_vecchia_gap, (pcgCondNumber_projected_maternOne_le le_rfl
      zero_lt_one witnessNodes5_injective witnessLatEquiv hqr
      witnessSparseSets_lt).2.2.2⟩

end Witness
end Papers.arxiv_2608_11462
