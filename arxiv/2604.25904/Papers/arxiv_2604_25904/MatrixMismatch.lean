module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Herz, Daniel Durstewitz, Georgia
   Koppe, "Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching
   Surrogates for Chaotic Dynamics", arXiv:2604.25904 (v1), https://arxiv.org/abs/2604.25904v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.LouisIdentity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2604_25904.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrix-Aware Curvature Mismatch Diagnostics and Anisotropic Geometry Coexistence

Per-step observed information scaling, trace-based local curvature gap, symmetrized adaptive ridge
stabilization, ridge-stabilized log-determinant volume gap, whitened generalized curvature
eigenproblem, log-ratio eigenvalue quantiles, top-`k` sensitive-subspace overlap, and coexistence
of positive trace inflation with negative log-determinant gap, majority direction-wise shrinkage,
and orthogonal leading eigenspaces for `arXiv:2604.25904v1` under standard Lean axioms.

## Main declarations

* `perStepObsInfo`, `curvatureGap`, `curvatureGap_eq_logb_perStepObsInfo`, `curvatureGap_pos_iff`,
  `curvatureGap_switchingCode_pos_of_score_ne`: per-step observed information and curvature gap.
* `mismatchRidge`, `mismatchRidge_pos`, `ridgeSymm`, `posDef_ridgeSymm`,
  `posDef_ridgeSymm_of_posSemidef`, `det_ridgeSymm_pos`, `isUnit_ridgeSymm`: ridge stabilization.
* `logDetGap`, `whitenedCurvatureMatrix`, `posDef_whitenedCurvatureMatrix`,
  `generalizedCurvatureEigenvalues`, `generalizedEigenvector`,
  `exists_generalizedEigenvectorBasis`, `logDetGap_eq_sum_logb_generalizedEigenvalues`:
  generalized curvature eigenproblem and spectral log-determinant decomposition.
* `sortedLogCurvatureRatios`, `monotone_sortedLogCurvatureRatios`,
  `sortedLogCurvatureRatios_pos_iff`, `sortedLogCurvatureRatios_neg_iff`,
  `card_gt_one_ge_of_sortedLogCurvatureRatios_pos`,
  `card_lt_one_ge_of_sortedLogCurvatureRatios_neg`: log-ratio quantiles and count bounds.
* `subspaceOverlap`, `subspaceOverlap_mem_Icc`, `subspaceOverlap_eq_zero_iff`,
  `subspaceOverlap_eq_one_iff`, `exists_anisotropic_curvature_mismatch`: subspace overlap and
  `10 × 10` anisotropic curvature mismatch coexistence witness.

## Source correspondence

* `eq:gap` (`paper_main.tex`), `eq:s:gQ_def`, `sec:s:matrix_mismatch`, `eq:gen_eig`
  (`paper_appendix.tex`): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25904

open Matrix PaperLib
open scoped MatrixOrder

/-! ### 1. Per-step observed information and local curvature gap -/

section CurvatureGap
variable {ι : Type*}
/-- Per-step observed information matrix `T⁻¹ • Iobs` normalized by trajectory length `T`. -/
noncomputable def perStepObsInfo (Iobs : Matrix ι ι ℝ) (T : ℕ) : Matrix ι ι ℝ := (T : ℝ)⁻¹ • Iobs
theorem perStepObsInfo_def (Iobs : Matrix ι ι ℝ) (T : ℕ) :
    perStepObsInfo Iobs T = (T : ℝ)⁻¹ • Iobs := by rfl
@[simp, grind =] theorem perStepObsInfo_apply (Iobs : Matrix ι ι ℝ) (T : ℕ) (i j : ι) :
    perStepObsInfo Iobs T i j = (T : ℝ)⁻¹ * Iobs i j := by rfl
/-- Trace of the per-step observed information matrix equals `Iobs.trace / T`. -/
@[simp, grind =] theorem trace_perStepObsInfo [Fintype ι] (Iobs : Matrix ι ι ℝ) (T : ℕ) :
    (perStepObsInfo Iobs T).trace = Iobs.trace / (T : ℝ) := by
  rw [perStepObsInfo_def, trace_smul, smul_eq_mul, inv_mul_eq_div]
/-- Local curvature gap `log₁₀ (T * tr(Iitf) / tr(Iobs))` in decades. -/
noncomputable def curvatureGap [Fintype ι] (Iitf Iobs : Matrix ι ι ℝ) (T : ℕ) : ℝ :=
  Real.logb 10 ((T : ℝ) * Iitf.trace / Iobs.trace)
theorem curvatureGap_def [Fintype ι] (Iitf Iobs : Matrix ι ι ℝ) (T : ℕ) :
    curvatureGap Iitf Iobs T = Real.logb 10 ((T : ℝ) * Iitf.trace / Iobs.trace) := by rfl
/-- Equivalence between trajectory-scaled and per-step forms of `curvatureGap` (`T > 0`). -/
theorem curvatureGap_eq_logb_perStepObsInfo [Fintype ι] (Iitf Iobs : Matrix ι ι ℝ) {T : ℕ}
    (hT : 0 < T) :
    curvatureGap Iitf Iobs T = Real.logb 10 (Iitf.trace / (perStepObsInfo Iobs T).trace) := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [curvatureGap_def, trace_perStepObsInfo, ← mul_div_mul_left Iitf.trace _ hT0,
    mul_div_cancel₀ _ hT0]
/-- Sign criterion: `curvatureGap > 0` iff per-step observed trace is below ITF trace. -/
@[simp, grind =] theorem curvatureGap_pos_iff [Fintype ι] {Iitf Iobs : Matrix ι ι ℝ} {T : ℕ}
    (hT : 0 < T) (hItf : 0 < Iitf.trace) (hObs : 0 < Iobs.trace) :
    0 < curvatureGap Iitf Iobs T ↔ (perStepObsInfo Iobs T).trace < Iitf.trace := by
  rw [curvatureGap_eq_logb_perStepObsInfo Iitf Iobs hT]
  have hStep : 0 < (perStepObsInfo Iobs T).trace := by
    rw [trace_perStepObsInfo]; exact div_pos hObs (Nat.cast_pos.mpr hT)
  rw [Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) (div_pos hItf hStep), one_lt_div hStep]
/-- Under switching ambiguity across `SwitchingCode P` with distinct complete-data score vectors,
Louis' identity yields `0 < curvatureGap` whenever `Icomp.trace ≤ T * Iitf.trace`. -/
theorem curvatureGap_switchingCode_pos_of_score_ne [Fintype ι] [DecidableEq ι] {P T : ℕ}
    {q : (ι → ℝ) → SwitchingCode P → ℝ} {θ : ι → ℝ} {Iitf : Matrix ι ι ℝ} (hT : 0 < T)
    (hq : ∀ c, ContDiffAt ℝ 2 (fun θ' ↦ q θ' c) θ) (hq0 : ∀ c, 0 < q θ c)
    (hm : 0 < InformationTheory.marginalDensity q θ) {c₁ c₂ : SwitchingCode P}
    (hc₁ : 0 < InformationTheory.latentPosteriorWeight q θ c₁)
    (hc₂ : 0 < InformationTheory.latentPosteriorWeight q θ c₂)
    (hne : InformationTheory.logDensityScoreVec (fun θ' ↦ q θ' c₁) θ ≠
      InformationTheory.logDensityScoreVec (fun θ' ↦ q θ' c₂) θ)
    (hObsPos : 0 < (InformationTheory.observedInfoMatrix
      (InformationTheory.marginalDensity q) θ).trace)
    (hItfDom : (InformationTheory.expectedCompleteInfoMatrix q θ).trace ≤ (T : ℝ) * Iitf.trace) :
    0 < curvatureGap Iitf
      (InformationTheory.observedInfoMatrix (InformationTheory.marginalDensity q) θ) T := by
  have hlt := InformationTheory.trace_observedInfoMatrix_marginal_lt_of_ne hq hq0 hm hc₁ hc₂ hne
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hItfPos : 0 < Iitf.trace :=
    (mul_pos_iff_of_pos_left hTpos).mp (lt_of_lt_of_le (lt_trans hObsPos hlt) hItfDom)
  rw [curvatureGap_pos_iff hT hItfPos hObsPos, trace_perStepObsInfo, div_lt_iff₀ hTpos, mul_comm]
  exact lt_of_lt_of_le hlt hItfDom
end CurvatureGap

/-! ### 2. Symmetrized adaptive ridge stabilization -/

section RidgeStabilization
variable {ι : Type*}
/-- Adaptive ridge regularization scale `ε * (tr(IobsStep) + tr(Iitf)) / (2 * card ι)`. -/
noncomputable def mismatchRidge [Fintype ι] (ε : ℝ) (IobsStep Iitf : Matrix ι ι ℝ) : ℝ :=
  ε * (IobsStep.trace + Iitf.trace) / (2 * (Fintype.card ι : ℝ))
theorem mismatchRidge_def [Fintype ι] (ε : ℝ) (IobsStep Iitf : Matrix ι ι ℝ) :
    mismatchRidge ε IobsStep Iitf =
      ε * (IobsStep.trace + Iitf.trace) / (2 * (Fintype.card ι : ℝ)) := by rfl
/-- Positivity of `mismatchRidge` on a nonempty index type when `ε > 0` and trace sum is `> 0`. -/
theorem mismatchRidge_pos [Fintype ι] [Nonempty ι] {ε : ℝ} {IobsStep Iitf : Matrix ι ι ℝ}
    (hε : 0 < ε) (htr : 0 < IobsStep.trace + Iitf.trace) :
    0 < mismatchRidge ε IobsStep Iitf := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [mismatchRidge_def]; exact div_pos (mul_pos hε htr) (by linarith)
/-- Symmetrized ridge-stabilized matrix `(1 / 2) • (A + Aᵀ) + μ • 1`. -/
noncomputable def ridgeSymm [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ) : Matrix ι ι ℝ :=
  (2⁻¹ : ℝ) • (A + Aᵀ) + μ • (1 : Matrix ι ι ℝ)
theorem ridgeSymm_def [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ) :
    ridgeSymm A μ = (2⁻¹ : ℝ) • (A + Aᵀ) + μ • (1 : Matrix ι ι ℝ) := by rfl
@[simp, grind =] theorem ridgeSymm_apply [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ) (i j : ι) :
    ridgeSymm A μ i j = 2⁻¹ * (A i j + A j i) + μ * (if i = j then 1 else 0) := by
  rw [ridgeSymm_def, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
/-- Every ridge-symmetrized matrix `ridgeSymm A μ` is symmetric. -/
theorem isSymm_ridgeSymm [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ) : (ridgeSymm A μ).IsSymm := by
  rw [IsSymm, ridgeSymm_def, transpose_add, transpose_smul, transpose_add, transpose_transpose,
    add_comm Aᵀ A, transpose_smul, transpose_one]
@[simp] theorem transpose_ridgeSymm [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ) :
    (ridgeSymm A μ)ᵀ = ridgeSymm A μ := isSymm_ridgeSymm A μ
/-- When `A` is already symmetric, `ridgeSymm A μ` reduces to `A + μ • 1`. -/
theorem ridgeSymm_of_isSymm [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (μ : ℝ) :
    ridgeSymm A μ = A + μ • (1 : Matrix ι ι ℝ) := by
  rw [ridgeSymm_def, hA.eq, ← two_smul ℝ A, smul_smul]; norm_num
/-- Strict positive definiteness of `ridgeSymm A μ` when `(A + Aᵀ).PosSemidef` and `μ > 0`. -/
theorem posDef_ridgeSymm [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ}
    (hSym : (A + Aᵀ).PosSemidef) (hμ : 0 < μ) : (ridgeSymm A μ).PosDef := by
  rw [ridgeSymm_def]
  exact PosDef.posSemidef_add (hSym.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)) (PosDef.one.smul hμ)
/-- Strict positive definiteness of `ridgeSymm A μ` for `A.PosSemidef` and `μ > 0`. -/
theorem posDef_ridgeSymm_of_posSemidef [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ}
    (hA : A.PosSemidef) (hμ : 0 < μ) : (ridgeSymm A μ).PosDef :=
  posDef_ridgeSymm (hA.add hA.transpose) hμ
/-- Strict determinant positivity of `ridgeSymm A μ` when `(A + Aᵀ).PosSemidef` and `μ > 0`. -/
theorem det_ridgeSymm_pos [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ}
    (hSym : (A + Aᵀ).PosSemidef) (hμ : 0 < μ) : 0 < (ridgeSymm A μ).det :=
  (posDef_ridgeSymm hSym hμ).det_pos
/-- Invertibility of `ridgeSymm A μ` when `(A + Aᵀ).PosSemidef` and `μ > 0`. -/
theorem isUnit_ridgeSymm [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ}
    (hSym : (A + Aᵀ).PosSemidef) (hμ : 0 < μ) : IsUnit (ridgeSymm A μ) :=
  (posDef_ridgeSymm hSym hμ).isUnit
end RidgeStabilization

/-! ### 3. Log-determinant gap, whitened curvature operator, and generalized eigenproblem -/

section GeneralizedEigenproblem
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Log-determinant curvature volume gap `(log det(Amu) - log det(Bmu)) / log 10` in decades. -/
noncomputable def logDetGap (Amu Bmu : Matrix ι ι ℝ) : ℝ :=
  (Real.log Amu.det - Real.log Bmu.det) / Real.log 10
theorem logDetGap_def (Amu Bmu : Matrix ι ι ℝ) :
    logDetGap Amu Bmu = (Real.log Amu.det - Real.log Bmu.det) / Real.log 10 := by rfl
/-- Base-10 logarithm ratio form of `logDetGap` when both determinants are strictly positive. -/
theorem logDetGap_eq_logb_div {Amu Bmu : Matrix ι ι ℝ} (hA : 0 < Amu.det) (hB : 0 < Bmu.det) :
    logDetGap Amu Bmu = Real.logb 10 (Amu.det / Bmu.det) := by
  rw [logDetGap_def, ← Real.log_div hA.ne' hB.ne', Real.log_div_log]
/-- Symmetric whitened curvature-ratio matrix `Bmu^{-1/2} * Amu * Bmu^{-1/2}`. -/
noncomputable def whitenedCurvatureMatrix (Amu Bmu : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt Bmu⁻¹ * Amu * CFC.sqrt Bmu⁻¹
theorem whitenedCurvatureMatrix_def (Amu Bmu : Matrix ι ι ℝ) :
    whitenedCurvatureMatrix Amu Bmu = CFC.sqrt Bmu⁻¹ * Amu * CFC.sqrt Bmu⁻¹ := by rfl
/-- The whitened curvature matrix is Hermitian (symmetric) whenever `Amu` is Hermitian. -/
theorem isHermitian_whitenedCurvatureMatrix {Amu : Matrix ι ι ℝ} (hA : Amu.IsHermitian)
    (Bmu : Matrix ι ι ℝ) : (whitenedCurvatureMatrix Amu Bmu).IsHermitian := by
  rw [whitenedCurvatureMatrix_def]; exact Matrix.isHermitian_sqrt_mul_mul_sqrt Bmu⁻¹ hA
private lemma sqrt_inv_mul_self {Bmu : Matrix ι ι ℝ} (hB : Bmu.PosDef) :
    CFC.sqrt Bmu⁻¹ * CFC.sqrt Bmu⁻¹ = Bmu⁻¹ := by
  have hS : (CFC.sqrt Bmu⁻¹).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Bmu⁻¹)
  have htr := hB.inv.posSemidef.sqrt_mul_transpose_sqrt
  rwa [← conjTranspose_eq_transpose_of_trivial, hS.isHermitian.eq] at htr
private lemma posDef_sqrt_inv {Bmu : Matrix ι ι ℝ} (hB : Bmu.PosDef) :
    (CFC.sqrt Bmu⁻¹).PosDef := by
  have hS : (CFC.sqrt Bmu⁻¹).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Bmu⁻¹)
  refine hS.posDef_iff_det_ne_zero.mpr fun h0 ↦ hB.inv.det_pos.ne' ?_
  rw [← sqrt_inv_mul_self hB, det_mul, h0, zero_mul]
private lemma sqrt_inv_mul_mul_sqrt_inv {Bmu : Matrix ι ι ℝ} (hB : Bmu.PosDef) :
    CFC.sqrt Bmu⁻¹ * Bmu * CFC.sqrt Bmu⁻¹ = 1 := by
  have hdet : IsUnit Bmu.det := (isUnit_iff_isUnit_det Bmu).mp hB.isUnit
  apply (posDef_sqrt_inv hB).isUnit.mul_left_cancel
  calc CFC.sqrt Bmu⁻¹ * (CFC.sqrt Bmu⁻¹ * Bmu * CFC.sqrt Bmu⁻¹)
      = ((CFC.sqrt Bmu⁻¹ * CFC.sqrt Bmu⁻¹) * Bmu) * CFC.sqrt Bmu⁻¹ := by simp [Matrix.mul_assoc]
    _ = CFC.sqrt Bmu⁻¹ * 1 := by
          rw [sqrt_inv_mul_self hB, nonsing_inv_mul Bmu hdet, Matrix.one_mul, Matrix.mul_one]
/-- Positive definiteness of `whitenedCurvatureMatrix Amu Bmu` when `Amu` and `Bmu` are SPD. -/
theorem posDef_whitenedCurvatureMatrix {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) : (whitenedCurvatureMatrix Amu Bmu).PosDef := by
  have hS := posDef_sqrt_inv hB
  have hconj := hA.conjTranspose_mul_mul_same hS.mulVec_injective
  rwa [hS.isHermitian.eq, ← whitenedCurvatureMatrix_def] at hconj
/-- Generalized curvature eigenvalues `γ_i` of `(Amu, Bmu)` via the whitened matrix spectrum. -/
noncomputable def generalizedCurvatureEigenvalues {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) : ι → ℝ := (posDef_whitenedCurvatureMatrix hA hB).1.eigenvalues
theorem generalizedCurvatureEigenvalues_def {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) : generalizedCurvatureEigenvalues hA hB =
      (posDef_whitenedCurvatureMatrix hA hB).1.eigenvalues := by rfl
/-- Strict positivity of every generalized curvature eigenvalue `γ_i > 0`. -/
theorem generalizedCurvatureEigenvalues_pos {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) (i : ι) : 0 < generalizedCurvatureEigenvalues hA hB i :=
  (posDef_whitenedCurvatureMatrix hA hB).eigenvalues_pos i
/-- Generalized eigenvector `u_i = Bmu^{-1/2} v_i` associated with `γ_i`. -/
noncomputable def generalizedEigenvector {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) (i : ι) : ι → ℝ :=
  CFC.sqrt Bmu⁻¹ *ᵥ ⇑((posDef_whitenedCurvatureMatrix hA hB).1.eigenvectorBasis i)
theorem generalizedEigenvector_def {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef) (hB : Bmu.PosDef)
    (i : ι) : generalizedEigenvector hA hB i =
      CFC.sqrt Bmu⁻¹ *ᵥ ⇑((posDef_whitenedCurvatureMatrix hA hB).1.eigenvectorBasis i) := by rfl
/-- `Bmu`-orthonormality of the generalized eigenvectors `u_i`. -/
theorem generalizedEigenvector_dotProduct_mulVec {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) (i j : ι) :
    generalizedEigenvector hA hB i ⬝ᵥ (Bmu *ᵥ generalizedEigenvector hA hB j) =
      if i = j then 1 else 0 := by
  let hW := (posDef_whitenedCurvatureMatrix hA hB).1
  let v : ι → (ι → ℝ) := fun k ↦ ⇑(hW.eigenvectorBasis k)
  have hSt : (CFC.sqrt Bmu⁻¹)ᵀ = CFC.sqrt Bmu⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial, (posDef_sqrt_inv hB).isHermitian.eq]
  change (CFC.sqrt Bmu⁻¹ *ᵥ v i) ⬝ᵥ (Bmu *ᵥ (CFC.sqrt Bmu⁻¹ *ᵥ v j)) = _
  rw [← vecMul_transpose, ← dotProduct_mulVec, hSt, mulVec_mulVec, mulVec_mulVec,
    sqrt_inv_mul_mul_sqrt_inv hB, one_mulVec]
  have horth := orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal i j
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
/-- Generalized eigenvalue equation `Amu *ᵥ u_i = γ_i • (Bmu *ᵥ u_i)`. -/
theorem mulVec_generalizedEigenvector {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) (i : ι) : Amu *ᵥ generalizedEigenvector hA hB i =
      generalizedCurvatureEigenvalues hA hB i • (Bmu *ᵥ generalizedEigenvector hA hB i) := by
  let v : ι → (ι → ℝ) := fun k ↦ ⇑((posDef_whitenedCurvatureMatrix hA hB).1.eigenvectorBasis k)
  have heig : whitenedCurvatureMatrix Amu Bmu *ᵥ v i =
      generalizedCurvatureEigenvalues hA hB i • v i :=
    (posDef_whitenedCurvatureMatrix hA hB).1.mulVec_eigenvectorBasis i
  rw [whitenedCurvatureMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec] at heig
  apply (posDef_sqrt_inv hB).mulVec_injective
  change CFC.sqrt Bmu⁻¹ *ᵥ (Amu *ᵥ (CFC.sqrt Bmu⁻¹ *ᵥ v i)) =
    CFC.sqrt Bmu⁻¹ *ᵥ (generalizedCurvatureEigenvalues hA hB i • (Bmu *ᵥ (CFC.sqrt Bmu⁻¹ *ᵥ v i)))
  rw [heig, mulVec_smul, mulVec_mulVec, mulVec_mulVec, sqrt_inv_mul_mul_sqrt_inv hB, one_mulVec]
/-- Existence of a `Bmu`-orthonormal basis solving both `Amu *ᵥ u_i = γ_i • (Bmu *ᵥ u_i)` and
`(Bmu⁻¹ * Amu) *ᵥ u_i = γ_i • u_i`. -/
theorem exists_generalizedEigenvectorBasis {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) : ∃ u : ι → (ι → ℝ),
      (∀ i j : ι, u i ⬝ᵥ (Bmu *ᵥ u j) = if i = j then 1 else 0) ∧ (∀ i : ι, u i ≠ 0) ∧
      (∀ i : ι, Amu *ᵥ u i = generalizedCurvatureEigenvalues hA hB i • (Bmu *ᵥ u i)) ∧
      (∀ i : ι, (Bmu⁻¹ * Amu) *ᵥ u i = generalizedCurvatureEigenvalues hA hB i • u i) := by
  refine ⟨generalizedEigenvector hA hB, generalizedEigenvector_dotProduct_mulVec hA hB,
    fun i h0 ↦ ?_, mulVec_generalizedEigenvector hA hB, fun i ↦ ?_⟩
  · have h1 := generalizedEigenvector_dotProduct_mulVec hA hB i i; simp [h0] at h1
  · have hdet : IsUnit Bmu.det := (isUnit_iff_isUnit_det Bmu).mp hB.isUnit
    rw [← mulVec_mulVec, mulVec_generalizedEigenvector hA hB i, mulVec_smul, mulVec_mulVec,
      nonsing_inv_mul Bmu hdet, one_mulVec]
/-- Spectral log-determinant identity `logDetGap Amu Bmu = ∑ i, log₁₀ γ_i`. -/
theorem logDetGap_eq_sum_logb_generalizedEigenvalues {Amu Bmu : Matrix ι ι ℝ} (hA : Amu.PosDef)
    (hB : Bmu.PosDef) :
    logDetGap Amu Bmu = ∑ i : ι, Real.logb 10 (generalizedCurvatureEigenvalues hA hB i) := by
  have hW_det : (whitenedCurvatureMatrix Amu Bmu).det = Amu.det / Bmu.det := by
    calc (whitenedCurvatureMatrix Amu Bmu).det
        = ((CFC.sqrt Bmu⁻¹).det * (CFC.sqrt Bmu⁻¹).det) * Amu.det := by
            rw [whitenedCurvatureMatrix_def, det_mul, det_mul]; ring
      _ = (Bmu⁻¹).det * Amu.det := by rw [← det_mul, sqrt_inv_mul_self hB]
      _ = Amu.det / Bmu.det := by rw [det_nonsing_inv, Ring.inverse_eq_inv, div_eq_inv_mul]
  have hprod : Amu.det / Bmu.det = ∏ i : ι, generalizedCurvatureEigenvalues hA hB i := by
    simpa [hW_det, generalizedCurvatureEigenvalues_def] using
      (posDef_whitenedCurvatureMatrix hA hB).1.det_eq_prod_eigenvalues
  rw [logDetGap_eq_logb_div hA.det_pos hB.det_pos, hprod, ← Real.log_div_log,
    Real.log_prod fun i _ ↦ (generalizedCurvatureEigenvalues_pos hA hB i).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ Real.log_div_log
end GeneralizedEigenproblem

section Quantiles
variable {p : ℕ} {Amu Bmu : Matrix (Fin p) (Fin p) ℝ}
/-- Ascending order statistics of the direction-wise log-curvature ratios `log₁₀ γ_i`. -/
noncomputable def sortedLogCurvatureRatios (hA : Amu.PosDef) (hB : Bmu.PosDef) : Fin p → ℝ :=
  (fun i ↦ Real.logb 10 (generalizedCurvatureEigenvalues hA hB i)) ∘
    Tuple.sort (fun i ↦ Real.logb 10 (generalizedCurvatureEigenvalues hA hB i))
theorem sortedLogCurvatureRatios_def (hA : Amu.PosDef) (hB : Bmu.PosDef) :
    sortedLogCurvatureRatios hA hB =
      (fun i ↦ Real.logb 10 (generalizedCurvatureEigenvalues hA hB i)) ∘
        Tuple.sort (fun i ↦ Real.logb 10 (generalizedCurvatureEigenvalues hA hB i)) := by rfl
@[simp, grind =] theorem sortedLogCurvatureRatios_apply (hA : Amu.PosDef) (hB : Bmu.PosDef)
    (k : Fin p) : sortedLogCurvatureRatios hA hB k =
      Real.logb 10 (generalizedCurvatureEigenvalues hA hB
        (Tuple.sort (fun i ↦ Real.logb 10 (generalizedCurvatureEigenvalues hA hB i)) k)) := by rfl
/-- Monotonicity of the sorted log-curvature ratio quantiles. -/
theorem monotone_sortedLogCurvatureRatios (hA : Amu.PosDef) (hB : Bmu.PosDef) :
    Monotone (sortedLogCurvatureRatios hA hB) := Tuple.monotone_sort _
private lemma card_filter_sortedLogCurvatureRatios (hA : Amu.PosDef) (hB : Bmu.PosDef)
    (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i : Fin p, P (Real.logb 10 (generalizedCurvatureEigenvalues hA hB i)) ↔
      Q (generalizedCurvatureEigenvalues hA hB i)) :
    (Finset.univ.filter fun j : Fin p ↦ P (sortedLogCurvatureRatios hA hB j)).card =
      (Finset.univ.filter fun i : Fin p ↦ Q (generalizedCurvatureEigenvalues hA hB i)).card := by
  let σ := Tuple.sort (fun i ↦ Real.logb 10 (generalizedCurvatureEigenvalues hA hB i))
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    fun i hi ↦ ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      sortedLogCurvatureRatios_apply] at hj ⊢; exact (hPQ (σ j)).mp hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      sortedLogCurvatureRatios_apply] at hi ⊢
    change P (Real.logb 10 (generalizedCurvatureEigenvalues hA hB (σ (σ.symm i))))
    rw [σ.apply_symm_apply]; exact (hPQ i).mpr hi
/-- Exact characterization of `sortedLogCurvatureRatios hA hB k < 0` via count of `γ_i < 1`. -/
theorem sortedLogCurvatureRatios_neg_iff (hA : Amu.PosDef) (hB : Bmu.PosDef)
    (k : Fin p) : sortedLogCurvatureRatios hA hB k < 0 ↔ k.val + 1 ≤
      (Finset.univ.filter fun i : Fin p ↦ generalizedCurvatureEigenvalues hA hB i < 1).card := by
  classical
  have hlt := (Tuple.lt_card_lt_iff_apply_lt_of_monotone (a := (0 : ℝ)) (j := k)
    (monotone_sortedLogCurvatureRatios hA hB)).symm
  have hcard := card_filter_sortedLogCurvatureRatios hA hB (· < 0) (· < 1) fun i ↦
    Real.logb_neg_iff (by norm_num : (1 : ℝ) < 10) (generalizedCurvatureEigenvalues_pos hA hB i)
  rw [hlt, hcard]; omega
/-- Exact characterization of `0 < sortedLogCurvatureRatios hA hB k` via count of `1 < γ_i`. -/
theorem sortedLogCurvatureRatios_pos_iff (hA : Amu.PosDef) (hB : Bmu.PosDef)
    (k : Fin p) : 0 < sortedLogCurvatureRatios hA hB k ↔ p - k.val ≤
      (Finset.univ.filter fun i : Fin p ↦ 1 < generalizedCurvatureEigenvalues hA hB i).card := by
  classical
  have hle := (Tuple.lt_card_le_iff_apply_le_of_monotone (a := (0 : ℝ)) (j := k)
    (monotone_sortedLogCurvatureRatios hA hB)).symm
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin p))) (fun j ↦ 0 < sortedLogCurvatureRatios hA hB j)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hsum
  have hcard := card_filter_sortedLogCurvatureRatios hA hB (0 < ·) (1 < ·) fun i ↦
    Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) (generalizedCurvatureEigenvalues_pos hA hB i)
  have hklt : k.val < p := k.isLt
  rw [← not_le, hle]; omega
/-- If `0 < sortedLogCurvatureRatios hA hB k`, at least `p - k` generalized eigenvalues `> 1`. -/
theorem card_gt_one_ge_of_sortedLogCurvatureRatios_pos {hA : Amu.PosDef} {hB : Bmu.PosDef}
    {k : Fin p} (hk : 0 < sortedLogCurvatureRatios hA hB k) : p - k.val ≤
      (Finset.univ.filter fun i : Fin p ↦ 1 < generalizedCurvatureEigenvalues hA hB i).card :=
  (sortedLogCurvatureRatios_pos_iff hA hB k).mp hk
/-- If `sortedLogCurvatureRatios hA hB k < 0`, at least `k + 1` generalized eigenvalues `< 1`. -/
theorem card_lt_one_ge_of_sortedLogCurvatureRatios_neg {hA : Amu.PosDef} {hB : Bmu.PosDef}
    {k : Fin p} (hk : sortedLogCurvatureRatios hA hB k < 0) : k.val + 1 ≤
      (Finset.univ.filter fun i : Fin p ↦ generalizedCurvatureEigenvalues hA hB i < 1).card :=
  (sortedLogCurvatureRatios_neg_iff hA hB k).mp hk
end Quantiles

/-! ### 4. Top-`k` sensitive-subspace overlap -/

section SubspaceOverlap
variable {p k : ℕ}
/-- Top-`k` sensitive-subspace overlap `k⁻¹ * ∑ i, ∑ j, (Uitfᵀ * Uobs)_{i, j} ^ 2`. -/
noncomputable def subspaceOverlap (Uitf Uobs : Matrix (Fin p) (Fin k) ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, (Uitfᵀ * Uobs) i j ^ 2
theorem subspaceOverlap_def (Uitf Uobs : Matrix (Fin p) (Fin k) ℝ) :
    subspaceOverlap Uitf Uobs =
      (k : ℝ)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, (Uitfᵀ * Uobs) i j ^ 2 := by rfl
private lemma sum_sq_eq_trace_transpose_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, M i j ^ 2) = (Mᵀ * M).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, ← sq]
  exact Finset.sum_comm
private lemma eq_zero_of_sum_sq_eq_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (h : (∑ i : Fin m, ∑ j : Fin n, M i j ^ 2) = 0) : M = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
  ext i j; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))
/-- Symmetry of `subspaceOverlap` under swapping the two `k`-frames. -/
theorem subspaceOverlap_comm (Uitf Uobs : Matrix (Fin p) (Fin k) ℝ) :
    subspaceOverlap Uitf Uobs = subspaceOverlap Uobs Uitf := by
  rw [subspaceOverlap_def, subspaceOverlap_def, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← transpose_apply (Uitfᵀ * Uobs) j i, transpose_mul, transpose_transpose]
/-- Trace representation `k⁻¹ * tr((Uitfᵀ * Uobs)ᵀ * (Uitfᵀ * Uobs))` of `subspaceOverlap`. -/
theorem subspaceOverlap_eq_trace (Uitf Uobs : Matrix (Fin p) (Fin k) ℝ) :
    subspaceOverlap Uitf Uobs = (k : ℝ)⁻¹ * ((Uitfᵀ * Uobs)ᵀ * (Uitfᵀ * Uobs)).trace := by
  rw [subspaceOverlap_def, sum_sq_eq_trace_transpose_mul]
private lemma frobenius_sq_add_proj_compl_sq {Uitf Uobs : Matrix (Fin p) (Fin k) ℝ}
    (hItf : Uitfᵀ * Uitf = 1) (hObs : Uobsᵀ * Uobs = 1) :
    (∑ i : Fin k, ∑ j : Fin k, (Uitfᵀ * Uobs) i j ^ 2) + (∑ l : Fin p, ∑ j : Fin k,
      (((1 : Matrix (Fin p) (Fin p) ℝ) - Uitf * Uitfᵀ) * Uobs) l j ^ 2) = (k : ℝ) := by
  let Q : Matrix (Fin p) (Fin p) ℝ := 1 - Uitf * Uitfᵀ
  have hQt : Qᵀ = Q := by simp [Q, transpose_sub, transpose_mul]
  have hQidem : Q * Q = Q := by
    have hP2 : (Uitf * Uitfᵀ) * (Uitf * Uitfᵀ) = Uitf * Uitfᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uitfᵀ, hItf, Matrix.one_mul]
    dsimp [Q]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP2, sub_self, sub_zero]
  have hmat : (Q * Uobs)ᵀ * (Q * Uobs) =
      (1 : Matrix (Fin k) (Fin k) ℝ) - (Uitfᵀ * Uobs)ᵀ * (Uitfᵀ * Uobs) := by
    calc (Q * Uobs)ᵀ * (Q * Uobs)
        = Uobsᵀ * (Q * Q) * Uobs := by simp only [transpose_mul, hQt, Matrix.mul_assoc]
      _ = Uobsᵀ * (1 - Uitf * Uitfᵀ) * Uobs := by rw [hQidem]
      _ = 1 - (Uitfᵀ * Uobs)ᵀ * (Uitfᵀ * Uobs) := by
            simp [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, hObs]
  have htr : ((Q * Uobs)ᵀ * (Q * Uobs)).trace =
      (k : ℝ) - ((Uitfᵀ * Uobs)ᵀ * (Uitfᵀ * Uobs)).trace := by
    rw [hmat, trace_sub, trace_one, Fintype.card_fin]
  rw [sum_sq_eq_trace_transpose_mul (Uitfᵀ * Uobs), sum_sq_eq_trace_transpose_mul (Q * Uobs)]
  linarith
/-- For orthonormal `k`-frames (`k > 0`), `subspaceOverlap Uitf Uobs` lies in `[0, 1]`. -/
theorem subspaceOverlap_mem_Icc {Uitf Uobs : Matrix (Fin p) (Fin k) ℝ} (hk : 0 < k)
    (hItf : Uitfᵀ * Uitf = 1) (hObs : Uobsᵀ * Uobs = 1) :
    subspaceOverlap Uitf Uobs ∈ Set.Icc 0 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨mul_nonneg (inv_nonneg.mpr hk_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
  have hid := frobenius_sq_add_proj_compl_sq hItf hObs
  have hrem : 0 ≤ ∑ l : Fin p, ∑ j : Fin k,
      (((1 : Matrix (Fin p) (Fin p) ℝ) - Uitf * Uitfᵀ) * Uobs) l j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [subspaceOverlap_def]
  exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk_pos.le)).trans_eq
    (inv_mul_cancel₀ hk_pos.ne')
/-- `subspaceOverlap = 0` (`k > 0`) iff the cross-Gram matrix `Uitfᵀ * Uobs` vanishes. -/
@[simp, grind =] theorem subspaceOverlap_eq_zero_iff {Uitf Uobs : Matrix (Fin p) (Fin k) ℝ}
    (hk : 0 < k) : subspaceOverlap Uitf Uobs = 0 ↔ Uitfᵀ * Uobs = 0 := by
  have hk0 : (k : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
  let C : Matrix (Fin k) (Fin k) ℝ := Uitfᵀ * Uobs
  change subspaceOverlap Uitf Uobs = 0 ↔ C = 0; rw [subspaceOverlap_def]
  change (k : ℝ)⁻¹ * (∑ i : Fin k, ∑ j : Fin k, C i j ^ 2) = 0 ↔ C = 0
  rw [mul_eq_zero_iff_left hk0]; exact ⟨eq_zero_of_sum_sq_eq_zero, fun h0 ↦ by simp [h0]⟩
/-- For orthonormal `k`-frames (`k > 0`), `subspaceOverlap = 1` iff projectors coincide. -/
@[simp, grind =] theorem subspaceOverlap_eq_one_iff {Uitf Uobs : Matrix (Fin p) (Fin k) ℝ}
    (hk : 0 < k) (hItf : Uitfᵀ * Uitf = 1) (hObs : Uobsᵀ * Uobs = 1) :
    subspaceOverlap Uitf Uobs = 1 ↔ Uitf * Uitfᵀ = Uobs * Uobsᵀ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hproj : ∀ {A B : Matrix (Fin p) (Fin k) ℝ},
      Aᵀ * A = 1 → Bᵀ * B = 1 → subspaceOverlap A B = 1 → B = A * Aᵀ * B := by
    intro A B hA hB hov
    have hid := frobenius_sq_add_proj_compl_sq hA hB
    rw [subspaceOverlap_def, inv_mul_eq_one₀ hk_ne] at hov
    let R : Matrix (Fin p) (Fin k) ℝ := ((1 : Matrix (Fin p) (Fin p) ℝ) - A * Aᵀ) * B
    have hR0 : R = 0 := eq_zero_of_sum_sq_eq_zero (by dsimp [R]; linarith)
    dsimp [R] at hR0; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hR0
  refine ⟨fun hov ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : Uobs = Uitf * Uitfᵀ * Uobs := hproj hItf hObs hov
    have h2 : Uitf = Uobs * Uobsᵀ * Uitf :=
      hproj hObs hItf ((subspaceOverlap_comm Uobs Uitf).trans hov)
    have hP1 : Uobs * Uobsᵀ = (Uitf * Uitfᵀ) * (Uobs * Uobsᵀ) := by
      nth_rw 1 [h1]; rw [Matrix.mul_assoc]
    have hP2 : Uitf * Uitfᵀ = (Uobs * Uobsᵀ) * (Uitf * Uitfᵀ) := by
      nth_rw 1 [h2]; rw [Matrix.mul_assoc]
    calc Uitf * Uitfᵀ = (Uobs * Uobsᵀ) * (Uitf * Uitfᵀ) := hP2
      _ = ((Uitf * Uitfᵀ) * (Uobs * Uobsᵀ))ᵀ := by simp [transpose_mul, Matrix.mul_assoc]
      _ = (Uobs * Uobsᵀ)ᵀ := by rw [← hP1]
      _ = Uobs * Uobsᵀ := by simp [transpose_mul]
  · have hrem : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uitf * Uitfᵀ) * Uobs = 0 := by
      rw [heq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hObs, Matrix.mul_one, sub_self]
    have hid := frobenius_sq_add_proj_compl_sq hItf hObs
    have hsum0 : (∑ l : Fin p, ∑ j : Fin k,
        (((1 : Matrix (Fin p) (Fin p) ℝ) - Uitf * Uitfᵀ) * Uobs) l j ^ 2) = 0 := by simp [hrem]
    rw [hsum0, add_zero] at hid; rw [subspaceOverlap_def, hid, inv_mul_cancel₀ hk_ne]
end SubspaceOverlap

/-! ### 5. Coexistence of trace inflation, volume shrinkage, and orthogonal leading eigenspaces -/

section AnisotropicCoexistence
private noncomputable def witnessDiagItf : Fin 10 → ℝ := fun i ↦ if i = 0 then 100 else 1 / 10
private def witnessDiagObs : Fin 10 → ℝ := fun i ↦ if i = 1 then 4 else 1
private noncomputable def witnessSqrtInvObs : Fin 10 → ℝ := fun i ↦ if i = 1 then 1 / 2 else 1
private noncomputable def witnessWhitenedDiag : Fin 10 → ℝ :=
  fun i ↦ witnessSqrtInvObs i * witnessDiagItf i * witnessSqrtInvObs i
private lemma sqrt_inv_witnessObs :
    CFC.sqrt (diagonal witnessDiagObs)⁻¹ = diagonal witnessSqrtInvObs := by
  have hObs_pd : (diagonal witnessDiagObs).PosDef :=
    PosDef.diagonal fun i ↦ by dsimp [witnessDiagObs]; split_ifs <;> norm_num
  have hS_psd : (diagonal witnessSqrtInvObs).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by dsimp [witnessSqrtInvObs]; split_ifs <;> norm_num
  apply (CFC.sqrt_eq_iff (diagonal witnessDiagObs)⁻¹ (diagonal witnessSqrtInvObs)
    hObs_pd.inv.posSemidef.nonneg hS_psd.nonneg).mpr
  apply hObs_pd.isUnit.mul_left_cancel
  have hdet : IsUnit (diagonal witnessDiagObs).det := (isUnit_iff_isUnit_det _).mp hObs_pd.isUnit
  rw [mul_nonsing_inv _ hdet, diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext i j; simp only [diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; dsimp [witnessDiagObs, witnessSqrtInvObs]; split_ifs <;> norm_num
  · rfl
private lemma dotProduct_diagonal_mulVec_le {d : Fin 10 → ℝ} {c : ℝ} (hd : ∀ i, d i ≤ c)
    (v : Fin 10 → ℝ) : v ⬝ᵥ (diagonal d *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hd i, sq_nonneg (v i)]
/-- Concrete `10 × 10` symmetric positive-definite matrices `Iitf` and `IobsStep` and orthonormal
unique leading eigenvector frames `Uitf, Uobs ∈ ℝ^{10 × 1}` simultaneously exhibiting positive
trace curvature gap, negative log-determinant gap, negative 90th-percentile log-ratio (`9` of `10`
generalized eigenvalues `< 1`), and orthogonal leading eigenspaces (`subspaceOverlap = 0`). -/
theorem exists_anisotropic_curvature_mismatch :
    ∃ (Iitf IobsStep : Matrix (Fin 10) (Fin 10) ℝ) (hItf : Iitf.PosDef) (hObs : IobsStep.PosDef)
      (Uitf Uobs : Matrix (Fin 10) (Fin 1) ℝ) (eigItf eigObs : ℝ),
      Uitfᵀ * Uitf = 1 ∧ Uobsᵀ * Uobs = 1 ∧
      0 < curvatureGap Iitf IobsStep 1 ∧ logDetGap Iitf IobsStep < 0 ∧
      sortedLogCurvatureRatios hItf hObs ⟨8, by omega⟩ < 0 ∧
      9 ≤ (Finset.univ.filter fun i : Fin 10 ↦
        generalizedCurvatureEigenvalues hItf hObs i < 1).card ∧
      Iitf *ᵥ (fun r ↦ Uitf r 0) = eigItf • (fun r ↦ Uitf r 0) ∧
      (∀ v : Fin 10 → ℝ, v ⬝ᵥ (Iitf *ᵥ v) ≤ eigItf * (v ⬝ᵥ v)) ∧
      IobsStep *ᵥ (fun r ↦ Uobs r 0) = eigObs • (fun r ↦ Uobs r 0) ∧
      (∀ v : Fin 10 → ℝ, v ⬝ᵥ (IobsStep *ᵥ v) ≤ eigObs * (v ⬝ᵥ v)) ∧
      subspaceOverlap Uitf Uobs = 0 := by
  let Iitf : Matrix (Fin 10) (Fin 10) ℝ := diagonal witnessDiagItf
  let IobsStep : Matrix (Fin 10) (Fin 10) ℝ := diagonal witnessDiagObs
  have hItf : Iitf.PosDef := PosDef.diagonal fun i ↦ by
    dsimp [witnessDiagItf]; split_ifs <;> norm_num
  have hObs : IobsStep.PosDef := PosDef.diagonal fun i ↦ by
    dsimp [witnessDiagObs]; split_ifs <;> norm_num
  let Uitf : Matrix (Fin 10) (Fin 1) ℝ := of fun r _ ↦ if r = 0 then 1 else 0
  let Uobs : Matrix (Fin 10) (Fin 1) ℝ := of fun r _ ↦ if r = 1 then 1 else 0
  have hUitf : Uitfᵀ * Uitf = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Uitf, Matrix.mul_apply]
  have hUobs : Uobsᵀ * Uobs = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Uobs, Matrix.mul_apply]
  have htrItf : Iitf.trace = 1009 / 10 := by
    simp only [Iitf, trace_diagonal, Fin.sum_univ_succ, witnessDiagItf]; norm_num
  have htrObs : IobsStep.trace = 13 := by
    simp only [IobsStep, trace_diagonal, Fin.sum_univ_succ, witnessDiagObs]; norm_num
  have hgap : 0 < curvatureGap Iitf IobsStep 1 := by
    rw [curvatureGap_pos_iff Nat.one_pos (by linarith) (by linarith), trace_perStepObsInfo]
    linarith
  have hdetItf : Iitf.det = (1 / 10000000 : ℝ) := by
    simp only [Iitf, det_diagonal, Fin.prod_univ_succ, witnessDiagItf]; norm_num
  have hdetObs : IobsStep.det = 4 := by
    simp only [IobsStep, det_diagonal, Fin.prod_univ_succ, witnessDiagObs]; norm_num
  have hlogdet : logDetGap Iitf IobsStep < 0 := by
    rw [logDetGap_eq_logb_div hItf.det_pos hObs.det_pos, hdetItf, hdetObs]
    exact Real.logb_neg (by norm_num : (1 : ℝ) < 10) (by norm_num) (by norm_num)
  have hW_eq : whitenedCurvatureMatrix Iitf IobsStep = diagonal witnessWhitenedDiag := by
    rw [whitenedCurvatureMatrix_def, sqrt_inv_witnessObs, diagonal_mul_diagonal,
      diagonal_mul_diagonal]; rfl
  have hroots : Multiset.map (generalizedCurvatureEigenvalues hItf hObs) Finset.univ.val =
      Multiset.map witnessWhitenedDiag Finset.univ.val := by
    have hr1 := (posDef_whitenedCurvatureMatrix hItf hObs).1.roots_charpoly_eq_eigenvalues
    rw [RCLike.ofReal_real_eq_id, Function.id_comp] at hr1
    change (whitenedCurvatureMatrix Iitf IobsStep).charpoly.roots =
      Multiset.map (generalizedCurvatureEigenvalues hItf hObs) Finset.univ.val at hr1
    rw [hW_eq, charpoly_diagonal] at hr1; rw [← hr1]
    change (Multiset.map ((fun a ↦ Polynomial.X - Polynomial.C a) ∘ witnessWhitenedDiag)
      Finset.univ.val).prod.roots = _
    rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  have hcard9 : 9 ≤ (Finset.univ.filter fun i : Fin 10 ↦
      generalizedCurvatureEigenvalues hItf hObs i < 1).card := by
    classical
    have key : ∀ φ : Fin 10 → ℝ, (Finset.univ.filter fun i ↦ φ i < 1).card =
        ((Multiset.map φ Finset.univ.val).filter (· < 1)).card := fun φ ↦ by
      simp only [Finset.card_def, Finset.filter_val]
      change (Multiset.filter ((· < (1 : ℝ)) ∘ φ) Finset.univ.val).card = _
      rw [← Multiset.card_map φ, ← Multiset.filter_map]
    rw [key, hroots, ← key]
    have hset : (Finset.univ.filter fun i : Fin 10 ↦ witnessWhitenedDiag i < 1) =
        Finset.univ.erase 0 := by
      ext i
      fin_cases i <;> simp [witnessWhitenedDiag, witnessSqrtInvObs, witnessDiagItf] <;> norm_num
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
  refine ⟨Iitf, IobsStep, hItf, hObs, Uitf, Uobs, 100, 4, hUitf, hUobs, hgap, hlogdet,
    (sortedLogCurvatureRatios_neg_iff hItf hObs ⟨8, by omega⟩).mpr hcard9, hcard9, ?_,
    dotProduct_diagonal_mulVec_le fun i ↦ by dsimp [witnessDiagItf]; split_ifs <;> norm_num, ?_,
    dotProduct_diagonal_mulVec_le fun i ↦ by dsimp [witnessDiagObs]; split_ifs <;> norm_num, ?_⟩
  · ext r; rw [Pi.smul_apply, smul_eq_mul]; simp only [Iitf, Uitf, mulVec_diagonal, of_apply]
    fin_cases r <;> simp [witnessDiagItf]
  · ext r; rw [Pi.smul_apply, smul_eq_mul]; simp only [IobsStep, Uobs, mulVec_diagonal, of_apply]
    fin_cases r <;> simp [witnessDiagObs]
  · rw [subspaceOverlap_eq_zero_iff Nat.one_pos]
    ext i j; fin_cases i; fin_cases j; simp [Uitf, Uobs, Matrix.mul_apply]
end AnisotropicCoexistence

end Papers.arxiv_2604_25904
