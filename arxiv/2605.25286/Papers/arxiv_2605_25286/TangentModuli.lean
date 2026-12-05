module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import Papers.arxiv_2605_25286.StressTransfer
public import Papers.arxiv_2605_25286.VariationalForm

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Perturbation-Based Forward-Difference Tangent Moduli and Voigt Symmetry Projection

Formalization of Miehe's deformation-gradient perturbation scheme, forward-difference material
tangent moduli, six-perturbation Voigt column assembly, analytical tangent convergence, the
St. Venant--Kirchhoff finite-step error benchmark, and major-and-minor Hooke symmetry projection
from A. Neelakandan, K. Albe, and B. Eidel, *Atomistic-Continuum Coupling by Homogenization*
(`arXiv:2605.25286v1`), Subsection 3.3 and Appendix C, proved under standard Lean axioms:

1. **Miehe deformation-gradient perturbation**: `basisOuterSymm`, `perturbationDeltaF`, and
   `perturbedDeformationGrad`, with exact dyadic outer-product form, `(k, l)` symmetry, values at
   `δ = 0`, and uniform orientation preservation `det > 0` for small `|δ|`.
2. **Exact Cauchy--Green increment and tangent contraction**: exact pull-back cancellation,
   linearized right Cauchy--Green increment, nonlinear `O(δ²)` remainder, and minor-symmetric
   fourth-order contraction.
3. **Forward-difference tangent moduli, 6-column Voigt recovery, convergence, benchmark, and
   symmetry projection**: `fdTangentModuli`, minor symmetry, 6-perturbation Voigt column formula
   and unique 81-entry reconstruction, entrywise convergence `tendsto_fdTangentModuli`, exact
   St. Venant--Kirchhoff truncation error on `shearedDeformationFinThree`, and Hooke symmetry
   projectors `symmetrizeMinorTensor` and `symmetrizeHookeTensor`.

## Main declarations

- `basisOuterSymm`, `perturbationDeltaF`, `inv_transpose_mul_basisOuterSymm_eq_vecMulVec`,
  `perturbationDeltaF_eq_vecMulVec`, `perturbedDeformationGrad`, `perturbationDeltaF_comm`,
  `perturbedDeformationGrad_comm`, `exists_pos_det_perturbedDeformationGrad_pos`.
- `transpose_mul_perturbationDeltaF`, `cauchyGreenIncrement_perturbationDeltaF`,
  `cauchyGreenIncrement_perturbationDeltaF_eq_infinitesimalStrain`,
  `greenLagrangeVar_perturbationDeltaF`,
  `greenLagrangeVar_perturbationDeltaF_eq_infinitesimalStrain`,
  `rightCauchyGreen_perturbedDeformationGrad_sub`,
  `applyMatrix_greenLagrangeVar_perturbationDeltaF_of_swap_right`,
  `applyMatrix_greenLagrangeVar_perturbationDeltaF`.
- `fdTangentModuli`, `fdTangentModuli_swap_right`, `hasMinorSymm_fdTangentModuli`,
  `hasMinorSymm_fdTangentModuli_pk2FromCauchy`, `voigtPerturbedStress`, `pairToVoigtIdx`,
  `voigtMatrixOfTensor_fdTangentModuli_col`, `fdTangentModuli_eq_voigt_of_isSymm`,
  `fdTangentModuli_unique_of_voigtVec_eq`.
- `hasDerivAt_perturbedStress`, `tendsto_fdTangentModuli`, `applyMatrixCLM`,
  `stVenantKirchhoffPK2`, `hasFDerivAt_stVenantKirchhoffPK2`,
  `fdTangentModuli_stVenantKirchhoffPK2_sub`,
  `stVenantKirchhoff_shearedDeformationFinThree_benchmark`.
- `symmetrizeMinorTensor`, `symmetrizeHookeTensor`, `isHookeTensor_symmetrizeHookeTensor`,
  `symmetrizeHookeTensor_eq_self_iff_isHookeTensor`,
  `voigtMatrixOfTensor_symmetrizeHookeTensor_fdTangentModuli`,
  `tendsto_symmetrizeHookeTensor_fdTangentModuli`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`), Subsection 3.3
  `\label{sec:tangent-moduli}` (`\label{eq:DeltaS-by-C}`, and Remark 1, lines 266--311):
  `basisOuterSymm`, `perturbationDeltaF`, `inv_transpose_mul_basisOuterSymm_eq_vecMulVec`,
  `perturbedDeformationGrad`, `exists_pos_det_perturbedDeformationGrad_pos`,
  `transpose_mul_perturbationDeltaF`, `cauchyGreenIncrement_perturbationDeltaF`,
  `greenLagrangeVar_perturbationDeltaF`, `rightCauchyGreen_perturbedDeformationGrad_sub`,
  `applyMatrix_greenLagrangeVar_perturbationDeltaF`, `fdTangentModuli`,
  `hasMinorSymm_fdTangentModuli`, `voigtPerturbedStress`,
  `voigtMatrixOfTensor_fdTangentModuli_col`, `fdTangentModuli_eq_voigt_of_isSymm`,
  `tendsto_fdTangentModuli`, `stVenantKirchhoffPK2`, `fdTangentModuli_stVenantKirchhoffPK2_sub`,
  `stVenantKirchhoff_shearedDeformationFinThree_benchmark`.
- `appendix_Data.tex` (`arXiv:2605.25286v1`), Appendix C,
  Algorithm 2 `\label{alg:newton_fem_ms}` (lines 278--309): `voigtPerturbedStress`,
  `symmetrizeMinorTensor`, `symmetrizeHookeTensor`, `isHookeTensor_symmetrizeHookeTensor`,
  `symmetrizeHookeTensor_eq_self_iff_isHookeTensor`,
  `tendsto_symmetrizeHookeTensor_fdTangentModuli`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_25286

open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

/-! ### 1. Miehe's Deformation-Gradient Perturbation -/

section MiehePerturbation

/-- Symmetrized standard basis dyad $\bm{e}_k \otimes \bm{e}_l + \bm{e}_l \otimes \bm{e}_k$. -/
def basisOuterSymm (k l : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single k l 1 + Matrix.single l k 1
theorem basisOuterSymm_def (k l : Fin 3) :
    basisOuterSymm k l = Matrix.single k l 1 + Matrix.single l k 1 := by rfl
@[simp, grind =] theorem basisOuterSymm_apply (k l i j : Fin 3) :
    basisOuterSymm k l i j =
      Matrix.single k l (1 : ℝ) i j + Matrix.single l k (1 : ℝ) i j := by rfl
/-- Symmetry of `basisOuterSymm k l` under swapping `(k, l)`. -/
theorem basisOuterSymm_comm (k l : Fin 3) : basisOuterSymm l k = basisOuterSymm k l :=
  add_comm _ _
/-- Transpose invariance `(basisOuterSymm k l)ᵀ = basisOuterSymm k l`. -/
@[simp, grind =] theorem basisOuterSymm_transpose (k l : Fin 3) :
    (basisOuterSymm k l)ᵀ = basisOuterSymm k l := by
  rw [basisOuterSymm_def, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
    add_comm, ← basisOuterSymm_def]
/-- `basisOuterSymm k l` is a symmetric `3 × 3` matrix. -/
theorem isSymm_basisOuterSymm (k l : Fin 3) : (basisOuterSymm k l).IsSymm :=
  basisOuterSymm_transpose k l

private lemma single_one_eq_vecMulVec (a b : Fin 3) :
    Matrix.single a b (1 : ℝ) = Matrix.vecMulVec (Pi.single a 1) (Pi.single b 1) := by
  ext i j; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- Representation of `basisOuterSymm k l` via `Matrix.vecMulVec` on standard basis vectors. -/
theorem basisOuterSymm_eq_vecMulVec (k l : Fin 3) :
    basisOuterSymm k l = Matrix.vecMulVec (Pi.single k 1) (Pi.single l 1) +
      Matrix.vecMulVec (Pi.single l 1) (Pi.single k 1) := by
  rw [basisOuterSymm_def, single_one_eq_vecMulVec, single_one_eq_vecMulVec]
/-- `basisOuterSymm k l` equals `2 • Matrix.infinitesimalStrain (Matrix.single k l 1)`. -/
theorem basisOuterSymm_eq_two_smul_infinitesimalStrain (k l : Fin 3) :
    basisOuterSymm k l = (2 : ℝ) • Matrix.infinitesimalStrain (Matrix.single k l 1) := by
  rw [Matrix.infinitesimalStrain_def, Matrix.transpose_single, smul_smul, ← basisOuterSymm_def]
  norm_num

private lemma mul_single_eq_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    A * Matrix.single a b 1 = Matrix.vecMulVec (A.mulVec (Pi.single a 1)) (Pi.single b 1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Pi.single_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- Componentwise dyadic outer-product expansion
$\bm{F}^{-\mathrm{T}}(\bm{e}_k \otimes \bm{e}_l + \bm{e}_l \otimes \bm{e}_k) =
(\bm{F}^{-\mathrm{T}}\bm{e}_k) \otimes \bm{e}_l +
(\bm{F}^{-\mathrm{T}}\bm{e}_l) \otimes \bm{e}_k$. -/
theorem inv_transpose_mul_basisOuterSymm_eq_vecMulVec
    (F : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    F⁻¹ᵀ * basisOuterSymm k l =
      Matrix.vecMulVec (F⁻¹ᵀ.mulVec (Pi.single k 1)) (Pi.single l 1) +
        Matrix.vecMulVec (F⁻¹ᵀ.mulVec (Pi.single l 1)) (Pi.single k 1) := by
  rw [basisOuterSymm_def, mul_add, mul_single_eq_vecMulVec, mul_single_eq_vecMulVec]

/-- Miehe's deformation-gradient perturbation increment
$\Delta\bm{F}^{(kl)} := \frac{\delta}{2}\,\bm{F}^{-\mathrm{T}}
(\bm{e}_k \otimes \bm{e}_l + \bm{e}_l \otimes \bm{e}_k)$. -/
noncomputable def perturbationDeltaF (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ := (δ / 2) • (F⁻¹ᵀ * basisOuterSymm k l)
theorem perturbationDeltaF_def (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    perturbationDeltaF F δ k l = (δ / 2) • (F⁻¹ᵀ * basisOuterSymm k l) := by rfl
@[simp, grind =] theorem perturbationDeltaF_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ)
    (k l i j : Fin 3) :
    perturbationDeltaF F δ k l i j = (δ / 2) * (F⁻¹ᵀ * basisOuterSymm k l) i j := by rfl
/-- Dyadic outer-product form of `perturbationDeltaF` on standard Lagrangian basis vectors. -/
theorem perturbationDeltaF_eq_vecMulVec (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    perturbationDeltaF F δ k l =
      (δ / 2) • (Matrix.vecMulVec (F⁻¹ᵀ.mulVec (Pi.single k 1)) (Pi.single l 1) +
        Matrix.vecMulVec (F⁻¹ᵀ.mulVec (Pi.single l 1)) (Pi.single k 1)) := by
  rw [perturbationDeltaF_def, inv_transpose_mul_basisOuterSymm_eq_vecMulVec]
/-- Homogeneity `perturbationDeltaF F δ k l = δ • perturbationDeltaF F 1 k l` in `δ`. -/
theorem perturbationDeltaF_eq_smul_one (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    perturbationDeltaF F δ k l = δ • perturbationDeltaF F 1 k l := by
  rw [perturbationDeltaF_def, perturbationDeltaF_def, smul_smul, div_eq_mul_one_div]

/-- Perturbed deformation gradient $\hat{\bm{F}}^{(kl)}(\bm{F}, \delta) :=
\bm{F} + \Delta\bm{F}^{(kl)}$. -/
noncomputable def perturbedDeformationGrad (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ := F + perturbationDeltaF F δ k l
theorem perturbedDeformationGrad_def (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    perturbedDeformationGrad F δ k l = F + perturbationDeltaF F δ k l := by rfl
@[simp, grind =] theorem perturbedDeformationGrad_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ)
    (k l i j : Fin 3) :
    perturbedDeformationGrad F δ k l i j =
      F i j + (δ / 2) * (F⁻¹ᵀ * basisOuterSymm k l) i j := by rfl
/-- Symmetry of `perturbationDeltaF` in `(k, l)`. -/
theorem perturbationDeltaF_comm (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    perturbationDeltaF F δ l k = perturbationDeltaF F δ k l := by
  rw [perturbationDeltaF_def, perturbationDeltaF_def, basisOuterSymm_comm]
/-- Symmetry of `perturbedDeformationGrad` in `(k, l)`. -/
theorem perturbedDeformationGrad_comm (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (k l : Fin 3) :
    perturbedDeformationGrad F δ l k = perturbedDeformationGrad F δ k l := by
  rw [perturbedDeformationGrad_def, perturbedDeformationGrad_def, perturbationDeltaF_comm]
@[simp, grind =] theorem perturbationDeltaF_zero (F : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    perturbationDeltaF F 0 k l = 0 := by simp [perturbationDeltaF_def]
@[simp, grind =] theorem perturbedDeformationGrad_zero (F : Matrix (Fin 3) (Fin 3) ℝ)
    (k l : Fin 3) : perturbedDeformationGrad F 0 k l = F := by simp [perturbedDeformationGrad_def]

/-- Uniform orientation-preservation stability: if `0 < F.det`, there exists `δ₀ > 0` such that
`0 < (perturbedDeformationGrad F δ k l).det` for all `|δ| < δ₀` and all `k l : Fin 3`. -/
theorem exists_pos_det_perturbedDeformationGrad_pos {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ → ∀ k l : Fin 3,
      0 < (perturbedDeformationGrad F δ k l).det := by
  have hmem : ∀ p : Fin 3 × Fin 3,
      {δ : ℝ | 0 < (perturbedDeformationGrad F δ p.1 p.2).det} ∈ 𝓝 (0 : ℝ) := fun p ↦ by
    have heq : (fun δ : ℝ ↦ perturbedDeformationGrad F δ p.1 p.2) =
        fun δ : ℝ ↦ F + δ • perturbationDeltaF F 1 p.1 p.2 :=
      funext fun δ ↦ by rw [perturbedDeformationGrad_def, perturbationDeltaF_eq_smul_one]
    have hcont : Continuous (fun δ : ℝ ↦ perturbedDeformationGrad F δ p.1 p.2) := by
      rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
    exact (hcont.matrix_det.isOpen_preimage (Set.Ioi 0) isOpen_Ioi).mem_nhds
      (by simpa only [Set.mem_preimage, Set.mem_Ioi, perturbedDeformationGrad_zero] using hF)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp (Filter.iInter_mem.mpr hmem)
  refine ⟨δ₀, hδ₀, fun δ hδ k l ↦ ?_⟩
  have hb : δ ∈ Metric.ball (0 : ℝ) δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hδ
  exact Set.mem_iInter.mp (hball hb) (k, l)

end MiehePerturbation

/-! ### 2. Exact Cauchy--Green Increment and Right-Minor-Symmetric Contraction -/

section CauchyGreenIncrement

/-- Exact factor cancellation `Fᵀ * perturbationDeltaF F δ k l = (δ / 2) • basisOuterSymm k l`
for invertible `F`. -/
theorem transpose_mul_perturbationDeltaF {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F)
    (δ : ℝ) (k l : Fin 3) :
    Fᵀ * perturbationDeltaF F δ k l = (δ / 2) • basisOuterSymm k l := by
  have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hTinv : Fᵀ * F⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul F hdet, Matrix.transpose_one]
  rw [perturbationDeltaF_def, Matrix.mul_smul, ← Matrix.mul_assoc, hTinv, Matrix.one_mul]

private lemma perturbationDeltaF_transpose_mul {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F)
    (δ : ℝ) (k l : Fin 3) :
    (perturbationDeltaF F δ k l)ᵀ * F = (δ / 2) • basisOuterSymm k l := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
    basisOuterSymm_transpose] using congrArg Matrix.transpose
      (transpose_mul_perturbationDeltaF hF δ k l)

/-- Linearized right Cauchy--Green increment `Fᵀ ΔF + ΔFᵀ F = δ • basisOuterSymm k l`. -/
theorem cauchyGreenIncrement_perturbationDeltaF {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F)
    (δ : ℝ) (k l : Fin 3) :
    Fᵀ * perturbationDeltaF F δ k l + (perturbationDeltaF F δ k l)ᵀ * F =
      δ • basisOuterSymm k l := by
  rw [transpose_mul_perturbationDeltaF hF, perturbationDeltaF_transpose_mul hF, ← add_smul]
  congr 1; ring
/-- Infinitesimal-strain form `(2 * δ) • Matrix.infinitesimalStrain (Matrix.single k l 1)` of the
linearized right Cauchy--Green increment. -/
theorem cauchyGreenIncrement_perturbationDeltaF_eq_infinitesimalStrain
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F) (δ : ℝ) (k l : Fin 3) :
    Fᵀ * perturbationDeltaF F δ k l + (perturbationDeltaF F δ k l)ᵀ * F =
      (2 * δ) • Matrix.infinitesimalStrain (Matrix.single k l 1) := by
  rw [cauchyGreenIncrement_perturbationDeltaF hF, basisOuterSymm_eq_two_smul_infinitesimalStrain,
    smul_smul, mul_comm]
/-- Linearized Green--Lagrange strain variation along Miehe's perturbation. -/
theorem greenLagrangeVar_perturbationDeltaF {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F)
    (δ : ℝ) (k l : Fin 3) :
    greenLagrangeVar F (perturbationDeltaF F δ k l) = (δ / 2) • basisOuterSymm k l := by
  rw [greenLagrangeVar_def, cauchyGreenIncrement_perturbationDeltaF hF, smul_smul]; congr 1; ring
/-- Infinitesimal-strain form of `greenLagrangeVar` along Miehe's perturbation. -/
theorem greenLagrangeVar_perturbationDeltaF_eq_infinitesimalStrain
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F) (δ : ℝ) (k l : Fin 3) :
    greenLagrangeVar F (perturbationDeltaF F δ k l) =
      δ • Matrix.infinitesimalStrain (Matrix.single k l 1) := by
  rw [greenLagrangeVar_perturbationDeltaF hF, basisOuterSymm_eq_two_smul_infinitesimalStrain,
    smul_smul]; congr 1; ring

private lemma perturbationDeltaF_transpose_mul_self (F : Matrix (Fin 3) (Fin 3) ℝ)
    (δ : ℝ) (k l : Fin 3) :
    (perturbationDeltaF F δ k l)ᵀ * perturbationDeltaF F δ k l =
      (δ ^ 2 / 4) • (basisOuterSymm k l * F⁻¹ * F⁻¹ᵀ * basisOuterSymm k l) := by
  rw [perturbationDeltaF_def, Matrix.transpose_smul, Matrix.transpose_mul,
    basisOuterSymm_transpose, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  congr 1; · ring
  · simp only [Matrix.mul_assoc]

/-- Exact nonlinear right Cauchy--Green increment around an invertible `F`, separating the linear
term `δ • basisOuterSymm k l` from the quadratic `O(δ²)` remainder. -/
theorem rightCauchyGreen_perturbedDeformationGrad_sub {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (δ : ℝ) (k l : Fin 3) :
    Matrix.rightCauchyGreen (perturbedDeformationGrad F δ k l) - Matrix.rightCauchyGreen F =
      δ • basisOuterSymm k l +
        (δ ^ 2 / 4) • (basisOuterSymm k l * F⁻¹ * F⁻¹ᵀ * basisOuterSymm k l) := by
  rw [perturbedDeformationGrad_def, Matrix.rightCauchyGreen_def, Matrix.rightCauchyGreen_def,
    Matrix.transpose_add, add_mul, mul_add, mul_add]
  have hexp : Fᵀ * F + Fᵀ * perturbationDeltaF F δ k l +
      ((perturbationDeltaF F δ k l)ᵀ * F +
        (perturbationDeltaF F δ k l)ᵀ * perturbationDeltaF F δ k l) - Fᵀ * F =
      (Fᵀ * perturbationDeltaF F δ k l + (perturbationDeltaF F δ k l)ᵀ * F) +
        (perturbationDeltaF F δ k l)ᵀ * perturbationDeltaF F δ k l := by abel
  rw [hexp, cauchyGreenIncrement_perturbationDeltaF hF, perturbationDeltaF_transpose_mul_self]

private lemma greenStVenant_perturbedDeformationGrad_sub {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (δ : ℝ) (k l : Fin 3) :
    Matrix.greenStVenant (perturbedDeformationGrad F δ k l) - Matrix.greenStVenant F =
      (δ / 2) • basisOuterSymm k l +
        (δ ^ 2 / 8) • (basisOuterSymm k l * F⁻¹ * F⁻¹ᵀ * basisOuterSymm k l) := by
  have hrem := greenStVenant_add_sub_greenLagrangeVar F (perturbationDeltaF F δ k l)
  rw [← perturbedDeformationGrad_def] at hrem
  calc Matrix.greenStVenant (perturbedDeformationGrad F δ k l) - Matrix.greenStVenant F
      = greenLagrangeVar F (perturbationDeltaF F δ k l) +
          (Matrix.greenStVenant (perturbedDeformationGrad F δ k l) - Matrix.greenStVenant F -
            greenLagrangeVar F (perturbationDeltaF F δ k l)) := by abel
    _ = _ := by
          rw [hrem, greenLagrangeVar_perturbationDeltaF hF, perturbationDeltaF_transpose_mul_self,
            smul_smul]; congr 2; ring

private lemma applyMatrix_single (CT : Elasticity.FourthOrderTensor (Fin 3)) (k l : Fin 3)
    (c : ℝ) (i j : Fin 3) :
    Elasticity.applyMatrix CT (Matrix.single k l c) i j = CT i j k l * c := by
  simpa only [Elasticity.applyMatrix_apply, tensorColon_apply, Matrix.of_apply] using
    tensorColon_single_right (Matrix.of (CT i j)) k l c

/-- Exact tangent contraction under right minor symmetry (`CT i j l k = CT i j k l`). -/
theorem applyMatrix_greenLagrangeVar_perturbationDeltaF_of_swap_right
    {CT : Elasticity.FourthOrderTensor (Fin 3)}
    (hCT : ∀ i j k l : Fin 3, CT i j l k = CT i j k l)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F) (δ : ℝ) (k l i j : Fin 3) :
    Elasticity.applyMatrix CT (greenLagrangeVar F (perturbationDeltaF F δ k l)) i j =
      δ * CT i j k l := by
  rw [greenLagrangeVar_perturbationDeltaF hF, Elasticity.applyMatrix_smul_right,
    Matrix.smul_apply, smul_eq_mul, basisOuterSymm_def, Elasticity.applyMatrix_add_right,
    Matrix.add_apply, applyMatrix_single, applyMatrix_single, hCT i j k l]; ring
/-- Exact tangent contraction for a minor-symmetric tensor `Elasticity.HasMinorSymm CT` and
invertible `F`. -/
theorem applyMatrix_greenLagrangeVar_perturbationDeltaF
    {CT : Elasticity.FourthOrderTensor (Fin 3)} (hCT : Elasticity.HasMinorSymm CT)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F) (δ : ℝ) (k l i j : Fin 3) :
    Elasticity.applyMatrix CT (greenLagrangeVar F (perturbationDeltaF F δ k l)) i j =
      δ * CT i j k l :=
  applyMatrix_greenLagrangeVar_perturbationDeltaF_of_swap_right
    (fun a b c d ↦ (Elasticity.hasMinorSymm_iff.mp hCT a b c d).2) hF δ k l i j

end CauchyGreenIncrement

/-! ### 3. Forward-Difference Tangent Moduli and 6-Column Voigt Reconstruction -/

section ForwardDifferenceAndVoigt

/-- Forward-difference fourth-order material tangent tensor
$\mathbb{C}_{T\,ijkl}^{\mathrm{FD}}(\bm{F}, \delta) :=
\delta^{-1}\bigl(S_{ij}(\hat{\bm{F}}^{(kl)}(\bm{F}, \delta)) - S_{ij}(\bm{F})\bigr)$. -/
noncomputable def fdTangentModuli
    (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  fun i j k l ↦ δ⁻¹ * (S (perturbedDeformationGrad F δ k l) i j - S F i j)
theorem fdTangentModuli_def (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) : fdTangentModuli S F δ =
      fun i j k l ↦ δ⁻¹ * (S (perturbedDeformationGrad F δ k l) i j - S F i j) := by rfl
@[simp, grind =] theorem fdTangentModuli_apply
    (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (i j k l : Fin 3) :
    fdTangentModuli S F δ i j k l =
      δ⁻¹ * (S (perturbedDeformationGrad F δ k l) i j - S F i j) := by rfl
/-- Unconditional right minor symmetry of `fdTangentModuli S F δ` in `(k, l)`. -/
theorem fdTangentModuli_swap_right (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (i j k l : Fin 3) :
    fdTangentModuli S F δ i j l k = fdTangentModuli S F δ i j k l := by
  simp only [fdTangentModuli_apply, perturbedDeformationGrad_comm]
/-- Full minor symmetry `Elasticity.HasMinorSymm (fdTangentModuli S F δ)` at every step `δ`
whenever `S` takes symmetric matrix values. -/
theorem hasMinorSymm_fdTangentModuli
    {S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : ∀ G, (S G).IsSymm)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) :
    Elasticity.HasMinorSymm (fdTangentModuli S F δ) := by
  rw [Elasticity.hasMinorSymm_iff]; intro i j k l
  exact ⟨by simp only [fdTangentModuli_apply, (hS _).apply i j],
    fdTangentModuli_swap_right S F δ i j k l⟩
/-- Full minor symmetry of `fdTangentModuli` for a second Piola--Kirchhoff stress pulled back via
`pk2FromCauchy` from a symmetric Cauchy stress response `σ`. -/
theorem hasMinorSymm_fdTangentModuli_pk2FromCauchy
    {σ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hσ : ∀ G, (σ G).IsSymm)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) :
    Elasticity.HasMinorSymm (fdTangentModuli (fun G ↦ pk2FromCauchy G (σ G)) F δ) :=
  hasMinorSymm_fdTangentModuli (fun G ↦ isSymm_pk2FromCauchy G (hσ G)) F δ

/-- The six perturbed second Piola--Kirchhoff stress evaluations indexed by `b : Fin 6` along
`Elasticity.voigtIdx b`. -/
noncomputable def voigtPerturbedStress
    (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (b : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  S (perturbedDeformationGrad F δ (Elasticity.voigtIdx b).1 (Elasticity.voigtIdx b).2)
theorem voigtPerturbedStress_def (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (b : Fin 6) :
    voigtPerturbedStress S F δ b =
      S (perturbedDeformationGrad F δ (Elasticity.voigtIdx b).1 (Elasticity.voigtIdx b).2) := by
  rfl
@[simp, grind =] theorem voigtPerturbedStress_apply
    (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (b : Fin 6) (i j : Fin 3) :
    voigtPerturbedStress S F δ b i j =
      S (perturbedDeformationGrad F δ (Elasticity.voigtIdx b).1
        (Elasticity.voigtIdx b).2) i j := by rfl

/-- Symmetric lookup mapping each index pair `(i, j)` to its Voigt slot in `Fin 6`. -/
def pairToVoigtIdx (i j : Fin 3) : Fin 6 :=
  match i, j with
  | 0, 0 => 0 | 0, 1 => 5 | 0, 2 => 4
  | 1, 0 => 5 | 1, 1 => 1 | 1, 2 => 3
  | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 2
theorem pairToVoigtIdx_def (i j : Fin 3) : pairToVoigtIdx i j =
    match i, j with
    | 0, 0 => 0 | 0, 1 => 5 | 0, 2 => 4
    | 1, 0 => 5 | 1, 1 => 1 | 1, 2 => 3
    | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 2 := by rfl
@[simp, grind =] theorem pairToVoigtIdx_voigtIdx (a : Fin 6) :
    pairToVoigtIdx (Elasticity.voigtIdx a).1 (Elasticity.voigtIdx a).2 = a := by
  fin_cases a <;> simp [pairToVoigtIdx_def]

/-- Column `b` of `Elasticity.voigtMatrixOfTensor (fdTangentModuli S F δ)` equals the `b`-th Voigt
stress difference quotient. -/
theorem voigtMatrixOfTensor_fdTangentModuli_col
    (S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (b : Fin 6) :
    (fun a : Fin 6 ↦ Elasticity.voigtMatrixOfTensor (fdTangentModuli S F δ) a b) =
      δ⁻¹ • (Elasticity.voigtVec
        (S (perturbedDeformationGrad F δ (Elasticity.voigtIdx b).1
          (Elasticity.voigtIdx b).2)) - Elasticity.voigtVec (S F)) := by
  ext a; simp only [Elasticity.voigtMatrixOfTensor_apply, fdTangentModuli_apply, Pi.smul_apply,
    Pi.sub_apply, Elasticity.voigtVec_apply, smul_eq_mul]

private lemma voigtIdx_pairToVoigtIdx (a b : Fin 3) :
    Elasticity.voigtIdx (pairToVoigtIdx a b) = (a, b) ∨
      Elasticity.voigtIdx (pairToVoigtIdx a b) = (b, a) := by
  fin_cases a <;> fin_cases b <;> simp [pairToVoigtIdx_def]

private lemma voigtMatrixOfTensor_pairToVoigtIdx_of_hasMinorSymm
    {W : Elasticity.FourthOrderTensor (Fin 3)} (hW : Elasticity.HasMinorSymm W)
    (i j k l : Fin 3) :
    W i j k l = Elasticity.voigtMatrixOfTensor W (pairToVoigtIdx i j) (pairToVoigtIdx k l) := by
  have hm := Elasticity.hasMinorSymm_iff.mp hW
  rw [Elasticity.voigtMatrixOfTensor_apply]
  rcases voigtIdx_pairToVoigtIdx i j with hij | hij <;>
    rcases voigtIdx_pairToVoigtIdx k l with hkl | hkl <;> simp only [hij, hkl]
  · exact ((hm i j k l).2).symm
  · exact ((hm i j k l).1).symm
  · exact ((hm i j l k).1.trans (hm i j k l).2).symm

/-- Full 81-component reconstruction of `fdTangentModuli S F δ` from `Elasticity.voigtVec (S F)`
and the six independent Voigt-perturbed stress vectors when `S` takes symmetric values. -/
theorem fdTangentModuli_eq_voigt_of_isSymm
    {S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : ∀ G, (S G).IsSymm)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) (i j k l : Fin 3) :
    fdTangentModuli S F δ i j k l =
      δ⁻¹ * (Elasticity.voigtVec (voigtPerturbedStress S F δ (pairToVoigtIdx k l))
        (pairToVoigtIdx i j) - Elasticity.voigtVec (S F) (pairToVoigtIdx i j)) := by
  rw [voigtMatrixOfTensor_pairToVoigtIdx_of_hasMinorSymm (hasMinorSymm_fdTangentModuli hS F δ)]
  simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, voigtPerturbedStress_def] using
    congrFun (voigtMatrixOfTensor_fdTangentModuli_col S F δ (pairToVoigtIdx k l))
      (pairToVoigtIdx i j)
/-- Uniqueness of all 81 components of `fdTangentModuli` from the unperturbed Voigt stress and the
six Voigt-perturbed stress evaluations. -/
theorem fdTangentModuli_unique_of_voigtVec_eq
    {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₁ : ∀ G, (S₁ G).IsSymm) (hS₂ : ∀ G, (S₂ G).IsSymm) {F : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ}
    (hunpert : Elasticity.voigtVec (S₁ F) = Elasticity.voigtVec (S₂ F))
    (hpert : ∀ b : Fin 6, Elasticity.voigtVec (voigtPerturbedStress S₁ F δ b) =
      Elasticity.voigtVec (voigtPerturbedStress S₂ F δ b)) :
    fdTangentModuli S₁ F δ = fdTangentModuli S₂ F δ := by
  funext i j k l
  rw [fdTangentModuli_eq_voigt_of_isSymm hS₁, fdTangentModuli_eq_voigt_of_isSymm hS₂,
    hunpert, hpert (pairToVoigtIdx k l)]

end ForwardDifferenceAndVoigt

/-! ### 4. Analytical Tangent Convergence and St. Venant--Kirchhoff Error Benchmark -/

section ConvergenceAndBenchmark

private def entryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toFun M := M i j; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Exact scalar derivative at `δ = 0` of the `(i, j)` stress component along Miehe's `(k, l)`
perturbation path when `DS ΔF = Elasticity.applyMatrix CT (greenLagrangeVar F ΔF)`. -/
theorem hasDerivAt_perturbedStress
    {S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {DS : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {CT : Elasticity.FourthOrderTensor (Fin 3)} {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hCT : Elasticity.HasMinorSymm CT) (hS : HasFDerivAt S DS F)
    (hDS : ∀ ΔF, DS ΔF = Elasticity.applyMatrix CT (greenLagrangeVar F ΔF))
    (i j k l : Fin 3) :
    HasDerivAt (fun δ : ℝ ↦ S (perturbedDeformationGrad F δ k l) i j) (CT i j k l) 0 := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := perturbationDeltaF F 1 k l
  let gCLM : ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight V
  have hg : HasFDerivAt (fun δ : ℝ ↦ perturbedDeformationGrad F δ k l) gCLM 0 := by
    have heq : (fun δ : ℝ ↦ perturbedDeformationGrad F δ k l) = fun δ : ℝ ↦ F + gCLM δ :=
      funext fun δ ↦ by rw [perturbedDeformationGrad_def, perturbationDeltaF_eq_smul_one]; rfl
    rw [heq]; exact gCLM.hasFDerivAt.const_add F
  have hcompIJ : HasFDerivAt (fun δ : ℝ ↦ S (perturbedDeformationGrad F δ k l) i j)
      ((entryCLM i j).comp (DS.comp gCLM)) 0 :=
    (entryCLM i j).hasFDerivAt.comp (0 : ℝ)
      (((perturbedDeformationGrad_zero F k l).symm ▸ hS).comp (0 : ℝ) hg)
  have hd := hcompIJ.hasDerivAt
  have hval : ((entryCLM i j).comp (DS.comp gCLM)) 1 = CT i j k l := by
    change DS ((1 : ℝ) • V) i j = CT i j k l
    rw [one_smul, hDS V, applyMatrix_greenLagrangeVar_perturbationDeltaF hCT hF 1 k l i j,
      one_mul]
  rwa [hval] at hd

/-- **Analytical convergence of Miehe's forward-difference tangent moduli**: if `IsUnit F`,
`Elasticity.HasMinorSymm CT`, and `S` has Fréchet derivative `DS` at `F` satisfying
`DS ΔF = Elasticity.applyMatrix CT (greenLagrangeVar F ΔF)`, then every entry `(i, j, k, l)` of
`fdTangentModuli S F δ` converges to `CT i j k l` as `δ → 0` (`δ ≠ 0`). -/
theorem tendsto_fdTangentModuli
    {S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {DS : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {CT : Elasticity.FourthOrderTensor (Fin 3)} {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hCT : Elasticity.HasMinorSymm CT) (hS : HasFDerivAt S DS F)
    (hDS : ∀ ΔF, DS ΔF = Elasticity.applyMatrix CT (greenLagrangeVar F ΔF))
    (i j k l : Fin 3) :
    Tendsto (fun δ : ℝ ↦ fdTangentModuli S F δ i j k l) (𝓝[≠] 0) (𝓝 (CT i j k l)) := by
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_perturbedStress hF hCT hS hDS i j k l)
  simpa only [zero_add, perturbedDeformationGrad_zero, smul_eq_mul, fdTangentModuli_apply]
    using hd

/-- Continuous linear map `A ↦ Elasticity.applyMatrix C A` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def applyMatrixCLM (C : Elasticity.FourthOrderTensor (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Elasticity.applyMatrix C, map_add' := Elasticity.applyMatrix_add_right C
      map_smul' := fun c A ↦ by simpa using Elasticity.applyMatrix_smul_right C c A }
theorem applyMatrixCLM_def (C : Elasticity.FourthOrderTensor (Fin 3)) :
    applyMatrixCLM C = LinearMap.toContinuousLinearMap
      { toFun := Elasticity.applyMatrix C, map_add' := Elasticity.applyMatrix_add_right C
        map_smul' := fun c A ↦ by simpa using Elasticity.applyMatrix_smul_right C c A } := by rfl
@[simp, grind =] theorem applyMatrixCLM_apply (C : Elasticity.FourthOrderTensor (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℝ) : applyMatrixCLM C A = Elasticity.applyMatrix C A := by rfl

/-- St. Venant--Kirchhoff second Piola--Kirchhoff constitutive law
$\bm{S}_{\mathrm{SVK}}(\bm{F}) := \mathbb{C} : \bm{E}(\bm{F})$. -/
noncomputable def stVenantKirchhoffPK2 (C : Elasticity.FourthOrderTensor (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.applyMatrix C (Matrix.greenStVenant F)
theorem stVenantKirchhoffPK2_def (C : Elasticity.FourthOrderTensor (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    stVenantKirchhoffPK2 C F = Elasticity.applyMatrix C (Matrix.greenStVenant F) := by rfl
@[simp, grind =] theorem stVenantKirchhoffPK2_apply (C : Elasticity.FourthOrderTensor (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    stVenantKirchhoffPK2 C F i j = Elasticity.applyMatrix C (Matrix.greenStVenant F) i j := by rfl
/-- Exact Fréchet derivative of `stVenantKirchhoffPK2 C` at `F`, showing its Lagrangian tangent
moduli tensor is identically `C`. -/
theorem hasFDerivAt_stVenantKirchhoffPK2 (C : Elasticity.FourthOrderTensor (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (stVenantKirchhoffPK2 C)
      ((applyMatrixCLM C).comp (greenLagrangeVarCLM F)) F :=
  (applyMatrixCLM C).hasFDerivAt.comp F (hasFDerivAt_greenStVenant F)

/-- Closed-form finite-step truncation error of `fdTangentModuli` on `stVenantKirchhoffPK2 C` for
every Hooke tensor `C`, invertible `F`, and nonzero perturbation step `δ ≠ 0`. -/
theorem fdTangentModuli_stVenantKirchhoffPK2_sub
    {C : Elasticity.FourthOrderTensor (Fin 3)} (hC : Elasticity.IsHookeTensor C)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsUnit F) {δ : ℝ} (hδ : δ ≠ 0) (i j k l : Fin 3) :
    fdTangentModuli (stVenantKirchhoffPK2 C) F δ i j k l - C i j k l =
      (δ / 8) *
        Elasticity.applyMatrix C (basisOuterSymm k l * F⁻¹ * F⁻¹ᵀ * basisOuterSymm k l) i j := by
  have hmin : Elasticity.HasMinorSymm C := (Elasticity.isHookeTensor_iff.mp hC).1
  have hdiff : stVenantKirchhoffPK2 C (perturbedDeformationGrad F δ k l) i j -
      stVenantKirchhoffPK2 C F i j =
      δ * C i j k l + (δ ^ 2 / 8) *
        Elasticity.applyMatrix C (basisOuterSymm k l * F⁻¹ * F⁻¹ᵀ * basisOuterSymm k l) i j := by
    rw [stVenantKirchhoffPK2_apply, stVenantKirchhoffPK2_apply, ← Matrix.sub_apply,
      ← Elasticity.applyMatrix_sub_right, greenStVenant_perturbedDeformationGrad_sub hF,
      Elasticity.applyMatrix_add_right, Matrix.add_apply,
      ← greenLagrangeVar_perturbationDeltaF hF,
      applyMatrix_greenLagrangeVar_perturbationDeltaF hmin hF,
      Elasticity.applyMatrix_smul_right, Matrix.smul_apply, smul_eq_mul]
  rw [fdTangentModuli_apply, hdiff]; field_simp [hδ]; ring

/-- Quantitative 3D St. Venant--Kirchhoff benchmark on `shearedDeformationFinThree` with isotropic
Hooke tensor `Elasticity.isotropicElasticity 2 1`: verifies `IsHookeTensor`, `0 < F.det`, exact
entry `C 0 0 0 0 = 10 / 3`, non-vanishing linear forward-difference error `(125 / 147) * δ` for
every `δ ≠ 0`, and entrywise convergence to `C` as `δ → 0`. -/
theorem stVenantKirchhoff_shearedDeformationFinThree_benchmark :
    let C : Elasticity.FourthOrderTensor (Fin 3) := Elasticity.isotropicElasticity 2 1
    let F := shearedDeformationFinThree
    Elasticity.IsHookeTensor C ∧ 0 < F.det ∧ IsUnit F ∧ C 0 0 0 0 = 10 / 3 ∧
      (∀ δ : ℝ, δ ≠ 0 →
        fdTangentModuli (stVenantKirchhoffPK2 C) F δ 0 0 0 0 - C 0 0 0 0 = (125 / 147) * δ ∧
          fdTangentModuli (stVenantKirchhoffPK2 C) F δ 0 0 0 0 ≠ C 0 0 0 0) ∧
      ∀ i j k l : Fin 3,
        Tendsto (fun δ : ℝ ↦ fdTangentModuli (stVenantKirchhoffPK2 C) F δ i j k l)
          (𝓝[≠] 0) (𝓝 (C i j k l)) := by
  dsimp only
  have hC : Elasticity.IsHookeTensor
      (Elasticity.isotropicElasticity 2 1 : Elasticity.FourthOrderTensor (Fin 3)) := by
    rw [Elasticity.isHookeTensor_iff, Elasticity.isotropicElasticity_def]
    exact ⟨Elasticity.hasMinorSymm_isotropicTensor _ _,
      Elasticity.hasMajorSymm_isotropicTensor _ _⟩
  set C : Elasticity.FourthOrderTensor (Fin 3) := Elasticity.isotropicElasticity 2 1
  set F := shearedDeformationFinThree
  have hdet : 0 < F.det := shearedDeformationFinThree_qr_ne_rightPolar.1
  have hFu : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  have hC0000 : C 0 0 0 0 = 10 / 3 := by
    norm_num [C, Elasticity.isotropicElasticity_def, Elasticity.isotropicTensor_apply,
      Elasticity.deviatoricProjector_apply, Elasticity.sphericalProjector_apply,
      Elasticity.symmIdentity_apply]
  let Finv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(24 / 35 : ℝ), (1 / 5 : ℝ), 0], ![-(5 / 7 : ℝ), 0, 0], ![0, 0, 1]]
  have hFinv : F⁻¹ = Finv := Matrix.inv_eq_left_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Finv, F, shearedDeformationFinThree_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hquad : basisOuterSymm 0 0 * F⁻¹ * F⁻¹ᵀ * basisOuterSymm 0 0 =
      (100 / 49 : ℝ) • Matrix.single 0 0 1 := by
    rw [hFinv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Finv, basisOuterSymm_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.single_apply, Fin.sum_univ_three]
  have herr_const : Elasticity.applyMatrix C
      (basisOuterSymm 0 0 * F⁻¹ * F⁻¹ᵀ * basisOuterSymm 0 0) 0 0 = 1000 / 147 := by
    rw [hquad, Elasticity.applyMatrix_smul_right, Matrix.smul_apply, smul_eq_mul,
      applyMatrix_single, hC0000]; norm_num
  refine ⟨hC, hdet, hFu, hC0000, fun δ hδ ↦ ?_, fun i j k l ↦ ?_⟩
  · have herr := fdTangentModuli_stVenantKirchhoffPK2_sub hC hFu hδ 0 0 0 0
    rw [herr_const] at herr
    have herr' : fdTangentModuli (stVenantKirchhoffPK2 C) F δ 0 0 0 0 - C 0 0 0 0 =
        (125 / 147) * δ := by linarith
    exact ⟨herr', fun heq ↦ hδ (by rw [heq, sub_self] at herr'; linarith)⟩
  · exact tendsto_fdTangentModuli hFu (Elasticity.isHookeTensor_iff.mp hC).1
      (hasFDerivAt_stVenantKirchhoffPK2 C F) (fun _ ↦ by simp) i j k l

end ConvergenceAndBenchmark

/-! ### 5. Major-and-Minor Hooke Symmetry Projection -/

section SymmetryProjection

/-- Minor-symmetry projection averaging over left and right index swaps. -/
noncomputable def symmetrizeMinorTensor {ι : Type*} (C : Elasticity.FourthOrderTensor ι) :
    Elasticity.FourthOrderTensor ι :=
  fun i j k l ↦ (C i j k l + C j i k l + C i j l k + C j i l k) / 4
theorem symmetrizeMinorTensor_def {ι : Type*} (C : Elasticity.FourthOrderTensor ι) :
    symmetrizeMinorTensor C =
      fun i j k l ↦ (C i j k l + C j i k l + C i j l k + C j i l k) / 4 := by rfl
@[simp, grind =] theorem symmetrizeMinorTensor_apply {ι : Type*}
    (C : Elasticity.FourthOrderTensor ι) (i j k l : ι) :
    symmetrizeMinorTensor C i j k l =
      (C i j k l + C j i k l + C i j l k + C j i l k) / 4 := by rfl
/-- `symmetrizeMinorTensor C` satisfies minor symmetry for every fourth-order tensor `C`. -/
theorem hasMinorSymm_symmetrizeMinorTensor {ι : Type*} (C : Elasticity.FourthOrderTensor ι) :
    Elasticity.HasMinorSymm (symmetrizeMinorTensor C) := by
  rw [Elasticity.hasMinorSymm_iff]; intro i j k l
  constructor <;> simp only [symmetrizeMinorTensor_apply] <;> ring
/-- `symmetrizeMinorTensor` fixes `C` if and only if `Elasticity.HasMinorSymm C`. -/
theorem symmetrizeMinorTensor_eq_self_iff_hasMinorSymm {ι : Type*}
    {C : Elasticity.FourthOrderTensor ι} :
    symmetrizeMinorTensor C = C ↔ Elasticity.HasMinorSymm C := by
  refine ⟨fun h ↦ h ▸ hasMinorSymm_symmetrizeMinorTensor C, fun hC ↦ ?_⟩
  have hm := Elasticity.hasMinorSymm_iff.mp hC
  funext i j k l
  have h3 : C j i l k = C i j k l := (hm i j l k).1.trans (hm i j k l).2
  simp only [symmetrizeMinorTensor_apply, (hm i j k l).1, (hm i j k l).2, h3]; ring

/-- Full Hooke major-and-minor symmetry projection. -/
noncomputable def symmetrizeHookeTensor {ι : Type*} (C : Elasticity.FourthOrderTensor ι) :
    Elasticity.FourthOrderTensor ι :=
  fun i j k l ↦ (symmetrizeMinorTensor C i j k l + symmetrizeMinorTensor C k l i j) / 2
theorem symmetrizeHookeTensor_def {ι : Type*} (C : Elasticity.FourthOrderTensor ι) :
    symmetrizeHookeTensor C =
      fun i j k l ↦ (symmetrizeMinorTensor C i j k l + symmetrizeMinorTensor C k l i j) / 2 := by
  rfl
@[simp, grind =] theorem symmetrizeHookeTensor_apply {ι : Type*}
    (C : Elasticity.FourthOrderTensor ι) (i j k l : ι) :
    symmetrizeHookeTensor C i j k l =
      (symmetrizeMinorTensor C i j k l + symmetrizeMinorTensor C k l i j) / 2 := by rfl
/-- `symmetrizeHookeTensor C` has both minor and major symmetries (`Elasticity.IsHookeTensor`) for
every fourth-order tensor `C`. -/
theorem isHookeTensor_symmetrizeHookeTensor {ι : Type*} (C : Elasticity.FourthOrderTensor ι) :
    Elasticity.IsHookeTensor (symmetrizeHookeTensor C) := by
  have hm := Elasticity.hasMinorSymm_iff.mp (hasMinorSymm_symmetrizeMinorTensor C)
  refine Elasticity.isHookeTensor_iff.mpr ⟨Elasticity.hasMinorSymm_iff.mpr fun i j k l ↦ ?_,
    Elasticity.hasMajorSymm_iff.mpr fun i j k l ↦ ?_⟩
  · exact ⟨by simp only [symmetrizeHookeTensor_apply, (hm i j k l).1, (hm k l i j).2],
      by simp only [symmetrizeHookeTensor_apply, (hm i j k l).2, (hm k l i j).1]⟩
  · simp only [symmetrizeHookeTensor_apply]; ring
/-- `symmetrizeHookeTensor` fixes `C` if and only if `Elasticity.IsHookeTensor C`. -/
theorem symmetrizeHookeTensor_eq_self_iff_isHookeTensor {ι : Type*}
    {C : Elasticity.FourthOrderTensor ι} :
    symmetrizeHookeTensor C = C ↔ Elasticity.IsHookeTensor C := by
  refine ⟨fun h ↦ h ▸ isHookeTensor_symmetrizeHookeTensor C, fun hC ↦ ?_⟩
  obtain ⟨hmin, hmaj⟩ := Elasticity.isHookeTensor_iff.mp hC
  have hmin_eq := symmetrizeMinorTensor_eq_self_iff_hasMinorSymm.mpr hmin
  funext i j k l
  rw [symmetrizeHookeTensor_apply, hmin_eq, Elasticity.hasMajorSymm_iff.mp hmaj i j k l]; ring
/-- Idempotence of `symmetrizeHookeTensor`. -/
@[simp, grind =] theorem symmetrizeHookeTensor_idem {ι : Type*}
    (C : Elasticity.FourthOrderTensor ι) :
    symmetrizeHookeTensor (symmetrizeHookeTensor C) = symmetrizeHookeTensor C :=
  symmetrizeHookeTensor_eq_self_iff_isHookeTensor.mpr (isHookeTensor_symmetrizeHookeTensor C)
/-- When `S` takes symmetric values, `symmetrizeHookeTensor (fdTangentModuli S F δ)` induces the
matrix symmetrization `Matrix.infinitesimalStrain` on its `6 × 6` Voigt matrix. -/
theorem voigtMatrixOfTensor_symmetrizeHookeTensor_fdTangentModuli
    {S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : ∀ G, (S G).IsSymm)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (δ : ℝ) :
    Elasticity.voigtMatrixOfTensor (symmetrizeHookeTensor (fdTangentModuli S F δ)) =
      Matrix.infinitesimalStrain (Elasticity.voigtMatrixOfTensor (fdTangentModuli S F δ)) := by
  have hmin := symmetrizeMinorTensor_eq_self_iff_hasMinorSymm.mpr
    (hasMinorSymm_fdTangentModuli hS F δ)
  ext a b
  simp only [Elasticity.voigtMatrixOfTensor_apply, symmetrizeHookeTensor_apply, hmin,
    Matrix.infinitesimalStrain_apply]; ring

/-- **Convergence of symmetrized forward-difference tangent moduli**: when the exact tangent `CT`
is a Hooke tensor (`Elasticity.IsHookeTensor CT`), `symmetrizeHookeTensor (fdTangentModuli S F δ)`
is an exact Hooke tensor at every finite step `δ` and converges entrywise to `CT` as `δ → 0`
(`δ ≠ 0`). -/
theorem tendsto_symmetrizeHookeTensor_fdTangentModuli
    {S : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {DS : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {CT : Elasticity.FourthOrderTensor (Fin 3)} {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hCT : Elasticity.IsHookeTensor CT) (hS : HasFDerivAt S DS F)
    (hDS : ∀ ΔF, DS ΔF = Elasticity.applyMatrix CT (greenLagrangeVar F ΔF))
    (i j k l : Fin 3) :
    Tendsto (fun δ : ℝ ↦ symmetrizeHookeTensor (fdTangentModuli S F δ) i j k l)
      (𝓝[≠] 0) (𝓝 (CT i j k l)) := by
  have hm := (Elasticity.isHookeTensor_iff.mp hCT).1
  have ht := fun a b c d ↦ tendsto_fdTangentModuli hF hm hS hDS a b c d
  have hmin : ∀ a b c d : Fin 3,
      Tendsto (fun δ : ℝ ↦ symmetrizeMinorTensor (fdTangentModuli S F δ) a b c d)
        (𝓝[≠] 0) (𝓝 (symmetrizeMinorTensor CT a b c d)) := fun a b c d ↦ by
    simp only [symmetrizeMinorTensor_apply]
    exact (((ht a b c d).add (ht b a c d)).add (ht a b d c)).add (ht b a d c) |>.div_const 4
  have hhooke : Tendsto (fun δ : ℝ ↦ symmetrizeHookeTensor (fdTangentModuli S F δ) i j k l)
      (𝓝[≠] 0) (𝓝 (symmetrizeHookeTensor CT i j k l)) := by
    simp only [symmetrizeHookeTensor_apply]
    exact ((hmin i j k l).add (hmin k l i j)).div_const 2
  rwa [symmetrizeHookeTensor_eq_self_iff_isHookeTensor.mpr hCT] at hhooke

end SymmetryProjection

end Papers.arxiv_2605_25286
