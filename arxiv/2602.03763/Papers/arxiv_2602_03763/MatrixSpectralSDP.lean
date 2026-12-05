module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Hudoba de Badyn, Tyler Summers,
   "Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes", arXiv:2602.03763 (v1),
   https://arxiv.org/abs/2602.03763, DOI: https://doi.org/10.1109/CDC57313.2025.11312795.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-!
# Kernel-Basis Regularization, Pseudoinverse Trace, and Spectral SDPs

Matrix-analytic foundation for Section IV.B (Propositions 8 and 9, `sdp-traceinv` and `sdp-mineig`)
of Hudoba de Badyn and Summers (2026), *Optimizing Weighted Hodge Laplacian Flows on Simplicial
Complexes* (`arXiv:2602.03763v1`).

## Main declarations

- `Papers.arxiv_2602_03763.IsOrthonormalKernelBasis`, `posDef_add_kernelProj`,
  `hermitianPseudoInverse_eq_inv_sub_kernelProj`, `trace_hermitianPseudoInverse_eq_sub_card`,
  `trace_hermitianPseudoInverse_eq_sum_inv_eigenvalues`,
  `trace_hermitianPseudoInverse_eq_sum_filter_inv_eigenvalues`:
  kernel-projection regularization `A^+ = (A + K K^T)^{-1} - K K^T` and spectral trace identity.
- `Papers.arxiv_2602_03763.posSemidef_fromBlocks_add_kernelProj_iff`,
  `posDef_of_posSemidef_fromBlocks_one`, `isLeast_trace_sdp_of_posDef`:
  Schur-complement LMI characterization and trace-minimization optimality.
- `Papers.arxiv_2602_03763.minNonzeroEigenvalue`, `minNonzeroEigenvalue_eq_finset_inf'`,
  `minNonzeroEigenvalue_pos`, `isGreatest_mineig_sdp_of_posSemidef`:
  Rayleigh characterization and SDP formulation of the smallest nonzero eigenvalue.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators MatrixOrder ComplexOrder

namespace Papers.arxiv_2602_03763

section MatrixSpectralSDP

/-- Predicate that the columns of `K : Matrix n κ ℝ` form an orthonormal basis for `ker(A)`. -/
def IsOrthonormalKernelBasis {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (A : Matrix n n ℝ) (K : Matrix n κ ℝ) : Prop :=
  Kᵀ * K = 1 ∧ LinearMap.range K.mulVecLin = LinearMap.ker A.mulVecLin

/-- Definitional characterization of `IsOrthonormalKernelBasis`. -/
theorem isOrthonormalKernelBasis_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    (A : Matrix n n ℝ) (K : Matrix n κ ℝ) :
    IsOrthonormalKernelBasis A K ↔
      Kᵀ * K = 1 ∧ LinearMap.range K.mulVecLin = LinearMap.ker A.mulVecLin := Iff.rfl

/-- Characterization of `IsOrthonormalKernelBasis`. -/
@[simp, grind =]
theorem isOrthonormalKernelBasis_iff {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {A : Matrix n n ℝ} {K : Matrix n κ ℝ} :
    IsOrthonormalKernelBasis A K ↔
      Kᵀ * K = 1 ∧ LinearMap.range K.mulVecLin = LinearMap.ker A.mulVecLin := Iff.rfl

private lemma kernelProj_isHermitian {n κ : Type*} [Fintype κ] (K : Matrix n κ ℝ) :
    (K * Kᵀ).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `K * Kᵀ` is positive semidefinite. -/
theorem kernelProj_posSemidef {n κ : Type*} [Finite n] [Fintype κ] (K : Matrix n κ ℝ) :
    (K * Kᵀ).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨kernelProj_isHermitian K, fun x ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((Kᵀ *ᵥ x) i)

/-- `K * Kᵀ` is idempotent whenever `Kᵀ * K = 1`. -/
theorem kernelProj_mul_self {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {K : Matrix n κ ℝ} (hK : Kᵀ * K = 1) :
    (K * Kᵀ) * (K * Kᵀ) = K * Kᵀ := by
  calc
    (K * Kᵀ) * (K * Kᵀ) = K * (Kᵀ * K) * Kᵀ := by simp only [Matrix.mul_assoc]
    _ = K * Kᵀ := by rw [hK, Matrix.mul_one]

/-- `A * (K * Kᵀ) = 0` when the columns of `K` span `ker(A)`. -/
theorem mul_kernelProj_eq_zero {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {A : Matrix n n ℝ} {K : Matrix n κ ℝ} (hK : IsOrthonormalKernelBasis A K) :
    A * (K * Kᵀ) = 0 := by
  have hAK : A * K = 0 := by
    ext i j
    have hmem : K.mulVecLin (Pi.single j 1) ∈ LinearMap.ker A.mulVecLin := by
      rw [← hK.2]
      exact ⟨Pi.single j 1, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec] at hmem
    have hi := congrFun hmem i
    simpa [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hi
  rw [← Matrix.mul_assoc, hAK, Matrix.zero_mul]

/-- `(K * Kᵀ) * A = 0` for Hermitian `A` and orthonormal kernel basis `K`. -/
theorem kernelProj_mul_eq_zero {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {K : Matrix n κ ℝ}
    (hK : IsOrthonormalKernelBasis A K) : (K * Kᵀ) * A = 0 := by
  have h1 := congrArg Matrix.transpose (mul_kernelProj_eq_zero hK)
  have hAt : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  simpa [Matrix.transpose_mul, hAt] using h1

private lemma trace_kernelProj {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {K : Matrix n κ ℝ} (hK : Kᵀ * K = 1) :
    (K * Kᵀ).trace = (Fintype.card κ : ℝ) := by
  rw [Matrix.trace_mul_comm, hK, Matrix.trace_one]

/-- Trace of a real positive semidefinite matrix is nonnegative. -/
theorem posSemidef_trace_nonneg {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    0 ≤ B.trace := by
  classical
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := Matrix.posSemidef_iff_dotProduct_mulVec.mp hB
  have hi := h.2 (Pi.single i 1)
  simpa [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    dotProduct, Pi.single_apply] using hi

/-- Monotonicity of trace with respect to the Loewner order. -/
theorem trace_le_trace_of_le {n : Type*} [Fintype n] {A B : Matrix n n ℝ} (h : A ≤ B) :
    A.trace ≤ B.trace := by
  have hps : (B - A).PosSemidef := Matrix.le_iff.mp h
  have hnn : 0 ≤ (B - A).trace := posSemidef_trace_nonneg hps
  rw [Matrix.trace_sub] at hnn
  linarith

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ (A *ᵥ x) = 0) : A *ᵥ x = 0 := by
  classical
  have h2 := Matrix.posSemidef_iff_dotProduct_mulVec.mp hA
  have hsym : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h2.1
  ext i
  by_contra hi
  let y : n → ℝ := Pi.single i 1
  have hxy : y ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) i := by
    simp [y, dotProduct, Pi.single_apply]
  have hsym_xy : x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm, hxy]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (A *ᵥ x) i + t ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
    intro t
    have hnn := h2.2 (x + t • y)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hx, hxy, hsym_xy] at hnn
    linarith
  let c := y ⬝ᵥ (A *ᵥ y)
  have hc : 0 ≤ c := by simpa [c, star_trivial] using h2.2 y
  let t := -(A *ᵥ x) i / (c + 1)
  have hden : 0 < c + 1 := by linarith
  have hq := hquad t
  have hcalc : 2 * t * (A *ᵥ x) i + t ^ 2 * c = -((A *ᵥ x) i) ^ 2 * (c + 2) / (c + 1) ^ 2 := by
    dsimp [t]
    field_simp [hden.ne']
    ring
  rw [hcalc] at hq
  have hneg : -((A *ᵥ x) i) ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · have hsq : 0 < ((A *ᵥ x) i) ^ 2 := sq_pos_of_ne_zero hi
      nlinarith
    · positivity
  linarith

/-- Regularization positivity: for `A ⪰ 0` and an orthonormal kernel basis `K`,
`A + K * Kᵀ` is strictly positive definite. -/
theorem posDef_add_kernelProj {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {K : Matrix n κ ℝ}
    (hK : IsOrthonormalKernelBasis A K) :
    (A + K * Kᵀ).PosDef := by
  have hKK : (K * Kᵀ).PosSemidef := kernelProj_posSemidef K
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA.isHermitian.add (kernelProj_isHermitian K),
    fun x hx ↦ ?_⟩
  have h1 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
  have h2 : 0 ≤ x ⬝ᵥ ((K * Kᵀ) *ᵥ x) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hKK).2 x
  have hsum : x ⬝ᵥ ((A + K * Kᵀ) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ ((K * Kᵀ) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [star_trivial, hsum]
  by_contra hle
  push Not at hle
  have hA0 : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
  have hK0 : x ⬝ᵥ ((K * Kᵀ) *ᵥ x) = 0 := by linarith
  have hAx : A *ᵥ x = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hA hA0
  have hmem : x ∈ LinearMap.range K.mulVecLin := by
    rw [hK.2, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hAx
  rcases hmem with ⟨y, rfl⟩
  have hproj : (K * Kᵀ) *ᵥ (K.mulVecLin y) = K.mulVecLin y := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hK.1, Matrix.mul_one]
  rw [hproj] at hK0
  have hnorm0 : K.mulVecLin y = 0 := by
    ext i
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (K.mulVecLin y j))).mp
      hK0
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  exact hx hnorm0

/-- **Pseudoinverse formula** (`initial.tex`, equation `(L_k + K K^T)^{-1} - K K^T`):
for `A ⪰ 0` and an orthonormal kernel basis `K` of `A`,
`A^+ = (A + K * Kᵀ)⁻¹ - K * Kᵀ`. -/
theorem hermitianPseudoInverse_eq_inv_sub_kernelProj {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {K : Matrix n κ ℝ} (hK : IsOrthonormalKernelBasis A K) :
    A.hermitianPseudoInverse = (A + K * Kᵀ)⁻¹ - K * Kᵀ := by
  have hPos : (A + K * Kᵀ).PosDef := posDef_add_kernelProj hA hK
  have hDet : IsUnit (A + K * Kᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  have hInvL : (A + K * Kᵀ)⁻¹ * (A + K * Kᵀ) = 1 := Matrix.nonsing_inv_mul _ hDet
  have hInvR : (A + K * Kᵀ) * (A + K * Kᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDet
  have hP2 : (K * Kᵀ) * (K * Kᵀ) = K * Kᵀ := kernelProj_mul_self hK.1
  have hAP : A * (K * Kᵀ) = 0 := mul_kernelProj_eq_zero hK
  have hPA : (K * Kᵀ) * A = 0 := kernelProj_mul_eq_zero hA.isHermitian hK
  have hMP : (A + K * Kᵀ) * (K * Kᵀ) = K * Kᵀ := by
    rw [Matrix.add_mul, hAP, hP2, zero_add]
  have hPM : (K * Kᵀ) * (A + K * Kᵀ) = K * Kᵀ := by
    rw [Matrix.mul_add, hPA, hP2, zero_add]
  have hInvP : (A + K * Kᵀ)⁻¹ * (K * Kᵀ) = K * Kᵀ := by
    calc
      (A + K * Kᵀ)⁻¹ * (K * Kᵀ) = (A + K * Kᵀ)⁻¹ * ((A + K * Kᵀ) * (K * Kᵀ)) := by rw [hMP]
      _ = ((A + K * Kᵀ)⁻¹ * (A + K * Kᵀ)) * (K * Kᵀ) := by rw [Matrix.mul_assoc]
      _ = K * Kᵀ := by rw [hInvL, Matrix.one_mul]
  have hPInv : (K * Kᵀ) * (A + K * Kᵀ)⁻¹ = K * Kᵀ := by
    calc
      (K * Kᵀ) * (A + K * Kᵀ)⁻¹ = ((K * Kᵀ) * (A + K * Kᵀ)) * (A + K * Kᵀ)⁻¹ := by rw [hPM]
      _ = (K * Kᵀ) * ((A + K * Kᵀ) * (A + K * Kᵀ)⁻¹) := by rw [Matrix.mul_assoc]
      _ = K * Kᵀ := by rw [hInvR, Matrix.mul_one]
  let D : Matrix n n ℝ := (A + K * Kᵀ)⁻¹ - K * Kᵀ
  have hAD : A * D = 1 - K * Kᵀ := by
    have hA_eq : A = (A + K * Kᵀ) - K * Kᵀ := by abel
    calc
      A * D = ((A + K * Kᵀ) - K * Kᵀ) * ((A + K * Kᵀ)⁻¹ - K * Kᵀ) := by rw [← hA_eq]
      _ = (A + K * Kᵀ) * (A + K * Kᵀ)⁻¹ - (A + K * Kᵀ) * (K * Kᵀ) -
            (K * Kᵀ) * (A + K * Kᵀ)⁻¹ + (K * Kᵀ) * (K * Kᵀ) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub]
            abel
      _ = 1 - K * Kᵀ := by rw [hInvR, hMP, hPInv, hP2]; abel
  have hDA : D * A = 1 - K * Kᵀ := by
    have hA_eq : A = (A + K * Kᵀ) - K * Kᵀ := by abel
    calc
      D * A = ((A + K * Kᵀ)⁻¹ - K * Kᵀ) * ((A + K * Kᵀ) - K * Kᵀ) := by rw [← hA_eq]
      _ = (A + K * Kᵀ)⁻¹ * (A + K * Kᵀ) - (A + K * Kᵀ)⁻¹ * (K * Kᵀ) -
            (K * Kᵀ) * (A + K * Kᵀ) + (K * Kᵀ) * (K * Kᵀ) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub]
            abel
      _ = 1 - K * Kᵀ := by rw [hInvL, hInvP, hPM, hP2]; abel
  have h1 : A * D * A = A := by
    rw [hAD, Matrix.sub_mul, Matrix.one_mul, hPA, sub_zero]
  have h2 : D * A * D = D := by
    rw [hDA, Matrix.sub_mul, Matrix.one_mul]
    have hPD : (K * Kᵀ) * D = 0 := by
      dsimp [D]
      rw [Matrix.mul_sub, hPInv, hP2, sub_self]
    rw [hPD, sub_zero]
  have hHerm : (1 - K * Kᵀ).IsHermitian :=
    Matrix.isHermitian_one.sub (kernelProj_isHermitian K)
  exact (Matrix.eq_hermitianPseudoInverse_of_penrose hA.isHermitian h1 h2
    (hAD ▸ hHerm) (hDA ▸ hHerm)).symm

/-- **Trace of pseudoinverse identity** (`initial.tex`, Section IV.B):
`tr(A^+) = tr((A + K * Kᵀ)⁻¹) - card κ`. -/
theorem trace_hermitianPseudoInverse_eq_sub_card {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {K : Matrix n κ ℝ} (hK : IsOrthonormalKernelBasis A K) :
    A.hermitianPseudoInverse.trace = (A + K * Kᵀ)⁻¹.trace - (Fintype.card κ : ℝ) := by
  rw [hermitianPseudoInverse_eq_inv_sub_kernelProj hA hK, Matrix.trace_sub, trace_kernelProj hK.1]

private lemma real_eigenvectorUnitary_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ) * (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    at h
  exact h

private lemma real_eigenvectorUnitary_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

private lemma real_spectral_theorem {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Spectral trace formula for the pseudoinverse: `tr(A^+) = ∑ i, (λ_i)⁻¹` (where `0⁻¹ = 0`). -/
theorem trace_hermitianPseudoInverse_eq_sum_inv_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.hermitianPseudoInverse.trace = ∑ i : n, (hA.eigenvalues i)⁻¹ := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := real_eigenvectorUnitary_transpose_mul hA
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := real_spectral_theorem hA
  let D : Matrix n n ℝ := U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ
  have hAD : A * D =
      U * Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * Uᵀ := by
    calc
      A * D = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) := by
            conv_lhs => rw [hspec]
      _ = U * Matrix.diagonal hA.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hA.eigenvalues *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * Uᵀ := by
            rw [hU_mul', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
  have hDA : D * A =
      U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * Uᵀ := by
    calc
      D * A = (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
            conv_lhs => rw [hspec]
      _ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * (Uᵀ * U) *
            Matrix.diagonal hA.eigenvalues * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) *
            Matrix.diagonal hA.eigenvalues) * Uᵀ := by
            rw [hU_mul', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
  have h1 : A * D * A = A := by
    have hdiag :
        Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) =
          Matrix.diagonal hA.eigenvalues := by
      congr 1
      funext i
      by_cases hi : hA.eigenvalues i = 0
      · simp [hi]
      · rw [mul_inv_cancel₀ hi, one_mul]
    calc
      A * D * A = (U * Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
            rw [hAD]
            conv_lhs => arg 2; rw [hspec]
      _ = U * (Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) *
            Matrix.diagonal hA.eigenvalues) * Uᵀ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᵀ U, hU_mul', Matrix.one_mul]
      _ = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal, hdiag]
      _ = A := hspec.symm
  have h2 : D * A * D = D := by
    have hdiag :
        Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i * (hA.eigenvalues i)⁻¹) =
          Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) := by
      congr 1
      funext i
      by_cases hi : hA.eigenvalues i = 0
      · simp [hi]
      · rw [inv_mul_cancel₀ hi, one_mul]
    calc
      D * A * D = (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) := by
            rw [hDA]
      _ = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᵀ U, hU_mul', Matrix.one_mul]
      _ = D := by
            dsimp [D]
            rw [Matrix.diagonal_mul_diagonal, hdiag]
  have h3 : (A * D).IsHermitian := by
    rw [hAD]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  have h4 : (D * A).IsHermitian := by
    rw [hDA]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  have hpinv : A.hermitianPseudoInverse = D :=
    (Matrix.eq_hermitianPseudoInverse_of_penrose hA h1 h2 h3 h4).symm
  rw [hpinv]
  dsimp [D]
  rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]

/-- Explicit nonzero-eigenvalue sum form of `tr(A^+) = ∑_{λ_i ≠ 0} λ_i⁻¹` (Section IV.A). -/
theorem trace_hermitianPseudoInverse_eq_sum_filter_inv_eigenvalues {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.hermitianPseudoInverse.trace =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), (hA.eigenvalues i)⁻¹ := by
  rw [trace_hermitianPseudoInverse_eq_sum_inv_eigenvalues hA, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues i = 0
  · simp [hi]
  · simp [hi]

/-- **Schur-complement LMI equivalence** (`initial.tex`, equation `blockschur`):
for positive definite `A + K * Kᵀ`, the block LMI `[[A + K K^T, I], [I, Y]] ⪰ 0` holds if and
only if `(A + K * Kᵀ)⁻¹ ≤ Y` in the Loewner order. -/
theorem posSemidef_fromBlocks_add_kernelProj_iff {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] {A : Matrix n n ℝ} {K : Matrix n κ ℝ}
    (hPos : (A + K * Kᵀ).PosDef) (Y : Matrix n n ℝ) :
    (Matrix.fromBlocks (A + K * Kᵀ) 1 1 Y).PosSemidef ↔ (A + K * Kᵀ)⁻¹ ≤ Y := by
  have h := hPos.posSemidef_fromBlocks_iff_quadOverLin_le (1 : Matrix n n ℝ) Y
  simpa [Matrix.quadOverLin_one_left] using h

/-- Singularity guard for the Schur-complement LMI: if `[[M, I], [I, Y]] ⪰ 0` is feasible for
some matrix `Y`, then `M` must be strictly positive definite (`M.PosDef`). -/
theorem posDef_of_posSemidef_fromBlocks_one {n : Type*} [Finite n] [DecidableEq n]
    {M Y : Matrix n n ℝ} (hB : (Matrix.fromBlocks M 1 1 Y).PosSemidef) : M.PosDef := by
  have : Fintype n := Fintype.ofFinite n
  have h2 := Matrix.posSemidef_iff_dotProduct_mulVec.mp hB
  have hM_psd : M.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      have hsym := congrFun (congrFun h2.1 (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
    · have hx := h2.2 (Sum.elim x 0)
      simpa [star_trivial, Matrix.fromBlocks_mulVec, dotProduct_sum] using hx
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_psd.isHermitian, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 x
  rw [star_trivial]
  by_contra hle
  push Not at hle
  have hM0 : x ⬝ᵥ (M *ᵥ x) = 0 := le_antisymm hle hnn
  have hMx : M *ᵥ x = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hM_psd hM0
  have hnorm_pos : 0 < x ⬝ᵥ x := by
    have hnn' : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    refine lt_of_le_of_ne hnn' (Ne.symm fun h0 ↦ hx ?_)
    ext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (x j))).mp h0 i (Finset.mem_univ i))
  let t : ℝ := (x ⬝ᵥ (Y *ᵥ x) + 1) / (2 * (x ⬝ᵥ x))
  have htest := h2.2 (Sum.elim (t • x) (-x))
  have hsum_dot : ∀ a b c d : n → ℝ,
      Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := fun a b c d ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hcalc :
      (Sum.elim (t • x) (-x)) ⬝ᵥ (Matrix.fromBlocks M 1 1 Y *ᵥ Sum.elim (t • x) (-x)) =
        -(2 * t * (x ⬝ᵥ x)) + x ⬝ᵥ (Y *ᵥ x) := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, hMx, smul_zero, zero_add,
      Matrix.one_mulVec, Matrix.mulVec_neg]
    rw [hsum_dot, dotProduct_neg, neg_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, dotProduct_neg, smul_eq_mul]
    ring
  rw [star_trivial, hcalc] at htest
  have hval : 2 * t * (x ⬝ᵥ x) = x ⬝ᵥ (Y *ᵥ x) + 1 := by
    dsimp [t]
    have hne : 2 * (x ⬝ᵥ x) ≠ 0 := by linarith
    field_simp [hne]
  linarith

/-- Pointwise optimality of the Schur-complement trace SDP: for `A ⪰ 0` and an orthonormal kernel
basis `K`, the minimum of `tr(Y)` over `[[A + K K^T, I], [I, Y]] ⪰ 0` is attained at
`Y = (A + K * Kᵀ)⁻¹` and equals `tr(A^+) + card κ`. -/
theorem isLeast_trace_sdp_of_posDef {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {K : Matrix n κ ℝ} (hK : IsOrthonormalKernelBasis A K) :
    IsLeast
      {r : ℝ | ∃ Y : Matrix n n ℝ,
        (Matrix.fromBlocks (A + K * Kᵀ) 1 1 Y).PosSemidef ∧ r = Y.trace}
      (A.hermitianPseudoInverse.trace + (Fintype.card κ : ℝ)) := by
  have hPos : (A + K * Kᵀ).PosDef := posDef_add_kernelProj hA hK
  have htr : A.hermitianPseudoInverse.trace + (Fintype.card κ : ℝ) = (A + K * Kᵀ)⁻¹.trace := by
    rw [trace_hermitianPseudoInverse_eq_sub_card hA hK]
    ring
  rw [htr]
  refine ⟨⟨(A + K * Kᵀ)⁻¹, (posSemidef_fromBlocks_add_kernelProj_iff hPos _).mpr le_rfl, rfl⟩, ?_⟩
  rintro r ⟨Y, hY, rfl⟩
  exact trace_le_trace_of_le ((posSemidef_fromBlocks_add_kernelProj_iff hPos Y).mp hY)

/-- The smallest nonzero eigenvalue `λ_min^+(A)` of a symmetric positive semidefinite matrix `A`,
defined variationally as the minimum Rayleigh quotient on unit vectors orthogonal to `ker(A)`. -/
def minNonzeroEigenvalue {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0) ∧
    r = x ⬝ᵥ (A *ᵥ x)}

/-- Definitional equation for `minNonzeroEigenvalue`. -/
theorem minNonzeroEigenvalue_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    minNonzeroEigenvalue A =
      sInf {r : ℝ | ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0) ∧
        r = x ⬝ᵥ (A *ᵥ x)} := rfl

private lemma spectral_quadForm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    let U : Matrix n n ℝ := hA.eigenvectorUnitary
    let y : n → ℝ := Uᵀ *ᵥ x
    x ⬝ᵥ (A *ᵥ x) = ∑ i : n, hA.eigenvalues i * (y i) ^ 2 ∧
      x ⬝ᵥ x = ∑ i : n, (y i) ^ 2 ∧
      ((∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0) ↔ ∀ i : n, hA.eigenvalues i = 0 → y i = 0) := by
  intro U y
  have hU_mul : U * Uᵀ = 1 := real_eigenvectorUnitary_mul_transpose hA
  have hU_mul' : Uᵀ * U = 1 := real_eigenvectorUnitary_transpose_mul hA
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := real_spectral_theorem hA
  have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i : n, hA.eigenvalues i * (y i) ^ 2 := by
    calc
      x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ x) := by
            conv_lhs => rw [hspec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ x)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : n, hA.eigenvalues i * (y i) ^ 2 := by
            simp only [y, dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : x ⬝ᵥ x = ∑ i : n, (y i) ^ 2 := by
    calc
      x ⬝ᵥ x = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hU_mul, Matrix.one_mulVec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : n, (y i) ^ 2 := by
            simp only [y, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  have horth :
      (∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0) ↔ ∀ i : n, hA.eigenvalues i = 0 → y i = 0 := by
    constructor
    · intro h i hi
      let v : n → ℝ := U *ᵥ Pi.single i 1
      have hAv : A *ᵥ v = 0 := by
        have hstep : A *ᵥ v = U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ Pi.single i 1) := by
          calc
            A *ᵥ v = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ (U *ᵥ Pi.single i 1) := by
                  conv_lhs => rw [hspec]
            _ = (U * Matrix.diagonal hA.eigenvalues * (Uᵀ * U)) *ᵥ Pi.single i 1 := by
                  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (U * Matrix.diagonal hA.eigenvalues) *ᵥ Pi.single i 1 := by
                  rw [hU_mul', Matrix.mul_one]
            _ = U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ Pi.single i 1) := by
                  rw [← Matrix.mulVec_mulVec]
        rw [hstep]
        have hd0 : Matrix.diagonal hA.eigenvalues *ᵥ Pi.single i (1 : ℝ) = 0 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [Matrix.mulVec_diagonal, hi]
          · simp [Matrix.mulVec_diagonal, hji]
        rw [hd0, Matrix.mulVec_zero]
      have hvx := h v hAv
      dsimp [v] at hvx
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hvx
      simpa [y, dotProduct, Pi.single_apply] using hvx
    · intro h v hv
      have hUv : Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v) = 0 := by
        have h1 : Uᵀ *ᵥ (A *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
        have h2 : Uᵀ *ᵥ (A *ᵥ v) = Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v) := by
          calc
            Uᵀ *ᵥ (A *ᵥ v) = Uᵀ *ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ v) := by
                  conv_lhs => rw [hspec]
            _ = ((Uᵀ * U) * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ v := by
                  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
                    ← Matrix.mul_assoc Uᵀ U]
            _ = Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ v) := by
                  rw [hU_mul', Matrix.one_mul, ← Matrix.mulVec_mulVec]
        rw [← h2, h1]
      calc
        v ⬝ᵥ x = v ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hU_mul, Matrix.one_mulVec]
        _ = (Uᵀ *ᵥ v) ⬝ᵥ y := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ i : n, (Uᵀ *ᵥ v) i * y i := rfl
        _ = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              by_cases hi : hA.eigenvalues i = 0
              · rw [h i hi, mul_zero]
              · have hvi := congrFun hUv i
                simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hvi
                have hzero : (Uᵀ *ᵥ v) i = 0 := (mul_eq_zero.mp hvi).resolve_left hi
                rw [hzero, zero_mul]
  exact ⟨hquad, hnorm, horth⟩

/-- Exact spectral identification of `minNonzeroEigenvalue`: for `A ⪰ 0` with `A ≠ 0`,
`minNonzeroEigenvalue A` equals the minimum of the nonzero eigenvalues of `A`. -/
theorem minNonzeroEigenvalue_eq_finset_inf' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    let S : Finset n := Finset.univ.filter fun i ↦ hA.isHermitian.eigenvalues i ≠ 0
    ∃ hS : S.Nonempty, minNonzeroEigenvalue A = S.inf' hS hA.isHermitian.eigenvalues := by
  intro S
  have hHerm := hA.isHermitian
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : n, hHerm.eigenvalues i = 0 := by
      intro i
      by_contra hne
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    have hdiag0 : Matrix.diagonal hHerm.eigenvalues = 0 := by
      ext i j
      simp [Matrix.diagonal, hall0]
    have hA0 : A = 0 := by
      have hspec := real_spectral_theorem hHerm
      rw [hspec, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
    exact hAne hA0
  refine ⟨hS, ?_⟩
  let m := S.inf' hS hHerm.eigenvalues
  obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS hHerm.eigenvalues
  let R : Set ℝ := {r : ℝ | ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ (∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0) ∧
    r = x ⬝ᵥ (A *ᵥ x)}
  have hU_mul' : (hHerm.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
      (hHerm.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    real_eigenvectorUnitary_transpose_mul hHerm
  have hm_mem : m ∈ R := by
    let x₀ : n → ℝ := (hHerm.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single i₀ 1
    have hy₀ : (hHerm.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x₀ = Pi.single i₀ 1 := by
      dsimp [x₀]
      rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    obtain ⟨hquad, hnorm, horth⟩ := spectral_quadForm_eq hHerm x₀
    refine ⟨x₀, ?_, ?_, ?_⟩
    · rw [hnorm, hy₀]
      simp [Pi.single_apply]
    · rw [horth, hy₀]
      intro j hj
      have hji : j ≠ i₀ := by
        intro heq
        subst heq
        exact (Finset.mem_filter.mp hi₀S).2 hj
      simp [hji]
    · dsimp [m]
      rw [hquad, hy₀, hi₀_eq]
      simp [Pi.single_apply]
  have hm_lb : ∀ r ∈ R, m ≤ r := by
    rintro r ⟨x, hxn, hx_orth, rfl⟩
    obtain ⟨hquad, hnorm, horth⟩ := spectral_quadForm_eq hHerm x
    have hy0 := horth.mp hx_orth
    rw [hquad]
    have hsum_le :
        ∑ i : n, m * (((hHerm.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x) i) ^ 2 ≤
          ∑ i : n, hHerm.eigenvalues i *
            (((hHerm.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x) i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : hHerm.eigenvalues i = 0
      · rw [hy0 i hi]; simp
      · have hle : m ≤ hHerm.eigenvalues i :=
          Finset.inf'_le hHerm.eigenvalues (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    rw [← Finset.mul_sum, ← hnorm, hxn, mul_one] at hsum_le
    exact hsum_le
  exact IsLeast.csInf_eq ⟨hm_mem, hm_lb⟩

/-- For `A ⪰ 0` with `A ≠ 0`, `minNonzeroEigenvalue A > 0`. -/
theorem minNonzeroEigenvalue_pos {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (hAne : A ≠ 0) :
    0 < minNonzeroEigenvalue A := by
  classical
  obtain ⟨hS, heq⟩ := minNonzeroEigenvalue_eq_finset_inf' hA hAne
  rw [heq, Finset.lt_inf'_iff]
  intro i hi
  have hne : hA.isHermitian.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hne)

/-- Pointwise SDP characterization of the smallest nonzero eigenvalue (`initial.tex`, Prop. 9):
for `A ⪰ 0` with `A ≠ 0` and an orthonormal kernel basis `K`,
`λ_min^+(A) = max { γ | ∃ β, γ I ⪯ A + β K K^T }`. -/
theorem isGreatest_mineig_sdp_of_posSemidef {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAne : A ≠ 0)
    {K : Matrix n κ ℝ} (hK : IsOrthonormalKernelBasis A K) :
    IsGreatest
      {γ : ℝ | ∃ β : ℝ, (A + β • (K * Kᵀ) - γ • (1 : Matrix n n ℝ)).PosSemidef}
      (minNonzeroEigenvalue A) := by
  have hHerm := hA.isHermitian
  let γ₀ := minNonzeroEigenvalue A
  refine ⟨⟨γ₀, ?_⟩, ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
    · have hAt : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm
      simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAt]
    · let z₁ : n → ℝ := (K * Kᵀ) *ᵥ z
      let z₂ : n → ℝ := z - z₁
      have hz : z = z₁ + z₂ := by dsimp [z₂]; abel
      have hAz₁ : A *ᵥ z₁ = 0 := by
        dsimp [z₁]
        rw [Matrix.mulVec_mulVec, mul_kernelProj_eq_zero hK, Matrix.zero_mulVec]
      have hPz₁ : (K * Kᵀ) *ᵥ z₁ = z₁ := by
        dsimp [z₁]
        rw [Matrix.mulVec_mulVec, kernelProj_mul_self hK.1]
      have hPz₂ : (K * Kᵀ) *ᵥ z₂ = 0 := by
        dsimp [z₂]
        rw [Matrix.mulVec_sub, hPz₁, sub_self]
      have hAt : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm
      have horth₁₂ : z₁ ⬝ᵥ z₂ = 0 := by
        calc
          z₁ ⬝ᵥ z₂ = ((K * Kᵀ) *ᵥ z) ⬝ᵥ z₂ := rfl
          _ = z ⬝ᵥ ((K * Kᵀ) *ᵥ z₂) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
                have hPt : (K * Kᵀ)ᵀ = K * Kᵀ := by simp
                rw [hPt, dotProduct_comm]
          _ = 0 := by rw [hPz₂, dotProduct_zero]
      have horth_z₂ : ∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ z₂ = 0 := by
        intro v hv
        have hmem : v ∈ LinearMap.range K.mulVecLin := by
          rw [hK.2, LinearMap.mem_ker, Matrix.mulVecLin_apply]
          exact hv
        rcases hmem with ⟨y, rfl⟩
        have hPv : (K * Kᵀ) *ᵥ (K.mulVecLin y) = K.mulVecLin y := by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hK.1, Matrix.mul_one]
        calc
          (K.mulVecLin y) ⬝ᵥ z₂ = ((K * Kᵀ) *ᵥ (K.mulVecLin y)) ⬝ᵥ z₂ := by rw [hPv]
          _ = (K.mulVecLin y) ⬝ᵥ ((K * Kᵀ) *ᵥ z₂) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
                have hPt : (K * Kᵀ)ᵀ = K * Kᵀ := by simp
                rw [hPt, dotProduct_comm]
          _ = 0 := by rw [hPz₂, dotProduct_zero]
      have hAz₂_orth : z₁ ⬝ᵥ (A *ᵥ z₂) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, hAz₁, zero_dotProduct]
      have hquad_z₂ : γ₀ * (z₂ ⬝ᵥ z₂) ≤ z₂ ⬝ᵥ (A *ᵥ z₂) := by
        by_cases hz₂0 : z₂ = 0
        · simp [hz₂0]
        · have hpos : 0 < z₂ ⬝ᵥ z₂ := by
            have hnn : 0 ≤ z₂ ⬝ᵥ z₂ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z₂ i)
            refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hz₂0 ?_)
            ext i
            exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
              (fun j _ ↦ mul_self_nonneg (z₂ j))).mp h0 i (Finset.mem_univ i))
          let s : ℝ := Real.sqrt (z₂ ⬝ᵥ z₂)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
          let x : n → ℝ := s⁻¹ • z₂
          have hsq : s * s = z₂ ⬝ᵥ z₂ := Real.mul_self_sqrt hpos.le
          have hxn : x ⬝ᵥ x = 1 := by
            dsimp [x]
            rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
            field_simp [hs_pos.ne']
            linarith
          have hx_orth : ∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0 := by
            intro v hv
            dsimp [x]
            rw [dotProduct_smul, smul_eq_mul, horth_z₂ v hv, mul_zero]
          have hle : γ₀ ≤ x ⬝ᵥ (A *ᵥ x) := by
            have hbdd : BddBelow {r : ℝ | ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧
                (∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0) ∧ r = x ⬝ᵥ (A *ᵥ x)} := by
              refine ⟨0, ?_⟩
              rintro r ⟨w, -, -, rfl⟩
              simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 w
            exact csInf_le hbdd ⟨x, hxn, hx_orth, rfl⟩
          have hscale : x ⬝ᵥ (A *ᵥ x) = (z₂ ⬝ᵥ (A *ᵥ z₂)) / (z₂ ⬝ᵥ z₂) := by
            dsimp [x]
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
            have hsq2 : s ^ 2 = z₂ ⬝ᵥ z₂ := by rw [sq, hsq]
            field_simp [hs_pos.ne', hpos.ne']
            rw [hsq2]
            ring
          rw [hscale, le_div_iff₀ hpos] at hle
          exact hle
      have hexpand :
          z ⬝ᵥ ((A + γ₀ • (K * Kᵀ) - γ₀ • (1 : Matrix n n ℝ)) *ᵥ z) =
            z₂ ⬝ᵥ (A *ᵥ z₂) - γ₀ * (z₂ ⬝ᵥ z₂) := by
        rw [hz]
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_add, hAz₁, hPz₁, hPz₂, zero_add, dotProduct_sub,
          dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul, hAz₂_orth, horth₁₂,
          dotProduct_zero]
        rw [dotProduct_comm z₂ z₁, horth₁₂]
        ring
      rw [star_trivial, hexpand]
      linarith
  · rintro γ ⟨β, hβ⟩
    have h2 := Matrix.posSemidef_iff_dotProduct_mulVec.mp hβ
    obtain ⟨hS, heq⟩ := minNonzeroEigenvalue_eq_finset_inf' hA hAne
    obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS hHerm.eigenvalues
    let x₀ : n → ℝ := (hHerm.eigenvectorUnitary : Matrix n n ℝ) *ᵥ Pi.single i₀ 1
    have hU_mul' : (hHerm.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
        (hHerm.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
      real_eigenvectorUnitary_transpose_mul hHerm
    have hy₀ : (hHerm.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x₀ = Pi.single i₀ 1 := by
      dsimp [x₀]
      rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    obtain ⟨hquad, hnorm, horth⟩ := spectral_quadForm_eq hHerm x₀
    have hx₀_norm : x₀ ⬝ᵥ x₀ = 1 := by
      rw [hnorm, hy₀]; simp [Pi.single_apply]
    have hx₀_quad : x₀ ⬝ᵥ (A *ᵥ x₀) = minNonzeroEigenvalue A := by
      rw [heq, hi₀_eq, hquad, hy₀]
      simp [Pi.single_apply]
    have hx₀_orth : ∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x₀ = 0 := by
      rw [horth, hy₀]
      intro j hj
      have hji : j ≠ i₀ := by
        intro hEq; subst hEq; exact (Finset.mem_filter.mp hi₀S).2 hj
      simp [hji]
    have hPx₀ : (K * Kᵀ) *ᵥ x₀ = 0 := by
      have hKt : Kᵀ *ᵥ x₀ = 0 := by
        ext j
        have hcol : A *ᵥ (K.mulVecLin (Pi.single j 1)) = 0 := by
          have hmem : K.mulVecLin (Pi.single j 1) ∈ LinearMap.ker A.mulVecLin := by
            rw [← hK.2]; exact ⟨Pi.single j 1, rfl⟩
          exact LinearMap.mem_ker.mp hmem
        have hv0 := hx₀_orth _ hcol
        rw [Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose] at hv0
        simpa [dotProduct, Pi.single_apply] using hv0
      rw [← Matrix.mulVec_mulVec, hKt, Matrix.mulVec_zero]
    have hnn := h2.2 x₀
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hPx₀, smul_zero, add_zero, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hx₀_quad, hx₀_norm, mul_one] at hnn
    linarith

end MatrixSpectralSDP

end Papers.arxiv_2602_03763
