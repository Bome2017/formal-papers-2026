module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Min Roh, Chao Yang, Jonathan Engel,
   Matthew L. Dai, "Lanczos Method for QRPA Strength Functions in Atomic Nuclei",
   arXiv:2607.01114 (v1), https://arxiv.org/abs/2607.01114v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01114.CasidaReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lanczos Normalization Bridge, Transition Amplitudes, Symmetry Sectors, and 5-Step Matvec

Formalization under standard Lean axioms of the Lanczos-to-Casida eigenvector normalization bridge
($X - Y = Z \Theta^{1/4}$, $X + Y = K Z \Theta^{-1/4}$), full-dimension eigendecomposition and
Lorentzian strength recovery, axial symmetry-sector Krylov invariance, and the 5-step matrix-free
$MK$ matvec ($6m$ total matvecs) from `arXiv:2607.01114v1`.

## Main declarations

- `Papers.arxiv_2607_01114.casida_to_mkEigen_normalization`,
  `Papers.arxiv_2607_01114.IsCasidaLanczosEigendecomp`,
  `Papers.arxiv_2607_01114.casidaEigendecomp_of_mkEigendecomp`,
  `Papers.arxiv_2607_01114.casidaEigendecomp_of_full_mkLanczos`.
- `Papers.arxiv_2607_01114.lanczosPosAmplitudes`,
  `Papers.arxiv_2607_01114.lanczosNegAmplitudes`,
  `Papers.arxiv_2607_01114.smearedStrengthFunction`,
  `Papers.arxiv_2607_01114.smearedStrengthFunction_eq_neg_im_resolvent`,
  `Papers.arxiv_2607_01114.lorentzianStrength_lanczos_eq_casida_of_full`.
- `Papers.arxiv_2607_01114.symmetrySector`, `Papers.arxiv_2607_01114.krylov_mem_sector_of_mem`,
  `Papers.arxiv_2607_01114.fieldSum_krylov_mem_sector`,
  `Papers.arxiv_2607_01114.lanczosCols_mem_sector_of_unreduced`.
- `Papers.arxiv_2607_01114.fiveStepMKMatvec`,
  `Papers.arxiv_2607_01114.fiveStepMKMatvec_eq_mulVec`,
  `Papers.arxiv_2607_01114.lanczosMatvecCount_eq`,
  `Papers.arxiv_2607_01114.qrpa_casida_lanczos_fin_two_witness`.

## Source correspondence

`main.tex` (`arXiv:2607.01114v1`): Section 3.2
(`\label{eq:normal1}`--`\label{eq:Si}`) and Section 4.1.2.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix
open Polynomial

noncomputable section

namespace Papers.arxiv_2607_01114

/-! ### 5. Normalization Bridge and Full-Dimension Casida Reconstruction -/

section NormalizationBridge

private lemma sqrt_sqrt_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sqrt (Real.sqrt x) :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

private lemma sqrt_sqrt_mul_self (x : ℝ) :
    Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
  Real.mul_self_sqrt (Real.sqrt_nonneg x)

private lemma sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 from by ring,
    Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

private lemma sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [← show (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x from by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num,
    Real.sqrt_sq (Real.rpow_nonneg hx (1 / 4 : ℝ))]

private lemma inv_sqrt_sqrt_eq_rpow_neg_quarter {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x))⁻¹ = x ^ (-1 / 4 : ℝ) := by
  rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hx, sqrt_sqrt_eq_rpow_quarter hx]

private lemma matrix_bilin_add_sub {n : Type*} [Fintype n] (U V W Z : Matrix n n ℝ) :
    (U + V) * (W + Z) + (U - V) * (W - Z) = (2 : ℝ) • (U * W + V * Z) ∧
    (U + V) * (W + Z) - (U - V) * (W - Z) = (2 : ℝ) • (U * Z + V * W) := by
  constructor <;>
  · simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, two_smul]; abel

private lemma casida_from_diff_sums {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hK_mul : (A - B) * (X - Y) = (X + Y) * Matrix.diagonal ω)
    (hM_mul : (A + B) * (X + Y) = (X - Y) * Matrix.diagonal ω)
    (hOrth1 : (X + Y) * (X - Y)ᵀ = 1) (hOrth2 : (X - Y)ᵀ * (X + Y) = 1)
    (hOrth3 : (X - Y) * (X + Y)ᵀ = 1) (hOrth4 : (X + Y)ᵀ * (X - Y) = 1) :
    Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)) ∧
    (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
        Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ ∧
    Xᵀ * X - Yᵀ * Y = 1 ∧ Xᵀ * Y - Yᵀ * X = 0 ∧
    X * Xᵀ - Y * Yᵀ = 1 ∧ X * Yᵀ - Y * Xᵀ = 0 := by
  have h1' : (X + Y) * (Xᵀ - Yᵀ) = 1 := by rwa [← Matrix.transpose_sub]
  have h2' : (Xᵀ - Yᵀ) * (X + Y) = 1 := by rwa [← Matrix.transpose_sub]
  have h3' : (X - Y) * (Xᵀ + Yᵀ) = 1 := by rwa [← Matrix.transpose_add]
  have h4' : (Xᵀ + Yᵀ) * (X - Y) = 1 := by rwa [← Matrix.transpose_add]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h11 : Xᵀ * X - Yᵀ * Y = 1 := (smul_right_injective (Matrix n n ℝ) h2ne (by
    have h := (matrix_bilin_add_sub Xᵀ Yᵀ X (-Y)).1
    rwa [← sub_eq_add_neg X Y, sub_neg_eq_add X Y, h4', h2', ← two_smul ℝ 1,
      Matrix.mul_neg, ← sub_eq_add_neg (Xᵀ * X) (Yᵀ * Y)] at h)).symm
  have h12 : Xᵀ * Y - Yᵀ * X = 0 := by
    have h := (matrix_bilin_add_sub Xᵀ Yᵀ X (-Y)).2
    rw [← sub_eq_add_neg X Y, sub_neg_eq_add X Y, h4', h2', sub_self,
      Matrix.mul_neg, add_comm, ← sub_eq_add_neg (Yᵀ * X) (Xᵀ * Y)] at h
    rw [← neg_sub, neg_eq_zero]
    exact smul_right_injective (Matrix n n ℝ) h2ne
      (by change (2 : ℝ) • (Yᵀ * X - Xᵀ * Y) = (2 : ℝ) • 0; rw [smul_zero, ← h])
  have h21 : X * Xᵀ - Y * Yᵀ = 1 := (smul_right_injective (Matrix n n ℝ) h2ne (by
    have h := (matrix_bilin_add_sub X Y Xᵀ (-Yᵀ)).1
    rwa [← sub_eq_add_neg Xᵀ Yᵀ, sub_neg_eq_add Xᵀ Yᵀ, h1', h3', ← two_smul ℝ 1,
      Matrix.mul_neg, ← sub_eq_add_neg (X * Xᵀ) (Y * Yᵀ)] at h)).symm
  have h22 : X * Yᵀ - Y * Xᵀ = 0 := by
    have h := (matrix_bilin_add_sub X Y Xᵀ (-Yᵀ)).2
    rw [← sub_eq_add_neg Xᵀ Yᵀ, sub_neg_eq_add Xᵀ Yᵀ, h1', h3', sub_self,
      Matrix.mul_neg, add_comm, ← sub_eq_add_neg (Y * Xᵀ) (X * Yᵀ)] at h
    rw [← neg_sub, neg_eq_zero]
    exact smul_right_injective (Matrix n n ℝ) h2ne
      (by change (2 : ℝ) • (Y * Xᵀ - X * Yᵀ) = (2 : ℝ) • 0; rw [smul_zero, ← h])
  have hSymp : (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
      Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ := by
    rw [Matrix.realParticleHoleEigenvectorMatrix_def, Matrix.signatureMatrix_def,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    rw [Matrix.fromBlocks_inj]
    refine ⟨by simpa [sub_eq_add_neg] using h11, by simpa [sub_eq_add_neg] using h12,
      by simpa [sub_eq_add_neg] using show Yᵀ * X - Xᵀ * Y = 0 by rw [← neg_sub, h12, neg_zero],
      by simpa [sub_eq_add_neg] using show Yᵀ * Y - Xᵀ * X = -1 by rw [← neg_sub, h11]⟩
  have hAX_BY : A * X + B * Y = X * Matrix.diagonal ω :=
    smul_right_injective (Matrix n n ℝ) h2ne (by
      dsimp only; rw [← (matrix_bilin_add_sub A B X Y).1, hM_mul, hK_mul, ← Matrix.add_mul,
        show (X - Y) + (X + Y) = (2 : ℝ) • X by rw [two_smul]; abel, Matrix.smul_mul])
  have hBX_AY : B * X + A * Y = -(Y * Matrix.diagonal ω) :=
    smul_right_injective (Matrix n n ℝ) h2ne (by
      dsimp only; rw [add_comm (B * X) (A * Y), ← (matrix_bilin_add_sub A B X Y).2, hM_mul,
        hK_mul, ← Matrix.sub_mul, show (X - Y) - (X + Y) = (2 : ℝ) • (-Y) by rw [two_smul]; abel,
        Matrix.smul_mul, Matrix.neg_mul])
  have hEig : Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)) := by
    rw [Matrix.realParticleHoleMatrix_def, Matrix.realParticleHoleEigenvectorMatrix_def,
      Matrix.signatureMatrix_def, show Matrix.diagonal (Sum.elim ω (-ω)) =
        Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (-Matrix.diagonal ω) from by
          rw [Matrix.diagonal_neg ω]; exact (Matrix.fromBlocks_diagonal ω (-ω)).symm,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.fromBlocks_inj]
    exact ⟨hAX_BY, by rw [Matrix.mul_neg, add_comm, hBX_AY], hBX_AY,
      by rw [Matrix.mul_neg, neg_neg, add_comm, hAX_BY]⟩
  exact ⟨hEig, hSymp, h11, h12, h21, h22⟩

/-- Lanczos-reconstructed sum factor $X_m^{(+)} := K Z_m \Theta_m^{-1/4}$. -/
def lanczosApproxAdd {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) : Matrix n k ℝ :=
  K * Z * Matrix.diagonal (fun j ↦ (Real.sqrt (Real.sqrt (θ j)))⁻¹)
/-- Definitional expansion of `lanczosApproxAdd`. -/
theorem lanczosApproxAdd_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) :
    lanczosApproxAdd K Z θ =
      K * Z * Matrix.diagonal (fun j ↦ (Real.sqrt (Real.sqrt (θ j)))⁻¹) := rfl
/-- `Real.rpow` form of `lanczosApproxAdd` when `∀ j, 0 ≤ θ j`. -/
theorem lanczosApproxAdd_eq_rpow {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) {θ : k → ℝ} (hθ : ∀ j, 0 ≤ θ j) :
    lanczosApproxAdd K Z θ = K * Z * Matrix.diagonal (fun j ↦ (θ j) ^ (-1 / 4 : ℝ)) := by
  rw [lanczosApproxAdd_def]; congr 2; ext j; exact inv_sqrt_sqrt_eq_rpow_neg_quarter (hθ j)

/-- Lanczos-reconstructed difference factor $X_m^{(-)} := Z_m \Theta_m^{1/4}$. -/
def lanczosApproxSub {n k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix n k ℝ) (θ : k → ℝ) : Matrix n k ℝ :=
  Z * Matrix.diagonal (fun j ↦ Real.sqrt (Real.sqrt (θ j)))
/-- Definitional expansion of `lanczosApproxSub`. -/
theorem lanczosApproxSub_def {n k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix n k ℝ) (θ : k → ℝ) :
    lanczosApproxSub Z θ = Z * Matrix.diagonal (fun j ↦ Real.sqrt (Real.sqrt (θ j))) := rfl
/-- `Real.rpow` form of `lanczosApproxSub` when `∀ j, 0 ≤ θ j`. -/
theorem lanczosApproxSub_eq_rpow {n k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix n k ℝ) {θ : k → ℝ} (hθ : ∀ j, 0 ≤ θ j) :
    lanczosApproxSub Z θ = Z * Matrix.diagonal (fun j ↦ (θ j) ^ (1 / 4 : ℝ)) := by
  rw [lanczosApproxSub_def]; congr 2; ext j; exact sqrt_sqrt_eq_rpow_quarter (hθ j)

/-- Lanczos-reconstructed forward QRPA amplitude matrix $X_m$. -/
def lanczosReconstructedX {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) : Matrix n k ℝ :=
  (1 / 2 : ℝ) • (lanczosApproxAdd K Z θ + lanczosApproxSub Z θ)
/-- Definitional expansion of `lanczosReconstructedX`. -/
theorem lanczosReconstructedX_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) :
    lanczosReconstructedX K Z θ =
      (1 / 2 : ℝ) • (lanczosApproxAdd K Z θ + lanczosApproxSub Z θ) := rfl

/-- Lanczos-reconstructed backward QRPA amplitude matrix $Y_m$. -/
def lanczosReconstructedY {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) : Matrix n k ℝ :=
  (1 / 2 : ℝ) • (lanczosApproxAdd K Z θ - lanczosApproxSub Z θ)
/-- Definitional expansion of `lanczosReconstructedY`. -/
theorem lanczosReconstructedY_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) :
    lanczosReconstructedY K Z θ =
      (1 / 2 : ℝ) • (lanczosApproxAdd K Z θ - lanczosApproxSub Z θ) := rfl

/-- Sum identity `lanczosReconstructedX + lanczosReconstructedY = lanczosApproxAdd`. -/
@[simp, grind =] theorem lanczosReconstructedX_add_Y {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) :
    lanczosReconstructedX K Z θ + lanczosReconstructedY K Z θ = lanczosApproxAdd K Z θ := by
  ext i j; simp [lanczosReconstructedX_def, lanczosReconstructedY_def]; ring

/-- Difference identity `lanczosReconstructedX - lanczosReconstructedY = lanczosApproxSub`. -/
@[simp, grind =] theorem lanczosReconstructedX_sub_Y {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) :
    lanczosReconstructedX K Z θ - lanczosReconstructedY K Z θ = lanczosApproxSub Z θ := by
  ext i j; simp [lanczosReconstructedX_def, lanczosReconstructedY_def]; ring

/-- Forward normalization bridge from a real Casida eigendecomposition `(X, Y, ω)` to the
$K$-orthonormal eigendecomposition of $MK$. -/
theorem casida_to_mkEigen_normalization {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ} (hω : ∀ i, 0 < ω i)
    (hEig : Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
      Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    let Z := (X - Y) * Matrix.diagonal (fun i ↦ (Real.sqrt (ω i))⁻¹)
    let θ : n → ℝ := fun i ↦ ω i ^ 2
    (X - Y)ᵀ * K * (X - Y) = Matrix.diagonal ω ∧ (M * K) * Z = Z * Matrix.diagonal θ ∧
      Matrix.IsQOrthonormal K Z ∧ (∀ i, 0 < θ i ∧ Real.sqrt (θ i) = ω i) ∧
      X - Y = Z * Matrix.diagonal (fun i ↦ Real.sqrt (ω i)) ∧
      X - Y = Z * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (θ i))) ∧
      X + Y = K * Z * Matrix.diagonal (fun i ↦ (Real.sqrt (ω i))⁻¹) ∧
      X + Y = K * Z * Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (θ i)))⁻¹) := by
  intro M K Z θ
  have hred := Matrix.sub_transpose_mul_sub_mul_sub hEig hU
  have hMK : (M * K) * Z = Z * Matrix.diagonal θ := by
    dsimp only [M, K, Z, θ]
    rw [qrpaStiffnessMatrix_def, qrpaMassInvMatrix_def, ← Matrix.mul_assoc ((A + B) * (A - B)),
      Matrix.add_mul_sub_mul_sub_eq_diagonal_sq hEig, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2; ext i; ring
  have hZ : Matrix.IsQOrthonormal K Z := by
    rw [Matrix.isQOrthonormal_def]; dsimp only [Z, K]
    rw [qrpaMassInvMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A - B) (X - Y), ← Matrix.mul_assoc ((X - Y)ᵀ) ((A - B) * (X - Y)),
      ← Matrix.mul_assoc ((X - Y)ᵀ) (A - B) (X - Y),
      hred, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    have hs_ne : Real.sqrt (ω i) ≠ 0 := (Real.sqrt_pos.mpr (hω i)).ne'
    nth_rewrite 2 [← Real.mul_self_sqrt (hω i).le]
    rw [mul_assoc (Real.sqrt (ω i)), mul_inv_cancel₀ hs_ne, mul_one, inv_mul_cancel₀ hs_ne]
  have hθ_prop : ∀ i, 0 < θ i ∧ Real.sqrt (θ i) = ω i := fun i ↦
    ⟨sq_pos_of_pos (hω i), Real.sqrt_sq (hω i).le⟩
  have hSub_ω : X - Y = Z * Matrix.diagonal (fun i ↦ Real.sqrt (ω i)) := by
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, show
      Matrix.diagonal (fun i ↦ (Real.sqrt (ω i))⁻¹ * Real.sqrt (ω i)) = 1 from by
        rw [← Matrix.diagonal_one]; congr 1; ext i
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hω i)).ne', Matrix.mul_one]
  have hAdd_ω : X + Y = K * Z * Matrix.diagonal (fun i ↦ (Real.sqrt (ω i))⁻¹) := by
    have hK_mul := Matrix.sub_mul_sub_eq_add_mul_diagonal hEig
    have h1 : Matrix.diagonal ω * Matrix.diagonal (fun i ↦ (ω i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      exact mul_inv_cancel₀ (hω i).ne'
    calc X + Y = (X + Y) * (Matrix.diagonal ω * Matrix.diagonal (fun i ↦ (ω i)⁻¹)) := by
          rw [h1, Matrix.mul_one]
      _ = K * Z * (Matrix.diagonal (fun i ↦ Real.sqrt (ω i)) *
            Matrix.diagonal (fun i ↦ (ω i)⁻¹)) := by
          dsimp only [K]; rw [qrpaMassInvMatrix_def, ← Matrix.mul_assoc, ← hK_mul, hSub_ω]
          simp only [Matrix.mul_assoc]
      _ = K * Z * Matrix.diagonal (fun i ↦ (Real.sqrt (ω i))⁻¹) := by
          rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i
          have hs_ne : Real.sqrt (ω i) ≠ 0 := (Real.sqrt_pos.mpr (hω i)).ne'
          have hs : Real.sqrt (ω i) * Real.sqrt (ω i) = ω i := Real.mul_self_sqrt (hω i).le
          nth_rewrite 2 [← hs]
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  exact ⟨hred, hMK, hZ, hθ_prop, hSub_ω,
    by rw [hSub_ω]; congr 2; ext i; rw [(hθ_prop i).2], hAdd_ω,
    by rw [hAdd_ω]; congr 2; ext i; rw [(hθ_prop i).2]⟩

/-- Postcondition asserting that the Lanczos-reconstructed `(X, Y, ω)` from `(K, Z, θ)` satisfies
positive excitation frequencies, the real particle-hole Casida eigensystem, $J$-symplectic
orthonormality/completeness, and the $K$-diagonalization identities. -/
def IsCasidaLanczosEigendecomp {n : Type*} [Fintype n] [DecidableEq n]
    (A B K Z : Matrix n n ℝ) (θ : n → ℝ) : Prop :=
  let ω := mkLanczosApproxFreqs θ
  let X := lanczosReconstructedX K Z θ; let Y := lanczosReconstructedY K Z θ
  (∀ i, 0 < ω i) ∧
    Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)) ∧
    (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
        Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ ∧
    Xᵀ * X - Yᵀ * Y = 1 ∧ Xᵀ * Y - Yᵀ * X = 0 ∧
    X * Xᵀ - Y * Yᵀ = 1 ∧ X * Yᵀ - Y * Xᵀ = 0 ∧
    (X - Y)ᵀ * K * (X - Y) = Matrix.diagonal ω ∧
    X - Y = Z * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (θ i))) ∧
    X + Y = K * Z * Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (θ i)))⁻¹)

/-- Iff characterization of `IsCasidaLanczosEigendecomp`. -/
theorem isCasidaLanczosEigendecomp_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A B K Z : Matrix n n ℝ) (θ : n → ℝ) :
    IsCasidaLanczosEigendecomp A B K Z θ ↔
      (let ω := mkLanczosApproxFreqs θ
       let X := lanczosReconstructedX K Z θ; let Y := lanczosReconstructedY K Z θ
       (∀ i, 0 < ω i) ∧
         Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
           Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
             Matrix.diagonal (Sum.elim ω (-ω)) ∧
         (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
             Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ ∧
         Xᵀ * X - Yᵀ * Y = 1 ∧ Xᵀ * Y - Yᵀ * X = 0 ∧
         X * Xᵀ - Y * Yᵀ = 1 ∧ X * Yᵀ - Y * Xᵀ = 0 ∧
         (X - Y)ᵀ * K * (X - Y) = Matrix.diagonal ω ∧
         X - Y = Z * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (θ i))) ∧
         X + Y = K * Z * Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (θ i)))⁻¹)) :=
  Iff.rfl

/-- Converse Casida reconstruction from any $K$-orthonormal eigendecomposition
`MK * Z = Z * Matrix.diagonal θ` with `Zᵀ * K * Z = 1` and `∀ i, 0 < θ i`. -/
theorem casidaEigendecomp_of_mkEigendecomp {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ}
    {Z : Matrix n n ℝ} {θ : n → ℝ} (hθ : ∀ i, 0 < θ i)
    (hZ : Matrix.IsQOrthonormal (qrpaMassInvMatrix A B) Z)
    (hMKZ : (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) * Z = Z * Matrix.diagonal θ) :
    IsCasidaLanczosEigendecomp A B (qrpaMassInvMatrix A B) Z θ := by
  rw [isCasidaLanczosEigendecomp_iff]
  let K := qrpaMassInvMatrix A B; intro ω X Y
  have hω_pos : ∀ i, 0 < ω i := mkLanczosApproxFreqs_pos hθ
  have hXY_add : X + Y = lanczosApproxAdd K Z θ := lanczosReconstructedX_add_Y K Z θ
  have hXY_sub : X - Y = lanczosApproxSub Z θ := lanczosReconstructedX_sub_Y K Z θ
  let D_p : Matrix n n ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (θ i)))
  let D_n : Matrix n n ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (θ i)))⁻¹)
  have hDpDn : D_p * D_n = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (sqrt_sqrt_pos (hθ i)).ne'
  have hDn_ω : D_n * Matrix.diagonal ω = D_p := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; dsimp only [ω]
    rw [mkLanczosApproxFreqs_apply]
    have hs_ne : Real.sqrt (Real.sqrt (θ i)) ≠ 0 := (sqrt_sqrt_pos (hθ i)).ne'
    nth_rewrite 2 [← sqrt_sqrt_mul_self (θ i)]
    rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  have hθ_Dn : Matrix.diagonal θ * D_n = D_p * Matrix.diagonal ω := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i
    dsimp only [ω]; rw [mkLanczosApproxFreqs_apply]
    have hs_ne : Real.sqrt (Real.sqrt (θ i)) ≠ 0 := (sqrt_sqrt_pos (hθ i)).ne'
    have hsq := sqrt_sqrt_mul_self (θ i)
    nth_rewrite 1 [← sqrt_sqrt_pow_four (hθ i).le]
    rw [show Real.sqrt (Real.sqrt (θ i)) ^ 4 * (Real.sqrt (Real.sqrt (θ i)))⁻¹ =
        Real.sqrt (Real.sqrt (θ i)) *
        (Real.sqrt (Real.sqrt (θ i)) * Real.sqrt (Real.sqrt (θ i))) *
        (Real.sqrt (Real.sqrt (θ i)) * (Real.sqrt (Real.sqrt (θ i)))⁻¹) from by ring,
      hsq, mul_inv_cancel₀ hs_ne, mul_one]
  have hOrth2 : (X - Y)ᵀ * (X + Y) = 1 := by
    rw [hXY_sub, hXY_add, lanczosApproxSub_def, lanczosApproxAdd_def, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    change D_p * Zᵀ * (K * Z * D_n) = 1
    rw [← Matrix.mul_assoc (D_p * Zᵀ) (K * Z) D_n, Matrix.mul_assoc D_p Zᵀ (K * Z),
      ← Matrix.mul_assoc Zᵀ K Z, (Matrix.isQOrthonormal_def K Z).mp hZ, Matrix.mul_one, hDpDn]
  have hOrth4 : (X + Y)ᵀ * (X - Y) = 1 := by
    have hT := congrArg Matrix.transpose hOrth2
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hT
  have hK_mul : K * (X - Y) = (X + Y) * Matrix.diagonal ω := by
    rw [hXY_sub, hXY_add, lanczosApproxSub_def, lanczosApproxAdd_def]
    change K * (Z * D_p) = (K * Z * D_n) * Matrix.diagonal ω
    rw [← hDn_ω, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hM_mul : qrpaStiffnessMatrix A B * (X + Y) = (X - Y) * Matrix.diagonal ω := by
    rw [hXY_sub, hXY_add, lanczosApproxSub_def, lanczosApproxAdd_def]
    change qrpaStiffnessMatrix A B * (K * Z * D_n) = (Z * D_p) * Matrix.diagonal ω
    rw [← Matrix.mul_assoc _ (K * Z) D_n, ← Matrix.mul_assoc _ K Z, hMKZ, Matrix.mul_assoc,
      hθ_Dn, Matrix.mul_assoc]
  obtain ⟨hEig, hSymp, h11, h12, h21, h22⟩ := casida_from_diff_sums
    hK_mul hM_mul (mul_eq_one_comm.mp hOrth2) hOrth2 (mul_eq_one_comm.mp hOrth4) hOrth4
  exact ⟨hω_pos, hEig, hSymp, h11, h12, h21, h22,
    by rw [Matrix.mul_assoc, hK_mul, ← Matrix.mul_assoc, hOrth2, Matrix.one_mul],
    hXY_sub.trans (lanczosApproxSub_def Z θ), hXY_add.trans (lanczosApproxAdd_def K Z θ)⟩

/-- Full-dimension (`m = N` on `Fin N`) Casida eigendecomposition reconstruction from any
orthogonal spectral factorization `T * Y_m = Y_m * Matrix.diagonal θ` (`Y_mᵀ * Y_m = 1`). -/
theorem casidaEigendecomp_of_full_mkLanczos_of_tridiag_eigendecomp {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    {Y_m : Matrix (Fin N) (Fin N) ℝ} {θ : Fin N → ℝ}
    (hYm : Y_mᵀ * Y_m = 1) (hTYm : T * Y_m = Y_m * Matrix.diagonal θ) :
    IsCasidaLanczosEigendecomp A B (qrpaMassInvMatrix A B)
      (mkLanczosRitzVectors Q Y_m) θ := by
  exact casidaEigendecomp_of_mkEigendecomp
    (mkLanczos_ritzValues_pos_of_eigendecomp hH hLanczos hYm hTYm)
    (isQOrthonormal_mkLanczosRitzVectors hLanczos hYm)
    (hLanczos.mul_ritzVectors_of_residual_eq_zero
      (hLanczos.residual_eq_zero_of_card_eq (Fintype.card_fin N).symm (posDef_qrpaMassInvMatrix hH))
      hTYm)

/-- **Full-dimension Casida eigendecomposition reconstruction (`n = Fin N`)** at `m = N`. -/
theorem casidaEigendecomp_of_full_mkLanczos {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f) :
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    IsCasidaLanczosEigendecomp A B (qrpaMassInvMatrix A B)
      (mkLanczosRitzVectors Q (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ))
      hT.eigenvalues := by
  intro hT
  let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  exact casidaEigendecomp_of_full_mkLanczos_of_tridiag_eigendecomp hH hLanczos
    (by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Unitary.coe_star_mul_self hT.eigenvectorUnitary)
    (by nth_rewrite 1 [show T = U * Matrix.diagonal hT.eigenvalues *
          (star hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) from by
            simpa [U, Unitary.conjStarAlgAut_apply] using hT.spectral_theorem]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one])

end NormalizationBridge

/-! ### 6. Lanczos Transition Amplitudes and Full-Dimension Recovery -/

section LanczosTransitionAmplitudes

/-- Lanczos positive-frequency transition amplitude vector $S(\hat{F})$. -/
def lanczosPosAmplitudes {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) : k → ℝ :=
  (1 / 2 : ℝ) • ((lanczosApproxAdd K Z θ)ᵀ *ᵥ (F20 + F02) +
    (lanczosApproxSub Z θ)ᵀ *ᵥ (F20 - F02))
/-- Definitional expansion of `lanczosPosAmplitudes`. -/
theorem lanczosPosAmplitudes_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) :
    lanczosPosAmplitudes K Z θ F20 F02 = (1 / 2 : ℝ) •
      ((lanczosApproxAdd K Z θ)ᵀ *ᵥ (F20 + F02) + (lanczosApproxSub Z θ)ᵀ *ᵥ (F20 - F02)) := rfl
@[simp, grind =] theorem lanczosPosAmplitudes_apply {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) (j : k) :
    lanczosPosAmplitudes K Z θ F20 F02 j = (1 / 2 : ℝ) *
      (((lanczosApproxAdd K Z θ)ᵀ *ᵥ (F20 + F02)) j +
        ((lanczosApproxSub Z θ)ᵀ *ᵥ (F20 - F02)) j) := rfl

/-- Lanczos negative-frequency transition amplitude vector $\tilde{S}(\hat{F})$. -/
def lanczosNegAmplitudes {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) : k → ℝ :=
  (1 / 2 : ℝ) • ((lanczosApproxAdd K Z θ)ᵀ *ᵥ (F20 + F02) -
    (lanczosApproxSub Z θ)ᵀ *ᵥ (F20 - F02))
/-- Definitional expansion of `lanczosNegAmplitudes`. -/
theorem lanczosNegAmplitudes_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) :
    lanczosNegAmplitudes K Z θ F20 F02 = (1 / 2 : ℝ) •
      ((lanczosApproxAdd K Z θ)ᵀ *ᵥ (F20 + F02) - (lanczosApproxSub Z θ)ᵀ *ᵥ (F20 - F02)) := rfl
@[simp, grind =] theorem lanczosNegAmplitudes_apply {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) (j : k) :
    lanczosNegAmplitudes K Z θ F20 F02 j = (1 / 2 : ℝ) *
      (((lanczosApproxAdd K Z θ)ᵀ *ᵥ (F20 + F02)) j -
        ((lanczosApproxSub Z θ)ᵀ *ᵥ (F20 - F02)) j) := rfl

/-- Identification of `lanczosPosAmplitudes` with `reducedPosAmplitudes`. -/
theorem lanczosPosAmplitudes_eq_reducedPosAmplitudes {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) :
    lanczosPosAmplitudes K Z θ F20 F02 =
      reducedPosAmplitudes (lanczosReconstructedX K Z θ) (lanczosReconstructedY K Z θ)
        F20 F02 := by
  rw [lanczosPosAmplitudes_def, reducedPosAmplitudes_def, lanczosReconstructedX_add_Y,
    lanczosReconstructedX_sub_Y]

/-- Identification of `lanczosNegAmplitudes` with `reducedNegAmplitudes`. -/
theorem lanczosNegAmplitudes_eq_reducedNegAmplitudes {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n n ℝ) (Z : Matrix n k ℝ) (θ : k → ℝ) (F20 F02 : n → ℝ) :
    lanczosNegAmplitudes K Z θ F20 F02 =
      reducedNegAmplitudes (lanczosReconstructedX K Z θ) (lanczosReconstructedY K Z θ)
        F20 F02 := by
  rw [lanczosNegAmplitudes_def, reducedNegAmplitudes_def, lanczosReconstructedX_add_Y,
    lanczosReconstructedX_sub_Y]

/-- Exact recovery of `reducedPosAmplitudes` and `reducedNegAmplitudes` at full dimension. -/
theorem lanczosAmplitudes_eq_reducedAmplitudes_of_full {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f) (F20 F02 : Fin N → ℝ) :
    let K := qrpaMassInvMatrix A B
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    let θ : Fin N → ℝ := hT.eigenvalues; let Z := mkLanczosRitzVectors Q U
    let X := lanczosReconstructedX K Z θ; let Y := lanczosReconstructedY K Z θ
    lanczosPosAmplitudes K Z θ F20 F02 = reducedPosAmplitudes X Y F20 F02 ∧
      lanczosNegAmplitudes K Z θ F20 F02 = reducedNegAmplitudes X Y F20 F02 :=
  ⟨lanczosPosAmplitudes_eq_reducedPosAmplitudes _ _ _ F20 F02,
   lanczosNegAmplitudes_eq_reducedNegAmplitudes _ _ _ F20 F02⟩

/-- Lorentzian-smeared QRPA strength function. -/
def smearedStrengthFunction {k : Type*} [Fintype k]
    (R_pos R_neg ω : k → ℝ) (γ ω₀ : ℝ) : ℝ :=
  ∑ j : k, (R_pos j ^ 2 * lorentzianKernel γ (ω₀ - ω j) -
    R_neg j ^ 2 * lorentzianKernel γ (ω₀ + ω j))
/-- Definitional expansion of `smearedStrengthFunction`. -/
theorem smearedStrengthFunction_def {k : Type*} [Fintype k]
    (R_pos R_neg ω : k → ℝ) (γ ω₀ : ℝ) :
    smearedStrengthFunction R_pos R_neg ω γ ω₀ = ∑ j : k,
      (R_pos j ^ 2 * lorentzianKernel γ (ω₀ - ω j) -
        R_neg j ^ 2 * lorentzianKernel γ (ω₀ + ω j)) := rfl

private lemma complex_inv_linear_im (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * Complex.I)⁻¹).im = -y / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
    add_zero, Complex.normSq_add_mul_I]

private lemma map_ofReal_mul {l m p : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- Representation of `smearedStrengthFunction` as the imaginary part of the off-real particle-hole
resolvent bilinear form, showing independence of the choice of real Casida eigenbasis. -/
theorem smearedStrengthFunction_eq_neg_im_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℝ * Matrix.realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ * Matrix.signatureMatrix n ℝ *
      Matrix.realParticleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℝ)
    (F20 F02 : n → ℝ) (ω₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let H_C := Matrix.particleHoleMatrix (A.map Complex.ofReal) (B.map Complex.ofReal)
    let S_C := Matrix.signatureMatrix n ℂ
    let F_C : n ⊕ n → ℂ := Sum.elim (fun i ↦ (F20 i : ℂ)) (fun i ↦ (F02 i : ℂ))
    let z : ℂ := (ω₀ : ℂ) + Complex.I * (γ : ℂ)
    smearedStrengthFunction (reducedPosAmplitudes X Y F20 F02)
        (reducedNegAmplitudes X Y F20 F02) ω γ ω₀ =
      (1 / Real.pi) * (star F_C ⬝ᵥ ((H_C - z • S_C)⁻¹ *ᵥ F_C)).im := by
  intro H_C S_C F_C z
  let U_C : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Matrix.particleHoleEigenvectorMatrix (X.map Complex.ofReal) (Y.map Complex.ofReal)
  have hH_map : H_C = (Matrix.realParticleHoleMatrix A B).map Complex.ofReal := by
    ext (i | i) (j | j) <;> simp [H_C]
  have hU_map : U_C = (Matrix.realParticleHoleEigenvectorMatrix X Y).map Complex.ofReal := by
    ext (i | i) (j | j) <;> simp [U_C]
  have hS_map : S_C = (Matrix.signatureMatrix n ℝ).map Complex.ofReal := by
    ext (i | i) (j | j) <;> simp [S_C, Matrix.one_apply] <;> split_ifs <;> simp
  have hct : U_Cᴴ = ((Matrix.realParticleHoleEigenvectorMatrix X Y)ᵀ).map Complex.ofReal := by
    rw [hU_map]; ext i j; simp
  have hEig_C : H_C * U_C = S_C * U_C *
      Matrix.diagonal (Sum.elim (fun i ↦ (ω i : ℂ)) (fun i ↦ -(ω i : ℂ))) := by
    have hD_map : (Matrix.diagonal (Sum.elim ω (-ω))).map Complex.ofReal =
        Matrix.diagonal (Sum.elim (fun i ↦ (ω i : ℂ)) (fun i ↦ -(ω i : ℂ))) := by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> simp
    simpa only [map_ofReal_mul, ← hH_map, ← hU_map, ← hS_map, hD_map] using
      congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ M.map Complex.ofReal) hEig
  have hSymp_C : U_Cᴴ * S_C * U_C = S_C := by
    simpa only [map_ofReal_mul, ← hct, ← hU_map, ← hS_map] using
      congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ M.map Complex.ofReal) hU
  have hleft : (S_C * U_Cᴴ * S_C) * U_C = 1 := by
    rw [Matrix.mul_assoc S_C U_Cᴴ S_C, Matrix.mul_assoc S_C (U_Cᴴ * S_C) U_C,
      hSymp_C, Matrix.signatureMatrix_mul_self]
  obtain ⟨_, hRes⟩ := Matrix.particleHole_sub_smul_signature_inv_of_add_I_mul hEig_C
    ⟨⟨U_C, S_C * U_Cᴴ * S_C, mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩ ω₀ hγ
  have hU_inv_S : U_C⁻¹ * S_C = S_C * U_Cᴴ := by
    rw [Matrix.inv_eq_left_inv hleft, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.signatureMatrix_mul_self, Matrix.mul_one]
  let D_z : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Matrix.diagonal (Sum.elim (fun i ↦ ((ω i : ℂ) - z)⁻¹) (fun i ↦ (-(ω i : ℂ) - z)⁻¹))
  have hRes' : (H_C - z • S_C)⁻¹ = U_C * (D_z * S_C) * U_Cᴴ := by
    change (H_C - z • S_C)⁻¹ = U_C * D_z * U_C⁻¹ * S_C at hRes
    rw [hRes, Matrix.mul_assoc (U_C * D_z) U_C⁻¹ S_C, hU_inv_S]; simp only [Matrix.mul_assoc]
  have hUF : U_Cᴴ *ᵥ F_C = Sum.elim (fun i ↦ (reducedPosAmplitudes X Y F20 F02 i : ℂ))
      (fun i ↦ (reducedNegAmplitudes X Y F20 F02 i : ℂ)) := by
    have hmv : ∀ (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : n ⊕ n → ℝ),
        (M.map Complex.ofReal) *ᵥ (fun j ↦ (v j : ℂ)) = fun i ↦ ((M *ᵥ v) i : ℂ) :=
      fun M v ↦ by ext i; simp [Matrix.mulVec, dotProduct]
    rw [hct, show F_C = fun p ↦ ((Sum.elim F20 F02 p : ℝ) : ℂ) from by ext (i | i) <;> rfl,
      hmv, ← (reducedAmplitudes_eq_blockTranspose_mulVec X Y F20 F02).1]
    ext (i | i) <;> rfl
  have hAdj : star F_C ⬝ᵥ ((U_C * (D_z * S_C) * U_Cᴴ) *ᵥ F_C) =
      star (U_Cᴴ *ᵥ F_C) ⬝ᵥ ((D_z * S_C) *ᵥ (U_Cᴴ *ᵥ F_C)) := by
    rw [Matrix.mul_assoc U_C (D_z * S_C) U_Cᴴ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    congr 1; ext p; simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm]
  have hDzS : D_z * S_C =
      Matrix.diagonal (Sum.elim (fun i ↦ ((ω i : ℂ) - z)⁻¹) (fun i ↦ ((ω i : ℂ) + z)⁻¹)) := by
    rw [show S_C = Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ (-1 : ℂ))) from by
      dsimp only [S_C]; rw [Matrix.signatureMatrix_def, ← Matrix.fromBlocks_diagonal,
        Matrix.diagonal_one]; congr 1; rw [← Matrix.diagonal_one]; exact Matrix.diagonal_neg _]
    dsimp only [D_z]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext (i | i) <;> simp [← inv_neg]; ring
  let r_pos := reducedPosAmplitudes X Y F20 F02; let r_neg := reducedNegAmplitudes X Y F20 F02
  let d_vec : n ⊕ n → ℂ := Sum.elim (fun i ↦ ((ω i : ℂ) - z)⁻¹) (fun i ↦ ((ω i : ℂ) + z)⁻¹)
  let r_vec : n ⊕ n → ℂ := Sum.elim (fun i ↦ (r_pos i : ℂ)) (fun i ↦ (r_neg i : ℂ))
  have hsum_C : star (U_Cᴴ *ᵥ F_C) ⬝ᵥ ((D_z * S_C) *ᵥ (U_Cᴴ *ᵥ F_C)) =
      ∑ i : n, ((r_pos i : ℂ) ^ 2 * ((ω i : ℂ) - z)⁻¹ +
        (r_neg i : ℂ) ^ 2 * ((ω i : ℂ) + z)⁻¹) := by
    rw [show (D_z * S_C) *ᵥ (U_Cᴴ *ᵥ F_C) = fun x ↦ d_vec x * r_vec x from by
      rw [hUF, hDzS]; exact funext (Matrix.mulVec_diagonal d_vec r_vec),
      hUF, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [r_vec, d_vec, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
      Complex.star_def, Complex.conj_ofReal]; ring
  rw [hRes', hAdj, hsum_C, Complex.im_sum, Finset.mul_sum, smearedStrengthFunction_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have him_sub : (((ω i : ℂ) - z)⁻¹).im = γ / ((ω₀ - ω i) ^ 2 + γ ^ 2) := by
    rw [show (ω i : ℂ) - z = ((ω i - ω₀ : ℝ) : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I by
      dsimp only [z]; push_cast; ring, complex_inv_linear_im]; ring
  have him_add : (((ω i : ℂ) + z)⁻¹).im = -γ / ((ω₀ + ω i) ^ 2 + γ ^ 2) := by
    rw [show (ω i : ℂ) + z = ((ω i + ω₀ : ℝ) : ℂ) + (γ : ℂ) * Complex.I by
      dsimp only [z]; push_cast; ring, complex_inv_linear_im]; ring
  rw [Complex.add_im, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul, him_sub, him_add, lorentzianKernel_def, lorentzianKernel_def]; ring

/-- Basis-independent full-dimension recovery of `smearedStrengthFunction`. -/
theorem lorentzianStrength_lanczos_eq_casida_of_full {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hH : (Matrix.realParticleHoleMatrix A B).PosDef)
    {Q T : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    {X' Y' : Matrix (Fin N) (Fin N) ℝ} {ω' : Fin N → ℝ}
    (hEig' : Matrix.realParticleHoleMatrix A B * Matrix.realParticleHoleEigenvectorMatrix X' Y' =
      Matrix.signatureMatrix (Fin N) ℝ * Matrix.realParticleHoleEigenvectorMatrix X' Y' *
        Matrix.diagonal (Sum.elim ω' (-ω')))
    (hU' : (Matrix.realParticleHoleEigenvectorMatrix X' Y')ᵀ * Matrix.signatureMatrix (Fin N) ℝ *
      Matrix.realParticleHoleEigenvectorMatrix X' Y' = Matrix.signatureMatrix (Fin N) ℝ)
    (F20 F02 : Fin N → ℝ) (ω₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let K := qrpaMassInvMatrix A B
    let hT : T.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiag_of_mkLanczos hH hLanczos)
    let U : Matrix (Fin N) (Fin N) ℝ := (hT.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    let θ : Fin N → ℝ := hT.eigenvalues; let Z := mkLanczosRitzVectors Q U
    smearedStrengthFunction (lanczosPosAmplitudes K Z θ F20 F02)
        (lanczosNegAmplitudes K Z θ F20 F02) (mkLanczosApproxFreqs θ) γ ω₀ =
      smearedStrengthFunction (reducedPosAmplitudes X' Y' F20 F02)
        (reducedNegAmplitudes X' Y' F20 F02) ω' γ ω₀ := by
  intro K hT U θ Z
  obtain ⟨_, hEig, hSymp, _⟩ :=
    (isCasidaLanczosEigendecomp_iff _ _ _ _ _).mp (casidaEigendecomp_of_full_mkLanczos hH hLanczos)
  obtain ⟨hS_pos, hS_neg⟩ := lanczosAmplitudes_eq_reducedAmplitudes_of_full hH hLanczos F20 F02
  rw [hS_pos, hS_neg,
    smearedStrengthFunction_eq_neg_im_resolvent hEig hSymp F20 F02 ω₀ hγ,
    smearedStrengthFunction_eq_neg_im_resolvent hEig' hU' F20 F02 ω₀ hγ]

end LanczosTransitionAmplitudes

/-! ### 7. Axial Symmetry-Sector Invariance and Matrix-Free 5-Step $MK$ Matvec -/

section SymmetrySectorAndMatvec

/-- Symmetry sector subspace of `n → ℝ` supported on indices with `sector i = k`. -/
def symmetrySector {n ι : Type*} (sector : n → ι) (k : ι) : Submodule ℝ (n → ℝ) where
  carrier := {v : n → ℝ | ∀ i : n, sector i ≠ k → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  smul_mem' c {v} hv i hi := by simp [hv i hi]
/-- Membership characterization for `symmetrySector`. -/
@[simp, grind =] theorem mem_symmetrySector_iff {n ι : Type*} (sector : n → ι) (k : ι)
    (v : n → ℝ) : v ∈ symmetrySector sector k ↔ ∀ i : n, sector i ≠ k → v i = 0 := Iff.rfl

private lemma mulVec_mem_symmetrySector_of_blockDiag {n ι : Type*} [Fintype n]
    (sector : n → ι) (k : ι) {C : Matrix n n ℝ}
    (hC : ∀ i j : n, sector i ≠ sector j → C i j = 0)
    {v : n → ℝ} (hv : v ∈ symmetrySector sector k) :
    C *ᵥ v ∈ symmetrySector sector k := by
  rw [mem_symmetrySector_iff] at hv ⊢; intro i hi; rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : sector j = k
  · rw [hC i j (hj ▸ hi), zero_mul]
  · rw [hv j hj, mul_zero]

private lemma mk_blockDiag_of_sector {n ι : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (sector : n → ι)
    (hA : ∀ i j : n, sector i ≠ sector j → A i j = 0)
    (hB : ∀ i j : n, sector i ≠ sector j → B i j = 0) :
    ∀ i j : n, sector i ≠ sector j →
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) i j = 0 := by
  intro i j hij; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hir : sector i = sector r
  · rw [qrpaMassInvMatrix_apply, hA r j (hir ▸ hij), hB r j (hir ▸ hij), sub_zero, mul_zero]
  · rw [qrpaStiffnessMatrix_apply, hA i r hir, hB i r hir, add_zero, zero_mul]

/-- Invariance of `symmetrySector sector k` under powers `(M * K) ^ j`. -/
theorem pow_mulVec_mem_symmetrySector {n ι : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (sector : n → ι) (k : ι)
    (hA_sec : ∀ i j : n, sector i ≠ sector j → A i j = 0)
    (hB_sec : ∀ i j : n, sector i ≠ sector j → B i j = 0)
    {v : n → ℝ} (hv : v ∈ symmetrySector sector k) (j : ℕ) :
    ((qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) ^ j) *ᵥ v ∈
      symmetrySector sector k := by
  have hMK_sec := mk_blockDiag_of_sector sector hA_sec hB_sec
  induction j with
  | zero => rw [pow_zero, Matrix.one_mulVec]; exact hv
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact mulVec_mem_symmetrySector_of_blockDiag sector k hMK_sec ih

/-- **Axial symmetry-sector Krylov invariance**: polynomial Krylov iterates of `M * K`
preserve `symmetrySector sector k` when `A` and `B` vanish between distinct sectors. -/
theorem krylov_mem_sector_of_mem {n ι : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (sector : n → ι) (k : ι)
    (hA_sec : ∀ i j : n, sector i ≠ sector j → A i j = 0)
    (hB_sec : ∀ i j : n, sector i ≠ sector j → B i j = 0)
    {v : n → ℝ} (hv : v ∈ symmetrySector sector k) (p : ℝ[X]) :
    Polynomial.aeval (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) p *ᵥ v ∈
      symmetrySector sector k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec]; exact (symmetrySector sector k).add_mem hp hq
  | monomial j c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      Matrix.one_mul, Matrix.smul_mulVec]
    exact (symmetrySector sector k).smul_mem c
      (pow_mulVec_mem_symmetrySector sector k hA_sec hB_sec hv j)

/-- Sector invariance for external field initialization $f_+ = F^{20} + F^{02}$. -/
theorem fieldSum_krylov_mem_sector {n ι : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (sector : n → ι) (k : ι)
    (hA_sec : ∀ i j : n, sector i ≠ sector j → A i j = 0)
    (hB_sec : ∀ i j : n, sector i ≠ sector j → B i j = 0)
    {F20 F02 : n → ℝ}
    (hF20 : F20 ∈ symmetrySector sector k) (hF02 : F02 ∈ symmetrySector sector k)
    (p : ℝ[X]) :
    let M := qrpaStiffnessMatrix A B; let K := qrpaMassInvMatrix A B
    fieldSum F20 F02 ∈ symmetrySector sector k ∧
      fieldDiff F20 F02 ∈ symmetrySector sector k ∧
      normalizedFieldSum K F20 F02 ∈ symmetrySector sector k ∧
      Polynomial.aeval (M * K) p *ᵥ normalizedFieldSum K F20 F02 ∈
        symmetrySector sector k := by
  intro M K
  have hsum := (symmetrySector sector k).add_mem hF20 hF02
  have hdiff := (symmetrySector sector k).sub_mem hF20 hF02
  have hnorm : normalizedFieldSum K F20 F02 ∈ symmetrySector sector k :=
    (symmetrySector sector k).smul_mem _ hsum
  exact ⟨hsum, hdiff, hnorm, krylov_mem_sector_of_mem sector k hA_sec hB_sec hnorm p⟩

/-- Sector invariance of every Lanczos basis column and Ritz vector for unreduced `T`. -/
theorem lanczosCols_mem_sector_of_unreduced {n ι : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (sector : n → ι) (k : ι)
    (hA_sec : ∀ i j : n, sector i ≠ sector j → A i j = 0)
    (hB_sec : ∀ i j : n, sector i ≠ sector j → B i j = 0)
    {m : ℕ} {Q : Matrix n (Fin m) ℝ} {T : Matrix (Fin m) (Fin m) ℝ} {f : n → ℝ}
    (hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T f)
    (hQ0 : ∀ hm0 : 0 < m, (fun i ↦ Q i ⟨0, hm0⟩) ∈ symmetrySector sector k)
    (hUnred : ∀ j : ℕ, (hj : j + 1 < m) →
      T ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ 0) :
    (∀ j : Fin m, (fun i ↦ Q i j) ∈ symmetrySector sector k) ∧
      ∀ (Y : Matrix (Fin m) (Fin m) ℝ) (j : Fin m),
        (fun i ↦ mkLanczosRitzVectors Q Y i j) ∈ symmetrySector sector k := by
  have hMK_sec := mk_blockDiag_of_sector sector hA_sec hB_sec
  have hQ_col : ∀ j : ℕ, (hj : j < m) → (fun i ↦ Q i ⟨j, hj⟩) ∈ symmetrySector sector k := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exact hQ0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        intro hj1; have hj' : j' < m := Nat.lt_of_succ_lt hj1
        have hm0 : 0 < m := Nat.zero_lt_of_lt hj1
        let jf : Fin m := ⟨j', hj'⟩; let j1f : Fin m := ⟨j' + 1, hj1⟩
        have hMul := hLanczos.mul_eq_of_pos hm0
        have hj_ne_last : jf ≠ ⟨m - 1, Nat.sub_lt hm0 Nat.zero_lt_one⟩ := fun heq ↦ by
          have hval := congrArg Fin.val heq; dsimp [jf] at hval; omega
        have hCol_eq : (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) *ᵥ (fun i ↦ Q i jf) =
            ∑ r : Fin m, T r jf • (fun i ↦ Q i r) := by
          ext i; have hij := congr_fun (congr_fun hMul i) jf
          rw [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hj_ne_last,
            mul_zero, add_zero] at hij
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, mul_comm] using hij
        have hSum_split : ∑ r : Fin m, T r jf • (fun i ↦ Q i r) = T j1f jf • (fun i ↦ Q i j1f) +
            ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) ≤ j'),
              T r jf • (fun i ↦ Q i r) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m ↦ (r : ℕ) ≤ j'),
            add_comm]
          congr 1; refine Finset.sum_eq_single j1f (fun r hr hr_ne ↦ ?_) (fun hnot ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
            have hr_gt : (jf : ℕ) + 1 < (r : ℕ) := by
              have hne : (r : ℕ) ≠ j' + 1 := fun e ↦ hr_ne (Fin.ext e); dsimp [jf]; omega
            rw [(Matrix.isTridiagonal_iff.mp hLanczos.isTridiagonal) r jf (Or.inr hr_gt), zero_smul]
          · exfalso; apply hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; dsimp [j1f]; omega
        have hPrefix : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) ≤ j'),
            T r jf • (fun i ↦ Q i r) ∈ symmetrySector sector k :=
          (symmetrySector sector k).sum_mem fun r hr ↦ (symmetrySector sector k).smul_mem (T r jf)
            (by simpa [Fin.eta] using
              ih r.val (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2) r.isLt)
        have hScaled : T j1f jf • (fun i ↦ Q i j1f) ∈ symmetrySector sector k := by
          rw [show T j1f jf • (fun i ↦ Q i j1f) =
              (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) *ᵥ (fun i ↦ Q i jf) -
                ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) ≤ j'),
                  T r jf • (fun i ↦ Q i r) by rw [hCol_eq, hSum_split, add_sub_cancel_right]]
          exact (symmetrySector sector k).sub_mem
            (mulVec_mem_symmetrySector_of_blockDiag sector k hMK_sec
              (ih j' (Nat.lt_succ_self j') hj')) hPrefix
        rw [show (fun i ↦ Q i j1f) = (T j1f jf)⁻¹ • (T j1f jf • (fun i ↦ Q i j1f)) by
          rw [smul_smul, inv_mul_cancel₀ (hUnred j' hj1), one_smul]]
        exact (symmetrySector sector k).smul_mem (T j1f jf)⁻¹ hScaled
  have hQ_all : ∀ j : Fin m, (fun i ↦ Q i j) ∈ symmetrySector sector k :=
    fun j ↦ hQ_col j.val j.isLt
  refine ⟨hQ_all, fun Y j ↦ ?_⟩
  rw [show (fun i ↦ mkLanczosRitzVectors Q Y i j) = ∑ r : Fin m, Y r j • (fun i ↦ Q i r) by
    ext i; simp [Matrix.mul_apply, mul_comm]]
  exact (symmetrySector sector k).sum_mem fun r _ ↦
    (symmetrySector sector k).smul_mem (Y r j) (hQ_all r)

/-- Zero-frequency QRPA block matrix-vector product. -/
def famBlockMatvec {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (v : n ⊕ n → ℝ) : n ⊕ n → ℝ :=
  Matrix.realParticleHoleMatrix A B *ᵥ v
/-- Definitional expansion of `famBlockMatvec`. -/
theorem famBlockMatvec_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (v : n ⊕ n → ℝ) :
    famBlockMatvec A B v = Matrix.realParticleHoleMatrix A B *ᵥ v := rfl
@[simp, grind =] theorem famBlockMatvec_elim {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (x y : n → ℝ) :
    famBlockMatvec A B (Sum.elim x y) = Sum.elim (A *ᵥ x + B *ᵥ y) (B *ᵥ x + A *ᵥ y) := by
  rw [famBlockMatvec_def, Matrix.realParticleHoleMatrix_def, Matrix.fromBlocks_mulVec]; rfl
/-- Zero-padded block-vector evaluation `famBlockMatvec A B (Sum.elim x 0)`. -/
theorem famBlockMatvec_elim_zero {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    famBlockMatvec A B (Sum.elim x 0) = Sum.elim (A *ᵥ x) (B *ᵥ x) := by
  simp only [famBlockMatvec_elim, Matrix.mulVec_zero, add_zero]

/-- Single zero-frequency QRPA block matvec evaluation of $K x = (A - B) x$. -/
def oneStepKMatvec {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  let w := famBlockMatvec A B (Sum.elim x 0)
  (fun i ↦ w (Sum.inl i)) - (fun i ↦ w (Sum.inr i))
/-- Definitional expansion of `oneStepKMatvec`. -/
theorem oneStepKMatvec_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    oneStepKMatvec A B x = let w := famBlockMatvec A B (Sum.elim x 0)
      (fun i ↦ w (Sum.inl i)) - (fun i ↦ w (Sum.inr i)) := rfl
@[simp, grind =] theorem oneStepKMatvec_eq_mulVec {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (x : n → ℝ) :
    oneStepKMatvec A B x = qrpaMassInvMatrix A B *ᵥ x := by
  rw [oneStepKMatvec_def, famBlockMatvec_elim_zero, qrpaMassInvMatrix_def, Matrix.sub_mulVec]; rfl

/-- Five-step matrix-free evaluation of $MK x = (A + B)(A - B) x$. -/
def fiveStepMKMatvec {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  let w₁ := famBlockMatvec A B (Sum.elim x 0)
  let w₂ := famBlockMatvec A B (Sum.elim ((fun i ↦ w₁ (Sum.inl i)) - (fun i ↦ w₁ (Sum.inr i))) 0)
  (fun i ↦ w₂ (Sum.inl i)) + (fun i ↦ w₂ (Sum.inr i))
/-- Definitional expansion of `fiveStepMKMatvec`. -/
theorem fiveStepMKMatvec_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    fiveStepMKMatvec A B x =
      let w₁ := famBlockMatvec A B (Sum.elim x 0)
      let w₂ := famBlockMatvec A B
        (Sum.elim ((fun i ↦ w₁ (Sum.inl i)) - (fun i ↦ w₁ (Sum.inr i))) 0)
      (fun i ↦ w₂ (Sum.inl i)) + (fun i ↦ w₂ (Sum.inr i)) := rfl
/-- **Exactness of the 5-step matrix-free $MK$ matvec**: `fiveStepMKMatvec A B x = (M * K) *ᵥ x`.
-/
@[simp, grind =] theorem fiveStepMKMatvec_eq_mulVec {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (x : n → ℝ) :
    fiveStepMKMatvec A B x = (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) *ᵥ x := by
  simp only [fiveStepMKMatvec_def, famBlockMatvec_elim_zero, qrpaStiffnessMatrix_def,
    qrpaMassInvMatrix_def, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec]; rfl

/-- Number of zero-frequency QRPA block matvecs in one 5-step `MK` matvec. -/
def mkMatvecCost : ℕ := 2
/-- Number of zero-frequency QRPA block matvecs in one $K$-application. -/
def kInnerMatvecCost : ℕ := 1
/-- Number of zero-frequency QRPA block matvecs per $K$-metric Lanczos iteration (`5`). -/
def lanczosIterMatvecCount : ℕ :=
  mkMatvecCost + kInnerMatvecCost + kInnerMatvecCost + kInnerMatvecCost
/-- Number of zero-frequency QRPA block matvecs in post-processing `m` Ritz vectors. -/
def lanczosPostprocMatvecCount (m : ℕ) : ℕ := m * kInnerMatvecCost
/-- Total number of zero-frequency QRPA block matvecs for `m` iterations plus post-processing. -/
def lanczosTotalMatvecCount (m : ℕ) : ℕ :=
  m * lanczosIterMatvecCount + lanczosPostprocMatvecCount m
/-- Exact matvec complexity of $m$-step $K$-metric Lanczos: `5` per step and `6 * m` total. -/
theorem lanczosMatvecCount_eq (m : ℕ) :
    lanczosIterMatvecCount = 5 ∧ lanczosTotalMatvecCount m = 6 * m := by
  refine ⟨rfl, ?_⟩
  rw [lanczosTotalMatvecCount, lanczosIterMatvecCount, lanczosPostprocMatvecCount,
    mkMatvecCost, kInnerMatvecCost]; ring

/-- Columnwise realization of $K Z_m \Theta_m^{-1/4}$ via `m` calls to `oneStepKMatvec`. -/
theorem oneStepKMatvec_ritzCols_eq_lanczosApproxAdd {n : Type*} [Fintype n] {m : ℕ}
    (A B : Matrix n n ℝ) (Z : Matrix n (Fin m) ℝ) (θ : Fin m → ℝ) (i : n) (j : Fin m) :
    (Real.sqrt (Real.sqrt (θ j)))⁻¹ * oneStepKMatvec A B (fun r ↦ Z r j) i =
      lanczosApproxAdd (qrpaMassInvMatrix A B) Z θ i j := by
  rw [oneStepKMatvec_eq_mulVec, lanczosApproxAdd_def, Matrix.mul_diagonal,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

end SymmetrySectorAndMatvec

/-! ### 8. Non-Vacuity Benchmark Witness on `Fin 2` -/

section ConcreteWitness

private lemma fin_two_spd_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (hquad : ∀ x : Fin 2 → ℝ,
      a * (x ⬝ᵥ M *ᵥ x) = (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM) fun x hx ↦ ?_
  simp only [star_trivial]; have hq := hquad x
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hq
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)]
  · nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]

/-- Non-vacuity benchmark witness on `Fin 2`: exhibits dense symmetric `A, B` with
`M * K ≠ K * M`, `(Matrix.realParticleHoleMatrix A B).PosDef`, asymmetric external fields
`F20 ≠ F02`, an explicit 2-step $K$-Lanczos decomposition from `normalizedFieldSum`, and
`T.PosDef`. -/
theorem qrpa_casida_lanczos_fin_two_witness :
    ∃ (A B Q T : Matrix (Fin 2) (Fin 2) ℝ) (F20 F02 : Fin 2 → ℝ),
      (Matrix.realParticleHoleMatrix A B).PosDef ∧
      qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B ≠
        qrpaMassInvMatrix A B * qrpaStiffnessMatrix A B ∧
      fieldSum F20 F02 ≠ 0 ∧ fieldDiff F20 F02 ≠ 0 ∧
      Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
        (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T 0 ∧
      (fun i ↦ Q i 0) = normalizedFieldSum (qrpaMassInvMatrix A B) F20 F02 ∧
      Matrix.qNorm (qrpaMassInvMatrix A B) (fun i ↦ Q i 0) = 1 ∧ T.PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (3 : ℝ) else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = j then 1 else 0
  let T : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (15 : ℝ) else if i = 1 ∧ j = 1 then 4 else 7
  let F20 : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let F02 : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM_pos : (qrpaStiffnessMatrix A B).PosDef :=
    fin_two_spd_of_quad (isSymm_qrpaStiffnessMatrix hA_symm hB_symm)
      5 3 4 (by norm_num) (by norm_num) fun x ↦ by
        simp only [qrpaStiffnessMatrix_apply, A, B, Matrix.of_apply, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two]; norm_num; ring
  have hK_pos : (qrpaMassInvMatrix A B).PosDef :=
    fin_two_spd_of_quad (isSymm_qrpaMassInvMatrix hA_symm hB_symm)
      1 1 2 (by norm_num) (by norm_num) fun x ↦ by
        simp only [qrpaMassInvMatrix_apply, A, B, Matrix.of_apply, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two]; norm_num; ring
  have hH : (Matrix.realParticleHoleMatrix A B).PosDef :=
    realParticleHole_posDef_iff_qrpa.mpr ⟨hM_pos, hK_pos⟩
  have hLanczos : Matrix.IsMetricLanczosDecomp (qrpaMassInvMatrix A B)
      (qrpaStiffnessMatrix A B * qrpaMassInvMatrix A B) Q T 0 := by
    rw [Matrix.isMetricLanczosDecomp_iff]; refine ⟨?_, ?_, fun j ↦ by simp, ?_⟩
    · rw [Matrix.isQOrthonormal_def]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [Matrix.isTridiagonal_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> rcases hij with hij | hij <;> simp at hij
    · (ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Q, T, Matrix.mul_apply, Fin.sum_univ_two]); all_goals norm_num
  have hq0 : (fun i ↦ Q i 0) = normalizedFieldSum (qrpaMassInvMatrix A B) F20 F02 := by
    rw [normalizedFieldSum_def, show Matrix.qNorm (qrpaMassInvMatrix A B) (fieldSum F20 F02) = 2
      from by
        rw [Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def,
          show (fieldSum F20 F02) ⬝ᵥ (qrpaMassInvMatrix A B *ᵥ fieldSum F20 F02) = 4 from by
            simp [F20, F02, A, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ext i; fin_cases i <;> simp [Q, F20, F02]
  exact ⟨A, B, Q, T, F20, F02, hH,
    fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1
               simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01,
    fun h ↦ by have h0 := congr_fun h 0; simp [F20, F02] at h0,
    fun h ↦ by have h0 := congr_fun h 0; simp [F20, F02] at h0,
    hLanczos, hq0, hq0 ▸ qNorm_normalizedFieldSum_eq_one hK_pos
      (fun h ↦ by have h0 := congr_fun h 0; simp [F20, F02] at h0),
    posDef_tridiag_of_mkLanczos hH hLanczos⟩

end ConcreteWitness


end Papers.arxiv_2607_01114

end
