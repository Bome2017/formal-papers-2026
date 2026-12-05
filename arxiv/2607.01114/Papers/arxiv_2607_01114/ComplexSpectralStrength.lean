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

public import Papers.arxiv_2607_01114.FAMAndLinearResponse
public import Papers.arxiv_2607_01114.KLDivergence
public import Papers.arxiv_2607_01114.LanczosBridge
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Complex QRPA Spectral Theorem, Transition Amplitudes, and Distributional Dirac-Delta Limit

Formalization under standard Lean axioms of Theorem 1 (`thm:eigen`) and the complex QRPA
spectral and distributional representation from `arXiv:2607.01114v1`:

1. **Complex particle-hole eigendecomposition and resolvent inverse**:
   `thm_eigen`, `linearResponseResolvent_inv_eq`, `exists_linearResponseResolvent_inv_of_posDef`,
   `linearResponseResolvent_inv_eq_conjTranspose`.
2. **QRPA transition amplitudes, spectral response, and Lorentzian strength**:
   `qrpaPosTransitionAmplitudes`, `qrpaNegTransitionAmplitudes`, `complexResponse`,
   `complexStrength`, `complexResponse_eq_spectral_sum`, `complexStrength_eq_lorentzian_sum`.
3. **Distributional Dirac-delta limit ($\gamma \to 0^+$) and off-pole decay**:
   `tendsto_integral_mul_lorentzianKernel_sub`, `integral_weightedDiracSum`,
   `integral_signedDiracSum_eq`, `tendsto_integral_complexStrength_dirac_limit`,
   `tendsto_integral_complexStrength_dirac_measure`, `tendsto_integral_reducedStrength_dirac_limit`,
   `tendsto_complexStrength_off_poles`.

## Source correspondence

`main.tex` (`arXiv:2607.01114v1`): Section 2.3, Theorem 1, Eqs.
`\eqref{eq:eigendecomp}`--`\eqref{eq:Ti}`, and Section 2.4,
Eq. `\eqref{eq:strength_Lanczos}` (distributional limit).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix ENNReal
open Filter MeasureTheory

namespace Papers.arxiv_2607_01114

/-! ### 1. Complex Particle-Hole Eigendecomposition and Resolvent Inverse -/

section SpectralAndResolvent

/-- **Complex particle-hole spectral theorem**: for Hermitian `A` and symmetric `B` such that
`Matrix.particleHoleMatrix A B` is positive definite, there exist complex matrices `X, Y` and
strictly positive real excitation frequencies `Ω : n → ℝ` such that
`U = Matrix.particleHoleEigenvectorMatrix X Y` satisfies the generalized eigenvalue equation and all
three pseudo-unitary normalization and inverse identities. -/
theorem thm_eigen {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (hH : (Matrix.particleHoleMatrix A B).PosDef) :
    ∃ (X Y : Matrix n n ℂ) (Ω : n → ℝ), (∀ i, 0 < Ω i) ∧
      Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
        Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))) ∧
      (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
          Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ ∧
      Matrix.particleHoleEigenvectorMatrix X Y * Matrix.signatureMatrix n ℂ *
          (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ = Matrix.signatureMatrix n ℂ ∧
      (Matrix.particleHoleEigenvectorMatrix X Y)⁻¹ =
        Matrix.signatureMatrix n ℂ * (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ *
          Matrix.signatureMatrix n ℂ :=
  Matrix.PosDef.exists_particleHole_eigendecomp hH

/-- **QRPA linear-response resolvent inverse**: at any smeared complex frequency
`ω_γ = complexFreq ω γ` with `γ ≠ 0`, the particle-hole pencil
`Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ` is invertible and
admits the factored spectral resolvent formula. -/
theorem linearResponseResolvent_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    IsUnit (Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ) ∧
      (Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ)⁻¹ =
        Matrix.particleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim (fun i => ((Ω i : ℂ) - complexFreq ω γ)⁻¹)
            (fun i => (-(Ω i : ℂ) - complexFreq ω γ)⁻¹)) *
          (Matrix.particleHoleEigenvectorMatrix X Y)⁻¹ * Matrix.signatureMatrix n ℂ := by
  refine Matrix.particleHole_sub_smul_signature_inv_of_symplectic hEig hSymp fun i => ?_
  exact ⟨sub_ne_zero.mpr (ofReal_ne_complexFreq (Ω i) ω hγ),
    sub_ne_zero.mpr (by simpa only [Complex.ofReal_neg] using ofReal_ne_complexFreq (-Ω i) ω hγ)⟩

/-- Unconditional existence of the factored linear-response resolvent inverse at `complexFreq ω γ`
(`γ ≠ 0`) for any positive-definite complex particle-hole system. -/
theorem exists_linearResponseResolvent_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (hH : (Matrix.particleHoleMatrix A B).PosDef) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    IsUnit (Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ) ∧
      ∃ (X Y : Matrix n n ℂ) (Ω : n → ℝ), (∀ i, 0 < Ω i) ∧
        (Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ)⁻¹ =
          Matrix.particleHoleEigenvectorMatrix X Y *
            Matrix.diagonal (Sum.elim (fun i => ((Ω i : ℂ) - complexFreq ω γ)⁻¹)
              (fun i => (-(Ω i : ℂ) - complexFreq ω γ)⁻¹)) *
            (Matrix.particleHoleEigenvectorMatrix X Y)⁻¹ * Matrix.signatureMatrix n ℂ := by
  obtain ⟨X, Y, Ω, hΩ, hEig, hSymp, _, _⟩ := thm_eigen hH
  obtain ⟨hUnit, hInv⟩ := linearResponseResolvent_inv_eq hEig hSymp ω hγ
  exact ⟨hUnit, X, Y, Ω, hΩ, hInv⟩

private lemma inv_mul_signature_eq_signature_mul_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hSymp : Uᴴ * Matrix.signatureMatrix n ℂ * U = Matrix.signatureMatrix n ℂ) :
    U⁻¹ * Matrix.signatureMatrix n ℂ = Matrix.signatureMatrix n ℂ * Uᴴ := by
  let S := Matrix.signatureMatrix n ℂ
  have hleft : (S * Uᴴ * S) * U = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ S U, hSymp, Matrix.signatureMatrix_mul_self]
  rw [Matrix.inv_eq_left_inv hleft]; dsimp only [S]
  simp only [Matrix.mul_assoc, Matrix.signatureMatrix_mul_self, Matrix.mul_one]

private lemma diagonal_resolvent_mul_signature_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : n → ℝ) (z : ℂ) :
    Matrix.diagonal (Sum.elim (fun i => ((Ω i : ℂ) - z)⁻¹) (fun i => (-(Ω i : ℂ) - z)⁻¹)) *
        Matrix.signatureMatrix n ℂ =
      Matrix.diagonal (Sum.elim (fun i => ((Ω i : ℂ) - z)⁻¹) (fun i => ((Ω i : ℂ) + z)⁻¹)) := by
  have hsig : Matrix.signatureMatrix n ℂ =
      Matrix.diagonal (Sum.elim (fun _ : n => (1 : ℂ)) (fun _ : n => (-1 : ℂ))) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]
  rw [hsig, Matrix.diagonal_mul_diagonal]; congr 1; ext (i | i)
  · simp
  · simp only [Sum.elim_inr, mul_neg, mul_one, ← inv_neg]; congr 1; ring

/-- Conjugate-transpose factored form of the linear-response resolvent inverse
`(H - ω_γ Σ)⁻¹ = U * diag((Ω - ω_γ I)⁻¹, (Ω + ω_γ I)⁻¹) * Uᴴ`. -/
theorem linearResponseResolvent_inv_eq_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let U := Matrix.particleHoleEigenvectorMatrix X Y
    (Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ)⁻¹ =
      U * Matrix.diagonal (Sum.elim (fun i => ((Ω i : ℂ) - complexFreq ω γ)⁻¹)
        (fun i => ((Ω i : ℂ) + complexFreq ω γ)⁻¹)) * Uᴴ := by
  intro U; obtain ⟨_, hInv⟩ := linearResponseResolvent_inv_eq hEig hSymp ω hγ
  rw [hInv, Matrix.mul_assoc (U * _), inv_mul_signature_eq_signature_mul_conjTranspose hSymp,
    ← Matrix.mul_assoc (U * _), Matrix.mul_assoc U _ (Matrix.signatureMatrix n ℂ),
    diagonal_resolvent_mul_signature_eq Ω (complexFreq ω γ)]

end SpectralAndResolvent

/-! ### 2. Transition Amplitudes, Complex Spectral Response, and Lorentzian Strength -/

section TransitionAmplitudesAndStrength

/-- Positive-frequency QRPA transition amplitudes `T(F̂)` obtained from the upper block of
`Uᴴ *ᵥ Sum.elim F20 F02`, where `U = Matrix.particleHoleEigenvectorMatrix X Y`. -/
def qrpaPosTransitionAmplitudes {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) (i : n) : ℂ :=
  ((Matrix.particleHoleEigenvectorMatrix X Y)ᴴ *ᵥ Sum.elim F20 F02) (Sum.inl i)

/-- Definitional expansion of `qrpaPosTransitionAmplitudes`. -/
theorem qrpaPosTransitionAmplitudes_def {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) (i : n) :
    qrpaPosTransitionAmplitudes X Y F20 F02 i =
      ((Matrix.particleHoleEigenvectorMatrix X Y)ᴴ *ᵥ Sum.elim F20 F02) (Sum.inl i) := rfl

/-- Explicit sum formula `T_i(F̂) = ∑ j, (star (X j i) * F20 j + star (Y j i) * F02 j)`. -/
@[simp, grind =]
theorem qrpaPosTransitionAmplitudes_apply {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) (i : n) :
    qrpaPosTransitionAmplitudes X Y F20 F02 i =
      ∑ j : n, (star (X j i) * F20 j + star (Y j i) * F02 j) := by
  rw [qrpaPosTransitionAmplitudes_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; simp

/-- Matrix-vector formula `qrpaPosTransitionAmplitudes X Y F20 F02 = Xᴴ *ᵥ F20 + Yᴴ *ᵥ F02`. -/
theorem qrpaPosTransitionAmplitudes_eq_conjTranspose_mulVec {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) :
    qrpaPosTransitionAmplitudes X Y F20 F02 = Xᴴ *ᵥ F20 + Yᴴ *ᵥ F02 := by
  ext i; rw [qrpaPosTransitionAmplitudes_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec,
    dotProduct, dotProduct, ← Finset.sum_add_distrib]; simp

/-- Negative-frequency QRPA transition amplitudes `T̃(F̂)` obtained from the lower block of
`Uᴴ *ᵥ Sum.elim F20 F02`, where `U = Matrix.particleHoleEigenvectorMatrix X Y`. -/
def qrpaNegTransitionAmplitudes {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) (i : n) : ℂ :=
  ((Matrix.particleHoleEigenvectorMatrix X Y)ᴴ *ᵥ Sum.elim F20 F02) (Sum.inr i)

/-- Definitional expansion of `qrpaNegTransitionAmplitudes`. -/
theorem qrpaNegTransitionAmplitudes_def {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) (i : n) :
    qrpaNegTransitionAmplitudes X Y F20 F02 i =
      ((Matrix.particleHoleEigenvectorMatrix X Y)ᴴ *ᵥ Sum.elim F20 F02) (Sum.inr i) := rfl

/-- Explicit sum formula `T̃_i(F̂) = ∑ j, (Y j i * F20 j + X j i * F02 j)`. -/
@[simp, grind =]
theorem qrpaNegTransitionAmplitudes_apply {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) (i : n) :
    qrpaNegTransitionAmplitudes X Y F20 F02 i =
      ∑ j : n, (Y j i * F20 j + X j i * F02 j) := by
  rw [qrpaNegTransitionAmplitudes_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; simp

/-- Matrix-vector formula `qrpaNegTransitionAmplitudes X Y F20 F02 = Yᵀ *ᵥ F20 + Xᵀ *ᵥ F02`. -/
theorem qrpaNegTransitionAmplitudes_eq_transpose_mulVec {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) :
    qrpaNegTransitionAmplitudes X Y F20 F02 = Yᵀ *ᵥ F20 + Xᵀ *ᵥ F02 := by
  ext i; rw [qrpaNegTransitionAmplitudes_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec,
    dotProduct, dotProduct, ← Finset.sum_add_distrib]; simp

/-- Block elimination identity combining `qrpaPosTransitionAmplitudes` and
`qrpaNegTransitionAmplitudes` into `Uᴴ *ᵥ Sum.elim F20 F02`. -/
theorem sum_elim_qrpaTransitionAmplitudes {n : Type*} [Fintype n]
    (X Y : Matrix n n ℂ) (F20 F02 : n → ℂ) :
    Sum.elim (qrpaPosTransitionAmplitudes X Y F20 F02)
        (qrpaNegTransitionAmplitudes X Y F20 F02) =
      (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ *ᵥ Sum.elim F20 F02 := by
  ext (i | i) <;> rfl

/-- Complex QRPA linear-response function at smeared frequency `ω_γ = ω + i γ` for a general finite
index type `n`. -/
def complexResponse {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (F20 F02 : n → ℂ) (ω γ : ℝ) : ℂ :=
  -(star (Sum.elim F20 F02) ⬝ᵥ
    ((Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ)⁻¹ *ᵥ
      Sum.elim F20 F02))

/-- Definitional expansion of `complexResponse`. -/
theorem complexResponse_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (F20 F02 : n → ℂ) (ω γ : ℝ) :
    complexResponse A B F20 F02 ω γ =
      -(star (Sum.elim F20 F02) ⬝ᵥ
        ((Matrix.particleHoleMatrix A B - complexFreq ω γ • Matrix.signatureMatrix n ℂ)⁻¹ *ᵥ
          Sum.elim F20 F02)) := rfl

/-- Lorentzian-smeared complex QRPA strength function `-(1 / π) * Im (complexResponse ...)` for a
general finite index type `n`. -/
def complexStrength {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (F20 F02 : n → ℂ) (ω γ : ℝ) : ℝ :=
  -(1 / Real.pi) * (complexResponse A B F20 F02 ω γ).im

/-- Definitional expansion of `complexStrength`. -/
theorem complexStrength_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (F20 F02 : n → ℂ) (ω γ : ℝ) :
    complexStrength A B F20 F02 ω γ =
      -(1 / Real.pi) * (complexResponse A B F20 F02 ω γ).im := rfl

/-- Compatibility of `complexResponse` and `complexStrength` with `responseFunction` and
`strengthFunction` on `QuasiparticlePair ι` whenever `Sum.elim X Y` solves the invertible linear
response equation at `complexFreq ω γ`. -/
theorem complexResponse_and_strength_eq_fam {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ) (ω γ : ℝ)
    (hUnit : IsUnit (Matrix.particleHoleMatrix A B -
      complexFreq ω γ • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ))
    (F20 F02 X Y : QuasiparticlePair ι → ℂ)
    (hSol : linearResponseMatvec A B (complexFreq ω γ) (Sum.elim X Y) = -(Sum.elim F20 F02)) :
    complexResponse A B F20 F02 ω γ = responseFunction F20 F02 X Y ∧
      complexStrength A B F20 F02 ω γ = strengthFunction F20 F02 X Y := by
  let M := Matrix.particleHoleMatrix A B -
    complexFreq ω γ • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hUnit
  have hXY : Sum.elim X Y = -(M⁻¹ *ᵥ Sum.elim F20 F02) := by
    rw [linearResponseMatvec_def] at hSol
    rw [← Matrix.mulVec_neg, ← hSol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det,
      Matrix.one_mulVec]
  have hresp : complexResponse A B F20 F02 ω γ = responseFunction F20 F02 X Y := by
    rw [complexResponse_def, responseFunction_eq_star_dotProduct, hXY, dotProduct_neg]
  exact ⟨hresp, by rw [complexStrength_def, strengthFunction_def, hresp]⟩

private lemma star_dotProduct_mulVec_general {m : Type*} [Fintype m]
    (U : Matrix m m ℂ) (v w : m → ℂ) :
    star v ⬝ᵥ (U *ᵥ w) = star (Uᴴ *ᵥ v) ⬝ᵥ w := by
  have hvec : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      mul_comm]
  rw [Matrix.dotProduct_mulVec, hvec]

/-- **Spectral expansion of the complex QRPA response function**: for any pseudo-unitary
particle-hole eigendecomposition and `γ ≠ 0`, `complexResponse` expands as a sum over positive- and
negative-frequency eigenmodes weighted by `T = qrpaPosTransitionAmplitudes` and
`T̃ = qrpaNegTransitionAmplitudes`. -/
theorem complexResponse_eq_spectral_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (F20 F02 : n → ℂ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let T := qrpaPosTransitionAmplitudes X Y F20 F02
    let Ttilde := qrpaNegTransitionAmplitudes X Y F20 F02
    complexResponse A B F20 F02 ω γ =
      -∑ i : n, (star (T i) * ((Ω i : ℂ) - complexFreq ω γ)⁻¹ * T i +
        star (Ttilde i) * ((Ω i : ℂ) + complexFreq ω γ)⁻¹ * Ttilde i) := by
  intro T Ttilde
  let U := Matrix.particleHoleEigenvectorMatrix X Y
  let Dplus : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.diagonal (Sum.elim
    (fun i => ((Ω i : ℂ) - complexFreq ω γ)⁻¹) (fun i => ((Ω i : ℂ) + complexFreq ω γ)⁻¹))
  have hInv : (Matrix.particleHoleMatrix A B -
      complexFreq ω γ • Matrix.signatureMatrix n ℂ)⁻¹ = U * Dplus * Uᴴ :=
    linearResponseResolvent_inv_eq_conjTranspose hEig hSymp ω hγ
  have hmul : (U * Dplus * Uᴴ) *ᵥ Sum.elim F20 F02 = U *ᵥ (Dplus *ᵥ (Uᴴ *ᵥ Sum.elim F20 F02)) := by
    rw [Matrix.mul_assoc U Dplus Uᴴ]; simp only [Matrix.mulVec_mulVec]
  rw [complexResponse_def, hInv, hmul, star_dotProduct_mulVec_general U]
  congr 1; rw [← sum_elim_qrpaTransitionAmplitudes X Y F20 F02, dotProduct, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Dplus, Matrix.mulVec_diagonal, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]; ring

private lemma div_pi_im_star_mul_general (w c : ℂ) :
    (1 / Real.pi) * (star w * c * w).im = Complex.normSq w * (-(1 / Real.pi) * (-c).im) := by
  have h : star w * c * w = (Complex.normSq w : ℂ) * c := by
    rw [← Complex.mul_conj]; change (starRingEnd ℂ w) * c * w = (w * starRingEnd ℂ w) * c; ring
  rw [h, Complex.im_ofReal_mul, Complex.neg_im]; ring

/-- **Lorentzian spectral expansion of the complex QRPA strength function**: for any pseudo-unitary
particle-hole eigendecomposition and `γ ≠ 0`, `complexStrength` equals the signed sum of shifted
Lorentzian kernels weighted by `Complex.normSq (T i)` and `Complex.normSq (T̃ i)`. -/
theorem complexStrength_eq_lorentzian_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (F20 F02 : n → ℂ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let T := qrpaPosTransitionAmplitudes X Y F20 F02
    let Ttilde := qrpaNegTransitionAmplitudes X Y F20 F02
    complexStrength A B F20 F02 ω γ =
      ∑ i : n, (Complex.normSq (T i) * lorentzianKernel γ (ω - Ω i) -
        Complex.normSq (Ttilde i) * lorentzianKernel γ (ω + Ω i)) := by
  intro T Ttilde
  rw [complexStrength_def, complexResponse_eq_spectral_sum hEig hSymp F20 F02 ω hγ,
    Complex.neg_im, neg_mul_neg, Complex.im_sum _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.add_im, mul_add, div_pi_im_star_mul_general, div_pi_im_star_mul_general,
    neg_div_pi_im_neg_inv_sub_complexFreq, neg_div_pi_im_neg_inv_add_complexFreq,
    lorentzianKernel_def, lorentzianKernel_def]; ring

/-- Identification of `complexStrength` with `smearedStrengthFunction` applied to the norms
`‖T i‖` and `‖T̃ i‖` of the complex QRPA transition amplitudes. -/
theorem complexStrength_eq_smearedStrengthFunction {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (F20 F02 : n → ℂ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let T := qrpaPosTransitionAmplitudes X Y F20 F02
    let Ttilde := qrpaNegTransitionAmplitudes X Y F20 F02
    complexStrength A B F20 F02 ω γ =
      smearedStrengthFunction (fun i => ‖T i‖) (fun i => ‖Ttilde i‖) Ω γ ω := by
  intro T Ttilde
  rw [complexStrength_eq_lorentzian_sum hEig hSymp F20 F02 ω hγ, smearedStrengthFunction_def]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [Complex.sq_norm, Complex.sq_norm]

end TransitionAmplitudesAndStrength

/-! ### 3. Distributional Dirac-Delta Limit and Off-Pole Pointwise Vanishing -/

section DiracDeltaLimit

private lemma lorentzianKernel_one_inv_mul {γ t : ℝ} (hγ : 0 < γ) :
    lorentzianKernel 1 (γ⁻¹ * t) = γ * lorentzianKernel γ t := by
  rw [lorentzianKernel_def, lorentzianKernel_def]
  have hγ_ne : γ ≠ 0 := hγ.ne'; have hden : t ^ 2 + γ ^ 2 ≠ 0 := by positivity
  field_simp

private lemma integral_mul_lorentzianKernel_sub_change_of_vars
    (φ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - a) =
      ∫ u : ℝ, φ (γ * u + a) * lorentzianKernel 1 u := by
  have hshift : ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - a) =
      ∫ t : ℝ, φ (t + a) * lorentzianKernel γ t := by
    simpa only [sub_add_cancel] using integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => φ (t + a) * lorentzianKernel γ t) a
  have hscale := MeasureTheory.Measure.integral_comp_inv_mul_left
    (fun u : ℝ => φ (γ * u + a) * lorentzianKernel 1 u) γ
  have hIntegrand : (fun t : ℝ => φ (γ * (γ⁻¹ * t) + a) * lorentzianKernel 1 (γ⁻¹ * t)) =
      fun t : ℝ => γ * (φ (t + a) * lorentzianKernel γ t) := by
    ext t; rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, lorentzianKernel_one_inv_mul hγ]; ring
  rw [hIntegrand, integral_const_mul, smul_eq_mul, abs_of_pos hγ] at hscale
  rw [hshift]; exact mul_left_cancel₀ hγ.ne' hscale

/-- **Distributional Dirac-delta limit of shifted Lorentzian kernels**: for every bounded
continuous test function `φ : ℝ → ℝ` and pole `a : ℝ`, integrating `φ` against
`lorentzianKernel γ (ω - a)` converges to `φ a` as `γ → 0⁺`. -/
theorem tendsto_integral_mul_lorentzianKernel_sub
    {φ : ℝ → ℝ} (hcont : Continuous φ) (hbound : ∃ C, ∀ x, |φ x| ≤ C) (a : ℝ) :
    Tendsto (fun γ => ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ a)) := by
  obtain ⟨C, hC⟩ := hbound
  let F : ℝ → ℝ → ℝ := fun γ u => φ (γ * u + a) * lorentzianKernel 1 u
  let bound : ℝ → ℝ := fun u => C * lorentzianKernel 1 u
  have hL1_nonneg : ∀ u : ℝ, 0 ≤ lorentzianKernel 1 u := lorentzianKernel_nonneg zero_le_one
  have hL1_cont : Continuous (lorentzianKernel 1) := continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) (by positivity)
  have hF_meas : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), AEStronglyMeasurable (F γ) volume :=
    Eventually.of_forall fun γ =>
      ((hcont.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
        hL1_cont).aestronglyMeasurable
  have hF_bound : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ u ∂volume, ‖F γ u‖ ≤ bound u := by
    refine Eventually.of_forall fun γ => Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL1_nonneg u)]
    exact mul_le_mul_of_nonneg_right (hC (γ * u + a)) (hL1_nonneg u)
  have hbound_int : Integrable bound volume := (integrable_lorentzianKernel one_pos).const_mul C
  have hF_lim : ∀ᵐ u ∂volume,
      Tendsto (fun γ => F γ u) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (φ a * lorentzianKernel 1 u)) := by
    refine Eventually.of_forall fun u => ?_
    have harg : Tendsto (fun γ : ℝ => γ * u + a) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds a) := by
      have hcont_arg : ContinuousAt (fun γ : ℝ => γ * u + a) 0 :=
        (continuousAt_id.mul continuousAt_const).add continuousAt_const
      simpa using hcont_arg.tendsto.mono_left nhdsWithin_le_nhds
    exact (hcont.continuousAt.tendsto.comp harg).mul_const (lorentzianKernel 1 u)
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  have hlim_val : ∫ u : ℝ, φ a * lorentzianKernel 1 u = φ a := by
    rw [integral_const_mul, integral_lorentzianKernel_eq_one one_pos, mul_one]
  rw [hlim_val] at hdct; refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (integral_mul_lorentzianKernel_sub_change_of_vars φ hγ a).symm

/-- Integration against a finite nonnegative weighted sum of Dirac measures
`∑ i, ENNReal.ofReal (w i) • MeasureTheory.Measure.dirac (Ω i)` evaluates to
`∑ i, w i * φ (Ω i)`. -/
theorem integral_weightedDiracSum {n : Type*} [Fintype n]
    {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (Ω : n → ℝ) (φ : ℝ → ℝ) :
    ∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (w i) • MeasureTheory.Measure.dirac (Ω i)) =
      ∑ i : n, w i * φ (Ω i) := by
  have hint : ∀ i ∈ (Finset.univ : Finset n),
      Integrable φ (ENNReal.ofReal (w i) • MeasureTheory.Measure.dirac (Ω i)) :=
    fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw i)]

/-- Integration against a signed sum of Dirac measures at `{Ω i}` and `{-Ω i}` coincides with
the discrete weighted evaluation `∑ i, wPos i * φ (Ω i) - ∑ i, wNeg i * φ (-Ω i)` and with the
termwise Dirac-measure sum. -/
theorem integral_signedDiracSum_eq {n : Type*} [Fintype n]
    {wPos wNeg : n → ℝ} (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ i, 0 ≤ wNeg i)
    (Ω : n → ℝ) (φ : ℝ → ℝ) :
    (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (wPos i) • MeasureTheory.Measure.dirac (Ω i))) -
        (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (wNeg i) • MeasureTheory.Measure.dirac (-Ω i))) =
      ∑ i : n, wPos i * φ (Ω i) - ∑ i : n, wNeg i * φ (-Ω i) ∧
    (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (wPos i) • MeasureTheory.Measure.dirac (Ω i))) -
        (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (wNeg i) • MeasureTheory.Measure.dirac (-Ω i))) =
      ∑ i : n, (wPos i * (∫ ω : ℝ, φ ω ∂MeasureTheory.Measure.dirac (Ω i)) -
        wNeg i * (∫ ω : ℝ, φ ω ∂MeasureTheory.Measure.dirac (-Ω i))) := by
  have h1 :
      (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (wPos i) • MeasureTheory.Measure.dirac (Ω i))) -
        (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (wNeg i) • MeasureTheory.Measure.dirac (-Ω i))) =
      ∑ i : n, wPos i * φ (Ω i) - ∑ i : n, wNeg i * φ (-Ω i) := by
    rw [integral_weightedDiracSum hwPos Ω φ, integral_weightedDiracSum hwNeg (fun i => -Ω i) φ]
  refine ⟨h1, h1.trans ?_⟩; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [integral_dirac, integral_dirac]

private lemma integrable_mul_lorentzianKernel_sub {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hbound : ∃ C, ∀ x, |φ x| ≤ C) {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    Integrable (fun ω : ℝ => φ ω * lorentzianKernel γ (ω - a)) := by
  obtain ⟨C, hC⟩ := hbound
  refine ((integrable_lorentzianKernel hγ).comp_sub_right a).bdd_mul (c := C)
    hcont.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; exact hC ω

private lemma integral_mul_smearedStrength_eq {k : Type*} [Fintype k]
    (R_pos R_neg Ω : k → ℝ) {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hbound : ∃ C, ∀ x, |φ x| ≤ C) {γ : ℝ} (hγ : 0 < γ) :
    ∫ ω : ℝ, φ ω * smearedStrengthFunction R_pos R_neg Ω γ ω =
      ∑ j : k, ((R_pos j ^ 2 * ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - Ω j)) -
        (R_neg j ^ 2 * ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - (-Ω j)))) := by
  have h_eq : (fun ω : ℝ => φ ω * smearedStrengthFunction R_pos R_neg Ω γ ω) =
      fun ω : ℝ => ∑ j : k, (R_pos j ^ 2 * (φ ω * lorentzianKernel γ (ω - Ω j)) -
        R_neg j ^ 2 * (φ ω * lorentzianKernel γ (ω - (-Ω j)))) := by
    ext ω; rw [smearedStrengthFunction_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [sub_neg_eq_add]; ring
  rw [h_eq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub ((integrable_mul_lorentzianKernel_sub hcont hbound hγ (Ω j)).const_mul _)
      ((integrable_mul_lorentzianKernel_sub hcont hbound hγ (-Ω j)).const_mul _),
      integral_const_mul, integral_const_mul]
  · intro j _
    exact ((integrable_mul_lorentzianKernel_sub hcont hbound hγ (Ω j)).const_mul _).sub
      ((integrable_mul_lorentzianKernel_sub hcont hbound hγ (-Ω j)).const_mul _)

/-- **Distributional Dirac-delta limit for `smearedStrengthFunction`**: for any weights
`R_pos, R_neg`, pole frequencies `Ω`, and bounded continuous test function `φ`, integrating
`φ ω * smearedStrengthFunction R_pos R_neg Ω γ ω` converges as `γ → 0⁺` to
`∑ j, R_pos j ^ 2 * φ (Ω j) - ∑ j, R_neg j ^ 2 * φ (-Ω j)`. -/
theorem tendsto_integral_smearedStrength_dirac_limit {k : Type*} [Fintype k]
    (R_pos R_neg Ω : k → ℝ) {φ : ℝ → ℝ} (hcont : Continuous φ) (hbound : ∃ C, ∀ x, |φ x| ≤ C) :
    Tendsto (fun γ => ∫ ω : ℝ, φ ω * smearedStrengthFunction R_pos R_neg Ω γ ω)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j : k, R_pos j ^ 2 * φ (Ω j) - ∑ j : k, R_neg j ^ 2 * φ (-Ω j))) := by
  have hj : ∀ j : k,
      Tendsto (fun γ => (R_pos j ^ 2 * ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - Ω j)) -
          (R_neg j ^ 2 * ∫ ω : ℝ, φ ω * lorentzianKernel γ (ω - (-Ω j))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (R_pos j ^ 2 * φ (Ω j) - R_neg j ^ 2 * φ (-Ω j))) :=
    fun j => ((tendsto_integral_mul_lorentzianKernel_sub hcont hbound (Ω j)).const_mul
      (R_pos j ^ 2)).sub
      ((tendsto_integral_mul_lorentzianKernel_sub hcont hbound (-Ω j)).const_mul (R_neg j ^ 2))
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hj j
  rw [Finset.sum_sub_distrib] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (integral_mul_smearedStrength_eq R_pos R_neg Ω hcont hbound hγ).symm

/-- **Distributional Dirac-delta limit of the complex QRPA strength function**: as `γ → 0⁺`,
integrating `complexStrength A B F20 F02 ω γ` against any bounded continuous test function `φ`
converges to `∑ i, Complex.normSq (T i) * φ (Ω i) - ∑ i, Complex.normSq (T̃ i) * φ (-Ω i)`. -/
theorem tendsto_integral_complexStrength_dirac_limit {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (F20 F02 : n → ℂ) {φ : ℝ → ℝ} (hcont : Continuous φ) (hbound : ∃ C, ∀ x, |φ x| ≤ C) :
    let T := qrpaPosTransitionAmplitudes X Y F20 F02
    let Ttilde := qrpaNegTransitionAmplitudes X Y F20 F02
    Tendsto (fun γ => ∫ ω : ℝ, φ ω * complexStrength A B F20 F02 ω γ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : n, Complex.normSq (T i) * φ (Ω i) -
        ∑ i : n, Complex.normSq (Ttilde i) * φ (-Ω i))) := by
  intro T Ttilde
  have hbase := tendsto_integral_smearedStrength_dirac_limit
    (fun i => ‖T i‖) (fun i => ‖Ttilde i‖) Ω hcont hbound
  have hnorm_eq : ∑ i : n, ‖T i‖ ^ 2 * φ (Ω i) - ∑ i : n, ‖Ttilde i‖ ^ 2 * φ (-Ω i) =
      ∑ i : n, Complex.normSq (T i) * φ (Ω i) -
        ∑ i : n, Complex.normSq (Ttilde i) * φ (-Ω i) := by simp only [Complex.sq_norm]
  rw [hnorm_eq] at hbase; refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  congr 1; ext ω; rw [complexStrength_eq_smearedStrengthFunction hEig hSymp F20 F02 ω hγ.ne']

/-- Signed Dirac-measure representation of the distributional limit of `complexStrength` as
`γ → 0⁺`, identifying the limit with integration against the signed sum of
`MeasureTheory.Measure.dirac (Ω i)` and `MeasureTheory.Measure.dirac (-Ω i)`. -/
theorem tendsto_integral_complexStrength_dirac_measure {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (F20 F02 : n → ℂ) {φ : ℝ → ℝ} (hcont : Continuous φ) (hbound : ∃ C, ∀ x, |φ x| ≤ C) :
    let T := qrpaPosTransitionAmplitudes X Y F20 F02
    let Ttilde := qrpaNegTransitionAmplitudes X Y F20 F02
    Tendsto (fun γ => ∫ ω : ℝ, φ ω * complexStrength A B F20 F02 ω γ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ ω : ℝ, φ ω ∂(∑ i : n,
          ENNReal.ofReal (Complex.normSq (T i)) • MeasureTheory.Measure.dirac (Ω i))) -
        (∫ ω : ℝ, φ ω ∂(∑ i : n,
          ENNReal.ofReal (Complex.normSq (Ttilde i)) • MeasureTheory.Measure.dirac (-Ω i))))) ∧
    (∫ ω : ℝ, φ ω ∂(∑ i : n,
        ENNReal.ofReal (Complex.normSq (T i)) • MeasureTheory.Measure.dirac (Ω i))) -
      (∫ ω : ℝ, φ ω ∂(∑ i : n,
        ENNReal.ofReal (Complex.normSq (Ttilde i)) • MeasureTheory.Measure.dirac (-Ω i))) =
      ∑ i : n, (Complex.normSq (T i) * (∫ ω : ℝ, φ ω ∂MeasureTheory.Measure.dirac (Ω i)) -
        Complex.normSq (Ttilde i) * (∫ ω : ℝ, φ ω ∂MeasureTheory.Measure.dirac (-Ω i))) := by
  intro T Ttilde
  obtain ⟨h1, h2⟩ := integral_signedDiracSum_eq
    (fun i => Complex.normSq_nonneg (T i)) (fun i => Complex.normSq_nonneg (Ttilde i)) Ω φ
  refine ⟨?_, h2⟩; rw [h1]
  exact tendsto_integral_complexStrength_dirac_limit hEig hSymp F20 F02 hcont hbound

/-- **Distributional Dirac-delta limit in the real reduced amplitude representation**: as `γ → 0⁺`,
integrating `smearedStrengthFunction (reducedPosAmplitudes X Y F20 F02)
(reducedNegAmplitudes X Y F20 F02) Ω γ ω` against any bounded continuous test function `φ`
converges to the signed Dirac-measure integral at `{Ω i}` and `{-Ω i}`. -/
theorem tendsto_integral_reducedStrength_dirac_limit {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) (Ω : n → ℝ) (F20 F02 : n → ℝ)
    {φ : ℝ → ℝ} (hcont : Continuous φ) (hbound : ∃ C, ∀ x, |φ x| ≤ C) :
    let R_pos := reducedPosAmplitudes X Y F20 F02; let R_neg := reducedNegAmplitudes X Y F20 F02
    Tendsto (fun γ => ∫ ω : ℝ, φ ω * smearedStrengthFunction R_pos R_neg Ω γ ω)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : n, R_pos i ^ 2 * φ (Ω i) - ∑ i : n, R_neg i ^ 2 * φ (-Ω i))) ∧
    (∫ ω : ℝ, φ ω ∂(∑ i : n, ENNReal.ofReal (R_pos i ^ 2) • MeasureTheory.Measure.dirac (Ω i))) -
      (∫ ω : ℝ, φ ω ∂(∑ i : n,
        ENNReal.ofReal (R_neg i ^ 2) • MeasureTheory.Measure.dirac (-Ω i))) =
      ∑ i : n, R_pos i ^ 2 * φ (Ω i) - ∑ i : n, R_neg i ^ 2 * φ (-Ω i) := by
  intro R_pos R_neg
  exact ⟨tendsto_integral_smearedStrength_dirac_limit R_pos R_neg Ω hcont hbound,
    (integral_signedDiracSum_eq (fun i => sq_nonneg (R_pos i))
      (fun i => sq_nonneg (R_neg i)) Ω φ).1⟩

/-- **Off-pole pointwise vanishing of `complexStrength`**: for any frequency `ω` outside the pole
locus `{±Ω i}`, `complexStrength A B F20 F02 ω γ` converges to `0` as `γ → 0⁺`. -/
theorem tendsto_complexStrength_off_poles {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {Ω : n → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X Y =
      Matrix.signatureMatrix n ℂ * Matrix.particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i => (Ω i : ℂ)) (fun i => -(Ω i : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X Y)ᴴ * Matrix.signatureMatrix n ℂ *
      Matrix.particleHoleEigenvectorMatrix X Y = Matrix.signatureMatrix n ℂ)
    (F20 F02 : n → ℂ) {ω : ℝ} (hω : ω ∉ Set.range Ω ∪ Set.range (fun i => -Ω i)) :
    Tendsto (fun γ => complexStrength A B F20 F02 ω γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let T := qrpaPosTransitionAmplitudes X Y F20 F02
  let Ttilde := qrpaNegTransitionAmplitudes X Y F20 F02
  have hω_ne : ∀ i : n, ω ≠ Ω i ∧ ω ≠ -Ω i := fun i =>
    ⟨fun h => hω (Or.inl ⟨i, h.symm⟩), fun h => hω (Or.inr ⟨i, h.symm⟩)⟩
  have hi : ∀ i : n,
      Tendsto (fun γ => Complex.normSq (T i) * lorentzianKernel γ (ω - Ω i) -
          Complex.normSq (Ttilde i) * lorentzianKernel γ (ω + Ω i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
    intro i
    have hpos_i : ω - Ω i ≠ 0 := sub_ne_zero.mpr (hω_ne i).1
    have hneg_i : ω + Ω i ≠ 0 := fun h => (hω_ne i).2 (eq_neg_of_add_eq_zero_left h)
    simpa only [mul_zero, sub_zero] using
      ((tendsto_lorentzianKernel_nhdsGT_zero hpos_i).const_mul (Complex.normSq (T i))).sub
        ((tendsto_lorentzianKernel_nhdsGT_zero hneg_i).const_mul (Complex.normSq (Ttilde i)))
  have hsum := tendsto_finsetSum Finset.univ fun i _ => hi i
  simp only [Finset.sum_const_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (complexStrength_eq_lorentzian_sum hEig hSymp F20 F02 ω hγ.ne').symm

end DiracDeltaLimit


end Papers.arxiv_2607_01114

end
