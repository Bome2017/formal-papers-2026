module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.OperatorNorms

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2607_10765.HolderMoments
import Papers.arxiv_2607_10765.PauliAlgebra
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lehmann Spectral Representation, Diagonal Fourier Span, and Correlator Derivative

This module establishes three exact and spectral ingredients needed to deduce the spectral gap of
a Lee-Yang Hamiltonian from correlation decay (`arXiv:2607.10765v1`, Sections 2–3):

1. The Lehmann spectral representation and positivity of the imaginary-time two-point correlator at
   separation `β / 2`, together with single-eigenstate lower bounds and Gibbs weight estimates.
2. The Fourier expansion of arbitrary computational-basis diagonal matrices in the Pauli-`Z`
   product basis `{Z_S}_{S ⊆ [n]}`, and the resulting orthonormal-pair contradiction for states
   with identical diagonal expectations and vanishing off-diagonal `Z_S` matrix elements.
3. Exact differentiation of `exactCorr sys h β S s` with respect to `s`, its derivative norm bound
   `≤ 2 * gammaBound sys h`, and the mean-value Lipschitz bound on `[0, β]`.

## Main declarations

* `Papers.arxiv_2607_10765.im_exactExpectation_eq_zero`,
  `Papers.arxiv_2607_10765.exactCorr_eq_centered_twoPoint`,
  `Papers.arxiv_2607_10765.lehmann_representation`,
  `Papers.arxiv_2607_10765.lehmann_nonneg`,
  `Papers.arxiv_2607_10765.lehmann_eigenvalues₀_term_le`,
  `Papers.arxiv_2607_10765.lehmann_weight_ge`:
  spectral representation, nonnegativity, and Gibbs weight bounds.
* `Papers.arxiv_2607_10765.diagonal_eq_sum_pauliZProd`,
  `Papers.arxiv_2607_10765.orthonormal_pair_contradiction_of_pauliZProd`:
  Fourier expansion of diagonal operators and orthonormal-pair exclusion.
* `Papers.arxiv_2607_10765.hasDerivAt_exactCorr`,
  `Papers.arxiv_2607_10765.norm_deriv_exactCorr_le`,
  `Papers.arxiv_2607_10765.norm_exactCorr_sub_le`:
  imaginary-time derivative of `exactCorr` and its Lipschitz bound on `[0, β]`.

## Source correspondence

* `lem:lehmann`, `eq:lehmann_decomposition` (`main.tex:350-367`):
  `im_exactExpectation_eq_zero`, `exactCorr_eq_centered_twoPoint`, `lehmann_representation`,
  `lehmann_nonneg`.
* `main.tex:377-387`: `lehmann_eigenvalues₀_term_le`, `lehmann_weight_ge`.
* `main.tex:400-411`: `diagonal_eq_sum_pauliZProd`,
  `orthonormal_pair_contradiction_of_pauliZProd`.
* `main.tex:313-316`, `eq:discritization_error_bound`:
  `hasDerivAt_exactCorr`, `norm_deriv_exactCorr_le`, `norm_exactCorr_sub_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped MatrixOrder

namespace Papers.arxiv_2607_10765

section Lehmann

variable {n : ℕ}

/-- The partition function `partitionFn sys h β` is real (`im = 0`). -/
theorem im_partitionFn_eq_zero (sys : TwoQubitSystem n) (h β : ℝ) :
    (partitionFn sys h β).im = 0 := by
  have hE := isHermitian_exp_neg_beta_fieldHamiltonian sys h β
  have hstar : star (partitionFn sys h β) = partitionFn sys h β := by
    rw [partitionFn_def, ← Matrix.trace_conjTranspose, hE.eq]
  exact Complex.conj_eq_iff_im.mp hstar

/-- For any Hermitian matrix `A`, `exactExpectation sys h β A` is real (`im = 0`). -/
theorem im_exactExpectation_eq_zero (sys : TwoQubitSystem n) (h β : ℝ) {A : QubitMat n}
    (hA : A.IsHermitian) :
    (exactExpectation sys h β A).im = 0 := by
  have hE := isHermitian_exp_neg_beta_fieldHamiltonian sys h β
  have hZ : star (partitionFn sys h β) = partitionFn sys h β :=
    Complex.conj_eq_iff_im.mpr (im_partitionFn_eq_zero sys h β)
  have htr : star (NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h) * A).trace =
      (NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h) * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hE.eq,
      Matrix.trace_mul_comm]
  have hstar : star (exactExpectation sys h β A) = exactExpectation sys h β A := by
    rw [exactExpectation_def, thermalState_def, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, star_mul, star_inv₀, hZ, htr, mul_comm]
  exact Complex.conj_eq_iff_im.mp hstar

/-- Subtracting a Hermitian expectation multiple of `1` from a Hermitian matrix yields a
Hermitian matrix. -/
theorem isHermitian_centered (sys : TwoQubitSystem n) (h β : ℝ) {A : QubitMat n}
    (hA : A.IsHermitian) :
    (A - exactExpectation sys h β A • 1).IsHermitian := by
  have hstar : star (exactExpectation sys h β A) = exactExpectation sys h β A :=
    Complex.conj_eq_iff_im.mpr (im_exactExpectation_eq_zero sys h β hA)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hA.eq, hstar]

/-- Right insertion of `1` in `exactTwoPoint` reduces to `exactExpectation`. -/
theorem exactTwoPoint_one_right (sys : TwoQubitSystem n) (h β : ℝ) (A : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β A 1 t = exactExpectation sys h β A := by
  have hneg : -(t : ℂ) • fieldHamiltonian sys h = -((t : ℂ) • fieldHamiltonian sys h) := by
    rw [neg_smul]
  rw [exactTwoPoint_def]
  simp only [Matrix.mul_one]
  calc
    (thermalState sys h β * A * NormedSpace.exp (-(t : ℂ) • fieldHamiltonian sys h) *
        NormedSpace.exp ((t : ℂ) • fieldHamiltonian sys h)).trace
        = (thermalState sys h β * A *
            (NormedSpace.exp (-((t : ℂ) • fieldHamiltonian sys h)) *
              NormedSpace.exp ((t : ℂ) • fieldHamiltonian sys h))).trace := by
          simp only [mul_assoc, hneg]
    _ = (thermalState sys h β * A).trace := by
          rw [Matrix.exp_neg_mul_exp, Matrix.mul_one]
    _ = exactExpectation sys h β A := (exactExpectation_def sys h β A).symm

/-- Left insertion of `1` in `exactTwoPoint` reduces to `exactExpectation`. -/
theorem exactTwoPoint_one_left (sys : TwoQubitSystem n) (h β : ℝ) (B : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β 1 B t = exactExpectation sys h β B := by
  let H := fieldHamiltonian sys h
  have hexp : NormedSpace.exp (-((β - t : ℝ) : ℂ) • H) * NormedSpace.exp (-(t : ℂ) • H) =
      NormedSpace.exp (-(β : ℂ) • H) := by
    rw [← NormedSpace.exp_add_smul H (-((β - t : ℝ) : ℂ)) (-(t : ℂ))]
    congr 2; push_cast; ring
  rw [exactTwoPoint_eq_inv_trace, Matrix.one_mul]
  calc
    (partitionFn sys h β)⁻¹ *
        (NormedSpace.exp (-(t : ℂ) • H) * B *
          NormedSpace.exp (-((β - t : ℝ) : ℂ) • H)).trace
        = (partitionFn sys h β)⁻¹ *
            ((NormedSpace.exp (-(t : ℂ) • H) * B) *
              NormedSpace.exp (-((β - t : ℝ) : ℂ) • H)).trace := by rfl
    _ = (partitionFn sys h β)⁻¹ *
            (NormedSpace.exp (-((β - t : ℝ) : ℂ) • H) *
              (NormedSpace.exp (-(t : ℂ) • H) * B)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = (partitionFn sys h β)⁻¹ *
            ((NormedSpace.exp (-((β - t : ℝ) : ℂ) • H) *
              NormedSpace.exp (-(t : ℂ) • H)) * B).trace := by
          simp only [mul_assoc]
    _ = (partitionFn sys h β)⁻¹ * (NormedSpace.exp (-(β : ℂ) • H) * B).trace := by rw [hexp]
    _ = exactExpectation sys h β B := by
          rw [exactExpectation_def, thermalState_def, Matrix.smul_mul, Matrix.trace_smul,
            smul_eq_mul]

/-- Both insertions equal to `1` give `1` in `exactTwoPoint`. -/
theorem exactTwoPoint_one_one (sys : TwoQubitSystem n) (h β t : ℝ) :
    exactTwoPoint sys h β 1 1 t = 1 := by
  rw [exactTwoPoint_one_right, exactExpectation_def, thermalState_def, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, ← partitionFn_def,
    inv_mul_cancel₀ (partitionFn_ne_zero sys h β)]

private theorem exactTwoPoint_sub_left (sys : TwoQubitSystem n) (h β : ℝ)
    (A₁ A₂ B : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β (A₁ - A₂) B t =
      exactTwoPoint sys h β A₁ B t - exactTwoPoint sys h β A₂ B t := by
  simp only [exactTwoPoint_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

private theorem exactTwoPoint_sub_right (sys : TwoQubitSystem n) (h β : ℝ)
    (A B₁ B₂ : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β A (B₁ - B₂) t =
      exactTwoPoint sys h β A B₁ t - exactTwoPoint sys h β A B₂ t := by
  simp only [exactTwoPoint_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

private theorem exactTwoPoint_smul_left (sys : TwoQubitSystem n) (h β : ℝ)
    (c : ℂ) (A B : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β (c • A) B t = c * exactTwoPoint sys h β A B t := by
  simp only [exactTwoPoint_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem exactTwoPoint_smul_right (sys : TwoQubitSystem n) (h β : ℝ)
    (c : ℂ) (A B : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β A (c • B) t = c * exactTwoPoint sys h β A B t := by
  simp only [exactTwoPoint_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Centering `A` by subtracting `⟨A⟩_β • 1` turns the connected two-point function
`⟨A(0) A(t)⟩_β - ⟨A⟩_β^2` into `⟨Ahat(0) Ahat(t)⟩_β`. -/
theorem exactCorr_eq_centered_twoPoint (sys : TwoQubitSystem n) (h β : ℝ)
    (A : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β A A t - (exactExpectation sys h β A) ^ 2 =
      exactTwoPoint sys h β (A - exactExpectation sys h β A • 1)
        (A - exactExpectation sys h β A • 1) t := by
  set μ := exactExpectation sys h β A
  rw [exactTwoPoint_sub_left, exactTwoPoint_sub_right, exactTwoPoint_sub_right,
    exactTwoPoint_smul_left, exactTwoPoint_smul_right, exactTwoPoint_smul_left,
    exactTwoPoint_smul_right, exactTwoPoint_one_right, exactTwoPoint_one_left,
    exactTwoPoint_one_one]
  ring

private theorem exp_real_smul_fieldHamiltonian (sys : TwoQubitSystem n) (h s : ℝ) :
    let hH := isHermitian_fieldHamiltonian sys h
    let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
    NormedSpace.exp ((s : ℂ) • fieldHamiltonian sys h) =
      U * Matrix.diagonal (fun l : Fin n → Bool ↦ (Real.exp (s * hH.eigenvalues l) : ℂ)) *
        Uᴴ := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  intro hH U
  have hU_unit : IsUnit U := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2 |> fun h1 ↦
    ⟨⟨U, Uᴴ, Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2, h1⟩, rfl⟩)
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp
    hH.eigenvectorUnitary.2)
  have hspec : fieldHamiltonian sys h =
      U * Matrix.diagonal (fun l ↦ (hH.eigenvalues l : ℂ)) * U⁻¹ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hU_inv, Function.comp_def, Matrix.star_eq_conjTranspose] using hs
  have hsmul : (s : ℂ) • fieldHamiltonian sys h =
      U * Matrix.diagonal (fun l ↦ ((s * hH.eigenvalues l : ℝ) : ℂ)) * U⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg (fun D ↦ U * D * U⁻¹) ?_
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul]
    split_ifs <;> ring
  rw [hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  refine congrArg (fun D ↦ U * D * Uᴴ) (congrArg Matrix.diagonal (funext fun l ↦ ?_))
  rw [Pi.coe_exp]
  exact RCLike.exp_ofReal (s * hH.eigenvalues l)

private theorem trace_conj_eigenvectorUnitary {n : ℕ} {H : QubitMat n} (hH : H.IsHermitian)
    (X : QubitMat n) :
    let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
    (Uᴴ * X * U).trace = X.trace := by
  intro U
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

private theorem eigenvectorUnitary_conj_mul_apply {n : ℕ} {H : QubitMat n} (hH : H.IsHermitian)
    (M : QubitMat n) (l l' : Fin n → Bool) :
    let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
    (Uᴴ * M * U) l l' = ⟪hH.eigenvectorBasis l, M.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ := by
  intro U
  have hU_apply : ∀ a b, U a b = (hH.eigenvectorBasis b).ofLp a := fun a b ↦ by
    simp [U]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hU_apply, dotProduct,
    Pi.star_apply, Matrix.toLpLin_apply, Matrix.mulVec]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Spectral expansion of `partitionFn sys h β` over the eigenvalues of `fieldHamiltonian sys h`.
-/
theorem partitionFn_eq_sum_eigenvalues (sys : TwoQubitSystem n) (h β : ℝ) :
    let hH := isHermitian_fieldHamiltonian sys h
    partitionFn sys h β = ∑ l : Fin n → Bool, (Real.exp (-β * hH.eigenvalues l) : ℂ) := by
  intro hH
  let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
  let D : QubitMat n := Matrix.diagonal (fun l ↦ (Real.exp (-β * hH.eigenvalues l) : ℂ))
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hexp : NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h) = U * D * Uᴴ := by
    simpa [D, Complex.ofReal_neg, neg_mul] using exp_real_smul_fieldHamiltonian sys h (-β)
  rw [partitionFn_def, hexp, ← trace_conj_eigenvectorUnitary hH]
  have hconj : Uᴴ * (U * D * Uᴴ) * U = D := by
    calc
      Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [mul_assoc]
      _ = D := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  rw [hconj, Matrix.trace_diagonal]

/-- **Lehmann spectral representation**: for any Hermitian operator `A` and separation `β / 2`,
`⟨A(0) A(β/2)⟩_β - ⟨A⟩_β^2` equals `Z⁻¹ ∑_{l,l'} exp(-β(E_l + E_{l'})/2) |⟨l|Ahat|l'⟩|^2`. -/
theorem lehmann_representation (sys : TwoQubitSystem n) (h β : ℝ) {A : QubitMat n}
    (hA : A.IsHermitian) :
    let H := fieldHamiltonian sys h
    let hH : H.IsHermitian := isHermitian_fieldHamiltonian sys h
    let Ahat := A - exactExpectation sys h β A • 1
    exactTwoPoint sys h β A A (β / 2) - (exactExpectation sys h β A) ^ 2 =
      (partitionFn sys h β)⁻¹ *
        ∑ l : Fin n → Bool, ∑ l' : Fin n → Bool,
          (Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) : ℂ) *
            (‖⟪hH.eigenvectorBasis l,
              Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℂ) := by
  intro H hH Ahat
  let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let d : (Fin n → Bool) → ℂ := fun l ↦ (Real.exp (-β / 2 * hH.eigenvalues l) : ℂ)
  have hexp : NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H) = U * Matrix.diagonal d * Uᴴ := by
    simpa [d, H, Complex.ofReal_neg, neg_div] using exp_real_smul_fieldHamiltonian sys h (-(β / 2))
  have hsub : β - β / 2 = β / 2 := by ring
  have hAhat : Ahat.IsHermitian := isHermitian_centered sys h β hA
  let B : QubitMat n := Uᴴ * Ahat * U
  have hB : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hAhat.eq, mul_assoc]
  have hconj :
      Uᴴ * (Ahat * (U * Matrix.diagonal d * Uᴴ) * Ahat * (U * Matrix.diagonal d * Uᴴ)) * U =
        B * Matrix.diagonal d * B * Matrix.diagonal d := by
    calc
      Uᴴ * (Ahat * (U * Matrix.diagonal d * Uᴴ) * Ahat * (U * Matrix.diagonal d * Uᴴ)) * U
          = (Uᴴ * Ahat * U) * Matrix.diagonal d * (Uᴴ * Ahat * U) * Matrix.diagonal d *
              (Uᴴ * U) := by
            simp only [mul_assoc]
      _ = B * Matrix.diagonal d * B * Matrix.diagonal d := by rw [hUU', Matrix.mul_one]
  have htrace : (B * Matrix.diagonal d * B * Matrix.diagonal d).trace =
      ∑ l : Fin n → Bool, ∑ l' : Fin n → Bool,
        (Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) : ℂ) *
          (‖⟪hH.eigenvectorBasis l, Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℂ) := by
    have hmul : ∀ l : Fin n → Bool,
        (B * Matrix.diagonal d * B) l l = ∑ l' : Fin n → Bool, B l l' * d l' * B l' l := by
      intro l
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Matrix.mul_diagonal]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    have hexp_mul : d l * d l' =
        (Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) : ℂ) := by
      simp only [d, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    have hB_entry : B l l' * B l' l =
        (‖⟪hH.eigenvectorBasis l, Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℂ) := by
      have hconj_entry : B l' l = star (B l l') := by
        calc
          B l' l = Bᴴ l' l := by rw [hB.eq]
          _ = star (B l l') := rfl
      have hinner : B l l' =
          ⟪hH.eigenvectorBasis l, Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ := by
        simpa [B, U] using eigenvectorUnitary_conj_mul_apply hH Ahat l l'
      rw [hconj_entry, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, hinner]
    calc
      (B l l' * d l') * B l' l * d l = (d l * d l') * (B l l' * B l' l) := by ring
      _ = (Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) : ℂ) *
            (‖⟪hH.eigenvectorBasis l,
              Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℂ) := by
          rw [hexp_mul, hB_entry]
  rw [exactCorr_eq_centered_twoPoint, exactTwoPoint_eq_inv_trace, hsub]
  change (partitionFn sys h β)⁻¹ *
    (Ahat * NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H) * Ahat *
      NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H)).trace = _
  rw [hexp, ← trace_conj_eigenvectorUnitary hH, hconj, htrace]

private theorem lehmann_representation_real (sys : TwoQubitSystem n) (h β : ℝ) {A : QubitMat n}
    (hA : A.IsHermitian) :
    let hH := isHermitian_fieldHamiltonian sys h
    let Ahat := A - exactExpectation sys h β A • 1
    exactTwoPoint sys h β A A (β / 2) - (exactExpectation sys h β A) ^ 2 =
      (((partitionFn sys h β).re⁻¹ *
        ∑ l : Fin n → Bool, ∑ l' : Fin n → Bool,
          Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) *
            ‖⟪hH.eigenvectorBasis l,
              Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  intro hH Ahat
  rw [lehmann_representation sys h β hA]
  have hZ_im : (partitionFn sys h β).im = 0 := im_partitionFn_eq_zero sys h β
  have hZ_eq : partitionFn sys h β = ((partitionFn sys h β).re : ℂ) :=
    Complex.ext rfl (by simp [hZ_im])
  have hsum_eq :
      (∑ l : Fin n → Bool, ∑ l' : Fin n → Bool,
        (Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) : ℂ) *
          (‖⟪hH.eigenvectorBasis l,
            Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℂ)) =
      ((∑ l : Fin n → Bool, ∑ l' : Fin n → Bool,
        Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) *
          ‖⟪hH.eigenvectorBasis l,
            Ahat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hZ_eq, hsum_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a Hermitian operator `A`, `⟨A(0) A(β/2)⟩_β - ⟨A⟩_β^2` has zero imaginary part. -/
theorem lehmann_im_eq_zero (sys : TwoQubitSystem n) (h β : ℝ) {A : QubitMat n}
    (hA : A.IsHermitian) :
    (exactTwoPoint sys h β A A (β / 2) - (exactExpectation sys h β A) ^ 2).im = 0 := by
  rw [lehmann_representation_real sys h β hA, Complex.ofReal_im]

/-- **Positivity of the Lehmann representation**: for Hermitian `A`,
`0 ≤ (⟨A(0) A(β/2)⟩_β - ⟨A⟩_β^2).re`. -/
theorem lehmann_nonneg (sys : TwoQubitSystem n) (h β : ℝ) {A : QubitMat n}
    (hA : A.IsHermitian) :
    0 ≤ (exactTwoPoint sys h β A A (β / 2) - (exactExpectation sys h β A) ^ 2).re := by
  rw [lehmann_representation_real sys h β hA, Complex.ofReal_re]
  refine mul_nonneg (inv_nonneg.mpr (re_partitionFn_pos sys h β).le) ?_
  exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun l' _ ↦
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Single-eigenstate-pair upper bound from the Lehmann representation of `exactCorr`, indexed via
the sorted eigenvalues `hH.eigenvalues₀`. -/
theorem lehmann_eigenvalues₀_term_le (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n))
    (i j : Fin (Fintype.card (Fin n → Bool))) :
    let hH := isHermitian_fieldHamiltonian sys h
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Bool)))
    let Zhat := pauliZProd S - exactExpectation sys h β (pauliZProd S) • 1
    Real.exp (-β * (hH.eigenvalues₀ i + hH.eigenvalues₀ j) / 2) / (partitionFn sys h β).re *
      ‖⟪hH.eigenvectorBasis (e i), Zhat.toEuclideanLin (hH.eigenvectorBasis (e j))⟫_ℂ‖ ^ 2 ≤
      (exactCorr sys h β S (β / 2)).re := by
  intro hH e Zhat
  have hrep := lehmann_representation_real sys h β (pauliZProd_isHermitian S)
  rw [← exactCorr_def] at hrep
  rw [hrep, Complex.ofReal_re]
  have hterm_nonneg : ∀ l l' : Fin n → Bool,
      0 ≤ Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) *
        ‖⟪hH.eigenvectorBasis l, Zhat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 :=
    fun l l' ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hsingle :
      Real.exp (-β * (hH.eigenvalues (e i) + hH.eigenvalues (e j)) / 2) *
          ‖⟪hH.eigenvectorBasis (e i), Zhat.toEuclideanLin (hH.eigenvectorBasis (e j))⟫_ℂ‖ ^ 2 ≤
        ∑ l : Fin n → Bool, ∑ l' : Fin n → Bool,
          Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) *
            ‖⟪hH.eigenvectorBasis l, Zhat.toEuclideanLin (hH.eigenvectorBasis l')⟫_ℂ‖ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun l' _ ↦
      hterm_nonneg l l') (Finset.mem_univ (e i)))
    exact Finset.single_le_sum (fun l' _ ↦ hterm_nonneg (e i) l') (Finset.mem_univ (e j))
  have hei : hH.eigenvalues (e i) = hH.eigenvalues₀ i :=
    hH.eigenvalues_apply_equivOfCardEq i
  have hej : hH.eigenvalues (e j) = hH.eigenvalues₀ j :=
    hH.eigenvalues_apply_equivOfCardEq j
  rw [← hei, ← hej, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr (re_partitionFn_pos sys h β).le)

/-- Exponential Gibbs weight lower bound for low-lying eigenstates `E_i, E_j ≤ E₀ + δ` when
`0 ≤ β`: `(2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ) ≤ exp(-β(E_i + E_j)/2) / Z.re`. -/
theorem lehmann_weight_ge (sys : TwoQubitSystem n) (h : ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    {i j : Fin (Fintype.card (Fin n → Bool))} :
    let hH := isHermitian_fieldHamiltonian sys h
    let E₀ := hH.eigenvalues₀ ⟨Fintype.card (Fin n → Bool) - 1,
      Nat.sub_lt Fintype.card_pos one_pos⟩
    hH.eigenvalues₀ i ≤ E₀ + δ → hH.eigenvalues₀ j ≤ E₀ + δ →
    (2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ) ≤
      Real.exp (-β * (hH.eigenvalues₀ i + hH.eigenvalues₀ j) / 2) / (partitionFn sys h β).re := by
  intro hH E₀ hi hj
  let idx₀ : Fin (Fintype.card (Fin n → Bool)) :=
    ⟨Fintype.card (Fin n → Bool) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Bool)))
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_bool]
  have hZ_re : (partitionFn sys h β).re =
      ∑ k : Fin (Fintype.card (Fin n → Bool)), Real.exp (-β * hH.eigenvalues₀ k) := by
    rw [partitionFn_eq_sum_eigenvalues sys h β]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact (Fintype.sum_equiv e _ _ fun k ↦ by
      rw [hH.eigenvalues_apply_equivOfCardEq k]).symm
  have hZ_le : (partitionFn sys h β).re ≤ (2 : ℝ) ^ n * Real.exp (-β * E₀) := by
    rw [hZ_re]
    calc
      ∑ k : Fin (Fintype.card (Fin n → Bool)), Real.exp (-β * hH.eigenvalues₀ k)
          ≤ ∑ _k : Fin (Fintype.card (Fin n → Bool)), Real.exp (-β * E₀) := by
            refine Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr ?_
            have hk_le : k ≤ idx₀ := Fin.le_def.mpr (Nat.le_pred_of_lt k.isLt)
            have hE₀_le : E₀ ≤ hH.eigenvalues₀ k := hH.eigenvalues₀_antitone hk_le
            nlinarith
      _ = (Fintype.card (Fin n → Bool) : ℝ) * Real.exp (-β * E₀) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ n * Real.exp (-β * E₀) := by
            rw [hcard]; norm_cast
  have hnum : Real.exp (-β * E₀) * Real.exp (-β * δ) ≤
      Real.exp (-β * (hH.eigenvalues₀ i + hH.eigenvalues₀ j) / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hZ_pos : 0 < (partitionFn sys h β).re := re_partitionFn_pos sys h β
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n * Real.exp (-β * E₀) := by positivity
  calc
    (2 : ℝ) ^ (-n : ℤ) * Real.exp (-β * δ)
        = (Real.exp (-β * E₀) * Real.exp (-β * δ)) / ((2 : ℝ) ^ n * Real.exp (-β * E₀)) := by
          rw [zpow_neg, zpow_natCast]
          have hE_ne : Real.exp (-β * E₀) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hE_ne]
    _ ≤ (Real.exp (-β * E₀) * Real.exp (-β * δ)) / (partitionFn sys h β).re := by
          exact div_le_div_of_nonneg_left (by positivity) hZ_pos hZ_le
    _ ≤ Real.exp (-β * (hH.eigenvalues₀ i + hH.eigenvalues₀ j) / 2) /
          (partitionFn sys h β).re := by
          exact div_le_div_of_nonneg_right hnum hZ_pos.le

end Lehmann

section FourierDiagonal

variable {n : ℕ}

/-- Every matrix diagonal in the computational basis expands in the Pauli-`Z` product basis
`{pauliZProd S}_{S ⊆ [n]}`. -/
theorem diagonal_eq_sum_pauliZProd (d : (Fin n → Bool) → ℂ) :
    Matrix.diagonal d =
      (2⁻¹ ^ n : ℂ) • ∑ S : Finset (Fin n),
        (∑ x : Fin n → Bool, d x * ∏ i ∈ S, (QuantumInformation.bitSpin (x i) : ℂ)) •
          pauliZProd S := by
  ext a b
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, pauliZProd_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n → Bool,
        ∑ S : Finset (Fin n),
          d x * ((∏ i ∈ S, (QuantumInformation.bitSpin (x i) : ℂ)) *
            ∏ i ∈ S, (QuantumInformation.bitSpin (a i) : ℂ)) =
        d x * (if x = a then (2 ^ n : ℂ) else 0) := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      have hprod_mul : ∀ S : Finset (Fin n),
          (∏ i ∈ S, (QuantumInformation.bitSpin (x i) : ℂ)) *
            (∏ i ∈ S, (QuantumInformation.bitSpin (a i) : ℂ)) =
          ∏ i ∈ S, ((QuantumInformation.bitSpin (x i) : ℂ) *
            (QuantumInformation.bitSpin (a i) : ℂ)) :=
        fun S ↦ (Finset.prod_mul_distrib).symm
      simp_rw [hprod_mul]
      have hpowerset :
          (∑ S : Finset (Fin n), ∏ i ∈ S, ((QuantumInformation.bitSpin (x i) : ℂ) *
            (QuantumInformation.bitSpin (a i) : ℂ))) =
          ∏ i : Fin n, (1 + (QuantumInformation.bitSpin (x i) : ℂ) *
            (QuantumInformation.bitSpin (a i) : ℂ)) := by
        rw [Finset.prod_one_add]
        simp
      rw [hpowerset]
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte]
        calc
          ∏ i : Fin n, (1 + (QuantumInformation.bitSpin (x i) : ℂ) *
              (QuantumInformation.bitSpin (x i) : ℂ))
              = ∏ _i : Fin n, (2 : ℂ) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                cases x i <;> simp <;> norm_num
          _ = (2 ^ n : ℂ) := by simp
      · simp only [hxa, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxa
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        cases hx : x i₀ <;> cases ha : a i₀ <;> simp_all
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      rw [← mul_assoc, mul_comm (2⁻¹ ^ n : ℂ) (d a), mul_assoc, ← mul_pow]
      norm_num
    · intro x _ hxa
      simp [hxa]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · simp [hab]

/-- If `a, b : QubitSpace n` are normalized with `⟪a, b⟫_ℂ = 0`, `⟪a, Z_S b⟫_ℂ = 0`, and
`⟪a, Z_S a⟫_ℂ = ⟪b, Z_S b⟫_ℂ` for all nonempty `S`, then every computational-basis diagonal matrix
`D` satisfies `⟪a, D b⟫_ℂ = 0` and `⟪a, D a⟫_ℂ = ⟪b, D b⟫_ℂ`. -/
theorem inner_diagonal_eq_of_pauliZProd {a b : QuantumInformation.QubitSpace n}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hoff : ∀ S : Finset (Fin n), S.Nonempty → ⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ = 0)
    (hdiag : ∀ S : Finset (Fin n), S.Nonempty →
      ⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ = ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ)
    (d : (Fin n → Bool) → ℂ) :
    ⟪a, (Matrix.diagonal d).toEuclideanLin b⟫_ℂ = 0 ∧
      ⟪a, (Matrix.diagonal d).toEuclideanLin a⟫_ℂ =
        ⟪b, (Matrix.diagonal d).toEuclideanLin b⟫_ℂ := by
  have hoff_all : ∀ S : Finset (Fin n), ⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ = 0 := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa [pauliZProd_empty] using hab
    · exact hoff S hS
  have hdiag_all : ∀ S : Finset (Fin n),
      ⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ = ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [pauliZProd_empty, inner_self_eq_norm_sq_to_K, ha, hb]
    · exact hdiag S hS
  rw [diagonal_eq_sum_pauliZProd d]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_smul_right, inner_sum]
  constructor
  · simp [hoff_all]
  · refine congrArg ((2⁻¹ ^ n : ℂ) * ·) (Finset.sum_congr rfl fun S _ ↦ ?_)
    rw [hdiag_all S]

/-- Two orthonormal vectors in `QubitSpace n` cannot simultaneously have `⟪a, Z_S b⟫_ℂ = 0` and
`⟪a, Z_S a⟫_ℂ = ⟪b, Z_S b⟫_ℂ` for all nonempty `S`. -/
theorem orthonormal_pair_contradiction_of_pauliZProd {a b : QuantumInformation.QubitSpace n}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hoff : ∀ S : Finset (Fin n), S.Nonempty → ⟪a, (pauliZProd S).toEuclideanLin b⟫_ℂ = 0)
    (hdiag : ∀ S : Finset (Fin n), S.Nonempty →
      ⟪a, (pauliZProd S).toEuclideanLin a⟫_ℂ = ⟪b, (pauliZProd S).toEuclideanLin b⟫_ℂ) :
    False := by
  have hbasis : ∀ x : Fin n → Bool,
      star (a.ofLp x) * b.ofLp x = 0 ∧ ‖a.ofLp x‖ ^ 2 = ‖b.ofLp x‖ ^ 2 := by
    intro x
    let d : (Fin n → Bool) → ℂ := fun y ↦ if y = x then 1 else 0
    obtain ⟨h1, h2⟩ := inner_diagonal_eq_of_pauliZProd ha hb hab hoff hdiag d
    have heval : ∀ u v : QuantumInformation.QubitSpace n,
        ⟪u, (Matrix.diagonal d).toEuclideanLin v⟫_ℂ = star (u.ofLp x) * v.ofLp x := by
      intro u v
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [dotProduct, Pi.star_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, d]
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hyx; simp [hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [heval a b] at h1
    rw [heval a a, heval b b] at h2
    have hnormSq : ∀ z : ℂ, star z * z = (‖z‖ ^ 2 : ℂ) := fun z ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hnormSq, hnormSq] at h2
    exact ⟨h1, by exact_mod_cast h2⟩
  have hsum : ∑ x : Fin n → Bool, ‖a.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq a, ha, one_pow]
  have hex : ∃ x : Fin n → Bool, ‖a.ofLp x‖ ^ 2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ x : Fin n → Bool, ‖a.ofLp x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hnone x
    linarith
  obtain ⟨x, hx⟩ := hex
  obtain ⟨h1, h2⟩ := hbasis x
  have ha_ne : a.ofLp x ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hb_ne : b.ofLp x ≠ 0 := fun h0 ↦ hx (by rw [h2, h0, norm_zero, zero_pow two_ne_zero])
  exact mul_ne_zero (star_ne_zero.mpr ha_ne) hb_ne h1

end FourierDiagonal

section DerivativeAndMVT

variable {n : ℕ}

private theorem exp_neg_real_smul_eq_rpow {H : QubitMat n} (hH : H.IsHermitian) (s : ℝ) :
    (NormedSpace.exp (-H)) ^ s = NormedSpace.exp (-(s : ℂ) • H) := by
  have hP : (NormedSpace.exp (-H)).PosDef := (Matrix.IsHermitian.neg hH).posDef_exp
  rw [Matrix.PosDef.rpow_eq_exp_smul_cfc_log hP s, (Matrix.IsHermitian.neg hH).cfc_log_exp]
  congr 1
  ext a b
  simp [Complex.real_smul]

/-- Operator norm bound `‖exactTwoPoint sys h β A C s‖ ≤ ‖A‖ * ‖C‖` for `0 ≤ β` and `s ∈ [0, β]`.
-/
theorem norm_exactTwoPoint_le (sys : TwoQubitSystem n) {h β : ℝ} (hβ : 0 ≤ β)
    (A C : QubitMat n) {s : ℝ} (hs : s ∈ Set.Icc 0 β) :
    ‖exactTwoPoint sys h β A C s‖ ≤ ‖A‖ * ‖C‖ := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    have hz : partitionFn sys h 0 = (Fintype.card (Fin n → Bool) : ℂ) := by
      rw [partitionFn_def]; simp
    have hZ_norm : ‖partitionFn sys h 0‖ = (Fintype.card (Fin n → Bool) : ℝ) := by
      rw [hz, Complex.norm_natCast]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [exactTwoPoint_eq_inv_trace]
    simp only [Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
      sub_zero, ← div_eq_inv_mul]
    rw [norm_div, hZ_norm, div_le_iff₀ hcard_pos, mul_comm (‖A‖ * ‖C‖)]
    exact (Matrix.norm_trace_le_card_mul_l2_opNorm (A * C)).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le A C) hcard_pos.le)
  · let H := fieldHamiltonian sys h
    let B := NormedSpace.exp (-H)
    have hH : H.IsHermitian := isHermitian_fieldHamiltonian sys h
    have hB : B.PosSemidef := (Matrix.IsHermitian.neg hH).posDef_exp.posSemidef
    have hBs_pow : B ^ s = NormedSpace.exp (-(s : ℂ) • H) := exp_neg_real_smul_eq_rpow hH s
    have hBbs_pow : B ^ (β - s) = NormedSpace.exp (-((β - s : ℝ) : ℂ) • H) :=
      exp_neg_real_smul_eq_rpow hH (β - s)
    have hBβ : B ^ β = NormedSpace.exp (-(β : ℂ) • H) := exp_neg_real_smul_eq_rpow hH β
    have htwo : exactTwoPoint sys h β A C s =
        (partitionFn sys h β)⁻¹ * (A * B ^ s * C * B ^ (β - s)).trace := by
      rw [exactTwoPoint_eq_inv_trace, hBs_pow, hBbs_pow]
    let As : Fin 3 → QubitMat n := ![A, C, 1]
    let Bs : Fin 2 → QubitMat n := ![B, B]
    let b : Fin 2 → ℝ := ![s, β - s]
    have hBs : ∀ j, (Bs j).PosSemidef := fun j ↦ by fin_cases j <;> exact hB
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ by
      fin_cases j
      · exact hs.1
      · exact sub_nonneg.mpr hs.2
    have hsum : ∑ j, b j = β := by simp [b]
    have hsum_pos : 0 < ∑ j, b j := by rw [hsum]; exact hβ_pos
    have hholder := norm_trace_interleaved_rpow_le As Bs hBs b hb_nonneg hsum_pos
    dsimp only at hholder
    rw [hsum] at hholder
    have hLHS : (As 0 * ((List.finRange 2).map fun j ↦ Bs j ^ b j * As j.succ).prod) =
        A * B ^ s * C * B ^ (β - s) := by
      simp [As, Bs, b, List.finRange_succ, Matrix.mul_assoc]
    have hA_prod : ∏ i : Fin 3, ‖As i‖ ≤ ‖A‖ * ‖C‖ := by
      rw [Fin.prod_univ_three]
      simp only [As, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        Matrix.l2_opNorm_one_le
    have hsch_pow : (Matrix.schattenNorm β B) ^ β = (partitionFn sys h β).re := by
      have hBβ_psd : (B ^ β).PosSemidef := Matrix.posSemidef_rpow B β
      have hre_nonneg : 0 ≤ RCLike.re ((B ^ β).trace) :=
        (RCLike.le_iff_re_im.mp hBβ_psd.trace_nonneg).1
      rw [Matrix.schattenNorm_eq_re_trace_rpow β B, Matrix.abs_of_posSemidef hB,
        ← Real.rpow_mul hre_nonneg, one_div_mul_cancel hβ_pos.ne', Real.rpow_one,
        hBβ, partitionFn_def]
      rfl
    have hsch_pos : 0 < Matrix.schattenNorm β B := by
      by_contra hle
      have hzero : Matrix.schattenNorm β B = 0 :=
        le_antisymm (not_lt.mp hle) (Matrix.schattenNorm_nonneg β B)
      rw [hzero, Real.zero_rpow hβ_pos.ne'] at hsch_pow
      exact (re_partitionFn_pos sys h β).ne hsch_pow
    have hB_schatten : ∏ j : Fin 2, (Matrix.schattenNorm β (Bs j)) ^ (b j) =
        (partitionFn sys h β).re := by
      rw [Fin.prod_univ_two]
      simp only [Bs, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Real.rpow_add hsch_pos, add_sub_cancel, hsch_pow]
    rw [hLHS, hB_schatten] at hholder
    have htrace_le : ‖(A * B ^ s * C * B ^ (β - s)).trace‖ ≤
        (‖A‖ * ‖C‖) * (partitionFn sys h β).re :=
      hholder.trans (mul_le_mul_of_nonneg_right hA_prod (re_partitionFn_pos sys h β).le)
    have hZ_pos : 0 < ‖partitionFn sys h β‖ :=
      norm_pos_iff.mpr (partitionFn_ne_zero sys h β)
    rw [htwo, norm_mul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ hZ_pos]
    exact htrace_le.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Derivative of `exactCorr sys h β S` in imaginary time `s`. -/
theorem hasDerivAt_exactCorr (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n))
    (s : ℝ) :
    HasDerivAt (exactCorr sys h β S)
      (exactTwoPoint sys h β (pauliZProd S)
        (pauliZProd S * fieldHamiltonian sys h - fieldHamiltonian sys h * pauliZProd S) s) s := by
  let : NormedAlgebra ℝ (QubitMat n) := Matrix.l2OpNormedAlgebraReal
  let H := fieldHamiltonian sys h
  let Z := pauliZProd S
  let ρ := thermalState sys h β
  have hEminus : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • H))
      (NormedSpace.exp (-(s : ℂ) • H) * (-H)) s := by
    have hsmul : (fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • H)) =
        fun u : ℝ ↦ NormedSpace.exp (u • (-H)) := by
      funext u
      congr 1
      rw [neg_smul, ← smul_neg]
      rfl
    rw [hsmul]
    simpa [smul_neg, neg_smul] using hasDerivAt_exp_smul_const (-H) s
  have hEplus : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • H))
      (H * NormedSpace.exp ((s : ℂ) • H)) s := by
    have hsmul : (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • H)) =
        fun u : ℝ ↦ NormedSpace.exp (u • H) := rfl
    rw [hsmul]
    exact hasDerivAt_exp_smul_const' H s
  have hmid : HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • H) * Z * NormedSpace.exp ((u : ℂ) • H))
      (NormedSpace.exp (-(s : ℂ) • H) * (Z * H - H * Z) * NormedSpace.exp ((s : ℂ) • H)) s := by
    have h1 := (hEminus.mul_const Z).mul hEplus
    convert h1 using 1
    simp only [mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc]
    abel
  have hprod : HasDerivAt
      (fun u : ℝ ↦
        ρ * Z * NormedSpace.exp (-(u : ℂ) • H) * Z * NormedSpace.exp ((u : ℂ) • H))
      (ρ * Z * NormedSpace.exp (-(s : ℂ) • H) * (Z * H - H * Z) *
        NormedSpace.exp ((s : ℂ) • H)) s := by
    have hfn : (fun u : ℝ ↦
        ρ * Z * NormedSpace.exp (-(u : ℂ) • H) * Z * NormedSpace.exp ((u : ℂ) • H)) =
        fun u : ℝ ↦
          (ρ * Z) * (NormedSpace.exp (-(u : ℂ) • H) * Z * NormedSpace.exp ((u : ℂ) • H)) := by
      funext u; simp only [mul_assoc]
    rw [hfn]
    simpa only [mul_assoc] using hmid.const_mul (ρ * Z)
  let trCLM : QubitMat n →L[ℝ] ℂ :=
    { toLinearMap := (Matrix.traceLinearMap (Fin n → Bool) ℂ ℂ).restrictScalars ℝ
      cont := AddMonoidHomClass.continuous_of_bound _ (Fintype.card (Fin n → Bool) : ℝ)
        fun M ↦ Matrix.norm_trace_le_card_mul_l2_opNorm M }
  have htr : HasDerivAt (exactTwoPoint sys h β Z Z)
      (exactTwoPoint sys h β Z (Z * H - H * Z) s) s := by
    have hcomp := trCLM.hasFDerivAt.comp_hasDerivAt s hprod
    have hfn_eq : (trCLM ∘ fun u : ℝ ↦
        ρ * Z * NormedSpace.exp (-(u : ℂ) • H) * Z * NormedSpace.exp ((u : ℂ) • H)) =
        exactTwoPoint sys h β Z Z := by
      funext u
      exact (exactTwoPoint_def sys h β Z Z u).symm
    have hval_eq : trCLM (ρ * Z * NormedSpace.exp (-(s : ℂ) • H) * (Z * H - H * Z) *
        NormedSpace.exp ((s : ℂ) • H)) = exactTwoPoint sys h β Z (Z * H - H * Z) s :=
      (exactTwoPoint_def sys h β Z (Z * H - H * Z) s).symm
    rwa [hfn_eq, hval_eq] at hcomp
  have hcorr_eq : exactCorr sys h β S =
      fun u ↦ exactTwoPoint sys h β Z Z u - (exactExpectation sys h β Z) ^ 2 :=
    funext fun u ↦ exactCorr_def sys h β S u
  rw [hcorr_eq]
  exact htr.sub_const ((exactExpectation sys h β Z) ^ 2)

/-- Norm bound `‖(exactCorr sys h β S)'(s)‖ ≤ 2 * gammaBound sys h` for `s ∈ [0, β]` in a
Lee-Yang system with `0 ≤ h` and `0 ≤ β`. -/
theorem norm_deriv_exactCorr_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) (S : Finset (Fin n)) {s : ℝ} (hs : s ∈ Set.Icc 0 β) :
    ‖exactTwoPoint sys h β (pauliZProd S)
      (pauliZProd S * fieldHamiltonian sys h - fieldHamiltonian sys h * pauliZProd S) s‖ ≤
      2 * gammaBound sys h := by
  let H := fieldHamiltonian sys h
  have hcomm : ‖pauliZProd S * H - H * pauliZProd S‖ ≤ 2 * gammaBound sys h := by
    calc
      ‖pauliZProd S * H - H * pauliZProd S‖
          ≤ ‖pauliZProd S * H‖ + ‖H * pauliZProd S‖ := norm_sub_le _ _
      _ ≤ ‖pauliZProd S‖ * ‖H‖ + ‖H‖ * ‖pauliZProd S‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖H‖ := by rw [norm_pauliZProd, one_mul, mul_one]; ring
      _ ≤ 2 * gammaBound sys h :=
            mul_le_mul_of_nonneg_left (norm_fieldHamiltonian_le hsys hh) zero_le_two
  calc
    ‖exactTwoPoint sys h β (pauliZProd S) (pauliZProd S * H - H * pauliZProd S) s‖
        ≤ ‖pauliZProd S‖ * ‖pauliZProd S * H - H * pauliZProd S‖ :=
          norm_exactTwoPoint_le sys hβ (pauliZProd S) _ hs
    _ ≤ 1 * (2 * gammaBound sys h) := by
          exact mul_le_mul (norm_pauliZProd S).le hcomm (norm_nonneg _) zero_le_one
    _ = 2 * gammaBound sys h := one_mul _

/-- Mean-value Lipschitz bound `‖f_S(t) - f_S(t')‖ ≤ 2 * gammaBound sys h * |t - t'|` for
`t, t' ∈ [0, β]`. -/
theorem norm_exactCorr_sub_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) (S : Finset (Fin n))
    {t t' : ℝ} (ht : t ∈ Set.Icc 0 β) (ht' : t' ∈ Set.Icc 0 β) :
    ‖exactCorr sys h β S t - exactCorr sys h β S t'‖ ≤ 2 * gammaBound sys h * |t - t'| := by
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) β,
      HasDerivWithinAt (exactCorr sys h β S)
        (exactTwoPoint sys h β (pauliZProd S)
          (pauliZProd S * fieldHamiltonian sys h - fieldHamiltonian sys h * pauliZProd S) s)
        (Set.Icc (0 : ℝ) β) s :=
    fun s _ ↦ (hasDerivAt_exactCorr sys h β S s).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) β,
      ‖exactTwoPoint sys h β (pauliZProd S)
        (pauliZProd S * fieldHamiltonian sys h - fieldHamiltonian sys h * pauliZProd S) s‖ ≤
        2 * gammaBound sys h :=
    fun s hs ↦ norm_deriv_exactCorr_le hsys hh hβ S hs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc (0 : ℝ) β) ht' ht
  simpa only [Real.norm_eq_abs] using hmvt

end DerivativeAndMVT

end Papers.arxiv_2607_10765
