module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.SchmidtParametrization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Schmidt-Parametrized Privacy Energy and Riemannian Gradients on $\mathrm{U}(N)$

Formalization of Section 3.2 (`main.tex:386-411`) and Appendix D Step 1
(`\label{eq:comm-UA-tilde}`, `main.tex:918-960`) of `arXiv:2601.19126v2`:

1. **Schmidt-parametrized objective $\mathbf{F}(\lambda, U_A, U_B)$**:
   `rotatedObs`, `sqrtDiag`, `schmidtEnergyObj`,
   `privacyEnergy_inducedObsAB_schmidtVec_eq_schmidtEnergyObj`, and `schmidtEnergyObj_diagonal_eye`.
2. **Euclidean and Riemannian gradients on $\mathrm{U}(N)$**:
   `skewMatrix`, `euclidGradUA`, `euclidGradUB`, `euclidGradLambda`,
   `hasDerivAt_schmidtEnergyObj_UA`, `hasDerivAt_schmidtEnergyObj_UB`,
   `riemannianGradUnitary` ($\mathrm{grad}_U f = U\,\mathrm{skew}(U^\dagger \nabla f(U))$),
   `riemannianGradUnitary_skewHermitian`, and `riemannianGradUnitary_orth_proj`.
3. **Unitary stationarity commutator equivalence**:
   `riemannianGradUA_eq_zero_iff_comm` and `riemannianGradUB_eq_zero_iff_comm`, proving that
   $\mathrm{grad}_{U_A}\mathbf{F} = 0$ if and only if
   $[\Lambda^{1/2}\widetilde{\mathcal{K}}_B\Lambda^{1/2}, \widetilde{\mathcal{K}}_A] = 0$.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 3.2 (`main.tex:386-411`; `skew` & Riemannian gradient `main.tex:409-411`):
  `rotatedObs`, `sqrtDiag`, `schmidtEnergyObj`, `skewMatrix`, `riemannianGradUnitary`,
  `riemannianGradUnitary_skewHermitian`, `riemannianGradUnitary_orth_proj`.
- Appendix D, Step 1 (`\label{eq:comm-UA-tilde}`, `main.tex:918-960`; Euclidean gradients
  `main.tex:921-925`) & Step 2 (`main.tex:1041-1043`): `euclidGradUA`, `euclidGradUB`,
  `euclidGradLambda`, `hasDerivAt_schmidtEnergyObj_UA`, `hasDerivAt_schmidtEnergyObj_UB`,
  `riemannianGradUA_eq_zero_iff_comm`, `riemannianGradUB_eq_zero_iff_comm`,
  `schmidtEnergyObj_diagonal_eye`.

## Formalization Notes

Because `schmidtVec lam UA UB` conjugates both `UA` and `UB`,
`privacyEnergy_inducedObsAB_schmidtVec_eq_schmidtEnergyObj` identifies the privacy energy
$\langle\psi|\mathcal{K}_\phi|\psi\rangle$ with `schmidtEnergyObj KA KBᵀ lam UA.1 (UB.1.map star)`
(`Tr(Λ^{1/2} (U_A K_A U_A†) Λ^{1/2} (U_B K_B U_B†)ᵀ)`), which preserves positivity and sorted
eigenvalues via `posSemidef_transpose` and `sortedEigvals_transpose`. See
`Papers/arxiv_2601_19126/README.md`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_19126

/-! ### Schmidt Parametrization Objective and Diagonal Reduction -/

section ObjectiveAndGradients

/-- Unitary conjugation `K̃ = U K U†` of an observable `K` by `U` (`main.tex:386-390`). -/
@[expose] def rotatedObs {N : ℕ} (U K : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  U * K * Uᴴ

theorem rotatedObs_def {N : ℕ} (U K : Matrix (Fin N) (Fin N) ℂ) :
    rotatedObs U K = U * K * Uᴴ := rfl

/-- Diagonal matrix `Λ^{1/2} = diag(√λ₁, ..., √λ_N)` of Schmidt amplitudes (`main.tex:395`). -/
@[expose] def sqrtDiag {N : ℕ} (lam : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ (Real.sqrt (lam j) : ℂ)

theorem sqrtDiag_def {N : ℕ} (lam : Fin N → ℝ) :
    sqrtDiag lam = Matrix.diagonal fun j ↦ (Real.sqrt (lam j) : ℂ) := rfl

/-- Hermitian symmetry of `Λ^{1/2} (U K U†) Λ^{1/2}` when `K` is Hermitian. -/
theorem sqrtDiag_rotatedObs_isHermitian {N : ℕ} (lam : Fin N → ℝ)
    {U K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    (sqrtDiag lam * rotatedObs U K * sqrtDiag lam).IsHermitian := by
  have hD : (sqrtDiag lam).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun j ↦ by simp)
  have hR : (rotatedObs U K).IsHermitian := by
    rw [Matrix.IsHermitian, rotatedObs, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hD.eq, hR.eq, Matrix.mul_assoc]

/-- Schmidt-parametrized privacy energy objective
`F(λ, U_A, U_B) = Re Tr(Λ^{1/2} (U_A K_A U_A†) Λ^{1/2} (U_B K_B U_B†))` (`main.tex:400-404`). -/
@[expose] def schmidtEnergyObj {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam * rotatedObs UB KB)).re

theorem schmidtEnergyObj_def {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) :
    schmidtEnergyObj KA KB lam UA UB =
      (Matrix.trace (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam * rotatedObs UB KB)).re := rfl

theorem privacyEnergy_inducedObsAB_schmidtVec_eq_schmidtEnergyObj {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (φA φB : Fin N → ℂ) {lam : Fin N → ℝ}
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ) :
    privacyEnergy (inducedObsAB ℰA ℰB φA φB) (schmidtVec lam UA UB) =
      schmidtEnergyObj
        (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA))
        (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB))ᵀ
        lam UA.1 (UB.1.map star) := by
  rw [privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB]
  simp only [schmidtEnergyObj, rotatedObs]
  congr 3
  ext k j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, star_star]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring

/-- On diagonal observables `K_A = diag(α)`, `K_B = diag(β)` and identity unitaries `U_A = U_B = I`,
the Schmidt objective reduces to `∑ j, α_j β_j λ_j` (`main.tex:1041-1043`). -/
theorem schmidtEnergyObj_diagonal_eye {N : ℕ} (α β lam : Fin N → ℝ) (hlam0 : ∀ j, 0 ≤ lam j) :
    schmidtEnergyObj
      (Matrix.diagonal fun j ↦ (α j : ℂ))
      (Matrix.diagonal fun j ↦ (β j : ℂ))
      lam 1 1 =
      ∑ j : Fin N, (α j * β j) * lam j := by
  simp only [schmidtEnergyObj, rotatedObs, sqrtDiag, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul :
      ((Real.sqrt (lam j) : ℂ) * (α j : ℂ) * (Real.sqrt (lam j) : ℂ) * (β j : ℂ)) =
        (((α j * β j) * lam j : ℝ) : ℂ) := by
    have hsq : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hlam0 j)
    calc (Real.sqrt (lam j) : ℂ) * (α j : ℂ) * (Real.sqrt (lam j) : ℂ) * (β j : ℂ)
        = ((α j : ℂ) * (β j : ℂ)) * ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) := by
            ring
      _ = ((α j : ℂ) * (β j : ℂ)) * (lam j : ℂ) := by rw [hsq]
      _ = (((α j * β j) * lam j : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, Complex.ofReal_re]

/-- Skew-Hermitian projection `skew(X) = ½ (X - X†)` (`main.tex:409-411`). -/
@[expose] def skewMatrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℂ)) • (X - Xᴴ)

theorem skewMatrix_def {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    skewMatrix X = ((1 / 2 : ℂ)) • (X - Xᴴ) := rfl

theorem skewMatrix_eq_zero_iff {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    skewMatrix X = 0 ↔ X = Xᴴ := by
  simp only [skewMatrix, smul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    sub_eq_zero]

/-- Euclidean gradient `∇_{U_A} F(λ, U_A, U_B) = 2 Λ^{1/2} K̃_B Λ^{1/2} U_A K_A`
(`main.tex:921`). -/
@[expose] def euclidGradUA {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (2 : ℂ) • (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam * UA * KA)

theorem euclidGradUA_def {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) :
    euclidGradUA KA KB lam UA UB =
      (2 : ℂ) • (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam * UA * KA) := rfl

/-- Euclidean gradient `∇_{U_B} F(λ, U_A, U_B) = 2 Λ^{1/2} K̃_A Λ^{1/2} U_B K_B`
(`main.tex:922`). -/
@[expose] def euclidGradUB {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (2 : ℂ) • (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam * UB * KB)

theorem euclidGradUB_def {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) :
    euclidGradUB KA KB lam UA UB =
      (2 : ℂ) • (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam * UB * KB) := rfl

/-- Coordinate gradient `∂F/∂λ_j` for `λ_j > 0` (`main.tex:923-924`). -/
@[expose] def euclidGradLambda {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) : ℝ :=
  (1 / (2 * Real.sqrt (lam j))) *
    ((rotatedObs UA KA * sqrtDiag lam * rotatedObs UB KB +
      rotatedObs UB KB * sqrtDiag lam * rotatedObs UA KA) j j).re

theorem euclidGradLambda_def {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (UA UB : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    euclidGradLambda KA KB lam UA UB j =
      (1 / (2 * Real.sqrt (lam j))) *
        ((rotatedObs UA KA * sqrtDiag lam * rotatedObs UB KB +
          rotatedObs UB KB * sqrtDiag lam * rotatedObs UA KA) j j).re := rfl

theorem euclidGradLambda_diagonal_eye {N : ℕ} (α β lam : Fin N → ℝ)
    {j : Fin N} (hj : 0 < lam j) :
    euclidGradLambda
      (Matrix.diagonal fun i ↦ (α i : ℂ))
      (Matrix.diagonal fun i ↦ (β i : ℂ))
      lam 1 1 j = α j * β j := by
  simp only [euclidGradLambda, rotatedObs, sqrtDiag, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Complex.add_re]
  have hre :
      ((α j : ℂ) * (Real.sqrt (lam j) : ℂ) * (β j : ℂ)).re =
        Real.sqrt (lam j) * (α j * β j) := by
    have h1 :
        (α j : ℂ) * (Real.sqrt (lam j) : ℂ) * (β j : ℂ) =
          ((Real.sqrt (lam j) * (α j * β j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.ofReal_re]
  have hre2 :
      ((β j : ℂ) * (Real.sqrt (lam j) : ℂ) * (α j : ℂ)).re =
        Real.sqrt (lam j) * (α j * β j) := by
    have h1 :
        (β j : ℂ) * (Real.sqrt (lam j) : ℂ) * (α j : ℂ) =
          ((Real.sqrt (lam j) * (α j * β j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.ofReal_re]
  rw [hre, hre2]
  have hsq_ne : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
  field_simp [hsq_ne]
  ring

/-- Directional derivative of `U_A ↦ F(λ, U_A, U_B)` along `H`:
`d/dt|_{t=0} F(λ, U_A + t H, U_B) = Re Tr(H† ∇_{U_A} F(λ, U_A, U_B))`. -/
theorem hasDerivAt_schmidtEnergyObj_UA {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    (lam : Fin N → ℝ) (UA H UB : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ schmidtEnergyObj KA KB lam (UA + (t : ℂ) • H) UB)
      ((Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB)).re) 0 := by
  set MB : Matrix (Fin N) (Fin N) ℂ := sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam
  have hMB : MB.IsHermitian := sqrtDiag_rotatedObs_isHermitian lam hKB
  set c0 : ℝ := (Matrix.trace (MB * (UA * KA * UAᴴ))).re
  set c1 : ℝ := (Matrix.trace (MB * (H * KA * UAᴴ) + MB * (UA * KA * Hᴴ))).re
  set c2 : ℝ := (Matrix.trace (MB * (H * KA * Hᴴ))).re
  have hpoly : ∀ t : ℝ,
      schmidtEnergyObj KA KB lam (UA + (t : ℂ) • H) UB = c0 + (c1 * t + c2 * (t * t)) := by
    intro t
    have hcyc :
        Matrix.trace (sqrtDiag lam * rotatedObs (UA + (t : ℂ) • H) KA *
          sqrtDiag lam * rotatedObs UB KB) =
        Matrix.trace (MB * (rotatedObs (UA + (t : ℂ) • H) KA)) := by
      calc Matrix.trace (sqrtDiag lam * rotatedObs (UA + (t : ℂ) • H) KA *
            sqrtDiag lam * rotatedObs UB KB)
          = Matrix.trace (sqrtDiag lam * (rotatedObs (UA + (t : ℂ) • H) KA *
              sqrtDiag lam * rotatedObs UB KB)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((rotatedObs (UA + (t : ℂ) • H) KA *
              sqrtDiag lam * rotatedObs UB KB) * sqrtDiag lam) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (rotatedObs (UA + (t : ℂ) • H) KA * MB) := by
              simp only [MB, Matrix.mul_assoc]
        _ = Matrix.trace (MB * rotatedObs (UA + (t : ℂ) • H) KA) :=
              Matrix.trace_mul_comm _ _
    have hexp :
        MB * rotatedObs (UA + (t : ℂ) • H) KA =
          MB * (UA * KA * UAᴴ) +
            (t : ℂ) • (MB * (H * KA * UAᴴ) + MB * (UA * KA * Hᴴ)) +
            ((t : ℂ) * (t : ℂ)) • (MB * (H * KA * Hᴴ)) := by
      simp only [rotatedObs, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      abel
    rw [schmidtEnergyObj, hcyc, hexp, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.add_re]
    have hre1 : ((t : ℂ) • Matrix.trace (MB * (H * KA * UAᴴ) + MB * (UA * KA * Hᴴ))).re =
        c1 * t := by
      simp only [c1, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    have hre2 : (((t : ℂ) * (t : ℂ)) • Matrix.trace (MB * (H * KA * Hᴴ))).re =
        c2 * (t * t) := by
      have htt : (t : ℂ) * (t : ℂ) = ((t * t : ℝ) : ℂ) := by push_cast; ring
      rw [htt]
      simp only [c2, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [hre1, hre2]
    dsimp only [c0]
    ring
  have hd_lin : HasDerivAt (fun t : ℝ ↦ c1 * t) c1 0 := by
    convert (hasDerivAt_id (0 : ℝ)).const_mul c1 using 1 <;> simp
  have hd_quad : HasDerivAt (fun t : ℝ ↦ c2 * (t * t)) 0 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul c2 using 1 <;> simp
  have hd_all : HasDerivAt (fun t : ℝ ↦ c0 + (c1 * t + c2 * (t * t))) c1 0 := by
    convert (hasDerivAt_const (0 : ℝ) c0).add (hd_lin.add hd_quad) using 1; simp
  have hc1_eq : c1 = (Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB)).re := by
    have hconj_term :
        Matrix.trace (MB * (H * KA * UAᴴ)) = star (Matrix.trace (MB * (UA * KA * Hᴴ))) := by
      have hct : (MB * (UA * KA * Hᴴ))ᴴ = H * KA * UAᴴ * MB := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hMB.eq, hKA.eq, Matrix.mul_assoc]
      calc Matrix.trace (MB * (H * KA * UAᴴ))
          = Matrix.trace (H * KA * UAᴴ * MB) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((MB * (UA * KA * Hᴴ))ᴴ) := by rw [hct]
        _ = star (Matrix.trace (MB * (UA * KA * Hᴴ))) := Matrix.trace_conjTranspose _
    have hsum_re :
        (Matrix.trace (MB * (H * KA * UAᴴ) + MB * (UA * KA * Hᴴ))).re =
          2 * (Matrix.trace (MB * (UA * KA * Hᴴ))).re := by
      rw [Matrix.trace_add, hconj_term, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have hgrad_cyc :
        Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB) =
          (2 : ℂ) * Matrix.trace (MB * (UA * KA * Hᴴ)) := by
      calc Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB)
          = Matrix.trace ((2 : ℂ) • (Hᴴ * (MB * (UA * KA)))) := by
              simp only [euclidGradUA, MB, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (2 : ℂ) * Matrix.trace (Hᴴ * (MB * (UA * KA))) := Matrix.trace_smul _ _
        _ = (2 : ℂ) * Matrix.trace (MB * (UA * KA) * Hᴴ) := by
              rw [Matrix.trace_mul_comm]
        _ = (2 : ℂ) * Matrix.trace (MB * (UA * KA * Hᴴ)) := by
              simp only [Matrix.mul_assoc]
    simp only [c1, hsum_re, hgrad_cyc, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
  rw [← hc1_eq]
  exact hd_all.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly)

/-- Directional derivative of `U_B ↦ F(λ, U_A, U_B)` along `H`:
`d/dt|_{t=0} F(λ, U_A, U_B + t H) = Re Tr(H† ∇_{U_B} F(λ, U_A, U_B))`. -/
theorem hasDerivAt_schmidtEnergyObj_UB {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    (lam : Fin N → ℝ) (UA UB H : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ schmidtEnergyObj KA KB lam UA (UB + (t : ℂ) • H))
      ((Matrix.trace (Hᴴ * euclidGradUB KA KB lam UA UB)).re) 0 := by
  have hswap : ∀ U1 U2 : Matrix (Fin N) (Fin N) ℂ,
      schmidtEnergyObj KA KB lam U1 U2 = schmidtEnergyObj KB KA lam U2 U1 := by
    intro U1 U2
    simp only [schmidtEnergyObj]
    congr 1
    calc Matrix.trace (sqrtDiag lam * rotatedObs U1 KA * sqrtDiag lam * rotatedObs U2 KB)
        = Matrix.trace ((sqrtDiag lam * rotatedObs U1 KA) * (sqrtDiag lam * rotatedObs U2 KB)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((sqrtDiag lam * rotatedObs U2 KB) * (sqrtDiag lam * rotatedObs U1 KA)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (sqrtDiag lam * rotatedObs U2 KB * sqrtDiag lam * rotatedObs U1 KA) := by
            simp only [Matrix.mul_assoc]
  have heq_fn :
      (fun t : ℝ ↦ schmidtEnergyObj KA KB lam UA (UB + (t : ℂ) • H)) =
        (fun t : ℝ ↦ schmidtEnergyObj KB KA lam (UB + (t : ℂ) • H) UA) :=
    funext fun t ↦ hswap UA (UB + (t : ℂ) • H)
  rw [heq_fn]
  exact hasDerivAt_schmidtEnergyObj_UA hKB hKA lam UB H UA

/-- Riemannian gradient on the unitary group `U(N)` at `U`:
`grad_U f = U skew(U† ∇f(U))` (`main.tex:409-411`). -/
@[expose]
def riemannianGradUnitary {N : ℕ} (U G : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  U * skewMatrix (Uᴴ * G)

theorem riemannianGradUnitary_def {N : ℕ} (U G : Matrix (Fin N) (Fin N) ℂ) :
    riemannianGradUnitary U G = U * skewMatrix (Uᴴ * G) := rfl

/-- For any unitary matrix `U`, `U† grad_U f` is skew-Hermitian. -/
theorem riemannianGradUnitary_skewHermitian {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ) :
    (U.1ᴴ * riemannianGradUnitary U.1 G)ᴴ = -(U.1ᴴ * riemannianGradUnitary U.1 G) := by
  have hu : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
  have hmul : U.1ᴴ * riemannianGradUnitary U.1 G = skewMatrix (U.1ᴴ * G) := by
    rw [riemannianGradUnitary_def, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [hmul, skewMatrix_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_one,
    Complex.conj_ofNat, smul_sub, ← neg_sub, ← smul_sub]

/-- **Unitary Riemannian tangent projection (`main.tex:409-411`)**: `grad_U f` is the
orthogonal projection of `G = ∇f(U)` onto the tangent space `T_U U(N) = { U Ω : Ω† = -Ω }`
under the Hilbert-Schmidt inner product `⟨A, B⟩ = Re Tr(A† B)`. -/
theorem riemannianGradUnitary_orth_proj {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (G Ω : Matrix (Fin N) (Fin N) ℂ)
    (hΩ : Ωᴴ = -Ω) :
    (Matrix.trace ((U.1 * Ω)ᴴ * riemannianGradUnitary U.1 G)).re =
      (Matrix.trace ((U.1 * Ω)ᴴ * G)).re := by
  have hu : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
  set M : Matrix (Fin N) (Fin N) ℂ := U.1ᴴ * G
  set S : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (M + Mᴴ)
  have hM : M = skewMatrix M + S := by
    ext i j
    simp [skewMatrix_def, S]
    ring
  have hS : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofNat,
      map_div₀, map_one, add_comm]
  have hS_orth : (Matrix.trace (Ωᴴ * S)).re = 0 := by
    have hconj : Matrix.trace (Ωᴴ * S) = -star (Matrix.trace (Ωᴴ * S)) := by
      calc Matrix.trace (Ωᴴ * S)
          = Matrix.trace (S * Ωᴴ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Ω * Sᴴ)ᴴ) := by simp [Matrix.conjTranspose_mul]
        _ = star (Matrix.trace (Ω * Sᴴ)) := Matrix.trace_conjTranspose _
        _ = star (Matrix.trace ((-Ωᴴ) * S)) := by
              have hΩ' : Ω = -Ωᴴ := by rw [hΩ, neg_neg]
              rw [hS, ← hΩ']
        _ = -star (Matrix.trace (Ωᴴ * S)) := by simp [Matrix.trace_neg]
    have hre_eq := congr_arg Complex.re hconj
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre_eq
    linarith
  have hL : (U.1 * Ω)ᴴ * riemannianGradUnitary U.1 G = Ωᴴ * skewMatrix M := by
    rw [riemannianGradUnitary_def, Matrix.conjTranspose_mul, Matrix.mul_assoc Ωᴴ U.1ᴴ,
      ← Matrix.mul_assoc U.1ᴴ U.1, hu, Matrix.one_mul]
  have hR : (U.1 * Ω)ᴴ * G = Ωᴴ * skewMatrix M + Ωᴴ * S := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Ωᴴ U.1ᴴ]
    change Ωᴴ * M = Ωᴴ * skewMatrix M + Ωᴴ * S
    conv_lhs => rw [hM]
    rw [Matrix.mul_add]
  rw [hL, hR, Matrix.trace_add, Complex.add_re, hS_orth, add_zero]

/-- **Equation**: for unitary `U_A` and Hermitian `K_A, K_B`,
`grad_{U_A} F(λ, U_A, U_B) = 0` if and only if
`Λ^{1/2} K̃_B Λ^{1/2}` commutes with `K̃_A = U_A K_A U_A†`. -/
theorem riemannianGradUA_eq_zero_iff_comm {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    (lam : Fin N → ℝ) (UA : Matrix.unitaryGroup (Fin N) ℂ) (UB : Matrix (Fin N) (Fin N) ℂ) :
    riemannianGradUnitary UA.1 (euclidGradUA KA KB lam UA.1 UB) = 0 ↔
      (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam) * rotatedObs UA.1 KA =
        rotatedObs UA.1 KA * (sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam) := by
  have hu1 : UA.1 * UA.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using UA.2.2
  have hu2 : UA.1ᴴ * UA.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using UA.2.1
  set MB : Matrix (Fin N) (Fin N) ℂ := sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam
  have hMB : MB.IsHermitian := sqrtDiag_rotatedObs_isHermitian lam hKB
  have hstep1 :
      riemannianGradUnitary UA.1 (euclidGradUA KA KB lam UA.1 UB) = 0 ↔
        skewMatrix (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB) = 0 := by
    constructor
    · intro h
      have h1 := congr_arg (fun Z ↦ UA.1ᴴ * Z) h
      simpa only [riemannianGradUnitary, ← Matrix.mul_assoc, hu2, Matrix.one_mul,
        Matrix.mul_zero] using h1
    · intro h
      simp only [riemannianGradUnitary, h, Matrix.mul_zero]
  rw [hstep1, skewMatrix_eq_zero_iff]
  have hct :
      (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB)ᴴ =
        (2 : ℂ) • (KA * UA.1ᴴ * MB * UA.1) := by
    have h1 : UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB =
        (2 : ℂ) • (UA.1ᴴ * MB * UA.1 * KA) := by
      simp only [euclidGradUA, MB, Matrix.mul_smul, Matrix.mul_assoc]
    rw [h1, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofNat]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hKA.eq, hMB.eq, Matrix.mul_assoc]
  rw [hct]
  have htwo_iff :
      (2 : ℂ) • (UA.1ᴴ * MB * UA.1 * KA) = (2 : ℂ) • (KA * UA.1ᴴ * MB * UA.1) ↔
        UA.1ᴴ * MB * UA.1 * KA = KA * UA.1ᴴ * MB * UA.1 := by
    constructor
    · intro h
      have h1 := congr_arg (fun Z : Matrix (Fin N) (Fin N) ℂ ↦ ((2 : ℂ)⁻¹) • Z) h
      simpa [smul_smul] using h1
    · intro h; rw [h]
  have hlin : UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB = (2 : ℂ) • (UA.1ᴴ * MB * UA.1 * KA) := by
    simp only [euclidGradUA, MB, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hlin, htwo_iff]
  constructor
  · intro h
    calc MB * rotatedObs UA.1 KA
        = (UA.1 * UA.1ᴴ) * MB * (UA.1 * KA * UA.1ᴴ) := by rw [hu1, Matrix.one_mul]; rfl
      _ = UA.1 * (UA.1ᴴ * MB * UA.1 * KA) * UA.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = UA.1 * (KA * UA.1ᴴ * MB * UA.1) * UA.1ᴴ := by rw [h]
      _ = (UA.1 * KA * UA.1ᴴ) * MB * (UA.1 * UA.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = rotatedObs UA.1 KA * MB := by rw [hu1, Matrix.mul_one]; rfl
  · intro h
    have hrot : MB * (UA.1 * KA * UA.1ᴴ) = (UA.1 * KA * UA.1ᴴ) * MB := h
    calc UA.1ᴴ * MB * UA.1 * KA
        = UA.1ᴴ * (MB * (UA.1 * KA * UA.1ᴴ)) * UA.1 := by
            simp only [Matrix.mul_assoc, hu2, Matrix.mul_one]
      _ = UA.1ᴴ * ((UA.1 * KA * UA.1ᴴ) * MB) * UA.1 := by rw [hrot]
      _ = (UA.1ᴴ * UA.1) * KA * UA.1ᴴ * MB * UA.1 := by
            simp only [Matrix.mul_assoc]
      _ = KA * UA.1ᴴ * MB * UA.1 := by rw [hu2, Matrix.one_mul]

/-- Symmetric commutator characterization for `U_B`: `grad_{U_B} F(λ, U_A, U_B) = 0`
if and only if `Λ^{1/2} K̃_A Λ^{1/2}` commutes with `K̃_B = U_B K_B U_B†`. -/
theorem riemannianGradUB_eq_zero_iff_comm {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    (lam : Fin N → ℝ) (UA : Matrix (Fin N) (Fin N) ℂ) (UB : Matrix.unitaryGroup (Fin N) ℂ) :
    riemannianGradUnitary UB.1 (euclidGradUB KA KB lam UA UB.1) = 0 ↔
      (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam) * rotatedObs UB.1 KB =
        rotatedObs UB.1 KB * (sqrtDiag lam * rotatedObs UA KA * sqrtDiag lam) :=
  riemannianGradUA_eq_zero_iff_comm hKB hKA lam UB UA

end ObjectiveAndGradients

end Papers.arxiv_2601_19126
