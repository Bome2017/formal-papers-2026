module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, Satoya Imai, Luca Pezzè, "A
   geometric criterion for optimal measurements in multiparameter quantum metrology",
   arXiv:2601.21801, https://arxiv.org/abs/2601.21801. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21801.Hollowization
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Independence of Hollowization Operators and IC-POVM No-Go Theorem

Formalization of Supplemental Material Section S3 and Observation 1 of
*A geometric criterion for optimal measurements in multiparameter quantum metrology*
(`arXiv:2601.21801`):

* Spectral derivative formulas (`sldSK_eq_of_spectralDerivatives`, Eq. (S19), and
  `braKet_sld_eq_of_spectralDerivatives`).
* **Lemma S1** (`linearIndependent_sld_of_nonsingular_qfim`): non-singular QFIM implies linear
  independence of `{L_i}` over `ℝ`.
* **Lemma S2** (`qfim_diag_pos_of_nonsingular`): non-singular QFIM implies `[F^Q]_{jj} > 0`.
* **Lemma S3** (`exists_sld_mulVec_ne_zero_of_nonsingular`): non-singular QFIM implies
  `∃ a, L_j |ψ_a⟩ ≠ 0` for each parameter `j`.
* **Theorem S1** (`vanishing_m_condition`, `thm:vanishing-M-condition`): vanishing of all
  `M_{j,ab}^{(α)}` implies `L_j = α_j Π_s` (under `L_j^{kk} = 0`), constant log-derivatives
  `∂_j p_a / p_a = α_j`, `p_a = p_b ∨ ⟨∂_j ψ_a | ψ_b⟩ = 0`, and `Π_k |∂_j ψ_a⟩ = 0`.
* **Theorem S2** (`linearIndependent_mAntiHerm_of_linearIndependent_kernel_derivs`): linear
  independence of `{Π_k |∂_i ψ_a⟩}` over `ℂ` implies linear independence of `{M_{i,ab}^{(α)}}`
  over `ℝ`.
* **Theorem S3** (`not_linearIndependent_mAntiHerm_of_sldSK_eq_zero`): `L_i^{sk} = 0` (with
  `r ≥ 1`) implies linear dependence of `{M_{i,ab}^{(α)}}` over `ℝ`.
* **Observation 1** (`no_go_ic_povm`, `obs:IC-POVM`): for `s ≥ 2` and non-singular QFIM, no
  informationally-complete rank-one POVM can saturate the multiparameter QCRB.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_21801

open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace MetrologyModel

variable {d r s : ℕ}

/-! ### Spectral derivative formulas (Eq. (S19)) -/

/-- Explicit SLD kernel-support block formula `L_i^{sk} = 2 ∑ a, |ψ_a⟩⟨∂_i ψ_a| Π_k`
(`arXiv:2601.21801`, Eq. (S19)). -/
theorem sldSK_eq_of_spectralDerivatives {M : MetrologyModel d r s}
    (hD : M.HasSpectralDerivatives) (i : Fin s) :
    M.sldSK i = (2 : ℂ) • ∑ a : Fin r, ketBra (M.eigvec a) (hD.eigvecDeriv i a) * M.kernelProj := by
  have hEq := congrArg (fun X ↦ M.supportProj * X * M.kernelProj) (hD.sld_eq i)
  have hρk : M.densityMatrix * M.kernelProj = 0 := by
    rw [M.densityMatrix_eq_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Matrix.smul_mul]
    have h0 : Cslib.Quantum.pureState (M.eigvec a) * M.kernelProj = 0 := by
      simpa [M.outerProd_eq_ketBra, ketBra_self] using M.outerProd_mul_kernelProj a a
    rw [h0, smul_zero]
  have hsρ : M.supportProj * M.densityMatrix = M.densityMatrix := by
    rw [M.densityMatrix_eq_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_smul]
    have h0 : M.supportProj * Cslib.Quantum.pureState (M.eigvec a) =
        Cslib.Quantum.pureState (M.eigvec a) := by
      simpa [M.outerProd_eq_ketBra, ketBra_self] using M.supportProj_mul_outerProd a a
    rw [h0]
  have hρs : M.densityMatrix * M.supportProj = M.densityMatrix := by
    rw [M.densityMatrix_eq_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_mul]
    have h0 : Cslib.Quantum.pureState (M.eigvec a) * M.supportProj =
        Cslib.Quantum.pureState (M.eigvec a) := by
      simpa [M.outerProd_eq_ketBra, ketBra_self] using M.outerProd_mul_supportProj a a
    rw [h0]
  have hLHS : M.supportProj *
      ((2 : ℂ)⁻¹ • (M.sld i * M.densityMatrix + M.densityMatrix * M.sld i)) * M.kernelProj =
      (2 : ℂ)⁻¹ • (M.densityMatrix * M.sldSK i) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
    have hterm1 : M.supportProj * (M.sld i * M.densityMatrix) * M.kernelProj = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hρk, Matrix.mul_zero, Matrix.mul_zero]
    have hterm2 : M.supportProj * (M.densityMatrix * M.sld i) * M.kernelProj =
        M.densityMatrix * M.sldSK i := by
      rw [← Matrix.mul_assoc M.supportProj, hsρ, M.sldSK_eq_mul, ← Matrix.mul_assoc M.densityMatrix,
        ← Matrix.mul_assoc M.densityMatrix, hρs, Matrix.mul_assoc]
    rw [hterm1, zero_add, hterm2]
  have hRHS : M.supportProj *
      (∑ a : Fin r,
        ((hD.probDeriv i a : ℂ) • Cslib.Quantum.pureState (M.eigvec a) +
          (M.prob a : ℂ) • (ketBra (hD.eigvecDeriv i a) (M.eigvec a) +
            ketBra (M.eigvec a) (hD.eigvecDeriv i a)))) * M.kernelProj =
      ∑ a : Fin r, (M.prob a : ℂ) • (ketBra (M.eigvec a) (hD.eigvecDeriv i a) * M.kernelProj) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : Cslib.Quantum.pureState (M.eigvec a) * M.kernelProj = 0 := by
      simpa [M.outerProd_eq_ketBra, ketBra_self] using M.outerProd_mul_kernelProj a a
    have h2 : ketBra (hD.eigvecDeriv i a) (M.eigvec a) * M.kernelProj = 0 := by
      rw [ketBra_mul, M.kernelProj_isHermitian.eq, M.kernelProj_mulVec_eigvec]
      ext p q; simp [ketBra_apply]
    have h3 : M.supportProj * ketBra (M.eigvec a) (hD.eigvecDeriv i a) =
        ketBra (M.eigvec a) (hD.eigvecDeriv i a) := by
      rw [mul_ketBra, M.supportProj_mulVec_eigvec]
    rw [Matrix.mul_assoc, h1, Matrix.mul_zero, smul_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, mul_add, add_mul, Matrix.mul_assoc, h2, Matrix.mul_zero, zero_add, h3]
  rw [hLHS, hRHS] at hEq
  let rhoPinv : Matrix (Fin d) (Fin d) ℂ :=
    ∑ a : Fin r, ((M.prob a : ℂ)⁻¹) • Cslib.Quantum.pureState (M.eigvec a)
  have hPinvMul : rhoPinv * M.densityMatrix = M.supportProj := by
    rw [M.densityMatrix_eq_sum, Matrix.mul_sum, M.supportProj_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.sum_mul]
    have hterm : ∀ a : Fin r,
        (((M.prob a : ℂ)⁻¹) • Cslib.Quantum.pureState (M.eigvec a)) *
          Cslib.Quantum.pureState (M.eigvec b) =
          if a = b then ((M.prob b : ℂ)⁻¹) • Cslib.Quantum.pureState (M.eigvec b) else 0 := by
      intro a
      rw [Matrix.smul_mul, ← ketBra_self, ← ketBra_self, ketBra_mul_ketBra]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 a]
        simp
      · rw [ite_eq_right hab, M.orthonormal_eigvec.2 hab, zero_smul, smul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]
    have hp : (M.prob b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (M.prob_pos b))
    rw [mul_inv_cancel₀ hp, one_smul]
  have h2 := congrArg (fun X ↦ (2 : ℂ) • (rhoPinv * X)) hEq
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPinvMul, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h2
  have hSKleft : M.supportProj * M.sldSK i = M.sldSK i := by
    rw [M.sldSK_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.supportProj_mul_self]
  rw [hSKleft] at h2
  rw [h2, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.sum_mul]
  have hterm : ∀ a : Fin r,
      (((M.prob a : ℂ)⁻¹) • Cslib.Quantum.pureState (M.eigvec a)) *
        (ketBra (M.eigvec b) (hD.eigvecDeriv i b) * M.kernelProj) =
        if a = b then
          ((M.prob b : ℂ)⁻¹) • (ketBra (M.eigvec b) (hD.eigvecDeriv i b) * M.kernelProj)
        else 0 := by
    intro a
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, ← ketBra_self, ketBra_mul_ketBra]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 a]
      simp
    · rw [ite_eq_right hab, M.orthonormal_eigvec.2 hab, zero_smul, Matrix.zero_mul, smul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]
  have hp : (M.prob b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (M.prob_pos b))
  rw [mul_inv_cancel₀ hp, one_smul]

/-- Matrix element `⟨ψ_a | L_i | ψ_b⟩` from spectral derivatives:
`((p_a + p_b)/2) ⟨ψ_a | L_i | ψ_b⟩ = (∂_i p_a) δ_{ab} + (p_a - p_b) ⟨∂_i ψ_a | ψ_b⟩`. -/
theorem braKet_sld_eq_of_spectralDerivatives {M : MetrologyModel d r s}
    (hD : M.HasSpectralDerivatives) (i : Fin s) (a b : Fin r) :
    (((M.prob a + M.prob b) / 2 : ℝ) : ℂ) * braKet (M.eigvec a) (M.sld i) (M.eigvec b) =
      (if a = b then (hD.probDeriv i a : ℂ) else 0) +
        (((M.prob a - M.prob b : ℝ) : ℂ)) * ⟪hD.eigvecDeriv i a, M.eigvec b⟫_ℂ := by
  have hEq := congrArg (fun X ↦ braKet (M.eigvec a) X (M.eigvec b)) (hD.sld_eq i)
  have hρMul : ∀ c : Fin r,
      M.densityMatrix *ᵥ (M.eigvec c).ofLp = (M.prob c : ℂ) • (M.eigvec c).ofLp := by
    intro c
    rw [M.densityMatrix_eq_sum, Matrix.sum_mulVec]
    have ht : ∀ k : Fin r,
        ((M.prob k : ℂ) • Cslib.Quantum.pureState (M.eigvec k)) *ᵥ (M.eigvec c).ofLp =
          if k = c then (M.prob c : ℂ) • (M.eigvec c).ofLp else 0 := by
      intro k
      rw [Matrix.smul_mulVec, ← ketBra_self, ketBra_mulVec]
      by_cases h : k = c
      · subst h
        rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 k]
        simp
      · rw [ite_eq_right h, M.orthonormal_eigvec.2 h, zero_smul, smul_zero]
    simp_rw [ht]
    simp
  have hLHS : braKet (M.eigvec a)
      ((2 : ℂ)⁻¹ • (M.sld i * M.densityMatrix + M.densityMatrix * M.sld i)) (M.eigvec b) =
      (((M.prob a + M.prob b) / 2 : ℝ) : ℂ) * braKet (M.eigvec a) (M.sld i) (M.eigvec b) := by
    rw [braKet_smul, braKet_add]
    have h1 : braKet (M.eigvec a) (M.sld i * M.densityMatrix) (M.eigvec b) =
        (M.prob b : ℂ) * braKet (M.eigvec a) (M.sld i) (M.eigvec b) := by
      rw [braKet_eq_inner_mulVec, ← Matrix.mulVec_mulVec, hρMul b, Matrix.mulVec_smul]
      have hto : WithLp.toLp 2 ((M.prob b : ℂ) • (M.sld i *ᵥ (M.eigvec b).ofLp)) =
          (M.prob b : ℂ) • WithLp.toLp 2 (M.sld i *ᵥ (M.eigvec b).ofLp) := rfl
      rw [hto, inner_smul_right, braKet_eq_inner_mulVec]
    have h2 : braKet (M.eigvec a) (M.densityMatrix * M.sld i) (M.eigvec b) =
        (M.prob a : ℂ) * braKet (M.eigvec a) (M.sld i) (M.eigvec b) := by
      have hρH : M.densityMatrix.IsHermitian := M.isDensityMatrix.posSemidef.isHermitian
      have h3 : star (braKet (M.eigvec a) (M.densityMatrix * M.sld i) (M.eigvec b)) =
          braKet (M.eigvec b) (M.sld i * M.densityMatrix) (M.eigvec a) := by
        rw [star_braKet, Matrix.conjTranspose_mul, (M.sld_isHermitian i).eq, hρH.eq]
      have h4 : braKet (M.eigvec b) (M.sld i * M.densityMatrix) (M.eigvec a) =
          (M.prob a : ℂ) * braKet (M.eigvec b) (M.sld i) (M.eigvec a) := by
        rw [braKet_eq_inner_mulVec, ← Matrix.mulVec_mulVec, hρMul a, Matrix.mulVec_smul]
        have hto : WithLp.toLp 2 ((M.prob a : ℂ) • (M.sld i *ᵥ (M.eigvec a).ofLp)) =
            (M.prob a : ℂ) • WithLp.toLp 2 (M.sld i *ᵥ (M.eigvec a).ofLp) := rfl
        rw [hto, inner_smul_right, braKet_eq_inner_mulVec]
      have h5 := congrArg star (h3.trans h4)
      rw [star_star, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        star_braKet_of_isHermitian (M.sld_isHermitian i)] at h5
      exact h5
    rw [h1, h2]
    push_cast
    ring
  have hRHS : braKet (M.eigvec a)
      (∑ c : Fin r,
        ((hD.probDeriv i c : ℂ) • Cslib.Quantum.pureState (M.eigvec c) +
          (M.prob c : ℂ) • (ketBra (hD.eigvecDeriv i c) (M.eigvec c) +
            ketBra (M.eigvec c) (hD.eigvecDeriv i c)))) (M.eigvec b) =
      (if a = b then (hD.probDeriv i a : ℂ) else 0) +
        (((M.prob a - M.prob b : ℝ) : ℂ)) * ⟪hD.eigvecDeriv i a, M.eigvec b⟫_ℂ := by
    rw [braKet_sum]
    have horth : ∀ x y : Fin r, ⟪M.eigvec x, M.eigvec y⟫_ℂ = if x = y then 1 else 0 := by
      intro x y
      by_cases h : x = y
      · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 x]; simp
      · rw [ite_eq_right h, M.orthonormal_eigvec.2 h]
    have ht : ∀ c : Fin r,
        braKet (M.eigvec a)
          ((hD.probDeriv i c : ℂ) • Cslib.Quantum.pureState (M.eigvec c) +
            (M.prob c : ℂ) • (ketBra (hD.eigvecDeriv i c) (M.eigvec c) +
              ketBra (M.eigvec c) (hD.eigvecDeriv i c))) (M.eigvec b) =
          (if c = a ∧ c = b then (hD.probDeriv i c : ℂ) else 0) +
            (if c = b then (M.prob b : ℂ) * ⟪M.eigvec a, hD.eigvecDeriv i b⟫_ℂ else 0) +
            (if c = a then (M.prob a : ℂ) * ⟪hD.eigvecDeriv i a, M.eigvec b⟫_ℂ else 0) := by
      intro c
      rw [braKet_add, braKet_smul, braKet_smul, braKet_add, ← ketBra_self,
        braKet_ketBra, braKet_ketBra, braKet_ketBra, horth a c, horth c b]
      by_cases hca : c = a <;> by_cases hcb : c = b
      · subst hca; subst hcb; simp; ring
      · subst hca; simp [hcb]
      · subst hcb; simp [hca, Ne.symm hca]
      · simp [hca, hcb, Ne.symm hca]
    simp_rw [ht, Finset.sum_add_distrib]
    have hs1 : (∑ c : Fin r, if c = a ∧ c = b then (hD.probDeriv i c : ℂ) else 0) =
        if a = b then (hD.probDeriv i a : ℂ) else 0 := by
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab]
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; exact hab rfl
    have hs2 : (∑ c : Fin r,
        if c = b then (M.prob b : ℂ) * ⟪M.eigvec a, hD.eigvecDeriv i b⟫_ℂ else 0) =
        (M.prob b : ℂ) * ⟪M.eigvec a, hD.eigvecDeriv i b⟫_ℂ := by simp
    have hs3 : (∑ c : Fin r,
        if c = a then (M.prob a : ℂ) * ⟪hD.eigvecDeriv i a, M.eigvec b⟫_ℂ else 0) =
        (M.prob a : ℂ) * ⟪hD.eigvecDeriv i a, M.eigvec b⟫_ℂ := by simp
    rw [hs1, hs2, hs3]
    have hrel : ⟪M.eigvec a, hD.eigvecDeriv i b⟫_ℂ = -⟪hD.eigvecDeriv i a, M.eigvec b⟫_ℂ :=
      eq_neg_of_add_eq_zero_right (hD.orth_deriv i a b)
    rw [hrel]
    push_cast
    ring
  rw [hLHS, hRHS] at hEq
  exact hEq

/-! ### Support-Hermitian basis properties of `sigmaBasis` -/

/-- The `r²` operators `{σ^{(β)}}` are linearly independent over `ℝ`. -/
theorem linearIndependent_sigmaBasis (M : MetrologyModel d r s) :
    LinearIndependent ℝ M.sigmaBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  have horth : ∀ x y : Fin r, ⟪M.eigvec x, M.eigvec y⟫_ℂ = if x = y then 1 else 0 := by
    intro x y
    by_cases h : x = y
    · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 x]; simp
    · rw [ite_eq_right h, M.orthonormal_eigvec.2 h]
  have hbra : ∀ a b : Fin r,
      ∑ γ : SupportBasisIdx r, (c γ : ℂ) * braKet (M.eigvec a) (M.sigmaBasis γ) (M.eigvec b) =
        0 := by
    intro a b
    have h0 := congrArg (fun X ↦ braKet (M.eigvec a) X (M.eigvec b)) hc
    rw [braKet_sum, braKet_zero] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hsm : (c γ • M.sigmaBasis γ : Matrix (Fin d) (Fin d) ℂ) =
        (c γ : ℂ) • M.sigmaBasis γ := by
      ext p q; simp [Complex.real_smul]
    rw [hsm, braKet_smul]
  have hmat : ∀ (a b : Fin r) (γ : SupportBasisIdx r),
      braKet (M.eigvec a) (M.sigmaBasis γ) (M.eigvec b) =
        match γ with
        | .diag k => if a = k ∧ k = b then 1 else 0
        | .sym k l _ => (if a = k ∧ l = b then 1 else 0) + (if a = l ∧ k = b then 1 else 0)
        | .antisym k l _ =>
            (-Complex.I) * ((if a = k ∧ l = b then 1 else 0) - (if a = l ∧
              k = b then 1 else 0)) := by
    intro a b γ
    cases γ with
    | diag k =>
      rw [M.sigmaBasis_diag, braKet_ketBra, horth a k, horth k b]
      by_cases h1 : a = k <;> by_cases h2 : k = b <;> simp [h1, h2]
    | sym k l _ =>
      rw [M.sigmaBasis_sym, braKet_add, braKet_ketBra, braKet_ketBra, horth a k, horth l b,
        horth a l, horth k b]
      by_cases h1 : a = k <;> by_cases h2 : l = b <;> by_cases h3 : a = l <;>
        by_cases h4 : k = b <;> simp [h1, h2, h3, h4]
    | antisym k l _ =>
      rw [M.sigmaBasis_antisym, braKet_smul, braKet_sub, braKet_ketBra, braKet_ketBra,
        horth a k, horth l b, horth a l, horth k b]
      by_cases h1 : a = k <;> by_cases h2 : l = b <;> by_cases h3 : a = l <;>
        by_cases h4 : k = b <;> simp [h1, h2, h3, h4]
  cases β with
  | diag a =>
    have h := hbra a a
    simp_rw [hmat a a] at h
    have hsum : (∑ γ : SupportBasisIdx r, (c γ : ℂ) *
        match γ with
        | .diag k => if a = k ∧ k = a then 1 else 0
        | .sym k l _ => (if a = k ∧ l = a then 1 else 0) + (if a = l ∧ k = a then 1 else 0)
        | .antisym k l _ =>
            (-Complex.I) * ((if a = k ∧ l = a then 1 else 0) -
              (if a = l ∧ k = a then 1 else 0))) = (c (.diag a) : ℂ) := by
      rw [Finset.sum_eq_single (.diag a)]
      · simp
      · intro γ _ hne
        cases γ with
        | diag k =>
          have hka : a ≠ k := fun heq ↦ hne (by subst heq; rfl)
          simp [hka]
        | sym k l hkl =>
          have h1 : ¬(a = k ∧ l = a) := fun ⟨h1, h2⟩ ↦ ne_of_lt hkl (h1.symm.trans h2.symm)
          have h2 : ¬(a = l ∧ k = a) := fun ⟨h1, h2⟩ ↦ ne_of_lt hkl (h2.trans h1)
          simp [h1, h2]
        | antisym k l hkl =>
          have h1 : ¬(a = k ∧ l = a) := fun ⟨h1, h2⟩ ↦ ne_of_lt hkl (h1.symm.trans h2.symm)
          have h2 : ¬(a = l ∧ k = a) := fun ⟨h1, h2⟩ ↦ ne_of_lt hkl (h2.trans h1)
          simp [h1, h2]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h
    exact Complex.ofReal_eq_zero.mp h
  | sym a b hab =>
    have h := hbra a b
    simp_rw [hmat a b] at h
    have hsum : (∑ γ : SupportBasisIdx r, (c γ : ℂ) *
        match γ with
        | .diag k => if a = k ∧ k = b then 1 else 0
        | .sym k l _ => (if a = k ∧ l = b then 1 else 0) + (if a = l ∧ k = b then 1 else 0)
        | .antisym k l _ =>
            (-Complex.I) * ((if a = k ∧ l = b then 1 else 0) -
              (if a = l ∧ k = b then 1 else 0))) =
        (c (.sym a b hab) : ℂ) + (-Complex.I) * (c (.antisym a b hab) : ℂ) := by
      have hne : (SupportBasisIdx.sym a b hab : SupportBasisIdx r) ≠ .antisym a b hab := by
        intro h; cases h
      rw [← Finset.sum_subset (s₁ := {.sym a b hab, .antisym a b hab}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        simp [ne_of_lt hab]
        ring
      · intro γ _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        cases γ with
        | diag k =>
          have h1 : ¬(a = k ∧ k = b) := fun ⟨h1, h2⟩ ↦ ne_of_lt hab (h1.trans h2)
          simp [h1]
        | sym k l hkl =>
          have h1 : ¬(a = k ∧ l = b) := fun ⟨h1, h2⟩ ↦
            hnot.1 (by subst h1; subst h2; rfl)
          have h2 : ¬(a = l ∧ k = b) := fun ⟨h1, h2⟩ ↦
            lt_asymm hab (by subst h1; subst h2; exact hkl)
          simp [h1, h2]
        | antisym k l hkl =>
          have h1 : ¬(a = k ∧ l = b) := fun ⟨h1, h2⟩ ↦
            hnot.2 (by subst h1; subst h2; rfl)
          have h2 : ¬(a = l ∧ k = b) := fun ⟨h1, h2⟩ ↦
            lt_asymm hab (by subst h1; subst h2; exact hkl)
          simp [h1, h2]
    rw [hsum] at h
    have hre := congrArg Complex.re h
    simpa using hre
  | antisym a b hab =>
    have h := hbra a b
    simp_rw [hmat a b] at h
    have hsum : (∑ γ : SupportBasisIdx r, (c γ : ℂ) *
        match γ with
        | .diag k => if a = k ∧ k = b then 1 else 0
        | .sym k l _ => (if a = k ∧ l = b then 1 else 0) + (if a = l ∧ k = b then 1 else 0)
        | .antisym k l _ =>
            (-Complex.I) * ((if a = k ∧ l = b then 1 else 0) -
              (if a = l ∧ k = b then 1 else 0))) =
        (c (.sym a b hab) : ℂ) + (-Complex.I) * (c (.antisym a b hab) : ℂ) := by
      have hne : (SupportBasisIdx.sym a b hab : SupportBasisIdx r) ≠ .antisym a b hab := by
        intro h; cases h
      rw [← Finset.sum_subset (s₁ := {.sym a b hab, .antisym a b hab}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        simp [ne_of_lt hab]
        ring
      · intro γ _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        cases γ with
        | diag k =>
          have h1 : ¬(a = k ∧ k = b) := fun ⟨h1, h2⟩ ↦ ne_of_lt hab (h1.trans h2)
          simp [h1]
        | sym k l hkl =>
          have h1 : ¬(a = k ∧ l = b) := fun ⟨h1, h2⟩ ↦
            hnot.1 (by subst h1; subst h2; rfl)
          have h2 : ¬(a = l ∧ k = b) := fun ⟨h1, h2⟩ ↦
            lt_asymm hab (by subst h1; subst h2; exact hkl)
          simp [h1, h2]
        | antisym k l hkl =>
          have h1 : ¬(a = k ∧ l = b) := fun ⟨h1, h2⟩ ↦
            hnot.2 (by subst h1; subst h2; rfl)
          have h2 : ¬(a = l ∧ k = b) := fun ⟨h1, h2⟩ ↦
            lt_asymm hab (by subst h1; subst h2; exact hkl)
          simp [h1, h2]
    rw [hsum] at h
    have him := congrArg Complex.im h
    simpa using him

/-! ### Section S3 Lemmas S1, S2, S3 -/

private theorem mulVec_eq_zero_of_isUnit_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hns : IsUnit A.det) {v : Fin n → ℝ} (hv : A *ᵥ v = 0) : v = 0 := by
  have h := congrArg (A⁻¹ *ᵥ ·) hv
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hns, one_mulVec, Matrix.mulVec_zero] at h

/-- **Lemma S1** (`arXiv:2601.21801`, Supplemental Material Section S3, Lemma S1):
If the QFIM is non-singular, then `{L_i}_{i=1}^s` are linearly independent over `ℝ`. -/
theorem linearIndependent_sld_of_nonsingular_qfim (M : MetrologyModel d r s)
    (hns : IsUnit M.qfim.det) : LinearIndependent ℝ M.sld := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hFq_c : M.qfim *ᵥ c = 0 := by
    ext j
    simp only [mulVec, dotProduct, Pi.zero_apply, M.qfim_apply]
    have h0 : (M.densityMatrix * M.sld j * ∑ k : Fin s, (c k : ℂ) • M.sld k).trace.re = 0 := by
      have hsum : ∑ k : Fin s, (c k : ℂ) • M.sld k = 0 := by
        simpa [Complex.real_smul] using hc
      rw [hsum, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
  have hinv : c = 0 := mulVec_eq_zero_of_isUnit_det hns hFq_c
  intro i
  exact congrFun hinv i

/-- **Lemma S2** (`arXiv:2601.21801`, Supplemental Material Section S3, Lemma S2):
If the QFIM is non-singular, then `[F^Q]_{jj} = Tr(ρ L_j²)` is strictly positive for every `j`. -/
theorem qfim_diag_pos_of_nonsingular (M : MetrologyModel d r s) (hns : IsUnit M.qfim.det)
    (j : Fin s) : 0 < M.qfim j j := by
  have hnonneg : 0 ≤ M.qfim j j := by
    rw [M.qfim_diag_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (le_of_lt (M.prob_pos a)) (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg ?_
  intro h0
  have hzero_vec : ∀ a : Fin r, M.sld j *ᵥ (M.eigvec a).ofLp = 0 := by
    intro a
    rw [M.qfim_diag_eq_sum_norm_sq] at h0
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_nonneg (le_of_lt (M.prob_pos b)) (sq_nonneg _))).mp h0.symm a
      (Finset.mem_univ a)
    rcases mul_eq_zero.mp ha with hp | hn
    · exact absurd hp (ne_of_gt (M.prob_pos a))
    · have hv : WithLp.toLp 2 (M.sld j *ᵥ (M.eigvec a).ofLp) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      exact congrArg WithLp.ofLp hv
  have hrow : ∀ k : Fin s, M.qfim k j = 0 := by
    intro k
    rw [M.qfim_apply_eq_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hbk : braKet (M.eigvec a) (M.sld k * M.sld j) (M.eigvec a) = 0 := by
      rw [braKet_eq_inner_mulVec, ← Matrix.mulVec_mulVec, hzero_vec a, Matrix.mulVec_zero]
      change ⟪M.eigvec a, (0 : EuclideanSpace ℂ (Fin d))⟫_ℂ = 0
      simp
    simp [hbk]
  have hmul : M.qfim *ᵥ Pi.single j (1 : ℝ) = 0 := by
    ext k
    simp [hrow k]
  have heq : (Pi.single j (1 : ℝ) : Fin s → ℝ) = 0 := mulVec_eq_zero_of_isUnit_det hns hmul
  have h1 := congrFun heq j
  simp at h1

/-- **Lemma S3** (`arXiv:2601.21801`, Supplemental Material Section S3, Lemma S3):
If the QFIM is non-singular, then for every parameter `j` there exists an eigenstate `|ψ_a⟩` of
`ρ` with `L_j |ψ_a⟩ ≠ 0`. -/
theorem exists_sld_mulVec_ne_zero_of_nonsingular (M : MetrologyModel d r s)
    (hns : IsUnit M.qfim.det) (j : Fin s) :
    ∃ a : Fin r, M.sld j *ᵥ (M.eigvec a).ofLp ≠ 0 := by
  by_contra hall
  push Not at hall
  have hpos := M.qfim_diag_pos_of_nonsingular hns j
  rw [M.qfim_diag_eq_sum_norm_sq] at hpos
  have hzero : ∑ a : Fin r, M.prob a * ‖WithLp.toLp 2 (M.sld j *ᵥ (M.eigvec a).ofLp)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hall a]
    change M.prob a * ‖(0 : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 0
    simp
  linarith

/-! ### Theorem S1: Vanishing `M` condition -/

/-- Algebraic core of Theorem S1 (Schur's lemma on the support of `ρ`):
if `M_{j,ab}^{(α)} = 0` for all `α, a, b`, then `L_j^{sk} = 0`, `L_j^{ks} = 0`, and
`L_j^{ss} = α_j Π_s` for some `α_j ∈ ℝ` (without requiring `L_j^{kk} = 0`). -/
theorem sld_blocks_of_mAntiHerm_eq_zero (M : MetrologyModel d r s) (j : Fin s)
    (hM : ∀ β : SupportBasisIdx r, M.mAntiHerm j β = 0) :
    M.sldSK j = 0 ∧ M.sldKS j = 0 ∧ ∃ α : ℝ, M.sldSS j = (α : ℂ) • M.supportProj := by
  -- Step 1: Extract Π_s * M_j^{(β)} * Π_k = 0 and Π_s * M_j^{(β)} * Π_s = 0 from block
  -- decomposition
  have hSK_comm : ∀ β : SupportBasisIdx r, M.sigmaBasis β * M.sldSK j = 0 := by
    intro β
    have h0 := congrArg (fun X ↦ M.supportProj * X * M.kernelProj) (hM β)
    rw [M.mAntiHerm_block_decomp, Matrix.mul_zero, Matrix.zero_mul] at h0
    have hss : M.supportProj * matComm (M.sigmaBasis β) (M.sldSS j) * M.kernelProj = 0 := by
      rw [matComm_eq_sub, mul_sub, sub_mul, M.sldSS_eq_mul]
      have h1 : M.supportProj * (M.sigmaBasis β * (M.supportProj * M.sld j * M.supportProj)) *
          M.kernelProj = 0 := by
        simp only [Matrix.mul_assoc, M.supportProj_mul_kernelProj, Matrix.mul_zero]
      have h2 : M.supportProj * (M.supportProj * M.sld j * M.supportProj * M.sigmaBasis β) *
          M.kernelProj = 0 := by
        simp only [Matrix.mul_assoc, M.sigmaBasis_mul_kernelProj, Matrix.mul_zero]
      rw [h1, h2, sub_self]
    have hks : M.supportProj * (M.sldKS j * M.sigmaBasis β) * M.kernelProj = 0 := by
      rw [M.sldKS_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        M.supportProj_mul_kernelProj, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.zero_mul]
    have hsk : M.supportProj * (M.sigmaBasis β * M.sldSK j) * M.kernelProj =
        M.sigmaBasis β * M.sldSK j := by
      rw [← Matrix.mul_assoc, M.supportProj_mul_sigmaBasis, Matrix.mul_assoc, M.sldSK_eq_mul,
        Matrix.mul_assoc (M.supportProj * M.sld j), M.kernelProj_mul_self]
    rw [mul_add, add_mul, mul_sub, sub_mul, hss, zero_add, hks, sub_zero, hsk] at h0
    exact h0
  have hSK0 : M.sldSK j = 0 := by
    calc M.sldSK j = M.supportProj * M.sldSK j := by
          rw [M.sldSK_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.supportProj_mul_self]
      _ = (∑ a : Fin r, M.sigmaBasis (.diag a)) * M.sldSK j := by
          rw [M.supportProj_eq_sum_sigmaBasis_diag]
      _ = ∑ a : Fin r, M.sigmaBasis (.diag a) * M.sldSK j := Matrix.sum_mul _ _ _
      _ = 0 := Finset.sum_eq_zero fun a _ ↦ hSK_comm (.diag a)
  have hKS0 : M.sldKS j = 0 := by
    rw [← M.conjTranspose_sldSK, hSK0, Matrix.conjTranspose_zero]
  -- Step 2: [σ^{(β)}, L_j^{ss}] = 0 for all β implies L_j^{ss} = α Π_s
  have hSS_comm : ∀ β : SupportBasisIdx r, matComm (M.sigmaBasis β) (M.sldSS j) = 0 := by
    intro β
    have h0 := hM β
    rw [M.mAntiHerm_block_decomp, hSK0, hKS0, Matrix.mul_zero, Matrix.zero_mul, sub_self,
      add_zero] at h0
    exact h0
  have hSS_eq : ∀ a b : Fin r,
      braKet (M.eigvec a) (M.sldSS j) (M.eigvec b) =
        if a = b then braKet (M.eigvec a) (M.sldSS j) (M.eigvec a) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      have h0 := congrArg (fun X ↦ braKet (M.eigvec a) X (M.eigvec b)) (hSS_comm (.diag a))
      rw [matComm_eq_sub, braKet_sub, braKet_zero, M.sigmaBasis_diag] at h0
      have h1 : braKet (M.eigvec a) (ketBra (M.eigvec a) (M.eigvec a) * M.sldSS j) (M.eigvec b) =
          braKet (M.eigvec a) (M.sldSS j) (M.eigvec b) := by
        have := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec a) (M.eigvec a) (M.eigvec b) 1
          (M.sldSS j)
        rw [Matrix.one_mul, braKet_one, inner_self_eq_norm_sq_to_K,
          M.orthonormal_eigvec.1 a] at this
        simpa using this
      have h2 : braKet (M.eigvec a) (M.sldSS j * ketBra (M.eigvec a) (M.eigvec a)) (M.eigvec b) =
          0 := by
        have := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec a) (M.eigvec a) (M.eigvec b)
          (M.sldSS j) 1
        rw [Matrix.mul_one, braKet_one, M.orthonormal_eigvec.2 hab, mul_zero] at this
        exact this
      rw [h1, h2, sub_zero] at h0
      exact h0
  have hSS_diag_const : ∀ a b : Fin r,
      braKet (M.eigvec a) (M.sldSS j) (M.eigvec a) =
        braKet (M.eigvec b) (M.sldSS j) (M.eigvec b) := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h0 := congrArg (fun X ↦ braKet (M.eigvec a) X (M.eigvec b)) (hSS_comm (.sym a b hab))
      rw [matComm_eq_sub, braKet_sub, braKet_zero, M.sigmaBasis_sym hab, add_mul, mul_add,
        braKet_add, braKet_add] at h0
      have h1 : braKet (M.eigvec a) (ketBra (M.eigvec a) (M.eigvec b) * M.sldSS j) (M.eigvec b) =
          braKet (M.eigvec b) (M.sldSS j) (M.eigvec b) := by
        have := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec a) (M.eigvec b) (M.eigvec b) 1
          (M.sldSS j)
        rw [Matrix.one_mul, braKet_one, inner_self_eq_norm_sq_to_K,
          M.orthonormal_eigvec.1 a] at this
        simpa using this
      have h2 : braKet (M.eigvec a) (ketBra (M.eigvec b) (M.eigvec a) * M.sldSS j) (M.eigvec b) =
          0 := by
        have := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec b) (M.eigvec a) (M.eigvec b) 1
          (M.sldSS j)
        rw [Matrix.one_mul, braKet_one, M.orthonormal_eigvec.2 (ne_of_lt hab), zero_mul] at this
        exact this
      have h3 : braKet (M.eigvec a) (M.sldSS j * ketBra (M.eigvec a) (M.eigvec b)) (M.eigvec b) =
          braKet (M.eigvec a) (M.sldSS j) (M.eigvec a) := by
        have := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec a) (M.eigvec b) (M.eigvec b)
          (M.sldSS j) 1
        rw [Matrix.mul_one, braKet_one, inner_self_eq_norm_sq_to_K,
          M.orthonormal_eigvec.1 b] at this
        simpa using this
      have h4 : braKet (M.eigvec a) (M.sldSS j * ketBra (M.eigvec b) (M.eigvec a)) (M.eigvec b) =
          0 := by
        have := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec b) (M.eigvec a) (M.eigvec b)
          (M.sldSS j) 1
        rw [Matrix.mul_one, braKet_one, M.orthonormal_eigvec.2 (ne_of_lt hab), mul_zero] at this
        exact this
      rw [h1, h2, h3, h4, add_zero, add_zero] at h0
      exact (sub_eq_zero.mp h0).symm
    · rfl
    · have h0 := congrArg (fun X ↦ braKet (M.eigvec b) X (M.eigvec a)) (hSS_comm (.sym b a hba))
      rw [matComm_eq_sub, braKet_sub, braKet_zero, M.sigmaBasis_sym hba, add_mul, mul_add,
        braKet_add, braKet_add] at h0
      have h1 : braKet (M.eigvec b) (ketBra (M.eigvec b) (M.eigvec a) * M.sldSS j) (M.eigvec a) =
          braKet (M.eigvec a) (M.sldSS j) (M.eigvec a) := by
        have := braKet_mul_ketBra_mul (M.eigvec b) (M.eigvec b) (M.eigvec a) (M.eigvec a) 1
          (M.sldSS j)
        rw [Matrix.one_mul, braKet_one, inner_self_eq_norm_sq_to_K,
          M.orthonormal_eigvec.1 b] at this
        simpa using this
      have h2 : braKet (M.eigvec b) (ketBra (M.eigvec a) (M.eigvec b) * M.sldSS j) (M.eigvec a) =
          0 := by
        have := braKet_mul_ketBra_mul (M.eigvec b) (M.eigvec a) (M.eigvec b) (M.eigvec a) 1
          (M.sldSS j)
        rw [Matrix.one_mul, braKet_one, M.orthonormal_eigvec.2 (ne_of_lt hba), zero_mul] at this
        exact this
      have h3 : braKet (M.eigvec b) (M.sldSS j * ketBra (M.eigvec b) (M.eigvec a)) (M.eigvec a) =
          braKet (M.eigvec b) (M.sldSS j) (M.eigvec b) := by
        have := braKet_mul_ketBra_mul (M.eigvec b) (M.eigvec b) (M.eigvec a) (M.eigvec a)
          (M.sldSS j) 1
        rw [Matrix.mul_one, braKet_one, inner_self_eq_norm_sq_to_K,
          M.orthonormal_eigvec.1 a] at this
        simpa using this
      have h4 : braKet (M.eigvec b) (M.sldSS j * ketBra (M.eigvec a) (M.eigvec b)) (M.eigvec a) =
          0 := by
        have := braKet_mul_ketBra_mul (M.eigvec b) (M.eigvec a) (M.eigvec b) (M.eigvec a)
          (M.sldSS j) 1
        rw [Matrix.mul_one, braKet_one, M.orthonormal_eigvec.2 (ne_of_lt hba), mul_zero] at this
        exact this
      rw [h1, h2, h3, h4, add_zero, add_zero] at h0
      exact sub_eq_zero.mp h0
  refine ⟨hSK0, hKS0, ?_⟩
  by_cases hr : r = 0
  · subst hr
    refine ⟨0, ?_⟩
    have hsp : M.supportProj = 0 := by rw [M.supportProj_eq_sum]; simp
    rw [M.sldSS_eq_mul, hsp, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    let a₀ : Fin r := ⟨0, hpos⟩
    have hSS_herm : (M.sldSS j).IsHermitian := by
      rw [M.sldSS_eq_mul, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        M.supportProj_isHermitian.eq, (M.sld_isHermitian j).eq, Matrix.mul_assoc]
    let α : ℝ := (braKet (M.eigvec a₀) (M.sldSS j) (M.eigvec a₀)).re
    have hα_eq : (α : ℂ) = braKet (M.eigvec a₀) (M.sldSS j) (M.eigvec a₀) :=
      Complex.ext rfl (by simp [im_braKet_self_of_isHermitian hSS_herm])
    refine ⟨α, ?_⟩
    have hdecomp : M.sldSS j =
        ∑ a : Fin r, ∑ b : Fin r,
          braKet (M.eigvec a) (M.sldSS j) (M.eigvec b) • M.outerProd a b := by
      calc M.sldSS j = M.supportProj * M.sldSS j * M.supportProj := by
            rw [M.sldSS_eq_mul]
            simp only [Matrix.mul_assoc, M.supportProj_mul_self]
            rw [← Matrix.mul_assoc M.supportProj M.supportProj, M.supportProj_mul_self]
        _ = (∑ a : Fin r, Cslib.Quantum.pureState (M.eigvec a)) * M.sldSS j *
              (∑ b : Fin r, Cslib.Quantum.pureState (M.eigvec b)) := by
            rw [M.supportProj_eq_sum]
        _ = ∑ a : Fin r, ∑ b : Fin r,
              Cslib.Quantum.pureState (M.eigvec a) * M.sldSS j *
                Cslib.Quantum.pureState (M.eigvec b) := by
            rw [Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Matrix.mul_sum]
        _ = ∑ a : Fin r, ∑ b : Fin r,
              braKet (M.eigvec a) (M.sldSS j) (M.eigvec b) • M.outerProd a b := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← ketBra_self, ← ketBra_self, Matrix.mul_assoc, mul_ketBra, ketBra_mul_ketBra,
              ← braKet_eq_inner_mulVec, M.outerProd_eq_ketBra]
    rw [hdecomp, M.supportProj_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [hSS_diag_const a a₀, ← hα_eq, M.outerProd_eq_ketBra, ketBra_self]
    · intro b _ hba
      rw [hSS_eq a b, ite_eq_right (Ne.symm hba), zero_smul]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Theorem S1 (Vanishing `M` condition)** (`arXiv:2601.21801`, Supplemental Material Section S3,
Theorem S1, `thm:vanishing-M-condition`, Eqs. (S20)-(S21)):
Under canonical SLDs (`L_j^{kk} = 0`) and spectral derivative data `hD`, if `M_{j,ab}^{(α)} = 0`
for all `α, a, b`, then there exists `α_j ∈ ℝ` such that:
1. `L_j = α_j Π_s`,
2. `∂_j p_a / p_a = α_j` for all `a`,
3. `p_a = p_b ∨ ⟨∂_j ψ_a | ψ_b⟩ = 0` for all `a ≠ b`,
4. `Π_k |∂_j ψ_a⟩ = 0` for all `a` (`|∂_j ψ_a⟩` lies in the support of `ρ`). -/
theorem vanishing_m_condition (M : MetrologyModel d r s) (hcan : M.IsCanonicalSLD)
    (hD : M.HasSpectralDerivatives) (j : Fin s)
    (hM : ∀ β : SupportBasisIdx r, M.mAntiHerm j β = 0) :
    ∃ α : ℝ,
      M.sld j = (α : ℂ) • M.supportProj ∧
      (∀ a : Fin r, hD.probDeriv j a / M.prob a = α) ∧
      (∀ a b : Fin r, a ≠ b → M.prob a = M.prob b ∨ ⟪hD.eigvecDeriv j a, M.eigvec b⟫_ℂ = 0) ∧
      (∀ a : Fin r, M.kernelProj *ᵥ (hD.eigvecDeriv j a).ofLp = 0) := by
  rcases M.sld_blocks_of_mAntiHerm_eq_zero j hM with ⟨hSK0, hKS0, α, hSS⟩
  have hLj : M.sld j = (α : ℂ) • M.supportProj := by
    rw [M.sld_block_decomp j, hSS, hSK0, hKS0, (M.isCanonicalSLD_iff.mp hcan) j]
    simp
  refine ⟨α, hLj, ?_, ?_, ?_⟩
  · intro a
    have hEq := M.braKet_sld_eq_of_spectralDerivatives hD j a a
    rw [hLj, braKet_smul, braKet_eq_inner_mulVec, M.supportProj_mulVec_eigvec] at hEq
    have hself : ⟪M.eigvec a, M.eigvec a⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 a]; simp
    have hto : WithLp.toLp 2 (M.eigvec a).ofLp = M.eigvec a := rfl
    rw [hto, hself, mul_one, ite_eq_left rfl, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
      at hEq
    have hreal : M.prob a * α = hD.probDeriv j a := by
      have hre := congrArg Complex.re hEq
      have h2 : (M.prob a + M.prob a) / 2 = M.prob a := by ring
      rw [h2] at hre
      simpa using hre
    rw [div_eq_iff (ne_of_gt (M.prob_pos a)), mul_comm]
    exact hreal.symm
  · intro a b hab
    have hEq := M.braKet_sld_eq_of_spectralDerivatives hD j a b
    rw [hLj, braKet_smul, braKet_eq_inner_mulVec, M.supportProj_mulVec_eigvec] at hEq
    have hto : WithLp.toLp 2 (M.eigvec b).ofLp = M.eigvec b := rfl
    rw [hto, M.orthonormal_eigvec.2 hab, mul_zero, mul_zero, ite_eq_right hab, zero_add] at hEq
    rcases mul_eq_zero.mp hEq.symm with hdiff | hinner
    · left
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)
    · right
      exact hinner
  · intro a
    have hSK := M.sldSK_eq_of_spectralDerivatives hD j
    rw [hSK0] at hSK
    have hsum0 : ∑ c : Fin r, ketBra (M.eigvec c) (hD.eigvecDeriv j c) * M.kernelProj = 0 := by
      have h := congrArg (fun X ↦ (2 : ℂ)⁻¹ • X) hSK.symm
      simpa [smul_smul] using h
    have hrow : ∀ v : EuclideanSpace ℂ (Fin d),
        braKet (M.eigvec a)
          (∑ c : Fin r, ketBra (M.eigvec c) (hD.eigvecDeriv j c) * M.kernelProj) v = 0 := by
      intro v; rw [hsum0, braKet_zero]
    have hker : ∀ v : EuclideanSpace ℂ (Fin d),
        ⟪WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv j a).ofLp), v⟫_ℂ = 0 := by
      intro v
      have hv := hrow v
      rw [braKet_sum] at hv
      have hsingle : (∑ c : Fin r,
          braKet (M.eigvec a) (ketBra (M.eigvec c) (hD.eigvecDeriv j c) * M.kernelProj) v) =
          braKet (hD.eigvecDeriv j a) M.kernelProj v := by
        rw [Finset.sum_eq_single a]
        · have h := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec a) (hD.eigvecDeriv j a) v
            1 M.kernelProj
          rw [Matrix.one_mul, braKet_one, inner_self_eq_norm_sq_to_K, M.orthonormal_eigvec.1 a] at h
          simpa using h
        · intro c _ hca
          have h := braKet_mul_ketBra_mul (M.eigvec a) (M.eigvec c) (hD.eigvecDeriv j c) v
            1 M.kernelProj
          rw [Matrix.one_mul, braKet_one, M.orthonormal_eigvec.2 (Ne.symm hca), zero_mul] at h
          exact h
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hsingle] at hv
      have hinner_eq : ⟪WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv j a).ofLp), v⟫_ℂ =
          braKet (hD.eigvecDeriv j a) M.kernelProj v := by
        rw [← star_braKet_of_isHermitian M.kernelProj_isHermitian, braKet_eq_inner_mulVec,
          ← inner_conj_symm (𝕜 := ℂ)]
        rfl
      rw [hinner_eq]
      exact hv
    have hself := hker (WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv j a).ofLp))
    have hv0 : WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv j a).ofLp) = 0 :=
      inner_self_eq_zero.mp hself
    exact congrArg WithLp.ofLp hv0

/-! ### Theorems S2 and S3: Linear (in)dependence among `M`'s -/

/-- **Theorem S2 (Linear independence among `M`'s)** (`arXiv:2601.21801`, Supplemental Material
Section S3, Theorem S2):
For a given parameter `i`, if `{Π_k |∂_i ψ_a⟩}_{a=1}^r` are linearly independent over `ℂ`,
then `{M_{i,ab}^{(α)}}` (`r²` operators) are linearly independent over `ℝ`. -/
theorem linearIndependent_mAntiHerm_of_linearIndependent_kernel_derivs
    (M : MetrologyModel d r s) (hD : M.HasSpectralDerivatives) (i : Fin s)
    (hli : LinearIndependent ℂ
      (fun a : Fin r ↦ WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv i a).ofLp))) :
    LinearIndependent ℝ (fun β : SupportBasisIdx r ↦ M.mAntiHerm i β) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let H : Matrix (Fin d) (Fin d) ℂ := ∑ β : SupportBasisIdx r, c β • M.sigmaBasis β
  have hH_comm : matComm H (M.sld i) = 0 := by
    have h1 : matComm H (M.sld i) = ∑ β : SupportBasisIdx r, c β • M.mAntiHerm i β := by
      rw [matComm_sum_left]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hsm : (c β • M.sigmaBasis β : Matrix (Fin d) (Fin d) ℂ) =
          (c β : ℂ) • M.sigmaBasis β := by ext p q; simp [Complex.real_smul]
      have hsm' : (c β • M.mAntiHerm i β : Matrix (Fin d) (Fin d) ℂ) =
          (c β : ℂ) • M.mAntiHerm i β := by ext p q; simp [Complex.real_smul]
      rw [hsm, hsm', matComm_smul_left, M.mAntiHerm_eq_matComm]
    rw [h1, hc]
  have hHs : M.supportProj * H = H := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsm : (c β • M.sigmaBasis β : Matrix (Fin d) (Fin d) ℂ) =
        (c β : ℂ) • M.sigmaBasis β := by ext p q; simp [Complex.real_smul]
    rw [hsm, Matrix.mul_smul, M.supportProj_mul_sigmaBasis]
  have hsH : H * M.supportProj = H := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsm : (c β • M.sigmaBasis β : Matrix (Fin d) (Fin d) ℂ) =
        (c β : ℂ) • M.sigmaBasis β := by ext p q; simp [Complex.real_smul]
    rw [hsm, Matrix.smul_mul, M.sigmaBasis_mul_supportProj]
  have hHk : H * M.kernelProj = 0 := by
    rw [← hsH, Matrix.mul_assoc, M.supportProj_mul_kernelProj, Matrix.mul_zero]
  -- Extract the (s, k) block: H * L_i^{sk} = 0
  have hHSK : H * M.sldSK i = 0 := by
    have h0 := congrArg (fun X ↦ M.supportProj * X * M.kernelProj) hH_comm
    rw [matComm_eq_sub, mul_sub, sub_mul, Matrix.mul_zero, Matrix.zero_mul] at h0
    have h1 : M.supportProj * (H * M.sld i) * M.kernelProj = H * M.sldSK i := by
      rw [M.sldSK_eq_mul, ← Matrix.mul_assoc, hHs, ← hsH]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M.supportProj M.supportProj, M.supportProj_mul_self]
    have h2 : M.supportProj * (M.sld i * H) * M.kernelProj = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hHk, Matrix.mul_zero, Matrix.mul_zero]
    rw [h1, h2, sub_zero] at h0
    exact h0
  -- Substitute L_i^{sk} = 2 ∑ a, |ψ_a⟩⟨∂_i ψ_a| Π_k
  rw [M.sldSK_eq_of_spectralDerivatives hD i] at hHSK
  have hsum0 : H * ∑ a : Fin r, ketBra (M.eigvec a) (hD.eigvecDeriv i a) * M.kernelProj = 0 := by
    rw [Matrix.mul_smul] at hHSK
    have h := congrArg (fun X ↦ (2 : ℂ)⁻¹ • X) hHSK
    simpa [smul_smul] using h
  -- For every vector u, ∑ a, ⟨u | H ψ_a⟩ * (Π_k |∂_i ψ_a⟩) = 0 (taking adjoints)
  have hHeig : ∀ a : Fin r, H *ᵥ (M.eigvec a).ofLp = 0 := by
    intro a
    suffices hinner : ∀ u : EuclideanSpace ℂ (Fin d),
        braKet u H (M.eigvec a) = 0 by
      have hv : WithLp.toLp 2 (H *ᵥ (M.eigvec a).ofLp) = 0 := by
        apply inner_self_eq_zero (𝕜 := ℂ).mp
        rw [← braKet_eq_inner_mulVec]
        exact hinner _
      exact congrArg WithLp.ofLp hv
    intro u
    -- Show ∑ b, star (braKet u H (M.eigvec b)) • (Π_k |∂_i ψ_b⟩) = 0
    have hcomb : ∑ b : Fin r,
        star (braKet u H (M.eigvec b)) •
          WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv i b).ofLp) = 0 := by
      apply ext_inner_right ℂ
      intro v
      rw [inner_zero_left, sum_inner]
      have h0 : braKet u (H * ∑ b : Fin r,
          ketBra (M.eigvec b) (hD.eigvecDeriv i b) * M.kernelProj) v = 0 := by
        rw [hsum0, braKet_zero]
      rw [Matrix.mul_sum, braKet_sum] at h0
      have hterm : ∀ b : Fin r,
          ⟪star (braKet u H (M.eigvec b)) •
            WithLp.toLp 2 (M.kernelProj *ᵥ (hD.eigvecDeriv i b).ofLp), v⟫_ℂ =
          braKet u (H * (ketBra (M.eigvec b) (hD.eigvecDeriv i b) * M.kernelProj)) v := by
        intro b
        rw [inner_smul_left, starRingEnd_apply, star_star, ← Matrix.mul_assoc,
          braKet_mul_ketBra_mul]
        congr 1
        rw [← star_braKet_of_isHermitian M.kernelProj_isHermitian, braKet_eq_inner_mulVec,
          ← inner_conj_symm (𝕜 := ℂ)]
        rfl
      simp_rw [hterm]
      exact h0
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      (fun b ↦ star (braKet u H (M.eigvec b))) hcomb a
    exact star_eq_zero.mp hcoeff
  have hH0 : H = 0 := by
    calc H = H * M.supportProj := hsH.symm
      _ = ∑ a : Fin r, H * Cslib.Quantum.pureState (M.eigvec a) := by
          rw [M.supportProj_eq_sum, Matrix.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [← ketBra_self, mul_ketBra, hHeig a]
          ext p q; simp [ketBra_apply]
  exact Fintype.linearIndependent_iff.mp M.linearIndependent_sigmaBasis c hH0

/-- **Theorem S3 (Linear dependence among `M`'s)** (`arXiv:2601.21801`, Supplemental Material
Section S3, Theorem S3):
If `r ≥ 1` and `L_i^{sk} = 0` (i.e., `L_i` has no support-kernel coupling, including all full-rank
states), then `{M_{i,ab}^{(α)}}` is linearly dependent over `ℝ`. -/
theorem not_linearIndependent_mAntiHerm_of_sldSK_eq_zero (M : MetrologyModel d r s)
    (hr : 0 < r) (i : Fin s) (hsk : M.sldSK i = 0) :
    ¬ LinearIndependent ℝ (fun β : SupportBasisIdx r ↦ M.mAntiHerm i β) := by
  intro hli
  let c : SupportBasisIdx r → ℝ := fun β ↦ match β with
    | .diag _ => 1
    | .sym _ _ _ => 0
    | .antisym _ _ _ => 0
  have hks : M.sldKS i = 0 := by rw [← M.conjTranspose_sldSK, hsk, Matrix.conjTranspose_zero]
  have hsum_sigma : ∑ β : SupportBasisIdx r, c β • M.sigmaBasis β = M.supportProj := by
    rw [M.supportProj_eq_sum_sigmaBasis_diag]
    have hfilt : ∑ β : SupportBasisIdx r, c β • M.sigmaBasis β =
        ∑ a : Fin r, M.sigmaBasis (.diag a) := by
      have hsub : (Finset.univ.image SupportBasisIdx.diag : Finset (SupportBasisIdx r)) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a _ ↦ by simp [c]
        · intro a _ b _ h; cases h; rfl
      · intro β _ hnot
        cases β with
        | diag a =>
          exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) hnot
        | sym _ _ _ => simp [c]
        | antisym _ _ _ => simp [c]
    exact hfilt
  have hsum_zero : ∑ β : SupportBasisIdx r, c β • M.mAntiHerm i β = 0 := by
    have h1 : ∑ β : SupportBasisIdx r, c β • M.mAntiHerm i β =
        matComm (∑ β : SupportBasisIdx r, c β • M.sigmaBasis β) (M.sld i) := by
      rw [matComm_sum_left]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hsm : (c β • M.sigmaBasis β : Matrix (Fin d) (Fin d) ℂ) =
          (c β : ℂ) • M.sigmaBasis β := by ext p q; simp [Complex.real_smul]
      have hsm' : (c β • M.mAntiHerm i β : Matrix (Fin d) (Fin d) ℂ) =
          (c β : ℂ) • M.mAntiHerm i β := by ext p q; simp [Complex.real_smul]
      rw [hsm, hsm', matComm_smul_left, M.mAntiHerm_eq_matComm]
    rw [h1, hsum_sigma, matComm_eq_sub]
    conv_lhs => rw [M.sld_block_decomp i]
    rw [hsk, hks, add_zero, add_zero]
    have h1 : M.supportProj * M.sldSS i = M.sldSS i := by
      rw [M.sldSS_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.supportProj_mul_self]
    have h2 : M.sldSS i * M.supportProj = M.sldSS i := by
      rw [M.sldSS_eq_mul, Matrix.mul_assoc, M.supportProj_mul_self]
    have h3 : M.supportProj * M.sldKK i = 0 := by
      rw [M.sldKK_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.supportProj_mul_kernelProj,
        Matrix.zero_mul, Matrix.zero_mul]
    have h4 : M.sldKK i * M.supportProj = 0 := by
      rw [M.sldKK_eq_mul, Matrix.mul_assoc, M.kernelProj_mul_supportProj, Matrix.mul_zero]
    rw [mul_add, add_mul, h1, h2, h3, h4, add_zero, sub_self]
  have hc0 := Fintype.linearIndependent_iff.mp hli c hsum_zero (.diag ⟨0, hr⟩)
  norm_num [c] at hc0

/-! ### Observation 1: No-Go Theorem for Informationally-Complete POVMs -/

/-- A rank-one POVM is **informationally complete (IC-POVM)** if its effects `{|π_ω⟩⟨π_ω|}` span
the real vector space `Herm(d)` (`arXiv:2601.21801`, p. 3). -/
def IsInformationallyCompletePOVM {Ω : Type*} [Fintype Ω] (P : RankOnePOVM Ω d) : Prop :=
  Submodule.span ℝ (Set.range fun ω : Ω ↦ pureStateHerm (P.vec ω)) = ⊤

/-- **Observation 1 (No-go theorem for IC-POVMs)** (`arXiv:2601.21801`, Observation 1,
`obs:IC-POVM`, and End Matter Section "Proof of Observation 1"):
For `s ≥ 2` and non-singular QFIM, no informationally-complete rank-one POVM can saturate the
multiparameter QCRB. -/
theorem no_go_ic_povm {Ω : Type*} [Fintype Ω] (M : MetrologyModel d r s)
    (hs : 2 ≤ s) (hns : IsUnit M.qfim.det) (P : RankOnePOVM Ω d)
    (hic : IsInformationallyCompletePOVM P) : ¬ M.IsOptimalRankOnePOVM P := by
  intro hopt
  -- Step 1: Every effect lies in 𝒱_⊥, and effects span ⊤, so 𝒱_⊥ = ⊤, hence 𝒱 = ⊥.
  have hsub : Submodule.span ℝ (Set.range fun ω : Ω ↦ pureStateHerm (P.vec ω)) ≤ M.hollowOrtho := by
    rw [Submodule.span_le]
    rintro _ ⟨ω, rfl⟩
    exact (M.isOutcomeOptimal_iff_mem_hollowOrtho (P.vec ω)).mp
      ((M.isOptimalRankOnePOVM_iff P).mp hopt ω)
  rw [hic, top_le_iff] at hsub
  have hm0 : ∀ (j : Fin s) (β : SupportBasisIdx r), M.mAntiHerm j β = 0 := by
    intro j β
    have hmem : M.mHerm j β ∈ M.hollowOrtho := by rw [hsub]; trivial
    have hself : ⟪M.mHerm j β, M.mHerm j β⟫_ℝ = 0 :=
      (M.mem_hollowOrtho_iff _).mp hmem |>.2 j β
    have h0 : M.mHerm j β = 0 := inner_self_eq_zero.mp hself
    have h1 : (M.mHerm j β : Matrix (Fin d) (Fin d) ℂ) = 0 := congrArg Subtype.val h0
    rw [M.coe_mHerm] at h1
    have h2 := congrArg (fun X ↦ (-Complex.I) • X) h1
    simpa [smul_smul] using h2
  -- Step 2: By algebraic core of Theorem S1, L_j Π_s = α_j Π_s for every j.
  have hα : ∀ j : Fin s, ∃ α : ℝ,
      M.sldSK j = 0 ∧ M.sldKS j = 0 ∧ M.sldSS j = (α : ℂ) • M.supportProj := by
    intro j
    rcases M.sld_blocks_of_mAntiHerm_eq_zero j (hm0 j) with ⟨h1, h2, α, h3⟩
    exact ⟨α, h1, h2, h3⟩
  choose α hα using hα
  -- Step 3: QFIM has rank ≤ 1: [F^Q]_{jk} = α_j α_k, contradicting non-singularity for s ≥ 2.
  have hFq_eq : ∀ j k : Fin s, M.qfim j k = α j * α k := by
    intro j k
    rw [M.qfim_apply]
    have hρs : M.densityMatrix * M.supportProj = M.densityMatrix := by
      rw [M.densityMatrix_eq_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.smul_mul]
      have h0 : Cslib.Quantum.pureState (M.eigvec a) * M.supportProj =
          Cslib.Quantum.pureState (M.eigvec a) := by
        simpa [M.outerProd_eq_ketBra, ketBra_self] using M.outerProd_mul_supportProj a a
      rw [h0]
    have hsρ : M.supportProj * M.densityMatrix = M.densityMatrix := by
      rw [M.densityMatrix_eq_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_smul]
      have h0 : M.supportProj * Cslib.Quantum.pureState (M.eigvec a) =
          Cslib.Quantum.pureState (M.eigvec a) := by
        simpa [M.outerProd_eq_ketBra, ketBra_self] using M.supportProj_mul_outerProd a a
      rw [h0]
    have hSL : ∀ l : Fin s, M.supportProj * M.sld l = (α l : ℂ) • M.supportProj := by
      intro l
      conv_lhs => rw [M.sld_block_decomp l]
      rw [(hα l).1, (hα l).2.1, (hα l).2.2, add_zero, add_zero, mul_add]
      have h1 : M.supportProj * ((α l : ℂ) • M.supportProj) = (α l : ℂ) • M.supportProj := by
        rw [Matrix.mul_smul, M.supportProj_mul_self]
      have h2 : M.supportProj * M.sldKK l = 0 := by
        rw [M.sldKK_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.supportProj_mul_kernelProj,
          Matrix.zero_mul, Matrix.zero_mul]
      rw [h1, h2, add_zero]
    have hLS : ∀ l : Fin s, M.sld l * M.supportProj = (α l : ℂ) • M.supportProj := by
      intro l
      conv_lhs => rw [M.sld_block_decomp l]
      rw [(hα l).1, (hα l).2.1, (hα l).2.2, add_zero, add_zero, add_mul]
      have h1 : ((α l : ℂ) • M.supportProj) * M.supportProj = (α l : ℂ) • M.supportProj := by
        rw [Matrix.smul_mul, M.supportProj_mul_self]
      have h2 : M.sldKK l * M.supportProj = 0 := by
        rw [M.sldKK_eq_mul, Matrix.mul_assoc, M.kernelProj_mul_supportProj, Matrix.mul_zero]
      rw [h1, h2, add_zero]
    calc (M.densityMatrix * M.sld j * M.sld k).trace.re
        = (M.densityMatrix * (M.supportProj * M.sld j) * M.sld k).trace.re := by
            rw [← Matrix.mul_assoc M.densityMatrix M.supportProj, hρs]
      _ = ((α j : ℂ) • (M.densityMatrix * (M.supportProj * M.sld k))).trace.re := by
            rw [hSL j, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (((α j * α k : ℝ) : ℂ) • M.densityMatrix).trace.re := by
            rw [hSL k, Matrix.mul_smul, hρs, smul_smul]; push_cast; rfl
      _ = α j * α k := by
            rw [Matrix.trace_smul, M.isDensityMatrix.trace_eq_one, smul_eq_mul, mul_one,
              Complex.ofReal_re]
  -- Construct a nonzero vector in ker(F^Q) using s ≥ 2
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
  let v : Fin s → ℝ :=
    if α i₀ = 0 then Pi.single i₀ 1
    else α i₁ • Pi.single i₀ 1 - α i₀ • Pi.single i₁ 1
  have hv_ne : v ≠ 0 := by
    by_cases h0 : α i₀ = 0
    · intro h
      have := congrFun h i₀
      simp [v, h0] at this
    · intro h
      have := congrFun h i₁
      simp [v, h0, hi₀₁.symm] at this
  have hFq_v : M.qfim *ᵥ v = 0 := by
    ext j
    simp only [mulVec, dotProduct, Pi.zero_apply, hFq_eq]
    by_cases h0 : α i₀ = 0
    · simp only [v, ite_eq_left h0]
      rw [Finset.sum_eq_single i₀]
      · simp [h0]
      · intro k _ hki
        simp [hki]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · simp only [v, ite_eq_right h0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hs0 : ∑ k : Fin s, α j * α k * (α i₁ * (Pi.single i₀ (1 : ℝ) : Fin s → ℝ) k) =
          α j * α i₀ * α i₁ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      have hs1 : ∑ k : Fin s, α j * α k * (α i₀ * (Pi.single i₁ (1 : ℝ) : Fin s → ℝ) k) =
          α j * α i₁ * α i₀ := by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      rw [hs0, hs1]
      ring
  exact hv_ne (mulVec_eq_zero_of_isUnit_det hns hFq_v)

end MetrologyModel

end Papers.arxiv_2601_21801
