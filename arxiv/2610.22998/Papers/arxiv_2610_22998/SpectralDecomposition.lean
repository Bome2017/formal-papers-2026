module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Kumar, Nandyala Hemachandra, "A Label
   Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution",
   arXiv:2610.22998 (v1), https://arxiv.org/abs/2610.22998. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22998.Defs
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Spectral Decomposition and Singular-Value Decay under Symmetric Label Noise

Formalization of the matrix decomposition and singular-value scaling laws underlying the
interclass distinguishability analysis in Kumar and Hemachandra,
"A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution"
(`arXiv:2610.22998v1`).

## Main declarations

- **SLN sandwich and centered orthogonal decomposition**: `sln_sandwich_eq`,
  `sln_sandwich_eq_uniform_add_smul_centered`, `uniformMatrix_mul_centered_eq_zero`,
  `centered_mul_uniformMatrix_eq_zero`, `gram_uniform_add_smul_centered`.
- **Exact singular-value scaling**: `singularValue_zero_uniform_add_smul_centered`,
  `singularValue_zero_of_mem_doublyStochastic`, `singularValue_uniform_add_smul_centered`,
  `singularValue_zero_sln_sandwich`, `singularValue_sln_sandwich`.

## Source correspondence

Read against `log_2026.tex` (`arXiv:2610.22998v1`):
- Section 6 (`thm:nodedist`, Steps 1–3) and Appendix B (`app:interclassdist`, Steps 1 and 2.1–2.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22998

open scoped BigOperators InnerProductSpace Matrix

section SandwichAndDecomposition

/-- For `K ≥ 2`, `C ∈ doublyStochastic ℝ (Fin K)`, and noise rate `p`, the SLN sandwich
`(slnMatrix K p)ᵀ * C * slnMatrix K p` equals the affine combination
`α ^ 2 • C + (1 - α ^ 2) • uniformMatrix K`, where `α := 1 - p * K / (K - 1)`. -/
theorem sln_sandwich_eq {K : ℕ} (hK : 2 ≤ K) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ doublyStochastic ℝ (Fin K)) (p : ℝ) :
    let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
    (slnMatrix K p)ᵀ * C * slnMatrix K p = α ^ 2 • C + (1 - α ^ 2) • uniformMatrix K := by
  intro α
  have : NeZero K := ⟨by omega⟩
  have hC_rc := mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hC
  have hUC : uniformMatrix K * C = uniformMatrix K :=
    uniformMatrix_mul_of_mem_colStochastic hC_rc.2
  have hCU : C * uniformMatrix K = uniformMatrix K :=
    mul_uniformMatrix_of_mem_rowStochastic hC_rc.1
  have hQ : slnMatrix K p = α • (1 : Matrix (Fin K) (Fin K) ℝ) + (1 - α) • uniformMatrix K :=
    slnMatrix_eq_smul_one_add_smul_uniform hK p
  rw [slnMatrix_transpose, hQ]
  calc (α • (1 : Matrix (Fin K) (Fin K) ℝ) + (1 - α) • uniformMatrix K) * C *
        (α • (1 : Matrix (Fin K) (Fin K) ℝ) + (1 - α) • uniformMatrix K)
      = (α • C + (1 - α) • uniformMatrix K) *
          (α • (1 : Matrix (Fin K) (Fin K) ℝ) + (1 - α) • uniformMatrix K) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hUC]
    _ = (α * α) • C + (α * (1 - α)) • uniformMatrix K +
          (((1 - α) * α) • uniformMatrix K + ((1 - α) * (1 - α)) • uniformMatrix K) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hCU, uniformMatrix_mul_uniformMatrix, smul_add, smul_smul]
    _ = α ^ 2 • C + (1 - α ^ 2) • uniformMatrix K := by
          have hcoeff : α * (1 - α) + ((1 - α) * α + (1 - α) * (1 - α)) = 1 - α ^ 2 := by ring
          rw [add_assoc ((α * α) • C), ← add_smul, ← add_smul, hcoeff, ← sq]

/-- Rewrites `(slnMatrix K p)ᵀ * C * slnMatrix K p` in centered orthogonal decomposition form
`uniformMatrix K + α ^ 2 • (C - uniformMatrix K)` for `K ≥ 2` and `C ∈ doublyStochastic ℝ (Fin K)`.
-/
theorem sln_sandwich_eq_uniform_add_smul_centered {K : ℕ} (hK : 2 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K)) (p : ℝ) :
    let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
    (slnMatrix K p)ᵀ * C * slnMatrix K p =
      uniformMatrix K + α ^ 2 • (C - uniformMatrix K) := by
  intro α
  rw [sln_sandwich_eq hK hC p, smul_sub]
  have hU : (1 - α ^ 2) • uniformMatrix K + α ^ 2 • uniformMatrix K = uniformMatrix K := by
    rw [← add_smul]
    norm_num
  calc α ^ 2 • C + (1 - α ^ 2) • uniformMatrix K
      = (1 - α ^ 2) • uniformMatrix K + α ^ 2 • uniformMatrix K +
          (α ^ 2 • C - α ^ 2 • uniformMatrix K) := by abel
    _ = uniformMatrix K + (α ^ 2 • C - α ^ 2 • uniformMatrix K) := by rw [hU]

/-- Column-stochasticity of `C` makes `C - uniformMatrix K` orthogonal on the left to
`uniformMatrix K`: `uniformMatrix K * (C - uniformMatrix K) = 0`. -/
theorem uniformMatrix_mul_centered_eq_zero {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin K)) :
    uniformMatrix K * (C - uniformMatrix K) = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · ext i
    exact Fin.elim0 i
  · have : NeZero K := ⟨hK.ne'⟩
    rw [Matrix.mul_sub, uniformMatrix_mul_of_mem_colStochastic hC,
      uniformMatrix_mul_uniformMatrix, sub_self]

/-- Row-stochasticity of `C` makes `C - uniformMatrix K` orthogonal on the right to
`uniformMatrix K`: `(C - uniformMatrix K) * uniformMatrix K = 0`. -/
theorem centered_mul_uniformMatrix_eq_zero {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ Matrix.rowStochastic ℝ (Fin K)) :
    (C - uniformMatrix K) * uniformMatrix K = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · ext i
    exact Fin.elim0 i
  · have : NeZero K := ⟨hK.ne'⟩
    rw [Matrix.sub_mul, mul_uniformMatrix_of_mem_rowStochastic hC,
      uniformMatrix_mul_uniformMatrix, sub_self]

/-- Gram matrix expansion of `uniformMatrix K + β • (C - uniformMatrix K)` for any
column-stochastic matrix `C` and scalar `β`: the cross terms vanish identically. -/
theorem gram_uniform_add_smul_centered {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin K)) (β : ℝ) :
    (uniformMatrix K + β • (C - uniformMatrix K))ᵀ *
      (uniformMatrix K + β • (C - uniformMatrix K)) =
      uniformMatrix K + β ^ 2 • ((C - uniformMatrix K)ᵀ * (C - uniformMatrix K)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · ext i
    exact Fin.elim0 i
  · have : NeZero K := ⟨hK.ne'⟩
    have hUC : uniformMatrix K * (C - uniformMatrix K) = 0 :=
      uniformMatrix_mul_centered_eq_zero hC
    have hCU : (C - uniformMatrix K)ᵀ * uniformMatrix K = 0 := by
      have ht := congrArg Matrix.transpose hUC
      simpa only [Matrix.transpose_mul, uniformMatrix_transpose, Matrix.transpose_zero] using ht
    rw [Matrix.transpose_add, Matrix.transpose_smul, uniformMatrix_transpose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, uniformMatrix_mul_uniformMatrix, Matrix.mul_smul, hUC,
      smul_zero, add_zero, Matrix.smul_mul, hCU, smul_zero, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, zero_add]

end SandwichAndDecomposition

section SingularValueScaling

private noncomputable def uniformUnitVectorMatrix (K : ℕ) : Matrix (Fin K) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (Real.sqrt (K : ℝ))⁻¹

private lemma uniformUnitVectorMatrix_isOrthonormalCols {K : ℕ} (hK : 1 ≤ K) :
    (uniformUnitVectorMatrix K).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i
  fin_cases j
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [uniformUnitVectorMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← mul_inv, Real.mul_self_sqrt hKpos.le, mul_inv_cancel₀ hKpos.ne']

private lemma uniformUnitVectorMatrix_mul_transpose {K : ℕ} (hK : 1 ≤ K) :
    uniformUnitVectorMatrix K * (uniformUnitVectorMatrix K)ᵀ = uniformMatrix K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  ext i j
  simp only [uniformUnitVectorMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, uniformMatrix_apply]
  rw [← mul_inv, Real.mul_self_sqrt hKpos.le]

private lemma mul_toEuclideanLin_real {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma adjoint_comp_self_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin = (Aᵀ * A).toEuclideanLin := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hconj]
  exact LinearMap.ext fun x ↦ (mul_toEuclideanLin_real Aᵀ A x).symm

private lemma inner_toEuclideanLin_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma exists_centered_eigenvalues_of_mem_doublyStochastic {K : ℕ} (hK : 1 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K)) :
    ∃ (e : OrthonormalBasis (Fin K) ℝ (EuclideanSpace ℝ (Fin K))) (μM : Fin (K - 1) → ℝ),
      Antitone μM ∧ (∀ j, μM j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (β : ℝ) (k : Fin K),
        ((uniformMatrix K + β • (C - uniformMatrix K)).toEuclideanLin.adjoint ∘ₗ
          (uniformMatrix K + β • (C - uniformMatrix K)).toEuclideanLin) (e k) =
          (if hk : k.1 = 0 then (1 : ℝ) else β ^ 2 * μM ⟨k.1 - 1, by omega⟩) • e k := by
  have hC_rc := mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hC
  let q₀ : Matrix (Fin K) (Fin 1) ℝ := uniformUnitVectorMatrix K
  have hq₀_orth : q₀.IsOrthonormalCols := uniformUnitVectorMatrix_isOrthonormalCols hK
  have hq₀_mul_t : q₀ * q₀ᵀ = uniformMatrix K := uniformUnitVectorMatrix_mul_transpose hK
  obtain ⟨q_perp, hqp_orth, hqp_compl, hqp_sum⟩ := Matrix.exists_isOrthonormalCols_compl hq₀_orth
  let C₀ : Matrix (Fin K) (Fin K) ℝ := C - uniformMatrix K
  let M : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ := (C₀ * q_perp)ᵀ * (C₀ * q_perp)
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  let hsymM : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hdim_perp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (K - 1))) = K - 1 := by
    simp [finrank_euclideanSpace]
  let v : OrthonormalBasis (Fin (K - 1)) ℝ (EuclideanSpace ℝ (Fin (K - 1))) :=
    hsymM.eigenvectorBasis hdim_perp
  let μM : Fin (K - 1) → ℝ := hsymM.eigenvalues hdim_perp
  have hU_qp : uniformMatrix K * q_perp = 0 := by
    calc uniformMatrix K * q_perp = (q₀ * q₀ᵀ) * q_perp := by rw [hq₀_mul_t]
      _ = q₀ * (q₀ᵀ * q_perp) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hqp_compl, Matrix.mul_zero]
  have hU_q₀ : uniformMatrix K * q₀ = q₀ := by
    calc uniformMatrix K * q₀ = (q₀ * q₀ᵀ) * q₀ := by rw [hq₀_mul_t]
      _ = q₀ * (q₀ᵀ * q₀) := Matrix.mul_assoc _ _ _
      _ = q₀ := by rw [Matrix.isOrthonormalCols_iff.mp hq₀_orth, Matrix.mul_one]
  have hC₀_qp : C₀ * q_perp = C * q_perp := by
    rw [show C₀ = C - uniformMatrix K from rfl, Matrix.sub_mul, hU_qp, sub_zero]
  have hC₀_q₀ : C₀ * q₀ = 0 := by
    calc C₀ * q₀ = C₀ * (uniformMatrix K * q₀) := by rw [hU_q₀]
      _ = (C₀ * uniformMatrix K) * q₀ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [centered_mul_uniformMatrix_eq_zero hC_rc.1, Matrix.zero_mul]
  have hC₀tC₀_qp : (C₀ᵀ * C₀) * q_perp = q_perp * M := by
    calc (C₀ᵀ * C₀) * q_perp = 1 * ((C₀ᵀ * C₀) * q_perp) := (Matrix.one_mul _).symm
      _ = (q₀ * q₀ᵀ + q_perp * q_perpᵀ) * ((C₀ᵀ * C₀) * q_perp) := by rw [hqp_sum]
      _ = q₀ * ((C₀ * q₀)ᵀ * (C₀ * q_perp)) + q_perp * M := by
          rw [Matrix.add_mul]
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = q_perp * M := by
          rw [hC₀_q₀, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add]
  have hC_spec : Matrix.spectralNorm C ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.l2_opNorm_le_one_of_mem_doublyStochastic hC
  have hμM_bound : ∀ j : Fin (K - 1), μM j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    have hv_norm : ‖v j‖ = 1 := v.orthonormal.1 j
    have hinner_eq : μM j = ‖(C₀ * q_perp).toEuclideanLin (v j)‖ ^ 2 := by
      have h1 : ⟪v j, M.toEuclideanLin (v j)⟫_ℝ = μM j := by
        rw [hsymM.apply_eigenvectorBasis hdim_perp j, inner_smul_right,
          real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]; rfl
      have h2 : ⟪v j, M.toEuclideanLin (v j)⟫_ℝ = ‖(C₀ * q_perp).toEuclideanLin (v j)‖ ^ 2 := by
        rw [show M.toEuclideanLin =
            (C₀ * q_perp).toEuclideanLin.adjoint ∘ₗ (C₀ * q_perp).toEuclideanLin from
            (adjoint_comp_self_toEuclideanLin (C₀ * q_perp)).symm,
          LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      linarith
    have hnorm_le : ‖(C₀ * q_perp).toEuclideanLin (v j)‖ ≤ 1 := by
      rw [hC₀_qp, mul_toEuclideanLin_real]
      calc ‖C.toEuclideanLin (q_perp.toEuclideanLin (v j))‖
          ≤ Matrix.spectralNorm C * ‖q_perp.toEuclideanLin (v j)‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm C _
        _ = Matrix.spectralNorm C * ‖v j‖ := by rw [hqp_orth.norm_toEuclideanLin]
        _ ≤ 1 * 1 := mul_le_mul hC_spec hv_norm.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [hinner_eq]
    exact ⟨sq_nonneg _,
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hnorm_le |>.trans_eq (one_pow 2)⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let bVec : Fin K → EuclideanSpace ℝ (Fin K) := fun k ↦
    if hk : k.1 = 0 then q₀.toEuclideanLin e₀ else q_perp.toEuclideanLin (v ⟨k.1 - 1, by omega⟩)
  have hbVec_orth : Orthonormal ℝ bVec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp only [bVec, hj, ↓reduceDIte, hij, ↓reduceIte, real_inner_self_eq_norm_sq,
        hq₀_orth.norm_toEuclideanLin, he₀_norm, one_pow]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [bVec, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      rw [inner_toEuclideanLin_real, ← mul_toEuclideanLin_real, hqp_compl, map_zero,
        LinearMap.zero_apply, inner_zero_right]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [bVec, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      rw [real_inner_comm, inner_toEuclideanLin_real, ← mul_toEuclideanLin_real, hqp_compl,
        map_zero, LinearMap.zero_apply, inner_zero_right]
    · simp only [bVec, hi, hj, ↓reduceDIte]
      rw [inner_toEuclideanLin_real, ← mul_toEuclideanLin_real,
        Matrix.isOrthonormalCols_iff.mp hqp_orth,
        show (1 : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ).toEuclideanLin = LinearMap.id from
          LinearMap.ext fun x ↦ by ext a; exact congrFun (Matrix.one_mulVec x.ofLp) a,
        LinearMap.id_apply, orthonormal_iff_ite.mp v.orthonormal]
      have hiff : (⟨i.1 - 1, by omega⟩ : Fin (K - 1)) = ⟨j.1 - 1, by omega⟩ ↔ i = j := by
        rw [Fin.ext_iff, Fin.ext_iff]
        dsimp only
        omega
      simp only [hiff]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bVec) :=
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hbVec_orth.linearIndependent).trans
        (by simp [finrank_euclideanSpace]))).ge
  let e : OrthonormalBasis (Fin K) ℝ (EuclideanSpace ℝ (Fin K)) :=
    OrthonormalBasis.mk hbVec_orth hspan
  refine ⟨e, μM, hsymM.eigenvalues_antitone hdim_perp, hμM_bound, fun β k ↦ ?_⟩
  rw [adjoint_comp_self_toEuclideanLin, gram_uniform_add_smul_centered hC_rc.2 β]
  have hek : e k = bVec k := congrFun (OrthonormalBasis.coe_mk hbVec_orth hspan) k
  rw [hek]
  by_cases hk : k.1 = 0
  · simp only [bVec, hk, ↓reduceDIte, one_smul]
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, ← mul_toEuclideanLin_real,
      hU_q₀, ← mul_toEuclideanLin_real,
      show (C₀ᵀ * C₀) * q₀ = 0 by rw [Matrix.mul_assoc, hC₀_q₀, Matrix.mul_zero],
      map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  · simp only [bVec, hk, ↓reduceDIte]
    let j' : Fin (K - 1) := ⟨k.1 - 1, by omega⟩
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, ← mul_toEuclideanLin_real,
      hU_qp, map_zero, LinearMap.zero_apply, zero_add, ← mul_toEuclideanLin_real, hC₀tC₀_qp,
      mul_toEuclideanLin_real, hsymM.apply_eigenvectorBasis hdim_perp j', map_smul, smul_smul]; rfl

/-- For `1 ≤ K`, `C ∈ doublyStochastic ℝ (Fin K)`, and `|β| ≤ 1`, the largest singular value of
`uniformMatrix K + β • (C - uniformMatrix K)` equals `1`. -/
theorem singularValue_zero_uniform_add_smul_centered {K : ℕ} (hK : 1 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K))
    {β : ℝ} (hβ : |β| ≤ 1) :
    (uniformMatrix K + β • (C - uniformMatrix K)).singularValue 0 = 1 := by
  obtain ⟨e, μM, hanti, hbound, he⟩ := exists_centered_eigenvalues_of_mem_doublyStochastic hK hC
  let μ : Fin K → ℝ := fun k ↦
    if hk : k.1 = 0 then (1 : ℝ) else β ^ 2 * μM ⟨k.1 - 1, by omega⟩
  have hβ_sq : β ^ 2 ≤ 1 := by
    have h1 : |β| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg β) hβ 2
    simpa only [sq_abs, one_pow] using h1
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · simp [μ, hi, hj]
      · simp only [μ, hi, hj, ↓reduceDIte]
        have hb := hbound ⟨j.1 - 1, by omega⟩
        exact (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg β)).trans (by linarith)
    · have hj : j.1 ≠ 0 := by
        have hij' : i.1 ≤ j.1 := hij
        omega
      simp only [μ, hi, hj, ↓reduceDIte]
      exact mul_le_mul_of_nonneg_left
        (hanti (Fin.mk_le_mk.mpr (by have hij' : i.1 ≤ j.1 := hij; omega))) (sq_nonneg β)
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (uniformMatrix K + β • (C - uniformMatrix K)).toEuclideanLin e hμ_anti (he β) ⟨0, hK⟩
  rw [← Matrix.singularValue_def] at hsq
  simp only [μ, ↓reduceDIte] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right (by
    linarith [Matrix.singularValue_nonneg (uniformMatrix K + β • (C - uniformMatrix K)) 0])

/-- Every `K × K` doubly stochastic matrix with `1 ≤ K` has largest singular value `1`. -/
theorem singularValue_zero_of_mem_doublyStochastic {K : ℕ} (hK : 1 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K)) :
    C.singularValue 0 = 1 := by
  have hC_eq : uniformMatrix K + (1 : ℝ) • (C - uniformMatrix K) = C := by
    rw [one_smul, add_sub_cancel]
  simpa only [hC_eq] using
    singularValue_zero_uniform_add_smul_centered hK hC (by norm_num : |(1 : ℝ)| ≤ 1)

/-- For `1 ≤ K`, `C ∈ doublyStochastic ℝ (Fin K)`, `|β| ≤ 1`, and `1 ≤ k`, every secondary
singular value of `uniformMatrix K + β • (C - uniformMatrix K)` scales as
`|β| * C.singularValue k`. -/
theorem singularValue_uniform_add_smul_centered {K : ℕ} (hK : 1 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K))
    {β : ℝ} (hβ : |β| ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (uniformMatrix K + β • (C - uniformMatrix K)).singularValue k =
      |β| * C.singularValue k := by
  rcases lt_or_ge k K with hkK | hkK
  · obtain ⟨e, μM, hanti, hbound, he⟩ := exists_centered_eigenvalues_of_mem_doublyStochastic hK hC
    let μ : ℝ → Fin K → ℝ := fun t j ↦
      if hj : j.1 = 0 then (1 : ℝ) else t ^ 2 * μM ⟨j.1 - 1, by omega⟩
    have hanti_of : ∀ {t : ℝ}, |t| ≤ 1 → Antitone (μ t) := fun {t} ht i j hij ↦ by
      have ht_sq : t ^ 2 ≤ 1 := by
        have h1 : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
        simpa only [sq_abs, one_pow] using h1
      by_cases hi : i.1 = 0
      · by_cases hj : j.1 = 0
        · simp [μ, hi, hj]
        · simp only [μ, hi, hj, ↓reduceDIte]
          have hb := hbound ⟨j.1 - 1, by omega⟩
          exact (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg t)).trans (by linarith)
      · have hj : j.1 ≠ 0 := by
          have hij' : i.1 ≤ j.1 := hij
          omega
        simp only [μ, hi, hj, ↓reduceDIte]
        exact mul_le_mul_of_nonneg_left
          (hanti (Fin.mk_le_mk.mpr (by have hij' : i.1 ≤ j.1 := hij; omega))) (sq_nonneg t)
    have hsq_β := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (uniformMatrix K + β • (C - uniformMatrix K)).toEuclideanLin e (hanti_of hβ) (he β)
      ⟨k, hkK⟩
    have hsq_1 := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (uniformMatrix K + (1 : ℝ) • (C - uniformMatrix K)).toEuclideanLin e
      (hanti_of (by norm_num : |(1 : ℝ)| ≤ 1)) (he 1) ⟨k, hkK⟩
    rw [← Matrix.singularValue_def] at hsq_β hsq_1
    rw [one_smul, add_sub_cancel] at hsq_1
    have hk0 : (⟨k, hkK⟩ : Fin K).1 ≠ 0 := by
      dsimp only
      omega
    simp only [μ, hk0, ↓reduceDIte, one_pow, one_mul] at hsq_β hsq_1
    have hsq_eq :
        (uniformMatrix K + β • (C - uniformMatrix K)).singularValue k ^ 2 =
          (|β| * C.singularValue k) ^ 2 := by
      rw [hsq_β, ← hsq_1, mul_pow, sq_abs]
    exact (sq_eq_sq₀ (Matrix.singularValue_nonneg _ _)
      (mul_nonneg (abs_nonneg _) (Matrix.singularValue_nonneg _ _))).mp hsq_eq
  · have hr1 : (uniformMatrix K + β • (C - uniformMatrix K)).rank ≤ k :=
      (Matrix.rank_le_card_height _).trans (by simpa using hkK)
    have hr2 : C.rank ≤ k := (Matrix.rank_le_card_height C).trans (by simpa using hkK)
    rw [Matrix.singularValue_eq_zero_of_rank_le hr1,
      Matrix.singularValue_eq_zero_of_rank_le hr2, mul_zero]

private lemma abs_slnContraction_le_one {K : ℕ} (hK : 2 ≤ K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |1 - p * (K : ℝ) / ((K : ℝ) - 1)| ≤ 1 := by
  have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hfrac_nn : 0 ≤ p * (K : ℝ) / ((K : ℝ) - 1) :=
    div_nonneg (mul_nonneg hp.1 (by positivity)) hK1_pos.le
  have hfrac_le : p * (K : ℝ) / ((K : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hK1_pos]
    have hpK : p * (K : ℝ) ≤ 1 * (K : ℝ) := mul_le_mul_of_nonneg_right hp.2 (by positivity)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Under SLN with `2 ≤ K`, `C ∈ doublyStochastic ℝ (Fin K)`, and `p ∈ Set.Icc (0 : ℝ) 1`, the
dominant singular value of `(slnMatrix K p)ᵀ * C * slnMatrix K p` equals `1`. -/
theorem singularValue_zero_sln_sandwich {K : ℕ} (hK : 2 ≤ K) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ doublyStochastic ℝ (Fin K)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((slnMatrix K p)ᵀ * C * slnMatrix K p).singularValue 0 = 1 := by
  let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
  have hα_sq : |α ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg α)]
    have h1 : |α| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg α) (abs_slnContraction_le_one hK hp) 2
    simpa only [sq_abs, one_pow] using h1
  rw [sln_sandwich_eq_uniform_add_smul_centered hK hC p]
  exact singularValue_zero_uniform_add_smul_centered (by omega) hC hα_sq

/-- Under SLN with `2 ≤ K`, `C ∈ doublyStochastic ℝ (Fin K)`, and `p ∈ Set.Icc (0 : ℝ) 1`, all
secondary singular values (`1 ≤ k`) of `(slnMatrix K p)ᵀ * C * slnMatrix K p` scale as
`α ^ 2 * C.singularValue k`, where `α := 1 - p * K / (K - 1)`. -/
theorem singularValue_sln_sandwich {K : ℕ} (hK : 2 ≤ K) {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C ∈ doublyStochastic ℝ (Fin K)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
    ((slnMatrix K p)ᵀ * C * slnMatrix K p).singularValue k = α ^ 2 * C.singularValue k := by
  intro α
  have hα_sq : |α ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg α)]
    have h1 : |α| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg α) (abs_slnContraction_le_one hK hp) 2
    simpa only [sq_abs, one_pow] using h1
  rw [sln_sandwich_eq_uniform_add_smul_centered hK hC p,
    singularValue_uniform_add_smul_centered (by omega) hC hα_sq hk,
    abs_of_nonneg (sq_nonneg α)]

end SingularValueScaling

end Papers.arxiv_2610_22998
