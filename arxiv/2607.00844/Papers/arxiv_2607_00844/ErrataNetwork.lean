module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.Defs
public import Papers.arxiv_2607_00844.ExamplesNetwork
public import Papers.arxiv_2607_00844.NetworkKronecker

import PaperLib.Analysis.Matrix.SubmatrixNorms
import Papers.arxiv_2607_00844.MatrixTools
import Papers.arxiv_2607_00844.SingularValueTools
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Source Discrepancy Counterexamples for Network Example (`arXiv:2607.00844v1`, Section 6.2 &
Appendix I)

This module formalizes standard-Lean-axioms disproofs of the repairable numerical, horizon, and
indexing discrepancies in Example 2 (`examples.tex:245-274`) and
Appendix I (`appendix.tex:563`):

1. **`examples.tex:245-252` (`α_true` membership)**:
   `erratum_ex2_alpha_true_not_mem`: `‖ex2AlphaTrue‖² = 417 / 10000 > 1 / 100`, so
   `(ex2A ex2AlphaTrue, ex2B ex2BetaTrue) ∉ ex2SingleSigmaPk` and for every `N > 0`,
   `(ex2NetworkA N ex2AlphaTrue, ex2NetworkB N ex2BetaTrue) ∉ ex2NetworkSigmaPk N`.
2. **`examples.tex:258` (Kronecker singular-value indexing for `N ≥ 2`)**:
   `erratum_ex2_sigma_eq_false`: `(MA (ex2A 0) 3).singularValue 1 <
   (MA (ex2A 0) 3).singularValue 0`, so for every `N ≥ 2` (in particular `N = 2, 1000`),
   `(MA (ex2NetworkA N 0) 3).singularValue 1 = (MA (ex2A 0) 3).singularValue 0 ≠
   (MA (ex2A 0) 3).singularValue 1`.
3. **`appendix.tex:563` (`σ_{n+m}(M_{A,B}^{(k)}) ≥ γ_pk` when `k < n`, `N ≥ 2`)**:
   `erratum_appendix_563_N2` and `erratum_appendix_563_network`: for every `N ≥ 2`,
   `(MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3).singularValue (5 * N - 1) ≤ 15 / 1000 < 1 / 53 ≤
   gammaPk (ex2NetworkSigmaPk N)`.
4. **`examples.tex:260-274` (impossibility at `T = 11` for `N ≥ 2`)**:
   `erratum_ex2_network_T11_impossible`: for `N ≥ 2` and every `u : Fin 11 → (Fin N × Fin 2) → ℝ`,
   `¬ IsPE u 4` and `(MAB ... * DA ... * hankelH u 4).singularValue (5 * N - 1) = 0`.
5. **`examples.tex:267, 272` (`fmincon` bounds and `N = 1, T = 11` threshold)**:
   `erratum_ex2_fmincon_bounds`: `128.8164 < ex2DPk N` (`N ≥ 1`),
   `gammaPk ex2SingleSigmaPk ≤ 0.014084 < 0.0141`, `gammaPk (ex2NetworkSigmaPk 1) ≤ 0.014084`,
   `1.9177 < ex2MuPk N` (`N ≥ 1`), the `N = 1, T = 11` threshold strictly exceeds `314.9665`,
   and for all `N ≥ 2` (in particular `N = 1000`),
   `0.0141 < 1 / 53 ≤ gammaPk (ex2NetworkSigmaPk N)`.
-/

public section

open scoped ENNReal InnerProductSpace Kronecker Matrix Pointwise

namespace Papers.arxiv_2607_00844

section SharedNormBounds

private lemma singularValue_zero_ge_of_transpose_mulVec {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) (u : p → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : 0 < euclidNorm u) (hle : c ^ 2 * euclidNorm u ^ 2 ≤ euclidNorm (Mᵀ *ᵥ u) ^ 2) :
    c ≤ M.singularValue 0 := by
  classical
  have h1 : c * euclidNorm u ≤ euclidNorm (Mᵀ *ᵥ u) := by
    refine (sq_le_sq₀ (mul_nonneg hc (euclidNorm_nonneg _)) (euclidNorm_nonneg _)).mp ?_
    rw [mul_pow]
    exact hle
  have h2 : euclidNorm (Mᵀ *ᵥ u) ≤ M.singularValue 0 * euclidNorm u := by
    calc euclidNorm (Mᵀ *ᵥ u)
        ≤ Matrix.spectralNorm Mᵀ * euclidNorm u := euclidNorm_mulVec_le Mᵀ u
      _ = M.singularValue 0 * euclidNorm u := by
          rw [← Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_transpose]
  exact le_of_mul_le_mul_right (h1.trans h2) hu

private lemma singularValue_row_le_of_transpose_mulVec {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) (u : p → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : 0 < euclidNorm u) (hle : euclidNorm (Mᵀ *ᵥ u) ^ 2 ≤ c ^ 2 * euclidNorm u ^ 2) :
    M.singularValue (Fintype.card p - 1) ≤ c := by
  classical
  have hmin := Matrix.minSingularValue_mul_norm_le Mᵀ (WithLp.toLp 2 u)
  rw [minSingularValue_eq_singularValue, Matrix.singularValue_transpose,
    ← euclidNorm_eq_norm_toLp] at hmin
  have hrm : ‖Mᵀ.toEuclideanLin (WithLp.toLp 2 u)‖ = euclidNorm (Mᵀ *ᵥ u) :=
    (euclidNorm_eq_norm_toLp (Mᵀ *ᵥ u)).symm
  rw [hrm] at hmin
  have h2 : euclidNorm (Mᵀ *ᵥ u) ≤ c * euclidNorm u := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg hc (euclidNorm_nonneg _))).mp ?_
    rw [mul_pow]
    exact hle
  exact le_of_mul_le_mul_right (hmin.trans h2) hu

private lemma spectralNorm_ge_of_mulVec {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) (v : q → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hv : 0 < euclidNorm v) (hle : c ^ 2 * euclidNorm v ^ 2 ≤ euclidNorm (M *ᵥ v) ^ 2) :
    c ≤ Matrix.spectralNorm M := by
  have h1 : c * euclidNorm v ≤ euclidNorm (M *ᵥ v) := by
    refine (sq_le_sq₀ (mul_nonneg hc (euclidNorm_nonneg _)) (euclidNorm_nonneg _)).mp ?_
    rw [mul_pow]
    exact hle
  exact le_of_mul_le_mul_right (h1.trans (euclidNorm_mulVec_le M v)) hv

end SharedNormBounds

/-! ### 1. `α_true` Membership Discrepancy (`examples.tex:245-252`) -/

section AlphaTrueErratum

/-- **Erratum (`examples.tex:245-252`, `arXiv:2607.00844v1`)**:
`‖ex2AlphaTrue‖² = 417 / 10000 > 1 / 100`, so `(ex2A ex2AlphaTrue, ex2B ex2BetaTrue)` does not
belong to `ex2SingleSigmaPk`, and for every `N > 0` `(ex2NetworkA N ex2AlphaTrue,
ex2NetworkB N ex2BetaTrue)` does not belong to `ex2NetworkSigmaPk N`. -/
theorem erratum_ex2_alpha_true_not_mem :
    euclidNorm ex2AlphaTrue ^ 2 = 417 / 10000 ∧
      1 / 10 < euclidNorm ex2AlphaTrue ∧
      (ex2A ex2AlphaTrue, ex2B ex2BetaTrue) ∉ ex2SingleSigmaPk ∧
      ∀ {N : ℕ}, 0 < N →
        (ex2NetworkA N ex2AlphaTrue, ex2NetworkB N ex2BetaTrue) ∉ ex2NetworkSigmaPk N := by
  have hsq : euclidNorm ex2AlphaTrue ^ 2 = 417 / 10000 := by
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three, ex2AlphaTrue_def]
    norm_num
  have hgt : 1 / 10 < euclidNorm ex2AlphaTrue := by
    refine (sq_lt_sq₀ (by norm_num) (euclidNorm_nonneg _)).mp ?_
    rw [hsq]
    norm_num
  have hnot_single : (ex2A ex2AlphaTrue, ex2B ex2BetaTrue) ∉ ex2SingleSigmaPk := by
    rw [ex2SingleSigmaPk_def]
    rintro ⟨α, _, hα, _, hpair⟩
    have hA : ex2A ex2AlphaTrue = ex2A α := congrArg Prod.fst hpair
    have ha_eq : ex2AlphaTrue = α := by
      have h0 : ex2AlphaTrue 0 = α 0 := by simpa [ex2A_def] using congrFun (congrFun hA 2) 0
      have h1 : ex2AlphaTrue 1 = α 1 := by simpa [ex2A_def] using congrFun (congrFun hA 2) 1
      have h2 : ex2AlphaTrue 2 = α 2 := by
        have h := congrFun (congrFun hA 2) 2
        simp [ex2A_def] at h
        linarith
      ext j; fin_cases j <;> simp [h0, h1, h2]
    rw [← ha_eq] at hα
    linarith
  refine ⟨hsq, hgt, hnot_single, ?_⟩
  intro N hN
  rw [ex2NetworkSigmaPk_def]
  rintro ⟨α, _, hα, _, hpair⟩
  have hA : ex2NetworkA N ex2AlphaTrue = ex2NetworkA N α := congrArg Prod.fst hpair
  have ha_eq : ex2AlphaTrue = α := by
    have h0 : ex2AlphaTrue 0 = α 0 := by
      simpa [ex2NetworkA_def, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, ex2A_def] using
        congrFun (congrFun hA (⟨0, hN⟩, 2)) (⟨0, hN⟩, 0)
    have h1 : ex2AlphaTrue 1 = α 1 := by
      simpa [ex2NetworkA_def, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, ex2A_def] using
        congrFun (congrFun hA (⟨0, hN⟩, 2)) (⟨0, hN⟩, 1)
    have h2 : ex2AlphaTrue 2 = α 2 := by
      have h := congrFun (congrFun hA (⟨0, hN⟩, 2)) (⟨0, hN⟩, 2)
      simp [ex2NetworkA_def, Matrix.one_apply_eq, one_mul, ex2A_def] at h
      linarith
    ext j; fin_cases j <;> simp [h0, h1, h2]
  rw [← ha_eq] at hα
  linarith

end AlphaTrueErratum

/-! ### 2. Kronecker Singular-Value Indexing for `N ≥ 2` (`examples.tex:258`) -/

section SigmaIndexErratum

private lemma ma_ex2A_zero_transpose_mulVec_sq (y : Fin 3 ⊕ Fin 3 → ℝ) :
    let y0 : ℝ := y (Sum.inl 0)
    let y1 : ℝ := y (Sum.inl 1)
    let y2 : ℝ := y (Sum.inl 2)
    euclidNorm ((MA (ex2A 0) 3)ᵀ *ᵥ y) ^ 2 =
      (y (Sum.inr 0) ^ 2 + y (Sum.inr 1) ^ 2 + y (Sum.inr 2) ^ 2) +
        ((300050001 / 100000000) * y0 ^ 2 + (15001 / 250000) * y0 * y1 +
          (30005 / 10000) * y1 ^ 2 +
          (1 / 5000 * y0 * y2 + 3 / 50 * y1 * y2 + 3 * y2 ^ 2)) := by
  intro y0 y1 y2
  have hA2 : ex2A 0 ^ 2 = Matrix.of ![![1, 1 / 50, 1 / 10000], ![0, 1, 1 / 50], ![0, 0, 1]] := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex2A_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have h0c : ∀ c : Fin 3, ((MA (ex2A 0) 3)ᵀ *ᵥ y) (0, c) = y (Sum.inr c) := fun c ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hL : (∑ i : Fin 3, (MA (ex2A 0) 3)ᵀ (0, c) (Sum.inl i) * y (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.transpose_apply]
    have hR : (∑ b : Fin 3, (MA (ex2A 0) 3)ᵀ (0, c) (Sum.inr b) * y (Sum.inr b)) =
        y (Sum.inr c) := by
      rw [Finset.sum_eq_single c]
      · simp [Matrix.transpose_apply]
      · intro b _ hbc; simp [Matrix.transpose_apply, Matrix.one_apply_ne hbc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, zero_add, hR]
  have h1c : ∀ c : Fin 3, ((MA (ex2A 0) 3)ᵀ *ᵥ y) (1, c) = y (Sum.inl c) := fun c ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : (∑ b : Fin 3, (MA (ex2A 0) 3)ᵀ (1, c) (Sum.inr b) * y (Sum.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.transpose_apply]
    rw [hR, add_zero, Finset.sum_eq_single c]
    · simp [Matrix.transpose_apply]
    · intro i _ hic; simp [Matrix.transpose_apply, Matrix.one_apply_ne hic]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h20 : ((MA (ex2A 0) 3)ᵀ *ᵥ y) (2, 0) = y0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      ex2A_def, Fin.sum_univ_three, y0]
  have h21 : ((MA (ex2A 0) 3)ᵀ *ᵥ y) (2, 1) = (1 / 100) * y0 + y1 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      ex2A_def, Fin.sum_univ_three, y0, y1]
  have h22 : ((MA (ex2A 0) 3)ᵀ *ᵥ y) (2, 2) = (1 / 100) * y1 + y2 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      ex2A_def, Fin.sum_univ_three, y1, y2]
  have h30 : ((MA (ex2A 0) 3)ᵀ *ᵥ y) (3, 0) = y0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      hA2, Fin.sum_univ_three, y0]
  have h31 : ((MA (ex2A 0) 3)ᵀ *ᵥ y) (3, 1) = (1 / 50) * y0 + y1 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      hA2, Fin.sum_univ_three, y0, y1]
  have h32 : ((MA (ex2A 0) 3)ᵀ *ᵥ y) (3, 2) = (1 / 10000) * y0 + (1 / 50) * y1 + y2 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      hA2, Fin.sum_univ_three, y0, y1, y2]
  rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_three]
  rw [h0c 0, h0c 1, h0c 2, h1c 0, h1c 1, h1c 2, h20, h21, h22, h30, h31, h32]
  dsimp only [y0, y1, y2]
  ring

private lemma ma_ex2A_zero_singularValue_one_lt_zero :
    (MA (ex2A 0) 3).singularValue 1 < (MA (ex2A 0) 3).singularValue 0 := by
  let M := MA (ex2A 0) 3
  have h0_ge : 304 / 100 ≤ M.singularValue 0 ^ 2 := by
    let u : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![1, 1, 1] 0
    have hu_sq : euclidNorm u ^ 2 = 3 := by
      simp [euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, u]
      norm_num
    have hu_pos : 0 < euclidNorm u := by
      rw [euclidNorm_def]
      refine Real.sqrt_pos.mpr ?_
      rw [← euclidNorm_sq, hu_sq]
      norm_num
    have hmul : 304 / 100 * euclidNorm u ^ 2 ≤ euclidNorm (Mᵀ *ᵥ u) ^ 2 := by
      rw [hu_sq, ma_ex2A_zero_transpose_mulVec_sq]
      simp [u]
      norm_num
    have hge := singularValue_zero_ge_of_transpose_mulVec M u
      (Real.sqrt_nonneg (304 / 100)) hu_pos (by
        rw [Real.sq_sqrt (by norm_num)]
        exact hmul)
    calc (304 / 100 : ℝ) = Real.sqrt (304 / 100) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ M.singularValue 0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
  have h1_le : M.singularValue 1 ^ 2 ≤ 3002 / 1000 := by
    let T : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4 × Fin 3) :=
      Mᵀ.toEuclideanLin
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) = 6 := by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))) := ⟨0, by rw [hfin]; decide⟩
    let i1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))) := ⟨1, by rw [hfin]; decide⟩
    let v0 := T.rightSingularBasis i0
    let v1 := T.rightSingularBasis i1
    let x0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := WithLp.toLp 2 (Sum.elim ![1, 1, 1] 0)
    let c0 : ℝ := ⟪x0, v0⟫_ℝ
    let c1 : ℝ := ⟪x0, v1⟫_ℝ
    let w : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
      if c0 = 0 ∧ c1 = 0 then v1 else c1 • v0 - c0 • v1
    let S := T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ 1}
    have hw_mem : w ∈ S := by
      have hm0 : v0 ∈ S := T.rightSingularBasis.mem_spanIndices_of_mem (by simp [i0])
      have hm1 : v1 ∈ S := T.rightSingularBasis.mem_spanIndices_of_mem (by simp [i1])
      dsimp only [w]
      split_ifs
      · exact hm1
      · exact S.sub_mem (S.smul_mem c1 hm0) (S.smul_mem c0 hm1)
    have hw_ne : w ≠ 0 := by
      dsimp only [w]
      split_ifs with h0
      · exact T.rightSingularBasis.orthonormal.ne_zero i1
      · intro hzero
        have hi01 : i0 ≠ i1 := by
          intro heq
          have := congrArg Fin.val heq
          simp [i0, i1] at this
        have hor := (orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal)
        have hdot0 : ⟪v0, c1 • v0 - c0 • v1⟫_ℝ = c1 := by
          rw [inner_sub_right, inner_smul_right, inner_smul_right, hor i0 i0, hor i0 i1]
          simp [hi01]
        have hdot1 : ⟪v1, c1 • v0 - c0 • v1⟫_ℝ = -c0 := by
          rw [inner_sub_right, inner_smul_right, inner_smul_right, hor i1 i0, hor i1 i1]
          simp [hi01.symm]
        rw [hzero, inner_zero_right] at hdot0 hdot1
        exact h0 ⟨by linarith, hdot0.symm⟩
    have hw_ortho : ⟪x0, w⟫_ℝ = 0 := by
      dsimp only [w]
      split_ifs with h0
      · exact h0.2
      · rw [inner_sub_right, inner_smul_right, inner_smul_right]
        change c1 * c0 - c0 * c1 = 0
        ring
    have hw_sum0 : w.ofLp (Sum.inl 0) + w.ofLp (Sum.inl 1) + w.ofLp (Sum.inl 2) = 0 := by
      have hi : ⟪x0, w⟫_ℝ = w.ofLp (Sum.inl 0) + w.ofLp (Sum.inl 1) + w.ofLp (Sum.inl 2) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [x0]
      rw [← hi, hw_ortho]
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hmul := T.singularValues_mul_norm_le_norm_apply hw_mem
    have hsq_sv : T.singularValues 1 ^ 2 * ‖w‖ ^ 2 ≤ ‖T w‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (mul_nonneg (T.singularValues_nonneg 1) (norm_nonneg w)) hmul 2
      simpa only [mul_pow] using h2
    have h_quad : ‖T w‖ ^ 2 ≤ (3002 / 1000 : ℝ) * ‖w‖ ^ 2 := by
      have hw_e : ‖w‖ = euclidNorm w.ofLp := (euclidNorm_eq_norm_toLp w.ofLp).symm
      have hTw_e : ‖T w‖ = euclidNorm (Mᵀ *ᵥ w.ofLp) :=
        (euclidNorm_eq_norm_toLp (Mᵀ *ᵥ w.ofLp)).symm
      rw [hw_e, hTw_e, ma_ex2A_zero_transpose_mulVec_sq]
      have hnorm_w : euclidNorm w.ofLp ^ 2 =
          (w.ofLp (Sum.inl 0) ^ 2 + w.ofLp (Sum.inl 1) ^ 2 + w.ofLp (Sum.inl 2) ^ 2) +
            (w.ofLp (Sum.inr 0) ^ 2 + w.ofLp (Sum.inr 1) ^ 2 + w.ofLp (Sum.inr 2) ^ 2) := by
        rw [euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
        ring
      rw [hnorm_w]
      have hz2 : w.ofLp (Sum.inl 2) = -(w.ofLp (Sum.inl 0) + w.ofLp (Sum.inl 1)) := by linarith
      let z0 : ℝ := w.ofLp (Sum.inl 0)
      let z1 : ℝ := w.ofLp (Sum.inl 1)
      let r0 : ℝ := w.ofLp (Sum.inr 0)
      let r1 : ℝ := w.ofLp (Sum.inr 1)
      let r2 : ℝ := w.ofLp (Sum.inr 2)
      change (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) +
          ((300050001 / 100000000) * z0 ^ 2 + (15001 / 250000) * z0 * z1 +
            (30005 / 10000) * z1 ^ 2 +
            (1 / 5000 * z0 * w.ofLp (Sum.inl 2) + 3 / 50 * z1 * w.ofLp (Sum.inl 2) +
              3 * w.ofLp (Sum.inl 2) ^ 2)) ≤
        3002 / 1000 * ((z0 ^ 2 + z1 ^ 2 + w.ofLp (Sum.inl 2) ^ 2) + (r0 ^ 2 + r1 ^ 2 + r2 ^ 2))
      rw [hz2]
      have hsos : (3002 / 1000 : ℝ) *
            ((z0 ^ 2 + z1 ^ 2 + (-(z0 + z1)) ^ 2) + (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)) -
          ((r0 ^ 2 + r1 ^ 2 + r2 ^ 2) +
            ((300050001 / 100000000) * z0 ^ 2 + (15001 / 250000) * z0 * z1 +
              (30005 / 10000) * z1 ^ 2 +
              (1 / 5000 * z0 * -(z0 + z1) + 3 / 50 * z1 * -(z0 + z1) +
                3 * (-(z0 + z1)) ^ 2))) =
          (2002 / 1000 : ℝ) * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) +
            (369999 / 100000000 : ℝ) * (z0 + (209800 / 369999 : ℝ) * z1) ^ 2 +
            (230547761 / 3699990000 : ℝ) * z1 ^ 2 := by
        ring
      have hnn : 0 ≤ (2002 / 1000 : ℝ) * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) +
          (369999 / 100000000 : ℝ) * (z0 + (209800 / 369999 : ℝ) * z1) ^ 2 +
          (230547761 / 3699990000 : ℝ) * z1 ^ 2 := by
        positivity
      linarith
    have hdiv : T.singularValues 1 ^ 2 ≤ 3002 / 1000 :=
      le_of_mul_le_mul_right (hsq_sv.trans h_quad) (pow_pos hw_norm_pos 2)
    rwa [← Matrix.singularValue_def, Matrix.singularValue_transpose] at hdiv
  have hsq_lt : M.singularValue 1 ^ 2 < M.singularValue 0 ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (Matrix.singularValue_nonneg _ _) hsq_lt

/-- **Erratum (`examples.tex:258`, `arXiv:2607.00844v1`)**:
For every `N ≥ 2`, `(MA (ex2NetworkA N 0) 3).singularValue 1 = (MA (ex2A 0) 3).singularValue 0 ≠
(MA (ex2A 0) 3).singularValue 1`, refuting `σ_i(M_A^{(3)}) = σ_i(M_{A(α)}^{(3)})` as written. -/
theorem erratum_ex2_sigma_eq_false :
    (MA (ex2A 0) 3).singularValue 1 < (MA (ex2A 0) 3).singularValue 0 ∧
      (∀ {N : ℕ}, 2 ≤ N →
        (MA (ex2NetworkA N 0) 3).singularValue 1 = (MA (ex2A 0) 3).singularValue 0 ∧
          (MA (ex2NetworkA N 0) 3).singularValue 1 ≠ (MA (ex2A 0) 3).singularValue 1) ∧
      (MAB (ex2NetworkA 2 0) (ex2NetworkB 2 0) 3).singularValue 1 =
        (MAB (ex2A 0) (ex2B 0) 3).singularValue 0 := by
  have hlt := ma_ex2A_zero_singularValue_one_lt_zero
  refine ⟨hlt, ?_, ?_⟩
  · intro N hN
    have heq : (MA (ex2NetworkA N 0) 3).singularValue 1 = (MA (ex2A 0) 3).singularValue 0 := by
      rw [singularValue_MA_ex2NetworkA (by omega), Nat.div_eq_of_lt (by omega)]
    exact ⟨heq, fun h ↦ hlt.ne' (heq.symm.trans h)⟩
  · rw [singularValue_MAB_ex2Network (by decide)]

end SigmaIndexErratum

/-! ### 3. Controllability Lower Bound Gap When `k < n` (`appendix.tex:563`, `N = 2`) -/

section Appendix563Erratum

private lemma ex2A_mulVec_interval {α : Fin 3 → ℝ} (hα : euclidNorm α ≤ 1 / 10)
    (v : Fin 3 → ℝ) {lo0 hi0 lo1 hi1 b2 : ℝ}
    (hv0 : lo0 ≤ v 0 ∧ v 0 ≤ hi0) (hv1 : lo1 ≤ v 1 ∧ v 1 ≤ hi1) (hv2 : |v 2| ≤ b2) :
    let w := ex2A α *ᵥ v
    lo0 + (1 / 100) * lo1 ≤ w 0 ∧ w 0 ≤ hi0 + (1 / 100) * hi1 ∧
      lo1 - (1 / 100) * b2 ≤ w 1 ∧ w 1 ≤ hi1 + (1 / 100) * b2 ∧
      |w 2| ≤ (1 / 10) * max |lo0| |hi0| + (1 / 10) * max |lo1| |hi1| + (11 / 10) * b2 := by
  have ha0 : |α 0| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 0
  have ha1 : |α 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 1
  have ha2 : |α 2| ≤ 1 / 10 := abs_coord_le_euclidNorm hα 2
  obtain ⟨_, _⟩ := abs_le.mp ha2
  have hv0_abs : |v 0| ≤ max |lo0| |hi0| := by
    rcases le_total 0 (v 0) with hv | hv
    · rw [abs_of_nonneg hv]; exact hv0.2.trans ((le_abs_self hi0).trans (le_max_right _ _))
    · rw [abs_of_nonpos hv]
      exact (neg_le_neg hv0.1).trans ((neg_le_abs lo0).trans (le_max_left _ _))
  have hv1_abs : |v 1| ≤ max |lo1| |hi1| := by
    rcases le_total 0 (v 1) with hv | hv
    · rw [abs_of_nonneg hv]; exact hv1.2.trans ((le_abs_self hi1).trans (le_max_right _ _))
    · rw [abs_of_nonpos hv]
      exact (neg_le_neg hv1.1).trans ((neg_le_abs lo1).trans (le_max_left _ _))
  obtain ⟨_, _⟩ := abs_le.mp hv2
  have hw0 : (ex2A α *ᵥ v) 0 = v 0 + (1 / 100) * v 1 := by
    simp [ex2A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw1 : (ex2A α *ᵥ v) 1 = v 1 + (1 / 100) * v 2 := by
    simp [ex2A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw2 : (ex2A α *ᵥ v) 2 = α 0 * v 0 + α 1 * v 1 + (1 + α 2) * v 2 := by
    simp [ex2A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hp0 : |α 0 * v 0| ≤ (1 / 10) * max |lo0| |hi0| := by
    rw [abs_mul]; exact mul_le_mul ha0 hv0_abs (abs_nonneg _) (by norm_num)
  have hp1 : |α 1 * v 1| ≤ (1 / 10) * max |lo1| |hi1| := by
    rw [abs_mul]; exact mul_le_mul ha1 hv1_abs (abs_nonneg _) (by norm_num)
  have hp2 : |(1 + α 2) * v 2| ≤ (11 / 10) * b2 := by
    rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hv2 (abs_nonneg _)
      (by norm_num)
  refine ⟨by rw [hw0]; linarith [hv0.1, hv1.1], by rw [hw0]; linarith [hv0.2, hv1.2],
    by rw [hw1]; linarith [hv1.1], by rw [hw1]; linarith [hv1.2], ?_⟩
  rw [hw2]
  calc |α 0 * v 0 + α 1 * v 1 + (1 + α 2) * v 2|
      ≤ |α 0 * v 0 + α 1 * v 1| + |(1 + α 2) * v 2| := abs_add_le _ _
    _ ≤ |α 0 * v 0| + |α 1 * v 1| + |(1 + α 2) * v 2| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hp0 hp1) hp2

private lemma htail_ex2B {β : Fin 2 → ℝ} (hβ : euclidNorm β ≤ 1 / 10) (u : Fin 3 → ℝ) :
    (9 / 10 : ℝ) ^ 2 * (u 1 ^ 2 + u 2 ^ 2) ≤
      (u 1 + β 1 * u 2) ^ 2 + (β 0 * u 1 + u 2) ^ 2 := by
  have hβ_sq : β 0 ^ 2 + β 1 ^ 2 ≤ 1 / 100 := by
    have hsq := pow_le_pow_left₀ (euclidNorm_nonneg _) hβ 2
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two] at hsq
    nlinarith
  have hsum_sq : (β 0 + β 1) ^ 2 ≤ (15 / 100 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (β 0 - β 1)]
  have hsum_abs : -(15 / 100 : ℝ) ≤ β 0 + β 1 ∧ β 0 + β 1 ≤ 15 / 100 := by
    constructor <;> nlinarith
  have hpos : 0 ≤ (15 / 100 + (β 0 + β 1)) * (u 1 + u 2) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hneg : 0 ≤ (15 / 100 - (β 0 + β 1)) * (u 1 - u 2) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hsum_cross : -(15 / 100 : ℝ) * (u 1 ^ 2 + u 2 ^ 2) ≤
      2 * (β 1 * u 1 * u 2) + 2 * (β 0 * u 1 * u 2) := by nlinarith
  nlinarith [sq_nonneg (β 0 * u 1), sq_nonneg (β 1 * u 2)]

private lemma ex2A_pow4_col0_bounds {α : Fin 3 → ℝ} {β : Fin 2 → ℝ}
    (hα : euclidNorm α ≤ 1 / 10) (hβ : euclidNorm β ≤ 1 / 10) :
    (39 / 1000 : ℝ) ≤ (ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) 0 0 ∧
      |(ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) 1 0| ≤ 102 / 100 ∧
      |(ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) 2 0| ≤ 64 / 100 := by
  have hb1 : |β 1| ≤ 1 / 10 := abs_coord_le_euclidNorm hβ 1
  let v0 : Fin 3 → ℝ := fun i ↦ ex2B β i 0
  let v1 := ex2A α *ᵥ v0
  let v2 := ex2A α *ᵥ v1
  let v3 := ex2A α *ᵥ v2
  let v4 := ex2A α *ᵥ v3
  have hv0_0 : (0 : ℝ) ≤ v0 0 ∧ v0 0 ≤ 0 := by simp [v0, ex2B_def]
  have hv0_1 : (1 : ℝ) ≤ v0 1 ∧ v0 1 ≤ 1 := by simp [v0, ex2B_def]
  have hv0_2 : |v0 2| ≤ 1 / 10 := by simpa [v0, ex2B_def] using hb1
  have hstep1 := ex2A_mulVec_interval hα v0 hv0_0 hv0_1 hv0_2
  have h1_0 : (1 / 100 : ℝ) ≤ v1 0 ∧ v1 0 ≤ 1 / 100 :=
    ⟨by linarith only [hstep1.1], by linarith only [hstep1.2.1]⟩
  have h1_1 : (999 / 1000 : ℝ) ≤ v1 1 ∧ v1 1 ≤ 1001 / 1000 :=
    ⟨by linarith only [hstep1.2.2.1], by linarith only [hstep1.2.2.2.1]⟩
  have h1_2 : |v1 2| ≤ 21 / 100 := by
    refine hstep1.2.2.2.2.trans ?_; norm_num
  have hstep2 := ex2A_mulVec_interval hα v1 h1_0 h1_1 h1_2
  have h2_0 : (1999 / 100000 : ℝ) ≤ v2 0 ∧ v2 0 ≤ 2001 / 100000 :=
    ⟨by linarith only [hstep2.1], by linarith only [hstep2.2.1]⟩
  have h2_1 : (996 / 1000 : ℝ) ≤ v2 1 ∧ v2 1 ≤ 1004 / 1000 :=
    ⟨by linarith only [hstep2.2.2.1], by linarith only [hstep2.2.2.2.1]⟩
  have h2_2 : |v2 2| ≤ 34 / 100 := by
    refine hstep2.2.2.2.2.trans ?_; norm_num
  have hstep3 := ex2A_mulVec_interval hα v2 h2_0 h2_1 h2_2
  have h3_0 : (299 / 10000 : ℝ) ≤ v3 0 ∧ v3 0 ≤ 301 / 10000 :=
    ⟨by linarith only [hstep3.1], by linarith only [hstep3.2.1]⟩
  have h3_1 : (992 / 1000 : ℝ) ≤ v3 1 ∧ v3 1 ≤ 1008 / 1000 :=
    ⟨by linarith only [hstep3.2.2.1], by linarith only [hstep3.2.2.2.1]⟩
  have h3_2 : |v3 2| ≤ 48 / 100 := by
    refine hstep3.2.2.2.2.trans ?_; norm_num
  have hstep4 := ex2A_mulVec_interval hα v3 h3_0 h3_1 h3_2
  have h4_0 : (39 / 1000 : ℝ) ≤ v4 0 := by linarith only [hstep4.1]
  have h4_1 : |v4 1| ≤ 102 / 100 :=
    abs_le.mpr ⟨by linarith only [hstep4.2.2.1], by linarith only [hstep4.2.2.2.1]⟩
  have h4_2 : |v4 2| ≤ 64 / 100 := by refine hstep4.2.2.2.2.trans ?_; norm_num
  have hv4_eq : ∀ r : Fin 3, ((ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) r 0) = v4 r := by
    have hcol : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3),
        (M * ex2B β) r 0 = (M *ᵥ v0) r := fun M r ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v0]
    intro r
    rw [hcol, show (4 : ℕ) = 1 + (1 + (1 + 1)) by rfl, pow_add, pow_add, pow_add, pow_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hv4_eq 0, hv4_eq 1, hv4_eq 2]
  exact ⟨h4_0, h4_1, h4_2⟩

private lemma ex2_C36_scalar_bound {v40 v41 v42 u0 u1 u2 y00 y01 y40 normSq : ℝ}
    (hv40 : (39 / 1000 : ℝ) ≤ v40) (hv41 : |v41| ≤ 102 / 100) (hv42 : |v42| ≤ 64 / 100)
    (hy40 : y40 = v40 * u0 + v41 * u1 + v42 * u2)
    (htail : (9 / 10 : ℝ) ^ 2 * (u1 ^ 2 + u2 ^ 2) ≤ y00 ^ 2 + y01 ^ 2)
    (hct : y00 ^ 2 + y01 ^ 2 + y40 ^ 2 ≤ normSq) :
    (1 / 53 : ℝ) ^ 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤ normSq := by
  have hY_nn : 0 ≤ y00 ^ 2 + y01 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hY_norm : y00 ^ 2 + y01 ^ 2 ≤ normSq := by linarith only [hct, sq_nonneg y40]
  have hnorm_nn : 0 ≤ normSq := hY_nn.trans hY_norm
  have hS_Y : u1 ^ 2 + u2 ^ 2 ≤ (100 / 81 : ℝ) * (y00 ^ 2 + y01 ^ 2) := by linarith only [htail]
  have hc1 : v41 ^ 2 ≤ (102 / 100) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv41 2
  have hc2 : v42 ^ 2 ≤ (64 / 100) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv42 2
  have hrem_sq : (v41 * u1 + v42 * u2) ^ 2 ≤
      ((102 / 100) ^ 2 + (64 / 100) ^ 2) * (u1 ^ 2 + u2 ^ 2) := by
    have hid : (v41 * u1 + v42 * u2) ^ 2 =
        (v41 ^ 2 + v42 ^ 2) * (u1 ^ 2 + u2 ^ 2) - (v41 * u2 - v42 * u1) ^ 2 := by ring
    have hcs : (v41 * u1 + v42 * u2) ^ 2 ≤ (v41 ^ 2 + v42 ^ 2) * (u1 ^ 2 + u2 ^ 2) := by
      linarith only [hid, sq_nonneg (v41 * u2 - v42 * u1)]
    exact hcs.trans (mul_le_mul_of_nonneg_right (add_le_add hc1 hc2) (by positivity))
  have hrem_Y : 2 * (v41 * u1 + v42 * u2) ^ 2 ≤ 4 * (y00 ^ 2 + y01 ^ 2) := by
    have h1 := hrem_sq.trans (mul_le_mul_of_nonneg_left hS_Y (by positivity))
    calc 2 * (v41 * u1 + v42 * u2) ^ 2
        ≤ 2 * (((102 / 100) ^ 2 + (64 / 100) ^ 2) *
            ((100 / 81 : ℝ) * (y00 ^ 2 + y01 ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * (y00 ^ 2 + y01 ^ 2) := by
          rw [show 2 * (((102 / 100 : ℝ) ^ 2 + (64 / 100) ^ 2) *
              ((100 / 81 : ℝ) * (y00 ^ 2 + y01 ^ 2))) =
            (29 / 81 * 10 : ℝ) * (y00 ^ 2 + y01 ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hY_nn
  have hu0_sq : (v40 * u0) ^ 2 ≤ 2 * y40 ^ 2 + 2 * (v41 * u1 + v42 * u2) ^ 2 := by
    have h0eq : v40 * u0 = y40 - (v41 * u1 + v42 * u2) := by linarith only [hy40]
    have hid0 : (y40 - (v41 * u1 + v42 * u2)) ^ 2 =
        2 * y40 ^ 2 + 2 * (v41 * u1 + v42 * u2) ^ 2 -
          (y40 + (v41 * u1 + v42 * u2)) ^ 2 := by ring
    rw [h0eq]
    linarith only [hid0, sq_nonneg (y40 + (v41 * u1 + v42 * u2))]
  have hu0_bound : u0 ^ 2 ≤ 2771 * normSq := by
    have h39 : (39 / 1000 : ℝ) ^ 2 * u0 ^ 2 ≤ (v40 * u0) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hv40 2) (sq_nonneg _)
    have hsc0 : (39 / 1000 : ℝ) ^ 2 * u0 ^ 2 ≤ 4 * normSq := by
      linarith only [h39, hu0_sq, hrem_Y, hct, sq_nonneg y40]
    have hsc : (1521 / 1000000 : ℝ) * u0 ^ 2 ≤ 4 * normSq := by
      have hsq : (39 / 1000 : ℝ) ^ 2 = 1521 / 1000000 := by norm_num
      rwa [hsq] at hsc0
    have hmult := mul_le_mul_of_nonneg_left hsc (by norm_num : (0 : ℝ) ≤ 1000000 / 1521)
    have hu0_ex : u0 ^ 2 ≤ (4000000 / 1521 : ℝ) * normSq := by linarith only [hmult]
    exact hu0_ex.trans (mul_le_mul_of_nonneg_right (by norm_num) hnorm_nn)
  have hu12_bound : u1 ^ 2 + u2 ^ 2 ≤ 2 * normSq := by
    have h2 : (100 / 81 : ℝ) * (y00 ^ 2 + y01 ^ 2) ≤ 2 * normSq :=
      mul_le_mul (by norm_num) hY_norm hY_nn (by norm_num)
    linarith only [hS_Y, h2]
  have hsum_u : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ 2773 * normSq := by
    linarith only [hu0_bound, hu12_bound]
  calc (1 / 53 : ℝ) ^ 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
      ≤ (1 / 53 : ℝ) ^ 2 * (2773 * normSq) := mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = (2773 / 2809 : ℝ) * normSq := by ring
    _ ≤ 1 * normSq := mul_le_mul_of_nonneg_right (by norm_num) hnorm_nn
    _ = normSq := one_mul _

private lemma controllability_ex2Network_singularValue_ge {N : ℕ} (hN : 2 ≤ N)
    {α : Fin 3 → ℝ} {β : Fin 2 → ℝ} (hα : euclidNorm α ≤ 1 / 10) (hβ : euclidNorm β ≤ 1 / 10) :
    (1 / 53 : ℝ) ≤
      (Matrix.controllabilityMatrix (ex2NetworkA N α) (ex2NetworkB N β)).singularValue
        (3 * N - 1) := by
  let C3N : Matrix (Fin 3) (Fin (3 * N) × Fin 2) ℝ :=
    Matrix.of fun i (j, a) ↦ (ex2A α ^ (j : ℕ) * ex2B β) i a
  have hcard : Fintype.card (Fin N × Fin 3) = 3 * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  let eCol : Fin (Fintype.card (Fin N × Fin 3)) × (Fin N × Fin 2) ≃
      Fin N × (Fin (3 * N) × Fin 2) :=
    { toFun := fun c ↦ (c.2.1, (finCongr hcard c.1, c.2.2))
      invFun := fun c ↦ (finCongr hcard.symm c.2.1, (c.1, c.2.2))
      left_inv := fun ⟨j, u, a⟩ ↦ by ext <;> simp
      right_inv := fun ⟨u, j, a⟩ ↦ by ext <;> simp }
  have hsub : Matrix.controllabilityMatrix (ex2NetworkA N α) (ex2NetworkB N β) =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ C3N).submatrix (Equiv.refl _) eCol := by
    ext ⟨u, i⟩ ⟨j, v, a⟩
    simp only [Matrix.controllabilityMatrix_apply, ex2NetworkA_def, ex2NetworkB_def,
      pow_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.submatrix_apply,
      Equiv.refl_apply, Matrix.kronecker_apply, C3N, Matrix.of_apply, eCol, Equiv.coe_fn_mk,
      finCongr_apply, Fin.val_cast]
  have hdiv : (3 * N - 1) / N = 2 := by
    have h2 : 2 * N + (N - 1) = 3 * N - 1 := by omega
    rw [← h2, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hkr :
      (Matrix.controllabilityMatrix (ex2NetworkA N α) (ex2NetworkB N β)).singularValue
        (3 * N - 1) = C3N.singularValue 2 := by
    rw [hsub, Matrix.singularValue_def, Matrix.singularValues_toEuclideanLin_submatrix_equiv,
      ← Matrix.singularValue_def, singularValue_one_kronecker (by omega), hdiv]
  rw [hkr]
  obtain ⟨hv40, hv41, hv42⟩ := ex2A_pow4_col0_bounds hα hβ
  let j0 : Fin (3 * N) := ⟨0, by omega⟩
  let j4 : Fin (3 * N) := ⟨4, by omega⟩
  have hlow : ∀ u : Fin 3 → ℝ, (1 / 53 : ℝ) * euclidNorm u ≤ euclidNorm (C3Nᵀ *ᵥ u) := by
    intro u
    have hB0 : (C3Nᵀ *ᵥ u) (j0, 0) = u 1 + β 1 * u 2 := by
      simp [C3N, j0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ex2B_def,
        Fin.sum_univ_three]
    have hB1 : (C3Nᵀ *ᵥ u) (j0, 1) = β 0 * u 1 + u 2 := by
      simp [C3N, j0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ex2B_def,
        Fin.sum_univ_three]
    have h40_eq : (C3Nᵀ *ᵥ u) (j4, 0) =
        (ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) 0 0 * u 0 +
          (ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) 1 0 * u 1 +
          (ex2A α ^ 4 * ex2B β : Matrix (Fin 3) (Fin 2) ℝ) 2 0 * u 2 := by
      simp [C3N, j4, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    have htail_sq : (9 / 10 : ℝ) ^ 2 * (u 1 ^ 2 + u 2 ^ 2) ≤
        (C3Nᵀ *ᵥ u) (j0, 0) ^ 2 + (C3Nᵀ *ᵥ u) (j0, 1) ^ 2 := by
      rw [hB0, hB1]
      exact htail_ex2B hβ u
    have hct_sq : (C3Nᵀ *ᵥ u) (j0, 0) ^ 2 + (C3Nᵀ *ᵥ u) (j0, 1) ^ 2 + (C3Nᵀ *ᵥ u) (j4, 0) ^ 2 ≤
        euclidNorm (C3Nᵀ *ᵥ u) ^ 2 := by
      let f : Fin (3 * N) → ℝ := fun j ↦ ∑ a : Fin 2, (C3Nᵀ *ᵥ u) (j, a) ^ 2
      have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hne04 : j0 ≠ j4 := by simp [j0, j4, Fin.ext_iff]
      have hsub_sum : f j0 + f j4 ≤ ∑ j : Fin (3 * N), f j := by
        rw [← Finset.sum_pair hne04]
        exact Finset.sum_le_univ_sum_of_nonneg hf_nn
      have hf0 : (C3Nᵀ *ᵥ u) (j0, 0) ^ 2 + (C3Nᵀ *ᵥ u) (j0, 1) ^ 2 = f j0 := by
        simp [f, Fin.sum_univ_two]
      have hf4 : (C3Nᵀ *ᵥ u) (j4, 0) ^ 2 ≤ f j4 := by
        dsimp only [f]
        rw [Fin.sum_univ_two]
        linarith only [sq_nonneg ((C3Nᵀ *ᵥ u) (j4, 1))]
      have heq : euclidNorm (C3Nᵀ *ᵥ u) ^ 2 = ∑ j : Fin (3 * N), f j := by
        rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type]
        simp_rw [f, sq]
      linarith only [hf0, hf4, hsub_sum, heq]
    have hsq_bound := ex2_C36_scalar_bound hv40 hv41 hv42 h40_eq htail_sq hct_sq
    refine (sq_le_sq₀ (mul_nonneg (by positivity) (euclidNorm_nonneg _))
      (euclidNorm_nonneg _)).mp ?_
    rw [mul_pow, euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    simpa only [sq] using hsq_bound
  have hlt : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace]; decide
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨2, hlt⟩
  let w := C3Nᵀ.toEuclideanLin.rightSingularBasis idx
  have hw_norm : euclidNorm w.ofLp = 1 := by
    rw [euclidNorm_eq_norm_toLp]
    exact C3Nᵀ.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idx
  have hw_app : euclidNorm (C3Nᵀ *ᵥ w.ofLp) = C3N.singularValue 2 := by
    rw [← Matrix.singularValue_transpose, Matrix.singularValue_def, euclidNorm_eq_norm_toLp]
    exact C3Nᵀ.toEuclideanLin.norm_apply_rightSingularBasis idx
  have hw_low := hlow w.ofLp
  change (1 / 53 : ℝ) * euclidNorm w.ofLp ≤ euclidNorm (C3Nᵀ *ᵥ w.ofLp) at hw_low
  rwa [hw_norm, hw_app, mul_one] at hw_low

private lemma ex2Network_gammaPk_ge_inv53 {N : ℕ} (hN : 2 ≤ N) :
    (1 / 53 : ℝ) ≤ gammaPk (ex2NetworkSigmaPk N) := by
  rw [gammaPk_def]
  refine le_csInf ((ex2NetworkSigmaPk_nonempty N).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [ex2NetworkSigmaPk_def] at hp
  rcases hp with ⟨α, β, hα, hβ, rfl⟩
  dsimp only
  rw [show Fintype.card (Fin N × Fin 3) - 1 = 3 * N - 1 by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]]
  exact controllability_ex2Network_singularValue_ge hN hα hβ

private lemma ex2_mab_zero_singularValue4_le :
    (MAB (ex2A 0) (ex2B 0) 3).singularValue 4 ≤ 15 / 1000 := by
  let u : Fin 3 ⊕ Fin 2 → ℝ := Sum.elim ![1, -(1 / 100), 0] 0
  have hu_sq : euclidNorm u ^ 2 = 10001 / 10000 := by
    simp [euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, u]
    norm_num
  have hu_pos : 0 < euclidNorm u := by
    rw [euclidNorm_def]
    refine Real.sqrt_pos.mpr ?_
    rw [← euclidNorm_sq, hu_sq]
    norm_num
  have hmul_sq : euclidNorm ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) ^ 2 ≤
      (15 / 1000 : ℝ) ^ 2 * euclidNorm u ^ 2 := by
    have h0 : ∀ a : Fin 2, ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (0, a) = 0 := fun a ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply, u]
    have h10 : ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (1, 0) = -(1 / 100) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        ex2B_def, Fin.sum_univ_three, u]
    have h11 : ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (1, 1) = 0 := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        ex2B_def, Fin.sum_univ_three, u]
    have h20 : ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (2, 0) = 0 := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        ex2A_def, ex2B_def, Matrix.mul_apply, Fin.sum_univ_three, u]
    have h21 : ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (2, 1) = -(1 / 10000) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        ex2A_def, ex2B_def, Matrix.mul_apply, Fin.sum_univ_three, u]
      norm_num
    have h30 : ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (3, 0) = 1 / 100 := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        ex2A_def, ex2B_def, pow_two, Matrix.mul_apply, Fin.sum_univ_three, u]
    have h31 : ((MAB (ex2A 0) (ex2B 0) 3)ᵀ *ᵥ u) (3, 1) = -(1 / 10000) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
        ex2A_def, ex2B_def, pow_two, Matrix.mul_apply, Fin.sum_univ_three, u]
      norm_num
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_two]
    rw [h0 0, h0 1, h10, h11, h20, h21, h30, h31, hu_sq]
    norm_num
  have h := singularValue_row_le_of_transpose_mulVec (MAB (ex2A 0) (ex2B 0) 3) u
    (by norm_num) hu_pos hmul_sq
  simpa [Fintype.card_sum, Fintype.card_fin] using h

/-- **Erratum (`appendix.tex:563`, `arXiv:2607.00844v1`)**:
When `k < n` (`N = 2`, `k = 3 < 6 = n`), `σ_{n+m}(M_{A,B}^{(k)})` need not be bounded below by
`γ_pk`: `(MAB (ex2NetworkA 2 0) (ex2NetworkB 2 0) 3).singularValue 9 ≤ 15 / 1000 < 1 / 53 ≤
gammaPk (ex2NetworkSigmaPk 2)`. -/
theorem erratum_appendix_563_N2 :
    (MAB (ex2NetworkA 2 0) (ex2NetworkB 2 0) 3).singularValue 9 ≤ 15 / 1000 ∧
      (1 / 53 : ℝ) ≤ gammaPk (ex2NetworkSigmaPk 2) ∧
      (MAB (ex2NetworkA 2 0) (ex2NetworkB 2 0) 3).singularValue 9 <
        gammaPk (ex2NetworkSigmaPk 2) := by
  have hmab_eq : (MAB (ex2NetworkA 2 0) (ex2NetworkB 2 0) 3).singularValue 9 =
      (MAB (ex2A 0) (ex2B 0) 3).singularValue 4 := by
    rw [singularValue_MAB_ex2Network (by decide)]
  have hmab_le := ex2_mab_zero_singularValue4_le
  have hgamma_ge := ex2Network_gammaPk_ge_inv53 (N := 2) le_rfl
  rw [hmab_eq]
  exact ⟨hmab_le, hgamma_ge, lt_of_le_of_lt hmab_le (by norm_num; linarith)⟩

/-- **General network erratum (`appendix.tex:563`, `arXiv:2607.00844v1`)**:
For every `N ≥ 2` (in particular `N = 1000`), `(MAB (ex2NetworkA N 0) (ex2NetworkB N 0)
3).singularValue (5 * N - 1) ≤ 15 / 1000 < 1 / 53 ≤ gammaPk (ex2NetworkSigmaPk N)`. -/
theorem erratum_appendix_563_network {N : ℕ} (hN : 2 ≤ N) :
    (MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3).singularValue (5 * N - 1) ≤ 15 / 1000 ∧
      (1 / 53 : ℝ) ≤ gammaPk (ex2NetworkSigmaPk N) ∧
      (MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3).singularValue (5 * N - 1) <
        gammaPk (ex2NetworkSigmaPk N) := by
  have hdiv : (5 * N - 1) / N = 4 := by
    have h4 : 4 * N + (N - 1) = 5 * N - 1 := by omega
    rw [← h4, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hmab_eq : (MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3).singularValue (5 * N - 1) =
      (MAB (ex2A 0) (ex2B 0) 3).singularValue 4 := by
    rw [singularValue_MAB_ex2Network (by omega), hdiv]
  have hmab_le := ex2_mab_zero_singularValue4_le
  have hgamma_ge := ex2Network_gammaPk_ge_inv53 hN
  rw [hmab_eq]
  exact ⟨hmab_le, hgamma_ge, lt_of_le_of_lt hmab_le (by norm_num; linarith)⟩

end Appendix563Erratum

/-! ### 4. Horizon `T = 11` Impossibility for `N ≥ 2` (`examples.tex:260-274`) -/

section NetworkT11Erratum

/-- **Erratum (`examples.tex:260-274`, `arXiv:2607.00844v1`)**:
At horizon `T = 11` (`H_4(u)` has `8` columns), no input `u` on `Fin 11 → (Fin N × Fin 2) → ℝ` is
persistently exciting of order `4` when `N ≥ 2`, and `σ_{5N}(M_{A,B}^{(3)} D_A^{(3)} H_4(u)) = 0`
(strictly below `314.9665`). -/
theorem erratum_ex2_network_T11_impossible {N : ℕ} (hN : 2 ≤ N)
    (u : Fin 11 → (Fin N × Fin 2) → ℝ) :
    ¬ IsPE u 4 ∧
      (MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3 *
        DA (ex2NetworkA N 0) (Fin N × Fin 2) 3 * hankelH u 4).singularValue (5 * N - 1) = 0 := by
  have hnotPE : ¬ IsPE u 4 := by
    rw [isPE_iff]
    rintro ⟨_, hrank⟩
    have hle := Matrix.rank_le_card_width (hankelH u 4)
    simp only [Fintype.card_prod, Fintype.card_fin] at hrank hle
    omega
  refine ⟨hnotPE, Matrix.singularValue_eq_zero_of_rank_le ?_⟩
  have hle := Matrix.rank_le_card_width (MAB (ex2NetworkA N 0) (ex2NetworkB N 0) 3 *
    DA (ex2NetworkA N 0) (Fin N × Fin 2) 3 * hankelH u 4)
  rw [Fintype.card_fin] at hle
  omega

end NetworkT11Erratum

/-! ### 5. `fmincon` Numerical Bounds and `N = 1, T = 11` Threshold (`examples.tex:267, 272`) -/

section FminconErrata

private lemma ex2DPk_bddAbove_loc {N : ℕ} (hN : 0 < N) :
    BddAbove ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
        Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
      l1Norm (annihilatingCoeffs p.1 3) /
        (DA p.1 (Fin N × Fin 2) 3).singularValue (8 * N - 1)) '' ex2NetworkSigmaPk N) :=
  ⟨144, by
    rintro _ ⟨p, hp, rfl⟩
    rw [ex2NetworkSigmaPk_def] at hp
    rcases hp with ⟨α, _, hα, _, rfl⟩
    dsimp only
    rw [annihilatingCoeffs_ex2NetworkA hN, div_le_iff₀
      (by linarith [singularValue_DA_ex2NetworkA_ge hN hα])]
    linarith [l1Norm_annihilatingCoeffs_ex2A_le hα, singularValue_DA_ex2NetworkA_ge hN hα]⟩

private lemma ex2MuPk_bddAbove_loc {N : ℕ} (hN : 0 < N) :
    BddAbove ((fun p : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ ×
        Matrix (Fin N × Fin 3) (Fin N × Fin 2) ℝ ↦
      Matrix.spectralNorm (MA p.1 3)) '' ex2NetworkSigmaPk N) :=
  ⟨3, by
    rintro _ ⟨p, hp, rfl⟩
    rw [ex2NetworkSigmaPk_def] at hp
    rcases hp with ⟨α, _, hα, _, rfl⟩
    dsimp only
    rw [spectralNorm_MA_ex2NetworkA hN]
    exact spectralNorm_MA_ex2A_le hα⟩

private lemma ex2_dPk_lower {N : ℕ} (hN : 0 < N) : (1288164 / 10000 : ℝ) < ex2DPk N := by
  let α : Fin 3 → ℝ := ![0, 0, 1 / 10]
  have hα : euclidNorm α ≤ 1 / 10 := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (by norm_num)).mp ?_
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    norm_num [α]
  have hmem : (ex2NetworkA N α, ex2NetworkB N 0) ∈ ex2NetworkSigmaPk N := by
    rw [ex2NetworkSigmaPk_def]; exact ⟨α, 0, hα, by simp, rfl⟩
  have hle_sup := le_csSup (ex2DPk_bddAbove_loc hN) (Set.mem_image_of_mem _ hmem)
  dsimp only at hle_sup
  rw [← ex2DPk_def] at hle_sup
  rw [annihilatingCoeffs_ex2NetworkA hN, singularValue_DA_ex2NetworkA_last hN] at hle_sup
  have hd : annihilatingCoeffs (ex2A α) 3 = ![-(11 / 10), 32 / 10, -(31 / 10), 1] := by
    rw [annihilatingCoeffs_ex2A]
    ext i; fin_cases i <;> simp [α] <;> norm_num
  have hl1 : l1Norm (annihilatingCoeffs (ex2A α) 3) = 84 / 10 := by
    rw [l1Norm_def, hd, Fin.sum_univ_four]
    norm_num
  let vd : Fin 4 → ℝ := ![56001, 204029, 466592, 858794]
  let u : Fin 4 × Fin 2 → ℝ := fun (i, a) ↦ if a = 0 then vd i else 0
  have hu_sq : euclidNorm u ^ 2 = 999999173742 := by
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_two]
    norm_num [u, vd]
  have hu_pos : 0 < euclidNorm u := by
    rw [euclidNorm_def]
    refine Real.sqrt_pos.mpr ?_
    rw [← euclidNorm_sq, hu_sq]
    norm_num
  have hDu_sq : euclidNorm ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) ^ 2 = 85044091003 / 20 := by
    have hentry : ∀ i : Fin 4, ∀ a : Fin 2,
        ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) (i, a) =
          if a = 0 then ∑ j : Fin 4,
            (if h : (i : ℕ) + (j : ℕ) ≤ 3 then
              annihilatingCoeffs (ex2A α) 3 ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              vd j
          else 0 := fun i a ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [Matrix.transpose_apply, DA_def, DAOf_apply]
      have hsum : ∀ j : Fin 4,
          (∑ b : Fin 2, (if h : (j : ℕ) + (i : ℕ) ≤ 3 then
              annihilatingCoeffs (ex2A α) 3 ⟨(j : ℕ) + (i : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              (1 : Matrix (Fin 2) (Fin 2) ℝ) b a * u (j, b)) =
            if a = 0 then (if h : (i : ℕ) + (j : ℕ) ≤ 3 then
              annihilatingCoeffs (ex2A α) 3 ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
              vd j else 0 := fun j ↦ by
        rw [Fin.sum_univ_two]
        by_cases ha : a = 0
        · subst ha; simp [u, Nat.add_comm]
        · have ha1 : a = 1 := Fin.ext (by have := a.isLt; have := Fin.val_ne_of_ne ha; omega)
          subst ha1; simp [u]
      simp_rw [hsum]
      by_cases ha : a = 0
      · subst ha; simp
      · have ha1 : a = 1 := Fin.ext (by have := a.isLt; have := Fin.val_ne_of_ne ha; omega)
        subst ha1; simp
    have hentry0 : ∀ i : Fin 4, ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) (i, 0) =
        ∑ j : Fin 4, (if h : (i : ℕ) + (j : ℕ) ≤ 3 then
          annihilatingCoeffs (ex2A α) 3 ⟨(i : ℕ) + (j : ℕ), Nat.lt_succ_of_le h⟩ else 0) *
          vd j := fun i ↦ by rw [hentry i 0, ite_eq_left rfl]
    have h0 : ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) (0, 0) = 7301 / 2 := by
      rw [hentry0 0, Fin.sum_univ_four, hd]; norm_num [vd]
    have h1 : ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) (1, 0) = 133053 / 10 := by
      rw [hentry0 1, Fin.sum_univ_four, hd]; norm_num [vd]
    have h2 : ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) (2, 0) = 304259 / 10 := by
      rw [hentry0 2, Fin.sum_univ_four, hd]; norm_num [vd]
    have h3 : ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) (3, 0) = 56001 := by
      rw [hentry0 3, Fin.sum_univ_four, hd]; norm_num [vd]
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_two, hentry _ 1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rw [h0, h1, h2, h3]
    norm_num
  have hDA_pos : 0 < (DA (ex2A α) (Fin 2) 3).singularValue 7 := by
    have h := singularValue_DA_ex2NetworkA_ge hN hα
    rw [singularValue_DA_ex2NetworkA_last hN] at h
    linarith
  have hmin := Matrix.minSingularValue_mul_norm_le (DA (ex2A α) (Fin 2) 3)ᵀ (WithLp.toLp 2 u)
  rw [minSingularValue_eq_singularValue, Matrix.singularValue_transpose,
    show Fintype.card (Fin 4 × Fin 2) - 1 = 7 from by simp,
    ← euclidNorm_eq_norm_toLp] at hmin
  have hRm : ‖((DA (ex2A α) (Fin 2) 3)ᵀ).toEuclideanLin (WithLp.toLp 2 u)‖ =
      euclidNorm ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u) :=
    (euclidNorm_eq_norm_toLp ((DA (ex2A α) (Fin 2) 3)ᵀ *ᵥ u)).symm
  rw [hRm] at hmin
  have hsv_sq : (DA (ex2A α) (Fin 2) 3).singularValue 7 ^ 2 * 999999173742 ≤
      85044091003 / 20 := by
    have h2 := pow_le_pow_left₀ (mul_nonneg hDA_pos.le (euclidNorm_nonneg _)) hmin 2
    rw [mul_pow, hu_sq, hDu_sq] at h2
    exact h2
  have hratio_sq : (1288164 / 10000 : ℝ) ^ 2 <
      (l1Norm (annihilatingCoeffs (ex2A α) 3) /
        (DA (ex2A α) (Fin 2) 3).singularValue 7) ^ 2 := by
    rw [hl1, div_pow, div_pow, div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hDA_pos)]
    nlinarith [sq_pos_of_pos hDA_pos]
  have hlt_ratio : (1288164 / 10000 : ℝ) <
      l1Norm (annihilatingCoeffs (ex2A α) 3) / (DA (ex2A α) (Fin 2) 3).singularValue 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 ?_ hratio_sq
    exact div_nonneg (by rw [hl1]; norm_num) hDA_pos.le
  exact hlt_ratio.trans_le hle_sup

private lemma ex2_gammaPk_upper :
    gammaPk ex2SingleSigmaPk ≤ 14084 / 10 ^ 6 ∧
      gammaPk (ex2NetworkSigmaPk 1) ≤ 14084 / 10 ^ 6 := by
  let α : Fin 3 → ℝ := ![-(5 / 10000), -(989 / 10000), -(147 / 10000)]
  let β : Fin 2 → ℝ := ![65 / 10000, 997 / 10000]
  have hα : euclidNorm α ≤ 1 / 10 := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (by norm_num)).mp ?_
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    norm_num [α]
  have hβ : euclidNorm β ≤ 1 / 10 := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (by norm_num)).mp ?_
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_two]
    norm_num [β]
  let C := Matrix.controllabilityMatrix (ex2A α) (ex2B β)
  let v : Fin 3 → ℝ := ![999950, -10011, 748]
  have hv_sq : euclidNorm v ^ 2 = 999900002500 + 100220121 + 559504 := by
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    norm_num [v]
  have hv_pos : 0 < euclidNorm v := by
    rw [euclidNorm_def]
    refine Real.sqrt_pos.mpr ?_
    rw [← euclidNorm_sq, hv_sq]
    norm_num
  have hCv_sq : euclidNorm (Cᵀ *ᵥ v) ^ 2 ≤ (14084 / 10 ^ 6 : ℝ) ^ 2 * euclidNorm v ^ 2 := by
    have h00 : (Cᵀ *ᵥ v) (0, 0) = v 1 + β 1 * v 2 := by
      simp [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2B_def, Fin.sum_univ_three]
    have h01 : (Cᵀ *ᵥ v) (0, 1) = β 0 * v 1 + v 2 := by
      simp [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2B_def, Fin.sum_univ_three]
    have h10 : (Cᵀ *ᵥ v) (1, 0) = (1 / 100) * v 0 + (1 + (1 / 100) * β 1) * v 1 +
        (α 1 + (1 + α 2) * β 1) * v 2 := by
      simp [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2A_def, ex2B_def, Matrix.mul_apply,
        Fin.sum_univ_three]
    have h11 : (Cᵀ *ᵥ v) (1, 1) = (1 / 100) * β 0 * v 0 + (β 0 + 1 / 100) * v 1 +
        (α 1 * β 0 + 1 + α 2) * v 2 := by
      simp [-mul_eq_mul_right_iff, C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, ex2A_def, ex2B_def, Matrix.mul_apply,
        Fin.sum_univ_three]
      ring
    have hA2 : ex2A α ^ 2 = ex2A α * ex2A α := pow_two _
    have hcard2 : ((2 : Fin (Fintype.card (Fin 3))) : ℕ) = 2 := by simp [Fintype.card_fin]
    have h20 : (Cᵀ *ᵥ v) (2, 0) =
        ∑ i : Fin 3, (ex2A α * (ex2A α * ex2B β)) i 0 * v i := by
      simp only [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, hcard2, hA2, Matrix.mul_assoc]
    have h21 : (Cᵀ *ᵥ v) (2, 1) =
        ∑ i : Fin 3, (ex2A α * (ex2A α * ex2B β)) i 1 * v i := by
      simp only [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.controllabilityMatrix_apply, hcard2, hA2, Matrix.mul_assoc]
    have hsum3 : ∀ f : Fin (Fintype.card (Fin 3)) → ℝ,
        (∑ j, f j) = f 0 + f 1 + f 2 := fun f ↦ by
      have heq := (Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) f
        (fun k : Fin 3 ↦ f ((finCongr (Fintype.card_fin 3)).symm k)) (fun x ↦ by simp))
      rw [heq, Fin.sum_univ_three]
      rfl
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, hsum3]
    simp_rw [Fin.sum_univ_two]
    rw [h00, h01, h10, h11, h20, h21, hv_sq]
    simp only [Fin.sum_univ_three, Matrix.mul_apply, ex2A_def, ex2B_def, Matrix.of_apply, α, β, v]
    norm_num
  have hC_le : C.singularValue 2 ≤ 14084 / 10 ^ 6 := by
    have h := singularValue_row_le_of_transpose_mulVec C v (by norm_num) hv_pos hCv_sq
    simpa [Fintype.card_fin] using h
  have hs1 : gammaPk ex2SingleSigmaPk ≤ 14084 / 10 ^ 6 := by
    have hle := gammaPk_le_of_mem (S := ex2SingleSigmaPk)
      (by rw [ex2SingleSigmaPk_def]; exact ⟨α, β, hα, hβ, rfl⟩)
    rw [show Fintype.card (Fin 3) - 1 = 2 from by rw [Fintype.card_fin]] at hle
    exact hle.trans hC_le
  have hs2 : gammaPk (ex2NetworkSigmaPk 1) ≤ 14084 / 10 ^ 6 := by
    let eR : Fin 1 × Fin 3 ≃ Fin 3 :=
      { toFun := fun p ↦ p.2
        invFun := fun i ↦ (0, i)
        left_inv := fun ⟨u, i⟩ ↦ by fin_cases u; rfl
        right_inv := fun _ ↦ rfl }
    let eC : Fin (Fintype.card (Fin 1 × Fin 3)) × (Fin 1 × Fin 2) ≃
        Fin (Fintype.card (Fin 3)) × Fin 2 :=
      { toFun := fun p ↦ (finCongr (by simp) p.1, p.2.2)
        invFun := fun p ↦ (finCongr (by simp) p.1, (0, p.2))
        left_inv := fun ⟨j, u, a⟩ ↦ by fin_cases u; ext <;> simp
        right_inv := fun ⟨j, a⟩ ↦ by ext <;> simp }
    have hsub : Matrix.controllabilityMatrix (ex2NetworkA 1 α) (ex2NetworkB 1 β) =
        C.submatrix eR eC := by
      ext ⟨u, i⟩ ⟨j, w, a⟩
      fin_cases u; fin_cases w
      simp [C, Matrix.controllabilityMatrix_apply, ex2NetworkA_def, ex2NetworkB_def,
        pow_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.submatrix_apply, eR, eC]
    have hsv_eq :
        (Matrix.controllabilityMatrix (ex2NetworkA 1 α) (ex2NetworkB 1 β)).singularValue 2 =
        C.singularValue 2 := by
      rw [hsub, Matrix.singularValue_def, Matrix.singularValues_toEuclideanLin_submatrix_equiv,
        ← Matrix.singularValue_def]
    have hle := gammaPk_le_of_mem (S := ex2NetworkSigmaPk 1)
      (by rw [ex2NetworkSigmaPk_def]; exact ⟨α, β, hα, hβ, rfl⟩)
    rw [show Fintype.card (Fin 1 × Fin 3) - 1 = 2 from by simp, hsv_eq] at hle
    exact hle.trans hC_le
  exact ⟨hs1, hs2⟩

private lemma ex2_muPk_lower {N : ℕ} (hN : 0 < N) : (19177 / 10000 : ℝ) < ex2MuPk N := by
  let α : Fin 3 → ℝ := ![9 / 10000, 99 / 10000, 995 / 10000]
  have hα : euclidNorm α ≤ 1 / 10 := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (by norm_num)).mp ?_
    rw [euclidNorm_sq, dotProduct, Fin.sum_univ_three]
    norm_num [α]
  have hmem : (ex2NetworkA N α, ex2NetworkB N 0) ∈ ex2NetworkSigmaPk N := by
    rw [ex2NetworkSigmaPk_def]; exact ⟨α, 0, hα, by simp, rfl⟩
  have hle_sup := le_csSup (ex2MuPk_bddAbove_loc hN) (Set.mem_image_of_mem _ hmem)
  dsimp only at hle_sup
  rw [← ex2MuPk_def] at hle_sup
  rw [spectralNorm_MA_ex2NetworkA hN] at hle_sup
  let v1 : Fin 3 → ℝ := ![-49, -516, -5189]
  let v2 : Fin 3 → ℝ := ![-54, -568, -5710]
  let v3 : Fin 3 → ℝ := ![-59, -625, -6284]
  let v : Fin 4 × Fin 3 → ℝ := fun (j, i) ↦ match j with
    | 0 => 0
    | 1 => v1 i
    | 2 => v2 i
    | 3 => v3 i
  have hv_sq : euclidNorm v ^ 2 = 100006780 := by
    rw [euclidNorm_sq, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_three]
    norm_num [v, v1, v2, v3]
  have hv_pos : 0 < euclidNorm v := by
    rw [euclidNorm_def]
    refine Real.sqrt_pos.mpr ?_
    rw [← euclidNorm_sq, hv_sq]
    norm_num
  have hMv_sq : (19177 / 10000 : ℝ) ^ 2 * euclidNorm v ^ 2 <
      euclidNorm (MA (ex2A α) 3 *ᵥ v) ^ 2 := by
    have hinr : ∀ b : Fin 3, (MA (ex2A α) 3 *ᵥ v) (Sum.inr b) = 0 := fun b ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp [v]
    have hinl : ∀ i : Fin 3, (MA (ex2A α) 3 *ᵥ v) (Sum.inl i) =
        v1 i + (ex2A α *ᵥ v2) i + ((ex2A α * (ex2A α)) *ᵥ v3) i := fun i ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [MA_inl, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 by rfl, show ¬(0 < (0 : ℕ)) from by decide, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add, show (0 < (1 : ℕ)) from by decide,
        show (0 < (2 : ℕ)) from by decide, show (0 < (3 : ℕ)) from by decide,
        show (1 - 1 : ℕ) = 0 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
        show (3 - 1 : ℕ) = 2 from rfl, pow_zero, pow_one, pow_two, Matrix.one_apply]
      simp only [Matrix.mulVec, dotProduct, v]
      have h1 : (∑ x : Fin 3, (if i = x then (1 : ℝ) else 0) * v1 x) = v1 i := by
        rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [eq_comm]
      rw [h1, add_assoc]
    rw [hv_sq, euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_three]
    rw [hinr 0, hinr 1, hinr 2, hinl 0, hinl 1, hinl 2]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, ex2A_def, Matrix.of_apply,
      Fin.sum_univ_three, α, v1, v2, v3]
    norm_num
  have hlt_norm : (19177 / 10000 : ℝ) < Matrix.spectralNorm (MA (ex2A α) 3) := by
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 (Matrix.spectralNorm_nonneg _) ?_) le_rfl
    have hge := spectralNorm_ge_of_mulVec (MA (ex2A α) 3) v (by norm_num) hv_pos hMv_sq.le
    have hsq_strict : (19177 / 10000 : ℝ) ^ 2 < Matrix.spectralNorm (MA (ex2A α) 3) ^ 2 := by
      have hm := euclidNorm_mulVec_le (MA (ex2A α) 3) v
      have hm2 := pow_le_pow_left₀ (euclidNorm_nonneg _) hm 2
      rw [mul_pow] at hm2
      have hdiff := hMv_sq.trans_le hm2
      have hv2_pos : 0 < euclidNorm v ^ 2 := pow_pos hv_pos 2
      exact lt_of_mul_lt_mul_right hdiff hv2_pos.le
    exact hsq_strict
  exact hlt_norm.trans_le hle_sup

/-- **Erratum (`examples.tex:267, 272`, `arXiv:2607.00844v1`)**:
The exact suprema/infima satisfy `128.8164 < ex2DPk N`, `gammaPk ex2SingleSigmaPk ≤ 0.014084 <
0.0141`, `gammaPk (ex2NetworkSigmaPk 1) ≤ 0.014084 < 0.0141`, `1.9177 < ex2MuPk N` (`N ≥ 1`), the
`N = 1, T = 11` threshold strictly exceeds `314.9665`, and for every `N ≥ 2` (in particular
`N = 1000`), `0.0141 < 1 / 53 ≤ gammaPk (ex2NetworkSigmaPk N)`. -/
theorem erratum_ex2_fmincon_bounds :
    (∀ {N : ℕ}, 0 < N → (1288164 / 10000 : ℝ) < ex2DPk N) ∧
      gammaPk ex2SingleSigmaPk ≤ 14084 / 10 ^ 6 ∧
      gammaPk ex2SingleSigmaPk < 141 / 10 ^ 4 ∧
      gammaPk (ex2NetworkSigmaPk 1) ≤ 14084 / 10 ^ 6 ∧
      gammaPk (ex2NetworkSigmaPk 1) < 141 / 10 ^ 4 ∧
      (∀ {N : ℕ}, 0 < N → (19177 / 10000 : ℝ) < ex2MuPk N) ∧
      (3149665 / 10000 : ℝ) <
        ex2Eps * Real.sqrt 11 * (ex2DPk 1 / gammaPk (ex2NetworkSigmaPk 1)) *
          (ex2MuPk 1 * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) ∧
      (∀ {N : ℕ}, 2 ≤ N → (1 / 53 : ℝ) ≤ gammaPk (ex2NetworkSigmaPk N) ∧
        (141 / 10 ^ 4 : ℝ) < gammaPk (ex2NetworkSigmaPk N)) ∧
      (141 / 10 ^ 4 : ℝ) < gammaPk (ex2NetworkSigmaPk 1000) := by
  obtain ⟨hg_single, hg_net1⟩ := ex2_gammaPk_upper
  have hge_net : ∀ {N : ℕ}, 2 ≤ N →
      (1 / 53 : ℝ) ≤ gammaPk (ex2NetworkSigmaPk N) ∧
        (141 / 10 ^ 4 : ℝ) < gammaPk (ex2NetworkSigmaPk N) := fun hN ↦
    ⟨ex2Network_gammaPk_ge_inv53 hN, by linarith [ex2Network_gammaPk_ge_inv53 hN]⟩
  refine ⟨fun hN ↦ ex2_dPk_lower hN, hg_single, by linarith, hg_net1, by linarith,
    fun hN ↦ ex2_muPk_lower hN, ?_, hge_net, (hge_net (by decide)).2⟩
  have hd : (1288164 / 10000 : ℝ) < ex2DPk 1 := ex2_dPk_lower Nat.one_pos
  have hmu : (19177 / 10000 : ℝ) < ex2MuPk 1 := ex2_muPk_lower Nat.one_pos
  have hg_pos : 0 < gammaPk (ex2NetworkSigmaPk 1) := by
    linarith [gammaPk_ex2NetworkSigmaPk_ge (N := 1) Nat.one_pos]
  have hdiv : (1288164 / 10000 : ℝ) / (14084 / 10 ^ 6) <
      ex2DPk 1 / gammaPk (ex2NetworkSigmaPk 1) := by
    have h1 : (1288164 / 10000 : ℝ) / (14084 / 10 ^ 6) ≤
        (1288164 / 10000 : ℝ) / gammaPk (ex2NetworkSigmaPk 1) :=
      div_le_div_of_nonneg_left (by norm_num) hg_pos hg_net1
    have h2 : (1288164 / 10000 : ℝ) / gammaPk (ex2NetworkSigmaPk 1) <
        ex2DPk 1 / gammaPk (ex2NetworkSigmaPk 1) :=
      div_lt_div_of_pos_right hd hg_pos
    exact h1.trans_lt h2
  have hsq4 : Real.sqrt ((3 : ℝ) + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbr : (19177 / 10000 : ℝ) * 2 + 100 <
      ex2MuPk 1 * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho := by
    rw [hsq4, ex2Rho_def]; norm_num; linarith
  have h11 : (3316624 / 10 ^ 6 : ℝ) < Real.sqrt 11 := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    norm_num
  have hprod1 : (1288164 / 10000 : ℝ) / (14084 / 10 ^ 6) *
      ((19177 / 10000 : ℝ) * 2 + 100) <
      (ex2DPk 1 / gammaPk (ex2NetworkSigmaPk 1)) *
        (ex2MuPk 1 * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) :=
    mul_lt_mul' hdiv.le hbr (by norm_num) (by positivity)
  have hprod2 : ex2Eps * (3316624 / 10 ^ 6 : ℝ) *
      ((1288164 / 10000 : ℝ) / (14084 / 10 ^ 6) * ((19177 / 10000 : ℝ) * 2 + 100)) <
      ex2Eps * Real.sqrt 11 * (ex2DPk 1 / gammaPk (ex2NetworkSigmaPk 1)) *
        (ex2MuPk 1 * Real.sqrt ((3 : ℝ) + 1) + 1 / ex2Rho) := by
    rw [mul_assoc (ex2Eps * Real.sqrt 11)]
    have hpre : ex2Eps * (3316624 / 10 ^ 6 : ℝ) < ex2Eps * Real.sqrt 11 := by
      rw [ex2Eps_def]; exact mul_lt_mul_of_pos_left h11 (by norm_num)
    exact mul_lt_mul' hpre.le hprod1 (by positivity) (by rw [ex2Eps_def]; norm_num)
  have hnum : (3149665 / 10000 : ℝ) < ex2Eps * (3316624 / 10 ^ 6 : ℝ) *
      ((1288164 / 10000 : ℝ) / (14084 / 10 ^ 6) * ((19177 / 10000 : ℝ) * 2 + 100)) := by
    rw [ex2Eps_def]; norm_num
  exact hnum.trans hprod2

end FminconErrata

end Papers.arxiv_2607_00844
