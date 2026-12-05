module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.EntropicSingularity
public import Papers.arxiv_2609_14031.CoherencePerturbation

import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Case 3 (Entropic Singularity) and Main Theorem: No Cardinality Bound for Squashed Entanglement

This module completes Case 3 via entropic singularity and proves Theorem 1 and its corollaries
from Rabsan Galib Ahmed and Graeme Smith, *"No cardinality bound for squashed entanglement"*
(`arXiv:2609.14031v1`), Section 1 (line 53) and Section 2 (lines 90–92 and 202–229):

1. **Case 3 (`c' = c`, `ker P₀ = ker P₁`, `case_three_extension_lt`)**: compressing onto the
   common support `Matrix.SupportIdx hP₀` (`N ≤ 3D`) and the 2-dimensional Bell subspace makes
   the `AE`, `BE`, and `G` marginals strictly positive definite while `φ_sub` remains
   rank-deficient (`rank ≤ N < 2N`), so mixing `(1 - t) φ + t (ρ_c ⊗ I_G / N)` decreases the
   conditional mutual information via the `t log (1 / t)` entropic singularity.
2. **Main Theorem and Corollaries**:
   * `dimBoundedSquashedEntanglement_three_mul_add_two_lt` (`main.tex` Theorem 1, lines 90–92):
     `E_{3D+2}(ρ_c) < E_D(ρ_c)` for all `0 < c < 1` and `D ≥ 1`.
   * `exists_gt_dimBoundedSquashedEntanglement_lt` (`main.tex` line 53):
     for every `D ≥ 1`, there exists `D' > D` with `E_{D'}(ρ_c) < E_D(ρ_c)`.
   * `squashedEntanglement_lt_dimBoundedSquashedEntanglement` (`main.tex` line 53):
     `E_{sq}(ρ_c) < E_D(ρ_c)` for all `0 < c < 1` and `D ≥ 1`.
   * `not_exists_extension_eq_squashedEntanglement` and
     `not_exists_fintype_extension_eq_squashedEntanglement` (`main.tex` lines 37, 53, 233):
     no finite-dimensional extension achieves `E_{sq}(ρ_c)`.

## Source correspondence

* `main.tex`, Section 1 (line 53) and Section 2 (lines 90–92,
  202–229).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_14031

/-! ### Case 3: `c' = c` and `ker P₀ = ker P₁` (`main.tex` lines 202–224) -/

section CaseThree

private lemma posDef_fromBlocks_zero {p q : Type*} [Finite p] [Finite q]
    {A : Matrix p p ℂ} {B : Matrix q q ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q; classical
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq, hB.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let x : p → ℂ := z ∘ Sum.inl; let y : q → ℂ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := by ext (i | i) <;> rfl
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0; exact hz (by rw [hz_eq, h0.1, h0.2]; ext (i | i) <;> rfl)
  have hquad : star z ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ z =
      star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ B *ᵥ y := by
    rw [hz_eq]; simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hquad]
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx)
      (hB.posSemidef.dotProduct_mulVec_nonneg y)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg x)
      (hB.dotProduct_mulVec_pos hy)

private lemma posDef_sq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) : (A ^ 2).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.posSemidef.pow 2).isHermitian fun x hx ↦ ?_
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hA.mulVec_injective (by simpa using h0))
  have hstar : star (A *ᵥ x) = star x ᵥ* A := by
    ext j
    have hij (i : n) : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun₂ hA.isHermitian.eq i j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, hij, mul_comm]
  have hq : star x ⬝ᵥ (A ^ 2) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar]
  exact hq ▸ Matrix.dotProduct_star_self_pos_iff.mpr hAx

private lemma support_conj_eq_of_ker_eq {G : Type*} [Fintype G] [DecidableEq G]
    {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (hker : LinearMap.ker P₀.mulVecLin = LinearMap.ker P₁.mulVecLin) :
    let W := Matrix.supportIsometry hP₀
    W * (Wᴴ * P₁ * W) * Wᴴ = P₁ ∧ (Wᴴ * P₁ * W).PosDef := by
  intro W
  let Q : Matrix G G ℂ := W * Wᴴ
  have hQ_herm : Q.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose W).isHermitian
  have hP₀_1Q : P₀ * (1 - Q) = 0 := by
    have h := congrArg Matrix.conjTranspose
      (Matrix.one_sub_supportIsometry_mul_conjTranspose_mul hP₀)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP₀.isHermitian.eq,
      Matrix.conjTranspose_zero] at h; exact h
  have hP₁_1Q : P₁ * (1 - Q) = 0 := by
    ext i j
    have hmem : (1 - Q) *ᵥ (Pi.single j 1) ∈ LinearMap.ker P₀.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP₀_1Q,
        Matrix.zero_mulVec]
    rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hmem
    simpa [Matrix.mulVec_single] using congrFun hmem i
  have h1Q_P₁ : (1 - Q) * P₁ = 0 := by
    have h := congrArg Matrix.conjTranspose hP₁_1Q
    simpa [Matrix.conjTranspose_mul, hP₁.isHermitian.eq, hQ_herm.eq] using h
  have hQP₁ : Q * P₁ = P₁ := by rwa [sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h1Q_P₁
  have hP₁Q : P₁ * Q = P₁ := by rwa [mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at hP₁_1Q
  refine ⟨by calc W * (Wᴴ * P₁ * W) * Wᴴ = Q * P₁ * Q := by simp only [Q, Matrix.mul_assoc]
    _ = P₁ := by rw [hQP₁, hP₁Q], ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hP₁.conjTranspose_mul_mul_same W).isHermitian fun x hx ↦ ?_
  refine lt_of_le_of_ne ((hP₁.conjTranspose_mul_mul_same W).dotProduct_mulVec_nonneg x) fun hq0 ↦
    hx ?_
  have hP₁Wx : P₁ *ᵥ (W *ᵥ x) = 0 := by
    have hstar : star (W *ᵥ x) = star x ᵥ* Wᴴ := by
      ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have hq' : star (W *ᵥ x) ⬝ᵥ P₁ *ᵥ (W *ᵥ x) = 0 := by
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hq0.symm
    exact hP₁.dotProduct_mulVec_zero_iff.mp hq'
  have hP₀Wx : P₀ *ᵥ (W *ᵥ x) = 0 := by
    have hm : W *ᵥ x ∈ LinearMap.ker P₁.mulVecLin := hP₁Wx
    rw [← hker] at hm; exact hm
  have hS₀ : Matrix.supportState hP₀ *ᵥ x = 0 := by
    rw [Matrix.supportState_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP₀Wx,
      Matrix.mulVec_zero]
  exact (Matrix.posDef_supportState hP₀).mulVec_injective (by simpa using hS₀)

private lemma vonNeumannEntropyTwo_convex_le_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {σ τ : Matrix m m ℂ} (hσ : σ.PosDef) (hσ₁ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((1 - t) • σ + t • τ).vonNeumannEntropyTwo ≤
      σ.vonNeumannEntropyTwo +
        ((-σ.vonNeumannEntropy - RCLike.re (τ * cfc Real.log σ).trace) / Real.log 2) * t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def, div_mul_eq_mul_div,
    ← add_div]
  exact div_le_div_of_nonneg_right
    (hσ₁.vonNeumannEntropy_convex_le_of_posDef hσ hτ ht₀ ht₁) hlog2.le

private lemma vonNeumannEntropyTwo_convex_ge_of_concave {m : Type*} [Fintype m] [DecidableEq m]
    {σ τ : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    σ.vonNeumannEntropyTwo - σ.vonNeumannEntropyTwo * t ≤
      ((1 - t) • σ + t • τ).vonNeumannEntropyTwo := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def, div_mul_eq_mul_div,
    ← sub_div]
  exact div_le_div_of_nonneg_right
    (hσ.vonNeumannEntropy_convex_ge_of_concave hτ ht₀ ht₁) hlog2.le

/-- Case 3 (`main.tex` lines 202–224): when `2 Re Tr(P₀ P₁) = c` (`0 < c < 1`) and
`ker P₀ = ker P₁`, compressing onto the common support subspace `G_supp = SupportIdx hP₀` makes the
marginals positive definite while `φ_sub` remains rank-deficient; mixing with
`dephasedBell c ⊗ₖ (N⁻¹ • 1)` strictly lowers CMI via the `t log (1 / t)` entropic singularity. -/
theorem case_three_extension_lt {c : ℝ} {D' : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hc₀ : 0 < c) (hc₁ : c < 1) {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (htr₀ : (P₀ ^ 2).trace = 1 / 2) (htr₁ : (P₁ ^ 2).trace = 1 / 2)
    (htr01 : 2 * RCLike.re (P₀ * P₁).trace = c)
    (hker : LinearMap.ker P₀.mulVecLin = LinearMap.ker P₁.mulVecLin) (hD : Fintype.card G ≤ D') :
    ∃ ω' : Matrix ((Fin 2 × Fin 2) × Fin D') ((Fin 2 × Fin 2) × Fin D') ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = dephasedBell c ∧
      condMutualInfo ω' < condMutualInfo (purifiedState P₀ P₁) := by
  classical
  let G_supp := Matrix.SupportIdx hP₀
  let W := Matrix.supportIsometry hP₀
  have hW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hP₀
  let Ps₀ := Matrix.supportState hP₀
  let Ps₁ := Wᴴ * P₁ * W
  have hPs₀_pd : Ps₀.PosDef := Matrix.posDef_supportState hP₀
  have hPs₀_conj : W * Ps₀ * Wᴴ = P₀ := Matrix.supportIsometry_conj_supportState hP₀
  obtain ⟨hPs₁_conj, hPs₁_pd⟩ := support_conj_eq_of_ker_eq hP₀ hP₁ hker
  have hne_supp : Nonempty G_supp :=
    Matrix.nonempty_supportIdx_of_ne_zero hP₀ fun h0 ↦ by simp [h0] at htr₀
  let N : ℕ := Fintype.card G_supp
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have hND : N ≤ D' := (Fintype.card_subtype_le _).trans hD
  have hconj_mul (A B : Matrix G_supp G_supp ℂ) :
      W * (A * B) * Wᴴ = (W * A * Wᴴ) * (W * B * Wᴴ) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
  have hconj_sq (Ps : Matrix G_supp G_supp ℂ) (P : Matrix G G ℂ) (hc : W * Ps * Wᴴ = P) :
      W * (Ps ^ 2) * Wᴴ = P ^ 2 := by rw [sq, sq, ← hc, hconj_mul]
  have hPs₀_tr : (Ps₀ ^ 2).trace = 1 / 2 := by
    rw [← Matrix.trace_conj_of_conjTranspose_mul_self hW, hconj_sq Ps₀ P₀ hPs₀_conj, htr₀]
  have hPs₁_tr : (Ps₁ ^ 2).trace = 1 / 2 := by
    rw [← Matrix.trace_conj_of_conjTranspose_mul_self hW, hconj_sq Ps₁ P₁ hPs₁_conj, htr₁]
  have hPs_cmi : condMutualInfo (purifiedState Ps₀ Ps₁) = condMutualInfo (purifiedState P₀ P₁) := by
    rw [condMutualInfo_purifiedState hPs₀_pd.posSemidef hPs₁_pd.posSemidef,
      condMutualInfo_purifiedState hP₀ hP₁,
      vonNeumannEntropyTwo_fromBlocks_zero (hPs₀_pd.posSemidef.pow 2).isHermitian
        (hPs₁_pd.posSemidef.pow 2).isHermitian,
      vonNeumannEntropyTwo_fromBlocks_zero (hP₀.pow 2).isHermitian (hP₁.pow 2).isHermitian,
      show (Ps₀ ^ 2).vonNeumannEntropyTwo = (P₀ ^ 2).vonNeumannEntropyTwo by
        rw [← hconj_sq Ps₀ P₀ hPs₀_conj]
        exact (vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hW _).symm,
      show (Ps₁ ^ 2).vonNeumannEntropyTwo = (P₁ ^ 2).vonNeumannEntropyTwo by
        rw [← hconj_sq Ps₁ P₁ hPs₁_conj]
        exact (vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hW _).symm,
      show (Ps₀ ^ 2 + Ps₁ ^ 2).vonNeumannEntropyTwo =
          (P₀ ^ 2 + P₁ ^ 2).vonNeumannEntropyTwo by
        rw [← hconj_sq Ps₀ P₀ hPs₀_conj, ← hconj_sq Ps₁ P₁ hPs₁_conj, ← Matrix.add_mul,
          ← Matrix.mul_add]
        exact (vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hW _).symm]
  have hPs01_tr : 2 * RCLike.re (Ps₀ * Ps₁).trace = c := by
    rw [← Matrix.trace_conj_of_conjTranspose_mul_self hW, hconj_mul, hPs₀_conj, hPs₁_conj, htr01]
  let φ_supp := purifiedState Ps₀ Ps₁
  have hφ_supp_dm := isDensityMatrix_purifiedState hPs₀_pd.posSemidef hPs₁_pd.posSemidef
    hPs₀_tr hPs₁_tr
  have hφ_supp_tr : φ_supp.partialTraceRight = dephasedBell c := by
    rw [partialTraceRight_purifiedState hPs₀_pd.posSemidef hPs₁_pd.posSemidef hPs₀_tr hPs₁_tr,
      hPs01_tr]
  let τ : Matrix G_supp G_supp ℂ := (N : ℝ)⁻¹ • (1 : Matrix G_supp G_supp ℂ)
  have hτ_dm : τ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  let σ : Matrix ((Fin 2 × Fin 2) × G_supp) ((Fin 2 × Fin 2) × G_supp) ℂ := dephasedBell c ⊗ₖ τ
  have hσ_dm : σ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨(posSemidef_dephasedBell (by linarith) hc₁.le).kronecker hτ_dm.posSemidef,
      by rw [Matrix.trace_kronecker, trace_dephasedBell, hτ_dm.trace, mul_one]⟩
  have hσ_tr : σ.partialTraceRight = dephasedBell c := by
    rw [Matrix.partialTraceRight_kronecker, hτ_dm.trace, one_smul]
  let U := bellSubProdIsometry G_supp
  have hU : Uᴴ * U = 1 := conjTranspose_mul_self_bellSubProdIsometry G_supp
  let φ_sub : Matrix (Fin 2 × G_supp) (Fin 2 × G_supp) ℂ :=
    (Matrix.fromBlocks (Ps₀ ^ 2) (Ps₀ * Ps₁) (Ps₁ * Ps₀) (Ps₁ ^ 2)).submatrix
      (finTwoProdEquivSum G_supp) (finTwoProdEquivSum G_supp)
  have hφ_eq_U : φ_supp = U * φ_sub * Uᴴ :=
    purifiedState_eq_conj_bellSub hPs₀_pd.isHermitian hPs₁_pd.isHermitian
  have hφ_sub_eq : φ_sub = Uᴴ * φ_supp * U := by
    rw [hφ_eq_U]; symm
    calc Uᴴ * (U * φ_sub * Uᴴ) * U = (Uᴴ * U) * φ_sub * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = φ_sub := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hφ_sub_dm : φ_sub.IsDensityMatrix :=
    (Matrix.isDensityMatrix_conj_iff_of_conjTranspose_mul_self hU).mp (hφ_eq_U ▸ hφ_supp_dm)
  have hφ_sub_not_pd : ¬ φ_sub.PosDef := by
    intro hpd
    have hrank_le : φ_sub.rank ≤ N := by
      rw [hφ_sub_eq]; exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans (rank_purifiedState_le Ps₀ Ps₁))
    have hfin := LinearMap.finrank_range_add_finrank_ker φ_sub.mulVecLin
    rw [← Matrix.rank, LinearMap.ker_eq_bot.mpr hpd.mulVec_injective, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hfin
    omega
  let σ_sub : Matrix (Fin 2 × G_supp) (Fin 2 × G_supp) ℂ := dephasedBellSub c ⊗ₖ τ
  have hσ_sub_pd : σ_sub.PosDef :=
    (posDef_dephasedBellSub (by linarith) hc₁).kronecker Matrix.posDef_inv_card_smul_one
  have hσ_sub_dm : σ_sub.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨(isDensityMatrix_dephasedBellSub (by linarith) hc₁.le).posSemidef.kronecker hτ_dm.posSemidef,
      by rw [Matrix.trace_kronecker, (isDensityMatrix_dephasedBellSub (by linarith) hc₁.le).trace,
        hτ_dm.trace, mul_one]⟩
  have hσ_eq_U : σ = U * σ_sub * Uᴴ := by
    dsimp only [U, σ_sub, σ]
    rw [bellSubProdIsometry_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← dephasedBell_eq_conj_sub]
  obtain ⟨C_ABE, hABE_lb⟩ :=
    hφ_sub_dm.entropic_singularity_lower_bound hφ_sub_not_pd hσ_sub_pd hσ_sub_dm
  let b : ℝ := RCLike.re (Matrix.kernelProjector hφ_sub_dm.posSemidef * σ_sub).trace
  have hb_pos : 0 < b :=
    Matrix.re_trace_kernelProjector_mul_pos hφ_sub_dm.posSemidef hφ_sub_not_pd hσ_sub_pd
  have hφ_AE_pd : (reducedAE φ_supp).PosDef := by
    have hsub : ((reducedAE φ_supp).submatrix (finTwoProdEquivSum G_supp).symm
        (finTwoProdEquivSum G_supp).symm).PosDef := by
      rw [reducedAE_purifiedState_submatrix hPs₀_pd.isHermitian hPs₁_pd.isHermitian]
      exact posDef_fromBlocks_zero (posDef_sq hPs₀_pd) (posDef_sq hPs₁_pd)
    simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using
      hsub.submatrix (finTwoProdEquivSum G_supp).injective
  have hφ_BE_pd : (reducedBE φ_supp).PosDef := by
    rw [reducedBE_purifiedState_eq_reducedAE]; exact hφ_AE_pd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let b' : ℝ := b / Real.log 2
  have hb'_pos : 0 < b' := div_pos hb_pos hlog2
  let C_AE : ℝ := (-(reducedAE φ_supp).vonNeumannEntropy -
    RCLike.re (reducedAE σ * cfc Real.log (reducedAE φ_supp)).trace) / Real.log 2
  let C_BE : ℝ := (-(reducedBE φ_supp).vonNeumannEntropy -
    RCLike.re (reducedBE σ * cfc Real.log (reducedBE φ_supp)).trace) / Real.log 2
  let C' : ℝ := C_AE + C_BE + C_ABE / Real.log 2 + (reducedE φ_supp).vonNeumannEntropyTwo
  let ω_t : ℝ → Matrix ((Fin 2 × Fin 2) × G_supp) ((Fin 2 × Fin 2) × G_supp) ℂ :=
    fun t ↦ (1 - t) • φ_supp + t • σ
  have hCMI_ub (t : ℝ) (ht₀ : 0 < t) (ht₁ : t ≤ 1 / 2) :
      condMutualInfo (ω_t t) ≤ condMutualInfo φ_supp - b' * (t * Real.log (1 / t)) + C' * t := by
    have ht1' : t ≤ 1 := ht₁.trans (by norm_num)
    have hAE := vonNeumannEntropyTwo_convex_le_of_posDef hφ_AE_pd
      (IsDensityMatrix.reducedAE hφ_supp_dm) (IsDensityMatrix.reducedAE hσ_dm) ht₀.le ht1'
    have hBE := vonNeumannEntropyTwo_convex_le_of_posDef hφ_BE_pd
      (IsDensityMatrix.reducedBE hφ_supp_dm) (IsDensityMatrix.reducedBE hσ_dm) ht₀.le ht1'
    have hE := vonNeumannEntropyTwo_convex_ge_of_concave
      (IsDensityMatrix.reducedE hφ_supp_dm) (IsDensityMatrix.reducedE hσ_dm) ht₀.le ht1'
    have hABE_sub := div_le_div_of_nonneg_right (hABE_lb t ht₀ ht₁) hlog2.le
    have hS_t : (ω_t t).vonNeumannEntropyTwo =
        ((1 - t) • φ_sub + t • σ_sub).vonNeumannEntropyTwo := by
      have hconj : ω_t t = U * ((1 - t) • φ_sub + t • σ_sub) * Uᴴ := by
        dsimp only [ω_t]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, ← hφ_eq_U, ← hσ_eq_U]
      rw [hconj, vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hU]
    have hABE : φ_supp.vonNeumannEntropyTwo + b' * (t * Real.log (1 / t)) -
        (C_ABE / Real.log 2) * t ≤ (ω_t t).vonNeumannEntropyTwo := by
      rw [hS_t, hφ_eq_U, vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hU,
        Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def]
      convert hABE_sub using 1; ring
    simp only [condMutualInfo_def, ω_t, reducedAE_add, reducedAE_smul, reducedBE_add,
      reducedBE_smul, reducedE_add, reducedE_smul]
    dsimp only [C', C_AE, C_BE] at *; linarith
  let t : ℝ := (1 / 2 : ℝ) * Real.exp (-((|C'| + 1) / b'))
  have ht₀ : 0 < t := by positivity
  have ht₁ : t ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) hb'_pos.le)))
  have hlt_t : condMutualInfo (ω_t t) < condMutualInfo φ_supp := by
    have hlog_inv : (|C'| + 1) / b' < Real.log (1 / t) := by
      rw [show 1 / t = 2 * Real.exp ((|C'| + 1) / b') by
        dsimp only [t]; rw [one_div, mul_inv, Real.exp_neg, inv_inv, inv_div]; ring,
        Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      linarith [Real.log_pos one_lt_two]
    have hb_mul : C' * t < b' * (t * Real.log (1 / t)) := by
      have h1 : C' < b' * Real.log (1 / t) := by
        have := (div_lt_iff₀ hb'_pos).mp hlog_inv; linarith [le_abs_self C']
      nlinarith
    linarith [hCMI_ub t ht₀ ht₁]
  have hω_t_dm : (ω_t t).IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix hφ_supp_dm hσ_dm (by linarith) ht₀.le (by ring)
  have hω_t_tr : (ω_t t).partialTraceRight = dephasedBell c := by
    simp only [ω_t, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
      hφ_supp_tr, hσ_tr, ← add_smul, sub_add_cancel, one_smul]
  let e : Fin N ≃ G_supp := (Fintype.equivFin G_supp).symm
  let ωfin := (ω_t t).submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e)
  refine ⟨padFin hND ωfin,
    (isDensityMatrix_padFin hND).mpr ((Matrix.isDensityMatrix_submatrix_equiv _).mpr hω_t_dm),
    ?_, ?_⟩
  · rw [partialTraceRight_padFin, partialTraceRight_submatrix_prodCongrRight, hω_t_tr]
  · rw [condMutualInfo_padFin, condMutualInfo_submatrix_prodCongrRight, ← hPs_cmi]; exact hlt_t

end CaseThree

/-! ### Main Theorem and Corollaries (`main.tex` lines 53, 90–92, 226–229, 233) -/

section MainTheorem

/-- **Main Theorem** (`main.tex` Theorem 1, lines 90–92): for all `0 < c < 1` and every integer
`D ≥ 1`, `E_{3D+2}(ρ_c) < E_D(ρ_c)`. -/
theorem dimBoundedSquashedEntanglement_three_mul_add_two_lt {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (D : ℕ) (hD : 1 ≤ D) :
    dimBoundedSquashedEntanglement (3 * D + 2) (dephasedBell c) <
      dimBoundedSquashedEntanglement D (dephasedBell c) := by
  have hρ : (dephasedBell c).IsDensityMatrix := isDensityMatrix_dephasedBell (by linarith) hc₁.le
  obtain ⟨ω, hω, htr, hval, -⟩ := exists_extension_eq_dimBoundedSquashedEntanglement hD hρ
  obtain ⟨P₀, P₁, hP₀, hP₁, htr₀, htr₁, hc_le, _, hCMI, hpos⟩ :=
    exists_symmetrized_operators hc₀ hω htr
  have hcard : Fintype.card (Fin D ⊕ (Fin 2 × Fin D)) = 3 * D := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hlt : ∃ ω' : Matrix ((Fin 2 × Fin 2) × Fin (3 * D + 2))
      ((Fin 2 × Fin 2) × Fin (3 * D + 2)) ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = dephasedBell c ∧
      condMutualInfo ω' < condMutualInfo ω := by
    rcases lt_or_eq_of_le hc_le with hcc' | hcc'
    · have hφ_dm := isDensityMatrix_purifiedState hP₀ hP₁ htr₀ htr₁
      have hφ_tr := partialTraceRight_purifiedState hP₀ hP₁ htr₀ htr₁
      obtain ⟨ω', hω', htr', hcmi'⟩ := case_one_extension_lt (D' := 3 * D + 2) hc₀ hcc'
        hφ_dm hφ_tr (hCMI.symm ▸ hpos) (by rw [hcard])
      exact ⟨ω', hω', htr', hCMI ▸ hcmi'⟩
    · by_cases hker : LinearMap.ker P₀.mulVecLin = LinearMap.ker P₁.mulVecLin
      · obtain ⟨ω', hω', htr', hcmi'⟩ := case_three_extension_lt (D' := 3 * D + 2) hc₀ hc₁
          hP₀ hP₁ htr₀ htr₁ hcc'.symm hker (by rw [hcard]; omega)
        exact ⟨ω', hω', htr', hCMI ▸ hcmi'⟩
      · obtain ⟨ω', hω', htr', hcmi'⟩ := case_two_extension_lt (D' := 3 * D + 2) hc₀ hP₀ hP₁
          htr₀ htr₁ hcc'.symm hker (hCMI.symm ▸ hpos) (by rw [hcard])
        exact ⟨ω', hω', htr', hCMI ▸ hcmi'⟩
  obtain ⟨ω', hω', htr', hlt'⟩ := hlt
  obtain ⟨_, -, -, -, hle₂⟩ :=
    exists_extension_eq_dimBoundedSquashedEntanglement (by omega : 1 ≤ 3 * D + 2) hρ
  calc dimBoundedSquashedEntanglement (3 * D + 2) (dephasedBell c)
      ≤ (1 / 2 : ℝ) * condMutualInfo ω' := hle₂ le_rfl ω' hω' htr'
    _ < (1 / 2 : ℝ) * condMutualInfo ω := by linarith
    _ = dimBoundedSquashedEntanglement D (dephasedBell c) := hval

/-- Existential no-cardinality-bound statement (`main.tex` line 53): for every `0 < c < 1` and
`D ≥ 1`, there exists `D' > D` such that `E_{D'}(ρ_c) < E_D(ρ_c)`. -/
theorem exists_gt_dimBoundedSquashedEntanglement_lt {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (D : ℕ) (hD : 1 ≤ D) :
    ∃ D' : ℕ, D < D' ∧
      dimBoundedSquashedEntanglement D' (dephasedBell c) <
        dimBoundedSquashedEntanglement D (dephasedBell c) :=
  ⟨3 * D + 2, by omega, dimBoundedSquashedEntanglement_three_mul_add_two_lt hc₀ hc₁ D hD⟩

/-- For all `0 < c < 1` and `D ≥ 1`, the squashed entanglement of `dephasedBell c` is strictly
smaller than its `D`-dimensionally bounded squashed entanglement (`main.tex` line 53). -/
theorem squashedEntanglement_lt_dimBoundedSquashedEntanglement {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (D : ℕ) (hD : 1 ≤ D) :
    squashedEntanglement (dephasedBell c) <
      dimBoundedSquashedEntanglement D (dephasedBell c) := by
  have hρ : (dephasedBell c).IsDensityMatrix := isDensityMatrix_dephasedBell (by linarith) hc₁.le
  exact (squashedEntanglement_le_dimBoundedSquashedEntanglement (by omega : 1 ≤ 3 * D + 2)
    hρ).trans_lt (dimBoundedSquashedEntanglement_three_mul_add_two_lt hc₀ hc₁ D hD)

/-- **Non-attainability of squashed entanglement on `Fin D`** (`main.tex` abstract line 37,
lines 53, 233): for `0 < c < 1` and every finite dimension `D ≥ 1`, no `D`-dimensional extension of
`dephasedBell c` achieves `(1 / 2) I(A : B | E)_ω = E_{sq}(ρ_c)`. -/
theorem not_exists_extension_eq_squashedEntanglement {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (D : ℕ) (hD : 1 ≤ D) :
    ¬ ∃ ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ,
      ω.IsDensityMatrix ∧ ω.partialTraceRight = dephasedBell c ∧
      (1 / 2 : ℝ) * condMutualInfo ω = squashedEntanglement (dephasedBell c) := by
  rintro ⟨ω, hω, htr, heq⟩
  have hρ : (dephasedBell c).IsDensityMatrix := isDensityMatrix_dephasedBell (by linarith) hc₁.le
  obtain ⟨_, -, -, -, hle⟩ := exists_extension_eq_dimBoundedSquashedEntanglement hD hρ
  have h1 : dimBoundedSquashedEntanglement D (dephasedBell c) ≤
      squashedEntanglement (dephasedBell c) := heq ▸ hle le_rfl ω hω htr
  exact h1.not_gt (squashedEntanglement_lt_dimBoundedSquashedEntanglement hc₀ hc₁ D hD)

/-- **Universe-polymorphic non-attainability of squashed entanglement** (`main.tex` lines 37, 53,
233): for `0 < c < 1` and any finite conditioning type `E`, no density-matrix extension `ω` of
`dephasedBell c` on `(Fin 2 × Fin 2) × E` achieves `(1 / 2) I(A : B | E)_ω = E_{sq}(ρ_c)`. -/
theorem not_exists_fintype_extension_eq_squashedEntanglement {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (E : Type*) [Fintype E] [DecidableEq E] :
    ¬ ∃ ω : Matrix ((Fin 2 × Fin 2) × E) ((Fin 2 × Fin 2) × E) ℂ,
      ω.IsDensityMatrix ∧ ω.partialTraceRight = dephasedBell c ∧
      (1 / 2 : ℝ) * condMutualInfo ω = squashedEntanglement (dephasedBell c) := by
  rintro ⟨ω, hω, htr, heq⟩
  have hne : Nonempty ((Fin 2 × Fin 2) × E) := hω.nonempty
  have : Nonempty E := ⟨(Classical.arbitrary ((Fin 2 × Fin 2) × E)).2⟩
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let ω' := ω.submatrix (Equiv.prodCongrRight fun _ ↦ e) (Equiv.prodCongrRight fun _ ↦ e)
  exact not_exists_extension_eq_squashedEntanglement hc₀ hc₁ (Fintype.card E) Fintype.card_pos
    ⟨ω', (Matrix.isDensityMatrix_submatrix_equiv _).mpr hω,
      by rw [partialTraceRight_submatrix_prodCongrRight, htr],
      by rw [condMutualInfo_submatrix_prodCongrRight, heq]⟩

/-- Concrete non-vacuity witness for `dephasedBell (1 / 2)` on `D = 2` (`E = Fin 2`):
`dephasedBell (1 / 2)` is a valid two-qubit density matrix with `E_8(ρ_{1/2}) < E_2(ρ_{1/2})`
and `E_{sq}(ρ_{1/2}) < E_2(ρ_{1/2})`, and no `Fin 2` extension attains `E_{sq}(ρ_{1/2})`. -/
theorem exists_dephasedBell_half_witness :
    ∃ (c : ℝ) (D : ℕ), 0 < c ∧ c < 1 ∧ 1 < D ∧
      (dephasedBell c).IsDensityMatrix ∧
      dimBoundedSquashedEntanglement (3 * D + 2) (dephasedBell c) <
        dimBoundedSquashedEntanglement D (dephasedBell c) ∧
      squashedEntanglement (dephasedBell c) <
        dimBoundedSquashedEntanglement D (dephasedBell c) ∧
      ¬ ∃ ω : Matrix ((Fin 2 × Fin 2) × Fin D) ((Fin 2 × Fin 2) × Fin D) ℂ,
        ω.IsDensityMatrix ∧ ω.partialTraceRight = dephasedBell c ∧
        (1 / 2 : ℝ) * condMutualInfo ω = squashedEntanglement (dephasedBell c) :=
  ⟨1 / 2, 2, by norm_num, by norm_num, by decide,
    isDensityMatrix_dephasedBell (by norm_num) (by norm_num),
    dimBoundedSquashedEntanglement_three_mul_add_two_lt (by norm_num) (by norm_num) 2 (by decide),
    squashedEntanglement_lt_dimBoundedSquashedEntanglement (by norm_num) (by norm_num) 2
      (by decide),
    not_exists_extension_eq_squashedEntanglement (by norm_num) (by norm_num) 2 (by decide)⟩

end MainTheorem

end Papers.arxiv_2609_14031
