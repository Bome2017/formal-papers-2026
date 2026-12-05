module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08152.MainStability
public import Papers.arxiv_2610_08152.DavisKahanLaplacian
public import PaperLib.LinearAlgebra.Matrix.BorderedGram
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Extensions: Oversampled, Regularized, and Learned-Dictionary D-Optimal Placement

Formalizes Section 7 (`\label{sec:extensions}`) of `ArXivPaper1_Final.tex`:
1. Oversampled D-optimality (`m ≥ K`, Section 7.1): Loewner sandwich, automatic conditioning,
   nondegeneracy, log-det stability (`\label{lem:over_logdet}`), and `\label{thm:over}`.
2. Regularized D-optimality (Section 7.2): `regObj`, Sylvester determinant identity and optimizer
   equivalence, uniform stability (`\label{lem:reg}`), and `\label{thm:reg}`.
3. Learned dictionaries (Section 7.3): `Matrix.colGram`, `dictOrthonormal`,
   `Matrix.colProjMatrix`, determinant scaling equivalences at `m = K` and `m ≥ K`, and the
   `n = 3, K = 2, m = 1` separating example.

## Source correspondence (`Section 7`, `\label{sec:extensions}`)

- Section 7.1 (`\label{subsec:oversampled}`): `infoMatrix_loewner_bounds`,
  `minEigenvalue_ge_det_of_infoMatrix`, `nondegenerate_oversampled`,
  `oversampled_logdet_stability` (`\label{lem:over_logdet}`),
  `oversampled_movement_bound` (`\label{thm:over}`), `oversampled_laplacian_movement_bound`.
- Section 7.2 (`\label{subsec:regularized}`): `regObj`, `compressedProj_add_smul_one_posDef`,
  `regObj_of_posSemidef`, `infoMatrix_add_smul_one_posDef`,
  `det_compressedProj_add_smul_one_eq_zpow`, `regObj_sub_infoMatrix_const`,
  `argmaxConfig_regObj_eq`, `regularized_logdet_stability` (`\label{lem:reg}`),
  `regularized_objective_loss`, `regularized_movement_bound` (`\label{thm:reg}`),
  `regularized_laplacian_movement_bound`.
- Section 7.3 (`\label{subsec:dictionary}`): `Matrix.colGram`, `Matrix.colGram_posSemidef`,
  `colGram_posDef_of_rank_eq`, `det_colGram_pos_of_rank_eq`, `sqrt_colGram_posDef_of_rank_eq`,
  `dictOrthonormal`, `Matrix.colProjMatrix`, `isOrthonormalBasisFor_dictOrthonormal`,
  `isRankKOrthProj_colProjMatrix`, `det_compressedProj_colProjMatrix_of_card_eq`,
  `det_compressedProj_colProjMatrix_eq_div_gram`,
  `argmaxConfig_undersampledObj_colProjMatrix_eq`, `det_infoMatrix_dictOrthonormal`,
  `argmaxConfig_oversampledObj_dictOrthonormal_eq`, `dict_raw_vs_proj_separating_example`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2610_08152

/-! ### Shared Private Matrix Helpers -/

section MatrixHelpers

private lemma posDef_of_posSemidef_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hdet : 0 < M.det) : M.PosDef := by
  rw [hM.isHermitian.posDef_iff_eigenvalues_pos]
  exact fun i ↦ lt_of_le_of_ne (hM.eigenvalues_nonneg i) fun h0 ↦ hdet.ne' <| by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm

private lemma eigenvalues_le_one_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_psd : P.PosSemidef) (h1P_psd : (1 - P).PosSemidef) (i : ι) :
    hP_psd.isHermitian.eigenvalues i ≤ 1 := by
  let b := hP_psd.isHermitian.eigenvectorBasis
  have hbi := hP_psd.isHermitian.mulVec_eigenvectorBasis i
  have hnn := h1P_psd.dotProduct_mulVec_nonneg (b i).ofLp
  have hnorm : dotProduct (b i).ofLp (b i).ofLp = 1 := by
    have hin : inner ℝ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hin
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hbi, dotProduct_smul,
    hnorm, smul_eq_mul, mul_one] at hnn
  linarith

private lemma minEigenvalue_ge_det_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH_psd : H.PosSemidef) (h1H_psd : (1 - H).PosSemidef)
    (hdet : 0 < H.det) : H.det ≤ hH_psd.isHermitian.minEigenvalue := by
  have hH_pos := posDef_of_posSemidef_det_pos hH_psd hdet
  obtain ⟨i₀, hi₀⟩ := hH_psd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  rw [hH_psd.isHermitian.det_eq_prod_eigenvalues, ← hi₀,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hprod_le : (∏ i ∈ Finset.univ.erase i₀, hH_psd.isHermitian.eigenvalues i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (hH_pos.eigenvalues_pos i).le)
      fun i _ ↦ eigenvalues_le_one_of_loewner hH_psd h1H_psd i
  exact mul_le_of_le_one_right (hH_pos.eigenvalues_pos i₀).le hprod_le

private lemma l2_opNorm_le_one_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_psd : P.PosSemidef) (h1P_psd : (1 - P).PosSemidef) : ‖P‖ ≤ 1 := by
  rw [hP_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hP_psd.eigenvalues_nonneg i)]
  exact eigenvalues_le_one_of_loewner hP_psd h1P_psd i

private lemma one_sub_diagSelector_posSemidef {V : Type*} [DecidableEq V] (S : Finset V) :
    (1 - diagSelector S : Matrix V V ℝ).PosSemidef := by
  have h1D_eq : (1 - diagSelector S : Matrix V V ℝ) =
      Matrix.diagonal (fun v : V ↦ if v ∈ S then (0 : ℝ) else 1) := by
    ext u v
    by_cases huv : u = v
    · subst huv; by_cases hu : u ∈ S <;> simp [diagSelector_apply, hu]
    · simp [diagSelector_apply, huv]
  exact h1D_eq ▸ Matrix.PosSemidef.diagonal fun v ↦ by split_ifs <;> norm_num

private lemma posSemidef_add_smul_one_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {τ : ℝ} (hτ : 0 < τ) : (M + τ • 1).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hM.isHermitian.add (Matrix.IsHermitian.smul_one_real τ), fun x hx ↦ ?_⟩
  have hM_nn := hM.dotProduct_mulVec_nonneg x
  have hxx : 0 < dotProduct x x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      fun h ↦ hx (dotProduct_self_eq_zero.mp h.symm)
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hM_nn ⊢
  linarith [mul_pos hτ hxx]

private lemma det_eq_prod_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.det = ∏ k : Fin (Fintype.card ι), hA.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hA.det_eq_prod_eigenvalues, ← Equiv.prod_comp e]
  exact Finset.prod_congr rfl fun k _ ↦ hA.eigenvalues_apply_equivOfCardEq k

private lemma eigenvalues₀_mul_posSemidef_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {K : ℕ} {U : Matrix V (Fin K) ℝ} (hU : Uᵀ * U = 1)
    {H : Matrix (Fin K) (Fin K) ℝ} (hH : H.PosSemidef) (hKn : K ≤ Fintype.card V)
    (hA : (U * H * Uᵀ).IsHermitian) (j : Fin (Fintype.card (Fin K))) :
    hA.eigenvalues₀ ⟨j.1, lt_of_lt_of_le (j.2.trans_eq (Fintype.card_fin K)) hKn⟩ =
      hH.isHermitian.eigenvalues₀ j := by
  classical
  have hU_adj : Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hU,
      Matrix.toLpLin_one]
  have hU_iso : ∀ x y : EuclideanSpace ℝ (Fin K),
      inner ℝ (U.toEuclideanLin x) (U.toEuclideanLin y) = inner ℝ x y := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact congrArg (inner ℝ · y) (congrArg (· x) hU_adj)
  have hU_inj : Function.Injective U.toEuclideanLin := fun x y hxy ↦ by
    have hnorm : inner ℝ (U.toEuclideanLin (x - y)) (U.toEuclideanLin (x - y)) = 0 := by
      rw [map_sub, hxy, sub_self, inner_zero_left]
    rw [hU_iso, inner_self_eq_zero] at hnorm; exact sub_eq_zero.mp hnorm
  let R : Submodule ℝ (EuclideanSpace ℝ V) := LinearMap.range U.toEuclideanLin
  have hRorth_dim : Module.finrank ℝ Rᗮ = Fintype.card V - K := by
    have hsum := Submodule.finrank_add_finrank_orthogonal R
    rw [LinearMap.finrank_range_of_inj hU_inj, finrank_euclideanSpace, Fintype.card_fin,
      finrank_euclideanSpace] at hsum; omega
  let b_orth := (stdOrthonormalBasis ℝ Rᗮ).reindex (finCongr hRorth_dim)
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  let w₀ : Fin (Fintype.card (Fin K)) ⊕ Fin (Fintype.card V - K) → EuclideanSpace ℝ V :=
    Sum.elim (fun k ↦ U.toEuclideanLin (v k)) (fun m ↦ (b_orth m : EuclideanSpace ℝ V))
  have hw₀_orth : Orthonormal ℝ w₀ := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    rcases i₁ with k1 | m1 <;> rcases i₂ with k2 | m2
    · simp [w₀, hU_iso, orthonormal_iff_ite.mp v.orthonormal k1 k2]
    · rw [ite_eq_right_iff.mpr (by simp)]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b_orth m2).2
    · rw [ite_eq_right_iff.mpr (by simp)]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b_orth m1).2
    · simpa [w₀] using orthonormal_iff_ite.mp b_orth.orthonormal m1 m2
  have hw₀_span : ⊤ ≤ Submodule.span ℝ (Set.range w₀) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hw₀_orth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hKn, finrank_euclideanSpace]
  let e_n : Fin (Fintype.card (Fin K)) ⊕ Fin (Fintype.card V - K) ≃ Fin (Fintype.card V) :=
    (Equiv.sumCongr (finCongr (Fintype.card_fin K)) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hKn)))
  let w := (OrthonormalBasis.mk hw₀_orth hw₀_span).reindex e_n
  let μ₀ := Sum.elim hH.isHermitian.eigenvalues₀ (fun _ : Fin (Fintype.card V - K) ↦ (0 : ℝ))
  let μ := μ₀ ∘ e_n.symm
  have he_inl : ∀ k, (e_n (Sum.inl k)).1 = k.1 := fun k ↦ by simp [e_n, finSumFinEquiv]
  have he_inr : ∀ m, (e_n (Sum.inr m)).1 = K + m.1 := fun m ↦ by simp [e_n, finSumFinEquiv]
  have hμ_anti : Antitone μ := fun i₁ i₂ hi ↦ by
    have h12 : (e_n (e_n.symm i₁)).1 ≤ (e_n (e_n.symm i₂)).1 := by
      simpa [e_n.apply_symm_apply] using Fin.le_def.mp hi
    rcases h1 : e_n.symm i₁ with k1 | m1 <;> rcases h2 : e_n.symm i₂ with k2 | m2 <;>
      simp only [μ, Function.comp_apply, μ₀, h1, h2, Sum.elim_inl, Sum.elim_inr]
    · rw [h1, h2, he_inl, he_inl] at h12; exact hH.isHermitian.eigenvalues₀_antitone h12
    · exact hH.eigenvalues₀_nonneg k1
    · rw [h1, h2, he_inr, he_inl] at h12
      have := k2.2.trans_eq (Fintype.card_fin K); omega
    · exact le_rfl
  have hw_eig : ∀ i, (U * H * Uᵀ).toEuclideanLin (w i) = μ i • w i := fun i ↦ by
    have hcomp : (U * H * Uᵀ).toEuclideanLin =
        U.toEuclideanLin ∘ₗ H.toEuclideanLin ∘ₗ Uᵀ.toEuclideanLin := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]
    rw [show (w i : EuclideanSpace ℝ V) = w₀ (e_n.symm i) by
      simp only [w, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk], hcomp]
    rcases h1 : e_n.symm i with k | m <;> simp only [Function.comp_apply, w₀, μ, μ₀, h1,
      Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply]
    · have hUtU : Uᵀ.toEuclideanLin (U.toEuclideanLin (v k)) = v k := congrArg (· (v k)) hU_adj
      have hv_eig := hT.apply_eigenvectorBasis finrank_euclideanSpace k
      change U.toEuclideanLin (H.toEuclideanLin (Uᵀ.toEuclideanLin (U.toEuclideanLin (v k)))) = _
      rw [hUtU, hv_eig]; simp only [RCLike.ofReal_real_eq_id, id_eq, map_smul]; rfl
    · have hUt_zero : Uᵀ.toEuclideanLin (b_orth m : EuclideanSpace ℝ V) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), ← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (b_orth m).2
      rw [hUt_zero, map_zero, map_zero, zero_smul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace w hμ_anti hw_eig
  have he_idx : e_n (Sum.inl j) =
      ⟨j.1, lt_of_lt_of_le (j.2.trans_eq (Fintype.card_fin K)) hKn⟩ := by ext; simp [he_inl]
  simpa only [Matrix.IsHermitian.eigenvalues₀, μ, Function.comp_apply, ← he_idx,
    Equiv.symm_apply_apply, μ₀, Sum.elim_inl] using
    congrFun heq ⟨j.1, lt_of_lt_of_le (j.2.trans_eq (Fintype.card_fin K)) hKn⟩

private lemma argmaxConfig_eq_of_add_const {V : Type*} (f g : Finset V → EReal) (m : ℕ) (c : ℝ)
    (hfg : ∀ S : Finset V, S.card = m → f S = g S + (c : EReal)) :
    argmaxConfig f m = argmaxConfig g m := by
  have hle_iff : ∀ a b : EReal, a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := fun a b ↦ by
    cases a using EReal.rec <;> cases b using EReal.rec <;> simp [← EReal.coe_add]
  ext S; simp only [mem_argmaxConfig_iff]
  constructor <;> rintro ⟨hScard, hmax⟩ <;> refine ⟨hScard, fun S' hS'card ↦ ?_⟩
  · have h := hmax S' hS'card; rwa [hfg S' hS'card, hfg S hScard, hle_iff] at h
  · rw [hfg S' hS'card, hfg S hScard, hle_iff]; exact hmax S' hS'card

private lemma log_det_div_eq_add_neg_log {d g : ℝ} (hg : 0 < g) :
    (if 0 < d / g then (Real.log (d / g) : EReal) else ⊥) =
      (if 0 < d then (Real.log d : EReal) else ⊥) + (-Real.log g : EReal) := by
  by_cases hpos : 0 < d
  · simp [div_pos hpos hg, hpos, Real.log_div hpos.ne' hg.ne', sub_eq_add_neg]
  · simp [hpos, div_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) hg.le, EReal.bot_add]

end MatrixHelpers

/-! ### 1. Oversampled D-Optimality (`m ≥ K`, Section 7.1) -/

section Oversampled

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Section 7.1 (L983): For `U : Matrix V (Fin K) ℝ` with `Uᵀ * U = 1`, `0 ⪯ infoMatrix U S ⪯ 1`.
-/
theorem infoMatrix_loewner_bounds {K : ℕ} {U : Matrix V (Fin K) ℝ} (hU : Uᵀ * U = 1)
    (S : Finset V) :
    (infoMatrix U S).PosSemidef ∧ (1 - infoMatrix U S).PosSemidef := by
  refine ⟨infoMatrix_posSemidef U S, ?_⟩
  have hsub : (1 - infoMatrix U S : Matrix (Fin K) (Fin K) ℝ) =
      Uᴴ * (1 - diagSelector S) * U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hU, infoMatrix_def]
  exact hsub ▸ (one_sub_diagSelector_posSemidef S).conjTranspose_mul_mul_same U

/-- Section 7.1 (L983): If `1 ≤ K`, `Uᵀ * U = 1`, and `0 < (infoMatrix U S).det`, then
`(infoMatrix U S).det ≤ minEigenvalue`. -/
theorem minEigenvalue_ge_det_of_infoMatrix {K : ℕ} (hK : 1 ≤ K) {U : Matrix V (Fin K) ℝ}
    (hU : Uᵀ * U = 1) {S : Finset V} (hdet : 0 < (infoMatrix U S).det) :
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    (infoMatrix U S).det ≤ (infoMatrix_posSemidef U S).isHermitian.minEigenvalue := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨hpsd, h1psd⟩ := infoMatrix_loewner_bounds hU S
  exact minEigenvalue_ge_det_of_loewner hpsd h1psd hdet

/-- Section 7.1 (L1012), oversampled nondegeneracy: for `IsRankKOrthProj Proj K`,
`IsOrthonormalBasisFor Proj U`, and `K ≤ m ≤ Fintype.card V`, some `m`-subset has
`0 < (infoMatrix U S).det` and every `S_star ∈ argmaxConfig (oversampledObj U) m` has
`0 < (infoMatrix U S_star).det`. -/
theorem nondegenerate_oversampled {Proj : Matrix V V ℝ} {K m : ℕ}
    (hProj : IsRankKOrthProj Proj K) {U : Matrix V (Fin K) ℝ}
    (hU : IsOrthonormalBasisFor Proj U) (hkm : K ≤ m) (hmV : m ≤ Fintype.card V) :
    (∃ S : Finset V, S.card = m ∧ 0 < (infoMatrix U S).det) ∧
    ∀ S_star ∈ argmaxConfig (oversampledObj U) m,
      0 < (infoMatrix U S_star).det ∧
      oversampledObj U S_star = (Real.log (infoMatrix U S_star).det : EReal) := by
  obtain ⟨⟨S₀, hS₀card, hS₀det⟩, _⟩ := nondegenerate_undersampled hProj (le_refl K)
  have hH₀_det : 0 < (infoMatrix U S₀).det := by
    rwa [← det_compressedProj_eq_det_infoMatrix_of_card_eq hU.2.symm hS₀card]
  have hH₀_pos := posDef_of_posSemidef_det_pos (infoMatrix_posSemidef U S₀) hH₀_det
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq (hS₀card.symm ▸ hkm) hmV
  have hex : ∃ S : Finset V, S.card = m ∧ 0 < (infoMatrix U S).det := by
    refine ⟨S, hScard, ?_⟩
    have hdiff_diag : diagSelector S - diagSelector S₀ =
        Matrix.diagonal (fun v : V ↦ if v ∈ S ∧ v ∉ S₀ then (1 : ℝ) else 0) := by
      ext u v; by_cases huv : u = v
      · subst huv; by_cases huS : u ∈ S <;> by_cases huS₀ : u ∈ S₀ <;>
          first | exact absurd (hS₀S huS₀) huS | simp [diagSelector_apply, huS, huS₀]
      · simp [diagSelector_apply, huv]
    have hdiff_psd : (infoMatrix U S - infoMatrix U S₀).PosSemidef := by
      have hD_psd : (diagSelector S - diagSelector S₀).PosSemidef :=
        hdiff_diag ▸ Matrix.PosSemidef.diagonal fun v ↦ by split_ifs <;> norm_num
      have hmul : infoMatrix U S - infoMatrix U S₀ =
          Uᴴ * (diagSelector S - diagSelector S₀) * U := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, infoMatrix_def, infoMatrix_def,
          Matrix.mul_sub, Matrix.sub_mul]
      exact hmul ▸ hD_psd.conjTranspose_mul_mul_same U
    exact Matrix.PosDef.det_pos <| Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨(infoMatrix_posSemidef U S).isHermitian, fun x hx ↦ by
        have h1 := hH₀_pos.dotProduct_mulVec_pos hx
        have h2 := hdiff_psd.dotProduct_mulVec_nonneg x
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1 h2 ⊢; linarith⟩
  refine ⟨hex, fun S_star hS_star ↦ ?_⟩
  obtain ⟨S₁, hS₁card, hS₁det⟩ := hex
  have hle : oversampledObj U S₁ ≤ oversampledObj U S_star := hS_star.2 S₁ hS₁card
  rw [oversampledObj_of_det_pos hS₁det] at hle
  have hdet_pos : 0 < (infoMatrix U S_star).det := by_contra fun hnp ↦ by
    rw [oversampledObj_of_det_nonpos (not_lt.mp hnp)] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle
  exact ⟨hdet_pos, oversampledObj_of_det_pos hdet_pos⟩

/-- Lemma 7.1 (`\label{lem:over_logdet}`): for rank-`K` projectors `Proj_t, Proj_next` (`1 ≤ K`)
with bases `U_t, U_next`, if `c_S := (infoMatrix_posSemidef U_t S).isHermitian.minEigenvalue > 0`,
`‖Proj_t - Proj_next‖ ≤ r`, and `r ≤ c_S / 4`, then `(infoMatrix U_next S).PosDef` and
`|Real.log (infoMatrix U_t S).det - Real.log (infoMatrix U_next S).det| ≤ 4 * K * r / c_S`. -/
theorem oversampled_logdet_stability {Proj_t Proj_next : Matrix V V ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {U_t U_next : Matrix V (Fin K) ℝ}
    (hU_t : IsOrthonormalBasisFor Proj_t U_t) (hU_next : IsOrthonormalBasisFor Proj_next U_next)
    (S : Finset V)
    (hc_pos :
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      0 < (infoMatrix_posSemidef U_t S).isHermitian.minEigenvalue)
    {r : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r)
    (hr_le :
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      r ≤ (infoMatrix_posSemidef U_t S).isHermitian.minEigenvalue / 4) :
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    (infoMatrix U_next S).PosDef ∧
      |Real.log (infoMatrix U_t S).det - Real.log (infoMatrix U_next S).det| ≤
        4 * (K : ℝ) * r / (infoMatrix_posSemidef U_t S).isHermitian.minEigenvalue := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set H_t := infoMatrix U_t S
  set H_next := infoMatrix U_next S
  set c_S := (infoMatrix_posSemidef U_t S).isHermitian.minEigenvalue
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans hr_norm
  have hKn : K ≤ Fintype.card V := by
    have hid : (1 : Matrix (Fin K) (Fin K) ℝ).rank = K := by simp
    calc K = (U_tᵀ * U_t).rank := by rw [hU_t.1, hid]
      _ ≤ U_t.rank := Matrix.rank_mul_le_right U_tᵀ U_t
      _ ≤ Fintype.card V := Matrix.rank_le_card_height U_t
  let A_t := Proj_t * diagSelector S * Proj_t
  let A_next := Proj_next * diagSelector S * Proj_next
  have hA_t_eq : A_t = U_t * H_t * U_tᵀ := by
    simp only [A_t, H_t, infoMatrix_def, ← hU_t.2, Matrix.mul_assoc]
  have hA_next_eq : A_next = U_next * H_next * U_nextᵀ := by
    simp only [A_next, H_next, infoMatrix_def, ← hU_next.2, Matrix.mul_assoc]
  have hD_psd : (diagSelector S).PosSemidef := by
    rw [diagSelector_def]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (rowSelector S)
  have hD_norm : ‖diagSelector S‖ ≤ 1 :=
    l2_opNorm_le_one_of_loewner hD_psd (one_sub_diagSelector_posSemidef S)
  have hPt_norm : ‖Proj_t‖ ≤ 1 :=
    l2_opNorm_le_one_of_loewner hProj_t.posSemidef hProj_t.one_sub_posSemidef
  have hPn_norm : ‖Proj_next‖ ≤ 1 :=
    l2_opNorm_le_one_of_loewner hProj_next.posSemidef hProj_next.one_sub_posSemidef
  have hnorm3 : ∀ X Y Z : Matrix V V ℝ, ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hA_norm : ‖A_next - A_t‖ ≤ 2 * r := by
    have hdiff : A_t - A_next = (Proj_t - Proj_next) * diagSelector S * Proj_t +
        Proj_next * diagSelector S * (Proj_t - Proj_next) := by
      simp only [A_t, A_next]; noncomm_ring
    rw [norm_sub_rev, hdiff]
    have h1 : ‖(Proj_t - Proj_next) * diagSelector S * Proj_t‖ ≤ r :=
      (hnorm3 _ _ _).trans ((mul_le_mul (mul_le_mul hr_norm hD_norm (norm_nonneg _) hr_nonneg)
        hPt_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖Proj_next * diagSelector S * (Proj_t - Proj_next)‖ ≤ r :=
      (hnorm3 _ _ _).trans ((mul_le_mul (mul_le_mul hPn_norm hD_norm (norm_nonneg _) zero_le_one)
        hr_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    linarith [norm_add_le ((Proj_t - Proj_next) * diagSelector S * Proj_t)
      (Proj_next * diagSelector S * (Proj_t - Proj_next))]
  have hHt_psd := infoMatrix_posSemidef U_t S
  have hHn_psd := infoMatrix_posSemidef U_next S
  have hAt_psd : A_t.PosSemidef := hA_t_eq ▸ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hHt_psd.mul_mul_conjTranspose_same U_t
  have hAn_psd : A_next.PosSemidef := hA_next_eq ▸ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hHn_psd.mul_mul_conjTranspose_same U_next
  have hAt_herm : (U_t * H_t * U_tᵀ).IsHermitian := hA_t_eq ▸ hAt_psd.isHermitian
  have hAn_herm : (U_next * H_next * U_nextᵀ).IsHermitian := hA_next_eq ▸ hAn_psd.isHermitian
  have hweyl_H : ∀ j : Fin (Fintype.card (Fin K)),
      |hHn_psd.isHermitian.eigenvalues₀ j - hHt_psd.isHermitian.eigenvalues₀ j| ≤ 2 * r := by
    intro j
    rw [← eigenvalues₀_mul_posSemidef_mul_transpose hU_next.1 hHn_psd hKn hAn_herm j,
      ← eigenvalues₀_mul_posSemidef_mul_transpose hU_t.1 hHt_psd hKn hAt_herm j]
    exact (hAn_herm.abs_eigenvalues₀_sub_le_norm hAt_herm
      ⟨j.1, lt_of_lt_of_le (j.2.trans_eq (Fintype.card_fin K)) hKn⟩).trans
      (by rwa [← hA_next_eq, ← hA_t_eq])
  have hHt_eig_ge : ∀ j, c_S ≤ hHt_psd.isHermitian.eigenvalues₀ j := fun j ↦ by
    rw [← hHt_psd.isHermitian.eigenvalues_apply_equivOfCardEq j]
    exact hHt_psd.isHermitian.minEigenvalue_le_eigenvalues _
  have hHn_eig_ge : ∀ j, c_S / 2 ≤ hHn_psd.isHermitian.eigenvalues₀ j := fun j ↦ by
    linarith [(abs_sub_le_iff.mp (hweyl_H j)).2, hHt_eig_ge j]
  have hHn_pos : H_next.PosDef := posDef_of_posSemidef_det_pos hHn_psd <| by
    rw [det_eq_prod_eigenvalues₀ hHn_psd.isHermitian]
    exact Finset.prod_pos fun j _ ↦ by linarith [hHn_eig_ge j]
  refine ⟨hHn_pos, ?_⟩
  let x := fun j ↦ (hHn_psd.isHermitian.eigenvalues₀ j - hHt_psd.isHermitian.eigenvalues₀ j) /
    hHt_psd.isHermitian.eigenvalues₀ j
  have hx_abs : ∀ j, |x j| ≤ 2 * r / c_S := fun j ↦ by
    have hj_pos := lt_of_lt_of_le hc_pos (hHt_eig_ge j)
    dsimp only [x]; rw [abs_div, abs_of_pos hj_pos]
    exact div_le_div₀ (by positivity) (hweyl_H j) hc_pos (hHt_eig_ge j)
  have hx_half : ∀ j, |x j| ≤ 1 / 2 := fun j ↦
    (hx_abs j).trans ((div_le_iff₀ hc_pos).mpr (by linarith))
  have hx_one_add : ∀ j,
      1 + x j = hHn_psd.isHermitian.eigenvalues₀ j / hHt_psd.isHermitian.eigenvalues₀ j := by
    intro j; have hj_ne := (lt_of_lt_of_le hc_pos (hHt_eig_ge j)).ne'
    dsimp only [x]; field_simp [hj_ne]; ring
  have hHt_pos := hHt_psd.isHermitian.posDef_iff_minEigenvalue_pos.mpr hc_pos
  have hlog_sub : Real.log H_next.det - Real.log H_t.det = ∑ j, Real.log (1 + x j) := by
    rw [← Real.log_div hHn_pos.det_pos.ne' hHt_pos.det_pos.ne',
      det_eq_prod_eigenvalues₀ hHn_psd.isHermitian,
      det_eq_prod_eigenvalues₀ hHt_psd.isHermitian, ← Finset.prod_div_distrib,
      Finset.prod_congr rfl fun j _ ↦ (hx_one_add j).symm]
    exact Real.log_prod fun j _ ↦ by linarith [(abs_le.mp (hx_half j)).1]
  rw [abs_sub_comm, hlog_sub]
  calc |∑ j, Real.log (1 + x j)|
      ≤ ∑ j, |Real.log (1 + x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, 2 * |x j| := Finset.sum_le_sum fun j _ ↦ abs_log_one_add_le_two_mul_abs (hx_half j)
    _ ≤ ∑ _j : Fin (Fintype.card (Fin K)), 2 * (2 * r / c_S) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_abs j) zero_le_two
    _ = 4 * (K : ℝ) * r / c_S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Theorem 7.2 (`\label{thm:over}`), oversampled movement bound (`m ≥ K`). -/
theorem oversampled_movement_bound {G_mv : SimpleGraph V} {Proj_t Proj_next : Matrix V V ℝ}
    {K m : ℕ} (hK : 1 ≤ K) (hkm : K ≤ m) (hmV : m ≤ Fintype.card V)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {U_t U_next : Matrix V (Fin K) ℝ}
    (hU_t : IsOrthonormalBasisFor Proj_t U_t) (hU_next : IsOrthonormalBasisFor Proj_next U_next)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (oversampledObj U_t) m)
    {r : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r)
    (hsmall1 : r ≤ (infoMatrix U_t S_star).det / 8)
    (hsmall2 : 4 * (K : ℝ) * r / (infoMatrix U_t S_star).det ≤ Real.log 2) :
    let dStarOv := (infoMatrix U_t S_star).det
    (∀ S ∈ argmaxConfig (oversampledObj U_next) m,
      0 < (infoMatrix U_t S).det ∧
      Real.log dStarOv - Real.log (infoMatrix U_t S).det ≤ 3 * (4 * (K : ℝ) * r / dStarOv)) ∧
    (∀ P : ℕ,
      ((12 * (K : ℝ) * r / dStarOv : ℝ) : EReal) <
        distanceMargin G_mv (oversampledObj U_t) m S_star P →
      ∀ S ∈ argmaxConfig (oversampledObj U_next) m,
        bottleneckDist G_mv S_star S ≤ P) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set dStarOv := (infoMatrix U_t S_star).det
  set etaOv := 4 * (K : ℝ) * r / dStarOv
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans hr_norm
  have hdStar_pos := (nondegenerate_oversampled hProj_t hU_t hkm hmV).2 S_star hS_star |>.1
  have hcStar_ge := minEigenvalue_ge_det_of_infoMatrix hK hU_t.1 hdStar_pos
  obtain ⟨hHstar_next_pos, hlog_star⟩ := oversampled_logdet_stability hK hProj_t hProj_next
    hU_t hU_next S_star (lt_of_lt_of_le hdStar_pos hcStar_ge) hr_norm (by linarith)
  have hlog_star_le : |Real.log dStarOv - Real.log (infoMatrix U_next S_star).det| ≤ etaOv :=
    hlog_star.trans (div_le_div_of_nonneg_left (by positivity) hdStar_pos hcStar_ge)
  have ha : ∀ S ∈ argmaxConfig (oversampledObj U_next) m,
      0 < (infoMatrix U_t S).det ∧
      Real.log dStarOv - Real.log (infoMatrix U_t S).det ≤ 3 * etaOv := by
    intro S hS
    have hopt_next := hS.2 S_star hS_star.1
    rw [oversampledObj_of_det_pos hHstar_next_pos.det_pos] at hopt_next
    have hHS_next_det_pos : 0 < (infoMatrix U_next S).det := by_contra fun hnp ↦ by
      rw [oversampledObj_of_det_nonpos (not_lt.mp hnp)] at hopt_next
      exact not_le_of_gt (EReal.bot_lt_coe _) hopt_next
    rw [oversampledObj_of_det_pos hHS_next_det_pos] at hopt_next
    norm_cast at hopt_next
    have hlogS_next_ge : Real.log dStarOv - etaOv ≤ Real.log (infoMatrix U_next S).det := by
      linarith [(abs_le.mp hlog_star_le).2]
    have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp (-etaOv) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr hsmall2).trans_eq
        (Real.exp_log zero_lt_two))
    have hdetS_next_ge : dStarOv / 2 ≤ (infoMatrix U_next S).det := by
      have hexp := Real.exp_le_exp.mpr hlogS_next_ge
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hdStar_pos,
        Real.exp_log hHS_next_det_pos] at hexp
      linarith [mul_le_mul_of_nonneg_left hexp_ge hdStar_pos.le]
    have hcS_next_ge :=
      hdetS_next_ge.trans (minEigenvalue_ge_det_of_infoMatrix hK hU_next.1 hHS_next_det_pos)
    obtain ⟨hHS_t_pos, hlog_S⟩ := oversampled_logdet_stability (r := r) hK hProj_next hProj_t
      hU_next hU_t S (by linarith) (norm_sub_rev Proj_next Proj_t ▸ hr_norm) (by linarith)
    have hlog_S_le :
        |Real.log (infoMatrix U_next S).det - Real.log (infoMatrix U_t S).det| ≤ 2 * etaOv :=
      hlog_S.trans <|
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hcS_next_ge).trans_eq
          (by simp only [etaOv]; ring)
    refine ⟨hHS_t_pos.det_pos, ?_⟩
    linarith [(abs_le.mp hlog_star_le).2, (abs_le.mp hlog_S_le).2]
  refine ⟨ha, fun P hmargin S hS ↦ ?_⟩
  by_contra hfar; push Not at hfar
  obtain ⟨hHS_t_pos, hloss⟩ := ha S hS
  have hM_le := distanceMargin_le_of_far (oversampledObj U_t) S_star hS.1
    (bottleneckDist_comm G_mv S_star S ▸ hfar)
  rw [oversampledObj_of_det_pos hdStar_pos, oversampledObj_of_det_pos hHS_t_pos,
    ← EReal.coe_sub] at hM_le
  have hlt := lt_of_lt_of_le hmargin hM_le
  norm_cast at hlt; push_cast at hlt
  have hloss' : Real.log dStarOv - Real.log (infoMatrix U_t S).det ≤ 12 * (K : ℝ) * r / dStarOv :=
    hloss.trans_eq (by simp only [etaOv]; ring)
  linarith

/-- Theorem 7.2 (`\label{thm:over}`), Laplacian specialization under Assumption 4.1 (`m ≥ K`). -/
theorem oversampled_laplacian_movement_bound
    {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ} {K m : ℕ}
    (hkm : K ≤ m) (hmV : m ≤ Fintype.card V) (hPert : IsLaplacianPerturbation G_mv w_t w_next K)
    {Proj_t Proj_next : Matrix V V ℝ}
    {hL_t : (SimpleGraph.weightedLapMatrix G_mv w_t).IsHermitian}
    {hL_next : (SimpleGraph.weightedLapMatrix G_mv w_next).IsHermitian}
    (hProj_t : IsLowFreqSpectralProj hL_t K Proj_t)
    (hProj_next : IsLowFreqSpectralProj hL_next K Proj_next)
    {U_t U_next : Matrix V (Fin K) ℝ}
    (hU_t : IsOrthonormalBasisFor Proj_t U_t) (hU_next : IsOrthonormalBasisFor Proj_next U_next)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (oversampledObj U_t) m)
    (hsmall1 : 4 * ‖SimpleGraph.weightedLapMatrix G_mv w_t -
        SimpleGraph.weightedLapMatrix G_mv w_next‖ /
        spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K ≤
      (infoMatrix U_t S_star).det / 8)
    (hsmall2 : 16 * (K : ℝ) *
        ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖ /
        ((infoMatrix U_t S_star).det *
          spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K) ≤ Real.log 2) :
    let ε := ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖
    let δ := spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K
    let dStarOv := (infoMatrix U_t S_star).det
    ∀ P : ℕ, ((48 * (K : ℝ) * ε / (dStarOv * δ) : ℝ) : EReal) <
        distanceMargin G_mv (oversampledObj U_t) m S_star P →
      ∀ S ∈ argmaxConfig (oversampledObj U_next) m,
        bottleneckDist G_mv S_star S ≤ P := by
  intro ε δ dStarOv P hmargin S hS
  obtain ⟨_, hdk⟩ := davis_kahan_proj_drift hPert
  obtain ⟨hdk1, hdk2, hdk3⟩ := hdk hProj_t hProj_next
  have hr_norm : ‖Proj_t - Proj_next‖ ≤ 4 * ε / δ := hdk1.trans (hdk2.trans hdk3)
  rcases (IsLowFreqSpectralProj_def hL_t K Proj_t).mp hProj_t with ⟨_, U_t', hU_t', _⟩
  rcases (IsLowFreqSpectralProj_def hL_next K Proj_next).mp hProj_next with
    ⟨_, U_next', hU_next', _⟩
  have hProj_t_rank : IsRankKOrthProj Proj_t K := isRankKOrthProj_of_isOrthonormalBasisFor hU_t'
  have hProj_next_rank : IsRankKOrthProj Proj_next K :=
    isRankKOrthProj_of_isOrthonormalBasisFor hU_next'
  have hsmall2' : 4 * (K : ℝ) * (4 * ε / δ) / dStarOv ≤ Real.log 2 := by
    have heq : 4 * (K : ℝ) * (4 * ε / δ) / dStarOv = 16 * (K : ℝ) * ε / (dStarOv * δ) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rwa [heq]
  have h12 : 12 * (K : ℝ) * (4 * ε / δ) / dStarOv = 48 * (K : ℝ) * ε / (dStarOv * δ) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  obtain ⟨_, hmov⟩ := oversampled_movement_bound (G_mv := G_mv) hPert.one_le_K hkm hmV
    hProj_t_rank hProj_next_rank hU_t hU_next hS_star hr_norm hsmall1 hsmall2'
  rw [h12] at hmov
  exact hmov P hmargin S hS

end Oversampled

/-! ### 2. Regularized D-Optimality (Section 7.2) -/

section RegularizedDef

variable {W : Type*} [DecidableEq W]

/-- Regularized D-optimality log-determinant objective `F_s^τ(S) = log det(C_s(S) + τ I_m)`. -/
def regObj (Proj : Matrix W W ℝ) (τ : ℝ) (S : Finset W) : EReal :=
  if 0 < (compressedProj Proj S + τ • 1).det then
    (Real.log (compressedProj Proj S + τ • 1).det : EReal)
  else ⊥

theorem regObj_def (Proj : Matrix W W ℝ) (τ : ℝ) (S : Finset W) :
    regObj Proj τ S =
      if 0 < (compressedProj Proj S + τ • 1).det then
        (Real.log (compressedProj Proj S + τ • 1).det : EReal)
      else ⊥ := by rfl

@[simp]
theorem regObj_of_det_pos {Proj : Matrix W W ℝ} {τ : ℝ} {S : Finset W}
    (hdet : 0 < (compressedProj Proj S + τ • 1).det) :
    regObj Proj τ S = (Real.log (compressedProj Proj S + τ • 1).det : EReal) := by
  simp [regObj_def, hdet]

@[simp]
theorem regObj_of_det_nonpos {Proj : Matrix W W ℝ} {τ : ℝ} {S : Finset W}
    (hdet : (compressedProj Proj S + τ • 1).det ≤ 0) : regObj Proj τ S = ⊥ := by
  simp [regObj_def, not_lt.mpr hdet]

/-- For positive semidefinite `Proj` and `0 < τ`, `C(S) + τ • 1` is positive definite. -/
theorem compressedProj_add_smul_one_posDef {Proj : Matrix W W ℝ} (hProj : Proj.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (S : Finset W) : (compressedProj Proj S + τ • 1).PosDef :=
  posSemidef_add_smul_one_posDef (compressedProj_posSemidef hProj S) hτ

/-- When `Proj.PosSemidef` and `0 < τ`, `regObj Proj τ S` evaluates directly to
`(Real.log (compressedProj Proj S + τ • 1).det : EReal)`. -/
theorem regObj_of_posSemidef {Proj : Matrix W W ℝ} (hProj : Proj.PosSemidef) {τ : ℝ} (hτ : 0 < τ)
    (S : Finset W) : regObj Proj τ S = (Real.log (compressedProj Proj S + τ • 1).det : EReal) :=
  regObj_of_det_pos (compressedProj_add_smul_one_posDef hProj hτ S).det_pos

end RegularizedDef

section Regularized

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any `U` and `0 < τ`, `H(S) + τ • 1` is positive definite. -/
theorem infoMatrix_add_smul_one_posDef {K : ℕ} (U : Matrix V (Fin K) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (S : Finset V) : (infoMatrix U S + τ • 1).PosDef :=
  posSemidef_add_smul_one_posDef (infoMatrix_posSemidef U S) hτ

/-- Section 7.2 (L1090–1098), Sylvester determinant identity: for `Proj = U * Uᵀ` and `τ ≠ 0`,
`det(C(S) + τ I_m) = τ ^ ((S.card : ℤ) - (K : ℤ)) * det(H(S) + τ I_K)`. -/
theorem det_compressedProj_add_smul_one_eq_zpow {Proj : Matrix V V ℝ} {K : ℕ}
    {U : Matrix V (Fin K) ℝ} (hU : Proj = U * Uᵀ) {τ : ℝ} (hτ : τ ≠ 0) (S : Finset V) :
    (compressedProj Proj S + τ • 1).det =
      τ ^ ((S.card : ℤ) - (K : ℤ)) * (infoMatrix U S + τ • 1).det := by
  let US : Matrix S (Fin K) ℝ := U.submatrix (fun s : S ↦ s.1) id
  have hCS : compressedProj Proj S = US * USᵀ := by
    ext s₁ s₂; rw [compressedProj_apply, hU]; simp [US, Matrix.mul_apply, Matrix.transpose_apply]
  have hfacC : US * USᵀ + τ • (1 : Matrix S S ℝ) = τ • (1 + (τ⁻¹ • US) * USᵀ) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_comm]
  have hfacH : USᵀ * US + τ • (1 : Matrix (Fin K) (Fin K) ℝ) =
      τ • (1 + USᵀ * (τ⁻¹ • US)) := by
    rw [smul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_comm]
  rw [hCS, infoMatrix_eq_submatrix_transpose_mul U S, hfacC, hfacH, Matrix.det_smul,
    Matrix.det_smul, Matrix.det_one_add_mul_comm (τ⁻¹ • US) USᵀ]
  simp only [Fintype.card_coe, Fintype.card_fin]
  rw [show (τ : ℝ) ^ S.card = τ ^ ((S.card : ℤ) - (K : ℤ)) * τ ^ K by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hτ]; congr 1; omega, mul_assoc]

/-- Section 7.2 (L1099): For `0 < τ`, `regObj (U * Uᵀ) τ S` differs from the regularized `K × K`
information log-determinant only by `((S.card : ℝ) - (K : ℝ)) * Real.log τ`. -/
theorem regObj_sub_infoMatrix_const {K : ℕ} (U : Matrix V (Fin K) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (S : Finset V) :
    regObj (U * Uᵀ) τ S =
      ((Real.log (infoMatrix U S + τ • 1).det +
        ((S.card : ℝ) - (K : ℝ)) * Real.log τ : ℝ) : EReal) := by
  have hU_psd : (U * Uᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose U
  rw [regObj_of_posSemidef hU_psd hτ S, det_compressedProj_add_smul_one_eq_zpow rfl hτ.ne' S,
    Real.log_mul (zpow_pos hτ _).ne' (infoMatrix_add_smul_one_posDef U hτ S).det_pos.ne',
    Real.log_zpow, add_comm]
  push_cast; rfl

/-- Section 7.2 (L1099): For `0 < τ` and any `m`, `regObj (U * Uᵀ) τ` and the regularized
information log-determinant have the same `m`-subset maximizers. -/
theorem argmaxConfig_regObj_eq {K : ℕ} (U : Matrix V (Fin K) ℝ) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    argmaxConfig (regObj (U * Uᵀ) τ) m =
      argmaxConfig (fun S ↦ (Real.log (infoMatrix U S + τ • 1).det : EReal)) m :=
  argmaxConfig_eq_of_add_const _ _ m (((m : ℝ) - (K : ℝ)) * Real.log τ) fun S hS ↦ by
    rw [regObj_sub_infoMatrix_const U hτ S, hS, EReal.coe_add]

/-- Lemma 7.3 (`\label{lem:reg}`): uniform regularized log-determinant stability. -/
theorem regularized_logdet_stability {Proj_t Proj_next : Matrix V V ℝ}
    (hProj_t : Proj_t.PosSemidef) (hProj_next : Proj_next.IsSymm)
    {τ r : ℝ} (hτ : 0 < τ) (hr_norm : ‖Proj_t - Proj_next‖ ≤ r) (hr_le : r / τ ≤ 1 / 2)
    (S : Finset V) :
    (compressedProj Proj_t S + τ • 1).PosDef ∧
    (compressedProj Proj_next S + τ • 1).PosDef ∧
    |Real.log (compressedProj Proj_t S + τ • 1).det -
      Real.log (compressedProj Proj_next S + τ • 1).det| ≤
      2 * (S.card : ℝ) * r / τ := by
  have hX_pos := compressedProj_add_smul_one_posDef hProj_t hτ S
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans hr_norm
  by_cases hS : S.Nonempty
  · have : Nonempty S := hS.coe_sort
    set X := compressedProj Proj_t S + τ • 1
    set Y := compressedProj Proj_next S + τ • 1
    have hC_psd := compressedProj_posSemidef hProj_t S
    have hX_eq : X = τ • (1 : Matrix S S ℝ) + (1 : ℝ) • compressedProj Proj_t S := by
      simp only [X, one_smul, add_comm]
    have hc_ge : τ ≤ hX_pos.isHermitian.minEigenvalue := by
      have hX_herm' :
          (τ • (1 : Matrix S S ℝ) + (1 : ℝ) • compressedProj Proj_t S).IsHermitian :=
        hX_eq ▸ hX_pos.isHermitian
      rw [hX_pos.isHermitian.minEigenvalue_congr hX_eq hX_herm',
        Matrix.IsHermitian.minEigenvalue_def,
        hC_psd.isHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg τ zero_le_one hX_herm']
      linarith [hC_psd.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩]
    have hY_symm : Y.IsSymm :=
      (compressedProj_isSymm hProj_next S).add (Matrix.IsHermitian.smul_one_real τ).isSymm
    have hYX_norm : ‖Y - X‖ ≤ r := by
      have hsub : Y - X = compressedProj Proj_next S - compressedProj Proj_t S := by
        simp only [X, Y]; abel
      rw [hsub, norm_sub_rev]
      exact (compression_opNorm_le Proj_t Proj_next S).trans hr_norm
    have hrτ : r ≤ τ / 2 := by linarith [(div_le_iff₀ hτ).mp hr_le]
    obtain ⟨hY_pos, hlog_le⟩ := logdet_stability hX_pos hY_symm hYX_norm (by linarith)
    refine ⟨hX_pos, hY_pos, ?_⟩
    rw [abs_sub_comm]
    exact hlog_le.trans <| by
      simpa [Fintype.card_coe] using div_le_div_of_nonneg_left (by positivity) hτ hc_ge
  · have hScard0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    have hcard0 : Fintype.card S = 0 := by rw [Fintype.card_coe, hScard0]
    have : IsEmpty S := Fintype.card_eq_zero_iff.mp hcard0
    have hC_empty : (compressedProj Proj_next S).PosSemidef :=
      ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          exact (compressedProj_isSymm hProj_next S).eq,
       fun x ↦ by simp [Subsingleton.elim x 0]⟩
    refine ⟨hX_pos, posSemidef_add_smul_one_posDef hC_empty hτ, ?_⟩
    simp [Matrix.det_eq_one_of_card_eq_zero hcard0, hScard0]

/-- Section 7.2 (L1125–1132): Regularized old-objective loss bound `F_t^τ(S_star) - F_t^τ(S) ≤
4 * m * r / τ` for every `S ∈ argmaxConfig (regObj Proj_next τ) m`. -/
theorem regularized_objective_loss {Proj_t Proj_next : Matrix V V ℝ}
    (hProj_t : Proj_t.PosSemidef) (hProj_next : Proj_next.IsSymm)
    {m : ℕ} {τ r : ℝ} (hτ : 0 < τ)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (regObj Proj_t τ) m)
    (hr_norm : ‖Proj_t - Proj_next‖ ≤ r) (hr_le : r / τ ≤ 1 / 2)
    {S : Finset V} (hS : S ∈ argmaxConfig (regObj Proj_next τ) m) :
    Real.log (compressedProj Proj_t S_star + τ • 1).det -
      Real.log (compressedProj Proj_t S + τ • 1).det ≤ 4 * (m : ℝ) * r / τ := by
  obtain ⟨_, hXn_star, hlog_star⟩ :=
    regularized_logdet_stability hProj_t hProj_next hτ hr_norm hr_le S_star
  obtain ⟨_, hXn_S, hlog_S⟩ :=
    regularized_logdet_stability hProj_t hProj_next hτ hr_norm hr_le S
  rw [hS_star.1] at hlog_star; rw [hS.1] at hlog_S
  have hopt_next := hS.2 S_star hS_star.1
  rw [regObj_of_det_pos hXn_star.det_pos, regObj_of_det_pos hXn_S.det_pos] at hopt_next
  norm_cast at hopt_next
  have h4 : 2 * (m : ℝ) * r / τ + 2 * (m : ℝ) * r / τ = 4 * (m : ℝ) * r / τ := by ring
  linarith [(abs_le.mp hlog_star).2, (abs_le.mp hlog_S).1, h4]

/-- Theorem 7.4 (`\label{thm:reg}`): regularized movement bound. -/
theorem regularized_movement_bound {G_mv : SimpleGraph V} {Proj_t Proj_next : Matrix V V ℝ}
    (hProj_t : Proj_t.PosSemidef) (hProj_next : Proj_next.IsSymm)
    {m : ℕ} {τ r : ℝ} (hτ : 0 < τ)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (regObj Proj_t τ) m)
    (hr_norm : ‖Proj_t - Proj_next‖ ≤ r) (hr_le : r / τ ≤ 1 / 2) (P : ℕ)
    (hmargin : ((4 * (m : ℝ) * r / τ : ℝ) : EReal) <
      distanceMargin G_mv (regObj Proj_t τ) m S_star P) :
    ∀ S ∈ argmaxConfig (regObj Proj_next τ) m, bottleneckDist G_mv S_star S ≤ P := by
  intro S hS; by_contra hfar; push Not at hfar
  have hloss := regularized_objective_loss hProj_t hProj_next hτ hS_star hr_norm hr_le hS
  have hM_le := distanceMargin_le_of_far (regObj Proj_t τ) S_star hS.1
    (bottleneckDist_comm G_mv S_star S ▸ hfar)
  rw [regObj_of_posSemidef hProj_t hτ S_star, regObj_of_posSemidef hProj_t hτ S,
    ← EReal.coe_sub] at hM_le
  have hlt := lt_of_lt_of_le hmargin hM_le
  norm_cast at hlt; push_cast at hlt; linarith

/-- Theorem 7.4 (`\label{thm:reg}`), Laplacian specialization under Assumption 4.1. -/
theorem regularized_laplacian_movement_bound
    {G_mv : SimpleGraph V} {w_t w_next : V → V → ℝ} {K m : ℕ}
    (hPert : IsLaplacianPerturbation G_mv w_t w_next K)
    {Proj_t Proj_next : Matrix V V ℝ}
    {hL_t : (SimpleGraph.weightedLapMatrix G_mv w_t).IsHermitian}
    {hL_next : (SimpleGraph.weightedLapMatrix G_mv w_next).IsHermitian}
    (hProj_t : IsLowFreqSpectralProj hL_t K Proj_t)
    (hProj_next : IsLowFreqSpectralProj hL_next K Proj_next)
    {τ : ℝ} (hτ : 0 < τ)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (regObj Proj_t τ) m)
    (hr_le : 4 * ‖SimpleGraph.weightedLapMatrix G_mv w_t -
        SimpleGraph.weightedLapMatrix G_mv w_next‖ /
        (τ * spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K) ≤ 1 / 2) :
    let ε := ‖SimpleGraph.weightedLapMatrix G_mv w_t - SimpleGraph.weightedLapMatrix G_mv w_next‖
    let δ := spectralEigengap (SimpleGraph.weightedLapMatrix G_mv w_t) K
    ∀ P : ℕ, ((16 * (m : ℝ) * ε / (τ * δ) : ℝ) : EReal) <
        distanceMargin G_mv (regObj Proj_t τ) m S_star P →
      ∀ S ∈ argmaxConfig (regObj Proj_next τ) m,
        bottleneckDist G_mv S_star S ≤ P := by
  intro ε δ P hmargin S hS
  obtain ⟨_, hdk⟩ := davis_kahan_proj_drift hPert
  obtain ⟨hdk1, hdk2, hdk3⟩ := hdk hProj_t hProj_next
  have hr_norm : ‖Proj_t - Proj_next‖ ≤ 4 * ε / δ := hdk1.trans (hdk2.trans hdk3)
  rcases (IsLowFreqSpectralProj_def hL_t K Proj_t).mp hProj_t with ⟨_, U_t, hU_t, _⟩
  rcases (IsLowFreqSpectralProj_def hL_next K Proj_next).mp hProj_next with ⟨_, U_next, hU_next, _⟩
  have hProj_t_psd : Proj_t.PosSemidef :=
    (isRankKOrthProj_of_isOrthonormalBasisFor hU_t).posSemidef
  have hProj_next_symm : Proj_next.IsSymm :=
    (isRankKOrthProj_of_isOrthonormalBasisFor hU_next).1
  have hr_le' : (4 * ε / δ) / τ ≤ 1 / 2 := by
    have heq : (4 * ε / δ) / τ = 4 * ε / (τ * δ) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rwa [heq]
  have h4 : 4 * (m : ℝ) * (4 * ε / δ) / τ = 16 * (m : ℝ) * ε / (τ * δ) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hmov := regularized_movement_bound (G_mv := G_mv) hProj_t_psd hProj_next_symm hτ hS_star
    hr_norm hr_le' P
  rw [h4] at hmov
  exact hmov hmargin S hS

end Regularized

/-! ### 3. Dictionaries (Section 7.3) -/

section DictionaryGram

variable {V : Type*} [Fintype V]

/-- If `Ψ : Matrix V (Fin K) ℝ` has full column rank `K`, then `Matrix.colGram Ψ` is positive
definite. -/
theorem colGram_posDef_of_rank_eq {K : ℕ} {Ψ : Matrix V (Fin K) ℝ} (hrank : Ψ.rank = K) :
    (Matrix.colGram Ψ).PosDef := by
  have hinj := Ψ.rank_eq_card_iff_mulVec_injective.mp (by simpa using hrank)
  simpa [Matrix.colGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self Ψ hinj

/-- If `Ψ` has full column rank `K`, then `0 < (Matrix.colGram Ψ).det`. -/
theorem det_colGram_pos_of_rank_eq {K : ℕ} {Ψ : Matrix V (Fin K) ℝ} (hrank : Ψ.rank = K) :
    0 < (Matrix.colGram Ψ).det :=
  (colGram_posDef_of_rank_eq hrank).det_pos

/-- If `Ψ` has full column rank `K`, then `CFC.sqrt (Matrix.colGram Ψ)` is positive definite. -/
theorem sqrt_colGram_posDef_of_rank_eq {K : ℕ} {Ψ : Matrix V (Fin K) ℝ} (hrank : Ψ.rank = K) :
    (CFC.sqrt (Matrix.colGram Ψ)).PosDef := by
  have hG := colGram_posDef_of_rank_eq hrank
  set Sq := CFC.sqrt (Matrix.colGram Ψ)
  have hSq_psd : Sq.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Matrix.colGram Ψ))
  have hSq_sq : Sq * Sq = Matrix.colGram Ψ :=
    CFC.sqrt_mul_sqrt_self (Matrix.colGram Ψ) hG.posSemidef.nonneg
  refine posDef_of_posSemidef_det_pos hSq_psd ?_
  have hsq_pos : 0 < Sq.det ^ 2 := by rw [sq, ← Matrix.det_mul, hSq_sq]; exact hG.det_pos
  exact lt_of_le_of_ne hSq_psd.det_nonneg (Ne.symm fun h ↦ by simp [h] at hsq_pos)

/-- Orthonormalized dictionary `U := Ψ * (Ψᵀ * Ψ)⁻¹/² : Matrix V (Fin K) ℝ`. -/
def dictOrthonormal {K : ℕ} (Ψ : Matrix V (Fin K) ℝ) : Matrix V (Fin K) ℝ :=
  Ψ * (CFC.sqrt (Matrix.colGram Ψ))⁻¹

theorem dictOrthonormal_def {K : ℕ} (Ψ : Matrix V (Fin K) ℝ) :
    dictOrthonormal Ψ = Ψ * (CFC.sqrt (Matrix.colGram Ψ))⁻¹ := by rfl

private lemma sqrt_colGram_inv_props {K : ℕ} {Ψ : Matrix V (Fin K) ℝ} (hrank : Ψ.rank = K) :
    let Sq := CFC.sqrt (Matrix.colGram Ψ)
    Sq * Sq = Matrix.colGram Ψ ∧ IsUnit Sq.det ∧ Sq⁻¹.IsSymm ∧
      Sq⁻¹ * Sq⁻¹ = (Matrix.colGram Ψ)⁻¹ := by
  have hG := colGram_posDef_of_rank_eq hrank
  have hSq := sqrt_colGram_posDef_of_rank_eq hrank
  set Sq := CFC.sqrt (Matrix.colGram Ψ)
  have hSq_sq : Sq * Sq = Matrix.colGram Ψ :=
    CFC.sqrt_mul_sqrt_self (Matrix.colGram Ψ) hG.posSemidef.nonneg
  have hSq_unit : IsUnit Sq.det := isUnit_iff_ne_zero.mpr hSq.det_pos.ne'
  refine ⟨hSq_sq, hSq_unit, hSq.inv.isHermitian.isSymm, ?_⟩
  have h1 : (Sq * Sq) * (Sq⁻¹ * Sq⁻¹) = 1 := by
    calc (Sq * Sq) * (Sq⁻¹ * Sq⁻¹) = Sq * (Sq * Sq⁻¹) * Sq⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hSq_unit, Matrix.mul_one, Matrix.mul_nonsing_inv _ hSq_unit]
  rw [hSq_sq] at h1
  exact (Matrix.inv_eq_right_inv h1).symm

/-- Section 7.3 (L1145–1151): When `Ψ` has full column rank `K`, `dictOrthonormal Ψ` is an
orthonormal column basis for `Matrix.colProjMatrix Ψ`. -/
theorem isOrthonormalBasisFor_dictOrthonormal {K : ℕ} {Ψ : Matrix V (Fin K) ℝ}
    (hrank : Ψ.rank = K) :
    IsOrthonormalBasisFor (Matrix.colProjMatrix Ψ) (dictOrthonormal Ψ) := by
  obtain ⟨hSq_sq, hSq_unit, hSqinv_symm, hGinv_eq⟩ := sqrt_colGram_inv_props hrank
  set Sq := CFC.sqrt (Matrix.colGram Ψ)
  have hU_eq : dictOrthonormal Ψ = Ψ * Sq⁻¹ := by rw [dictOrthonormal_def]
  have hGt : Ψᵀ * Ψ = Sq * Sq := (Matrix.colGram_def Ψ).symm.trans hSq_sq.symm
  refine ⟨?_, ?_⟩
  · calc (dictOrthonormal Ψ)ᵀ * dictOrthonormal Ψ
        = (Sq⁻¹)ᵀ * Ψᵀ * (Ψ * Sq⁻¹) := by simp only [hU_eq, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Sq⁻¹ * (Ψᵀ * Ψ) * Sq⁻¹ := by rw [hSqinv_symm.eq]; simp only [Matrix.mul_assoc]
      _ = (Sq⁻¹ * Sq) * (Sq * Sq⁻¹) := by rw [hGt]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul Sq hSq_unit, Matrix.mul_nonsing_inv Sq hSq_unit, Matrix.one_mul]
  · calc dictOrthonormal Ψ * (dictOrthonormal Ψ)ᵀ
        = (Ψ * Sq⁻¹) * ((Sq⁻¹)ᵀ * Ψᵀ) := by simp only [hU_eq, Matrix.transpose_mul]
      _ = Ψ * (Sq⁻¹ * Sq⁻¹) * Ψᵀ := by rw [hSqinv_symm.eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.colProjMatrix Ψ := by rw [hGinv_eq, Matrix.colProjMatrix_def]

/-- Section 7.3 (L1150): When `Ψ` has rank `K`, `Matrix.colProjMatrix Ψ` is a rank-`K`
orthogonal projector. -/
theorem isRankKOrthProj_colProjMatrix {K : ℕ} {Ψ : Matrix V (Fin K) ℝ} (hrank : Ψ.rank = K) :
    IsRankKOrthProj (Matrix.colProjMatrix Ψ) K :=
  isRankKOrthProj_of_isOrthonormalBasisFor (isOrthonormalBasisFor_dictOrthonormal hrank)

end DictionaryGram

section DictionarySelection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Section 7.3 (L1160–1161): For `m = K` (`e : Fin K ≃ S`),
`det (Matrix.colProjMatrix Ψ)_{SS} = det (Ψ_{S})^2 / det (Ψᵀ Ψ)`. -/
theorem det_compressedProj_colProjMatrix_of_card_eq {K : ℕ} {Ψ : Matrix V (Fin K) ℝ}
    (hrank : Ψ.rank = K) {S : Finset V} (e : Fin K ≃ S) :
    (compressedProj (Matrix.colProjMatrix Ψ) S).det =
      (Ψ.submatrix (fun j : Fin K ↦ (e j).1) id).det ^ 2 / (Matrix.colGram Ψ).det := by
  let ΨS := Ψ.submatrix (fun j : Fin K ↦ (e j).1) id
  have hsub : (compressedProj (Matrix.colProjMatrix Ψ) S).submatrix e e =
      ΨS * (Matrix.colGram Ψ)⁻¹ * ΨSᵀ := by
    ext i j; simp [compressedProj_apply, Matrix.colProjMatrix_def, ΨS, Matrix.mul_apply]
  have hunit : IsUnit (Matrix.colGram Ψ).det :=
    isUnit_iff_ne_zero.mpr (det_colGram_pos_of_rank_eq hrank).ne'
  have hinv_det : (Matrix.colGram Ψ)⁻¹.det = (Matrix.colGram Ψ).det⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.det_one]
  rw [← Matrix.det_submatrix_equiv_self e (compressedProj (Matrix.colProjMatrix Ψ) S), hsub,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hinv_det]
  ring

/-- Section 7.3 (L1160–1161), index-free form for `S.card = K`. -/
theorem det_compressedProj_colProjMatrix_eq_div_gram {K : ℕ} {Ψ : Matrix V (Fin K) ℝ}
    (hrank : Ψ.rank = K) {S : Finset V} (hcard : S.card = K) :
    (compressedProj (Matrix.colProjMatrix Ψ) S).det =
      (compressedProj (Ψ * Ψᵀ) S).det / (Matrix.colGram Ψ).det := by
  let e : Fin K ≃ S := (S.equivFin.trans (finCongr hcard)).symm
  let ΨS := Ψ.submatrix (fun j : Fin K ↦ (e j).1) id
  have hraw : (compressedProj (Ψ * Ψᵀ) S).submatrix e e = ΨS * ΨSᵀ := by
    ext i j; simp [compressedProj_apply, ΨS, Matrix.mul_apply]
  have hdet_raw : (compressedProj (Ψ * Ψᵀ) S).det = ΨS.det ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self e (compressedProj (Ψ * Ψᵀ) S), hraw,
      Matrix.det_mul, Matrix.det_transpose, sq]
  rw [det_compressedProj_colProjMatrix_of_card_eq hrank e, hdet_raw]

/-- Section 7.3 (L1160–1161): When `Ψ` has rank `K` and `m = K`, maximizing
`undersampledObj (Matrix.colProjMatrix Ψ)` coincides with maximizing
`undersampledObj (Ψ * Ψᵀ)`. -/
theorem argmaxConfig_undersampledObj_colProjMatrix_eq {K : ℕ} {Ψ : Matrix V (Fin K) ℝ}
    (hrank : Ψ.rank = K) :
    argmaxConfig (undersampledObj (Matrix.colProjMatrix Ψ)) K =
      argmaxConfig (undersampledObj (Ψ * Ψᵀ)) K := by
  have hG_pos := det_colGram_pos_of_rank_eq hrank
  refine argmaxConfig_eq_of_add_const _ _ K (-Real.log (Matrix.colGram Ψ).det) fun S hS ↦ ?_
  rw [undersampledObj_def, undersampledObj_def,
    det_compressedProj_colProjMatrix_eq_div_gram hrank hS]
  exact log_det_div_eq_add_neg_log hG_pos

/-- Section 7.3 (L1162–1163): For any `S : Finset V` when `Ψ` has rank `K`,
`(infoMatrix (dictOrthonormal Ψ) S).det = (infoMatrix Ψ S).det / (Matrix.colGram Ψ).det`. -/
theorem det_infoMatrix_dictOrthonormal {K : ℕ} {Ψ : Matrix V (Fin K) ℝ}
    (hrank : Ψ.rank = K) (S : Finset V) :
    (infoMatrix (dictOrthonormal Ψ) S).det = (infoMatrix Ψ S).det / (Matrix.colGram Ψ).det := by
  obtain ⟨hSq_sq, _, hSqinv_symm, _⟩ := sqrt_colGram_inv_props hrank
  set Sq := CFC.sqrt (Matrix.colGram Ψ)
  have hU_eq : dictOrthonormal Ψ = Ψ * Sq⁻¹ := dictOrthonormal_def Ψ
  have hmul : infoMatrix (dictOrthonormal Ψ) S = Sq⁻¹ * infoMatrix Ψ S * Sq⁻¹ := by
    simp only [infoMatrix_def, hU_eq, Matrix.transpose_mul, hSqinv_symm.eq, Matrix.mul_assoc]
  rw [hmul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, ← mul_inv, ← Matrix.det_mul, hSq_sq, inv_mul_eq_div]

/-- Section 7.3 (L1162–1163): When `Ψ` has rank `K`, maximizing `oversampledObj (dictOrthonormal Ψ)`
coincides with maximizing `oversampledObj Ψ` for every `m`. -/
theorem argmaxConfig_oversampledObj_dictOrthonormal_eq {K : ℕ} {Ψ : Matrix V (Fin K) ℝ}
    (hrank : Ψ.rank = K) (m : ℕ) :
    argmaxConfig (oversampledObj (dictOrthonormal Ψ)) m = argmaxConfig (oversampledObj Ψ) m := by
  have hG_pos := det_colGram_pos_of_rank_eq hrank
  refine argmaxConfig_eq_of_add_const _ _ m (-Real.log (Matrix.colGram Ψ).det) fun S _ ↦ ?_
  rw [oversampledObj_def, oversampledObj_def, det_infoMatrix_dictOrthonormal hrank S]
  exact log_det_div_eq_add_neg_log hG_pos

private lemma det_compressedProj_singleton {W : Type*} [DecidableEq W]
    (M : Matrix W W ℝ) (v : W) : (compressedProj M {v}).det = M v v := by
  let e : Fin 1 ≃ ({v} : Finset W) :=
    { toFun := fun _ ↦ ⟨v, Finset.mem_singleton_self v⟩, invFun := fun _ ↦ 0,
      left_inv := fun i ↦ Fin.ext (by omega),
      right_inv := fun s ↦ Subtype.ext (Finset.mem_singleton.mp s.2).symm }
  rw [← Matrix.det_submatrix_equiv_self e (compressedProj M {v}), Matrix.det_fin_one]; rfl

/-- Section 7.3 (L1157–1160): Separating example with `n = 3`, `K = 2`, `m = 1` showing raw
row-volume selection uniquely chooses `{0}`, whereas `Matrix.colProjMatrix Ψ` ties `{0}` and
`{1}`. -/
theorem dict_raw_vs_proj_separating_example :
    let Ψ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![10, 0], ![0, 1], ![0, 0]]
    Ψ.rank = 2 ∧
    (∀ i : Fin 3, Matrix.colProjMatrix Ψ i i = (![1, 1, 0] : Fin 3 → ℝ) i) ∧
    (∀ S : Finset (Fin 3), S.card = 1 → S ≠ {0} →
      undersampledObj (Ψ * Ψᵀ) S < undersampledObj (Ψ * Ψᵀ) {0}) ∧
    argmaxConfig (undersampledObj (Ψ * Ψᵀ)) 1 = {{0}} ∧
    ({0} : Finset (Fin 3)) ∈ argmaxConfig (undersampledObj (Matrix.colProjMatrix Ψ)) 1 ∧
    ({1} : Finset (Fin 3)) ∈ argmaxConfig (undersampledObj (Matrix.colProjMatrix Ψ)) 1 ∧
    ({1} : Finset (Fin 3)) ∉ argmaxConfig (undersampledObj (Ψ * Ψᵀ)) 1 := by
  let Ψ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![10, 0], ![0, 1], ![0, 0]]
  have hgram : Matrix.colGram Ψ = Matrix.diagonal ![100, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.colGram_def, Ψ, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
  have hrank : Ψ.rank = 2 := by
    rw [← Matrix.rank_conjTranspose_mul_self Ψ, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.colGram_def, hgram, Matrix.rank_diagonal]
    simp [show ∀ i : Fin 2, (![100, 1] : Fin 2 → ℝ) i ≠ 0 by intro i; fin_cases i <;> norm_num]
  have hgram_inv : (Matrix.colGram Ψ)⁻¹ = Matrix.diagonal ![1 / 100, 1] :=
    Matrix.inv_eq_right_inv <| by
      rw [hgram, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hproj_eq : Matrix.colProjMatrix Ψ = Matrix.diagonal ![1, 1, 0] := by
    rw [Matrix.colProjMatrix_def, hgram_inv]
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Ψ, Fin.sum_univ_two]
  have hraw_eq : Ψ * Ψᵀ = Matrix.diagonal ![100, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Ψ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hdiag : ∀ i : Fin 3, Matrix.colProjMatrix Ψ i i = (![1, 1, 0] : Fin 3 → ℝ) i := fun i ↦ by
    rw [hproj_eq]; fin_cases i <;> simp
  have hraw_strict : ∀ S : Finset (Fin 3), S.card = 1 → S ≠ {0} →
      undersampledObj (Ψ * Ψᵀ) S < undersampledObj (Ψ * Ψᵀ) {0} := by
    intro S hScard hSne; obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
    have h0 : (compressedProj (Ψ * Ψᵀ) {0}).det = 100 := by
      rw [det_compressedProj_singleton, hraw_eq]; norm_num
    rw [undersampledObj_of_det_pos (S := {0}) (by linarith), h0]
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl
    · exact (hSne rfl).elim
    · have h1 : (compressedProj (Ψ * Ψᵀ) {1}).det = 1 := by
        rw [det_compressedProj_singleton, hraw_eq]; norm_num
      rw [undersampledObj_of_det_pos (S := {1}) (by linarith), h1, EReal.coe_lt_coe_iff,
        Real.log_one]
      exact Real.log_pos (by norm_num)
    · have h2 : (compressedProj (Ψ * Ψᵀ) {2}).det = 0 := by
        rw [det_compressedProj_singleton, hraw_eq]; norm_num
      rw [undersampledObj_of_det_nonpos h2.le]; exact EReal.bot_lt_coe _
  have hraw_argmax : argmaxConfig (undersampledObj (Ψ * Ψᵀ)) 1 = {{0}} := by
    ext S; simp only [mem_argmaxConfig_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hScard, hmax⟩ ↦ by_contra fun hne ↦
      not_lt_of_ge (hmax {0} (Finset.card_singleton 0)) (hraw_strict S hScard hne), ?_⟩
    rintro rfl; refine ⟨Finset.card_singleton 0, fun S' hS'card ↦ ?_⟩
    by_cases hS'0 : S' = {0}
    · subst hS'0; exact le_rfl
    · exact (hraw_strict S' hS'card hS'0).le
  have hproj_val_01 : ∀ v ∈ ({0, 1} : Finset (Fin 3)),
      undersampledObj (Matrix.colProjMatrix Ψ) {v} = (0 : EReal) := fun v hv ↦ by
    have hdet : (compressedProj (Matrix.colProjMatrix Ψ) {v}).det = 1 := by
      rw [det_compressedProj_singleton, hproj_eq]; fin_cases v <;> simp_all
    rw [undersampledObj_of_det_pos (by linarith), hdet, Real.log_one]; rfl
  have hproj_max : ∀ S' : Finset (Fin 3), S'.card = 1 →
      undersampledObj (Matrix.colProjMatrix Ψ) S' ≤ (0 : EReal) := fun S' hS'card ↦ by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS'card
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl
    · exact (hproj_val_01 0 (by simp)).le
    · exact (hproj_val_01 1 (by simp)).le
    · have h2 : (compressedProj (Matrix.colProjMatrix Ψ) {2}).det = 0 := by
        rw [det_compressedProj_singleton, hproj_eq]; norm_num
      rw [undersampledObj_of_det_nonpos h2.le]; exact bot_le
  refine ⟨hrank, hdiag, hraw_strict, hraw_argmax,
    ⟨Finset.card_singleton 0,
      fun S' hS' ↦ by rw [hproj_val_01 0 (by simp)]; exact hproj_max S' hS'⟩,
    ⟨Finset.card_singleton 1,
      fun S' hS' ↦ by rw [hproj_val_01 1 (by simp)]; exact hproj_max S' hS'⟩,
    by rw [hraw_argmax]; simp⟩

end DictionarySelection

end Papers.arxiv_2610_08152
