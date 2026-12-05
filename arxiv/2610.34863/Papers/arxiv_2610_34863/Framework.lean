module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manasa Suresh B P, Vinayak Ramkumar, Myna
   Vajha, "Constructions of Secure Convertible Codes", arXiv:2610.34863 (v1),
   https://arxiv.org/abs/2610.34863v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34863.Secrecy

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Secure Convertible Codes Framework (Section 3)

This module formalizes Section 3 of *Constructions of Secure Convertible Codes*
(`arXiv:2610.34863v1`):

* Block-diagonal precoder invertibility (`hasTwoSidedInverse_precoderDiag`) and rank preservation
  (`rank_mul_of_hasTwoSidedInverse`, `rank_submatrix_eq_card_iff_mulVec_eq_zero`).
* Section 3.1 ($\lambda^I \ge \lambda^F$): joint encoding (`initialCodewordsGe`,
  `finalCodewordsGe`), extended-generator consistency (`finalCodewordsGe_eq_vecMul_finalMsg`,
  `extFinalGen_merge`), **Lemma 2** (`lem_Gjointsecrecycondition`,
  `ITW_full_version.tex:548-553`), **Example 2** (`example2_extFinalGen_zero`,
  `example2_extFinalGen_one`, `ITW_full_version.tex:622-660`), and **Remark 1**
  (`hasDecodingProperty_merge`, `hasDecodingProperty_split`, `ITW_full_version.tex:663-664`).
* Section 3.2 ($\lambda^I < \lambda^F$): symmetric joint encoding (`initialCodewordsLt`,
  `finalCodewordsLt`), extended-generator consistency (`initialCodewordsLt_eq_vecMul_initialMsg`,
  `extInitialGen_split`), and **Lemma 3** (`lem_Gjointsecrecycondition_general`,
  `ITW_full_version.tex:838-857`).
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_34863

/-! ### 1. Matrix Rank, Invertibility, and Block-Diagonal Precoder -/

section MatrixHelpers

variable {F : Type*} [Field F]

/-- Left multiplication by a matrix with a two-sided inverse preserves matrix rank. -/
theorem rank_mul_of_hasTwoSidedInverse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α β F} (hA : HasTwoSidedInverse A) (M : Matrix β γ F) :
    (A * M).rank = M.rank := by
  rcases (hasTwoSidedInverse_def A).mp hA with ⟨B, _, hBA⟩
  have hle₁ : (A * M).rank ≤ M.rank := Matrix.rank_mul_le_right A M
  have hle₂ : M.rank ≤ (A * M).rank := by
    calc M.rank = (B * (A * M)).rank := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
      _ ≤ (A * M).rank := Matrix.rank_mul_le_right B (A * M)
  exact le_antisymm hle₁ hle₂

/-- Reindexing rows by an equivalence preserves matrix rank. -/
theorem rank_submatrix_equiv_rows {α α' β : Type*} [Finite α] [Finite α'] [Fintype β]
    (M : Matrix α β F) (e : α' ≃ α) :
    (M.submatrix e id).rank = M.rank := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite α'
  have hsub : (M.submatrix e id).generatedBy = M.generatedBy := by
    apply le_antisymm <;> rw [Matrix.generatedBy_le_iff]
    · intro i
      exact Matrix.row_mem_generatedBy M (e i)
    · intro i
      have hi : M.row i = (M.submatrix e id).row (e.symm i) := by ext c; simp
      rw [hi]
      exact Matrix.row_mem_generatedBy (M.submatrix e id) (e.symm i)
  rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy, hsub]

/-- A column submatrix `G(:, B)` has full column rank `|B|` iff its right null space is trivial. -/
theorem rank_submatrix_eq_card_iff_mulVec_eq_zero {α ι : Type*} [Finite α]
    (G : Matrix α ι F) (B : Finset ι) :
    (G.submatrix id (Subtype.val : B → ι)).rank = B.card ↔
      ∀ v : B → F, (G.submatrix id (Subtype.val : B → ι)) *ᵥ v = 0 → v = 0 := by
  have := Fintype.ofFinite α
  let GB : Matrix α B F := G.submatrix id (Subtype.val : B → ι)
  have h1 : GB.rank = B.card ↔ LinearIndependent F GB.col := by
    rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_coe, eq_comm]
    rfl
  rw [h1, Fintype.linearIndependent_iff]
  constructor
  · intro hli v hv
    ext j
    refine hli v ?_ j
    ext a
    have ha := congrFun hv a
    simpa [GB, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using ha
  · intro hker v hv j
    have hv' : GB *ᵥ v = 0 := by
      ext a
      have ha := congrFun hv a
      simpa [GB, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using ha
    exact congrFun (hker v hv') j

/-- A square matrix over a field with linearly independent columns has a two-sided inverse. -/
theorem hasTwoSidedInverse_of_linearIndependent_col {k : ℕ} {M : Matrix (Fin k) (Fin k) F}
    (hli : LinearIndependent F M.col) : HasTwoSidedInverse M := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [Fintype.linearIndependent_iff] at hli
    ext j
    refine hli v ?_ j
    ext r
    have hr := congrFun hv r
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin k → F) ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective M.mulVecLin hbij
  let Minv : Matrix (Fin k) (Fin k) F := LinearMap.toMatrix' e.symm.toLinearMap
  rw [hasTwoSidedInverse_def]
  refine ⟨Minv, ?_, ?_⟩
  · ext i j
    have hmul : (M * Minv) *ᵥ Pi.single j (1 : F) = Pi.single j (1 : F) := by
      rw [← Matrix.mulVec_mulVec]
      change M.mulVecLin (Minv *ᵥ Pi.single j (1 : F)) = Pi.single j (1 : F)
      have hminv : Minv *ᵥ Pi.single j (1 : F) = e.symm (Pi.single j (1 : F)) := by
        simpa [Minv] using LinearMap.toMatrix'_mulVec e.symm.toLinearMap (Pi.single j (1 : F))
      rw [hminv]
      exact e.apply_symm_apply _
    have hi := congrFun hmul i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  · ext i j
    have hmul : (Minv * M) *ᵥ Pi.single j (1 : F) = Pi.single j (1 : F) := by
      rw [← Matrix.mulVec_mulVec]
      have hminv : Minv *ᵥ (M *ᵥ Pi.single j (1 : F)) =
          e.symm (M.mulVecLin (Pi.single j (1 : F))) := by
        simp [Minv]
      rw [hminv]
      exact e.symm_apply_apply _
    have hi := congrFun hmul i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi

/-- A square matrix over a field with linearly independent rows has a two-sided inverse. -/
theorem hasTwoSidedInverse_of_linearIndependent_row {k : ℕ} {M : Matrix (Fin k) (Fin k) F}
    (hli : LinearIndependent F M.row) : HasTwoSidedInverse M := by
  have hT : HasTwoSidedInverse Mᵀ := hasTwoSidedInverse_of_linearIndependent_col hli
  rcases (hasTwoSidedInverse_def Mᵀ).mp hT with ⟨B, hTB, hBT⟩
  rw [hasTwoSidedInverse_def]
  refine ⟨Bᵀ, ?_, ?_⟩
  · have h := congrArg Matrix.transpose hBT
    simpa [Matrix.transpose_mul] using h
  · have h := congrArg Matrix.transpose hTB
    simpa [Matrix.transpose_mul] using h

/-- Any square matrix with a two-sided inverse has nonzero determinant. -/
theorem det_ne_zero_of_hasTwoSidedInverse {k : ℕ} {M : Matrix (Fin k) (Fin k) F}
    (hM : HasTwoSidedInverse M) : M.det ≠ 0 := by
  rcases (hasTwoSidedInverse_def M).mp hM with ⟨B, hMB, _⟩
  intro h0
  have hdet := congrArg Matrix.det hMB
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

private lemma sum_block_ite_mul {l k : ℕ} (i₁ i₂ : Fin l) (f g : Fin k → F) :
    (∑ x : Fin l, ∑ y : Fin k, (if i₁ = x then f y else 0) * (if x = i₂ then g y else 0)) =
      if i₁ = i₂ then ∑ y : Fin k, f y * g y else 0 := by
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [ite_true]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
    · simp
  · simp only [hi, ite_false]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : i₁ = x
    · subst h1; simp [hi]
    · simp [h1]

/-- Block-diagonal precoder `P_D` is invertible whenever the single-block precoder
`P = [P_sᵀ P_κᵀ]ᵀ` is invertible. -/
theorem hasTwoSidedInverse_precoderDiag {l kS kK k : ℕ}
    {P_s : Matrix (Fin kS) (Fin k) F} {P_κ : Matrix (Fin kK) (Fin k) F}
    (hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ)) :
    HasTwoSidedInverse (precoderDiag (l := l) P_s P_κ) := by
  rcases (hasTwoSidedInverse_def _).mp hP with ⟨Q, hPQ, hQP⟩
  let Q_D : Matrix (Fin l × Fin k) ((Fin l × Fin kS) ⊕ (Fin l × Fin kK)) F :=
    Matrix.of fun (j, u) r ↦
      match r with
      | Sum.inl (i, a) => if j = i then Q u (Sum.inl a) else 0
      | Sum.inr (i, b) => if j = i then Q u (Sum.inr b) else 0
  rw [hasTwoSidedInverse_def]
  refine ⟨Q_D, ?_, ?_⟩
  · ext r₁ r₂
    rcases r₁ with ⟨i₁, a₁⟩ | ⟨i₁, b₁⟩ <;> rcases r₂ with ⟨i₂, a₂⟩ | ⟨i₂, b₂⟩
    · simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, precoderDiag_inl,
        Q_D, Matrix.of_apply]
      rw [sum_block_ite_mul]
      have hPQe := congrFun (congrFun hPQ (Sum.inl a₁)) (Sum.inl a₂)
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inl] at hPQe
      by_cases hi : i₁ = i₂ <;> simp [hi, hPQe]
    · simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, precoderDiag_inl,
        Q_D, Matrix.of_apply, Sum.inl_ne_inr, ite_false]
      rw [sum_block_ite_mul]
      have hPQe := congrFun (congrFun hPQ (Sum.inl a₁)) (Sum.inr b₂)
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inl,
        Sum.inl_ne_inr, ite_false] at hPQe
      simp [hPQe]
    · simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, precoderDiag_inr,
        Q_D, Matrix.of_apply, Sum.inr_ne_inl, ite_false]
      rw [sum_block_ite_mul]
      have hPQe := congrFun (congrFun hPQ (Sum.inr b₁)) (Sum.inl a₂)
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inr,
        Sum.inr_ne_inl, ite_false] at hPQe
      simp [hPQe]
    · simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, precoderDiag_inr,
        Q_D, Matrix.of_apply]
      rw [sum_block_ite_mul]
      have hPQe := congrFun (congrFun hPQ (Sum.inr b₁)) (Sum.inr b₂)
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inr] at hPQe
      by_cases hi : i₁ = i₂ <;> simp [hi, hPQe]
  · ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Q_D, Matrix.of_apply, precoderDiag_inl, precoderDiag_inr]
    rw [sum_block_ite_mul, sum_block_ite_mul]
    have hQPe := congrFun (congrFun hQP u₁) u₂
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] at hQPe
    by_cases hi : i₁ = i₂ <;> simp [hi, hQPe]

/-- Left multiplication of a block matrix by `precoderDiag P_s P_κ` splits into secret rows
`P_{s,D} G` and key rows `P_{κ,D} G`. -/
theorem precoderDiag_mul_eq_fromRows {l kS kK k : ℕ} {ι : Type*}
    (P_s : Matrix (Fin kS) (Fin k) F) (P_κ : Matrix (Fin kK) (Fin k) F)
    (G : Matrix (Fin l × Fin k) ι F) :
    precoderDiag (l := l) P_s P_κ * G =
      Matrix.fromRows (blockDiagMat (l := l) P_s * G) (blockDiagMat (l := l) P_κ * G) := by
  ext (r | r) c <;> simp [precoderDiag_def, Matrix.mul_apply]

end MatrixHelpers

/-! ### 2. Section 3.1 ($\lambda^I \ge \lambda^F$): Joint Encoding, Lemma 2, Example 2, Remark 1 -/

section RegimeGe

variable {F : Type*} [Field F]

/-- Reshaped secret-row block of the joint generator matrix for `λ^I ≥ λ^F`. -/
def jointGenGeSecret {lI kI nI lF kF nF kS : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (P_s : Matrix (Fin kS) (Fin kI) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    Matrix (Fin (lI * kS)) ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) F :=
  (blockDiagMat (l := lI) P_s * jointGenGe π GhatI GhatF).submatrix finProdFinEquiv.symm id

/-- Reshaped key-row block of the joint generator matrix for `λ^I ≥ λ^F`. -/
def jointGenGeKey {lI kI nI lF kF nF kK : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (P_κ : Matrix (Fin kK) (Fin kI) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    Matrix (Fin (lI * kK)) ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) F :=
  (blockDiagMat (l := lI) P_κ * jointGenGe π GhatI GhatF).submatrix finProdFinEquiv.symm id

/-- Initial codeword symbols `X^I` produced by `G_joint = P_D Ĝ_joint` for `λ^I ≥ λ^F`. -/
def initialCodewordsGe {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (P_s : Matrix (Fin kS) (Fin kI) F) (P_κ : Matrix (Fin kK) (Fin kI) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) :
    Fin lI × Fin nI → F :=
  fun q ↦ encodeVec (jointGenGeSecret π P_s GhatI GhatF) (jointGenGeKey π P_κ GhatI GhatF) ω
    (Sum.inl q)

/-- Final codeword symbols `X^F` produced by `G_joint = P_D Ĝ_joint` for `λ^I ≥ λ^F`. -/
def finalCodewordsGe {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (P_s : Matrix (Fin kS) (Fin kI) F) (P_κ : Matrix (Fin kK) (Fin kI) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) :
    Fin lF × Fin nF → F :=
  fun q ↦ encodeVec (jointGenGeSecret π P_s GhatI GhatF) (jointGenGeKey π P_κ GhatI GhatF) ω
    (Sum.inr q)

private lemma vecMul_blockDiag_submatrix_apply {l r k : ℕ} {ι : Type*}
    (v : Fin (l * r) → F) (P : Matrix (Fin r) (Fin k) F)
    (G : Matrix (Fin l × Fin k) ι F) (c : ι) :
    (v ᵥ* (blockDiagMat (l := l) P * G).submatrix finProdFinEquiv.symm id) c =
      ∑ p : Fin l × Fin k, ((fun a ↦ v (finProdFinEquiv (p.1, a))) ᵥ* P) p.2 * G p c := by
  have hbd : ∀ (x : Fin l) (a : Fin r) (p : Fin l × Fin k),
      blockDiagMat (l := l) P (x, a) p = if x = p.1 then P a p.2 else 0 :=
    fun x a ⟨y, b⟩ ↦ blockDiagMat_apply P x y a b
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, hbd]
  calc ∑ x : Fin l, ∑ a : Fin r, ∑ p : Fin l × Fin k,
        v (finProdFinEquiv (x, a)) * ((if x = p.1 then P a p.2 else 0) * G p c)
      = ∑ x : Fin l, ∑ p : Fin l × Fin k, ∑ a : Fin r,
          v (finProdFinEquiv (x, a)) * ((if x = p.1 then P a p.2 else 0) * G p c) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p : Fin l × Fin k, ∑ x : Fin l, ∑ a : Fin r,
          v (finProdFinEquiv (x, a)) * ((if x = p.1 then P a p.2 else 0) * G p c) :=
        Finset.sum_comm
    _ = ∑ p : Fin l × Fin k, (∑ a : Fin r, v (finProdFinEquiv (p.1, a)) * P a p.2) * G p c := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p.1]
        · simp [Finset.sum_mul, mul_assoc]
        · intro x _ hx; exact Finset.sum_eq_zero fun a _ ↦ by simp [hx]
        · simp

/-- The `i`-th initial codeword equals `[s^(i), κ^(i)] P Ĝ^I` (`ITW_full_version.tex:544`). -/
theorem initialCodewordsGe_eq_vecMul {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (P_s : Matrix (Fin kS) (Fin kI) F) (P_κ : Matrix (Fin kK) (Fin kI) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) (i : Fin lI) (c : Fin nI) :
    initialCodewordsGe π P_s P_κ GhatI GhatF ω (i, c) =
      (((fun a ↦ ω.1 (finProdFinEquiv (i, a))) ᵥ* P_s +
        (fun b ↦ ω.2 (finProdFinEquiv (i, b))) ᵥ* P_κ) ᵥ* GhatI) c := by
  rw [initialCodewordsGe, encodeVec_apply, jointGenGeSecret, jointGenGeKey,
    vecMul_blockDiag_submatrix_apply, vecMul_blockDiag_submatrix_apply, ← Finset.sum_add_distrib]
  simp only [jointGenGe_apply_inl, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, Matrix.vecMul, dotProduct, Pi.add_apply]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  · intro x _ hx; exact Finset.sum_eq_zero fun u _ ↦ by simp [hx]
  · simp

/-- The `j`-th final codeword equals `m̃_F^(j) Ĝ^F = [s, κ] P_D Ĝ_{ext, j}^F`
(`ITW_full_version.tex:614`). -/
theorem finalCodewordsGe_eq_vecMul_finalMsg {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    (P_s : Matrix (Fin kS) (Fin kI) F) (P_κ : Matrix (Fin kK) (Fin kI) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) (j : Fin lF) (c : Fin nF) :
    finalCodewordsGe π P_s P_κ GhatI GhatF ω (j, c) =
      ((fun t : Fin kF ↦
        ((fun a ↦ ω.1 (finProdFinEquiv ((π (j, t)).1, a))) ᵥ* P_s +
         (fun b ↦ ω.2 (finProdFinEquiv ((π (j, t)).1, b))) ᵥ* P_κ) (π (j, t)).2) ᵥ* GhatF) c := by
  rw [finalCodewordsGe, encodeVec_apply, jointGenGeSecret, jointGenGeKey,
    vecMul_blockDiag_submatrix_apply, vecMul_blockDiag_submatrix_apply, ← Finset.sum_add_distrib]
  simp only [jointGenGe_apply_inr, extFinalGen_apply]
  rw [← π.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, Matrix.vecMul, dotProduct, Pi.add_apply]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  · intro j' _ hj'; exact Finset.sum_eq_zero fun t _ ↦ by simp [hj']
  · simp

/-- In the merge regime (`λ^F = 1`, `k^F = λ^I k^I`), `Ĝ_{ext, 1}^F` coincides with `Ĝ^F`
(`ITW_full_version.tex:620`). -/
theorem extFinalGen_merge {lI kI nF : ℕ} (GhatF : Matrix (Fin (lI * kI)) (Fin nF) F)
    (p : Fin lI × Fin kI) (c : Fin nF) :
    extFinalGen (mergePartitionEquiv lI kI) GhatF 0 p c = GhatF (finProdFinEquiv p) c := by
  simp [extFinalGen_apply]

/-- **Lemma 2** (`lem:Gjointsecrecycondition`, `ITW_full_version.tex:548-553`):
for `λ^I ≥ λ^F`, if the single-block precoder `P = [P_sᵀ P_κᵀ]ᵀ` is invertible and
`P_{κ,D} Ĝ_joint(:, B)` has full column rank whenever `|B| ≤ ℓ` and `Ĝ_joint(:, B)` has full
column rank, then the convertible code satisfies `ℓ`-secrecy. -/
theorem lem_Gjointsecrecycondition [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {lI kI nI lF kF nF kS kK ℓ : ℕ}
    (π : Fin lF × Fin kF ≃ Fin lI × Fin kI)
    {P_s : Matrix (Fin kS) (Fin kI) F} {P_κ : Matrix (Fin kK) (Fin kI) F}
    (hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ))
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (hfull : ∀ B : Finset ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)),
      B.card ≤ ℓ →
      ((jointGenGe π GhatI GhatF).submatrix id (Subtype.val : B → _)).rank = B.card →
      ((blockDiagMat (l := lI) P_κ * jointGenGe π GhatI GhatF).submatrix id
        (Subtype.val : B → _)).rank = B.card) :
    HasEllSecrecy ℓ Prod.fst
      (initialCodewordsGe π P_s P_κ GhatI GhatF)
      (finalCodewordsGe π P_s P_κ GhatI GhatF)
      (uniformMsgKeyMeasure F (lI * kS) (lI * kK)) := by
  rw [hasEllSecrecy_def]
  intro EI EF hcard
  let B : Finset ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) := EI.disjSum EF
  have hB_card : B.card ≤ ℓ := by simpa [B] using hcard
  let G_s := jointGenGeSecret π P_s GhatI GhatF
  let G_κ := jointGenGeKey π P_κ GhatI GhatF
  have hPD_inv : HasTwoSidedInverse (precoderDiag (l := lI) P_s P_κ) :=
    hasTwoSidedInverse_precoderDiag hP
  have hsec_B :
      condEntropyRVReal Prod.fst (encodeProj G_s G_κ B)
        (uniformMsgKeyMeasure F (lI * kS) (lI * kK)) =
      shannonEntropyRVReal Prod.fst (uniformMsgKeyMeasure F (lI * kS) (lI * kK)) := by
    rw [condEntropyRVReal_encodeProj_eq_shannon_iff_rank_eq]
    have hmi : mutualInfoRV Prod.fst (encodeProj G_s G_κ B)
        (uniformMsgKeyMeasure F (lI * kS) (lI * kK)) = 0 := by
      refine (forall_card_le_mutualInfoRV_encodeProj_eq_zero_iff G_s G_κ ℓ).mpr ?_ B hB_card
      intro B' hB' hrank_G
      let eRows : Fin (lI * kS) ⊕ Fin (lI * kK) ≃ (Fin lI × Fin kS) ⊕ (Fin lI × Fin kK) :=
        Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm
      have hG_mat : (Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B' → _) =
          ((precoderDiag (l := lI) P_s P_κ * jointGenGe π GhatI GhatF).submatrix id
            (Subtype.val : B' → _)).submatrix eRows id := by
        ext (a | b) c <;>
          simp [eRows, G_s, G_κ, jointGenGeSecret, jointGenGeKey, precoderDiag_mul_eq_fromRows]
      have hG_eq : ((Matrix.fromRows G_s G_κ).submatrix id (Subtype.val : B' → _)).rank =
          ((precoderDiag (l := lI) P_s P_κ * jointGenGe π GhatI GhatF).submatrix id
            (Subtype.val : B' → _)).rank := by
        rw [hG_mat]
        exact rank_submatrix_equiv_rows _ eRows
      have hsub_mul :
          (precoderDiag (l := lI) P_s P_κ * jointGenGe π GhatI GhatF).submatrix id
            (Subtype.val : B' → _) =
          precoderDiag (l := lI) P_s P_κ *
            (jointGenGe π GhatI GhatF).submatrix id (Subtype.val : B' → _) := by
        ext r c; simp [Matrix.mul_apply]
      have hrank_hat :
          ((jointGenGe π GhatI GhatF).submatrix id (Subtype.val : B' → _)).rank = B'.card := by
        rw [← rank_mul_of_hasTwoSidedInverse hPD_inv, ← hsub_mul, ← hG_eq]
        exact hrank_G
      have hrank_Pκ := hfull B' hB' hrank_hat
      have hκ_mat : G_κ.submatrix id (Subtype.val : B' → _) =
          ((blockDiagMat (l := lI) P_κ * jointGenGe π GhatI GhatF).submatrix id
            (Subtype.val : B' → _)).submatrix finProdFinEquiv.symm id := by
        ext b c; rfl
      rw [hκ_mat, rank_submatrix_equiv_rows]
      exact hrank_Pκ
    exact (mutualInfoRV_encodeProj_eq_zero_iff_rank_eq G_s G_κ B).mp hmi
  let eObsEq : (B → F) ≃ ((EI → F) × (EF → F)) :=
    { toFun := fun v ↦
        (fun e ↦ v ⟨Sum.inl e.1, Finset.mem_disjSum.mpr (Or.inl ⟨e.1, e.2, rfl⟩)⟩,
         fun e ↦ v ⟨Sum.inr e.1, Finset.mem_disjSum.mpr (Or.inr ⟨e.1, e.2, rfl⟩)⟩)
      invFun := fun p x ↦
        match hx : x.1 with
        | Sum.inl a => p.1 ⟨a, by
            have h := x.2; rw [hx, Finset.mem_disjSum] at h
            rcases h with ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
            · cases heq; exact ha'
            · cases heq⟩
        | Sum.inr b => p.2 ⟨b, by
            have h := x.2; rw [hx, Finset.mem_disjSum] at h
            rcases h with ⟨_, _, heq⟩ | ⟨b', hb', heq⟩
            · cases heq
            · cases heq; exact hb'⟩
      left_inv := fun v ↦ by
        funext ⟨x, hx⟩
        cases x <;> rfl
      right_inv := fun p ↦ by
        rcases p with ⟨p₁, p₂⟩
        ext <;> rfl }
  let eObs : (B → F) ≃ᵐ ((EI → F) × (EF → F)) :=
    ⟨eObsEq, Measurable.of_discrete, Measurable.of_discrete⟩
  have hcomp :
      (fun ω ↦ (fun e : EI ↦ initialCodewordsGe π P_s P_κ GhatI GhatF ω e.1,
                fun e : EF ↦ finalCodewordsGe π P_s P_κ GhatI GhatF ω e.1)) =
        eObs ∘ encodeProj G_s G_κ B := by
    funext ω
    ext e <;>
      simp [eObs, eObsEq, encodeProj_apply, initialCodewordsGe, finalCodewordsGe, G_s, G_κ]
  rw [hcomp, condEntropyRVReal_comp_equiv_right eObs measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable]
  exact hsec_B

/-! ### 3. Example 2 (`[4, 2; 5, 3]` Convertible Code, Fig. 1) -/

/-- Partition bijection for Example 2 (`ITW_full_version.tex:622-660`, Fig. 1):
`U_1 = {1,2}, U_2 = {3,4}, U_3 = {5,6}` and `V_1 = {1,2,3}, V_2 = {4,5,6}`. -/
def example2Partition : Fin 2 × Fin 3 ≃ Fin 3 × Fin 2 :=
  finProdFinEquiv.trans ((finCongr (by decide : 2 * 3 = 3 * 2)).trans finProdFinEquiv.symm)

private lemma example2Partition_symm_vals :
    example2Partition.symm (0, 0) = (0, 0) ∧
    example2Partition.symm (0, 1) = (0, 1) ∧
    example2Partition.symm (1, 0) = (0, 2) ∧
    example2Partition.symm (1, 1) = (1, 0) ∧
    example2Partition.symm (2, 0) = (1, 1) ∧
    example2Partition.symm (2, 1) = (1, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact example2Partition.symm_apply_eq.mpr (by decide)

/-- **Example 2(a)** (`ITW_full_version.tex:639-647`): `Ĝ_{ext, 1}^F` places rows `0, 1, 2` of
`Ĝ^F` into the first three rows and zeros in the last three rows. -/
theorem example2_extFinalGen_zero (GhatF : Matrix (Fin 3) (Fin 5) F) (c : Fin 5) :
    extFinalGen example2Partition GhatF 0 (0, 0) c = GhatF 0 c ∧
    extFinalGen example2Partition GhatF 0 (0, 1) c = GhatF 1 c ∧
    extFinalGen example2Partition GhatF 0 (1, 0) c = GhatF 2 c ∧
    extFinalGen example2Partition GhatF 0 (1, 1) c = 0 ∧
    extFinalGen example2Partition GhatF 0 (2, 0) c = 0 ∧
    extFinalGen example2Partition GhatF 0 (2, 1) c = 0 := by
  rcases example2Partition_symm_vals with ⟨h00, h01, h10, h11, h20, h21⟩
  simp [extFinalGen_apply, h00, h01, h10, h11, h20, h21]

/-- **Example 2(b)** (`ITW_full_version.tex:649-658`): `Ĝ_{ext, 2}^F` places zeros in the first
three rows and rows `0, 1, 2` of `Ĝ^F` in the last three rows. -/
theorem example2_extFinalGen_one (GhatF : Matrix (Fin 3) (Fin 5) F) (c : Fin 5) :
    extFinalGen example2Partition GhatF 1 (0, 0) c = 0 ∧
    extFinalGen example2Partition GhatF 1 (0, 1) c = 0 ∧
    extFinalGen example2Partition GhatF 1 (1, 0) c = 0 ∧
    extFinalGen example2Partition GhatF 1 (1, 1) c = GhatF 0 c ∧
    extFinalGen example2Partition GhatF 1 (2, 0) c = GhatF 1 c ∧
    extFinalGen example2Partition GhatF 1 (2, 1) c = GhatF 2 c := by
  rcases example2Partition_symm_vals with ⟨h00, h01, h10, h11, h20, h21⟩
  simp [extFinalGen_apply, h00, h01, h10, h11, h20, h21]

/-! ### 4. Remark 1 (Decoding Property in Merge and Split Regimes) -/

private lemma exists_right_inv_submatrix_of_isMDS [DecidableEq F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hMDS : TauCeti.IsMDS G.generatedBy)
    (hli : LinearIndependent F G.row) {B : Finset (Fin n)} (hB : B.card = k) :
    ∃ D : Matrix B (Fin k) F, (G.submatrix id (Subtype.val : B → Fin n)) * D = 1 := by
  classical
  have hdim : Module.finrank F G.generatedBy = k := by
    have := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli
    simpa [Fintype.card_fin] using this.symm
  have hcols := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    ((TauCeti.isMDS_def _).mp hMDS).1 (Matrix.isGeneratorMatrix_generatedBy G) hli).mp hMDS
  have hliB : LinearIndependent F (G.submatrix id (Subtype.val : B → Fin n)).col :=
    hcols (B : Set (Fin n)) (by rw [Set.ncard_coe_finset, hB, hdim])
  let e : Fin k ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let M : Matrix (Fin k) (Fin k) F :=
    (G.submatrix id (Subtype.val : B → Fin n)).submatrix id e
  have hliM : LinearIndependent F M.col := hliB.comp e e.injective
  have hinv : HasTwoSidedInverse M := hasTwoSidedInverse_of_linearIndependent_col hliM
  rcases (hasTwoSidedInverse_def M).mp hinv with ⟨Minv, hMMinv, _⟩
  refine ⟨Minv.submatrix e.symm id, ?_⟩
  ext i j
  have hmul := congrFun (congrFun hMMinv i) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at hmul ⊢
  rw [← e.sum_comp]
  simpa [M] using hmul

/-- **Remark 1 (Merge Regime Decoding)** (`rem:decod`, `ITW_full_version.tex:663-664`):
if `P = [P_sᵀ P_κᵀ]ᵀ` is invertible and `Ĝ^I`, `Ĝ^F` are full-row-rank MDS generator matrices,
then the merge-regime precoded convertible code satisfies the Definition 1 decoding property. -/
theorem hasDecodingProperty_merge [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {lI kI nI nF kS kK : ℕ}
    {P_s : Matrix (Fin kS) (Fin kI) F} {P_κ : Matrix (Fin kK) (Fin kI) F}
    (hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ))
    {GhatI : Matrix (Fin kI) (Fin nI) F}
    (hMDS_I : TauCeti.IsMDS GhatI.generatedBy) (hli_I : LinearIndependent F GhatI.row)
    {GhatF : Matrix (Fin (lI * kI)) (Fin nF) F}
    (hMDS_F : TauCeti.IsMDS GhatF.generatedBy) (hli_F : LinearIndependent F GhatF.row) :
    HasDecodingProperty kI (lI * kI)
      (fun (i : Fin lI) (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) (a : Fin kS) ↦
        ω.1 (finProdFinEquiv (i, a)))
      (fun (_ : Fin 1) (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) ↦ ω.1)
      (initialCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF)
      (finalCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF)
      (uniformMsgKeyMeasure F (lI * kS) (lI * kK)) := by
  rw [hasDecodingProperty_def]
  rcases (hasTwoSidedInverse_def _).mp hP with ⟨Q, hPQ, _⟩
  constructor
  · intro i B₁ hB₁
    obtain ⟨D, hD⟩ := exists_right_inv_submatrix_of_isMDS hMDS_I hli_I hB₁
    let dec : (B₁ → F) → (Fin kS → F) := fun y a ↦ ((y ᵥ* D) ᵥ* Q) (Sum.inl a)
    have hcomp :
        (fun (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) (a : Fin kS) ↦
          ω.1 (finProdFinEquiv (i, a))) =
        dec ∘ (fun ω (b : B₁) ↦
          initialCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF ω (i, b.1)) := by
      funext ω a
      let s_i : Fin kS → F := fun a' ↦ ω.1 (finProdFinEquiv (i, a'))
      let κ_i : Fin kK → F := fun b' ↦ ω.2 (finProdFinEquiv (i, b'))
      have hy : (fun b : B₁ ↦
          initialCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF ω (i, b.1)) =
          (Sum.elim s_i κ_i ᵥ* Matrix.fromRows P_s P_κ) ᵥ*
            GhatI.submatrix id (Subtype.val : B₁ → Fin nI) := by
        ext b
        rw [initialCodewordsGe_eq_vecMul]
        have hm : s_i ᵥ* P_s + κ_i ᵥ* P_κ = Sum.elim s_i κ_i ᵥ* Matrix.fromRows P_s P_κ := by
          ext u
          have h := congrFun (encodeVec_eq_vecMul_fromRows P_s P_κ (s_i, κ_i)) u
          rwa [encodeVec_apply] at h
        change ((s_i ᵥ* P_s + κ_i ᵥ* P_κ) ᵥ* GhatI) b.1 = _
        rw [hm]
        rfl
      change s_i a = dec _ a
      dsimp only
      rw [hy]
      dsimp only [dec]
      rw [Matrix.vecMul_vecMul _ _ D, hD, Matrix.vecMul_one, Matrix.vecMul_vecMul, hPQ,
        Matrix.vecMul_one]
      rfl
    rw [hcomp]
    exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable
  · intro j B₂ hB₂
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    obtain ⟨D, hD⟩ := exists_right_inv_submatrix_of_isMDS hMDS_F hli_F hB₂
    let dec : (B₂ → F) → (Fin (lI * kS) → F) := fun y idx ↦
      let p := finProdFinEquiv.symm idx
      ((fun u : Fin kI ↦ (y ᵥ* D) (finProdFinEquiv (p.1, u))) ᵥ* Q) (Sum.inl p.2)
    have hcomp :
        (fun (ω : (Fin (lI * kS) → F) × (Fin (lI * kK) → F)) ↦ ω.1) =
        dec ∘ (fun ω (b : B₂) ↦
          finalCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF ω (0, b.1)) := by
      funext ω idx
      let mF : Fin (lI * kI) → F := fun t ↦
        let p := finProdFinEquiv.symm t
        ((fun a ↦ ω.1 (finProdFinEquiv (p.1, a))) ᵥ* P_s +
         (fun b ↦ ω.2 (finProdFinEquiv (p.1, b))) ᵥ* P_κ) p.2
      have hy : (fun b : B₂ ↦
          finalCodewordsGe (mergePartitionEquiv lI kI) P_s P_κ GhatI GhatF ω (0, b.1)) =
          mF ᵥ* GhatF.submatrix id (Subtype.val : B₂ → Fin nF) := by
        ext b
        rw [finalCodewordsGe_eq_vecMul_finalMsg]
        simp only [mergePartitionEquiv_apply]
        rfl
      change ω.1 idx = dec _ idx
      dsimp only
      rw [hy]
      dsimp only [dec]
      rw [Matrix.vecMul_vecMul, hD, Matrix.vecMul_one]
      set p := finProdFinEquiv.symm idx
      have hm_block : (fun u : Fin kI ↦ mF (finProdFinEquiv (p.1, u))) =
          Sum.elim (fun a ↦ ω.1 (finProdFinEquiv (p.1, a)))
            (fun b ↦ ω.2 (finProdFinEquiv (p.1, b))) ᵥ* Matrix.fromRows P_s P_κ := by
        ext u
        simp only [mF, Equiv.symm_apply_apply]
        have hm := congrFun (encodeVec_eq_vecMul_fromRows P_s P_κ
          (fun a ↦ ω.1 (finProdFinEquiv (p.1, a)), fun b ↦ ω.2 (finProdFinEquiv (p.1, b)))) u
        rwa [encodeVec_apply] at hm
      rw [hm_block, Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_one]
      change ω.1 idx = ω.1 (finProdFinEquiv p)
      rw [finProdFinEquiv.apply_symm_apply]
    rw [hcomp]
    exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

end RegimeGe

/-! ### 5. Section 3.2 ($\lambda^I < \lambda^F$): Symmetric Framework and Lemma 3 -/

section RegimeLt

variable {F : Type*} [Field F]

/-- Reshaped secret-row block of the joint generator matrix for `λ^I < λ^F`. -/
def jointGenLtSecret {lI kI nI lF kF nF kS : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    Matrix (Fin (lF * kS)) ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) F :=
  (blockDiagMat (l := lF) P_s * jointGenLt π GhatI GhatF).submatrix finProdFinEquiv.symm id

/-- Reshaped key-row block of the joint generator matrix for `λ^I < λ^F`. -/
def jointGenLtKey {lI kI nI lF kF nF kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    Matrix (Fin (lF * kK)) ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) F :=
  (blockDiagMat (l := lF) P_κ * jointGenLt π GhatI GhatF).submatrix finProdFinEquiv.symm id

/-- Initial codeword symbols `X^I` produced by `G_joint = P_D Ĝ_joint` for `λ^I < λ^F`. -/
def initialCodewordsLt {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F) (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) :
    Fin lI × Fin nI → F :=
  fun q ↦ encodeVec (jointGenLtSecret π P_s GhatI GhatF) (jointGenLtKey π P_κ GhatI GhatF) ω
    (Sum.inl q)

/-- Final codeword symbols `X^F` produced by `G_joint = P_D Ĝ_joint` for `λ^I < λ^F`. -/
def finalCodewordsLt {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F) (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) :
    Fin lF × Fin nF → F :=
  fun q ↦ encodeVec (jointGenLtSecret π P_s GhatI GhatF) (jointGenLtKey π P_κ GhatI GhatF) ω
    (Sum.inr q)

/-- Symmetry between `jointGenLt` and `jointGenGe` via swapping initial and final coordinates. -/
theorem jointGenLt_eq_jointGenGe_swap {lI kI nI lF kF nF : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F) :
    jointGenLt π GhatI GhatF =
      (jointGenGe π GhatF GhatI).submatrix id (Equiv.sumComm _ _) := by
  ext p (q | q) <;> simp [Equiv.sumComm]

/-- Pointwise symmetry: `initialCodewordsLt` coincides with `finalCodewordsGe` with swapped
`(GhatI, GhatF)`. -/
theorem initialCodewordsLt_eq_finalCodewordsGe {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F) (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) (q : Fin lI × Fin nI) :
    initialCodewordsLt π P_s P_κ GhatI GhatF ω q =
      finalCodewordsGe π P_s P_κ GhatF GhatI ω q := by
  simp only [initialCodewordsLt, finalCodewordsGe, encodeVec_apply, jointGenLtSecret, jointGenLtKey,
    jointGenGeSecret, jointGenGeKey, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
    Matrix.mul_apply, jointGenLt_apply_inl, jointGenGe_apply_inr, extInitialGen_apply,
    extFinalGen_apply]

/-- Pointwise symmetry: `finalCodewordsLt` coincides with `initialCodewordsGe` with swapped
`(GhatI, GhatF)`. -/
theorem finalCodewordsLt_eq_initialCodewordsGe {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F) (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) (q : Fin lF × Fin nF) :
    finalCodewordsLt π P_s P_κ GhatI GhatF ω q =
      initialCodewordsGe π P_s P_κ GhatF GhatI ω q := by
  simp only [finalCodewordsLt, initialCodewordsGe, encodeVec_apply, jointGenLtSecret, jointGenLtKey,
    jointGenGeSecret, jointGenGeKey, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
    Matrix.mul_apply, jointGenLt_apply_inr, jointGenGe_apply_inl]

/-- The `j`-th final codeword for `λ^I < λ^F` equals `[s^(j), κ^(j)] P Ĝ^F`
(`ITW_full_version.tex:700-703`). -/
theorem finalCodewordsLt_eq_vecMul {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F) (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) (j : Fin lF) (c : Fin nF) :
    finalCodewordsLt π P_s P_κ GhatI GhatF ω (j, c) =
      (((fun a ↦ ω.1 (finProdFinEquiv (j, a))) ᵥ* P_s +
        (fun b ↦ ω.2 (finProdFinEquiv (j, b))) ᵥ* P_κ) ᵥ* GhatF) c := by
  rw [finalCodewordsLt_eq_initialCodewordsGe]
  exact initialCodewordsGe_eq_vecMul π P_s P_κ GhatF GhatI ω j c

/-- The `i`-th initial codeword for `λ^I < λ^F` equals `m̃_I^(i) Ĝ^I = [s, κ] P_D Ĝ_{ext, i}^I`
(`ITW_full_version.tex:788-792`). -/
theorem initialCodewordsLt_eq_vecMul_initialMsg {lI kI nI lF kF nF kS kK : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    (P_s : Matrix (Fin kS) (Fin kF) F) (P_κ : Matrix (Fin kK) (Fin kF) F)
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) (i : Fin lI) (c : Fin nI) :
    initialCodewordsLt π P_s P_κ GhatI GhatF ω (i, c) =
      ((fun t : Fin kI ↦
        ((fun a ↦ ω.1 (finProdFinEquiv ((π (i, t)).1, a))) ᵥ* P_s +
         (fun b ↦ ω.2 (finProdFinEquiv ((π (i, t)).1, b))) ᵥ* P_κ) (π (i, t)).2) ᵥ* GhatI) c := by
  rw [initialCodewordsLt_eq_finalCodewordsGe]
  exact finalCodewordsGe_eq_vecMul_finalMsg π P_s P_κ GhatF GhatI ω i c

/-- In the split regime (`λ^I = 1`, `k^I = λ^F k^F`), `Ĝ_{ext, 1}^I` coincides with `Ĝ^I`. -/
theorem extInitialGen_split {lF kF nI : ℕ} (GhatI : Matrix (Fin (lF * kF)) (Fin nI) F)
    (p : Fin lF × Fin kF) (c : Fin nI) :
    extInitialGen (splitPartitionEquiv lF kF) GhatI 0 p c = GhatI (finProdFinEquiv p) c := by
  simp [extInitialGen_apply]

/-- **Lemma 3** (`lem:Gjointsecrecycondition_general`, `ITW_full_version.tex:838-857`):
for `λ^I < λ^F`, if `P = [P_sᵀ P_κᵀ]ᵀ` is invertible and `P_{κ,D} Ĝ_joint(:, B)` has full column
rank whenever `|B| ≤ ℓ` and `Ĝ_joint(:, B)` has full column rank, then the convertible code
satisfies `ℓ`-secrecy. -/
theorem lem_Gjointsecrecycondition_general [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {lI kI nI lF kF nF kS kK ℓ : ℕ}
    (π : Fin lI × Fin kI ≃ Fin lF × Fin kF)
    {P_s : Matrix (Fin kS) (Fin kF) F} {P_κ : Matrix (Fin kK) (Fin kF) F}
    (hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ))
    (GhatI : Matrix (Fin kI) (Fin nI) F) (GhatF : Matrix (Fin kF) (Fin nF) F)
    (hfull : ∀ B : Finset ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)),
      B.card ≤ ℓ →
      ((jointGenLt π GhatI GhatF).submatrix id (Subtype.val : B → _)).rank = B.card →
      ((blockDiagMat (l := lF) P_κ * jointGenLt π GhatI GhatF).submatrix id
        (Subtype.val : B → _)).rank = B.card) :
    HasEllSecrecy ℓ Prod.fst
      (initialCodewordsLt π P_s P_κ GhatI GhatF)
      (finalCodewordsLt π P_s P_κ GhatI GhatF)
      (uniformMsgKeyMeasure F (lF * kS) (lF * kK)) := by
  have hge : HasEllSecrecy ℓ Prod.fst
      (initialCodewordsGe π P_s P_κ GhatF GhatI)
      (finalCodewordsGe π P_s P_κ GhatF GhatI)
      (uniformMsgKeyMeasure F (lF * kS) (lF * kK)) := by
    refine lem_Gjointsecrecycondition π hP GhatF GhatI ?_
    intro B hB hrank
    let sw := Equiv.sumComm (Fin lF × Fin nF) (Fin lI × Fin nI)
    let B' : Finset ((Fin lI × Fin nI) ⊕ (Fin lF × Fin nF)) := B.map sw.toEmbedding
    have hcard' : B'.card = B.card := Finset.card_map _
    let eB : B ≃ B' :=
      { toFun := fun x ↦ ⟨sw x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨sw.symm y.1, by
          rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have : sw.symm y.1 = x := by
            rw [← hxy]; exact sw.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x ↦ by ext; exact sw.symm_apply_apply x.1
        right_inv := fun y ↦ by ext; exact sw.apply_symm_apply y.1 }
    have hrank_lt :
        ((jointGenLt π GhatI GhatF).submatrix id (Subtype.val : B' → _)).rank = B'.card := by
      have hrange : Set.range ((jointGenLt π GhatI GhatF).submatrix id (Subtype.val : B' → _)).col =
          Set.range ((jointGenGe π GhatF GhatI).submatrix id (Subtype.val : B → _)).col := by
        ext v; constructor
        · rintro ⟨y, rfl⟩; refine ⟨eB.symm y, ?_⟩; ext p
          rcases y with ⟨a | b, hy⟩ <;> simp [eB, sw, Equiv.sumComm, extInitialGen_apply,
            extFinalGen_apply]
        · rintro ⟨x, rfl⟩; refine ⟨eB x, ?_⟩; ext p
          rcases x with ⟨a | b, hx⟩ <;> simp [eB, sw, Equiv.sumComm, extInitialGen_apply,
            extFinalGen_apply]
      have heq : ((jointGenLt π GhatI GhatF).submatrix id (Subtype.val : B' → _)).rank =
          ((jointGenGe π GhatF GhatI).submatrix id (Subtype.val : B → _)).rank := by
        rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hrange]
      rw [heq, hcard']
      exact hrank
    have hres := hfull B' (by omega) hrank_lt
    have hrange_κ :
        Set.range ((blockDiagMat (l := lF) P_κ * jointGenGe π GhatF GhatI).submatrix id
          (Subtype.val : B → _)).col =
        Set.range ((blockDiagMat (l := lF) P_κ * jointGenLt π GhatI GhatF).submatrix id
          (Subtype.val : B' → _)).col := by
      ext v; constructor
      · rintro ⟨x, rfl⟩; refine ⟨eB x, ?_⟩; ext p
        rcases x with ⟨a | b, hx⟩ <;>
          simp [Matrix.mul_apply, eB, sw, jointGenLt_eq_jointGenGe_swap, Equiv.sumComm]
      · rintro ⟨y, rfl⟩; refine ⟨eB.symm y, ?_⟩; ext p
        rcases y with ⟨a | b, hy⟩ <;>
          simp [Matrix.mul_apply, eB, sw, jointGenLt_eq_jointGenGe_swap, Equiv.sumComm]
    have heq_κ :
        ((blockDiagMat (l := lF) P_κ * jointGenGe π GhatF GhatI).submatrix id
          (Subtype.val : B → _)).rank =
        ((blockDiagMat (l := lF) P_κ * jointGenLt π GhatI GhatF).submatrix id
          (Subtype.val : B' → _)).rank := by
      rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hrange_κ]
    rw [heq_κ, hres, hcard']
  rw [hasEllSecrecy_def] at hge ⊢
  intro EI EF hcard
  have hswap := hge EF EI (by omega)
  let eSwap : ((EF → F) × (EI → F)) ≃ᵐ ((EI → F) × (EF → F)) := MeasurableEquiv.prodComm
  have heq :
      (fun ω ↦ (fun e : EI ↦ initialCodewordsLt π P_s P_κ GhatI GhatF ω e.1,
                fun e : EF ↦ finalCodewordsLt π P_s P_κ GhatI GhatF ω e.1)) =
      eSwap ∘
        (fun ω ↦ (fun e : EF ↦ initialCodewordsGe π P_s P_κ GhatF GhatI ω e.1,
                  fun e : EI ↦ finalCodewordsGe π P_s P_κ GhatF GhatI ω e.1)) := by
    funext ω
    ext e
    · exact initialCodewordsLt_eq_finalCodewordsGe π P_s P_κ GhatI GhatF ω e.1
    · exact finalCodewordsLt_eq_initialCodewordsGe π P_s P_κ GhatI GhatF ω e.1
  rw [heq, condEntropyRVReal_comp_equiv_right eSwap
    measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable]
  exact hswap

/-- **Remark 1 (Split Regime Decoding)** (`rem:decod`, `ITW_full_version.tex:663-664`):
if `P = [P_sᵀ P_κᵀ]ᵀ` is invertible and `Ĝ^I`, `Ĝ^F` are full-row-rank MDS generator matrices,
then the split-regime precoded convertible code satisfies the Definition 1 decoding property. -/
theorem hasDecodingProperty_split [Fintype F] [DecidableEq F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {lF kF nI nF kS kK : ℕ}
    {P_s : Matrix (Fin kS) (Fin kF) F} {P_κ : Matrix (Fin kK) (Fin kF) F}
    (hP : HasTwoSidedInverse (Matrix.fromRows P_s P_κ))
    {GhatI : Matrix (Fin (lF * kF)) (Fin nI) F}
    (hMDS_I : TauCeti.IsMDS GhatI.generatedBy) (hli_I : LinearIndependent F GhatI.row)
    {GhatF : Matrix (Fin kF) (Fin nF) F}
    (hMDS_F : TauCeti.IsMDS GhatF.generatedBy) (hli_F : LinearIndependent F GhatF.row) :
    HasDecodingProperty (lF * kF) kF
      (fun (_ : Fin 1) (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) ↦ ω.1)
      (fun (j : Fin lF) (ω : (Fin (lF * kS) → F) × (Fin (lF * kK) → F)) (a : Fin kS) ↦
        ω.1 (finProdFinEquiv (j, a)))
      (initialCodewordsLt (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF)
      (finalCodewordsLt (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF)
      (uniformMsgKeyMeasure F (lF * kS) (lF * kK)) := by
  have hmerge := hasDecodingProperty_merge hP hMDS_F hli_F hMDS_I hli_I
  rw [hasDecodingProperty_def] at hmerge ⊢
  refine ⟨?_, ?_⟩
  · intro i B₁ hB₁
    have h := hmerge.2 i B₁ hB₁
    convert h using 2
    funext ω b
    rw [← splitPartitionEquiv_eq_mergePartitionEquiv]
    exact initialCodewordsLt_eq_finalCodewordsGe (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF ω
      (i, b.1)
  · intro j B₂ hB₂
    have h := hmerge.1 j B₂ hB₂
    convert h using 2
    funext ω b
    rw [← splitPartitionEquiv_eq_mergePartitionEquiv]
    exact finalCodewordsLt_eq_initialCodewordsGe (splitPartitionEquiv lF kF) P_s P_κ GhatI GhatF ω
      (j, b.1)

end RegimeLt

end Papers.arxiv_2610_34863
