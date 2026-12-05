module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307
   (v1, 2026-04-16), https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2604_15307.LatentAndLifts

/-!
# Exact Latent Lower Bounds via Block-Constant Compression

Formalization of the exact latent minimum-distance lower bounds under block-constant mixed-product
kernel hypotheses, the binary matrix rank test for block-constant kernels, the Kronecker-lifted
machine-readable rank test and exact latent distance certification, and the `(3, 12)`
block-diagonal reduction to `\Psi_3` and `\Psi_3^{\mathsf T}` from Appendix A of Kenta Kasai,
"Heuristic Search for Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes"
(`arXiv:2604.15307v1`), proved under standard Lean axioms.

## Main declarations

* Block-constant preservation of latent row combinations and compressed latent images:
  `multiBlockLift_vecMul_HXLat`, `multiBlockLift_vecMul_HZLat`,
  `vecMul_HXLat_mem_multiBlockSubmodule`, `vecMul_HZLat_mem_multiBlockSubmodule`,
  `codeZ_inf_HXLat_le_multiBlockSubmodule`, `codeX_inf_HZLat_le_multiBlockSubmodule`,
  `compressedLatentImageX`, `compressedLatentImageZ`.
* Exact latent lower bounds under block-constant kernel hypotheses:
  `latent_lower_X`, `latent_lower_Z`, `latent_lower_bounds`.
* Rank test for single-block `m`-block-constant kernels:
  `blockConstTestMatrix`, `blockConstTestMatrix_checkedBy`,
  `kernel_le_blockConstantSubmodule_iff_generatedBy`, `generatedBy_le_iff_rank_fromRows`,
  `kernel_rank_test`.
* Multi-block Kronecker rank test and exact latent certification:
  `multiBlockConstTestMatrix`, `multiBlockConstTestMatrix_checkedBy`,
  `checkedBy_le_multiBlockSubmodule_iff_rank`, `latent_kernel_rank_test_X`,
  `latent_kernel_rank_test_Z`, `latent_kernel_rank_test`,
  `distXLat_eq_of_rank_test_and_witness`, `distZLat_eq_of_rank_test_and_witness`.
* Specialized `(J, L) = (3, 12)` (`M = 6`) block-diagonal reduction:
  `HZ_mul_HXLat_transpose_three_six_eq_kronecker`,
  `HX_mul_HZLat_transpose_three_six_eq_kronecker`,
  `HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff`,
  `HX_mul_HZLat_transpose_three_six_checkedBy_le_iff`,
  `HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff_rank`,
  `HX_mul_HZLat_transpose_three_six_checkedBy_le_iff_rank`,
  `latent_lower_bounds_three_six`.

## Source correspondence

* Appendix A (`\label{app:latent-lower-en}`, `ub_en.tex` lines 1784--1960):
  * Latent block-constant descent and well-definedness of `\bar{\mathcal{L}}_X, \bar{\mathcal{L}}_Z`
    (lines 1807--1843): `multiBlockLift_vecMul_HXLat`, `multiBlockLift_vecMul_HZLat`,
    `vecMul_HXLat_mem_multiBlockSubmodule`, `vecMul_HZLat_mem_multiBlockSubmodule`,
    `codeZ_inf_HXLat_le_multiBlockSubmodule`, `codeX_inf_HZLat_le_multiBlockSubmodule`,
    `compressedLatentImageX`, `compressedLatentImageZ`.
  * Theorem A.1 (`\label{thm:latent-lower-en}`, lines 1797--1850):
    `latent_lower_X`, `latent_lower_Z`, `latent_lower_bounds`.
  * Lemma A.2 (`\label{lem:kernel-rank-test-en}`, lines 1858--1900):
    `blockConstTestMatrix`, `blockConstTestMatrix_checkedBy`,
    `kernel_le_blockConstantSubmodule_iff_generatedBy`, `generatedBy_le_iff_rank_fromRows`,
    `kernel_rank_test`.
  * Corollary A.3 (`\label{cor:kernel-rank-test-en}`, lines 1906--1923):
    `multiBlockConstTestMatrix`, `multiBlockConstTestMatrix_checkedBy`,
    `checkedBy_le_multiBlockSubmodule_iff_rank`, `latent_kernel_rank_test_X`,
    `latent_kernel_rank_test_Z`, `latent_kernel_rank_test`,
    `distXLat_eq_of_rank_test_and_witness`, `distZLat_eq_of_rank_test_and_witness`.
  * Example (`(J, L) = (3, 12)` reduction to `\Psi_3` and `\Psi_3^{\mathsf T}`, lines 1925--1936):
    `HZ_mul_HXLat_transpose_three_six_eq_kronecker`,
    `HX_mul_HZLat_transpose_three_six_eq_kronecker`,
    `HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff`,
    `HX_mul_HZLat_transpose_three_six_checkedBy_le_iff`,
    `HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff_rank`,
    `HX_mul_HZLat_transpose_three_six_checkedBy_le_iff_rank`,
    `latent_lower_bounds_three_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Internal structural helpers -/

private lemma neZero_right_of_eq_mul {P m Q : ℕ} [NeZero P] (hP : P = m * Q) : NeZero Q :=
  ⟨fun hQ ↦ NeZero.ne P (by simp [hP, hQ])⟩

private lemma activeRowEquiv_eq_finProdFinEquiv (J P : ℕ) :
    activeRowEquiv J P = finProdFinEquiv :=
  Equiv.ext (activeRowEquiv_apply J P)

private lemma latentRowEquiv_eq_finProdFinEquiv (M J P : ℕ) :
    latentRowEquiv M J P = finProdFinEquiv :=
  Equiv.ext (latentRowEquiv_apply M J P)

private lemma colEquiv_eq_finProdFinEquiv' (M P : ℕ) (b : Fin 2) (j : Fin M) (p : Fin P) :
    colEquiv M P (b, j, p) = finProdFinEquiv (finProdFinEquiv (b, j), p) := by
  fin_cases b
  · ext; simp [colEquiv_zero]; ring
  · ext; simp [colEquiv_one]; ring

private lemma zmod2_add_eq_zero_iff : ∀ {a b : ZMod 2}, a + b = 0 ↔ a = b := by
  decide

private lemma mem_blockConstantSubmodule_coset_iff {P m Q : ℕ} (hP : P = m * Q)
    (x : Fin P → ZMod 2) :
    x ∈ blockConstantSubmodule hP ↔
      ∀ (t : Fin Q) (j₁ j₂ : Fin m),
        x (blockIndexEquiv hP (t, j₁)) = x (blockIndexEquiv hP (t, j₂)) := by
  by_cases hP0 : P = 0
  · subst hP0
    have hx0 : x = 0 := by ext p; exact Fin.elim0 p
    rw [hx0]
    exact ⟨fun _ t j₁ _ ↦ Fin.elim0 (blockIndexEquiv hP (t, j₁)),
      fun _ ↦ Submodule.zero_mem _⟩
  · have hNP : NeZero P := ⟨hP0⟩
    constructor
    · intro hx t j₁ j₂
      have hlift := @blockLift_blockCompress_of_mem P m Q hNP hP x hx
      rw [← hlift, blockLift_blockIndexEquiv, blockLift_blockIndexEquiv]
    · intro hconst
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hP0 (by simp [hP, hm0])
      let xBar : Fin Q → ZMod 2 := fun t ↦ x (blockIndexEquiv hP (t, ⟨0, hm⟩))
      have hx_eq : x = blockLift hP xBar := by
        ext p
        obtain ⟨⟨t, j⟩, rfl⟩ := (blockIndexEquiv hP).surjective p
        rw [blockLift_blockIndexEquiv]
        exact hconst t j ⟨0, hm⟩
      rw [hx_eq]
      exact blockLift_mem_blockConstantSubmodule hP xBar

private lemma generatedBy_fromRows_eq_sup {F ι ρ₁ ρ₂ : Type*} [Field F]
    [Fintype ρ₁] [Fintype ρ₂] (A₁ : Matrix ρ₁ ι F) (A₂ : Matrix ρ₂ ι F) :
    (Matrix.fromRows A₁ A₂).generatedBy = A₁.generatedBy ⊔ A₂.generatedBy := by
  ext x
  rw [Submodule.mem_sup]
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v ∘ Sum.inl ᵥ* A₁, ⟨v ∘ Sum.inl, rfl⟩,
      v ∘ Sum.inr ᵥ* A₂, ⟨v ∘ Sum.inr, rfl⟩, (Matrix.vecMul_fromRows A₁ A₂ v).symm⟩
  · rintro ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩
    exact ⟨Sum.elim v₁ v₂, Matrix.sumElim_vecMul_fromRows A₁ A₂ v₁ v₂⟩

private lemma matrix_generatedBy_le_iff_rank_fromRows {F ι ρ σ : Type*} [Field F]
    [Fintype ι] [Fintype ρ] [Fintype σ] (A : Matrix ρ ι F) (B : Matrix σ ι F) :
    B.generatedBy ≤ A.generatedBy ↔ (Matrix.fromRows A B).rank = A.rank := by
  rw [← Matrix.finrank_generatedBy (Matrix.fromRows A B), ← Matrix.finrank_generatedBy A,
    generatedBy_fromRows_eq_sup]
  constructor
  · intro h
    rw [sup_eq_left.mpr h]
  · intro hrank
    have heq : A.generatedBy = A.generatedBy ⊔ B.generatedBy :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left hrank.symm
    exact le_sup_right.trans heq.symm.le

/-! ### Block-constant preservation of latent row combinations and compressed latent images -/

private lemma multiBlockLift_vecMul_latentBlock {M J P m Q : ℕ} (hP : P = m * Q)
    (H : Matrix (Fin (M - J) × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2))
    (HBar : Matrix (Fin (M - J) × Fin Q) (Fin 2 × Fin M × Fin Q) (ZMod 2))
    (hblock : ∀ (l : Fin (M - J)) (b : Fin 2) (j : Fin M) (uBar : Fin Q → ZMod 2) (c : Fin P),
      (∑ r : Fin P, blockLift hP uBar r * H (l, r) (b, j, c)) =
        blockLift hP (fun t ↦ ∑ r' : Fin Q, uBar r' * HBar (l, r') (b, j, t)) c)
    (lamBar : Fin ((M - J) * Q) → ZMod 2) :
    multiBlockLift (M - J) hP lamBar ᵥ*
        H.submatrix (latentRowEquiv M J P).symm (colEquiv M P).symm =
      multiBlockLift (2 * M) hP
        (lamBar ᵥ* HBar.submatrix (latentRowEquiv M J Q).symm (colEquiv M Q).symm) := by
  ext col
  obtain ⟨⟨b, j, c⟩, rfl⟩ := (colEquiv M P).surjective col
  have hsumP :
      (∑ row : Fin ((M - J) * P),
        multiBlockLift (M - J) hP lamBar row * H ((latentRowEquiv M J P).symm row) (b, j, c)) =
      ∑ lr : Fin (M - J) × Fin P,
        multiBlockLift (M - J) hP lamBar (latentRowEquiv M J P lr) * H lr (b, j, c) :=
    Fintype.sum_equiv (latentRowEquiv M J P).symm _ _ fun lr ↦ by rw [Equiv.apply_symm_apply]
  have hterm : ∀ l : Fin (M - J),
      (∑ r : Fin P,
        multiBlockLift (M - J) hP lamBar (latentRowEquiv M J P (l, r)) * H (l, r) (b, j, c)) =
      blockLift hP (fun t ↦ ∑ r' : Fin Q,
        lamBar (latentRowEquiv M J Q (l, r')) * HBar (l, r') (b, j, t)) c := by
    intro l
    have hslice : ∀ r : Fin P,
        multiBlockLift (M - J) hP lamBar (latentRowEquiv M J P (l, r)) =
          blockLift hP (fun t ↦ lamBar (latentRowEquiv M J Q (l, t))) r := by
      intro r
      rw [latentRowEquiv_apply, multiBlockLift_finProdFinEquiv]
      refine congrArg (fun f ↦ blockLift hP f r) (funext fun t ↦ ?_)
      rw [latentRowEquiv_apply]
    simp_rw [hslice]
    exact hblock l b j (fun t ↦ lamBar (latentRowEquiv M J Q (l, t))) c
  have hsumQ : ∀ t : Fin Q,
      (∑ lr : Fin (M - J) × Fin Q,
        lamBar (latentRowEquiv M J Q lr) * HBar lr (b, j, t)) =
      ∑ row : Fin ((M - J) * Q),
        lamBar row * HBar ((latentRowEquiv M J Q).symm row) (b, j, t) :=
    fun t ↦ (Fintype.sum_equiv (latentRowEquiv M J Q).symm _ _ fun lr ↦ by
      rw [Equiv.apply_symm_apply]).symm
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [hsumP, Fintype.sum_prod_type]
  simp_rw [hterm]
  have hlin :
      (∑ l : Fin (M - J),
        blockLift hP (fun t ↦ ∑ r' : Fin Q,
          lamBar (latentRowEquiv M J Q (l, r')) * HBar (l, r') (b, j, t)) c) =
      blockLift hP (fun t ↦ ∑ l : Fin (M - J), ∑ r' : Fin Q,
        lamBar (latentRowEquiv M J Q (l, r')) * HBar (l, r') (b, j, t)) c := by
    rw [← Finset.sum_apply, ← map_sum (blockLift hP)]
    exact congrArg (fun f ↦ blockLift hP f c) (funext fun _ ↦ Finset.sum_apply _ _ _)
  rw [hlin, colEquiv_eq_finProdFinEquiv' M P b j c, multiBlockLift_finProdFinEquiv]
  refine congrArg (fun f ↦ blockLift hP f c) (funext fun t ↦ ?_)
  rw [← colEquiv_eq_finProdFinEquiv' M Q b j t]
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← hsumQ t, Fintype.sum_prod_type]

private lemma vecMul_affinePerm_blockLift {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a : Units (ZMod P)) (b : ZMod P)
    (aBar : Units (ZMod Q)) (bBar : ZMod Q)
    (haBar : (aBar : ZMod Q) = ZMod.cast (a : ZMod P))
    (hbBar : bBar = ZMod.cast b)
    (uBar : Fin Q → ZMod 2) (c : Fin P) :
    (∑ r : Fin P,
        blockLift hP uBar r * (affinePerm P (a : ZMod P) b a.isUnit).permMatrix (ZMod 2) r c) =
      blockLift hP (fun t ↦ ∑ r' : Fin Q,
        uBar r' * (affinePerm Q (aBar : ZMod Q) bBar aBar.isUnit).permMatrix (ZMod 2) r' t) c := by
  have hmul := affineAPM_transpose_mulVec_blockLift hP (a : ZMod P) b a.isUnit uBar
  rw [affineAPM_def, affineAPM_def] at hmul
  have ha' : IsUnit (ZMod.cast (a : ZMod P) : ZMod Q) := by
    simpa using a.isUnit.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))
  have hperm : affinePerm Q (aBar : ZMod Q) bBar aBar.isUnit =
      affinePerm Q (ZMod.cast (a : ZMod P)) (ZMod.cast b) ha' :=
    (affinePerm_eq_iff Q (aBar : ZMod Q) bBar aBar.isUnit _ _ ha').mpr ⟨haBar, hbBar⟩
  have h1 : (∑ r : Fin P,
      blockLift hP uBar r * (affinePerm P (a : ZMod P) b a.isUnit).permMatrix (ZMod 2) r c) =
      (((affinePerm P (a : ZMod P) b a.isUnit).permMatrix (ZMod 2))ᵀ *ᵥ blockLift hP uBar) c := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
  rw [h1, congrFun hmul c, ← hperm]
  refine congrArg (fun f ↦ blockLift hP f c) (funext fun t ↦ ?_)
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]

private lemma vecMul_affinePerm_transpose_blockLift {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a : Units (ZMod P)) (b : ZMod P)
    (aBar : Units (ZMod Q)) (bBar : ZMod Q)
    (haBar : (aBar : ZMod Q) = ZMod.cast (a : ZMod P))
    (hbBar : bBar = ZMod.cast b)
    (uBar : Fin Q → ZMod 2) (c : Fin P) :
    (∑ r : Fin P,
        blockLift hP uBar r *
          ((affinePerm P (a : ZMod P) b a.isUnit).permMatrix (ZMod 2))ᵀ r c) =
      blockLift hP (fun t ↦ ∑ r' : Fin Q,
        uBar r' *
          ((affinePerm Q (aBar : ZMod Q) bBar aBar.isUnit).permMatrix (ZMod 2))ᵀ r' t) c := by
  have hmul := affineAPM_mulVec_blockLift hP (a : ZMod P) b a.isUnit uBar
  rw [affineAPM_def, affineAPM_def] at hmul
  have ha' : IsUnit (ZMod.cast (a : ZMod P) : ZMod Q) := by
    simpa using a.isUnit.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))
  have hperm : affinePerm Q (aBar : ZMod Q) bBar aBar.isUnit =
      affinePerm Q (ZMod.cast (a : ZMod P)) (ZMod.cast b) ha' :=
    (affinePerm_eq_iff Q (aBar : ZMod Q) bBar aBar.isUnit _ _ ha').mpr ⟨haBar, hbBar⟩
  have h1 : (∑ r : Fin P,
      blockLift hP uBar r * ((affinePerm P (a : ZMod P) b a.isUnit).permMatrix (ZMod 2))ᵀ r c) =
      ((affinePerm P (a : ZMod P) b a.isUnit).permMatrix (ZMod 2) *ᵥ blockLift hP uBar) c := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
  rw [h1, congrFun hmul c, ← hperm]
  refine congrArg (fun f ↦ blockLift hP f c) (funext fun t ↦ ?_)
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]

/-- Latent `X` row-combination descent for an affine APM family: lifting a quotient latent
coefficient vector `\bar{\lambda}` by `\iota_{m, M - J}` and multiplying by `\tilde{H}_X` coincides
with lifting `\bar{\lambda}^{\mathsf T} \bar{\tilde{H}}_X^{(m)}` by `\iota_{m, 2 M}`. -/
theorem multiBlockLift_vecMul_HXLat {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    (lamBar : Fin ((M - J) * Q) → ZMod 2) :
    multiBlockLift (M - J) hP lamBar ᵥ* (A.toAPMFamily.toCSSDecomposition J hJ).HXLat =
      multiBlockLift (2 * M) hP
        (lamBar ᵥ* ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HXLat) := by
  simp only [APMFamily.toCSSDecomposition_HXLat]
  refine multiBlockLift_vecMul_latentBlock hP
    (A.toAPMFamily.HXLatBlock J hJ) ((A.quotient m Q hP).toAPMFamily.HXLatBlock J hJ)
    (fun l b j uBar c ↦ ?_) lamBar
  fin_cases b
  · simp only [Fin.zero_eta, APMFamily.HXLatBlock_apply, APMFamily.HXHatBlock_zero,
      AffineAPMFamily.toAPMFamily_F]
    exact vecMul_affinePerm_blockLift hP (A.aF _) (A.bF _)
      ((A.quotient m Q hP).aF _) ((A.quotient m Q hP).bF _)
      (A.quotient_aF m Q hP _) (A.quotient_bF m Q hP _) uBar c
  · simp only [Fin.mk_one, APMFamily.HXLatBlock_apply, APMFamily.HXHatBlock_one,
      AffineAPMFamily.toAPMFamily_G]
    exact vecMul_affinePerm_blockLift hP (A.aG _) (A.bG _)
      ((A.quotient m Q hP).aG _) ((A.quotient m Q hP).bG _)
      (A.quotient_aG m Q hP _) (A.quotient_bG m Q hP _) uBar c

/-- Latent `Z` row-combination descent for an affine APM family: lifting a quotient latent
coefficient vector `\bar{\lambda}` by `\iota_{m, M - J}` and multiplying by `\tilde{H}_Z` coincides
with lifting `\bar{\lambda}^{\mathsf T} \bar{\tilde{H}}_Z^{(m)}` by `\iota_{m, 2 M}`. -/
theorem multiBlockLift_vecMul_HZLat {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    (lamBar : Fin ((M - J) * Q) → ZMod 2) :
    multiBlockLift (M - J) hP lamBar ᵥ* (A.toAPMFamily.toCSSDecomposition J hJ).HZLat =
      multiBlockLift (2 * M) hP
        (lamBar ᵥ* ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition J hJ).HZLat) := by
  simp only [APMFamily.toCSSDecomposition_HZLat]
  refine multiBlockLift_vecMul_latentBlock hP
    (A.toAPMFamily.HZLatBlock J hJ) ((A.quotient m Q hP).toAPMFamily.HZLatBlock J hJ)
    (fun l b j uBar c ↦ ?_) lamBar
  fin_cases b
  · simp only [Fin.zero_eta, APMFamily.HZLatBlock_apply, APMFamily.HZHatBlock_zero,
      AffineAPMFamily.toAPMFamily_G]
    exact vecMul_affinePerm_transpose_blockLift hP (A.aG _) (A.bG _)
      ((A.quotient m Q hP).aG _) ((A.quotient m Q hP).bG _)
      (A.quotient_aG m Q hP _) (A.quotient_bG m Q hP _) uBar c
  · simp only [Fin.mk_one, APMFamily.HZLatBlock_apply, APMFamily.HZHatBlock_one,
      AffineAPMFamily.toAPMFamily_F]
    exact vecMul_affinePerm_transpose_blockLift hP (A.aF _) (A.bF _)
      ((A.quotient m Q hP).aF _) ((A.quotient m Q hP).bF _)
      (A.quotient_aF m Q hP _) (A.quotient_bF m Q hP _) uBar c

/-- Multiplying a blockwise `m`-block-constant latent coefficient vector `\lambda \in U_m((M-J)P)`
by `\tilde{H}_X` produces a blockwise `m`-block-constant vector in `U_m(2 M P)`. -/
theorem vecMul_HXLat_mem_multiBlockSubmodule {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {lam : Fin ((M - J) * P) → ZMod 2} (hlam : lam ∈ multiBlockSubmodule (M - J) hP) :
    lam ᵥ* (A.toAPMFamily.toCSSDecomposition J hJ).HXLat ∈ multiBlockSubmodule (2 * M) hP := by
  have hQ : NeZero Q := neZero_right_of_eq_mul hP
  rw [← multiBlockLift_multiBlockCompress_of_mem (M - J) hP hlam,
    @multiBlockLift_vecMul_HXLat M P _ _ A J hJ m Q hQ hP]
  exact multiBlockLift_mem_multiBlockSubmodule (2 * M) hP _

/-- Multiplying a blockwise `m`-block-constant latent coefficient vector `\lambda \in U_m((M-J)P)`
by `\tilde{H}_Z` produces a blockwise `m`-block-constant vector in `U_m(2 M P)`. -/
theorem vecMul_HZLat_mem_multiBlockSubmodule {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {lam : Fin ((M - J) * P) → ZMod 2} (hlam : lam ∈ multiBlockSubmodule (M - J) hP) :
    lam ᵥ* (A.toAPMFamily.toCSSDecomposition J hJ).HZLat ∈ multiBlockSubmodule (2 * M) hP := by
  have hQ : NeZero Q := neZero_right_of_eq_mul hP
  rw [← multiBlockLift_multiBlockCompress_of_mem (M - J) hP hlam,
    @multiBlockLift_vecMul_HZLat M P _ _ A J hJ m Q hQ hP]
  exact multiBlockLift_mem_multiBlockSubmodule (2 * M) hP _

/-- Under the block-constant mixed-product kernel hypothesis
`\mathrm{Ker}(H_Z \tilde{H}_X^{\mathsf T}) \subseteq U_m((M - J) P)`, every `X`-side latent
codeword in `C_Z \cap \mathrm{Row}(\tilde{H}_X)` is blockwise `m`-block constant. -/
theorem codeZ_inf_HXLat_le_multiBlockSubmodule {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    (hkerX : ((A.toAPMFamily.toCSSDecomposition J hJ).HZ *
      (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.transpose).checkedBy ≤
      multiBlockSubmodule (M - J) hP) :
    ((A.toAPMFamily.toCSSDecomposition J hJ).codeZ ⊓
      (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.generatedBy :
      Submodule (ZMod 2) (Fin (2 * M * P) → ZMod 2)) ≤
      multiBlockSubmodule (2 * M) hP := by
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨hxZ, hxLat⟩
  rw [Matrix.mem_generatedBy_iff] at hxLat
  obtain ⟨lam, rfl⟩ := hxLat
  rw [CSSDecomposition.mem_codeZ_iff, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at hxZ
  have hlam : lam ∈ multiBlockSubmodule (M - J) hP :=
    hkerX (Matrix.mem_checkedBy_iff.mpr hxZ)
  exact vecMul_HXLat_mem_multiBlockSubmodule A J hJ hP hlam

/-- Under the block-constant mixed-product kernel hypothesis
`\mathrm{Ker}(H_X \tilde{H}_Z^{\mathsf T}) \subseteq U_m((M - J) P)`, every `Z`-side latent
codeword in `C_X \cap \mathrm{Row}(\tilde{H}_Z)` is blockwise `m`-block constant. -/
theorem codeX_inf_HZLat_le_multiBlockSubmodule {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    (hkerZ : ((A.toAPMFamily.toCSSDecomposition J hJ).HX *
      (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.transpose).checkedBy ≤
      multiBlockSubmodule (M - J) hP) :
    ((A.toAPMFamily.toCSSDecomposition J hJ).codeX ⊓
      (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.generatedBy :
      Submodule (ZMod 2) (Fin (2 * M * P) → ZMod 2)) ≤
      multiBlockSubmodule (2 * M) hP := by
  intro z hz
  rcases Submodule.mem_inf.mp hz with ⟨hzX, hzLat⟩
  rw [Matrix.mem_generatedBy_iff] at hzLat
  obtain ⟨lam, rfl⟩ := hzLat
  rw [CSSDecomposition.mem_codeX_iff, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at hzX
  have hlam : lam ∈ multiBlockSubmodule (M - J) hP :=
    hkerZ (Matrix.mem_checkedBy_iff.mpr hzX)
  exact vecMul_HZLat_mem_multiBlockSubmodule A J hJ hP hlam

/-- Compressed `X`-side latent image
`\bar{\mathcal{L}}_X := \pi_{m, 2 M}(C_Z \cap \mathrm{Row}(\tilde{H}_X)) \subseteq
\mathbb{F}_2^{2 M Q}`. -/
def compressedLatentImageX {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    Submodule (ZMod 2) (Fin (2 * M * Q) → ZMod 2) :=
  Submodule.map (multiBlockCompress (2 * M) hP)
    ((A.toAPMFamily.toCSSDecomposition J hJ).codeZ ⊓
      (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.generatedBy)

/-- Compressed `Z`-side latent image
`\bar{\mathcal{L}}_Z := \pi_{m, 2 M}(C_X \cap \mathrm{Row}(\tilde{H}_Z)) \subseteq
\mathbb{F}_2^{2 M Q}`. -/
def compressedLatentImageZ {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    Submodule (ZMod 2) (Fin (2 * M * Q) → ZMod 2) :=
  Submodule.map (multiBlockCompress (2 * M) hP)
    ((A.toAPMFamily.toCSSDecomposition J hJ).codeX ⊓
      (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.generatedBy)

/-- Defining equation for `compressedLatentImageX`. -/
theorem compressedLatentImageX_def {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    compressedLatentImageX A J hJ hP =
      Submodule.map (multiBlockCompress (2 * M) hP)
        ((A.toAPMFamily.toCSSDecomposition J hJ).codeZ ⊓
          (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.generatedBy) := by
  unfold compressedLatentImageX
  rfl

/-- Defining equation for `compressedLatentImageZ`. -/
theorem compressedLatentImageZ_def {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    compressedLatentImageZ A J hJ hP =
      Submodule.map (multiBlockCompress (2 * M) hP)
        ((A.toAPMFamily.toCSSDecomposition J hJ).codeX ⊓
          (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.generatedBy) := by
  unfold compressedLatentImageZ
  rfl

/-- Membership characterization for `compressedLatentImageX`. -/
@[simp]
theorem mem_compressedLatentImageX_iff {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    (xBar : Fin (2 * M * Q) → ZMod 2) :
    xBar ∈ compressedLatentImageX A J hJ hP ↔
      ∃ x ∈ (A.toAPMFamily.toCSSDecomposition J hJ).codeZ ⊓
          (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.generatedBy,
        multiBlockCompress (2 * M) hP x = xBar :=
  Submodule.mem_map

/-- Membership characterization for `compressedLatentImageZ`. -/
@[simp]
theorem mem_compressedLatentImageZ_iff {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    (zBar : Fin (2 * M * Q) → ZMod 2) :
    zBar ∈ compressedLatentImageZ A J hJ hP ↔
      ∃ z ∈ (A.toAPMFamily.toCSSDecomposition J hJ).codeX ⊓
          (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.generatedBy,
        multiBlockCompress (2 * M) hP z = zBar :=
  Submodule.mem_map

/-! ### Exact latent lower bounds under block-constant kernel hypotheses -/

/-- Exact `X`-side latent distance lower bound under a block-constant mixed-product kernel: if
`\mathrm{Ker}(H_Z \tilde{H}_X^{\mathsf T}) \subseteq U_m((M - J) P)` and every nonzero vector in
`\bar{\mathcal{L}}_X` has Hamming weight at least `\tau_X`, then
`d_X^{(\mathrm{lat})} \ge m \tau_X`. -/
theorem latent_lower_X {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {τX : ℕ}
    (hkerX : ((A.toAPMFamily.toCSSDecomposition J hJ).HZ *
      (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.transpose).checkedBy ≤
      multiBlockSubmodule (M - J) hP)
    (hwtX : ∀ xBar ∈ compressedLatentImageX A J hJ hP, xBar ≠ 0 → τX ≤ hammingWeight xBar) :
    ((m * τX : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition J hJ).distXLat := by
  let C := A.toAPMFamily.toCSSDecomposition J hJ
  rw [C.distXLat_def]
  apply le_minWeight
  rintro x ⟨hxRep, hxLat⟩
  rw [C.mem_logicalRepsX_iff] at hxRep
  rcases hxRep with ⟨hxZ, hxNotRow⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hxNotRow (h0 ▸ Submodule.zero_mem _)
  have hxInf : x ∈ C.codeZ ⊓ C.HXLat.generatedBy :=
    ⟨(C.mem_codeZ_iff x).mpr hxZ, hxLat⟩
  have hxMB : x ∈ multiBlockSubmodule (2 * M) hP :=
    codeZ_inf_HXLat_le_multiBlockSubmodule A J hJ hP hkerX hxInf
  let xBar := multiBlockCompress (2 * M) hP x
  have hxBarMem : xBar ∈ compressedLatentImageX A J hJ hP :=
    (mem_compressedLatentImageX_iff A J hJ hP xBar).mpr ⟨x, hxInf, rfl⟩
  have hxLift : multiBlockLift (2 * M) hP xBar = x :=
    multiBlockLift_multiBlockCompress_of_mem (2 * M) hP hxMB
  have hxBar0 : xBar ≠ 0 := by
    intro h0
    apply hx0
    rw [← hxLift, h0, map_zero]
  have hwt : m * τX ≤ hammingWeight x := by
    rw [← hxLift, hammingWeight_multiBlockLift (2 * M) hP xBar]
    exact Nat.mul_le_mul_left m (hwtX xBar hxBarMem hxBar0)
  exact Nat.cast_le.mpr hwt

/-- Exact `Z`-side latent distance lower bound under a block-constant mixed-product kernel: if
`\mathrm{Ker}(H_X \tilde{H}_Z^{\mathsf T}) \subseteq U_m((M - J) P)` and every nonzero vector in
`\bar{\mathcal{L}}_Z` has Hamming weight at least `\tau_Z`, then
`d_Z^{(\mathrm{lat})} \ge m \tau_Z`. -/
theorem latent_lower_Z {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {τZ : ℕ}
    (hkerZ : ((A.toAPMFamily.toCSSDecomposition J hJ).HX *
      (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.transpose).checkedBy ≤
      multiBlockSubmodule (M - J) hP)
    (hwtZ : ∀ zBar ∈ compressedLatentImageZ A J hJ hP, zBar ≠ 0 → τZ ≤ hammingWeight zBar) :
    ((m * τZ : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition J hJ).distZLat := by
  let C := A.toAPMFamily.toCSSDecomposition J hJ
  rw [C.distZLat_def]
  apply le_minWeight
  rintro z ⟨hzRep, hzLat⟩
  rw [C.mem_logicalRepsZ_iff] at hzRep
  rcases hzRep with ⟨hzX, hzNotRow⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hzNotRow (h0 ▸ Submodule.zero_mem _)
  have hzInf : z ∈ C.codeX ⊓ C.HZLat.generatedBy :=
    ⟨(C.mem_codeX_iff z).mpr hzX, hzLat⟩
  have hzMB : z ∈ multiBlockSubmodule (2 * M) hP :=
    codeX_inf_HZLat_le_multiBlockSubmodule A J hJ hP hkerZ hzInf
  let zBar := multiBlockCompress (2 * M) hP z
  have hzBarMem : zBar ∈ compressedLatentImageZ A J hJ hP :=
    (mem_compressedLatentImageZ_iff A J hJ hP zBar).mpr ⟨z, hzInf, rfl⟩
  have hzLift : multiBlockLift (2 * M) hP zBar = z :=
    multiBlockLift_multiBlockCompress_of_mem (2 * M) hP hzMB
  have hzBar0 : zBar ≠ 0 := by
    intro h0
    apply hz0
    rw [← hzLift, h0, map_zero]
  have hwt : m * τZ ≤ hammingWeight z := by
    rw [← hzLift, hammingWeight_multiBlockLift (2 * M) hP zBar]
    exact Nat.mul_le_mul_left m (hwtZ zBar hzBarMem hzBar0)
  exact Nat.cast_le.mpr hwt

/-- Combined `X`- and `Z`-side exact latent lower bounds under block-constant mixed-product kernel
hypotheses: if `\mathrm{Ker}(H_Z \tilde{H}_X^{\mathsf T}) \subseteq U_m((M - J) P)` and
`\mathrm{Ker}(H_X \tilde{H}_Z^{\mathsf T}) \subseteq U_m((M - J) P)` and nonzero vectors in
`\bar{\mathcal{L}}_X, \bar{\mathcal{L}}_Z` have weights at least `\tau_X, \tau_Z`, then
`d_X^{(\mathrm{lat})} \ge m \tau_X` and `d_Z^{(\mathrm{lat})} \ge m \tau_Z`. -/
theorem latent_lower_bounds {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {τX τZ : ℕ}
    (hkerX : ((A.toAPMFamily.toCSSDecomposition J hJ).HZ *
      (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.transpose).checkedBy ≤
      multiBlockSubmodule (M - J) hP)
    (hkerZ : ((A.toAPMFamily.toCSSDecomposition J hJ).HX *
      (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.transpose).checkedBy ≤
      multiBlockSubmodule (M - J) hP)
    (hwtX : ∀ xBar ∈ compressedLatentImageX A J hJ hP, xBar ≠ 0 → τX ≤ hammingWeight xBar)
    (hwtZ : ∀ zBar ∈ compressedLatentImageZ A J hJ hP, zBar ≠ 0 → τZ ≤ hammingWeight zBar) :
    ((m * τX : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition J hJ).distXLat ∧
      ((m * τZ : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition J hJ).distZLat :=
  ⟨latent_lower_X A J hJ hP hkerX hwtX, latent_lower_Z A J hJ hP hkerZ hwtZ⟩

/-! ### Rank test for single-block `m`-block-constant kernels -/

/-- Single-block binary test matrix `B_m \in \mathbb{F}_2^{(m - 1) Q \times P}` for `P = m * Q`,
whose row indexed by `(j, t) \in \mathrm{Fin}(m - 1) \times \mathrm{Fin}(Q)` is
`e_t + e_{t + (j + 1) Q}`. -/
def blockConstTestMatrix {P m Q : ℕ} (hP : P = m * Q) :
    Matrix (Fin ((m - 1) * Q)) (Fin P) (ZMod 2) :=
  Matrix.of fun row ↦
    let jt := finProdFinEquiv.symm row
    Pi.single (blockIndexEquiv hP (jt.2, ⟨0, by have := jt.1.isLt; omega⟩)) 1 +
      Pi.single (blockIndexEquiv hP (jt.2, ⟨jt.1.val + 1, by have := jt.1.isLt; omega⟩)) 1

/-- Defining equation for `blockConstTestMatrix`. -/
theorem blockConstTestMatrix_def {P m Q : ℕ} (hP : P = m * Q) :
    blockConstTestMatrix hP =
      Matrix.of fun row ↦
        let jt := finProdFinEquiv.symm row
        Pi.single (blockIndexEquiv hP (jt.2, ⟨0, by have := jt.1.isLt; omega⟩)) 1 +
          Pi.single (blockIndexEquiv hP (jt.2, ⟨jt.1.val + 1, by have := jt.1.isLt; omega⟩))
            1 := by
  unfold blockConstTestMatrix
  rfl

/-- Entry evaluation of `blockConstTestMatrix` at row `finProdFinEquiv (j, t)`. -/
@[simp]
theorem blockConstTestMatrix_apply {P m Q : ℕ} (hP : P = m * Q)
    (j : Fin (m - 1)) (t : Fin Q) (p : Fin P) :
    blockConstTestMatrix hP (finProdFinEquiv (j, t)) p =
      (Pi.single (blockIndexEquiv hP (t, ⟨0, by have := j.isLt; omega⟩)) 1 : Fin P → ZMod 2) p +
        (Pi.single (blockIndexEquiv hP (t, ⟨j.val + 1, by have := j.isLt; omega⟩)) 1 :
          Fin P → ZMod 2) p := by
  rw [blockConstTestMatrix_def, Matrix.of_apply]
  simp only [Equiv.symm_apply_apply, Pi.add_apply]

private lemma blockConstTestMatrix_mulVec_apply {P m Q : ℕ} (hP : P = m * Q)
    (x : Fin P → ZMod 2) (j : Fin (m - 1)) (t : Fin Q) :
    (blockConstTestMatrix hP *ᵥ x) (finProdFinEquiv (j, t)) =
      x (blockIndexEquiv hP (t, ⟨0, by have := j.isLt; omega⟩)) +
        x (blockIndexEquiv hP (t, ⟨j.val + 1, by have := j.isLt; omega⟩)) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Pi.single_apply]

/-- The parity-check kernel `\mathrm{Ker}(B_m)` of `blockConstTestMatrix hP` coincides with the
`m`-block-constant subspace `U_m(P)`. -/
theorem blockConstTestMatrix_checkedBy {P m Q : ℕ} (hP : P = m * Q) :
    (blockConstTestMatrix hP).checkedBy = blockConstantSubmodule hP := by
  ext x
  rw [Matrix.mem_checkedBy_iff, mem_blockConstantSubmodule_coset_iff]
  constructor
  · intro hx t j₁ j₂
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ j₁)
    have hzero : ∀ k : Fin m,
        x (blockIndexEquiv hP (t, k)) = x (blockIndexEquiv hP (t, ⟨0, hm⟩)) := by
      intro k
      by_cases hk : k.val = 0
      · have hkeq : k = ⟨0, hm⟩ := Fin.ext hk
        rw [hkeq]
      · let j : Fin (m - 1) := ⟨k.val - 1, by omega⟩
        have hrow := congrFun hx (finProdFinEquiv (j, t))
        rw [Pi.zero_apply, blockConstTestMatrix_mulVec_apply, zmod2_add_eq_zero_iff] at hrow
        have hkj : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin m) = k := by
          ext
          dsimp [j]
          omega
        exact (hkj ▸ hrow).symm
    exact (hzero j₁).trans (hzero j₂).symm
  · intro hx
    ext row
    obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [Pi.zero_apply, blockConstTestMatrix_mulVec_apply, zmod2_add_eq_zero_iff]
    exact hx t ⟨0, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩

/-- For any binary matrix `A \in \mathbb{F}_2^{r \times P}`, `\mathrm{Ker}(A) \subseteq U_m(P)`
holds if and only if `\mathrm{Row}(B_m) \subseteq \mathrm{Row}(A)`. -/
theorem kernel_le_blockConstantSubmodule_iff_generatedBy {r P m Q : ℕ} (hP : P = m * Q)
    (A : Matrix (Fin r) (Fin P) (ZMod 2)) :
    A.checkedBy ≤ blockConstantSubmodule hP ↔
      (blockConstTestMatrix hP).generatedBy ≤ A.generatedBy := by
  rw [← blockConstTestMatrix_checkedBy hP,
    Matrix.checkedBy_eq_euclideanDual_generatedBy A,
    Matrix.checkedBy_eq_euclideanDual_generatedBy (blockConstTestMatrix hP),
    Submodule.euclideanDual_le_euclideanDual_iff]

/-- Row-space inclusion `\mathrm{Row}(B_m) \subseteq \mathrm{Row}(A)` holds if and only if
stacking `B_m` below `A` preserves the binary matrix rank. -/
theorem generatedBy_le_iff_rank_fromRows {r P m Q : ℕ} (hP : P = m * Q)
    (A : Matrix (Fin r) (Fin P) (ZMod 2)) :
    (blockConstTestMatrix hP).generatedBy ≤ A.generatedBy ↔
      (Matrix.fromRows A (blockConstTestMatrix hP)).rank = A.rank :=
  matrix_generatedBy_le_iff_rank_fromRows A (blockConstTestMatrix hP)

/-- Rank test for single-block `m`-block-constant kernels: for any binary matrix
`A \in \mathbb{F}_2^{r \times P}`, `\mathrm{Ker}(A) \subseteq U_m(P)` holds if and only if
`\mathrm{rank}\begin{bmatrix} A \\ B_m \end{bmatrix} = \mathrm{rank}(A)`. -/
theorem kernel_rank_test {r P m Q : ℕ} (hP : P = m * Q)
    (A : Matrix (Fin r) (Fin P) (ZMod 2)) :
    A.checkedBy ≤ blockConstantSubmodule hP ↔
      (Matrix.fromRows A (blockConstTestMatrix hP)).rank = A.rank := by
  rw [kernel_le_blockConstantSubmodule_iff_generatedBy hP A,
    generatedBy_le_iff_rank_fromRows hP A]

/-! ### Multi-block Kronecker rank test and exact latent certification -/

private lemma kronecker_one_submatrix_mulVec {s q P : ℕ}
    (B : Matrix (Fin q) (Fin P) (ZMod 2))
    (x : Fin (s * P) → ZMod 2) (k : Fin s) (row : Fin q) :
    (((Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) (ZMod 2)) B).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ x) (finProdFinEquiv (k, row)) =
      (B *ᵥ fun p ↦ x (finProdFinEquiv (k, p))) row := by
  have hsum :
      (∑ col : Fin (s * P),
        ((1 : Matrix (Fin s) (Fin s) (ZMod 2)) k (finProdFinEquiv.symm col).1 *
          B row (finProdFinEquiv.symm col).2) * x col) =
      ∑ kp : Fin s × Fin P,
        ((1 : Matrix (Fin s) (Fin s) (ZMod 2)) k kp.1 * B row kp.2) *
          x (finProdFinEquiv kp) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun col ↦ by rw [Equiv.apply_symm_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [Ne.symm hk']
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Multi-block Kronecker test matrix
`B_m^{(s)} := I_s \otimes B_m \in \mathbb{F}_2^{s (m - 1) Q \times s P}` checking `m`-block
constancy across `s` consecutive length-`P` blocks. -/
def multiBlockConstTestMatrix (s : ℕ) {P m Q : ℕ} (hP : P = m * Q) :
    Matrix (Fin (s * ((m - 1) * Q))) (Fin (s * P)) (ZMod 2) :=
  (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) (ZMod 2))
    (blockConstTestMatrix hP)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Defining equation for `multiBlockConstTestMatrix`. -/
theorem multiBlockConstTestMatrix_def (s : ℕ) {P m Q : ℕ} (hP : P = m * Q) :
    multiBlockConstTestMatrix s hP =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) (ZMod 2))
        (blockConstTestMatrix hP)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  unfold multiBlockConstTestMatrix
  rfl

/-- Block-coordinate entry evaluation of `multiBlockConstTestMatrix`. -/
@[simp]
theorem multiBlockConstTestMatrix_apply (s : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (k₁ k₂ : Fin s) (row : Fin ((m - 1) * Q)) (col : Fin P) :
    multiBlockConstTestMatrix s hP (finProdFinEquiv (k₁, row)) (finProdFinEquiv (k₂, col)) =
      if k₁ = k₂ then blockConstTestMatrix hP row col else 0 := by
  rw [multiBlockConstTestMatrix_def]
  simp [Matrix.one_apply]

/-- The parity-check kernel `\mathrm{Ker}(B_m^{(s)})` of `multiBlockConstTestMatrix s hP` coincides
with the multi-block `m`-block-constant subspace `U_m(s P)`. -/
theorem multiBlockConstTestMatrix_checkedBy (s : ℕ) {P m Q : ℕ} (hP : P = m * Q) :
    (multiBlockConstTestMatrix s hP).checkedBy = multiBlockSubmodule s hP := by
  ext x
  rw [Matrix.mem_checkedBy_iff, mem_multiBlockSubmodule_iff]
  simp_rw [← blockConstTestMatrix_checkedBy hP, Matrix.mem_checkedBy_iff]
  constructor
  · intro hx k
    ext row
    have h := congrFun hx (finProdFinEquiv (k, row))
    rw [multiBlockConstTestMatrix_def, kronecker_one_submatrix_mulVec] at h
    exact h
  · intro hx
    ext idx
    obtain ⟨⟨k, row⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [multiBlockConstTestMatrix_def, kronecker_one_submatrix_mulVec]
    exact congrFun (hx k) row

/-- Multi-block kernel rank test: for any binary matrix `Mtx \in \mathbb{F}_2^{r \times s P}`,
`\mathrm{Ker}(Mtx) \subseteq U_m(s P)` holds if and only if stacking `B_m^{(s)}` below `Mtx`
preserves the binary matrix rank. -/
theorem checkedBy_le_multiBlockSubmodule_iff_rank {r s P m Q : ℕ} (hP : P = m * Q)
    (Mtx : Matrix (Fin r) (Fin (s * P)) (ZMod 2)) :
    Mtx.checkedBy ≤ multiBlockSubmodule s hP ↔
      (Matrix.fromRows Mtx (multiBlockConstTestMatrix s hP)).rank = Mtx.rank := by
  rw [← multiBlockConstTestMatrix_checkedBy s hP,
    Matrix.checkedBy_eq_euclideanDual_generatedBy Mtx,
    Matrix.checkedBy_eq_euclideanDual_generatedBy (multiBlockConstTestMatrix s hP),
    Submodule.euclideanDual_le_euclideanDual_iff,
    matrix_generatedBy_le_iff_rank_fromRows Mtx (multiBlockConstTestMatrix s hP)]

/-- Machine-readable rank characterization of the `X`-side latent block-constant kernel hypothesis
`\mathrm{Ker}(H_Z \tilde{H}_X^{\mathsf T}) \subseteq U_m((M - J) P)`. -/
theorem latent_kernel_rank_test_X {M P : ℕ} [NeZero M] [NeZero P]
    (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    ((C.toCSSDecomposition J hJ).HZ *
        (C.toCSSDecomposition J hJ).HXLat.transpose).checkedBy ≤
        multiBlockSubmodule (M - J) hP ↔
      (Matrix.fromRows
        ((C.toCSSDecomposition J hJ).HZ * (C.toCSSDecomposition J hJ).HXLat.transpose)
        (multiBlockConstTestMatrix (M - J) hP)).rank =
        ((C.toCSSDecomposition J hJ).HZ * (C.toCSSDecomposition J hJ).HXLat.transpose).rank :=
  checkedBy_le_multiBlockSubmodule_iff_rank hP _

/-- Machine-readable rank characterization of the `Z`-side latent block-constant kernel hypothesis
`\mathrm{Ker}(H_X \tilde{H}_Z^{\mathsf T}) \subseteq U_m((M - J) P)`. -/
theorem latent_kernel_rank_test_Z {M P : ℕ} [NeZero M] [NeZero P]
    (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    ((C.toCSSDecomposition J hJ).HX *
        (C.toCSSDecomposition J hJ).HZLat.transpose).checkedBy ≤
        multiBlockSubmodule (M - J) hP ↔
      (Matrix.fromRows
        ((C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZLat.transpose)
        (multiBlockConstTestMatrix (M - J) hP)).rank =
        ((C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZLat.transpose).rank :=
  checkedBy_le_multiBlockSubmodule_iff_rank hP _

/-- Combined machine-readable binary rank characterization of both `X`- and `Z`-side latent
block-constant kernel hypotheses. -/
theorem latent_kernel_rank_test {M P : ℕ} [NeZero M] [NeZero P]
    (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q) :
    (((C.toCSSDecomposition J hJ).HZ *
        (C.toCSSDecomposition J hJ).HXLat.transpose).checkedBy ≤
        multiBlockSubmodule (M - J) hP ∧
      ((C.toCSSDecomposition J hJ).HX *
        (C.toCSSDecomposition J hJ).HZLat.transpose).checkedBy ≤
        multiBlockSubmodule (M - J) hP) ↔
      ((Matrix.fromRows
        ((C.toCSSDecomposition J hJ).HZ * (C.toCSSDecomposition J hJ).HXLat.transpose)
        (multiBlockConstTestMatrix (M - J) hP)).rank =
        ((C.toCSSDecomposition J hJ).HZ * (C.toCSSDecomposition J hJ).HXLat.transpose).rank ∧
      (Matrix.fromRows
        ((C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZLat.transpose)
        (multiBlockConstTestMatrix (M - J) hP)).rank =
        ((C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZLat.transpose).rank) :=
  and_congr (latent_kernel_rank_test_X C J hJ hP) (latent_kernel_rank_test_Z C J hJ hP)

/-- Exact `X`-side latent distance certification at block factor `m`: combining the mixed-product
rank equality, the lower weight threshold `\tau_X` on nonzero vectors in `\bar{\mathcal{L}}_X`, and
an explicit feasible latent witness `v` of lifted weight `m \tau_X` certifies
`d_X^{(\mathrm{lat})} = m \tau_X`. -/
theorem distXLat_eq_of_rank_test_and_witness {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {τX : ℕ} {v : Fin ((M - J) * P) → ZMod 2}
    (hrank : (Matrix.fromRows
      ((A.toAPMFamily.toCSSDecomposition J hJ).HZ *
        (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.transpose)
      (multiBlockConstTestMatrix (M - J) hP)).rank =
      ((A.toAPMFamily.toCSSDecomposition J hJ).HZ *
        (A.toAPMFamily.toCSSDecomposition J hJ).HXLat.transpose).rank)
    (hwtX : ∀ xBar ∈ compressedLatentImageX A J hJ hP, xBar ≠ 0 → τX ≤ hammingWeight xBar)
    (hv : v ∈ latentKernelSetX (A.toAPMFamily.toCSSDecomposition J hJ))
    (hvw : hammingWeight (v ᵥ* (A.toAPMFamily.toCSSDecomposition J hJ).HXLat) = m * τX) :
    (A.toAPMFamily.toCSSDecomposition J hJ).distXLat = ((m * τX : ℕ) : ℕ∞) := by
  have hlow : ((m * τX : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition J hJ).distXLat :=
    latent_lower_X A J hJ hP ((latent_kernel_rank_test_X A.toAPMFamily J hJ hP).mpr hrank) hwtX
  rw [mem_latentKernelSetX_iff] at hv
  have hup : (A.toAPMFamily.toCSSDecomposition J hJ).distXLat ≤ ((m * τX : ℕ) : ℕ∞) := by
    rw [← hvw]
    exact (latent_upper_X (A.toAPMFamily.toCSSDecomposition J hJ) hv.1 hv.2).1
  exact le_antisymm hup hlow

/-- Exact `Z`-side latent distance certification at block factor `m`: combining the mixed-product
rank equality, the lower weight threshold `\tau_Z` on nonzero vectors in `\bar{\mathcal{L}}_Z`, and
an explicit feasible latent witness `v` of lifted weight `m \tau_Z` certifies
`d_Z^{(\mathrm{lat})} = m \tau_Z`. -/
theorem distZLat_eq_of_rank_test_and_witness {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) {m Q : ℕ} (hP : P = m * Q)
    {τZ : ℕ} {v : Fin ((M - J) * P) → ZMod 2}
    (hrank : (Matrix.fromRows
      ((A.toAPMFamily.toCSSDecomposition J hJ).HX *
        (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.transpose)
      (multiBlockConstTestMatrix (M - J) hP)).rank =
      ((A.toAPMFamily.toCSSDecomposition J hJ).HX *
        (A.toAPMFamily.toCSSDecomposition J hJ).HZLat.transpose).rank)
    (hwtZ : ∀ zBar ∈ compressedLatentImageZ A J hJ hP, zBar ≠ 0 → τZ ≤ hammingWeight zBar)
    (hv : v ∈ latentKernelSetZ (A.toAPMFamily.toCSSDecomposition J hJ))
    (hvw : hammingWeight (v ᵥ* (A.toAPMFamily.toCSSDecomposition J hJ).HZLat) = m * τZ) :
    (A.toAPMFamily.toCSSDecomposition J hJ).distZLat = ((m * τZ : ℕ) : ℕ∞) := by
  have hlow : ((m * τZ : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition J hJ).distZLat :=
    latent_lower_Z A J hJ hP ((latent_kernel_rank_test_Z A.toAPMFamily J hJ hP).mpr hrank) hwtZ
  rw [mem_latentKernelSetZ_iff] at hv
  have hup : (A.toAPMFamily.toCSSDecomposition J hJ).distZLat ≤ ((m * τZ : ℕ) : ℕ∞) := by
    rw [← hvw]
    exact (latent_upper_Z (A.toAPMFamily.toCSSDecomposition J hJ) hv.1 hv.2).1
  exact le_antisymm hup hlow

/-! ### Block-diagonal `(J, L) = (3, 12)` reduction to `\Psi_3` and `\Psi_3^{\mathsf T}` -/

private lemma sub_three_add_eq_three_iff (i l : Fin 3) :
    (i.val : ZMod 6) - ((3 : ZMod 6) + (l.val : ZMod 6)) = 3 ↔ i = l := by
  fin_cases i <;> fin_cases l <;> decide

private lemma three_add_sub_eq_three_iff (i l : Fin 3) :
    ((3 : ZMod 6) + (l.val : ZMod 6)) - (i.val : ZMod 6) = 3 ↔ i = l := by
  fin_cases i <;> fin_cases l <;> decide

private lemma kronecker_one_checkedBy_le_multiBlockSubmodule_iff {s P m Q : ℕ} [NeZero s]
    (hP : P = m * Q) (B : Matrix (Fin P) (Fin P) (ZMod 2)) :
    ((Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) (ZMod 2)) B).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm).checkedBy ≤
      multiBlockSubmodule s hP ↔
      B.checkedBy ≤ blockConstantSubmodule hP := by
  constructor
  · intro h u hu
    rw [Matrix.mem_checkedBy_iff] at hu
    let x : Fin (s * P) → ZMod 2 := fun idx ↦ u (finProdFinEquiv.symm idx).2
    have hx : x ∈ ((Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) (ZMod 2)) B).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext idx
      obtain ⟨⟨k, row⟩, rfl⟩ := finProdFinEquiv.surjective idx
      rw [kronecker_one_submatrix_mulVec]
      have hslice : (fun p ↦ x (finProdFinEquiv (k, p))) = u := by
        ext p
        dsimp only [x]
        rw [Equiv.symm_apply_apply]
      rw [hslice, hu]
      rfl
    have hmb := (mem_multiBlockSubmodule_iff s hP x).mp (h hx) (0 : Fin s)
    have hslice0 : (fun p ↦ x (finProdFinEquiv (0, p))) = u := by
      ext p
      dsimp only [x]
      rw [Equiv.symm_apply_apply]
    rwa [hslice0] at hmb
  · intro h x hx
    rw [Matrix.mem_checkedBy_iff] at hx
    rw [mem_multiBlockSubmodule_iff]
    intro k
    apply h
    rw [Matrix.mem_checkedBy_iff]
    ext row
    have hrow := congrFun hx (finProdFinEquiv (k, row))
    rwa [kronecker_one_submatrix_mulVec] at hrow

/-- In the `(J, L) = (3, 12)` (`M = 6`) APM family with `\Psi_r = 0` for all `r \ne 3`, the mixed
product `H_Z \tilde{H}_X^{\mathsf T}` equals the block-diagonal matrix
`I_3 \otimes \Psi_3^{\mathsf T} = \mathrm{diag}(\Psi_3^{\mathsf T}, \Psi_3^{\mathsf T},
\Psi_3^{\mathsf T})`. -/
theorem HZ_mul_HXLat_transpose_three_six_eq_kronecker {P : ℕ} [NeZero P]
    (C : APMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) :
    (C.toCSSDecomposition 3 (by decide)).HZ *
        (C.toCSSDecomposition 3 (by decide)).HXLat.transpose =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (C.psi 3)ᵀ).submatrix (activeRowEquiv 3 P).symm (latentRowEquiv 6 3 P).symm := by
  ext row col
  obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 P).surjective row
  obtain ⟨⟨l, s⟩, rfl⟩ := (latentRowEquiv 6 3 P).surjective col
  rw [C.HZ_mul_HXLat_transpose_block 3 (by decide) i l r s]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  by_cases hil : i = l
  · subst hil
    have hres : (i.val : ZMod 6) - ((3 : ZMod 6) + (i.val : ZMod 6)) = 3 :=
      (sub_three_add_eq_three_iff i i).mpr rfl
    simp only [Nat.cast_ofNat] at hres ⊢
    rw [hres, Matrix.one_apply_eq, one_mul]
  · have hne : (i.val : ZMod 6) - ((3 : ZMod 6) + (l.val : ZMod 6)) ≠ 3 :=
      fun h ↦ hil ((sub_three_add_eq_three_iff i l).mp h)
    simp only [Nat.cast_ofNat] at hne ⊢
    rw [hpsi _ hne, Matrix.one_apply_ne hil, zero_mul, Matrix.transpose_zero, Matrix.zero_apply]

/-- In the `(J, L) = (3, 12)` (`M = 6`) APM family with `\Psi_r = 0` for all `r \ne 3`, the mixed
product `H_X \tilde{H}_Z^{\mathsf T}` equals the block-diagonal matrix
`I_3 \otimes \Psi_3 = \mathrm{diag}(\Psi_3, \Psi_3, \Psi_3)`. -/
theorem HX_mul_HZLat_transpose_three_six_eq_kronecker {P : ℕ} [NeZero P]
    (C : APMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) :
    (C.toCSSDecomposition 3 (by decide)).HX *
        (C.toCSSDecomposition 3 (by decide)).HZLat.transpose =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (C.psi 3)).submatrix (activeRowEquiv 3 P).symm (latentRowEquiv 6 3 P).symm := by
  ext row col
  obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 P).surjective row
  obtain ⟨⟨l, s⟩, rfl⟩ := (latentRowEquiv 6 3 P).surjective col
  rw [C.HX_mul_HZLat_transpose_block 3 (by decide) i l r s]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  by_cases hil : i = l
  · subst hil
    have hres : ((3 : ZMod 6) + (i.val : ZMod 6)) - (i.val : ZMod 6) = 3 :=
      (three_add_sub_eq_three_iff i i).mpr rfl
    simp only [Nat.cast_ofNat] at hres ⊢
    rw [hres, Matrix.one_apply_eq, one_mul]
  · have hne : ((3 : ZMod 6) + (l.val : ZMod 6)) - (i.val : ZMod 6) ≠ 3 :=
      fun h ↦ hil ((three_add_sub_eq_three_iff i l).mp h)
    simp only [Nat.cast_ofNat] at hne ⊢
    rw [hpsi _ hne, Matrix.one_apply_ne hil, zero_mul, Matrix.zero_apply]

/-- In the `(J, L) = (3, 12)` (`M = 6`) APM family with `\Psi_r = 0` for all `r \ne 3`, the
`X`-side mixed-product kernel condition `\mathrm{Ker}(H_Z \tilde{H}_X^{\mathsf T}) \subseteq
U_m(3 P)` reduces to `\mathrm{Ker}(\Psi_3^{\mathsf T}) \subseteq U_m(P)`. -/
theorem HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff {P m Q : ℕ} [NeZero P]
    (C : APMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) (hP : P = m * Q) :
    ((C.toCSSDecomposition 3 (by decide)).HZ *
        (C.toCSSDecomposition 3 (by decide)).HXLat.transpose).checkedBy ≤
        multiBlockSubmodule (6 - 3) hP ↔
      (C.psi 3)ᵀ.checkedBy ≤ blockConstantSubmodule hP := by
  rw [HZ_mul_HXLat_transpose_three_six_eq_kronecker C hpsi,
    activeRowEquiv_eq_finProdFinEquiv, latentRowEquiv_eq_finProdFinEquiv]
  exact kronecker_one_checkedBy_le_multiBlockSubmodule_iff (s := 3) hP (C.psi 3)ᵀ

/-- In the `(J, L) = (3, 12)` (`M = 6`) APM family with `\Psi_r = 0` for all `r \ne 3`, the
`Z`-side mixed-product kernel condition `\mathrm{Ker}(H_X \tilde{H}_Z^{\mathsf T}) \subseteq
U_m(3 P)` reduces to `\mathrm{Ker}(\Psi_3) \subseteq U_m(P)`. -/
theorem HX_mul_HZLat_transpose_three_six_checkedBy_le_iff {P m Q : ℕ} [NeZero P]
    (C : APMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) (hP : P = m * Q) :
    ((C.toCSSDecomposition 3 (by decide)).HX *
        (C.toCSSDecomposition 3 (by decide)).HZLat.transpose).checkedBy ≤
        multiBlockSubmodule (6 - 3) hP ↔
      (C.psi 3).checkedBy ≤ blockConstantSubmodule hP := by
  rw [HX_mul_HZLat_transpose_three_six_eq_kronecker C hpsi,
    activeRowEquiv_eq_finProdFinEquiv, latentRowEquiv_eq_finProdFinEquiv]
  exact kronecker_one_checkedBy_le_multiBlockSubmodule_iff (s := 3) hP (C.psi 3)

/-- In the `(J, L) = (3, 12)` (`M = 6`) APM family with `\Psi_r = 0` for all `r \ne 3`, the
`X`-side mixed-product kernel condition `\mathrm{Ker}(H_Z \tilde{H}_X^{\mathsf T}) \subseteq
U_m(3 P)` is equivalent to the single-block rank equality for `\Psi_3^{\mathsf T}`. -/
theorem HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff_rank {P m Q : ℕ} [NeZero P]
    (C : APMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) (hP : P = m * Q) :
    ((C.toCSSDecomposition 3 (by decide)).HZ *
        (C.toCSSDecomposition 3 (by decide)).HXLat.transpose).checkedBy ≤
        multiBlockSubmodule (6 - 3) hP ↔
      (Matrix.fromRows (C.psi 3)ᵀ (blockConstTestMatrix hP)).rank = (C.psi 3)ᵀ.rank := by
  rw [HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff C hpsi hP,
    kernel_rank_test hP (C.psi 3)ᵀ]

/-- In the `(J, L) = (3, 12)` (`M = 6`) APM family with `\Psi_r = 0` for all `r \ne 3`, the
`Z`-side mixed-product kernel condition `\mathrm{Ker}(H_X \tilde{H}_Z^{\mathsf T}) \subseteq
U_m(3 P)` is equivalent to the single-block rank equality for `\Psi_3`. -/
theorem HX_mul_HZLat_transpose_three_six_checkedBy_le_iff_rank {P m Q : ℕ} [NeZero P]
    (C : APMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → C.psi r = 0) (hP : P = m * Q) :
    ((C.toCSSDecomposition 3 (by decide)).HX *
        (C.toCSSDecomposition 3 (by decide)).HZLat.transpose).checkedBy ≤
        multiBlockSubmodule (6 - 3) hP ↔
      (Matrix.fromRows (C.psi 3) (blockConstTestMatrix hP)).rank = (C.psi 3).rank := by
  rw [HX_mul_HZLat_transpose_three_six_checkedBy_le_iff C hpsi hP,
    kernel_rank_test hP (C.psi 3)]

/-- Exact `(J, L) = (3, 12)` (`M = 6`) latent lower bounds from single-block rank checks on
`\Psi_3^{\mathsf T}` and `\Psi_3`: when `\Psi_r = 0` for all `r \ne 3`, verifying the single-block
rank equalities for `\Psi_3^{\mathsf T}` and `\Psi_3` together with weight thresholds `\tau_X,
\tau_Z` on `\bar{\mathcal{L}}_X, \bar{\mathcal{L}}_Z` implies `d_X^{(\mathrm{lat})} \ge m \tau_X`
and `d_Z^{(\mathrm{lat})} \ge m \tau_Z`. -/
theorem latent_lower_bounds_three_six {P : ℕ} [NeZero P]
    (A : AffineAPMFamily 6 P) (hpsi : ∀ r : ZMod 6, r ≠ 3 → A.toAPMFamily.psi r = 0)
    {m Q : ℕ} (hP : P = m * Q) {τX τZ : ℕ}
    (hrankX : (Matrix.fromRows (A.toAPMFamily.psi 3)ᵀ (blockConstTestMatrix hP)).rank =
      (A.toAPMFamily.psi 3)ᵀ.rank)
    (hrankZ : (Matrix.fromRows (A.toAPMFamily.psi 3) (blockConstTestMatrix hP)).rank =
      (A.toAPMFamily.psi 3).rank)
    (hwtX : ∀ xBar ∈ compressedLatentImageX A 3 (by decide) hP,
      xBar ≠ 0 → τX ≤ hammingWeight xBar)
    (hwtZ : ∀ zBar ∈ compressedLatentImageZ A 3 (by decide) hP,
      zBar ≠ 0 → τZ ≤ hammingWeight zBar) :
    ((m * τX : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition 3 (by decide)).distXLat ∧
      ((m * τZ : ℕ) : ℕ∞) ≤ (A.toAPMFamily.toCSSDecomposition 3 (by decide)).distZLat :=
  latent_lower_bounds A 3 (by decide) hP
    ((HZ_mul_HXLat_transpose_three_six_checkedBy_le_iff_rank A.toAPMFamily hpsi hP).mpr hrankX)
    ((HX_mul_HZLat_transpose_three_six_checkedBy_le_iff_rank A.toAPMFamily hpsi hP).mpr hrankZ)
    hwtX hwtZ

end Papers.arxiv_2604_15307

end
