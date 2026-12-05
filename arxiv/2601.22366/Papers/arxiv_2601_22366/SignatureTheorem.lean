module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Dritschel, Alejandra
   Maestripieri, James Rovnyak, "Hermitian indices and factorization of selfadjoint operators on
   a Kreĭn space", arXiv:2601.22366, https://arxiv.org/abs/2601.22366. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22366.HermitianIndices
import PaperLib.Analysis.InnerProductSpace.ParrottCompletion
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Signature Operator Congruence Theorem on Hilbert Spaces

This module formalizes Theorem 2.10 of Dritschel, Maestripieri, and Rovnyak
(`arXiv:2601.22366v1`) under standard Lean axioms: if `C` is a self-adjoint operator on a Hilbert
space `H` with trivial kernel satisfying `C = T† ∘L J_A ∘L T` for a signature operator `J_A` on a
Hilbert space `K` and a bounded operator `T : H →L[ℂ] K` with trivial kernel and dense range,
then `h_±(C) = h_±(J_A)`.

## Main declarations

- **Hermitian indices of signature operators**:
  `Papers.arxiv_2601_22366.posHermitianIndex_signatureOperator`,
  `Papers.arxiv_2601_22366.negHermitianIndex_signatureOperator`.
- **Signature operator congruence theorem (Theorem 2.10)**:
  `Papers.arxiv_2601_22366.posHermitianIndex_eq_of_eq_adjoint_comp_signature`,
  `Papers.arxiv_2601_22366.negHermitianIndex_eq_of_eq_adjoint_comp_signature`,
  `Papers.arxiv_2601_22366.posHermitianIndex_eq_of_eq_adjoint_comp_signature'`,
  `Papers.arxiv_2601_22366.negHermitianIndex_eq_of_eq_adjoint_comp_signature'`.

## Source correspondence

From `bk-2026-01-26.tex` (`arXiv:2601.22366v1`):

- Section 2 (lines 445–449): `posHermitianIndex_signatureOperator`,
  `negHermitianIndex_signatureOperator`.
- `\label{keyth}` (Theorem 2.10): `posHermitianIndex_eq_of_eq_adjoint_comp_signature`,
  `negHermitianIndex_eq_of_eq_adjoint_comp_signature`,
  `posHermitianIndex_eq_of_eq_adjoint_comp_signature'`,
  `negHermitianIndex_eq_of_eq_adjoint_comp_signature'`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2601_22366

open Cardinal Submodule ContinuousLinearMap FundamentalSymmetry
open scoped InnerProductSpace

section SignatureIndices

universe u

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a signature operator `J` on a Hilbert space `K`, `h₊(J)` equals the Hilbert dimension of
its positive eigenspace `ker (J - 1)`. -/
theorem posHermitianIndex_signatureOperator {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) :
    let _inst : CompleteSpace J.fundamentalPosEigenspace :=
        J.isClosed_fundamentalPosEigenspace.completeSpace_coe
    posHermitianIndex (KreinSpace.ofHilbertSpace K) J =
      InnerProductSpace.hilbertDim ℂ J.fundamentalPosEigenspace := by
  have heq : posHermitianIndex (KreinSpace.ofHilbertSpace K) J =
      posHermitianIndex (KreinSpace.ofFundamentalSymmetry J hJ) 1 := by
    simp only [posHermitianIndex_def, isCStrictlyPos_iff, KreinSpace.ofHilbertSpace_inner_apply,
      KreinSpace.ofFundamentalSymmetry_inner_apply, one_apply_eq_self]
    congr 1
    ext d
    have hdim : ∀ (M : Submodule ℂ K) (hM : IsClosed (M : Set K)),
        (KreinSpace.ofHilbertSpace K).subspaceDim M hM =
          (KreinSpace.ofFundamentalSymmetry J hJ).subspaceDim M hM := fun M hM ↦
      ((KreinSpace.ofHilbertSpace K).subspaceDim_eq_hilbertDim_map
        (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ) M hM).trans
        (((KreinSpace.ofFundamentalSymmetry J hJ).subspaceDim_eq_hilbertDim_map
          (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ) M hM).symm)
    exact ⟨fun ⟨M, hM, h1, h2⟩ ↦ ⟨M, hM, h1, (hdim M hM).symm.trans h2⟩,
      fun ⟨M, hM, h1, h2⟩ ↦ ⟨M, hM, h1, (hdim M hM).trans h2⟩⟩
  rw [heq, posHermitianIndex_one, KreinSpace.posIndex_ofFundamentalSymmetry]

/-- For a signature operator `J` on a Hilbert space `K`, `h₋(J)` equals the Hilbert dimension of
its negative eigenspace `ker (J + 1)`. -/
theorem negHermitianIndex_signatureOperator {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) :
    let _inst : CompleteSpace J.fundamentalNegEigenspace :=
        J.isClosed_fundamentalNegEigenspace.completeSpace_coe
    negHermitianIndex (KreinSpace.ofHilbertSpace K) J =
      InnerProductSpace.hilbertDim ℂ J.fundamentalNegEigenspace := by
  have heq : negHermitianIndex (KreinSpace.ofHilbertSpace K) J =
      negHermitianIndex (KreinSpace.ofFundamentalSymmetry J hJ) 1 := by
    simp only [negHermitianIndex_def, isCStrictlyNeg_iff, KreinSpace.ofHilbertSpace_inner_apply,
      KreinSpace.ofFundamentalSymmetry_inner_apply, one_apply_eq_self]
    congr 1
    ext d
    have hdim : ∀ (M : Submodule ℂ K) (hM : IsClosed (M : Set K)),
        (KreinSpace.ofHilbertSpace K).subspaceDim M hM =
          (KreinSpace.ofFundamentalSymmetry J hJ).subspaceDim M hM := fun M hM ↦
      ((KreinSpace.ofHilbertSpace K).subspaceDim_eq_hilbertDim_map
        (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ) M hM).trans
        (((KreinSpace.ofFundamentalSymmetry J hJ).subspaceDim_eq_hilbertDim_map
          (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ) M hM).symm)
    exact ⟨fun ⟨M, hM, h1, h2⟩ ↦ ⟨M, hM, h1, (hdim M hM).symm.trans h2⟩,
      fun ⟨M, hM, h1, h2⟩ ↦ ⟨M, hM, h1, (hdim M hM).trans h2⟩⟩
  rw [heq, negHermitianIndex_one, KreinSpace.negIndex_ofFundamentalSymmetry]

end SignatureIndices

section KeyTheorem

universe u v

section PolarHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hilbertZeroSpectralProj_eq_zero_of_ker_eq_bot
    {C : H →L[ℂ] H} [IsStarNormal C] (hC : _root_.IsSelfAdjoint C)
    (hker : LinearMap.ker C.toLinearMap = ⊥) :
    hilbertZeroSpectralProj C = 0 := by
  ext x
  have hmem : hilbertZeroSpectralProj C x ∈ hilbertZeroSpectralSubspace C := ⟨x, rfl⟩
  rw [hilbertZeroSpectralSubspace_eq_ker C hC, hker, Submodule.mem_bot] at hmem
  simpa using hmem

private lemma isFundamentalSymmetry_posSubNegProj
    {C : H →L[ℂ] H} [IsStarNormal C] (hC : _root_.IsSelfAdjoint C)
    (hker : LinearMap.ker C.toLinearMap = ⊥) :
    (hilbertPosSpectralProj C - hilbertNegSpectralProj C).IsFundamentalSymmetry := by
  let P_pos := hilbertPosSpectralProj C
  let P_neg := hilbertNegSpectralProj C
  have hP0 : hilbertZeroSpectralProj C = 0 :=
    hilbertZeroSpectralProj_eq_zero_of_ker_eq_bot hC hker
  have hsum : P_pos + P_neg = 1 := by
    have h := sum_hilbertSpectralProj_eq_one C
    rw [hP0, add_zero] at h
    exact h
  have hP_pos_sa : _root_.IsSelfAdjoint P_pos :=
    C.spectralPVM.isSelfAdjoint_proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet
  have hP_neg_sa : _root_.IsSelfAdjoint P_neg :=
    C.spectralPVM.isSelfAdjoint_proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet
  have hP_pos_idem : P_pos ∘L P_pos = P_pos := by
    ext x; exact C.spectralPVM.proj_apply_proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet x
  have hP_neg_idem : P_neg ∘L P_neg = P_neg := by
    ext x; exact C.spectralPVM.proj_apply_proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet x
  have hP_pos_neg : P_pos ∘L P_neg = 0 :=
    C.spectralPVM.proj_mul_eq_zero_of_disjoint _ _ (disjoint_posSpecSet_negSpecSet C)
  have hP_neg_pos : P_neg ∘L P_pos = 0 :=
    C.spectralPVM.proj_mul_eq_zero_of_disjoint _ _ (disjoint_posSpecSet_negSpecSet C).symm
  refine ⟨hP_pos_sa.sub hP_neg_sa, ?_⟩
  calc
    (P_pos - P_neg) ∘L (P_pos - P_neg) =
        P_pos ∘L P_pos - P_pos ∘L P_neg - P_neg ∘L P_pos + P_neg ∘L P_neg := by
      ext x; simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = P_pos + P_neg := by rw [hP_pos_idem, hP_pos_neg, hP_neg_pos, hP_neg_idem]; simp
    _ = 1 := hsum

private lemma polar_modulus_decomposition
    {C : H →L[ℂ] H} [IsStarNormal C] (hC : _root_.IsSelfAdjoint C)
    (hker : LinearMap.ker C.toLinearMap = ⊥) :
    let J_C := hilbertPosSpectralProj C - hilbertNegSpectralProj C
    let S := CFC.sqrt C.modulus
    J_C.IsFundamentalSymmetry ∧
    S.adjoint = S ∧
    S ∘L J_C ∘L S = C ∧
    (∀ f ∈ hilbertPosSpectralSubspace C, S f ∈ hilbertPosSpectralSubspace C) ∧
    (∀ f ∈ hilbertNegSpectralSubspace C, S f ∈ hilbertNegSpectralSubspace C) := by
  intro J_C S
  have hJ_C : J_C.IsFundamentalSymmetry := isFundamentalSymmetry_posSubNegProj hC hker
  let P_pos := hilbertPosSpectralProj C
  let P_neg := hilbertNegSpectralProj C
  have hP0 : hilbertZeroSpectralProj C = 0 :=
    hilbertZeroSpectralProj_eq_zero_of_ker_eq_bot hC hker
  have hsum : P_pos + P_neg = 1 := by
    have h := sum_hilbertSpectralProj_eq_one C
    rw [hP0, add_zero] at h
    exact h
  have hcomm_pos : Commute C P_pos :=
    (C.forall_commute_spectralPVM_proj_iff C).mpr (Commute.refl C)
      (posSpecSet C) (isOpen_posSpecSet C).measurableSet
  have hcomm_neg : Commute C P_neg :=
    (C.forall_commute_spectralPVM_proj_iff C).mpr (Commute.refl C)
      (negSpecSet C) (isOpen_negSpecSet C).measurableSet
  have hcomm_JC : Commute C J_C := hcomm_pos.sub_right hcomm_neg
  have hJC_C_eq_mod : J_C ∘L C = C.modulus := by
    refine (eq_modulus_iff (T := C) (S := J_C ∘L C)).mpr ⟨?_, ?_⟩
    · rw [← nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def']
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [isSelfAdjoint_iff', adjoint_comp, hJ_C.adjoint_eq, hC.adjoint_eq]
        exact hcomm_JC.eq
      · have hx : P_pos x + P_neg x = x := by
          simpa [add_apply] using DFunLike.congr_fun hsum x
        have hP_pos_idem : P_pos (P_pos x) = P_pos x :=
          C.spectralPVM.proj_apply_proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet x
        have hP_neg_idem : P_neg (P_neg x) = P_neg x :=
          C.spectralPVM.proj_apply_proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet x
        have hP_pos_neg : P_pos (P_neg x) = 0 := by
          have h : (C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet *
              C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet) x = 0 :=
            DFunLike.congr_fun (C.spectralPVM.proj_mul_eq_zero_of_disjoint
              (isOpen_posSpecSet C).measurableSet (isOpen_negSpecSet C).measurableSet
              (disjoint_posSpecSet_negSpecSet C)) x
          dsimp only [P_pos, P_neg]
          rw [hilbertPosSpectralProj_def, hilbertNegSpectralProj_def]
          exact h
        have hP_neg_pos : P_neg (P_pos x) = 0 := by
          have h : (C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet *
              C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet) x = 0 :=
            DFunLike.congr_fun (C.spectralPVM.proj_mul_eq_zero_of_disjoint
              (isOpen_negSpecSet C).measurableSet (isOpen_posSpecSet C).measurableSet
              (disjoint_posSpecSet_negSpecSet C).symm) x
          dsimp only [P_pos, P_neg]
          rw [hilbertNegSpectralProj_def, hilbertPosSpectralProj_def]
          exact h
        have hJCx : J_C x = P_pos x - P_neg x := rfl
        have hJCCx : (J_C ∘L C) x = C (P_pos x) - C (P_neg x) := by
          have h1 : (J_C ∘L C) x = C (J_C x) := DFunLike.congr_fun hcomm_JC.eq.symm x
          rw [h1, hJCx, map_sub]
        have hortho1 : ⟪C (P_pos x), P_neg x⟫_ℂ = 0 := by
          have hCP : C (P_pos x) = P_pos (C x) := DFunLike.congr_fun hcomm_pos.eq x
          rw [hCP]
          exact Submodule.isOrtho_iff_inner_eq.mp
            (orthogonal_hilbertPosSpectralSubspace_neg C) _ ⟨C x, rfl⟩ _ ⟨x, rfl⟩
        have hortho2 : ⟪C (P_neg x), P_pos x⟫_ℂ = 0 := by
          have hCP : C (P_neg x) = P_neg (C x) := DFunLike.congr_fun hcomm_neg.eq x
          rw [hCP]
          exact Submodule.isOrtho_iff_inner_eq.mp
            (orthogonal_hilbertPosSpectralSubspace_neg C).symm _ ⟨C x, rfl⟩ _ ⟨x, rfl⟩
        change 0 ≤ (⟪(J_C ∘L C) x, x⟫_ℂ).re
        have h1 : ⟪(J_C ∘L C) x, x⟫_ℂ = ⟪C (P_pos x) - C (P_neg x), P_pos x + P_neg x⟫_ℂ := by
          rw [hJCCx, hx]
        rw [h1, inner_sub_left, inner_add_right, inner_add_right, hortho1, hortho2,
          add_zero, zero_add, Complex.sub_re, sub_nonneg]
        have hpos_re : 0 ≤ (⟪C (P_pos x), P_pos x⟫_ℂ).re := by
          have h := (isCStrictlyPos_hilbertPosSpectralSubspace C).re_nonneg
            (⟨x, rfl⟩ : P_pos x ∈ hilbertPosSpectralSubspace C)
          rw [KreinSpace.ofHilbertSpace_inner_apply] at h
          exact h
        have hneg_re : (⟪C (P_neg x), P_neg x⟫_ℂ).re ≤ 0 := by
          have h := (isCStrictlyNeg_hilbertNegSpectralSubspace C).re_nonpos
            (⟨x, rfl⟩ : P_neg x ∈ hilbertNegSpectralSubspace C)
          rw [KreinSpace.ofHilbertSpace_inner_apply] at h
          exact h
        exact hneg_re.trans hpos_re
    · calc
        (J_C ∘L C) ∘L (J_C ∘L C) = J_C ∘L (C ∘L J_C) ∘L C := by
          simp only [ContinuousLinearMap.comp_assoc]
        _ = (J_C ∘L J_C) ∘L (C ∘L C) := by
          change J_C * ((C * J_C) * C) = (J_C * J_C) * (C * C)
          rw [hcomm_JC.eq, mul_assoc, mul_assoc]
        _ = C.adjoint ∘L C := by
          rw [hJ_C.comp_self, hC.adjoint_eq]; ext; simp
  have hcomm_mod_pos : Commute P_pos C.modulus := by
    refine C.commute_modulus_of_commute ?_
    rw [hC.adjoint_eq]
    exact hcomm_pos.symm.mul_right hcomm_pos.symm
  have hcomm_mod_neg : Commute P_neg C.modulus := by
    refine C.commute_modulus_of_commute ?_
    rw [hC.adjoint_eq]
    exact hcomm_neg.symm.mul_right hcomm_neg.symm
  have hcomm_S_pos : Commute P_pos S := by
    dsimp only [S]
    rw [CFC.sqrt_eq_real_sqrt C.modulus C.modulus_nonneg]
    exact (Commute.cfcₙ_real hcomm_mod_pos.symm Real.sqrt).symm
  have hcomm_S_neg : Commute P_neg S := by
    dsimp only [S]
    rw [CFC.sqrt_eq_real_sqrt C.modulus C.modulus_nonneg]
    exact (Commute.cfcₙ_real hcomm_mod_neg.symm Real.sqrt).symm
  have hcomm_S_JC : Commute J_C S := hcomm_S_pos.sub_left hcomm_S_neg
  have hS_sa : _root_.IsSelfAdjoint S :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg C.modulus)).isSelfAdjoint
  have hSS : S ∘L S = C.modulus := CFC.sqrt_mul_sqrt_self C.modulus C.modulus_nonneg
  refine ⟨hJ_C, hS_sa.adjoint_eq, ?_, ?_, ?_⟩
  · calc
      S ∘L J_C ∘L S = J_C ∘L (S ∘L S) := by
        change S * (J_C * S) = J_C * (S * S)
        rw [← mul_assoc, ← hcomm_S_JC.eq, mul_assoc]
      _ = J_C ∘L (J_C ∘L C) := by rw [hSS, hJC_C_eq_mod]
      _ = (J_C ∘L J_C) ∘L C := by simp only [ContinuousLinearMap.comp_assoc]
      _ = C := by rw [hJ_C.comp_self]; ext; simp
  · rintro _ ⟨u, rfl⟩
    exact ⟨S u, DFunLike.congr_fun hcomm_S_pos.eq u⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨S u, DFunLike.congr_fun hcomm_S_neg.eq u⟩

end PolarHelpers

section MainProof

private def sigPosProj {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) : K →L[ℂ] J.fundamentalPosEigenspace where
  toLinearMap :=
    { toFun := fun z ↦
        ⟨((2 : ℂ)⁻¹) • (z + J z), by
          rw [mem_fundamentalPosEigenspace]; simp [map_add, hJ.apply_apply, add_comm]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun c z ↦ Subtype.ext (by
        change ((2 : ℂ)⁻¹) • (c • z + J (c • z)) = c • (((2 : ℂ)⁻¹) • (z + J z))
        rw [map_smul, ← smul_add, smul_comm ((2 : ℂ)⁻¹) c]) }
  cont := Continuous.subtype_mk
    (continuous_const.smul (continuous_id.add J.continuous)) _

private def sigNegProj {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) : K →L[ℂ] J.fundamentalNegEigenspace where
  toLinearMap :=
    { toFun := fun z ↦
        ⟨((2 : ℂ)⁻¹) • (z - J z), by
          rw [mem_fundamentalNegEigenspace]; simp [hJ.apply_apply, sub_eq_add_neg, add_comm]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_sub_add_comm])
      map_smul' := fun c z ↦ Subtype.ext (by
        change ((2 : ℂ)⁻¹) • (c • z - J (c • z)) = c • (((2 : ℂ)⁻¹) • (z - J z))
        rw [map_smul, ← smul_sub, smul_comm ((2 : ℂ)⁻¹) c]) }
  cont := Continuous.subtype_mk
    (continuous_const.smul (continuous_id.sub J.continuous)) _

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma sigPosProj_add_sigNegProj {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) (z : K) :
    (sigPosProj hJ z : K) + (sigNegProj hJ z : K) = z := by
  change ((2 : ℂ)⁻¹) • (z + J z) + ((2 : ℂ)⁻¹) • (z - J z) = z
  module

private lemma sigPosProj_sub_sigNegProj {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) (z : K) :
    (sigPosProj hJ z : K) - (sigNegProj hJ z : K) = J z := by
  change ((2 : ℂ)⁻¹) • (z + J z) - ((2 : ℂ)⁻¹) • (z - J z) = J z
  module

private lemma inner_signature_eq_norm_sq_sub {J :
    K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry) (z : K) :
    ⟪J z, z⟫_ℂ = ((‖sigPosProj hJ z‖ ^ 2 - ‖sigNegProj hJ z‖ ^ 2 : ℝ) : ℂ) := by
  have hortho1 : ⟪(sigPosProj hJ z : K), (sigNegProj hJ z : K)⟫_ℂ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp
        hJ.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
      _ (sigPosProj hJ z).2 _ (sigNegProj hJ z).2
  have hortho2 : ⟪(sigNegProj hJ z : K), (sigPosProj hJ z : K)⟫_ℂ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp
        hJ.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm
      _ (sigNegProj hJ z).2 _ (sigPosProj hJ z).2
  have h1 : ⟪J z, z⟫_ℂ = ⟪(sigPosProj hJ z : K) - (sigNegProj hJ z : K),
      (sigPosProj hJ z : K) + (sigNegProj hJ z : K)⟫_ℂ := by
    rw [sigPosProj_sub_sigNegProj hJ z, sigPosProj_add_sigNegProj hJ z]
  rw [h1, inner_sub_left, inner_add_right, inner_add_right, hortho1, hortho2,
    add_zero, zero_add]
  change ⟪sigPosProj hJ z, sigPosProj hJ z⟫_ℂ - ⟪sigNegProj hJ z, sigNegProj hJ z⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma sig_inner_decomp {J : K →L[ℂ] K} (hJ : J.IsFundamentalSymmetry)
    (u₁ : J.fundamentalPosEigenspace) (v₁ : J.fundamentalNegEigenspace)
    (u₂ : J.fundamentalPosEigenspace) (v₂ : J.fundamentalNegEigenspace) :
    ⟪J ((u₁ : K) + (v₁ : K)), (u₂ : K) + (v₂ : K)⟫_ℂ = ⟪u₁, u₂⟫_ℂ - ⟪v₁, v₂⟫_ℂ := by
  have hJu : J (u₁ : K) = (u₁ : K) := mem_fundamentalPosEigenspace.mp u₁.2
  have hJv : J (v₁ : K) = -(v₁ : K) := mem_fundamentalNegEigenspace.mp v₁.2
  have hortho1 : ⟪(u₁ : K), (v₂ : K)⟫_ℂ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp
        hJ.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace _ u₁.2 _ v₂.2
  have hortho2 : ⟪(v₁ : K), (u₂ : K)⟫_ℂ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp
        hJ.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm _ v₁.2 _ u₂.2
  rw [map_add, hJu, hJv, inner_add_left, inner_neg_left, inner_add_right, inner_add_right,
    hortho1, hortho2, add_zero, zero_add]
  rfl

private theorem extendFromDenseRange
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (Φ : E₁ →L[ℂ] E₂) (hinj : Function.Injective Φ)
    (Ψ : E₁ →L[ℂ] K) (hbound : ∀ x : E₁, ‖Ψ x‖ ≤ ‖Φ x‖) :
    ∃ G : (LinearMap.range Φ.toLinearMap).topologicalClosure →L[ℂ] K,
      ‖G‖ ≤ 1 ∧ ∀ x : E₁,
        G ⟨Φ x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ = Ψ x := by
  let R : Submodule ℂ E₂ := LinearMap.range Φ.toLinearMap
  let M : Submodule ℂ E₂ := R.topologicalClosure
  let eLin : E₁ ≃ₗ[ℂ] R := LinearEquiv.ofInjective Φ.toLinearMap hinj
  let g₀Lin : R →ₗ[ℂ] K := Ψ.toLinearMap.comp eLin.symm.toLinearMap
  have hg₀_bound : ∀ u : R, ‖g₀Lin u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    rcases u.2 with ⟨x, hx⟩
    have heq : eLin x = u := Subtype.ext hx
    have hsymm : eLin.symm u = x := heq ▸ eLin.symm_apply_apply x
    rw [one_mul]
    change ‖Ψ (eLin.symm u)‖ ≤ ‖(u : E₂)‖
    rw [hsymm, ← hx]
    exact hbound x
  let g₀ : R →L[ℂ] K := g₀Lin.mkContinuous 1 hg₀_bound
  let incl : R →L[ℂ] M :=
    { toLinearMap := Submodule.inclusion (Submodule.le_topologicalClosure R)
      cont := Continuous.subtype_mk continuous_subtype_val _ }
  have hd_incl : DenseRange incl := by
    rw [denseRange_iff_closure_range]
    ext y
    simp only [Set.mem_univ, iff_true]
    have hy : (y : E₂) ∈ closure (R : Set E₂) := y.2
    rw [_root_.mem_closure_iff] at hy ⊢
    intro U hU hyU
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    rcases hy V hV hyU with ⟨w, hwV, hwR⟩
    exact ⟨⟨w, Submodule.le_topologicalClosure R hwR⟩, hwV, ⟨⟨w, hwR⟩, rfl⟩⟩
  have hu_incl : IsUniformInducing incl :=
    Isometry.isUniformInducing fun x y ↦ Subtype.edist_eq _ _
  let G : M →L[ℂ] K := g₀.extend incl
  have hG_apply : ∀ x : E₁, G ⟨Φ x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ = Ψ x := by
    intro x
    have hx : incl ⟨Φ x, ⟨x, rfl⟩⟩ = ⟨Φ x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ := rfl
    rw [← hx, ContinuousLinearMap.extend_eq g₀ hd_incl hu_incl]
    have heq : eLin x = ⟨Φ x, ⟨x, rfl⟩⟩ := rfl
    have hsymm : eLin.symm ⟨Φ x, ⟨x, rfl⟩⟩ = x := heq ▸ eLin.symm_apply_apply x
    change Ψ (eLin.symm ⟨Φ x, ⟨x, rfl⟩⟩) = Ψ x
    rw [hsymm]
  have hG_norm : ‖G‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    refine hd_incl.induction_on y
      (isClosed_le (G.continuous.norm) continuous_norm) fun u ↦ ?_
    rw [ContinuousLinearMap.extend_eq g₀ hd_incl hu_incl]
    exact (hg₀_bound u).trans (by rw [one_mul]; rfl)
  exact ⟨G, hG_norm, hG_apply⟩

/-- **Theorem 2.10**: Let `C` be a self-adjoint operator on a Hilbert space `H`
with `ker C = ⊥`, and suppose `C = T† ∘L J_A ∘L T` where `J_A` is a signature operator on a
Hilbert space `K` and `T : H →L[ℂ] K` has trivial kernel and dense range. Then `h₊(C) = h₊(J_A)`
and `h₋(C) = h₋(J_A)` (up to universe lifting). -/
theorem hermitianIndices_eq_of_eq_adjoint_comp_signature
    {C : H →L[ℂ] H} (hC : _root_.IsSelfAdjoint C) (hkerC : LinearMap.ker C.toLinearMap = ⊥)
    {J_A : K →L[ℂ] K} (hJ_A : J_A.IsFundamentalSymmetry)
    {T : H →L[ℂ] K} (hCeq : C = T.adjoint ∘L J_A ∘L T)
    (hkerT : LinearMap.ker T.toLinearMap = ⊥) (hdenseT : DenseRange T) :
    Cardinal.lift.{v} (posHermitianIndex (KreinSpace.ofHilbertSpace H) C) =
      Cardinal.lift.{u} (posHermitianIndex (KreinSpace.ofHilbertSpace K) J_A) ∧
    Cardinal.lift.{v} (negHermitianIndex (KreinSpace.ofHilbertSpace H) C) =
      Cardinal.lift.{u} (negHermitianIndex (KreinSpace.ofHilbertSpace K) J_A) := by
  have : IsStarNormal C := hC.isStarNormal
  let _instH_pos : CompleteSpace (hilbertPosSpectralSubspace C) :=
    (isClosed_hilbertPosSpectralSubspace C).completeSpace_coe
  let _instH_neg : CompleteSpace (hilbertNegSpectralSubspace C) :=
    (isClosed_hilbertNegSpectralSubspace C).completeSpace_coe
  let _instA_pos : CompleteSpace J_A.fundamentalPosEigenspace :=
      J_A.isClosed_fundamentalPosEigenspace.completeSpace_coe
  let _instA_neg : CompleteSpace J_A.fundamentalNegEigenspace :=
      J_A.isClosed_fundamentalNegEigenspace.completeSpace_coe
  rw [posHermitianIndex_ofHilbertSpace_eq C hC, negHermitianIndex_ofHilbertSpace_eq C hC,
    posHermitianIndex_signatureOperator hJ_A, negHermitianIndex_signatureOperator hJ_A]
  obtain ⟨hJ_C, hS_sa, hC_polar, hS_pos_inv, hS_neg_inv⟩ := polar_modulus_decomposition hC hkerC
  let J_C := hilbertPosSpectralProj C - hilbertNegSpectralProj C
  let S := CFC.sqrt C.modulus
  let H_pos := hilbertPosSpectralSubspace C
  let H_neg := hilbertNegSpectralSubspace C
  let A_pos := J_A.fundamentalPosEigenspace
  let A_neg := J_A.fundamentalNegEigenspace
  let Φ_pos : H_pos →L[ℂ] A_pos := (sigPosProj hJ_A) ∘L T ∘L H_pos.subtypeL
  let Ψ_pos : H_pos →L[ℂ] A_neg := (sigNegProj hJ_A) ∘L T ∘L H_pos.subtypeL
  let Θ_neg : H_neg →L[ℂ] A_pos := (sigPosProj hJ_A) ∘L T ∘L H_neg.subtypeL
  let Φ_neg : H_neg →L[ℂ] A_neg := (sigNegProj hJ_A) ∘L T ∘L H_neg.subtypeL
  have hT_inner_pos : ∀ f : H_pos, ⟪J_A (T f), T f⟫_ℂ = ((‖S f‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    have h1 : ⟪J_A (T f), T f⟫_ℂ = ⟪(T.adjoint ∘L J_A ∘L T) f, f⟫_ℂ := by
      change ⟪J_A (T f), T f⟫_ℂ = ⟪T.adjoint (J_A (T f)), f⟫_ℂ
      rw [adjoint_inner_left]
    have h2 : (T.adjoint ∘L J_A ∘L T) f = (S ∘L J_C ∘L S) f :=
      DFunLike.congr_fun (hCeq.symm.trans hC_polar.symm) (f : H)
    have hSf_mem : S f ∈ H_pos := hS_pos_inv f f.2
    rcases hSf_mem with ⟨w, hw⟩
    have hJC_Sf : J_C (S f) = S f := by
      have hfix : hilbertPosSpectralProj C (S f) = S f := by
        rw [← hw]
        exact C.spectralPVM.proj_apply_proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet w
      have horth : hilbertNegSpectralProj C (S f) = 0 := by
        rw [← hw]
        have h : (C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet *
            C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet) w = 0 :=
          DFunLike.congr_fun (C.spectralPVM.proj_mul_eq_zero_of_disjoint
            (isOpen_negSpecSet C).measurableSet (isOpen_posSpecSet C).measurableSet
            (disjoint_posSpecSet_negSpecSet C).symm) w
        rw [hilbertNegSpectralProj_def, hilbertPosSpectralProj_def]
        exact h
      simp [J_C, hfix, horth]
    rw [h1, h2]
    change ⟪S (J_C (S f)), f⟫_ℂ = _
    rw [hJC_Sf, ← adjoint_inner_right, hS_sa, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖S f‖ 2).symm
  have hT_inner_neg : ∀ f : H_neg, ⟪J_A (T f), T f⟫_ℂ = ((-‖S f‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    have h1 : ⟪J_A (T f), T f⟫_ℂ = ⟪(T.adjoint ∘L J_A ∘L T) f, f⟫_ℂ := by
      change ⟪J_A (T f), T f⟫_ℂ = ⟪T.adjoint (J_A (T f)), f⟫_ℂ
      rw [adjoint_inner_left]
    have h2 : (T.adjoint ∘L J_A ∘L T) f = (S ∘L J_C ∘L S) f :=
      DFunLike.congr_fun (hCeq.symm.trans hC_polar.symm) (f : H)
    have hSf_mem : S f ∈ H_neg := hS_neg_inv f f.2
    rcases hSf_mem with ⟨w, hw⟩
    have hJC_Sf : J_C (S f) = -S f := by
      have hfix : hilbertNegSpectralProj C (S f) = S f := by
        rw [← hw]
        exact C.spectralPVM.proj_apply_proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet w
      have horth : hilbertPosSpectralProj C (S f) = 0 := by
        rw [← hw]
        have h : (C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet *
            C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet) w = 0 :=
          DFunLike.congr_fun (C.spectralPVM.proj_mul_eq_zero_of_disjoint
            (isOpen_posSpecSet C).measurableSet (isOpen_negSpecSet C).measurableSet
            (disjoint_posSpecSet_negSpecSet C)) w
        rw [hilbertPosSpectralProj_def, hilbertNegSpectralProj_def]
        exact h
      simp [J_C, hfix, horth]
    rw [h1, h2]
    change ⟪S (J_C (S f)), f⟫_ℂ = _
    rw [hJC_Sf, map_neg, inner_neg_left, ← adjoint_inner_right, hS_sa, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hbound_pos : ∀ f : H_pos, ‖Ψ_pos f‖ ≤ ‖Φ_pos f‖ := by
    intro f
    have h1 := congrArg Complex.re
      ((inner_signature_eq_norm_sq_sub hJ_A (T f)).symm.trans (hT_inner_pos f))
    simp only [Complex.ofReal_re] at h1
    have hsq : ‖Ψ_pos f‖ ^ 2 ≤ ‖Φ_pos f‖ ^ 2 := by
      change ‖sigNegProj hJ_A (T f)‖ ^ 2 ≤ ‖sigPosProj hJ_A (T f)‖ ^ 2
      nlinarith [sq_nonneg ‖S f‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hbound_neg : ∀ f : H_neg, ‖Θ_neg f‖ ≤ ‖Φ_neg f‖ := by
    intro f
    have h1 := congrArg Complex.re
      ((inner_signature_eq_norm_sq_sub hJ_A (T f)).symm.trans (hT_inner_neg f))
    simp only [Complex.ofReal_re] at h1
    have hsq : ‖Θ_neg f‖ ^ 2 ≤ ‖Φ_neg f‖ ^ 2 := by
      change ‖sigPosProj hJ_A (T f)‖ ^ 2 ≤ ‖sigNegProj hJ_A (T f)‖ ^ 2
      nlinarith [sq_nonneg ‖S f‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinj_T : Function.Injective T :=
    LinearMap.ker_eq_bot.mp hkerT
  have hinj_Φ_pos : Function.Injective Φ_pos := by
    intro f₁ f₂ hf
    suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
    set f := f₁ - f₂
    have hΦ0 : Φ_pos f = 0 := by rw [map_sub, hf, sub_self]
    have hΨ0 : Ψ_pos f = 0 := norm_le_zero_iff.mp ((hbound_pos f).trans (by simp [hΦ0]))
    have hTf : T f = 0 := by
      rw [← sigPosProj_add_sigNegProj hJ_A (T f)]
      change (Φ_pos f : K) + (Ψ_pos f : K) = 0
      simp [hΦ0, hΨ0]
    exact Subtype.ext (hinj_T (by simpa using hTf))
  have hinj_Φ_neg : Function.Injective Φ_neg := by
    intro f₁ f₂ hf
    suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
    set f := f₁ - f₂
    have hΦ0 : Φ_neg f = 0 := by rw [map_sub, hf, sub_self]
    have hΘ0 : Θ_neg f = 0 := norm_le_zero_iff.mp ((hbound_neg f).trans (by simp [hΦ0]))
    have hTf : T f = 0 := by
      rw [← sigPosProj_add_sigNegProj hJ_A (T f)]
      change (Θ_neg f : K) + (Φ_neg f : K) = 0
      simp [hΘ0, hΦ0]
    exact Subtype.ext (hinj_T (by simpa using hTf))
  have hle_pos : Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ H_pos) ≤
      Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ A_pos) :=
    Φ_pos.hilbertDim_le_of_injective hinj_Φ_pos
  have hle_neg : Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ H_neg) ≤
      Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ A_neg) :=
    Φ_neg.hilbertDim_le_of_injective hinj_Φ_neg
  let M_pos : Submodule ℂ A_pos := (LinearMap.range Φ_pos.toLinearMap).topologicalClosure
  let M_neg : Submodule ℂ A_neg := (LinearMap.range Φ_neg.toLinearMap).topologicalClosure
  have hM_pos_closed : IsClosed (M_pos : Set A_pos) := Submodule.isClosed_topologicalClosure _
  have hM_neg_closed : IsClosed (M_neg : Set A_neg) := Submodule.isClosed_topologicalClosure _
  let _instM_pos : CompleteSpace M_pos := hM_pos_closed.completeSpace_coe
  let _instM_neg : CompleteSpace M_neg := hM_neg_closed.completeSpace_coe
  let Φ_pos' : H_pos →L[ℂ] M_pos :=
    { toLinearMap :=
        { toFun := fun f ↦ ⟨Φ_pos f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      cont := Continuous.subtype_mk Φ_pos.continuous _ }
  let Φ_neg' : H_neg →L[ℂ] M_neg :=
    { toLinearMap :=
        { toFun := fun f ↦ ⟨Φ_neg f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      cont := Continuous.subtype_mk Φ_neg.continuous _ }
  have hdense_Φ_pos' : DenseRange Φ_pos' := by
    rw [denseRange_iff_closure_range]
    ext y
    simp only [Set.mem_univ, iff_true]
    have hy : (y : A_pos) ∈ closure (LinearMap.range Φ_pos.toLinearMap : Set A_pos) := y.2
    rw [_root_.mem_closure_iff] at hy ⊢
    intro U hU hyU
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    rcases hy V hV hyU with ⟨w, hwV, f, rfl⟩
    exact ⟨⟨Φ_pos f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩, hwV, f, rfl⟩
  have hdense_Φ_neg' : DenseRange Φ_neg' := by
    rw [denseRange_iff_closure_range]
    ext y
    simp only [Set.mem_univ, iff_true]
    have hy : (y : A_neg) ∈ closure (LinearMap.range Φ_neg.toLinearMap : Set A_neg) := y.2
    rw [_root_.mem_closure_iff] at hy ⊢
    intro U hU hyU
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    rcases hy V hV hyU with ⟨w, hwV, f, rfl⟩
    exact ⟨⟨Φ_neg f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩, hwV, f, rfl⟩
  have hM_pos_le_H_pos : Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ M_pos) ≤
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ H_pos) :=
    Φ_pos'.hilbertDim_le_of_denseRange hdense_Φ_pos'
  have hM_neg_le_H_neg : Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ M_neg) ≤
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ H_neg) :=
    Φ_neg'.hilbertDim_le_of_denseRange hdense_Φ_neg'
  obtain ⟨G_pos, hG_pos_norm, hG_pos_apply⟩ :=
    extendFromDenseRange Φ_pos hinj_Φ_pos Ψ_pos hbound_pos
  obtain ⟨G_neg, hG_neg_norm, hG_neg_apply⟩ :=
    extendFromDenseRange Φ_neg hinj_Φ_neg Θ_neg hbound_neg
  have hadj_compat : ∀ (x : M_pos) (y : M_neg),
      ⟪G_pos x, (y : A_neg)⟫_ℂ = ⟪(x : A_pos), G_neg y⟫_ℂ := by
    intro x y
    refine hdense_Φ_pos'.induction_on x
      (isClosed_eq (continuous_inner.comp ((G_pos.continuous).prodMk continuous_const))
        (continuous_inner.comp (continuous_subtype_val.prodMk continuous_const))) fun f_pos ↦ ?_
    refine hdense_Φ_neg'.induction_on y
      (isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_subtype_val))
        (continuous_inner.comp (continuous_const.prodMk G_neg.continuous))) fun f_neg ↦ ?_
    change ⟪G_pos ⟨Φ_pos f_pos, Submodule.le_topologicalClosure _ ⟨f_pos, rfl⟩⟩, Φ_neg f_neg⟫_ℂ =
      ⟪Φ_pos f_pos, G_neg ⟨Φ_neg f_neg, Submodule.le_topologicalClosure _ ⟨f_neg, rfl⟩⟩⟫_ℂ
    rw [hG_pos_apply f_pos, hG_neg_apply f_neg]
    have hortho_C : ⟪J_A (T f_pos), T f_neg⟫_ℂ = 0 := by
      have h1 : ⟪J_A (T f_pos), T f_neg⟫_ℂ = ⟪(T.adjoint ∘L J_A ∘L T) f_pos, f_neg⟫_ℂ := by
        change ⟪J_A (T f_pos), T f_neg⟫_ℂ = ⟪T.adjoint (J_A (T f_pos)), f_neg⟫_ℂ
        rw [adjoint_inner_left]
      have h2 : (T.adjoint ∘L J_A ∘L T) f_pos = (S ∘L J_C ∘L S) f_pos :=
        DFunLike.congr_fun (hCeq.symm.trans hC_polar.symm) (f_pos : H)
      have hJC_Sf : J_C (S f_pos) = S f_pos := by
        rcases hS_pos_inv f_pos f_pos.2 with ⟨w, hw⟩
        have hfix : hilbertPosSpectralProj C (S f_pos) = S f_pos := by
          rw [← hw]
          exact C.spectralPVM.proj_apply_proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet w
        have horth : hilbertNegSpectralProj C (S f_pos) = 0 := by
          rw [← hw]
          have h : (C.spectralPVM.proj (negSpecSet C) (isOpen_negSpecSet C).measurableSet *
              C.spectralPVM.proj (posSpecSet C) (isOpen_posSpecSet C).measurableSet) w = 0 :=
            DFunLike.congr_fun (C.spectralPVM.proj_mul_eq_zero_of_disjoint
              (isOpen_negSpecSet C).measurableSet (isOpen_posSpecSet C).measurableSet
              (disjoint_posSpecSet_negSpecSet C).symm) w
          rw [hilbertNegSpectralProj_def, hilbertPosSpectralProj_def]
          exact h
        simp [J_C, hfix, horth]
      rw [h1, h2]
      change ⟪S (J_C (S f_pos)), f_neg⟫_ℂ = 0
      rw [hJC_Sf, ← adjoint_inner_right, hS_sa]
      exact Submodule.isOrtho_iff_inner_eq.mp (orthogonal_hilbertPosSpectralSubspace_neg C)
        _ (hS_pos_inv f_pos f_pos.2) _ (hS_neg_inv f_neg f_neg.2)
    have hTf_pos : T f_pos = (Φ_pos f_pos : K) + (Ψ_pos f_pos : K) :=
      (sigPosProj_add_sigNegProj hJ_A (T f_pos)).symm
    have hTf_neg : T f_neg = (Θ_neg f_neg : K) + (Φ_neg f_neg : K) :=
      (sigPosProj_add_sigNegProj hJ_A (T f_neg)).symm
    have hdecomp := sig_inner_decomp hJ_A (Φ_pos f_pos) (Ψ_pos f_pos) (Θ_neg f_neg) (Φ_neg f_neg)
    rw [← hTf_pos, ← hTf_neg, hortho_C] at hdecomp
    exact (sub_eq_zero.mp hdecomp.symm).symm
  obtain ⟨G, _, hG_ext, hGadj_ext⟩ :=
    exists_contraction_extension_and_adjoint M_pos M_neg G_pos G_neg
      hG_pos_norm hG_neg_norm hadj_compat
  let L_pos : M_pos →L[ℂ] A_pos := (1 - G.adjoint ∘L G) ∘L M_pos.subtypeL
  have hdense_L_pos : DenseRange L_pos := by
    rw [denseRange_iff_closure_range]
    change closure (LinearMap.range L_pos.toLinearMap : Set A_pos) = Set.univ
    rw [← Submodule.topologicalClosure_coe, ← Submodule.top_coe (R := ℂ) (M := A_pos),
      SetLike.coe_set_eq, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro h hh
    rw [Submodule.mem_orthogonal] at hh
    rw [Submodule.mem_bot]
    have horth_M_pos : ∀ x : M_pos, ⟪(1 - G.adjoint ∘L G) x, h⟫_ℂ = 0 := fun x ↦
      hh (L_pos x) (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    let w : K := (h : K) - (G h : K)
    have hTw : ∀ f : H, ⟪T f, w⟫_ℂ = 0 := by
      intro f
      have hP0 : hilbertZeroSpectralProj C = 0 :=
        hilbertZeroSpectralProj_eq_zero_of_ker_eq_bot hC hkerC
      have hf_decomp : (hilbertPosSpectralProj C f) + (hilbertNegSpectralProj C f) = f := by
        have h1 := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one C) f
        rw [hP0] at h1
        simpa [add_apply] using h1
      let f_pos : H_pos := ⟨hilbertPosSpectralProj C f, ⟨f, rfl⟩⟩
      let f_neg : H_neg := ⟨hilbertNegSpectralProj C f, ⟨f, rfl⟩⟩
      have hf_eq : f = (f_pos : H) + (f_neg : H) := hf_decomp.symm
      have hTf_pos : T f_pos = (Φ_pos f_pos : K) + (G (Φ_pos f_pos) : K) := by
        have hGΦ : G (Φ_pos f_pos) = Ψ_pos f_pos := by
          have h := hG_ext ⟨Φ_pos f_pos, Submodule.le_topologicalClosure _ ⟨f_pos, rfl⟩⟩
          exact h.trans (hG_pos_apply f_pos)
        rw [hGΦ]
        exact (sigPosProj_add_sigNegProj hJ_A (T f_pos)).symm
      have hTf_neg : T f_neg = (G.adjoint (Φ_neg f_neg) : K) + (Φ_neg f_neg : K) := by
        have hGadjΦ : G.adjoint (Φ_neg f_neg) = Θ_neg f_neg := by
          have h := hGadj_ext ⟨Φ_neg f_neg, Submodule.le_topologicalClosure _ ⟨f_neg, rfl⟩⟩
          exact h.trans (hG_neg_apply f_neg)
        rw [hGadjΦ]
        exact (sigPosProj_add_sigNegProj hJ_A (T f_neg)).symm
      have hortho_plus : ⟪T f_pos, w⟫_ℂ = 0 := by
        have ho1 : ⟪(Φ_pos f_pos : K), (G h : K)⟫_ℂ = 0 :=
          Submodule.isOrtho_iff_inner_eq.mp
              hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
            _ (Φ_pos f_pos).2 _ (G h).2
        have ho2 : ⟪(G (Φ_pos f_pos) : K), (h : K)⟫_ℂ = 0 :=
          Submodule.isOrtho_iff_inner_eq.mp
              hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm
            _ (G (Φ_pos f_pos)).2 _ h.2
        rw [hTf_pos]
        dsimp only [w]
        rw [inner_add_left, inner_sub_right, inner_sub_right, ho1, ho2, sub_zero, zero_sub,
          ← sub_eq_add_neg]
        have hsub_inner : ⟪(Φ_pos f_pos : K), (h : K)⟫_ℂ - ⟪(G (Φ_pos f_pos) : K), (G h : K)⟫_ℂ =
            ⟪(1 - G.adjoint ∘L G) (Φ_pos f_pos), h⟫_ℂ := by
          change ⟪Φ_pos f_pos, h⟫_ℂ - ⟪G (Φ_pos f_pos), G h⟫_ℂ =
            ⟪Φ_pos f_pos - G.adjoint (G (Φ_pos f_pos)), h⟫_ℂ
          rw [inner_sub_left, adjoint_inner_left]
        rw [hsub_inner]
        exact horth_M_pos ⟨Φ_pos f_pos, Submodule.le_topologicalClosure _ ⟨f_pos, rfl⟩⟩
      have hortho_minus : ⟪T f_neg, w⟫_ℂ = 0 := by
        have ho1 : ⟪(G.adjoint (Φ_neg f_neg) : K), (G h : K)⟫_ℂ = 0 :=
          Submodule.isOrtho_iff_inner_eq.mp
              hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
            _ (G.adjoint (Φ_neg f_neg)).2 _ (G h).2
        have ho2 : ⟪(Φ_neg f_neg : K), (h : K)⟫_ℂ = 0 :=
          Submodule.isOrtho_iff_inner_eq.mp
              hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm
            _ (Φ_neg f_neg).2 _ h.2
        rw [hTf_neg]
        dsimp only [w]
        rw [inner_add_left, inner_sub_right, inner_sub_right, ho1, ho2, sub_zero, zero_sub]
        change ⟪G.adjoint (Φ_neg f_neg), h⟫_ℂ - ⟪Φ_neg f_neg, G h⟫_ℂ = 0
        rw [adjoint_inner_left, sub_self]
      rw [hf_eq, map_add, inner_add_left, hortho_plus, hortho_minus, add_zero]
    have hw0 : w = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
      refine hdenseT.induction_on (p := fun x : K ↦ ⟪x, w⟫_ℂ = 0) w
        (isClosed_eq (continuous_inner.comp (continuous_id.prodMk (continuous_const (y := w))))
          (continuous_const (y := (0 : ℂ))))
        fun f ↦ hTw f
    have h_eq_Gh : (h : K) = (G h : K) := sub_eq_zero.mp hw0
    have hmem_inf : (h : K) ∈ A_pos ⊓ A_neg := ⟨h.2, h_eq_Gh ▸ (G h).2⟩
    rw [hJ_A.isCompl_fundamentalPosEigenspace_fundamentalNegEigenspace.inf_eq_bot,
      Submodule.mem_bot] at hmem_inf
    exact Subtype.ext hmem_inf
  let L_neg : M_neg →L[ℂ] A_neg := (1 - G ∘L G.adjoint) ∘L M_neg.subtypeL
  have hdense_L_neg : DenseRange L_neg := by
    rw [denseRange_iff_closure_range]
    change closure (LinearMap.range L_neg.toLinearMap : Set A_neg) = Set.univ
    rw [← Submodule.topologicalClosure_coe, ← Submodule.top_coe (R := ℂ) (M := A_neg),
      SetLike.coe_set_eq, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro k hk
    rw [Submodule.mem_orthogonal] at hk
    rw [Submodule.mem_bot]
    have horth_M_neg : ∀ y : M_neg, ⟪(1 - G ∘L G.adjoint) y, k⟫_ℂ = 0 := fun y ↦
      hk (L_neg y) (Submodule.le_topologicalClosure _ ⟨y, rfl⟩)
    let w : K := -(G.adjoint k : K) + (k : K)
    have hTw : ∀ f : H, ⟪T f, w⟫_ℂ = 0 := by
      intro f
      have hP0 : hilbertZeroSpectralProj C = 0 :=
        hilbertZeroSpectralProj_eq_zero_of_ker_eq_bot hC hkerC
      have hf_decomp : (hilbertPosSpectralProj C f) + (hilbertNegSpectralProj C f) = f := by
        have h1 := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one C) f
        rw [hP0] at h1
        simpa [add_apply] using h1
      let f_pos : H_pos := ⟨hilbertPosSpectralProj C f, ⟨f, rfl⟩⟩
      let f_neg : H_neg := ⟨hilbertNegSpectralProj C f, ⟨f, rfl⟩⟩
      have hf_eq : f = (f_pos : H) + (f_neg : H) := hf_decomp.symm
      have hTf_pos : T f_pos = (Φ_pos f_pos : K) + (G (Φ_pos f_pos) : K) := by
        have hGΦ : G (Φ_pos f_pos) = Ψ_pos f_pos := by
          have h := hG_ext ⟨Φ_pos f_pos, Submodule.le_topologicalClosure _ ⟨f_pos, rfl⟩⟩
          exact h.trans (hG_pos_apply f_pos)
        rw [hGΦ]
        exact (sigPosProj_add_sigNegProj hJ_A (T f_pos)).symm
      have hTf_neg : T f_neg = (G.adjoint (Φ_neg f_neg) : K) + (Φ_neg f_neg : K) := by
        have hGadjΦ : G.adjoint (Φ_neg f_neg) = Θ_neg f_neg := by
          have h := hGadj_ext ⟨Φ_neg f_neg, Submodule.le_topologicalClosure _ ⟨f_neg, rfl⟩⟩
          exact h.trans (hG_neg_apply f_neg)
        rw [hGadjΦ]
        exact (sigPosProj_add_sigNegProj hJ_A (T f_neg)).symm
      have hortho_plus : ⟪T f_pos, w⟫_ℂ = 0 := by
        have ho1 : ⟪(Φ_pos f_pos : K), (k : K)⟫_ℂ = 0 :=
          Submodule.isOrtho_iff_inner_eq.mp
              hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
            _ (Φ_pos f_pos).2 _ k.2
        have ho2 : ⟪(G (Φ_pos f_pos) : K), -(G.adjoint k : K)⟫_ℂ = 0 := by
          rw [inner_neg_right]
          have h := Submodule.isOrtho_iff_inner_eq.mp
            hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm
            _ (G (Φ_pos f_pos)).2 _ (G.adjoint k).2
          simp [h]
        rw [hTf_pos]
        dsimp only [w]
        rw [inner_add_left, inner_add_right, inner_add_right, ho1, ho2, add_zero, zero_add,
          inner_neg_right]
        change -⟪Φ_pos f_pos, G.adjoint k⟫_ℂ + ⟪G (Φ_pos f_pos), k⟫_ℂ = 0
        rw [adjoint_inner_right, neg_add_cancel]
      have hortho_minus : ⟪T f_neg, w⟫_ℂ = 0 := by
        have ho1 : ⟪(G.adjoint (Φ_neg f_neg) : K), (k : K)⟫_ℂ = 0 :=
          Submodule.isOrtho_iff_inner_eq.mp
              hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
            _ (G.adjoint (Φ_neg f_neg)).2 _ k.2
        have ho2 : ⟪(Φ_neg f_neg : K), -(G.adjoint k : K)⟫_ℂ = 0 := by
          rw [inner_neg_right]
          have h := Submodule.isOrtho_iff_inner_eq.mp
            hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm
            _ (Φ_neg f_neg).2 _ (G.adjoint k).2
          simp [h]
        rw [hTf_neg]
        dsimp only [w]
        rw [inner_add_left, inner_add_right, inner_add_right, ho1, ho2, add_zero, zero_add,
          inner_neg_right]
        have hsub_inner : -⟪(G.adjoint (Φ_neg f_neg) : K), (G.adjoint k : K)⟫_ℂ +
            ⟪(Φ_neg f_neg : K), (k : K)⟫_ℂ =
            ⟪(1 - G ∘L G.adjoint) (Φ_neg f_neg), k⟫_ℂ := by
          change -⟪G.adjoint (Φ_neg f_neg), G.adjoint k⟫_ℂ + ⟪Φ_neg f_neg, k⟫_ℂ =
            ⟪Φ_neg f_neg - G (G.adjoint (Φ_neg f_neg)), k⟫_ℂ
          rw [inner_sub_left, adjoint_inner_right (A := G)]
          ring
        rw [hsub_inner]
        exact horth_M_neg ⟨Φ_neg f_neg, Submodule.le_topologicalClosure _ ⟨f_neg, rfl⟩⟩
      rw [hf_eq, map_add, inner_add_left, hortho_plus, hortho_minus, add_zero]
    have hw0 : w = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
      refine hdenseT.induction_on (p := fun x : K ↦ ⟪x, w⟫_ℂ = 0) w
        (isClosed_eq (continuous_inner.comp (continuous_id.prodMk (continuous_const (y := w))))
          (continuous_const (y := (0 : ℂ))))
        fun f ↦ hTw f
    have hk_eq : (k : K) = (G.adjoint k : K) := (eq_of_neg_add_eq_zero hw0).symm
    have hmem_inf : (k : K) ∈ A_pos ⊓ A_neg := ⟨hk_eq ▸ (G.adjoint k).2, k.2⟩
    rw [hJ_A.isCompl_fundamentalPosEigenspace_fundamentalNegEigenspace.inf_eq_bot,
      Submodule.mem_bot] at hmem_inf
    exact Subtype.ext hmem_inf
  have hge_pos : Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ A_pos) ≤
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ H_pos) :=
    (Cardinal.lift_le.{u, v}.mpr (L_pos.hilbertDim_le_of_denseRange' hdense_L_pos)).trans
      hM_pos_le_H_pos
  have hge_neg : Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ A_neg) ≤
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ H_neg) :=
    (Cardinal.lift_le.{u, v}.mpr (L_neg.hilbertDim_le_of_denseRange' hdense_L_neg)).trans
      hM_neg_le_H_neg
  exact ⟨le_antisymm hle_pos hge_pos, le_antisymm hle_neg hge_neg⟩

/-- Same-universe specialization of `hermitianIndices_eq_of_eq_adjoint_comp_signature`. -/
theorem hermitianIndices_eq_of_eq_adjoint_comp_signature'
    {K' : Type u} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {C : H →L[ℂ] H} (hC : _root_.IsSelfAdjoint C) (hkerC : LinearMap.ker C.toLinearMap = ⊥)
    {J_A : K' →L[ℂ] K'} (hJ_A : J_A.IsFundamentalSymmetry)
    {T : H →L[ℂ] K'} (hCeq : C = T.adjoint ∘L J_A ∘L T)
    (hkerT : LinearMap.ker T.toLinearMap = ⊥) (hdenseT : DenseRange T) :
    posHermitianIndex (KreinSpace.ofHilbertSpace H) C =
      posHermitianIndex (KreinSpace.ofHilbertSpace K') J_A ∧
    negHermitianIndex (KreinSpace.ofHilbertSpace H) C =
      negHermitianIndex (KreinSpace.ofHilbertSpace K') J_A := by
  obtain ⟨hpos, hneg⟩ :=
    hermitianIndices_eq_of_eq_adjoint_comp_signature hC hkerC hJ_A hCeq hkerT hdenseT
  exact ⟨Cardinal.lift_inj.mp hpos, Cardinal.lift_inj.mp hneg⟩

end MainProof

end KeyTheorem

end Papers.arxiv_2601_22366
