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

public import Papers.arxiv_2601_22366.SignatureTheorem
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Bognár–Krámli Factorization and Continuously Contained Kreĭn Spaces

This module formalizes Section 3 of Dritschel, Maestripieri, and Rovnyak
(`arXiv:2601.22366v1`) under standard Lean axioms:

- **Bognár–Krámli factorization (`IsBognarKramliFactorization`)**: representation `C = A ∘L A^{[*]}`
  of a Kreĭn self-adjoint operator `C` on `(H, K_H)` via an injective bounded operator
  `A : A_space →L[ℂ] H` from an external Kreĭn space `(A_space, K_A)`.
- **Main Index Equality Theorem (`\label{mainth}`, Theorem 3.1)**: a Kreĭn self-adjoint operator `C`
  on `(H, K_H)` admits a Bognár–Krámli factorization from `(A_space, K_A)` if and only if
  `ind_±(A_space, K_A) = h_±(C)` (without any separability hypothesis).
- **Continuously contained Kreĭn spaces (`IsContinuouslyContained`, Theorem 3.2)**: if a Kreĭn
  space `(A_sub, K_A)` is a linear subspace of `(H, K_H)` with continuous inclusion `ι`, then
  `ind_±(A_sub, K_A) = h_±(ι ∘L ι^{[*]})`, and every Kreĭn self-adjoint operator on `H` arises in
  this way.
- **Concrete intended-domain witness**: explicit verification of the main theorems on the
  indefinite Kreĭn space `KreinSpace.indefiniteWitnessKreinSpace` of signature `(2, 1)`.

## Main declarations

- **Bognár–Krámli factorization (Section 3, Theorem 3.1)**:
  `Papers.arxiv_2601_22366.IsBognarKramliFactorization`,
  `Papers.arxiv_2601_22366.IsBognarKramliFactorization.isSelfAdjoint`,
  `Papers.arxiv_2601_22366.IsBognarKramliFactorization.posIndex_eq`,
  `Papers.arxiv_2601_22366.IsBognarKramliFactorization.negIndex_eq`,
  `Papers.arxiv_2601_22366.IsBognarKramliFactorization.posIndex_eq'`,
  `Papers.arxiv_2601_22366.IsBognarKramliFactorization.negIndex_eq'`,
  `Papers.arxiv_2601_22366.exists_bognarKramliFactorization_of_index_eq`,
  `Papers.arxiv_2601_22366.exists_bognarKramliFactorization_iff`,
  `Papers.arxiv_2601_22366.exists_bognarKramliFactorization_iff'`.
- **Continuously contained Kreĭn spaces (Theorem 3.2)**:
  `Papers.arxiv_2601_22366.IsContinuouslyContained`,
  `Papers.arxiv_2601_22366.IsContinuouslyContained.inclusionL`,
  `Papers.arxiv_2601_22366.posIndex_eq_of_isContinuouslyContained`,
  `Papers.arxiv_2601_22366.negIndex_eq_of_isContinuouslyContained`,
  `Papers.arxiv_2601_22366.exists_isContinuouslyContained_factorization`.
- **Concrete indefinite witness**:
  `Papers.arxiv_2601_22366.indefiniteWitness_bognarKramli_nonvacuous`.

## Source correspondence

From `bk-2026-01-26.tex` (`arXiv:2601.22366v1`):

- Section 3 (lines 591–595): `IsBognarKramliFactorization`,
  `IsBognarKramliFactorization.isSelfAdjoint`.
- `\label{mainth}` / `\label{bk-1}` (Theorem 3.1):
  `IsBognarKramliFactorization.posIndex_eq`, `IsBognarKramliFactorization.negIndex_eq`,
  `exists_bognarKramliFactorization_of_index_eq`, `exists_bognarKramliFactorization_iff`,
  `exists_bognarKramliFactorization_iff'`.
- Section 3 (lines 712–714): `IsContinuouslyContained`, `IsContinuouslyContained.inclusionL`.
- `\label{mainth2}` (Theorem 3.2): `posIndex_eq_of_isContinuouslyContained`,
  `negIndex_eq_of_isContinuouslyContained`, `exists_isContinuouslyContained_factorization`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2601_22366

open Cardinal Submodule ContinuousLinearMap FundamentalSymmetry
open scoped InnerProductSpace

/-! ### Bognár–Krámli factorization definition -/

section Definition

universe u v

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
variable {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]

/-- A **Bognár–Krámli factorization** of an operator `C : H →L[ℂ] H` on a Kreĭn space `(H, K_H)`
is a representation `C = A ∘L A^{[*]}` where `A : A_space →L[ℂ] H` acts from a Kreĭn space
`(A_space, K_A)` and has trivial kernel `ker A = ⊥`. -/
def IsBognarKramliFactorization (K_H : KreinSpace H) (K_A : KreinSpace A_space)
    (C : H →L[ℂ] H) (A : A_space →L[ℂ] H) : Prop :=
  C = A ∘L K_A.adjoint K_H A ∧ LinearMap.ker A.toLinearMap = ⊥

@[simp, grind =]
theorem isBognarKramliFactorization_iff (K_H : KreinSpace H) (K_A : KreinSpace A_space)
    (C : H →L[ℂ] H) (A : A_space →L[ℂ] H) :
    IsBognarKramliFactorization K_H K_A C A ↔
      C = A ∘L K_A.adjoint K_H A ∧ LinearMap.ker A.toLinearMap = ⊥ :=
  Iff.rfl

/-- Any operator admitting a Bognár–Krámli factorization `C = A ∘L A^{[*]}` is Kreĭn
self-adjoint. -/
theorem IsBognarKramliFactorization.isSelfAdjoint {K_H : KreinSpace H} {K_A : KreinSpace A_space}
    {C : H →L[ℂ] H} {A : A_space →L[ℂ] H} (h : IsBognarKramliFactorization K_H K_A C A) :
    K_H.IsSelfAdjoint C := by
  rw [KreinSpace.isSelfAdjoint_iff, h.1, K_H.adjoint_comp K_A K_H, K_A.adjoint_adjoint]

end Definition

/-! ### Necessity in Theorem 3.1 -/

section Necessity

universe u v

private def submoduleMapEquivL {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃L[ℂ] E₂) (M : Submodule ℂ E₁) : M ≃L[ℂ] M.map e.toLinearMap where
  toLinearEquiv := e.toLinearEquiv.submoduleMap M
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _

private lemma ofHilbertSpace_subspaceDim_eq_aux {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Submodule ℂ E) (hM : IsClosed (M : Set E)) :
    let _inst : CompleteSpace M := hM.completeSpace_coe
    (KreinSpace.ofHilbertSpace E).subspaceDim M hM = InnerProductSpace.hilbertDim ℂ M := by
  let _inst : CompleteSpace M := hM.completeSpace_coe
  let K₀ := KreinSpace.ofHilbertSpace E
  let A := K₀.associatedHilbertSpace
  let _instMap : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  rw [K₀.subspaceDim_eq_hilbertDim_map A M hM]
  exact (submoduleMapEquivL A.toCarrier M).symm.hilbertDim_eq'

private lemma hilbert_orth_complement_factorization
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    (K_A : KreinSpace A_space) {D : E →L[ℂ] E} (hD : _root_.IsSelfAdjoint D)
    {B : A_space →L[ℂ] E}
    (hfac : IsBognarKramliFactorization (KreinSpace.ofHilbertSpace E) K_A D B) :
    let E₁ : Submodule ℂ E := (LinearMap.ker D.toLinearMap)ᗮ
    let _instE₁ : CompleteSpace E₁ :=
      (LinearMap.ker D.toLinearMap).isClosed_orthogonal.completeSpace_coe
    ∃ (D₁ : E₁ →L[ℂ] E₁) (B₁ : A_space →L[ℂ] E₁),
      _root_.IsSelfAdjoint D₁ ∧
      LinearMap.ker D₁.toLinearMap = ⊥ ∧
      IsBognarKramliFactorization (KreinSpace.ofHilbertSpace E₁) K_A D₁ B₁ ∧
      posHermitianIndex (KreinSpace.ofHilbertSpace E₁) D₁ =
        posHermitianIndex (KreinSpace.ofHilbertSpace E) D ∧
      negHermitianIndex (KreinSpace.ofHilbertSpace E₁) D₁ =
        negHermitianIndex (KreinSpace.ofHilbertSpace E) D := by
  intro E₁ _instE₁
  let ι₁ : E₁ →L[ℂ] E := E₁.subtypeL
  let Badj : E →L[ℂ] A_space := K_A.adjoint (KreinSpace.ofHilbertSpace E) B
  have hinj_B : Function.Injective B := LinearMap.ker_eq_bot.mp hfac.2
  have hBadj_ker : ∀ z ∈ LinearMap.ker D.toLinearMap, Badj z = 0 := by
    intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
    apply hinj_B
    have h1 : B (Badj z) = (B ∘L Badj) z := rfl
    rw [h1, ← hfac.1, hz, map_zero]
  have hran_B : ∀ a : A_space, B a ∈ E₁ := by
    intro a
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hinner : ⟪z, B a⟫_ℂ = K_A.inner (Badj z) a := by
      have h := K_A.inner_apply_left (KreinSpace.ofHilbertSpace E) B a z
      rw [KreinSpace.ofHilbertSpace_inner_apply] at h
      rw [← inner_conj_symm, h, K_A.conj_symm]
    rw [hinner, hBadj_ker z hz, map_zero, LinearMap.zero_apply]
  let B₁ : A_space →L[ℂ] E₁ := ι₁.adjoint ∘L B
  let D₁ : E₁ →L[ℂ] E₁ := ι₁.adjoint ∘L D ∘L ι₁
  have hι₁_B₁ : ι₁ ∘L B₁ = B := by
    ext a
    change ((E₁.subtypeL.adjoint (B a) : E₁) : E) = B a
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (hran_B a)]
  have hD₁_sa : _root_.IsSelfAdjoint D₁ := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hD.adjoint_eq, comp_assoc]
  have hD_E₁ : ∀ x : E₁, D (x : E) ∈ E₁ := by
    intro x
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
    rw [← adjoint_inner_left, hD.adjoint_eq, hz, inner_zero_left]
  have hι₁_D₁ : ∀ x : E₁, (D₁ x : E) = D (x : E) := by
    intro x
    change ((E₁.subtypeL.adjoint (D (x : E)) : E₁) : E) = D (x : E)
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (hD_E₁ x)]
  have hker_D₁ : LinearMap.ker D₁.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    rw [Submodule.mem_bot]
    have hDx0 : D (x : E) = 0 := by rw [← hι₁_D₁ x, hx, ZeroMemClass.coe_zero]
    have hx_mem : (x : E) ∈ LinearMap.ker D.toLinearMap ⊓ E₁ := ⟨hDx0, x.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx_mem
    exact Subtype.ext hx_mem
  have hfac₁ : IsBognarKramliFactorization (KreinSpace.ofHilbertSpace E₁) K_A D₁ B₁ := by
    refine ⟨?_, ?_⟩
    · have hB₁_adj : K_A.adjoint (KreinSpace.ofHilbertSpace E₁) B₁ = Badj ∘L ι₁ := by
        refine K_A.eq_adjoint_of_inner_eq (KreinSpace.ofHilbertSpace E₁) B₁ _ fun a x ↦ ?_
        rw [KreinSpace.ofHilbertSpace_inner_apply]
        change ⟪E₁.subtypeL.adjoint (B a), x⟫_ℂ = K_A.inner a (Badj (x : E))
        rw [adjoint_inner_left]
        have h := K_A.inner_apply_left (KreinSpace.ofHilbertSpace E) B a (x : E)
        rw [KreinSpace.ofHilbertSpace_inner_apply] at h
        exact h
      rw [hB₁_adj]
      calc
        D₁ = ι₁.adjoint ∘L (B ∘L Badj) ∘L ι₁ := by rw [← hfac.1]
        _ = (ι₁.adjoint ∘L B) ∘L (Badj ∘L ι₁) := by simp only [ContinuousLinearMap.comp_assoc]
    · rw [eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at ha
      rw [Submodule.mem_bot]
      apply hinj_B
      have h1 : B a = (ι₁ ∘L B₁) a := DFunLike.congr_fun hι₁_B₁.symm a
      rw [h1, comp_apply, ha, map_zero, map_zero]
  have hE₁_closed : IsClosed (E₁ : Set E) := (LinearMap.ker D.toLinearMap).isClosed_orthogonal
  have hproj_inner : ∀ f : E, ⟪D₁ (ι₁.adjoint f), ι₁.adjoint f⟫_ℂ = ⟪D f, f⟫_ℂ := by
    intro f
    have horth : f - (ι₁.adjoint f : E) ∈ LinearMap.ker D.toLinearMap := by
      have hmem : f - E₁.starProjection f ∈ E₁ᗮ := Submodule.sub_starProjection_mem_orthogonal f
      have hker_closed : IsClosed ((LinearMap.ker D.toLinearMap : Submodule ℂ E) : Set E) :=
        D.isClosed_ker
      rw [Submodule.orthogonal_orthogonal_eq_closure,
        hker_closed.submodule_topologicalClosure_eq] at hmem
      simpa [ι₁, Submodule.adjoint_subtypeL,
        Submodule.coe_orthogonalProjectionOnto_apply] using hmem
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at horth
    have hD_proj : D (ι₁.adjoint f : E) = D f := horth.symm
    have h1 : ⟪D₁ (ι₁.adjoint f), ι₁.adjoint f⟫_ℂ =
        ⟪(D₁ (ι₁.adjoint f) : E), (ι₁.adjoint f : E)⟫_ℂ := rfl
    have horth2 : ⟪D f, f - (ι₁.adjoint f : E)⟫_ℂ = 0 := by
      rw [← adjoint_inner_right, hD.adjoint_eq, map_sub, ← horth, sub_self, inner_zero_right]
    have heq2 : ⟪D f, (ι₁.adjoint f : E)⟫_ℂ = ⟪D f, f⟫_ℂ := by
      have hsub : ⟪D f, f⟫_ℂ - ⟪D f, (ι₁.adjoint f : E)⟫_ℂ = 0 := by
        rw [← inner_sub_right, horth2]
      exact (sub_eq_zero.mp hsub).symm
    rw [h1, hι₁_D₁, hD_proj, heq2]
  have hdim_lift : ∀ (M : Submodule ℂ E₁) (hM : IsClosed (M : Set E₁)),
      let _instM : CompleteSpace M := hM.completeSpace_coe
      let _instMap : CompleteSpace (M.map ι₁.toLinearMap) :=
        (hE₁_closed.isClosedMap_subtype_val _ hM).completeSpace_coe
      InnerProductSpace.hilbertDim ℂ M =
        InnerProductSpace.hilbertDim ℂ (M.map ι₁.toLinearMap) := by
    intro M hM _instM _instMap
    let eM : M ≃ₗᵢ[ℂ] M.map ι₁.toLinearMap :=
      { toLinearEquiv :=
          (LinearEquiv.ofInjective (ι₁.toLinearMap.domRestrict M)
            (fun x y hxy ↦ Subtype.ext (Subtype.ext hxy))).trans
            (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict M ι₁.toLinearMap))
        norm_map' := fun _ ↦ rfl }
    exact eM.hilbertDim_eq'
  have hdim_proj : ∀ (N : Submodule ℂ E) (hN : IsClosed (N : Set E))
      (hinj : ∀ f ∈ N, ι₁.adjoint f = 0 → f = 0),
      let _instN : CompleteSpace N := hN.completeSpace_coe
      InnerProductSpace.hilbertDim ℂ N ≤ InnerProductSpace.hilbertDim ℂ E₁ := by
    intro N hN hinj _instN
    let Φ : N →L[ℂ] E₁ := ι₁.adjoint ∘L N.subtypeL
    refine Φ.hilbertDim_le_of_injective' fun f₁ f₂ hf ↦ ?_
    suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
    set f := f₁ - f₂
    have hΦ0 : ι₁.adjoint f.1 = 0 := by
      have h := congrArg Subtype.val (by rw [map_sub, hf, sub_self] : Φ f = 0)
      simpa [Φ] using h
    exact Subtype.ext (hinj f.1 f.2 hΦ0)
  have hpos_eq : posHermitianIndex (KreinSpace.ofHilbertSpace E₁) D₁ =
      posHermitianIndex (KreinSpace.ofHilbertSpace E) D := by
    refine le_antisymm ?_ ?_
    · refine posHermitianIndex_le_of_forall fun M hM hMpos ↦ ?_
      have hM'closed : IsClosed ((M.map ι₁.toLinearMap : Submodule ℂ E) : Set E) :=
        hE₁_closed.isClosedMap_subtype_val _ hM
      have hM'pos : IsCStrictlyPos (KreinSpace.ofHilbertSpace E) D (M.map ι₁.toLinearMap) := by
        intro f hf hfne
        rcases Submodule.mem_map.mp hf with ⟨u, hu, rfl⟩
        have hune : u ≠ 0 := fun h0 ↦ hfne (by simp [h0])
        have hinner : ⟪D (ι₁ u), ι₁ u⟫_ℂ = ⟪D₁ u, u⟫_ℂ := by
          change ⟪D (u : E), (u : E)⟫_ℂ = ⟪(D₁ u : E), (u : E)⟫_ℂ
          rw [hι₁_D₁]
        rw [KreinSpace.ofHilbertSpace_inner_apply]
        change 0 < (⟪D (ι₁ u), ι₁ u⟫_ℂ).re
        rw [hinner]
        exact hMpos u hu hune
      rw [ofHilbertSpace_subspaceDim_eq_aux M hM, hdim_lift M hM,
        ← ofHilbertSpace_subspaceDim_eq_aux _ hM'closed]
      exact subspaceDim_le_posHermitianIndex hM'closed hM'pos
    · refine posHermitianIndex_le_of_forall fun N hN hNpos ↦ ?_
      rw [ofHilbertSpace_subspaceDim_eq_aux N hN]
      have : IsStarNormal D₁ := hD₁_sa.isStarNormal
      let _instPos₁ : CompleteSpace (hilbertPosSpectralSubspace D₁) :=
        (isClosed_hilbertPosSpectralSubspace D₁).completeSpace_coe
      rw [posHermitianIndex_ofHilbertSpace_eq D₁ hD₁_sa]
      let Φ : N →L[ℂ] hilbertPosSpectralSubspace D₁ :=
        { toLinearMap :=
            { toFun := fun f ↦ ⟨hilbertPosSpectralProj D₁ (ι₁.adjoint f.1), ⟨ι₁.adjoint f.1, rfl⟩⟩
              map_add' := fun _ _ ↦ by ext; simp
              map_smul' := fun _ _ ↦ by ext; simp }
          cont := Continuous.subtype_mk
            ((hilbertPosSpectralProj D₁).continuous.comp
              (ι₁.adjoint.continuous.comp continuous_subtype_val)) _ }
      refine Φ.hilbertDim_le_of_injective' fun f₁ f₂ hf ↦ ?_
      suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
      set f := f₁ - f₂
      have hΦ0 : hilbertPosSpectralProj D₁ (ι₁.adjoint f.1) = 0 :=
        congrArg Subtype.val (by rw [map_sub, hf, sub_self] : Φ f = 0)
      have hsum : hilbertPosSpectralProj D₁ (ι₁.adjoint f.1) +
          hilbertNegSpectralProj D₁ (ι₁.adjoint f.1) +
          hilbertZeroSpectralProj D₁ (ι₁.adjoint f.1) = ι₁.adjoint f.1 := by
        have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one D₁) (ι₁.adjoint f.1)
        simpa [add_apply] using h
      have hmem : ι₁.adjoint f.1 ∈
          hilbertNegSpectralSubspace D₁ ⊔ hilbertZeroSpectralSubspace D₁ := by
        rw [← hsum, hΦ0, zero_add]
        exact Submodule.add_mem_sup ⟨ι₁.adjoint f.1, rfl⟩ ⟨ι₁.adjoint f.1, rfl⟩
      have hre : (⟪D f.1, f.1⟫_ℂ).re ≤ 0 := by
        rw [← hproj_inner f.1]
        exact re_inner_nonpos_of_mem_neg_sup_zero D₁ hD₁_sa hmem
      exact Subtype.ext (hNpos.eq_zero_of_re_nonpos f.2 hre)
  have hneg_eq : negHermitianIndex (KreinSpace.ofHilbertSpace E₁) D₁ =
      negHermitianIndex (KreinSpace.ofHilbertSpace E) D := by
    refine le_antisymm ?_ ?_
    · refine negHermitianIndex_le_of_forall fun M hM hMneg ↦ ?_
      have hM'closed : IsClosed ((M.map ι₁.toLinearMap : Submodule ℂ E) : Set E) :=
        hE₁_closed.isClosedMap_subtype_val _ hM
      have hM'neg : IsCStrictlyNeg (KreinSpace.ofHilbertSpace E) D (M.map ι₁.toLinearMap) := by
        intro f hf hfne
        rcases Submodule.mem_map.mp hf with ⟨u, hu, rfl⟩
        have hune : u ≠ 0 := fun h0 ↦ hfne (by simp [h0])
        have hinner : ⟪D (ι₁ u), ι₁ u⟫_ℂ = ⟪D₁ u, u⟫_ℂ := by
          change ⟪D (u : E), (u : E)⟫_ℂ = ⟪(D₁ u : E), (u : E)⟫_ℂ
          rw [hι₁_D₁]
        rw [KreinSpace.ofHilbertSpace_inner_apply]
        change (⟪D (ι₁ u), ι₁ u⟫_ℂ).re < 0
        rw [hinner]
        exact hMneg u hu hune
      rw [ofHilbertSpace_subspaceDim_eq_aux M hM, hdim_lift M hM,
        ← ofHilbertSpace_subspaceDim_eq_aux _ hM'closed]
      exact subspaceDim_le_negHermitianIndex hM'closed hM'neg
    · refine negHermitianIndex_le_of_forall fun N hN hNneg ↦ ?_
      rw [ofHilbertSpace_subspaceDim_eq_aux N hN]
      have : IsStarNormal D₁ := hD₁_sa.isStarNormal
      let _instNeg₁ : CompleteSpace (hilbertNegSpectralSubspace D₁) :=
        (isClosed_hilbertNegSpectralSubspace D₁).completeSpace_coe
      rw [negHermitianIndex_ofHilbertSpace_eq D₁ hD₁_sa]
      let Φ : N →L[ℂ] hilbertNegSpectralSubspace D₁ :=
        { toLinearMap :=
            { toFun := fun f ↦ ⟨hilbertNegSpectralProj D₁ (ι₁.adjoint f.1), ⟨ι₁.adjoint f.1, rfl⟩⟩
              map_add' := fun _ _ ↦ by ext; simp
              map_smul' := fun _ _ ↦ by ext; simp }
          cont := Continuous.subtype_mk
            ((hilbertNegSpectralProj D₁).continuous.comp
              (ι₁.adjoint.continuous.comp continuous_subtype_val)) _ }
      refine Φ.hilbertDim_le_of_injective' fun f₁ f₂ hf ↦ ?_
      suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
      set f := f₁ - f₂
      have hΦ0 : hilbertNegSpectralProj D₁ (ι₁.adjoint f.1) = 0 :=
        congrArg Subtype.val (by rw [map_sub, hf, sub_self] : Φ f = 0)
      have hsum : hilbertPosSpectralProj D₁ (ι₁.adjoint f.1) +
          hilbertNegSpectralProj D₁ (ι₁.adjoint f.1) +
          hilbertZeroSpectralProj D₁ (ι₁.adjoint f.1) = ι₁.adjoint f.1 := by
        have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one D₁) (ι₁.adjoint f.1)
        simpa [add_apply] using h
      have hmem : ι₁.adjoint f.1 ∈
          hilbertPosSpectralSubspace D₁ ⊔ hilbertZeroSpectralSubspace D₁ := by
        rw [← hsum, hΦ0, add_zero]
        exact Submodule.add_mem_sup ⟨ι₁.adjoint f.1, rfl⟩ ⟨ι₁.adjoint f.1, rfl⟩
      have hre : 0 ≤ (⟪D f.1, f.1⟫_ℂ).re := by
        rw [← hproj_inner f.1]
        exact re_inner_nonneg_of_mem_pos_sup_zero D₁ hD₁_sa hmem
      exact Subtype.ext (hNneg.eq_zero_of_re_nonneg f.2 hre)
  exact ⟨D₁, B₁, hD₁_sa, hker_D₁, hfac₁, hpos_eq, hneg_eq⟩

private lemma hilbert_ker_bot_factorization_index_eq
    {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    (K_A : KreinSpace A_space) {D₁ : E₁ →L[ℂ] E₁} (hD₁ : _root_.IsSelfAdjoint D₁)
    (hkerD₁ : LinearMap.ker D₁.toLinearMap = ⊥) {B₁ : A_space →L[ℂ] E₁}
    (hfac : IsBognarKramliFactorization (KreinSpace.ofHilbertSpace E₁) K_A D₁ B₁) :
    Cardinal.lift.{u} K_A.posIndex =
      Cardinal.lift.{v} (posHermitianIndex (KreinSpace.ofHilbertSpace E₁) D₁) ∧
    Cardinal.lift.{u} K_A.negIndex =
      Cardinal.lift.{v} (negHermitianIndex (KreinSpace.ofHilbertSpace E₁) D₁) := by
  let A_hilb := K_A.associatedHilbertSpace
  let J_A := A_hilb.symmetry
  let hJ_A := A_hilb.isSignature
  let Btilde : A_hilb.Carrier →L[ℂ] E₁ :=
    B₁ ∘L (A_hilb.toCarrier.symm : A_hilb.Carrier →L[ℂ] A_space)
  let T : E₁ →L[ℂ] A_hilb.Carrier := Btilde.adjoint
  have hB₁_adj : K_A.adjoint (KreinSpace.ofHilbertSpace E₁) B₁ =
      (A_hilb.toCarrier.symm : A_hilb.Carrier →L[ℂ] A_space) ∘L J_A ∘L T := by
    refine K_A.eq_adjoint_of_inner_eq (KreinSpace.ofHilbertSpace E₁) B₁ _ fun a y ↦ ?_
    rw [KreinSpace.ofHilbertSpace_inner_apply, K_A.inner_eq_associatedHilbertSpace]
    change ⟪B₁ a, y⟫_ℂ =
      ⟪J_A (A_hilb.toCarrier a),
        A_hilb.toCarrier (A_hilb.toCarrier.symm (J_A (T y)))⟫_ℂ
    rw [A_hilb.toCarrier.apply_symm_apply, hJ_A.inner_map_map]
    change ⟪B₁ a, y⟫_ℂ = ⟪A_hilb.toCarrier a, Btilde.adjoint y⟫_ℂ
    rw [adjoint_inner_right]
    simp [Btilde]
  have hD₁_eq : D₁ = T.adjoint ∘L J_A ∘L T := by
    have hTadj : T.adjoint = Btilde := adjoint_adjoint Btilde
    rw [hTadj, hfac.1, hB₁_adj]
    simp only [Btilde, ContinuousLinearMap.comp_assoc]
  have hinj_B₁ : Function.Injective B₁ := LinearMap.ker_eq_bot.mp hfac.2
  have hdenseT : DenseRange T := by
    rw [denseRange_iff_closure_range]
    change closure (Set.range (T.toLinearMap : E₁ →ₗ[ℂ] A_hilb.Carrier)) = Set.univ
    rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe,
      ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.coe_eq_univ, eq_top_iff]
    intro z _
    rw [Submodule.mem_orthogonal]
    intro w hw
    suffices hw0 : w = 0 by simp [hw0]
    have horth : ∀ y : E₁, ⟪y, Btilde w⟫_ℂ = 0 := fun y ↦ by
      have h1 : ⟪T y, w⟫_ℂ = 0 := hw (T y) ⟨y, rfl⟩
      simpa [T, adjoint_inner_left] using h1
    have hBw0 : Btilde w = 0 := inner_self_eq_zero.mp (horth (Btilde w))
    have hsymm0 : A_hilb.toCarrier.symm w = 0 := hinj_B₁ (by simpa [Btilde] using hBw0)
    exact A_hilb.toCarrier.symm.map_eq_zero_iff.mp hsymm0
  have hkerT : LinearMap.ker T.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    rw [Submodule.mem_bot]
    apply LinearMap.ker_eq_bot.mp hkerD₁
    rw [hD₁_eq]
    simp [hy]
  obtain ⟨hpos, hneg⟩ :=
    hermitianIndices_eq_of_eq_adjoint_comp_signature hD₁ hkerD₁ hJ_A hD₁_eq hkerT hdenseT
  have hJA_pos :
      posHermitianIndex (KreinSpace.ofHilbertSpace A_hilb.Carrier) J_A = K_A.posIndex := by
    rw [posHermitianIndex_signatureOperator hJ_A,
      K_A.posIndex_eq_hilbertDim_fundamentalPosEigenspace A_hilb
        K_A.inner_eq_associatedHilbertSpace]
  have hJA_neg :
      negHermitianIndex (KreinSpace.ofHilbertSpace A_hilb.Carrier) J_A = K_A.negIndex := by
    rw [negHermitianIndex_signatureOperator hJ_A,
      K_A.negIndex_eq_hilbertDim_fundamentalNegEigenspace A_hilb
        K_A.inner_eq_associatedHilbertSpace]
  rw [hJA_pos] at hpos
  rw [hJA_neg] at hneg
  exact ⟨hpos.symm, hneg.symm⟩

/-- **Necessity in Theorem 3.1**: if `C` admits a Bognár–Krámli factorization
`C = A ∘L A^{[*]}` from a Kreĭn space `(A_space, K_A)`, then
`K_A.posIndex = posHermitianIndex K_H C` (up to universe lifting). -/
theorem IsBognarKramliFactorization.posIndex_eq
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    {K_H : KreinSpace H} {K_A : KreinSpace A_space}
    {C : H →L[ℂ] H} {A : A_space →L[ℂ] H}
    (hfac : IsBognarKramliFactorization K_H K_A C A) :
    Cardinal.lift.{u} K_A.posIndex = Cardinal.lift.{v} (posHermitianIndex K_H C) := by
  obtain ⟨E, _, _, _, D, hD, ⟨X, hCX⟩, hposC, _⟩ :=
    exists_hilbert_congruent_same_indices K_H hfac.isSelfAdjoint
  let K_E := KreinSpace.ofHilbertSpace E
  let Xadj_symm : H →L[ℂ] E := K_E.adjoint K_H (X.symm : E →L[ℂ] H)
  have hD_eq : D = Xadj_symm ∘L C ∘L (X.symm : E →L[ℂ] H) := by
    calc
      D = 1 ∘L D ∘L 1 := by ext; simp
      _ = (Xadj_symm ∘L K_H.adjoint K_E (X : H →L[ℂ] E)) ∘L D ∘L
            ((X : H →L[ℂ] E) ∘L (X.symm : E →L[ℂ] H)) := by
          rw [K_H.adjoint_symm_comp_adjoint K_E X]; ext; simp
      _ = Xadj_symm ∘L (K_H.adjoint K_E (X : H →L[ℂ] E) ∘L D ∘L (X : H →L[ℂ] E)) ∘L
            (X.symm : E →L[ℂ] H) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = Xadj_symm ∘L C ∘L (X.symm : E →L[ℂ] H) := by rw [← hCX]
  let B : A_space →L[ℂ] E := Xadj_symm ∘L A
  have hB_adj : K_A.adjoint K_E B = K_A.adjoint K_H A ∘L (X.symm : E →L[ℂ] H) := by
    dsimp only [B, Xadj_symm]
    rw [K_A.adjoint_comp K_H K_E, K_E.adjoint_adjoint]
  have hfacB : IsBognarKramliFactorization K_E K_A D B := by
    refine ⟨?_, ?_⟩
    · rw [hB_adj]
      calc
        D = Xadj_symm ∘L (A ∘L K_A.adjoint K_H A) ∘L (X.symm : E →L[ℂ] H) := by
          rw [← hfac.1, hD_eq]
        _ = (Xadj_symm ∘L A) ∘L (K_A.adjoint K_H A ∘L (X.symm : E →L[ℂ] H)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    · rw [eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at ha
      rw [Submodule.mem_bot]
      have hinj_adj : Function.Injective Xadj_symm := (K_E.adjointEquiv K_H X.symm).injective
      apply LinearMap.ker_eq_bot.mp hfac.2
      exact hinj_adj (by simpa [B] using ha)
  obtain ⟨D₁, B₁, hD₁, hkerD₁, hfac₁, hposD₁, _⟩ :=
    hilbert_orth_complement_factorization K_A hD hfacB
  obtain ⟨hpos_final, _⟩ := hilbert_ker_bot_factorization_index_eq K_A hD₁ hkerD₁ hfac₁
  rw [hposC, ← hposD₁]
  exact hpos_final

/-- **Necessity in Theorem 3.1**: if `C` admits a Bognár–Krámli factorization
`C = A ∘L A^{[*]}` from a Kreĭn space `(A_space, K_A)`, then
`K_A.negIndex = negHermitianIndex K_H C` (up to universe lifting). -/
theorem IsBognarKramliFactorization.negIndex_eq
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    {K_H : KreinSpace H} {K_A : KreinSpace A_space}
    {C : H →L[ℂ] H} {A : A_space →L[ℂ] H}
    (hfac : IsBognarKramliFactorization K_H K_A C A) :
    Cardinal.lift.{u} K_A.negIndex = Cardinal.lift.{v} (negHermitianIndex K_H C) := by
  obtain ⟨E, _, _, _, D, hD, ⟨X, hCX⟩, _, hnegC⟩ :=
    exists_hilbert_congruent_same_indices K_H hfac.isSelfAdjoint
  let K_E := KreinSpace.ofHilbertSpace E
  let Xadj_symm : H →L[ℂ] E := K_E.adjoint K_H (X.symm : E →L[ℂ] H)
  have hD_eq : D = Xadj_symm ∘L C ∘L (X.symm : E →L[ℂ] H) := by
    calc
      D = 1 ∘L D ∘L 1 := by ext; simp
      _ = (Xadj_symm ∘L K_H.adjoint K_E (X : H →L[ℂ] E)) ∘L D ∘L
            ((X : H →L[ℂ] E) ∘L (X.symm : E →L[ℂ] H)) := by
          rw [K_H.adjoint_symm_comp_adjoint K_E X]; ext; simp
      _ = Xadj_symm ∘L (K_H.adjoint K_E (X : H →L[ℂ] E) ∘L D ∘L (X : H →L[ℂ] E)) ∘L
            (X.symm : E →L[ℂ] H) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = Xadj_symm ∘L C ∘L (X.symm : E →L[ℂ] H) := by rw [← hCX]
  let B : A_space →L[ℂ] E := Xadj_symm ∘L A
  have hB_adj : K_A.adjoint K_E B = K_A.adjoint K_H A ∘L (X.symm : E →L[ℂ] H) := by
    dsimp only [B, Xadj_symm]
    rw [K_A.adjoint_comp K_H K_E, K_E.adjoint_adjoint]
  have hfacB : IsBognarKramliFactorization K_E K_A D B := by
    refine ⟨?_, ?_⟩
    · rw [hB_adj]
      calc
        D = Xadj_symm ∘L (A ∘L K_A.adjoint K_H A) ∘L (X.symm : E →L[ℂ] H) := by
          rw [← hfac.1, hD_eq]
        _ = (Xadj_symm ∘L A) ∘L (K_A.adjoint K_H A ∘L (X.symm : E →L[ℂ] H)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    · rw [eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at ha
      rw [Submodule.mem_bot]
      have hinj_adj : Function.Injective Xadj_symm := (K_E.adjointEquiv K_H X.symm).injective
      apply LinearMap.ker_eq_bot.mp hfac.2
      exact hinj_adj (by simpa [B] using ha)
  obtain ⟨D₁, B₁, hD₁, hkerD₁, hfac₁, _, hnegD₁⟩ :=
    hilbert_orth_complement_factorization K_A hD hfacB
  obtain ⟨_, hneg_final⟩ := hilbert_ker_bot_factorization_index_eq K_A hD₁ hkerD₁ hfac₁
  rw [hnegC, ← hnegD₁]
  exact hneg_final

/-- Same-universe specialization of `IsBognarKramliFactorization.posIndex_eq`. -/
theorem IsBognarKramliFactorization.posIndex_eq'
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type u} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    {K_H : KreinSpace H} {K_A : KreinSpace A_space}
    {C : H →L[ℂ] H} {A : A_space →L[ℂ] H}
    (hfac : IsBognarKramliFactorization K_H K_A C A) :
    K_A.posIndex = posHermitianIndex K_H C :=
  Cardinal.lift_inj.mp hfac.posIndex_eq

/-- Same-universe specialization of `IsBognarKramliFactorization.negIndex_eq`. -/
theorem IsBognarKramliFactorization.negIndex_eq'
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type u} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    {K_H : KreinSpace H} {K_A : KreinSpace A_space}
    {C : H →L[ℂ] H} {A : A_space →L[ℂ] H}
    (hfac : IsBognarKramliFactorization K_H K_A C A) :
    K_A.negIndex = negHermitianIndex K_H C :=
  Cardinal.lift_inj.mp hfac.negIndex_eq

end Necessity

/-! ### Sufficiency and full equivalence in Theorem 3.1 -/

section Sufficiency

universe u v

private lemma partial_signature_modulus_identity
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : E →L[ℂ] E} (hD : _root_.IsSelfAdjoint D) [IsStarNormal D] :
    let J_D := hilbertPosSpectralProj D - hilbertNegSpectralProj D
    let S := CFC.sqrt D.modulus
    S ∘L J_D ∘L S = D ∧ LinearMap.ker S.toLinearMap = LinearMap.ker D.toLinearMap := by
  intro J_D S
  let P_pos := hilbertPosSpectralProj D
  let P_neg := hilbertNegSpectralProj D
  let P_zero := hilbertZeroSpectralProj D
  have hcomm_pos : Commute D P_pos :=
    (D.forall_commute_spectralPVM_proj_iff D).mpr (Commute.refl D)
      (posSpecSet D) (isOpen_posSpecSet D).measurableSet
  have hcomm_neg : Commute D P_neg :=
    (D.forall_commute_spectralPVM_proj_iff D).mpr (Commute.refl D)
      (negSpecSet D) (isOpen_negSpecSet D).measurableSet
  have hcomm_JD : Commute D J_D := hcomm_pos.sub_right hcomm_neg
  have hP_pos_sa : _root_.IsSelfAdjoint P_pos :=
    D.spectralPVM.isSelfAdjoint_proj (posSpecSet D) (isOpen_posSpecSet D).measurableSet
  have hP_neg_sa : _root_.IsSelfAdjoint P_neg :=
    D.spectralPVM.isSelfAdjoint_proj (negSpecSet D) (isOpen_negSpecSet D).measurableSet
  have hP_pos_idem : P_pos ∘L P_pos = P_pos := by
    ext x; exact D.spectralPVM.proj_apply_proj (posSpecSet D) (isOpen_posSpecSet D).measurableSet x
  have hP_neg_idem : P_neg ∘L P_neg = P_neg := by
    ext x; exact D.spectralPVM.proj_apply_proj (negSpecSet D) (isOpen_negSpecSet D).measurableSet x
  have hP_pos_neg : P_pos ∘L P_neg = 0 :=
    D.spectralPVM.proj_mul_eq_zero_of_disjoint _ _ (disjoint_posSpecSet_negSpecSet D)
  have hP_neg_pos : P_neg ∘L P_pos = 0 :=
    D.spectralPVM.proj_mul_eq_zero_of_disjoint _ _ (disjoint_posSpecSet_negSpecSet D).symm
  have hJD_sq : J_D ∘L J_D = P_pos + P_neg := by
    calc
      (P_pos - P_neg) ∘L (P_pos - P_neg) =
          P_pos ∘L P_pos - P_pos ∘L P_neg - P_neg ∘L P_pos + P_neg ∘L P_neg := by
        ext x; simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = P_pos + P_neg := by rw [hP_pos_idem, hP_pos_neg, hP_neg_pos, hP_neg_idem]; simp
  have hDP_zero : D ∘L P_zero = 0 := by
    ext x
    have hmem : P_zero x ∈ hilbertZeroSpectralSubspace D := ⟨x, rfl⟩
    rw [hilbertZeroSpectralSubspace_eq_ker D hD, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hmem
    exact hmem
  have hsum : P_pos + P_neg + P_zero = 1 := sum_hilbertSpectralProj_eq_one D
  have hJD_sq_D : (J_D ∘L J_D) ∘L D = D := by
    calc
      (J_D ∘L J_D) ∘L D = (P_pos + P_neg) ∘L D := by rw [hJD_sq]
      _ = (P_pos + P_neg + P_zero) ∘L D - P_zero ∘L D := by ext x; simp
      _ = 1 ∘L D - D ∘L P_zero := by
          have hcomm_zero : P_zero ∘L D = D ∘L P_zero :=
            ((D.forall_commute_spectralPVM_proj_iff D).mpr (Commute.refl D)
              (zeroSpecSet D) (isClosed_zeroSpecSet D).measurableSet).symm.eq
          rw [hsum, hcomm_zero]
      _ = D := by rw [hDP_zero]; ext; simp
  have hJD_D_eq_mod : J_D ∘L D = D.modulus := by
    refine D.eq_modulus_iff.mpr ⟨?_, ?_⟩
    · rw [← nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def']
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [isSelfAdjoint_iff', adjoint_comp, (hP_pos_sa.sub hP_neg_sa).adjoint_eq, hD.adjoint_eq]
        exact hcomm_JD.eq
      · have hx : P_pos x + P_neg x + P_zero x = x := by
          simpa [add_apply] using DFunLike.congr_fun hsum x
        have hDP_zerox : D (P_zero x) = 0 := DFunLike.congr_fun hDP_zero x
        have hJDDx : (J_D ∘L D) x = D (P_pos x) - D (P_neg x) := by
          have h1 : (J_D ∘L D) x = D (J_D x) := DFunLike.congr_fun hcomm_JD.eq.symm x
          have hJDx : J_D x = P_pos x - P_neg x := rfl
          rw [h1, hJDx, map_sub]
        have hortho_pn : ⟪D (P_pos x), P_neg x⟫_ℂ = 0 := by
          have hDP : D (P_pos x) = P_pos (D x) := DFunLike.congr_fun hcomm_pos.eq x
          rw [hDP]
          exact Submodule.isOrtho_iff_inner_eq.mp
            (orthogonal_hilbertPosSpectralSubspace_neg D) _
            (LinearMap.mem_range.mpr ⟨D x, rfl⟩) _ (LinearMap.mem_range.mpr ⟨x, rfl⟩)
        have hortho_np : ⟪D (P_neg x), P_pos x⟫_ℂ = 0 := by
          have hDP : D (P_neg x) = P_neg (D x) := DFunLike.congr_fun hcomm_neg.eq x
          rw [hDP]
          exact Submodule.isOrtho_iff_inner_eq.mp
            (orthogonal_hilbertPosSpectralSubspace_neg D).symm _
            (LinearMap.mem_range.mpr ⟨D x, rfl⟩) _ (LinearMap.mem_range.mpr ⟨x, rfl⟩)
        have hortho_p0 : ⟪D (P_pos x), P_zero x⟫_ℂ = 0 := by
          rw [← adjoint_inner_right, hD.adjoint_eq, hDP_zerox, inner_zero_right]
        have hortho_n0 : ⟪D (P_neg x), P_zero x⟫_ℂ = 0 := by
          rw [← adjoint_inner_right, hD.adjoint_eq, hDP_zerox, inner_zero_right]
        change 0 ≤ (⟪(J_D ∘L D) x, x⟫_ℂ).re
        have hinner_eq : ⟪(J_D ∘L D) x, x⟫_ℂ =
            ⟪D (P_pos x) - D (P_neg x), P_pos x + P_neg x + P_zero x⟫_ℂ := by
          rw [hJDDx]
          congr 1
          exact hx.symm
        rw [hinner_eq, inner_sub_left, inner_add_right, inner_add_right, inner_add_right,
          inner_add_right, hortho_pn, hortho_np, hortho_p0, hortho_n0]
        simp only [add_zero, zero_add, Complex.sub_re, sub_nonneg]
        have hpos_re : 0 ≤ (⟪D (P_pos x), P_pos x⟫_ℂ).re := by
          have h := (isCStrictlyPos_hilbertPosSpectralSubspace D).re_nonneg
            (LinearMap.mem_range.mpr ⟨x, rfl⟩ : P_pos x ∈ hilbertPosSpectralSubspace D)
          rw [KreinSpace.ofHilbertSpace_inner_apply] at h
          exact h
        have hneg_re : (⟪D (P_neg x), P_neg x⟫_ℂ).re ≤ 0 := by
          have h := (isCStrictlyNeg_hilbertNegSpectralSubspace D).re_nonpos
            (LinearMap.mem_range.mpr ⟨x, rfl⟩ : P_neg x ∈ hilbertNegSpectralSubspace D)
          rw [KreinSpace.ofHilbertSpace_inner_apply] at h
          exact h
        exact hneg_re.trans hpos_re
    · have hcomm_JD_comp : D ∘L J_D = J_D ∘L D := hcomm_JD.eq
      calc
        (J_D ∘L D) ∘L (J_D ∘L D) = J_D ∘L (D ∘L J_D) ∘L D := by
          simp only [ContinuousLinearMap.comp_assoc]
        _ = (J_D ∘L J_D) ∘L (D ∘L D) := by
          rw [hcomm_JD_comp]; simp only [ContinuousLinearMap.comp_assoc]
        _ = ((J_D ∘L J_D) ∘L D) ∘L D := by
          simp only [ContinuousLinearMap.comp_assoc]
        _ = D.adjoint ∘L D := by rw [hJD_sq_D, hD.adjoint_eq]
  have hcomm_mod_pos : Commute P_pos D.modulus := by
    refine D.commute_modulus_of_commute ?_
    rw [hD.adjoint_eq]
    exact hcomm_pos.symm.mul_right hcomm_pos.symm
  have hcomm_mod_neg : Commute P_neg D.modulus := by
    refine D.commute_modulus_of_commute ?_
    rw [hD.adjoint_eq]
    exact hcomm_neg.symm.mul_right hcomm_neg.symm
  have hmod_star : star D.modulus = D.modulus :=
    (nonneg_iff_isPositive.mp D.modulus_nonneg).isSelfAdjoint.star_eq
  have hS_cfc : S = cfcₙ Real.sqrt D.modulus := CFC.sqrt_eq_real_sqrt D.modulus D.modulus_nonneg
  have hcomm_S_pos : Commute S P_pos := by
    rw [hS_cfc]
    exact Commute.cfcₙ hcomm_mod_pos.symm (by rw [hmod_star]; exact hcomm_mod_pos.symm) Real.sqrt
  have hcomm_S_neg : Commute S P_neg := by
    rw [hS_cfc]
    exact Commute.cfcₙ hcomm_mod_neg.symm (by rw [hmod_star]; exact hcomm_mod_neg.symm) Real.sqrt
  have hcomm_S_JD_comp : S ∘L J_D = J_D ∘L S :=
    (hcomm_S_pos.sub_right hcomm_S_neg).eq
  have hSS : S ∘L S = D.modulus := CFC.sqrt_mul_sqrt_self D.modulus D.modulus_nonneg
  refine ⟨?_, ?_⟩
  · calc
      S ∘L J_D ∘L S = (S ∘L J_D) ∘L S := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = (J_D ∘L S) ∘L S := by rw [hcomm_S_JD_comp]
      _ = J_D ∘L (J_D ∘L D) := by simp only [ContinuousLinearMap.comp_assoc, hSS, hJD_D_eq_mod]
      _ = (J_D ∘L J_D) ∘L D := by simp only [ContinuousLinearMap.comp_assoc]
      _ = D := hJD_sq_D
  · rw [← D.ker_modulus]
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 : D.modulus x = S (S x) := DFunLike.congr_fun hSS.symm x
      rw [h1, hx, map_zero]
    · have hS_sa : _root_.IsSelfAdjoint S :=
        (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg D.modulus)).isSelfAdjoint
      have h1 : ‖S x‖ ^ 2 = 0 := by
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S x)
        rw [← adjoint_inner_right, hS_sa.adjoint_eq] at h
        have hSSx : S (S x) = 0 := by
          have h2 : S (S x) = D.modulus x := DFunLike.congr_fun hSS x
          rw [h2, hx]
        rw [hSSx, inner_zero_right, ← RCLike.ofReal_pow] at h
        exact RCLike.ofReal_eq_zero.mp h.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)

private lemma exists_hilbert_bognarKramliFactorization_of_index_eq
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    (K_A : KreinSpace A_space) {D : E →L[ℂ] E} (hD : _root_.IsSelfAdjoint D)
    (hpos : Cardinal.lift.{u} K_A.posIndex =
      Cardinal.lift.{v} (posHermitianIndex (KreinSpace.ofHilbertSpace E) D))
    (hneg : Cardinal.lift.{u} K_A.negIndex =
      Cardinal.lift.{v} (negHermitianIndex (KreinSpace.ofHilbertSpace E) D)) :
    ∃ B : A_space →L[ℂ] E,
      IsBognarKramliFactorization (KreinSpace.ofHilbertSpace E) K_A D B := by
  have : IsStarNormal D := hD.isStarNormal
  let A_hilb := K_A.associatedHilbertSpace
  let J_A := A_hilb.symmetry
  let hJ_A := A_hilb.isSignature
  let _instA_pos : CompleteSpace J_A.fundamentalPosEigenspace :=
      J_A.isClosed_fundamentalPosEigenspace.completeSpace_coe
  let _instA_neg : CompleteSpace J_A.fundamentalNegEigenspace :=
      J_A.isClosed_fundamentalNegEigenspace.completeSpace_coe
  let _instE_pos : CompleteSpace (hilbertPosSpectralSubspace D) :=
    (isClosed_hilbertPosSpectralSubspace D).completeSpace_coe
  let _instE_neg : CompleteSpace (hilbertNegSpectralSubspace D) :=
    (isClosed_hilbertNegSpectralSubspace D).completeSpace_coe
  have hdim_pos : Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ J_A.fundamentalPosEigenspace) =
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ (hilbertPosSpectralSubspace D)) := by
    rw [← K_A.posIndex_eq_hilbertDim_fundamentalPosEigenspace A_hilb
      K_A.inner_eq_associatedHilbertSpace,
      ← posHermitianIndex_ofHilbertSpace_eq D hD]
    exact hpos
  have hdim_neg : Cardinal.lift.{u} (InnerProductSpace.hilbertDim ℂ J_A.fundamentalNegEigenspace) =
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim ℂ (hilbertNegSpectralSubspace D)) := by
    rw [← K_A.negIndex_eq_hilbertDim_fundamentalNegEigenspace A_hilb
      K_A.inner_eq_associatedHilbertSpace,
      ← negHermitianIndex_ofHilbertSpace_eq D hD]
    exact hneg
  obtain ⟨U_pos⟩ := InnerProductSpace.exists_linearIsometryEquiv_of_hilbertDim_eq hdim_pos
  obtain ⟨U_neg⟩ := InnerProductSpace.exists_linearIsometryEquiv_of_hilbertDim_eq hdim_neg
  let P_A_pos : A_hilb.Carrier →L[ℂ] J_A.fundamentalPosEigenspace :=
    (((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ A_hilb.Carrier + J_A)).codRestrict
      J_A.fundamentalPosEigenspace fun z ↦ by
        rw [mem_fundamentalPosEigenspace]
        simp [J_A, map_add, hJ_A.apply_apply, add_comm]
  let P_A_neg : A_hilb.Carrier →L[ℂ] J_A.fundamentalNegEigenspace :=
    (((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ A_hilb.Carrier - J_A)).codRestrict
      J_A.fundamentalNegEigenspace fun z ↦ by
        rw [mem_fundamentalNegEigenspace]
        simp [J_A, hJ_A.apply_apply, sub_eq_add_neg, add_comm]
  let W : A_space →L[ℂ] E :=
    ((hilbertPosSpectralSubspace D).subtypeL ∘L (U_pos : J_A.fundamentalPosEigenspace →L[ℂ]
        hilbertPosSpectralSubspace D) ∘L P_A_pos ∘L
      (A_hilb.toCarrier : A_space →L[ℂ] A_hilb.Carrier)) +
    ((hilbertNegSpectralSubspace D).subtypeL ∘L (U_neg : J_A.fundamentalNegEigenspace →L[ℂ]
        hilbertNegSpectralSubspace D) ∘L P_A_neg ∘L
      (A_hilb.toCarrier : A_space →L[ℂ] A_hilb.Carrier))
  have hinj_W : Function.Injective W := by
    intro a₁ a₂ ha
    suffices h0 : a₁ - a₂ = 0 from sub_eq_zero.mp h0
    set a := a₁ - a₂
    have hWa : W a = 0 := by rw [map_sub, ha, sub_self]
    let z := A_hilb.toCarrier a
    have horth : ⟪(U_pos (P_A_pos z) : E), (U_neg (P_A_neg z) : E)⟫_ℂ = 0 :=
      Submodule.isOrtho_iff_inner_eq.mp (orthogonal_hilbertPosSpectralSubspace_neg D)
        _ (U_pos (P_A_pos z)).2 _ (U_neg (P_A_neg z)).2
    have hnorm_sq : ‖U_pos (P_A_pos z)‖ ^ 2 + ‖U_neg (P_A_neg z)‖ ^ 2 = 0 := by
      have h1 : ⟪W a, W a⟫_ℂ = 0 := by rw [hWa, inner_zero_left]
      have hWa_eq : W a = (U_pos (P_A_pos z) : E) + (U_neg (P_A_neg z) : E) := rfl
      rw [hWa_eq, inner_add_left, inner_add_right, inner_add_right, horth,
        inner_eq_zero_symm.mp horth, add_zero, zero_add] at h1
      change ⟪U_pos (P_A_pos z), U_pos (P_A_pos z)⟫_ℂ +
        ⟪U_neg (P_A_neg z), U_neg (P_A_neg z)⟫_ℂ = 0 at h1
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_add] at h1
      exact RCLike.ofReal_eq_zero.mp h1
    have hnonneg1 : 0 ≤ ‖U_pos (P_A_pos z)‖ ^ 2 := sq_nonneg _
    have hnonneg2 : 0 ≤ ‖U_neg (P_A_neg z)‖ ^ 2 := sq_nonneg _
    have hP_pos0 : P_A_pos z = 0 := U_pos.map_eq_zero_iff.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hP_neg0 : P_A_neg z = 0 := U_neg.map_eq_zero_iff.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hz0 : z = 0 := by
      have hsum : (P_A_pos z : A_hilb.Carrier) + (P_A_neg z : A_hilb.Carrier) = z := by
        change ((2 : ℂ)⁻¹) • (z + J_A z) + ((2 : ℂ)⁻¹) • (z - J_A z) = z
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ z, smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [← hsum, hP_pos0, hP_neg0, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, zero_add]
    exact A_hilb.toCarrier.map_eq_zero_iff.mp hz0
  let Wadj : E →L[ℂ] A_space :=
    (A_hilb.toCarrier.symm : A_hilb.Carrier →L[ℂ] A_space) ∘L
      (((J_A.fundamentalPosEigenspace.subtypeL ∘L (U_pos.symm : hilbertPosSpectralSubspace D →L[ℂ]
          J_A.fundamentalPosEigenspace) ∘L (hilbertPosSpectralSubspace D).subtypeL.adjoint)) -
       ((J_A.fundamentalNegEigenspace.subtypeL ∘L (U_neg.symm : hilbertNegSpectralSubspace D →L[ℂ]
          J_A.fundamentalNegEigenspace) ∘L (hilbertNegSpectralSubspace D).subtypeL.adjoint)))
  have hW_adj : K_A.adjoint (KreinSpace.ofHilbertSpace E) W = Wadj := by
    refine K_A.eq_adjoint_of_inner_eq (KreinSpace.ofHilbertSpace E) W _ fun a y ↦ ?_
    rw [KreinSpace.ofHilbertSpace_inner_apply, K_A.inner_eq_associatedHilbertSpace]
    let z := A_hilb.toCarrier a
    let u_pos := U_pos.symm ((hilbertPosSpectralSubspace D).subtypeL.adjoint y)
    let u_neg := U_neg.symm ((hilbertNegSpectralSubspace D).subtypeL.adjoint y)
    have hWadj_y : A_hilb.toCarrier (Wadj y) =
        (u_pos : A_hilb.Carrier) - (u_neg : A_hilb.Carrier) := by
      simp [Wadj, u_pos, u_neg]
    rw [hWadj_y]
    have hz_decomp : z = (P_A_pos z : A_hilb.Carrier) + (P_A_neg z : A_hilb.Carrier) := by
      change z = ((2 : ℂ)⁻¹) • (z + J_A z) + ((2 : ℂ)⁻¹) • (z - J_A z)
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ z, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    have hJA_z : J_A z = (P_A_pos z : A_hilb.Carrier) - (P_A_neg z : A_hilb.Carrier) := by
      conv_lhs => rw [hz_decomp]
      rw [map_add, mem_fundamentalPosEigenspace.mp
          (P_A_pos z).2, mem_fundamentalNegEigenspace.mp (P_A_neg z).2,
        sub_eq_add_neg]
    have ho1 : ⟪(P_A_pos z : A_hilb.Carrier), (u_neg : A_hilb.Carrier)⟫_ℂ = 0 :=
      Submodule.isOrtho_iff_inner_eq.mp
          hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
        _ (P_A_pos z).2 _ u_neg.2
    have ho2 : ⟪(P_A_neg z : A_hilb.Carrier), (u_pos : A_hilb.Carrier)⟫_ℂ = 0 :=
      Submodule.isOrtho_iff_inner_eq.mp
          hJ_A.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.symm
        _ (P_A_neg z).2 _ u_pos.2
    have hrhs : ⟪J_A z, (u_pos : A_hilb.Carrier) - (u_neg : A_hilb.Carrier)⟫_ℂ =
        ⟪P_A_pos z, u_pos⟫_ℂ + ⟪P_A_neg z, u_neg⟫_ℂ := by
      rw [hJA_z, inner_sub_left, inner_sub_right, inner_sub_right, ho1, ho2]
      simp [sub_neg_eq_add]
    rw [hrhs]
    have hlhs1 : ⟪(U_pos (P_A_pos z) : E), y⟫_ℂ = ⟪P_A_pos z, u_pos⟫_ℂ := by
      calc
        ⟪(hilbertPosSpectralSubspace D).subtypeL (U_pos (P_A_pos z)), y⟫_ℂ =
            ⟪U_pos (P_A_pos z), (hilbertPosSpectralSubspace D).subtypeL.adjoint y⟫_ℂ :=
          (adjoint_inner_right _ _ _).symm
        _ = ⟪U_pos (P_A_pos z), U_pos u_pos⟫_ℂ := by simp [u_pos]
        _ = ⟪P_A_pos z, u_pos⟫_ℂ := U_pos.inner_map_map _ _
    have hlhs2 : ⟪(U_neg (P_A_neg z) : E), y⟫_ℂ = ⟪P_A_neg z, u_neg⟫_ℂ := by
      calc
        ⟪(hilbertNegSpectralSubspace D).subtypeL (U_neg (P_A_neg z)), y⟫_ℂ =
            ⟪U_neg (P_A_neg z), (hilbertNegSpectralSubspace D).subtypeL.adjoint y⟫_ℂ :=
          (adjoint_inner_right _ _ _).symm
        _ = ⟪U_neg (P_A_neg z), U_neg u_neg⟫_ℂ := by simp [u_neg]
        _ = ⟪P_A_neg z, u_neg⟫_ℂ := U_neg.inner_map_map _ _
    have hWa_eq : W a = (U_pos (P_A_pos z) : E) + (U_neg (P_A_neg z) : E) := rfl
    rw [hWa_eq, inner_add_left, hlhs1, hlhs2]
  have hW_Wadj : W ∘L Wadj = hilbertPosSpectralProj D - hilbertNegSpectralProj D := by
    ext y
    let v_pos := (hilbertPosSpectralSubspace D).subtypeL.adjoint y
    let v_neg := (hilbertNegSpectralSubspace D).subtypeL.adjoint y
    let z := (J_A.fundamentalPosEigenspace.subtypeL (U_pos.symm v_pos)) -
      (J_A.fundamentalNegEigenspace.subtypeL (U_neg.symm v_neg))
    have hP_pos_z : P_A_pos z = U_pos.symm v_pos := by
      apply Subtype.ext
      have hJu_pos :
          J_A (U_pos.symm v_pos : A_hilb.Carrier) = (U_pos.symm v_pos : A_hilb.Carrier) :=
        mem_fundamentalPosEigenspace.mp (U_pos.symm v_pos).2
      have hJu_neg :
          J_A (U_neg.symm v_neg : A_hilb.Carrier) = -(U_neg.symm v_neg : A_hilb.Carrier) :=
        mem_fundamentalNegEigenspace.mp (U_neg.symm v_neg).2
      change ((2 : ℂ)⁻¹) • (z + J_A z) = (U_pos.symm v_pos : A_hilb.Carrier)
      have hzJ : z + J_A z = (2 : ℂ) • (U_pos.symm v_pos : A_hilb.Carrier) := by
        dsimp only [z]
        simp only [Submodule.coe_subtypeL, Submodule.coe_subtype]
        rw [map_sub, hJu_pos, hJu_neg, two_smul]
        abel
      rw [hzJ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hP_neg_z : P_A_neg z = -(U_neg.symm v_neg) := by
      apply Subtype.ext
      have hJu_pos :
          J_A (U_pos.symm v_pos : A_hilb.Carrier) = (U_pos.symm v_pos : A_hilb.Carrier) :=
        mem_fundamentalPosEigenspace.mp (U_pos.symm v_pos).2
      have hJu_neg :
          J_A (U_neg.symm v_neg : A_hilb.Carrier) = -(U_neg.symm v_neg : A_hilb.Carrier) :=
        mem_fundamentalNegEigenspace.mp (U_neg.symm v_neg).2
      change ((2 : ℂ)⁻¹) • (z - J_A z) = -(U_neg.symm v_neg : A_hilb.Carrier)
      have hzJ : z - J_A z = (2 : ℂ) • (-(U_neg.symm v_neg : A_hilb.Carrier)) := by
        dsimp only [z]
        simp only [Submodule.coe_subtypeL, Submodule.coe_subtype]
        rw [map_sub, hJu_pos, hJu_neg, two_smul]
        abel
      rw [hzJ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hW_eq : (W ∘L Wadj) y = (v_pos : E) - (v_neg : E) := by
      have h1 : A_hilb.toCarrier (Wadj y) = z := by simp [Wadj, z, v_pos, v_neg]
      change (U_pos (P_A_pos (A_hilb.toCarrier (Wadj y))) : E) +
        (U_neg (P_A_neg (A_hilb.toCarrier (Wadj y))) : E) = (v_pos : E) - (v_neg : E)
      rw [h1, hP_pos_z, hP_neg_z, map_neg, U_pos.apply_symm_apply, U_neg.apply_symm_apply,
        NegMemClass.coe_neg, ← sub_eq_add_neg]
    have hmem_pos : hilbertPosSpectralProj D y ∈ hilbertPosSpectralSubspace D :=
      LinearMap.mem_range.mpr ⟨y, rfl⟩
    have hmem_neg : hilbertNegSpectralProj D y ∈ hilbertNegSpectralSubspace D :=
      LinearMap.mem_range.mpr ⟨y, rfl⟩
    have hmem_zero : hilbertZeroSpectralProj D y ∈ hilbertZeroSpectralSubspace D :=
      LinearMap.mem_range.mpr ⟨y, rfl⟩
    have hv_pos_eq : (v_pos : E) = hilbertPosSpectralProj D y := by
      have h1 : (v_pos : E) = (hilbertPosSpectralSubspace D).starProjection y := by
        simp [v_pos, Submodule.adjoint_subtypeL]
      rw [h1]
      have hy_decomp : y = hilbertPosSpectralProj D y +
          (hilbertNegSpectralProj D y + hilbertZeroSpectralProj D y) := by
        have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one D) y
        simp only [add_apply, one_apply_eq_self] at h
        exact h.symm.trans (add_assoc _ _ _)
      have horth_rem : hilbertNegSpectralProj D y + hilbertZeroSpectralProj D y ∈
          (hilbertPosSpectralSubspace D)ᗮ := by
        refine Submodule.add_mem _ ?_ ?_
        · exact (orthogonal_hilbertPosSpectralSubspace_neg D).symm.le hmem_neg
        · exact (orthogonal_hilbertPosSpectralSubspace_zero D).symm.le hmem_zero
      conv_lhs => rw [hy_decomp]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem_pos,
        (Submodule.starProjection_apply_eq_zero_iff (hilbertPosSpectralSubspace D)).mpr horth_rem,
        add_zero]
    have hv_neg_eq : (v_neg : E) = hilbertNegSpectralProj D y := by
      have h1 : (v_neg : E) = (hilbertNegSpectralSubspace D).starProjection y := by
        simp [v_neg, Submodule.adjoint_subtypeL]
      rw [h1]
      have hy_decomp : y = hilbertNegSpectralProj D y +
          (hilbertPosSpectralProj D y + hilbertZeroSpectralProj D y) := by
        have h := DFunLike.congr_fun (sum_hilbertSpectralProj_eq_one D) y
        simp only [add_apply, one_apply_eq_self] at h
        calc
          y = hilbertPosSpectralProj D y + hilbertNegSpectralProj D y +
                hilbertZeroSpectralProj D y := h.symm
          _ = hilbertNegSpectralProj D y +
              (hilbertPosSpectralProj D y + hilbertZeroSpectralProj D y) := by abel
      have horth_rem : hilbertPosSpectralProj D y + hilbertZeroSpectralProj D y ∈
          (hilbertNegSpectralSubspace D)ᗮ := by
        refine Submodule.add_mem _ ?_ ?_
        · exact (orthogonal_hilbertPosSpectralSubspace_neg D).le hmem_pos
        · exact (orthogonal_hilbertNegSpectralSubspace_zero D).symm.le hmem_zero
      conv_lhs => rw [hy_decomp]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem_neg,
        (Submodule.starProjection_apply_eq_zero_iff (hilbertNegSpectralSubspace D)).mpr horth_rem,
        add_zero]
    rw [hW_eq, hv_pos_eq, hv_neg_eq]
    rfl
  let S := CFC.sqrt D.modulus
  obtain ⟨hS_polar, hkerS⟩ := partial_signature_modulus_identity hD
  have hS_sa : _root_.IsSelfAdjoint S :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg D.modulus)).isSelfAdjoint
  let B : A_space →L[ℂ] E := S ∘L W
  refine ⟨B, ?_, ?_⟩
  · have hB_adj : K_A.adjoint (KreinSpace.ofHilbertSpace E) B = Wadj ∘L S := by
      dsimp only [B]
      rw [K_A.adjoint_comp (KreinSpace.ofHilbertSpace E) (KreinSpace.ofHilbertSpace E),
        KreinSpace.adjoint_ofHilbertSpace, hS_sa.adjoint_eq, hW_adj]
    rw [hB_adj]
    calc
      D = S ∘L (hilbertPosSpectralProj D - hilbertNegSpectralProj D) ∘L S := hS_polar.symm
      _ = S ∘L (W ∘L Wadj) ∘L S := by rw [← hW_Wadj]
      _ = (S ∘L W) ∘L (Wadj ∘L S) := by simp only [ContinuousLinearMap.comp_assoc]
  · rw [eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at ha
    rw [Submodule.mem_bot]
    have hWa_ker : W a ∈ LinearMap.ker D.toLinearMap := by
      rw [← hkerS, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact ha
    have hWa_orth : W a ∈ (LinearMap.ker D.toLinearMap)ᗮ := by
      rw [← hilbertZeroSpectralSubspace_eq_ker D hD]
      exact Submodule.add_mem _
        ((orthogonal_hilbertPosSpectralSubspace_zero D).le
          (U_pos (P_A_pos (A_hilb.toCarrier a))).2)
        ((orthogonal_hilbertNegSpectralSubspace_zero D).le
          (U_neg (P_A_neg (A_hilb.toCarrier a))).2)
    have hWa_mem : W a ∈ LinearMap.ker D.toLinearMap ⊓ (LinearMap.ker D.toLinearMap)ᗮ :=
      ⟨hWa_ker, hWa_orth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hWa_mem
    exact hinj_W (hWa_mem.trans (map_zero W).symm)

/-- **Sufficiency in Theorem 3.1**: if `C` is a Kreĭn self-adjoint operator on
`(H, K_H)` and `(A_space, K_A)` is a Kreĭn space whose inertia indices match `h_±(C)` (up to
universe lifting), then `C` admits a Bognár–Krámli factorization `C = A ∘L A^{[*]}` with
`ker A = ⊥`. -/
theorem exists_bognarKramliFactorization_of_index_eq
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    (K_H : KreinSpace H) (K_A : KreinSpace A_space) {C : H →L[ℂ] H}
    (hC : K_H.IsSelfAdjoint C)
    (hpos : Cardinal.lift.{u} K_A.posIndex = Cardinal.lift.{v} (posHermitianIndex K_H C))
    (hneg : Cardinal.lift.{u} K_A.negIndex = Cardinal.lift.{v} (negHermitianIndex K_H C)) :
    ∃ A : A_space →L[ℂ] H, IsBognarKramliFactorization K_H K_A C A := by
  obtain ⟨E, _, _, _, D, hD, ⟨X, hCX⟩, hposC, hnegC⟩ :=
    exists_hilbert_congruent_same_indices K_H hC
  rw [hposC] at hpos
  rw [hnegC] at hneg
  obtain ⟨B, hfacB⟩ := exists_hilbert_bognarKramliFactorization_of_index_eq K_A hD hpos hneg
  let K_E := KreinSpace.ofHilbertSpace E
  let Xadj : E →L[ℂ] H := K_H.adjoint K_E (X : H →L[ℂ] E)
  let A : A_space →L[ℂ] H := Xadj ∘L B
  refine ⟨A, ?_, ?_⟩
  · have hA_adj : K_A.adjoint K_H A = K_A.adjoint K_E B ∘L (X : H →L[ℂ] E) := by
      dsimp only [A, Xadj]
      rw [K_A.adjoint_comp K_E K_H, K_H.adjoint_adjoint]
    rw [hA_adj]
    calc
      C = Xadj ∘L D ∘L (X : H →L[ℂ] E) := hCX
      _ = Xadj ∘L (B ∘L K_A.adjoint K_E B) ∘L (X : H →L[ℂ] E) := by rw [← hfacB.1]
      _ = (Xadj ∘L B) ∘L (K_A.adjoint K_E B ∘L (X : H →L[ℂ] E)) := by
          simp only [ContinuousLinearMap.comp_assoc]
  · rw [eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at ha
    rw [Submodule.mem_bot]
    have hinj_adj : Function.Injective Xadj := (K_H.adjointEquiv K_E X).injective
    apply LinearMap.ker_eq_bot.mp hfacB.2
    exact hinj_adj (by simpa [A] using ha)

/-- **Theorem 3.1**: A Kreĭn self-adjoint operator `C` on `(H, K_H)` admits a
Bognár–Krámli factorization `C = A ∘L A^{[*]}` (`A : A_space →L[ℂ] H`, `ker A = ⊥`) from a Kreĭn
space `(A_space, K_A)` if and only if `ind_±(A_space, K_A) = h_±(C)` (up to universe lifting). -/
theorem exists_bognarKramliFactorization_iff
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type v} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    (K_H : KreinSpace H) (K_A : KreinSpace A_space) {C : H →L[ℂ] H}
    (hC : K_H.IsSelfAdjoint C) :
    (∃ A : A_space →L[ℂ] H, IsBognarKramliFactorization K_H K_A C A) ↔
      Cardinal.lift.{u} K_A.posIndex = Cardinal.lift.{v} (posHermitianIndex K_H C) ∧
      Cardinal.lift.{u} K_A.negIndex = Cardinal.lift.{v} (negHermitianIndex K_H C) :=
  ⟨fun ⟨_, hfac⟩ ↦ ⟨hfac.posIndex_eq, hfac.negIndex_eq⟩,
   fun ⟨hpos, hneg⟩ ↦ exists_bognarKramliFactorization_of_index_eq K_H K_A hC hpos hneg⟩

/-- Same-universe specialization of `exists_bognarKramliFactorization_iff`. -/
theorem exists_bognarKramliFactorization_iff'
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    {A_space : Type u} [AddCommGroup A_space] [Module ℂ A_space] [TopologicalSpace A_space]
    (K_H : KreinSpace H) (K_A : KreinSpace A_space) {C : H →L[ℂ] H}
    (hC : K_H.IsSelfAdjoint C) :
    (∃ A : A_space →L[ℂ] H, IsBognarKramliFactorization K_H K_A C A) ↔
      K_A.posIndex = posHermitianIndex K_H C ∧
      K_A.negIndex = negHermitianIndex K_H C := by
  rw [exists_bognarKramliFactorization_iff K_H K_A hC, Cardinal.lift_inj, Cardinal.lift_inj]

end Sufficiency

/-! ### Continuously contained Kreĭn spaces and Theorem 3.2 -/

section ContinuouslyContained

universe u

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- A Kreĭn space `(A_sub, K_A)` supported on a linear subspace `A_sub : Submodule ℂ H` is
**continuously contained** in `(H, K_H)` if the subtype inclusion `A_sub → H` is continuous. -/
def IsContinuouslyContained (_K_H : KreinSpace H) (A_sub : Submodule ℂ H)
    [TopologicalSpace A_sub] (_K_A : KreinSpace A_sub) : Prop :=
  Continuous (Subtype.val : A_sub → H)

@[simp, grind =]
theorem isContinuouslyContained_iff (K_H : KreinSpace H) (A_sub : Submodule ℂ H)
    [TopologicalSpace A_sub] (K_A : KreinSpace A_sub) :
    IsContinuouslyContained K_H A_sub K_A ↔ Continuous (Subtype.val : A_sub → H) :=
  Iff.rfl

/-- The continuous inclusion operator `ι : A_sub →L[ℂ] H` of a continuously contained Kreĭn
space. -/
def IsContinuouslyContained.inclusionL {K_H : KreinSpace H} {A_sub : Submodule ℂ H}
    [TopologicalSpace A_sub] {K_A : KreinSpace A_sub}
    (h : IsContinuouslyContained K_H A_sub K_A) : A_sub →L[ℂ] H where
  toLinearMap := A_sub.subtype
  cont := h

@[simp, grind =]
theorem IsContinuouslyContained.inclusionL_apply {K_H : KreinSpace H} {A_sub : Submodule ℂ H}
    [TopologicalSpace A_sub] {K_A : KreinSpace A_sub}
    (h : IsContinuouslyContained K_H A_sub K_A) (x : A_sub) :
    h.inclusionL x = (x : H) :=
  rfl

/-- **Theorem 3.2, Part 1**: if `(A_sub, K_A)` is continuously contained in
`(H, K_H)` with continuous inclusion `ι`, then
`K_A.posIndex = posHermitianIndex K_H (ι ∘L ι^{[*]})`. -/
theorem posIndex_eq_of_isContinuouslyContained (K_H : KreinSpace H) (A_sub : Submodule ℂ H)
    [TopologicalSpace A_sub] (K_A : KreinSpace A_sub)
    (hcont : IsContinuouslyContained K_H A_sub K_A) :
    K_A.posIndex =
      posHermitianIndex K_H (hcont.inclusionL ∘L K_A.adjoint K_H hcont.inclusionL) := by
  have hfac : IsBognarKramliFactorization K_H K_A
      (hcont.inclusionL ∘L K_A.adjoint K_H hcont.inclusionL) hcont.inclusionL :=
    ⟨rfl, Submodule.ker_subtype A_sub⟩
  exact hfac.posIndex_eq'

/-- **Theorem 3.2, Part 1**: if `(A_sub, K_A)` is continuously contained in
`(H, K_H)` with continuous inclusion `ι`, then
`K_A.negIndex = negHermitianIndex K_H (ι ∘L ι^{[*]})`. -/
theorem negIndex_eq_of_isContinuouslyContained (K_H : KreinSpace H) (A_sub : Submodule ℂ H)
    [TopologicalSpace A_sub] (K_A : KreinSpace A_sub)
    (hcont : IsContinuouslyContained K_H A_sub K_A) :
    K_A.negIndex =
      negHermitianIndex K_H (hcont.inclusionL ∘L K_A.adjoint K_H hcont.inclusionL) := by
  have hfac : IsBognarKramliFactorization K_H K_A
      (hcont.inclusionL ∘L K_A.adjoint K_H hcont.inclusionL) hcont.inclusionL :=
    ⟨rfl, Submodule.ker_subtype A_sub⟩
  exact hfac.negIndex_eq'

/-- **Theorem 3.2, Part 2**: every Kreĭn self-adjoint operator `C` on
`(H, K_H)` arises as `C = ι ∘L ι^{[*]}` for some Kreĭn space `(A_sub, K_A)` continuously
contained in `(H, K_H)` with continuous inclusion `ι`. -/
theorem exists_isContinuouslyContained_factorization (K_H : KreinSpace H) {C : H →L[ℂ] H}
    (hC : K_H.IsSelfAdjoint C) :
    ∃ (A_sub : Submodule ℂ H) (_tA : TopologicalSpace A_sub) (K_A : KreinSpace A_sub)
      (hcont : IsContinuouslyContained K_H A_sub K_A),
      C = hcont.inclusionL ∘L K_A.adjoint K_H hcont.inclusionL := by
  obtain ⟨E, _, _, _, D, hD, _, hposC, hnegC⟩ :=
    exists_hilbert_congruent_same_indices K_H hC
  have : IsStarNormal D := hD.isStarNormal
  let E_pos := hilbertPosSpectralSubspace D
  let E_neg := hilbertNegSpectralSubspace D
  let _instE_pos : CompleteSpace E_pos := (isClosed_hilbertPosSpectralSubspace D).completeSpace_coe
  let _instE_neg : CompleteSpace E_neg := (isClosed_hilbertNegSpectralSubspace D).completeSpace_coe
  let Model := WithLp 2 (E_pos × E_neg)
  let K_model : KreinSpace Model :=
    KreinSpace.ofFundamentalSymmetry (blockOp (1 : E_pos →L[ℂ] E_pos) 0 0 (-1 : E_neg →L[ℂ] E_neg))
      isFundamentalSymmetry_blockOp_one_neg_one
  have hpos_model : K_model.posIndex = posHermitianIndex K_H C := by
    rw [KreinSpace.posIndex_blockOp_one_neg_one, ← posHermitianIndex_ofHilbertSpace_eq D hD, hposC]
  have hneg_model : K_model.negIndex = negHermitianIndex K_H C := by
    rw [KreinSpace.negIndex_blockOp_one_neg_one, ← negHermitianIndex_ofHilbertSpace_eq D hD, hnegC]
  obtain ⟨A, hfacA⟩ := exists_bognarKramliFactorization_of_index_eq K_H K_model hC
    (Cardinal.lift_inj.mpr hpos_model) (Cardinal.lift_inj.mpr hneg_model)
  let A_sub : Submodule ℂ H := LinearMap.range A.toLinearMap
  let e : Model ≃ₗ[ℂ] A_sub :=
    LinearEquiv.ofInjective A.toLinearMap (LinearMap.ker_eq_bot.mp hfacA.2)
  let _tA : TopologicalSpace A_sub := TopologicalSpace.induced e.symm inferInstance
  let K_A : KreinSpace A_sub := K_model.induceOfLinearEquiv e
  have hval_eq : (Subtype.val : A_sub → H) = (A : Model → H) ∘ e.symm := by
    ext y
    rcases y.2 with ⟨x, hx⟩
    have heq : e x = y := Subtype.ext hx
    have hsymm : e.symm y = x := heq ▸ e.symm_apply_apply x
    change (y : H) = A (e.symm y)
    rw [hsymm]
    exact hx.symm
  have hcont : IsContinuouslyContained K_H A_sub K_A := by
    rw [isContinuouslyContained_iff, hval_eq]
    exact A.continuous.comp continuous_induced_dom
  let φ : A_sub ≃L[ℂ] Model :=
    { toLinearEquiv := e.symm
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        rw [continuous_induced_rng]
        have hcomp : (⇑e.symm ∘ e.symm.invFun : Model → Model) = id := funext e.symm_apply_apply
        rw [hcomp]; exact continuous_id }
  have hι_eq : hcont.inclusionL = A ∘L (φ : A_sub →L[ℂ] Model) := by
    ext y
    exact congrFun hval_eq y
  have hι_adj : K_A.adjoint K_H hcont.inclusionL =
      (φ.symm : Model →L[ℂ] A_sub) ∘L K_model.adjoint K_H A := by
    refine K_A.eq_adjoint_of_inner_eq K_H hcont.inclusionL _ fun y h ↦ ?_
    rw [hι_eq, comp_apply]
    change K_H.inner (A (φ y)) h =
      K_A.inner y ((φ.symm : Model →L[ℂ] A_sub) (K_model.adjoint K_H A h))
    rw [K_model.inner_apply_left K_H A (φ y) h, KreinSpace.induceOfLinearEquiv_inner_apply]
    have hsymm_eq : e.symm (φ.symm ((K_model.adjoint K_H A) h)) = (K_model.adjoint K_H A) h :=
      e.symm_apply_apply _
    change K_model.inner (e.symm y) (K_model.adjoint K_H A h) =
      K_model.inner (e.symm y) (e.symm (φ.symm ((K_model.adjoint K_H A) h)))
    rw [hsymm_eq]
  refine ⟨A_sub, _tA, K_A, hcont, ?_⟩
  calc
    C = A ∘L K_model.adjoint K_H A := hfacA.1
    _ = A ∘L (1 : Model →L[ℂ] Model) ∘L K_model.adjoint K_H A := by ext; simp
    _ = A ∘L ((φ : A_sub →L[ℂ] Model) ∘L (φ.symm : Model →L[ℂ] A_sub)) ∘L
          K_model.adjoint K_H A := by
        have h1 : (φ : A_sub →L[ℂ] Model) ∘L (φ.symm : Model →L[ℂ] A_sub) = 1 := by
          ext z; simp
        rw [h1]
    _ = (A ∘L (φ : A_sub →L[ℂ] Model)) ∘L
          ((φ.symm : Model →L[ℂ] A_sub) ∘L K_model.adjoint K_H A) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = hcont.inclusionL ∘L K_A.adjoint K_H hcont.inclusionL := by
        rw [← hι_eq, ← hι_adj]

end ContinuouslyContained

/-! ### Concrete non-vacuity witness on an indefinite `(2, 1)` Kreĭn space -/

section Witness

/-- Concrete intended-domain witness verifying Theorem 3.1 (`exists_bognarKramliFactorization_iff'`)
on the indefinite Kreĭn space `KreinSpace.indefiniteWitnessKreinSpace` of signature `(2, 1)` and
the non-diagonal Kreĭn self-adjoint operator `KreinSpace.indefiniteWitnessOperator`: both have
inertia indices `(2, 1)`, and `indefiniteWitnessOperator` admits a concrete Bognár–Krámli
factorization from `indefiniteWitnessKreinSpace`. -/
theorem indefiniteWitness_bognarKramli_nonvacuous :
    posHermitianIndex KreinSpace.indefiniteWitnessKreinSpace
      KreinSpace.indefiniteWitnessOperator = 2 ∧
    negHermitianIndex KreinSpace.indefiniteWitnessKreinSpace
      KreinSpace.indefiniteWitnessOperator = 1 ∧
    ∃ A : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)) →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)),
      IsBognarKramliFactorization KreinSpace.indefiniteWitnessKreinSpace
        KreinSpace.indefiniteWitnessKreinSpace KreinSpace.indefiniteWitnessOperator A := by
  let H₁ := EuclideanSpace ℂ (Fin 2)
  let H₂ := EuclideanSpace ℂ (Fin 1)
  let B := KreinSpace.indefiniteWitnessCoupling
  let K_w := KreinSpace.indefiniteWitnessKreinSpace
  let C_w := KreinSpace.indefiniteWitnessOperator
  have hB_def : B =
      (EuclideanSpace.proj (0 : Fin 1)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := rfl
  have hKw_def : K_w =
      KreinSpace.ofFundamentalSymmetry (blockOp 1 0 0 (-1))
        ContinuousLinearMap.isFundamentalSymmetry_blockOp_one_neg_one := rfl
  have hCw_def : C_w = blockOp 1 B (-B.adjoint) 1 := rfl
  let X_lin : WithLp 2 (H₁ × H₂) ≃ₗ[ℂ] WithLp 2 (H₁ × H₂) :=
    { toFun := fun x ↦ blockOp (1 : H₁ →L[ℂ] H₁) B 0 (1 : H₂ →L[ℂ] H₂) x
      invFun := fun x ↦ blockOp (1 : H₁ →L[ℂ] H₁) (-B) 0 (1 : H₂ →L[ℂ] H₂) x
      left_inv := fun x ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> (ext i; simp [blockOp_apply])
      right_inv := fun x ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> (ext i; simp [blockOp_apply])
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ map_smul _ c x }
  let X : WithLp 2 (H₁ × H₂) ≃L[ℂ] WithLp 2 (H₁ × H₂) :=
    { toLinearEquiv := X_lin
      continuous_toFun := (blockOp (1 : H₁ →L[ℂ] H₁) B 0 (1 : H₂ →L[ℂ] H₂)).continuous
      continuous_invFun := (blockOp (1 : H₁ →L[ℂ] H₁) (-B) 0 (1 : H₂ →L[ℂ] H₂)).continuous }
  have hX_coe : (X : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) =
      blockOp (1 : H₁ →L[ℂ] H₁) B 0 (1 : H₂ →L[ℂ] H₂) := by
    ext x; rfl
  let D : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
    blockOp (1 : H₁ →L[ℂ] H₁) 0 0 ((2 : ℂ) • (1 : H₂ →L[ℂ] H₂))
  have hB_adj_B : B.adjoint ∘L B = (1 : H₂ →L[ℂ] H₂) := by
    ext y : 1
    apply ext_inner_left ℂ
    intro w
    rw [comp_apply, adjoint_inner_right, one_apply_eq_self, hB_def]
    simp only [ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hcong : IsKreinCongruent K_w K_w C_w D := by
    refine ⟨X, ?_⟩
    rw [hKw_def, KreinSpace.adjoint_ofFundamentalSymmetry, hX_coe, adjoint_blockOp, adjoint_one,
      map_zero adjoint, hCw_def]
    ext x : 1
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext i
      simp [D, blockOp_apply]
    · ext j
      fin_cases j
      have h1 : (B.adjoint (B x.snd)).ofLp 0 = x.snd.ofLp 0 := by
        have h := DFunLike.congr_fun hB_adj_B x.snd
        exact congrArg (fun z : H₂ ↦ z.ofLp 0) h
      simp [D, blockOp_apply, h1, two_smul, adjoint_one]
  have hinner_D : ∀ f : WithLp 2 (H₁ × H₂),
      (K_w.inner (D f) f).re = ‖f.fst‖ ^ 2 - 2 * ‖f.snd‖ ^ 2 := by
    intro f
    rw [hKw_def, KreinSpace.ofFundamentalSymmetry_inner_apply]
    have hJ_Df : blockOp (1 : H₁ →L[ℂ] H₁) 0 0 (-1 : H₂ →L[ℂ] H₂) (D f) =
        WithLp.toLp 2 (f.fst, -((2 : ℂ) • f.snd)) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_ <;> (ext i; simp [D, blockOp_apply])
    rw [hJ_Df, WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_neg_left, inner_smul_left, Complex.conj_ofNat,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_ofNat (K := ℂ), ← RCLike.ofReal_mul, ← RCLike.ofReal_neg,
      ← RCLike.ofReal_add, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    ring
  let A_w := K_w.associatedHilbertSpace
  have hsubdim_M : ∀ (M : Submodule ℂ (WithLp 2 (H₁ × H₂)))
      (hM : IsClosed (M : Set (WithLp 2 (H₁ × H₂)))),
      let _instM : CompleteSpace M := hM.completeSpace_coe
      K_w.subspaceDim M hM = InnerProductSpace.hilbertDim ℂ M := fun M hM ↦ by
    let _instM : CompleteSpace M := hM.completeSpace_coe
    have hMapClosed :
        IsClosed ((M.map A_w.toCarrier.toLinearMap : Submodule ℂ A_w.Carrier) : Set A_w.Carrier) :=
      A_w.toCarrier.toHomeomorph.isClosed_image.mpr hM
    let _instMap : CompleteSpace (M.map A_w.toCarrier.toLinearMap) := hMapClosed.completeSpace_coe
    rw [K_w.subspaceDim_eq_hilbertDim_map A_w M hM]
    exact (submoduleMapEquivL A_w.toCarrier M).symm.hilbertDim_eq'
  have hD_pos : posHermitianIndex K_w D = 2 := by
    refine le_antisymm ?_ ?_
    · refine posHermitianIndex_le_of_forall fun M hM hMpos ↦ ?_
      let _instM : CompleteSpace M := hM.completeSpace_coe
      rw [hsubdim_M M hM, ← InnerProductSpace.hilbertDim_euclideanSpace_fin_two]
      let π₁ : M →L[ℂ] H₁ :=
        { toLinearMap :=
            { toFun := fun f ↦ f.1.fst
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := continuous_fst.comp
            ((WithLp.prod_continuous_ofLp 2 H₁ H₂).comp continuous_subtype_val) }
      refine π₁.hilbertDim_le_of_injective' fun f₁ f₂ hf ↦ ?_
      suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
      set f := f₁ - f₂
      have hfst0 : f.1.fst = 0 := by
        have h : π₁ f = 0 := by rw [map_sub, hf, sub_self]
        exact h
      have hre : (K_w.inner (D f.1) f.1).re ≤ 0 := by
        rw [hinner_D, hfst0, norm_zero]
        nlinarith [sq_nonneg ‖f.1.snd‖]
      exact Subtype.ext (hMpos.eq_zero_of_re_nonpos f.2 hre)
    · let M_pos : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
        { carrier := { x | x.snd = 0 }
          add_mem' := fun {x y} hx hy ↦ by
            change x.snd + y.snd = 0; rw [hx, hy, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {x} hx ↦ by
            change c • x.snd = 0; rw [hx, smul_zero] }
      have hM_pos_closed : IsClosed (M_pos : Set (WithLp 2 (H₁ × H₂))) :=
        isClosed_eq (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂))
          continuous_const
      have hM_pos_pos : IsCStrictlyPos K_w D M_pos := by
        intro f hf hfne
        have hsnd0 : f.snd = 0 := hf
        have hfst_ne : f.fst ≠ 0 := fun hfst0 ↦ hfne
          (WithLp.ofLp_injective 2 (Prod.ext hfst0 hsnd0))
        rw [hinner_D, hsnd0, norm_zero]
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hfst_ne)]
      let _instM_pos : CompleteSpace M_pos := hM_pos_closed.completeSpace_coe
      let e_pos : H₁ ≃ₗᵢ[ℂ] M_pos :=
        { toLinearEquiv :=
            { toFun := fun x ↦ ⟨WithLp.toLp 2 (x, 0), rfl⟩
              invFun := fun y ↦ y.1.fst
              left_inv := fun _ ↦ rfl
              right_inv := fun y ↦ Subtype.ext
                (WithLp.ofLp_injective 2 (Prod.ext rfl y.2.symm))
              map_add' := fun _ _ ↦ Subtype.ext
                (WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero 0).symm))
              map_smul' := fun c _ ↦ Subtype.ext
                (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm)) }
          norm_map' := fun x ↦ by
            refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
            change ‖WithLp.toLp 2 (x, (0 : H₂))‖ ^ 2 = ‖x‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp }
      have hdim_pos : K_w.subspaceDim M_pos hM_pos_closed = 2 := by
        rw [hsubdim_M M_pos hM_pos_closed, ← e_pos.hilbertDim_eq',
          InnerProductSpace.hilbertDim_euclideanSpace_fin_two]
      exact hdim_pos ▸ subspaceDim_le_posHermitianIndex hM_pos_closed hM_pos_pos
  have hD_neg : negHermitianIndex K_w D = 1 := by
    refine le_antisymm ?_ ?_
    · refine negHermitianIndex_le_of_forall fun M hM hMneg ↦ ?_
      let _instM : CompleteSpace M := hM.completeSpace_coe
      have hdimH₂ : InnerProductSpace.hilbertDim ℂ H₂ = 1 := by
        rw [InnerProductSpace.hilbertDim_eq_finrank, finrank_euclideanSpace_fin]; norm_num
      rw [hsubdim_M M hM, ← hdimH₂]
      let π₂ : M →L[ℂ] H₂ :=
        { toLinearMap :=
            { toFun := fun f ↦ f.1.snd
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          cont := continuous_snd.comp
            ((WithLp.prod_continuous_ofLp 2 H₁ H₂).comp continuous_subtype_val) }
      refine π₂.hilbertDim_le_of_injective' fun f₁ f₂ hf ↦ ?_
      suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
      set f := f₁ - f₂
      have hsnd0 : f.1.snd = 0 := by
        have h : π₂ f = 0 := by rw [map_sub, hf, sub_self]
        exact h
      have hre : 0 ≤ (K_w.inner (D f.1) f.1).re := by
        rw [hinner_D, hsnd0, norm_zero]
        nlinarith [sq_nonneg ‖f.1.fst‖]
      exact Subtype.ext (hMneg.eq_zero_of_re_nonneg f.2 hre)
    · let M_neg : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
        { carrier := { x | x.fst = 0 }
          add_mem' := fun {x y} hx hy ↦ by
            change x.fst + y.fst = 0; rw [hx, hy, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {x} hx ↦ by
            change c • x.fst = 0; rw [hx, smul_zero] }
      have hM_neg_closed : IsClosed (M_neg : Set (WithLp 2 (H₁ × H₂))) :=
        isClosed_eq (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂))
          continuous_const
      have hM_neg_neg : IsCStrictlyNeg K_w D M_neg := by
        intro f hf hfne
        have hfst0 : f.fst = 0 := hf
        have hsnd_ne : f.snd ≠ 0 := fun hsnd0 ↦ hfne
          (WithLp.ofLp_injective 2 (Prod.ext hfst0 hsnd0))
        rw [hinner_D, hfst0, norm_zero]
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hsnd_ne)]
      let _instM_neg : CompleteSpace M_neg := hM_neg_closed.completeSpace_coe
      let e_neg : H₂ ≃ₗᵢ[ℂ] M_neg :=
        { toLinearEquiv :=
            { toFun := fun y ↦ ⟨WithLp.toLp 2 (0, y), rfl⟩
              invFun := fun x ↦ x.1.snd
              left_inv := fun _ ↦ rfl
              right_inv := fun x ↦ Subtype.ext
                (WithLp.ofLp_injective 2 (Prod.ext x.2.symm rfl))
              map_add' := fun _ _ ↦ Subtype.ext
                (WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl))
              map_smul' := fun c _ ↦ Subtype.ext
                (WithLp.ofLp_injective 2 (Prod.ext (smul_zero c).symm rfl)) }
          norm_map' := fun y ↦ by
            refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
            change ‖WithLp.toLp 2 ((0 : H₁), y)‖ ^ 2 = ‖y‖ ^ 2
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp }
      have hdim_neg : K_w.subspaceDim M_neg hM_neg_closed = 1 := by
        rw [hsubdim_M M_neg hM_neg_closed, ← e_neg.hilbertDim_eq',
          InnerProductSpace.hilbertDim_eq_finrank, finrank_euclideanSpace_fin]
        norm_num
      exact hdim_neg ▸ subspaceDim_le_negHermitianIndex hM_neg_closed hM_neg_neg
  have hpos_Cw : posHermitianIndex K_w C_w = 2 := hcong.posHermitianIndex_eq'.trans hD_pos
  have hneg_Cw : negHermitianIndex K_w C_w = 1 := hcong.negHermitianIndex_eq'.trans hD_neg
  refine ⟨hpos_Cw, hneg_Cw, ?_⟩
  exact (exists_bognarKramliFactorization_iff' K_w K_w
    KreinSpace.isSelfAdjoint_indefiniteWitnessOperator).mpr
    ⟨KreinSpace.posIndex_indefiniteWitnessKreinSpace.trans hpos_Cw.symm,
     KreinSpace.negIndex_indefiniteWitnessKreinSpace.trans hneg_Cw.symm⟩

end Witness

end Papers.arxiv_2601_22366
