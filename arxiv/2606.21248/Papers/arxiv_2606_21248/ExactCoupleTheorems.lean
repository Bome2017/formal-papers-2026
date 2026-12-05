module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kopylov, Max Zinchenko, "Some
   remarks about integral categories", arXiv:2606.21248, https://arxiv.org/abs/2606.21248, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.08.014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import PaperLib.CategoryTheory.Abelian.Preabelian.Exactness
public import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
public import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness
public import Papers.arxiv_2606_21248.ExactCoupleDefs
public import Papers.arxiv_2606_21248.IntegralityCriteria

/-!
# Derivation Theorems for Exact Couples (Theorems 4.1, 4.3, 4.4 and Lemma 4.5)

This module formalizes Lemma 4.5, Theorem 4.1,
Theorem 4.3, and Theorem 4.4 of Section 4
of *Some Remarks about Integral Categories* (`arXiv:2606.21248`,
`integral_cat.tex`, lines 248–349) under standard Lean axioms.

## Main declarations

- `lemma_4_5_left`, `lemma_4_5_right`: Lemma 4.5 (`\label{second}`, `[KW2, Lemmas 3 and 4]`).
- `ExactCouple.leftDerived`, `ExactCouple.rightDerived`, `thm_4_1`: Theorem 4.1 (`\label{THM-1}`,
  `[KW2, Theorem 1]`).
- `ExactCouple.leftDerivedOfIntegral`, `ExactCouple.rightDerivedOfIntegral`, `thm_4_3`:
  Theorem 4.3.
- `ExactCouple.derivedComparisonIso`, `thm_4_4`: Theorem 4.4.

## Formalization Notes

None.
-/

universe v u

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory.Preabelian Opposite

namespace Papers.arxiv_2606_21248

public section

noncomputable section

/-! ### Lemma 4.5 (`\label{second}`, `[KW2, Lemmas 3 and 4]`) -/

section Lemma45

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- First part of Lemma 4.5 (`\label{second}`, `[KW2, Lemma 3]`): in a left semi-abelian category,
if `α` is a cokernel of `β` and `im β = ker (α ≫ ρ)`, then `ρ` is a monomorphism. -/
theorem lemma_4_5_left [IsLeftSemiAbelian 𝒜] {X Y Z W : 𝒜}
    {β : X ⟶ Y} {α : Y ⟶ Z} {ρ : Z ⟶ W}
    (w : β ≫ α = 0) (hα : IsColimit (CokernelCofork.ofπ α w))
    (hex : IsPreabelianExact β (α ≫ ρ)) :
    Mono ρ :=
  mono_of_isColimit_cokernel_of_isPreabelianExact w hα hex

/-- Second part of Lemma 4.5 (`\label{second}`, `[KW2, Lemma 4]`): in a right semi-abelian
category, if `coim α = cok (β ≫ ρ)` and `ρ` is a kernel, then `im β = ker (ρ ≫ α)`. -/
theorem lemma_4_5_right [IsRightSemiAbelian 𝒜] {X Y Z W : 𝒜}
    {β : X ⟶ Y} {ρ : Y ⟶ Z} {α : Z ⟶ W}
    (hρ : Nonempty (NormalMono ρ)) (hco : IsPreabelianCoexact (β ≫ ρ) α) :
    IsPreabelianExact β (ρ ≫ α) :=
  isPreabelianExact_of_isPreabelianCoexact_comp_normalMono hρ hco

end Lemma45

/-! ### Auxiliary exactness transport lemmas -/

section TransportHelpers

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- Exactness is invariant under post-composition of the second morphism with a monomorphism. -/
theorem isPreabelianExact_comp_mono_iff {X Y Z W : 𝒜} (f : X ⟶ Y) (g : Y ⟶ Z)
    (m : Z ⟶ W) [Mono m] :
    IsPreabelianExact f (g ≫ m) ↔ IsPreabelianExact f g := by
  simp only [isPreabelianExact_iff]
  constructor
  · rintro ⟨w, ⟨hlim⟩⟩
    have wg : Abelian.image.ι f ≫ g = 0 := by
      apply (cancel_mono m).mp
      simpa [Category.assoc] using w
    refine ⟨wg, ⟨KernelFork.IsLimit.ofι _ _
      (fun {T} u hu ↦ hlim.lift (KernelFork.ofι u (by rw [reassoc_of% hu, zero_comp])))
      (fun {T} u hu ↦ hlim.fac _ WalkingParallelPair.zero)
      (fun {T} u hu k hk ↦ hlim.uniq (KernelFork.ofι u (by rw [reassoc_of% hu, zero_comp])) k
        (fun j ↦ by
          cases j with
          | zero => exact hk
          | one =>
            dsimp [KernelFork.ofι]
            rw [← Category.assoc, hk]))⟩⟩
  · rintro ⟨w, ⟨hlim⟩⟩
    refine ⟨by rw [reassoc_of% w, zero_comp], ⟨KernelFork.IsLimit.ofι _ _
      (fun {T} u hu ↦ hlim.lift (KernelFork.ofι u ((cancel_mono m).mp (by
        simpa [Category.assoc] using hu))))
      (fun {T} u hu ↦ hlim.fac _ WalkingParallelPair.zero)
      (fun {T} u hu k hk ↦ hlim.uniq
        (KernelFork.ofι u ((cancel_mono m).mp (by simpa [Category.assoc] using hu))) k
        (fun j ↦ by
          cases j with
          | zero => exact hk
          | one =>
            dsimp [KernelFork.ofι]
            rw [← Category.assoc, hk]))⟩⟩

/-- Coexactness is invariant under pre-composition of the first morphism with an epimorphism. -/
theorem isPreabelianCoexact_epi_comp_iff {W X Y Z : 𝒜} (e : W ⟶ X) [Epi e]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPreabelianCoexact (e ≫ f) g ↔ IsPreabelianCoexact f g := by
  rw [← isPreabelianExact_op_iff_isPreabelianCoexact,
    ← isPreabelianExact_op_iff_isPreabelianCoexact, op_comp]
  exact isPreabelianExact_comp_mono_iff g.op f.op e.op

private lemma isPreabelianExact_of_middle_iso {X Y Y' Z : 𝒜}
    {f : X ⟶ Y} {g : Y ⟶ Z} (eY : Y ≅ Y')
    (hex : IsPreabelianExact f g) : IsPreabelianExact (f ≫ eY.hom) (eY.inv ≫ g) := by
  obtain ⟨w, ⟨hlim⟩⟩ := (isPreabelianExact_iff f g).mp hex
  have hc : IsColimit (CokernelCofork.ofπ (f := f ≫ eY.hom) (eY.inv ≫ cokernel.π f)
      (by simp)) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {W} u hu ↦ cokernel.desc f (eY.hom ≫ u) (by simpa [Category.assoc] using hu))
      (fun {W} u hu ↦ by rw [Category.assoc, cokernel.π_desc, Iso.inv_hom_id_assoc])
      (fun {W} u hu m hm ↦ by
        rw [← cancel_epi (cokernel.π f), cokernel.π_desc, ← cancel_epi eY.inv,
          ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        exact hm)
  let eC : cokernel (f ≫ eY.hom) ≅ cokernel f :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc
  have heC : cokernel.π (f ≫ eY.hom) ≫ eC.hom = eY.inv ≫ cokernel.π f :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hc WalkingParallelPair.one
  have him : IsLimit (KernelFork.ofι (f := cokernel.π (f ≫ eY.hom))
      (Abelian.image.ι f ≫ eY.hom) (by
        rw [← cancel_mono eC.hom, zero_comp, Category.assoc, Category.assoc, heC,
          Iso.hom_inv_id_assoc, kernel.condition])) :=
    KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ kernel.lift (cokernel.π f) (u ≫ eY.inv) (by
        rw [Category.assoc, ← heC, reassoc_of% hu, zero_comp]))
      (fun {W} u hu ↦ by
        rw [← Category.assoc, kernel.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun {W} u hu m hm ↦ by
        rw [← cancel_mono (Abelian.image.ι f), kernel.lift_ι, ← cancel_mono eY.hom,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hm)
  let eI : Abelian.image (f ≫ eY.hom) ≅ Abelian.image f :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) him
  have heI : eI.hom ≫ Abelian.image.ι f ≫ eY.hom = Abelian.image.ι (f ≫ eY.hom) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) him WalkingParallelPair.zero
  rw [isPreabelianExact_iff]
  refine ⟨by rw [← heI, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, w, comp_zero],
    ⟨KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ hlim.lift (KernelFork.ofι (u ≫ eY.inv) (by
        simpa [Category.assoc] using hu)) ≫ eI.inv)
      (fun {W} u hu ↦ by
        rw [Category.assoc, ← heI, Iso.inv_hom_id_assoc, ← Category.assoc]
        have hfac := hlim.fac (KernelFork.ofι (u ≫ eY.inv) (by simpa [Category.assoc] using hu))
          WalkingParallelPair.zero
        dsimp at hfac
        rw [hfac, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun {W} u hu m hm ↦ by
        rw [← cancel_mono eI.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact hlim.uniq (KernelFork.ofι (u ≫ eY.inv) (by simpa [Category.assoc] using hu))
          (m ≫ eI.hom) (fun j ↦ by
            cases j with
            | zero =>
              dsimp
              rw [← cancel_mono eY.hom, Category.assoc, Category.assoc, Category.assoc u,
                Iso.inv_hom_id, Category.comp_id, heI, hm]
            | one =>
              dsimp [KernelFork.ofι]
              rw [Category.assoc, w, comp_zero, Category.assoc, hu, comp_zero]))⟩⟩

/-- Exactness is invariant under isomorphisms of composable pairs. -/
theorem isPreabelianExact_of_iso {X Y Z X' Y' Z' : 𝒜}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (hf : f ≫ eY.hom = eX.hom ≫ f') (hg : g ≫ eZ.hom = eY.hom ≫ g')
    (hex : IsPreabelianExact f g) : IsPreabelianExact f' g' := by
  have h1 : IsPreabelianExact (f ≫ eY.hom) (eY.inv ≫ g) :=
    isPreabelianExact_of_middle_iso eY hex
  have h2 : IsPreabelianExact (eX.hom ≫ f') (eY.inv ≫ g ≫ eZ.hom) := by
    rw [← hf, ← Category.assoc]
    exact (isPreabelianExact_comp_mono_iff (f ≫ eY.hom) (eY.inv ≫ g) eZ.hom).mpr h1
  have h3 : eY.inv ≫ g ≫ eZ.hom = g' := by rw [hg, Iso.inv_hom_id_assoc]
  rw [h3] at h2
  exact (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr <|
    (isPreabelianCoexact_epi_comp_iff eX.hom f' g').mp <|
      (isPreabelianExact_iff_isPreabelianCoexact _ _).mp h2

end TransportHelpers

/-! ### Exactness of the Eckmann–Hilton derived diagrams (Theorems 4.1 & 4.3) -/

namespace ExactCouple

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- Exactness of `(β', γ')` in a right semi-abelian category. -/
theorem exact_β'_γ' [IsRightSemiAbelian 𝒜] (c : ExactCouple 𝒜) :
    IsPreabelianExact c.β' c.γ' := by
  have h1 : IsPreabelianExact c.β' (c.ρ' ≫ c.γ) :=
    lemma_4_5_right c.nonempty_normalMono_ρ' (by simpa [c.β'_comp_ρ'] using c.coexact_βγ)
  rw [c.ρ'_comp_γ] at h1
  exact (isPreabelianExact_comp_mono_iff c.β' c.γ' c.ρ).mp h1

/-- Exactness of `(β₁⁻, γ₁⁻)` in a semi-abelian category whenever `α` is strict. -/
theorem exact_β₁Left_γ₁Left [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsPreabelianExact c.β₁Left c.γ₁Left := by
  rw [isPreabelianExact_iff_isPreabelianCoexact]
  have hco' : IsPreabelianCoexact c.β' c.γ' :=
    (isPreabelianExact_iff_isPreabelianCoexact _ _).mp c.exact_β'_γ'
  obtain ⟨e1, he1⟩ := (isPreabelianCoexact_iff_exists_iso c.β' c.γ').mp hco'
  let e2 : cokernel c.β' ≅ cokernel c.β₁Left := cokernelIsoOfIsPushout c.isPushout_left.flip
  have he2 : cokernel.π c.β' ≫ e2.hom = c.σ' ≫ cokernel.π c.β₁Left :=
    π_comp_cokernelIsoOfIsPushout_hom c.isPushout_left.flip
  let e3 : Abelian.coimage (c.σ' ≫ c.γ₁Left) ≅ Abelian.coimage c.γ₁Left :=
    coimageNormalEpiCompIso (c.nonempty_normalEpi_σ' hα) c.γ₁Left
  have he3 : Abelian.coimage.π (c.σ' ≫ c.γ₁Left) ≫ e3.hom = c.σ' ≫ Abelian.coimage.π c.γ₁Left :=
    coimage_π_comp_coimageNormalEpiCompIso_hom (c.nonempty_normalEpi_σ' hα) c.γ₁Left
  let e3' : Abelian.coimage c.γ' ≅ Abelian.coimage c.γ₁Left :=
    eqToIso (congrArg (fun f : c.Eρ ⟶ c.D₁ ↦ Abelian.coimage f) c.σ'_comp_γ₁Left.symm) ≪≫ e3
  have he3' : Abelian.coimage.π c.γ' ≫ e3'.hom = c.σ' ≫ Abelian.coimage.π c.γ₁Left := by
    have hpi : ∀ {f g : c.Eρ ⟶ c.D₁} (h : f = g),
        Abelian.coimage.π f ≫ (eqToIso (congrArg (fun t : c.Eρ ⟶ c.D₁ ↦ Abelian.coimage t) h)).hom =
          Abelian.coimage.π g := by
      rintro f _ rfl; simp
    rw [Iso.trans_hom, reassoc_of% (hpi c.σ'_comp_γ₁Left.symm), he3]
  have : Epi c.σ' := c.epi_σ' hα
  rw [isPreabelianCoexact_iff_exists_iso]
  refine ⟨e2.symm ≪≫ e1 ≪≫ e3', ?_⟩
  rw [← cancel_epi c.σ', ← Category.assoc, ← he2, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% he1, he3']

/-- `ρ` is a kernel of `β'`. -/
def isLimitKernelFork_ρ_β' (c : ExactCouple 𝒜) :
    IsLimit (KernelFork.ofι (f := c.β') c.ρ (by
      apply (cancel_mono c.ρ').mp
      rw [Category.assoc, c.β'_comp_ρ', c.ρ_comp_β, zero_comp])) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} u hu ↦ c.isLimitKernelFork_ρ.lift
      (KernelFork.ofι u (by rw [← c.β'_comp_ρ', reassoc_of% hu, zero_comp])))
    (fun {W} u hu ↦ c.isLimitKernelFork_ρ.fac _ WalkingParallelPair.zero)
    (fun {W} u hu m hm ↦ c.isLimitKernelFork_ρ.uniq
      (KernelFork.ofι u (by rw [← c.β'_comp_ρ', reassoc_of% hu, zero_comp])) m (fun j ↦ by
        cases j with
        | zero => exact hm
        | one =>
          dsimp [KernelFork.ofι]
          rw [← Category.assoc, hm]))

/-- Canonical isomorphism `D₁ ≅ kernel c.β'` identifying `ρ` with `kernel.ι c.β'`. -/
def D₁IsoKernelβ' (c : ExactCouple 𝒜) : c.D₁ ≅ kernel c.β' :=
  IsLimit.conePointUniqueUpToIso c.isLimitKernelFork_ρ_β' (limit.isLimit _)

/-- Compatibility of `D₁IsoKernelβ'` with `ρ` and `kernel.ι c.β'`. -/
@[reassoc (attr := simp)]
theorem D₁IsoKernelβ'_hom_comp_ι (c : ExactCouple 𝒜) :
    c.D₁IsoKernelβ'.hom ≫ kernel.ι c.β' = c.ρ :=
  IsLimit.conePointUniqueUpToIso_hom_comp c.isLimitKernelFork_ρ_β' (limit.isLimit _)
    WalkingParallelPair.zero

/-- In a right semi-abelian category, if `β` is strict then `β'` is strict. -/
theorem isStrictMorphism_β' [IsRightSemiAbelian 𝒜] (c : ExactCouple 𝒜)
    (hβ : IsStrictMorphism c.β) : IsStrictMorphism c.β' :=
  IsStrictMorphism.of_comp_normalMono c.nonempty_normalMono_ρ' (by simpa [c.β'_comp_ρ'] using hβ)

/-- Exactness of `(α₁, β₁⁻)` in a semi-abelian category when `α` and `β` are strict. -/
theorem exact_α₁_β₁Left_of_isStrictMorphism [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜)
    (hβ : IsStrictMorphism c.β) :
    IsPreabelianExact c.α₁ c.β₁Left := by
  have hβ' : IsStrictMorphism c.β' := c.isStrictMorphism_β' hβ
  have : IsIso (Abelian.coimageImageComparison c.β') := (isStrictMorphism_iff c.β').mp hβ'
  let p : c.D ⟶ Abelian.coimage c.β' := Abelian.coimage.π c.β'
  let i : Abelian.coimage c.β' ⟶ c.Eρ :=
    Abelian.coimageImageComparison c.β' ≫ Abelian.image.ι c.β'
  have hfac : p ≫ i = c.β' := Abelian.coimage_image_factorisation c.β'
  have hp_colim : IsColimit (CokernelCofork.ofπ (f := c.ρ) p (by
      rw [← c.D₁IsoKernelβ'_hom_comp_ι, Category.assoc, cokernel.condition, comp_zero])) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {W} u hu ↦ cokernel.desc (kernel.ι c.β') u (by
        rw [← cancel_epi c.D₁IsoKernelβ'.hom, ← Category.assoc, c.D₁IsoKernelβ'_hom_comp_ι,
          hu, comp_zero]))
      (fun {W} u hu ↦ cokernel.π_desc _ _ _)
      (fun {W} u hu m hm ↦ by rw [← cancel_epi p, cokernel.π_desc, hm])
  have hi_nm : Nonempty (NormalMono i) := by
    let nm := normalMonoImageIota c.β'
    refine ⟨{ Z := nm.Z, g := nm.g, w := by simp [i, nm.w], isLimit := ?_ }⟩
    exact KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ nm.isLimit.lift (KernelFork.ofι u hu) ≫
        inv (Abelian.coimageImageComparison c.β'))
      (fun {W} u hu ↦ by
        rw [Category.assoc, IsIso.inv_hom_id_assoc]
        exact nm.isLimit.fac (KernelFork.ofι u hu) WalkingParallelPair.zero)
      (fun {W} u hu m hm ↦ by
        rw [← cancel_mono (Abelian.coimageImageComparison c.β'), Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
        exact nm.isLimit.uniq (KernelFork.ofι u hu) (m ≫ Abelian.coimageImageComparison c.β')
          (fun j ↦ by
            cases j with
            | zero => simpa [i, Category.assoc] using hm
            | one =>
              dsimp [KernelFork.ofι]
              rw [Category.assoc, nm.w, comp_zero, hu, comp_zero]))
  let B' : 𝒜 := pushout p c.σ
  let σI : Abelian.coimage c.β' ⟶ B' := pushout.inl p c.σ
  let p₁ : c.D₁ ⟶ B' := pushout.inr p c.σ
  have sq₁ : IsPushout p c.σ σI p₁ := IsPushout.of_hasPushout p c.σ
  let i₁ : B' ⟶ c.E₁Left := pushout.desc (i ≫ c.σ') c.β₁Left (by
    rw [← Category.assoc, hfac, c.σ_comp_β₁Left])
  have hσI : σI ≫ i₁ = i ≫ c.σ' := pushout.inl_desc _ _ _
  have hp₁i₁ : p₁ ≫ i₁ = c.β₁Left := pushout.inr_desc _ _ _
  have sq_outer : IsPushout (p ≫ i) c.σ c.σ' (p₁ ≫ i₁) := by
    simpa only [hfac, hp₁i₁] using c.isPushout_left.flip
  have sq₂ : IsPushout i σI c.σ' i₁ := IsPushout.of_left sq_outer hσI.symm sq₁
  have : Mono i₁ := IsRightSemiAbelian.mono_of_isPushout_of_normalMono sq₂ hi_nm
  have hp₁_colim : IsColimit (CokernelCofork.ofπ (f := c.ρ ≫ c.σ) p₁ (by
      rw [Category.assoc, ← sq₁.w, ← Category.assoc,
        ← c.D₁IsoKernelβ'_hom_comp_ι, Category.assoc, Category.assoc,
        ← Category.assoc (kernel.ι c.β'), cokernel.condition, zero_comp, comp_zero])) :=
    isColimitCokernelCoforkInrOfIsPushout sq₁
      (by rw [← c.D₁IsoKernelβ'_hom_comp_ι, Category.assoc, cokernel.condition, comp_zero])
      hp_colim
  rw [c.α₁_def]
  exact (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr
    (isPreabelianCoexact_of_cokernel_comp_mono p₁ i₁ _ hp₁_colim hp₁i₁)

/-- Exactness of `(α₁, β₁⁻)` in an integral category (for arbitrary `β`, `γ`). -/
theorem exact_α₁_β₁Left_of_isIntegral [IsIntegral 𝒜] (c : ExactCouple 𝒜) :
    IsPreabelianExact c.α₁ c.β₁Left := by
  have : IsSemiAbelian 𝒜 := isSemiAbelian_of_isIntegral
  have : Epi (kernelMapOfCommSq c.isPushout_left.flip.w) :=
    epi_kernelMapOfCommSq_of_isPushout c.isPushout_left.flip
  have hfac : (c.D₁IsoKernelβ'.hom ≫ kernelMapOfCommSq c.isPushout_left.flip.w) ≫
      kernel.ι c.β₁Left = c.α₁ := by
    rw [Category.assoc, kernelMapOfCommSq_comp_ι, c.D₁IsoKernelβ'_hom_comp_ι_assoc, c.α₁_def]
  have : Epi (c.D₁IsoKernelβ'.hom ≫ kernelMapOfCommSq c.isPushout_left.flip.w) := epi_comp _ _
  exact isPreabelianExact_of_epi_comp_kernel
    (c.D₁IsoKernelβ'.hom ≫ kernelMapOfCommSq c.isPushout_left.flip.w)
    (kernel.ι c.β₁Left) (kernel.condition c.β₁Left) (kernelIsKernel c.β₁Left) hfac

/-- Exactness of `(γ₁⁻, α₁)` from exactness of `(c.op.α₁, c.op.β₁Left)` in a semi-abelian
category. -/
theorem exact_γ₁Left_α₁_of_op [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α)
    (h : IsPreabelianExact c.op.α₁ c.op.β₁Left) :
    IsPreabelianExact c.γ₁Left c.α₁ := by
  have h1 : IsPreabelianExact c.α₁.op c.γ₁Right.op :=
    isPreabelianExact_of_iso (c.D₁OpIso hα) (c.D₁OpIso hα) (c.E₁LeftOpIso hα)
      (c.α₁_op_comp_D₁OpIso_hom hα) (c.β₁Left_op_comp_E₁LeftOpIso_hom hα) h
  have h2 : IsPreabelianCoexact c.γ₁Right c.α₁ :=
    (isPreabelianExact_op_iff_isPreabelianCoexact _ _).mp h1
  have : Epi c.derivedComparison := c.epi_derivedComparison hα
  have h3 : IsPreabelianCoexact (c.derivedComparison ≫ c.γ₁Right) c.α₁ :=
    (isPreabelianCoexact_epi_comp_iff c.derivedComparison c.γ₁Right c.α₁).mpr h2
  rw [c.derivedComparison_comp_γ₁_right] at h3
  exact (isPreabelianExact_iff_isPreabelianCoexact _ _).mpr h3

/-- Transport of left derived exactness of `c.op` to right derived exactness of `c`. -/
theorem exact_rightDerived_of_op (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α)
    (h1 : IsPreabelianExact c.op.α₁ c.op.β₁Left)
    (h2 : IsPreabelianExact c.op.β₁Left c.op.γ₁Left)
    (h3 : IsPreabelianExact c.op.γ₁Left c.op.α₁) :
    IsPreabelianExact c.α₁ c.β₁Right ∧
      IsPreabelianExact c.β₁Right c.γ₁Right ∧
      IsPreabelianExact c.γ₁Right c.α₁ := by
  have hγ₁α₁ : IsPreabelianExact c.γ₁Right c.α₁ :=
    (isPreabelianExact_op_iff _ _).mp <|
      isPreabelianExact_of_iso (c.D₁OpIso hα) (c.D₁OpIso hα) (c.E₁LeftOpIso hα)
        (c.α₁_op_comp_D₁OpIso_hom hα) (c.β₁Left_op_comp_E₁LeftOpIso_hom hα) h1
  have hβ₁γ₁ : IsPreabelianExact c.β₁Right c.γ₁Right :=
    (isPreabelianExact_op_iff _ _).mp <|
      isPreabelianExact_of_iso (c.D₁OpIso hα) (c.E₁LeftOpIso hα) (c.D₁OpIso hα)
        (c.β₁Left_op_comp_E₁LeftOpIso_hom hα) (c.E₁LeftOpIso_hom_comp_β₁Right_op hα).symm h2
  have hα₁β₁ : IsPreabelianExact c.α₁ c.β₁Right :=
    (isPreabelianExact_op_iff _ _).mp <|
      isPreabelianExact_of_iso (c.E₁LeftOpIso hα) (c.D₁OpIso hα) (c.D₁OpIso hα)
        (c.E₁LeftOpIso_hom_comp_β₁Right_op hα).symm (c.α₁_op_comp_D₁OpIso_hom hα) h3
  exact ⟨hα₁β₁, hβ₁γ₁, hγ₁α₁⟩

/-- The left derived exact couple in a semi-abelian category for strict `α`, `β`, `γ`. -/
abbrev leftDerived [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α)
    (hβ : IsStrictMorphism c.β) (hγ : IsStrictMorphism c.γ) : ExactCouple 𝒜 where
  D := c.D₁
  E := c.E₁Left
  α := c.α₁
  β := c.β₁Left
  γ := c.γ₁Left
  exact_αβ := c.exact_α₁_β₁Left_of_isStrictMorphism hβ
  exact_βγ := c.exact_β₁Left_γ₁Left hα
  exact_γα := c.exact_γ₁Left_α₁_of_op hα <|
    c.op.exact_α₁_β₁Left_of_isStrictMorphism ((isStrictMorphism_op_iff c.γ).mpr hγ)

/-- The right derived exact couple in a semi-abelian category for strict `α`, `β`, `γ`. -/
abbrev rightDerived [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α)
    (hβ : IsStrictMorphism c.β) (hγ : IsStrictMorphism c.γ) : ExactCouple 𝒜 where
  D := c.D₁
  E := c.E₁Right
  α := c.α₁
  β := c.β₁Right
  γ := c.γ₁Right
  exact_αβ :=
    let cOp := c.op.leftDerived ((isStrictMorphism_op_iff c.α).mpr hα)
      ((isStrictMorphism_op_iff c.γ).mpr hγ) ((isStrictMorphism_op_iff c.β).mpr hβ)
    (c.exact_rightDerived_of_op hα cOp.exact_αβ cOp.exact_βγ cOp.exact_γα).1
  exact_βγ :=
    let cOp := c.op.leftDerived ((isStrictMorphism_op_iff c.α).mpr hα)
      ((isStrictMorphism_op_iff c.γ).mpr hγ) ((isStrictMorphism_op_iff c.β).mpr hβ)
    (c.exact_rightDerived_of_op hα cOp.exact_αβ cOp.exact_βγ cOp.exact_γα).2.1
  exact_γα :=
    let cOp := c.op.leftDerived ((isStrictMorphism_op_iff c.α).mpr hα)
      ((isStrictMorphism_op_iff c.γ).mpr hγ) ((isStrictMorphism_op_iff c.β).mpr hβ)
    (c.exact_rightDerived_of_op hα cOp.exact_αβ cOp.exact_βγ cOp.exact_γα).2.2

/-- The left derived exact couple in an integral category for strict `α` and arbitrary `β`, `γ`. -/
abbrev leftDerivedOfIntegral [IsIntegral 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    ExactCouple 𝒜 where
  D := c.D₁
  E := c.E₁Left
  α := c.α₁
  β := c.β₁Left
  γ := c.γ₁Left
  exact_αβ := c.exact_α₁_β₁Left_of_isIntegral
  exact_βγ :=
    have : IsSemiAbelian 𝒜 := isSemiAbelian_of_isIntegral
    c.exact_β₁Left_γ₁Left hα
  exact_γα :=
    have : IsSemiAbelian 𝒜 := isSemiAbelian_of_isIntegral
    c.exact_γ₁Left_α₁_of_op hα c.op.exact_α₁_β₁Left_of_isIntegral

/-- The right derived exact couple in an integral category for strict `α` and arbitrary `β`,
`γ`. -/
abbrev rightDerivedOfIntegral [IsIntegral 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    ExactCouple 𝒜 where
  D := c.D₁
  E := c.E₁Right
  α := c.α₁
  β := c.β₁Right
  γ := c.γ₁Right
  exact_αβ :=
    let cOp := c.op.leftDerivedOfIntegral ((isStrictMorphism_op_iff c.α).mpr hα)
    (c.exact_rightDerived_of_op hα cOp.exact_αβ cOp.exact_βγ cOp.exact_γα).1
  exact_βγ :=
    let cOp := c.op.leftDerivedOfIntegral ((isStrictMorphism_op_iff c.α).mpr hα)
    (c.exact_rightDerived_of_op hα cOp.exact_αβ cOp.exact_βγ cOp.exact_γα).2.1
  exact_γα :=
    let cOp := c.op.leftDerivedOfIntegral ((isStrictMorphism_op_iff c.α).mpr hα)
    (c.exact_rightDerived_of_op hα cOp.exact_αβ cOp.exact_βγ cOp.exact_γα).2.2

/-- In a quasi-abelian category with strict `α`, the canonical comparison morphism
`c.derivedComparison : c.E₁Left ⟶ c.E₁Right` is an isomorphism. -/
def derivedComparisonIso [IsQuasiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.E₁Left ≅ c.E₁Right :=
  have : IsSemiAbelian 𝒜 := isSemiAbelian_of_isQuasiAbelian
  have : IsIso c.derivedComparison :=
    c.isIso_derivedComparison_of_isSemiStable hα <|
      Or.inl <| IsSemiStableKernel.of_isRightQuasiAbelian
        ⟨{ Z := c.E, g := c.diff, w := kernel.condition c.diff,
           isLimit := kernelIsKernel c.diff }⟩
  asIso c.derivedComparison

/-- The underlying morphism of `derivedComparisonIso` is `c.derivedComparison`. -/
@[simp]
theorem derivedComparisonIso_hom [IsQuasiAbelian 𝒜] (c : ExactCouple 𝒜)
    (hα : IsStrictMorphism c.α) :
    (c.derivedComparisonIso hα).hom = c.derivedComparison := by rfl

end ExactCouple

/-! ### Main Statements of Theorems 4.1, 4.3, and 4.4 -/

section MainTheorems134

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- **Theorem 4.1 (`\label{THM-1}`, `[KW2, Theorem 1]`)**:
In a semi-abelian category, for an exact couple with strict `α`, `β`, `γ`:
(i) both Eckmann–Hilton derived diagrams are exact couples;
(ii) `E₁⁻ ≅ H⁻(E, ∂)` and `E₁⁺ ≅ H⁺(E, ∂)`;
(iii) the canonical comparison `ω : E₁⁻ ⟶ E₁⁺` is a bimorphism satisfying `β₁⁻ ≫ ω = β₁⁺`,
`ω ≫ γ₁⁺ = γ₁⁻`, and the cohomological identity `(cok θ) ≫ ω' ≫ (ker τ) = (ker ∂) ≫ (cok ∂)`,
is uniquely determined by that identity, and is an isomorphism if `ker ∂` or `cok ∂` is
semi-stable. -/
theorem thm_4_1 [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜)
    (hα : IsStrictMorphism c.α) (hβ : IsStrictMorphism c.β) (hγ : IsStrictMorphism c.γ) :
    (IsPreabelianExact c.α₁ c.β₁Left ∧
      IsPreabelianExact c.β₁Left c.γ₁Left ∧
      IsPreabelianExact c.γ₁Left c.α₁) ∧
    (IsPreabelianExact c.α₁ c.β₁Right ∧
      IsPreabelianExact c.β₁Right c.γ₁Right ∧
      IsPreabelianExact c.γ₁Right c.α₁) ∧
    (Nonempty (c.E₁Left ≅ leftCohomology c.diff c.diff_comp_diff) ∧
      Nonempty (c.E₁Right ≅ rightCohomology c.diff c.diff_comp_diff)) ∧
    (Mono c.derivedComparison ∧ Epi c.derivedComparison ∧
      c.β₁Left ≫ c.derivedComparison = c.β₁Right ∧
      c.derivedComparison ≫ c.γ₁Right = c.γ₁Left ∧
      cokernel.π (imageToKernel c.diff c.diff_comp_diff) ≫
        ((c.leftDerivedObjIsoCohomology hα).inv ≫ c.derivedComparison ≫
          (c.rightDerivedObjIsoCohomology hα).hom) ≫
        kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) =
        kernel.ι c.diff ≫ cokernel.π c.diff ∧
      (∀ ω' : c.E₁Left ⟶ c.E₁Right,
        cokernel.π (imageToKernel c.diff c.diff_comp_diff) ≫
          ((c.leftDerivedObjIsoCohomology hα).inv ≫ ω' ≫
            (c.rightDerivedObjIsoCohomology hα).hom) ≫
          kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) =
          kernel.ι c.diff ≫ cokernel.π c.diff →
        ω' = c.derivedComparison) ∧
      ((IsSemiStableKernel (kernel.ι c.diff) ∨ IsSemiStableCokernel (cokernel.π c.diff)) →
        IsIso c.derivedComparison)) := by
  let cL := c.leftDerived hα hβ hγ
  let cR := c.rightDerived hα hβ hγ
  refine ⟨⟨cL.exact_αβ, cL.exact_βγ, cL.exact_γα⟩,
    ⟨cR.exact_αβ, cR.exact_βγ, cR.exact_γα⟩,
    ⟨⟨c.leftDerivedObjIsoCohomology hα⟩, ⟨c.rightDerivedObjIsoCohomology hα⟩⟩,
    c.mono_derivedComparison hα, c.epi_derivedComparison hα,
    c.β₁_left_comp_derivedComparison, c.derivedComparison_comp_γ₁_right,
    c.π_comp_derivedComparison_comp_ι hα, ?_, c.isIso_derivedComparison_of_isSemiStable hα⟩
  intro ω' hω'
  have h1 := cohomologyComparison_unique c.diff c.diff_comp_diff hω'
  rw [← c.derivedComparison_eq_cohomologyComparison hα] at h1
  have h2 := congrArg (fun f ↦ (c.leftDerivedObjIsoCohomology hα).hom ≫ f ≫
    (c.rightDerivedObjIsoCohomology hα).inv) h1
  simpa [Category.assoc] using h2

/-- **Theorem 4.3**:
In an integral category, the full conclusion of Theorem 4.1 remains valid for strict `α` and
arbitrary (not necessarily strict) morphisms `β` and `γ`. -/
theorem thm_4_3 [IsIntegral 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    let : IsSemiAbelian 𝒜 := isSemiAbelian_of_isIntegral
    (IsPreabelianExact c.α₁ c.β₁Left ∧
      IsPreabelianExact c.β₁Left c.γ₁Left ∧
      IsPreabelianExact c.γ₁Left c.α₁) ∧
    (IsPreabelianExact c.α₁ c.β₁Right ∧
      IsPreabelianExact c.β₁Right c.γ₁Right ∧
      IsPreabelianExact c.γ₁Right c.α₁) ∧
    (Nonempty (c.E₁Left ≅ leftCohomology c.diff c.diff_comp_diff) ∧
      Nonempty (c.E₁Right ≅ rightCohomology c.diff c.diff_comp_diff)) ∧
    (Mono c.derivedComparison ∧ Epi c.derivedComparison ∧
      c.β₁Left ≫ c.derivedComparison = c.β₁Right ∧
      c.derivedComparison ≫ c.γ₁Right = c.γ₁Left ∧
      cokernel.π (imageToKernel c.diff c.diff_comp_diff) ≫
        ((c.leftDerivedObjIsoCohomology hα).inv ≫ c.derivedComparison ≫
          (c.rightDerivedObjIsoCohomology hα).hom) ≫
        kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) =
        kernel.ι c.diff ≫ cokernel.π c.diff ∧
      (∀ ω' : c.E₁Left ⟶ c.E₁Right,
        cokernel.π (imageToKernel c.diff c.diff_comp_diff) ≫
          ((c.leftDerivedObjIsoCohomology hα).inv ≫ ω' ≫
            (c.rightDerivedObjIsoCohomology hα).hom) ≫
          kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) =
          kernel.ι c.diff ≫ cokernel.π c.diff →
        ω' = c.derivedComparison) ∧
      ((IsSemiStableKernel (kernel.ι c.diff) ∨ IsSemiStableCokernel (cokernel.π c.diff)) →
        IsIso c.derivedComparison)) := by
  let : IsSemiAbelian 𝒜 := isSemiAbelian_of_isIntegral
  let cL := c.leftDerivedOfIntegral hα
  let cR := c.rightDerivedOfIntegral hα
  refine ⟨⟨cL.exact_αβ, cL.exact_βγ, cL.exact_γα⟩,
    ⟨cR.exact_αβ, cR.exact_βγ, cR.exact_γα⟩,
    ⟨⟨c.leftDerivedObjIsoCohomology hα⟩, ⟨c.rightDerivedObjIsoCohomology hα⟩⟩,
    c.mono_derivedComparison hα, c.epi_derivedComparison hα,
    c.β₁_left_comp_derivedComparison, c.derivedComparison_comp_γ₁_right,
    c.π_comp_derivedComparison_comp_ι hα, ?_, c.isIso_derivedComparison_of_isSemiStable hα⟩
  intro ω' hω'
  have h1 := cohomologyComparison_unique c.diff c.diff_comp_diff hω'
  rw [← c.derivedComparison_eq_cohomologyComparison hα] at h1
  have h2 := congrArg (fun f ↦ (c.leftDerivedObjIsoCohomology hα).hom ≫ f ≫
    (c.rightDerivedObjIsoCohomology hα).inv) h1
  simpa [Category.assoc] using h2

/-- **Theorem 4.4**:
In a quasi-abelian category, the canonical comparison `ω : E₁⁻ ⟶ E₁⁺` is an isomorphism
identifying the left and right derived exact couples. -/
theorem thm_4_4 [IsQuasiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsIso c.derivedComparison ∧
      c.β₁Left ≫ c.derivedComparison = c.β₁Right ∧
      c.derivedComparison ≫ c.γ₁Right = c.γ₁Left := by
  have : IsSemiAbelian 𝒜 := isSemiAbelian_of_isQuasiAbelian
  have hk : IsSemiStableKernel (kernel.ι c.diff) :=
    IsSemiStableKernel.of_isRightQuasiAbelian
      ⟨{ Z := c.E, g := c.diff, w := kernel.condition c.diff, isLimit := kernelIsKernel c.diff }⟩
  exact ⟨c.isIso_derivedComparison_of_isSemiStable hα (Or.inl hk),
    c.β₁_left_comp_derivedComparison, c.derivedComparison_comp_γ₁_right⟩

end MainTheorems134

end

end

end Papers.arxiv_2606_21248
