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
public import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
public import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness
public import PaperLib.CategoryTheory.Abelian.Preabelian.Exactness
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Preliminaries and Criteria for Integrality

This module formalizes the preabelian preliminaries and criteria for one- and two-sided
integrality in `arXiv:2606.21248` (*Some remarks about integral categories*, Yaroslav Kopylov
and Max Zinchenko), built on canonical `CategoryTheory.Preabelian` and `Mathlib` carriers under
standard Lean axioms.

## Main results

* `lemma_2_1_i`, `lemma_2_1_ii`, `lemma_2_1_ii_unique`, `lemma_2_1_iii_pullback`,
  `lemma_2_1_iii_pushout`: characterizations of kernels, cokernels, and strict morphisms in
  preabelian categories, together with pullback/pushout stability of kernels, cokernels,
  monomorphisms, and epimorphisms.
* `epi_kernelMapOfCommSq_of_isPushout`, `mono_cokernelMapOfCommSq_of_isPullback`, `prop_3_1`:
  characterization of integral categories via induced epimorphisms on kernels in pushout squares
  and induced monomorphisms on cokernels in pullback squares.
* `prop_3_2`: equivalence for a semi-abelian category between integrality, pullback stability
  of bimorphisms, pushout stability of bimorphisms, and existence of left and right calculi of
  fractions for bimorphisms.
* `prop_3_3_right`, `prop_3_3_left`: one-sided integrality criteria reducing pushouts of
  monomorphisms (resp. pullbacks of epimorphisms) to pushouts along epimorphisms (resp.
  pullbacks along monomorphisms).
-/

public section

universe v u

namespace Papers.arxiv_2606_21248

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory.Preabelian Opposite

section Preliminaries

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- A morphism in a preabelian category is a kernel if and only if its factorization through
its image is an isomorphism, and it is a cokernel if and only if its factorization through its
coimage is an isomorphism. -/
theorem lemma_2_1_i {X Y : 𝒜} (f : X ⟶ Y) :
    (Nonempty (NormalMono f) ↔ IsIso (Abelian.factorThruImage f)) ∧
    (Nonempty (NormalEpi f) ↔ IsIso (Abelian.factorThruCoimage f)) :=
  ⟨nonempty_normalMono_iff_isIso_factorThruImage f,
   nonempty_normalEpi_iff_isIso_factorThruCoimage f⟩

/-- A morphism in a preabelian category is strict if and only if it factors as a cokernel
followed by a kernel. -/
theorem lemma_2_1_ii {X Y : 𝒜} (f : X ⟶ Y) :
    IsStrictMorphism f ↔
      ∃ (I : 𝒜) (f₀ : X ⟶ I) (f₁ : I ⟶ Y),
        Nonempty (NormalEpi f₀) ∧ Nonempty (NormalMono f₁) ∧ f₀ ≫ f₁ = f :=
  isStrictMorphism_iff_exists_normalEpi_normalMono f

/-- In any factorization of a morphism in a preabelian category as a cokernel followed by a
kernel, the first factor identifies with the coimage projection and the second with the image
inclusion. -/
theorem lemma_2_1_ii_unique {X I Y : 𝒜} {f : X ⟶ Y} (f₀ : X ⟶ I) (f₁ : I ⟶ Y)
    (hf₀ : Nonempty (NormalEpi f₀)) (hf₁ : Nonempty (NormalMono f₁))
    (hfac : f₀ ≫ f₁ = f) :
    (∃ e₀ : Abelian.coimage f ≅ I, Abelian.coimage.π f ≫ e₀.hom = f₀) ∧
    (∃ e₁ : I ≅ Abelian.image f, e₁.hom ≫ Abelian.image.ι f = f₁) := by
  obtain ⟨nf₀⟩ := hf₀
  obtain ⟨nf₁⟩ := hf₁
  let _ : NormalEpi f₀ := nf₀
  let _ : NormalMono f₁ := nf₁
  exact ⟨⟨coimageIsoOfNormalEpiMonoFactorisation f₀ f₁ nf₀ hfac,
          coimage_π_comp_coimageIsoOfNormalEpiMonoFactorisation_hom f₀ f₁ nf₀ hfac⟩,
         ⟨imageIsoOfEpiNormalMonoFactorisation f₀ f₁ nf₁ hfac,
          imageIsoOfEpiNormalMonoFactorisation_hom_comp_image_ι f₀ f₁ nf₁ hfac⟩⟩

/-- In a pullback square in a preabelian category, composing the kernel of the pulled-back
morphism with the left projection yields a kernel of the base morphism; if the base morphism is
a kernel of `h`, then the pulled-back morphism is a kernel of `t ≫ h`; monomorphisms and
kernels are stable under pullback. -/
theorem lemma_2_1_iii_pullback {P E G F : 𝒜} {pE : P ⟶ E} {pG : P ⟶ G} {f : E ⟶ F} {t : G ⟶ F}
    (sq : IsPullback pE pG f t) :
    Nonempty (IsLimit (KernelFork.ofι (f := f) (kernel.ι pG ≫ pE)
      (by rw [Category.assoc, sq.w, kernel.condition_assoc, zero_comp]))) ∧
    (∀ {H : 𝒜} {h : F ⟶ H} (w : f ≫ h = 0),
      IsLimit (KernelFork.ofι f w) →
      Nonempty (IsLimit (KernelFork.ofι (f := t ≫ h) pG
        (by rw [← sq.w_assoc, w, comp_zero])))) ∧
    (Mono f → Mono pG) ∧
    (Nonempty (NormalMono f) → Nonempty (NormalMono pG)) := by
  refine ⟨⟨isLimitKernelForkOfIsPullback sq⟩, ?_, ?_, ?_⟩
  · intro H h w hf
    exact ⟨isLimitKernelForkSndOfIsPullback sq w hf⟩
  · intro hf
    refine Preadditive.mono_of_cancel_zero _ fun {X} u hu ↦ sq.hom_ext ?_ ?_
    · apply (cancel_mono f).mp
      rw [Category.assoc, sq.w, ← Category.assoc, hu, zero_comp, zero_comp, zero_comp]
    · rw [hu, zero_comp]
  · exact nonempty_normalMono_snd_of_isPullback sq

/-- In a pushout square in a preabelian category, composing the right inclusion with the
cokernel of the pushed-out morphism yields a cokernel of the base morphism; if the base
morphism is a cokernel of `h`, then the pushed-out morphism is a cokernel of `h ≫ s`;
epimorphisms and cokernels are stable under pushout. -/
theorem lemma_2_1_iii_pushout {E F G S : 𝒜} {g : E ⟶ F} {s : E ⟶ G} {sF : F ⟶ S} {sG : G ⟶ S}
    (sq : IsPushout g s sF sG) :
    Nonempty (IsColimit (CokernelCofork.ofπ (f := g) (sF ≫ cokernel.π sG)
      (by rw [← Category.assoc, sq.w, Category.assoc, cokernel.condition, comp_zero]))) ∧
    (∀ {H : 𝒜} {h : H ⟶ E} (w : h ≫ g = 0),
      IsColimit (CokernelCofork.ofπ g w) →
      Nonempty (IsColimit (CokernelCofork.ofπ (f := h ≫ s) sG
        (by rw [Category.assoc, ← sq.w, ← Category.assoc, w, zero_comp])))) ∧
    (Epi g → Epi sG) ∧
    (Nonempty (NormalEpi g) → Nonempty (NormalEpi sG)) := by
  refine ⟨⟨isColimitCokernelCoforkOfIsPushout sq⟩, ?_, ?_, ?_⟩
  · intro H h w hg
    exact ⟨isColimitCokernelCoforkInrOfIsPushout sq w hg⟩
  · intro hg
    refine Preadditive.epi_of_cancel_zero _ fun {X} u hu ↦ sq.hom_ext ?_ ?_
    · apply (cancel_epi g).mp
      rw [← Category.assoc, sq.w, Category.assoc, hu, comp_zero, comp_zero, comp_zero]
    · rw [hu, comp_zero]
  · exact nonempty_normalEpi_inr_of_isPushout sq

end Preliminaries

section CriteriaForIntegrality

/-- In a left semi-abelian, right integral preabelian category, every pushout square induces
an epimorphism between the kernels of the horizontal morphisms. -/
theorem epi_kernelMapOfCommSq_of_isPushout
    {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]
    [IsLeftSemiAbelian 𝒜] [IsRightIntegral 𝒜]
    {C D A B : 𝒜} {g : C ⟶ D} {f : A ⟶ B} {α : C ⟶ A} {β : D ⟶ B}
    (sq : IsPushout g α β f) :
    Epi (kernelMapOfCommSq sq.w) := by
  let g₀ : C ⟶ Abelian.coimage g := Abelian.coimage.π g
  let g₁ : Abelian.coimage g ⟶ D := Abelian.factorThruCoimage g
  have hg_fac : g₀ ≫ g₁ = g := Abelian.coimage.fac g
  have hg₁_mono : Mono g₁ := mono_factorThruCoimage g
  let B' : 𝒜 := pushout g₀ α
  let β' : Abelian.coimage g ⟶ B' := pushout.inl g₀ α
  let f₀ : A ⟶ B' := pushout.inr g₀ α
  have sq₀ : IsPushout g₀ α β' f₀ := IsPushout.of_hasPushout g₀ α
  let f₁ : B' ⟶ B := pushout.desc (g₁ ≫ β) f (by rw [← Category.assoc, hg_fac, sq.w])
  have hβ' : β' ≫ f₁ = g₁ ≫ β := pushout.inl_desc _ _ _
  have hf₀ : f₀ ≫ f₁ = f := pushout.inr_desc _ _ _
  have sq_outer : IsPushout (g₀ ≫ g₁) α β (f₀ ≫ f₁) := by
    simpa only [hg_fac, hf₀] using sq
  have sq₁ : IsPushout g₁ β' β f₁ :=
    IsPushout.of_left sq_outer hβ'.symm sq₀
  have hf₁_mono : Mono f₁ :=
    (isRightIntegral_iff.mp inferInstance) sq₁ hg₁_mono
  refine Preadditive.epi_of_cancel_zero _ fun {X} x hx ↦ ?_
  let Z : 𝒜 := pushout (kernel.ι f) x
  let z₁ : A ⟶ Z := pushout.inl (kernel.ι f) x
  let z₂ : X ⟶ Z := pushout.inr (kernel.ι f) x
  have sqZ : IsPushout (kernel.ι f) x z₁ z₂ := IsPushout.of_hasPushout (kernel.ι f) x
  have hz₂_mono : Mono z₂ :=
    (isRightIntegral_iff.mp inferInstance) sqZ inferInstance
  have hkg : kernel.ι g ≫ (α ≫ z₁) = 0 := by
    rw [← Category.assoc, ← kernelMapOfCommSq_comp_ι sq.w, Category.assoc, sqZ.w,
      ← Category.assoc, hx, zero_comp]
  let w : Abelian.coimage g ⟶ Z := cokernel.desc (kernel.ι g) (α ≫ z₁) hkg
  have hw : g₀ ≫ w = α ≫ z₁ := cokernel.π_desc (kernel.ι g) (α ≫ z₁) hkg
  let σ : B' ⟶ Z := pushout.desc w z₁ hw
  have hσ_f₀ : f₀ ≫ σ = z₁ := pushout.inr_desc w z₁ hw
  have hkf_f₀ : kernel.ι f ≫ f₀ = 0 := by
    apply (cancel_mono f₁).mp
    rw [Category.assoc, hf₀, kernel.condition, zero_comp]
  have hxz₂ : x ≫ z₂ = 0 := by
    rw [← sqZ.w, ← hσ_f₀, ← Category.assoc, hkf_f₀, zero_comp]
  exact (cancel_mono z₂).mp (by rw [hxz₂, zero_comp])

/-- Dual of `epi_kernelMapOfCommSq_of_isPushout`: in a right semi-abelian, left integral
preabelian category, every pullback square induces a monomorphism between the cokernels of
the horizontal morphisms. -/
theorem mono_cokernelMapOfCommSq_of_isPullback
    {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]
    [IsRightSemiAbelian 𝒜] [IsLeftIntegral 𝒜]
    {C D A B : 𝒜} {g : C ⟶ D} {f : A ⟶ B} {α : C ⟶ A} {β : D ⟶ B}
    (sq : IsPullback g α β f) :
    Mono (cokernelMapOfCommSq sq.w) := by
  have hepi : Epi (kernelMapOfCommSq sq.op.w) :=
    epi_kernelMapOfCommSq_of_isPushout sq.op
  exact (epi_kernelMapOfCommSq_op_iff sq.w).mp hepi

/-- A preabelian category is integral if and only if every pushout square induces an
epimorphism on kernels and every pullback square induces a monomorphism on cokernels. -/
theorem prop_3_1 {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜] :
    IsIntegral 𝒜 ↔
      (∀ {C D A B : 𝒜} {g : C ⟶ D} {f : A ⟶ B} {α : C ⟶ A} {β : D ⟶ B}
        (sq : IsPushout g α β f), Epi (kernelMapOfCommSq sq.w)) ∧
      (∀ {C D A B : 𝒜} {g : C ⟶ D} {f : A ⟶ B} {α : C ⟶ A} {β : D ⟶ B}
        (sq : IsPullback g α β f), Mono (cokernelMapOfCommSq sq.w)) := by
  constructor
  · intro hInt
    have : IsSemiAbelian 𝒜 := isSemiAbelian_of_isIntegral
    exact ⟨fun sq ↦ epi_kernelMapOfCommSq_of_isPushout sq,
           fun sq ↦ mono_cokernelMapOfCommSq_of_isPullback sq⟩
  · rintro ⟨hPO, hPB⟩
    have hR : IsRightIntegral 𝒜 := by
      rw [isRightIntegral_iff]
      intro C D A B g α β f sq hg
      have hker_g : kernel.ι g = 0 := by
        apply (cancel_mono g).mp
        simp
      have hepi : Epi (kernelMapOfCommSq sq.w) := hPO sq
      have hker_f : kernel.ι f = 0 := by
        apply (cancel_epi (kernelMapOfCommSq sq.w)).mp
        rw [kernelMapOfCommSq_comp_ι sq.w, hker_g, zero_comp, comp_zero]
      exact Preadditive.mono_of_kernel_zero hker_f
    have hL : IsLeftIntegral 𝒜 := by
      rw [isLeftIntegral_iff]
      intro C D A B g α β f sq hf
      have hcok_f : cokernel.π f = 0 := by
        apply (cancel_epi f).mp
        simp
      have hmono : Mono (cokernelMapOfCommSq sq.w) := hPB sq
      have hcok_g : cokernel.π g = 0 := by
        apply (cancel_mono (cokernelMapOfCommSq sq.w)).mp
        rw [π_comp_cokernelMapOfCommSq sq.w, hcok_f, comp_zero, zero_comp]
      exact Preadditive.epi_of_cokernel_zero hcok_g
    exact isIntegral_iff.mpr ⟨hL, hR⟩

/-- For a semi-abelian category, integrality is equivalent to pullback stability of
bimorphisms, to pushout stability of bimorphisms, and to the class of bimorphisms admitting
both a left and a right calculus of fractions. -/
theorem prop_3_2 {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]
    [IsSemiAbelian 𝒜] :
    [IsIntegral 𝒜,
     (bimorphisms 𝒜).IsStableUnderBaseChange,
     (bimorphisms 𝒜).IsStableUnderCobaseChange,
     (bimorphisms 𝒜).HasLeftCalculusOfFractions ∧
       (bimorphisms 𝒜).HasRightCalculusOfFractions].TFAE := by
  tfae_have 1 ↔ 2 := isIntegral_iff_isStableUnderBaseChange_bimorphisms
  tfae_have 1 ↔ 3 := isIntegral_iff_isStableUnderCobaseChange_bimorphisms
  tfae_have 1 ↔ 4 := isIntegral_iff_hasCalculusOfFractions_bimorphisms
  tfae_finish

/-- A right semi-abelian category is right integral if and only if pushouts of monomorphisms
along epimorphisms are monomorphisms. -/
theorem prop_3_3_right
    {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜] [IsRightSemiAbelian 𝒜] :
    IsRightIntegral 𝒜 ↔
      ∀ {C D A B : 𝒜} {g : C ⟶ D} {α : C ⟶ A} {β : D ⟶ B} {f : A ⟶ B},
        IsPushout g α β f → Mono g → Epi α → Mono f := by
  constructor
  · intro hR C D A B g α β f sq hg _
    exact (isRightIntegral_iff.mp hR) sq hg
  · intro hPO_epi
    rw [isRightIntegral_iff]
    intro C D A B g α β f sq hg
    obtain ⟨A', α₀, α₁, hα₀, hα₁, hα⟩ :=
      (isRightSemiAbelian_iff_exists_epi_normalMono.mp inferInstance) α
    let B' : 𝒜 := pushout g α₀
    let β₀ : D ⟶ B' := pushout.inl g α₀
    let f₀ : A' ⟶ B' := pushout.inr g α₀
    have sq₀ : IsPushout g α₀ β₀ f₀ := IsPushout.of_hasPushout g α₀
    have hf₀_mono : Mono f₀ := hPO_epi sq₀ hg hα₀
    let β₁ : B' ⟶ B := pushout.desc β (α₁ ≫ f) (by rw [sq.w, ← hα, Category.assoc])
    have hβ : β₀ ≫ β₁ = β := pushout.inl_desc _ _ _
    have hf : f₀ ≫ β₁ = α₁ ≫ f := pushout.inr_desc _ _ _
    have sq_outer : IsPushout g (α₀ ≫ α₁) (β₀ ≫ β₁) f := by
      simpa only [hα, hβ] using sq
    have sq₁ : IsPushout f₀ α₁ β₁ f :=
      IsPushout.of_top sq_outer hf sq₀
    have pb₁ : IsPullback α₁ f₀ f β₁ :=
      isPullback_of_isPushout_of_normalMono sq₁.flip hα₁
    have hker_f₀ : kernel.ι f₀ = 0 := by
      apply (cancel_mono f₀).mp
      simp
    have hker_f : kernel.ι f = 0 := by
      apply (cancel_epi (kernelIsoOfIsPullback pb₁).hom).mp
      rw [kernelIsoOfIsPullback_hom_comp_ι pb₁, hker_f₀, zero_comp, comp_zero]
    exact Preadditive.mono_of_kernel_zero hker_f

/-- Dual of `prop_3_3_right`: a left semi-abelian category is left integral if and only if
pullbacks of epimorphisms along monomorphisms are epimorphisms. -/
theorem prop_3_3_left
    {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜] [IsLeftSemiAbelian 𝒜] :
    IsLeftIntegral 𝒜 ↔
      ∀ {C D A B : 𝒜} {g : C ⟶ D} {α : C ⟶ A} {β : D ⟶ B} {f : A ⟶ B},
        IsPullback g α β f → Epi f → Mono β → Epi g := by
  rw [← isRightIntegral_opposite_iff, prop_3_3_right]
  constructor
  · intro h C D A B g α β f sq hf hβ
    have hg_op : Mono g.op := h sq.op ((op_mono_iff f).mpr hf) ((op_epi_iff β).mpr hβ)
    exact (op_mono_iff g).mp hg_op
  · intro h C' D' A' B' g' α' β' f' sq' hg' hα'
    have hf'_unop : Epi f'.unop :=
      h sq'.unop ((unop_epi_iff g').mpr hg') ((unop_mono_iff α').mpr hα')
    exact (unop_epi_iff f').mp hf'_unop

end CriteriaForIntegrality

end Papers.arxiv_2606_21248
