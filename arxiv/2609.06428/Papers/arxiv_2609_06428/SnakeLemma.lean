module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2609_06428.SnakeReduction

/-!
# The Two-Categorical Snake Lemma in 2-Di-Exact 2-Categories

This module completes Section 6 of Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma*
(`arXiv:2609.06428v1`): the explicit three-pure-configuration construction (`P₁, P₂, P₃`) of the
connecting 1-morphism (`\label{L:ImageOfBBar}`, `\label{L:ImgMapNormal}`, `\label{SS:Construction}`,
`\label{Def Partial}`, `\label{SS:Connecting}`), the general Two-Categorical Snake Lemma
`SnakeLadder.snake_lemma_twoDiExact` (`\label{Snake General 2D}`), and the 1-categorical
di-exact and abelian specializations `SnakeLadder.snake_lemma_locallyDiscrete`
(`\label{Snake General}`) and `SnakeLadder.snake_lemma_locallyDiscrete_abelian`.

## Main declarations

- `SnakeLadder.shortIbar`, `SnakeLadder.shortT`, `SnakeLadder.shortPureConfig₁`,
  `SnakeLadder.shortU₁`
- `SnakeLadder.shortPbar`, `SnakeLadder.shortS`, `SnakeLadder.shortPureConfig₃`,
  `SnakeLadder.shortV₃`
- `SnakeLadder.shortEll`, `SnakeLadder.shortPi`, `SnakeLadder.shortEll'`, `SnakeLadder.shortPi'`,
  `SnakeLadder.shortPureConfig₂`
- `SnakeLadder.connectingShort`, `SnakeLadder.isTwoExact_connectingShort`,
  `SnakeLadder.connecting`, `SnakeLadder.isTwoExact_connecting`,
  `SnakeLadder.snake_lemma_twoDiExact`, `SnakeLadder.snake_lemma_locallyDiscrete`,
  `SnakeLadder.snake_lemma_locallyDiscrete_abelian`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite CategoryTheory.Limits

universe w v u

section TwoDiExactSnake

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoDiExact B]

namespace SnakeLadder

/-- In a 2-di-exact 2-category, when `L.b` is a normal 2-epimorphism, `twoKer L.g ≫ L.b` is
antinormal and hence normal (`DI2`). -/
theorem isNormal1Cell_twoKer_g_comp_b (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    IsNormal1Cell (twoKer L.g ≫ L.b) :=
  IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell
    ⟨L.B₀, twoKer L.g, L.b, twoKer_isNormalTwoMono L.g, hb, ⟨Iso.refl _⟩⟩

/-- Dual: when `L.c` is a normal 2-monomorphism, `L.c ≫ twoCoker L.g` is antinormal and hence
normal (`DI2`). -/
theorem isNormal1Cell_c_comp_twoCoker_g (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    IsNormal1Cell (L.c ≫ twoCoker L.g) :=
  IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell
    ⟨L.Y, L.c, twoCoker L.g, hc, twoCoker_isNormalTwoEpi L.g, ⟨Iso.refl _⟩⟩

/-- Explicit normal 2-monomorphism `ī : twoImgObj (twoKer L.g ≫ L.b) ⟶ twoKerObj L.h`
(`\label{L:ImageOfBBar}`). -/
noncomputable def shortIbar (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    twoImgObj (twoKer L.g ≫ L.b) ⟶ twoKerObj L.h :=
  twoKerLift L.h (twoImg (twoKer L.g ≫ L.b)) <|
    (L.isNormal1Cell_twoKer_g_comp_b hb).isNormalTwoEpi_normalCoim.isTwoEpi.coreflectsNull _ <|
      (((twoKer_comp_isEssNull L.g).comp_right L.d).of_iso
        (α_ (twoKer L.g) L.g L.d ≪≫ whiskerLeftIso (twoKer L.g) L.ψ.symm ≪≫
          (α_ (twoKer L.g) L.b L.h).symm)).of_iso
        (whiskerRightIso (normalCoimIso (twoKer L.g ≫ L.b)).symm L.h ≪≫
          α_ (normalCoim (twoKer L.g ≫ L.b)) (twoImg (twoKer L.g ≫ L.b)) L.h)

/-- Defining 2-isomorphism `L.shortIbar hb ≫ twoKer L.h ≅ twoImg (twoKer L.g ≫ L.b)`. -/
noncomputable def shortIbarIso (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    L.shortIbar hb ≫ twoKer L.h ≅ twoImg (twoKer L.g ≫ L.b) :=
  (twoKerLiftIso L.h (twoImg (twoKer L.g ≫ L.b)) _).symm

/-- `L.shortIbar hb` is a normal 2-monomorphism (`\label{L:ImageOfBBar}`). -/
theorem isNormalTwoMono_shortIbar (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    IsNormalTwoMono (L.shortIbar hb) :=
  isNormalTwoMono_of_comp_isTwoMono (L.shortIbarIso hb).symm (twoKer_isTwoMono L.h)
    (twoImg_isNormalTwoMono (twoKer L.g ≫ L.b))

/-- Normal image factorisation 2-isomorphism
`L.kerB ≅ normalCoim (twoKer L.g ≫ L.b) ≫ L.shortIbar hb` (`\label{L:ImageOfBBar}`). -/
noncomputable def kerBFactorIso (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    L.kerB ≅ normalCoim (twoKer L.g ≫ L.b) ≫ L.shortIbar hb :=
  (twoKer_isTwoMono L.h).isoOfCompIso <|
    L.kerBIso.symm ≪≫ (normalCoimIso (twoKer L.g ≫ L.b)).symm ≪≫
      whiskerLeftIso (normalCoim (twoKer L.g ≫ L.b)) (L.shortIbarIso hb).symm ≪≫
      (α_ (normalCoim (twoKer L.g ≫ L.b)) (L.shortIbar hb) (twoKer L.h)).symm

/-- `L.kerB` is normal whenever `L.b` is a normal 2-epimorphism (`\label{L:ImageOfBBar}`). -/
theorem isNormal1Cell_kerB_of_isNormalTwoEpi (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    IsNormal1Cell L.kerB :=
  ⟨twoImgObj (twoKer L.g ≫ L.b), normalCoim (twoKer L.g ≫ L.b), L.shortIbar hb,
    (L.isNormal1Cell_twoKer_g_comp_b hb).isNormalTwoEpi_normalCoim,
    L.isNormalTwoMono_shortIbar hb, ⟨L.kerBFactorIso hb⟩⟩

/-- Normal image factorisation of `L.kerB` (`\label{L:ImageOfBBar}`). -/
theorem exists_normal_image_kerB (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    let kb := twoKer L.g ≫ L.b
    ∃ (ibar : twoImgObj kb ⟶ twoKerObj L.h),
      IsNormalTwoMono ibar ∧ Nonempty (ibar ≫ twoKer L.h ≅ twoImg kb) ∧
      Nonempty (L.kerB ≅ normalCoim kb ≫ ibar) ∧ IsNormal1Cell L.kerB :=
  ⟨L.shortIbar hb, L.isNormalTwoMono_shortIbar hb, ⟨L.shortIbarIso hb⟩,
    ⟨L.kerBFactorIso hb⟩, L.isNormal1Cell_kerB_of_isNormalTwoEpi hb⟩

/-- Explicit vertical 1-morphism `t : Q ⟶ twoImgObj L.h` in `P₁` and `P₂`
(`\label{SS:Construction}`). -/
noncomputable def shortT (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    twoCokerObj (twoImg (twoKer L.g ≫ L.b)) ⟶ twoImgObj L.h :=
  twoCokerDesc (twoImg (twoKer L.g ≫ L.b)) (normalCoim L.h) <|
    (twoImg_isTwoMono L.h).reflectsNull _ <|
      ((((twoKer_comp_isEssNull L.h).comp_left (L.shortIbar hb)).of_iso
        ((α_ (L.shortIbar hb) (twoKer L.h) L.h).symm ≪≫
          whiskerRightIso (L.shortIbarIso hb) L.h)).of_iso
        (whiskerLeftIso (twoImg (twoKer L.g ≫ L.b)) (normalCoimIso L.h).symm ≪≫
          (α_ (twoImg (twoKer L.g ≫ L.b)) (normalCoim L.h) (twoImg L.h)).symm))

/-- Defining 2-isomorphism `twoCoker (twoImg (twoKer L.g ≫ L.b)) ≫ L.shortT hb ≅ normalCoim L.h`. -/
noncomputable def shortTIso (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    twoCoker (twoImg (twoKer L.g ≫ L.b)) ≫ L.shortT hb ≅ normalCoim L.h :=
  (twoCokerDescIso (twoImg (twoKer L.g ≫ L.b)) (normalCoim L.h) _).symm

/-- First pure configuration `P₁` of the short-row snake construction
(`\label{SS:Construction}`). -/
noncomputable def shortPureConfig₁ (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b)
    (hh : IsNormal1Cell L.h) : PureConfiguration B where
  A := twoImgObj (twoKer L.g ≫ L.b)
  Y := L.C
  C := twoCokerObj (twoImg (twoKer L.g ≫ L.b))
  X := twoKerObj L.h
  Z := twoImgObj L.h
  a := twoImg (twoKer L.g ≫ L.b)
  b := twoCoker (twoImg (twoKer L.g ≫ L.b))
  topExact := (twoImg_isNormalTwoMono (twoKer L.g ≫ L.b)).isShortTwoExact_twoCoker
  c := twoKer L.h
  d := normalCoim L.h
  botExact := hh.isShortTwoExact_normalCoim
  f := L.shortIbar hb
  h := L.shortT hb
  θf := (L.shortIbarIso hb).symm
  θh := L.shortTIso hb

/-- Canonical internal equivalence `u₁ : twoCokerObj L.kerB ⟶ twoCokerObj (L.shortIbar hb)`
(`\label{L:ImageOfBBar}`). -/
noncomputable def shortU₁ (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    twoCokerObj L.kerB ⟶ twoCokerObj (L.shortIbar hb) :=
  Classical.choose <|
    ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker L.kerB) (L.kerBFactorIso hb)
      (L.isNormal1Cell_twoKer_g_comp_b hb).isNormalTwoEpi_normalCoim.isTwoEpi).1
      (twoCoker_isTwoCokernel L.kerB)).exists_equivalence
      (twoCoker_isTwoCokernel (L.shortIbar hb))

/-- `L.shortU₁ hb` is an internal equivalence. -/
theorem isEquivalence_shortU₁ (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    IsEquivalence (L.shortU₁ hb) :=
  (Classical.choose_spec <|
    ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker L.kerB) (L.kerBFactorIso hb)
      (L.isNormal1Cell_twoKer_g_comp_b hb).isNormalTwoEpi_normalCoim.isTwoEpi).1
      (twoCoker_isTwoCokernel L.kerB)).exists_equivalence
      (twoCoker_isTwoCokernel (L.shortIbar hb))).1

/-- Defining 2-isomorphism `twoCoker (L.shortIbar hb) ≅ twoCoker L.kerB ≫ L.shortU₁ hb`. -/
noncomputable def shortU₁Iso (L : SnakeLadder B) (hb : IsNormalTwoEpi L.b) :
    twoCoker (L.shortIbar hb) ≅ twoCoker L.kerB ≫ L.shortU₁ hb :=
  (Classical.choose_spec <|
    ((isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker L.kerB) (L.kerBFactorIso hb)
      (L.isNormal1Cell_twoKer_g_comp_b hb).isNormalTwoEpi_normalCoim.isTwoEpi).1
      (twoCoker_isTwoCokernel L.kerB)).exists_equivalence
      (twoCoker_isTwoCokernel (L.shortIbar hb))).2.some

private lemma isEssNull_f_comp_twoCoim_cq (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    IsEssNull (L.f ≫ twoCoim (L.c ≫ twoCoker L.g)) := by
  let cq := L.c ≫ twoCoker L.g
  have heq : IsEquivalence (coimToImg cq) :=
    (L.isNormal1Cell_c_comp_twoCoker_g hc).isEquivalence_coimToImg
  have hm_cq : IsNormalTwoMono (coimToImg cq ≫ twoImg cq) :=
    @IsNormalTwoMono.comp_equiv_left _ _ _ _ _ _ (coimToImg cq) heq _
      (twoImg_isNormalTwoMono cq)
  exact hm_cq.isTwoMono.reflectsNull _ <|
    (((twoCoker_comp_isEssNull L.g).comp_left L.a).of_iso
      ((α_ L.a L.g (twoCoker L.g)).symm ≪≫ whiskerRightIso L.φ (twoCoker L.g) ≪≫
        α_ L.f L.c (twoCoker L.g))).of_iso
      (whiskerLeftIso L.f (coimToImgIso cq).symm ≪≫
        (α_ L.f (twoCoim cq) (coimToImg cq ≫ twoImg cq)).symm)

/-- Explicit normal 2-epimorphism `p̲ : twoCokerObj L.f ⟶ twoCoimObj (L.c ≫ twoCoker L.g)`
(`\label{SS:Construction}`). -/
@[no_expose]
noncomputable def shortPbar (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    twoCokerObj L.f ⟶ twoCoimObj (L.c ≫ twoCoker L.g) :=
  twoCokerDesc L.f (twoCoim (L.c ≫ twoCoker L.g)) (isEssNull_f_comp_twoCoim_cq L hc)

/-- Defining 2-isomorphism `twoCoker L.f ≫ L.shortPbar hc ≅ twoCoim (L.c ≫ twoCoker L.g)`. -/
@[no_expose]
noncomputable def shortPbarIso (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    twoCoker L.f ≫ L.shortPbar hc ≅ twoCoim (L.c ≫ twoCoker L.g) :=
  (twoCokerDescIso L.f (twoCoim (L.c ≫ twoCoker L.g)) (isEssNull_f_comp_twoCoim_cq L hc)).symm

/-- `L.shortPbar hc` is a normal 2-epimorphism. -/
theorem isNormalTwoEpi_shortPbar (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    IsNormalTwoEpi (L.shortPbar hc) :=
  isNormalTwoEpi_of_comp_isTwoEpi (L.shortPbarIso hc).symm (twoCoker_isTwoEpi L.f)
    (twoCoim_isNormalTwoEpi (L.c ≫ twoCoker L.g))

/-- Normal image factorisation 2-isomorphism
`L.cokerC ≅ L.shortPbar hc ≫ (coimToImg cq ≫ twoImg cq)`. -/
noncomputable def cokerCFactorIso (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    L.cokerC ≅ L.shortPbar hc ≫
      (coimToImg (L.c ≫ twoCoker L.g) ≫ twoImg (L.c ≫ twoCoker L.g)) :=
  let cq := L.c ≫ twoCoker L.g
  (twoCoker_isTwoEpi L.f).isoOfCompIso <|
    L.cokerCIso.symm ≪≫ (coimToImgIso cq).symm ≪≫
      whiskerRightIso (L.shortPbarIso hc).symm (coimToImg cq ≫ twoImg cq) ≪≫
      α_ (twoCoker L.f) (L.shortPbar hc) (coimToImg cq ≫ twoImg cq)

/-- `L.cokerC` is normal whenever `L.c` is a normal 2-monomorphism. -/
theorem isNormal1Cell_cokerC_of_isNormalTwoMono (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    IsNormal1Cell L.cokerC := by
  let cq := L.c ≫ twoCoker L.g
  have heq : IsEquivalence (coimToImg cq) :=
    (L.isNormal1Cell_c_comp_twoCoker_g hc).isEquivalence_coimToImg
  exact ⟨twoCoimObj cq, L.shortPbar hc, coimToImg cq ≫ twoImg cq,
    L.isNormalTwoEpi_shortPbar hc,
    @IsNormalTwoMono.comp_equiv_left _ _ _ _ _ _ (coimToImg cq) heq _
      (twoImg_isNormalTwoMono cq),
    ⟨L.cokerCFactorIso hc⟩⟩

private lemma isEssNull_twoImg_f_comp_twoCoim_cq (L : SnakeLadder B) (hc : IsNormalTwoMono L.c)
    (hf : IsNormal1Cell L.f) :
    IsEssNull (twoImg L.f ≫ twoCoim (L.c ≫ twoCoker L.g)) :=
  hf.isNormalTwoEpi_normalCoim.isTwoEpi.coreflectsNull _ <|
    (isEssNull_f_comp_twoCoim_cq L hc).of_iso
      (whiskerRightIso (normalCoimIso L.f).symm (twoCoim (L.c ≫ twoCoker L.g)) ≪≫
        α_ (normalCoim L.f) (twoImg L.f) (twoCoim (L.c ≫ twoCoker L.g)))

/-- Explicit vertical 1-morphism `s : twoImgObj L.f ⟶ K` in `P₂` and `P₃`
(`\label{SS:Construction}`). -/
@[no_expose]
noncomputable def shortS (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) (hf : IsNormal1Cell L.f) :
    twoImgObj L.f ⟶ twoKerObj (twoCoim (L.c ≫ twoCoker L.g)) :=
  twoKerLift (twoCoim (L.c ≫ twoCoker L.g)) (twoImg L.f)
    (isEssNull_twoImg_f_comp_twoCoim_cq L hc hf)

/-- Defining 2-isomorphism `L.shortS hc hf ≫ twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≅ twoImg L.f`. -/
@[no_expose]
noncomputable def shortSIso (L : SnakeLadder B) (hc : IsNormalTwoMono L.c)
    (hf : IsNormal1Cell L.f) :
    L.shortS hc hf ≫ twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≅ twoImg L.f :=
  (twoKerLiftIso (twoCoim (L.c ≫ twoCoker L.g)) (twoImg L.f)
    (isEssNull_twoImg_f_comp_twoCoim_cq L hc hf)).symm

/-- Third pure configuration `P₃` of the short-row snake construction
(`\label{SS:Construction}`). -/
noncomputable def shortPureConfig₃ (L : SnakeLadder B) (hc : IsNormalTwoMono L.c)
    (hf : IsNormal1Cell L.f) : PureConfiguration B where
  A := twoImgObj L.f
  Y := L.X
  C := twoCokerObj L.f
  X := twoKerObj (twoCoim (L.c ≫ twoCoker L.g))
  Z := twoCoimObj (L.c ≫ twoCoker L.g)
  a := twoImg L.f
  b := twoCoker L.f
  topExact := twoImg_isShortTwoExact L.f
  c := twoKer (twoCoim (L.c ≫ twoCoker L.g))
  d := twoCoim (L.c ≫ twoCoker L.g)
  botExact := (twoCoim_isNormalTwoEpi (L.c ≫ twoCoker L.g)).isShortTwoExact_twoKer
  f := L.shortS hc hf
  h := L.shortPbar hc
  θf := (L.shortSIso hc hf).symm
  θh := L.shortPbarIso hc

private lemma exists_shortV₃_aux (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    ∃ u : twoKerObj (L.shortPbar hc) ⟶ twoKerObj L.cokerC,
      IsEquivalence u ∧ Nonempty (twoKer (L.shortPbar hc) ≅ u ≫ twoKer L.cokerC) := by
  let cq := L.c ≫ twoCoker L.g
  have heq : IsEquivalence (coimToImg cq) :=
    (L.isNormal1Cell_c_comp_twoCoker_g hc).isEquivalence_coimToImg
  have hm_cq : IsNormalTwoMono (coimToImg cq ≫ twoImg cq) :=
    @IsNormalTwoMono.comp_equiv_left _ _ _ _ _ _ (coimToImg cq) heq _
      (twoImg_isNormalTwoMono cq)
  exact (twoKer_isTwoKernel (L.shortPbar hc)).exists_equivalence <|
    (isTwoKernel_iff_of_comp_isTwoMono (twoKer L.cokerC) (L.cokerCFactorIso hc)
      hm_cq.isTwoMono).1 (twoKer_isTwoKernel L.cokerC)

/-- Canonical internal equivalence `v₃ : twoKerObj (L.shortPbar hc) ⟶ twoKerObj L.cokerC`. -/
@[no_expose]
noncomputable def shortV₃ (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    twoKerObj (L.shortPbar hc) ⟶ twoKerObj L.cokerC :=
  Classical.choose (exists_shortV₃_aux L hc)

/-- `L.shortV₃ hc` is an internal equivalence. -/
theorem isEquivalence_shortV₃ (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    IsEquivalence (L.shortV₃ hc) :=
  (Classical.choose_spec (exists_shortV₃_aux L hc)).1

/-- Defining 2-isomorphism `twoKer (L.shortPbar hc) ≅ L.shortV₃ hc ≫ twoKer L.cokerC`. -/
@[no_expose]
noncomputable def shortV₃Iso (L : SnakeLadder B) (hc : IsNormalTwoMono L.c) :
    twoKer (L.shortPbar hc) ≅ L.shortV₃ hc ≫ twoKer L.cokerC :=
  (Classical.choose_spec (exists_shortV₃_aux L hc)).2.some

private lemma exists_shortEll_aux (L : SnakeLadder B) (hf : IsNormal1Cell L.f) :
    ∃ u : twoImgObj L.f ⟶ twoImgObj L.g,
      Nonempty (L.a ≫ normalCoim L.g ≅ normalCoim L.f ≫ u) :=
  hf.isShortTwoExact_normalCoim.2.exists_factor (L.a ≫ normalCoim L.g) <|
    (twoImg_isTwoMono L.g).reflectsNull _ <|
      (((twoKer_comp_isEssNull L.f).comp_right L.c).of_iso
        (α_ (twoKer L.f) L.f L.c ≪≫ whiskerLeftIso (twoKer L.f) L.φ.symm ≪≫
          whiskerLeftIso (twoKer L.f) (whiskerLeftIso L.a (normalCoimIso L.g).symm) ≪≫
          whiskerLeftIso (twoKer L.f) (α_ L.a (normalCoim L.g) (twoImg L.g)).symm ≪≫
          (α_ (twoKer L.f) (L.a ≫ normalCoim L.g) (twoImg L.g)).symm))

/-- Top-left 1-morphism `ℓ : twoImgObj L.f ⟶ twoImgObj L.g` of `P₂` (`\label{L:ImgMapNormal}`). -/
@[no_expose]
noncomputable def shortEll (L : SnakeLadder B) (hf : IsNormal1Cell L.f) :
    twoImgObj L.f ⟶ twoImgObj L.g :=
  Classical.choose (exists_shortEll_aux L hf)

/-- Defining 2-isomorphism `L.a ≫ normalCoim L.g ≅ normalCoim L.f ≫ L.shortEll hf`. -/
@[no_expose]
noncomputable def shortEllIso (L : SnakeLadder B) (hf : IsNormal1Cell L.f) :
    L.a ≫ normalCoim L.g ≅ normalCoim L.f ≫ L.shortEll hf :=
  (Classical.choose_spec (exists_shortEll_aux L hf)).some

private lemma exists_shortPi_aux (L : SnakeLadder B) (hg : IsNormal1Cell L.g) :
    ∃ u : twoImgObj L.g ⟶ twoCokerObj (twoImg (twoKer L.g ≫ L.b)),
      Nonempty (L.b ≫ twoCoker (twoImg (twoKer L.g ≫ L.b)) ≅ normalCoim L.g ≫ u) :=
  let kb := twoKer L.g ≫ L.b
  hg.isShortTwoExact_normalCoim.2.exists_factor (L.b ≫ twoCoker (twoImg kb)) <|
    ((twoCoker_comp_isEssNull (twoImg kb)).comp_left (normalCoim kb)).of_iso
      ((α_ (normalCoim kb) (twoImg kb) (twoCoker (twoImg kb))).symm ≪≫
        whiskerRightIso (normalCoimIso kb) (twoCoker (twoImg kb)) ≪≫
        α_ (twoKer L.g) L.b (twoCoker (twoImg kb)))

/-- Top-right 1-morphism `π : twoImgObj L.g ⟶ Q` of `P₂` (`\label{SS:Construction}`). -/
@[no_expose]
noncomputable def shortPi (L : SnakeLadder B) (hg : IsNormal1Cell L.g) :
    twoImgObj L.g ⟶ twoCokerObj (twoImg (twoKer L.g ≫ L.b)) :=
  Classical.choose (exists_shortPi_aux L hg)

/-- Defining 2-isomorphism
`L.b ≫ twoCoker (twoImg (twoKer L.g ≫ L.b)) ≅ normalCoim L.g ≫ L.shortPi hg`. -/
@[no_expose]
noncomputable def shortPiIso (L : SnakeLadder B) (hg : IsNormal1Cell L.g) :
    L.b ≫ twoCoker (twoImg (twoKer L.g ≫ L.b)) ≅ normalCoim L.g ≫ L.shortPi hg :=
  (Classical.choose_spec (exists_shortPi_aux L hg)).some

private lemma isEssNull_twoKer_cq_comp_c_comp_twoCoker_g (L : SnakeLadder B) :
    IsEssNull ((twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≫ L.c) ≫ twoCoker L.g) :=
  let cq := L.c ≫ twoCoker L.g
  ((twoKer_comp_isEssNull (twoCoim cq)).comp_right (coimToImg cq ≫ twoImg cq)).of_iso
    (α_ (twoKer (twoCoim cq)) (twoCoim cq) (coimToImg cq ≫ twoImg cq) ≪≫
      whiskerLeftIso (twoKer (twoCoim cq)) (coimToImgIso cq) ≪≫
      (α_ (twoKer (twoCoim cq)) L.c (twoCoker L.g)).symm)

/-- Bottom-left 1-morphism `ℓ' : K ⟶ twoImgObj L.g` of `P₂` (`\label{SS:Construction}`). -/
@[no_expose]
noncomputable def shortEll' (L : SnakeLadder B) :
    twoKerObj (twoCoim (L.c ≫ twoCoker L.g)) ⟶ twoImgObj L.g :=
  twoKerLift (twoCoker L.g) (twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≫ L.c)
    (isEssNull_twoKer_cq_comp_c_comp_twoCoker_g L)

/-- Defining 2-isomorphism
`L.shortEll' ≫ twoImg L.g ≅ twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≫ L.c`. -/
@[no_expose]
noncomputable def shortEll'Iso (L : SnakeLadder B) :
    L.shortEll' ≫ twoImg L.g ≅ twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≫ L.c :=
  (twoKerLiftIso (twoCoker L.g) (twoKer (twoCoim (L.c ≫ twoCoker L.g)) ≫ L.c)
    (isEssNull_twoKer_cq_comp_c_comp_twoCoker_g L)).symm

private lemma isEssNull_twoImg_g_comp_d_comp_twoCoker_h (L : SnakeLadder B)
    (hg : IsNormal1Cell L.g) :
    IsEssNull ((twoImg L.g ≫ L.d) ≫ twoCoker L.h) :=
  hg.isNormalTwoEpi_normalCoim.isTwoEpi.coreflectsNull _ <|
    (((twoCoker_comp_isEssNull L.h).comp_left L.b).of_iso
      ((α_ L.b L.h (twoCoker L.h)).symm ≪≫ whiskerRightIso L.ψ (twoCoker L.h) ≪≫
        whiskerRightIso (whiskerRightIso (normalCoimIso L.g).symm L.d) (twoCoker L.h) ≪≫
        whiskerRightIso (α_ (normalCoim L.g) (twoImg L.g) L.d) (twoCoker L.h) ≪≫
        α_ (normalCoim L.g) (twoImg L.g ≫ L.d) (twoCoker L.h)))

/-- Bottom-right 1-morphism `π' : twoImgObj L.g ⟶ twoImgObj L.h` of `P₂`
(`\label{SS:Construction}`). -/
@[no_expose]
noncomputable def shortPi' (L : SnakeLadder B) (hg : IsNormal1Cell L.g) :
    twoImgObj L.g ⟶ twoImgObj L.h :=
  twoKerLift (twoCoker L.h) (twoImg L.g ≫ L.d) (isEssNull_twoImg_g_comp_d_comp_twoCoker_h L hg)

/-- Defining 2-isomorphism `L.shortPi' hg ≫ twoImg L.h ≅ twoImg L.g ≫ L.d`. -/
@[no_expose]
noncomputable def shortPi'Iso (L : SnakeLadder B) (hg : IsNormal1Cell L.g) :
    L.shortPi' hg ≫ twoImg L.h ≅ twoImg L.g ≫ L.d :=
  (twoKerLiftIso (twoCoker L.h) (twoImg L.g ≫ L.d)
    (isEssNull_twoImg_g_comp_d_comp_twoCoker_h L hg)).symm

/-- Lemma 6.3.1 (`\label{L:ImgMapNormal}`): when `L.a` and `L.c` are normal 2-monomorphisms and
`L.f` and `L.g` are normal 1-morphisms, `L.shortEll hf` is a normal 2-monomorphism and
`normalCoim L.f` is a normal 2-epimorphism. -/
theorem isNormalTwoMono_shortEll (L : SnakeLadder B)
    (ha_mono : IsNormalTwoMono L.a) (hc_mono : IsNormalTwoMono L.c)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) :
    IsNormalTwoMono (L.shortEll hf) ∧ IsNormalTwoEpi (normalCoim L.f) := by
  let pg := normalCoim L.g; let ef := normalCoim L.f
  let αℓ := L.shortEllIso hf
  let αℓ_ig : L.shortEll hf ≫ twoImg L.g ≅ twoImg L.f ≫ L.c :=
    hf.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso
      ((α_ ef (L.shortEll hf) (twoImg L.g)).symm ≪≫ whiskerRightIso αℓ.symm (twoImg L.g) ≪≫
        α_ L.a pg (twoImg L.g) ≪≫ whiskerLeftIso L.a (normalCoimIso L.g) ≪≫
        L.φ ≪≫ whiskerRightIso (normalCoimIso L.f).symm L.c ≪≫ α_ ef (twoImg L.f) L.c)
  have hapg_norm : IsNormal1Cell (L.a ≫ pg) :=
    IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell
      ⟨L.B₀, L.a, pg, ha_mono, hg.isNormalTwoEpi_normalCoim, ⟨Iso.refl _⟩⟩
  have hℓ_mono : IsTwoMono (L.shortEll hf) :=
    isTwoMono_of_comp_faithful αℓ_ig.symm
      ((twoImg_isTwoMono L.f).comp hc_mono.isTwoMono) (twoImg_isTwoMono L.g).isFaithful1Cell
  exact (isNormalTwoEpi_and_isNormalTwoMono_of_factor_isNormal1Cell hapg_norm
    hf.isShortTwoExact_normalCoim.2.isTwoEpi hℓ_mono αℓ).symm

/-- Top row `(L.shortEll hf, L.shortPi hg)` of `P₂` is short 2-exact
(`\label{L:ImgMapNormal}`, `\label{P:RoutineVerification}`). -/
theorem isShortTwoExact_shortEll_shortPi (L : SnakeLadder B)
    (htop : IsShortTwoExact L.a L.b) (hc_mono : IsNormalTwoMono L.c)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) :
    IsShortTwoExact (L.shortEll hf) (L.shortPi hg) := by
  have hb_epi : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  let kb := twoKer L.g ≫ L.b
  have hkb_norm : IsNormal1Cell kb := L.isNormal1Cell_twoKer_g_comp_b hb_epi
  have hℓ_norm : IsNormalTwoMono (L.shortEll hf) :=
    (L.isNormalTwoMono_shortEll ⟨L.C, L.b, htop.1⟩ hc_mono hf hg).1
  have hπ_cok : IsTwoCokernel (L.shortEll hf) (L.shortPi hg) :=
    isTwoCokernel_routineVerification htop.2 hg.isShortTwoExact_normalCoim.2
      hkb_norm.isNormalTwoEpi_normalCoim.isTwoEpi (twoCoker_isTwoCokernel (twoImg kb))
      hf.isShortTwoExact_normalCoim.2.isTwoEpi (normalCoimIso kb).symm
      (L.shortEllIso hf).symm (L.shortPiIso hg).symm
  exact hℓ_norm.isShortTwoExact_of_isTwoCokernel hπ_cok

/-- Bottom row `(L.shortEll', L.shortPi' hg)` of `P₂` is short 2-exact
(`\label{P:RoutineVerification}`). -/
theorem isShortTwoExact_shortEll'_shortPi' (L : SnakeLadder B)
    (hb_epi : IsNormalTwoEpi L.b) (hbot : IsShortTwoExact L.c L.d)
    (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    IsShortTwoExact L.shortEll' (L.shortPi' hg) := by
  have hc_mono : IsNormalTwoMono L.c := ⟨L.Z, L.d, hbot.1⟩
  have hd_epi : IsNormalTwoEpi L.d := ⟨L.X, L.c, hbot.2⟩
  let cq := L.c ≫ twoCoker L.g
  have hcq_norm : IsNormal1Cell cq := L.isNormal1Cell_c_comp_twoCoker_g hc_mono
  let p_cq := twoCoim cq; let m_cq := coimToImg cq ≫ twoImg cq
  have heq_cq : IsEquivalence (coimToImg cq) := hcq_norm.isEquivalence_coimToImg
  have hm_cq_norm : IsNormalTwoMono m_cq :=
    @IsNormalTwoMono.comp_equiv_left _ _ _ _ _ _ (coimToImg cq) heq_cq _
      (twoImg_isNormalTwoMono cq)
  let pg := normalCoim L.g
  let απ' := L.shortPi'Iso hg
  let αpg_π' : pg ≫ L.shortPi' hg ≅ L.b ≫ normalCoim L.h :=
    (twoImg_isTwoMono L.h).isoOfCompIso
      (α_ pg (L.shortPi' hg) (twoImg L.h) ≪≫ whiskerLeftIso pg απ' ≪≫
        (α_ pg (twoImg L.g) L.d).symm ≪≫ whiskerRightIso (normalCoimIso L.g) L.d ≪≫ L.ψ.symm ≪≫
        whiskerLeftIso L.b (normalCoimIso L.h).symm ≪≫ (α_ L.b (normalCoim L.h) (twoImg L.h)).symm)
  have higd_norm : IsNormal1Cell (twoImg L.g ≫ L.d) :=
    IsTwoDiExact.isNormal1Cell_of_isAntinormal1Cell
      ⟨L.Y, twoImg L.g, L.d, twoImg_isNormalTwoMono L.g, hd_epi, ⟨Iso.refl _⟩⟩
  have hπ'_epi : IsTwoEpi (L.shortPi' hg) :=
    isTwoEpi_of_comp_cofaithful αpg_π'.symm
      (hb_epi.isTwoEpi.comp hh.isNormalTwoEpi_normalCoim.isTwoEpi)
      hg.isNormalTwoEpi_normalCoim.isTwoEpi.isCofaithful1Cell
  have hπ'_norm : IsNormalTwoEpi (L.shortPi' hg) :=
    (isNormalTwoEpi_and_isNormalTwoMono_of_factor_isNormal1Cell higd_norm
      hπ'_epi (twoImg_isTwoMono L.h) απ'.symm).1
  have hℓ'_ker : IsTwoKernel L.shortEll' (L.shortPi' hg) :=
    (isTwoCokernel_op_iff (L.shortPi' hg) L.shortEll').1 <|
      isTwoCokernel_routineVerification
        ((isTwoCokernel_op_iff L.d L.c).2 hbot.1)
        ((isTwoCokernel_op_iff (twoCoker L.g) (twoImg L.g)).2 (twoImg_isShortTwoExact L.g).1)
        ((isTwoEpi_op_iff m_cq).2 hm_cq_norm.isTwoMono)
        ((isTwoCokernel_op_iff p_cq (twoKer p_cq)).2 (twoKer_isTwoKernel p_cq))
        ((isTwoEpi_op_iff (twoImg L.h)).2 (twoImg_isTwoMono L.h))
        (coimToImgIso cq).symm.op2 απ'.op2 L.shortEll'Iso.op2
  exact hπ'_norm.isShortTwoExact_of_isTwoKernel hℓ'_ker

/-- Second pure configuration `P₂` of the short-row snake construction (`\label{SS:Construction}`).
Notice `P₂.f = L.shortS ... = P₃.f` and `P₂.h = L.shortT ... = P₁.h` definitionally. -/
noncomputable def shortPureConfig₂ (L : SnakeLadder B)
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    PureConfiguration B :=
  let hb_epi : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  let hc_mono : IsNormalTwoMono L.c := ⟨L.Z, L.d, hbot.1⟩
  let pg := normalCoim L.g; let ef := normalCoim L.f
  let αℓ_ig : L.shortEll hf ≫ twoImg L.g ≅ twoImg L.f ≫ L.c :=
    hf.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso
      ((α_ ef (L.shortEll hf) (twoImg L.g)).symm ≪≫
        whiskerRightIso (L.shortEllIso hf).symm (twoImg L.g) ≪≫
        α_ L.a pg (twoImg L.g) ≪≫ whiskerLeftIso L.a (normalCoimIso L.g) ≪≫
        L.φ ≪≫ whiskerRightIso (normalCoimIso L.f).symm L.c ≪≫ α_ ef (twoImg L.f) L.c)
  let αpg_π' : pg ≫ L.shortPi' hg ≅ L.b ≫ normalCoim L.h :=
    (twoImg_isTwoMono L.h).isoOfCompIso
      (α_ pg (L.shortPi' hg) (twoImg L.h) ≪≫ whiskerLeftIso pg (L.shortPi'Iso hg) ≪≫
        (α_ pg (twoImg L.g) L.d).symm ≪≫ whiskerRightIso (normalCoimIso L.g) L.d ≪≫ L.ψ.symm ≪≫
        whiskerLeftIso L.b (normalCoimIso L.h).symm ≪≫ (α_ L.b (normalCoim L.h) (twoImg L.h)).symm)
  { A := twoImgObj L.f
    Y := twoImgObj L.g
    C := twoCokerObj (twoImg (twoKer L.g ≫ L.b))
    X := twoKerObj (twoCoim (L.c ≫ twoCoker L.g))
    Z := twoImgObj L.h
    a := L.shortEll hf
    b := L.shortPi hg
    topExact := L.isShortTwoExact_shortEll_shortPi htop hc_mono hf hg
    c := L.shortEll'
    d := L.shortPi' hg
    botExact := L.isShortTwoExact_shortEll'_shortPi' hb_epi hbot hg hh
    f := L.shortS hc_mono hf
    h := L.shortT hb_epi
    θf := (twoImg_isTwoMono L.g).isoOfCompIso
      (αℓ_ig ≪≫ whiskerRightIso (L.shortSIso hc_mono hf).symm L.c ≪≫
        α_ (L.shortS hc_mono hf) (twoKer (twoCoim (L.c ≫ twoCoker L.g))) L.c ≪≫
        whiskerLeftIso (L.shortS hc_mono hf) L.shortEll'Iso.symm ≪≫
        (α_ (L.shortS hc_mono hf) L.shortEll' (twoImg L.g)).symm)
    θh := hg.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso
      ((α_ pg (L.shortPi hg) (L.shortT hb_epi)).symm ≪≫
        whiskerRightIso (L.shortPiIso hg).symm (L.shortT hb_epi) ≪≫
        α_ L.b (twoCoker (twoImg (twoKer L.g ≫ L.b))) (L.shortT hb_epi) ≪≫
        whiskerLeftIso L.b (L.shortTIso hb_epi) ≪≫ αpg_π'.symm) }

/-- Explicit connecting 1-morphism `∂ : twoKerObj L.h ⟶ twoCokerObj L.f` for a snake ladder `L`
with short 2-exact rows (`\label{Def Partial}`). -/
noncomputable def connectingShort (L : SnakeLadder B)
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    twoKerObj L.h ⟶ twoCokerObj L.f :=
  let hb_epi : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  let hc_mono : IsNormalTwoMono L.c := ⟨L.Z, L.d, hbot.1⟩
  let z₁ := L.shortU₁ hb_epi ≫ (L.shortPureConfig₁ hb_epi hh).pureSnakeComparison
  let z₂_eqv := @IsEquivalence.asEquivalence _ _ _ _
    (L.shortPureConfig₂ htop hbot hf hg hh).pureSnakeComparison
    (L.shortPureConfig₂ htop hbot hf hg hh).isEquivalence_pureSnakeComparison
  let z₃ := (L.shortPureConfig₃ hc_mono hf).pureSnakeComparison ≫ L.shortV₃ hc_mono
  twoCoker L.kerB ≫ (z₁ ≫ z₂_eqv.inv ≫ z₃) ≫ twoKer L.cokerC

/-- Exactness of `L.connectingShort` at `twoKerObj L.h` and `twoCokerObj L.f`
(`\label{SS:Connecting}`, `\label{P:Shape}`). -/
theorem isTwoExact_connectingShort (L : SnakeLadder B)
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    let dConn := L.connectingShort htop hbot hf hg hh
    IsNormal1Cell dConn ∧ IsNormal1Cell L.kerB ∧ IsNormal1Cell L.cokerC ∧
    IsTwoExactPair L.kerB dConn ∧ IsTwoExactPair dConn L.cokerC := by
  intro dConn
  have hb_epi : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  have hc_mono : IsNormalTwoMono L.c := ⟨L.Z, L.d, hbot.1⟩
  have hbbar_norm : IsNormal1Cell L.kerB := L.isNormal1Cell_kerB_of_isNormalTwoEpi hb_epi
  have hcbar_norm : IsNormal1Cell L.cokerC := L.isNormal1Cell_cokerC_of_isNormalTwoMono hc_mono
  have hu₁ : IsEquivalence (L.shortU₁ hb_epi) := L.isEquivalence_shortU₁ hb_epi
  have hv₃ : IsEquivalence (L.shortV₃ hc_mono) := L.isEquivalence_shortV₃ hc_mono
  have hp₁ : IsEquivalence (L.shortPureConfig₁ hb_epi hh).pureSnakeComparison :=
    (L.shortPureConfig₁ hb_epi hh).isEquivalence_pureSnakeComparison
  have hp₂ : IsEquivalence (L.shortPureConfig₂ htop hbot hf hg hh).pureSnakeComparison :=
    (L.shortPureConfig₂ htop hbot hf hg hh).isEquivalence_pureSnakeComparison
  have hp₃ : IsEquivalence (L.shortPureConfig₃ hc_mono hf).pureSnakeComparison :=
    (L.shortPureConfig₃ hc_mono hf).isEquivalence_pureSnakeComparison
  let z₁ := L.shortU₁ hb_epi ≫ (L.shortPureConfig₁ hb_epi hh).pureSnakeComparison
  have hz₁ : IsEquivalence z₁ :=
    @isEquivalence_comp _ _ _ _ _ (L.shortU₁ hb_epi)
      (L.shortPureConfig₁ hb_epi hh).pureSnakeComparison hu₁ hp₁
  let z₂_eqv := @IsEquivalence.asEquivalence _ _ _ _
    (L.shortPureConfig₂ htop hbot hf hg hh).pureSnakeComparison hp₂
  let z₃ := (L.shortPureConfig₃ hc_mono hf).pureSnakeComparison ≫ L.shortV₃ hc_mono
  have hz₃ : IsEquivalence z₃ :=
    @isEquivalence_comp _ _ _ _ _ (L.shortPureConfig₃ hc_mono hf).pureSnakeComparison
      (L.shortV₃ hc_mono) hp₃ hv₃
  have hz₂₃ : IsEquivalence (z₂_eqv.inv ≫ z₃) :=
    @isEquivalence_comp _ _ _ _ _ z₂_eqv.inv z₃ inferInstance hz₃
  have hz : IsEquivalence (z₁ ≫ z₂_eqv.inv ≫ z₃) :=
    @isEquivalence_comp _ _ _ _ _ z₁ (z₂_eqv.inv ≫ z₃) hz₁ hz₂₃
  obtain ⟨hd_norm, hex_dc, hex_bd_fn⟩ := @isTwoExactPair_connecting_of_shape
    _ _ _ _ _ _ _ _ _ _ L.kerB _ (z₁ ≫ z₂_eqv.inv ≫ z₃) _ _
    (twoCoker_isNormalTwoEpi L.kerB) hz (twoKer_isTwoKernel L.cokerC) hcbar_norm
  exact ⟨hd_norm, hbbar_norm, hcbar_norm,
    hex_bd_fn (twoCoker_isTwoCokernel L.kerB) hbbar_norm, hex_dc⟩

/-- Short-row Snake Lemma in a 2-di-exact 2-category (`\label{SS:Construction}`,
`\label{SS:Connecting}`). -/
theorem exists_connecting_short (L : SnakeLadder B)
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧ IsNormal1Cell L.kerB ∧ IsNormal1Cell L.cokerC ∧
      IsTwoExactPair L.kerB dConn ∧ IsTwoExactPair dConn L.cokerC :=
  ⟨L.connectingShort htop hbot hf hg hh, L.isTwoExact_connectingShort htop hbot hf hg hh⟩

/-- Explicit connecting 1-morphism `∂ : twoKerObj L.h ⟶ twoCokerObj L.f` for an arbitrary snake
ladder `L` with 2-exact rows (`\label{Snake General 2D}`, `\label{SS:GeneralCase}`). -/
noncomputable def connecting (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    twoKerObj L.h ⟶ twoCokerObj L.f :=
  L.kerCorestrictEquiv hb_epi.isTwoEpi ≫
    (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).connectingShort
      (L.isShortTwoExact_reducedShortLadder_top htop hb_epi hc_mono.isTwoMono)
      (L.isShortTwoExact_reducedShortLadder_bot hb_epi.isTwoEpi hc_mono hbot)
      (L.isNormal1Cell_restrictF hc_mono.isTwoMono hf) hg
      (L.isNormal1Cell_corestrictH hb_epi.isTwoEpi hh) ≫
    L.cokerRestrictEquiv hc_mono.isTwoMono

/-- Full six-term 2-exactness of the explicit connecting 1-morphism `L.connecting`
(`\label{Snake General 2D}`). -/
theorem isTwoExact_connecting (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    let dConn := L.connecting htop hb_epi hc_mono hbot hf hg hh
    IsNormal1Cell dConn ∧
    IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
    IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
    (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
    (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) := by
  obtain ⟨hd₀, hb₀, hc₀, hex₁, hex₂⟩ :=
    (L.reducedShortLadder hc_mono.isTwoMono hb_epi.isTwoEpi).isTwoExact_connectingShort
      (L.isShortTwoExact_reducedShortLadder_top htop hb_epi hc_mono.isTwoMono)
      (L.isShortTwoExact_reducedShortLadder_bot hb_epi.isTwoEpi hc_mono hbot)
      (L.isNormal1Cell_restrictF hc_mono.isTwoMono hf) hg
      (L.isNormal1Cell_corestrictH hb_epi.isTwoEpi hh)
  exact snake_exact_of_short L htop hb_epi hc_mono hbot hf hh _ hd₀ hb₀ hc₀ hex₁ hex₂

/-- **The Two-Categorical Snake Lemma** (`\label{Snake General 2D}`): in a 2-di-exact 2-category
`B`, for any snake ladder `L` whose top row `A —a→ B₀ —b→ C → 0` and bottom row `0 → X —c→ Y —d→ Z`
are 2-exact (`IsTwoExactPair L.a L.b`, `IsNormalTwoEpi L.b`, `IsNormalTwoMono L.c`,
`IsTwoExactPair L.c L.d`) and whose verticals `L.f`, `L.g`, `L.h` are normal, there exists a normal
connecting 1-morphism `dConn : twoKerObj L.h ⟶ twoCokerObj L.f` such that the six-term sequence
`(L.kerA, L.kerB, dConn, L.cokerC, L.cokerD)` is 2-exact at all four interior positions; moreover,
if `L.a` is a 2-kernel of `L.b` then `L.kerA` is a 2-kernel of `L.kerB`, and if `L.d` is a
2-cokernel of `L.c` then `L.cokerD` is a 2-cokernel of `L.cokerC`. -/
theorem snake_lemma_twoDiExact (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  ⟨L.connecting htop hb_epi hc_mono hbot hf hg hh,
    L.isTwoExact_connecting htop hb_epi hc_mono hbot hf hg hh⟩

/-- **1-Categorical Snake Lemma in a Di-Exact Category** (`\label{Snake General}`): for any
di-exact 1-category `C` (`[IsTwoDiExact (LocallyDiscrete C)]`), any commutative snake ladder `L` in
`LocallyDiscrete C` with exact rows and normal verticals `L.f`, `L.g`, `L.h` admits a normal
connecting morphism making the six-term snake sequence exact, preserving outer kernels and
cokernels. -/
theorem snake_lemma_locallyDiscrete {C : Type u} [Category.{v} C]
    [IsTwoDiExact (LocallyDiscrete C)] (L : SnakeLadder (LocallyDiscrete C))
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  L.snake_lemma_twoDiExact htop hb_epi hc_mono hbot hf hg hh

/-- Abelian specialization of `\label{Snake General}` (`\label{Ex DiExact}`): for any abelian
category `C`, `LocallyDiscrete C` is automatically 2-di-exact and every morphism is normal. -/
theorem snake_lemma_locallyDiscrete_abelian {C : Type u} [Category.{v} C] [Abelian C]
    (L : SnakeLadder (LocallyDiscrete C))
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  L.snake_lemma_locallyDiscrete htop hb_epi hc_mono hbot
    (isNormal1Cell_locallyDiscrete L.f)
    (isNormal1Cell_locallyDiscrete L.g)
    (isNormal1Cell_locallyDiscrete L.h)

end SnakeLadder

end TwoDiExactSnake

end Papers.arxiv_2609_06428

