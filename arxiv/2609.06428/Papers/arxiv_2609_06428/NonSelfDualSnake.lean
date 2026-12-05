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

public import Papers.arxiv_2609_06428.SnakeLemma

/-!
# The Non-Self-Dual Two-Categorical Snake Lemma

This module formalizes Sections 9.3–9.5 of Caviglia–Mesiti–Van der Linden, *A two-categorical
Snake Lemma* (`arXiv:2609.06428v1`): the non-self-dual Two-Categorical Snake Lemma in a 2-z-exact
strict bicategory satisfying `DinversionPreservesNormality` (`DPN`) together with either closure of
normal 2-epimorphisms under composition (`IsNormalTwoEpiClosed`, `NEC`) or closure of normal
2-monomorphisms under composition (`IsNormalTwoMonoClosed`, `NMC`).

## Main declarations

- `SnakeLadder.exists_nsdEpi`: non-self-dual epimorphism factorisation (`\label{L:NSDEpi}`).
- `SnakeLadder.exists_nsdKappa`: essentially unique bipullback 2-kernel construction of `κ`
  (`\label{P:NSDKappa}`).
- `SnakeLadder.isNormal1Cell_cokerC_of_dpn_nec`,
  `SnakeLadder.exists_normal_image_c_comp_twoCoker_g_of_dpn_nec`: normality of `L.c ≫ twoCoker L.g`
  and `L.cokerC` together with the normal image factorisation `twoCoker κ ≫ μ`
  (`\label{P:NSDcbar}`).
- `SnakeLadder.exists_antinormal_kerB_of_dpn_nec`,
  `SnakeLadder.isNormal1Cell_kerB_of_dpn_nec`: antinormal decomposition `m₁ ≫ e₁ ≅ L.kerB` with
  dinversion `α ≫ ρ` and normality of `L.kerB` (`\label{P:NSDbbar}`).
- `SnakeLadder.exists_nsdLambda`: normal 2-monomorphism `λ : twoImgObj L.f ⟶ twoKerObj t`
  (`\label{P:NSDLambda}`).
- `SnakeLadder.exists_nsdChain`: chain of equivalences
  `twoCokerObj L.kerB ≌ twoCokerObj (α ≫ ρ) ≌ twoCokerObj λ` and
  `twoKerObj v ≌ twoKerObj L.cokerC` (`\label{L:NSDChain}`).
- `SnakeLadder.exists_connecting_short_of_dpn_nec`,
  `SnakeLadder.snake_lemma_of_dpn_of_nec`, `SnakeLadder.snake_lemma_of_dpn_of_nmc`: short-row and
  general non-self-dual Two-Categorical Snake Lemma (`\label{T:SnakeNonSelfDual}`).

## Source correspondence

Compiled source: `snake.tex` (`arXiv:2609.06428v1`, §9.3–9.5).

- `\label{L:NSDEpi}`: `SnakeLadder.exists_nsdEpi`.
- `\label{P:NSDKappa}`: `SnakeLadder.exists_nsdKappa`.
- `\label{P:NSDcbar}`: `SnakeLadder.isNormal1Cell_cokerC_of_dpn_nec`,
  `SnakeLadder.exists_normal_image_c_comp_twoCoker_g_of_dpn_nec`.
- `\label{P:NSDbbar}`: `SnakeLadder.exists_antinormal_kerB_of_dpn_nec`,
  `SnakeLadder.isNormal1Cell_kerB_of_dpn_nec`.
- `\label{P:NSDLambda}`: `SnakeLadder.exists_nsdLambda`.
- `\label{L:NSDChain}`: `SnakeLadder.exists_nsdChain`.
- `\label{T:SnakeNonSelfDual}`: `SnakeLadder.exists_connecting_short_of_dpn_nec`,
  `SnakeLadder.snake_lemma_of_dpn_of_nec`, `SnakeLadder.snake_lemma_of_dpn_of_nmc`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite

universe w v u

section NonSelfDualSnake

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [IsTwoZExact B]

namespace SnakeLadder

section NECOnly

variable [IsNormalTwoEpiClosed B] (L : SnakeLadder B)

/-- Non-self-dual epimorphism lemma (`\label{L:NSDEpi}`): under `IsNormalTwoEpiClosed`, if `L.b` is
a normal 2-epimorphism and `L.g`, `L.h` are normal, then `e := L.b ≫ normalCoim L.h` is a normal
2-epimorphism, `twoKer L.g ≫ e` is essentially null, and `e` factors through `normalCoim L.g` via
a normal 2-epimorphism `t : twoImgObj L.g ⟶ twoImgObj L.h`. -/
theorem exists_nsdEpi (hb : IsNormalTwoEpi L.b) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    let e := L.b ≫ normalCoim L.h
    IsNormalTwoEpi e ∧ IsEssNull (twoKer L.g ≫ e) ∧
      ∃ t : twoImgObj L.g ⟶ twoImgObj L.h,
        IsNormalTwoEpi t ∧ Nonempty (normalCoim L.g ≫ t ≅ e) ∧
        Nonempty (t ≫ twoImg L.h ≅ twoImg L.g ≫ L.d) := by
  intro e
  have he_epi : IsNormalTwoEpi e := IsNormalTwoEpiClosed.comp hb hh.isNormalTwoEpi_normalCoim
  have hkg_e_ih : IsEssNull ((twoKer L.g ≫ e) ≫ twoImg L.h) :=
    ((twoKer_comp_isEssNull L.g).comp_right L.d).of_iso
      (α_ (twoKer L.g) L.g L.d ≪≫ whiskerLeftIso (twoKer L.g) L.ψ.symm ≪≫
        whiskerLeftIso (twoKer L.g) (whiskerLeftIso L.b (normalCoimIso L.h).symm) ≪≫
        whiskerLeftIso (twoKer L.g) (α_ L.b (normalCoim L.h) (twoImg L.h)).symm ≪≫
        (α_ (twoKer L.g) e (twoImg L.h)).symm)
  have hkg_e : IsEssNull (twoKer L.g ≫ e) := (twoImg_isTwoMono L.h).reflectsNull _ hkg_e_ih
  obtain ⟨t, ⟨αt⟩⟩ := hg.isShortTwoExact_normalCoim.2.exists_factor e hkg_e
  have ht_epi : IsNormalTwoEpi t :=
    isNormalTwoEpi_of_comp_isTwoEpi αt (hg.isNormalTwoEpi_normalCoim.isTwoEpi) he_epi
  have αt_d : t ≫ twoImg L.h ≅ twoImg L.g ≫ L.d :=
    hg.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso
      ((α_ (normalCoim L.g) t (twoImg L.h)).symm ≪≫ whiskerRightIso αt.symm (twoImg L.h) ≪≫
        α_ L.b (normalCoim L.h) (twoImg L.h) ≪≫ whiskerLeftIso L.b (normalCoimIso L.h) ≪≫
        L.ψ ≪≫ whiskerRightIso (normalCoimIso L.g).symm L.d ≪≫
        α_ (normalCoim L.g) (twoImg L.g) L.d)
  exact ⟨he_epi, hkg_e, t, ht_epi, ⟨αt.symm⟩, ⟨αt_d⟩⟩

omit [IsNormalTwoEpiClosed B] in
/-- Non-self-dual bipullback 2-kernel lemma (`\label{P:NSDKappa}`): given
`t : twoImgObj L.g ⟶ twoImgObj L.h` with `t ≫ twoImg L.h ≅ twoImg L.g ≫ L.d`, when `(L.c, L.d)`
is short 2-exact, `twoKer t ≫ twoImg L.g` lifts along `L.c` to an essentially unique 1-morphism
`κ : twoKerObj t ⟶ L.X` that is a 2-kernel of `L.c ≫ twoCoker L.g` (and in particular a normal
2-monomorphism). -/
theorem exists_nsdKappa (hbot : IsShortTwoExact L.c L.d)
    (t : twoImgObj L.g ⟶ twoImgObj L.h)
    (ht_epi : IsNormalTwoEpi t) (αtd : t ≫ twoImg L.h ≅ twoImg L.g ≫ L.d) :
    ∃ κ : twoKerObj t ⟶ L.X,
      IsNormalTwoMono κ ∧ Nonempty (κ ≫ L.c ≅ twoKer t ≫ twoImg L.g) ∧
      IsTwoKernel κ (L.c ≫ twoCoker L.g) ∧
      (∀ κ' : twoKerObj t ⟶ L.X,
        Nonempty (κ' ≫ L.c ≅ twoKer t ≫ twoImg L.g) → Nonempty (κ' ≅ κ)) := by
  have hkt_d : IsEssNull ((twoKer t ≫ twoImg L.g) ≫ L.d) :=
    ((twoKer_comp_isEssNull t).comp_right (twoImg L.h)).of_iso
      (α_ (twoKer t) t (twoImg L.h) ≪≫ whiskerLeftIso (twoKer t) αtd ≪≫
        (α_ (twoKer t) (twoImg L.g) L.d).symm)
  obtain ⟨κ, ⟨ακ⟩⟩ := hbot.1.exists_factor (twoKer t ≫ twoImg L.g) hkt_d
  have hκ_mono : IsTwoMono κ :=
    isTwoMono_of_comp_faithful ακ
      ((twoKer_isTwoMono t).comp (twoImg_isTwoMono L.g)) hbot.1.isTwoMono.isFaithful1Cell
  have hpb : IsBipullback κ (twoKer t) L.c (twoImg L.g) ακ.symm :=
    (isBipullback_left_of_isTwoKernel_of_isTwoMono ακ αtd
      ht_epi.isShortTwoExact_twoKer.1 hbot.1 (twoImg_isTwoMono L.h)).symm
  have hker_κ : IsTwoKernel κ (L.c ≫ twoCoker L.g) :=
    hpb.isTwoKernel_of_isTwoKernel (twoImg_isTwoKernel L.g) hκ_mono
  refine ⟨κ, ⟨twoCokerObj L.g, L.c ≫ twoCoker L.g, hker_κ⟩, ⟨ακ.symm⟩, hker_κ, ?_⟩
  rintro κ' ⟨ακ'⟩
  exact ⟨hbot.1.isTwoMono.isoOfCompIso (ακ' ≪≫ ακ)⟩

end NECOnly

section DPNAndNEC

variable [DinversionPreservesNormality B] [IsNormalTwoEpiClosed B] (L : SnakeLadder B)

/-- Non-self-dual normality of `L.c ≫ twoCoker L.g` and `L.cokerC` (`\label{P:NSDcbar}`). -/
theorem isNormal1Cell_cokerC_of_dpn_nec (hb : IsNormalTwoEpi L.b)
    (hbot : IsShortTwoExact L.c L.d) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    IsNormal1Cell (L.c ≫ twoCoker L.g) ∧ IsNormal1Cell L.cokerC := by
  obtain ⟨-, -, t, ht_epi, -, ⟨αtd⟩⟩ := L.exists_nsdEpi hb hg hh
  have hcq_norm : IsNormal1Cell (L.c ≫ twoCoker L.g) := by
    refine (DinversionPreservesNormality.isNormal1Cell_comp_iff_dinversion
      ⟨L.Z, L.d, hbot.1⟩ (twoCoker_isNormalTwoEpi L.g)).2 ?_
    obtain ⟨u, hu, ⟨αu⟩⟩ := (twoImg_isTwoKernel L.g).exists_equivalence
      (twoKer_isTwoKernel (twoCoker L.g))
    obtain ⟨v, hv, ⟨αv⟩⟩ := (twoCoker_isTwoCokernel L.c).exists_equivalence hbot.2
    have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
    have hiso_dinv : t ≫ twoImg L.h ≅ u ≫ dinversion L.c (twoCoker L.g) ≫ v :=
      αtd ≪≫ whiskerRightIso αu L.d ≪≫ whiskerLeftIso (u ≫ twoKer (twoCoker L.g)) αv ≪≫
        α_ u (twoKer (twoCoker L.g)) (twoCoker L.c ≫ v) ≪≫
        whiskerLeftIso u (α_ (twoKer (twoCoker L.g)) (twoCoker L.c) v).symm
    exact (isNormal1Cell_iff_comp_equiv u v hiso_dinv).1
      ⟨twoImgObj L.h, t, twoImg L.h, ht_epi, twoImg_isNormalTwoMono L.h, ⟨Iso.refl _⟩⟩
  exact ⟨hcq_norm, isNormal1Cell_of_isTwoEpi_comp (twoCoker_isTwoEpi L.f)
    (hcq_norm.of_iso L.cokerCIso)⟩

/-- Proposition 9.3.3 (`\label{P:NSDcbar}`, full normal image factorisation statement): given a
2-kernel `κ` of `L.c ≫ twoCoker L.g` (as provided by `exists_nsdKappa`), `L.c ≫ twoCoker L.g` and
`L.cokerC` are normal, and the normal image factorisation of `L.c ≫ twoCoker L.g` may be written
`twoCoker κ ≫ μ` with `μ : twoCokerObj κ ⟶ twoCokerObj L.g` a normal 2-monomorphism. -/
theorem exists_normal_image_c_comp_twoCoker_g_of_dpn_nec (hb : IsNormalTwoEpi L.b)
    (hbot : IsShortTwoExact L.c L.d) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    {K : B} (κ : K ⟶ L.X) (hκ_ker : IsTwoKernel κ (L.c ≫ twoCoker L.g)) :
    IsNormal1Cell (L.c ≫ twoCoker L.g) ∧ IsNormal1Cell L.cokerC ∧
      ∃ μ : twoCokerObj κ ⟶ twoCokerObj L.g,
        IsNormalTwoMono μ ∧ Nonempty (twoCoker κ ≫ μ ≅ L.c ≫ twoCoker L.g) := by
  obtain ⟨hcq_norm, hcbar_norm⟩ := L.isNormal1Cell_cokerC_of_dpn_nec hb hbot hg hh
  have _ : IsEquivalence (coimToImg (L.c ≫ twoCoker L.g)) := hcq_norm.isEquivalence_coimToImg
  have hκ_coim : IsTwoCokernel κ (twoCoim (L.c ≫ twoCoker L.g)) :=
    (twoKer_isTwoKernel (L.c ≫ twoCoker L.g)).exists_equivalence hκ_ker |> fun ⟨uκ, huκ, ⟨αuκ⟩⟩ ↦
      let _ : IsEquivalence uκ := huκ
      (isTwoCokernel_iff_of_comp_isTwoEpi (twoCoim (L.c ≫ twoCoker L.g)) αuκ
        (IsEquivalence.isTwoEpi uκ)).1 (twoCoim_isTwoCokernel (L.c ≫ twoCoker L.g))
  obtain ⟨uκ', huκ', ⟨αuκ'⟩⟩ := (twoCoker_isTwoCokernel κ).exists_equivalence hκ_coim
  have _ : IsEquivalence uκ' := huκ'
  let μ : twoCokerObj κ ⟶ twoCokerObj L.g :=
    uκ' ≫ coimToImg (L.c ≫ twoCoker L.g) ≫ twoImg (L.c ≫ twoCoker L.g)
  have hμ_norm : IsNormalTwoMono μ :=
    ((twoImg_isNormalTwoMono (L.c ≫ twoCoker L.g)).comp_equiv_left
      (coimToImg (L.c ≫ twoCoker L.g))).comp_equiv_left uκ'
  have hμ_cq : twoCoker κ ≫ μ ≅ L.c ≫ twoCoker L.g :=
    (α_ (twoCoker κ) uκ' (coimToImg _ ≫ twoImg _)).symm ≪≫
      whiskerRightIso αuκ'.symm (coimToImg _ ≫ twoImg _) ≪≫ coimToImgIso (L.c ≫ twoCoker L.g)
  exact ⟨hcq_norm, hcbar_norm, μ, hμ_norm, ⟨hμ_cq⟩⟩

omit [IsNormalTwoEpiClosed B] in
/-- Antinormal decomposition `m₁ ≫ e₁ ≅ L.kerB` whose dinversion is equivalent to `α ≫ ρ`, together
with `(α ≫ ρ) ≫ κ ≅ L.f` and `IsNormal1Cell L.kerB` (`\label{P:NSDbbar}`). -/
theorem exists_antinormal_kerB_of_dpn_nec
    (htop : IsShortTwoExact L.a L.b)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h)
    (he_epi : IsNormalTwoEpi (L.b ≫ normalCoim L.h))
    (hkg_e : IsEssNull (twoKer L.g ≫ (L.b ≫ normalCoim L.h)))
    {t : twoImgObj L.g ⟶ twoImgObj L.h}
    (αt_e : normalCoim L.g ≫ t ≅ L.b ≫ normalCoim L.h)
    {κ : twoKerObj t ⟶ L.X} (hκ_mono : IsTwoMono κ) (hc_mono : IsTwoMono L.c)
    (ακ_c : κ ≫ L.c ≅ twoKer t ≫ twoImg L.g) :
    let e := L.b ≫ normalCoim L.h
    ∃ (m₁ : twoKerObj L.g ⟶ twoKerObj e) (e₁ : twoKerObj e ⟶ twoKerObj L.h)
      (α : L.A ⟶ twoKerObj e) (ρ : twoKerObj e ⟶ twoKerObj t)
      (w₁ : L.A ⟶ twoKerObj e₁) (w₂ : twoCokerObj m₁ ⟶ twoKerObj t),
      IsNormalTwoMono m₁ ∧ IsNormalTwoEpi e₁ ∧
      Nonempty (m₁ ≫ e₁ ≅ L.kerB) ∧
      IsEquivalence w₁ ∧ IsEquivalence w₂ ∧
      Nonempty (α ≫ ρ ≅ w₁ ≫ dinversion m₁ e₁ ≫ w₂) ∧
      Nonempty ((α ≫ ρ) ≫ κ ≅ L.f) ∧
      IsNormal1Cell (dinversion m₁ e₁) ∧ IsNormal1Cell L.kerB := by
  intro e
  have hea_null : IsEssNull (L.a ≫ e) :=
    (htop.1.comp_isEssNull.comp_right (normalCoim L.h)).of_iso (α_ L.a L.b (normalCoim L.h))
  let α := twoKerLift e L.a hea_null
  let α_iso : α ≫ twoKer e ≅ L.a := (twoKerLiftIso e L.a hea_null).symm
  have hα_mono : IsNormalTwoMono α :=
    isNormalTwoMono_of_comp_isTwoMono α_iso.symm (twoKer_isTwoMono e) ⟨L.C, L.b, htop.1⟩
  let m₁ := twoKerLift e (twoKer L.g) hkg_e
  let m₁_iso : m₁ ≫ twoKer e ≅ twoKer L.g := (twoKerLiftIso e (twoKer L.g) hkg_e).symm
  have hm₁_mono : IsNormalTwoMono m₁ :=
    isNormalTwoMono_of_comp_isTwoMono m₁_iso.symm (twoKer_isTwoMono e) (twoKer_isNormalTwoMono L.g)
  let P_a : PureConfiguration B :=
    { A := L.A, Y := L.B₀, C := L.C, X := twoKerObj e, Z := twoImgObj L.h
      a := L.a, b := L.b, topExact := htop
      c := twoKer e, d := e, botExact := he_epi.isShortTwoExact_twoKer
      f := α, h := normalCoim L.h, θf := α_iso.symm, θh := Iso.refl _ }
  obtain ⟨u, hu, ⟨αu⟩⟩ := (twoKer_isTwoKernel (normalCoim L.h)).exists_equivalence
    hh.isShortTwoExact_normalCoim.1
  have _ : IsEquivalence u := hu
  let e₁ : twoKerObj e ⟶ twoKerObj L.h := twoCoker α ≫ P_a.pureSnakeComparison ≫ u
  have he₁_epi : IsNormalTwoEpi e₁ :=
    (twoCoker_isNormalTwoEpi α).comp_equiv_right (P_a.pureSnakeComparison ≫ u)
  have he₁_kh : e₁ ≫ twoKer L.h ≅ twoKer e ≫ L.b :=
    α_ (twoCoker α) (P_a.pureSnakeComparison ≫ u) (twoKer L.h) ≪≫
      whiskerLeftIso (twoCoker α) (α_ P_a.pureSnakeComparison u (twoKer L.h) ≪≫
        whiskerLeftIso P_a.pureSnakeComparison αu.symm) ≪≫
      P_a.pureSnakeComparisonIso
  let P_g : PureConfiguration B :=
    { A := twoKerObj L.g, Y := L.B₀, C := twoImgObj L.g, X := twoKerObj e, Z := twoImgObj L.h
      a := twoKer L.g, b := normalCoim L.g, topExact := hg.isShortTwoExact_normalCoim
      c := twoKer e, d := e, botExact := he_epi.isShortTwoExact_twoKer
      f := m₁, h := t, θf := m₁_iso.symm, θh := αt_e }
  let ρ : twoKerObj e ⟶ twoKerObj t := twoCoker m₁ ≫ P_g.pureSnakeComparison
  have hρ_cok : IsTwoCokernel m₁ ρ :=
    (twoCoker_isTwoCokernel m₁).of_equiv_right P_g.pureSnakeComparison (Iso.refl _)
  have hρ_kt : ρ ≫ twoKer t ≅ twoKer e ≫ normalCoim L.g :=
    α_ (twoCoker m₁) P_g.pureSnakeComparison (twoKer t) ≪≫ P_g.pureSnakeComparisonIso
  have hm₁e₁ : m₁ ≫ e₁ ≅ L.kerB :=
    (twoKer_isTwoMono L.h).isoOfCompIso
      (α_ m₁ e₁ (twoKer L.h) ≪≫ whiskerLeftIso m₁ he₁_kh ≪≫
        (α_ m₁ (twoKer e) L.b).symm ≪≫ whiskerRightIso m₁_iso L.b ≪≫ L.kerBIso)
  have hcomp_κ : (α ≫ ρ) ≫ κ ≅ L.f :=
    hc_mono.isoOfCompIso
      (α_ (α ≫ ρ) κ L.c ≪≫ whiskerLeftIso (α ≫ ρ) ακ_c ≪≫
        (α_ (α ≫ ρ) (twoKer t) (twoImg L.g)).symm ≪≫
        whiskerRightIso (α_ α ρ (twoKer t) ≪≫ whiskerLeftIso α hρ_kt ≪≫
          (α_ α (twoKer e) (normalCoim L.g)).symm ≪≫
          whiskerRightIso α_iso (normalCoim L.g)) (twoImg L.g) ≪≫
        α_ L.a (normalCoim L.g) (twoImg L.g) ≪≫ whiskerLeftIso L.a (normalCoimIso L.g) ≪≫ L.φ)
  have hk_e₁ : IsTwoKernel α e₁ := by
    have _ : IsEquivalence (P_a.pureSnakeComparison ≫ u) :=
      isEquivalence_comp P_a.pureSnakeComparison u
    exact (isTwoKernel_iff_of_comp_isTwoMono α (Iso.refl e₁)
      (IsEquivalence.isTwoMono (P_a.pureSnakeComparison ≫ u))).2
        (hα_mono.isTwoKernel_of_isTwoCokernel (twoCoker_isTwoCokernel α))
  obtain ⟨w₁, hw₁, ⟨αw₁⟩⟩ := hk_e₁.exists_equivalence (twoKer_isTwoKernel e₁)
  obtain ⟨w₂, hw₂, ⟨αw₂⟩⟩ := (twoCoker_isTwoCokernel m₁).exists_equivalence hρ_cok
  have _ : IsEquivalence w₁ := hw₁; have _ : IsEquivalence w₂ := hw₂
  have hiso_dinv : α ≫ ρ ≅ w₁ ≫ dinversion m₁ e₁ ≫ w₂ :=
    whiskerRightIso αw₁ ρ ≪≫ α_ w₁ (twoKer e₁) ρ ≪≫ whiskerLeftIso w₁
      (whiskerLeftIso (twoKer e₁) αw₂ ≪≫ (α_ (twoKer e₁) (twoCoker m₁) w₂).symm)
  have hdinv_norm : IsNormal1Cell (dinversion m₁ e₁) :=
    (isNormal1Cell_iff_comp_equiv w₁ w₂ hiso_dinv).1
      (isNormal1Cell_of_comp_isTwoMono hκ_mono (hf.of_iso hcomp_κ.symm))
  have hbbar_norm : IsNormal1Cell L.kerB :=
    ((DinversionPreservesNormality.isNormal1Cell_comp_iff_dinversion hm₁_mono he₁_epi).2
      hdinv_norm).of_iso hm₁e₁
  exact ⟨m₁, e₁, α, ρ, w₁, w₂, hm₁_mono, he₁_epi, ⟨hm₁e₁⟩, hw₁, hw₂,
    ⟨hiso_dinv⟩, ⟨hcomp_κ⟩, hdinv_norm, hbbar_norm⟩

/-- Proposition 9.3.4 (`\label{P:NSDbbar}`): under `DPN` and `NEC`, for a short-row snake ladder
with normal verticals, the induced 2-kernel map `L.kerB` is normal. -/
theorem isNormal1Cell_kerB_of_dpn_nec
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    IsNormal1Cell L.kerB := by
  obtain ⟨he_epi, hkg_e, t, ht_epi, ⟨αt_e⟩, ⟨αtd⟩⟩ := L.exists_nsdEpi ⟨L.A, L.a, htop.2⟩ hg hh
  obtain ⟨κ, hκ_mono, ⟨ακ_c⟩, -, -⟩ := L.exists_nsdKappa hbot t ht_epi αtd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbbar_norm⟩ :=
    L.exists_antinormal_kerB_of_dpn_nec htop hf hg hh he_epi hkg_e αt_e
      hκ_mono.isTwoMono hbot.1.isTwoMono ακ_c
  exact hbbar_norm

omit [DinversionPreservesNormality B] [IsNormalTwoEpiClosed B] in
/-- Proposition 9.4.1 (`\label{P:NSDLambda}`): given `αρ : L.A ⟶ K` and a 2-monomorphism
`κ : K ⟶ L.X` satisfying `αρ ≫ κ ≅ L.f`, when `L.f` is normal there exists a normal
2-monomorphism `lam : twoImgObj L.f ⟶ K` satisfying `normalCoim L.f ≫ lam ≅ αρ` and
`lam ≫ κ ≅ twoImg L.f`. -/
theorem exists_nsdLambda (hf : IsNormal1Cell L.f) {K : B} (αρ : L.A ⟶ K) (κ : K ⟶ L.X)
    (hκ_mono : IsTwoMono κ) (hcomp_κ : αρ ≫ κ ≅ L.f) :
    ∃ lam : twoImgObj L.f ⟶ K,
      IsNormalTwoMono lam ∧ Nonempty (normalCoim L.f ≫ lam ≅ αρ) ∧
      Nonempty (lam ≫ κ ≅ twoImg L.f) := by
  have hkf_αρ : IsEssNull (twoKer L.f ≫ αρ) :=
    hκ_mono.reflectsNull _
      (((twoKer_comp_isEssNull L.f).of_iso (whiskerLeftIso (twoKer L.f) hcomp_κ.symm)).of_iso
        (α_ (twoKer L.f) αρ κ).symm)
  obtain ⟨lam, ⟨αlam⟩⟩ := hf.isShortTwoExact_normalCoim.2.exists_factor αρ hkf_αρ
  have hlam_κ : lam ≫ κ ≅ twoImg L.f :=
    hf.isNormalTwoEpi_normalCoim.isTwoEpi.isoOfCompIso
      ((α_ (normalCoim L.f) lam κ).symm ≪≫ whiskerRightIso αlam.symm κ ≪≫
        hcomp_κ ≪≫ (normalCoimIso L.f).symm)
  have hlam_norm : IsNormalTwoMono lam :=
    isNormalTwoMono_of_comp_isTwoMono hlam_κ.symm hκ_mono (twoImg_isNormalTwoMono L.f)
  exact ⟨lam, hlam_norm, ⟨αlam.symm⟩, ⟨hlam_κ⟩⟩

omit [DinversionPreservesNormality B] [IsNormalTwoEpiClosed B] in
/-- Lemma 9.4.2 (`\label{L:NSDChain}`): chain of equivalences
`twoCokerObj L.kerB ≌ twoCokerObj αρ ≌ twoCokerObj lam` and
`twoKerObj v ≌ twoKerObj L.cokerC` assembling the non-self-dual connecting 1-cell. -/
theorem exists_nsdChain (hf : IsNormal1Cell L.f)
    {E K : B} {m₁ : twoKerObj L.g ⟶ E} {e₁ : E ⟶ twoKerObj L.h}
    (he₁_epi : IsNormalTwoEpi e₁) (hm₁e₁ : m₁ ≫ e₁ ≅ L.kerB)
    {αρ : L.A ⟶ K} {w₁ : L.A ⟶ twoKerObj e₁} {w₂ : twoCokerObj m₁ ⟶ K}
    [IsEquivalence w₁] [IsEquivalence w₂] (hiso_dinv : αρ ≅ w₁ ≫ dinversion m₁ e₁ ≫ w₂)
    {lam : twoImgObj L.f ⟶ K} (αlam : normalCoim L.f ≫ lam ≅ αρ)
    {κ : K ⟶ L.X} {v : twoCokerObj L.f ⟶ twoCokerObj κ} (αv : twoCoker L.f ≫ v ≅ twoCoker κ)
    {μ : twoCokerObj κ ⟶ twoCokerObj L.g} (hμ_mono : IsTwoMono μ)
    (hμ_cq : twoCoker κ ≫ μ ≅ L.c ≫ twoCoker L.g) :
    Nonempty (twoCokerObj L.kerB ≌ twoCokerObj αρ) ∧
    Nonempty (twoCokerObj αρ ≌ twoCokerObj lam) ∧
    Nonempty (twoKerObj v ≌ twoKerObj L.cokerC) := by
  let ew₂ := IsEquivalence.asEquivalence w₂
  have hcok_dinv_αρ : IsTwoCokernel (dinversion m₁ e₁) (w₂ ≫ twoCoker αρ) := by
    have h1 : IsTwoCokernel (w₁ ≫ dinversion m₁ e₁ ≫ w₂) (twoCoker αρ) :=
      (twoCoker_isTwoCokernel αρ).of_iso hiso_dinv
    have h2 : IsTwoCokernel (dinversion m₁ e₁ ≫ w₂) (twoCoker αρ) :=
      (isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker αρ) (Iso.refl _)
        (IsEquivalence.isTwoEpi w₁)).1 h1
    refine (isTwoCokernel_iff _ _).2 ⟨h2.comp_isEssNull.of_iso
        (α_ (dinversion m₁ e₁) w₂ (twoCoker αρ)), fun Z z hz ↦ ?_,
      (IsEquivalence.isTwoEpi w₂).comp (twoCoker_isTwoEpi αρ)⟩
    obtain ⟨y, ⟨β⟩⟩ := h2.exists_factor (ew₂.inv ≫ z)
      (hz.of_iso (whiskerRightIso ((ρ_ (dinversion m₁ e₁)).symm ≪≫
        whiskerLeftIso (dinversion m₁ e₁) ew₂.unit ≪≫
        (α_ (dinversion m₁ e₁) w₂ ew₂.inv).symm) z ≪≫
        α_ (dinversion m₁ e₁ ≫ w₂) ew₂.inv z))
    exact ⟨y, ⟨(λ_ z).symm ≪≫ whiskerRightIso ew₂.unit z ≪≫ α_ w₂ ew₂.inv z ≪≫
      whiskerLeftIso w₂ β ≪≫ (α_ w₂ (twoCoker αρ) y).symm⟩⟩
  have hcok_αρ_lam : IsTwoCokernel αρ (twoCoker lam) :=
    (isTwoCokernel_iff_of_comp_isTwoEpi (twoCoker lam) αlam.symm
      hf.isNormalTwoEpi_normalCoim.isTwoEpi).2 (twoCoker_isTwoCokernel lam)
  let e_b_me := ((twoCoker_isTwoCokernel L.kerB).of_iso hm₁e₁.symm).equivOfIsTwoCokernel
    (twoCoker_isTwoCokernel (m₁ ≫ e₁))
  let e_me_dinv := dinversionTwoCokerEquiv m₁ he₁_epi
  let e_dinv_αρ := (twoCoker_isTwoCokernel (dinversion m₁ e₁)).equivOfIsTwoCokernel hcok_dinv_αρ
  let e_αρ_lam := (twoCoker_isTwoCokernel αρ).equivOfIsTwoCokernel hcok_αρ_lam
  have αcbar_vμ : v ≫ μ ≅ L.cokerC := (twoCoker_isTwoEpi L.f).isoOfCompIso
    ((α_ (twoCoker L.f) v μ).symm ≪≫ whiskerRightIso αv μ ≪≫ hμ_cq ≪≫ L.cokerCIso)
  have hker_v_cbar : IsTwoKernel (twoKer L.cokerC) v :=
    (isTwoKernel_iff_of_comp_isTwoMono (twoKer L.cokerC) αcbar_vμ.symm hμ_mono).1
      (twoKer_isTwoKernel L.cokerC)
  let e_v_cbar := (twoKer_isTwoKernel v).equivOfIsTwoKernel hker_v_cbar
  exact ⟨⟨(e_b_me.trans e_me_dinv).trans e_dinv_αρ⟩, ⟨e_αρ_lam⟩, ⟨e_v_cbar⟩⟩

/-- Short-row non-self-dual Snake Lemma under `DPN` and `NEC` (`\label{P:NSDbbar}`,
`\label{P:NSDLambda}`, `\label{L:NSDChain}`, `\label{T:SnakeNonSelfDual}`). -/
theorem exists_connecting_short_of_dpn_nec
    (htop : IsShortTwoExact L.a L.b) (hbot : IsShortTwoExact L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧ IsNormal1Cell L.kerB ∧ IsNormal1Cell L.cokerC ∧
      IsTwoExactPair L.kerB dConn ∧ IsTwoExactPair dConn L.cokerC := by
  have hb_epi : IsNormalTwoEpi L.b := ⟨L.A, L.a, htop.2⟩
  obtain ⟨he_epi, hkg_e, t, ht_epi, ⟨αt_e⟩, ⟨αtd⟩⟩ := L.exists_nsdEpi hb_epi hg hh
  obtain ⟨κ, hκ_mono, ⟨ακ_c⟩, hκ_ker, -⟩ := L.exists_nsdKappa hbot t ht_epi αtd
  obtain ⟨-, hcbar_norm, μ, hμ_norm, ⟨hμ_cq⟩⟩ :=
    L.exists_normal_image_c_comp_twoCoker_g_of_dpn_nec hb_epi hbot hg hh κ hκ_ker
  obtain ⟨m₁, e₁, α, ρ, w₁, w₂, -, he₁_epi, ⟨hm₁e₁⟩, hw₁, hw₂,
      ⟨hiso_dinv⟩, ⟨hcomp_κ⟩, -, hbbar_norm⟩ :=
    L.exists_antinormal_kerB_of_dpn_nec htop hf hg hh he_epi hkg_e αt_e
      hκ_mono.isTwoMono hbot.1.isTwoMono ακ_c
  have _ : IsEquivalence w₁ := hw₁; have _ : IsEquivalence w₂ := hw₂
  obtain ⟨lam, -, ⟨αlam⟩, ⟨hlam_κ⟩⟩ :=
    L.exists_nsdLambda hf (α ≫ ρ) κ hκ_mono.isTwoMono hcomp_κ
  have hfv_null : IsEssNull (L.f ≫ twoCoker κ) :=
    ((twoCoker_comp_isEssNull κ).comp_left (normalCoim L.f ≫ lam)).of_iso
      ((α_ (normalCoim L.f ≫ lam) κ (twoCoker κ)).symm ≪≫
        whiskerRightIso (α_ (normalCoim L.f) lam κ ≪≫
          whiskerLeftIso (normalCoim L.f) hlam_κ ≪≫ normalCoimIso L.f) (twoCoker κ))
  let v : twoCokerObj L.f ⟶ twoCokerObj κ := twoCokerDesc L.f (twoCoker κ) hfv_null
  let αv : twoCoker L.f ≫ v ≅ twoCoker κ := (twoCokerDescIso L.f (twoCoker κ) hfv_null).symm
  let P₂ : PureConfiguration B :=
    { A := twoImgObj L.f, Y := L.X, C := twoCokerObj L.f, X := twoKerObj t, Z := twoCokerObj κ
      a := twoImg L.f, b := twoCoker L.f, topExact := twoImg_isShortTwoExact L.f
      c := κ, d := twoCoker κ, botExact := hκ_mono.isShortTwoExact_twoCoker
      f := lam, h := v, θf := hlam_κ.symm, θh := αv }
  obtain ⟨⟨e_b_αρ⟩, ⟨e_αρ_lam⟩, ⟨e_v_cbar⟩⟩ :=
    L.exists_nsdChain hf he₁_epi hm₁e₁ hiso_dinv αlam αv hμ_norm.isTwoMono hμ_cq
  have _ : IsEquivalence P₂.pureSnakeComparison := P₂.isEquivalence_pureSnakeComparison
  have _ : IsEquivalence e_v_cbar.hom := e_v_cbar.isEquivalence_hom
  have _ : IsEquivalence e_αρ_lam.hom := e_αρ_lam.isEquivalence_hom
  have _ : IsEquivalence e_b_αρ.hom := e_b_αρ.isEquivalence_hom
  let z : twoCokerObj L.kerB ⟶ twoKerObj L.cokerC :=
    e_b_αρ.hom ≫ e_αρ_lam.hom ≫ P₂.pureSnakeComparison ≫ e_v_cbar.hom
  have _ : IsEquivalence (P₂.pureSnakeComparison ≫ e_v_cbar.hom) :=
    isEquivalence_comp P₂.pureSnakeComparison e_v_cbar.hom
  have _ : IsEquivalence (e_αρ_lam.hom ≫ P₂.pureSnakeComparison ≫ e_v_cbar.hom) :=
    isEquivalence_comp e_αρ_lam.hom _
  have _ : IsEquivalence z := isEquivalence_comp e_b_αρ.hom _
  let dConn : twoKerObj L.h ⟶ twoCokerObj L.f := twoCoker L.kerB ≫ z ≫ twoKer L.cokerC
  obtain ⟨hd_norm, hex_dc, hex_bd_fn⟩ := isTwoExactPair_connecting_of_shape
    (z := z) (twoCoker_isNormalTwoEpi L.kerB) (twoKer_isTwoKernel L.cokerC) hcbar_norm
  exact ⟨dConn, hd_norm, hbbar_norm, hcbar_norm,
    hex_bd_fn (twoCoker_isTwoCokernel L.kerB) hbbar_norm, hex_dc⟩

/-- **The Non-Self-Dual Two-Categorical Snake Lemma (`DPN` + `NEC`)**
(`\label{T:SnakeNonSelfDual}`): in a 2-z-exact strict bicategory satisfying
`DinversionPreservesNormality` and `IsNormalTwoEpiClosed`, for any snake ladder `L` with 2-exact
rows (`A —a→ B₀ —b→ C → 0` and `0 → X —c→ Y —d→ Z`) and normal verticals, there exists a normal
connecting 1-morphism `dConn : twoKerObj L.h ⟶ twoCokerObj L.f` making the six-term snake sequence
2-exact at all four interior positions. -/
theorem snake_lemma_of_dpn_of_nec (L : SnakeLadder B)
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  snake_reduction_of_short (fun L₀ ↦ L₀.exists_connecting_short_of_dpn_nec)
    L htop hb_epi hc_mono hbot hf hg hh

end DPNAndNEC

section DPNAndNMC

private theorem isTwoExactPair_of_equiv {A₁ A₂ C₁ C₂ D₁ D₂ : B} {f : A₁ ⟶ C₁} {g : C₁ ⟶ D₁}
    {f' : A₂ ⟶ C₂} {g' : C₂ ⟶ D₂} (u : A₁ ⟶ A₂) (w : C₁ ⟶ C₂) (v : D₁ ⟶ D₂)
    [IsEquivalence u] [IsEquivalence w] [IsEquivalence v]
    (hex : IsTwoExactPair f g) (αf : u ≫ f' ≅ f ≫ w) (αg : w ≫ g' ≅ g ≫ v) :
    IsTwoExactPair f' g' := by
  let ew := IsEquivalence.asEquivalence w; let eu := IsEquivalence.asEquivalence u
  have hf'_norm : IsNormal1Cell f' :=
    (isNormal1Cell_iff_comp_equiv eu.inv w ((λ_ f').symm ≪≫ whiskerRightIso eu.counit.symm f' ≪≫
      α_ eu.inv u f' ≪≫ whiskerLeftIso eu.inv αf)).2 hex.1
  have hg'_norm : IsNormal1Cell g' :=
    (isNormal1Cell_iff_comp_equiv ew.inv v ((λ_ g').symm ≪≫ whiskerRightIso ew.counit.symm g' ≪≫
      α_ ew.inv w g' ≪≫ whiskerLeftIso ew.inv αg)).2 hex.2.1
  have hk_ifw : IsTwoKernel (twoImg f ≫ w) g' := by
    refine (isTwoKernel_iff (twoImg f ≫ w) g').2 ⟨?_, fun Z z hz ↦ ?_,
      (twoImg_isTwoMono f).comp (IsEquivalence.isTwoMono w)⟩
    · exact ((hex.isTwoKernel_twoImg.comp_isEssNull.comp_right v).of_iso
        (α_ (twoImg f) g v ≪≫ whiskerLeftIso (twoImg f) αg.symm)).of_iso
        (α_ (twoImg f) w g').symm
    · have hz' : IsEssNull ((z ≫ ew.inv) ≫ g) :=
        (IsEquivalence.isTwoMono v).reflectsNull _
          (((hz.of_iso (whiskerRightIso ((ρ_ z).symm ≪≫ whiskerLeftIso z ew.counit.symm ≪≫
            (α_ z ew.inv w).symm) g' ≪≫ α_ (z ≫ ew.inv) w g')).of_iso
              (whiskerLeftIso (z ≫ ew.inv) αg)).of_iso (α_ (z ≫ ew.inv) g v).symm)
      obtain ⟨y, ⟨β⟩⟩ := hex.isTwoKernel_twoImg.exists_factor (z ≫ ew.inv) hz'
      exact ⟨y, ⟨(ρ_ z).symm ≪≫ whiskerLeftIso z ew.counit.symm ≪≫
        (α_ z ew.inv w).symm ≪≫ whiskerRightIso β w ≪≫ α_ y (twoImg f) w⟩⟩
  have hfac_f' : f' ≅ (eu.inv ≫ normalCoim f) ≫ (twoImg f ≫ w) :=
    (λ_ f').symm ≪≫ whiskerRightIso eu.counit.symm f' ≪≫ α_ eu.inv u f' ≪≫
      whiskerLeftIso eu.inv αf ≪≫
      whiskerLeftIso eu.inv (whiskerRightIso (normalCoimIso f).symm w) ≪≫
      whiskerLeftIso eu.inv (α_ (normalCoim f) (twoImg f) w) ≪≫
      (α_ eu.inv (normalCoim f) (twoImg f ≫ w)).symm
  obtain ⟨⟨t, ht, -, ⟨σ⟩⟩, -⟩ := normal_image_factorisation_unique
    hf'_norm.isNormalTwoEpi_normalCoim (twoImg_isNormalTwoMono f') (normalCoimIso f').symm
    (hex.1.isNormalTwoEpi_normalCoim.comp_equiv_left eu.inv).isTwoEpi
    ((twoImg_isTwoMono f).comp (IsEquivalence.isTwoMono w)) hfac_f'
  have _ : IsEquivalence t := ht
  exact (isTwoExactPair_iff_isTwoKernel_twoImg hf'_norm hg'_norm).2 (hk_ifw.of_equiv_left t σ.symm)

/-- Dual non-self-dual Two-Categorical Snake Lemma (`DPN` + `NMC`, `\label{T:SnakeNonSelfDual}`):
when normal 2-monomorphisms are closed under composition (`IsNormalTwoMonoClosed B`) instead of
normal 2-epimorphisms, passing to `L.op` yields the exact same conclusion. -/
theorem snake_lemma_of_dpn_of_nmc [DinversionPreservesNormality B] [IsNormalTwoMonoClosed B]
    (L : SnakeLadder B) (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) := by
  have _ : IsNormalTwoEpiClosed Bᵒᵖ := instIsNormalTwoEpiClosedOpposite
  obtain ⟨d_op, hd_op_norm, hex_cd_op, hex_dc_op, hex_ba_op, hex_ab_op, -, -⟩ :=
    L.op.snake_lemma_of_dpn_of_nec ((isTwoExactPair_op_iff L.c L.d).2 hbot)
      ((isNormalTwoEpi_op_iff L.c).2 hc_mono) ((isNormalTwoMono_op_iff L.b).2 hb_epi)
      ((isTwoExactPair_op_iff L.a L.b).2 htop)
      ((isNormal1Cell_op_iff L.h).2 hh) ((isNormal1Cell_op_iff L.g).2 hg)
      ((isNormal1Cell_op_iff L.f).2 hf)
  have hkh : IsTwoKernel (twoCoker L.op.f).unop L.h :=
    (isTwoCokernel_op_iff L.op.f.unop (twoCoker L.op.f).unop).1 (twoCoker_isTwoCokernel L.op.f)
  have hqg : IsTwoCokernel L.g (twoKer L.op.g).unop :=
    (isTwoKernel_op_iff (twoKer L.op.g).unop L.g).1 (twoKer_isTwoKernel L.g.op)
  have hkg : IsTwoKernel (twoCoker L.op.g).unop L.g :=
    (isTwoCokernel_op_iff L.op.g.unop (twoCoker L.op.g).unop).1 (twoCoker_isTwoCokernel L.op.g)
  have hqf : IsTwoCokernel L.f (twoKer L.op.h).unop :=
    (isTwoKernel_op_iff (twoKer L.op.h).unop L.f).1 (twoKer_isTwoKernel L.f.op)
  have hkf : IsTwoKernel (twoCoker L.op.h).unop L.f :=
    (isTwoCokernel_op_iff L.op.h.unop (twoCoker L.op.h).unop).1 (twoCoker_isTwoCokernel L.op.h)
  have hqh : IsTwoCokernel L.h (twoKer L.op.f).unop :=
    (isTwoKernel_op_iff (twoKer L.op.f).unop L.h).1 (twoKer_isTwoKernel L.h.op)
  obtain ⟨uH, huH, ⟨αuH⟩⟩ := (twoKer_isTwoKernel L.h).exists_equivalence hkh
  obtain ⟨uG, huG, ⟨αuG⟩⟩ := (twoKer_isTwoKernel L.g).exists_equivalence hkg
  obtain ⟨uF, huF, ⟨αuF⟩⟩ := (twoKer_isTwoKernel L.f).exists_equivalence hkf
  obtain ⟨vG, hvG, ⟨αvG⟩⟩ := (twoCoker_isTwoCokernel L.g).exists_equivalence hqg
  obtain ⟨vF', hvF', ⟨αvF'⟩⟩ := (twoCoker_isTwoCokernel L.f).exists_equivalence hqf
  obtain ⟨vZ, hvZ, ⟨αvZ⟩⟩ := (twoCoker_isTwoCokernel L.h).exists_equivalence hqh
  have _ : IsEquivalence uH := huH; have _ : IsEquivalence uG := huG
  have _ : IsEquivalence uF := huF; have _ : IsEquivalence vG := hvG
  have _ : IsEquivalence vF' := hvF'; have _ : IsEquivalence vZ := hvZ
  let evG := IsEquivalence.asEquivalence vG
  let evF' := IsEquivalence.asEquivalence vF'
  let evZ := IsEquivalence.asEquivalence vZ
  let dConn : twoKerObj L.h ⟶ twoCokerObj L.f := uH ≫ d_op.unop ≫ evF'.inv
  have hd_norm : IsNormal1Cell dConn :=
    (isNormal1Cell_iff_comp_equiv uH evF'.inv (Iso.refl _)).2
      ((isNormal1Cell_op_iff d_op.unop).1 hd_op_norm)
  have hkerA_sq : L.kerA ≫ uG ≅ uF ≫ L.op.cokerD.unop :=
    hkg.isTwoMono.isoOfCompIso
      (α_ L.kerA uG _ ≪≫ whiskerLeftIso L.kerA αuG.symm ≪≫ L.kerAIso.symm ≪≫
        whiskerRightIso αuF L.a ≪≫ α_ uF _ L.a ≪≫ whiskerLeftIso uF L.op.cokerDIso.unop2 ≪≫
        (α_ uF L.op.cokerD.unop _).symm)
  have hkerB_sq : L.kerB ≫ uH ≅ uG ≫ L.op.cokerC.unop :=
    hkh.isTwoMono.isoOfCompIso
      (α_ L.kerB uH _ ≪≫ whiskerLeftIso L.kerB αuH.symm ≪≫ L.kerBIso.symm ≪≫
        whiskerRightIso αuG L.b ≪≫ α_ uG _ L.b ≪≫ whiskerLeftIso uG L.op.cokerCIso.unop2 ≪≫
        (α_ uG L.op.cokerC.unop _).symm)
  have hcokerC_sq : vF' ≫ L.op.kerB.unop ≅ L.cokerC ≫ vG :=
    (twoCoker_isTwoEpi L.f).isoOfCompIso
      ((α_ (twoCoker L.f) vF' L.op.kerB.unop).symm ≪≫ whiskerRightIso αvF'.symm L.op.kerB.unop ≪≫
        L.op.kerBIso.symm.unop2 ≪≫ whiskerLeftIso L.c αvG ≪≫
        (α_ L.c (twoCoker L.g) vG).symm ≪≫ whiskerRightIso L.cokerCIso vG ≪≫
        α_ (twoCoker L.f) L.cokerC vG)
  have hcokerD_sq : vG ≫ L.op.kerA.unop ≅ L.cokerD ≫ vZ :=
    (twoCoker_isTwoEpi L.g).isoOfCompIso
      ((α_ (twoCoker L.g) vG L.op.kerA.unop).symm ≪≫ whiskerRightIso αvG.symm L.op.kerA.unop ≪≫
        L.op.kerAIso.symm.unop2 ≪≫ whiskerLeftIso L.d αvZ ≪≫
        (α_ L.d (twoCoker L.h) vZ).symm ≪≫ whiskerRightIso L.cokerDIso vZ ≪≫
        α_ (twoCoker L.g) L.cokerD vZ)
  let euH := IsEquivalence.asEquivalence uH
  have hd_sq_inv : euH.inv ≫ dConn ≅ d_op.unop ≫ evF'.inv :=
    (α_ euH.inv uH (d_op.unop ≫ evF'.inv)).symm ≪≫
      whiskerRightIso euH.counit (d_op.unop ≫ evF'.inv) ≪≫ λ_ (d_op.unop ≫ evF'.inv)
  have hcokC_sq_inv : evF'.inv ≫ L.cokerC ≅ L.op.kerB.unop ≫ evG.inv :=
    ((λ_ (L.op.kerB.unop ≫ evG.inv)).symm ≪≫
      whiskerRightIso evF'.counit.symm (L.op.kerB.unop ≫ evG.inv) ≪≫
      α_ evF'.inv vF' (L.op.kerB.unop ≫ evG.inv) ≪≫
      whiskerLeftIso evF'.inv ((α_ vF' L.op.kerB.unop evG.inv).symm ≪≫
        whiskerRightIso hcokerC_sq evG.inv ≪≫ α_ L.cokerC vG evG.inv ≪≫
        whiskerLeftIso L.cokerC evG.unit.symm ≪≫ ρ_ L.cokerC)).symm
  have hcokD_sq_inv : evG.inv ≫ L.cokerD ≅ L.op.kerA.unop ≫ evZ.inv :=
    ((λ_ (L.op.kerA.unop ≫ evZ.inv)).symm ≪≫
      whiskerRightIso evG.counit.symm (L.op.kerA.unop ≫ evZ.inv) ≪≫
      α_ evG.inv vG (L.op.kerA.unop ≫ evZ.inv) ≪≫
      whiskerLeftIso evG.inv ((α_ vG L.op.kerA.unop evZ.inv).symm ≪≫
        whiskerRightIso hcokerD_sq evZ.inv ≪≫ α_ L.cokerD vZ evZ.inv ≪≫
        whiskerLeftIso L.cokerD evZ.unit.symm ≪≫ ρ_ L.cokerD)).symm
  have hkerA_inv : (IsEquivalence.asEquivalence uF).inv ≫ L.kerA ≅
      L.op.cokerD.unop ≫ (IsEquivalence.asEquivalence uG).inv :=
    let euF := IsEquivalence.asEquivalence uF
    let euG := IsEquivalence.asEquivalence uG
    ((λ_ (L.op.cokerD.unop ≫ euG.inv)).symm ≪≫
      whiskerRightIso euF.counit.symm (L.op.cokerD.unop ≫ euG.inv) ≪≫
      α_ euF.inv uF (L.op.cokerD.unop ≫ euG.inv) ≪≫
      whiskerLeftIso euF.inv ((α_ uF L.op.cokerD.unop euG.inv).symm ≪≫
        whiskerRightIso hkerA_sq.symm euG.inv ≪≫ α_ L.kerA uG euG.inv ≪≫
        whiskerLeftIso L.kerA euG.unit.symm ≪≫ ρ_ L.kerA)).symm
  have hkerB_inv : (IsEquivalence.asEquivalence uG).inv ≫ L.kerB ≅
      L.op.cokerC.unop ≫ euH.inv :=
    let euG := IsEquivalence.asEquivalence uG
    ((λ_ (L.op.cokerC.unop ≫ euH.inv)).symm ≪≫
      whiskerRightIso euG.counit.symm (L.op.cokerC.unop ≫ euH.inv) ≪≫
      α_ euG.inv uG (L.op.cokerC.unop ≫ euH.inv) ≪≫
      whiskerLeftIso euG.inv ((α_ uG L.op.cokerC.unop euH.inv).symm ≪≫
        whiskerRightIso hkerB_sq.symm euH.inv ≪≫ α_ L.kerB uH euH.inv ≪≫
        whiskerLeftIso L.kerB euH.unit.symm ≪≫ ρ_ L.kerB)).symm
  exact ⟨dConn, hd_norm,
    isTwoExactPair_of_equiv (IsEquivalence.asEquivalence uF).inv
      (IsEquivalence.asEquivalence uG).inv euH.inv
      ((isTwoExactPair_op_iff L.op.cokerD.unop L.op.cokerC.unop).1 hex_ab_op)
      hkerA_inv hkerB_inv,
    isTwoExactPair_of_equiv (IsEquivalence.asEquivalence uG).inv euH.inv evF'.inv
      ((isTwoExactPair_op_iff L.op.cokerC.unop d_op.unop).1 hex_ba_op)
      hkerB_inv hd_sq_inv,
    isTwoExactPair_of_equiv euH.inv evF'.inv evG.inv
      ((isTwoExactPair_op_iff d_op.unop L.op.kerB.unop).1 hex_dc_op)
      hd_sq_inv hcokC_sq_inv,
    isTwoExactPair_of_equiv evF'.inv evG.inv evZ.inv
      ((isTwoExactPair_op_iff L.op.kerB.unop L.op.kerA.unop).1 hex_cd_op)
      hcokC_sq_inv hcokD_sq_inv,
    fun hab ↦ L.isTwoKernel_kerA hab hc_mono.isTwoMono,
    fun hcd ↦ L.isTwoCokernel_cokerD hcd hb_epi.isTwoEpi⟩

end DPNAndNMC

end SnakeLadder

end NonSelfDualSnake

end Papers.arxiv_2609_06428
