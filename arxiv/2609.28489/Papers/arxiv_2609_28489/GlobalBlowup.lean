module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Projective blowups: a formal
   and multicentered proof", arXiv:2609.28489, https://arxiv.org/abs/2609.28489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Papers.arxiv_2609_28489.GlobalGluing

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Global Blowup, Cartier Property, Universal Property, and Terminality

For a presented centre `Z : PreClos X` with finite index type `Z.indnumb`, this module constructs
the global Cartier presentation `blGlobPreClos Z` on `BlGlob Z`, establishes the universal property
of `BlGlob Z` in both its class-Cartier and presented-Cartier forms (`preProjBlowup_univProp_cars`,
`preProjBlowup_univProp`), proves independence of the chosen presentation up to unique isomorphism
over `X` (`preProjBlowup_rel`), defines the presentation-independent global blowup `GlobalBlowup Z`
for `Z : Clos X` with `[Finite Z.out.indnumb]`, and proves its universal property
(`globalBlowup_univProp`, `globalBlowupConceptualBlowup`) and terminality in the category
`CartierOver Z` (`globalBlowupIsTerminal`, `globalBlowup_isTerminal`), under standard Lean axioms.

## Main declarations

* `blGlobAffineCover`, `blGlobChartRingHom`, `blGlobAffineCover_f_over`, `blGlobPreClos`,
  `isPreCars_blGlobPreClos`, `blGlob_isCars`: global Cartier presentation on `BlGlob Z`.
* `blGlob_hom_ext_of_comp`, `existsUnique_blGlob_hom_of_comp`, `preProjBlowup_univProp_cars`,
  `preProjBlowup_univProp`: universal property of `BlGlob Z` over `X`.
* `finite_indnumb_of_mk_eq`, `finite_out_indnumb_of_mk`, `finite_out_indnumb_of_eq`,
  `preProjBlowupRelIso`, `preProjBlowup_rel`: independence of presentation up to unique
  `X`-isomorphism.
* `GlobalBlowup`, `instOverGlobalBlowupX`, `globalBlowupIsoBlGlob`, `globalBlowup_isCars`,
  `globalBlowup_univProp`, `globalBlowupLift`, `globalBlowupConceptualBlowup`: the global
  multicentered blowup of a centre `Z : Clos X` and its universal property.
* `CartierOver`, `instCategoryCartierOver`, `globalBlowupCartierOver`, `globalBlowupIsTerminal`,
  `globalBlowup_isTerminal`: terminality of `GlobalBlowup Z` in the category of `X`-schemes on
  which `Z` pulls back to a Cartier centre.

## Source correspondence

* `blowups.tex` (`arXiv:2609.28489`):
  `ssec:global` (`prop:glob-cartier`, `thm:blglob-cartier`, `thm:main-pre`),
  `ssec:rel` (`prop:rel`), `thm:main`, and `cor:terminal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u w

/-! ### 1. Global Cartier presentation (`prop:glob-cartier`, `thm:blglob-cartier`) -/

section GlobalCartier

variable {X : Scheme.{u}}

/-- Canonical affine open cover of `BlGlob Z` assembled from the dilatation chart covers
`BlMu.affineCover (idealLoc Z γ)` of all local chart blowups `projLoc Z γ`. -/
@[reducible, expose]
noncomputable def blGlobAffineCover (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    Scheme.AffineOpenCover.{u} (BlGlob Z) where
  I₀ := Σ γ : Z.cov.I₀, (BlMu.affineCover (idealLoc Z γ)).I₀
  X p := (BlMu.affineCover (idealLoc Z p.1)).X p.2
  f p := (BlMu.affineCover (idealLoc Z p.1)).f p.2 ≫ BlGlob.iota Z p.1
  idx b :=
    ⟨(BlGlob.iota_jointly_surjective Z b).choose,
      (BlMu.affineCover (idealLoc Z _)).idx
        (BlGlob.iota_jointly_surjective Z b).choose_spec.choose⟩
  covers b := by
    dsimp only
    set γ := (BlGlob.iota_jointly_surjective Z b).choose
    set y := (BlGlob.iota_jointly_surjective Z b).choose_spec.choose
    have hy : BlGlob.iota Z γ y = b :=
      (BlGlob.iota_jointly_surjective Z b).choose_spec.choose_spec
    obtain ⟨w, hw⟩ := (BlMu.affineCover (idealLoc Z γ)).covers y
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hy]⟩
  map_prop p := by
    have : IsOpenImmersion ((BlMu.affineCover (idealLoc Z p.1)).f p.2) := inferInstance
    have : IsOpenImmersion (BlGlob.iota Z p.1) := inferInstance
    infer_instance

@[simp]
theorem blGlobAffineCover_I₀ (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (blGlobAffineCover Z).I₀ = Σ γ : Z.cov.I₀, (BlMu.affineCover (idealLoc Z γ)).I₀ := rfl

@[simp]
theorem blGlobAffineCover_X (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (p : (blGlobAffineCover Z).I₀) :
    (blGlobAffineCover Z).X p = (BlMu.affineCover (idealLoc Z p.1)).X p.2 := rfl

@[simp]
theorem blGlobAffineCover_f (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (p : (blGlobAffineCover Z).I₀) :
    (blGlobAffineCover Z).f p = (BlMu.affineCover (idealLoc Z p.1)).f p.2 ≫ BlGlob.iota Z p.1 :=
  rfl

/-- Canonical ring homomorphism `Z.cov.X p.1 ⟶ (blGlobAffineCover Z).X p` induced by the
dilatation algebra structure on the chart `(p.1, p.2)`. -/
@[expose]
noncomputable def blGlobChartRingHom (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (p : (blGlobAffineCover Z).I₀) : Z.cov.X p.1 ⟶ (blGlobAffineCover Z).X p :=
  CommRingCat.ofHom (algebraMap (Z.cov.X p.1)
    (BlMu.chartRing (idealLoc Z p.1) (BlMu.affineCoverIndex (idealLoc Z p.1) p.2)))

/-- Definitional unfolding of `blGlobChartRingHom`. -/
theorem blGlobChartRingHom_def (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (p : (blGlobAffineCover Z).I₀) :
    blGlobChartRingHom Z p = CommRingCat.ofHom (algebraMap (Z.cov.X p.1)
      (BlMu.chartRing (idealLoc Z p.1) (BlMu.affineCoverIndex (idealLoc Z p.1) p.2))) :=
  rfl

/-- Compatibility of the chart map `(blGlobAffineCover Z).f p` with `blGlobChartRingHom Z p` and
the structure morphism `BlGlob Z ↘ X`. -/
@[reassoc]
theorem blGlobAffineCover_f_over (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (p : (blGlobAffineCover Z).I₀) :
    (blGlobAffineCover Z).f p ≫ BlGlob Z ↘ X =
      Spec.map (blGlobChartRingHom Z p) ≫ Z.cov.f p.1 := by
  change (BlMu.chart (idealLoc Z p.1) (BlMu.affineCoverIndex (idealLoc Z p.1) p.2) ≫
      BlGlob.iota Z p.1) ≫ BlGlob Z ↘ X =
    Spec.algebraMap (Z.cov.X p.1)
      (BlMu.chartRing (idealLoc Z p.1) (BlMu.affineCoverIndex (idealLoc Z p.1) p.2)) ≫
      Z.cov.f p.1
  rw [Category.assoc, BlGlob.iota_over, ← Category.assoc, BlMu.chart_over]

/-- Presented centre on `BlGlob Z` pulling back `Z` onto the dilatation chart cover
`blGlobAffineCover Z`. -/
@[expose]
noncomputable def blGlobPreClos (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    PreClos.{u, w} (BlGlob Z) where
  indnumb := Z.indnumb
  subscheme i := pullback (Z.subscheme i ↘ X) (BlGlob Z ↘ X)
  over _ := inferInstance
  cov := blGlobAffineCover Z
  ideal i p := (Z.ideal i p.1).map (blGlobChartRingHom Z p).hom
  condiso i p :=
    preClosPullbackChartIso Z i p.1 (blGlobChartRingHom Z p) ≪≫
      pullback.congrHom rfl (blGlobAffineCover_f_over Z p).symm ≪≫
        (pullbackLeftPullbackSndIso (Z.subscheme i ↘ X) (BlGlob Z ↘ X)
          ((blGlobAffineCover Z).f p)).symm
  condover i p := ⟨by
    change (preClosPullbackChartIso Z i p.1 (blGlobChartRingHom Z p)).hom ≫
        (pullback.congrHom rfl (blGlobAffineCover_f_over Z p).symm).hom ≫
        (pullbackLeftPullbackSndIso (Z.subscheme i ↘ X) (BlGlob Z ↘ X)
          ((blGlobAffineCover Z).f p)).inv ≫
        pullback.snd (pullback.snd (Z.subscheme i ↘ X) (BlGlob Z ↘ X))
          ((blGlobAffineCover Z).f p) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        ((Z.ideal i p.1).map (blGlobChartRingHom Z p).hom)))
    rw [pullbackLeftPullbackSndIso_inv_snd_snd, pullback.congrHom_hom]
    simp⟩

@[simp]
theorem blGlobPreClos_indnumb (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (blGlobPreClos Z).indnumb = Z.indnumb := rfl

@[simp]
theorem blGlobPreClos_subscheme (Z : PreClos.{u, w} X) [Finite Z.indnumb] (i : Z.indnumb) :
    (blGlobPreClos Z).subscheme i = pullback (Z.subscheme i ↘ X) (BlGlob Z ↘ X) := rfl

@[simp]
theorem blGlobPreClos_cov (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (blGlobPreClos Z).cov = blGlobAffineCover Z := rfl

@[simp]
theorem blGlobPreClos_ideal (Z : PreClos.{u, w} X) [Finite Z.indnumb] (i : Z.indnumb)
    (p : (blGlobAffineCover Z).I₀) :
    (blGlobPreClos Z).ideal i p = (Z.ideal i p.1).map (blGlobChartRingHom Z p).hom := rfl

/-- The presented centre `blGlobPreClos Z` on `BlGlob Z` is Cartier. -/
theorem isPreCars_blGlobPreClos (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    IsPreCars (blGlobPreClos Z) := by
  let P (p : (blGlobAffineCover Z).I₀) : Mu.{u, u, 0} (BlMu.ideal₀ (idealLoc Z p.1)) :=
    BlMu.toBase (idealLoc Z p.1) (BlMu.affineCoverIndex (idealLoc Z p.1) p.2)
  refine isPreCars_of_generators (blGlobPreClos Z)
    (fun i p ↦ algebraMap (Z.cov.X p.1)
      (BlMu.chartRing (idealLoc Z p.1) (BlMu.affineCoverIndex (idealLoc Z p.1) p.2))
      ((P p).multicenter.elem ((P p).sec
        ((BlMu.indexEquiv.{u, w} Z.indnumb).symm i))))
    (fun i p ↦ (P p).multicenter.elem_mem_nonZeroDivisors _)
    (fun i p ↦ ?_)
  have hlarge : Z.ideal i p.1 =
      (P p).multicenter.largeIdeal
        ((P p).sec ((BlMu.indexEquiv.{u, w} Z.indnumb).symm i)) := by
    let i₀ : Z.indnumb := i
    let p₀ : (blGlobAffineCover Z).I₀ := p
    rw [(P p).cond _, (P p).surj _]
    exact congrArg (fun j ↦ Z.ideal j p₀.1)
      ((BlMu.indexEquiv.{u, w} Z.indnumb).apply_symm_apply i₀).symm
  change (Z.ideal i p.1).map (blGlobChartRingHom Z p).hom = _
  rw [hlarge]
  exact ((P p).multicenter.span_elem_eq_map_largeIdeal _).symm

/-- `blGlobPreClos Z` and `pullbackPreClos (BlGlob Z ↘ X) Z` represent the same centre on
`BlGlob Z`. -/
theorem rel_blGlobPreClos_pullbackPreClos (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    rel (blGlobPreClos Z) (pullbackPreClos (BlGlob Z ↘ X) Z) :=
  ⟨⟨Equiv.refl Z.indnumb, fun _ ↦ Iso.refl _, fun _ ↦ ⟨Category.id_comp _⟩⟩⟩

/-- Proposition `prop:glob-cartier` / Theorem `thm:blglob-cartier`: the centre `[Z]` pulled back
to `BlGlob Z` is Cartier. -/
theorem blGlob_isCars (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    IsCars (pullbackClos (BlGlob Z ↘ X) (Quotient.mk (relSetoid X) Z)) :=
  ⟨blGlobPreClos Z, isPreCars_blGlobPreClos Z,
    Quotient.sound (rel_blGlobPreClos_pullbackPreClos Z)⟩

end GlobalCartier

/-! ### 2. Universal property of `BlGlob` (`thm:main-pre`) -/

section BlGlobUniversal

variable {X : Scheme.{u}}

private theorem isCars_pullback_idealLoc_of_pullback (Z : PreClos.{u, w} X)
    {T : Scheme.{u}} (f : T ⟶ X)
    (hT : IsCars (pullbackClos f (Quotient.mk (relSetoid X) Z)))
    (γ : Z.cov.I₀) {W : Scheme.{u}} (u : W ⟶ pullback f (Z.cov.f γ)) [Flat u] :
    IsCars (pullbackClos (u ≫ pullback.snd f (Z.cov.f γ))
      (locToClos (Z.cov.X γ) (idealLoc Z γ))) := by
  let Zc : Clos.{u, w} X := Quotient.mk (relSetoid X) Z
  rw [show locToClos (Z.cov.X γ) (idealLoc Z γ) = pullbackClos (Z.cov.f γ) Zc from
      locToClos_idealLoc Z γ,
    ← pullbackClos_comp, Category.assoc, ← pullback.condition, ← Category.assoc,
    pullbackClos_comp, pullbackClos_comp]
  exact (hT.pullback (pullback.fst f (Z.cov.f γ))).pullback u

/-- Explicit-projection uniqueness for morphisms `T ⟶ BlGlob Z` over `X` when `[Z]` pulls back to
a Cartier centre on `T`. -/
theorem blGlob_hom_ext_of_comp (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    {T : Scheme.{u}} (f : T ⟶ X)
    (hT : IsCars (pullbackClos f (Quotient.mk (relSetoid X) Z)))
    {φ φ' : T ⟶ BlGlob Z} (hφ : φ ≫ BlGlob Z ↘ X = f) (hφ' : φ' ≫ BlGlob Z ↘ X = f) :
    φ = φ' := by
  let 𝒰_T : T.OpenCover := Z.cov.openCover.pullback₁ f
  refine 𝒰_T.hom_ext _ _ fun γ' ↦ ?_
  let γ : Z.cov.I₀ := γ'
  let u_γ : pullback f (Z.cov.f γ) ⟶ T := pullback.fst f (Z.cov.f γ)
  let p_γ : pullback f (Z.cov.f γ) ⟶ Spec (Z.cov.X γ) := pullback.snd f (Z.cov.f γ)
  change u_γ ≫ φ = u_γ ≫ φ'
  have hrange : ∀ ψ : T ⟶ BlGlob Z, ψ ≫ BlGlob Z ↘ X = f →
      Set.range (u_γ ≫ ψ) ⊆ Set.range (BlGlob.iota Z γ) := by
    intro ψ hψ y hy
    obtain ⟨w, rfl⟩ := hy
    rw [BlGlob.range_iota_eq_preimage Z γ, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      Category.assoc, hψ]
    change (pullback.fst f (Z.cov.f γ) ≫ f) w ∈ Set.range (Z.cov.f γ)
    rw [pullback.condition, Scheme.Hom.comp_apply]
    exact ⟨p_γ w, rfl⟩
  let l : pullback f (Z.cov.f γ) ⟶ projLoc Z γ :=
    IsOpenImmersion.lift (BlGlob.iota Z γ) (u_γ ≫ φ) (hrange φ hφ)
  let l' : pullback f (Z.cov.f γ) ⟶ projLoc Z γ :=
    IsOpenImmersion.lift (BlGlob.iota Z γ) (u_γ ≫ φ') (hrange φ' hφ')
  have hl_fac : l ≫ BlGlob.iota Z γ = u_γ ≫ φ := IsOpenImmersion.lift_fac _ _ _
  have hl'_fac : l' ≫ BlGlob.iota Z γ = u_γ ≫ φ' := IsOpenImmersion.lift_fac _ _ _
  have hl_over : l ≫ projLoc Z γ ↘ Spec (Z.cov.X γ) = p_γ := by
    apply (cancel_mono (Z.cov.f γ)).mp
    rw [Category.assoc, ← BlGlob.iota_over Z γ, ← Category.assoc, hl_fac, Category.assoc, hφ]
    exact pullback.condition
  have hl'_over : l' ≫ projLoc Z γ ↘ Spec (Z.cov.X γ) = p_γ := by
    apply (cancel_mono (Z.cov.f γ)).mp
    rw [Category.assoc, ← BlGlob.iota_over Z γ, ← Category.assoc, hl'_fac, Category.assoc, hφ']
    exact pullback.condition
  have hCars_γ : IsCars (pullbackClos p_γ (locToClos (Z.cov.X γ) (idealLoc Z γ))) := by
    simpa using isCars_pullback_idealLoc_of_pullback Z f hT γ (𝟙 (pullback f (Z.cov.f γ)))
  have hll' : l = l' := blMu_hom_ext_of_comp (idealLoc Z γ) p_γ hCars_γ hl_over hl'_over
  rw [← hl_fac, ← hl'_fac, hll']

/-- Explicit-projection unique existence of morphisms `T ⟶ BlGlob Z` over `X` when `[Z]` pulls
back to a Cartier centre on `T`. -/
theorem existsUnique_blGlob_hom_of_comp (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    {T : Scheme.{u}} (f : T ⟶ X)
    (hT : IsCars (pullbackClos f (Quotient.mk (relSetoid X) Z))) :
    ∃! φ : T ⟶ BlGlob Z, φ ≫ BlGlob Z ↘ X = f := by
  let 𝒰_T : T.OpenCover := Z.cov.openCover.pullback₁ f
  have hloc (γ : Z.cov.I₀) := existsUnique_blMu_hom_of_comp (idealLoc Z γ)
    (pullback.snd f (Z.cov.f γ))
    (by simpa using isCars_pullback_idealLoc_of_pullback Z f hT γ (𝟙 (pullback f (Z.cov.f γ))))
  let φ_γ (γ : Z.cov.I₀) : pullback f (Z.cov.f γ) ⟶ projLoc Z γ := (hloc γ).choose
  have hφ_γ (γ : Z.cov.I₀) :
      φ_γ γ ≫ projLoc Z γ ↘ Spec (Z.cov.X γ) = pullback.snd f (Z.cov.f γ) :=
    (hloc γ).choose_spec.1
  let ψ_γ (γ : Z.cov.I₀) : 𝒰_T.X γ ⟶ BlGlob Z := φ_γ γ ≫ BlGlob.iota Z γ
  have hcompat (γ' δ' : 𝒰_T.I₀) :
      pullback.fst (𝒰_T.f γ') (𝒰_T.f δ') ≫ ψ_γ γ' =
        pullback.snd (𝒰_T.f γ') (𝒰_T.f δ') ≫ ψ_γ δ' := by
    let γ : Z.cov.I₀ := γ'
    let δ : Z.cov.I₀ := δ'
    let u_γ : pullback f (Z.cov.f γ) ⟶ T := pullback.fst f (Z.cov.f γ)
    let u_δ : pullback f (Z.cov.f δ) ⟶ T := pullback.fst f (Z.cov.f δ)
    let W := pullback u_γ u_δ
    let pr₁ : W ⟶ pullback f (Z.cov.f γ) := pullback.fst u_γ u_δ
    let pr₂ : W ⟶ pullback f (Z.cov.f δ) := pullback.snd u_γ u_δ
    let p_γ := pullback.snd f (Z.cov.f γ)
    let p_δ := pullback.snd f (Z.cov.f δ)
    have hq_comm : (pr₁ ≫ p_γ) ≫ Z.cov.f γ = (pr₂ ≫ p_δ) ≫ Z.cov.f δ := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      change (pr₁ ≫ u_γ) ≫ f = (pr₂ ≫ p_δ) ≫ Z.cov.f δ
      rw [pullback.condition, Category.assoc, Category.assoc]
      congr 1
      exact pullback.condition
    let q : W ⟶ openPair Z γ δ := pullback.lift (pr₁ ≫ p_γ) (pr₂ ≫ p_δ) hq_comm
    let l_γ : W ⟶ projLocPair Z γ δ := pullback.lift q (pr₁ ≫ φ_γ γ) (by
      rw [pullback.lift_fst, Category.assoc, hφ_γ γ])
    let l_δ : W ⟶ projLocPair Z δ γ :=
      pullback.lift (q ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom) (pr₂ ≫ φ_γ δ) (by
        rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd,
          Category.assoc, hφ_γ δ])
    have _ : IsOpenImmersion u_γ := inferInstance
    have _ : IsOpenImmersion pr₂ := inferInstance
    have _ : Flat pr₂ := inferInstance
    have hqCars : IsCars (pullbackClos
        ((q ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom) ≫
          pullback.fst (Z.cov.f δ) (Z.cov.f γ))
        (locToClos (Z.cov.X δ) (idealLoc Z δ))) := by
      rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
      exact isCars_pullback_idealLoc_of_pullback Z f hT δ pr₂
    have hl_eq : l_γ ≫ projLocPairSwap Z γ δ = l_δ := by
      refine projLocPair_hom_ext_of_mor Z γ δ
        (q ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom) hqCars ?_ ?_
      · rw [Category.assoc, projLocPairSwap_mor, ← Category.assoc]
        congr 1
        exact pullback.lift_fst _ _ _
      · exact pullback.lift_fst _ _ _
    have hl_γ_incl : l_γ ≫ projLocPairIncl Z γ δ = pr₁ ≫ φ_γ γ := pullback.lift_snd _ _ _
    have hl_δ_incl : l_δ ≫ projLocPairIncl Z δ γ = pr₂ ≫ φ_γ δ := pullback.lift_snd _ _ _
    change pr₁ ≫ ψ_γ γ = pr₂ ≫ ψ_γ δ
    calc pr₁ ≫ ψ_γ γ
        = (pr₁ ≫ φ_γ γ) ≫ BlGlob.iota Z γ := by
          dsimp only [ψ_γ]; rw [Category.assoc]; rfl
      _ = (l_γ ≫ projLocPairIncl Z γ δ) ≫ BlGlob.iota Z γ := by
          rw [hl_γ_incl]
      _ = l_γ ≫ projLocPairSwap Z γ δ ≫ projLocPairIncl Z δ γ ≫ BlGlob.iota Z δ := by
          rw [Category.assoc, ← BlGlob.glue_condition Z γ δ]
      _ = l_δ ≫ projLocPairIncl Z δ γ ≫ BlGlob.iota Z δ := by
          rw [← Category.assoc, hl_eq]
      _ = (pr₂ ≫ φ_γ δ) ≫ BlGlob.iota Z δ := by
          rw [← Category.assoc, hl_δ_incl]
      _ = pr₂ ≫ ψ_γ δ := by
          dsimp only [ψ_γ]; rw [Category.assoc]; rfl
  let φ : T ⟶ BlGlob Z := 𝒰_T.glueMorphisms ψ_γ hcompat
  have hφ_fac (γ' : 𝒰_T.I₀) : 𝒰_T.f γ' ≫ φ ≫ BlGlob Z ↘ X = 𝒰_T.f γ' ≫ f := by
    let γ : Z.cov.I₀ := γ'
    change (𝒰_T.f γ' ≫ φ) ≫ BlGlob Z ↘ X = pullback.fst f (Z.cov.f γ) ≫ f
    rw [𝒰_T.ι_glueMorphisms ψ_γ hcompat γ']
    change (φ_γ γ ≫ BlGlob.iota Z γ) ≫ BlGlob Z ↘ X = pullback.fst f (Z.cov.f γ) ≫ f
    rw [Category.assoc, BlGlob.iota_over Z γ, ← Category.assoc, hφ_γ γ]
    exact pullback.condition.symm
  exact ⟨φ, 𝒰_T.hom_ext _ _ hφ_fac, fun φ' hφ' ↦
    blGlob_hom_ext_of_comp Z f hT hφ' (𝒰_T.hom_ext _ _ hφ_fac)⟩

/-- Theorem `thm:main-pre` (class-Cartier form): if `[Z]` pulls back to a Cartier centre on an
`X`-scheme `T`, there is a unique `X`-morphism `T ⟶ BlGlob Z`. -/
theorem preProjBlowup_univProp_cars (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    {T : Scheme.{u}} [T.Over X]
    (hT : IsCars (pullbackClos (T ↘ X) (Quotient.mk (relSetoid X) Z))) :
    ∃! φ : T ⟶ BlGlob Z, φ.IsOver X := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_blGlob_hom_of_comp Z (T ↘ X) hT
  exact ⟨φ, ⟨hφ⟩, fun φ' hφ' ↦ huniq φ' hφ'.1⟩

/-- Theorem `thm:main-pre` (presented form): if `pullbackPreClos (T ↘ X) Z` is Cartier, there is
a unique `X`-morphism `T ⟶ BlGlob Z`. -/
theorem preProjBlowup_univProp (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsPreCars (pullbackPreClos (T ↘ X) Z)) :
    ∃! φ : T ⟶ BlGlob Z, φ.IsOver X :=
  preProjBlowup_univProp_cars Z ⟨pullbackPreClos (T ↘ X) Z, hT, (pullbackClos_mk (T ↘ X) Z).symm⟩

end BlGlobUniversal

/-! ### 3. Independence of presentation (`prop:rel`) -/

section PresentationIndependence

variable {X : Scheme.{u}}

/-- Equivalent presented centres have equinumerous index types, preserving finiteness. -/
theorem finite_indnumb_of_mk_eq {Z' Z'' : PreClos.{u, w} X}
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'')
    [Finite Z'.indnumb] : Finite Z''.indnumb :=
  let ⟨e⟩ := Quotient.exact heq
  Finite.of_equiv Z'.indnumb e.indnumbEquiv

/-- Finiteness of the index type of the canonical quotient representative `(Quotient.mk _ W).out`
when `W.indnumb` is finite. -/
theorem finite_out_indnumb_of_mk (W : PreClos.{u, w} X) [Finite W.indnumb] :
    Finite (Quotient.mk (relSetoid X) W : Clos.{u, w} X).out.indnumb :=
  finite_indnumb_of_mk_eq (Quotient.out_eq (Quotient.mk (relSetoid X) W : Clos.{u, w} X)).symm

/-- Finiteness of `Z.out.indnumb` when `Z` is represented by a presented centre `W` with finite
index type. -/
theorem finite_out_indnumb_of_eq {Z : Clos.{u, w} X} {W : PreClos.{u, w} X}
    (heq : Quotient.mk (relSetoid X) W = Z) [Finite W.indnumb] : Finite Z.out.indnumb :=
  finite_indnumb_of_mk_eq (heq.trans (Quotient.out_eq Z).symm)

/-- Canonical `X`-isomorphism `BlGlob Z' ≅ BlGlob Z''` between blowups of equivalent presented
centres `Z'` and `Z''`. -/
noncomputable def preProjBlowupRelIso (Z' Z'' : PreClos.{u, w} X)
    [Finite Z'.indnumb] [Finite Z''.indnumb]
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'') :
    BlGlob Z' ≅ BlGlob Z'' :=
  let h1 : IsCars (pullbackClos (BlGlob Z' ↘ X) (Quotient.mk (relSetoid X) Z'')) :=
    heq ▸ blGlob_isCars Z'
  let h2 : IsCars (pullbackClos (BlGlob Z'' ↘ X) (Quotient.mk (relSetoid X) Z')) :=
    heq.symm ▸ blGlob_isCars Z''
  let f := existsUnique_blGlob_hom_of_comp Z'' (BlGlob Z' ↘ X) h1
  let g := existsUnique_blGlob_hom_of_comp Z' (BlGlob Z'' ↘ X) h2
  { hom := f.choose
    inv := g.choose
    hom_inv_id := by
      refine blGlob_hom_ext_of_comp Z' (BlGlob Z' ↘ X) (blGlob_isCars Z') ?_ (Category.id_comp _)
      rw [Category.assoc, g.choose_spec.1, f.choose_spec.1]
    inv_hom_id := by
      refine blGlob_hom_ext_of_comp Z'' (BlGlob Z'' ↘ X) (blGlob_isCars Z'') ?_ (Category.id_comp _)
      rw [Category.assoc, f.choose_spec.1, g.choose_spec.1] }

/-- Forward compatibility of `preProjBlowupRelIso` with the structure morphisms to `X`. -/
@[simp, reassoc]
theorem preProjBlowupRelIso_hom_over (Z' Z'' : PreClos.{u, w} X)
    [Finite Z'.indnumb] [Finite Z''.indnumb]
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'') :
    (preProjBlowupRelIso Z' Z'' heq).hom ≫ BlGlob Z'' ↘ X = BlGlob Z' ↘ X :=
  (existsUnique_blGlob_hom_of_comp Z'' (BlGlob Z' ↘ X) (heq ▸ blGlob_isCars Z')).choose_spec.1

/-- Inverse compatibility of `preProjBlowupRelIso` with the structure morphisms to `X`. -/
@[simp, reassoc]
theorem preProjBlowupRelIso_inv_over (Z' Z'' : PreClos.{u, w} X)
    [Finite Z'.indnumb] [Finite Z''.indnumb]
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'') :
    (preProjBlowupRelIso Z' Z'' heq).inv ≫ BlGlob Z' ↘ X = BlGlob Z'' ↘ X :=
  (existsUnique_blGlob_hom_of_comp Z' (BlGlob Z'' ↘ X) (heq.symm ▸ blGlob_isCars Z'')).choose_spec.1

/-- `(preProjBlowupRelIso Z' Z'' heq).hom` is a morphism over `X`. -/
theorem preProjBlowupRelIso_hom_isOver (Z' Z'' : PreClos.{u, w} X)
    [Finite Z'.indnumb] [Finite Z''.indnumb]
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'') :
    (preProjBlowupRelIso Z' Z'' heq).hom.IsOver X :=
  ⟨preProjBlowupRelIso_hom_over Z' Z'' heq⟩

/-- `(preProjBlowupRelIso Z' Z'' heq).inv` is a morphism over `X`. -/
theorem preProjBlowupRelIso_inv_isOver (Z' Z'' : PreClos.{u, w} X)
    [Finite Z'.indnumb] [Finite Z''.indnumb]
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'') :
    (preProjBlowupRelIso Z' Z'' heq).inv.IsOver X :=
  ⟨preProjBlowupRelIso_inv_over Z' Z'' heq⟩

/-- Proposition `prop:rel`: equivalent presented centres `Z'` and `Z''` yield a unique
isomorphism `BlGlob Z' ≅ BlGlob Z''` over `X`. -/
theorem preProjBlowup_rel (Z' Z'' : PreClos.{u, w} X)
    [Finite Z'.indnumb] [Finite Z''.indnumb]
    (heq : Quotient.mk (relSetoid X) Z' = Quotient.mk (relSetoid X) Z'') :
    ∃! e : BlGlob Z' ≅ BlGlob Z'', e.hom.IsOver X := by
  refine ⟨preProjBlowupRelIso Z' Z'' heq, preProjBlowupRelIso_hom_isOver Z' Z'' heq,
    fun e he ↦ Iso.ext ?_⟩
  exact blGlob_hom_ext_of_comp Z'' (BlGlob Z' ↘ X) (heq ▸ blGlob_isCars Z')
    he.1 (preProjBlowupRelIso_hom_over Z' Z'' heq)

end PresentationIndependence

/-! ### 4. `GlobalBlowup`, Theorem `thm:main`, and Corollary `cor:terminal` -/

section GlobalBlowupMain

variable {X : Scheme.{u}}

/-- The global multicentered blowup `Bl_Z X` of a scheme `X` along a centre `Z : Clos X` with
finite index type, constructed as `BlGlob Z.out`. -/
@[expose]
noncomputable def GlobalBlowup (Z : Clos.{u, w} X) [Finite Z.out.indnumb] : Scheme.{u} :=
  BlGlob Z.out

/-- Definitional unfolding of `GlobalBlowup`. -/
theorem globalBlowup_def (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    GlobalBlowup Z = BlGlob Z.out :=
  rfl

/-- Canonical `X`-scheme structure on `GlobalBlowup Z`. -/
noncomputable instance instOverGlobalBlowupX (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    (GlobalBlowup Z).Over X :=
  instOverBlGlobX Z.out

/-- Canonical `X`-isomorphism comparing `GlobalBlowup (Quotient.mk (relSetoid X) Z)` with
`BlGlob Z`. -/
noncomputable def globalBlowupIsoBlGlob (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    @GlobalBlowup X (Quotient.mk (relSetoid X) Z) (finite_out_indnumb_of_mk Z) ≅ BlGlob Z :=
  let _ := finite_out_indnumb_of_mk Z
  preProjBlowupRelIso (Quotient.mk (relSetoid X) Z : Clos.{u, w} X).out Z (Quotient.out_eq _)

/-- Compatibility of `globalBlowupIsoBlGlob Z` with the structure morphisms to `X`. -/
@[reassoc]
theorem globalBlowupIsoBlGlob_hom_over (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (globalBlowupIsoBlGlob Z).hom ≫ BlGlob Z ↘ X =
      @CategoryTheory.OverClass.hom Scheme _ _ _
        (@instOverGlobalBlowupX X (Quotient.mk (relSetoid X) Z) (finite_out_indnumb_of_mk Z)) :=
  let _ := finite_out_indnumb_of_mk Z
  preProjBlowupRelIso_hom_over (Quotient.mk (relSetoid X) Z : Clos.{u, w} X).out Z
    (Quotient.out_eq _)

/-- `(globalBlowupIsoBlGlob Z).hom` is a morphism over `X`. -/
theorem globalBlowupIsoBlGlob_hom_isOver (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    @Scheme.Hom.IsOver _ _ (globalBlowupIsoBlGlob Z).hom X
      (@instOverGlobalBlowupX X (Quotient.mk (relSetoid X) Z) (finite_out_indnumb_of_mk Z))
      (instOverBlGlobX Z) :=
  @CategoryTheory.HomIsOver.mk Scheme _ _ _ (globalBlowupIsoBlGlob Z).hom X
    (@instOverGlobalBlowupX X (Quotient.mk (relSetoid X) Z) (finite_out_indnumb_of_mk Z))
    (instOverBlGlobX Z) (globalBlowupIsoBlGlob_hom_over Z)

/-- The centre `Z` pulled back to `GlobalBlowup Z` is Cartier. -/
theorem globalBlowup_isCars (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    IsCars (pullbackClos (GlobalBlowup Z ↘ X) Z) := by
  have h := blGlob_isCars Z.out
  rwa [Quotient.out_eq Z] at h

/-- Theorem `thm:main`: for any `X`-scheme `T` on which `Z` pulls back to a Cartier centre, there
is a unique `X`-morphism `T ⟶ GlobalBlowup Z`. -/
theorem globalBlowup_univProp (Z : Clos.{u, w} X) [Finite Z.out.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    ∃! φ : T ⟶ GlobalBlowup Z, φ.IsOver X := by
  rw [← Quotient.out_eq Z] at hT
  exact preProjBlowup_univProp_cars Z.out hT

/-- Canonical universal morphism `T ⟶ GlobalBlowup Z` over `X` when `Z` pulls back to a Cartier
centre on `T`. -/
noncomputable def globalBlowupLift (Z : Clos.{u, w} X) [Finite Z.out.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    T ⟶ GlobalBlowup Z :=
  (globalBlowup_univProp Z hT).choose

/-- `globalBlowupLift Z hT` commutes with the structure morphisms to `X`. -/
@[reassoc]
theorem globalBlowupLift_over (Z : Clos.{u, w} X) [Finite Z.out.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    globalBlowupLift Z hT ≫ GlobalBlowup Z ↘ X = T ↘ X :=
  (globalBlowup_univProp Z hT).choose_spec.1.1

/-- `globalBlowupLift Z hT` is a morphism over `X`. -/
theorem globalBlowupLift_isOver (Z : Clos.{u, w} X) [Finite Z.out.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    (globalBlowupLift Z hT).IsOver X :=
  (globalBlowup_univProp Z hT).choose_spec.1

/-- Register `globalBlowupLift_isOver` for `Over` typeclass synthesis. -/
instance instIsOverGlobalBlowupLift (Z : Clos.{u, w} X) [Finite Z.out.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z)) :
    (globalBlowupLift Z hT).IsOver X :=
  globalBlowupLift_isOver Z hT

/-- Uniqueness of `globalBlowupLift Z hT`: any `X`-morphism `T ⟶ GlobalBlowup Z` equals
`globalBlowupLift Z hT`. -/
theorem globalBlowupLift_unique (Z : Clos.{u, w} X) [Finite Z.out.indnumb]
    {T : Scheme.{u}} [T.Over X] (hT : IsCars (pullbackClos (T ↘ X) Z))
    (φ' : T ⟶ GlobalBlowup Z) (hφ' : φ'.IsOver X) :
    φ' = globalBlowupLift Z hT :=
  (globalBlowup_univProp Z hT).choose_spec.2 φ' hφ'

/-- Package `GlobalBlowup Z` as a `ConceptualBlowup Z` over `X`. -/
@[expose]
noncomputable def globalBlowupConceptualBlowup (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    ConceptualBlowup Z where
  scheme := GlobalBlowup Z
  isCars := globalBlowup_isCars Z
  hom _ _ hT := globalBlowupLift Z hT
  hom_isOver _ _ hT := globalBlowupLift_isOver Z hT
  hom_uniq _ _ hT φ' hφ' := globalBlowupLift_unique Z hT φ' hφ'

/-- Objects of the category `C_Z` of `X`-schemes on which `Z` pulls back to a Cartier centre. -/
@[ext]
structure CartierOver {X : Scheme.{u}} (Z : Clos.{u, w} X) : Type (u + 1) where
  /-- The underlying `X`-scheme. -/
  scheme : Scheme.{u}
  /-- Structure morphism making `scheme` an `X`-scheme. -/
  [over : scheme.Over X]
  /-- Witness that `Z` pulls back to a Cartier centre on `scheme`. -/
  isCars : IsCars (pullbackClos (scheme ↘ X) Z)

/-- Expose the `X`-scheme structure on `T.scheme` for `T : CartierOver Z`. -/
instance instOverCartierOverScheme {X : Scheme.{u}} {Z : Clos.{u, w} X}
    (T : CartierOver Z) : T.scheme.Over X :=
  T.over

/-- Category instance on `CartierOver Z` with morphisms given by `X`-scheme morphisms. -/
instance instCategoryCartierOver {X : Scheme.{u}} (Z : Clos.{u, w} X) :
    Category (CartierOver Z) where
  Hom T₁ T₂ := { φ : T₁.scheme ⟶ T₂.scheme // φ.IsOver X }
  id T := ⟨𝟙 T.scheme, ⟨Category.id_comp _⟩⟩
  comp f g := ⟨f.1 ≫ g.1, ⟨by rw [Category.assoc, g.2.1, f.2.1]⟩⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Extensionality for morphisms in `CartierOver Z`. -/
@[ext]
theorem CartierOver.hom_ext {X : Scheme.{u}} {Z : Clos.{u, w} X}
    {T₁ T₂ : CartierOver Z} {f g : T₁ ⟶ T₂} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Underlying scheme morphism of the identity in `CartierOver Z`. -/
@[simp]
theorem CartierOver.id_val {X : Scheme.{u}} {Z : Clos.{u, w} X} (T : CartierOver Z) :
    (𝟙 T : T ⟶ T).1 = 𝟙 T.scheme :=
  rfl

/-- Underlying scheme morphism of composition in `CartierOver Z`. -/
@[simp]
theorem CartierOver.comp_val {X : Scheme.{u}} {Z : Clos.{u, w} X}
    {T₁ T₂ T₃ : CartierOver Z} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- `GlobalBlowup Z` as an object of `CartierOver Z`. -/
@[expose]
noncomputable def globalBlowupCartierOver (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    CartierOver Z where
  scheme := GlobalBlowup Z
  over := instOverGlobalBlowupX Z
  isCars := globalBlowup_isCars Z

/-- Corollary `cor:terminal`: `GlobalBlowup Z` is a terminal object of `CartierOver Z`. -/
noncomputable def globalBlowupIsTerminal (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    Limits.IsTerminal (globalBlowupCartierOver Z) :=
  Limits.IsTerminal.ofUniqueHom
    (fun T ↦ ⟨globalBlowupLift Z T.isCars, globalBlowupLift_isOver Z T.isCars⟩)
    (fun T f ↦ CartierOver.hom_ext (globalBlowupLift_unique Z T.isCars f.1 f.2))

/-- Propositional form of Corollary `cor:terminal`: `globalBlowupCartierOver Z` admits a terminal
cone witness in `CartierOver Z`. -/
theorem globalBlowup_isTerminal (Z : Clos.{u, w} X) [Finite Z.out.indnumb] :
    Nonempty (Limits.IsTerminal (globalBlowupCartierOver Z)) :=
  ⟨globalBlowupIsTerminal Z⟩

end GlobalBlowupMain

end Papers.arxiv_2609_28489
