module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Reggio, "On implicit operations and
   balanced categories", arXiv:2609.15626 (v1), https://arxiv.org/abs/2609.15626v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15626.Preliminaries
public import Papers.arxiv_2609_15626.ImplicitOperations
public import Mathlib.Data.List.TFAE

import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Subobject.Comma
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# ES Property and Representable or Continuous Implicit Partial Operations

This module formalizes the characterizations of the `ES` property via representable and continuous
implicit partial operations in Section 4 of Luca Reggio's preprint *On implicit operations and
balanced categories* (`arXiv:2609.15626v1`); the abelian-group counterexample of Remark 4.4 is in
`Papers.arxiv_2609_15626.ProfiniteCounterexample`. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_15626.deltaToPower` and `extremalEpi_iff_delta_extendsToTotal`: the
  monomorphism `Hom(A, -) ↣ Hom(G, -)^I` induced by an epimorphism `δ : ∐_I G ↠ A` and the
  equivalence between `δ` being an extremal epimorphism and extension of all representable
  implicit partial operations with domain `Hom(A, -)`.
* `Papers.arxiv_2609_15626.hasESProperty_tfae` and
  `hasESProperty_iff_representable_extendsToTotal`: characterization of the `ES` property
  (balancedness) for complete categories with an extremal projective generator in terms of
  extending representable implicit partial operations, together with the one-sided implications
  `representable_extendsToTotal_of_hasESProperty` and
  `hasESProperty_of_representable_extendsToTotal`.
* `Papers.arxiv_2609_15626.subfunctor_isCorepresentable_iff_preservesLimits` and
  `hasESProperty_iff_continuous_extendsToTotal`: coincidence of corepresentable and
  limit-preserving subfunctors of a corepresentable functor in a complete, well-powered,
  well-copowered category, and the resulting characterization of `ES` via continuous implicit
  partial operations.

## Source correspondence

* Section 4, Claim 4.3: `deltaToPower`,
  `extendsToTotal_of_extremalEpi`, `extremalEpi_of_extendsToTotal`,
  `extremalEpi_iff_delta_extendsToTotal`.
* Section 4, Theorem 4.2 & Section 1, Theorem 1.1(i):
  `representable_extendsToTotal_of_hasESProperty`,
  `hasESProperty_of_representable_extendsToTotal`, `hasESProperty_tfae`,
  `hasESProperty_iff_representable_extendsToTotal`.
* Section 4, Lemma 4.6:
  `subfunctor_isCorepresentable_iff_preservesLimits`.
* Section 4, Corollary 4.7 & Section 1,
  Theorem 1.1(iii): `hasESProperty_iff_continuous_extendsToTotal`.

## Formalization Notes

None.
-/

@[expose] public section

universe v u

open Opposite CategoryTheory CategoryTheory.Limits ConcreteCategory

namespace Papers.arxiv_2609_15626

attribute [local instance] ImplicitPartialOp.mono_inc
attribute [local instance] IsExtremalGenerator.extremalEpi_canonical
/-! ### `ES` and representable implicit partial operations -/

section RepresentableOperations

variable {C : Type u} [Category.{v} C]

/-- For an object `G` admitting `I`-fold copowers and a morphism `δ : (∐ fun _ : I ↦ G) ⟶ A`,
the induced natural transformation `Hom(A, -) ⟶ Hom(G, -)^I` obtained by precomposition with `δ`
followed by the canonical isomorphism `Hom(∐_I G, -) ≅ Hom(G, -)^I`. -/
noncomputable def deltaToPower (G : C) (I : Type v) [HasCoproduct (fun _ : I ↦ G)] {A : C}
    (δ : (∐ fun _ : I ↦ G) ⟶ A) :
    coyoneda.obj (op A) ⟶ functorPower (coyoneda.obj (op G)) I :=
  coyoneda.map δ.op ≫ (coyonedaCopowerIso G I).hom

@[simp]
theorem deltaToPower_app_apply (G : C) (I : Type v) [HasCoproduct (fun _ : I ↦ G)] {A : C}
    (δ : (∐ fun _ : I ↦ G) ⟶ A) (X : C) (f : A ⟶ X) (i : I) :
    (deltaToPower G I δ).app X f i = Sigma.ι (fun _ : I ↦ G) i ≫ δ ≫ f :=
  rfl

/-- When `δ : (∐ fun _ : I ↦ G) ⟶ A` is an epimorphism, `deltaToPower G I δ` exhibits
`Hom(A, -)` as a subfunctor of `Hom(G, -)^I`. -/
instance mono_deltaToPower (G : C) (I : Type v) [HasCoproduct (fun _ : I ↦ G)] {A : C}
    (δ : (∐ fun _ : I ↦ G) ⟶ A) [Epi δ] : Mono (deltaToPower G I δ) := by
  have hMonoMap : Mono (coyoneda.map δ.op) := by
    rw [NatTrans.mono_iff_mono_app]
    intro X
    rw [mono_iff_injective]
    intro f g hfg
    exact (cancel_epi δ).mp hfg
  dsimp [deltaToPower]
  infer_instance

/-- If `G` is extremal projective and `δ : (∐ fun _ : I ↦ G) ⟶ A` is an extremal epimorphism,
then every representable implicit partial operation with domain `deltaToPower G I δ` extends to
an implicit total operation. -/
theorem extendsToTotal_of_extremalEpi (G : C) [IsExtremalProjective G] (I : Type v)
    [HasCoproduct (fun _ : I ↦ G)] {A : C} (δ : (∐ fun _ : I ↦ G) ⟶ A) [ExtremalEpi δ]
    (f : coyoneda.obj (op A) ⟶ coyoneda.obj (op G)) :
    ({ dom := coyoneda.obj (op A)
       inc := deltaToPower G I δ
       op := f } : ImplicitPartialOp (coyoneda.obj (op G)) I).ExtendsToTotal := by
  let φ : G ⟶ A := coyonedaEquiv f
  obtain ⟨ψ, hψ⟩ := IsExtremalProjective.hasLifting (A := G) δ φ
  refine ⟨(implicitTotalOpEquivHom G I).symm ψ, ?_⟩
  ext X h
  have hdesc : Sigma.desc (fun i : I ↦ Sigma.ι (fun _ : I ↦ G) i ≫ δ ≫ h) = δ ≫ h := by
    apply Sigma.hom_ext
    intro i
    exact Sigma.ι_comp_desc _ i
  change ψ ≫ Sigma.desc (fun i : I ↦ Sigma.ι (fun _ : I ↦ G) i ≫ δ ≫ h) = f.app X h
  rw [hdesc, ← Category.assoc, hψ]
  have hf : coyonedaEquiv.symm φ = f := Equiv.symm_apply_apply coyonedaEquiv f
  exact congr_hom (NatTrans.congr_app hf X) h

/-- If `G` is an extremal generator and every representable implicit partial operation with
domain `deltaToPower G I δ` extends to an implicit total operation, then `δ` is an extremal
epimorphism. -/
theorem extremalEpi_of_extendsToTotal (G : C) [IsExtremalGenerator G] (I : Type v) {A : C}
    (δ : (∐ fun _ : I ↦ G) ⟶ A) [Epi δ]
    (h : ∀ (f : coyoneda.obj (op A) ⟶ coyoneda.obj (op G)),
      ({ dom := coyoneda.obj (op A)
         inc := deltaToPower G I δ
         op := f } : ImplicitPartialOp (coyoneda.obj (op G)) I).ExtendsToTotal) :
    ExtremalEpi δ := by
  have hLift : ∀ φ : G ⟶ A, ∃ ψ : G ⟶ (∐ fun _ : I ↦ G), ψ ≫ δ = φ := by
    intro φ
    obtain ⟨g, hg⟩ := h (coyonedaEquiv.symm φ)
    refine ⟨implicitTotalOpEquivHom G I g, ?_⟩
    have happ := congr_hom (NatTrans.congr_app hg A) (𝟙 A)
    have hnat := congr_hom (g.naturality δ) (Sigma.ι (fun _ : I ↦ G))
    change g.app A ((functorPower (coyoneda.obj (op G)) I).map δ (Sigma.ι (fun _ : I ↦ G))) =
      g.app (∐ fun _ : I ↦ G) (Sigma.ι (fun _ : I ↦ G)) ≫ δ at hnat
    have hlhs : (deltaToPower G I δ ≫ g).app A (𝟙 A) =
        g.app A ((functorPower (coyoneda.obj (op G)) I).map δ (Sigma.ι (fun _ : I ↦ G))) := by
      change g.app A (fun i ↦ Sigma.ι (fun _ : I ↦ G) i ≫ δ ≫ 𝟙 A) =
        g.app A (fun i ↦ Sigma.ι (fun _ : I ↦ G) i ≫ δ)
      simp only [Category.comp_id]
    rw [hlhs, hnat] at happ
    simpa [implicitTotalOpEquivHom_apply, coyonedaEquiv] using happ
  let J : Type v := G ⟶ A
  let ι : (∐ fun _ : J ↦ G) ⟶ (∐ fun _ : I ↦ G) :=
    Sigma.desc (fun φ : J ↦ Classical.choose (hLift φ))
  have hfac : ι ≫ δ = canonicalCopowerArrow G A := by
    apply Sigma.hom_ext
    intro φ
    rw [← Category.assoc, Sigma.ι_comp_desc, Classical.choose_spec (hLift φ),
      ι_canonicalCopowerArrow]
  have hcan : ExtremalEpi (canonicalCopowerArrow G A) := inferInstance
  refine
    { toEpi := inferInstance
      isIso := fun {Z} p m hpm _ ↦ ?_ }
  refine hcan.isIso (ι ≫ p) m ?_
  rw [Category.assoc, hpm, hfac]

/-- For an extremal projective generator `G` and an epimorphism `δ : (∐ fun _ : I ↦ G) ⟶ A`, `δ`
is an extremal epimorphism if and only if every representable implicit partial operation with
domain `deltaToPower G I δ` extends to an implicit total operation. -/
theorem extremalEpi_iff_delta_extendsToTotal (G : C) [IsExtremalProjectiveGenerator G]
    (I : Type v) (A : C) (δ : (∐ fun _ : I ↦ G) ⟶ A) [Epi δ] :
    ExtremalEpi δ ↔
      ∀ (f : coyoneda.obj (op A) ⟶ coyoneda.obj (op G)),
        ({ dom := coyoneda.obj (op A)
           inc := deltaToPower G I δ
           op := f } : ImplicitPartialOp (coyoneda.obj (op G)) I).ExtendsToTotal :=
  ⟨fun _ f ↦ extendsToTotal_of_extremalEpi G I δ f,
    fun h ↦ extremalEpi_of_extendsToTotal G I δ h⟩

/-- Without completeness or extremal generator assumptions, if `C` has the `ES` property and `G`
is extremal projective, every representable implicit partial operation on `Hom(G, -)` extends to a
total one. -/
theorem representable_extendsToTotal_of_hasESProperty [HasESProperty C] (G : C)
    [IsExtremalProjective G] (I : Type v) [HasCoproduct (fun _ : I ↦ G)]
    (p : ImplicitPartialOp (coyoneda.obj (op G)) I) (hp : p.IsRepresentable) :
    p.ExtendsToTotal := by
  obtain ⟨A, ⟨r⟩⟩ := hp
  let e : coyoneda.obj (op A) ≅ p.dom := r.toIso
  let δ : (∐ fun _ : I ↦ G) ⟶ A :=
    coyonedaEquiv (e.hom ≫ p.inc ≫ (coyonedaCopowerIso G I).inv)
  have hδ_nat : coyoneda.map δ.op = e.hom ≫ p.inc ≫ (coyonedaCopowerIso G I).inv :=
    Equiv.symm_apply_apply coyonedaEquiv _
  have hdelta : deltaToPower G I δ = e.hom ≫ p.inc := by
    dsimp [deltaToPower]
    rw [hδ_nat, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hMonoMap : Mono (coyoneda.map δ.op) := by
    rw [hδ_nat]
    infer_instance
  have hMonoOp : Mono δ.op :=
    ⟨fun {X} u v huv ↦ by
      have hmap : coyoneda.map (u ≫ δ.op) = coyoneda.map (v ≫ δ.op) := by rw [huv]
      rw [coyoneda.map_comp, coyoneda.map_comp] at hmap
      have huvMap : coyoneda.map u = coyoneda.map v :=
        (cancel_mono (coyoneda.map δ.op)).mp hmap
      have hcomp := congr_hom (NatTrans.congr_app huvMap (unop X)) (𝟙 (unop X))
      have hunop : u.unop = v.unop := by simpa using hcomp
      exact Quiver.Hom.unop_inj hunop⟩
  have hEpi : Epi δ := ⟨fun {Z} u v huv ↦ Quiver.Hom.op_inj
    ((cancel_mono δ.op).mp (by rw [← op_comp, ← op_comp, huv]))⟩
  have hExt : ExtremalEpi δ := extremalEpi_of_epi δ
  obtain ⟨g, hg⟩ := extendsToTotal_of_extremalEpi G I δ (e.hom ≫ p.op)
  refine ⟨g, ?_⟩
  rw [← cancel_epi e.hom, ← Category.assoc, ← hdelta]
  exact hg

/-- Without completeness or extremal projective assumptions, if `G` is an extremal generator and
every representable implicit partial operation on `Hom(G, -)` extends to a total one, then `C` has
the `ES` property. -/
theorem hasESProperty_of_representable_extendsToTotal (G : C) [IsExtremalGenerator G]
    (h : ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
      p.IsRepresentable → p.ExtendsToTotal) :
    HasESProperty C := by
  have hCopowerExt : ∀ (I : Type v) (A : C) (δ : (∐ fun _ : I ↦ G) ⟶ A) [Epi δ],
      ExtremalEpi δ := by
    intro I A δ _
    refine extremalEpi_of_extendsToTotal G I δ fun f ↦ h I _ ?_
    exact Functor.IsCorepresentable.mk' (Iso.refl _)
  refine ⟨fun {X Y} δ _ ↦ ?_⟩
  let I : Type v := G ⟶ X
  let ε : (∐ fun _ : I ↦ G) ⟶ X := canonicalCopowerArrow G X
  have hε : ExtremalEpi ε := inferInstance
  have hεEpi : Epi ε := hε.toEpi
  have hcompEpi : Epi (ε ≫ δ) := inferInstance
  have hcompExt : ExtremalEpi (ε ≫ δ) := hCopowerExt I Y (ε ≫ δ)
  refine
    { toEpi := inferInstance
      isIso := fun {Z} p m hpm _ ↦ ?_ }
  refine hcompExt.isIso (ε ≫ p) m ?_
  rw [Category.assoc, hpm]

/-- For a category `C` with an extremal projective generator `G`, the `ES` property is equivalent
to extendability of all representable implicit partial operations on `Hom(G, -)` and to
extremality of all epimorphisms out of small copowers of `G`. -/
theorem hasESProperty_tfae (G : C) [IsExtremalProjectiveGenerator G] :
    List.TFAE [HasESProperty C,
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsRepresentable → p.ExtendsToTotal,
      ∀ (I : Type v) (A : C) (δ : (∐ fun _ : I ↦ G) ⟶ A) [Epi δ], ExtremalEpi δ] := by
  tfae_have 1 → 3 := fun _ I A δ _ ↦ extremalEpi_of_epi δ
  tfae_have 3 → 2 := by
    intro h3 I p hp
    obtain ⟨A, ⟨r⟩⟩ := hp
    let e : coyoneda.obj (op A) ≅ p.dom := r.toIso
    let δ : (∐ fun _ : I ↦ G) ⟶ A :=
      coyonedaEquiv (e.hom ≫ p.inc ≫ (coyonedaCopowerIso G I).inv)
    have hδ_nat : coyoneda.map δ.op = e.hom ≫ p.inc ≫ (coyonedaCopowerIso G I).inv :=
      Equiv.symm_apply_apply coyonedaEquiv _
    have hdelta : deltaToPower G I δ = e.hom ≫ p.inc := by
      dsimp [deltaToPower]
      rw [hδ_nat, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hMonoMap : Mono (coyoneda.map δ.op) := by
      rw [hδ_nat]
      infer_instance
    have hMonoOp : Mono δ.op :=
      ⟨fun {X} u v huv ↦ by
        have hmap : coyoneda.map (u ≫ δ.op) = coyoneda.map (v ≫ δ.op) := by rw [huv]
        rw [coyoneda.map_comp, coyoneda.map_comp] at hmap
        have huvMap : coyoneda.map u = coyoneda.map v :=
          (cancel_mono (coyoneda.map δ.op)).mp hmap
        have hcomp := congr_hom (NatTrans.congr_app huvMap (unop X)) (𝟙 (unop X))
        have hunop : u.unop = v.unop := by simpa using hcomp
        exact Quiver.Hom.unop_inj hunop⟩
    have hEpi : Epi δ := ⟨fun {Z} u v huv ↦ Quiver.Hom.op_inj
      ((cancel_mono δ.op).mp (by rw [← op_comp, ← op_comp, huv]))⟩
    have hExt : ExtremalEpi δ := h3 I A δ
    obtain ⟨g, hg⟩ := extendsToTotal_of_extremalEpi G I δ (e.hom ≫ p.op)
    refine ⟨g, ?_⟩
    rw [← cancel_epi e.hom, ← Category.assoc, ← hdelta]
    exact hg
  tfae_have 2 → 1 := hasESProperty_of_representable_extendsToTotal G
  tfae_finish

/-- A category `C` with an extremal projective generator `G` satisfies the `ES` property if and
only if every representable implicit partial operation on `Hom(G, -)` extends to a total one. -/
theorem hasESProperty_iff_representable_extendsToTotal (G : C)
    [IsExtremalProjectiveGenerator G] :
    HasESProperty C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsRepresentable → p.ExtendsToTotal :=
  (hasESProperty_tfae G).out 1 2

end RepresentableOperations

/-! ### `ES` and continuous implicit partial operations -/

section ContinuousOperations

variable {C : Type u} [Category.{v} C]

private lemma exists_quotient_factor_of_preservesLimits
    [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C] [WellCopowered.{v} C]
    (X : C) (D : C ⥤ Type v) (d : D ⟶ coyoneda.obj (op X)) [Mono d]
    [PreservesLimitsOfSize.{v, v} D] (c : C) (x : D.obj c) :
    ∃ (q : Shrink.{v} (Subobject (op X)))
      (y : D.obj (((equivShrink.{v} (Subobject (op X))).symm q : Subobject (op X)) : Cᵒᵖ).unop)
      (g : (((equivShrink.{v} (Subobject (op X))).symm q : Subobject (op X)) : Cᵒᵖ).unop ⟶ c),
      D.map g y = x := by
  have := hasFiniteLimits_of_hasLimitsOfSize C
  have := PreservesLimitsOfSize.preservesFiniteLimits D
  let M : Set (Subobject c) := { S : Subobject c | ∃ y' : D.obj (S : C), D.map S.arrow y' = x }
  let S₀ : Subobject c := Subobject.sInf.{v, v, u} M
  have hM : ∀ j : equivShrink.{v} (Subobject c) '' M,
      ∃ y' : D.obj (((equivShrink.{v} (Subobject c)).symm j : Subobject c) : C),
        D.map ((equivShrink.{v} (Subobject c)).symm j).arrow y' = x := by
    rintro ⟨_, S, hS, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hS
  let coneD : Cone (Subobject.wideCospan.{v, v, u} M ⋙ D) :=
    { pt := PUnit.{v + 1}
      π :=
        { app := fun j ↦ match j with
            | none => ↾fun _ ↦ x
            | some j => ↾fun _ ↦ Classical.choose (hM j)
          naturality := fun j₁ j₂ f ↦ by
            cases f with
            | id _ => simp
            | term j =>
              ext _
              exact (Classical.choose_spec (hM j)).symm } }
  let hcD := isLimitOfPreserves D (limit.isLimit (Subobject.wideCospan.{v, v, u} M))
  let w₀ : D.obj (Subobject.widePullback.{v, v, u} M) := hcD.lift coneD PUnit.unit
  have hw₀ : D.map (Subobject.widePullbackι.{v, v, u} M) w₀ = x :=
    congr_hom (hcD.fac coneD none) PUnit.unit
  let y₀ : D.obj (S₀ : C) :=
    D.map (Subobject.underlyingIso (Subobject.widePullbackι.{v, v, u} M)).inv w₀
  have hy₀ : D.map S₀.arrow y₀ = x := by
    change D.map (Subobject.mk (Subobject.widePullbackι.{v, v, u} M)).arrow
      (D.map (Subobject.underlyingIso (Subobject.widePullbackι.{v, v, u} M)).inv w₀) = x
    rw [← ConcreteCategory.comp_apply, ← D.map_comp, Subobject.underlyingIso_arrow, hw₀]
  have hEpi : Epi (d.app (S₀ : C) y₀) := by
    refine ⟨fun {Z} u v huv ↦ ?_⟩
    have hdu : d.app (S₀ : C) y₀ ≫ u = d.app Z (D.map u y₀) :=
      (congr_hom (d.naturality u) y₀).symm
    have hdv : d.app (S₀ : C) y₀ ≫ v = d.app Z (D.map v y₀) :=
      (congr_hom (d.naturality v) y₀).symm
    have hdMono : Mono (d.app Z) := (NatTrans.mono_iff_mono_app d).mp inferInstance Z
    have huvD : D.map u y₀ = D.map v y₀ :=
      (mono_iff_injective (d.app Z)).mp hdMono (hdu.symm.trans (huv.trans hdv))
    let sEq : Cone (parallelPair u v ⋙ D) :=
      { pt := PUnit.{v + 1}
        π :=
          { app := fun j ↦ match j with
              | WalkingParallelPair.zero => ↾fun _ ↦ y₀
              | WalkingParallelPair.one => ↾fun _ ↦ D.map u y₀
            naturality := fun j₁ j₂ f ↦ by
              cases f with
              | id _ => simp
              | left => rfl
              | right =>
                ext _
                exact huvD } }
    let hcEq := isLimitOfPreserves D (equalizerIsEqualizer u v)
    let yE : D.obj (equalizer u v) := hcEq.lift sEq PUnit.unit
    have hyE : D.map (equalizer.ι u v) yE = y₀ :=
      congr_hom (hcEq.fac sEq WalkingParallelPair.zero) PUnit.unit
    have hS_eq : Subobject.mk (equalizer.ι u v ≫ S₀.arrow) ∈ M := by
      refine ⟨D.map (Subobject.underlyingIso (equalizer.ι u v ≫ S₀.arrow)).inv yE, ?_⟩
      rw [← ConcreteCategory.comp_apply, ← D.map_comp, Subobject.underlyingIso_arrow,
        D.map_comp, ConcreteCategory.comp_apply, hyE, hy₀]
    have hle₁ : S₀ ≤ Subobject.mk (equalizer.ι u v ≫ S₀.arrow) :=
      Subobject.sInf_le.{v, v, u} M _ hS_eq
    have hle₂ : Subobject.mk (equalizer.ι u v ≫ S₀.arrow) ≤ S₀ :=
      Subobject.le_of_comm ((Subobject.underlyingIso (equalizer.ι u v ≫ S₀.arrow)).hom ≫
        equalizer.ι u v) (by simp)
    have heq : Subobject.mk (equalizer.ι u v ≫ S₀.arrow) = Subobject.mk S₀.arrow :=
      le_antisymm (by simpa [Subobject.mk_arrow] using hle₂)
        (by simpa [Subobject.mk_arrow] using hle₁)
    let iso : equalizer u v ≅ (S₀ : C) :=
      Subobject.isoOfMkEqMk (equalizer.ι u v ≫ S₀.arrow) S₀.arrow heq
    have hi_eq : equalizer.ι u v = iso.hom := by
      rw [← cancel_mono S₀.arrow]
      exact (Subobject.ofMkLEMk_comp heq.le).symm
    have : IsIso (equalizer.ι u v) := by
      rw [hi_eq]
      infer_instance
    exact eq_of_epi_equalizer
  have : Mono (d.app (S₀ : C) y₀).op := inferInstance
  let Q : Subobject (op X) := Subobject.mk (d.app (S₀ : C) y₀).op
  let q : Shrink.{v} (Subobject (op X)) := equivShrink.{v} (Subobject (op X)) Q
  let Q' : Subobject (op X) := (equivShrink.{v} (Subobject (op X))).symm q
  have hQ' : Q' = Q := Equiv.symm_apply_apply _ _
  have heqQ : Subobject.mk Q'.arrow = Subobject.mk (d.app (S₀ : C) y₀).op := by
    rw [Subobject.mk_arrow, hQ']
  let iso : (Q' : Cᵒᵖ) ≅ op (S₀ : C) :=
    Subobject.isoOfMkEqMk Q'.arrow (d.app (S₀ : C) y₀).op heqQ
  refine ⟨q, D.map iso.unop.hom y₀, iso.unop.inv ≫ S₀.arrow, ?_⟩
  rw [D.map_comp, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (D.map iso.unop.hom) (D.map iso.unop.inv),
    ← D.map_comp, Iso.hom_inv_id, D.map_id, ConcreteCategory.id_apply, hy₀]

/-- In a complete, well-powered, and well-copowered category `C`, a subfunctor of a
corepresentable functor `C ⥤ Type v` is corepresentable if and only if it preserves small
limits. -/
theorem subfunctor_isCorepresentable_iff_preservesLimits
    [HasLimitsOfSize.{v, v} C] [WellPowered.{v} C] [WellCopowered.{v} C]
    (X : C) (D : C ⥤ Type v) (d : D ⟶ coyoneda.obj (op X)) [Mono d] :
    D.IsCorepresentable ↔ PreservesLimitsOfSize.{v, v} D := by
  refine ⟨fun h ↦ ?_, fun hPres ↦ ?_⟩
  · have : D.IsCorepresentable := h
    infer_instance
  · have := hasFiniteLimits_of_hasLimitsOfSize C
    have := PreservesLimitsOfSize.preservesFiniteLimits D
    let QuotObj (q : Shrink.{v} (Subobject (op X))) : C :=
      (((equivShrink.{v} (Subobject (op X))).symm q : Subobject (op X)) : Cᵒᵖ).unop
    let Idx : Type v := Σ q : Shrink.{v} (Subobject (op X)), D.obj (QuotObj q)
    let B' (i : Idx) : StructuredArrow PUnit.{v + 1} D :=
      StructuredArrow.mk (↾fun _ ↦ i.2)
    have hB' : ∀ A' : StructuredArrow PUnit.{v + 1} D, ∃ i : Idx, Nonempty (B' i ⟶ A') := by
      intro A'
      obtain ⟨q, y, g, hg⟩ :=
        exists_quotient_factor_of_preservesLimits X D d A'.right (A'.hom PUnit.unit)
      refine ⟨⟨q, y⟩, ⟨StructuredArrow.homMk g ?_⟩⟩
      ext _
      exact hg
    obtain ⟨T, hT⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts hB'
    have hInit : HasInitial (StructuredArrow PUnit.{v + 1} D) :=
      hasInitial_of_weakly_initial_and_hasWideEqualizers hT
    let I₀ : StructuredArrow PUnit.{v + 1} D := ⊥_ (StructuredArrow PUnit.{v + 1} D)
    let u₀ : D.obj I₀.right := I₀.hom PUnit.unit
    refine Functor.CorepresentableBy.isCorepresentable
      { homEquiv := fun {Y} ↦
          { toFun := fun g ↦ D.map g u₀
            invFun := fun y ↦
              (initial.to (StructuredArrow.mk (↾fun _ : PUnit.{v + 1} ↦ y))).right
            left_inv := fun g ↦ by
              let A' : StructuredArrow PUnit.{v + 1} D :=
                StructuredArrow.mk (↾fun _ : PUnit.{v + 1} ↦ D.map g u₀)
              let m₁ : I₀ ⟶ A' := StructuredArrow.homMk g rfl
              let m₂ : I₀ ⟶ A' := initial.to A'
              exact congr_arg CommaMorphism.right (initial.hom_ext m₂ m₁)
            right_inv := fun y ↦ by
              let A' : StructuredArrow PUnit.{v + 1} D :=
                StructuredArrow.mk (↾fun _ : PUnit.{v + 1} ↦ y)
              exact congr_hom (initial.to A').w PUnit.unit }
        homEquiv_comp := fun {Y Z} f g ↦ by
          dsimp
          rw [D.map_comp, ConcreteCategory.comp_apply] }

/-- For a complete, well-copowered category `C` with an extremal projective generator `G`, `C` has
the `ES` property if and only if every continuous implicit partial operation on `Hom(G, -)`
extends to an implicit total operation. -/
theorem hasESProperty_iff_continuous_extendsToTotal
    [HasLimitsOfSize.{v, v} C] [WellCopowered.{v} C] (G : C) [IsExtremalProjectiveGenerator G] :
    HasESProperty C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsContinuous → p.ExtendsToTotal := by
  have : WellPowered.{v} C := wellPowered_of_isExtremalGenerator G
  have hRepIffCont : ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
      p.IsRepresentable ↔ p.IsContinuous := by
    intro I p
    let d : p.dom ⟶ coyoneda.obj (op (∐ fun _ : I ↦ G)) :=
      p.inc ≫ (coyonedaCopowerIso G I).inv
    have : Mono d := inferInstance
    exact subfunctor_isCorepresentable_iff_preservesLimits (∐ fun _ : I ↦ G) p.dom d
  rw [hasESProperty_iff_representable_extendsToTotal G]
  refine ⟨fun h I p hp ↦ h I p ((hRepIffCont I p).mpr hp),
    fun h I p hp ↦ h I p ((hRepIffCont I p).mp hp)⟩

end ContinuousOperations

end Papers.arxiv_2609_15626
