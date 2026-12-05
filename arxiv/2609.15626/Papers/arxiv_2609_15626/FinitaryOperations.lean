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

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2609_15626.BalancedOperations
public import Papers.arxiv_2609_15626.LocallyFinitelyPresentable

import Mathlib.Data.Finset.Lattice.Basic

/-!
# Finitary Implicit Partial Operations in Locally Finitely Presentable Categories

This module formalizes Section 7 of Luca Reggio's *On implicit operations and balanced
categories* (`arXiv:2609.15626v1`): arity reindexing of implicit partial operations along
equivalences, existence of extremal epimorphisms from finite copowers of an extremal generator
onto finitely generated objects in locally finitely presentable (`lfp`) categories, the
characterisation of the `ES` property (equivalently `WES`, `SES`, or balancedness) via
extendability of continuous finitary implicit partial operations in `lfp` categories satisfying
the amalgamation property (`AP`), and the joint concrete specialization on `Type v`. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_15626.functorPowerEquivIso` and
  `Papers.arxiv_2609_15626.ImplicitPartialOp.reindexEquiv`: natural isomorphism `V^I ≅ V^J`
  induced by an equivalence `I ≃ J` and transport of implicit partial operations preserving
  `IsRepresentable`, `IsContinuous`, `IsPrincipal`, and `ExtendsToTotal`.
* `Papers.arxiv_2609_15626.exists_finite_copower_extremalEpi_of_isFinitelyGenerated`: in an
  `lfp` category with an extremal generator `G`, every finitely generated object `A` is an
  extremal quotient of a finite copower of `G`.
* `Papers.arxiv_2609_15626.hasESProperty_iff_continuous_finitary_extendsToTotal`,
  `Papers.arxiv_2609_15626.hasESProperty_iff_continuous_fin_extendsToTotal`, and
  `Papers.arxiv_2609_15626.finitary_characterization_tfae`: equivalence of `ES`, `WES`, `SES`,
  `Balanced`, and extendability of all continuous finitary implicit partial operations `V^n ⇝ V`
  to total operations in an `lfp` category satisfying `AP` with an extremal projective generator
  `G`.
* `Papers.arxiv_2609_15626.instIsLocallyFinitelyPresentableType`,
  `Papers.arxiv_2609_15626.hasWESProperty_type`,
  `Papers.arxiv_2609_15626.continuous_finitary_extendsToTotal_type`,
  `Papers.arxiv_2609_15626.continuous_fin_extendsToTotal_type`, and
  `Papers.arxiv_2609_15626.binaryDiagonalPartialOp_type_extendsToTotal`: joint concrete
  instantiation on `Type v` with generator `PUnit.{v + 1}` and a non-total binary diagonal
  witness.

## Source correspondence

* Section 7, prose on finitary operations `V^n ⇝ V` (lines 647–648): `functorPowerEquivIso`,
  `ImplicitPartialOp.reindexEquiv`, `ImplicitPartialOp.isRepresentable_reindexEquiv_iff`,
  `ImplicitPartialOp.isContinuous_reindexEquiv_iff`,
  `ImplicitPartialOp.isPrincipal_reindexEquiv_iff`,
  `ImplicitPartialOp.extendsToTotal_reindexEquiv_iff`.
* Section 7, finite-copower extremal quotient construction (lines 665–683):
  `exists_finite_copower_extremalEpi_of_isFinitelyGenerated`.
* Section 7, Theorem 7.1 (`\label{t:SES-vs-implicit-operations-with-amalgam}`, lines 650–683):
  `hasESProperty_iff_continuous_finitary_extendsToTotal`,
  `hasESProperty_iff_continuous_fin_extendsToTotal`, `finitary_characterization_tfae`,
  `instIsLocallyFinitelyPresentableType`, `hasWESProperty_type`,
  `continuous_finitary_extendsToTotal_type`, `continuous_fin_extendsToTotal_type`.

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2609_15626

open Opposite CategoryTheory CategoryTheory.Limits ConcreteCategory PaperLib.CategoryTheory

attribute [local instance] ImplicitPartialOp.mono_inc
attribute [local instance] IsExtremalGenerator.extremalEpi_canonical
/-! ### Arity equivalence transport for functor powers and implicit partial operations -/

section ArityTransport

variable {C : Type u} [Category.{v} C]

/-- An equivalence of arity types `e : I ≃ J` induces a natural isomorphism
`functorPower V I ≅ functorPower V J` by precomposing tuples with `e.symm`. -/
def functorPowerEquivIso (V : C ⥤ Type v) {I J : Type v} (e : I ≃ J) :
    functorPower V I ≅ functorPower V J :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ↾fun α j ↦ α (e.symm j)
        inv := ↾fun β i ↦ β (e i)
        hom_inv_id := by
          ext α
          funext i
          exact congr_arg α (e.symm_apply_apply i)
        inv_hom_id := by
          ext β
          funext j
          exact congr_arg β (e.apply_symm_apply j) })
    (fun _ ↦ rfl)

/-- Forward evaluation of `functorPowerEquivIso`. -/
@[simp]
theorem functorPowerEquivIso_hom_app_apply (V : C ⥤ Type v) {I J : Type v} (e : I ≃ J) (X : C)
    (α : I → V.obj X) (j : J) :
    (functorPowerEquivIso V e).hom.app X α j = α (e.symm j) := by
  rfl

/-- Inverse evaluation of `functorPowerEquivIso`. -/
@[simp]
theorem functorPowerEquivIso_inv_app_apply (V : C ⥤ Type v) {I J : Type v} (e : I ≃ J) (X : C)
    (β : J → V.obj X) (i : I) :
    (functorPowerEquivIso V e).inv.app X β i = β (e i) := by
  rfl

/-- Transport an implicit partial operation of arity `I` along an equivalence `e : I ≃ J` to an
implicit partial operation of arity `J` with the same domain functor and operation map. -/
@[expose]
def ImplicitPartialOp.reindexEquiv {V : C ⥤ Type v} {I J : Type v} (e : I ≃ J)
    (p : ImplicitPartialOp V I) : ImplicitPartialOp V J where
  dom := p.dom
  inc := p.inc ≫ (functorPowerEquivIso V e).hom
  op := p.op

/-- Explicit structure formula for `ImplicitPartialOp.reindexEquiv`. -/
theorem ImplicitPartialOp.reindexEquiv_def {V : C ⥤ Type v} {I J : Type v} (e : I ≃ J)
    (p : ImplicitPartialOp V I) :
    p.reindexEquiv e =
      { dom := p.dom
        inc := p.inc ≫ (functorPowerEquivIso V e).hom
        op := p.op } := by
  rfl

/-- Domain functor of a reindexed implicit partial operation. -/
@[simp]
theorem ImplicitPartialOp.reindexEquiv_dom {V : C ⥤ Type v} {I J : Type v} (e : I ≃ J)
    (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).dom = p.dom := by
  rfl

/-- Inclusion natural transformation of a reindexed implicit partial operation. -/
@[simp]
theorem ImplicitPartialOp.reindexEquiv_inc {V : C ⥤ Type v} {I J : Type v} (e : I ≃ J)
    (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).inc = p.inc ≫ (functorPowerEquivIso V e).hom := by
  rfl

/-- Operation morphism of a reindexed implicit partial operation. -/
@[simp]
theorem ImplicitPartialOp.reindexEquiv_op {V : C ⥤ Type v} {I J : Type v} (e : I ≃ J)
    (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).op = p.op := by
  rfl

/-- Reindexing along an arity equivalence preserves and reflects representability. -/
@[simp]
theorem ImplicitPartialOp.isRepresentable_reindexEquiv_iff {V : C ⥤ Type v} {I J : Type v}
    (e : I ≃ J) (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).IsRepresentable ↔ p.IsRepresentable := by
  rfl

/-- Forward transport of `ImplicitPartialOp.IsRepresentable` along an arity equivalence. -/
theorem ImplicitPartialOp.IsRepresentable.reindexEquiv {V : C ⥤ Type v} {I J : Type v}
    {p : ImplicitPartialOp V I} (hp : p.IsRepresentable) (e : I ≃ J) :
    (p.reindexEquiv e).IsRepresentable :=
  (p.isRepresentable_reindexEquiv_iff e).mpr hp

/-- Reindexing along an arity equivalence preserves and reflects continuity. -/
@[simp]
theorem ImplicitPartialOp.isContinuous_reindexEquiv_iff {V : C ⥤ Type v} {I J : Type v}
    (e : I ≃ J) (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).IsContinuous ↔ p.IsContinuous := by
  rfl

/-- Forward transport of `ImplicitPartialOp.IsContinuous` along an arity equivalence. -/
theorem ImplicitPartialOp.IsContinuous.reindexEquiv {V : C ⥤ Type v} {I J : Type v}
    {p : ImplicitPartialOp V I} (hp : p.IsContinuous) (e : I ≃ J) :
    (p.reindexEquiv e).IsContinuous :=
  (p.isContinuous_reindexEquiv_iff e).mpr hp

/-- Forward transport of `ImplicitPartialOp.IsPrincipal` along an arity equivalence. -/
theorem ImplicitPartialOp.IsPrincipal.reindexEquiv {V : C ⥤ Type v} {I J : Type v}
    {p : ImplicitPartialOp V I} (hp : p.IsPrincipal) (e : I ≃ J) :
    (p.reindexEquiv e).IsPrincipal := by
  obtain ⟨A, x, hrange⟩ := hp
  let φ : coyoneda.obj (Opposite.op A) ⟶ functorPower V J :=
    coyonedaEquiv.symm x ≫ (functorPowerEquivIso V e).hom
  refine ⟨A, coyonedaEquiv φ, ?_⟩
  rw [principalSubfunctor_eq_range, Equiv.symm_apply_apply]
  change Subfunctor.range (p.inc ≫ (functorPowerEquivIso V e).hom) = Subfunctor.range φ
  rw [Subfunctor.range_comp, hrange, principalSubfunctor_eq_range, ← Subfunctor.range_comp]

/-- Reindexing along an arity equivalence preserves and reflects principality. -/
@[simp]
theorem ImplicitPartialOp.isPrincipal_reindexEquiv_iff {V : C ⥤ Type v} {I J : Type v}
    (e : I ≃ J) (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).IsPrincipal ↔ p.IsPrincipal := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.reindexEquiv e⟩
  obtain ⟨A, x, hrange⟩ := hp.reindexEquiv e.symm
  have hinc : ((p.reindexEquiv e).reindexEquiv e.symm).inc = p.inc := by
    ext X u
    funext i
    change p.inc.app X u (e.symm (e i)) = p.inc.app X u i
    rw [e.symm_apply_apply]
  exact ⟨A, x, hinc ▸ hrange⟩

/-- Reindexing along an arity equivalence preserves and reflects extendability to a total
operation. -/
@[simp]
theorem ImplicitPartialOp.extendsToTotal_reindexEquiv_iff {V : C ⥤ Type v} {I J : Type v}
    (e : I ≃ J) (p : ImplicitPartialOp V I) :
    (p.reindexEquiv e).ExtendsToTotal ↔ p.ExtendsToTotal := by
  refine ⟨fun ⟨g', hg'⟩ ↦ ⟨(functorPowerEquivIso V e).hom ≫ g', ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨(functorPowerEquivIso V e).inv ≫ g, ?_⟩⟩
  · rw [← Category.assoc]
    exact hg'
  · dsimp [ImplicitPartialOp.reindexEquiv]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hg]

/-- Forward transport of `ImplicitPartialOp.ExtendsToTotal` along an arity equivalence. -/
theorem ImplicitPartialOp.ExtendsToTotal.reindexEquiv {V : C ⥤ Type v} {I J : Type v}
    {p : ImplicitPartialOp V I} (hp : p.ExtendsToTotal) (e : I ≃ J) :
    (p.reindexEquiv e).ExtendsToTotal :=
  (p.extendsToTotal_reindexEquiv_iff e).mpr hp

end ArityTransport

/-! ### Finite-copower extremal epimorphisms onto finitely generated objects -/

section FiniteCopowerCover

variable {C : Type u} [Category.{v} C]

/-- In a locally finitely presentable category `C` admitting an extremal generator `G`, every
finitely generated object `A` admits an extremal epimorphism `(∐ fun _ : J ↦ G) ⟶ A` from a
finite copower of `G`. -/
theorem exists_finite_copower_extremalEpi_of_isFinitelyGenerated
    [IsLocallyFinitelyPresentable.{v} C] (G : C) [IsExtremalGenerator G] (A : C)
    [IsFinitelyGenerated.{v} A] :
    ∃ (J : Type v) (_ : Finite J) (g : (∐ fun _ : J ↦ G) ⟶ A), ExtremalEpi g := by
  classical
  let _ : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_lfp C
  have : WellPowered.{v} C := wellPowered_of_lfp C
  have : HasColimitsOfSize.{v, v} C := inferInstance
  let I : Type v := G ⟶ A
  let _ : IsFiltered (Finset I) :=
    { nonempty := ⟨∅⟩
      cocone_objs := fun J₁ J₂ ↦
        ⟨J₁ ∪ J₂, homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right, trivial⟩
      cocone_maps := fun {_ J₂} _ _ ↦ ⟨J₂, 𝟙 J₂, Subsingleton.elim _ _⟩ }
  let SubJ (J : Finset I) : Type v := { i : I // i ∈ J }
  let Δ : Finset I ⥤ C :=
    { obj J := ∐ fun _ : SubJ J ↦ G
      map {J K} h :=
        Sigma.desc fun j : SubJ J ↦ Sigma.ι (fun _ : SubJ K ↦ G) ⟨j.1, leOfHom h j.2⟩
      map_id J := Sigma.hom_ext _ _ fun j ↦ by simp
      map_comp {J K L} h₁ h₂ := Sigma.hom_ext _ _ fun j ↦ by simp }
  let cΔ : Cocone Δ :=
    { pt := ∐ fun _ : I ↦ G
      ι :=
        { app J := Sigma.desc fun j : SubJ J ↦ Sigma.ι (fun _ : I ↦ G) j.1
          naturality J K h := by
            dsimp [Δ]
            apply Sigma.hom_ext
            intro j
            simp } }
  have hcΔ : IsColimit cΔ :=
    { desc := fun t ↦
        Sigma.desc fun i : I ↦
          Sigma.ι (fun _ : SubJ {i} ↦ G) ⟨i, Finset.mem_singleton_self i⟩ ≫ t.ι.app {i}
      fac := fun t J ↦ by
        apply Sigma.hom_ext
        intro j
        have hj : ({j.1} : Finset I) ≤ J := Finset.singleton_subset_iff.mpr j.2
        have htw := t.w (homOfLE hj)
        dsimp [cΔ, Δ] at htw ⊢
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
        have hι :=
          Sigma.ι (fun _ : SubJ {j.1} ↦ G) ⟨j.1, Finset.mem_singleton_self j.1⟩ ≫= htw
        simpa using hι.symm
      uniq := fun t u hu ↦ by
        apply Sigma.hom_ext
        intro i
        have hi := Sigma.ι (fun _ : SubJ {i} ↦ G) ⟨i, Finset.mem_singleton_self i⟩ ≫= hu {i}
        dsimp [cΔ] at hi
        rw [Sigma.ι_comp_desc]
        simpa using hi }
  let ε (J : Finset I) : Δ.obj J ⟶ A := cΔ.ι.app J ≫ canonicalCopowerArrow G A
  let M_sub (J : Finset I) : Subobject A := extremalImageSubobject (ε J)
  let e_map (J : Finset I) : Δ.obj J ⟶ (M_sub J : C) := factorThruExtremalImageSubobject (ε J)
  have he_ext (J : Finset I) : ExtremalEpi (e_map J) :=
    extremalEpi_factorThruExtremalImageSubobject (ε J)
  have hε_nat {J K : Finset I} (h : J ⟶ K) : Δ.map h ≫ ε K = ε J := by
    dsimp [ε]
    rw [← Category.assoc, cΔ.w h]
  have hM_mono {J K : Finset I} (h : J ≤ K) : M_sub J ≤ M_sub K := by
    have hfac_JK : (M_sub K).Factors (ε J) := by
      rw [← hε_nat (homOfLE h)]
      exact Subobject.factors_of_factors_right _ (extremalImageSubobject_factors (ε K))
    exact extremalImageSubobject_le_of_factors (ε J) hfac_JK
  let Γ : Finset I ⥤ C :=
    { obj J := (M_sub J : C)
      map {J K} h := Subobject.ofLE (M_sub J) (M_sub K) (hM_mono (leOfHom h))
      map_id J := Subobject.ofLE_refl (M_sub J)
      map_comp _ _ := (cancel_mono (Subobject.arrow _)).mp (by simp) }
  have hΓ_mono : ∀ {J K : Finset I} (h : J ⟶ K), Mono (Γ.map h) := by
    intro J K h
    have hfac_map :
        Subobject.ofLE (M_sub J) (M_sub K) (hM_mono (leOfHom h)) ≫ (M_sub K).arrow =
          (M_sub J).arrow :=
      Subobject.ofLE_arrow _
    change Mono (Subobject.ofLE (M_sub J) (M_sub K) (hM_mono (leOfHom h)))
    exact mono_of_mono_fac hfac_map
  let sΓ : Cocone Γ :=
    { pt := A
      ι :=
        { app J := (M_sub J).arrow
          naturality J K h := by
            change Subobject.ofLE (M_sub J) (M_sub K) (hM_mono (leOfHom h)) ≫ (M_sub K).arrow =
              (M_sub J).arrow ≫ 𝟙 A
            rw [Category.comp_id, Subobject.ofLE_arrow] } }
  have hsΓ_mono : ∀ J : Finset I, Mono (sΓ.ι.app J) := fun J ↦ by
    change Mono (M_sub J).arrow
    infer_instance
  let hcΓ := colimit.isColimit Γ
  let m : colimit Γ ⟶ A := hcΓ.desc sΓ
  have hm_mono : Mono m := mono_desc_of_isColimit Γ hcΓ sΓ
  let tΔ : Cocone Δ :=
    { pt := colimit Γ
      ι :=
        { app J := e_map J ≫ colimit.ι Γ J
          naturality J K h := by
            have hcomm : Δ.map h ≫ e_map K = e_map J ≫ Γ.map h := by
              rw [← cancel_mono (M_sub K).arrow, Category.assoc, Category.assoc]
              have hofLE : Γ.map h ≫ (M_sub K).arrow = (M_sub J).arrow :=
                Subobject.ofLE_arrow _
              rw [hofLE, factorThruExtremalImageSubobject_arrow,
                factorThruExtremalImageSubobject_arrow, hε_nat]
            dsimp
            rw [Category.comp_id, ← Category.assoc, hcomm, Category.assoc, colimit.w Γ h] } }
  let p_lift : (∐ fun _ : I ↦ G) ⟶ colimit Γ := hcΔ.desc tΔ
  have hp_epi : Epi p_lift :=
    ⟨fun {Z} u v huv ↦ colimit.hom_ext fun J ↦ by
      have : Epi (e_map J) := (he_ext J).toEpi
      rw [← cancel_epi (e_map J), ← Category.assoc, ← Category.assoc]
      change tΔ.ι.app J ≫ u = tΔ.ι.app J ≫ v
      rw [← hcΔ.fac tΔ J, Category.assoc, Category.assoc, huv]⟩
  have hcan_fac : p_lift ≫ m = canonicalCopowerArrow G A := by
    refine hcΔ.hom_ext fun J ↦ ?_
    rw [← Category.assoc, hcΔ.fac tΔ J]
    have hfacΓ : colimit.ι Γ J ≫ m = (M_sub J).arrow := hcΓ.fac sΓ J
    dsimp [tΔ, ε]
    rw [Category.assoc, hfacΓ]
    exact factorThruExtremalImageSubobject_arrow (ε J)
  have hm_iso : IsIso m :=
    ExtremalEpi.isIso (canonicalCopowerArrow G A) p_lift m hcan_fac
  let hsΓ : IsColimit sΓ :=
    IsColimit.ofIsoColimit hcΓ (Cocone.ext (asIso m) fun J ↦ hcΓ.fac sΓ J)
  obtain ⟨J, q, hq⟩ := IsFinitelyGenerated.exists_hom_of_isColimit hsΓ (𝟙 A)
  have hq' : q ≫ (M_sub J).arrow = 𝟙 A := hq
  have harrow_q : (M_sub J).arrow ≫ q = 𝟙 (M_sub J : C) := by
    rw [← cancel_mono (M_sub J).arrow, Category.assoc, hq', Category.comp_id, Category.id_comp]
  have : IsIso (M_sub J).arrow := ⟨⟨q, harrow_q, hq'⟩⟩
  have hεJ_eq : e_map J ≫ (M_sub J).arrow = ε J :=
    factorThruExtremalImageSubobject_arrow (ε J)
  have hεJ_ext : ExtremalEpi (ε J) := by
    rw [← hεJ_eq]
    have := he_ext J
    exact extremalEpi_comp_isIso (e_map J) (M_sub J).arrow
  exact ⟨SubJ J, inferInstance, ε J, hεJ_ext⟩

end FiniteCopowerCover

/-! ### Characterisation of `ES` via continuous finitary implicit partial operations -/

section FinitaryCharacterization

variable {C : Type u} [Category.{v} C]

/-- In a locally finitely presentable category `C` satisfying the amalgamation property and
admitting an extremal projective generator `G`, `C` has the `ES` property if and only if every
continuous finitary implicit partial operation on `Hom(G, -)` extends to a total operation. -/
theorem hasESProperty_iff_continuous_finitary_extendsToTotal
    [IsLocallyFinitelyPresentable.{v} C] [HasAmalgamationProperty C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    HasESProperty C ↔
      ∀ (I : Type v) [Finite I] (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsContinuous → p.ExtendsToTotal := by
  have : HasLimitsOfSize.{v, v} C := hasLimits_of_lfp C
  have : WellCopowered.{v} C := wellCopowered_of_lfp C
  refine ⟨fun hES I _ p hp ↦ (hasESProperty_iff_continuous_extendsToTotal G).mp hES I p hp,
    fun hfin ↦ ?_⟩
  have hWES : HasWESProperty C := by
    refine ⟨fun {A B} _ _ f _ ↦ ?_⟩
    obtain ⟨J, _, g, hg_ext⟩ := exists_finite_copower_extremalEpi_of_isFinitelyGenerated G A
    have : Epi g := hg_ext.toEpi
    have : Epi (g ≫ f) := epi_comp g f
    have hgf_ext : ExtremalEpi (g ≫ f) := by
      refine (extremalEpi_iff_delta_extendsToTotal G J B (g ≫ f)).mpr fun φ ↦ ?_
      let p₀ : ImplicitPartialOp (coyoneda.obj (op G)) J :=
        { dom := coyoneda.obj (op B)
          inc := deltaToPower G J (g ≫ f)
          op := φ }
      have hp₀_rep : p₀.IsRepresentable := Functor.IsCorepresentable.mk' (Iso.refl _)
      exact hfin J p₀ hp₀_rep.isContinuous
    refine
      { toEpi := inferInstance
        isIso := fun {Z} p m hpm _ ↦ ?_ }
    refine hgf_ext.isIso (g ≫ p) m ?_
    rw [Category.assoc, hpm]
  exact ((wes_es_ses_tfae C).out 1 2).mp hWES

/-- Standard `Fin n`-indexed (`ULift.{v} (Fin n)`) formulation of
`hasESProperty_iff_continuous_finitary_extendsToTotal`. -/
theorem hasESProperty_iff_continuous_fin_extendsToTotal
    [IsLocallyFinitelyPresentable.{v} C] [HasAmalgamationProperty C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    HasESProperty C ↔
      ∀ (n : ℕ) (p : ImplicitPartialOp (coyoneda.obj (op G)) (ULift.{v} (Fin n))),
        p.IsContinuous → p.ExtendsToTotal := by
  rw [hasESProperty_iff_continuous_finitary_extendsToTotal G]
  refine ⟨fun h n p hp ↦ h (ULift.{v} (Fin n)) p hp, fun h I _ p hp ↦ ?_⟩
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin I
  let e : I ≃ ULift.{v} (Fin n) := e₀.trans Equiv.ulift.symm
  exact (p.extendsToTotal_reindexEquiv_iff e).mp (h n (p.reindexEquiv e) (hp.reindexEquiv e))

/-- Unified equivalence in a locally finitely presentable category `C` satisfying the amalgamation
property with an extremal projective generator `G` between:
1. `HasESProperty C`;
2. `HasWESProperty C`;
3. `HasSESProperty C`;
4. `Balanced C`;
5. extendability of all continuous finitary implicit partial operations on `Hom(G, -)` indexed by
   arbitrary finite types `I : Type v`;
6. extendability of all continuous finitary implicit partial operations on `Hom(G, -)` indexed by
   `ULift.{v} (Fin n)` for `n : ℕ`. -/
theorem finitary_characterization_tfae
    [IsLocallyFinitelyPresentable.{v} C] [HasAmalgamationProperty C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    List.TFAE
      [HasESProperty C,
        HasWESProperty C,
        HasSESProperty C,
        Balanced C,
        ∀ (I : Type v) [Finite I] (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
          p.IsContinuous → p.ExtendsToTotal,
        ∀ (n : ℕ) (p : ImplicitPartialOp (coyoneda.obj (op G)) (ULift.{v} (Fin n))),
          p.IsContinuous → p.ExtendsToTotal] := by
  tfae_have 2 ↔ 1 := (wes_es_ses_tfae C).out 1 2
  tfae_have 1 ↔ 3 := (wes_es_ses_tfae C).out 2 3
  tfae_have 1 ↔ 4 := (wes_es_ses_tfae C).out 2 4
  tfae_have 1 ↔ 5 := hasESProperty_iff_continuous_finitary_extendsToTotal G
  tfae_have 1 ↔ 6 := hasESProperty_iff_continuous_fin_extendsToTotal G
  tfae_finish

end FinitaryCharacterization

/-! ### Joint concrete specialization on `Type v` -/

section TypeSpecialization

/-- Scoped local presentability instance making `Type v` locally finitely presentable. -/
scoped instance instIsLocallyFinitelyPresentableType :
    IsLocallyFinitelyPresentable.{v} (Type v) :=
  PaperLib.CategoryTheory.isLocallyFinitelyPresentable_type

/-- `Type v` satisfies the weak `ES` property (`WES`). -/
instance hasWESProperty_type : HasWESProperty (Type v) :=
  HasESProperty.hasWESProperty

/-- Every continuous finitary implicit partial operation on `Hom(PUnit.{v + 1}, -)` in `Type v`
extends to an implicit total operation, obtained by specializing
`hasESProperty_iff_continuous_finitary_extendsToTotal` to `C = Type v` and `G = PUnit.{v + 1}`
using the joint instances `instIsLocallyFinitelyPresentableType`, `hasAmalgamationProperty_type`,
`isExtremalProjectiveGenerator_punit`, and `hasESProperty_type`. -/
theorem continuous_finitary_extendsToTotal_type (I : Type v) [Finite I]
    (p : ImplicitPartialOp (coyoneda.obj (op PUnit.{v + 1})) I) (hp : p.IsContinuous) :
    p.ExtendsToTotal :=
  (hasESProperty_iff_continuous_finitary_extendsToTotal PUnit.{v + 1}).mp
    hasESProperty_type I p hp

/-- `ULift.{v} (Fin n)`-indexed specialization of `continuous_finitary_extendsToTotal_type` on
`Type v`. -/
theorem continuous_fin_extendsToTotal_type (n : ℕ)
    (p : ImplicitPartialOp (coyoneda.obj (op PUnit.{v + 1})) (ULift.{v} (Fin n)))
    (hp : p.IsContinuous) :
    p.ExtendsToTotal :=
  (hasESProperty_iff_continuous_fin_extendsToTotal PUnit.{v + 1}).mp hasESProperty_type n p hp

/-- The codiagonal morphism `(∐ fun _ : ULift.{v} (Fin 2) ↦ PUnit.{v + 1}) ⟶ PUnit.{v + 1}` in
`Type v` is an epimorphism because its first coprojection is a section. -/
theorem epi_codiagonal_punit_fin2 :
    Epi (Sigma.desc (fun _ : ULift.{v} (Fin 2) ↦ 𝟙 PUnit.{v + 1})) := by
  have hsec :
      Sigma.ι (fun _ : ULift.{v} (Fin 2) ↦ PUnit.{v + 1}) (ULift.up 0) ≫
        Sigma.desc (fun _ : ULift.{v} (Fin 2) ↦ 𝟙 PUnit.{v + 1}) = 𝟙 PUnit.{v + 1} :=
    Sigma.ι_comp_desc _ _
  have : IsSplitEpi (Sigma.desc (fun _ : ULift.{v} (Fin 2) ↦ 𝟙 PUnit.{v + 1})) :=
    IsSplitEpi.mk' ⟨Sigma.ι (fun _ : ULift.{v} (Fin 2) ↦ PUnit.{v + 1}) (ULift.up 0), hsec⟩
  infer_instance

/-- Concrete binary diagonal implicit partial operation on `Hom(PUnit.{v + 1}, -)` in `Type v`,
defined only on constant pairs `(x, x)` and returning `x`. -/
@[expose]
noncomputable def binaryDiagonalPartialOp_type :
    ImplicitPartialOp (coyoneda.obj (op PUnit.{v + 1})) (ULift.{v} (Fin 2)) :=
  have := epi_codiagonal_punit_fin2.{v}
  { dom := coyoneda.obj (op PUnit.{v + 1})
    inc :=
      deltaToPower PUnit.{v + 1} (ULift.{v} (Fin 2))
        (Sigma.desc (fun _ : ULift.{v} (Fin 2) ↦ 𝟙 PUnit.{v + 1}))
    op := 𝟙 (coyoneda.obj (op PUnit.{v + 1})) }

/-- `binaryDiagonalPartialOp_type` is a genuine proper partial operation (its domain inclusion is
not an isomorphism) that is continuous and extends to an implicit total operation on `Type v`. -/
theorem binaryDiagonalPartialOp_type_extendsToTotal :
    binaryDiagonalPartialOp_type.{v}.IsContinuous ∧
      ¬ IsIso binaryDiagonalPartialOp_type.{v}.inc ∧
      binaryDiagonalPartialOp_type.{v}.ExtendsToTotal := by
  have hp_rep : binaryDiagonalPartialOp_type.{v}.IsRepresentable :=
    Functor.IsCorepresentable.mk' (Iso.refl _)
  have hp_cont : binaryDiagonalPartialOp_type.{v}.IsContinuous := hp_rep.isContinuous
  refine ⟨hp_cont, ?_,
    continuous_fin_extendsToTotal_type 2 binaryDiagonalPartialOp_type.{v} hp_cont⟩
  intro hIso
  have hIsoApp : IsIso (binaryDiagonalPartialOp_type.{v}.inc.app (ULift.{v} Bool)) :=
    inferInstance
  have hsurj :
      Function.Surjective
        ((deltaToPower PUnit.{v + 1} (ULift.{v} (Fin 2))
          (Sigma.desc (fun _ : ULift.{v} (Fin 2) ↦ 𝟙 PUnit.{v + 1}))).app (ULift.{v} Bool)) :=
    (epi_iff_surjective (binaryDiagonalPartialOp_type.{v}.inc.app (ULift.{v} Bool))).mp
      inferInstance
  let pair : ULift.{v} (Fin 2) → (PUnit.{v + 1} ⟶ ULift.{v} Bool) :=
    fun j ↦ TypeCat.ofHom fun _ ↦ ULift.up (j.down == 0)
  obtain ⟨f, hf⟩ := hsurj pair
  have h0 : f = pair (ULift.up 0) := by
    have h0_raw := congr_fun hf (ULift.up 0)
    rwa [deltaToPower_app_apply, Sigma.ι_comp_desc_assoc, Category.id_comp] at h0_raw
  have h1 : f = pair (ULift.up 1) := by
    have h1_raw := congr_fun hf (ULift.up 1)
    rwa [deltaToPower_app_apply, Sigma.ι_comp_desc_assoc, Category.id_comp] at h1_raw
  have h01 : pair (ULift.up 0) = pair (ULift.up 1) := h0.symm.trans h1
  have heval := ConcreteCategory.congr_hom h01 PUnit.unit
  exact Bool.false_ne_true (ULift.up.inj heval.symm)

end TypeSpecialization

end Papers.arxiv_2609_15626
