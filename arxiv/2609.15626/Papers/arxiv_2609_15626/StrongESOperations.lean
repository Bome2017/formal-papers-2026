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
public import Papers.arxiv_2609_15626.BalancedOperations
public import Mathlib.Data.List.TFAE

import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Strong ES Property and Principal Implicit Partial Operations

This module formalizes Section 5 and Section 1 (the unified characterization theorem) of Luca
Reggio's preprint *On implicit operations and balanced categories* (`arXiv:2609.15626v1`). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_15626.hasSESProperty_tfae`: equivalence of the strong `ES` property
  (`SES`), extendability of all principal implicit partial operations on `Hom(G, -)` to total
  operations, and equalizer-lifting along monomorphisms from an extremal projective generator `G`.
* `Papers.arxiv_2609_15626.hasSESProperty_iff_principal_extendsToTotal`: characterization of
  `HasSESProperty C` in terms of extending principal implicit partial operations.
* `Papers.arxiv_2609_15626.main_characterization` and
  `Papers.arxiv_2609_15626.main_characterization_balanced`: the unified characterization of the
  `ES` property (equivalently, balancedness) and the `SES` property via representable, principal,
  and continuous implicit partial operations.

## Source correspondence

* Section 5, Theorem 5.4 & Section 1, Theorem 1.1(ii): `hasSESProperty_tfae`,
  `hasSESProperty_iff_principal_extendsToTotal`.
* Section 1, Theorem 1.1: `main_characterization`, `main_characterization_balanced`.

## Formalization Notes

None.
-/

@[expose] public section

universe v u

open Opposite CategoryTheory CategoryTheory.Limits ConcreteCategory

namespace Papers.arxiv_2609_15626

attribute [local instance] ImplicitPartialOp.mono_inc
attribute [local instance] IsExtremalGenerator.extremalEpi_canonical
section StrongESOperations

variable {C : Type u} [Category.{v} C]

private theorem hasSESProperty_imp_lifting [HasSESProperty C] (G : C) :
    ∀ ⦃A B : C⦄ (m : A ⟶ B) [Mono m] (x : G ⟶ B),
      (∀ ⦃Z : C⦄ (α β : B ⟶ Z), m ≫ α = m ≫ β → x ≫ α = x ≫ β) →
        ∃ w : G ⟶ A, w ≫ m = x := by
  intro A B m _ x hx
  have : IsRegularMono m := isRegularMono_of_mono m
  have hx_eq : x ≫ IsRegularMono.left m = x ≫ IsRegularMono.right m :=
    hx (IsRegularMono.left m) (IsRegularMono.right m) (IsRegularMono.w m)
  exact ⟨IsRegularMono.lift m x hx_eq, IsRegularMono.fac m x hx_eq⟩

private theorem lifting_imp_hasSESProperty [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalGenerator G]
    (h3 : ∀ ⦃A B : C⦄ (m : A ⟶ B) [Mono m] (x : G ⟶ B),
      (∀ ⦃Z : C⦄ (α β : B ⟶ Z), m ≫ α = m ≫ β → x ≫ α = x ≫ β) →
        ∃ w : G ⟶ A, w ≫ m = x) :
    HasSESProperty C := by
  have := hasFiniteLimits_of_hasLimitsOfSize C
  have : WellPowered.{v} C := wellPowered_of_isExtremalGenerator G
  refine ⟨fun {A B} m _ ↦ ?_⟩
  let P : Subobject B → Prop := fun S ↦
    ∃ (Z : C) (α β : B ⟶ Z), m ≫ α = m ≫ β ∧ S = Subobject.mk (equalizer.ι α β)
  let S_set := { S : Subobject B // P S }
  have : Small.{v} S_set := inferInstance
  let J : Type v := Shrink.{v} S_set
  let Z_j (j : J) : C := Classical.choose ((equivShrink.{v} S_set).symm j).2
  let α_j (j : J) : B ⟶ Z_j j :=
    Classical.choose (Classical.choose_spec ((equivShrink.{v} S_set).symm j).2)
  let β_j (j : J) : B ⟶ Z_j j :=
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec ((equivShrink.{v} S_set).symm j).2))
  have hspec (j : J) :
      m ≫ α_j j = m ≫ β_j j ∧
        ((equivShrink.{v} S_set).symm j).1 = Subobject.mk (equalizer.ι (α_j j) (β_j j)) :=
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec ((equivShrink.{v} S_set).symm j).2))
  let α : B ⟶ ∏ᶜ Z_j := Pi.lift α_j
  let β : B ⟶ ∏ᶜ Z_j := Pi.lift β_j
  have hm_eq : m ≫ α = m ≫ β := by
    apply Pi.hom_ext
    intro j
    simpa [α, β] using (hspec j).1
  let e : equalizer α β ⟶ B := equalizer.ι α β
  let ι : A ⟶ equalizer α β := equalizer.lift m hm_eq
  have hfac : ι ≫ e = m := equalizer.lift_ι m hm_eq
  have : Mono ι := mono_of_mono_fac hfac
  have hι_iso : IsIso ι := by
    refine (IsExtremalGenerator.isStrongGenerator (G := G)).isIso_of_mono ι fun G' hG' y ↦ ?_
    cases (ObjectProperty.singleton_iff _ _).mp hG'
    have hx_lift : ∀ ⦃Z : C⦄ (u v : B ⟶ Z), m ≫ u = m ≫ v → (y ≫ e) ≫ u = (y ≫ e) ≫ v := by
      intro Z u v huv
      let S₀ : Subobject B := Subobject.mk (equalizer.ι u v)
      let j₀ : J := equivShrink.{v} S_set ⟨S₀, Z, u, v, huv, rfl⟩
      have hS₀_eq : Subobject.mk (equalizer.ι u v) =
          Subobject.mk (equalizer.ι (α_j j₀) (β_j j₀)) := by
        have hsymm : ((equivShrink.{v} S_set).symm j₀).1 = S₀ :=
          congr_arg Subtype.val (Equiv.symm_apply_apply (equivShrink.{v} S_set) _)
        exact hsymm.symm.trans (hspec j₀).2
      have he_j₀ : e ≫ α_j j₀ = e ≫ β_j j₀ := by
        have hcond := equalizer.condition α β =≫ Pi.π Z_j j₀
        simpa [e, α, β] using hcond
      have hfac_u : (Subobject.mk (equalizer.ι u v)).Factors e := by
        rw [hS₀_eq, Subobject.mk_factors_iff]
        exact ⟨equalizer.lift e he_j₀, equalizer.lift_ι e he_j₀⟩
      let k : equalizer α β ⟶ equalizer u v :=
        (Subobject.mk (equalizer.ι u v)).factorThru e hfac_u ≫
          (Subobject.underlyingIso (equalizer.ι u v)).hom
      have hk : k ≫ equalizer.ι u v = e := by
        dsimp [k]
        rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
      calc
        (y ≫ e) ≫ u = y ≫ (k ≫ equalizer.ι u v) ≫ u := by rw [hk, Category.assoc]
        _ = y ≫ k ≫ equalizer.ι u v ≫ u := by simp only [Category.assoc]
        _ = y ≫ k ≫ equalizer.ι u v ≫ v := by rw [equalizer.condition u v]
        _ = (y ≫ e) ≫ v := by simp only [← Category.assoc, hk]
    obtain ⟨w, hw⟩ := h3 m (y ≫ e) hx_lift
    refine ⟨w, ?_⟩
    rw [← cancel_mono e, Category.assoc, hfac, hw]
  let arrowIso : Arrow.mk e ≅ Arrow.mk m :=
    Arrow.isoMk (asIso ι).symm (Iso.refl B) (by simp [← hfac])
  exact isRegularMono_of_regularMono (RegularMono.ofArrowIso arrowIso (RegularMono.equalizer α β))

private theorem principal_extendsToTotal_imp_lifting (G : C) [IsExtremalGenerator G]
    (h2 : ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
      p.IsPrincipal → p.ExtendsToTotal) :
    ∀ ⦃A B : C⦄ (m : A ⟶ B) (x : G ⟶ B),
      (∀ ⦃Z : C⦄ (α β : B ⟶ Z), m ≫ α = m ≫ β → x ≫ α = x ≫ β) →
        ∃ w : G ⟶ A, w ≫ m = x := by
  intro A B m x hx
  let V := coyoneda.obj (op G)
  let I : Type v := G ⟶ A
  let εA : (∐ fun _ : I ↦ G) ⟶ A := canonicalCopowerArrow G A
  have hεA : ExtremalEpi εA := inferInstance
  have : Epi εA := hεA.toEpi
  let y₀ : (functorPower V I).obj B := (coyonedaCopowerIso G I).hom.app B (εA ≫ m)
  let D : Subfunctor (functorPower V I) := principalSubfunctor (functorPower V I) y₀
  have hwell : ∀ {K : C} {h₀ h₁ : B ⟶ K},
      (functorPower V I).map h₀ y₀ = (functorPower V I).map h₁ y₀ → x ≫ h₀ = x ≫ h₁ := by
    intro K h₀ h₁ hh
    have hcomp : εA ≫ m ≫ h₀ = εA ≫ m ≫ h₁ := by
      apply Sigma.hom_ext
      intro i
      have hi := congr_fun hh i
      change (Sigma.ι (fun _ : I ↦ G) i ≫ εA ≫ m) ≫ h₀ =
        (Sigma.ι (fun _ : I ↦ G) i ≫ εA ≫ m) ≫ h₁ at hi
      simpa only [Category.assoc] using hi
    exact hx h₀ h₁ ((cancel_epi εA).mp hcomp)
  let φ : D.toFunctor ⟶ V :=
    { app K := ↾fun z ↦ x ≫ Classical.choose z.2
      naturality K L g := by
        ext z
        let h : B ⟶ K := Classical.choose z.2
        have hh : (functorPower V I).map h y₀ = z.1 := Classical.choose_spec z.2
        have hhg : (functorPower V I).map (Classical.choose (D.toFunctor.map g z).2) y₀ =
            (functorPower V I).map (h ≫ g) y₀ := by
          rw [Classical.choose_spec (D.toFunctor.map g z).2, (functorPower V I).map_comp,
            ConcreteCategory.comp_apply, hh]
          rfl
        change x ≫ Classical.choose (D.toFunctor.map g z).2 = (x ≫ h) ≫ g
        rw [hwell hhg, Category.assoc] }
  let p : ImplicitPartialOp V I := ImplicitPartialOp.ofPrincipal y₀ φ
  obtain ⟨ψ, hψ⟩ := h2 I p (ImplicitPartialOp.isPrincipal_ofPrincipal y₀ φ)
  let q : G ⟶ ∐ fun _ : I ↦ G := implicitTotalOpEquivHom G I ψ
  have hq_symm : (implicitTotalOpEquivHom G I).symm q = ψ :=
    Equiv.symm_apply_apply (implicitTotalOpEquivHom G I) ψ
  let u₀ : D.obj B := ⟨y₀, mem_principalSubfunctor_self (functorPower V I) y₀⟩
  have hψu₀ : ψ.app B y₀ = φ.app B u₀ :=
    congr_hom (NatTrans.congr_app hψ B) u₀
  have hφu₀ : φ.app B u₀ = x := by
    have h1 : (functorPower V I).map (Classical.choose u₀.2) y₀ =
        (functorPower V I).map (𝟙 B) y₀ := by
      rw [Classical.choose_spec u₀.2, (functorPower V I).map_id, ConcreteCategory.id_apply]
    change x ≫ Classical.choose u₀.2 = x
    rw [hwell h1, Category.comp_id]
  have hdesc : Sigma.desc y₀ = εA ≫ m := by
    apply Sigma.hom_ext
    intro i
    exact Sigma.ι_comp_desc y₀ i
  have hψy₀ : ψ.app B y₀ = (q ≫ εA) ≫ m := by
    have hq_eval : ((implicitTotalOpEquivHom G I).symm q).app B y₀ = q ≫ Sigma.desc y₀ := rfl
    rw [← hq_symm, hq_eval, hdesc, Category.assoc]
  exact ⟨q ≫ εA, hψy₀.symm.trans (hψu₀.trans hφu₀)⟩

private theorem lifting_imp_principal_extendsToTotal [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalProjectiveGenerator G]
    (h3 : ∀ ⦃A B : C⦄ (m : A ⟶ B) [Mono m] (x : G ⟶ B),
      (∀ ⦃Z : C⦄ (α β : B ⟶ Z), m ≫ α = m ≫ β → x ≫ α = x ≫ β) →
        ∃ w : G ⟶ A, w ≫ m = x) :
    ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
      p.IsPrincipal → p.ExtendsToTotal := by
  intro I p hp
  obtain ⟨B, y, hrange⟩ := hp
  let y' : (∐ fun _ : I ↦ G) ⟶ B := (coyonedaCopowerIso G I).inv.app B y
  obtain ⟨A, e, m, he, hm, hfac⟩ := exists_extremalEpi_mono_factorisation G y'
  let r : p.dom ≅ (Subfunctor.range p.inc).toFunctor := asIso (Subfunctor.toRange p.inc)
  have hy_mem : y ∈ (Subfunctor.range p.inc).obj B := by
    rw [hrange]
    exact mem_principalSubfunctor_self (functorPower (coyoneda.obj (op G)) I) y
  let y_in : (Subfunctor.range p.inc).obj B := ⟨y, hy_mem⟩
  let u : p.dom.obj B := r.inv.app B y_in
  have hu_inc : p.inc.app B u = y := by
    have h1 : r.hom.app B (r.inv.app B y_in) = y_in :=
      congr_hom (NatTrans.congr_app r.inv_hom_id B) y_in
    have h2 : (r.hom.app B u).val = p.inc.app B u := Subfunctor.toRange_app_val p.inc u
    exact h2.symm.trans (congr_arg Subtype.val h1)
  let x : G ⟶ B := p.op.app B u
  have hx_eq : ∀ ⦃Z : C⦄ (α β : B ⟶ Z), m ≫ α = m ≫ β → x ≫ α = x ≫ β := by
    intro Z α β hαβ
    have hy'_eq : y' ≫ α = y' ≫ β := by
      rw [← hfac, Category.assoc, hαβ, ← Category.assoc]
    have hy_map : (functorPower (coyoneda.obj (op G)) I).map α y =
        (functorPower (coyoneda.obj (op G)) I).map β y := by
      funext i
      change y i ≫ α = y i ≫ β
      rw [← Sigma.ι_comp_desc y i, Category.assoc, Category.assoc]
      exact Sigma.ι (fun _ : I ↦ G) i ≫= hy'_eq
    have hnat_α : p.inc.app Z (p.dom.map α u) =
        (functorPower (coyoneda.obj (op G)) I).map α (p.inc.app B u) := by
      simpa only [ConcreteCategory.comp_apply] using congr_hom (p.inc.naturality α) u
    have hnat_β : p.inc.app Z (p.dom.map β u) =
        (functorPower (coyoneda.obj (op G)) I).map β (p.inc.app B u) := by
      simpa only [ConcreteCategory.comp_apply] using congr_hom (p.inc.naturality β) u
    have hinc_eq : p.inc.app Z (p.dom.map α u) = p.inc.app Z (p.dom.map β u) := by
      rw [hnat_α, hnat_β, hu_inc, hy_map]
    have hp_inc_mono : Mono (p.inc.app Z) := (NatTrans.mono_iff_mono_app p.inc).mp inferInstance Z
    have hdom_eq : p.dom.map α u = p.dom.map β u :=
      (mono_iff_injective (p.inc.app Z)).mp hp_inc_mono hinc_eq
    calc
      x ≫ α = (coyoneda.obj (op G)).map α (p.op.app B u) := rfl
      _ = p.op.app Z (p.dom.map α u) := (NatTrans.naturality_apply p.op α u).symm
      _ = p.op.app Z (p.dom.map β u) := by rw [hdom_eq]
      _ = (coyoneda.obj (op G)).map β (p.op.app B u) := NatTrans.naturality_apply p.op β u
      _ = x ≫ β := rfl
  obtain ⟨w, hw⟩ := h3 m x hx_eq
  obtain ⟨z, hz⟩ := IsExtremalProjective.hasLifting (A := G) e w
  let g : ImplicitTotalOp (coyoneda.obj (op G)) I := (implicitTotalOpEquivHom G I).symm z
  have hgB : g.app B y = x := by
    have hdesc : Sigma.desc y = y' := rfl
    have hg_eval : ((implicitTotalOpEquivHom G I).symm z).app B y = z ≫ Sigma.desc y := rfl
    change ((implicitTotalOpEquivHom G I).symm z).app B y = x
    rw [hg_eval, hdesc, ← hfac, ← Category.assoc, hz, hw]
  refine ⟨g, ?_⟩
  ext K v
  have hv_mem : p.inc.app K v ∈
      (principalSubfunctor (functorPower (coyoneda.obj (op G)) I) y).obj K := by
    rw [← hrange]
    exact ⟨v, rfl⟩
  obtain ⟨h, hh⟩ := hv_mem
  have hv_eq : p.dom.map h u = v := by
    have hp_inc_mono : Mono (p.inc.app K) := (NatTrans.mono_iff_mono_app p.inc).mp inferInstance K
    apply (mono_iff_injective (p.inc.app K)).mp hp_inc_mono
    have hnat_h : p.inc.app K (p.dom.map h u) =
        (functorPower (coyoneda.obj (op G)) I).map h (p.inc.app B u) := by
      simpa only [ConcreteCategory.comp_apply] using congr_hom (p.inc.naturality h) u
    rw [hnat_h, hu_inc, hh]
  calc
    (p.inc ≫ g).app K v = g.app K ((functorPower (coyoneda.obj (op G)) I).map h y) := by
      change g.app K (p.inc.app K v) = _
      rw [← hh]
    _ = (coyoneda.obj (op G)).map h (g.app B y) := NatTrans.naturality_apply g h y
    _ = x ≫ h := by rw [hgB]; rfl
    _ = (coyoneda.obj (op G)).map h (p.op.app B u) := rfl
    _ = p.op.app K (p.dom.map h u) := (NatTrans.naturality_apply p.op h u).symm
    _ = p.op.app K v := by rw [hv_eq]

/-- For a complete category `C` with an extremal projective generator `G`, the following are
equivalent:
1. `C` has the strong `ES` property (`SES`: every monomorphism in `C` is regular);
2. every principal implicit partial operation on `Hom(G, -)` extends to an implicit total
   operation;
3. for every monomorphism `m : A ⟶ B`, any morphism `x : G ⟶ B` equalized by all parallel pairs
   that equalize `m` factors through `m`. -/
theorem hasSESProperty_tfae [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    List.TFAE [HasSESProperty C,
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsPrincipal → p.ExtendsToTotal,
      ∀ ⦃A B : C⦄ (m : A ⟶ B) [Mono m] (x : G ⟶ B),
        (∀ ⦃Z : C⦄ (α β : B ⟶ Z), m ≫ α = m ≫ β → x ≫ α = x ≫ β) →
          ∃ w : G ⟶ A, w ≫ m = x] := by
  tfae_have 1 → 3 := fun _ ↦ hasSESProperty_imp_lifting G
  tfae_have 3 → 1 := lifting_imp_hasSESProperty G
  tfae_have 2 → 3 := fun h2 _ _ m _ ↦ principal_extendsToTotal_imp_lifting G h2 m
  tfae_have 3 → 2 := lifting_imp_principal_extendsToTotal G
  tfae_finish

/-- A complete category `C` with an extremal projective generator `G` satisfies the strong `ES`
property (`SES`) if and only if every principal implicit partial operation on `Hom(G, -)` extends
to an implicit total operation. -/
theorem hasSESProperty_iff_principal_extendsToTotal [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    HasSESProperty C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsPrincipal → p.ExtendsToTotal :=
  (hasSESProperty_tfae G).out 1 2

/-- Unified characterization of the `ES` and `SES` properties for a complete category `C` with an
extremal projective generator `G`:
1. `C` satisfies `ES` if and only if every representable implicit partial operation on `Hom(G, -)`
   extends to an implicit total operation;
2. `C` satisfies `SES` if and only if every principal implicit partial operation on `Hom(G, -)`
   extends to an implicit total operation;
3. if `C` is additionally well-copowered, `C` satisfies `ES` if and only if every continuous
   implicit partial operation on `Hom(G, -)` extends to an implicit total operation. -/
theorem main_characterization [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    (HasESProperty C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsRepresentable → p.ExtendsToTotal) ∧
    (HasSESProperty C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsPrincipal → p.ExtendsToTotal) ∧
    (WellCopowered.{v} C →
      (HasESProperty C ↔
        ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
          p.IsContinuous → p.ExtendsToTotal)) :=
  ⟨hasESProperty_iff_representable_extendsToTotal G,
    hasSESProperty_iff_principal_extendsToTotal G,
    fun _ ↦ hasESProperty_iff_continuous_extendsToTotal G⟩

/-- Variant of `main_characterization` stated directly in terms of `Balanced C` in place of
`HasESProperty C`. -/
theorem main_characterization_balanced [HasLimitsOfSize.{v, v} C] (G : C)
    [IsExtremalProjectiveGenerator G] :
    (Balanced C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsRepresentable → p.ExtendsToTotal) ∧
    (HasSESProperty C ↔
      ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
        p.IsPrincipal → p.ExtendsToTotal) ∧
    (WellCopowered.{v} C →
      (Balanced C ↔
        ∀ (I : Type v) (p : ImplicitPartialOp (coyoneda.obj (op G)) I),
          p.IsContinuous → p.ExtendsToTotal)) := by
  rw [← hasESProperty_iff_balanced C]
  exact main_characterization G

end StrongESOperations

end Papers.arxiv_2609_15626
