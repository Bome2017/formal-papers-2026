module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.SetTheory.Ordinal.Family
public import Papers.arxiv_2607_25460.Monadicity
public import Papers.arxiv_2607_25460.PointedSpecialMonadicity
public import Papers.arxiv_2607_25460.SmallObjectArgument

/-!
# Zero-Ordinal Boundary Counterexamples for Monadicity and the Small Object Argument

Under Definition 3.3 (, `ordinals.tex:191`), `λ = Ord.zero` vacuously
satisfies `Ord.IsLimitOrdinal Ord.zero` because `⇓ 0 = ∅` has no strict ancestors. While
Theorems 3.2/3.10, 4.9, and 5.8 hold unconditionally for `λ = Ord.zero`, the proof step asserting
that `X ↦ A ⨿ F X` preserves `⇓ λ`-colimits requires `Nonempty (Ord.Downset lam)`.

This module provides compiling counterexamples showing that without `Nonempty (Ord.Downset lam)`,
Corollaries 3.11, 4.10,
5.9, and Theorem 6.2
fail at `λ = Ord.zero.{0}`.
-/

@[expose] public section

universe w

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits Opposite

/-! ### `Ord.zero` satisfies `Ord.IsLimitOrdinal` and has empty downset -/

/-- `Ord.Downset Ord.zero` is empty since no ordinal is strictly less than `0 = sup ∅`. -/
theorem isEmpty_downset_zero : IsEmpty (Ord.Downset Ord.zero.{w}) :=
  ⟨fun ⟨α, hα⟩ ↦ Ord.not_lt_zero α hα⟩

/-- `Ord.zero` satisfies `Ord.IsLimitOrdinal` (Definition ) vacuously. -/
theorem isLimitOrdinal_zero : Ord.IsLimitOrdinal Ord.zero.{w} :=
  fun α hα ↦ False.elim (Ord.not_lt_zero α hα)

private theorem preservesColimitsOfShape_zero_of_isEmpty (F : Type 0 ⥤ Type 0)
    (h0 : IsEmpty (F.obj PEmpty.{1})) :
    PreservesColimitsOfShape (Ord.Downset Ord.zero.{0}) F where
  preservesColimit {K} :=
    { preserves := fun {c} hc ↦ by
        have _ : IsEmpty (Ord.Downset Ord.zero.{0}) := isEmpty_downset_zero.{0}
        have hInitC : IsInitial c.pt :=
          IsInitial.ofUniqueHom
            (fun Y ↦ hc.desc ⟨Y, ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩⟩)
            fun Y m ↦ hc.hom_ext fun j ↦ isEmptyElim j
        have hcEmpty : IsEmpty c.pt := ⟨fun x ↦
          let f : c.pt ⟶ PEmpty.{1} := hInitC.to PEmpty.{1}
          (f x).elim⟩
        have hFEmpty : IsEmpty (F.obj c.pt) := ⟨fun y ↦
          h0.false ((F.map (TypeCat.ofHom fun x : c.pt ↦ (hcEmpty.false x).elim)) y)⟩
        exact ⟨{
          desc := fun _ ↦ TypeCat.ofHom fun y ↦ (hFEmpty.false y).elim
          fac := fun _ j ↦ isEmptyElim j
          uniq := fun _ _ _ ↦ by ext y; exact (hFEmpty.false y).elim }⟩ }

private def structuredArrowInitialOfAdj {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : C) :
    IsInitial (StructuredArrow.mk (adj.unit.app X) : StructuredArrow X R) :=
  IsInitial.ofUniqueHom
    (fun s ↦ StructuredArrow.homMk ((adj.homEquiv X s.right).symm s.hom) (by
      dsimp
      rw [← adj.homEquiv_unit]
      exact (adj.homEquiv X s.right).apply_symm_apply s.hom))
    (fun s m ↦ by
      ext
      apply (adj.homEquiv X s.right).injective
      rw [adj.homEquiv_unit]
      exact (StructuredArrow.w m).trans ((adj.homEquiv X s.right).apply_symm_apply s.hom).symm)

private noncomputable def boolCoprodIsoSum (Y : Type 0) :
    (Bool ⨿ Y : Type 0) ≅ Bool ⊕ Y where
  hom := coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)
  inv := TypeCat.ofHom (Sum.elim (fun b ↦ (coprod.inl : Bool ⟶ Bool ⨿ Y) b)
    (fun y ↦ (coprod.inr : Y ⟶ Bool ⨿ Y) y))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Category.comp_id]; ext b; rfl
    · rw [coprod.inr_desc_assoc, Category.comp_id]; ext y; rfl
  inv_hom_id := by
    ext x
    cases x with
    | inl b =>
      change (coprod.inl ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)) b =
        Sum.inl b
      rw [coprod.inl_desc]
      rfl
    | inr y =>
      change (coprod.inr ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)) y =
        Sum.inr y
      rw [coprod.inr_desc]
      rfl

/-! ### Nonempty-subset functor and Cantor diagonal lemma -/

/-- The nonempty-subset endofunctor `X ↦ { S : Set X // S.Nonempty }` on `Type 0`. -/
def nonemptySubsetFunctor : Type 0 ⥤ Type 0 where
  obj X := { S : Set X // S.Nonempty }
  map f := TypeCat.ofHom fun S ↦ ⟨f '' S.1, S.2.image f⟩
  map_id _ := by ext S x; simp
  map_comp _ _ := by ext S x; simp [Set.image_image]

@[simp]
theorem nonemptySubsetFunctor_obj (X : Type 0) :
    nonemptySubsetFunctor.obj X = { S : Set X // S.Nonempty } :=
  rfl

theorem nonemptySubsetFunctor_map_apply {X Y : Type 0} (f : X ⟶ Y)
    (S : { S : Set X // S.Nonempty }) :
    (nonemptySubsetFunctor.map f S).1 = f '' S.1 :=
  rfl

private theorem isEmpty_nonemptySubset_pempty :
    IsEmpty (nonemptySubsetFunctor.obj PEmpty.{1}) :=
  ⟨fun S ↦ let ⟨x, _⟩ := S.2; x.elim⟩

/-- `nonemptySubsetFunctor` preserves colimits of shape `⇓ Ord.zero`. -/
theorem preservesColimitsOfShape_zero_nonemptySubset :
    PreservesColimitsOfShape (Ord.Downset Ord.zero.{0}) nonemptySubsetFunctor :=
  preservesColimitsOfShape_zero_of_isEmpty nonemptySubsetFunctor isEmpty_nonemptySubset_pempty

private theorem no_nontrivial_subset_embedding {J : Type 0} {c₀ c₁ : J} (hc : c₀ ≠ c₁)
    (f : { S : Set J // S.Nontrivial } → J)
    (g : J → J ⊕ { S : Set J // S.Nontrivial })
    (hgc₀ : ∃ x, g c₀ = Sum.inl x) (hgc₁ : ∃ x, g c₁ = Sum.inl x)
    (hgf : ∀ S : { S : Set J // S.Nontrivial }, g (f S) = Sum.inr S) : False := by
  let S₀ : { S : Set J // S.Nontrivial } :=
    ⟨{ j : J | (∃ S : { S : Set J // S.Nontrivial }, g j = Sum.inr S ∧ j ∉ S.1) ∨
        j = c₀ ∨ j = c₁ },
      ⟨c₀, Or.inr (Or.inl rfl), c₁, Or.inr (Or.inr rfl), hc⟩⟩
  let jStar : J := f S₀
  have hgj : g jStar = Sum.inr S₀ := hgf S₀
  have hne₀ : jStar ≠ c₀ := by
    intro heq
    rcases hgc₀ with ⟨x, hx⟩
    rw [heq, hx] at hgj
    cases hgj
  have hne₁ : jStar ≠ c₁ := by
    intro heq
    rcases hgc₁ with ⟨x, hx⟩
    rw [heq, hx] at hgj
    cases hgj
  have hnotmem : jStar ∉ S₀.1 := by
    intro hmem
    have hmem' := hmem
    rcases hmem with ⟨S, hS, hjS⟩ | heq₀ | heq₁
    · rw [hgj] at hS
      injection hS with hSe
      subst hSe
      exact hjS hmem'
    · exact hne₀ heq₀
    · exact hne₁ heq₁
  exact hnotmem (Or.inl ⟨S₀, hgj, hnotmem⟩)

/-! ### Counterexample to Corollary  at `λ = Ord.zero` -/

/-- Without `Nonempty (Ord.Downset lam)`, `Endofunctor.Algebra.forget nonemptySubsetFunctor` is not
a right adjoint (and hence not monadic), refuting the literal `λ = 0` case of Corollary
 (`ordinals.tex:346`). -/
theorem not_isRightAdjoint_forget_nonemptySubset :
    ¬ (Endofunctor.Algebra.forget nonemptySubsetFunctor).IsRightAdjoint := by
  intro hadj
  classical
  have adj := Adjunction.ofIsRightAdjoint (Endofunctor.Algebra.forget nonemptySubsetFunctor)
  let e := algebraShiftedEndofunctorEquivStructuredArrow Bool nonemptySubsetFunctor
  have hInitSA : IsInitial
      (StructuredArrow.mk (adj.unit.app Bool) :
        StructuredArrow Bool (Endofunctor.Algebra.forget nonemptySubsetFunctor)) :=
    structuredArrowInitialOfAdj adj Bool
  have hInitAlg : IsInitial
      (e.inverse.obj (StructuredArrow.mk (adj.unit.app Bool))) :=
    IsInitial.isInitialObj e.inverse _ hInitSA
  let I : Endofunctor.Algebra (shiftedEndofunctor Bool nonemptySubsetFunctor) :=
    e.inverse.obj (StructuredArrow.mk (adj.unit.app Bool))
  let istr : Bool ⨿ nonemptySubsetFunctor.obj I.a ⟶ I.a := I.str
  have _ : IsIso istr := Endofunctor.Algebra.Initial.str_isIso hInitAlg
  let iso := boolCoprodIsoSum (nonemptySubsetFunctor.obj I.a)
  let α : Bool ⊕ { S : Set I.a // S.Nonempty } → I.a :=
    fun x ↦ (iso.inv ≫ istr) x
  let β : I.a → Bool ⊕ { S : Set I.a // S.Nonempty } :=
    fun j ↦ (inv istr ≫ iso.hom) j
  have hβα : ∀ x, β (α x) = x := fun x ↦ by
    change ((iso.inv ≫ istr) ≫ (inv istr ≫ iso.hom)) x = x
    rw [Category.assoc, IsIso.hom_inv_id_assoc, iso.inv_hom_id]
    rfl
  let c₀ : I.a := α (Sum.inl false)
  let c₁ : I.a := α (Sum.inl true)
  have hc : c₀ ≠ c₁ := by
    intro heq
    have h1 := congrArg β heq
    rw [hβα, hβα] at h1
    cases h1
  let g : I.a → I.a ⊕ { S : Set I.a // S.Nontrivial } := fun j ↦
    match β j with
    | Sum.inl b => Sum.inl (α (Sum.inl b))
    | Sum.inr S =>
      if h : S.1.Nontrivial then Sum.inr ⟨S.1, h⟩ else Sum.inl j
  refine no_nontrivial_subset_embedding hc (fun S ↦ α (Sum.inr ⟨S.1, S.2.nonempty⟩)) g
    ⟨c₀, by dsimp [g, c₀]; rw [hβα]⟩ ⟨c₁, by dsimp [g, c₁]; rw [hβα]⟩ fun S ↦ ?_
  dsimp [g]
  rw [hβα]
  exact dite_eq_left S.2

/-- Without `Nonempty (Ord.Downset lam)`, `Endofunctor.Algebra.forget nonemptySubsetFunctor` admits
no `MonadicRightAdjoint` instance. -/
theorem not_monadicRightAdjoint_forget_nonemptySubset :
    IsEmpty (MonadicRightAdjoint (Endofunctor.Algebra.forget nonemptySubsetFunctor)) :=
  ⟨fun h ↦ not_isRightAdjoint_forget_nonemptySubset h.adj.isRightAdjoint⟩

/-! ### Counterexamples to Corollaries  and
 at `λ = Ord.zero` -/

/-- Singleton pointing `x ↦ {x}` on `nonemptySubsetFunctor`. -/
def nonemptySubsetPointing : 𝟭 (Type 0) ⟶ nonemptySubsetFunctor where
  app X := TypeCat.ofHom fun x ↦ (⟨{x}, ⟨x, rfl⟩⟩ : { S : Set X // S.Nonempty })
  naturality _ _ _ := by ext x; apply Subtype.ext; exact Set.image_singleton.symm

theorem nonemptySubsetPointing_app_apply (X : Type 0) (x : X) :
    (nonemptySubsetPointing.app X x).1 = {x} :=
  rfl

/-- Without `Nonempty (Ord.Downset lam)`, `PointedAlgebra.forget` for `(nonemptySubsetFunctor,
nonemptySubsetPointing)` is not a right adjoint, refuting the literal `λ = 0` case of Corollary
 (`ordinals.tex:520`). -/
theorem not_isRightAdjoint_forget_pointed_nonemptySubset :
    ¬ (PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing).IsRightAdjoint := by
  intro hadj
  classical
  have adj := Adjunction.ofIsRightAdjoint
    (PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing)
  let e := pointedAlgebraShiftedEquivStructuredArrow Bool
    nonemptySubsetFunctor nonemptySubsetPointing
  have hInitSA : IsInitial
      (StructuredArrow.mk (adj.unit.app Bool) :
        StructuredArrow Bool
          (PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing)) :=
    structuredArrowInitialOfAdj adj Bool
  have hInitAlg : IsInitial
      (e.inverse.obj (StructuredArrow.mk (adj.unit.app Bool))) :=
    IsInitial.isInitialObj e.inverse _ hInitSA
  let I : PointedAlgebra
      (shiftedEndofunctor Bool nonemptySubsetFunctor)
      (shiftedPointing Bool nonemptySubsetPointing) :=
    e.inverse.obj (StructuredArrow.mk (adj.unit.app Bool))
  let istr : Bool ⨿ nonemptySubsetFunctor.obj I.a ⟶ I.a := I.str
  let isoI := boolCoprodIsoSum (nonemptySubsetFunctor.obj I.a)
  let strI : Bool ⊕ { S : Set I.a // S.Nonempty } → I.a := fun x ↦ (isoI.inv ≫ istr) x
  have hstrI_inl : ∀ b : Bool, strI (Sum.inl b) = (coprod.inl ≫ istr) b := fun _ ↦ rfl
  have hstrI_inr : ∀ S : { S : Set I.a // S.Nonempty },
      strI (Sum.inr S) = (coprod.inr ≫ istr) S := fun _ ↦ rfl
  have hunitI : ∀ x : I.a, strI (Sum.inr ⟨{x}, ⟨x, rfl⟩⟩) = x := fun x ↦ by
    rw [hstrI_inr]
    exact ConcreteCategory.congr_hom I.unit x
  let isoBool := boolCoprodIsoSum (nonemptySubsetFunctor.obj Bool)
  let strBoolFun : Bool ⊕ { S : Set Bool // S.Nonempty } → Bool
    | Sum.inl b => b
    | Sum.inr U => if h : ∃ b : Bool, U.1 = {b} then Classical.choose h else true
  let boolAlg : PointedAlgebra
      (shiftedEndofunctor Bool nonemptySubsetFunctor)
      (shiftedPointing Bool nonemptySubsetPointing) :=
    { a := Bool
      str := isoBool.hom ≫ TypeCat.ofHom strBoolFun
      unit := by
        ext b
        change strBoolFun ((coprod.inr ≫ isoBool.hom) ⟨{b}, ⟨b, rfl⟩⟩) = b
        have h0 : (coprod.inr ≫ isoBool.hom) ⟨{b}, ⟨b, rfl⟩⟩ = Sum.inr ⟨{b}, ⟨b, rfl⟩⟩ := by
          change (coprod.inr ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)) _ = _
          rw [coprod.inr_desc]; rfl
        rw [h0]
        have hex : ∃ b' : Bool, ({b} : Set Bool) = {b'} := ⟨b, rfl⟩
        dsimp [strBoolFun]
        rw [dite_eq_left hex]
        exact (Set.singleton_eq_singleton_iff.mp (Classical.choose_spec hex)).symm }
  let q : I ⟶ boolAlg := hInitAlg.to boolAlg
  let c₀ : I.a := strI (Sum.inl false)
  let c₁ : I.a := strI (Sum.inl true)
  have hq_inl : ∀ b : Bool, q.f (strI (Sum.inl b)) = b := fun b ↦ by
    let bstr : Bool ⨿ nonemptySubsetFunctor.obj Bool ⟶ Bool := boolAlg.str
    have hqh : coprod.map (𝟙 Bool) (nonemptySubsetFunctor.map q.f) ≫ bstr =
        istr ≫ q.f := q.h
    have hcomm : coprod.inl ≫ istr ≫ q.f = coprod.inl ≫ bstr := by
      rw [← hqh, coprod.inl_map_assoc, Category.id_comp]
    have h3 : q.f ((coprod.inl ≫ istr) b) = (coprod.inl ≫ bstr) b :=
      ConcreteCategory.congr_hom hcomm b
    rw [hstrI_inl, h3]
    change (coprod.inl ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr) ≫
      TypeCat.ofHom strBoolFun) b = b
    rw [coprod.inl_desc_assoc]
    rfl
  have hc : c₀ ≠ c₁ := by
    intro heq
    have h1 := congrArg q.f heq
    rw [hq_inl false, hq_inl true] at h1
    cases h1
  let J' : Type 0 := I.a ⊕ { S : Set I.a // S.Nontrivial }
  let α : J' → I.a
    | Sum.inl x => x
    | Sum.inr S => strI (Sum.inr ⟨S.1, S.2.nonempty⟩)
  let str'Fun : Bool ⊕ { S : Set J' // S.Nonempty } → J'
    | Sum.inl b => Sum.inl (strI (Sum.inl b))
    | Sum.inr U =>
      if hU : ∃ x : J', U.1 = {x} then Classical.choose hU
      else if hImg : (α '' U.1).Nontrivial then Sum.inr ⟨α '' U.1, hImg⟩
      else Sum.inl (strI (Sum.inr ⟨α '' U.1, U.2.image α⟩))
  let isoJ' := boolCoprodIsoSum (nonemptySubsetFunctor.obj J')
  let I' : PointedAlgebra
      (shiftedEndofunctor Bool nonemptySubsetFunctor)
      (shiftedPointing Bool nonemptySubsetPointing) :=
    { a := J'
      str := isoJ'.hom ≫ TypeCat.ofHom str'Fun
      unit := by
        ext x
        change str'Fun ((coprod.inr ≫ isoJ'.hom) ⟨{x}, ⟨x, rfl⟩⟩) = x
        have h0 : (coprod.inr ≫ isoJ'.hom) ⟨{x}, ⟨x, rfl⟩⟩ = Sum.inr ⟨{x}, ⟨x, rfl⟩⟩ := by
          change (coprod.inr ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)) _ = _
          rw [coprod.inr_desc]; rfl
        rw [h0]
        have hex : ∃ y : J', ({x} : Set J') = {y} := ⟨x, rfl⟩
        dsimp [str'Fun]
        rw [dite_eq_left hex]
        exact (Set.singleton_eq_singleton_iff.mp (Classical.choose_spec hex)).symm }
  let i'str : Bool ⨿ nonemptySubsetFunctor.obj J' ⟶ J' := I'.str
  let φ : I' ⟶ I :=
    { f := TypeCat.ofHom α
      h := by
        change coprod.map (𝟙 Bool) (nonemptySubsetFunctor.map (TypeCat.ofHom α)) ≫ istr =
          i'str ≫ TypeCat.ofHom α
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, Category.id_comp]
          ext b
          change (coprod.inl ≫ istr) b = α (str'Fun ((coprod.inl ≫ isoJ'.hom) b))
          have h0 : (coprod.inl ≫ isoJ'.hom) b = Sum.inl b := by
            change (coprod.inl ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)) b = _
            rw [coprod.inl_desc]; rfl
          rw [h0]
          exact (hstrI_inl b).symm
        · rw [coprod.inr_map_assoc]
          ext U
          let U' : { S : Set J' // S.Nonempty } := U
          change (coprod.inr ≫ istr) ⟨α '' U'.1, U'.2.image α⟩ =
            α (str'Fun ((coprod.inr ≫ isoJ'.hom) U'))
          have h0 : (coprod.inr ≫ isoJ'.hom) U' = Sum.inr U' := by
            change (coprod.inr ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr)) U' = _
            rw [coprod.inr_desc]; rfl
          rw [h0, ← hstrI_inr]
          dsimp [str'Fun]
          by_cases hU : ∃ x : J', U'.1 = {x}
          · rw [dite_eq_left hU]
            have hx : U'.1 = {Classical.choose hU} := Classical.choose_spec hU
            have hsub : (⟨α '' U'.1, U'.2.image α⟩ : { S : Set I.a // S.Nonempty }) =
                ⟨{α (Classical.choose hU)}, ⟨α (Classical.choose hU), rfl⟩⟩ := by
              apply Subtype.ext
              exact (congrArg (α '' ·) hx).trans Set.image_singleton
            rw [hsub, hunitI]
          · rw [dite_eq_right hU]
            by_cases hImg : (α '' U'.1).Nontrivial
            · rw [dite_eq_left hImg]
            · rw [dite_eq_right hImg] }
  let ψ : I ⟶ I' := hInitAlg.to I'
  have hψφ : ∀ j : I.a, α (ψ.f j) = j := fun j ↦ by
    have hcomp : ψ ≫ φ = 𝟙 I := hInitAlg.hom_ext _ _
    exact ConcreteCategory.congr_hom (congrArg PointedAlgebra.Hom.f hcomp) j
  have hψ_inj : Function.Injective ψ.f := fun x y hxy ↦ by
    have := congrArg α hxy
    rwa [hψφ, hψφ] at this
  have hψh : coprod.map (𝟙 Bool) (nonemptySubsetFunctor.map ψ.f) ≫ i'str =
      istr ≫ ψ.f := ψ.h
  have hψ_inl : ∀ b : Bool, ψ.f (strI (Sum.inl b)) = Sum.inl (strI (Sum.inl b)) := fun b ↦ by
    have hcomm : coprod.inl ≫ istr ≫ ψ.f = coprod.inl ≫ i'str := by
      rw [← hψh, coprod.inl_map_assoc, Category.id_comp]
    have h1 := ConcreteCategory.congr_hom hcomm b
    rw [hstrI_inl]
    change (coprod.inl ≫ istr ≫ ψ.f) b = _
    rw [h1]
    change (coprod.inl ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr) ≫
      TypeCat.ofHom str'Fun) b = _
    rw [coprod.inl_desc_assoc]
    rfl
  have hψ_inr : ∀ S : { S : Set I.a // S.Nontrivial },
      ψ.f (strI (Sum.inr ⟨S.1, S.2.nonempty⟩)) = Sum.inr S := fun S ↦ by
    have hcomm : coprod.inr ≫ istr ≫ ψ.f =
        nonemptySubsetFunctor.map ψ.f ≫ coprod.inr ≫ i'str := by
      rw [← hψh, coprod.inr_map_assoc]
    have h1 := ConcreteCategory.congr_hom hcomm
      (⟨S.1, S.2.nonempty⟩ : { T : Set I.a // T.Nonempty })
    rw [hstrI_inr]
    change (coprod.inr ≫ istr ≫ ψ.f) ⟨S.1, S.2.nonempty⟩ = Sum.inr S
    rw [h1]
    let U : { T : Set J' // T.Nonempty } := ⟨ψ.f '' S.1, S.2.nonempty.image ψ.f⟩
    change (coprod.inr ≫ coprod.desc (TypeCat.ofHom Sum.inl) (TypeCat.ofHom Sum.inr) ≫
      TypeCat.ofHom str'Fun) U = Sum.inr S
    rw [coprod.inr_desc_assoc]
    change str'Fun (Sum.inr U) = Sum.inr S
    have hUnontriv : U.1.Nontrivial := S.2.image hψ_inj
    have hnotSing : ¬ ∃ x : J', U.1 = {x} := by
      rintro ⟨x, hx⟩
      rcases hUnontriv with ⟨a, ha, b, hb, hab⟩
      rw [hx] at ha hb
      exact hab (ha.trans hb.symm)
    have himg : α '' U.1 = S.1 := by
      ext y
      simp only [U, Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rwa [hψφ]
      · intro hy
        exact ⟨y, hy, hψφ y⟩
    have hImgNontriv : (α '' U.1).Nontrivial := himg.symm ▸ S.2
    dsimp [str'Fun]
    rw [dite_eq_right hnotSing, dite_eq_left hImgNontriv]
    congr 1
    exact Subtype.ext himg
  exact no_nontrivial_subset_embedding hc (fun S ↦ strI (Sum.inr ⟨S.1, S.2.nonempty⟩)) ψ.f
    ⟨c₀, hψ_inl false⟩ ⟨c₁, hψ_inl true⟩ hψ_inr

/-- Without `Nonempty (Ord.Downset lam)`, `PointedAlgebra.forget` for `(nonemptySubsetFunctor,
nonemptySubsetPointing)` admits no `MonadicRightAdjoint` instance. -/
theorem not_monadicRightAdjoint_forget_pointed_nonemptySubset :
    IsEmpty (MonadicRightAdjoint
      (PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing)) :=
  ⟨fun h ↦ not_isRightAdjoint_forget_pointed_nonemptySubset h.adj.isRightAdjoint⟩

/-- Constant empty endofunctor `X ↦ PEmpty` on `Type 0`. -/
def emptyConstFunctor : Type 0 ⥤ Type 0 where
  obj _ := PEmpty.{1}
  map _ := TypeCat.ofHom PEmpty.elim
  map_id _ := by ext x; exact x.elim
  map_comp _ _ := by ext x; exact x.elim

/-- `emptyConstFunctor` preserves colimits of shape `⇓ Ord.zero`. -/
theorem preservesColimitsOfShape_zero_emptyConst :
    PreservesColimitsOfShape (Ord.Downset Ord.zero.{0}) emptyConstFunctor :=
  preservesColimitsOfShape_zero_of_isEmpty emptyConstFunctor ⟨PEmpty.elim⟩

/-- Unique natural transformation
`emptyConstFunctor ⟶ nonemptySubsetFunctor ⋙ nonemptySubsetFunctor`. -/
def emptySigma : emptyConstFunctor ⟶ nonemptySubsetFunctor ⋙ nonemptySubsetFunctor where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := by ext x; exact x.elim

/-- Unique natural transformation `emptyConstFunctor ⟶ nonemptySubsetFunctor`. -/
def emptyTau : emptyConstFunctor ⟶ nonemptySubsetFunctor where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := by ext x; exact x.elim

/-- Equivalence between `SpecialAlgebra` with `G = emptyConstFunctor` and `PointedAlgebra`. -/
def specialAlgebraEmptyEquivPointedAlgebra :
    SpecialAlgebra nonemptySubsetFunctor emptyConstFunctor
      nonemptySubsetPointing emptySigma emptyTau ≌
      PointedAlgebra nonemptySubsetFunctor nonemptySubsetPointing where
  functor :=
    { obj := fun X ↦ { a := X.a, str := X.str, unit := X.unit }
      map := fun f ↦ { f := f.f, h := f.h } }
  inverse :=
    { obj := fun X ↦
        { a := X.a
          str := X.str
          unit := X.unit
          special := by ext x; exact x.elim }
      map := fun f ↦ { f := f.f, h := f.h } }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)

/-- Without `Nonempty (Ord.Downset lam)`, `SpecialAlgebra.forget` for `(nonemptySubsetFunctor,
emptyConstFunctor, ...)` is not a right adjoint, refuting the literal `λ = 0` case of Corollary
 (`ordinals.tex:667`). -/
theorem not_isRightAdjoint_forget_special_nonemptySubset :
    ¬ (SpecialAlgebra.forget nonemptySubsetFunctor emptyConstFunctor
        nonemptySubsetPointing emptySigma emptyTau).IsRightAdjoint := by
  intro hadj
  apply not_isRightAdjoint_forget_pointed_nonemptySubset
  let e := specialAlgebraEmptyEquivPointedAlgebra
  have hNat : SpecialAlgebra.forget nonemptySubsetFunctor emptyConstFunctor
      nonemptySubsetPointing emptySigma emptyTau ≅
      e.functor ⋙ PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have _ : (e.functor ⋙
      PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso hNat
  have _ : (e.inverse ⋙ e.functor ⋙
      PointedAlgebra.forget nonemptySubsetFunctor nonemptySubsetPointing).IsRightAdjoint :=
    inferInstance
  exact Functor.isRightAdjoint_of_iso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _)

/-- Without `Nonempty (Ord.Downset lam)`, `SpecialAlgebra.forget` for `(nonemptySubsetFunctor,
emptyConstFunctor, ...)` admits no `MonadicRightAdjoint` instance. -/
theorem not_monadicRightAdjoint_forget_special_nonemptySubset :
    IsEmpty (MonadicRightAdjoint
      (SpecialAlgebra.forget nonemptySubsetFunctor emptyConstFunctor
        nonemptySubsetPointing emptySigma emptyTau)) :=
  ⟨fun h ↦ not_isRightAdjoint_forget_special_nonemptySubset h.adj.isRightAdjoint⟩

/-! ### Counterexample to Theorem  at `λ = Ord.zero` -/

/-- `Type 0` with an adjoined terminal object `top` (no outgoing maps to `of X`). Its opposite
`ZeroCounterCatᵒᵖ` is locally small and `Type 0`-cocomplete, with strict initial object `op top`,
making every `op (of X)` `Ord.zero`-small. -/
inductive ZeroCounterCat : Type 1
  | top : ZeroCounterCat
  | of : Type 0 → ZeroCounterCat

/-- Morphism type in `ZeroCounterCat`. -/
def zeroCounterHom : ZeroCounterCat → ZeroCounterCat → Type 0
  | .top, .top => PUnit.{1}
  | .of _, .top => PUnit.{1}
  | .top, .of _ => PEmpty.{1}
  | .of X, .of Y => X → Y

/-- Identity morphism in `ZeroCounterCat`. -/
def zeroCounterId : ∀ X : ZeroCounterCat, zeroCounterHom X X
  | .top => PUnit.unit
  | .of _ => id

/-- Composition in `ZeroCounterCat`. -/
def zeroCounterComp :
    ∀ {X Y Z : ZeroCounterCat}, zeroCounterHom X Y → zeroCounterHom Y Z → zeroCounterHom X Z
  | .top, .top, .top, _, _ => PUnit.unit
  | .of _, .top, .top, _, _ => PUnit.unit
  | .of _, .of _, .top, _, _ => PUnit.unit
  | .top, .of _, .top, f, _ => PEmpty.elim f
  | .top, .top, .of _, _, g => PEmpty.elim g
  | .top, .of _, .of _, f, _ => PEmpty.elim f
  | .of _, .top, .of _, _, g => PEmpty.elim g
  | .of _, .of _, .of _, f, g => g ∘ f

instance : Category.{0} ZeroCounterCat where
  Hom := zeroCounterHom
  id := zeroCounterId
  comp := zeroCounterComp
  id_comp {X Y} f := by
    cases X <;> cases Y
    · cases f; rfl
    · exact PEmpty.elim f
    · cases f; rfl
    · rfl
  comp_id {X Y} f := by
    cases X <;> cases Y
    · cases f; rfl
    · exact PEmpty.elim f
    · cases f; rfl
    · rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

private def zcCarrier : ZeroCounterCat → Type 0
  | .top => PUnit.{1}
  | .of X => X

private def zcMapFun : ∀ {A B : ZeroCounterCat}, (A ⟶ B) → zcCarrier A → zcCarrier B
  | .top, .top, _ => id
  | .of _, .top, _ => fun _ ↦ PUnit.unit
  | .top, .of _, f => PEmpty.elim f
  | .of _, .of _, f => f

private theorem zcMapFun_id : ∀ (A : ZeroCounterCat) (x : zcCarrier A), zcMapFun (𝟙 A) x = x
  | .top, _ => rfl
  | .of _, _ => rfl

private theorem zcMapFun_comp :
    ∀ {A B C : ZeroCounterCat} (f : A ⟶ B) (g : B ⟶ C) (x : zcCarrier A),
      zcMapFun (f ≫ g) x = zcMapFun g (zcMapFun f x)
  | .top, .top, .top, _, _, _ => rfl
  | .of _, .top, .top, _, _, _ => rfl
  | .of _, .of _, .top, _, _, _ => rfl
  | .top, .of _, .top, f, _, _ => PEmpty.elim f
  | .top, .top, .of _, _, g, _ => PEmpty.elim g
  | .top, .of _, .of _, f, _, _ => PEmpty.elim f
  | .of _, .top, .of _, _, g, _ => PEmpty.elim g
  | .of _, .of _, .of _, _, _, _ => rfl

private theorem zcHom_ext {A B : ZeroCounterCat} {f g : A ⟶ B}
    (h : ∀ x : zcCarrier A, zcMapFun f x = zcMapFun g x) : f = g := by
  cases A <;> cases B
  · rfl
  · exact PEmpty.elim f
  · rfl
  · exact funext h

private def zcMkHomFromOf (X : Type 0) :
    ∀ (B : ZeroCounterCat), (X → zcCarrier B) → (ZeroCounterCat.of X ⟶ B)
  | .top, _ => PUnit.unit
  | .of _, f => f

private theorem zcMapFun_mkHomFromOf (X : Type 0) :
    ∀ (B : ZeroCounterCat) (f : X → zcCarrier B) (x : X),
      zcMapFun (zcMkHomFromOf X B f) x = f x
  | .top, _, _ => rfl
  | .of _, _, _ => rfl

@[ext]
private structure ZcConeSection {J : Type 0} [Category.{0} J] (K : J ⥤ ZeroCounterCat) :
    Type 0 where
  val : ∀ j : J, zcCarrier (K.obj j)
  compat : ∀ {j₁ j₂ : J} (f : j₁ ⟶ j₂), zcMapFun (K.map f) (val j₁) = val j₂

private noncomputable def zeroCounterLimitCone {J : Type 0} [Category.{0} J]
    (K : J ⥤ ZeroCounterCat) : LimitCone K := by
  by_cases hOf : ∃ j : J, ∃ Y : Type 0, K.obj j = .of Y
  · have hs : ∀ s : Cone K, ∃ Z : Type 0, s.pt = .of Z := fun s ↦ by
      let j₀ := Classical.choose hOf
      rcases Classical.choose_spec hOf with ⟨Y₀, hj₀⟩
      cases hpt : s.pt with
      | top =>
        have f : ZeroCounterCat.top ⟶ ZeroCounterCat.of Y₀ := hpt ▸ hj₀ ▸ s.π.app j₀
        exact PEmpty.elim f
      | of Z => exact ⟨Z, rfl⟩
    let liftHom : ∀ s : Cone K,
        ZeroCounterCat.of (Classical.choose (hs s)) ⟶ ZeroCounterCat.of (ZcConeSection K) :=
      fun s z ↦
        let Z := Classical.choose (hs s)
        have hZ : s.pt = .of Z := Classical.choose_spec (hs s)
        let z' : zcCarrier (.of Z) := z
        ⟨fun j ↦ zcMapFun (eqToHom hZ.symm ≫ s.π.app j) z',
          fun {j₁ j₂} f ↦ by rw [← zcMapFun_comp, Category.assoc, s.w f]⟩
    let liftFun : ∀ s : Cone K, s.pt ⟶ .of (ZcConeSection K) := fun s ↦
      eqToHom (Classical.choose_spec (hs s)) ≫ liftHom s
    have hlift_val : ∀ (s : Cone K) (z : zcCarrier s.pt) (j : J),
        (zcMapFun (liftFun s) z : ZcConeSection K).val j = zcMapFun (s.π.app j) z := by
      intro s z j
      have hZ : s.pt = .of (Classical.choose (hs s)) := Classical.choose_spec (hs s)
      have h1 : (zcMapFun (liftFun s) z : ZcConeSection K).val j =
          zcMapFun (eqToHom hZ.symm ≫ s.π.app j) (zcMapFun (eqToHom hZ) z) :=
        congrArg (fun t : ZcConeSection K ↦ t.val j) (zcMapFun_comp (eqToHom hZ) (liftHom s) z)
      rw [h1, ← zcMapFun_comp, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    refine ⟨⟨.of (ZcConeSection K),
      { app := fun j ↦ zcMkHomFromOf (ZcConeSection K) (K.obj j) (fun x ↦ x.val j)
        naturality := fun {j₁ j₂} f ↦ zcHom_ext fun x ↦ by
          let s : ZcConeSection K := x
          have hL : zcMapFun (((Functor.const J).obj (.of (ZcConeSection K))).map f ≫
              zcMkHomFromOf (ZcConeSection K) (K.obj j₂) (fun t ↦ t.val j₂)) x = s.val j₂ := by
            change zcMapFun (𝟙 (ZeroCounterCat.of (ZcConeSection K)) ≫
              zcMkHomFromOf (ZcConeSection K) (K.obj j₂) (fun t ↦ t.val j₂)) s = s.val j₂
            rw [Category.id_comp]
            exact zcMapFun_mkHomFromOf _ _ _ s
          have hR : zcMapFun (zcMkHomFromOf (ZcConeSection K) (K.obj j₁) (fun t ↦ t.val j₁) ≫
              K.map f) x = zcMapFun (K.map f) (s.val j₁) := by
            change zcMapFun (zcMkHomFromOf (ZcConeSection K) (K.obj j₁) (fun t ↦ t.val j₁) ≫
              K.map f) s = _
            rw [zcMapFun_comp]
            exact congrArg (zcMapFun (K.map f)) (zcMapFun_mkHomFromOf _ _ _ s)
          exact hL.trans ((s.compat f).symm.trans hR.symm) }⟩,
      IsLimit.mk
        liftFun
        (fun s j ↦ zcHom_ext fun z ↦ by
          rw [zcMapFun_comp]
          exact (zcMapFun_mkHomFromOf _ _ _ (zcMapFun (liftFun s) z)).trans (hlift_val s z j))
        (fun s m hm ↦ zcHom_ext fun z ↦
          ZcConeSection.ext (funext fun j ↦ by
            have hmj := congrArg (fun f : s.pt ⟶ K.obj j ↦ zcMapFun f z) (hm j)
            rw [zcMapFun_comp] at hmj
            exact (zcMapFun_mkHomFromOf _ _ _ (zcMapFun m z)).symm.trans
              (hmj.trans (hlift_val s z j).symm)))⟩
  · push Not at hOf
    have hTop : ∀ j : J, K.obj j = .top := fun j ↦ by
      cases hj : K.obj j with
      | top => rfl
      | of Y => exact False.elim (hOf j Y hj)
    have hSubTop : ∀ {A B : ZeroCounterCat}, B = .top → ∀ g₁ g₂ : A ⟶ B, g₁ = g₂ := by
      intro A B hB g₁ g₂
      subst hB
      cases A <;> rfl
    refine ⟨⟨.top,
      { app := fun j ↦ eqToHom (hTop j).symm
        naturality := fun {j₁ j₂} _ ↦ hSubTop (hTop j₂) _ _ }⟩,
      IsLimit.mk
        (fun s ↦ match s.pt with | .top => PUnit.unit | .of _ => PUnit.unit)
        (fun _ j ↦ hSubTop (hTop j) _ _)
        (fun _ _ _ ↦ hSubTop rfl _ _)⟩

private noncomputable instance : HasLimitsOfSize.{0, 0} ZeroCounterCat where
  has_limits_of_shape _ _ := ⟨fun K ↦ ⟨⟨zeroCounterLimitCone K⟩⟩⟩

private noncomputable instance : HasColimitsOfSize.{0, 0} ZeroCounterCatᵒᵖ where
  has_colimits_of_shape _ _ := ⟨fun K ↦ ⟨⟨{
    pt := op (zeroCounterLimitCone K.leftOp).cone.pt
    ι :=
      { app := fun j ↦ ((zeroCounterLimitCone K.leftOp).cone.π.app (op j)).op
        naturality := fun {j₁ j₂} f ↦ Quiver.Hom.unop_inj (by
          have hnat := ((zeroCounterLimitCone K.leftOp).cone.π.naturality f.op).symm
          simpa using hnat) } },
    { desc := fun s ↦ ((zeroCounterLimitCone K.leftOp).isLimit.lift
        { pt := s.pt.unop
          π :=
            { app := fun j ↦ (s.ι.app j.unop).unop
              naturality := fun {j₁ j₂} f ↦ Quiver.Hom.op_inj (by simp) } }).op
      fac := fun s j ↦ Quiver.Hom.unop_inj
        ((zeroCounterLimitCone K.leftOp).isLimit.fac _ (op j))
      uniq := fun s m hm ↦ Quiver.Hom.unop_inj (by
        have hu := (zeroCounterLimitCone K.leftOp).isLimit.uniq
          { pt := s.pt.unop
            π :=
              { app := fun j ↦ (s.ι.app j.unop).unop
                naturality := fun {j₁ j₂} f ↦ Quiver.Hom.op_inj (by simp) } }
          m.unop (fun j ↦ Quiver.Hom.op_inj (hm j.unop))
        exact hu) }⟩⟩⟩

private def unopOpHom {A B : ZeroCounterCat} (f : op A ⟶ op B) : B ⟶ A :=
  eqToHom (unop_op B).symm ≫ f.unop ≫ eqToHom (unop_op A)

private theorem isLambdaSmall_zero_of_of (X : Type 0) :
    IsLambdaSmall Ord.zero.{0} (op (ZeroCounterCat.of X)) := by
  rw [isLambdaSmall_def]
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  have _ : IsEmpty (Ord.Downset Ord.zero.{0}) := isEmpty_downset_zero.{0}
  have hInitC : IsInitial c.pt :=
    IsInitial.ofUniqueHom
      (fun Y ↦ hc.desc ⟨Y, ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩⟩)
      fun Y m ↦ hc.hom_ext fun j ↦ isEmptyElim j
  have hcEmpty : IsEmpty ((op (ZeroCounterCat.of X)) ⟶ c.pt) := ⟨fun g ↦
    PEmpty.elim (unopOpHom (g ≫ hInitC.to (op ZeroCounterCat.top)))⟩
  exact ⟨{
    desc := fun _ ↦ TypeCat.ofHom fun g ↦ (hcEmpty.false g).elim
    fac := fun _ j ↦ isEmptyElim j
    uniq := fun _ _ _ ↦ by ext g; exact (hcEmpty.false g).elim }⟩

/-- First projection `Bool × Bool → Bool` viewed as a morphism in `ZeroCounterCat`. -/
def zcProj : ZeroCounterCat.of (Bool × Bool) ⟶ ZeroCounterCat.of Bool :=
  Prod.fst

/-- Small generating double functor in `ZeroCounterCatᵒᵖ` picking out `zcProj.op`, whose source
and target objects are both `Ord.zero.{0}`-small. -/
def zcDoubleFunctor : StrictDoubleFunctor TwoObjGen (SquareDouble ZeroCounterCatᵒᵖ) where
  obj
    | .src => ⟨op (ZeroCounterCat.of Bool)⟩
    | .dst => ⟨op (ZeroCounterCat.of (Bool × Bool))⟩
  map {a b} f := by cases f.down; exact 𝟙 _
  map_id _ := rfl
  map_comp {a b c} f g := by cases f.down; cases g.down; exact (Category.id_comp _).symm
  mapPro
    | .id .src => 𝟙 (op (ZeroCounterCat.of Bool))
    | .id .dst => 𝟙 (op (ZeroCounterCat.of (Bool × Bool)))
    | .edge => zcProj.op
  mapPro_hId a := by cases a <;> rfl
  mapPro_hComp {a b c} m n := by
    cases m <;> cases n
    · cases a <;> exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
  mapSq {a b a' b' m u v m'} _ := by
    cases u.down
    cases v.down
    cases m <;> cases m' <;>
      exact SquareDouble.mkSq (by
        change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  mapSq_vIdSq _ := Subsingleton.helim rfl _ _
  mapSq_vCompSq {a b a' b' a'' b'' _ _ _ u v u' v'} _ _ := by
    cases u.down; cases v.down; cases u'.down; cases v'.down
    exact Subsingleton.helim (by simp) _ _
  mapSq_hIdSq {a a'} u := by
    cases u.down; cases a <;> exact Subsingleton.helim rfl _ _
  mapSq_hCompSq {a b c a' b' c' m n m' n' u v w} _ _ := by
    cases u.down; cases v.down; cases w.down
    cases m <;> cases n <;> cases m' <;> cases n'
    · cases a <;> exact Subsingleton.helim rfl _ _
    · exact Subsingleton.helim rfl _ _
    · exact Subsingleton.helim rfl _ _

/-- Every generating object `(zcDoubleFunctor.obj j).as` is `Ord.zero.{0}`-small. -/
theorem isLambdaSmall_zero_zcDoubleFunctor (j : TwoObjGen) :
    IsLambdaSmall Ord.zero.{0} (zcDoubleFunctor.obj j).as := by
  cases j
  · exact isLambdaSmall_zero_of_of Bool
  · exact isLambdaSmall_zero_of_of (Bool × Bool)

private def zcOfHom {X Y : Type 0} (f : X → Y) :
    op (ZeroCounterCat.of Y) ⟶ op (ZeroCounterCat.of X) :=
  Quiver.Hom.op (f : ZeroCounterCat.of X ⟶ ZeroCounterCat.of Y)

private theorem zcOfHom_comp {X Y Z : Type 0} (f : Y → Z) (g : X → Y) :
    zcOfHom f ≫ zcOfHom g = zcOfHom (f ∘ g) :=
  rfl

private theorem unopOpHom_zcOfHom {X Y : Type 0} (f : X → Y) :
    (unopOpHom (zcOfHom f) : X → Y) = f :=
  rfl

private theorem zcOfHom_unopOpHom {X Y : Type 0}
    (g : op (ZeroCounterCat.of Y) ⟶ op (ZeroCounterCat.of X)) :
    zcOfHom (unopOpHom g : X → Y) = g :=
  Quiver.Hom.unop_inj rfl

private theorem eq_of_comp_eqToHom {A B : ZeroCounterCatᵒᵖ} {X : Type 0}
    (hB : B = op (ZeroCounterCat.of X)) {g₁ g₂ : A ⟶ B}
    (heq : g₁ ≫ eqToHom hB = g₂ ≫ eqToHom hB) : g₁ = g₂ := by
  have := congrArg (· ≫ eqToHom hB.symm) heq
  simpa [Category.assoc] using this

private def zcEmptyToOf (X : Type 0) :
    op (ZeroCounterCat.of X) ⟶ op (ZeroCounterCat.of PEmpty.{1}) :=
  zcOfHom (PEmpty.elim : PEmpty.{1} → X)

private noncomputable def zcLiftAlgOfOp (X : Type 0) (L : (X → Bool) → (X → Bool)) :
    RightLiftingAlg zcDoubleFunctor where
  arrow := Arrow.mk (zcEmptyToOf X)
  lift {j k} m u _ _ :=
    match m with
    | .id _ => u
    | .edge =>
      let w : X → Bool := unopOpHom u
      zcOfHom (fun x : X ↦ (w x, L w x))
  fac_left {j k} (m : TwoObjPro j k) u _ _ := by
    cases m with
    | id => cases j <;> exact Category.id_comp u
    | edge => exact Quiver.Hom.unop_inj rfl
  fac_right {j k} (m : TwoObjPro j k) _ _ sq := by
    cases m with
    | id => cases j <;> exact sq
    | edge => exact Quiver.Hom.unop_inj (funext fun e ↦ e.elim)
  hId_law j _ _ _ := by cases j <;> rfl
  naturality {j k j' k' m m' u₀ v₀} _ _ _ _ := by
    cases m <;> cases m'
    · cases u₀.down; cases v₀.down; rfl
    · cases u₀.down; cases v₀.down
    · cases u₀.down; cases v₀.down
    · cases u₀.down; cases v₀.down
      exact Quiver.Hom.unop_inj rfl
  hComp_law {i j k} m₁ m₂ _ _ _ := by
    cases m₁ <;> cases m₂
    · cases i <;> rfl
    · exact Quiver.Hom.unop_inj rfl
    · exact Quiver.Hom.unop_inj rfl

private theorem no_injective_doubleBool (I : Type 0)
    (f : ((I → Bool) → Bool) → I) (hf : Function.Injective f) : False := by
  classical
  let Φ : (I → Bool) → ((I → Bool) → Bool) := fun u v ↦ decide (u = v)
  have hΦ : Function.Injective Φ := fun u₁ u₂ h ↦ by
    have h1 := congrFun h u₁
    simp only [Φ, decide_true] at h1
    exact (of_decide_eq_true h1.symm).symm
  let g : (I → Bool) → I := f ∘ Φ
  have hg : Function.Injective g := hf.comp hΦ
  let u₀ : I → Bool := fun i ↦
    if h : ∃ u : I → Bool, g u = i then !(Classical.choose h i) else false
  have hcontra : u₀ (g u₀) = !u₀ (g u₀) := by
    have hex : ∃ u : I → Bool, g u = g u₀ := ⟨u₀, rfl⟩
    change (if h : ∃ u : I → Bool, g u = g u₀ then !(Classical.choose h (g u₀)) else false) =
      !u₀ (g u₀)
    rw [dite_eq_left hex, hg (Classical.choose_spec hex)]
  cases h : u₀ (g u₀) <;> simp [h] at hcontra

/-- Without `Nonempty (Ord.Downset lam)`, Theorem
(`ordinals.tex:691`) fails at `λ = Ord.zero.{0}`: `ZeroCounterCatᵒᵖ` is locally small and
`Type 0`-cocomplete, every object `(zcDoubleFunctor.obj j).as` is `Ord.zero.{0}`-small, yet
no `AlgebraicWeakFactorizationSystem` is cofibrantly generated by `zcDoubleFunctor`. -/
theorem not_exists_cofibrantlyGeneratedAWFS_zero :
    ¬ ∃ awfs : AlgebraicWeakFactorizationSystem ZeroCounterCatᵒᵖ,
      Nonempty (IsCofibrantlyGeneratedAWFS zcDoubleFunctor awfs) := by
  rintro ⟨awfs, ⟨hcof⟩⟩
  have _ : (Monad.forget awfs.monadR).IsRightAdjoint := inferInstance
  have _ : (RightLiftingAlg.forget zcDoubleFunctor).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso hcof.commInv
  have adj := Adjunction.ofIsRightAdjoint (RightLiftingAlg.forget zcDoubleFunctor)
  let psiArr : Arrow ZeroCounterCatᵒᵖ := Arrow.mk (zcEmptyToOf PUnit.{1})
  have hPsiLeft : psiArr.left = op (ZeroCounterCat.of PUnit.{1}) := rfl
  have hPsiRight : psiArr.right = op (ZeroCounterCat.of PEmpty.{1}) := rfl
  have hInitSA : IsInitial
      (StructuredArrow.mk (adj.unit.app psiArr) :
        StructuredArrow psiArr (RightLiftingAlg.forget zcDoubleFunctor)) :=
    structuredArrowInitialOfAdj adj psiArr
  let I_sa : StructuredArrow psiArr (RightLiftingAlg.forget zcDoubleFunctor) :=
    StructuredArrow.mk (adj.unit.app psiArr)
  have hLeftObj : ∃ I : Type 0, I_sa.right.arrow.left = op (ZeroCounterCat.of I) := by
    obtain ⟨X, hX⟩ : ∃ X : ZeroCounterCat, I_sa.right.arrow.left = op X :=
      ⟨I_sa.right.arrow.left.unop, (op_unop _).symm⟩
    cases X with
    | top =>
      exact PEmpty.elim (unopOpHom (eqToHom hPsiLeft.symm ≫ I_sa.hom.left ≫ eqToHom hX))
    | of I => exact ⟨I, hX⟩
  obtain ⟨I, hI⟩ := hLeftObj
  have hRightObj : ∃ E : Type 0, I_sa.right.arrow.right = op (ZeroCounterCat.of E) := by
    obtain ⟨X, hX⟩ : ∃ X : ZeroCounterCat, I_sa.right.arrow.right = op X :=
      ⟨I_sa.right.arrow.right.unop, (op_unop _).symm⟩
    cases X with
    | top =>
      exact PEmpty.elim (unopOpHom (eqToHom hPsiRight.symm ≫ I_sa.hom.right ≫ eqToHom hX))
    | of E => exact ⟨E, hX⟩
  obtain ⟨E, hE⟩ := hRightObj
  have hEmptyE : IsEmpty E := ⟨fun e ↦
    ((unopOpHom (eqToHom hPsiRight.symm ≫ I_sa.hom.right ≫ eqToHom hE) : E → PEmpty.{1}) e).elim⟩
  have hEqOfEmpty : ∀ {A : ZeroCounterCatᵒᵖ} (hA : ∃ X : Type 0, A = op (ZeroCounterCat.of X))
      (g₁ g₂ : A ⟶ I_sa.right.arrow.right), g₁ = g₂ := by
    intro A hA g₁ g₂
    rcases hA with ⟨X, rfl⟩
    refine eq_of_comp_eqToHom hE ?_
    rw [← zcOfHom_unopOpHom (g₁ ≫ eqToHom hE), ← zcOfHom_unopOpHom (g₂ ≫ eqToHom hE)]
    congr 1
    funext e
    exact (hEmptyE.false e).elim
  let mkU : (I → Bool) → ((zcDoubleFunctor.obj TwoObjGen.src).as ⟶ I_sa.right.arrow.left) :=
    fun u ↦ zcOfHom u ≫ eqToHom hI.symm
  let emptyV : (zcDoubleFunctor.obj TwoObjGen.dst).as ⟶ I_sa.right.arrow.right :=
    zcOfHom (fun e : E ↦ (hEmptyE.false e).elim) ≫ eqToHom hE.symm
  have hSqI : ∀ u : I → Bool,
      mkU u ≫ I_sa.right.arrow.hom = zcDoubleFunctor.mapPro TwoObjPro.edge ≫ emptyV :=
    fun u ↦ hEqOfEmpty ⟨Bool, rfl⟩ _ _
  let liftI : (I → Bool) → (I → Bool × Bool) := fun u ↦
    unopOpHom (I_sa.right.lift TwoObjPro.edge (mkU u) emptyV (hSqI u) ≫ eqToHom hI)
  have hliftI_fst : ∀ (u : I → Bool) (i : I), (liftI u i).1 = u i := fun u i ↦ by
    have hfac := congrArg (· ≫ eqToHom hI) (I_sa.right.fac_left TwoObjPro.edge (mkU u) emptyV
      (hSqI u))
    have hmkU : mkU u ≫ eqToHom hI = zcOfHom u := by
      change (zcOfHom u ≫ eqToHom hI.symm) ≫ eqToHom hI = zcOfHom u
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [Category.assoc, hmkU] at hfac
    exact congrArg (fun g : op (ZeroCounterCat.of Bool) ⟶ op (ZeroCounterCat.of I) ↦
      (unopOpHom g : I → Bool) i) hfac
  let L_I : (I → Bool) → (I → Bool) := fun u i ↦ (liftI u i).2
  let J : Type 0 := (I → Bool) → Bool
  let ev : I → J := fun i u ↦ L_I u i
  let L_J : (J → Bool) → (J → Bool) := fun w h ↦ h (w ∘ ev)
  let J_alg : RightLiftingAlg zcDoubleFunctor := zcLiftAlgOfOp J L_J
  let J_sa : StructuredArrow psiArr (RightLiftingAlg.forget zcDoubleFunctor) :=
    StructuredArrow.mk (Y := J_alg)
      (Arrow.homMk
        (zcOfHom (fun _ : J ↦ PUnit.unit))
        (zcOfHom (PEmpty.elim : PEmpty.{1} → PEmpty.{1}))
        (by apply Quiver.Hom.unop_inj; funext e; exact e.elim))
  let mJ : I_sa ⟶ J_sa := hInitSA.to J_sa
  let f : J → I := unopOpHom (eqToHom hI.symm ≫ mJ.right.hom.left)
  have hCommJ : ∀ (u : I → Bool) (h : J), L_I u (f h) = h (u ∘ f ∘ ev) := fun u h ↦ by
    have hcl := mJ.right.lift_hom TwoObjPro.edge (mkU u) emptyV (hSqI u)
    have hLhs : I_sa.right.lift TwoObjPro.edge (mkU u) emptyV (hSqI u) ≫ mJ.right.hom.left =
        (I_sa.right.lift TwoObjPro.edge (mkU u) emptyV (hSqI u) ≫ eqToHom hI) ≫
          (eqToHom hI.symm ≫ mJ.right.hom.left) := by
      simp [Category.assoc]
    have h1 := congrArg (fun g : op (ZeroCounterCat.of (Bool × Bool)) ⟶ op (ZeroCounterCat.of J) ↦
      ((unopOpHom g : J → Bool × Bool) h).2) (hLhs.symm.trans hcl)
    change L_I u (f h) = L_J (unopOpHom (mkU u ≫ mJ.right.hom.left)) h at h1
    have hucomp : (unopOpHom (mkU u ≫ mJ.right.hom.left) : J → Bool) = u ∘ f := by
      have hfactor : (mkU u ≫ mJ.right.hom.left :
          op (ZeroCounterCat.of Bool) ⟶ op (ZeroCounterCat.of J)) =
          zcOfHom u ≫ (eqToHom hI.symm ≫ mJ.right.hom.left) := by
        change (zcOfHom u ≫ eqToHom hI.symm) ≫ mJ.right.hom.left = _
        exact Category.assoc _ _ _
      exact congrArg (fun g : op (ZeroCounterCat.of Bool) ⟶ op (ZeroCounterCat.of J) ↦
        (unopOpHom g : J → Bool)) hfactor
    rw [h1, hucomp]
    rfl
  let evLeft : J_alg.arrow.left ⟶ I_sa.right.arrow.left := zcOfHom ev ≫ eqToHom hI.symm
  let evRight : J_alg.arrow.right ⟶ I_sa.right.arrow.right :=
    zcOfHom (fun e : E ↦ (hEmptyE.false e).elim) ≫ eqToHom hE.symm
  let evHom : J_alg ⟶ I_sa.right :=
    { hom := Arrow.homMk evLeft evRight (hEqOfEmpty ⟨J, rfl⟩ _ _)
      lift_hom := fun {j k} m u v sq ↦ by
        cases m with
        | id =>
          exact (I_sa.right.hId_law j _ _ _).symm
        | edge =>
          let u' : op (ZeroCounterCat.of Bool) ⟶ op (ZeroCounterCat.of J) := u
          let w : J → Bool := unopOpHom u'
          have huEq : u ≫ evLeft = mkU (w ∘ ev) := by
            change u' ≫ (zcOfHom ev ≫ eqToHom hI.symm) = zcOfHom (w ∘ ev) ≫ eqToHom hI.symm
            rw [← Category.assoc]
            exact congrArg (· ≫ eqToHom hI.symm) (Quiver.Hom.unop_inj rfl)
          have hvEq : v ≫ evRight = emptyV := hEqOfEmpty ⟨Bool × Bool, rfl⟩ _ _
          have hliftRhs : I_sa.right.lift TwoObjPro.edge (u ≫ evLeft) (v ≫ evRight)
                (hEqOfEmpty ⟨Bool, rfl⟩ _ _) =
              I_sa.right.lift TwoObjPro.edge (mkU (w ∘ ev)) emptyV (hSqI (w ∘ ev)) := by
            congr 1
          change J_alg.lift TwoObjPro.edge u v sq ≫ evLeft =
            I_sa.right.lift TwoObjPro.edge (u ≫ evLeft) (v ≫ evRight)
              (hEqOfEmpty ⟨Bool, rfl⟩ _ _)
          rw [hliftRhs]
          refine eq_of_comp_eqToHom hI ?_
          let lhs : op (ZeroCounterCat.of (Bool × Bool)) ⟶ op (ZeroCounterCat.of I) :=
            (J_alg.lift TwoObjPro.edge u v sq ≫ evLeft) ≫ eqToHom hI
          let rhs : op (ZeroCounterCat.of (Bool × Bool)) ⟶ op (ZeroCounterCat.of I) :=
            I_sa.right.lift TwoObjPro.edge (mkU (w ∘ ev)) emptyV (hSqI (w ∘ ev)) ≫ eqToHom hI
          change lhs = rhs
          have hlhs : lhs = zcOfHom (fun i : I ↦ (w (ev i), L_I (w ∘ ev) i)) := by
            let jl : op (ZeroCounterCat.of (Bool × Bool)) ⟶ op (ZeroCounterCat.of J) :=
              J_alg.lift TwoObjPro.edge u v sq
            change (jl ≫ (zcOfHom ev ≫ eqToHom hI.symm)) ≫ eqToHom hI = _
            rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
            exact Quiver.Hom.unop_inj rfl
          rw [hlhs, ← zcOfHom_unopOpHom rhs]
          congr 1
          funext i
          exact Prod.ext (hliftI_fst (w ∘ ev) i).symm rfl }
  let mEv : J_sa ⟶ I_sa :=
    StructuredArrow.homMk evHom (by
      apply Arrow.hom_ext
      · refine eq_of_comp_eqToHom hI ?_
        change (J_sa.hom.left ≫ evHom.hom.left) ≫ eqToHom hI = I_sa.hom.left ≫ eqToHom hI
        rw [← zcOfHom_unopOpHom ((J_sa.hom.left ≫ evHom.hom.left) ≫ eqToHom hI),
          ← zcOfHom_unopOpHom (I_sa.hom.left ≫ eqToHom hI)]
        congr 1
      · exact hEqOfEmpty ⟨PEmpty.{1}, rfl⟩ _ _)
  have hCompId : mJ ≫ mEv = 𝟙 I_sa := hInitSA.hom_ext _ _
  have hfev : ∀ i : I, f (ev i) = i := fun i ↦ by
    have hL := congrArg (fun g : I_sa ⟶ I_sa ↦
      (unopOpHom (eqToHom hI.symm ≫ g.right.hom.left ≫ eqToHom hI) : I → I) i) hCompId
    have h1 : (unopOpHom (eqToHom hI.symm ≫ (mJ ≫ mEv).right.hom.left ≫ eqToHom hI) : I → I) i =
        f (ev i) := by
      let mL : I_sa.right.arrow.left ⟶ op (ZeroCounterCat.of J) := mJ.right.hom.left
      have hfactor : eqToHom hI.symm ≫ (mJ ≫ mEv).right.hom.left ≫ eqToHom hI =
          (eqToHom hI.symm ≫ mL) ≫ zcOfHom ev := by
        change eqToHom hI.symm ≫ (mL ≫ (zcOfHom ev ≫ eqToHom hI.symm)) ≫ eqToHom hI =
          (eqToHom hI.symm ≫ mL) ≫ zcOfHom ev
        rw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id, ← Category.assoc]
      rw [hfactor]
      rfl
    have h2 : (unopOpHom (eqToHom hI.symm ≫ (𝟙 I_sa : I_sa ⟶ I_sa).right.hom.left ≫
        eqToHom hI) : I → I) i = i := by
      have hid : (𝟙 I_sa : I_sa ⟶ I_sa).right.hom.left = 𝟙 I_sa.right.arrow.left := rfl
      rw [hid, Category.id_comp, eqToHom_trans, eqToHom_refl]
      rfl
    rw [h1, h2] at hL
    exact hL
  have hf_inj : Function.Injective f := fun h₁ h₂ hh ↦ by
    funext u
    have h1 := hCommJ u h₁
    have h2 := hCommJ u h₂
    have hfev_fun : u ∘ f ∘ ev = u := funext fun i ↦ by simp [hfev i]
    rw [hfev_fun] at h1 h2
    rw [← h1, ← h2, hh]
  exact no_injective_doubleBool I f hf_inj

end Papers.arxiv_2607_25460
