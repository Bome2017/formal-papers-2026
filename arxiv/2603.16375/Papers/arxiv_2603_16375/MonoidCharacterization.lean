/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Earnshaw, Chad Nester, Mario
   Román, "Monoidal categories graded by partial commutative monoids", arXiv:2603.16375,
   https://arxiv.org/abs/2603.16375, DOI: https://doi.org/10.46298/entics.19580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_16375.GradedMonOn
public import «Papers».arxiv_2603_16375.EffectfulCoreflection

/-!
# Characterization of Graded Monoidal Categories as Monoids in Profunctors

Formalization of the converse construction (Appendix D.2, `arxivmain.tex` L1978–2054), roundtrip
isomorphism, and main equivalence Theorem `\label{egradismon}` (`arxivmain.tex` L1569–1630) of
Matthew Earnshaw, Chad Nester, and Mario Román, *Monoidal categories graded by partial commutative
monoids* (`arXiv:2603.16375v1`), under standard Lean axioms, together with a concrete
non-degenerate instantiation derived from `finBoolStateTwoGradMonCat`.

## Main declarations

* `gradedMonOnObjAt`, `gradedMonOnε`, `gradedMonOnμ`, `gradedMonOnToProf`: lax convolution
  profunctor `LaxConvProf E M` constructed from `C : GradedMonCatOn E M`.
* `instMonObjGradedMonOnToProf`, `gradedMonOnToMonFunctor`: monoid structure on
  `gradedMonOnToProf C` and the converse functor
  `GradedMonCatOn E M ⥤ Mon (LaxConvProf E M)`.
* `monToGradedMonOn_gradedMonOnToMon`, `gradedMonOnToMon_monToGradedMonOn`,
  `gradedMonOnCatEquivMonLaxConvProf`, `gradedMonOnEquivMonLaxConvProf`,
  `gradedMonOnIsoMonLaxConvProf`: roundtrip identities, equivalence of categories
  `GradedMonCatOn E M ≌ Mon (LaxConvProf E M)`, bijection, and strict isomorphism in `Cat`
  (Theorem `\label{egradismon}`).
* `finBoolStateTwoGradMonOn`, `finBoolStateMon`, `finBoolStateMon_nondegenerate`,
  `boolStateNatTwoGradMonOn`, `boolStateNatMon`, `boolStateNatMon_nondegenerate`: concrete
  non-degenerate monoid objects in `LaxConvProf pcmTwo _` (from `finBoolStateTwoGradMonCat`
  and directly on `(ℕ, *, 1)`) with non-central grade-`1` endomorphisms on `1`, non-surjective
  regrading, and genuine partiality.

## Source correspondence

* `gradedMonOnObjAt`..`gradedMonOnToMonFunctor`: Appendix D.2 (`arxivmain.tex` L1978–2054).
* `monToGradedMonOn_gradedMonOnToMon`..`gradedMonOnIsoMonLaxConvProf`: Section 6, Theorem
  `\label{egradismon}` (`arxivmain.tex` L1569–1630).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory MonoidalCategory Opposite

universe w v u

/-! ### Converse construction `GradedMonCatOn E M ⥤ Mon (LaxConvProf E M)` (Appendix D.2) -/

section ConverseConstruction

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

/-- Fiber copresheaf `C(X; Y) : ConvCopresheaf E` assigned to `X, Y : M` by `C`. -/
@[expose]
def gradedMonOnObjAt (C : GradedMonCatOn.{w, v, u} E M) (X Y : M) :
    ConvCopresheaf.{max u v, w} E :=
  ConvCopresheaf.ofMap
    (fun e ↦ C.Hom e.val X Y)
    (fun h f ↦ C.regrade h f)
    (fun _ f ↦ C.regrade_refl f)
    (fun hab hbc f ↦ C.regrade_regrade hab hbc f)

@[simp]
theorem gradedMonOnObjAt_obj (C : GradedMonCatOn.{w, v, u} E M) (X Y : M)
    (e : ExtensionOrder E) :
    (gradedMonOnObjAt C X Y).obj e = C.Hom e.val X Y := rfl

theorem gradedMonOnObjAt_map_apply (C : GradedMonCatOn.{w, v, u} E M) (X Y : M)
    {a b : ExtensionOrder E} (h : a ⟶ b) (f : C.Hom a.val X Y) :
    (gradedMonOnObjAt C X Y).map h f = C.regrade (leOfHom h) f := rfl

/-- Lax monoidal unit `η_c := (id_1)_0^c : J ⟶ C(1; 1)` induced by `C`. -/
@[expose]
def gradedMonOnε (C : GradedMonCatOn.{w, v, u} E M) :
    convUnit.{max u v, w} E ⟶ gradedMonOnObjAt C 1 1 :=
  ConvCopresheaf.homMk
    (fun c _ ↦ C.regrade (E.zero_extLE c.val) ((C.fiberCat E.zero).id 1))
    (fun h _ ↦ C.regrade_regrade (E.zero_extLE _) h ((C.fiberCat E.zero).id 1))

@[simp]
theorem gradedMonOnε_app (C : GradedMonCatOn.{w, v, u} E M) (c : ExtensionOrder E)
    (u : (convUnit.{max u v, w} E).obj c) :
    (gradedMonOnε C).app c u = C.regrade (E.zero_extLE c.val) ((C.fiberCat E.zero).id 1) := rfl

/-- Lax monoidal tensorator `f ⊗_{a, b; c} g := (f ⊗_{a, b} g)_{a ⊕ b}^c` induced by `C`. -/
@[expose]
noncomputable def gradedMonOnμ (C : GradedMonCatOn.{w, v, u} E M) (X Y X' Y' : M) :
    gradedMonOnObjAt C X Y ⊗ gradedMonOnObjAt C X' Y' ⟶
      gradedMonOnObjAt C (X * X') (Y * Y') :=
  ConvCopresheaf.homOfBilinear
    { app := fun _ _ _ habc f g ↦ C.regrade habc.2 (C.tensorHom habc.1 f g)
      compat := fun {a a' b b' c} ha hb habc ha'b'c f g ↦ by
        let f' : C.Hom a.val X Y := f
        let g' : C.Hom b.val X' Y' := g
        change C.regrade ha'b'c.2 (C.tensorHom ha'b'c.1 (C.regrade ha f') (C.regrade hb g')) =
          C.regrade habc.2 (C.tensorHom habc.1 f' g')
        rw [← C.regrade_tensorHom habc.1 ha'b'c.1 ha hb f' g', C.regrade_regrade]
      naturality := fun {_ _ _ _} habc hcd f g ↦ by
        let f' : C.Hom _ X Y := f
        let g' : C.Hom _ X' Y' := g
        change C.regrade hcd (C.regrade habc.2 (C.tensorHom habc.1 f' g')) =
          C.regrade (habc.trans_extLE hcd).2 (C.tensorHom habc.1 f' g')
        rw [C.regrade_regrade] }

@[simp]
theorem gradedMonOnμ_app_convMk (C : GradedMonCatOn.{w, v, u} E M) (X Y X' Y' : M)
    (a b c : ExtensionOrder E) (habc : pcmAddExtLE E a.val b.val c.val)
    (f : C.Hom a.val X Y) (g : C.Hom b.val X' Y') :
    ConvCopresheaf.Hom.app
        (F := convTensor (gradedMonOnObjAt C X Y) (gradedMonOnObjAt C X' Y'))
        (gradedMonOnμ C X Y X' Y') c (convMk a b habc f g) =
      C.regrade habc.2 (C.tensorHom habc.1 f g) := rfl

/-- Lax convolution profunctor associated to `C : GradedMonCatOn E M`. -/
@[expose]
noncomputable def gradedMonOnToProf (C : GradedMonCatOn.{w, v, u} E M) :
    LaxConvProf.{v, w, u} E M :=
  LaxConvProf.ofObj
    (gradedMonOnObjAt C)
    (gradedMonOnε C)
    (gradedMonOnμ C)
    (fun X₁ Y₁ X₂ Y₂ X₃ Y₃ ↦ by
      apply ConvCopresheaf.tensor_hom_ext₂
      intro a b x c d habx hxcd f g h
      let hbc : E.Orth b.val c.val := (habx.assoc_right hxcd).1
      let y : ExtensionOrder E := ⟨E.add hbc⟩
      have hbcy : pcmAddExtLE E b.val c.val y.val := pcmAddExtLE.self hbc
      have hayd : pcmAddExtLE E a.val y.val d.val := (habx.assoc_right hxcd).2
      let f' : C.Hom a.val X₁ Y₁ := f
      let g' : C.Hom b.val X₂ Y₂ := g
      let h' : C.Hom c.val X₃ Y₃ := h
      let hX := congrArg₂ (gradedMonOnObjAt C) (mul_assoc X₁ X₂ X₃) (mul_assoc Y₁ Y₂ Y₃)
      have hL : (gradedMonOnμ C X₁ Y₁ X₂ Y₂ ▷ gradedMonOnObjAt C X₃ Y₃ ≫
            gradedMonOnμ C (X₁ * X₂) (Y₁ * Y₂) X₃ Y₃ ≫ eqToHom hX).app d
            (convMk x c hxcd (convMk a b habx f g) h) =
          (eqToHom hX).app d
            (C.regrade hxcd.2
              (C.tensorHom hxcd.1 (C.regrade habx.2 (C.tensorHom habx.1 f' g')) h')) := rfl
      have hR : ((α_ (gradedMonOnObjAt C X₁ Y₁) (gradedMonOnObjAt C X₂ Y₂)
              (gradedMonOnObjAt C X₃ Y₃)).hom ≫
            gradedMonOnObjAt C X₁ Y₁ ◁ gradedMonOnμ C X₂ Y₂ X₃ Y₃ ≫
            gradedMonOnμ C X₁ Y₁ (X₂ * X₃) (Y₂ * Y₃)).app d
            (convMk x c hxcd (convMk a b habx f g) h) =
          C.regrade hayd.2
            (C.tensorHom hayd.1 f' (C.regrade hbcy.2 (C.tensorHom hbc g' h'))) := by
        simp only [convCopresheaf_associator_hom, convCopresheaf_whiskerLeft]
        rfl
      have hab_c : E.Orth (E.add habx.1) c.val :=
        PartialCommMonoid.orth_of_extLE habx.2 (E.extLE_refl c.val) hxcd.1
      have hL_simp : C.regrade hxcd.2
            (C.tensorHom hxcd.1 (C.regrade habx.2 (C.tensorHom habx.1 f' g')) h') =
          C.regrade (E.extLE_trans (E.add_extLE_add habx.2 (E.extLE_refl c.val)) hxcd.2)
            (C.tensorHom hab_c (C.tensorHom habx.1 f' g') h') := by
        conv_lhs => rw [← C.regrade_refl h']
        rw [← C.regrade_tensorHom hab_c hxcd.1 habx.2 (E.extLE_refl c.val), C.regrade_regrade]
      have hR_simp : C.regrade hayd.2
            (C.tensorHom hayd.1 f' (C.regrade hbcy.2 (C.tensorHom hbc g' h'))) =
          C.regrade hayd.2 (C.tensorHom hayd.1 f' (C.tensorHom hbc g' h')) := by
        rw [show hbcy.2 = E.extLE_refl (E.add hbc) from rfl, C.regrade_refl]
      have heq : HEq
          (C.regrade (E.extLE_trans (E.add_extLE_add habx.2 (E.extLE_refl c.val)) hxcd.2)
            (C.tensorHom hab_c (C.tensorHom habx.1 f' g') h'))
          (C.regrade hayd.2 (C.tensorHom hayd.1 f' (C.tensorHom hbc g' h'))) :=
        C.regrade_heq (E.add_assoc_eq habx.1 hab_c hbc hayd.1) rfl
          (mul_assoc X₁ X₂ X₃) (mul_assoc Y₁ Y₂ Y₃) _ hayd.2
          (C.tensorHom_assoc habx.1 hab_c f' g' h')
      have heq0 := LaxConvProf.convCopresheaf_eqToHom_app_heq hX d
        (C.regrade hxcd.2 (C.tensorHom hxcd.1 (C.regrade habx.2 (C.tensorHom habx.1 f' g')) h'))
      exact eq_of_heq (heq_of_eq hL |>.trans (heq0.trans
        (((heq_of_eq hL_simp).trans (heq.trans (heq_of_eq hR_simp.symm))).trans
          (heq_of_eq hR.symm)))))
    (fun X Y ↦ by
      apply ConvCopresheaf.tensor_hom_ext
      intro a b c habc _ f
      let f' : C.Hom b.val X Y := f
      let hX := congrArg₂ (gradedMonOnObjAt C) (one_mul X) (one_mul Y)
      have hL : (λ_ (gradedMonOnObjAt C X Y)).hom.app c (convMk a b habc PUnit.unit f') =
          C.regrade habc.extLE_right f' := rfl
      have hR : (gradedMonOnε C ▷ gradedMonOnObjAt C X Y ≫
            gradedMonOnμ C 1 1 X Y ≫ eqToHom hX).app c (convMk a b habc PUnit.unit f') =
          (eqToHom hX).app c
            (C.regrade habc.2 (C.tensorHom habc.1
              (C.regrade (E.zero_extLE a.val) ((C.fiberCat E.zero).id 1)) f')) := rfl
      have hR_simp : C.regrade habc.2 (C.tensorHom habc.1
            (C.regrade (E.zero_extLE a.val) ((C.fiberCat E.zero).id 1)) f') =
          C.regrade (E.extLE_trans (E.add_extLE_add (E.zero_extLE a.val) (E.extLE_refl b.val))
              habc.2)
            (C.tensorHom (E.zero_orth b.val) ((C.fiberCat E.zero).id 1) f') := by
        conv_lhs => rw [← C.regrade_refl f']
        rw [← C.regrade_tensorHom (E.zero_orth b.val) habc.1 (E.zero_extLE a.val)
          (E.extLE_refl b.val), C.regrade_regrade]
      have heq : HEq (C.regrade (E.extLE_trans (E.add_extLE_add (E.zero_extLE a.val)
              (E.extLE_refl b.val)) habc.2)
            (C.tensorHom (E.zero_orth b.val) ((C.fiberCat E.zero).id 1) f'))
          (C.regrade habc.extLE_right f') :=
        C.regrade_heq (E.zero_add_eq b.val) rfl (one_mul X) (one_mul Y) _ habc.extLE_right
          (C.tensorHom_unit_left f')
      have heq0 := LaxConvProf.convCopresheaf_eqToHom_app_heq hX c
        (C.regrade habc.2 (C.tensorHom habc.1
          (C.regrade (E.zero_extLE a.val) ((C.fiberCat E.zero).id 1)) f'))
      exact eq_of_heq (heq_of_eq hL |>.trans (heq.symm.trans ((heq_of_eq hR_simp.symm).trans
        (heq0.symm.trans (heq_of_eq hR.symm))))))
    (fun X Y ↦ by
      apply ConvCopresheaf.tensor_hom_ext
      intro a b c habc f _
      let f' : C.Hom a.val X Y := f
      let hX := congrArg₂ (gradedMonOnObjAt C) (mul_one X) (mul_one Y)
      have hL : (ρ_ (gradedMonOnObjAt C X Y)).hom.app c (convMk a b habc f' PUnit.unit) =
          C.regrade habc.extLE_left f' := rfl
      have hR : (gradedMonOnObjAt C X Y ◁ gradedMonOnε C ≫
            gradedMonOnμ C X Y 1 1 ≫ eqToHom hX).app c (convMk a b habc f' PUnit.unit) =
          (eqToHom hX).app c
            (C.regrade habc.2 (C.tensorHom habc.1
              f' (C.regrade (E.zero_extLE b.val) ((C.fiberCat E.zero).id 1)))) := rfl
      have hR_simp : C.regrade habc.2 (C.tensorHom habc.1
            f' (C.regrade (E.zero_extLE b.val) ((C.fiberCat E.zero).id 1))) =
          C.regrade (E.extLE_trans (E.add_extLE_add (E.extLE_refl a.val) (E.zero_extLE b.val))
              habc.2)
            (C.tensorHom (E.orth_zero a.val) f' ((C.fiberCat E.zero).id 1)) := by
        conv_lhs => rw [← C.regrade_refl f']
        rw [← C.regrade_tensorHom (E.orth_zero a.val) habc.1 (E.extLE_refl a.val)
          (E.zero_extLE b.val), C.regrade_regrade]
      have heq : HEq (C.regrade (E.extLE_trans (E.add_extLE_add (E.extLE_refl a.val)
              (E.zero_extLE b.val)) habc.2)
            (C.tensorHom (E.orth_zero a.val) f' ((C.fiberCat E.zero).id 1)))
          (C.regrade habc.extLE_left f') :=
        C.regrade_heq (E.add_zero_eq a.val) rfl (mul_one X) (mul_one Y) _ habc.extLE_left
          (C.tensorHom_unit_right f')
      have heq0 := LaxConvProf.convCopresheaf_eqToHom_app_heq hX c
        (C.regrade habc.2 (C.tensorHom habc.1
          f' (C.regrade (E.zero_extLE b.val) ((C.fiberCat E.zero).id 1))))
      exact eq_of_heq (heq_of_eq hL |>.trans (heq.symm.trans ((heq_of_eq hR_simp.symm).trans
        (heq0.symm.trans (heq_of_eq hR.symm))))))

@[simp]
theorem gradedMonOnToProf_objAt (C : GradedMonCatOn.{w, v, u} E M) (X Y : M) :
    (gradedMonOnToProf C).objAt X Y = gradedMonOnObjAt C X Y := rfl

@[simp]
theorem gradedMonOnToProf_ε (C : GradedMonCatOn.{w, v, u} E M) :
    (gradedMonOnToProf C).ε = gradedMonOnε C := rfl

@[simp]
theorem gradedMonOnToProf_μ (C : GradedMonCatOn.{w, v, u} E M) (X Y X' Y' : M) :
    (gradedMonOnToProf C).μ X Y X' Y' = gradedMonOnμ C X Y X' Y' := rfl

/-- Monoid object structure on `gradedMonOnToProf C` in `(LaxConvProf E M, ∘, L)`
(Appendix D.2, `arxivmain.tex` L2025–2054). -/
@[instance_reducible]
noncomputable instance instMonObjGradedMonOnToProf (C : GradedMonCatOn.{w, v, u} E M) :
    MonObj (gradedMonOnToProf C) where
  one := LaxConvProf.homMk
    (fun X Y ↦ ConvCopresheaf.homMk
      (fun e t ↦
        have hXY : X = Y := t.down.down
        hXY ▸ C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id X))
      (fun {e e'} h t ↦ by
        rcases t with ⟨⟨hXY⟩⟩
        dsimp only at hXY
        cases hXY
        exact C.regrade_regrade (E.zero_extLE e.val) h ((C.fiberCat E.zero).id X)))
    (by ext _ ⟨⟩; rfl)
    (fun X Y X' Y' ↦ by
      apply ConvCopresheaf.tensor_hom_ext
      intro a b c habc u₁ u₂
      rcases u₁ with ⟨⟨h₁⟩⟩
      rcases u₂ with ⟨⟨h₂⟩⟩
      dsimp only at h₁ h₂
      cases h₁; cases h₂
      change C.regrade (E.zero_extLE c.val) ((C.fiberCat E.zero).id (X * X')) =
        C.regrade habc.2
          (C.tensorHom habc.1
            (C.regrade (E.zero_extLE a.val) ((C.fiberCat E.zero).id X))
            (C.regrade (E.zero_extLE b.val) ((C.fiberCat E.zero).id X')))
      symm
      rw [← C.regrade_tensorHom (E.orth_zero E.zero) habc.1
        (E.zero_extLE a.val) (E.zero_extLE b.val), C.regrade_regrade]
      exact eq_of_heq (C.regrade_heq (E.add_zero_eq E.zero) rfl rfl rfl _
        (E.zero_extLE c.val) (C.tensorHom_idZero X X')))
  mul := LaxConvProf.homMk
    (fun X Z ↦ ConvCopresheaf.homMk
      (fun e t ↦
        let f : C.Hom e.val X t.1 := t.2.1
        let g : C.Hom e.val t.1 Z := t.2.2
        (C.fiberCat e.val).comp f g)
      (fun h t ↦ by
        rcases t with ⟨Y, f, g⟩
        let f' : C.Hom _ X Y := f
        let g' : C.Hom _ Y Z := g
        exact C.regrade_comp h f' g'))
    (by
      ext e ⟨⟩
      change (C.fiberCat e.val).comp
          (C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id 1))
          (C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id 1)) =
        C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id 1)
      rw [C.regrade_id, (C.fiberCat e.val).id_comp])
    (fun X Z X' Z' ↦ by
      apply ConvCopresheaf.tensor_hom_ext
      intro a b c habc t₁ t₂
      let f' : C.Hom a.val X t₁.1 := t₁.2.1
      let g' : C.Hom a.val t₁.1 Z := t₁.2.2
      let h' : C.Hom b.val X' t₂.1 := t₂.2.1
      let k' : C.Hom b.val t₂.1 Z' := t₂.2.2
      let mulHom (A B : M) :
          ((gradedMonOnToProf C ⊗ gradedMonOnToProf C).objAt A B) ⟶
            (gradedMonOnToProf C).objAt A B :=
        ConvCopresheaf.homMk
          (fun e t ↦ (C.fiberCat e.val).comp (t.2.1 : C.Hom e.val A t.1)
            (t.2.2 : C.Hom e.val t.1 B))
          (fun h ⟨Y, u, v⟩ ↦ C.regrade_comp h (u : C.Hom _ A Y) (v : C.Hom _ Y B))
      have hL : ((((gradedMonOnToProf C) ⊗ (gradedMonOnToProf C)).μ X Z X' Z') ≫
            mulHom (X * X') (Z * Z')).app c (convMk a b habc t₁ t₂) =
          (C.fiberCat c.val).comp
            (C.regrade habc.2 (C.tensorHom habc.1 f' h'))
            (C.regrade habc.2 (C.tensorHom habc.1 g' k')) := rfl
      have hR : ((mulHom X Z ⊗ₘ mulHom X' Z') ≫ (gradedMonOnToProf C).μ X Z X' Z').app c
            (convMk a b habc t₁ t₂) =
          C.regrade habc.2 (C.tensorHom habc.1
            ((C.fiberCat a.val).comp f' g') ((C.fiberCat b.val).comp h' k')) := rfl
      change ((((gradedMonOnToProf C) ⊗ (gradedMonOnToProf C)).μ X Z X' Z') ≫
            mulHom (X * X') (Z * Z')).app c (convMk a b habc t₁ t₂) =
          ((mulHom X Z ⊗ₘ mulHom X' Z') ≫ (gradedMonOnToProf C).μ X Z X' Z').app c
            (convMk a b habc t₁ t₂)
      rw [hL, hR, C.tensorHom_comp, C.regrade_comp])
  one_mul := by
    apply LaxConvProf.hom_ext
    intro X Z e t
    rcases t with ⟨Y, f, ⟨⟨h⟩⟩⟩
    dsimp only at h
    cases h
    let f' : C.Hom e.val X Z := f
    change (C.fiberCat e.val).comp f'
        (C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id Z)) = f'
    rw [C.regrade_id, (C.fiberCat e.val).comp_id]
  mul_one := by
    apply LaxConvProf.hom_ext
    intro X Z e t
    rcases t with ⟨Y, ⟨⟨h⟩⟩, f⟩
    dsimp only at h
    cases h
    let f' : C.Hom e.val X Z := f
    change (C.fiberCat e.val).comp
        (C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id X)) f' = f'
    rw [C.regrade_id, (C.fiberCat e.val).id_comp]
  mul_assoc := by
    apply LaxConvProf.hom_ext
    intro X W e t
    rcases t with ⟨Y, f, ⟨Z, g, h⟩⟩
    let f' : C.Hom e.val X Y := f
    let g' : C.Hom e.val Y Z := g
    let h' : C.Hom e.val Z W := h
    exact ((C.fiberCat e.val).assoc f' g' h').symm

@[simp]
theorem gradedMonOnToProf_one_appAt (C : GradedMonCatOn.{w, v, u} E M) (X : M)
    (e : ExtensionOrder E) :
    ConvCopresheaf.Hom.app
        (F := (LaxConvProf.unitProf.{v, w, u} E M).objAt X X)
        (G := gradedMonOnObjAt C X X)
        (LaxConvProf.appAt (P := LaxConvProf.unitProf.{v, w, u} E M)
          (Q := gradedMonOnToProf C) (MonObj.one (X := gradedMonOnToProf C)) X X)
        e (ULift.up (PLift.up rfl)) =
      C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id X) := rfl

@[simp]
theorem gradedMonOnToProf_mul_appAt (C : GradedMonCatOn.{w, v, u} E M) (X Y Z : M)
    (e : ExtensionOrder E) (f : C.Hom e.val X Y) (g : C.Hom e.val Y Z) :
    ConvCopresheaf.Hom.app
        (F := (LaxConvProf.compProf (gradedMonOnToProf C) (gradedMonOnToProf C)).objAt X Z)
        (G := gradedMonOnObjAt C X Z)
        (LaxConvProf.appAt
          (P := LaxConvProf.compProf (gradedMonOnToProf C) (gradedMonOnToProf C))
          (Q := gradedMonOnToProf C) (MonObj.mul (X := gradedMonOnToProf C)) X Z)
        e (⟨Y, f, g⟩ : ((LaxConvProf.compProf (gradedMonOnToProf C)
          (gradedMonOnToProf C)).objAt X Z).obj e) =
      (C.fiberCat e.val).comp f g := rfl

/-- Converse functor `GradedMonCatOn E M ⥤ Mon (LaxConvProf E M)`
(Theorem `\label{egradismon}`, Appendix D.2 `arxivmain.tex` L1978–2054). -/
@[expose]
noncomputable def gradedMonOnToMonFunctor :
    GradedMonCatOn.{w, v, u} E M ⥤ CategoryTheory.Mon (LaxConvProf.{v, w, u} E M) where
  obj C := CategoryTheory.Mon.mk (gradedMonOnToProf C)
  map {C D} F :=
    let F' : GradedMonCatOnHom C D := F
    CategoryTheory.Mon.Hom.mk'
      (LaxConvProf.homMk
        (fun X Y ↦ ConvCopresheaf.homMk
          (fun e f ↦ F'.mapHom e.val f)
          (fun h f ↦ (F'.map_regrade h f).symm))
        (by
          ext e ⟨⟩
          change F'.mapHom e.val (C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id 1)) =
            D.regrade (E.zero_extLE e.val) ((D.fiberCat E.zero).id 1)
          rw [F'.map_regrade, F'.map_id])
        (fun _ _ _ _ ↦ by
          apply ConvCopresheaf.tensor_hom_ext
          intro a b c habc f g
          let f' : C.Hom a.val _ _ := f
          let g' : C.Hom b.val _ _ := g
          change F'.mapHom c.val (C.regrade habc.2 (C.tensorHom habc.1 f' g')) =
            D.regrade habc.2 (D.tensorHom habc.1 (F'.mapHom a.val f') (F'.mapHom b.val g'))
          rw [F'.map_regrade, F'.map_tensorHom]))
      (by
        apply LaxConvProf.hom_ext
        intro X Y e t
        rcases t with ⟨⟨hXY⟩⟩
        dsimp only at hXY
        cases hXY
        change F'.mapHom e.val (C.regrade (E.zero_extLE e.val) ((C.fiberCat E.zero).id X)) =
          D.regrade (E.zero_extLE e.val) ((D.fiberCat E.zero).id X)
        rw [F'.map_regrade, F'.map_id])
      (by
        apply LaxConvProf.hom_ext
        intro X Z e t
        rcases t with ⟨Y, f, g⟩
        let f' : C.Hom e.val X Y := f
        let g' : C.Hom e.val Y Z := g
        exact F'.map_comp e.val f' g')
  map_id _ := CategoryTheory.Mon.Hom.ext' (LaxConvProf.hom_ext fun _ _ _ _ ↦ rfl)
  map_comp _ _ := CategoryTheory.Mon.Hom.ext' (LaxConvProf.hom_ext fun _ _ _ _ ↦ rfl)

@[simp]
theorem gradedMonOnToMonFunctor_obj_X (C : GradedMonCatOn.{w, v, u} E M) :
    (gradedMonOnToMonFunctor.obj C).X = gradedMonOnToProf C := rfl

@[simp]
theorem gradedMonOnToMonFunctor_map_app (C D : GradedMonCatOn.{w, v, u} E M) (F : C ⟶ D)
    (X Y : M) (e : ExtensionOrder E) (f : C.Hom e.val X Y) :
    ConvCopresheaf.Hom.app
        (F := gradedMonOnObjAt C X Y) (G := gradedMonOnObjAt D X Y)
        (LaxConvProf.appAt (P := gradedMonOnToProf C) (Q := gradedMonOnToProf D)
          (gradedMonOnToMonFunctor.map F).hom X Y) e f = F.mapHom e.val f := rfl

end ConverseConstruction

/-! ### Roundtrip identities, equivalence, and strict isomorphism (`egradismon`) -/

section Helpers

private theorem category_eq_of_heq.{v', u'} {α : Type u'} {c₁ c₂ : Category.{v'} α}
    (hHom : @Quiver.Hom α c₁.toQuiver = @Quiver.Hom α c₂.toQuiver)
    (hid : HEq (@CategoryStruct.id α c₁.toCategoryStruct)
      (@CategoryStruct.id α c₂.toCategoryStruct))
    (hcomp : HEq (@CategoryStruct.comp α c₁.toCategoryStruct)
      (@CategoryStruct.comp α c₂.toCategoryStruct)) :
    c₁ = c₂ := by
  cases c₁ with | @mk cs₁ _ _ _ =>
  cases c₂ with | @mk cs₂ _ _ _ =>
  cases cs₁ with | @mk q₁ _ _ =>
  cases cs₂ with | @mk q₂ _ _ =>
  cases q₁ with | @mk _ =>
  cases q₂ with | @mk _ =>
  subst hHom
  cases eq_of_heq hid
  cases eq_of_heq hcomp
  rfl

private theorem conv_hom_heq_of_eqToHom.{v', w'} {E : PartialCommMonoid.{w'}}
    {F G₁ G₂ : ConvCopresheaf.{v', w'} E}
    (h : G₁ = G₂) (α : F ⟶ G₁) (β : F ⟶ G₂) (heq : α ≫ eqToHom h = β) :
    HEq α β := by
  subst h
  simp only [eqToHom_refl, Category.comp_id] at heq
  subst heq
  rfl

private theorem conv_tensor_hom_heq_of_eqToHom.{v', w'} {E : PartialCommMonoid.{w'}}
    {F₁ F₂ G₁ G₂ H₁ H₂ : ConvCopresheaf.{v', w'} E}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (hH : H₁ = H₂)
    (α : F₁ ⊗ G₁ ⟶ H₁) (β : F₂ ⊗ G₂ ⟶ H₂)
    (heq : α = (eqToHom hF ⊗ₘ eqToHom hG) ≫ β ≫ eqToHom hH.symm) :
    HEq α β := by
  subst hF; subst hG; subst hH
  simp only [eqToHom_refl, tensorHom_id, id_whiskerRight,
    Category.id_comp, Category.comp_id] at heq
  subst heq
  rfl

end Helpers

section Equivalence

variable {E : PartialCommMonoid.{w}} {M : Type u} [Monoid M]

omit [Monoid M] in
private theorem discreteProd_eq_of_hom' {A B : (Discrete M)ᵒᵖ × Discrete M} (f : A ⟶ B) :
    A = B := by
  rcases A with ⟨⟨⟨x₁⟩⟩, ⟨y₁⟩⟩
  rcases B with ⟨⟨⟨x₂⟩⟩, ⟨y₂⟩⟩
  have hx : x₁ = x₂ := (Discrete.eq_of_hom f.1.unop).symm
  have hy : y₁ = y₂ := Discrete.eq_of_hom f.2
  subst hx; subst hy; rfl

omit [Monoid M] in
private theorem discreteProd_hom_eq_id' {A : (Discrete M)ᵒᵖ × Discrete M} (f : A ⟶ A) :
    f = 𝟙 A :=
  Prod.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (Subsingleton.elim _ _)

private theorem laxConvProf_ext {A B : LaxConvProf.{v, w, u} E M}
    (hobj : ∀ X Y : M, A.objAt X Y = B.objAt X Y)
    (hε : HEq A.ε B.ε)
    (hμ : ∀ X Y X' Y' : M, HEq (A.μ X Y X' Y') (B.μ X Y X' Y')) :
    A = B := by
  rcases A with ⟨⟨FA, lA⟩⟩
  rcases B with ⟨⟨FB, lB⟩⟩
  have hF : FA = FB := CategoryTheory.Functor.ext
    (fun ⟨⟨⟨X⟩⟩, ⟨Y⟩⟩ ↦ hobj X Y)
    (fun _ _ f ↦ by
      obtain rfl := discreteProd_eq_of_hom' f
      obtain rfl := discreteProd_hom_eq_id' f
      simp)
  subst hF
  congr 2
  refine Functor.LaxMonoidal.ext (eq_of_heq hε) ?_
  funext ⟨⟨⟨X⟩⟩, ⟨Y⟩⟩ ⟨⟨⟨X'⟩⟩, ⟨Y'⟩⟩
  exact eq_of_heq (hμ X Y X' Y')

private theorem laxConvProf_mul_heq_of_eqToHom {P Q : LaxConvProf.{v, w, u} E M}
    (h : Q = P) (α : Q ⊗ Q ⟶ Q) (β : P ⊗ P ⟶ P)
    (heq : α = (eqToHom h ⊗ₘ eqToHom h) ≫ β ≫ eqToHom h.symm) :
    HEq α β := by
  subst h
  simp only [eqToHom_refl, tensorHom_id, id_whiskerRight,
    Category.id_comp, Category.comp_id] at heq
  subst heq
  rfl

private theorem laxConvProf_eqToHom_app_heq {A B : LaxConvProf.{v, w, u} E M}
    (h : A = B) (X Y : M) (c : ExtensionOrder E) (x : (A.objAt X Y).obj c) :
    HEq ((LaxConvProf.appAt (eqToHom h) X Y).app c x) x := by
  subst h; simp

private theorem mon_ext_of_heq {C : Type*} [Category* C] [MonoidalCategory C]
    {P Q : CategoryTheory.Mon C} (hX : P.X = Q.X)
    (hmul : HEq (MonObj.mul (X := P.X)) (MonObj.mul (X := Q.X))) : P = Q := by
  cases P
  cases Q
  dsimp only at hX hmul
  subst hX
  congr 1
  exact MonObj.ext _ _ (eq_of_heq hmul)

private theorem gradedMonOn_eqToHom_mapHom_heq {C₁ C₂ : GradedMonCatOn.{w, v, u} E M}
    (h : C₁ = C₂) (e : E) {X Y : M} (f : C₁.Hom e X Y) :
    HEq ((eqToHom h).mapHom e f) f := by
  subst h; simp

private theorem mon_eqToHom_app_heq
    {P₁ P₂ : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)} (h : P₁ = P₂)
    (X Y : M) (c : ExtensionOrder E) (x : (P₁.X.objAt X Y).obj c) :
    HEq ((LaxConvProf.appAt (eqToHom h).hom X Y).app c x) x := by
  subst h; simp

/-- Left roundtrip object identity (`arxivmain.tex` L1629). -/
theorem monToGradedMonOn_gradedMonOnToMon (C : GradedMonCatOn.{w, v, u} E M) :
    monToGradedMonOnFunctor.obj (gradedMonOnToMonFunctor.obj C) = C := by
  let C' := monToGradedMonOnFunctor.obj (gradedMonOnToMonFunctor.obj C)
  have hfib : C'.fiberCat = C.fiberCat := by
    funext a
    refine category_eq_of_heq rfl ?_ (heq_of_eq (by funext X Y Z f g; rfl))
    refine heq_of_eq (funext fun X ↦ ?_)
    exact C.regrade_id (E.zero_extLE a) X
  refine GradedMonCatOn.ext_of_heq hfib ?_ ?_
  · refine Function.hfunext rfl fun a a' ha ↦ Function.hfunext rfl fun b b' hb ↦ ?_
    cases eq_of_heq ha; cases eq_of_heq hb
    refine Function.hfunext rfl fun h h' _ ↦
      Function.hfunext rfl fun X X' hx ↦ Function.hfunext rfl fun Y Y' hy ↦ ?_
    cases eq_of_heq hx; cases eq_of_heq hy
    refine Function.hfunext (rfl : (C'.fiberCat a).Hom X Y = (C.fiberCat a).Hom X Y)
      fun f g hfg ↦ ?_
    cases eq_of_heq hfg
    rfl
  · refine Function.hfunext rfl fun a a' ha ↦ Function.hfunext rfl fun b b' hb ↦ ?_
    cases eq_of_heq ha; cases eq_of_heq hb
    refine Function.hfunext rfl fun hab hab' _ ↦
      Function.hfunext rfl fun X₁ X₁' hx₁ ↦ Function.hfunext rfl fun Y₁ Y₁' hy₁ ↦
        Function.hfunext rfl fun X₂ X₂' hx₂ ↦ Function.hfunext rfl fun Y₂ Y₂' hy₂ ↦ ?_
    cases eq_of_heq hx₁; cases eq_of_heq hy₁; cases eq_of_heq hx₂; cases eq_of_heq hy₂
    refine Function.hfunext (rfl : (C'.fiberCat a).Hom X₁ Y₁ = (C.fiberCat a).Hom X₁ Y₁)
      fun f f' hf ↦ Function.hfunext (rfl : (C'.fiberCat b).Hom X₂ Y₂ = (C.fiberCat b).Hom X₂ Y₂)
      fun g g' hg ↦ ?_
    cases eq_of_heq hf; cases eq_of_heq hg
    exact heq_of_eq (C.regrade_refl (C.tensorHom hab f g))

/-- Right roundtrip object identity (`arxivmain.tex` L1629–1630). -/
theorem gradedMonOnToMon_monToGradedMonOn
    (P : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) :
    gradedMonOnToMonFunctor.obj (monToGradedMonOnFunctor.obj P) = P := by
  let Q := gradedMonOnToMonFunctor.obj (monToGradedMonOnFunctor.obj P)
  have hobj : ∀ X Y : M, Q.X.objAt X Y = P.X.objAt X Y := fun X Y ↦ by
    refine ConvCopresheaf.ext (funext fun _ ↦ rfl) ?_
    refine Function.hfunext rfl fun a a' ha ↦ Function.hfunext rfl fun b b' hb ↦ ?_
    cases eq_of_heq ha; cases eq_of_heq hb
    refine Function.hfunext rfl fun f g hfg ↦ ?_
    cases eq_of_heq hfg
    refine heq_of_eq (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    rw [show f = homOfLE (leOfHom f) from rfl]
    rfl
  have hε : HEq Q.X.ε P.X.ε := by
    refine conv_hom_heq_of_eqToHom (hobj 1 1) Q.X.ε P.X.ε ?_
    ext c ⟨⟩
    have h1 : (eqToHom (hobj 1 1)).app c (Q.X.ε.app c PUnit.unit) = Q.X.ε.app c PUnit.unit :=
      eq_of_heq (LaxConvProf.convCopresheaf_eqToHom_app_heq (hobj 1 1) c _)
    have heqn : Q.X.ε.app c PUnit.unit = P.X.ε.app c PUnit.unit := by
      change monRegrade P (E.zero_extLE c.val) (monId P E.zero 1) = monLaxUnit P c.val
      rw [monId_nat, ← monId_eq_laxUnit]
    exact h1.trans heqn
  have hμ : ∀ X Y X' Y' : M, HEq (Q.X.μ X Y X' Y') (P.X.μ X Y X' Y') := fun X Y X' Y' ↦ by
    refine conv_tensor_hom_heq_of_eqToHom (hobj X Y) (hobj X' Y') (hobj (X * X') (Y * Y'))
      (Q.X.μ X Y X' Y') (P.X.μ X Y X' Y') ?_
    apply ConvCopresheaf.tensor_hom_ext
    intro a b c habc f g
    have h1 : (eqToHom (hobj X Y)).app a f = f :=
      eq_of_heq (LaxConvProf.convCopresheaf_eqToHom_app_heq (hobj X Y) a f)
    have h2 : (eqToHom (hobj X' Y')).app b g = g :=
      eq_of_heq (LaxConvProf.convCopresheaf_eqToHom_app_heq (hobj X' Y') b g)
    have happ : (Q.X.μ X Y X' Y').app c (convMk a b habc f g) =
        (P.X.μ X Y X' Y').app c (convMk a b habc f g) := by
      change monRegrade P habc.2 (monLaxTensor P (pcmAddExtLE.self habc.1) f g) =
        monLaxTensor P habc f g
      exact monLaxTensor_nat P (pcmAddExtLE.self habc.1) habc.2 f g
    have h3 : (eqToHom (hobj (X * X') (Y * Y')).symm).app c
          ((P.X.μ X Y X' Y').app c (convMk a b habc f g)) =
        (P.X.μ X Y X' Y').app c (convMk a b habc f g) :=
      eq_of_heq (LaxConvProf.convCopresheaf_eqToHom_app_heq
        (hobj (X * X') (Y * Y')).symm c _)
    have hR : ((eqToHom (hobj X Y) ⊗ₘ eqToHom (hobj X' Y')) ≫ P.X.μ X Y X' Y' ≫
          eqToHom (hobj (X * X') (Y * Y')).symm).app c (convMk a b habc f g) =
        (eqToHom (hobj (X * X') (Y * Y')).symm).app c
          ((P.X.μ X Y X' Y').app c (convMk a b habc
            ((eqToHom (hobj X Y)).app a f) ((eqToHom (hobj X' Y')).app b g))) := rfl
    rw [h1, h2, h3] at hR
    exact happ.trans hR.symm
  have hX : Q.X = P.X := laxConvProf_ext hobj hε hμ
  refine mon_ext_of_heq hX ?_
  refine laxConvProf_mul_heq_of_eqToHom hX (MonObj.mul (X := Q.X)) (MonObj.mul (X := P.X)) ?_
  apply LaxConvProf.hom_ext
  intro X Z c t
  rcases t with ⟨Y, f, g⟩
  have h1 : (LaxConvProf.appAt (eqToHom hX) X Y).app c f = f :=
    eq_of_heq (laxConvProf_eqToHom_app_heq hX X Y c f)
  have h2 : (LaxConvProf.appAt (eqToHom hX) Y Z).app c g = g :=
    eq_of_heq (laxConvProf_eqToHom_app_heq hX Y Z c g)
  have hq : (LaxConvProf.appAt (MonObj.mul (X := Q.X)) X Z).app c
        (⟨Y, f, g⟩ : ((LaxConvProf.compProf Q.X Q.X).objAt X Z).obj c) =
      (LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).app c ⟨Y, f, g⟩ := rfl
  have hR : ((LaxConvProf.appAt ((eqToHom hX ⊗ₘ eqToHom hX) ≫
        MonObj.mul (X := P.X) ≫ eqToHom hX.symm) X Z).app c)
        (⟨Y, f, g⟩ : ((LaxConvProf.compProf Q.X Q.X).objAt X Z).obj c) =
      (LaxConvProf.appAt (eqToHom hX.symm) X Z).app c
        ((LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).app c
          ⟨Y, (LaxConvProf.appAt (eqToHom hX) X Y).app c f,
            (LaxConvProf.appAt (eqToHom hX) Y Z).app c g⟩) := rfl
  have h3 : (LaxConvProf.appAt (eqToHom hX.symm) X Z).app c
        ((LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).app c ⟨Y, f, g⟩) =
      (LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).app c ⟨Y, f, g⟩ :=
    eq_of_heq (laxConvProf_eqToHom_app_heq hX.symm X Z c _)
  change (LaxConvProf.appAt (MonObj.mul (X := Q.X)) X Z).app c _ = _
  rw [hq, hR]
  change (LaxConvProf.appAt (MonObj.mul (X := P.X)) X Z).app c ⟨Y, f, g⟩ = _
  rw [h1, h2, h3]

private theorem monToGradedMonOn_gradedMonOnToMon_map
    {C D : GradedMonCatOn.{w, v, u} E M} (F : C ⟶ D) :
    (gradedMonOnToMonFunctor ⋙ monToGradedMonOnFunctor).map F =
      eqToHom (monToGradedMonOn_gradedMonOnToMon C) ≫ F ≫
        eqToHom (monToGradedMonOn_gradedMonOnToMon D).symm := by
  let hC := monToGradedMonOn_gradedMonOnToMon C
  let hD := monToGradedMonOn_gradedMonOnToMon D
  apply GradedMonCatOnHom.ext
  intro e X Y f
  rw [GradedMonCatOn.comp_mapHom, GradedMonCatOn.comp_mapHom]
  have h1 : (eqToHom hC).mapHom e f = f :=
    eq_of_heq (gradedMonOn_eqToHom_mapHom_heq hC e f)
  have h2 : (eqToHom hD.symm).mapHom e (F.mapHom e f) = F.mapHom e f :=
    eq_of_heq (gradedMonOn_eqToHom_mapHom_heq hD.symm e (F.mapHom e f))
  change F.mapHom e f = (eqToHom hD.symm).mapHom e (F.mapHom e ((eqToHom hC).mapHom e f))
  rw [h1, h2]

private theorem gradedMonOnToMon_monToGradedMonOn_map
    {P Q : CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)} (α : P ⟶ Q) :
    (monToGradedMonOnFunctor ⋙ gradedMonOnToMonFunctor).map α =
      eqToHom (gradedMonOnToMon_monToGradedMonOn P) ≫ α ≫
        eqToHom (gradedMonOnToMon_monToGradedMonOn Q).symm := by
  let hP := gradedMonOnToMon_monToGradedMonOn P
  let hQ := gradedMonOnToMon_monToGradedMonOn Q
  apply CategoryTheory.Mon.Hom.ext'
  apply LaxConvProf.hom_ext
  intro X Y c x
  rw [CategoryTheory.Mon.comp_hom', CategoryTheory.Mon.comp_hom',
    LaxConvProf.comp_appAt, LaxConvProf.comp_appAt,
    ConvCopresheaf.comp_app, ConvCopresheaf.comp_app]
  have h1 : (LaxConvProf.appAt (eqToHom hP).hom X Y).app c x = x :=
    eq_of_heq (mon_eqToHom_app_heq hP X Y c x)
  have h2 : (LaxConvProf.appAt (eqToHom hQ.symm).hom X Y).app c
        ((LaxConvProf.appAt α.hom X Y).app c x) =
      (LaxConvProf.appAt α.hom X Y).app c x :=
    eq_of_heq (mon_eqToHom_app_heq hQ.symm X Y c _)
  change (LaxConvProf.appAt α.hom X Y).app c x =
    (LaxConvProf.appAt (eqToHom hQ.symm).hom X Y).app c
      ((LaxConvProf.appAt α.hom X Y).app c ((LaxConvProf.appAt (eqToHom hP).hom X Y).app c x))
  rw [h1, h2]

/-- Equivalence of categories `GradedMonCatOn E M ≌ Mon (LaxConvProf E M)`
(Theorem `\label{egradismon}`, `arxivmain.tex` L1569–1630). -/
noncomputable def gradedMonOnCatEquivMonLaxConvProf :
    GradedMonCatOn.{w, v, u} E M ≌ CategoryTheory.Mon (LaxConvProf.{v, w, u} E M) where
  functor := gradedMonOnToMonFunctor
  inverse := monToGradedMonOnFunctor
  unitIso := NatIso.ofComponents (fun C ↦ eqToIso (monToGradedMonOn_gradedMonOnToMon C).symm)
    fun {C D} F ↦ by
      change F ≫ eqToHom (monToGradedMonOn_gradedMonOnToMon D).symm =
        eqToHom (monToGradedMonOn_gradedMonOnToMon C).symm ≫
          (gradedMonOnToMonFunctor ⋙ monToGradedMonOnFunctor).map F
      rw [monToGradedMonOn_gradedMonOnToMon_map F, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
  counitIso := NatIso.ofComponents (fun P ↦ eqToIso (gradedMonOnToMon_monToGradedMonOn P))
    fun {P Q} α ↦ by
      change (monToGradedMonOnFunctor ⋙ gradedMonOnToMonFunctor).map α ≫
          eqToHom (gradedMonOnToMon_monToGradedMonOn Q) =
        eqToHom (gradedMonOnToMon_monToGradedMonOn P) ≫ α
      rw [gradedMonOnToMon_monToGradedMonOn_map α, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp C := by
    change gradedMonOnToMonFunctor.map (eqToHom (monToGradedMonOn_gradedMonOnToMon C).symm) ≫
        eqToHom (gradedMonOnToMon_monToGradedMonOn (gradedMonOnToMonFunctor.obj C)) =
      𝟙 (gradedMonOnToMonFunctor.obj C)
    rw [eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Object-level bijection `GradedMonCatOn E M ≃ Mon (LaxConvProf E M)`
(Theorem `\label{egradismon}`). -/
noncomputable def gradedMonOnEquivMonLaxConvProf :
    GradedMonCatOn.{w, v, u} E M ≃ CategoryTheory.Mon (LaxConvProf.{v, w, u} E M) where
  toFun := gradedMonOnToMonFunctor.obj
  invFun := monToGradedMonOnFunctor.obj
  left_inv := monToGradedMonOn_gradedMonOnToMon
  right_inv := gradedMonOnToMon_monToGradedMonOn

/-- Strict isomorphism of categories in `Cat` between `GradedMonCatOn E M` and
`Mon (LaxConvProf E M)` (Theorem `\label{egradismon}`, `arxivmain.tex` L1569–1630). -/
noncomputable def gradedMonOnIsoMonLaxConvProf :
    Cat.of (GradedMonCatOn.{w, v, u} E M) ≅
      Cat.of (CategoryTheory.Mon (LaxConvProf.{v, w, u} E M)) where
  hom := gradedMonOnToMonFunctor.toCatHom
  inv := monToGradedMonOnFunctor.toCatHom
  hom_inv_id := by
    ext : 1
    exact CategoryTheory.Functor.ext monToGradedMonOn_gradedMonOnToMon
      fun _ _ F ↦ monToGradedMonOn_gradedMonOnToMon_map F
  inv_hom_id := by
    ext : 1
    exact CategoryTheory.Functor.ext gradedMonOnToMon_monToGradedMonOn
      fun _ _ α ↦ gradedMonOnToMon_monToGradedMonOn_map α

end Equivalence

/-! ### Concrete non-degenerate witnesses in `Mon (LaxConvProf pcmTwo _)` -/

section ConcreteWitness

/-- Object monoid carrier extracted from `finBoolStateTwoGradMonCat`. -/
@[expose]
noncomputable def FinBoolStateObj : Type :=
  finBoolStateTwoGradMonCat.toGradedMonCat.Obj

/-- Monoid instance on `FinBoolStateObj` from `finBoolStateTwoGradMonCat.toGradedMonCat.objMonoid`.
-/
@[instance_reducible]
noncomputable instance instMonoidFinBoolStateObj : Monoid FinBoolStateObj :=
  finBoolStateTwoGradMonCat.toGradedMonCat.objMonoid

/-- Fixed-object-monoid `pcmTwo`-graded monoidal category on `FinBoolStateObj` extracted from
`finBoolStateTwoGradMonCat`. -/
@[expose]
noncomputable def finBoolStateTwoGradMonOn : GradedMonCatOn.{0, 0, 0} pcmTwo.{0} FinBoolStateObj :=
  let C := finBoolStateTwoGradMonCat.toGradedMonCat
  { fiberCat := C.fiberCat
    regrade := C.regrade
    regrade_id := C.regrade_id
    regrade_comp := C.regrade_comp
    tensorHom := C.tensorHom
    regrade_refl := C.regrade_refl
    regrade_regrade := C.regrade_regrade
    regrade_tensorHom := C.regrade_tensorHom
    tensorHom_unit_right := C.tensorHom_unit_right
    tensorHom_unit_left := C.tensorHom_unit_left
    tensorHom_assoc := C.tensorHom_assoc
    tensorHom_idZero := C.tensorHom_idZero
    tensorHom_comp := C.tensorHom_comp }

@[simp]
theorem finBoolStateTwoGradMonOn_toGradedMonCat :
    finBoolStateTwoGradMonOn.toGradedMonCat = finBoolStateTwoGradMonCat.toGradedMonCat := rfl

/-- Concrete non-degenerate monoid object in `(LaxConvProf pcmTwo FinBoolStateObj, ∘, L)`
corresponding to `finBoolStateTwoGradMonOn` under Theorem `\label{egradismon}`. -/
@[expose]
noncomputable def finBoolStateMon :
    CategoryTheory.Mon (LaxConvProf.{0, 0, 0} pcmTwo.{0} FinBoolStateObj) :=
  gradedMonOnToMonFunctor.obj finBoolStateTwoGradMonOn

/-- Verification that `finBoolStateMon` has genuinely non-central grade-`1` endomorphisms on `1`,
a non-surjective grade-`0 → 1` regrading, and genuine partiality `¬ pcmTwo.Orth 1 1`. -/
theorem finBoolStateMon_nondegenerate :
    (∃ f : monHomSet finBoolStateMon pcmTwoOne.{0} 1 1,
      ¬ ((monToGradedMonOn finBoolStateMon).toGradedMonCat.fiberStrictPremonCat
          pcmTwoOne.{0}).IsCentral f) ∧
      (∃ f : monHomSet finBoolStateMon pcmTwoOne.{0} 1 1,
        ∀ g : monHomSet finBoolStateMon pcmTwoZero.{0} 1 1,
          monRegrade finBoolStateMon (pcmTwo.zero_extLE pcmTwoOne.{0}) g ≠ f) ∧
      ¬ pcmTwo.{0}.Orth pcmTwoOne.{0} pcmTwoOne.{0} := by
  have hrt : monToGradedMonOn finBoolStateMon = finBoolStateTwoGradMonOn :=
    monToGradedMonOn_gradedMonOnToMon finBoolStateTwoGradMonOn
  have hcat : (monToGradedMonOn finBoolStateMon).toGradedMonCat =
      finBoolStateTwoGradMonCat.toGradedMonCat := by
    rw [hrt, finBoolStateTwoGradMonOn_toGradedMonCat]
  have hsp : (monToGradedMonOn finBoolStateMon).toGradedMonCat.fiberStrictPremonCat pcmTwoOne.{0} =
      finBoolStateTwoGradMonCat.toGradedMonCat.fiberStrictPremonCat pcmTwoOne.{0} :=
    congrArg (fun C ↦ C.fiberStrictPremonCat pcmTwoOne.{0}) hcat
  have hc_congr : ∀ {P Q : StrictPremonCat.{0, 0}} (hPQ : P = Q) {X Y : P.Obj}
      (u : P.str.Hom X Y) {X' Y' : Q.Obj} (u' : Q.str.Hom X' Y'),
      HEq X X' → HEq Y Y' → HEq u u' → P.IsCentral u → Q.IsCentral u' := by
    intro P Q hPQ X Y u X' Y' u' hX hY hu hc
    subst hPQ; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hu; exact hc
  rcases finBoolStateTwoGradMonCat_nondegenerate with ⟨⟨f₀, hf₀⟩, _⟩
  let f : monHomSet finBoolStateMon pcmTwoOne.{0} 1 1 := f₀
  have hf : ¬ ((monToGradedMonOn finBoolStateMon).toGradedMonCat.fiberStrictPremonCat
      pcmTwoOne.{0}).IsCentral f := by
    intro hc
    apply hf₀
    exact hc_congr hsp f f₀ HEq.rfl HEq.rfl HEq.rfl hc
  refine ⟨⟨f, hf⟩, ⟨f, fun g hg ↦ hf ?_⟩, by simp⟩
  have hg' : (monToGradedMonOn finBoolStateMon).toGradedMonCat.regrade
      (pcmTwo.zero_extLE pcmTwoOne.{0}) g = f := hg
  rw [← hg']
  exact (monToGradedMonOn finBoolStateMon).toGradedMonCat.regrade_zero_isCentral pcmTwoOne.{0} g

private theorem pcmTwo_not_extLE_one_zero' :
    ¬ pcmTwo.{0}.extLE pcmTwoOne.{0} pcmTwoZero.{0} := by
  intro h
  rcases (pcmTwo_extLE_iff pcmTwoOne.{0} pcmTwoZero.{0}).mp h with h0 | h0 <;>
    exact Bool.noConfusion (congrArg ULift.down h0)

private theorem pcmTwo_not_orth_one_one' : ¬ pcmTwo.{0}.Orth pcmTwoOne.{0} pcmTwoOne.{0} := by
  simp

@[instance_reducible]
private def boolStateNatFiberCat (a : pcmTwo.{0}) : Category.{0} ℕ :=
  match a with
  | ⟨false⟩ =>
    { Hom := fun m n ↦ PLift (m = n)
      id := fun _ ↦ PLift.up rfl
      comp := fun f g ↦ PLift.up (f.down.trans g.down) }
  | ⟨true⟩ =>
    { Hom := fun m n ↦ PLift (m = n) × (Bool → Bool)
      id := fun _ ↦ (PLift.up rfl, _root_.id)
      comp := fun f g ↦ (PLift.up (f.1.down.trans g.1.down), g.2 ∘ f.2) }

private theorem plift_heq_of_eq {p q : Prop} (hp : p = q) (u : PLift p) (v : PLift q) :
    HEq u v := by
  subst hp; cases u; cases v; rfl

private theorem plift_prod_heq_of_eq {p q : Prop} (hp : p = q) (u : PLift p) (v : PLift q)
    (φ : Bool → Bool) : HEq (u, φ) (v, φ) := by
  subst hp; cases u; cases v; rfl

/-- Direct transparent `pcmTwo`-graded monoidal category on `(ℕ, *, 1)` with trivial grade-`0`
morphisms and `Bool`-state transformers at grade `1`. -/
def boolStateNatTwoGradMonOn : GradedMonCatOn.{0, 0, 0} pcmTwo.{0} ℕ where
  fiberCat := boolStateNatFiberCat
  regrade := fun {a b} h {_ _} f ↦
    match a, b with
    | ⟨false⟩, ⟨false⟩ => f
    | ⟨false⟩, ⟨true⟩ => (f, _root_.id)
    | ⟨true⟩, ⟨false⟩ => False.elim (pcmTwo_not_extLE_one_zero' h)
    | ⟨true⟩, ⟨true⟩ => f
  regrade_id := fun {a b} h _ ↦ by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · rfl
    · rfl
    · exact False.elim (pcmTwo_not_extLE_one_zero' h)
    · rfl
  regrade_comp := fun {a b} h {_ _ _} _ _ ↦ by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · rfl
    · rfl
    · exact False.elim (pcmTwo_not_extLE_one_zero' h)
    · rfl
  tensorHom := fun {a b} hab {_ _ _ _} f g ↦
    match a, b with
    | ⟨false⟩, ⟨false⟩ => ⟨congrArg₂ (· * ·) f.down g.down⟩
    | ⟨false⟩, ⟨true⟩ => (⟨congrArg₂ (· * ·) f.down g.1.down⟩, g.2)
    | ⟨true⟩, ⟨false⟩ => (⟨congrArg₂ (· * ·) f.1.down g.down⟩, f.2)
    | ⟨true⟩, ⟨true⟩ => False.elim (pcmTwo_not_orth_one_one' hab)
  regrade_refl := fun {a} {_ _} _ ↦ by rcases a with ⟨_ | _⟩ <;> rfl
  regrade_regrade := fun {a b c} hab hbc {_ _} _ ↦ by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    · rfl
    · rfl
    · exact False.elim (pcmTwo_not_extLE_one_zero' hbc)
    · rfl
    · exact False.elim (pcmTwo_not_extLE_one_zero' hab)
    · exact False.elim (pcmTwo_not_extLE_one_zero' hab)
    · exact False.elim (pcmTwo_not_extLE_one_zero' hbc)
    · rfl
  regrade_tensorHom := fun {a b c d} hab hcd hac hbd {_ _ _ _} _ _ ↦ by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      rcases c with ⟨_ | _⟩ <;> rcases d with ⟨_ | _⟩
    all_goals first
      | rfl
      | exact False.elim (pcmTwo_not_extLE_one_zero' hac)
      | exact False.elim (pcmTwo_not_extLE_one_zero' hbd)
      | exact False.elim (pcmTwo_not_orth_one_one' hab)
      | exact False.elim (pcmTwo_not_orth_one_one' hcd)
  tensorHom_unit_right := fun {a} {X Y} f ↦ by
    rcases a with ⟨_ | _⟩
    · exact plift_heq_of_eq (congrArg₂ (· = ·) (Nat.mul_one X) (Nat.mul_one Y)) _ _
    · exact plift_prod_heq_of_eq (congrArg₂ (· = ·) (Nat.mul_one X) (Nat.mul_one Y)) _ f.1 f.2
  tensorHom_unit_left := fun {a} {X Y} f ↦ by
    rcases a with ⟨_ | _⟩
    · exact plift_heq_of_eq (congrArg₂ (· = ·) (Nat.one_mul X) (Nat.one_mul Y)) _ _
    · exact plift_prod_heq_of_eq (congrArg₂ (· = ·) (Nat.one_mul X) (Nat.one_mul Y)) _ f.1 f.2
  tensorHom_assoc := fun {a b c} hab hab_c {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h ↦ by
    have heq := congrArg₂ (· = ·) (Nat.mul_assoc X₁ X₂ X₃) (Nat.mul_assoc Y₁ Y₂ Y₃)
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    · exact plift_heq_of_eq heq _ _
    · exact plift_prod_heq_of_eq heq _ _ h.2
    · exact plift_prod_heq_of_eq heq _ _ g.2
    · exact False.elim (pcmTwo_not_orth_one_one' hab_c)
    · exact plift_prod_heq_of_eq heq _ _ f.2
    · exact False.elim (pcmTwo_not_orth_one_one' hab_c)
    · exact False.elim (pcmTwo_not_orth_one_one' hab)
    · exact False.elim (pcmTwo_not_orth_one_one' hab)
  tensorHom_idZero _ _ := HEq.rfl
  tensorHom_comp := fun {a b} hab {_ _ _ _ _ _} _ _ _ _ ↦ by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · rfl
    · rfl
    · rfl
    · exact False.elim (pcmTwo_not_orth_one_one' hab)

/-- Concrete non-degenerate monoid object in `(LaxConvProf pcmTwo ℕ, ∘, L)` on `(ℕ, *, 1)`. -/
@[expose]
noncomputable def boolStateNatMon : CategoryTheory.Mon (LaxConvProf.{0, 0, 0} pcmTwo.{0} ℕ) :=
  gradedMonOnToMonFunctor.obj boolStateNatTwoGradMonOn

/-- Verification that `boolStateNatMon` has distinct objects `(0 : ℕ) ≠ 1`, a genuinely
non-central grade-`1` endomorphism `(⟨rfl⟩, fun _ ↦ true)` on `1`, a non-surjective grade-`0 → 1`
regrading, and genuine partiality `¬ pcmTwo.Orth 1 1`. -/
theorem boolStateNatMon_nondegenerate :
    (0 : ℕ) ≠ (1 : ℕ) ∧
      (∃ f : monHomSet boolStateNatMon pcmTwoOne.{0} 1 1,
        ¬ ((monToGradedMonOn boolStateNatMon).toGradedMonCat.fiberStrictPremonCat
            pcmTwoOne.{0}).IsCentral f) ∧
      (∃ f : monHomSet boolStateNatMon pcmTwoOne.{0} 1 1,
        ∀ g : monHomSet boolStateNatMon pcmTwoZero.{0} 1 1,
          monRegrade boolStateNatMon (pcmTwo.zero_extLE pcmTwoOne.{0}) g ≠ f) ∧
      ¬ pcmTwo.{0}.Orth pcmTwoOne.{0} pcmTwoOne.{0} := by
  let f : monHomSet boolStateNatMon pcmTwoOne.{0} 1 1 := (PLift.up rfl, fun _ ↦ true)
  let g : monHomSet boolStateNatMon pcmTwoOne.{0} 1 1 := (PLift.up rfl, fun _ ↦ false)
  have hf : ¬ ((monToGradedMonOn boolStateNatMon).toGradedMonCat.fiberStrictPremonCat
      pcmTwoOne.{0}).IsCentral f := by
    intro hc
    have hinter := hc.central_left g
    have happ := congrArg (fun x ↦ x.2 true) hinter
    change true = false at happ
    cases happ
  refine ⟨Nat.zero_ne_one, ⟨f, hf⟩, ⟨f, fun u hu ↦ ?_⟩, pcmTwo_not_orth_one_one'⟩
  have h1 : (monRegrade boolStateNatMon (pcmTwo.zero_extLE pcmTwoOne.{0}) u).2 false = true := by
    rw [hu]
  change _root_.id false = true at h1
  cases h1

end ConcreteWitness

end Papers.arxiv_2603_16375

end
