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

public import «Papers».arxiv_2603_16375.EffectfulCoreflection

/-!
# Symmetric PCM-Graded Monoidal Categories

Formalization of Section 4.1 (symmetric graded monoidal categories) and Appendix B.2 of Matthew
Earnshaw, Chad Nester, and Mario Román, *Monoidal categories graded by partial commutative
monoids* (`arXiv:2603.16375`, v1), under standard Lean axioms.

## Main declarations

* `SymGradedMonCat`, `SymGradedMonCat.ext_of_heq`, `SymGradedMonCat.zeroSymStrictMonCat`:
  symmetric `E`-graded monoidal categories, heterogeneous extensionality, and the symmetric strict
  monoidal fiber at grade `0`.
* `SymGradedMonCat.symStrictMonCatOfIdempotent`, `SymGradedMonCat.ofSymStrictMonCat`: symmetric
  strict monoidal fiber at any idempotent grade `e` (Example `sym1`) and constant symmetric
  gradings.
* `SymGradedMonCat.fiberSymStrictPremonCat`, `SymGradedMonCat.toSymStrictEffectfulCat`: symmetric
  strict premonoidal fiber `C_a` (Lemma `symtop`) and induced symmetric strict effectful category
  `(-)_0^a : C_0 → C_a` (Proposition `symeff`).
* `SymGradedMonHom`, `SymEGradMonCat`, `SymEGradMonHom`, `instCategorySymEGradMonCat`: morphisms
  of symmetric graded monoidal categories and the fixed-base category `E-SymGradMon`.
* `pullbackSymGradedMonCat`, `pullbackSymEGradMonFunctor`, `oneSymGradMonEquivSymStrictMonCat`:
  reindexing along PCM homomorphisms and the equivalence `1-SymGradMon ≌ SymStrictMonCat`.
* `SymGradMonTop`, `SymGradMonTopHom`, `instCategorySymGradMonTop`: top-graded symmetric monoidal
  categories `SymGradMonTop`.

## Source correspondence

* `SymGradedMonCat`: Definition (`arxivmain.tex` L1277–1280).
* `SymGradedMonCat.symStrictMonCatOfIdempotent`, `SymGradedMonCat.ofSymStrictMonCat`: Example
  `\label{sym1}` (`arxivmain.tex` L1282–1284).
* `SymGradedMonCat.fiberSymStrictPremonCat`: Lemma `\label{symtop}` (`arxivmain.tex` L1286–1291)
  and Appendix B.2 (`arxivmain.tex` L1858–1888).
* `SymGradedMonCat.toSymStrictEffectfulCat`: Proposition `\label{symeff}` (`arxivmain.tex`
  L1293–1298).
* `SymGradedMonHom`, `SymEGradMonCat`, `SymEGradMonHom`: Definition (`arxivmain.tex` L1300–1302).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16375

open CategoryTheory

universe w v u

/-! ### Symmetric PCM-graded monoidal categories (Section 4.1 & Appendix B.2) -/

/-- A symmetric `E`-graded monoidal category: an `E`-graded monoidal category whose grade-`0`
fiber `C_0` carries a symmetric strict monoidal braiding `σ_{X, Y}` satisfying the graded
braiding-interchange law `(f ⊗ g) ≫ (σ_{Y, Y'})_0^{a ⊕ b} = (σ_{X, X'})_0^{a ⊕ b} ≫ (g ⊗ f)`
(`arxivmain.tex` L1277–1280). -/
structure SymGradedMonCat (E : PartialCommMonoid.{w}) : Type (max w u v + 1) extends
    GradedMonCat.{w, v, u} E where
  /-- Grade-`0` braiding `σ_{X, Y} : X ⊗ Y ⟶ Y ⊗ X`. -/
  braiding (X Y : Obj) : (fiberCat E.zero).Hom (tensorObj X Y) (tensorObj Y X)
  /-- Naturality of the grade-`0` braiding in `C_0`. -/
  braiding_naturality : ∀ {X₁ X₂ Y₁ Y₂ : Obj}
    (f : (fiberCat E.zero).Hom X₁ X₂) (g : (fiberCat E.zero).Hom Y₁ Y₂),
    (fiberCat E.zero).comp (toGradedMonCat.zeroStrictMonCat.tensorHom f g) (braiding X₂ Y₂) =
      (fiberCat E.zero).comp (braiding X₁ Y₁) (toGradedMonCat.zeroStrictMonCat.tensorHom g f)
  /-- Symmetry axiom `σ_{X, Y} ≫ σ_{Y, X} = id_{X ⊗ Y}` in `C_0`. -/
  braiding_symm (X Y : Obj) :
    (fiberCat E.zero).comp (braiding X Y) (braiding Y X) = (fiberCat E.zero).id (tensorObj X Y)
  /-- Hexagon axiom `(σ_{X, Y} ⊗ id_Z) ≫ (id_Y ⊗ σ_{X, Z}) ≍ σ_{X, Y ⊗ Z}` in `C_0`. -/
  braiding_assoc (X Y Z : Obj) :
    let _ := fiberCat E.zero
    HEq ((fiberCat E.zero).comp
      (toGradedMonCat.zeroStrictMonCat.tensorHom (braiding X Y) ((fiberCat E.zero).id Z))
      ((fiberCat E.zero).comp (eqToHom (tensor_assoc Y X Z))
        (toGradedMonCat.zeroStrictMonCat.tensorHom ((fiberCat E.zero).id Y) (braiding X Z))))
      (braiding X (tensorObj Y Z))
  /-- Unit axiom `σ_{X, I} ≍ id_X` in `C_0`. -/
  braiding_unit (X : Obj) : HEq (braiding X tensorUnit) ((fiberCat E.zero).id X)
  /-- Graded braiding-interchange law for all orthogonal grades `a ⊥ b`. -/
  braiding_interchange : ∀ {a b : E} (hab : E.Orth a b) {X Y X' Y' : Obj}
    (f : (fiberCat a).Hom X Y) (g : (fiberCat b).Hom X' Y'),
    (fiberCat (E.add hab)).comp (tensorHom hab f g)
      (regrade (E.zero_extLE (E.add hab)) (braiding Y Y')) =
    (fiberCat (E.add hab)).comp
      (regrade (E.zero_extLE (E.add hab)) (braiding X X'))
      (toGradedMonCat.castGrade (E.add_comm_eq hab).symm (tensorHom (E.orth_comm hab) g f))

/-- Extensionality for `SymStrictEffectfulCat` from equality of underlying
`StrictEffectfulCat`s and heterogeneous equality of pure and effectful braidings. -/
theorem SymStrictEffectfulCat.ext_of_heq {C D : SymStrictEffectfulCat.{v, u}}
    (hto : C.toStrictEffectfulCat = D.toStrictEffectfulCat)
    (hbraiding : HEq C.braiding D.braiding)
    (heffBraiding : HEq C.effBraiding D.effBraiding) : C = D := by
  cases C; cases D; dsimp only at hto; subst hto
  cases eq_of_heq hbraiding; cases eq_of_heq heffBraiding; rfl

namespace SymGradedMonCat

variable {E : PartialCommMonoid.{w}}

/-- Extensionality for `SymGradedMonCat E` from equality of underlying `GradedMonCat`s and
heterogeneous equality of braidings. -/
theorem ext_of_heq {C D : SymGradedMonCat.{w, v, u} E}
    (hto : C.toGradedMonCat = D.toGradedMonCat)
    (hbraiding : HEq C.braiding D.braiding) : C = D := by
  cases C; cases D; dsimp only at hto; subst hto; cases eq_of_heq hbraiding; rfl

/-- The grade-`0` fiber `C_0` as a symmetric strict monoidal category. -/
@[expose]
def zeroSymStrictMonCat (C : SymGradedMonCat.{w, v, u} E) : SymStrictMonCat.{v, u} where
  toStrictMonCat := C.toGradedMonCat.zeroStrictMonCat
  braiding := C.braiding
  braiding_naturality := C.braiding_naturality
  braiding_symm := C.braiding_symm
  braiding_assoc := C.braiding_assoc
  braiding_unit := C.braiding_unit

@[simp]
theorem zeroSymStrictMonCat_toStrictMonCat (C : SymGradedMonCat.{w, v, u} E) :
    C.zeroSymStrictMonCat.toStrictMonCat = C.toGradedMonCat.zeroStrictMonCat := rfl

@[simp]
theorem zeroSymStrictMonCat_braiding (C : SymGradedMonCat.{w, v, u} E) (X Y : C.Obj) :
    C.zeroSymStrictMonCat.braiding X Y = C.braiding X Y := rfl

theorem regrade_braiding_symm (C : SymGradedMonCat.{w, v, u} E) (a : E) (X Y : C.Obj) :
    (C.fiberCat a).comp
        (C.regrade (E.zero_extLE a) (C.braiding X Y))
        (C.regrade (E.zero_extLE a) (C.braiding Y X)) =
      (C.fiberCat a).id (C.tensorObj X Y) := by
  rw [← C.regrade_comp (E.zero_extLE a), C.braiding_symm X Y, C.regrade_id]

theorem regrade_braiding_unit (C : SymGradedMonCat.{w, v, u} E) (a : E) (X : C.Obj) :
    HEq (C.regrade (E.zero_extLE a) (C.braiding X C.tensorUnit)) ((C.fiberCat a).id X) := by
  rw [C.toGradedMonCat.id_eq_regrade_idZero a X]
  exact C.toGradedMonCat.regrade_heq rfl rfl (C.tensor_unit X) (C.unit_tensor X)
    (E.zero_extLE a) (E.zero_extLE a) (C.braiding_unit X)

theorem regrade_braiding_assoc_core (C : SymGradedMonCat.{w, v, u} E) (a : E) (X Y Z : C.Obj) :
    HEq ((C.fiberCat a).comp
        (C.regrade (E.zero_extLE a)
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.braiding X Y) (C.idZero Z)))
        ((C.fiberCat a).comp (C.toGradedMonCat.eqToHomGrade a (C.tensor_assoc Y X Z))
          (C.regrade (E.zero_extLE a)
            (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.idZero Y) (C.braiding X Z)))))
      (C.regrade (E.zero_extLE a) (C.braiding X (C.tensorObj Y Z))) := by
  have hre : (C.fiberCat a).comp
        (C.regrade (E.zero_extLE a)
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.braiding X Y) (C.idZero Z)))
        ((C.fiberCat a).comp (C.toGradedMonCat.eqToHomGrade a (C.tensor_assoc Y X Z))
          (C.regrade (E.zero_extLE a)
            (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.idZero Y) (C.braiding X Z)))) =
      C.regrade (E.zero_extLE a) ((C.fiberCat E.zero).comp
        (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.braiding X Y) (C.idZero Z))
        ((C.fiberCat E.zero).comp (C.toGradedMonCat.eqToHomGrade E.zero (C.tensor_assoc Y X Z))
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.idZero Y) (C.braiding X Z)))) := by
    dsimp only [GradedMonCat.zeroStrictMonCat, GradedMonCat.strictMonCatOfIdempotent]
    rw [C.regrade_comp, C.regrade_comp, C.toGradedMonCat.regrade_eqToHomGrade]
  exact (heq_of_eq hre).trans
    (C.toGradedMonCat.regrade_heq rfl rfl (C.tensor_assoc X Y Z) (C.tensor_assoc Y Z X).symm
      (E.zero_extLE a) (E.zero_extLE a) (C.braiding_assoc X Y Z))

theorem regrade_zeroTensorHom (C : SymGradedMonCat.{w, v, u} E)
    {a b c : E} (h00 : E.Orth E.zero E.zero) (hbc : E.Orth b c)
    (hb : E.extLE E.zero b) (hc : E.extLE E.zero c) (hsum : E.add hbc = a)
    {X Y X' Y' : C.Obj} (f : C.Hom E.zero X Y) (g : C.Hom E.zero X' Y') :
    C.toGradedMonCat.castGrade hsum (C.tensorHom hbc (C.regrade hb f) (C.regrade hc g)) =
      C.regrade (E.zero_extLE a) (C.toGradedMonCat.zeroStrictMonCat.tensorHom f g) := by
  refine eq_of_heq ((C.toGradedMonCat.castGrade_heq hsum _).trans ?_)
  refine (heq_of_eq (C.regrade_tensorHom h00 hbc hb hc f g).symm).trans ?_
  dsimp only [GradedMonCat.zeroStrictMonCat, GradedMonCat.strictMonCatOfIdempotent]
  rw [C.toGradedMonCat.regrade_castGrade]
  exact C.toGradedMonCat.regrade_heq rfl hsum rfl rfl _ _
    (C.toGradedMonCat.tensorHom_heq rfl rfl rfl rfl rfl rfl h00 (E.orth_zero E.zero)
      HEq.rfl HEq.rfl)

/-- Example `sym1` (`arxivmain.tex` L1282–1284): for any idempotent grade `e : E`
(`e ⊕ e = some e`), the fiber category `C_e` is symmetric strict monoidal with braiding
`(σ_{X, Y})_0^e`. -/
@[expose]
def symStrictMonCatOfIdempotent (C : SymGradedMonCat.{w, v, u} E)
    (e : E) (he : E.add? e e = some e) : SymStrictMonCat.{v, u} where
  toStrictMonCat := C.toGradedMonCat.strictMonCatOfIdempotent e he
  braiding X Y := C.regrade (E.zero_extLE e) (C.braiding X Y)
  braiding_naturality {X₁ X₂ Y₁ Y₂} f g := by
    let hee : E.Orth e e := (E.orth_iff e e).mpr ⟨e, he⟩
    have hint := congrArg (C.toGradedMonCat.castGrade (E.add_eq_of_add?_eq_some he))
      (C.braiding_interchange hee f g)
    rw [GradedMonCat.castGrade_comp, GradedMonCat.castGrade_regrade,
      GradedMonCat.castGrade_comp, GradedMonCat.castGrade_regrade,
      GradedMonCat.castGrade_castGrade] at hint
    change (C.fiberCat e).comp
        (C.toGradedMonCat.castGrade (E.add_eq_of_add?_eq_some he) (C.tensorHom hee f g))
        (C.regrade (E.zero_extLE e) (C.braiding X₂ Y₂)) =
      (C.fiberCat e).comp
        (C.regrade (E.zero_extLE e) (C.braiding X₁ Y₁))
        (C.toGradedMonCat.castGrade (E.add_eq_of_add?_eq_some he) (C.tensorHom hee g f))
    exact hint
  braiding_symm := C.regrade_braiding_symm e
  braiding_assoc X Y Z := by
    let hee : E.Orth e e := (E.orth_iff e e).mpr ⟨e, he⟩
    let hsum : E.add hee = e := E.add_eq_of_add?_eq_some he
    have hL : (C.toGradedMonCat.strictMonCatOfIdempotent e he).tensorHom
          (C.regrade (E.zero_extLE e) (C.braiding X Y)) ((C.fiberCat e).id Z) =
        C.regrade (E.zero_extLE e)
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.braiding X Y) (C.idZero Z)) := by
      change C.toGradedMonCat.castGrade hsum
          (C.tensorHom hee (C.regrade (E.zero_extLE e) (C.braiding X Y)) ((C.fiberCat e).id Z)) = _
      rw [C.toGradedMonCat.id_eq_regrade_idZero e Z]
      exact C.regrade_zeroTensorHom (E.orth_zero E.zero) hee
        (E.zero_extLE e) (E.zero_extLE e) hsum (C.braiding X Y) (C.idZero Z)
    have hR : (C.toGradedMonCat.strictMonCatOfIdempotent e he).tensorHom
          ((C.fiberCat e).id Y) (C.regrade (E.zero_extLE e) (C.braiding X Z)) =
        C.regrade (E.zero_extLE e)
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.idZero Y) (C.braiding X Z)) := by
      change C.toGradedMonCat.castGrade hsum
          (C.tensorHom hee ((C.fiberCat e).id Y) (C.regrade (E.zero_extLE e) (C.braiding X Z))) = _
      rw [C.toGradedMonCat.id_eq_regrade_idZero e Y]
      exact C.regrade_zeroTensorHom (E.orth_zero E.zero) hee
        (E.zero_extLE e) (E.zero_extLE e) hsum (C.idZero Y) (C.braiding X Z)
    change HEq ((C.fiberCat e).comp
        ((C.toGradedMonCat.strictMonCatOfIdempotent e he).tensorHom
          (C.regrade (E.zero_extLE e) (C.braiding X Y)) ((C.fiberCat e).id Z))
        ((C.fiberCat e).comp (C.toGradedMonCat.eqToHomGrade e (C.tensor_assoc Y X Z))
          ((C.toGradedMonCat.strictMonCatOfIdempotent e he).tensorHom
            ((C.fiberCat e).id Y) (C.regrade (E.zero_extLE e) (C.braiding X Z)))))
      (C.regrade (E.zero_extLE e) (C.braiding X (C.tensorObj Y Z)))
    rw [hL, hR]
    exact C.regrade_braiding_assoc_core e X Y Z
  braiding_unit := C.regrade_braiding_unit e

@[simp]
theorem symStrictMonCatOfIdempotent_toStrictMonCat (C : SymGradedMonCat.{w, v, u} E)
    (e : E) (he : E.add? e e = some e) :
    (C.symStrictMonCatOfIdempotent e he).toStrictMonCat =
      C.toGradedMonCat.strictMonCatOfIdempotent e he := rfl

@[simp]
theorem symStrictMonCatOfIdempotent_braiding (C : SymGradedMonCat.{w, v, u} E)
    (e : E) (he : E.add? e e = some e) (X Y : C.Obj) :
    (C.symStrictMonCatOfIdempotent e he).braiding X Y =
      C.regrade (E.zero_extLE e) (C.braiding X Y) := rfl

/-- Constant symmetric `E`-graded monoidal category induced by a symmetric strict monoidal
category `V`. -/
@[expose]
def ofSymStrictMonCat (E : PartialCommMonoid.{w}) (V : SymStrictMonCat.{v, u}) :
    SymGradedMonCat.{w, v, u} E where
  toGradedMonCat := GradedMonCat.ofStrictMonCat E V.toStrictMonCat
  braiding := V.braiding
  braiding_naturality {X₁ X₂ Y₁ Y₂} f g := by
    have hc : ∀ {a a' : E} (ha : a = a') {A B : V.Obj} (u : V.str.Hom A B),
        (GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade ha u = u := by
      intro _ _ ha _ _ _; subst ha; rfl
    change V.str.comp
        ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade (E.add_zero_eq E.zero)
          (V.tensorHom f g))
        (V.braiding X₂ Y₂) =
      V.str.comp (V.braiding X₁ Y₁)
        ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade (E.add_zero_eq E.zero)
          (V.tensorHom g f))
    rw [hc, hc]
    exact V.braiding_naturality f g
  braiding_symm := V.braiding_symm
  braiding_assoc X Y Z := by
    have hc : ∀ {a a' : E} (ha : a = a') {A B : V.Obj} (u : V.str.Hom A B),
        (GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade ha u = u := by
      intro _ _ ha _ _ _; subst ha; rfl
    let _ := V.str
    change HEq (V.str.comp
        ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade (E.add_zero_eq E.zero)
          (V.tensorHom (V.braiding X Y) (V.str.id Z)))
        (V.str.comp (eqToHom (V.tensor_assoc Y X Z))
          ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade (E.add_zero_eq E.zero)
            (V.tensorHom (V.str.id Y) (V.braiding X Z)))))
      (V.braiding X (V.tensorObj Y Z))
    rw [hc, hc]
    exact V.braiding_assoc X Y Z
  braiding_unit := V.braiding_unit
  braiding_interchange {_ _} hab {_ _ _ _} f g := by
    have hc : ∀ {a a' : E} (ha : a = a') {A B : V.Obj} (u : V.str.Hom A B),
        (GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade ha u = u := by
      intro _ _ ha _ _ _; subst ha; rfl
    change V.str.comp (V.tensorHom f g) (V.braiding _ _) =
      V.str.comp (V.braiding _ _)
        ((GradedMonCat.ofStrictMonCat E V.toStrictMonCat).castGrade
          (E.add_comm_eq hab).symm (V.tensorHom g f))
    rw [hc]
    exact V.braiding_naturality f g

@[simp]
theorem ofSymStrictMonCat_toGradedMonCat (E : PartialCommMonoid.{w})
    (V : SymStrictMonCat.{v, u}) :
    (ofSymStrictMonCat E V).toGradedMonCat = GradedMonCat.ofStrictMonCat E V.toStrictMonCat :=
  rfl

@[simp]
theorem ofSymStrictMonCat_braiding (E : PartialCommMonoid.{w})
    (V : SymStrictMonCat.{v, u}) (X Y : V.Obj) :
    (ofSymStrictMonCat E V).braiding X Y = V.braiding X Y := rfl

/-- Lemma `symtop` (`arxivmain.tex` L1286–1291, Appendix B.2 L1858–1888): for any grade `a : E`,
the fiber category `C_a` is symmetric strict premonoidal with central braidings `(σ_{X, Y})_0^a`. -/
@[expose]
def fiberSymStrictPremonCat (C : SymGradedMonCat.{w, v, u} E) (a : E) :
    SymStrictPremonCat.{v, u} where
  toStrictPremonCat := C.toGradedMonCat.fiberStrictPremonCat a
  braiding X Y := C.regrade (E.zero_extLE a) (C.braiding X Y)
  braiding_central X Y := C.toGradedMonCat.regrade_zero_isCentral a (C.braiding X Y)
  braiding_naturality_left {X Y} f Z := by
    have hint := congrArg (C.toGradedMonCat.castGrade (E.add_zero_eq a))
      (C.braiding_interchange (E.orth_zero a) f (C.idZero Z))
    rw [GradedMonCat.castGrade_comp, GradedMonCat.castGrade_regrade,
      GradedMonCat.castGrade_comp, GradedMonCat.castGrade_regrade,
      GradedMonCat.castGrade_castGrade] at hint
    change (C.fiberCat a).comp
        (C.toGradedMonCat.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) f (C.idZero Z)))
        (C.regrade (E.zero_extLE a) (C.braiding Y Z)) =
      (C.fiberCat a).comp
        (C.regrade (E.zero_extLE a) (C.braiding X Z))
        (C.toGradedMonCat.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) (C.idZero Z) f))
    exact hint
  braiding_naturality_right Z {X Y} f := by
    have hint := congrArg (C.toGradedMonCat.castGrade (E.zero_add_eq a))
      (C.braiding_interchange (E.zero_orth a) (C.idZero Z) f)
    rw [GradedMonCat.castGrade_comp, GradedMonCat.castGrade_regrade,
      GradedMonCat.castGrade_comp, GradedMonCat.castGrade_regrade,
      GradedMonCat.castGrade_castGrade] at hint
    change (C.fiberCat a).comp
        (C.toGradedMonCat.castGrade (E.zero_add_eq a) (C.tensorHom (E.zero_orth a) (C.idZero Z) f))
        (C.regrade (E.zero_extLE a) (C.braiding Z Y)) =
      (C.fiberCat a).comp
        (C.regrade (E.zero_extLE a) (C.braiding Z X))
        (C.toGradedMonCat.castGrade (E.add_zero_eq a) (C.tensorHom (E.orth_zero a) f (C.idZero Z)))
    exact hint
  braiding_symm := C.regrade_braiding_symm a
  braiding_assoc X Y Z := by
    have hreL : C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) (C.braiding X Y))
        (C.idZero Z) =
        C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) (C.braiding X Y))
          (C.regrade (E.extLE_refl E.zero) (C.idZero Z)) :=
      congrArg (C.tensorHom (E.orth_zero a) (C.regrade (E.zero_extLE a) (C.braiding X Y)))
        (C.regrade_refl (C.idZero Z)).symm
    have hL : (C.toGradedMonCat.fiberStrictPremonCat a).whiskerRight
          (C.regrade (E.zero_extLE a) (C.braiding X Y)) Z =
        C.regrade (E.zero_extLE a)
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.braiding X Y) (C.idZero Z)) :=
      (congrArg (C.toGradedMonCat.castGrade (E.add_zero_eq a)) hreL).trans
        (C.regrade_zeroTensorHom (E.orth_zero E.zero) (E.orth_zero a)
          (E.zero_extLE a) (E.extLE_refl E.zero) (E.add_zero_eq a) (C.braiding X Y) (C.idZero Z))
    have hreR : C.tensorHom (E.zero_orth a) (C.idZero Y)
        (C.regrade (E.zero_extLE a) (C.braiding X Z)) =
        C.tensorHom (E.zero_orth a) (C.regrade (E.extLE_refl E.zero) (C.idZero Y))
          (C.regrade (E.zero_extLE a) (C.braiding X Z)) :=
      congrArg (fun u ↦ C.tensorHom (E.zero_orth a) u
        (C.regrade (E.zero_extLE a) (C.braiding X Z))) (C.regrade_refl (C.idZero Y)).symm
    have hR : (C.toGradedMonCat.fiberStrictPremonCat a).whiskerLeft Y
          (C.regrade (E.zero_extLE a) (C.braiding X Z)) =
        C.regrade (E.zero_extLE a)
          (C.toGradedMonCat.zeroStrictMonCat.tensorHom (C.idZero Y) (C.braiding X Z)) :=
      (congrArg (C.toGradedMonCat.castGrade (E.zero_add_eq a)) hreR).trans
        (C.regrade_zeroTensorHom (E.orth_zero E.zero) (E.zero_orth a)
          (E.extLE_refl E.zero) (E.zero_extLE a) (E.zero_add_eq a) (C.idZero Y) (C.braiding X Z))
    have hcomp := congrArg₂ (C.fiberCat a).comp hL
      (congrArg ((C.fiberCat a).comp (C.toGradedMonCat.eqToHomGrade a (C.tensor_assoc Y X Z))) hR)
    exact (heq_of_eq hcomp).trans (C.regrade_braiding_assoc_core a X Y Z)
  braiding_unit := C.regrade_braiding_unit a

@[simp]
theorem fiberSymStrictPremonCat_toStrictPremonCat (C : SymGradedMonCat.{w, v, u} E) (a : E) :
    (C.fiberSymStrictPremonCat a).toStrictPremonCat = C.toGradedMonCat.fiberStrictPremonCat a :=
  rfl

@[simp]
theorem fiberSymStrictPremonCat_braiding (C : SymGradedMonCat.{w, v, u} E) (a : E)
    (X Y : C.Obj) :
    (C.fiberSymStrictPremonCat a).braiding X Y =
      C.regrade (E.zero_extLE a) (C.braiding X Y) := rfl

/-- Proposition `symeff` (`arxivmain.tex` L1293–1298): for any symmetric `E`-graded monoidal
category `C` and grade `a : E`, `(-)_0^a : C_0 → C_a` exhibits `(C_0, C_a, (-)_0^a)` as a
symmetric strict effectful category. -/
@[expose]
def toSymStrictEffectfulCat (C : SymGradedMonCat.{w, v, u} E) (a : E) :
    SymStrictEffectfulCat.{v, u} where
  toStrictEffectfulCat := C.toGradedMonCat.toStrictEffectfulCat a
  braiding := C.braiding
  braiding_naturality := C.braiding_naturality
  braiding_symm := C.braiding_symm
  braiding_assoc := C.braiding_assoc
  braiding_unit := C.braiding_unit
  effBraiding X Y := C.regrade (E.zero_extLE a) (C.braiding X Y)
  effBraiding_central_left A B {_ _} g :=
    (C.toGradedMonCat.regrade_zero_isCentral a (C.braiding A B)).central_left g
  effBraiding_central_right A B {_ _} g :=
    (C.toGradedMonCat.regrade_zero_isCentral a (C.braiding A B)).central_right g
  effBraiding_naturality_left := (C.fiberSymStrictPremonCat a).braiding_naturality_left
  effBraiding_naturality_right := (C.fiberSymStrictPremonCat a).braiding_naturality_right
  effBraiding_symm := (C.fiberSymStrictPremonCat a).braiding_symm
  effBraiding_assoc := (C.fiberSymStrictPremonCat a).braiding_assoc
  effBraiding_unit := (C.fiberSymStrictPremonCat a).braiding_unit
  eta_braiding _ _ := rfl

@[simp]
theorem toSymStrictEffectfulCat_toStrictEffectfulCat (C : SymGradedMonCat.{w, v, u} E) (a : E) :
    (C.toSymStrictEffectfulCat a).toStrictEffectfulCat =
      C.toGradedMonCat.toStrictEffectfulCat a := rfl

@[simp]
theorem toSymStrictEffectfulCat_braiding (C : SymGradedMonCat.{w, v, u} E) (a : E)
    (X Y : C.Obj) :
    (C.toSymStrictEffectfulCat a).braiding X Y = C.braiding X Y := rfl

@[simp]
theorem toSymStrictEffectfulCat_effBraiding (C : SymGradedMonCat.{w, v, u} E) (a : E)
    (X Y : C.Obj) :
    (C.toSymStrictEffectfulCat a).effBraiding X Y =
      C.regrade (E.zero_extLE a) (C.braiding X Y) := rfl

end SymGradedMonCat

/-! ### Morphisms, fixed-base category `E-SymGradMon`, pullbacks, and `SymGradMonTop` -/

/-- A morphism `(M, φ) : (C, E) → (D, F)` of symmetric PCM-graded monoidal categories: a
`GradedMonHom` whose grade-`0` functor preserves the symmetry braidings
(`arxivmain.tex` L1300–1302). -/
structure SymGradedMonHom {E F : PartialCommMonoid.{w}}
    (C : SymGradedMonCat.{w, v, u} E) (D : SymGradedMonCat.{w, v, u} F) :
    Type (max w u v) extends GradedMonHom C.toGradedMonCat D.toGradedMonCat where
  /-- Preservation of the grade-`0` braiding `M_0(σ_{X, Y}) ≍ σ_{M X, M Y}`. -/
  map_braiding (X Y : C.Obj) :
    HEq (mapHom E.zero (C.braiding X Y)) (D.braiding (objMap X) (objMap Y))

namespace SymGradedMonHom

variable {E F G : PartialCommMonoid.{w}}
  {C : SymGradedMonCat.{w, v, u} E} {D : SymGradedMonCat.{w, v, u} F}
  {H : SymGradedMonCat.{w, v, u} G}

@[ext]
theorem ext {M N : SymGradedMonHom C D} (h : M.toGradedMonHom = N.toGradedMonHom) : M = N := by
  cases M; cases N; dsimp only at h; subst h; rfl

/-- Componentwise extensionality for `SymGradedMonHom`. -/
theorem ext_fields {M N : SymGradedMonHom C D}
    (hobj : ∀ X : C.Obj, M.objMap X = N.objMap X)
    (hgrade : ∀ e : E, M.gradeMap e = N.gradeMap e)
    (hmap : ∀ (e : E) {X Y : C.Obj} (f : C.Hom e X Y),
      HEq (M.mapHom e f) (N.mapHom e f)) : M = N :=
  ext (GradedMonHom.ext hobj hgrade hmap)

/-- Identity morphism of symmetric PCM-graded monoidal categories. -/
@[expose]
def id (C : SymGradedMonCat.{w, v, u} E) : SymGradedMonHom C C where
  toGradedMonHom := GradedMonHom.id C.toGradedMonCat
  map_braiding _ _ := HEq.rfl

/-- Composition of morphisms of symmetric PCM-graded monoidal categories. -/
@[expose]
def comp (M : SymGradedMonHom C D) (N : SymGradedMonHom D H) : SymGradedMonHom C H where
  toGradedMonHom := GradedMonHom.comp M.toGradedMonHom N.toGradedMonHom
  map_braiding X Y :=
    (N.toGradedMonHom.mapHom_heq M.gradeMap.map_zero (M.map_tensorObj X Y)
      (M.map_tensorObj Y X) (M.map_braiding X Y)).trans
      (N.map_braiding (M.objMap X) (M.objMap Y))

end SymGradedMonHom

/-- Objects of the fixed-base category `E-SymGradMon` of symmetric `E`-graded monoidal
categories. -/
@[ext]
structure SymEGradMonCat (E : PartialCommMonoid.{w}) : Type (max w u v + 1) where
  /-- Underlying symmetric `E`-graded monoidal category. -/
  toSymGradedMonCat : SymGradedMonCat.{w, v, u} E

namespace SymEGradMonCat

/-- Forget the symmetric braiding to obtain an object of `E-GradMon`. -/
@[expose]
def toEGradMonCat {E : PartialCommMonoid.{w}} (C : SymEGradMonCat.{w, v, u} E) :
    EGradMonCat.{w, v, u} E :=
  ⟨C.toSymGradedMonCat.toGradedMonCat⟩

@[simp]
theorem toEGradMonCat_toGradedMonCat {E : PartialCommMonoid.{w}}
    (C : SymEGradMonCat.{w, v, u} E) :
    C.toEGradMonCat.toGradedMonCat = C.toSymGradedMonCat.toGradedMonCat := rfl

end SymEGradMonCat

/-- Morphisms in `E-SymGradMon` between symmetric `E`-graded monoidal categories over the same
PCM `E`. -/
structure SymEGradMonHom {E : PartialCommMonoid.{w}}
    (C D : SymEGradMonCat.{w, v, u} E) : Type (max w u v) extends
    EGradMonHom C.toEGradMonCat D.toEGradMonCat where
  /-- Preservation of the grade-`0` braiding. -/
  map_braiding (X Y : C.toSymGradedMonCat.Obj) :
    HEq (mapHom E.zero (C.toSymGradedMonCat.braiding X Y))
      (D.toSymGradedMonCat.braiding (objMap X) (objMap Y))

namespace SymEGradMonHom

variable {E : PartialCommMonoid.{w}} {C D H : SymEGradMonCat.{w, v, u} E}

@[ext]
theorem ext {M N : SymEGradMonHom C D} (h : M.toEGradMonHom = N.toEGradMonHom) : M = N := by
  cases M; cases N; dsimp only at h; subst h; rfl

/-- Componentwise extensionality for `SymEGradMonHom`. -/
theorem ext_fields {M N : SymEGradMonHom C D}
    (hobj : ∀ X : C.toSymGradedMonCat.Obj, M.objMap X = N.objMap X)
    (hmap : ∀ (e : E) {X Y : C.toSymGradedMonCat.Obj}
      (f : C.toSymGradedMonCat.Hom e X Y),
      HEq (M.mapHom e f) (N.mapHom e f)) : M = N :=
  ext (EGradMonHom.ext hobj hmap)

/-- View a fixed-base morphism in `E-SymGradMon` as a `SymGradedMonHom` over `PCMHom.id E`. -/
@[expose]
def toSymGradedMonHom (M : SymEGradMonHom C D) :
    SymGradedMonHom C.toSymGradedMonCat D.toSymGradedMonCat where
  toGradedMonHom := M.toEGradMonHom.toGradedMonHom
  map_braiding := M.map_braiding

/-- Identity morphism in `E-SymGradMon`. -/
@[expose]
def id (C : SymEGradMonCat.{w, v, u} E) : SymEGradMonHom C C where
  toEGradMonHom := EGradMonHom.id C.toEGradMonCat
  map_braiding _ _ := HEq.rfl

/-- Composition of morphisms in `E-SymGradMon`. -/
@[expose]
def comp (M : SymEGradMonHom C D) (N : SymEGradMonHom D H) : SymEGradMonHom C H where
  toEGradMonHom := EGradMonHom.comp M.toEGradMonHom N.toEGradMonHom
  map_braiding X Y :=
    (N.toEGradMonHom.toGradedMonHom.mapHom_heq rfl (M.map_tensorObj X Y)
      (M.map_tensorObj Y X) (M.map_braiding X Y)).trans
      (N.map_braiding (M.objMap X) (M.objMap Y))

end SymEGradMonHom

/-- Category instance on `SymEGradMonCat E` (`E-SymGradMon`). -/
@[implicit_reducible]
instance instCategorySymEGradMonCat (E : PartialCommMonoid.{w}) :
    Category.{max w u v} (SymEGradMonCat.{w, v, u} E) where
  Hom := SymEGradMonHom
  id := SymEGradMonHom.id
  comp := SymEGradMonHom.comp
  id_comp _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)
  comp_id _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)
  assoc _ _ _ := SymEGradMonHom.ext (EGradMonHom.ext (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl)

@[simp]
theorem symEGradMonHom_id_toEGradMonHom {E : PartialCommMonoid.{w}}
    (C : SymEGradMonCat.{w, v, u} E) :
    (𝟙 C : SymEGradMonHom C C).toEGradMonHom = EGradMonHom.id C.toEGradMonCat := rfl

@[simp]
theorem symEGradMonHom_comp_toEGradMonHom {E : PartialCommMonoid.{w}}
    {C D H : SymEGradMonCat.{w, v, u} E} (M : C ⟶ D) (N : D ⟶ H) :
    (M ≫ N).toEGradMonHom = EGradMonHom.comp M.toEGradMonHom N.toEGradMonHom := rfl

/-- Heterogeneous equality transport along object equalities in `SymEGradMonCat E`. -/
theorem symEGradMonHom_eq_eqToHom_comp {E : PartialCommMonoid.{w}}
    {C' C D' D : SymEGradMonCat.{w, v, u} E} (hC : C' = C) (hD : D' = D)
    (M' : C' ⟶ D') (M : C ⟶ D)
    (hobj : ∀ (X' : C'.toSymGradedMonCat.Obj) (X : C.toSymGradedMonCat.Obj),
      HEq X' X → HEq (M'.objMap X') (M.objMap X))
    (hmap : ∀ (e : E) {X' Y' : C'.toSymGradedMonCat.Obj}
      {X Y : C.toSymGradedMonCat.Obj}
      (f' : C'.toSymGradedMonCat.Hom e X' Y') (f : C.toSymGradedMonCat.Hom e X Y),
      HEq X' X → HEq Y' Y → HEq f' f → HEq (M'.mapHom e f') (M.mapHom e f)) :
    M' = eqToHom hC ≫ M ≫ eqToHom hD.symm := by
  subst hC; subst hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact SymEGradMonHom.ext_fields (fun X ↦ eq_of_heq (hobj X X HEq.rfl))
    fun e {_ _} f ↦ hmap e f f HEq.rfl HEq.rfl HEq.rfl

/-- Pullback `φ^* C` of a symmetric `F`-graded monoidal category `C` along a PCM homomorphism
`φ : E → F`, transporting `C.braiding` across `φ(0) = 0`. -/
@[expose]
def pullbackSymGradedMonCat {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : SymGradedMonCat.{w, v, u} F) : SymGradedMonCat.{w, v, u} E where
  toGradedMonCat := pullbackGradedMonCat φ C.toGradedMonCat
  braiding X Y := C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X Y)
  braiding_naturality {X₁ X₂ Y₁ Y₂} f g := by
    have htensor : ∀ {A₁ A₂ B₁ B₂ : C.Obj}
        (u : C.Hom (φ E.zero) A₁ A₂) (v : C.Hom (φ E.zero) B₁ B₂),
        (pullbackGradedMonCat φ C.toGradedMonCat).zeroStrictMonCat.tensorHom u v =
          C.toGradedMonCat.castGrade
            ((φ.map_add (E.orth_zero E.zero)).symm.trans (congrArg φ (E.add_zero_eq E.zero)))
            (C.tensorHom (φ.map_orth (E.orth_zero E.zero)) u v) := by
      intro A₁ A₂ B₁ B₂ u v
      have hp : ∀ {a a' : E} (ha : a = a') {A B : C.Obj} (m : C.Hom (φ a) A B),
          (pullbackGradedMonCat φ C.toGradedMonCat).castGrade ha m =
            C.toGradedMonCat.castGrade (congrArg φ ha) m := by
        intro _ _ ha _ _ _; subst ha; rfl
      exact (hp (E.add_zero_eq E.zero) _).trans (C.toGradedMonCat.castGrade_castGrade _ _ _)
    have haux : ∀ {z : F} (hz : z = F.zero) (hzz : F.Orth z z) (hsum : F.add hzz = z)
        {A₁ A₂ B₁ B₂ : C.Obj} (u : C.Hom z A₁ A₂) (v : C.Hom z B₁ B₂),
        (C.fiberCat z).comp (C.toGradedMonCat.castGrade hsum (C.tensorHom hzz u v))
            (C.toGradedMonCat.castGrade hz.symm (C.braiding A₂ B₂)) =
          (C.fiberCat z).comp (C.toGradedMonCat.castGrade hz.symm (C.braiding A₁ B₁))
            (C.toGradedMonCat.castGrade hsum (C.tensorHom hzz v u)) := by
      intro _ hz _ _ _ _ _ _ u v; subst hz; exact C.braiding_naturality u v
    have hL := htensor f g
    have hR := htensor g f
    change (C.fiberCat (φ E.zero)).comp
        ((pullbackGradedMonCat φ C.toGradedMonCat).zeroStrictMonCat.tensorHom f g)
        (C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X₂ Y₂)) =
      (C.fiberCat (φ E.zero)).comp
        (C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X₁ Y₁))
        ((pullbackGradedMonCat φ C.toGradedMonCat).zeroStrictMonCat.tensorHom g f)
    exact (congrArg (fun w ↦ (C.fiberCat (φ E.zero)).comp w _) hL).trans
      ((haux φ.map_zero (φ.map_orth (E.orth_zero E.zero)) _ f g).trans
        (congrArg ((C.fiberCat (φ E.zero)).comp _) hR.symm))
  braiding_symm X Y := by
    have hs := congrArg (C.toGradedMonCat.castGrade φ.map_zero.symm) (C.braiding_symm X Y)
    rw [GradedMonCat.castGrade_comp, GradedMonCat.castGrade_id] at hs
    exact hs
  braiding_assoc X Y Z := by
    have htensor : ∀ {A₁ A₂ B₁ B₂ : C.Obj}
        (u : C.Hom (φ E.zero) A₁ A₂) (v : C.Hom (φ E.zero) B₁ B₂),
        (pullbackGradedMonCat φ C.toGradedMonCat).zeroStrictMonCat.tensorHom u v =
          C.toGradedMonCat.castGrade
            ((φ.map_add (E.orth_zero E.zero)).symm.trans (congrArg φ (E.add_zero_eq E.zero)))
            (C.tensorHom (φ.map_orth (E.orth_zero E.zero)) u v) := by
      intro A₁ A₂ B₁ B₂ u v
      have hp : ∀ {a a' : E} (ha : a = a') {A B : C.Obj} (m : C.Hom (φ a) A B),
          (pullbackGradedMonCat φ C.toGradedMonCat).castGrade ha m =
            C.toGradedMonCat.castGrade (congrArg φ ha) m := by
        intro _ _ ha _ _ _; subst ha; rfl
      exact (hp (E.add_zero_eq E.zero) _).trans (C.toGradedMonCat.castGrade_castGrade _ _ _)
    have haux : ∀ {z : F} (hz : z = F.zero) (hzz : F.Orth z z) (hsum : F.add hzz = z)
        (A B D : C.Obj),
        let _ := C.fiberCat z
        HEq ((C.fiberCat z).comp
            (C.toGradedMonCat.castGrade hsum
              (C.tensorHom hzz (C.toGradedMonCat.castGrade hz.symm (C.braiding A B))
                ((C.fiberCat z).id D)))
            ((C.fiberCat z).comp (eqToHom (C.tensor_assoc B A D))
              (C.toGradedMonCat.castGrade hsum
                (C.tensorHom hzz ((C.fiberCat z).id B)
                  (C.toGradedMonCat.castGrade hz.symm (C.braiding A D))))))
          (C.toGradedMonCat.castGrade hz.symm (C.braiding A (C.tensorObj B D))) := by
      intro _ hz _ _ A B D; subst hz; exact C.braiding_assoc A B D
    have hL := htensor (C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X Y))
      ((C.fiberCat (φ E.zero)).id Z)
    have hR := htensor ((C.fiberCat (φ E.zero)).id Y)
      (C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X Z))
    have hcomp := congrArg₂ (C.fiberCat (φ E.zero)).comp hL
      (congrArg ((C.fiberCat (φ E.zero)).comp
        (@eqToHom C.Obj (C.fiberCat (φ E.zero)).toCategoryStruct _ _ (C.tensor_assoc Y X Z))) hR)
    exact (heq_of_eq hcomp).trans (haux φ.map_zero (φ.map_orth (E.orth_zero E.zero)) _ X Y Z)
  braiding_unit X := by
    have haux : ∀ {z : F} (hz : z = F.zero),
        HEq (C.toGradedMonCat.castGrade hz.symm (C.braiding X C.tensorUnit))
          ((C.fiberCat z).id X) := by
      intro _ hz; subst hz; exact C.braiding_unit X
    exact haux φ.map_zero
  braiding_interchange {a b} hab {X Y X' Y'} f g := by
    have hp : ∀ {a₁ a₂ : E} (ha : a₁ = a₂) {A B : C.Obj} (u : C.Hom (φ a₁) A B),
        (pullbackGradedMonCat φ C.toGradedMonCat).castGrade ha u =
          C.toGradedMonCat.castGrade (congrArg φ ha) u := by
      intro _ _ ha _ _ _; subst ha; rfl
    have haux : ∀ {z s₁ s₂ : F} (hz : z = F.zero) {a' b' : F} (hab' : F.Orth a' b')
        (hs₁ : s₁ = F.add hab') (hs₂ : s₂ = F.add (F.orth_comm hab')) (hcomm : s₂ = s₁)
        (hle : F.extLE z s₁) {A B A' B' : C.Obj} (u : C.Hom a' A B) (v : C.Hom b' A' B'),
        (C.fiberCat s₁).comp (C.toGradedMonCat.castGrade hs₁.symm (C.tensorHom hab' u v))
            (C.regrade hle (C.toGradedMonCat.castGrade hz.symm (C.braiding B B'))) =
          (C.fiberCat s₁).comp
            (C.regrade hle (C.toGradedMonCat.castGrade hz.symm (C.braiding A A')))
            (C.toGradedMonCat.castGrade hcomm
              (C.toGradedMonCat.castGrade hs₂.symm (C.tensorHom (F.orth_comm hab') v u))) := by
      intro _ _ _ hz _ _ hab' hs₁ hs₂ _ _ _ _ _ _ u v
      subst hz; subst hs₁; subst hs₂; exact C.braiding_interchange hab' u v
    change (C.fiberCat (φ (E.add hab))).comp
        (C.toGradedMonCat.castGrade (φ.map_add hab).symm (C.tensorHom (φ.map_orth hab) f g))
        (C.regrade (φ.map_extLE (E.zero_extLE (E.add hab)))
          (C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding Y Y'))) =
      (C.fiberCat (φ (E.add hab))).comp
        (C.regrade (φ.map_extLE (E.zero_extLE (E.add hab)))
          (C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X X')))
        ((pullbackGradedMonCat φ C.toGradedMonCat).castGrade (E.add_comm_eq hab).symm
          (C.toGradedMonCat.castGrade (φ.map_add (E.orth_comm hab)).symm
            (C.tensorHom (φ.map_orth (E.orth_comm hab)) g f)))
    rw [hp]
    exact haux φ.map_zero (φ.map_orth hab) (φ.map_add hab) (φ.map_add (E.orth_comm hab))
      (congrArg φ (E.add_comm_eq hab).symm) (φ.map_extLE (E.zero_extLE (E.add hab))) f g

@[simp]
theorem pullbackSymGradedMonCat_toGradedMonCat {E F : PartialCommMonoid.{w}}
    (φ : PCMHom E F) (C : SymGradedMonCat.{w, v, u} F) :
    (pullbackSymGradedMonCat φ C).toGradedMonCat = pullbackGradedMonCat φ C.toGradedMonCat := rfl

@[simp]
theorem pullbackSymGradedMonCat_braiding {E F : PartialCommMonoid.{w}}
    (φ : PCMHom E F) (C : SymGradedMonCat.{w, v, u} F) (X Y : C.Obj) :
    (pullbackSymGradedMonCat φ C).braiding X Y =
      C.toGradedMonCat.castGrade φ.map_zero.symm (C.braiding X Y) := rfl

/-- Change-of-base functor `φ^* : F-SymGradMon ⥤ E-SymGradMon` along `φ : E → F`. -/
@[expose]
def pullbackSymEGradMonFunctor {E F : PartialCommMonoid.{w}} (φ : PCMHom E F) :
    SymEGradMonCat.{w, v, u} F ⥤ SymEGradMonCat.{w, v, u} E where
  obj C := ⟨pullbackSymGradedMonCat φ C.toSymGradedMonCat⟩
  map {C D} P :=
    { toEGradMonHom := (pullbackEGradMonFunctor φ).map P.toEGradMonHom
      map_braiding := fun X Y ↦
        (P.toEGradMonHom.toGradedMonHom.mapHom_heq φ.map_zero rfl rfl
          (C.toSymGradedMonCat.toGradedMonCat.castGrade_heq φ.map_zero.symm _)).trans
          ((P.map_braiding X Y).trans
            (D.toSymGradedMonCat.toGradedMonCat.castGrade_heq φ.map_zero.symm _).symm) }
  map_id _ := SymEGradMonHom.ext ((pullbackEGradMonFunctor φ).map_id _)
  map_comp _ _ := SymEGradMonHom.ext ((pullbackEGradMonFunctor φ).map_comp _ _)

@[simp]
theorem pullbackSymEGradMonFunctor_obj {E F : PartialCommMonoid.{w}} (φ : PCMHom E F)
    (C : SymEGradMonCat.{w, v, u} F) :
    (pullbackSymEGradMonFunctor φ).obj C = ⟨pullbackSymGradedMonCat φ C.toSymGradedMonCat⟩ := rfl

@[simp]
theorem pullbackSymEGradMonFunctor_map_toEGradMonHom {E F : PartialCommMonoid.{w}}
    (φ : PCMHom E F) {C D : SymEGradMonCat.{w, v, u} F} (P : C ⟶ D) :
    ((pullbackSymEGradMonFunctor φ).map P).toEGradMonHom =
      (pullbackEGradMonFunctor φ).map P.toEGradMonHom := rfl

/-- Functor `1-SymGradMon ⥤ SymStrictMonCat` extracting the grade-`0` symmetric strict
monoidal category. -/
@[expose]
def oneSymGradMonToSymStrictMonCat :
    SymEGradMonCat.{w, v, u} pcmOne.{w} ⥤ SymStrictMonCat.{v, u} where
  obj C := C.toSymGradedMonCat.zeroSymStrictMonCat
  map {_ _} M :=
    { toStrictMonFunctor := oneGradMonToStrictMonCat.map M.toEGradMonHom
      map_braiding := M.map_braiding }
  map_id C := SymStrictMonFunctor.ext
    (congrArg StrictMonFunctor.toFunctor (oneGradMonToStrictMonCat.map_id C.toEGradMonCat))
  map_comp M N := SymStrictMonFunctor.ext
    (congrArg StrictMonFunctor.toFunctor
      (oneGradMonToStrictMonCat.map_comp M.toEGradMonHom N.toEGradMonHom))

/-- Inverse functor `SymStrictMonCat ⥤ 1-SymGradMon` equipping a symmetric strict monoidal
category with its unique `pcmOne`-grading. -/
@[expose]
def symStrictMonCatToOneSymGradMon :
    SymStrictMonCat.{v, u} ⥤ SymEGradMonCat.{w, v, u} pcmOne.{w} where
  obj V := ⟨SymGradedMonCat.ofSymStrictMonCat pcmOne.{w} V⟩
  map {_ _} F :=
    { toEGradMonHom := strictMonCatToOneGradMon.map F.toStrictMonFunctor
      map_braiding := F.map_braiding }
  map_id _ := SymEGradMonHom.ext (strictMonCatToOneGradMon.map_id _)
  map_comp _ _ := SymEGradMonHom.ext (strictMonCatToOneGradMon.map_comp _ _)

/-- Left roundtrip object identity for `1-SymGradMon ≌ SymStrictMonCat`. -/
theorem oneSymGradMon_left_inv (C : SymEGradMonCat.{w, v, u} pcmOne.{w}) :
    symStrictMonCatToOneSymGradMon.{w, v, u}.obj
        (oneSymGradMonToSymStrictMonCat.{w, v, u}.obj C) = C := by
  apply SymEGradMonCat.ext
  refine SymGradedMonCat.ext_of_heq
    (congrArg EGradMonCat.toGradedMonCat (oneGradMon_left_inv C.toEGradMonCat)) ?_
  refine Function.hfunext rfl fun X X' hX ↦ Function.hfunext rfl fun Y Y' hY ↦ ?_
  cases eq_of_heq hX; cases eq_of_heq hY; rfl

/-- Right roundtrip object identity for `1-SymGradMon ≌ SymStrictMonCat`. -/
theorem oneSymGradMon_right_inv (V : SymStrictMonCat.{v, u}) :
    oneSymGradMonToSymStrictMonCat.{w, v, u}.obj
        (symStrictMonCatToOneSymGradMon.{w, v, u}.obj V) = V := by
  cases V; rfl

/-- Left roundtrip morphism identity for `1-SymGradMon ≌ SymStrictMonCat`. -/
theorem oneSymGradMon_map_comp_eq {C D : SymEGradMonCat.{w, v, u} pcmOne.{w}} (M : C ⟶ D) :
    (oneSymGradMonToSymStrictMonCat ⋙ symStrictMonCatToOneSymGradMon).map M =
      eqToHom (oneSymGradMon_left_inv C) ≫ M ≫ eqToHom (oneSymGradMon_left_inv D).symm :=
  symEGradMonHom_eq_eqToHom_comp (oneSymGradMon_left_inv C) (oneSymGradMon_left_inv D) _ M
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun e {_ _ _ _} _ _ hX hY hf ↦ by
      cases e; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl

/-- Right roundtrip morphism identity for `1-SymGradMon ≌ SymStrictMonCat`. -/
theorem oneSymGradMon_right_map_comp_eq {V W : SymStrictMonCat.{v, u}} (F : V ⟶ W) :
    (symStrictMonCatToOneSymGradMon.{w, v, u} ⋙ oneSymGradMonToSymStrictMonCat.{w, v, u}).map F =
      eqToHom (oneSymGradMon_right_inv.{w, v, u} V) ≫ F ≫
        eqToHom (oneSymGradMon_right_inv.{w, v, u} W).symm := by
  have heq : ∀ {P Q : SymStrictMonCat.{v, u}} (hP : P = V) (hQ : Q = W) (G : P ⟶ Q),
      (∀ (X' : P.Obj) (X : V.Obj), HEq X' X → HEq (G.toFunctor.obj X') (F.toFunctor.obj X)) →
      (∀ {X' Y' : P.Obj} {X Y : V.Obj} (f' : X' ⟶ Y') (f : X ⟶ Y),
        HEq X' X → HEq Y' Y → HEq f' f → HEq (G.toFunctor.map f') (F.toFunctor.map f)) →
      G = eqToHom hP ≫ F ≫ eqToHom hQ.symm := by
    intro P Q hP hQ G ho hm
    subst hP; subst hQ; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply SymStrictMonFunctor.ext
    refine CategoryTheory.Functor.ext (fun X ↦ eq_of_heq (ho X X HEq.rfl)) fun X Y f ↦ ?_
    exact eqToHom_comp_eq_of_heq'' (eq_of_heq (ho X X HEq.rfl))
      (eq_of_heq (ho Y Y HEq.rfl)) (hm f f HEq.rfl HEq.rfl HEq.rfl)
  exact heq (oneSymGradMon_right_inv V) (oneSymGradMon_right_inv W) _
    (fun _ _ hX ↦ by cases eq_of_heq hX; rfl)
    fun _ _ hX hY hf ↦ by cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hf; rfl

private theorem oneSymGradMon_functor_unitIso_comp
    (C : SymEGradMonCat.{w, v, u} pcmOne.{w}) :
    oneSymGradMonToSymStrictMonCat.map (eqToHom (oneSymGradMon_left_inv C).symm) ≫
        eqToHom (oneSymGradMon_right_inv.{w, v, u} (oneSymGradMonToSymStrictMonCat.obj C)) =
      𝟙 (oneSymGradMonToSymStrictMonCat.obj C) := by
  have ho1 : ∀ {P Q : SymEGradMonCat.{w, v, u} pcmOne.{w}} (h : P = Q)
      (A : P.toSymGradedMonCat.Obj), HEq ((eqToHom h : P ⟶ Q).objMap A) A := by
    intro P Q h _; subst h; rfl
  have ho2 : ∀ {P Q : SymStrictMonCat.{v, u}} (h : P = Q) (A : P.Obj),
      HEq ((eqToHom h : P ⟶ Q).toFunctor.obj A) A := by
    intro P Q h _; subst h; rfl
  have hm1 : ∀ {P Q : SymEGradMonCat.{w, v, u} pcmOne.{w}} (h : P = Q)
      {A B : P.toSymGradedMonCat.Obj} (u : P.toSymGradedMonCat.Hom pcmOne.zero A B),
      HEq ((eqToHom h : P ⟶ Q).mapHom pcmOne.zero u) u := by
    intro P Q h _ _ _; subst h; rfl
  have hm2 : ∀ {P Q : SymStrictMonCat.{v, u}} (h : P = Q) {A B : P.Obj} (u : A ⟶ B),
      HEq ((eqToHom h : P ⟶ Q).toFunctor.map u) u := by
    intro P Q h _ _ _; subst h; rfl
  have hobj : ∀ A : (oneSymGradMonToSymStrictMonCat.obj C).Obj,
      (oneSymGradMonToSymStrictMonCat.map (eqToHom (oneSymGradMon_left_inv C).symm) ≫
        eqToHom (oneSymGradMon_right_inv.{w, v, u}
          (oneSymGradMonToSymStrictMonCat.obj C))).toFunctor.obj A = A := fun A ↦
    eq_of_heq ((ho2 (oneSymGradMon_right_inv.{w, v, u} (oneSymGradMonToSymStrictMonCat.obj C))
      ((eqToHom (oneSymGradMon_left_inv C).symm :
        C ⟶ symStrictMonCatToOneSymGradMon.obj (oneSymGradMonToSymStrictMonCat.obj C)).objMap
        A)).trans (ho1 (oneSymGradMon_left_inv C).symm A))
  apply SymStrictMonFunctor.ext
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  exact eqToHom_comp_eq_of_heq'' (hobj X) (hobj Y)
    ((hm2 (oneSymGradMon_right_inv.{w, v, u} (oneSymGradMonToSymStrictMonCat.obj C))
      ((eqToHom (oneSymGradMon_left_inv C).symm :
        C ⟶ symStrictMonCatToOneSymGradMon.obj (oneSymGradMonToSymStrictMonCat.obj C)).mapHom
        pcmOne.zero f)).trans (hm1 (oneSymGradMon_left_inv C).symm f))

/-- Equivalence of categories `1-SymGradMon ≌ SymStrictMonCat` (symmetric counterpart of
Example `trivmon` / `sym1`). -/
def oneSymGradMonEquivSymStrictMonCat :
    SymEGradMonCat.{w, v, u} pcmOne.{w} ≌ SymStrictMonCat.{v, u} where
  functor := oneSymGradMonToSymStrictMonCat
  inverse := symStrictMonCatToOneSymGradMon
  unitIso := NatIso.ofComponents (fun C ↦ eqToIso (oneSymGradMon_left_inv C).symm)
    fun {C D} M ↦ by
      change M ≫ eqToHom (oneSymGradMon_left_inv D).symm =
        eqToHom (oneSymGradMon_left_inv C).symm ≫
          (oneSymGradMonToSymStrictMonCat ⋙ symStrictMonCatToOneSymGradMon).map M
      rw [oneSymGradMon_map_comp_eq M, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
  counitIso := NatIso.ofComponents (fun V ↦ eqToIso (oneSymGradMon_right_inv.{w, v, u} V))
    fun {V W} F ↦ by
      change (symStrictMonCatToOneSymGradMon.{w, v, u} ⋙
            oneSymGradMonToSymStrictMonCat.{w, v, u}).map F ≫
          eqToHom (oneSymGradMon_right_inv.{w, v, u} W) =
        eqToHom (oneSymGradMon_right_inv.{w, v, u} V) ≫ F
      rw [oneSymGradMon_right_map_comp_eq.{w, v, u} F, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
  functor_unitIso_comp := oneSymGradMon_functor_unitIso_comp

/-- Objects of `SymGradMonTop`: symmetric PCM-graded monoidal categories whose base PCM carries
a top grade. -/
@[ext]
structure SymGradMonTop : Type (max w u v + 1) where
  /-- Grading partial commutative monoid `E`. -/
  base : PartialCommMonoid.{w}
  /-- Chosen top grade on `base`. -/
  topGrade : HasTopGrade.{w} base
  /-- Underlying symmetric `base`-graded monoidal category. -/
  fiber : SymGradedMonCat.{w, v, u} base

namespace SymGradMonTop

/-- Forget symmetry to obtain an object of `GradMonTop`. -/
@[expose]
def toGradMonTop (X : SymGradMonTop.{w, v, u}) : GradMonTop.{w, v, u} :=
  ⟨X.base, X.topGrade, X.fiber.toGradedMonCat⟩

@[simp]
theorem toGradMonTop_base (X : SymGradMonTop.{w, v, u}) : X.toGradMonTop.base = X.base := rfl

@[simp]
theorem toGradMonTop_topGrade (X : SymGradMonTop.{w, v, u}) :
    X.toGradMonTop.topGrade = X.topGrade := rfl

@[simp]
theorem toGradMonTop_fiber (X : SymGradMonTop.{w, v, u}) :
    X.toGradMonTop.fiber = X.fiber.toGradedMonCat := rfl

end SymGradMonTop

/-- Morphisms in `SymGradMonTop`: top-grade-preserving `GradMonTopHom`s whose grade-`0` functor
preserves the symmetry braidings. -/
structure SymGradMonTopHom (X Y : SymGradMonTop.{w, v, u}) : Type (max w u v) extends
    GradMonTopHom X.toGradMonTop Y.toGradMonTop where
  /-- Preservation of the grade-`0` braiding. -/
  map_braiding (A B : X.fiber.Obj) :
    HEq (toGradedMonHom.mapHom X.base.zero (X.fiber.braiding A B))
      (Y.fiber.braiding (toGradedMonHom.objMap A) (toGradedMonHom.objMap B))

namespace SymGradMonTopHom

@[ext]
theorem ext {X Y : SymGradMonTop.{w, v, u}} {M N : SymGradMonTopHom X Y}
    (h : M.toGradMonTopHom = N.toGradMonTopHom) : M = N := by
  cases M; cases N; dsimp only at h; subst h; rfl

/-- Componentwise extensionality for `SymGradMonTopHom`. -/
theorem ext_fields {X Y : SymGradMonTop.{w, v, u}} {M N : SymGradMonTopHom X Y}
    (hobj : ∀ A : X.fiber.Obj, M.toGradedMonHom.objMap A = N.toGradedMonHom.objMap A)
    (hgrade : ∀ e : X.base, M.toGradedMonHom.gradeMap e = N.toGradedMonHom.gradeMap e)
    (hmap : ∀ (e : X.base) {A B : X.fiber.Obj} (f : X.fiber.Hom e A B),
      HEq (M.toGradedMonHom.mapHom e f) (N.toGradedMonHom.mapHom e f)) : M = N :=
  ext (GradMonTopHom.ext_fields hobj hgrade hmap)

/-- Identity morphism in `SymGradMonTop`. -/
@[expose]
def id (X : SymGradMonTop.{w, v, u}) : SymGradMonTopHom X X where
  toGradMonTopHom := GradMonTopHom.id X.toGradMonTop
  map_braiding _ _ := HEq.rfl

/-- Composition of morphisms in `SymGradMonTop`. -/
@[expose]
def comp {X Y Z : SymGradMonTop.{w, v, u}}
    (M : SymGradMonTopHom X Y) (N : SymGradMonTopHom Y Z) : SymGradMonTopHom X Z where
  toGradMonTopHom := GradMonTopHom.comp M.toGradMonTopHom N.toGradMonTopHom
  map_braiding A B :=
    (N.toGradedMonHom.mapHom_heq M.toGradedMonHom.gradeMap.map_zero
      (M.toGradedMonHom.map_tensorObj A B) (M.toGradedMonHom.map_tensorObj B A)
      (M.map_braiding A B)).trans
      (N.map_braiding (M.toGradedMonHom.objMap A) (M.toGradedMonHom.objMap B))

end SymGradMonTopHom

/-- Category instance on `SymGradMonTop`. -/
@[implicit_reducible]
instance instCategorySymGradMonTop : Category.{max w u v} SymGradMonTop.{w, v, u} where
  Hom := SymGradMonTopHom
  id := SymGradMonTopHom.id
  comp := SymGradMonTopHom.comp
  id_comp _ := SymGradMonTopHom.ext (GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl))
  comp_id _ := SymGradMonTopHom.ext (GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl))
  assoc _ _ _ := SymGradMonTopHom.ext (GradMonTopHom.ext (GradedMonHom.ext (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ {_ _} _ ↦ HEq.rfl))

@[simp]
theorem symGradMonTopHom_id_toGradMonTopHom (X : SymGradMonTop.{w, v, u}) :
    (𝟙 X : SymGradMonTopHom X X).toGradMonTopHom = GradMonTopHom.id X.toGradMonTop := rfl

@[simp]
theorem symGradMonTopHom_comp_toGradMonTopHom {X Y Z : SymGradMonTop.{w, v, u}}
    (M : X ⟶ Y) (N : Y ⟶ Z) :
    (M ≫ N).toGradMonTopHom = GradMonTopHom.comp M.toGradMonTopHom N.toGradMonTopHom := rfl

end Papers.arxiv_2603_16375

end
