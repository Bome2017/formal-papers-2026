module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón González Rodríguez, Brais Ramos
   Pérez, Ana Belén Rodríguez Raposo, "On modules over a Hopf brace", arXiv:2603.22932 (v1),
   https://arxiv.org/abs/2603.22932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.CategoryTheory.Monoidal.Hopf.SmashHopf
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Papers.arxiv_2603_22932.GammaPrimeAction

import Mathlib.Tactic.NormNum

/-!
# Skew Braces, Group Algebra Hopf Braces, Opposite Hopf Braces, and Sweedler's Example

Formalizes the concrete Hopf braces from Sections 2 and 4 of `arXiv:2603.22932v1`:
1. **Example 2.18 (`Type u` ↔ skew left braces)**: `addGroupGrpObj`, `addGroupHopfObj`,
   `SkewLeftBrace.toHopfBrace`, `LeftBrace.toHopfBrace`, `HopfBrace.isCocomm_types`,
   `HopfBrace.toSkewLeftBrace`, `HopfBrace.toLeftBrace`, `skewLeftBraceHomEquivHopfBraceHom`.
2. **Example 2.19 (group algebra `K[𝔾]`)**: `braceLinearEquiv`, `groupAlgebraHopfBrace`,
   `groupAlgebraCocommHopfBrace` on `ModuleCat.of R (MonoidAlgebra R (Multiplicative A))`.
3. **Opposite & Sweedler (`hopfObjMop`, `HopfBrace.mopSelf`, `sweedlerHopfBrace`)**:
   opposite Hopf brace for `IsIso 𝒮[H]` and non-cocommutativity/separation for `SweedlerFour ℚ`.

## Source correspondence & errata
* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 2, lines 528–535; Section 4, lines 1000–1038).
* Errata: None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj

/-! ### 1. Example 2.18: Hopf Braces in `Type u`, Skew Left Braces, and Left Braces -/

section TypesHopfBraces

open CartesianMonoidalCategory

/-- Pointwise evaluation of `ε[X]` in `Type u` for any comonoid object `X`. -/
lemma types_counit_apply (X : Type u) [ComonObj X] (x : X) : ε[X] x = PUnit.unit := by
  rw [counit_eq_toUnit]; rfl
/-- Pointwise evaluation of `Δ[X]` in `Type u` for any comonoid object `X`. -/
lemma types_comul_apply (X : Type u) [ComonObj X] (x : X) : Δ[X] x = (x, x) := by
  rw [comul_eq_lift X]; rfl
/-- Pointwise evaluation of `tensorμ` in `Type u`. -/
lemma types_tensorμ_apply {W X Y Z : Type u} (w : W) (x : X) (y : Y) (z : Z) :
    tensorμ W X Y Z ((w, x), (y, z)) = ((w, y), (x, z)) := by rfl

/-- Internal `GrpObj G` in `Type u` from `[AddGroup G]` (def to avoid `groupGrpObj` clash). -/
@[instance_reducible]
def addGroupGrpObj (G : Type u) [AddGroup G] : GrpObj G where
  one := ↾fun _ ↦ (0 : G); mul := ↾fun p ↦ p.1 + p.2; inv := ↾fun x ↦ -x
  one_mul := by ext ⟨⟨⟩, x⟩; exact zero_add x
  mul_one := by ext ⟨x, ⟨⟩⟩; exact add_zero x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z
  left_inv := by ext x; exact neg_add_cancel x
  right_inv := by ext x; exact add_neg_cancel x

@[simp] lemma addGroupGrpObj_one_apply (G : Type u) [AddGroup G] (p : PUnit) :
    @MonObj.one (Type u) _ _ G (addGroupGrpObj G).toMonObj p = (0 : G) := by rfl
@[simp] lemma addGroupGrpObj_mul_apply (G : Type u) [AddGroup G] (p : G × G) :
    @MonObj.mul (Type u) _ _ G (addGroupGrpObj G).toMonObj p = p.1 + p.2 := by rfl
@[simp] lemma addGroupGrpObj_inv_apply (G : Type u) [AddGroup G] (x : G) :
    @GrpObj.inv (Type u) _ _ G (addGroupGrpObj G) x = -x := by rfl

/-- Cartesian `HopfObj G` in `Type u` from `[AddGroup G]` (def to avoid `groupHopfObj` clash). -/
@[instance_reducible]
noncomputable def addGroupHopfObj (G : Type u) [AddGroup G] : HopfObj G :=
  let _ : GrpObj G := addGroupGrpObj G; GrpObj.cartesianHopfObj G

lemma addGroupHopfObj_one_apply (G : Type u) [AddGroup G] (p : PUnit) :
    (addGroupHopfObj G).one p = (0 : G) := by rfl
lemma addGroupHopfObj_mul_apply (G : Type u) [AddGroup G] (p : G × G) :
    (addGroupHopfObj G).mul p = p.1 + p.2 := by rfl
lemma addGroupHopfObj_antipode_apply (G : Type u) [AddGroup G] (x : G) :
    (addGroupHopfObj G).antipode x = -x := by rfl
lemma groupHopfObj_one_apply (G : Type u) [Group G] (p : PUnit) :
    (groupHopfObj G).one p = (1 : G) := by rfl
lemma groupHopfObj_mul_apply (G : Type u) [Group G] (p : G × G) :
    (groupHopfObj G).mul p = p.1 * p.2 := by rfl
lemma groupHopfObj_antipode_apply (G : Type u) [Group G] (x : G) :
    (groupHopfObj G).antipode x = x⁻¹ := by rfl

private lemma types_comonObj_ext {X : Type u} {c₁ c₂ : ComonObj X}
    (hc : c₁.counit = c₂.counit) (hm : c₁.comul = c₂.comul) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hc; cases hm; rfl

/-- `addGroupHopfObj G` and `groupHopfObj G` share the same `ComonObj` structure. -/
theorem addGroupHopfObj_toComonObj_eq (G : Type u) [AddGroup G] [Group G] :
    (addGroupHopfObj G).toComonObj = (groupHopfObj G).toComonObj :=
  types_comonObj_ext
    ((@counit_eq_toUnit _ _ _ G (addGroupHopfObj G).toComonObj).trans
      (@counit_eq_toUnit _ _ _ G (groupHopfObj G).toComonObj).symm)
    ((@comul_eq_lift _ _ _ G (addGroupHopfObj G).toComonObj).trans
      (@comul_eq_lift _ _ _ G (groupHopfObj G).toComonObj).symm)

/-- Hopf brace compatibility law for `addGroupHopfObj A` and `groupHopfObj A`. -/
theorem skewLeftBrace_mul₂_mul₁ (A : Type u) [_root_.SkewLeftBrace A] :
    let _ : ComonObj A := (addGroupHopfObj A).toComonObj
    (A ◁ (addGroupHopfObj A).mul) ≫ (groupHopfObj A).mul =
      (Δ[A] ▷ (A ⊗ A)) ≫ tensorμ A A A A ≫
        ((groupHopfObj A).mul ⊗ₘ gammaActionOf A (addGroupHopfObj A).antipode
          (addGroupHopfObj A).mul (groupHopfObj A).mul) ≫ (addGroupHopfObj A).mul := by
  let _ : ComonObj A := (addGroupHopfObj A).toComonObj
  apply ConcreteCategory.hom_ext; rintro ⟨a, b, c⟩; rw [gammaActionOf_def]
  change a * (b + c) = (Δ[A] a).1 * b + (-((Δ[A] (Δ[A] a).2).1) + (Δ[A] (Δ[A] a).2).2 * c)
  rw [types_comul_apply, types_comul_apply, _root_.SkewLeftBrace.mul_add, sub_eq_add_neg,
    _root_.add_assoc]

/-- Example 2.18: every `SkewLeftBrace A` induces a Hopf brace in `Type u`. -/
@[expose]
noncomputable def SkewLeftBrace.toHopfBrace (A : Type u) [_root_.SkewLeftBrace A] :
    HopfBrace (Type u) where
  X := A; comon := (addGroupHopfObj A).toComonObj
  hopf₁ := addGroupHopfObj A; hopf₂ := groupHopfObj A
  toComonObj₁_eq := rfl; toComonObj₂_eq := (addGroupHopfObj_toComonObj_eq A).symm
  mul₂_mul₁ := skewLeftBrace_mul₂_mul₁ A

namespace SkewLeftBrace
variable (A : Type u) [_root_.SkewLeftBrace A]

@[simp] lemma toHopfBrace_X : (toHopfBrace A).X = A := by rfl
@[simp] lemma toHopfBrace_one₁_apply (p : PUnit) :
    ((toHopfBrace A).one₁ : PUnit → A) p = (0 : A) := by rfl
@[simp] lemma toHopfBrace_mul₁_apply (p : A × A) :
    ((toHopfBrace A).mul₁ : A × A → A) p = p.1 + p.2 := by rfl
@[simp] lemma toHopfBrace_antipode₁_apply (x : A) :
    ((toHopfBrace A).antipode₁ : A → A) x = -x := by rfl
@[simp] lemma toHopfBrace_one₂_apply (p : PUnit) :
    ((toHopfBrace A).one₂ : PUnit → A) p = (1 : A) := by rfl
@[simp] lemma toHopfBrace_mul₂_apply (p : A × A) :
    ((toHopfBrace A).mul₂ : A × A → A) p = p.1 * p.2 := by rfl
@[simp] lemma toHopfBrace_antipode₂_apply (x : A) :
    ((toHopfBrace A).antipode₂ : A → A) x = x⁻¹ := by rfl
lemma toHopfBrace_counit_apply (x : A) : ((toHopfBrace A).counit : A → PUnit) x = PUnit.unit :=
  types_counit_apply (toHopfBrace A).X x
lemma toHopfBrace_comul_apply (x : A) : ((toHopfBrace A).comul : A → A × A) x = (x, x) :=
  types_comul_apply (toHopfBrace A).X x
/-- On `SkewLeftBrace.toHopfBrace A`, `gamma (a, b) = SkewLeftBrace.lambdaFun a b`. -/
@[simp] lemma toHopfBrace_gamma_apply (p : A × A) :
    ((toHopfBrace A).gamma : A × A → A) p = _root_.SkewLeftBrace.lambdaFun p.1 p.2 := by
  rw [HopfBrace.gamma_def]; let _ : ComonObj A := (addGroupHopfObj A).toComonObj
  change -(Δ[A] p.1).1 + (Δ[A] p.1).2 * p.2 = _
  rw [types_comul_apply, _root_.SkewLeftBrace.lambdaFun_apply]
/-- On `SkewLeftBrace.toHopfBrace A`, `gammaPrime (a, b) = a * b - a`. -/
@[simp] lemma toHopfBrace_gammaPrime_apply (p : A × A) :
    ((toHopfBrace A).gammaPrime : A × A → A) p = p.1 * p.2 - p.1 := by
  rw [HopfBrace.gammaPrime_def]; let _ : ComonObj A := (addGroupHopfObj A).toComonObj
  change (Δ[A] p.1).1 * p.2 + -(Δ[A] p.1).2 = _; rw [types_comul_apply, sub_eq_add_neg]

end SkewLeftBrace

/-- Every `LeftBrace A` induces a Hopf brace `LeftBrace.toHopfBrace A` in `Type u`. -/
@[expose]
noncomputable def LeftBrace.toHopfBrace (A : Type u) [LeftBrace A] : HopfBrace (Type u) :=
  SkewLeftBrace.toHopfBrace A

/-- For any `LeftBrace A`, the first multiplication of `LeftBrace.toHopfBrace A` is commutative. -/
theorem LeftBrace.toHopfBrace_comm_mul₁ (A : Type u) [LeftBrace A] :
    (β_ (LeftBrace.toHopfBrace A).X (LeftBrace.toHopfBrace A).X).hom ≫
        (LeftBrace.toHopfBrace A).mul₁ = (LeftBrace.toHopfBrace A).mul₁ := by
  apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  change (addGroupHopfObj A).mul (b, a) = (addGroupHopfObj A).mul (a, b)
  simp only [addGroupHopfObj_mul_apply]; exact _root_.add_comm (G := A) b a

/-- Every Hopf brace in `Type u` is automatically cocommutative. -/
theorem HopfBrace.isCocomm_types (ℍ : HopfBrace (Type u)) : ℍ.IsCocomm := by
  rw [HopfBrace.isCocomm_iff]; apply ConcreteCategory.hom_ext; intro x
  change ((Δ[ℍ.X] x).2, (Δ[ℍ.X] x).1) = Δ[ℍ.X] x; rw [types_comul_apply]

/-- Promote any Hopf brace `ℍ : HopfBrace (Type u)` to `CocommHopfBrace (Type u)`. -/
@[expose]
def HopfBrace.toCocommHopfBrace (ℍ : HopfBrace (Type u)) : CocommHopfBrace (Type u) :=
  ⟨ℍ, ℍ.isCocomm_types⟩
@[simp] lemma HopfBrace.toCocommHopfBrace_toHopfBrace (ℍ : HopfBrace (Type u)) :
    ℍ.toCocommHopfBrace.toHopfBrace = ℍ := by rfl

private lemma types_congr_hom {X Y : Type u} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x :=
  congrArg (fun k : X ⟶ Y ↦ k x) h

/-- Every `ℍ : HopfBrace (Type u)` defines a `SkewLeftBrace ℍ.X` (def to avoid diamond). -/
@[instance_reducible]
def HopfBrace.toSkewLeftBrace (ℍ : HopfBrace (Type u)) : _root_.SkewLeftBrace ℍ.X :=
  let ag : AddGroup ℍ.X :=
    let _ : Zero ℍ.X := ⟨ℍ.one₁ PUnit.unit⟩; let _ : Add ℍ.X := ⟨fun x y ↦ ℍ.mul₁ (x, y)⟩
    let _ : Neg ℍ.X := ⟨fun x ↦ ℍ.antipode₁ x⟩
    { add_assoc := fun a b c ↦ types_congr_hom ℍ.mul₁_assoc ((a, b), c)
      zero_add := fun a ↦ types_congr_hom ℍ.one₁_mul₁ (PUnit.unit, a)
      add_zero := fun a ↦ types_congr_hom ℍ.mul₁_one₁ (a, PUnit.unit)
      neg_add_cancel := fun a ↦ by
        have h := types_congr_hom ℍ.antipode₁_left a
        change ℍ.mul₁ (ℍ.antipode₁ (Δ[ℍ.X] a).1, (Δ[ℍ.X] a).2) = ℍ.one₁ (ε[ℍ.X] a) at h
        rwa [types_comul_apply, types_counit_apply] at h
      nsmul := nsmulRec, zsmul := zsmulRec }
  let grp : Group ℍ.X :=
    { one := ℍ.one₂ PUnit.unit, mul := fun x y ↦ ℍ.mul₂ (x, y), inv := fun x ↦ ℍ.antipode₂ x
      mul_assoc := fun a b c ↦ types_congr_hom ℍ.mul₂_assoc ((a, b), c)
      one_mul := fun a ↦ types_congr_hom ℍ.one₂_mul₂ (PUnit.unit, a)
      mul_one := fun a ↦ types_congr_hom ℍ.mul₂_one₂ (a, PUnit.unit)
      inv_mul_cancel := fun a ↦ by
        have h := types_congr_hom ℍ.antipode₂_left a
        change ℍ.mul₂ (ℍ.antipode₂ (Δ[ℍ.X] a).1, (Δ[ℍ.X] a).2) = ℍ.one₂ (ε[ℍ.X] a) at h
        rwa [types_comul_apply, types_counit_apply] at h }
  { toAddGroup := ag, toGroup := grp
    mul_add := fun a b c ↦ by
      have h := types_congr_hom ℍ.mul₂_mul₁ (a, (b, c)); rw [gammaActionOf_def] at h
      change ℍ.mul₂ (a, ℍ.mul₁ (b, c)) = ℍ.mul₁ (ℍ.mul₂ ((Δ[ℍ.X] a).1, b), ℍ.mul₁
        (ℍ.antipode₁ (Δ[ℍ.X] (Δ[ℍ.X] a).2).1, ℍ.mul₂ ((Δ[ℍ.X] (Δ[ℍ.X] a).2).2, c))) at h
      rw [types_comul_apply, types_comul_apply] at h
      exact h.trans (types_congr_hom ℍ.mul₁_assoc
        ((ℍ.mul₂ (a, b), ℍ.antipode₁ a), ℍ.mul₂ (a, c))).symm }

/-- A `HopfBrace (Type u)` with commutative `ℍ.mul₁` defines a `LeftBrace ℍ.X`. -/
@[instance_reducible]
def HopfBrace.toLeftBrace (ℍ : HopfBrace (Type u))
    (hcomm : (β_ ℍ.X ℍ.X).hom ≫ ℍ.mul₁ = ℍ.mul₁) : LeftBrace ℍ.X :=
  let _ : _root_.SkewLeftBrace ℍ.X := ℍ.toSkewLeftBrace
  { __ := ℍ.toSkewLeftBrace, add_comm := fun a b ↦ types_congr_hom hcomm (b, a)
    mul_add_add_self := fun a b c ↦ by
      rw [_root_.SkewLeftBrace.mul_add, sub_eq_add_neg, _root_.add_assoc (a * b),
        show -a + a * c = a * c + -a from types_congr_hom hcomm (a * c, -a),
        _root_.add_assoc (a * b), neg_add_cancel_right] }

lemma HopfBrace.toSkewLeftBrace_add (ℍ : HopfBrace (Type u)) (a b : ℍ.X) :
    let _ := ℍ.toSkewLeftBrace; a + b = ℍ.mul₁ (a, b) := by rfl
lemma HopfBrace.toSkewLeftBrace_zero (ℍ : HopfBrace (Type u)) :
    let _ := ℍ.toSkewLeftBrace; (0 : ℍ.X) = ℍ.one₁ PUnit.unit := by rfl
lemma HopfBrace.toSkewLeftBrace_neg (ℍ : HopfBrace (Type u)) (a : ℍ.X) :
    let _ := ℍ.toSkewLeftBrace; (-a) = ℍ.antipode₁ a := by rfl
lemma HopfBrace.toSkewLeftBrace_mul (ℍ : HopfBrace (Type u)) (a b : ℍ.X) :
    let _ := ℍ.toSkewLeftBrace; a * b = ℍ.mul₂ (a, b) := by rfl
lemma HopfBrace.toSkewLeftBrace_one (ℍ : HopfBrace (Type u)) :
    let _ := ℍ.toSkewLeftBrace; (1 : ℍ.X) = ℍ.one₂ PUnit.unit := by rfl
lemma HopfBrace.toSkewLeftBrace_inv (ℍ : HopfBrace (Type u)) (a : ℍ.X) :
    let _ := ℍ.toSkewLeftBrace; a⁻¹ = ℍ.antipode₂ a := by rfl

/-- Every `SkewLeftBraceHom A B` induces a morphism of Hopf braces in `Type u`. -/
noncomputable def SkewLeftBraceHom.toHopfBraceHom {A B : Type u} [_root_.SkewLeftBrace A]
    [_root_.SkewLeftBrace B] (f : PaperLib.SkewLeftBraceHom A B) :
    SkewLeftBrace.toHopfBrace A ⟶ SkewLeftBrace.toHopfBrace B :=
  HopfBrace.Hom.mk' (↾(f : A → B))
    (by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_zero)
    (by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_add p.1 p.2)
    (by apply ConcreteCategory.hom_ext; exact fun _ ↦ f.map_one)
    (by apply ConcreteCategory.hom_ext; exact fun p ↦ f.map_mul p.1 p.2)
    (by apply ConcreteCategory.hom_ext; intro x; simp)
    (by apply ConcreteCategory.hom_ext; intro x; simp)

@[simp] lemma SkewLeftBraceHom.toHopfBraceHom_hom {A B : Type u} [_root_.SkewLeftBrace A]
    [_root_.SkewLeftBrace B] (f : PaperLib.SkewLeftBraceHom A B) :
    (SkewLeftBraceHom.toHopfBraceHom f).hom = ↾(f : A → B) :=
  HopfBrace.Hom.mk'_hom _ _ _ _ _ _ _

/-- Equivalence `SkewLeftBraceHom A B ≃ (toHopfBrace A ⟶ toHopfBrace B)` in `Type u`. -/
noncomputable def skewLeftBraceHomEquivHopfBraceHom {A B : Type u} [_root_.SkewLeftBrace A]
    [_root_.SkewLeftBrace B] :
    PaperLib.SkewLeftBraceHom A B ≃
      (SkewLeftBrace.toHopfBrace A ⟶ SkewLeftBrace.toHopfBrace B) where
  toFun := SkewLeftBraceHom.toHopfBraceHom
  invFun g :=
    { toFun := fun a ↦ g.hom a
      map_zero' := types_congr_hom (HopfBrace.one₁_hom g) PUnit.unit
      map_add' := fun a b ↦ types_congr_hom (HopfBrace.mul₁_hom g) (a, b)
      map_one' := types_congr_hom (HopfBrace.one₂_hom g) PUnit.unit
      map_mul' := fun a b ↦ types_congr_hom (HopfBrace.mul₂_hom g) (a, b) }
  left_inv f := by
    ext a; exact types_congr_hom (SkewLeftBraceHom.toHopfBraceHom_hom f) a
  right_inv g := by
    apply HopfBrace.hom_ext; apply ConcreteCategory.hom_ext; intro a
    exact types_congr_hom (SkewLeftBraceHom.toHopfBraceHom_hom _) a

@[simp] lemma skewLeftBraceHomEquivHopfBraceHom_apply_hom {A B : Type u}
    [_root_.SkewLeftBrace A] [_root_.SkewLeftBrace B] (f : PaperLib.SkewLeftBraceHom A B) :
    (skewLeftBraceHomEquivHopfBraceHom f).hom = ↾(f : A → B) :=
  SkewLeftBraceHom.toHopfBraceHom_hom f
@[simp] lemma skewLeftBraceHomEquivHopfBraceHom_symm_apply {A B : Type u}
    [_root_.SkewLeftBrace A] [_root_.SkewLeftBrace B]
    (g : SkewLeftBrace.toHopfBrace A ⟶ SkewLeftBrace.toHopfBrace B) (a : A) :
    skewLeftBraceHomEquivHopfBraceHom.symm g a = g.hom a := by rfl

end TypesHopfBraces

/-! ### 2. Example 2.19: Group Algebra Hopf Brace `K[𝔾]` in `ModuleCat R` -/

section GroupAlgebraHopfBrace

open scoped TensorProduct
open Multiplicative (ofAdd)
open MonoidAlgebra (single)

/-- Canonical linear equivalence `MonoidAlgebra R A ≃ₗ[R] MonoidAlgebra R (Multiplicative A)`. -/
noncomputable def braceLinearEquiv (R A : Type u) [CommRing R] :
    MonoidAlgebra R A ≃ₗ[R] MonoidAlgebra R (Multiplicative A) :=
  MonoidAlgebra.mapDomainLinearEquiv R R ofAdd

@[simp] lemma braceLinearEquiv_single (R A : Type u) [CommRing R] (a : A) (r : R) :
    braceLinearEquiv R A (single a r) = single (ofAdd a) r := by simp [braceLinearEquiv]
@[simp] lemma braceLinearEquiv_symm_single (R A : Type u) [CommRing R] (a : A) (r : R) :
    (braceLinearEquiv R A).symm (single (ofAdd a) r) = single a r := by
  apply (braceLinearEquiv R A).injective; rw [LinearEquiv.apply_symm_apply, braceLinearEquiv_single]

private lemma monoidAlgebra_lin_ext {R A : Type u} [CommRing R] {M : Type u}
    [AddCommMonoid M] [Module R M] {f g : MonoidAlgebra R A →ₗ[R] M}
    (h : ∀ a r, f (single a r) = g (single a r)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx hy => simp only [map_add, hx, hy] | single a r => exact h a r

/-- `braceLinearEquiv R A` is a comonoid iso between group-algebra `HopfObj`s. -/
theorem isComonHom_braceLinearEquiv (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A] :
    let _ := HopfAlgebra.toHopfObj R (MonoidAlgebra R A)
    let _ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
    IsComonHom ((braceLinearEquiv R A).toModuleIso.hom) := by
  let _ := HopfAlgebra.toHopfObj R (MonoidAlgebra R A)
  let _ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
  refine ⟨ModuleCat.hom_ext (monoidAlgebra_lin_ext fun a r ↦ ?_),
    ModuleCat.hom_ext (monoidAlgebra_lin_ext fun a r ↦ ?_)⟩
  · change Coalgebra.counit (R := R) (braceLinearEquiv R A (single a r)) =
      Coalgebra.counit (R := R) (single a r)
    rw [braceLinearEquiv_single, MonoidAlgebra.counit_single, MonoidAlgebra.counit_single]
  · change Coalgebra.comul (R := R) (braceLinearEquiv R A (single a r)) = TensorProduct.map
      (braceLinearEquiv R A).toLinearMap (braceLinearEquiv R A).toLinearMap
      (Coalgebra.comul (R := R) (single a r))
    rw [braceLinearEquiv_single, MonoidAlgebra.comul_single, MonoidAlgebra.comul_single,
      TensorProduct.map_map, show (braceLinearEquiv R A).toLinearMap ∘ₗ
        MonoidAlgebra.lsingle (R := R) a = MonoidAlgebra.lsingle (R := R) (ofAdd a) from
        LinearMap.ext fun s ↦ by simp [MonoidAlgebra.lsingle_apply]]

private lemma isoComon_whiskerLeft {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {H₀ H : C} (e : H₀ ≅ H) : (e.hom ▷ H) ≫ (e.inv ⊗ₘ e.inv) = (H₀ ◁ e.inv) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, e.hom_inv_id, Category.id_comp, id_tensorHom]
private lemma isoComon_whiskerRight {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {H₀ H : C} (e : H₀ ≅ H) : (H ◁ e.hom) ≫ (e.inv ⊗ₘ e.inv) = (e.inv ▷ H₀) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, e.hom_inv_id, tensorHom_id]

/-- Transport `HopfObj H₀` onto a comonoid `H` along a comonoid isomorphism `e : H₀ ≅ H`. -/
@[instance_reducible]
noncomputable def hopfObjOfIsoComon {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {H₀ H : C} [HopfObj H₀] [ComonObj H] (e : H₀ ≅ H)
    (he : IsComonHom e.hom) : HopfObj H where
  toComonObj := ‹ComonObj H›
  one := η[H₀] ≫ e.hom; mul := (e.inv ⊗ₘ e.inv) ≫ μ[H₀] ≫ e.hom; antipode := e.inv ≫ 𝒮[H₀] ≫ e.hom
  one_mul := by
    rw [comp_whiskerRight_assoc, reassoc_of% (isoComon_whiskerLeft e), ← whisker_exchange_assoc,
      MonObj.one_mul_assoc, ← Category.assoc, leftUnitor_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  mul_one := by
    rw [whiskerLeft_comp_assoc, reassoc_of% (isoComon_whiskerRight e), whisker_exchange_assoc,
      MonObj.mul_one_assoc, ← Category.assoc, rightUnitor_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  mul_assoc := by
    have hL : ((e.inv ⊗ₘ e.inv) ▷ H) ≫ (μ[H₀] ▷ H) ≫ (H₀ ◁ e.inv) =
        ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (μ[H₀] ▷ H₀) := by
      rw [← whisker_exchange, ← Category.assoc ((e.inv ⊗ₘ e.inv) ▷ H), ← tensorHom_id _ H,
        ← id_tensorHom _ e.inv, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hR : (H ◁ (e.inv ⊗ₘ e.inv)) ≫ (H ◁ μ[H₀]) ≫ (e.inv ▷ H₀) =
        (e.inv ⊗ₘ (e.inv ⊗ₘ e.inv)) ≫ (H₀ ◁ μ[H₀]) := by
      rw [whisker_exchange, ← Category.assoc (H ◁ _), ← id_tensorHom H _, ← tensorHom_id e.inv,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, reassoc_of% (isoComon_whiskerLeft e),
      reassoc_of% hL, MonObj.mul_assoc_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      reassoc_of% (isoComon_whiskerRight e), reassoc_of% hR, ← associator_naturality_assoc]
  mul_comul := by
    have _ : IsComonHom e.hom := he; have _ : IsComonHom e.inv := inferInstance
    have hΔ : (e.inv ⊗ₘ e.inv) ≫ (Δ[H₀] ⊗ₘ Δ[H₀]) =
        (Δ[H] ⊗ₘ Δ[H]) ≫ ((e.inv ⊗ₘ e.inv) ⊗ₘ (e.inv ⊗ₘ e.inv)) := by
      rw [tensorHom_comp_tensorHom, IsComonHom.hom_comul, ← tensorHom_comp_tensorHom]
    rw [Category.assoc, Category.assoc, IsComonHom.hom_comul, BimonObj.mul_comul_assoc,
      reassoc_of% hΔ, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom (e.inv ⊗ₘ e.inv) _ (μ[H₀] ≫ e.hom) (μ[H₀] ≫ e.hom)]
    simp only [tensorHom_comp_tensorHom, Category.assoc]
  one_comul := by
    have _ : IsComonHom e.hom := he
    change (η[H₀] ≫ e.hom) ≫ Δ[H] = (λ_ (𝟙_ C)).inv ≫ ((η[H₀] ≫ e.hom) ⊗ₘ (η[H₀] ≫ e.hom))
    rw [Category.assoc, IsComonHom.hom_comul, Bimon.one_comul_assoc, ← tensorHom_comp_tensorHom]
  mul_counit := by
    have _ : IsComonHom e.hom := he; have _ : IsComonHom e.inv := inferInstance
    rw [Category.assoc, Category.assoc, IsComonHom.hom_counit, Bimon.mul_counit,
      ← Category.assoc (e.inv ⊗ₘ e.inv), tensorHom_comp_tensorHom, IsComonHom.hom_counit,
      ← Comon.tensorObj_counit]
  one_counit := by
    have _ : IsComonHom e.hom := he; rw [Category.assoc, IsComonHom.hom_counit, BimonObj.one_counit]
  antipode_left := by
    have _ : IsComonHom e.hom := he; have _ : IsComonHom e.inv := inferInstance
    have h1 : (e.inv ▷ H) ≫ (𝒮[H₀] ▷ H) ≫ (e.hom ▷ H) ≫ (e.inv ⊗ₘ e.inv) =
        (e.inv ⊗ₘ e.inv) ≫ (𝒮[H₀] ▷ H₀) := by
      rw [isoComon_whiskerLeft, ← whisker_exchange, ← Category.assoc (e.inv ▷ H),
        ← tensorHom_id e.inv H, ← id_tensorHom H₀ e.inv, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h1, ← IsComonHom.hom_comul_assoc, HopfObj.antipode_left_assoc,
      IsComonHom.hom_counit_assoc]
  antipode_right := by
    have _ : IsComonHom e.hom := he; have _ : IsComonHom e.inv := inferInstance
    have h1 : (H ◁ e.inv) ≫ (H ◁ 𝒮[H₀]) ≫ (H ◁ e.hom) ≫ (e.inv ⊗ₘ e.inv) =
        (e.inv ⊗ₘ e.inv) ≫ (H₀ ◁ 𝒮[H₀]) := by
      rw [isoComon_whiskerRight, whisker_exchange, ← Category.assoc (H ◁ e.inv),
        ← id_tensorHom H e.inv, ← tensorHom_id e.inv H₀, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h1, ← IsComonHom.hom_comul_assoc, HopfObj.antipode_right_assoc,
      IsComonHom.hom_counit_assoc]

/-- Transported multiplicative group algebra `HopfObj` on `MonoidAlgebra R (Multiplicative A)`. -/
@[instance_reducible]
noncomputable def groupAlgebraHopfObj₂ (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A] :
    HopfObj (ModuleCat.of R (MonoidAlgebra R (Multiplicative A))) :=
  let _ := HopfAlgebra.toHopfObj R (MonoidAlgebra R A)
  let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))).toComonObj
  hopfObjOfIsoComon (braceLinearEquiv R A).toModuleIso (isComonHom_braceLinearEquiv R A)

/-- `groupAlgebraHopfObj₂ R A` shares its exact underlying `ComonObj` with `hopf₁`. -/
lemma groupAlgebraHopfObj₂_toComonObj_eq (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A] :
    (groupAlgebraHopfObj₂ R A).toComonObj =
      (HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))).toComonObj := by rfl

private lemma scalar_antipode_eq (R : Type u) [CommRing R] (r : R) :
    HopfAlgebra.antipode R r = r := by
  rw [← _root_.mul_one r, ← smul_eq_mul, map_smul, HopfAlgebra.antipode_one, smul_eq_mul,
    _root_.mul_one]

private lemma groupAlgebraHopfObj₂_mul_tmul (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A]
    (a b : A) (r s : R) :
    (groupAlgebraHopfObj₂ R A).mul (single (ofAdd a) r ⊗ₜ[R] single (ofAdd b) s) =
      single (ofAdd (a * b)) (r * s) := by
  let _ := HopfAlgebra.toHopfObj R (MonoidAlgebra R A)
  change braceLinearEquiv R A ((braceLinearEquiv R A).symm (single (ofAdd a) r) *
    (braceLinearEquiv R A).symm (single (ofAdd b) s)) = _
  rw [braceLinearEquiv_symm_single, braceLinearEquiv_symm_single, MonoidAlgebra.single_mul_single,
    braceLinearEquiv_single]

private lemma groupAlgebraHopfObj₁_mul_tmul (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A]
    (a b : A) (r s : R) :
    (HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))).mul
        (single (ofAdd a) r ⊗ₜ[R] single (ofAdd b) s) = single (ofAdd (a + b)) (r * s) := by
  rw [HopfAlgebra.toHopfObj_mul]; change single (ofAdd a) r * single (ofAdd b) s = _
  rw [MonoidAlgebra.single_mul_single]; rfl

private lemma groupAlgebraHopfObj₁_antipode_single (R A : Type u) [CommRing R]
    [_root_.SkewLeftBrace A] (a : A) (r : R) :
    (HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))).antipode (single (ofAdd a) r) =
      single (ofAdd (-a)) r := by
  rw [HopfAlgebra.toHopfObj_antipode]; change HopfAlgebra.antipode R (single (ofAdd a) r) = _
  rw [MonoidAlgebra.antipode_single, scalar_antipode_eq]; rfl

private lemma groupAlgebraHopfObj₁_comul_single (R A : Type u) [CommRing R]
    [_root_.SkewLeftBrace A] (a : A) (r : R) :
    (HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))).comul (single (ofAdd a) r) =
      single (ofAdd a) r ⊗ₜ[R] single (ofAdd a) (1 : R) := by
  rw [HopfAlgebra.toHopfObj_comul]; change Coalgebra.comul (R := R) (single (ofAdd a) r) = _
  have hsc : Coalgebra.comul (R := R) r = r ⊗ₜ[R] (1 : R) := by
    conv_lhs => rw [← _root_.mul_one r, ← smul_eq_mul]
    rw [map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
  rw [MonoidAlgebra.comul_single, hsc, TensorProduct.map_tmul]; simp [MonoidAlgebra.lsingle_apply]

private lemma groupAlgebraHopfObj₁_gamma_tmul (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A]
    (a b : A) (r s : R) :
    let H := ModuleCat.of R (MonoidAlgebra R (Multiplicative A))
    let hopf₁ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
    let _ : ComonObj H := hopf₁.toComonObj
    gammaActionOf H hopf₁.antipode hopf₁.mul (groupAlgebraHopfObj₂ R A).mul
        (single (ofAdd a) r ⊗ₜ[R] single (ofAdd b) s) = single (ofAdd (-a + a * b)) (r * s) := by
  let H := ModuleCat.of R (MonoidAlgebra R (Multiplicative A))
  let hopf₁ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
  let hopf₂ := groupAlgebraHopfObj₂ R A; let _ : ComonObj H := hopf₁.toComonObj
  dsimp only; rw [gammaActionOf_def]
  change hopf₁.mul ((hopf₁.antipode ⊗ₘ hopf₂.mul)
    ((α_ H H H).hom ((hopf₁.comul (single (ofAdd a) r)) ⊗ₜ[R] single (ofAdd b) s))) = _
  rw [groupAlgebraHopfObj₁_comul_single, ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, groupAlgebraHopfObj₁_antipode_single,
    groupAlgebraHopfObj₂_mul_tmul, groupAlgebraHopfObj₁_mul_tmul, _root_.one_mul]

/-- Hopf brace compatibility for the group algebra Hopf brace `K[𝔾]`. -/
theorem groupAlgebraHopfBrace_mul₂_mul₁ (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A] :
    let H := ModuleCat.of R (MonoidAlgebra R (Multiplicative A))
    let hopf₁ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
    let hopf₂ := groupAlgebraHopfObj₂ R A
    let _ : ComonObj H := hopf₁.toComonObj
    (H ◁ hopf₁.mul) ≫ hopf₂.mul =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
        (hopf₂.mul ⊗ₘ gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul) ≫ hopf₁.mul := by
  let H := ModuleCat.of R (MonoidAlgebra R (Multiplicative A))
  let hopf₁ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
  let hopf₂ := groupAlgebraHopfObj₂ R A; let _ : ComonObj H := hopf₁.toComonObj
  apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro x yz
  induction yz using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul y z =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | single a₀ r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
      | single b₀ s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | single c₀ t =>
          let a := Multiplicative.toAdd a₀; let b := Multiplicative.toAdd b₀
          let c := Multiplicative.toAdd c₀
          change hopf₂.mul (single (ofAdd a) r ⊗ₜ[R]
              hopf₁.mul (single (ofAdd b) s ⊗ₜ[R] single (ofAdd c) t)) =
            hopf₁.mul ((hopf₂.mul ⊗ₘ gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul)
              (tensorμ H H H H ((hopf₁.comul (single (ofAdd a) r)) ⊗ₜ[R]
                (single (ofAdd b) s ⊗ₜ[R] single (ofAdd c) t))))
          rw [groupAlgebraHopfObj₁_mul_tmul, groupAlgebraHopfObj₂_mul_tmul,
            groupAlgebraHopfObj₁_comul_single, ModuleCat.MonoidalCategory.tensorμ_apply,
            ModuleCat.MonoidalCategory.tensorHom_tmul, groupAlgebraHopfObj₂_mul_tmul,
            groupAlgebraHopfObj₁_gamma_tmul, groupAlgebraHopfObj₁_mul_tmul,
            _root_.SkewLeftBrace.mul_add, sub_eq_add_neg, _root_.add_assoc, _root_.one_mul,
            _root_.mul_assoc]

/-- Example 2.19: group algebra Hopf brace `K[𝔾] = (K[G_+], K[G_*])` in `ModuleCat.{u} R`. -/
@[expose]
noncomputable def groupAlgebraHopfBrace (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A] :
    HopfBrace (ModuleCat.{u} R) where
  X := ModuleCat.of R (MonoidAlgebra R (Multiplicative A))
  comon := (HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))).toComonObj
  hopf₁ := HopfAlgebra.toHopfObj R (MonoidAlgebra R (Multiplicative A))
  hopf₂ := groupAlgebraHopfObj₂ R A
  toComonObj₁_eq := rfl; toComonObj₂_eq := groupAlgebraHopfObj₂_toComonObj_eq R A
  mul₂_mul₁ := groupAlgebraHopfBrace_mul₂_mul₁ R A

section GroupAlgebraAPI
variable (R A : Type u) [CommRing R] [_root_.SkewLeftBrace A]

@[simp] lemma groupAlgebraHopfBrace_X :
    (groupAlgebraHopfBrace R A).X = ModuleCat.of R (MonoidAlgebra R (Multiplicative A)) := by rfl
@[simp] lemma groupAlgebraHopfBrace_mul₁_tmul (a b : A) (r s : R) :
    (groupAlgebraHopfBrace R A).mul₁ (single (ofAdd a) r ⊗ₜ[R] single (ofAdd b) s) =
      single (ofAdd (a + b)) (r * s) :=
  groupAlgebraHopfObj₁_mul_tmul R A a b r s
@[simp] lemma groupAlgebraHopfBrace_mul₂_tmul (a b : A) (r s : R) :
    (groupAlgebraHopfBrace R A).mul₂ (single (ofAdd a) r ⊗ₜ[R] single (ofAdd b) s) =
      single (ofAdd (a * b)) (r * s) :=
  groupAlgebraHopfObj₂_mul_tmul R A a b r s
@[simp] lemma groupAlgebraHopfBrace_antipode₁_single (a : A) (r : R) :
    (groupAlgebraHopfBrace R A).antipode₁ (single (ofAdd a) r) = single (ofAdd (-a)) r :=
  groupAlgebraHopfObj₁_antipode_single R A a r
@[simp] lemma groupAlgebraHopfBrace_antipode₂_single (a : A) (r : R) :
    (groupAlgebraHopfBrace R A).antipode₂ (single (ofAdd a) r) = single (ofAdd a⁻¹) r := by
  change braceLinearEquiv R A (HopfAlgebra.antipode R
    ((braceLinearEquiv R A).symm (single (ofAdd a) r))) = _
  rw [braceLinearEquiv_symm_single, MonoidAlgebra.antipode_single, scalar_antipode_eq,
    braceLinearEquiv_single]
@[simp] lemma groupAlgebraHopfBrace_counit_single (a : A) (r : R) :
    (groupAlgebraHopfBrace R A).counit (single (ofAdd a) r) = r := by
  change Coalgebra.counit (R := R) (single (ofAdd a) r) = r
  have hsc : Coalgebra.counit (R := R) r = r := by
    rw [← _root_.mul_one r, ← smul_eq_mul, map_smul, Bialgebra.counit_one, smul_eq_mul,
      _root_.mul_one]
  rw [MonoidAlgebra.counit_single, hsc]
@[simp] lemma groupAlgebraHopfBrace_comul_single (a : A) (r : R) :
    (groupAlgebraHopfBrace R A).comul (single (ofAdd a) r) =
      single (ofAdd a) r ⊗ₜ[R] single (ofAdd a) (1 : R) :=
  groupAlgebraHopfObj₁_comul_single R A a r
/-- Action of `(groupAlgebraHopfBrace R A).gamma` on basis monomials is linearized `lambdaFun`. -/
@[simp] lemma groupAlgebraHopfBrace_gamma_tmul (a b : A) (r s : R) :
    (groupAlgebraHopfBrace R A).gamma (single (ofAdd a) r ⊗ₜ[R] single (ofAdd b) s) =
      single (ofAdd (_root_.SkewLeftBrace.lambdaFun a b)) (r * s) := by
  rw [_root_.SkewLeftBrace.lambdaFun_apply]; exact groupAlgebraHopfObj₁_gamma_tmul R A a b r s
/-- The group algebra Hopf brace `groupAlgebraHopfBrace R A` is cocommutative. -/
theorem groupAlgebraHopfBrace_isCocomm : (groupAlgebraHopfBrace R A).IsCocomm := by
  rw [HopfBrace.isCocomm_iff_isCommComonObj]
  exact (HopfAlgebra.isCommComonObj_toHopfObj_iff R (MonoidAlgebra R (Multiplicative A))).mpr
    inferInstance
/-- Bundled cocommutative group algebra Hopf brace in `CocommHopfBrace (ModuleCat.{u} R)`. -/
@[expose]
noncomputable def groupAlgebraCocommHopfBrace : CocommHopfBrace (ModuleCat.{u} R) :=
  ⟨groupAlgebraHopfBrace R A, groupAlgebraHopfBrace_isCocomm R A⟩
@[simp] lemma groupAlgebraCocommHopfBrace_toHopfBrace :
    (groupAlgebraCocommHopfBrace R A).toHopfBrace = groupAlgebraHopfBrace R A := by rfl

end GroupAlgebraAPI

end GroupAlgebraHopfBrace

/-! ### 3. Opposite Hopf Brace `HopfBrace.mopSelf` and Sweedler's Example `sweedlerHopfBrace` -/

section OppositeAndSweedler

section SymmetricMop

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

private lemma inv_antipode_counit (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    inv 𝒮[H] ≫ ε[H] = ε[H] := by rw [IsIso.inv_comp_eq, HopfObj.antipode_counit]

private lemma inv_antipode_comul (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    inv 𝒮[H] ≫ Δ[H] = Δ[H] ≫ (inv 𝒮[H] ⊗ₘ inv 𝒮[H]) ≫ (β_ H H).hom := by
  rw [IsIso.inv_comp_eq]; symm
  rw [← Category.assoc 𝒮[H] Δ[H], HopfObj.antipode_comul, Category.assoc, Category.assoc,
    ← Category.assoc (𝒮[H] ⊗ₘ 𝒮[H]), tensorHom_comp_tensorHom, IsIso.hom_inv_id,
    id_tensorHom_id, Category.id_comp, SymmetricCategory.symmetry, Category.comp_id]

/-- Opposite `HopfObj` `H^{\mathrm{op}}` on `H` when `IsIso 𝒮[H]` (def to avoid collisions). -/
@[instance_reducible]
noncomputable def hopfObjMop (H : C) [HopfObj H] [IsIso 𝒮[H]] : HopfObj H where
  toComonObj := inferInstance; one := η[H]; mul := (β_ H H).hom ≫ μ[H]; antipode := inv 𝒮[H]
  one_mul := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left,
      Category.assoc, Category.assoc, MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]
  mul_one := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
      Category.assoc, Category.assoc, MonObj.one_mul, Iso.inv_hom_id, Category.comp_id]
  mul_assoc := by
    have hbraid : ((β_ H H).hom ▷ H) ≫ (β_ (H ⊗ H) H).hom ≫ (α_ H H H).inv =
        (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (β_ H (H ⊗ H)).hom := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc _ _ ((α_ H H H).inv ≫ _), ← Category.assoc ((β_ H H).hom ▷ H),
        ← BraidedCategory.hexagon_forward]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← BraidedCategory.braiding_naturality_right]
    rw [comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc,
      MonObj.mul_assoc_flip, reassoc_of% hbraid]
    conv_rhs => rw [whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right_assoc]
  mul_comul := by
    have hswap : (β_ (H ⊗ H) (H ⊗ H)).hom ≫ tensorμ H H H H =
        tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) := by
      dsimp only [tensorμ]; rw [BraidedCategory.braiding_tensor_right_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have hmid : (H ◁ (β_ (H ⊗ H) H).hom) ≫ (H ◁ (α_ H H H).inv) ≫
            (H ◁ ((β_ H H).hom ▷ H)) ≫ (H ◁ (α_ H H H).hom) =
          (H ◁ (α_ H H H).hom) ≫ (H ◁ (H ◁ (β_ H H).hom)) := by
        simp only [← whiskerLeft_comp]; congr 1; rw [BraidedCategory.braiding_tensor_left_hom]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
          Category.comp_id]
      rw [reassoc_of% hmid, BraidedCategory.braiding_tensor_left_hom, tensorHom_def]
      simp only [comp_whiskerRight, Category.assoc]; monoidal
    rw [Category.assoc, BimonObj.mul_comul, ← Category.assoc (β_ H H).hom (Δ[H] ⊗ₘ Δ[H]),
      ← BraidedCategory.braiding_naturality, Category.assoc, reassoc_of% hswap,
      tensorHom_comp_tensorHom]
  one_comul := BimonObj.one_comul H
  mul_counit := by
    rw [Category.assoc, Bimon.mul_counit, ← BraidedCategory.braiding_naturality_assoc,
      braiding_tensorUnit_left, Comon.tensorObj_counit]; monoidal
  one_counit := BimonObj.one_counit H
  antipode_left := by
    have hm : (inv 𝒮[H] ⊗ₘ inv 𝒮[H]) ≫ (H ◁ 𝒮[H]) = inv 𝒮[H] ▷ H := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, IsIso.inv_hom_id,
        tensorHom_id]
    have hl : inv 𝒮[H] ≫ Δ[H] ≫ (𝒮[H] ▷ H) ≫ μ[H] =
        Δ[H] ≫ (inv 𝒮[H] ▷ H) ≫ (β_ H H).hom ≫ μ[H] := by
      rw [← Category.assoc (inv 𝒮[H]) Δ[H], inv_antipode_comul, Category.assoc, Category.assoc,
        ← BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hm]
    rw [← hl, HopfObj.antipode_left, ← Category.assoc, inv_antipode_counit]
  antipode_right := by
    have hm : (inv 𝒮[H] ⊗ₘ inv 𝒮[H]) ≫ (𝒮[H] ▷ H) = H ◁ inv 𝒮[H] := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, IsIso.inv_hom_id, Category.comp_id,
        id_tensorHom]
    have hr : inv 𝒮[H] ≫ Δ[H] ≫ (H ◁ 𝒮[H]) ≫ μ[H] =
        Δ[H] ≫ (H ◁ inv 𝒮[H]) ≫ (β_ H H).hom ≫ μ[H] := by
      rw [← Category.assoc (inv 𝒮[H]) Δ[H], inv_antipode_comul, Category.assoc, Category.assoc,
        ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% hm]
    rw [← hr, HopfObj.antipode_right, ← Category.assoc, inv_antipode_counit]

lemma hopfObjMop_toComonObj_eq (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    (hopfObjMop H).toComonObj = ‹HopfObj H›.toComonObj := by rfl
@[simp] lemma hopfObjMop_one (H : C) [HopfObj H] [IsIso 𝒮[H]] : (hopfObjMop H).one = η[H] := by rfl
@[simp] lemma hopfObjMop_mul (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    (hopfObjMop H).mul = (β_ H H).hom ≫ μ[H] := by rfl
@[simp] lemma hopfObjMop_antipode (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    (hopfObjMop H).antipode = inv 𝒮[H] := by rfl

/-- On `(H, H^{\mathrm{op}})`, `gammaPrimeActionOf` collapses to `(ε[H] ▷ H) ≫ (λ_ H).hom`. -/
theorem gammaPrimeActionOf_hopfObjMop (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    gammaPrimeActionOf H 𝒮[H] μ[H] (hopfObjMop H).mul = (ε[H] ▷ H) ≫ (λ_ H).hom := by
  rw [gammaPrimeActionOf_def, hopfObjMop_mul]
  have hsplit : (((β_ H H).hom ≫ μ[H]) ⊗ₘ 𝒮[H]) = ((β_ H H).hom ▷ H) ≫ (μ[H] ⊗ₘ 𝒮[H]) := by
    symm; rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hbraid : (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫ ((β_ H H).hom ▷ H) =
      (β_ (H ⊗ H) H).hom ≫ (α_ H H H).inv := by
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have htail : (α_ H H H).inv ≫ (μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H] =
      (H ◁ (H ◁ 𝒮[H])) ≫ (H ◁ μ[H]) ≫ μ[H] := by
    rw [tensorHom_def' μ[H] 𝒮[H]]; simp only [Category.assoc]
    rw [← Category.assoc (α_ H H H).inv, ← associator_inv_naturality_right, Category.assoc,
      ← MonObj.mul_assoc_flip]
  have hanti : (H ◁ Δ[H]) ≫ (H ◁ (H ◁ 𝒮[H])) ≫ (H ◁ μ[H]) = H ◁ (ε[H] ≫ η[H]) := by
    simp only [← whiskerLeft_comp, HopfObj.antipode_right]
  rw [hsplit]; simp only [Category.assoc]
  rw [reassoc_of% hbraid, BraidedCategory.braiding_naturality_left_assoc, htail, reassoc_of% hanti,
    whiskerLeft_comp_assoc, MonObj.mul_one, ← BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Compatibility identity for `HopfBrace.mopSelf H`. -/
theorem mopSelf_mul₂_mul₁ (H : C) [HopfObj H] [IsIso 𝒮[H]] :
    (H ◁ μ[H]) ≫ (hopfObjMop H).mul =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
        ((hopfObjMop H).mul ⊗ₘ gammaActionOf H 𝒮[H] μ[H] (hopfObjMop H).mul) ≫ μ[H] := by
  have htriv : (H ◁ μ[H]) ≫ ((ε[H] ▷ H) ≫ (λ_ H).hom) = (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
      (((ε[H] ▷ H) ≫ (λ_ H).hom) ⊗ₘ ((ε[H] ▷ H) ≫ (λ_ H).hom)) ≫ μ[H] :=
    @IsLeftModAlgebra.smul_mul C _ _ _ H H _ _ (ModObj.trivial H H)
      (IsLeftModAlgebra.of_trivial H H)
  rw [← gammaPrimeActionOf_hopfObjMop H] at htriv
  exact (compat_gamma_iff_compat_gammaPrime H inferInstance (hopfObjMop H)).mpr
    ((compat_gammaPrimeActionOf_iff_gammaPrimeActionOf_mul H (hopfObjMop H).mul).mpr htriv)

/-- Opposite Hopf brace `(H, H^{\mathrm{op}})` in a symmetric monoidal category (`IsIso 𝒮[H]`). -/
@[expose]
noncomputable def HopfBrace.mopSelf (H : C) [HopfObj H] [IsIso 𝒮[H]] : HopfBrace C where
  X := H; comon := inferInstance; hopf₁ := inferInstance; hopf₂ := hopfObjMop H
  toComonObj₁_eq := rfl; toComonObj₂_eq := hopfObjMop_toComonObj_eq H
  mul₂_mul₁ := mopSelf_mul₂_mul₁ H

namespace HopfBrace
variable (H : C) [HopfObj H] [IsIso 𝒮[H]]

@[simp] lemma mopSelf_X : (mopSelf H).X = H := by rfl
@[simp] lemma mopSelf_one₁ : (mopSelf H).one₁ = η[H] := by rfl
@[simp] lemma mopSelf_mul₁ : (mopSelf H).mul₁ = μ[H] := by rfl
@[simp] lemma mopSelf_antipode₁ : (mopSelf H).antipode₁ = 𝒮[H] := by rfl
@[simp] lemma mopSelf_one₂ : (mopSelf H).one₂ = η[H] := by rfl
@[simp] lemma mopSelf_mul₂ : (mopSelf H).mul₂ = (β_ H H).hom ≫ μ[H] := by rfl
@[simp] lemma mopSelf_antipode₂ : (mopSelf H).antipode₂ = inv 𝒮[H] := by rfl
/-- On `HopfBrace.mopSelf H`, `gammaPrime` collapses to `(ε[H] ▷ H) ≫ (λ_ H).hom`. -/
@[simp] theorem mopSelf_gammaPrime :
    (mopSelf H).gammaPrime = (ε[H] ▷ H) ≫ (λ_ H).hom := gammaPrimeActionOf_hopfObjMop H

end HopfBrace

end SymmetricMop

section SweedlerExample

open scoped TensorProduct
open HopfAlgebra (SweedlerFour)

/-- Over any `R`, the antipode of `SweedlerFour R` is iso with inverse `⟨c1, cg, -cgx, cx⟩`. -/
theorem isIso_antipode_sweedlerFour (R : Type u) [CommRing R] :
    let H := ModuleCat.of R (SweedlerFour R)
    let _ : HopfObj H := HopfAlgebra.toHopfObj R (SweedlerFour R)
    IsIso 𝒮[H] := by
  let H := ModuleCat.of R (SweedlerFour R)
  let _ : HopfObj H := HopfAlgebra.toHopfObj R (SweedlerFour R)
  let invS : SweedlerFour R →ₗ[R] SweedlerFour R :=
    { toFun := fun u ↦ ⟨u.c1, u.cg, -u.cgx, u.cx⟩
      map_add' := fun _ _ ↦ by ext <;> simp [neg_add_rev, add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp }
  refine ⟨ModuleCat.ofHom invS, ?_, ?_⟩
  all_goals
    apply ModuleCat.hom_ext; apply SweedlerFour.linearMap_ext
    all_goals simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      HopfAlgebra.toHopfObj_antipode, ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply]
  · rw [HopfAlgebra.antipode_one]; ext <;> simp [invS]
  · rw [SweedlerFour.antipode_g]; ext <;> simp [invS]
  · rw [SweedlerFour.antipode_x, map_neg]; ext <;> simp [invS]
  · rw [SweedlerFour.antipode_gx]; ext <;> simp [invS]
  · rw [show invS 1 = 1 by ext <;> simp [invS], HopfAlgebra.antipode_one]
  · rw [show invS SweedlerFour.g = SweedlerFour.g by ext <;> simp [invS], SweedlerFour.antipode_g]
  · rw [show invS SweedlerFour.x = SweedlerFour.gx by ext <;> simp [invS], SweedlerFour.antipode_gx]
  · rw [show invS SweedlerFour.gx = -SweedlerFour.x by ext <;> simp [invS],
      map_neg, SweedlerFour.antipode_x, neg_neg]

/-- Sweedler's opposite Hopf brace `(H₄(R), H₄(R)^{\mathrm{op}})` in `ModuleCat.{u} R`. -/
@[expose]
noncomputable def sweedlerHopfBrace (R : Type u) [CommRing R] : HopfBrace (ModuleCat.{u} R) :=
  let H := ModuleCat.of R (SweedlerFour R)
  let _ : HopfObj H := HopfAlgebra.toHopfObj R (SweedlerFour R)
  have _ : IsIso 𝒮[H] := isIso_antipode_sweedlerFour R
  HopfBrace.mopSelf H

@[simp] lemma sweedlerHopfBrace_X (R : Type u) [CommRing R] :
    (sweedlerHopfBrace R).X = ModuleCat.of R (SweedlerFour R) := by rfl
@[simp] lemma sweedlerHopfBrace_mul₁_tmul (R : Type u) [CommRing R] (u v : SweedlerFour R) :
    (sweedlerHopfBrace R).mul₁ (u ⊗ₜ[R] v) = u * v := by rfl
@[simp] lemma sweedlerHopfBrace_mul₂_tmul (R : Type u) [CommRing R] (u v : SweedlerFour R) :
    (sweedlerHopfBrace R).mul₂ (u ⊗ₜ[R] v) = v * u := by
  let H := ModuleCat.of R (SweedlerFour R); let _ := HopfAlgebra.toHopfObj R (SweedlerFour R)
  have _ : IsIso 𝒮[H] := isIso_antipode_sweedlerFour R
  change ((β_ H H).hom ≫ μ[H]) (u ⊗ₜ[R] v) = v * u
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    HopfAlgebra.toHopfObj_mul]; rfl
@[simp] lemma sweedlerHopfBrace_antipode₁_apply (R : Type u) [CommRing R] (u : SweedlerFour R) :
    (sweedlerHopfBrace R).antipode₁ u = HopfAlgebra.antipode R u := by rfl
@[simp] lemma sweedlerHopfBrace_counit_apply (R : Type u) [CommRing R] (u : SweedlerFour R) :
    (sweedlerHopfBrace R).counit u = Coalgebra.counit (R := R) u := by rfl
@[simp] lemma sweedlerHopfBrace_comul_apply (R : Type u) [CommRing R] (u : SweedlerFour R) :
    (sweedlerHopfBrace R).comul u = Coalgebra.comul (R := R) u := by rfl

/-- Over any nontrivial commutative ring `R`, `sweedlerHopfBrace R` is non-cocommutative. -/
theorem sweedlerHopfBrace_not_isCocomm_of_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (sweedlerHopfBrace R).IsCocomm := by
  intro hc; rw [HopfBrace.isCocomm_iff_isCommComonObj] at hc
  have hco := (HopfAlgebra.isCommComonObj_toHopfObj_iff R (SweedlerFour R)).mp hc
  exact SweedlerFour.comm_comul_x_ne_comul_x
    (@Coalgebra.comm_comul R (SweedlerFour R) _ _ _ _ hco SweedlerFour.x)

/-- Over `ℚ`, `sweedlerHopfBrace ℚ` is non-cocommutative. -/
theorem sweedlerHopfBrace_not_isCocomm : ¬ (sweedlerHopfBrace ℚ).IsCocomm :=
  sweedlerHopfBrace_not_isCocomm_of_nontrivial ℚ

/-- Whenever `(2 : R) ≠ 0`, the two multiplications of `sweedlerHopfBrace R` are distinct. -/
theorem sweedlerHopfBrace_mul₁_ne_mul₂_of (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0) :
    (sweedlerHopfBrace R).mul₁ ≠ (sweedlerHopfBrace R).mul₂ := by
  intro h
  have hval := congrArg (fun f ↦
    SweedlerFour.cgxHom (R := R) (f (SweedlerFour.x ⊗ₜ[R] SweedlerFour.g))) h
  dsimp only at hval
  rw [sweedlerHopfBrace_mul₁_tmul, sweedlerHopfBrace_mul₂_tmul, SweedlerFour.x_mul_g,
    SweedlerFour.g_mul_x, map_neg, SweedlerFour.cgxHom_apply, SweedlerFour.gx_cgx] at hval
  exact h2 (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp hval.symm)

/-- Over `ℚ`, the two multiplications of `sweedlerHopfBrace ℚ` are distinct: `mul₁ ≠ mul₂`. -/
theorem sweedlerHopfBrace_mul₁_ne_mul₂ : (sweedlerHopfBrace ℚ).mul₁ ≠ (sweedlerHopfBrace ℚ).mul₂ :=
  sweedlerHopfBrace_mul₁_ne_mul₂_of ℚ (by norm_num)

private lemma sweedlerHopfBrace_gamma_x_g (R : Type u) [CommRing R] :
    (sweedlerHopfBrace R).gamma (SweedlerFour.x ⊗ₜ[R] SweedlerFour.g) =
      (2 : R) • SweedlerFour.x := by
  let H := ModuleCat.of R (SweedlerFour R); let _ := HopfAlgebra.toHopfObj R (SweedlerFour R)
  have _ : IsIso 𝒮[H] := isIso_antipode_sweedlerFour R
  rw [HopfBrace.gamma_def]
  change μ[H] ((𝒮[H] ⊗ₘ ((β_ H H).hom ≫ μ[H]))
    ((α_ H H H).hom (Coalgebra.comul (R := R) SweedlerFour.x ⊗ₜ[R] SweedlerFour.g))) = _
  rw [SweedlerFour.comul_x, TensorProduct.add_tmul, map_add, map_add, map_add]
  change (HopfAlgebra.antipode R (SweedlerFour.g : SweedlerFour R)) *
        (SweedlerFour.g * SweedlerFour.x) +
      (HopfAlgebra.antipode R (SweedlerFour.x : SweedlerFour R)) *
        (SweedlerFour.g * (1 : SweedlerFour R)) = (2 : R) • (SweedlerFour.x : SweedlerFour R)
  simp [two_smul]

private lemma sweedlerHopfBrace_gamma_g_g (R : Type u) [CommRing R] :
    (sweedlerHopfBrace R).gamma (SweedlerFour.g ⊗ₜ[R] SweedlerFour.g) = SweedlerFour.g := by
  let H := ModuleCat.of R (SweedlerFour R); let _ := HopfAlgebra.toHopfObj R (SweedlerFour R)
  have _ : IsIso 𝒮[H] := isIso_antipode_sweedlerFour R
  rw [HopfBrace.gamma_def]
  change μ[H] ((𝒮[H] ⊗ₘ ((β_ H H).hom ≫ μ[H]))
    ((α_ H H H).hom (Coalgebra.comul (R := R) SweedlerFour.g ⊗ₜ[R] SweedlerFour.g))) = _
  rw [SweedlerFour.comul_g]
  change (HopfAlgebra.antipode R (SweedlerFour.g : SweedlerFour R)) *
      (SweedlerFour.g * SweedlerFour.g) = SweedlerFour.g
  simp

/-- If `(2 : R) ≠ 0`, `(sweedlerHopfBrace R).gamma` is not in the cocomm class of `H₄(R)`. -/
theorem sweedlerHopfBrace_gamma_not_isInCocommClass_of (R : Type u) [CommRing R]
    (h2 : (2 : R) ≠ 0) : ¬ IsInCocommClass (sweedlerHopfBrace R).gamma := by
  rw [isInCocommClass_iff_left]; intro heq
  let H := ModuleCat.of R (SweedlerFour R)
  let _ : ComonObj H := (HopfAlgebra.toHopfObj R (SweedlerFour R)).toComonObj
  let Γ : H ⊗ H ⟶ H := (sweedlerHopfBrace R).gamma
  let φ : SweedlerFour R ⊗[R] SweedlerFour R →ₗ[R] R :=
    (LinearMap.mul' R R) ∘ₗ
      TensorProduct.map (SweedlerFour.cgHom (R := R)) (SweedlerFour.cxHom (R := R))
  have hpt := congrArg (fun f : H ⊗ H ⟶ H ⊗ H ↦ φ (f (SweedlerFour.x ⊗ₜ[R] SweedlerFour.g))) heq
  change φ ((H ◁ Γ) ((α_ H H H).hom (Coalgebra.comul (R := R) SweedlerFour.x ⊗ₜ[R]
      SweedlerFour.g))) = φ ((H ◁ Γ) ((α_ H H H).hom
        (((β_ H H).hom (Coalgebra.comul (R := R) SweedlerFour.x)) ⊗ₜ[R] SweedlerFour.g))) at hpt
  rw [SweedlerFour.comul_x, map_add, ModuleCat.MonoidalCategory.braiding_hom_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply, TensorProduct.add_tmul,
    TensorProduct.add_tmul] at hpt
  simp only [map_add] at hpt
  change φ (SweedlerFour.g ⊗ₜ[R] Γ (SweedlerFour.x ⊗ₜ[R] SweedlerFour.g)) +
      φ (SweedlerFour.x ⊗ₜ[R] Γ ((1 : SweedlerFour R) ⊗ₜ[R] SweedlerFour.g)) =
    φ (SweedlerFour.x ⊗ₜ[R] Γ (SweedlerFour.g ⊗ₜ[R] SweedlerFour.g)) +
      φ ((1 : SweedlerFour R) ⊗ₜ[R] Γ (SweedlerFour.x ⊗ₜ[R] SweedlerFour.g)) at hpt
  rw [show Γ (SweedlerFour.x ⊗ₜ[R] SweedlerFour.g) = (2 : R) • SweedlerFour.x from
      sweedlerHopfBrace_gamma_x_g R,
    show Γ (SweedlerFour.g ⊗ₜ[R] SweedlerFour.g) = SweedlerFour.g from
      sweedlerHopfBrace_gamma_g_g R] at hpt
  simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, map_smul, SweedlerFour.cgHom_apply,
    SweedlerFour.cxHom_apply, SweedlerFour.g_cg, SweedlerFour.x_cx, SweedlerFour.x_cg,
    SweedlerFour.g_cx, SweedlerFour.one_cg, LinearMap.mul'_apply, smul_eq_mul, mul_zero, zero_mul,
    _root_.mul_one, _root_.one_mul, add_zero] at hpt
  exact h2 hpt

/-- Over `ℚ`, `(sweedlerHopfBrace ℚ).gamma` is not in `IsInCocommClass`. -/
theorem sweedlerHopfBrace_gamma_not_isInCocommClass :
    ¬ IsInCocommClass (sweedlerHopfBrace ℚ).gamma :=
  sweedlerHopfBrace_gamma_not_isInCocommClass_of ℚ (by norm_num)

end SweedlerExample

end OppositeAndSweedler

end Papers.arxiv_2603_22932
