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
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Data.Nat.GCD.Basic

/-!
# Non-Representable Implicit Partial Operations on Abelian Groups and Profinite Integers

This module formalizes Remark 4.4 of Luca Reggio's preprint *On implicit operations and balanced
categories* (`arXiv:2609.15626v1`), showing that in the balanced category `AddCommGrpCat.{0}` of
small abelian groups, unary implicit partial operations on the forgetful functor defined on the
non-representable torsion subfunctor correspond to compatible families over `ZMod n` (profinite
integers), whereas unary implicit total operations correspond to `ℤ`, so representability of the
domain subfunctor cannot be omitted in Theorem 4.2. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_15626.hasESProperty_addCommGrpCat`: `AddCommGrpCat.{0}` satisfies the `ES`
  property.
* `Papers.arxiv_2609_15626.torsionSubfunctor` and `not_isCorepresentable_torsionSubfunctor`:
  the torsion subfunctor of `forget AddCommGrpCat.{0}` and proof that it is not corepresentable.
* `Papers.arxiv_2609_15626.torsionNatTransEquivCompatibleZMod`: bijection between natural
  transformations `torsionSubfunctor.toFunctor ⟶ forget AddCommGrpCat.{0}` and divisibility-
  compatible families in `∀ (n : ℕ) [NeZero n], ZMod n` (the profinite integers `ℤ̂`).
* `Papers.arxiv_2609_15626.implicitTotalOpForgetAbEquivInt`: bijection between unary implicit
  total operations on `forget AddCommGrpCat.{0}` and `ℤ`.
* `Papers.arxiv_2609_15626.torsionParityOp`, `torsionParityPartialOp`, and
  `not_extendsToTotal_torsionParityPartialOp`: the explicit odd-part projection partial operation
  on `torsionSubfunctor` and proof that it does not extend to an implicit total operation.

## Source correspondence

* Section 4, Remark 4.4: `hasESProperty_addCommGrpCat`,
  `torsionSubfunctor`, `not_isCorepresentable_torsionSubfunctor`,
  `torsionNatTransEquivCompatibleZMod`, `exists_torsion_parity_decomp`, `torsionParityOp`,
  `torsionParityPartialOp`, `not_extendsToTotal_torsionParityPartialOp`,
  `implicitTotalOpForgetAbEquivInt`.

## Formalization Notes

None.
-/

public section

open CategoryTheory CategoryTheory.Limits ConcreteCategory

namespace Papers.arxiv_2609_15626

attribute [local instance] ImplicitPartialOp.mono_inc
attribute [local instance] IsExtremalGenerator.extremalEpi_canonical
/-! ### Torsion subfunctor, non-corepresentability, and profinite integer classification -/

/-- The category `AddCommGrpCat.{0}` of small abelian groups satisfies the `ES` property because
every abelian category is balanced. -/
theorem hasESProperty_addCommGrpCat : HasESProperty AddCommGrpCat.{0} :=
  (hasESProperty_iff_balanced AddCommGrpCat.{0}).mpr inferInstance

/-- The torsion subfunctor of the forgetful functor `AddCommGrpCat.{0} ⥤ Type 0`. -/
@[expose, simps]
def torsionSubfunctor : Subfunctor (forget AddCommGrpCat.{0}) where
  obj A := { x : A | ∃ n : ℕ, 0 < n ∧ n • x = 0 }
  map f _ := by
    rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, by change n • f.hom _ = 0; rw [← map_nsmul, hx, map_zero]⟩

/-- The torsion subfunctor `torsionSubfunctor.toFunctor : AddCommGrpCat.{0} ⥤ Type 0` is not
corepresentable, since any universal torsion element annihilated by `n > 0` maps only to elements
annihilated by `n`, missing `1 : ZMod (n + 1)`. -/
theorem not_isCorepresentable_torsionSubfunctor :
    ¬ torsionSubfunctor.toFunctor.IsCorepresentable := by
  rintro ⟨A, ⟨r⟩⟩
  let u : torsionSubfunctor.obj A := r.homEquiv (𝟙 A)
  obtain ⟨n, hn, hu⟩ := u.2
  let B : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod (n + 1))
  let x : torsionSubfunctor.obj B :=
    ⟨(1 : ZMod (n + 1)), n + 1, Nat.succ_pos n, by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  let f : A ⟶ B := r.homEquiv.symm x
  have hmap : torsionSubfunctor.toFunctor.map f u = x := by
    have hcomp := r.homEquiv_comp f (𝟙 A)
    rw [Category.id_comp, Equiv.apply_symm_apply] at hcomp
    exact hcomp.symm
  have hval : f.hom u.1 = (1 : ZMod (n + 1)) := congr_arg Subtype.val hmap
  have hzero : n • (1 : ZMod (n + 1)) = 0 := by
    rw [← hval, ← map_nsmul, hu, map_zero]
  have hcast : (n : ZMod (n + 1)) = 0 := by
    simpa [nsmul_eq_mul] using hzero
  have hn0 : n = 0 := by
    have h1 := congr_arg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.lt_succ_self n), ZMod.val_zero] at h1
    exact h1
  exact hn.ne' hn0

private def zmodUnitTorsion (n : ℕ) [NeZero n] :
    torsionSubfunctor.obj (AddCommGrpCat.of (ZMod n)) :=
  ⟨(1 : ZMod n), n, NeZero.pos n, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

private lemma zmod_addMonoidHom_ext {n : ℕ} {A : Type*} [AddCommGroup A]
    {f g : ZMod n →+ A} (h1 : f 1 = g 1) : f = g := by
  ext z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  have hk : (k : ZMod n) = k • (1 : ZMod n) := by simp [zsmul_eq_mul]
  rw [hk, map_zsmul, map_zsmul, h1]

private def zmodHom (n : ℕ) {A : AddCommGrpCat.{0}} (x : A) (hx : n • x = 0) :
    AddCommGrpCat.of (ZMod n) ⟶ A :=
  let φ₀ : ℤ →+ A := AddMonoidHom.mk' (fun k : ℤ ↦ k • x) (fun a b ↦ add_zsmul x a b)
  AddCommGrpCat.ofHom (ZMod.lift n ⟨φ₀, by change (n : ℤ) • x = 0; rw [natCast_zsmul, hx]⟩)

private lemma zmodHom_apply_one (n : ℕ) {A : AddCommGrpCat.{0}} (x : A) (hx : n • x = 0) :
    (zmodHom n x hx).hom (1 : ZMod n) = x := by
  change ZMod.lift n _ (1 : ZMod n) = x
  rw [← Int.cast_one, ZMod.lift_coe]
  exact one_zsmul x

private lemma nsmul_eq_zero_of_dvd {m n : ℕ} (h : m ∣ n) {A : Type*} [AddCommGroup A] {x : A}
    (hx : m • x = 0) : n • x = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_nsmul, hx, nsmul_zero]

private lemma zmodHom_eval_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    {A : AddCommGrpCat.{0}} {x : A} (hx : m • x = 0)
    (a : { a : ∀ (k : ℕ) [NeZero k], ZMod k //
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n), ZMod.castHom h (ZMod m) (a n) = a m }) :
    (zmodHom n x (nsmul_eq_zero_of_dvd h hx)).hom (a.1 n) = (zmodHom m x hx).hom (a.1 m) := by
  have hhom : (zmodHom n x (nsmul_eq_zero_of_dvd h hx)).hom =
      (zmodHom m x hx).hom.comp (ZMod.castHom h (ZMod m)).toAddMonoidHom := by
    apply zmod_addMonoidHom_ext
    change (zmodHom n x _).hom (1 : ZMod n) =
      (zmodHom m x hx).hom ((ZMod.castHom h (ZMod m)) 1)
    rw [map_one (ZMod.castHom h (ZMod m)), zmodHom_apply_one]
    exact (zmodHom_apply_one m x hx).symm
  calc
    (zmodHom n x (nsmul_eq_zero_of_dvd h hx)).hom (a.1 n) =
        (zmodHom m x hx).hom (ZMod.castHom h (ZMod m) (a.1 n)) := by
      rw [hhom]
      rfl
    _ = (zmodHom m x hx).hom (a.1 m) := by rw [a.2 m n h]

private lemma zmodHom_eval_indep {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {A : AddCommGrpCat.{0}} {x : A} (hx₁ : n₁ • x = 0) (hx₂ : n₂ • x = 0)
    (a : { a : ∀ (k : ℕ) [NeZero k], ZMod k //
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n), ZMod.castHom h (ZMod m) (a n) = a m }) :
    have : NeZero n₁ := ⟨hn₁.ne'⟩
    have : NeZero n₂ := ⟨hn₂.ne'⟩
    (zmodHom n₁ x hx₁).hom (a.1 n₁) = (zmodHom n₂ x hx₂).hom (a.1 n₂) := by
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have : NeZero n₂ := ⟨hn₂.ne'⟩
  have : NeZero (n₁ * n₂) := ⟨(Nat.mul_pos hn₁ hn₂).ne'⟩
  have h1 := zmodHom_eval_of_dvd (dvd_mul_right n₁ n₂) hx₁ a
  have h2 := zmodHom_eval_of_dvd (dvd_mul_left n₂ n₁) hx₂ a
  exact h1.symm.trans h2

private noncomputable def torsionEvalAux
    (a : { a : ∀ (k : ℕ) [NeZero k], ZMod k //
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n), ZMod.castHom h (ZMod m) (a n) = a m })
    (A : AddCommGrpCat.{0}) (x : torsionSubfunctor.obj A) : A :=
  let n : ℕ := Classical.choose x.2
  have hn : 0 < n := (Classical.choose_spec x.2).1
  have hx : n • x.1 = 0 := (Classical.choose_spec x.2).2
  have : NeZero n := ⟨hn.ne'⟩
  (zmodHom n x.1 hx).hom (a.1 n)

private lemma torsionEvalAux_eq
    (a : { a : ∀ (k : ℕ) [NeZero k], ZMod k //
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n), ZMod.castHom h (ZMod m) (a n) = a m })
    (A : AddCommGrpCat.{0}) (x : torsionSubfunctor.obj A) {n : ℕ} (hn : 0 < n) [NeZero n]
    (hx : n • x.1 = 0) :
    torsionEvalAux a A x = (zmodHom n x.1 hx).hom (a.1 n) := by
  let n₀ : ℕ := Classical.choose x.2
  have hn₀ : 0 < n₀ := (Classical.choose_spec x.2).1
  have hx₀ : n₀ • x.1 = 0 := (Classical.choose_spec x.2).2
  exact zmodHom_eval_indep hn₀ hn hx₀ hx a

/-- Natural transformations `torsionSubfunctor.toFunctor ⟶ forget AddCommGrpCat.{0}` are in
bijection with divisibility-compatible families in `∀ (n : ℕ) [NeZero n], ZMod n` (the profinite
integers). -/
noncomputable def torsionNatTransEquivCompatibleZMod :
    (torsionSubfunctor.toFunctor ⟶ forget AddCommGrpCat.{0}) ≃
      { a : ∀ (n : ℕ) [NeZero n], ZMod n //
        ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n), ZMod.castHom h (ZMod m) (a n) = a m } where
  toFun φ :=
    ⟨fun n _ ↦ φ.app (AddCommGrpCat.of (ZMod n)) (zmodUnitTorsion n), fun m n _ _ h ↦ by
      let π : AddCommGrpCat.of (ZMod n) ⟶ AddCommGrpCat.of (ZMod m) :=
        AddCommGrpCat.ofHom (ZMod.castHom h (ZMod m)).toAddMonoidHom
      have hnat := congr_hom (φ.naturality π) (zmodUnitTorsion n)
      have hunit : torsionSubfunctor.toFunctor.map π (zmodUnitTorsion n) = zmodUnitTorsion m := by
        apply Subtype.ext
        exact map_one (ZMod.castHom h (ZMod m))
      change φ.app (AddCommGrpCat.of (ZMod m))
        (torsionSubfunctor.toFunctor.map π (zmodUnitTorsion n)) =
        ZMod.castHom h (ZMod m) (φ.app (AddCommGrpCat.of (ZMod n)) (zmodUnitTorsion n)) at hnat
      rw [hunit] at hnat
      exact hnat.symm⟩
  invFun a :=
    { app A := ↾fun x ↦ torsionEvalAux a A x
      naturality A B f := by
        ext x
        obtain ⟨n, hn, hx⟩ := x.2
        have : NeZero n := ⟨hn.ne'⟩
        have hfx : n • f.hom x.1 = 0 := by rw [← map_nsmul, hx, map_zero]
        change torsionEvalAux a B ⟨f.hom x.1, _⟩ = f.hom (torsionEvalAux a A x)
        rw [torsionEvalAux_eq a B _ hn hfx, torsionEvalAux_eq a A x hn hx]
        have hcomp : (zmodHom n (f.hom x.1) hfx).hom = f.hom.comp (zmodHom n x.1 hx).hom := by
          apply zmod_addMonoidHom_ext
          exact (zmodHom_apply_one n (f.hom x.1) hfx).trans
            (congr_arg f.hom (zmodHom_apply_one n x.1 hx).symm)
        rw [hcomp]
        rfl }
  left_inv φ := by
    ext A x
    obtain ⟨n, hn, hx⟩ := x.2
    have : NeZero n := ⟨hn.ne'⟩
    change torsionEvalAux _ A x = φ.app A x
    rw [torsionEvalAux_eq _ A x hn hx]
    let g : AddCommGrpCat.of (ZMod n) ⟶ A := zmodHom n x.1 hx
    have hnat := congr_hom (φ.naturality g) (zmodUnitTorsion n)
    have hgx : torsionSubfunctor.toFunctor.map g (zmodUnitTorsion n) = x :=
      Subtype.ext (zmodHom_apply_one n x.1 hx)
    change φ.app A (torsionSubfunctor.toFunctor.map g (zmodUnitTorsion n)) =
      g.hom (φ.app (AddCommGrpCat.of (ZMod n)) (zmodUnitTorsion n)) at hnat
    rw [hgx] at hnat
    exact hnat.symm
  right_inv a := by
    apply Subtype.ext
    funext n _
    have hn : 0 < n := NeZero.pos n
    have h1 : n • (zmodUnitTorsion n).1 = 0 := by
      change n • (1 : ZMod n) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    change torsionEvalAux a (AddCommGrpCat.of (ZMod n)) (zmodUnitTorsion n) = a.1 n
    rw [torsionEvalAux_eq a (AddCommGrpCat.of (ZMod n)) (zmodUnitTorsion n) hn h1]
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (a.1 n)
    rw [← hk]
    change ZMod.lift n _ (k : ZMod n) = (k : ZMod n)
    rw [ZMod.lift_coe]
    change k • (1 : ZMod n) = (k : ZMod n)
    simp [zsmul_eq_mul]

/-! ### Explicit non-extendable parity operation and total operations on `AddCommGrpCat.{0}` -/

private theorem exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · obtain ⟨r, rfl⟩ := he
      have hr0 : 0 < r := by omega
      have hlt : r < r + r := by omega
      obtain ⟨k, m, hm, hdecomp⟩ := ih r hlt hr0
      refine ⟨k + 1, m, hm, ?_⟩
      calc
        r + r = 2 * r := by ring
        _ = 2 * (2 ^ k * m) := by rw [hdecomp]
        _ = 2 ^ (k + 1) * m := by ring
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, by ring⟩

/-- Any torsion element `x` in an additive commutative group is annihilated by `2 ^ k * m` for
some `k : ℕ` and odd `m : ℕ` admitting Bézout coefficients `u * 2 ^ k + v * m = 1`. -/
theorem exists_torsion_parity_decomp {A : Type*} [AddCommGroup A] {x : A}
    (hx : ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    ∃ (k m : ℕ) (u v : ℤ), Odd m ∧ (2 ^ k * m) • x = 0 ∧
      u * (2 ^ k : ℤ) + v * (m : ℤ) = 1 := by
  obtain ⟨n, hn, hnx⟩ := hx
  obtain ⟨k, m, hm, rfl⟩ := exists_two_pow_mul_odd n hn
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm).pow_left k
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ k) m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨k, m, Nat.gcdA (2 ^ k) m, Nat.gcdB (2 ^ k) m, hm, hnx, ?_⟩
  rw [mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _)]
  exact hbez.symm

private theorem torsion_parity_well_defined {A : Type*} [AddCommGroup A] (x : A)
    {k₁ m₁ k₂ m₂ : ℕ} {u₁ v₁ u₂ v₂ : ℤ} (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    (hx₁ : (2 ^ k₁ * m₁) • x = 0) (hx₂ : (2 ^ k₂ * m₂) • x = 0)
    (hbez₁ : u₁ * (2 ^ k₁ : ℤ) + v₁ * (m₁ : ℤ) = 1)
    (hbez₂ : u₂ * (2 ^ k₂ : ℤ) + v₂ * (m₂ : ℤ) = 1) :
    (u₁ * (2 ^ k₁ : ℤ)) • x = (u₂ * (2 ^ k₂ : ℤ)) • x := by
  let y₁ : A := (u₁ * (2 ^ k₁ : ℤ)) • x
  let y₂ : A := (u₂ * (2 ^ k₂ : ℤ)) • x
  have hm₁_y₁ : (m₁ : ℤ) • y₁ = 0 := by
    have h1 : (m₁ : ℤ) • y₁ = u₁ • (((2 ^ k₁ * m₁ : ℕ) : ℤ) • x) := by
      dsimp [y₁]
      rw [← mul_zsmul, ← mul_zsmul]
      congr 1
      ring
    rw [h1, natCast_zsmul, hx₁, zsmul_zero]
  have hm₂_y₂ : (m₂ : ℤ) • y₂ = 0 := by
    have h2 : (m₂ : ℤ) • y₂ = u₂ • (((2 ^ k₂ * m₂ : ℕ) : ℤ) • x) := by
      dsimp [y₂]
      rw [← mul_zsmul, ← mul_zsmul]
      congr 1
      ring
    rw [h2, natCast_zsmul, hx₂, zsmul_zero]
  have hk₁_y₁ : ((2 ^ k₁ : ℕ) : ℤ) • y₁ = ((2 ^ k₁ : ℕ) : ℤ) • x := by
    have hsub : ((2 ^ k₁ : ℕ) : ℤ) • y₁ - ((2 ^ k₁ : ℕ) : ℤ) • x =
        (-v₁) • (((2 ^ k₁ * m₁ : ℕ) : ℤ) • x) := by
      calc
        ((2 ^ k₁ : ℕ) : ℤ) • y₁ - ((2 ^ k₁ : ℕ) : ℤ) • x =
            ((2 ^ k₁ : ℕ) : ℤ) • ((u₁ * (2 ^ k₁ : ℤ)) • x) - ((2 ^ k₁ : ℕ) : ℤ) • x := rfl
        _ = (((2 ^ k₁ : ℕ) : ℤ) * (u₁ * (2 ^ k₁ : ℤ)) - ((2 ^ k₁ : ℕ) : ℤ)) • x := by
            rw [← mul_zsmul, sub_eq_add_neg, (sub_zsmul x _ _).symm]
        _ = (-v₁ * ((2 ^ k₁ * m₁ : ℕ) : ℤ)) • x := by
            congr 1
            push_cast
            calc
              (2 ^ k₁ : ℤ) * (u₁ * 2 ^ k₁) - 2 ^ k₁ =
                  (u₁ * 2 ^ k₁ - 1) * 2 ^ k₁ := by ring
              _ = (u₁ * 2 ^ k₁ - (u₁ * 2 ^ k₁ + v₁ * m₁)) * 2 ^ k₁ := by rw [hbez₁]
              _ = -v₁ * (2 ^ k₁ * m₁) := by ring
        _ = (-v₁) • (((2 ^ k₁ * m₁ : ℕ) : ℤ) • x) := mul_zsmul _ _ _
    rw [sub_eq_zero.mp (hsub.trans (by rw [natCast_zsmul, hx₁, zsmul_zero]))]
  have hk₂_y₂ : ((2 ^ k₂ : ℕ) : ℤ) • y₂ = ((2 ^ k₂ : ℕ) : ℤ) • x := by
    have hsub : ((2 ^ k₂ : ℕ) : ℤ) • y₂ - ((2 ^ k₂ : ℕ) : ℤ) • x =
        (-v₂) • (((2 ^ k₂ * m₂ : ℕ) : ℤ) • x) := by
      calc
        ((2 ^ k₂ : ℕ) : ℤ) • y₂ - ((2 ^ k₂ : ℕ) : ℤ) • x =
            ((2 ^ k₂ : ℕ) : ℤ) • ((u₂ * (2 ^ k₂ : ℤ)) • x) - ((2 ^ k₂ : ℕ) : ℤ) • x := rfl
        _ = (((2 ^ k₂ : ℕ) : ℤ) * (u₂ * (2 ^ k₂ : ℤ)) - ((2 ^ k₂ : ℕ) : ℤ)) • x := by
            rw [← mul_zsmul, sub_eq_add_neg, (sub_zsmul x _ _).symm]
        _ = (-v₂ * ((2 ^ k₂ * m₂ : ℕ) : ℤ)) • x := by
            congr 1
            push_cast
            calc
              (2 ^ k₂ : ℤ) * (u₂ * 2 ^ k₂) - 2 ^ k₂ =
                  (u₂ * 2 ^ k₂ - 1) * 2 ^ k₂ := by ring
              _ = (u₂ * 2 ^ k₂ - (u₂ * 2 ^ k₂ + v₂ * m₂)) * 2 ^ k₂ := by rw [hbez₂]
              _ = -v₂ * (2 ^ k₂ * m₂) := by ring
        _ = (-v₂) • (((2 ^ k₂ * m₂ : ℕ) : ℤ) • x) := mul_zsmul _ _ _
    rw [sub_eq_zero.mp (hsub.trans (by rw [natCast_zsmul, hx₂, zsmul_zero]))]
  let k : ℕ := max k₁ k₂
  have hk_diff : ((2 ^ k : ℕ) : ℤ) • (y₁ - y₂) = 0 := by
    rw [zsmul_sub]
    have hpow₁ : 2 ^ k = 2 ^ (k - k₁) * 2 ^ k₁ := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_left k₁ k₂)]
    have hpow₂ : 2 ^ k = 2 ^ (k - k₂) * 2 ^ k₂ := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_right k₁ k₂)]
    have hleft : ((2 ^ k : ℕ) : ℤ) • y₁ = ((2 ^ k : ℕ) : ℤ) • x := by
      rw [hpow₁, Nat.cast_mul, mul_zsmul, hk₁_y₁, ← mul_zsmul]
    have hright : ((2 ^ k : ℕ) : ℤ) • y₂ = ((2 ^ k : ℕ) : ℤ) • x := by
      rw [hpow₂, Nat.cast_mul, mul_zsmul, hk₂_y₂, ← mul_zsmul]
    rw [hleft, hright, sub_self]
  have hm_diff : ((m₁ * m₂ : ℕ) : ℤ) • (y₁ - y₂) = 0 := by
    rw [zsmul_sub, Nat.cast_mul]
    have hleft : ((m₁ : ℤ) * (m₂ : ℤ)) • y₁ = 0 := by
      rw [mul_comm, mul_zsmul, hm₁_y₁, zsmul_zero]
    have hright : ((m₁ : ℤ) * (m₂ : ℤ)) • y₂ = 0 := by
      rw [mul_zsmul, hm₂_y₂, zsmul_zero]
    rw [hleft, hright, sub_self]
  have hcop : Nat.Coprime (2 ^ k) (m₁ * m₂) :=
    (Nat.coprime_two_left.mpr (hm₁.mul hm₂)).pow_left k
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ k) (m₁ * m₂)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hcomb : y₁ - y₂ =
      Nat.gcdA (2 ^ k) (m₁ * m₂) • (((2 ^ k : ℕ) : ℤ) • (y₁ - y₂)) +
        Nat.gcdB (2 ^ k) (m₁ * m₂) • (((m₁ * m₂ : ℕ) : ℤ) • (y₁ - y₂)) := by
    rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, mul_comm (Nat.gcdA _ _),
      mul_comm (Nat.gcdB _ _), ← hbez, one_zsmul]
  rw [hk_diff, hm_diff, zsmul_zero, zsmul_zero, add_zero] at hcomb
  exact sub_eq_zero.mp hcomb

/-- The natural transformation `torsionSubfunctor.toFunctor ⟶ forget AddCommGrpCat.{0}`
projecting each torsion element onto its odd-order primary component (corresponding to the
profinite integer with `2`-adic component `0` and `p`-adic component `1` for all odd primes
`p`). -/
noncomputable def torsionParityOp :
    torsionSubfunctor.toFunctor ⟶ forget AddCommGrpCat.{0} where
  app A := ↾fun x ↦
    let h := exists_torsion_parity_decomp x.2
    let k := Classical.choose h
    let h1 := Classical.choose_spec h
    let m := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let u := Classical.choose h2
    (u * (2 ^ k : ℤ)) • x.1
  naturality A B f := by
    ext x
    let h := exists_torsion_parity_decomp x.2
    let k := Classical.choose h
    let h1 := Classical.choose_spec h
    let m := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let u := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let v := Classical.choose h3
    obtain ⟨hm, hxm, hbez⟩ := Classical.choose_spec h3
    let hy := exists_torsion_parity_decomp (torsionSubfunctor.map f x.2)
    let ky := Classical.choose hy
    let hy1 := Classical.choose_spec hy
    let my := Classical.choose hy1
    let hy2 := Classical.choose_spec hy1
    let uy := Classical.choose hy2
    let hy3 := Classical.choose_spec hy2
    let vy := Classical.choose hy3
    obtain ⟨hmy, hym, hbezy⟩ := Classical.choose_spec hy3
    have hfxm : (2 ^ k * m) • (f.hom x.1) = 0 := by
      rw [← map_nsmul, hxm, map_zero]
    change (uy * (2 ^ ky : ℤ)) • (f.hom x.1) = f.hom ((u * (2 ^ k : ℤ)) • x.1)
    rw [torsion_parity_well_defined (f.hom x.1) hmy hm hym hfxm hbezy hbez, map_zsmul]

/-- Explicit formula for `torsionParityOp.app A x` in terms of any decomposition
`(2 ^ k * m) • x = 0` with `Odd m` and `u * 2 ^ k + v * m = 1`. -/
theorem torsionParityOp_app_eq {A : AddCommGrpCat.{0}} (x : torsionSubfunctor.obj A)
    {k m : ℕ} {u v : ℤ} (hm : Odd m) (hx : (2 ^ k * m) • x.1 = 0)
    (hbez : u * (2 ^ k : ℤ) + v * (m : ℤ) = 1) :
    torsionParityOp.app A x = (u * (2 ^ k : ℤ)) • x.1 := by
  let h := exists_torsion_parity_decomp x.2
  let k₀ := Classical.choose h
  let h1 := Classical.choose_spec h
  let m₀ := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let u₀ := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let v₀ := Classical.choose h3
  obtain ⟨hm₀, hx₀, hbez₀⟩ := Classical.choose_spec h3
  change (u₀ * (2 ^ k₀ : ℤ)) • x.1 = (u * (2 ^ k : ℤ)) • x.1
  exact torsion_parity_well_defined x.1 hm₀ hm hx₀ hx hbez₀ hbez

/-- `torsionParityOp` vanishes on every `2 ^ k`-torsion group `ZMod (2 ^ k)`. -/
theorem torsionParityOp_app_zmod_two_pow (k : ℕ)
    (x : torsionSubfunctor.obj (AddCommGrpCat.of (ZMod (2 ^ k)))) :
    torsionParityOp.app (AddCommGrpCat.of (ZMod (2 ^ k))) x = 0 := by
  have hx : (2 ^ k * 1) • x.1 = 0 := by
    rw [Nat.mul_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [torsionParityOp_app_eq x (u := 0) (v := 1) ⟨0, rfl⟩ hx (by ring)]
  simp

/-- `torsionParityOp` acts as the identity on every `m`-torsion group `ZMod m` with odd `m`. -/
theorem torsionParityOp_app_zmod_odd {m : ℕ} (hm : Odd m)
    (x : torsionSubfunctor.obj (AddCommGrpCat.of (ZMod m))) :
    torsionParityOp.app (AddCommGrpCat.of (ZMod m)) x = x.1 := by
  have hx : (2 ^ 0 * m) • x.1 = 0 := by
    rw [pow_zero, Nat.one_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [torsionParityOp_app_eq x (u := 1) (v := 0) hm hx (by ring)]
  simp

/-- The unary implicit partial operation on `forget AddCommGrpCat.{0}` with domain
`torsionSubfunctor` given by `torsionParityOp`. -/
noncomputable def torsionParityPartialOp :
    ImplicitPartialOp (forget AddCommGrpCat.{0}) PUnit where
  dom := torsionSubfunctor.toFunctor
  inc := { app _ := ↾fun x _ ↦ x.1 }
  mono_inc := by
    rw [NatTrans.mono_iff_mono_app]
    intro A
    rw [mono_iff_injective]
    intro x y hxy
    exact Subtype.ext (congr_fun hxy PUnit.unit)
  op := torsionParityOp

/-- Although `AddCommGrpCat.{0}` is balanced (satisfies `ES`), the non-representable implicit
partial operation `torsionParityPartialOp` does not extend to an implicit total operation. -/
theorem not_extendsToTotal_torsionParityPartialOp :
    ¬ torsionParityPartialOp.ExtendsToTotal := by
  rintro ⟨g, hg⟩
  let c : ℤ := g.app (AddCommGrpCat.of ℤ) (fun _ ↦ (1 : ℤ))
  have heval : ∀ (n : ℕ) [NeZero n],
      g.app (AddCommGrpCat.of (ZMod n)) (fun _ ↦ (1 : ZMod n)) = (c : ZMod n) := by
    intro n _
    let π : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod n) :=
      AddCommGrpCat.ofHom (Int.castAddHom (ZMod n))
    have hnat := congr_hom (g.naturality π) (fun _ : PUnit ↦ (1 : ℤ))
    change (g.app (AddCommGrpCat.of (ZMod n)))
      ((functorPower (forget AddCommGrpCat.{0}) PUnit).map π (fun _ ↦ (1 : ℤ))) =
      (forget AddCommGrpCat.{0}).map π c at hnat
    have h1 : (functorPower (forget AddCommGrpCat.{0}) PUnit).map π (fun _ ↦ (1 : ℤ)) =
        fun _ ↦ (1 : ZMod n) := by
      funext _
      change ((1 : ℤ) : ZMod n) = 1
      exact Int.cast_one
    have h2 : (forget AddCommGrpCat.{0}).map π c = (c : ZMod n) := rfl
    rw [h1, h2] at hnat
    exact hnat
  have hdvd : ∀ k : ℕ, ((2 ^ k : ℕ) : ℤ) ∣ c := by
    intro k
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
    let xk : torsionSubfunctor.obj (AddCommGrpCat.of (ZMod (2 ^ k))) :=
      ⟨(1 : ZMod (2 ^ k)), 2 ^ k, pow_pos two_pos k, by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
    have hgk := congr_hom (NatTrans.congr_app hg (AddCommGrpCat.of (ZMod (2 ^ k)))) xk
    change g.app (AddCommGrpCat.of (ZMod (2 ^ k))) (fun _ ↦ (1 : ZMod (2 ^ k))) =
      torsionParityOp.app (AddCommGrpCat.of (ZMod (2 ^ k))) xk at hgk
    rw [heval (2 ^ k), torsionParityOp_app_zmod_two_pow k xk] at hgk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c (2 ^ k)).mp hgk
  have hc0 : c = 0 := by
    by_contra hcne
    have hle : 2 ^ c.natAbs ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hcne) (Int.ofNat_dvd_left.mp (hdvd c.natAbs))
    exact Nat.not_lt_of_ge hle Nat.lt_two_pow_self
  let x3 : torsionSubfunctor.obj (AddCommGrpCat.of (ZMod 3)) :=
    ⟨(1 : ZMod 3), 3, by omega, by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have hg3 := congr_hom (NatTrans.congr_app hg (AddCommGrpCat.of (ZMod 3))) x3
  change g.app (AddCommGrpCat.of (ZMod 3)) (fun _ ↦ (1 : ZMod 3)) =
    torsionParityOp.app (AddCommGrpCat.of (ZMod 3)) x3 at hg3
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  rw [heval 3, torsionParityOp_app_zmod_odd hodd3 x3, hc0, Int.cast_zero] at hg3
  exact zero_ne_one hg3

/-- Unary implicit total operations on the forgetful functor `AddCommGrpCat.{0} ⥤ Type 0` are in
bijection with `ℤ`. -/
def implicitTotalOpForgetAbEquivInt :
    ImplicitTotalOp (forget AddCommGrpCat.{0}) PUnit ≃ ℤ where
  toFun g := g.app (AddCommGrpCat.of ℤ) (fun _ ↦ (1 : ℤ))
  invFun c :=
    { app A := ↾fun α ↦ c • (α PUnit.unit : (forget AddCommGrpCat.{0}).obj A)
      naturality A B f := by
        ext α
        exact (map_zsmul f.hom c (α PUnit.unit : (forget AddCommGrpCat.{0}).obj A)).symm }
  left_inv g := by
    ext A α
    let a₀ : (forget AddCommGrpCat.{0}).obj A := α PUnit.unit
    let φ : AddCommGrpCat.of ℤ ⟶ A :=
      AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun n : ℤ ↦ (n • a₀ : (forget AddCommGrpCat.{0}).obj A))
          (fun a b ↦ add_zsmul a₀ a b))
    have hnat := congr_hom (g.naturality φ) (fun _ : PUnit ↦ (1 : ℤ))
    change (g.app A) ((functorPower (forget AddCommGrpCat.{0}) PUnit).map φ (fun _ ↦ (1 : ℤ))) =
      (forget AddCommGrpCat.{0}).map φ (g.app (AddCommGrpCat.of ℤ) (fun _ ↦ (1 : ℤ))) at hnat
    have hmap : (functorPower (forget AddCommGrpCat.{0}) PUnit).map φ (fun _ ↦ (1 : ℤ)) = α := by
      funext _
      change φ.hom (1 : ℤ) = a₀
      simp [φ]
    rw [hmap] at hnat
    exact hnat.symm
  right_inv c := by
    simp

end Papers.arxiv_2609_15626
