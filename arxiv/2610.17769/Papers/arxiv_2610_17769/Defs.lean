module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "Quandles with
   isomorphic representation categories", arXiv:2610.17769 (v1),
   https://arxiv.org/abs/2610.17769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Injectivity
public import PaperLib.Algebra.Quandle.Representations

/-!
# Shared Quandle Definitions for `arXiv:2610.17769`

Paper-specific carrier definitions and examples from Section 2 of Mohamad Maassarani,
*"Quandles with isomorphic representation categories"* (`arXiv:2610.17769v1`):

- `Papers.arxiv_2610_17769.ThreeElemQuandle`: the concrete `3`-element non-injective finite
  quandle (`0` swaps `1` and `2`, while `1` and `2` act as the identity), witnessing Section 2
  (`Quandles_with_isomorphic_representation_categories.tex`, line 112).
- `Papers.arxiv_2610_17769.coprimeMulAddAut` and
  `Papers.arxiv_2610_17769.finiteAbelianAlexander`: the finite abelian Alexander quandle
  `Al(A, t)` (`x ◃ y = (1 - t) • x + t • y`) for a finite abelian group `A` and `t : ℕ` coprime
  to `Nat.card A` (Example 2.3, lines 144–148).
- `Papers.arxiv_2610_17769.zmod5Two` and `Papers.arxiv_2610_17769.zmod5Three`: the units `2`
  and `3` in `(ZMod 5)ˣ` (Example 2.3, line 147).
-/

public section

open scoped Quandles

namespace Papers.arxiv_2610_17769

/-- Carrier wrapper for the concrete `3`-element non-injective quandle (`0` swaps `1` and `2`;
`1` and `2` act trivially). -/
@[ext]
structure ThreeElemQuandle where
  /-- Wraps a `Fin 3` index into `ThreeElemQuandle`. -/
  ofFin ::
  /-- Underlying `Fin 3` index. -/
  val : Fin 3
  deriving DecidableEq

/-- `ThreeElemQuandle` is finite. -/
instance : Finite ThreeElemQuandle :=
  Finite.of_equiv (Fin 3) ⟨ThreeElemQuandle.ofFin, ThreeElemQuandle.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ThreeElemQuandle` carries a `Fintype` instance. -/
instance : Fintype ThreeElemQuandle :=
  Fintype.ofEquiv (Fin 3) ⟨ThreeElemQuandle.ofFin, ThreeElemQuandle.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ThreeElemQuandle` has `Fintype.card` equal to `3`. -/
@[simp]
theorem fintypeCard_threeElemQuandle : Fintype.card ThreeElemQuandle = 3 :=
  Fintype.card_of_bijective
    (Function.bijective_iff_has_inverse.mpr ⟨ThreeElemQuandle.ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- `ThreeElemQuandle` has cardinality `3`. -/
theorem card_threeElemQuandle : Nat.card ThreeElemQuandle = 3 := by
  simp

/-- Quandle structure on `ThreeElemQuandle`. -/
@[instance_reducible]
instance instQuandleThreeElemQuandle : Quandle ThreeElemQuandle where
  act x y :=
    ⟨if x.val = 0 then (if y.val = 1 then 2 else if y.val = 2 then 1 else 0) else y.val⟩
  invAct x y :=
    ⟨if x.val = 0 then (if y.val = 1 then 2 else if y.val = 2 then 1 else 0) else y.val⟩
  self_distrib {x y z} := by
    cases x with | ofFin a =>
    cases y with | ofFin b =>
    cases z with | ofFin c =>
    ext
    revert a b c
    decide
  left_inv x y := by
    cases x with | ofFin a =>
    cases y with | ofFin b =>
    ext
    revert a b
    decide
  right_inv x y := by
    cases x with | ofFin a =>
    cases y with | ofFin b =>
    ext
    revert a b
    decide
  fix {x} := by
    cases x with | ofFin a =>
    ext
    revert a
    decide

@[simp]
theorem threeElemQuandle_act_ofFin (a b : Fin 3) :
    (ThreeElemQuandle.ofFin a ◃ ThreeElemQuandle.ofFin b) =
      ThreeElemQuandle.ofFin
        (if a = 0 then (if b = 1 then 2 else if b = 2 then 1 else 0) else b) :=
  rfl

/-- Multiplication by `t : ℕ` on a finite abelian group `A` with `Nat.Coprime t (Nat.card A)`
defines an additive automorphism `AddAut A`. -/
@[expose]
noncomputable def coprimeMulAddAut (A : Type*) [AddCommGroup A] [Finite A]
    (t : ℕ) (ht : Nat.Coprime t (Nat.card A)) : AddAut A :=
  let n := Nat.card A
  let f : A →+ A :=
    { toFun := fun a ↦ t • a
      map_zero' := nsmul_zero t
      map_add' := fun a b ↦ nsmul_add a b t }
  have hbij : Function.Bijective f := by
    refine (Finite.injective_iff_bijective).mp fun a b hab ↦ ?_
    have hsub : t • (a - b) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr hab
    have hcard : n • (a - b) = 0 := by
      have : Fintype A := Fintype.ofFinite A
      change Nat.card A • (a - b) = 0
      rw [Nat.card_eq_fintype_card]
      exact card_nsmul_eq_zero
    have hbez : (1 : ℤ) • (a - b) = 0 := by
      have hg : ((Nat.gcd t n : ℕ) : ℤ) = (t : ℤ) * Nat.gcdA t n + (n : ℤ) * Nat.gcdB t n :=
        Nat.gcd_eq_gcd_ab t n
      rw [ht.gcd_eq_one, Nat.cast_one] at hg
      have hl : ((t : ℤ) * Nat.gcdA t n + (n : ℤ) * Nat.gcdB t n) • (a - b) = 0 := by
        rw [add_zsmul, mul_zsmul, mul_zsmul, zsmul_comm, natCast_zsmul, hsub, zsmul_zero,
          zsmul_comm, natCast_zsmul, hcard, zsmul_zero, add_zero]
      rwa [← hg] at hl
    rw [one_zsmul] at hbez
    exact sub_eq_zero.mp hbez
  AddEquiv.ofBijective f hbij

@[simp]
theorem coprimeMulAddAut_apply {A : Type*} [AddCommGroup A] [Finite A]
    (t : ℕ) (ht : Nat.Coprime t (Nat.card A)) (a : A) :
    coprimeMulAddAut A t ht a = t • a :=
  rfl

/-- Finite abelian Alexander quandle `Al(A, t)` (`x ◃ y = (1 - t) • x + t • y`) for a finite
abelian group `A` and `t : ℕ` coprime to `Nat.card A`. -/
noncomputable abbrev finiteAbelianAlexander (A : Type*) [AddCommGroup A] [Finite A]
    (t : ℕ) (ht : Nat.Coprime t (Nat.card A)) : Type _ :=
  Quandle.AddAlexander A (coprimeMulAddAut A t ht)

/-- The unit `2` in `(ZMod 5)ˣ`. -/
@[expose]
def zmod5Two : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- The unit `3` in `(ZMod 5)ˣ`. -/
@[expose]
def zmod5Three : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)

@[simp]
theorem coe_zmod5Two : (zmod5Two : ZMod 5) = 2 := by
  simp [zmod5Two]

@[simp]
theorem coe_zmod5Three : (zmod5Three : ZMod 5) = 3 := by
  simp [zmod5Three]

end Papers.arxiv_2610_17769

end
