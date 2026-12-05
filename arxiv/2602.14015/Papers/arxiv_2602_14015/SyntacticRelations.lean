module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.GroupTheory.DedekindFinite
public import Papers.arxiv_2602_14015.Defs

/-!
# Propositions 1–3, Condition (*), Dedekind Finiteness, and Preordered Groups

This module proves the core algebraic and categorical characterizations of syntactic relations and
zero-classes from Sections 2–3 of *On the zero-classes of monoid semi-congruences*
(`arXiv:2602.14015`):

- **Internal relations in `Monoid` and `MonCat`**: Equivalence between `IsMonoidInternalRel`,
  `Submonoid (A × A)`, and `IsRealizedInMonCat`.
- **Proposition 1**: `syntacticCon M` is an internal equivalence relation, `syntacticPreorderRel M`
  is an internal preorder, `mRel M` is reflexive iff `1 ∈ M`, `mRel M` is closed under left and
  right multiplication, multiplication-compatibility criterion for `mRel M`, and the sharp
  repaired criterion for `IsMonoidInternalRel (mRel M)` (requiring `1 ∈ M` as well).
- **Propositions 2 & 3**: Characterizations of normal submonoids (`M = [1]_{~_M}`), positive cones
  (`M = [1]_{≤_M}`), clots (`M = [1]_{R_M}` when `R_M` is internal), condition `(R)`, and
  conjugation closure in groups.
- **Section 3 criteria & Remark 1**: Trivial submonoids `⊥` and `⊤`, condition `(*)` implying
  that `R_M` is a semi-congruence, Dedekind finiteness implying `(*)`, and the group/normal-subgroup
  and preordered-group specializations.

## Main declarations

- `isRealizedInMonCat_iff_isMonoidInternalRel`, `isInternalPreorder_iff_exists_preorder_mono`,
  `isNormalSubmonoid_iff_exists_isInternalEquivalence`.
- `syntacticCon_isInternalEquivalence`, `syntacticPreorderRel_isInternalPreorder`,
  `isRefl_mRel_iff`, `mRel.mul_right`, `mRel.mul_left`, `isMulCompatible_mRel_iff`,
  `isMonoidInternalRel_mRel_iff`.
- `isNormalSubmonoid_iff_zeroClass_syntacticCon`,
  `isPositiveCone_iff_zeroClass_syntacticPreorder`, `IsClot.zeroClass_mRel`,
  `isClot_of_isMonoidInternalRel_mRel`, `zeroClass_mRel_eq_iff_conditionR`,
  `conditionR_iff_isConjugationClosed`.
- `isSemiCongruence_mRel_bot`, `isSemiCongruence_mRel_top`,
  `ConditionStar.isSemiCongruence_mRel`, `IsDedekindFiniteMonoid.conditionStar`,
  `conditionR_subgroup_iff_normal`, `mRel_subgroup_iff_of_normal`,
  `groupDivPreorder_isInternalPreorder`.

## Source correspondence

- `main.tex`, Proposition 1 (lines 90–111), Proposition 2
  (lines 121–134), Proposition 3 (lines 157–181), Section 3 (lines 229–261).

## Formalization notes

- **Proposition 1(5)** (`main.tex:97–110`): the displayed multiplication-compatibility condition
  characterizes `IsMulCompatible (mRel M)` for any subset `M`, while `IsMonoidInternalRel (mRel M)`
  (being a submonoid of `A × A` / internal relation in `MonCat`) additionally requires `1 ∈ M`.
  See `isMulCompatible_mRel_iff`, `isMonoidInternalRel_mRel_iff`, and `Examples.lean`.
- **Proposition 1(4)** (`main.tex:96`): `mRel.mul_right` and `mRel.mul_left` hold for every subset
  `M` without requiring `1 ∈ M`.
-/

public section

namespace Papers.arxiv_2602_14015

open CategoryTheory

universe u

section InternalRelBridges

/-- A binary relation `S` on `A` is an internal relation in `Monoid` iff `{(a, b) | S a b}` is
the carrier of a submonoid of `A × A`. -/
theorem isMonoidInternalRel_iff_exists_submonoid {A : Type*} [MulOneClass A]
    (S : A → A → Prop) :
    IsMonoidInternalRel S ↔ ∃ R : Submonoid (A × A), ∀ a b : A, S a b ↔ (a, b) ∈ R := by
  refine ⟨fun hS ↦ ⟨relSubmonoid hS, fun a b ↦ ?_⟩, fun ⟨R, hR⟩ ↦ ?_⟩
  · exact (mem_relSubmonoid_iff hS (p := (a, b))).symm
  · refine isMonoidInternalRel_iff.mpr
      ⟨(hR 1 1).mpr R.one_mem, isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ ?_⟩
    exact (hR (a * a') (b * b')).mpr (R.mul_mem ((hR a b).mp hab) ((hR a' b').mp ha'b'))

/-- A binary relation `S` on a monoid `A : Type u` is realized by a jointly monomorphic pair
`r₁, r₂ : R ⟶ MonCat.of A` in `MonCat.{u}` if and only if `IsMonoidInternalRel S`. -/
theorem isRealizedInMonCat_iff_isMonoidInternalRel {A : Type u} [Monoid A] (S : A → A → Prop) :
    IsRealizedInMonCat (X := MonCat.of A) S ↔ IsMonoidInternalRel S := by
  rw [isRealizedInMonCat_iff]
  constructor
  · rintro ⟨R, r₁, r₂, _, hrel⟩
    refine isMonoidInternalRel_iff.mpr ⟨?_, isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ ?_⟩
    · exact (hrel 1 1).mpr ⟨1, map_one r₁.hom, map_one r₂.hom⟩
    · obtain ⟨z, hz₁, hz₂⟩ := (hrel a b).mp hab
      obtain ⟨w, hw₁, hw₂⟩ := (hrel a' b').mp ha'b'
      exact (hrel (a * a') (b * b')).mpr ⟨z * w, by rw [map_mul, hz₁, hw₁],
        by rw [map_mul, hz₂, hw₂]⟩
  · intro hS
    let R : MonCat.{u} := MonCat.of (relSubmonoid hS)
    let r₁ : R ⟶ MonCat.of A := MonCat.ofHom ((MonoidHom.fst A A).comp (relSubmonoid hS).subtype)
    let r₂ : R ⟶ MonCat.of A := MonCat.ofHom ((MonoidHom.snd A A).comp (relSubmonoid hS).subtype)
    refine ⟨R, r₁, r₂, ?_, fun a b ↦ ?_⟩
    · rw [isMonCatInternalRel_iff]
      intro W f g h₁ h₂
      refine MonCat.ext fun w ↦ ?_
      have hw₁ := ConcreteCategory.congr_hom h₁ w
      have hw₂ := ConcreteCategory.congr_hom h₂ w
      exact Subtype.ext (Prod.ext hw₁ hw₂)
    · constructor
      · intro hab
        exact ⟨⟨(a, b), (mem_relSubmonoid_iff hS).mpr hab⟩, rfl, rfl⟩
      · rintro ⟨⟨⟨a', b'⟩, hp⟩, rfl, rfl⟩
        exact (mem_relSubmonoid_iff hS).mp hp

/-- A binary relation `P` on `A` is an internal preorder if and only if it is the relation of a
`Preorder A` with left- and right-monotone multiplication (`MulLeftMono A`, `MulRightMono A`). -/
theorem isInternalPreorder_iff_exists_preorder_mono {A : Type*} [MulOneClass A]
    (P : A → A → Prop) :
    IsInternalPreorder P ↔
      ∃ inst : Preorder A,
        @MulLeftMono A _ inst.toLE ∧ @MulRightMono A _ inst.toLE ∧
          ∀ a b : A, P a b ↔ inst.le a b := by
  constructor
  · intro hP
    let inst : Preorder A :=
      { le := P
        le_refl := hP.refl
        le_trans := fun _ _ _ hab hbc ↦ hP.trans hab hbc }
    refine ⟨inst, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
    · exact @CovariantClass.mk A A (· * ·) inst.le fun a _ _ hbc ↦ hP.mul (hP.refl a) hbc
    · exact @CovariantClass.mk A A (Function.swap (· * ·)) inst.le fun a _ _ hbc ↦
        hP.mul hbc (hP.refl a)
  · rintro ⟨inst, hL, hR, hP⟩
    refine isInternalPreorder_iff.mpr ⟨fun a ↦ (hP a a).mpr (inst.le_refl a),
      fun a b c hab hbc ↦ (hP a c).mpr (inst.le_trans a b c ((hP a b).mp hab) ((hP b c).mp hbc)),
      isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ (hP (a * a') (b * b')).mpr ?_⟩
    have h1 : inst.le (a * a') (a * b') := hL.elim a ((hP a' b').mp ha'b')
    have h2 : inst.le (a * b') (b * b') := hR.elim b' ((hP a b).mp hab)
    exact inst.le_trans _ _ _ h1 h2

/-- A submonoid `M` is normal if and only if it is the zero-class of an internal equivalence
relation on `A`. -/
theorem isNormalSubmonoid_iff_exists_isInternalEquivalence {A : Type*} [MulOneClass A]
    (M : Submonoid A) :
    IsNormalSubmonoid M ↔
      ∃ E : A → A → Prop, IsInternalEquivalence E ∧ (M : Set A) = zeroClass E := by
  rw [isNormalSubmonoid_iff]
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨fun a b ↦ E a b, Con.isInternalEquivalence E, hE⟩
  · rintro ⟨E, hE, hEq⟩
    refine ⟨hE.toCon, ?_⟩
    simpa only [IsInternalEquivalence.toCon_apply] using hEq

end InternalRelBridges

section Proposition1

section MonoidForm

variable {A : Type*} [Monoid A]

/-- **Proposition 1(1)**: For any subset `M` of a monoid `A`, the $M$-congruence `syntacticCon M`
is an internal equivalence relation on `A`. -/
theorem syntacticCon_isInternalEquivalence (M : Set A) :
    IsInternalEquivalence (fun a b : A ↦ syntacticCon M a b) :=
  Con.isInternalEquivalence (syntacticCon M)

/-- **Proposition 1(2)**: For any subset `M` of a monoid `A`, the $M$-preorder
`syntacticPreorderRel M` is an internal preorder on `A`. -/
theorem syntacticPreorderRel_isInternalPreorder (M : Set A) :
    IsInternalPreorder (syntacticPreorderRel M) := by
  refine isInternalPreorder_iff.mpr
    ⟨fun a ↦ syntacticPreorderRel_iff.mpr fun _ _ h ↦ h,
      fun a b c hab hbc ↦ syntacticPreorderRel_iff.mpr fun x y h ↦
        (syntacticPreorderRel_iff.mp hbc) x y ((syntacticPreorderRel_iff.mp hab) x y h),
      isMulCompatible_iff.mpr fun a b a' b' h₁ h₂ ↦ syntacticPreorderRel_iff.mpr fun x y h ↦ ?_⟩
  have h₁' := (syntacticPreorderRel_iff.mp h₁) x (a' * y) (by simpa only [mul_assoc] using h)
  have h₂' := (syntacticPreorderRel_iff.mp h₂) (x * b) y (by simpa only [mul_assoc] using h₁')
  simpa only [mul_assoc] using h₂'

/-- **Proposition 1(3)**: `mRel M` is reflexive on `A` if and only if `1 ∈ M`. -/
theorem isRefl_mRel_iff (M : Set A) : (∀ a : A, mRel M a a) ↔ (1 : A) ∈ M := by
  constructor
  · intro h
    simpa only [one_mul, mul_one] using (mRel_iff.mp (h 1)) 1 1 (by rw [one_mul, mul_one])
  · intro h1 a
    refine mRel_iff.mpr fun x y hxy ↦ ?_
    simpa only [hxy] using h1

/-- **Proposition 1(4)** (right multiplication, generalized without requiring `1 ∈ M`):
`a R_M b` implies `(a * c) R_M (b * c)`. -/
theorem mRel.mul_right {M : Set A} {a b : A} (h : mRel M a b) (c : A) :
    mRel M (a * c) (b * c) :=
  mRel_iff.mpr fun x y hxy ↦ by
    simpa only [mul_assoc] using (mRel_iff.mp h) x (c * y) (by simpa only [mul_assoc] using hxy)

/-- **Proposition 1(4)** (left multiplication, generalized without requiring `1 ∈ M`):
`a R_M b` implies `(c * a) R_M (c * b)`. -/
theorem mRel.mul_left {M : Set A} {a b : A} (h : mRel M a b) (c : A) :
    mRel M (c * a) (c * b) :=
  mRel_iff.mpr fun x y hxy ↦ by
    simpa only [mul_assoc] using (mRel_iff.mp h) (x * c) y (by simpa only [mul_assoc] using hxy)

/-- **Proposition 1(5)** (multiplication-compatibility part): `mRel M` is closed under
componentwise multiplication iff `a R_M b` and `a' R_M b'` always imply `(a * a') R_M (b * b')`. -/
theorem isMulCompatible_mRel_iff (M : Set A) :
    IsMulCompatible (mRel M) ↔
      ∀ a a' b b' : A,
        (∀ x₂ y₂ : A, x₂ * a * y₂ = 1 → x₂ * b * y₂ ∈ M) →
        (∀ x₃ y₃ : A, x₃ * a' * y₃ = 1 → x₃ * b' * y₃ ∈ M) →
        (∀ x₁ y₁ : A, x₁ * (a * a') * y₁ = 1 → x₁ * (b * b') * y₁ ∈ M) := by
  rw [isMulCompatible_iff]
  simp only [mRel_iff]
  exact ⟨fun h a a' b b' hab ha'b' ↦ h hab ha'b',
    fun h a b a' b' hab ha'b' ↦ h a a' b b' hab ha'b'⟩

/-- **Proposition 1(5)** (sharp repaired internal-relation characterization in `Monoid`):
`mRel M` is an internal relation in `Monoid` (i.e. a submonoid of `A × A`) if and only if
`1 ∈ M` and `mRel M` is closed under componentwise multiplication. -/
theorem isMonoidInternalRel_mRel_iff (M : Set A) :
    IsMonoidInternalRel (mRel M) ↔
      (1 : A) ∈ M ∧
        ∀ a a' b b' : A,
          (∀ x₂ y₂ : A, x₂ * a * y₂ = 1 → x₂ * b * y₂ ∈ M) →
          (∀ x₃ y₃ : A, x₃ * a' * y₃ = 1 → x₃ * b' * y₃ ∈ M) →
          (∀ x₁ y₁ : A, x₁ * (a * a') * y₁ = 1 → x₁ * (b * b') * y₁ ∈ M) := by
  rw [isMonoidInternalRel_iff, isMulCompatible_mRel_iff]
  refine and_congr ?_ Iff.rfl
  rw [mRel_iff]
  constructor
  · intro h11
    simpa only [one_mul, mul_one] using h11 1 1 (by rw [one_mul, mul_one])
  · intro h1 x y hxy
    rw [mul_one] at hxy
    simpa only [mul_one, hxy] using h1

/-- When `1 ∈ M`, `mRel M` is a semi-congruence if and only if it is multiplication-compatible. -/
theorem isSemiCongruence_mRel_iff {M : Set A} (h1 : (1 : A) ∈ M) :
    IsSemiCongruence (mRel M) ↔ IsMulCompatible (mRel M) := by
  rw [isSemiCongruence_iff]
  exact and_iff_right ((isRefl_mRel_iff M).mpr h1)

end MonoidForm

section MonCatForm

variable {A : Type u} [Monoid A]

/-- **Proposition 1(1)** (categorical form): `syntacticCon M` is realized by an internal relation
in `MonCat`. -/
theorem syntacticCon_isRealizedInMonCat (M : Set A) :
    IsRealizedInMonCat (X := MonCat.of A) (fun a b : A ↦ syntacticCon M a b) :=
  (isRealizedInMonCat_iff_isMonoidInternalRel _).mpr
    (syntacticCon_isInternalEquivalence M).internal

/-- **Proposition 1(2)** (categorical form): `syntacticPreorderRel M` is realized by an internal
relation in `MonCat`. -/
theorem syntacticPreorderRel_isRealizedInMonCat (M : Set A) :
    IsRealizedInMonCat (X := MonCat.of A) (syntacticPreorderRel M) :=
  (isRealizedInMonCat_iff_isMonoidInternalRel _).mpr
    (syntacticPreorderRel_isInternalPreorder M).internal

/-- **Proposition 1(5)** (categorical form in `MonCat`): `mRel M` is realized as an internal
relation in `MonCat` if and only if `1 ∈ M` and `mRel M` is multiplication-compatible. -/
theorem isRealizedInMonCat_mRel_iff (M : Set A) :
    IsRealizedInMonCat (X := MonCat.of A) (mRel M) ↔
      (1 : A) ∈ M ∧ IsMulCompatible (mRel M) := by
  rw [isRealizedInMonCat_iff_isMonoidInternalRel, isMonoidInternalRel_iff, mRel_iff]
  constructor
  · rintro ⟨h11, hm⟩
    exact ⟨by simpa only [one_mul, mul_one] using h11 1 1 (by rw [one_mul, mul_one]), hm⟩
  · rintro ⟨h1, hm⟩
    refine ⟨fun x y hxy ↦ ?_, hm⟩
    rw [mul_one] at hxy
    simpa only [mul_one, hxy] using h1

end MonCatForm

end Proposition1

section Propositions2And3

variable {A : Type*} [Monoid A]

/-- For any submonoid `M`, the zero-class of `syntacticCon M` is contained in `M`. -/
theorem zeroClass_syntacticCon_subset (M : Submonoid A) :
    zeroClass (fun a b : A ↦ syntacticCon (M : Set A) a b) ⊆ M := fun u hu ↦ by
  have hu' := (syntacticCon_apply.mp (mem_zeroClass_iff.mp hu)) 1 1
  simpa only [one_mul, mul_one, SetLike.mem_coe, M.one_mem, true_iff] using hu'

/-- **Proposition 2(1)**: A submonoid `M` of `A` is normal if and only if
`M = [1]_{~_M}`. -/
theorem isNormalSubmonoid_iff_zeroClass_syntacticCon (M : Submonoid A) :
    IsNormalSubmonoid M ↔
      (M : Set A) = zeroClass (fun a b : A ↦ syntacticCon (M : Set A) a b) := by
  rw [isNormalSubmonoid_iff]
  constructor
  · rintro ⟨E, hE⟩
    refine Set.Subset.antisymm (fun u hu ↦ ?_) (zeroClass_syntacticCon_subset M)
    rw [mem_zeroClass_iff, syntacticCon_apply]
    have h1u : E 1 u := mem_zeroClass_iff.mp (hE ▸ hu)
    intro x y
    have hxy : E (x * 1 * y) (x * u * y) := E.mul (E.mul (E.refl x) h1u) (E.refl y)
    change x * 1 * y ∈ (M : Set A) ↔ x * u * y ∈ (M : Set A)
    rw [hE, mem_zeroClass_iff, mem_zeroClass_iff]
    exact ⟨fun h ↦ E.trans h hxy, fun h ↦ E.trans h (E.symm hxy)⟩
  · intro h
    exact ⟨syntacticCon (M : Set A), h⟩

/-- For any submonoid `M`, the zero-class of `syntacticPreorderRel M` is contained in `M`. -/
theorem zeroClass_syntacticPreorderRel_subset (M : Submonoid A) :
    zeroClass (syntacticPreorderRel (M : Set A)) ⊆ M := fun u hu ↦ by
  have hu' := (syntacticPreorderRel_iff.mp (mem_zeroClass_iff.mp hu)) 1 1
  simp only [one_mul, mul_one, SetLike.mem_coe] at hu'
  exact hu' M.one_mem

/-- **Proposition 2(2)**: A submonoid `M` of `A` is a positive cone if and only if
`M = [1]_{≤_M}`. -/
theorem isPositiveCone_iff_zeroClass_syntacticPreorder (M : Submonoid A) :
    IsPositiveCone M ↔
      (M : Set A) = zeroClass (syntacticPreorderRel (M : Set A)) := by
  rw [isPositiveCone_iff]
  constructor
  · rintro ⟨P, hP, hM⟩
    refine Set.Subset.antisymm (fun u hu ↦ ?_) (zeroClass_syntacticPreorderRel_subset M)
    rw [mem_zeroClass_iff, syntacticPreorderRel_iff]
    have h1u : P 1 u := mem_zeroClass_iff.mp (hM ▸ hu)
    intro x y hxy
    have hstep : P (x * 1 * y) (x * u * y) := hP.mul (hP.mul (hP.refl x) h1u) (hP.refl y)
    have hxyP : P 1 (x * 1 * y) := mem_zeroClass_iff.mp (hM ▸ hxy)
    change x * u * y ∈ (M : Set A)
    rw [hM, mem_zeroClass_iff]
    exact hP.trans hxyP hstep
  · intro h
    exact ⟨syntacticPreorderRel (M : Set A), syntacticPreorderRel_isInternalPreorder (M : Set A), h⟩

/-- For any subset `M`, `[1]_{R_M} ⊆ M`. -/
theorem zeroClass_mRel_subset {M : Set A} : zeroClass (mRel M) ⊆ M := fun u hu ↦ by
  simpa only [one_mul, mul_one] using (mRel_iff.mp (mem_zeroClass_iff.mp hu)) 1 1 (by rw [one_mul,
    mul_one])

/-- **Proposition 2(5) & Proposition 3**: For a submonoid `M` of `A`, `M = [1]_{R_M}` if and
only if condition `(R)` holds (`∀ x y, ∀ u ∈ M, x * y = 1 → x * u * y ∈ M`). -/
theorem zeroClass_mRel_eq_iff_conditionR (M : Submonoid A) :
    (M : Set A) = zeroClass (mRel (M : Set A)) ↔ ConditionR M := by
  rw [conditionR_iff]
  constructor
  · intro h x y u hu hxy
    have hu' : u ∈ zeroClass (mRel (M : Set A)) := h ▸ hu
    exact (mRel_iff.mp (mem_zeroClass_iff.mp hu')) x y (by simpa only [mul_one] using hxy)
  · intro hR
    refine Set.Subset.antisymm (fun u hu ↦ ?_) zeroClass_mRel_subset
    rw [mem_zeroClass_iff, mRel_iff]
    intro x y hxy
    rw [mul_one] at hxy
    exact hR x y u hu hxy

/-- **Proposition 2(3) & Proposition 3**: If a submonoid `M` is a clot of `A`, then
`M` satisfies condition `(R)`. -/
theorem IsClot.conditionR {M : Submonoid A} (hM : IsClot M) : ConditionR M := by
  obtain ⟨S, hS, hEq⟩ := isClot_iff.mp hM
  refine conditionR_iff.mpr fun x y u hu hxy ↦ ?_
  have h1u : S 1 u := mem_zeroClass_iff.mp (hEq ▸ hu)
  have hstep : S (x * 1 * y) (x * u * y) := hS.mul (hS.mul (hS.refl x) h1u) (hS.refl y)
  rw [mul_one, hxy] at hstep
  change x * u * y ∈ (M : Set A)
  rw [hEq, mem_zeroClass_iff]
  exact hstep

/-- **Proposition 2(3) & Proposition 3**: If `M` is a clot, then `M = [1]_{R_M}`. -/
theorem IsClot.zeroClass_mRel {M : Submonoid A} (hM : IsClot M) :
    (M : Set A) = zeroClass (mRel (M : Set A)) :=
  (zeroClass_mRel_eq_iff_conditionR M).mpr hM.conditionR

/-- **Proposition 2(4) & Proposition 3**: If `R_M` is an internal relation and `M = [1]_{R_M}`,
then `M` is a clot of `A`. -/
theorem isClot_of_isMonoidInternalRel_mRel {M : Submonoid A}
    (hInt : IsMonoidInternalRel (mRel (M : Set A)))
    (hEq : (M : Set A) = zeroClass (mRel (M : Set A))) : IsClot M :=
  IsClot.mk (mRel (M : Set A)) ((isSemiCongruence_mRel_iff M.one_mem).mpr hInt.mul) hEq

/-- Whenever `R_M` is internal (a semi-congruence), `M` is a clot iff `M = [1]_{R_M}` iff
`ConditionR M`. -/
theorem isClot_iff_conditionR_of_isMonoidInternalRel {M : Submonoid A}
    (hInt : IsMonoidInternalRel (mRel (M : Set A))) : IsClot M ↔ ConditionR M :=
  ⟨IsClot.conditionR, fun hR ↦
    isClot_of_isMonoidInternalRel_mRel hInt ((zeroClass_mRel_eq_iff_conditionR M).mpr hR)⟩

/-- **Proposition 2(6)**: In a group `A`, a submonoid `M` satisfies `ConditionR M` if and only
if `M` is closed under conjugation (`ConditionR M ↔ IsConjugationClosed M`). -/
theorem conditionR_iff_isConjugationClosed {G : Type*} [Group G] (M : Submonoid G) :
    ConditionR M ↔ IsConjugationClosed M := by
  rw [conditionR_iff, isConjugationClosed_iff]
  constructor
  · intro hR g u hu
    exact hR g g⁻¹ u hu (mul_inv_cancel g)
  · intro hC x y u hu hxy
    have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
    subst hy
    exact hC x u hu

/-- **Proposition 2(6)** (zero-class form): In a group `G`, `M = [1]_{R_M}` iff `M` is closed
under conjugation. -/
theorem zeroClass_mRel_eq_iff_isConjugationClosed {G : Type*} [Group G] (M : Submonoid G) :
    (M : Set G) = zeroClass (mRel (M : Set G)) ↔ IsConjugationClosed M :=
  (zeroClass_mRel_eq_iff_conditionR M).trans (conditionR_iff_isConjugationClosed M)

end Propositions2And3

section Section3CriteriaAndRemark1

variable {A : Type*} [Monoid A]

/-- For the trivial submonoid `M = ⊥` (`{1}`), `R_M` is always a semi-congruence (in fact an
internal preorder) on `A`. -/
theorem isSemiCongruence_mRel_bot :
    IsSemiCongruence (mRel ((⊥ : Submonoid A) : Set A)) := by
  refine (isSemiCongruence_mRel_iff (⊥ : Submonoid A).one_mem).mpr ?_
  refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ mRel_iff.mpr fun x y hxy ↦ ?_
  have h1 : x * b * (a' * y) = 1 := by
    have := (mRel_iff.mp hab) x (a' * y) (by simpa only [mul_assoc] using hxy)
    simpa only [SetLike.mem_coe, Submonoid.mem_bot] using this
  have h2 : (x * b) * b' * y = 1 := by
    have := (mRel_iff.mp ha'b') (x * b) y (by simpa only [mul_assoc] using h1)
    simpa only [SetLike.mem_coe, Submonoid.mem_bot] using this
  simpa only [SetLike.mem_coe, Submonoid.mem_bot, mul_assoc] using h2

/-- For the whole monoid `M = ⊤` (`A`), `R_M` is always the universal relation, hence a
semi-congruence. -/
theorem isSemiCongruence_mRel_top :
    IsSemiCongruence (mRel ((⊤ : Submonoid A) : Set A)) := by
  refine (isSemiCongruence_mRel_iff (⊤ : Submonoid A).one_mem).mpr ?_
  refine isMulCompatible_iff.mpr fun _ _ _ _ _ _ ↦ mRel_iff.mpr fun _ _ _ ↦ ?_
  exact Submonoid.mem_top _

/-- **Section 3 sufficiency**: If `(A, M)` satisfies condition `(*)`, then `R_M` is compatible with
the monoid operation, hence a semi-congruence on `A`. -/
theorem ConditionStar.isSemiCongruence_mRel {M : Submonoid A} (hStar : ConditionStar M) :
    IsSemiCongruence (mRel (M : Set A)) := by
  refine (isSemiCongruence_mRel_iff M.one_mem).mpr ?_
  refine isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ mRel_iff.mpr fun x y hxy ↦ ?_
  have hxaya : (x * a) * (a' * y) = 1 := by simpa only [mul_assoc] using hxy
  have hxs : (x * a) * (b' * y) ∈ M := by
    simpa only [SetLike.mem_coe, mul_assoc] using
      (mRel_iff.mp ha'b') (x * a) y (by simpa only [mul_assoc] using hxaya)
  have hty : (x * b) * (a' * y) ∈ M := by
    simpa only [SetLike.mem_coe, mul_assoc] using
      (mRel_iff.mp hab) x (a' * y) (by simpa only [mul_assoc] using hxaya)
  have hts : (x * b) * (b' * y) ∈ M :=
    (conditionStar_iff.mp hStar) (x * a) (a' * y) (b' * y) (x * b) hxaya hxs hty
  simpa only [SetLike.mem_coe, mul_assoc] using hts

/-- Every Dedekind finite monoid satisfies condition `(*)` for every submonoid `M`. -/
theorem IsDedekindFiniteMonoid.conditionStar [IsDedekindFiniteMonoid A] (M : Submonoid A) :
    ConditionStar M :=
  conditionStar_iff.mpr fun x y s t hxy hxs hty ↦ by
    have hyx : y * x = 1 := mul_eq_one_symm hxy
    have hmul : (t * y) * (x * s) ∈ M := M.mul_mem hty hxs
    rw [mul_assoc t y (x * s), ← mul_assoc y x s, hyx, one_mul] at hmul
    exact hmul

/-- Consequently, in any Dedekind finite monoid `A`, `R_M` is a semi-congruence for every
submonoid `M`. -/
theorem IsDedekindFiniteMonoid.isSemiCongruence_mRel [IsDedekindFiniteMonoid A]
    (M : Submonoid A) : IsSemiCongruence (mRel (M : Set A)) :=
  (IsDedekindFiniteMonoid.conditionStar M).isSemiCongruence_mRel

/-- Groups are Dedekind finite (`Mathlib`). -/
theorem isDedekindFiniteMonoid_of_group (G : Type*) [Group G] : IsDedekindFiniteMonoid G :=
  inferInstance

/-- Commutative monoids are Dedekind finite (`Mathlib`). -/
theorem isDedekindFiniteMonoid_of_commMonoid (C : Type*) [CommMonoid C] :
    IsDedekindFiniteMonoid C :=
  inferInstance

/-- Finite monoids are Dedekind finite (`Mathlib`). -/
theorem isDedekindFiniteMonoid_of_finite (F : Type*) [Monoid F] [Finite F] :
    IsDedekindFiniteMonoid F :=
  inferInstance

/-- Cancellative monoids are Dedekind finite (`Mathlib`). -/
theorem isDedekindFiniteMonoid_of_isCancelMul (K : Type*) [Monoid K] [IsCancelMul K] :
    IsDedekindFiniteMonoid K :=
  inferInstance

section Remark1Groups

variable {G : Type*} [Group G]

/-- Characterization of `mRel M` in a group `G`: `a R_M b` iff `g * (b * a⁻¹) * g⁻¹ ∈ M` for all
`g : G`. -/
theorem mRel_group_iff (M : Set G) (a b : G) :
    mRel M a b ↔ ∀ g : G, g * (b * a⁻¹) * g⁻¹ ∈ M := by
  rw [mRel_iff]
  constructor
  · intro h g
    have hxy : g * a * (a⁻¹ * g⁻¹) = 1 := by
      rw [mul_assoc g a (a⁻¹ * g⁻¹), ← mul_assoc a a⁻¹ g⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
    simpa only [mul_assoc] using h g (a⁻¹ * g⁻¹) hxy
  · intro h x y hxy
    have hy : y = a⁻¹ * x⁻¹ := by
      calc
        y = (x * a)⁻¹ * (x * a * y) := by rw [inv_mul_cancel_left]
        _ = (x * a)⁻¹ * 1 := by rw [hxy]
        _ = a⁻¹ * x⁻¹ := by simp only [mul_inv_rev, mul_one]
    subst hy
    simpa only [mul_assoc] using h x

/-- **Remark 1 (first part)**: For a subgroup `H` of a group `G`, condition `(R)` on `H` holds if
and only if `H` is a normal subgroup of `G`. -/
theorem conditionR_subgroup_iff_normal (H : Subgroup G) :
    ConditionR H.toSubmonoid ↔ H.Normal := by
  rw [conditionR_iff_isConjugationClosed, isConjugationClosed_iff]
  exact ⟨fun h ↦ ⟨fun n hn g ↦ h g n hn⟩, fun h g u hu ↦ h.conj_mem u hu g⟩

/-- **Remark 1 (first part)**: When `H` is a normal subgroup of `G`, `mRel H` coincides with the
classical congruence `a * b⁻¹ ∈ H`. -/
theorem mRel_subgroup_iff_of_normal (H : Subgroup G) [hN : H.Normal] (a b : G) :
    mRel (H : Set G) a b ↔ a * b⁻¹ ∈ H := by
  rw [mRel_group_iff]
  constructor
  · intro h
    have hba : b * a⁻¹ ∈ H := by simpa only [SetLike.mem_coe, one_mul, inv_one, mul_one] using h 1
    simpa only [mul_inv_rev, inv_inv] using H.inv_mem hba
  · intro hab g
    have hba : b * a⁻¹ ∈ H := by simpa only [mul_inv_rev, inv_inv] using H.inv_mem hab
    exact hN.conj_mem _ hba g

/-- For any subgroup `H` of a group `G`, `mRel (H : Set G)` is always a congruence (its
zero-class is the normal core of `H`). -/
theorem mRel_subgroup_isInternalEquivalence (H : Subgroup G) :
    IsInternalEquivalence (mRel (H : Set G)) := by
  refine isInternalEquivalence_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    rw [mRel_group_iff]
    intro g
    simp only [mul_inv_cancel, mul_one, SetLike.mem_coe, H.one_mem]
  · intro a b hab
    rw [mRel_group_iff] at hab ⊢
    intro g
    have hinv : (g * (b * a⁻¹) * g⁻¹)⁻¹ ∈ H := H.inv_mem (hab g)
    simpa only [SetLike.mem_coe, mul_inv_rev, inv_inv, mul_assoc] using hinv
  · intro a b c hab hbc
    rw [mRel_group_iff] at hab hbc ⊢
    intro g
    have hmul : (g * (c * b⁻¹) * g⁻¹) * (g * (b * a⁻¹) * g⁻¹) ∈ H :=
      H.mul_mem (hbc g) (hab g)
    simpa only [SetLike.mem_coe, mul_assoc, inv_mul_cancel_left] using hmul
  · exact (IsDedekindFiniteMonoid.isSemiCongruence_mRel H.toSubmonoid).internal.mul

/-- **Remark 1 (first part)**: The classical right-coset relation `a * b⁻¹ ∈ H` is a congruence
(internal equivalence relation) on `G` if and only if `H` is a normal subgroup. -/
theorem cosetRel_isInternalEquivalence_iff_normal (H : Subgroup G) :
    IsInternalEquivalence (fun a b : G ↦ a * b⁻¹ ∈ H) ↔ H.Normal := by
  rw [isInternalEquivalence_iff]
  constructor
  · rintro ⟨_, hmul⟩
    refine ⟨fun n hn g ↦ ?_⟩
    have h1n : (1 : G) * (n⁻¹)⁻¹ ∈ H := by simpa only [inv_inv, one_mul] using hn
    have hg : g * g⁻¹ ∈ H := by simp only [mul_inv_cancel, H.one_mem]
    have hstep := (isMulCompatible_iff.mp hmul) hg h1n
    simpa only [mul_one, mul_inv_rev, inv_inv, mul_assoc] using hstep
  · intro hN
    refine ⟨⟨fun a ↦ by simp only [mul_inv_cancel, H.one_mem], fun {a b} h ↦ ?_,
      fun {a b c} hab hbc ↦ ?_⟩, isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ ?_⟩
    · simpa only [mul_inv_rev, inv_inv] using H.inv_mem h
    · simpa only [mul_assoc, inv_mul_cancel_left] using H.mul_mem hab hbc
    · have hconj : a * (a' * b'⁻¹) * a⁻¹ ∈ H := hN.conj_mem _ ha'b' a
      have hmul : (a * (a' * b'⁻¹) * a⁻¹) * (a * b⁻¹) ∈ H := H.mul_mem hconj hab
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_rev] using hmul

/-- **Remark 1 (first part)**: `mRel (H : Set G)` coincides with `a * b⁻¹ ∈ H` if and only if
`H` is a normal subgroup. -/
theorem mRel_subgroup_eq_cosetRel_iff_normal (H : Subgroup G) :
    (∀ a b : G, mRel (H : Set G) a b ↔ a * b⁻¹ ∈ H) ↔ H.Normal := by
  constructor
  · intro h
    refine (cosetRel_isInternalEquivalence_iff_normal H).mp ?_
    have hEq := mRel_subgroup_isInternalEquivalence H
    refine isInternalEquivalence_iff.mpr ⟨⟨fun a ↦ (h a a).mp (hEq.refl a),
      fun {a b} hab ↦ (h b a).mp (hEq.symm ((h a b).mpr hab)),
      fun {a b c} hab hbc ↦ (h a c).mp (hEq.trans ((h a b).mpr hab) ((h b c).mpr hbc))⟩,
      isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦
        (h (a * a') (b * b')).mp (hEq.mul ((h a b).mpr hab) ((h a' b').mpr ha'b'))⟩
  · intro hN a b
    exact mRel_subgroup_iff_of_normal H a b

/-- **Remark 1 (second part)**: Given a submonoid `M` of a group `G` satisfying condition `(R)`
(equivalently, closed under conjugation), `a ≤ b ↔ b * a⁻¹ ∈ M` defines an internal preorder on
`G` with positive cone `M`, and `b * a⁻¹ ∈ M` iff `b` lies in both `M * a` and `a * M`. -/
theorem groupDivPreorder_isInternalPreorder (M : Submonoid G) (hR : ConditionR M) :
    IsInternalPreorder (fun a b : G ↦ b * a⁻¹ ∈ M) ∧
      (M : Set G) = zeroClass (fun a b : G ↦ b * a⁻¹ ∈ M) ∧
      ∀ a b : G, (b * a⁻¹ ∈ M ↔ ∃ u ∈ M, b = u * a) ∧
        (b * a⁻¹ ∈ M ↔ ∃ u ∈ M, b = a * u) := by
  have hC := isConjugationClosed_iff.mp ((conditionR_iff_isConjugationClosed M).mp hR)
  refine ⟨isInternalPreorder_iff.mpr
    ⟨fun a ↦ by simp only [mul_inv_cancel, M.one_mem],
      fun a b c hab hbc ↦ by
        simpa only [mul_assoc, inv_mul_cancel_left] using M.mul_mem hbc hab,
      isMulCompatible_iff.mpr fun a b a' b' hab ha'b' ↦ by
        have hconj : b * (b' * a'⁻¹) * b⁻¹ ∈ M := hC b _ ha'b'
        have hmul : (b * (b' * a'⁻¹) * b⁻¹) * (b * a⁻¹) ∈ M := M.mul_mem hconj hab
        simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_rev] using hmul⟩,
    ?_, fun a b ↦ ⟨?_, ?_⟩⟩
  · ext u
    simp only [SetLike.mem_coe, mem_zeroClass_iff, inv_one, mul_one]
  · exact ⟨fun h ↦ ⟨b * a⁻¹, h, by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩,
      fun ⟨u, hu, hb⟩ ↦ by simpa only [hb, mul_assoc, mul_inv_cancel, mul_one] using hu⟩
  · constructor
    · intro h
      refine ⟨a⁻¹ * (b * a⁻¹) * a, ?_,
        by simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]⟩
      simpa only [inv_inv] using hC a⁻¹ _ h
    · rintro ⟨u, hu, rfl⟩
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hC a u hu

/-- **Remark 1 (converse)**: For any internal preorder `P` on a group `G`, its zero-class `M` is
closed under conjugation and determines `P` via `P a b ↔ b * a⁻¹ ∈ M`. -/
theorem group_internalPreorder_iff_zeroClass_div (P : G → G → Prop) (hP : IsInternalPreorder P)
    (M : Submonoid G) (hM : (M : Set G) = zeroClass P) :
    IsConjugationClosed M ∧ ∀ a b : G, P a b ↔ b * a⁻¹ ∈ M := by
  have hR : ConditionR M := (IsClot.mk P hP.isSemiCongruence hM).conditionR
  refine ⟨(conditionR_iff_isConjugationClosed M).mp hR, fun a b ↦ ?_⟩
  constructor
  · intro hab
    have hba : P (a * a⁻¹) (b * a⁻¹) := hP.mul hab (hP.refl a⁻¹)
    rw [mul_inv_cancel] at hba
    change b * a⁻¹ ∈ (M : Set G)
    rw [hM, mem_zeroClass_iff]
    exact hba
  · intro hmem
    have h1ba : P 1 (b * a⁻¹) := mem_zeroClass_iff.mp (hM ▸ hmem)
    have hmul : P (1 * a) (b * a⁻¹ * a) := hP.mul h1ba (hP.refl a)
    simpa only [one_mul, mul_assoc, inv_mul_cancel, mul_one] using hmul

end Remark1Groups

end Section3CriteriaAndRemark1

end Papers.arxiv_2602_14015
