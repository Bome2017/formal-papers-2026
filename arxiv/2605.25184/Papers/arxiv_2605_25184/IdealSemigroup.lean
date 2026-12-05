module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. K. Minnumol, P. G. Romeo, "Ordered
   semigroups and ideal categories of principal ideal rings", arXiv:2605.25184,
   https://arxiv.org/abs/2605.25184. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.OrderedSemigroup.Basic
public import PaperLib.Algebra.Order.OrderedSemigroup.Transversal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Tactic.Ring

/-!
# Regular Ordered Semigroup of Ideals of a Commutative Principal Ideal Ring

This module formalizes Section 2 of P. K. Minnumol and P. G. Romeo, *"Ordered semigroups and ideal
categories of principal ideal rings"* (`arXiv:2605.25184`), constructing the ordered semigroup
`IdealSemigroup R` of ideals of a commutative principal ideal ring `R` under ideal multiplication
and reverse ideal inclusion (equivalently, divisibility of principal generators), and establishing
its ordered-regularity, Green's-relation, inverse-transversal, and functoriality properties.

## Main declarations

- **Carrier & algebraic/order structure**: `IdealSemigroup`, `IdealSemigroup.principal`,
  `IdealSemigroup.mul_val`, `IdealSemigroup.le_iff`, `IdealSemigroup.principal_val`,
  `IdealSemigroup.principal_mul_principal`, `IdealSemigroup.principal_le_principal_iff_dvd`,
  `IdealSemigroup.exists_principal`, `instCommSemigroupIdealSemigroup`,
  `instPartialOrderIdealSemigroup`, `instBoundedOrderIdealSemigroup`,
  `instMulLeftMonoIdealSemigroup`, `instMulRightMonoIdealSemigroup`.
- **Ordered regularity & generator divisibility**: `instIsRegularOrderedSemigroupIdealSemigroup`,
  `dvd_of_span_singleton_eq`.
- **Ring isomorphism invariance**: `idealSemigroupIsoOfRingEquiv`,
  `idealSemigroupIsoOfRingEquiv_apply`, `idealSemigroupIsoOfRingEquiv_principal`.
- **Inverse transversal & von Neumann regularity**: `isInverseTransversal_singleton_one`,
  `isVonNeumannRegular_iff_isSemigroupRegular`.
- **Universality of Green's relations & absence of proper ideals**:
  `idealSemigroup_greenL_eq_top`, `idealSemigroup_greenR_eq_top`, `idealSemigroup_greenJ_eq_top`,
  `idealSemigroup_greenH_eq_top`, `idealSemigroup_greenD_eq_top`, `idealSemigroup_no_proper_ideal`.
- **Further ordered-regularity classes**:
  `instIsIntraRegularOrderedSemigroupIdealSemigroup`,
  `instIsInverseOrderedSemigroupIdealSemigroup`,
  `idealSemigroup_forall_isOrderedIdempotent`,
  `instIsCompletelyRegularOrderedSemigroupIdealSemigroup`,
  `instIsGroupLikeOrderedSemigroupIdealSemigroup`,
  `instIsCliffordOrderedSemigroupIdealSemigroup`.
- **Benchmark verification on `ℤ`**: `idealSemigroup_int_principal_two_ne_six`,
  `idealSemigroup_int_principal_two_le_six`, `idealSemigroup_int_principal_two_mul_three`.

## Source correspondence

Corresponds to Section 2 of `pir.tex` (`arXiv:2605.25184`):
- Theorem 2.1 (`pir.tex`, lines 251–258): `instIsRegularOrderedSemigroupIdealSemigroup`.
- Remark 2.2 (`pir.tex`, lines 259–269): `dvd_of_span_singleton_eq`.
- Theorem 2.5 (`pir.tex`, lines 401–406): `idealSemigroupIsoOfRingEquiv`,
  `idealSemigroupIsoOfRingEquiv_principal`.
- Proposition 2.7 (`pir.tex`, lines 468–473): `isInverseTransversal_singleton_one`.
- Proposition 2.8 (`pir.tex`, lines 487–492): `isVonNeumannRegular_iff_isSemigroupRegular`.
- Theorem 2.9 (`pir.tex`, lines 514–518): `idealSemigroup_greenL_eq_top`,
  `idealSemigroup_greenR_eq_top`, `idealSemigroup_greenJ_eq_top`, `idealSemigroup_greenH_eq_top`,
  `idealSemigroup_greenD_eq_top`, `idealSemigroup_no_proper_ideal`.
- Theorem 2.10 (`pir.tex`, lines 550–562):
  `instIsIntraRegularOrderedSemigroupIdealSemigroup`,
  `instIsInverseOrderedSemigroupIdealSemigroup`,
  `idealSemigroup_forall_isOrderedIdempotent`,
  `instIsCompletelyRegularOrderedSemigroupIdealSemigroup`,
  `instIsGroupLikeOrderedSemigroupIdealSemigroup`,
  `instIsCliffordOrderedSemigroupIdealSemigroup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25184

open PaperLib.OrderedSemigroup

section Carrier

/-- The ordered semigroup `ℐ(R)` of ideals of a commutative ring `R`, equipped with ideal
multiplication and reverse ideal inclusion (`A ≤ B ↔ B.val ≤ A.val`), which on principal ideals
agrees with generator divisibility (`⟨a⟩ ≤ ⟨b⟩ ↔ a ∣ b`). -/
@[ext]
structure IdealSemigroup (R : Type*) [CommRing R] where
  /-- The underlying ideal of `R`. -/
  val : Ideal R

namespace IdealSemigroup

section CommRing

variable {R : Type*} [CommRing R]

/-- The principal ideal `⟨a⟩` viewed as an element of `IdealSemigroup R`. -/
def principal (a : R) : IdealSemigroup R :=
  ⟨Ideal.span {a}⟩

/-- Unfolding the underlying ideal of `principal a`. -/
@[simp]
theorem principal_val (a : R) : (principal a).val = Ideal.span {a} :=
  rfl

/-- Commutative semigroup structure on `IdealSemigroup R` given by ideal multiplication. -/
instance instCommSemigroup : CommSemigroup (IdealSemigroup R) where
  mul A B := ⟨A.val * B.val⟩
  mul_assoc A B C := IdealSemigroup.ext (mul_assoc A.val B.val C.val)
  mul_comm A B := IdealSemigroup.ext (mul_comm A.val B.val)

/-- Underlying ideal of a product in `IdealSemigroup R`. -/
@[simp]
theorem mul_val (A B : IdealSemigroup R) : (A * B).val = A.val * B.val :=
  rfl

/-- Product of two principal ideals in `IdealSemigroup R`. -/
@[simp]
theorem principal_mul_principal (a b : R) :
    principal a * principal b = principal (a * b) :=
  IdealSemigroup.ext (Ideal.span_singleton_mul_span_singleton a b)

/-- Partial order on `IdealSemigroup R` given by reverse ideal inclusion (`A ≤ B ↔ B.val ≤ A.val`),
so `⊥ = ⟨⊤⟩` is the unit ideal and `⊤ = ⟨⊥⟩` is the zero ideal. -/
instance instPartialOrder : PartialOrder (IdealSemigroup R) where
  le A B := B.val ≤ A.val
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := hbc.trans hab
  le_antisymm _ _ hab hba := IdealSemigroup.ext (le_antisymm hba hab)

/-- Characterization of the partial order on `IdealSemigroup R` as reverse ideal inclusion. -/
@[simp]
theorem le_iff (A B : IdealSemigroup R) : A ≤ B ↔ B.val ≤ A.val :=
  Iff.rfl

/-- On principal ideals, `principal a ≤ principal b` holds if and only if `a ∣ b`. -/
@[grind =]
theorem principal_le_principal_iff_dvd (a b : R) :
    principal a ≤ principal b ↔ a ∣ b :=
  Ideal.span_singleton_le_span_singleton

/-- Bounded order on `IdealSemigroup R` with `⊥ = ⟨⊤⟩` (unit ideal) and `⊤ = ⟨⊥⟩` (zero ideal). -/
instance instBoundedOrder : BoundedOrder (IdealSemigroup R) where
  top := ⟨⊥⟩
  le_top A := bot_le (a := A.val)
  bot := ⟨⊤⟩
  bot_le A := le_top (a := A.val)

/-- Underlying ideal of `⊤ : IdealSemigroup R`. -/
@[simp]
theorem top_val : (⊤ : IdealSemigroup R).val = ⊥ :=
  rfl

/-- Underlying ideal of `⊥ : IdealSemigroup R`. -/
@[simp]
theorem bot_val : (⊥ : IdealSemigroup R).val = ⊤ :=
  rfl

/-- `⊤ : IdealSemigroup R` is the zero ideal `principal 0`. -/
@[simp]
theorem top_eq_principal_zero : (⊤ : IdealSemigroup R) = principal (0 : R) :=
  IdealSemigroup.ext (Ideal.span_singleton_zero (α := R)).symm

/-- `⊥ : IdealSemigroup R` is the unit ideal `principal 1`. -/
@[simp]
theorem bot_eq_principal_one : (⊥ : IdealSemigroup R) = principal (1 : R) :=
  IdealSemigroup.ext (Ideal.span_singleton_one (α := R)).symm

/-- Left multiplication in `IdealSemigroup R` is monotone with respect to `≤`. -/
instance instMulLeftMono : MulLeftMono (IdealSemigroup R) where
  elim _ _ _ hbc := Ideal.mul_mono le_rfl hbc

/-- Right multiplication in `IdealSemigroup R` is monotone with respect to `≤`. -/
instance instMulRightMono : MulRightMono (IdealSemigroup R) where
  elim _ _ _ hbc := Ideal.mul_mono hbc le_rfl

/-- Every element of `IdealSemigroup R` is bounded above by `principal 0`. -/
theorem le_principal_zero (A : IdealSemigroup R) : A ≤ principal (0 : R) := by
  rw [← top_eq_principal_zero]
  exact le_top

/-- Left multiplication by `principal 0` absorbs every element of `IdealSemigroup R`. -/
@[simp]
theorem principal_zero_mul (A : IdealSemigroup R) :
    principal (0 : R) * A = principal (0 : R) := by
  ext1
  simp

end CommRing

section PrincipalIdealRing

variable {R : Type*} [CommRing R] [IsPrincipalIdealRing R]

/-- Every element of `IdealSemigroup R` over a commutative principal ideal ring has the form
`principal a` for some `a : R`. -/
theorem exists_principal (A : IdealSemigroup R) : ∃ a : R, A = principal a :=
  ⟨Submodule.IsPrincipal.generator A.val,
    IdealSemigroup.ext (Submodule.IsPrincipal.span_singleton_generator A.val).symm⟩

end PrincipalIdealRing

end IdealSemigroup

end Carrier

section OrderedRegularity

/-- Over a commutative principal ideal ring `R`, `IdealSemigroup R` is a regular ordered semigroup:
every ideal `A = ⟨a⟩` satisfies `A ≤ A * ⟨1⟩ * A`. -/
instance instIsRegularOrderedSemigroupIdealSemigroup (R : Type*) [CommRing R]
    [IsPrincipalIdealRing R] :
    IsRegularOrderedSemigroup (IdealSemigroup R) where
  orderedRegular A := by
    obtain ⟨a, rfl⟩ := A.exists_principal
    refine ⟨IdealSemigroup.principal 1, ?_⟩
    rw [IdealSemigroup.principal_mul_principal, IdealSemigroup.principal_mul_principal,
      IdealSemigroup.principal_le_principal_iff_dvd]
    exact ⟨1 * a, by ring⟩

/-- Divisibility of principal ideal generators is independent of the choice of generators: if
`Ideal.span {a} = Ideal.span {a'}` and `Ideal.span {b} = Ideal.span {b'}`, then `a ∣ b` implies
`a' ∣ b'`. -/
theorem dvd_of_span_singleton_eq {R : Type*} [CommRing R] {a a' b b' : R}
    (ha : Ideal.span {a} = Ideal.span {a'}) (hb : Ideal.span {b} = Ideal.span {b'})
    (hab : a ∣ b) :
    a' ∣ b' := by
  rw [← Ideal.span_singleton_le_span_singleton, ← ha, ← hb,
    Ideal.span_singleton_le_span_singleton]
  exact hab

end OrderedRegularity

section RingEquivIso

/-- A ring isomorphism `ϕ : R ≃+* S` between commutative rings induces an ordered semigroup
isomorphism `OrderSemigroupIso (IdealSemigroup R) (IdealSemigroup S)` via
`A ↦ ⟨Ideal.map ϕ A.val⟩`. -/
noncomputable def idealSemigroupIsoOfRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (ϕ : R ≃+* S) :
    OrderSemigroupIso (IdealSemigroup R) (IdealSemigroup S) where
  toFun A := ⟨Ideal.map ϕ.toRingHom A.val⟩
  invFun B := ⟨Ideal.map ϕ.symm.toRingHom B.val⟩
  left_inv A := by
    ext1
    dsimp only
    rw [Ideal.map_map]
    have hcomp : ϕ.symm.toRingHom.comp ϕ.toRingHom = RingHom.id R :=
      RingHom.ext ϕ.symm_apply_apply
    rw [hcomp, Ideal.map_id]
  right_inv B := by
    ext1
    dsimp only
    rw [Ideal.map_map]
    have hcomp : ϕ.toRingHom.comp ϕ.symm.toRingHom = RingHom.id S :=
      RingHom.ext ϕ.apply_symm_apply
    rw [hcomp, Ideal.map_id]
  map_mul' A B := IdealSemigroup.ext (Ideal.map_mul ϕ.toRingHom A.val B.val)
  map_rel_iff' {A B} := by
    simp only [IdealSemigroup.le_iff]
    constructor
    · intro h
      have hmap : Ideal.map ϕ.symm.toRingHom (Ideal.map ϕ.toRingHom B.val) ≤
          Ideal.map ϕ.symm.toRingHom (Ideal.map ϕ.toRingHom A.val) :=
        Ideal.map_mono h
      have hcomp : ϕ.symm.toRingHom.comp ϕ.toRingHom = RingHom.id R :=
        RingHom.ext ϕ.symm_apply_apply
      simpa only [Ideal.map_map, hcomp, Ideal.map_id] using hmap
    · intro h
      exact Ideal.map_mono h

/-- Forward evaluation of `idealSemigroupIsoOfRingEquiv` on an ideal `A`. -/
@[simp]
theorem idealSemigroupIsoOfRingEquiv_apply {R S : Type*} [CommRing R] [CommRing S]
    (ϕ : R ≃+* S) (A : IdealSemigroup R) :
    idealSemigroupIsoOfRingEquiv ϕ A = IdealSemigroup.mk (Ideal.map ϕ.toRingHom A.val) :=
  rfl

/-- On principal ideals, `idealSemigroupIsoOfRingEquiv ϕ` sends `principal a` to
`principal (ϕ a)`. -/
@[grind =]
theorem idealSemigroupIsoOfRingEquiv_principal {R S : Type*} [CommRing R] [CommRing S]
    (ϕ : R ≃+* S) (a : R) :
    idealSemigroupIsoOfRingEquiv ϕ (IdealSemigroup.principal a) =
      IdealSemigroup.principal (ϕ a) := by
  ext1
  rw [idealSemigroupIsoOfRingEquiv_apply, IdealSemigroup.principal_val,
    IdealSemigroup.principal_val, Ideal.map_span, Set.image_singleton]
  rfl

end RingEquivIso

section TransversalAndVonNeumann

/-- The singleton `{IdealSemigroup.principal (1 : R)}` (consisting of the unit ideal `R = ⟨1⟩`) is
an inverse transversal of `IdealSemigroup R`. -/
theorem isInverseTransversal_singleton_one {R : Type*} [CommRing R] [IsPrincipalIdealRing R] :
    IsInverseTransversal ({IdealSemigroup.principal (1 : R)} : Set (IdealSemigroup R)) := by
  have hMul : ∀ ⦃A B : IdealSemigroup R⦄,
      A ∈ ({IdealSemigroup.principal (1 : R)} : Set (IdealSemigroup R)) →
      B ∈ ({IdealSemigroup.principal (1 : R)} : Set (IdealSemigroup R)) →
      A * B ∈ ({IdealSemigroup.principal (1 : R)} : Set (IdealSemigroup R)) := by
    intro A B hA hB
    simp only [Set.mem_singleton_iff] at hA hB ⊢
    subst hA hB
    simp
  refine ⟨hMul, ?_, ?_, ?_, ?_⟩
  · let instSubSemigroup := semigroupOfMulClosed hMul
    let instSubLeft := mulLeftMonoOfMulClosed hMul
    let instSubRight := mulRightMonoOfMulClosed hMul
    refine
      { orderedRegular := fun x ↦ ⟨x, ?_⟩
        greenH_of_mem_orderedInverses := fun {x x' x''} _ _ ↦ ?_ }
    · have hx : (x : IdealSemigroup R) = IdealSemigroup.principal (1 : R) := x.2
      change (x : IdealSemigroup R) ≤
        ((@Mul.mul _ (mulOfMulClosed hMul)
          (@Mul.mul _ (mulOfMulClosed hMul) x x) x : _) : IdealSemigroup R)
      rw [coe_mul_mulOfMulClosed, coe_mul_mulOfMulClosed, hx]
      simp
    · have hsub : x' = x'' := Subtype.ext (x'.2.trans x''.2.symm)
      subst hsub
      exact greenH_refl x'
  · intro X Y hXY hY
    simp only [Set.mem_singleton_iff] at hY ⊢
    subst hY
    rw [← IdealSemigroup.bot_eq_principal_one] at hXY ⊢
    exact le_bot_iff.mp hXY
  · intro A
    refine ⟨IdealSemigroup.principal (1 : R), ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨a, rfl⟩ := A.exists_principal
      rw [IdealSemigroup.principal_mul_principal, IdealSemigroup.principal_mul_principal,
        IdealSemigroup.principal_le_principal_iff_dvd]
      exact ⟨1 * a, by ring⟩
    · rw [← IdealSemigroup.bot_eq_principal_one]
      exact bot_le
  · intro _ x' x'' _ _
    have hsub : x' = x'' := Subtype.ext (x'.2.trans x''.2.symm)
    subst hsub
    exact @greenH_refl ({IdealSemigroup.principal (1 : R)} : Set (IdealSemigroup R))
      (mulOfMulClosed hMul) _ x'

/-- Over a commutative principal ideal ring `R`, an element `a : R` is von Neumann regular
(`∃ x, a = a * x * a`) if and only if `IdealSemigroup.principal a` is a von Neumann regular
element of the semigroup `IdealSemigroup R`. -/
theorem isVonNeumannRegular_iff_isSemigroupRegular {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] (a : R) :
    (∃ x : R, a = a * x * a) ↔
      (∃ X : IdealSemigroup R,
        IdealSemigroup.principal a * X * IdealSemigroup.principal a =
          IdealSemigroup.principal a) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨IdealSemigroup.principal x, ?_⟩
    rw [IdealSemigroup.principal_mul_principal, IdealSemigroup.principal_mul_principal, ← hx]
  · rintro ⟨X, hX⟩
    obtain ⟨x, rfl⟩ := X.exists_principal
    rw [IdealSemigroup.principal_mul_principal, IdealSemigroup.principal_mul_principal] at hX
    have hspan : Ideal.span {a * x * a} = Ideal.span {a} := congrArg IdealSemigroup.val hX
    have hmem : a ∈ Ideal.span {a * x * a} := by
      rw [hspan]
      exact Ideal.mem_span_singleton_self a
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨x * r, by calc
      a = a * x * a * r := hr
      _ = a * (x * r) * a := by ring⟩

end TransversalAndVonNeumann

section GreensRelations

open PaperLib.OrderedSemigroup

variable (R : Type*) [CommRing R]

/-- Green's `ℒ`-relation on `IdealSemigroup R` is universal (`greenL = ⊤`). -/
theorem idealSemigroup_greenL_eq_top :
    greenL (S := IdealSemigroup R) = ⊤ :=
  greenL_eq_top_of_absorbing_top
    IdealSemigroup.le_principal_zero IdealSemigroup.principal_zero_mul

/-- Green's `ℛ`-relation on `IdealSemigroup R` is universal (`greenR = ⊤`). -/
theorem idealSemigroup_greenR_eq_top :
    greenR (S := IdealSemigroup R) = ⊤ :=
  greenR_eq_top_of_absorbing_top
    IdealSemigroup.le_principal_zero IdealSemigroup.principal_zero_mul

/-- Green's `𝒥`-relation on `IdealSemigroup R` is universal (`greenJ = ⊤`). -/
theorem idealSemigroup_greenJ_eq_top :
    greenJ (S := IdealSemigroup R) = ⊤ :=
  greenJ_eq_top_of_absorbing_top
    IdealSemigroup.le_principal_zero IdealSemigroup.principal_zero_mul

/-- Green's `ℋ`-relation on `IdealSemigroup R` is universal (`greenH = ⊤`). -/
theorem idealSemigroup_greenH_eq_top :
    greenH (S := IdealSemigroup R) = ⊤ :=
  greenH_eq_top_of_absorbing_top
    IdealSemigroup.le_principal_zero IdealSemigroup.principal_zero_mul

/-- Green's `𝒟`-relation on `IdealSemigroup R` is universal (`greenD = ⊤`). -/
theorem idealSemigroup_greenD_eq_top :
    greenD (S := IdealSemigroup R) = ⊤ :=
  greenD_eq_top_of_absorbing_top
    IdealSemigroup.le_principal_zero IdealSemigroup.principal_zero_mul

/-- `IdealSemigroup R` admits no proper two-sided semigroup ideal: every `IsSemigroupIdeal I`
equals `Set.univ`. -/
theorem idealSemigroup_no_proper_ideal (I : Set (IdealSemigroup R))
    (hI : IsSemigroupIdeal I) :
    I = Set.univ := by
  by_contra hne
  exact not_exists_proper_semigroupIdeal_of_absorbing_top
    IdealSemigroup.le_principal_zero IdealSemigroup.principal_zero_mul ⟨I, hI, hne⟩

end GreensRelations

section RegularityClasses

open PaperLib.OrderedSemigroup

variable (R : Type*) [CommRing R] [IsPrincipalIdealRing R]

/-- `IdealSemigroup R` is an intra-regular ordered semigroup (`A ≤ X * (A * A) * Y`). -/
instance instIsIntraRegularOrderedSemigroupIdealSemigroup :
    IsIntraRegularOrderedSemigroup (IdealSemigroup R) where
  intraRegular A := by
    obtain ⟨a, rfl⟩ := A.exists_principal
    refine ⟨IdealSemigroup.principal 1, IdealSemigroup.principal 1, ?_⟩
    simp only [IdealSemigroup.principal_mul_principal,
      IdealSemigroup.principal_le_principal_iff_dvd]
    exact ⟨a, by ring⟩

/-- `IdealSemigroup R` is an inverse ordered semigroup: any two ordered inverses of an element are
`ℋ`-related. -/
instance instIsInverseOrderedSemigroupIdealSemigroup :
    IsInverseOrderedSemigroup (IdealSemigroup R) where
  orderedRegular := (instIsRegularOrderedSemigroupIdealSemigroup R).orderedRegular
  greenH_of_mem_orderedInverses {a a' a''} _ _ := by
    rw [idealSemigroup_greenH_eq_top R]
    trivial

/-- Every element of `IdealSemigroup R` is an ordered idempotent (`A ≤ A * A`). -/
theorem idealSemigroup_forall_isOrderedIdempotent (A : IdealSemigroup R) :
    IsOrderedIdempotent A := by
  obtain ⟨a, rfl⟩ := A.exists_principal
  rw [isOrderedIdempotent_iff, IdealSemigroup.principal_mul_principal,
    IdealSemigroup.principal_le_principal_iff_dvd]
  exact dvd_mul_right a a

/-- `IdealSemigroup R` is a completely regular ordered semigroup (`A ≤ A^2 * X * A^2`). -/
instance instIsCompletelyRegularOrderedSemigroupIdealSemigroup :
    IsCompletelyRegularOrderedSemigroup (IdealSemigroup R) where
  completelyRegular A := by
    obtain ⟨a, rfl⟩ := A.exists_principal
    refine ⟨IdealSemigroup.principal 1, ?_⟩
    simp only [IdealSemigroup.principal_mul_principal,
      IdealSemigroup.principal_le_principal_iff_dvd]
    exact ⟨a * a * a, by ring⟩

/-- `IdealSemigroup R` is a group-like ordered semigroup (`A ≤ X * B` and `A ≤ B * Y`). -/
instance instIsGroupLikeOrderedSemigroupIdealSemigroup :
    IsGroupLikeOrderedSemigroup (IdealSemigroup R) where
  exists_le_mul A B := by
    obtain ⟨a, rfl⟩ := A.exists_principal
    obtain ⟨b, rfl⟩ := B.exists_principal
    refine ⟨IdealSemigroup.principal a, IdealSemigroup.principal a, ?_, ?_⟩
    · rw [IdealSemigroup.principal_mul_principal, IdealSemigroup.principal_le_principal_iff_dvd]
      exact dvd_mul_right a b
    · rw [IdealSemigroup.principal_mul_principal, IdealSemigroup.principal_le_principal_iff_dvd]
      exact dvd_mul_left a b

/-- `IdealSemigroup R` is a Clifford ordered semigroup (`A * E ≤ E * U * A` and `E * A ≤ A * V * E`
for every ordered idempotent `E`). -/
instance instIsCliffordOrderedSemigroupIdealSemigroup :
    IsCliffordOrderedSemigroup (IdealSemigroup R) where
  clifford A E _ := by
    obtain ⟨a, rfl⟩ := A.exists_principal
    obtain ⟨e, rfl⟩ := E.exists_principal
    refine ⟨IdealSemigroup.principal 1, IdealSemigroup.principal 1, ?_, ?_⟩
    · simp only [IdealSemigroup.principal_mul_principal,
        IdealSemigroup.principal_le_principal_iff_dvd]
      exact ⟨1, by ring⟩
    · simp only [IdealSemigroup.principal_mul_principal,
        IdealSemigroup.principal_le_principal_iff_dvd]
      exact ⟨1, by ring⟩

end RegularityClasses

section IntBenchmark

/-- Non-degeneracy check on `IdealSemigroup ℤ`: `⟨2⟩ ≠ ⟨6⟩`. -/
theorem idealSemigroup_int_principal_two_ne_six :
    IdealSemigroup.principal (2 : ℤ) ≠ IdealSemigroup.principal (6 : ℤ) := by
  intro h
  have hdvd : (6 : ℤ) ∣ 2 :=
    (IdealSemigroup.principal_le_principal_iff_dvd (6 : ℤ) 2).mp h.ge
  norm_num at hdvd

/-- Order check on `IdealSemigroup ℤ`: `⟨2⟩ ≤ ⟨6⟩` since `2 ∣ 6` in `ℤ`. -/
theorem idealSemigroup_int_principal_two_le_six :
    IdealSemigroup.principal (2 : ℤ) ≤ IdealSemigroup.principal (6 : ℤ) := by
  rw [IdealSemigroup.principal_le_principal_iff_dvd]
  norm_num

/-- Multiplication check on `IdealSemigroup ℤ`: `⟨2⟩ * ⟨3⟩ = ⟨6⟩`. -/
theorem idealSemigroup_int_principal_two_mul_three :
    IdealSemigroup.principal (2 : ℤ) * IdealSemigroup.principal (3 : ℤ) =
      IdealSemigroup.principal (6 : ℤ) := by
  rw [IdealSemigroup.principal_mul_principal]
  norm_num

end IntBenchmark

end Papers.arxiv_2605_25184
