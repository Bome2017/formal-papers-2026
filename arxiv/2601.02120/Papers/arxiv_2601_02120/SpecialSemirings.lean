module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Papers.arxiv_2601_02120.BasicResults
public import Papers.arxiv_2601_02120.Localization
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Special Semirings: Laskerian, VNR, PID, Positive Cones, UFSD, and Weakly Noetherian

Formalization of Section 6 Part 1 (`In special semirings`, `paper.tex:720-925`, excluding UFSD
items 6.4–6.6 and 6.7(2) UFSD case) of Sengupta, Goswami, Biswas, and Sardar, *On the
Subtractive Ideal Structure of Commutative Semirings* (`arXiv:2601.02120` (v2)), over standard
Lean axioms.

## Main declarations

* `HasKPrimaryDecomposition`, `IsKLaskerianSemiring`,
  `isKPrime_iff_kRadical_eq_of_isKStronglyIrreducible`,
  `IsKStronglyIrreducible.isKPrimary_of_isKLaskerianSemiring`,
  `isKStronglyIrreducible_iff_isKPrimary_of_isVonNeumannRegular`,
  `vnrLocalizationKStronglyIrreducibleOrderIso` (Def 6.1, Prop 6.2 (`\label{loc3}`,
  `paper.tex:734-765`, where `v2` fixes Prop 6.2(3) directly without Lemma 2.5(3)), Rem 6.3,
  Cor 6.7(2); VNR definition moved to Remark 2.6 in `v2`).
* `IsKPrime.isKMaximal_of_isPrincipalIdealRing`, `exists_prime_mem_of_isKPrime` (Thms 6.8, 6.10).
* `positiveCone`, `exists_positiveCone_diff_eq_not_isSubtractive_span_singleton`,
  `isSubtractive_span_singleton_positiveCone` (Lemma 6.9 counterexample & repairs).
* `exists_ordered_conic_semidomain_prime_in_isKPrime_not_ufm`,
  `nonempty_ufm_of_isSubtractive_span_singleton_of_prime_mem_isKPrime` (Thm 6.11 counterexample
  & repair).
* `IsWeaklyNoetherianSemiring`, `exists_isWeaklyNoetherianSemiring_isKIrreducible_not_isKPrimary`,
  `IsKIrreducible.isKPrimary_of_isWeaklyNoetherianSemiring` (Prop 6.12 counterexample & repair).

## Formalization notes

* Lemma 6.9 (`paper.tex:885-887`): still unfixed in `v2`; fails for `ℕ[X] ⊆ ℤ[X]`, holds under
  linear order or cancellation.
* Thm 6.11 (`paper.tex:908-910`): still unfixed in `v2`; fails on `{q : ℚ | q = 0 ∨ 1 ≤ q}`, holds
  if principal ideals are subtractive.
* Prop 6.12 (`paper.tex:918-920`): still unfixed in `v2`; fails in a 4-element semiring, holds in
  left subtractive (`k`-)semirings.
-/

public section

namespace Papers.arxiv_2601_02120

open scoped Papers.arxiv_2601_02120

/-! ### Section 6.1: Laskerian, VNR, and Lattice Semirings -/

section LaskerianAndVNR

variable {S : Type*} [CommSemiring S]

private theorem isSubtractive_finsetInf {s : Finset (Ideal S)}
    (hs : ∀ Q ∈ s, Q.IsSubtractive) : (s.inf id).IsSubtractive := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; infer_instance
  | @insert Q s _ ih =>
    rw [Finset.inf_insert, id_eq]
    have : Q.IsSubtractive := hs Q (Finset.mem_insert_self Q s)
    have : (s.inf id).IsSubtractive := ih fun A hA ↦ hs A (Finset.mem_insert_of_mem hA)
    infer_instance

/-- Definition 6.1 (`paper.tex:727-731`): an ideal `I` of `S` has a `k`-primary decomposition if
it is a finite infimum of `k`-primary ideals (allowing the empty infimum `⊤`). -/
def HasKPrimaryDecomposition (I : Ideal S) : Prop :=
  ∃ s : Finset (Ideal S), s.inf id = I ∧ ∀ ⦃Q⦄, Q ∈ s → IsKPrimary Q

theorem hasKPrimaryDecomposition_def (I : Ideal S) :
    HasKPrimaryDecomposition I =
      (∃ s : Finset (Ideal S), s.inf id = I ∧ ∀ ⦃Q⦄, Q ∈ s → IsKPrimary Q) := (rfl)

@[simp, grind =]
theorem hasKPrimaryDecomposition_iff {I : Ideal S} :
    HasKPrimaryDecomposition I ↔
      ∃ s : Finset (Ideal S), s.inf id = I ∧ ∀ ⦃Q⦄, Q ∈ s → IsKPrimary Q := Iff.rfl

/-- Any ideal admitting a `k`-primary decomposition is subtractive. -/
theorem HasKPrimaryDecomposition.isSubtractive {I : Ideal S}
    (hI : HasKPrimaryDecomposition I) : I.IsSubtractive :=
  let ⟨_, hinf, hs⟩ := hasKPrimaryDecomposition_iff.mp hI
  hinf ▸ isSubtractive_finsetInf fun _ hQ ↦ (isKPrimary_iff.mp (hs hQ)).1

variable (S) in
/-- Definition 6.1 (`paper.tex:727-731`; the VNR definition moved to Remark 2.6,
`paper.tex:199-201`, in `v2`): `S` is `k`-Laskerian if every subtractive ideal admits a `k`-primary
decomposition. -/
def IsKLaskerianSemiring : Prop :=
  ∀ I : Ideal S, I.IsSubtractive → HasKPrimaryDecomposition I

variable (S) in
theorem isKLaskerianSemiring_def :
    IsKLaskerianSemiring S = ∀ I : Ideal S, I.IsSubtractive → HasKPrimaryDecomposition I := (rfl)

@[simp, grind =]
theorem isKLaskerianSemiring_iff :
    IsKLaskerianSemiring S ↔ ∀ I : Ideal S, I.IsSubtractive → HasKPrimaryDecomposition I :=
  Iff.rfl

/-- Every semifield (including fields and `BoolSemifield`) is `k`-Laskerian. -/
theorem isKLaskerianSemiring_of_semifield (K : Type*) [Semifield K] :
    IsKLaskerianSemiring K := by
  intro I hI
  rcases isKSimpleSemiring_iff.mp (isKSimpleSemiring_of_semifield K) I hI with rfl | rfl
  · refine ⟨{⊥}, by simp, fun Q hQ ↦ ?_⟩
    rw [Finset.mem_singleton.mp hQ, isKPrimary_iff, Ideal.isPrimary_iff]
    refine ⟨inferInstance, bot_ne_top, fun {a b} hab ↦ ?_⟩
    rw [Submodule.mem_bot] at hab ⊢
    exact (mul_eq_zero.mp hab).imp id fun hb ↦ ⟨1, by simpa using hb⟩
  · exact ⟨∅, by simp, fun _ hQ ↦ (Finset.notMem_empty _ hQ).elim⟩

/-- Every Laskerian commutative ring (`IsLasker R R`, e.g. any Noetherian ring) is
`k`-Laskerian. -/
theorem isKLaskerianSemiring_of_isLasker (R : Type*) [CommRing R] (hL : IsLasker R R) :
    IsKLaskerianSemiring R := fun I _ ↦
  let ⟨s, hsinf, hsprim⟩ := hL I
  ⟨s, hsinf, fun _ hQ ↦ isKPrimary_iff.mpr ⟨inferInstance, hsprim hQ⟩⟩

/-- Proposition 6.2(1) (`paper.tex:734-765`, item (1) at `738`): a `k`-strongly
irreducible ideal `I` is `k`-prime if and only if `kRadical I = I`. -/
theorem isKPrime_iff_kRadical_eq_of_isKStronglyIrreducible {I : Ideal S}
    (hI : IsKStronglyIrreducible I) : IsKPrime I ↔ kRadical I = I := by
  refine ⟨IsKPrime.kRadical_eq, fun hEq ↦ ?_⟩
  obtain ⟨hsub, hne, hsi⟩ := isKStronglyIrreducible_iff.mp hI
  rw [isKPrime_def]
  refine ⟨hsub, hne, fun A B hA hB hAB ↦ hsi hA hB ?_⟩
  exact (le_kRadical _).trans <| (kRadical_mul_eq_kRadical_inf A B).symm ▸ hEq ▸ kRadical_mono hAB

private theorem exists_le_of_finsetInf_le_of_isKStronglyIrreducible {I : Ideal S}
    (hI : IsKStronglyIrreducible I) :
    ∀ {s : Finset (Ideal S)}, (∀ Q ∈ s, IsKPrimary Q) → s.inf id ≤ I → ∃ Q ∈ s, Q ≤ I := by
  classical
  obtain ⟨_, hne, hsi⟩ := isKStronglyIrreducible_iff.mp hI
  intro s; induction s using Finset.induction_on with
  | empty => intro _ htop; rw [Finset.inf_empty, top_le_iff] at htop; exact absurd htop hne
  | @insert Q s _ ih =>
    intro hs hle; rw [Finset.inf_insert, id_eq] at hle
    have := (isKPrimary_iff.mp (hs Q (Finset.mem_insert_self Q s))).1
    have := isSubtractive_finsetInf fun A hA ↦
      (isKPrimary_iff.mp (hs A (Finset.mem_insert_of_mem hA))).1
    rcases hsi inferInstance inferInstance hle with hQI | hsI
    · exact ⟨Q, Finset.mem_insert_self Q s, hQI⟩
    · obtain ⟨A, hAs, hAI⟩ := ih (fun A hA ↦ hs A (Finset.mem_insert_of_mem hA)) hsI
      exact ⟨A, Finset.mem_insert_of_mem hAs, hAI⟩

/-- Proposition 6.2(2) (`paper.tex:734-765`, item (2) at `739`): in a
`k`-Laskerian semiring, every `k`-strongly irreducible ideal is `k`-primary. -/
theorem IsKStronglyIrreducible.isKPrimary_of_isKLaskerianSemiring
    (hL : IsKLaskerianSemiring S) {I : Ideal S} (hI : IsKStronglyIrreducible I) :
    IsKPrimary I := by
  obtain ⟨s, hsinf, hsprim⟩ :=
    (isKLaskerianSemiring_iff.mp hL) I (isKStronglyIrreducible_iff.mp hI).1
  obtain ⟨Q, hQs, hQI⟩ := exists_le_of_finsetInf_le_of_isKStronglyIrreducible hI hsprim hsinf.le
  exact (le_antisymm (hsinf ▸ Finset.inf_le hQs) hQI).symm ▸ hsprim hQs

private theorem kRadical_eq_self_of_isVonNeumannRegular
    (hS : Semiring.IsVonNeumannRegular S) {I : Ideal S} [I.IsSubtractive] (hne : I ≠ ⊤) :
    kRadical I = I := by
  rw [kRadical_eq_radical]
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_radical
  obtain ⟨_, hxn⟩ := Ideal.mem_radical_iff.mp hx
  exact mem_of_pow_mem_of_isVonNeumannRegular hS hne hxn

/-- Proposition 6.2(3) (`paper.tex:734-765`, item (3) at `741-742` and proof `752-764`): in a
von Neumann regular (`Semiring.IsVonNeumannRegular`) commutative semiring, an
ideal is `k`-strongly irreducible if and only if it is `k`-primary (`v2` fixed the proof directly
without Lemma 2.5(3)). -/
theorem isKStronglyIrreducible_iff_isKPrimary_of_isVonNeumannRegular
    (hS : Semiring.IsVonNeumannRegular S) (I : Ideal S) :
    IsKStronglyIrreducible I ↔ IsKPrimary I := by
  refine ⟨fun hI ↦ ?_, fun hI ↦
    ((isKPrime_iff_isKPrimary_of_isVonNeumannRegular hS I).mpr hI).isKStronglyIrreducible⟩
  obtain ⟨hsub, hne, _⟩ := isKStronglyIrreducible_iff.mp hI
  have : I.IsSubtractive := hsub
  exact ((isKPrime_iff_kRadical_eq_of_isKStronglyIrreducible hI).mpr
    (kRadical_eq_self_of_isVonNeumannRegular hS hne)).isKPrimary

/-- Remark 6.3 (`paper.tex:767-769`): every subtractive ideal of a bounded distributive lattice
viewed as a semiring equals its own `k`-radical. -/
theorem kRadical_eq_self_of_boundedDistribLatticeSemiring {L : Type*} [DistribLattice L]
    [BoundedOrder L] (I : Ideal (BoundedDistribLatticeSemiring L)) [I.IsSubtractive] :
    kRadical I = I := by
  by_cases htop : I = ⊤
  · subst htop; exact le_antisymm le_top (le_kRadical ⊤)
  · exact kRadical_eq_self_of_isVonNeumannRegular
      (isVonNeumannRegular_boundedDistribLatticeSemiring L) htop

/-- Remark 6.3 (`paper.tex:767-769`): in a bounded distributive lattice viewed as a semiring, an
ideal is `k`-strongly irreducible if and only if it is `k`-prime. -/
theorem isKStronglyIrreducible_iff_isKPrime_of_boundedDistribLatticeSemiring
    {L : Type*} [DistribLattice L] [BoundedOrder L]
    (I : Ideal (BoundedDistribLatticeSemiring L)) :
    IsKStronglyIrreducible I ↔ IsKPrime I := by
  refine ⟨fun hI ↦ ?_, IsKPrime.isKStronglyIrreducible⟩
  have : I.IsSubtractive := (isKStronglyIrreducible_iff.mp hI).1
  exact (isKPrime_iff_kRadical_eq_of_isKStronglyIrreducible hI).mpr
    (kRadical_eq_self_of_boundedDistribLatticeSemiring I)

variable (S) in
/-- Corollary 6.7(2) VNR case (`paper.tex:861-863, 869`): in a VNR commutative
semiring `S`, localization at `T` gives an order isomorphism between `k`-strongly irreducible
ideals of `Localization T` and those of `S` disjoint from `T`. -/
def vnrLocalizationKStronglyIrreducibleOrderIso (T : Submonoid S)
    (hS : Semiring.IsVonNeumannRegular S) :
    {J : Ideal (Localization T) // IsKStronglyIrreducible J} ≃o
      {I : Ideal S // IsKStronglyIrreducible I ∧ Disjoint (I : Set S) (T : Set S)} where
  toFun J := ⟨kContract (algebraMap S (Localization T)) J.1,
    isKStronglyIrreducible_kContract_localization T J.2, by
      rw [kContract_def]; exact ((IsLocalization.disjoint_under_iff T (Localization T) J.1).mpr
        (isKStronglyIrreducible_iff.mp J.2).2.1).symm⟩
  invFun I := ⟨I.1.map (algebraMap S (Localization T)),
    (isKStronglyIrreducible_and_isKPrimary_map_localization T I.2.1
      ((isKStronglyIrreducible_iff_isKPrimary_of_isVonNeumannRegular hS I.1).mp
        I.2.1) I.2.2).1⟩
  left_inv J := Subtype.ext (by
    dsimp only; rw [kContract_def]; exact IsLocalization.map_under T (Localization T) J.1)
  right_inv I := Subtype.ext (by
    dsimp only; have : I.1.IsSubtractive := (isKStronglyIrreducible_iff.mp I.2.1).1
    exact kContract_map_eq_of_isKPrimary_disjoint T
      ((isKStronglyIrreducible_iff_isKPrimary_of_isVonNeumannRegular hS I.1).mp I.2.1)
      (disjoint_kRadical_iff_disjoint_of_isSubtractive.mpr I.2.2))
  map_rel_iff' {J₁ J₂} := by
    change kContract _ J₁.1 ≤ kContract _ J₂.1 ↔ J₁ ≤ J₂
    rw [kContract_def, kContract_def]; exact IsLocalization.under_le_under_iff T (Localization T)

@[simp]
theorem vnrLocalizationKStronglyIrreducibleOrderIso_apply (T : Submonoid S)
    (hS : Semiring.IsVonNeumannRegular S)
    (J : {J : Ideal (Localization T) // IsKStronglyIrreducible J}) :
    (vnrLocalizationKStronglyIrreducibleOrderIso S T hS J).1 =
      kContract (algebraMap S (Localization T)) J.1 := (rfl)

@[simp]
theorem vnrLocalizationKStronglyIrreducibleOrderIso_symm_apply (T : Submonoid S)
    (hS : Semiring.IsVonNeumannRegular S)
    (I : {I : Ideal S // IsKStronglyIrreducible I ∧ Disjoint (I : Set S) (T : Set S)}) :
    ((vnrLocalizationKStronglyIrreducibleOrderIso S T hS).symm I).1 =
      I.1.map (algebraMap S (Localization T)) := (rfl)

end LaskerianAndVNR

/-! ### Section 6.2: Principal Ideal Semidomains and UFSD Primes -/

section PrincipalAndUFSDPrimes

/-- Theorem 6.8 (`paper.tex:874-877`): every nonzero `k`-prime ideal of a principal ideal
semidomain is `k`-maximal. -/
theorem IsKPrime.isKMaximal_of_isPrincipalIdealRing {S : Type*} [CommSemiring S]
    [IsCancelMulZero S] [IsPrincipalIdealRing S] {P : Ideal S} (hP : IsKPrime P)
    (hPne : P ≠ ⊥) : IsKMaximal P := by
  obtain ⟨hsub, hPtop, hPmul⟩ := isKPrime_iff.mp hP
  refine isKMaximal_iff.mpr ⟨hsub, hPtop, fun Q _ hPQ ↦ ?_⟩
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal P).principal
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal Q).principal
  subst hp; subst hq
  have hp0 : p ≠ 0 := fun h ↦ hPne (by simp [h])
  obtain ⟨r, hpr⟩ := Ideal.mem_span_singleton.mp (hPQ (Ideal.subset_span rfl))
  have hr0 : r ≠ 0 := fun h ↦ hp0 (by simp [hpr, h])
  rcases hPmul (by rw [← hpr]; exact Ideal.subset_span rfl) with hqP | hrP
  · exact Or.inl (le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hqP) hPQ)
  · right
    obtain ⟨r', hrr'⟩ := Ideal.mem_span_singleton.mp hrP
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact ⟨r', mul_left_cancel₀ hr0 (by (conv_lhs => rw [mul_one, hrr', hpr]); ring)⟩

/-- Theorem 6.10 (`paper.tex:896-900`): in a UFSD, every nonzero `k`-prime ideal contains a
prime element. -/
theorem exists_prime_mem_of_isKPrime {S : Type*} [CommSemiring S] [UniqueFactorizationMonoid S]
    {P : Ideal S} (hP : IsKPrime P) (hPne : P ≠ ⊥) : ∃ p ∈ P, Prime p := by
  have hPprime : P.IsPrime := (isKPrime_iff.mp hP).2
  obtain ⟨x, hxP, hx0⟩ : ∃ x ∈ P, x ≠ 0 := by
    by_contra! h
    exact hPne (le_antisymm (fun x hx ↦ (Submodule.mem_bot S).mpr (h x hx)) bot_le)
  obtain ⟨f, hf, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx0
  have hfP : f.prod ∈ P := (Ideal.mem_iff_of_associated hassoc).mpr hxP
  clear hassoc x hxP hx0
  induction f using Multiset.induction with
  | empty => exact absurd ((Ideal.eq_top_iff_one P).mpr (by simpa using hfP)) hPprime.ne_top
  | @cons p f ih =>
    rw [Multiset.prod_cons] at hfP
    rcases hPprime.mem_or_mem hfP with hpP | hfP'
    · exact ⟨p, hpP, hf p (Multiset.mem_cons_self p f)⟩
    · exact ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)) hfP'

end PrincipalAndUFSDPrimes

/-! ### Section 6.3: Positive Cones of Ordered Rings (Lemma 6.9) -/

section PositiveCones

/-- The positive cone `{x : R | 0 ≤ x}` of a partially ordered commutative ring `R`, as a
subsemiring (`paper.tex:883`). -/
def positiveCone (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R] : Subsemiring R :=
  Subsemiring.nonneg R

theorem positiveCone_def (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    positiveCone R = Subsemiring.nonneg R := (rfl)

theorem positiveCone_carrier (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (positiveCone R : Set R) = {x : R | 0 ≤ x} := (rfl)

@[simp, grind =]
theorem mem_positiveCone_iff {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {x : R} : x ∈ positiveCone R ↔ 0 ≤ x := Iff.rfl

theorem isCancelAdd_positiveCone (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    IsCancelAdd (positiveCone R) where
  add_left_cancel _ _ _ h := Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  add_right_cancel _ _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem isZeroSumFree_positiveCone (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    IsZeroSumFree (positiveCone R) where
  eq_zero_of_add_eq_zero_left {a b} hab :=
    Subtype.ext ((add_eq_zero_iff_of_nonneg a.2 b.2).mp (congrArg Subtype.val hab)).1
  eq_zero_of_add_eq_zero_right {a b} hab :=
    Subtype.ext ((add_eq_zero_iff_of_nonneg a.2 b.2).mp (congrArg Subtype.val hab)).2

theorem isCancelMulZero_positiveCone (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [IsDomain R] : IsCancelMulZero (positiveCone R) :=
  Subtype.val_injective.isCancelMulZero _ rfl fun _ _ ↦ rfl

private theorem positiveCone_sub_eq {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {a x y t s : positiveCone R} (ht : x + y = a * t) (hs : y = a * s) :
    (x : R) = (a : R) * ((t : R) - (s : R)) := by
  rw [← add_sub_cancel_right (x : R) (y : R),
    show (x : R) + (y : R) = (a : R) * (t : R) from congrArg Subtype.val ht,
    show (y : R) = (a : R) * (s : R) from congrArg Subtype.val hs, ← mul_sub]

/-- Repaired Lemma 6.9 (`paper.tex:885-887`, still unfixed in `v2`), general
partial-order form: under left positivity cancellation `0 < a → 0 ≤ a * u → 0 ≤ u`, every
principal ideal of `positiveCone R` is subtractive. -/
theorem isSubtractive_span_singleton_positiveCone_of_mul_nonneg_right
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (hcancel : ∀ a u : R, 0 < a → 0 ≤ a * u → 0 ≤ u) (a : positiveCone R) :
    (Ideal.span ({a} : Set (positiveCone R))).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [Ideal.mem_span_singleton] at hxy hy ⊢
    obtain ⟨t, ht⟩ := hxy; obtain ⟨s, hs⟩ := hy
    by_cases ha0 : a = 0
    · have h1 : (x : R) + (y : R) = 0 := by simpa [ha0] using congrArg Subtype.val ht
      have h2 : (y : R) = 0 := by simpa [ha0] using congrArg Subtype.val hs
      exact ⟨0, Subtype.ext (by simp [ha0, show (x : R) = 0 by simpa [h2] using h1])⟩
    · have ha_pos : (0 : R) < a := lt_of_le_of_ne a.2 fun h ↦ ha0 (Subtype.ext h.symm)
      have hx_eq := positiveCone_sub_eq ht hs
      exact ⟨⟨(t : R) - (s : R), hcancel _ _ ha_pos (hx_eq ▸ x.2)⟩, Subtype.ext hx_eq⟩

/-- Repaired Lemma 6.9 (`paper.tex:885-887`, still unfixed in `v2`), linearly
ordered form: in any linearly ordered commutative ring `R`, every principal ideal of
`positiveCone R` is subtractive. -/
theorem isSubtractive_span_singleton_positiveCone
    {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] (a : positiveCone R) :
    (Ideal.span ({a} : Set (positiveCone R))).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [Ideal.mem_span_singleton] at hxy hy ⊢
    obtain ⟨t, ht⟩ := hxy; obtain ⟨s, hs⟩ := hy
    have hx_eq := positiveCone_sub_eq ht hs
    rcases le_or_gt (0 : R) ((t : R) - (s : R)) with hts | hts
    · exact ⟨⟨(t : R) - (s : R), hts⟩, Subtype.ext hx_eq⟩
    · have hneg : 0 ≤ -(x : R) := by
        rw [hx_eq, ← mul_neg]; exact mul_nonneg a.2 (neg_nonneg.mpr hts.le)
      exact ⟨0, Subtype.ext (by simp [le_antisymm (neg_nonneg.mp hneg) x.2])⟩

section CounterexampleLemma69

/-- `ℤ[X]` equipped with the coefficientwise partial order. -/
private structure CoeffIntPoly where val : Polynomial ℤ

private theorem cipExt {f g : CoeffIntPoly} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

private noncomputable instance : Zero CoeffIntPoly := ⟨⟨0⟩⟩
private noncomputable instance : One CoeffIntPoly := ⟨⟨1⟩⟩
private noncomputable instance : Add CoeffIntPoly := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
private noncomputable instance : Mul CoeffIntPoly := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
private noncomputable instance : Neg CoeffIntPoly := ⟨fun a ↦ ⟨-a.val⟩⟩
private noncomputable instance : Sub CoeffIntPoly := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

private noncomputable instance instCommRingCoeffIntPoly : CommRing CoeffIntPoly where
  add := (· + ·); zero := 0; nsmul := nsmulRec; mul := (· * ·); one := 1; npow := npowRec
  neg := (- ·); sub := (· - ·); zsmul := zsmulRec
  add_assoc _ _ _ := cipExt (add_assoc _ _ _); add_comm _ _ := cipExt (add_comm _ _)
  zero_add _ := cipExt (zero_add _); add_zero _ := cipExt (add_zero _)
  left_distrib _ _ _ := cipExt (mul_add _ _ _); right_distrib _ _ _ := cipExt (add_mul _ _ _)
  zero_mul _ := cipExt (zero_mul _); mul_zero _ := cipExt (mul_zero _)
  mul_assoc _ _ _ := cipExt (mul_assoc _ _ _); mul_comm _ _ := cipExt (mul_comm _ _)
  one_mul _ := cipExt (one_mul _); mul_one _ := cipExt (mul_one _)
  neg_add_cancel _ := cipExt (neg_add_cancel _)
  sub_eq_add_neg _ _ := cipExt (sub_eq_add_neg _ _)

private instance instPartialOrderCoeffIntPoly : PartialOrder CoeffIntPoly where
  le f g := ∀ n : ℕ, f.val.coeff n ≤ g.val.coeff n
  le_refl _ _ := le_rfl; le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ :=
    cipExt (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ le_antisymm (h₁ n) (h₂ n)))

private instance instIsOrderedAddMonoidCoeffIntPoly : IsOrderedAddMonoid CoeffIntPoly where
  add_le_add_left _ _ h c n := by
    change (_ + c.val).coeff n ≤ (_ + c.val).coeff n
    rw [Polynomial.coeff_add, Polynomial.coeff_add]; exact add_le_add (h n) le_rfl

private instance instZeroLEOneClassCoeffIntPoly : ZeroLEOneClass CoeffIntPoly where
  zero_le_one n := by
    change (0 : Polynomial ℤ).coeff n ≤ (1 : Polynomial ℤ).coeff n
    rw [Polynomial.coeff_zero, Polynomial.coeff_one]; split_ifs <;> omega

private instance instIsOrderedRingCoeffIntPoly : IsOrderedRing CoeffIntPoly :=
  IsOrderedRing.of_mul_nonneg fun f g hf hg n ↦ by
    change 0 ≤ (f.val * g.val).coeff n; rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf x.1) (hg x.2)

private noncomputable def polySignPart (s : ℤ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ n ∈ p.support, Polynomial.monomial n (max (s * p.coeff n) 0)

private theorem coeff_polySignPart (s : ℤ) (p : Polynomial ℤ) (m : ℕ) :
    (polySignPart s p).coeff m = max (s * p.coeff m) 0 := by
  rw [polySignPart, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm <;> [rfl; simp [Polynomial.notMem_support_iff.mp hm]]

private noncomputable def mkCIP (p : Polynomial ℤ) (hp : ∀ n, 0 ≤ p.coeff n) :
    positiveCone CoeffIntPoly := ⟨⟨p⟩, hp⟩

/-- Counterexample to unrestricted Lemma 6.9 (`paper.tex:885-887`, still unfixed
in `v2`): for `R = ℤ[X]` ordered coefficientwise, `D(R⁺) = R` holds, yet `Ideal.span {1 + X}`
in `R⁺ = ℕ[X]` is not subtractive. -/
theorem exists_positiveCone_diff_eq_not_isSubtractive_span_singleton :
    ∃ (R : Type) (_ : CommRing R) (_ : PartialOrder R) (_ : IsOrderedRing R),
      (∀ f : R, ∃ a b : positiveCone R, (a : R) - (b : R) = f) ∧
        ∃ a : positiveCone R, ¬ (Ideal.span ({a} : Set (positiveCone R))).IsSubtractive := by
  refine ⟨CoeffIntPoly, inferInstance, inferInstance, inferInstance, fun f ↦ ?_, ?_⟩
  · refine ⟨mkCIP (polySignPart 1 f.val)
        (fun n ↦ (coeff_polySignPart 1 f.val n).symm ▸ le_max_right _ _),
      mkCIP (polySignPart (-1) f.val)
        (fun n ↦ (coeff_polySignPart (-1) f.val n).symm ▸ le_max_right _ _),
      cipExt (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ by
        change (polySignPart 1 f.val - polySignPart (-1) f.val).coeff n = f.val.coeff n
        rw [Polynomial.coeff_sub, coeff_polySignPart, coeff_polySignPart]; omega))⟩
  · let cipX : positiveCone CoeffIntPoly := mkCIP Polynomial.X fun n ↦ by
      rw [Polynomial.coeff_X]; split_ifs <;> omega
    let a : positiveCone CoeffIntPoly := 1 + cipX
    refine ⟨a, fun hsub ↦ ?_⟩
    have hx : a * cipX ∈ Ideal.span ({a} : Set (positiveCone CoeffIntPoly)) :=
      Ideal.mem_span_singleton.mpr ⟨cipX, rfl⟩
    have hxy : a * cipX + (1 + cipX * cipX * cipX) ∈
        Ideal.span ({a} : Set (positiveCone CoeffIntPoly)) :=
      Ideal.mem_span_singleton.mpr ⟨1 + cipX * cipX, by dsimp only [a]; ring⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
      (hsub.mem_of_add_mem (add_comm (a * cipX) _ ▸ hxy) hx)
    have hval : (1 + Polynomial.X ^ 3 : Polynomial ℤ) = (1 + Polynomial.X) * u.1.val := by
      have h' := congrArg (fun z : positiveCone CoeffIntPoly ↦ z.1.val) hu
      change (1 + Polynomial.X * Polynomial.X * Polynomial.X : Polynomial ℤ) =
        (1 + Polynomial.X) * u.1.val at h'
      rwa [show Polynomial.X * Polynomial.X * Polynomial.X = Polynomial.X ^ 3 by ring] at h'
    have hc0 : u.1.val.coeff 0 = 1 := by
      simpa [Polynomial.mul_coeff_zero] using
        (congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hval).symm
    have hc1 : u.1.val.coeff 1 + u.1.val.coeff 0 = 0 := by
      simpa [Polynomial.mul_coeff_one, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow] using (congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hval).symm
    have hu1 : 0 ≤ u.1.val.coeff 1 := u.2 1
    omega

end CounterexampleLemma69

end PositiveCones

/-! ### Section 6.4: Converse of Theorem 6.10 (Theorem 6.11) -/

section Theorem611

section CounterexampleTheorem611

private def ratGeOneSubsemiring : Subsemiring ℚ where
  carrier := {q : ℚ | q = 0 ∨ 1 ≤ q}
  zero_mem' := Or.inl rfl; one_mem' := Or.inr le_rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb) <;>
      [exact Or.inl (zero_add 0); exact Or.inr (by linarith); exact Or.inr (by linarith);
        exact Or.inr (by linarith)]
  mul_mem' := by
    rintro a b (rfl | ha) (rfl | hb) <;>
      [exact Or.inl (zero_mul 0); exact Or.inl (zero_mul b); exact Or.inl (mul_zero a);
        exact Or.inr (by nlinarith)]

private theorem isCancelAdd_ratGeOne : IsCancelAdd ratGeOneSubsemiring where
  add_left_cancel _ _ _ h := Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  add_right_cancel _ _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))

private theorem isCancelMulZero_ratGeOne : IsCancelMulZero ratGeOneSubsemiring :=
  Subtype.val_injective.isCancelMulZero _ rfl fun _ _ ↦ rfl

private theorem isZeroSumFree_ratGeOne : IsZeroSumFree ratGeOneSubsemiring := by
  have hnn : ∀ x : ratGeOneSubsemiring, (0 : ℚ) ≤ x := by
    rintro ⟨x, rfl | hx⟩ <;> [exact le_rfl; exact le_trans zero_le_one hx]
  exact ⟨fun {a b} h ↦ Subtype.ext ((add_eq_zero_iff_of_nonneg (hnn a) (hnn b)).mp
      (congrArg Subtype.val h)).1, fun {a b} h ↦ Subtype.ext
    ((add_eq_zero_iff_of_nonneg (hnn a) (hnn b)).mp (congrArg Subtype.val h)).2⟩

private theorem isKSimpleSemiring_ratGeOne : IsKSimpleSemiring ratGeOneSubsemiring := by
  refine isKSimpleSemiring_of_add_mul_eq fun a ha0 ↦ ?_
  have ha_pos : (0 : ℚ) < a :=
    lt_of_lt_of_le zero_lt_one (a.2.resolve_left fun h0 ↦ ha0 (Subtype.ext h0))
  refine ⟨1, ⟨1 + (a : ℚ)⁻¹, Or.inr (le_add_of_nonneg_right (inv_nonneg.mpr ha_pos.le))⟩,
    Subtype.ext (by change (1 : ℚ) + 1 * (a : ℚ) = (1 + (a : ℚ)⁻¹) * (a : ℚ)
                    rw [one_mul, add_mul, one_mul, inv_mul_cancel₀ ha_pos.ne', add_comm])⟩

private theorem isUnit_ratGeOne_iff {u : ratGeOneSubsemiring} : IsUnit u ↔ u = 1 := by
  refine ⟨fun ⟨⟨v, w, hvw, _⟩, hu⟩ ↦ Subtype.ext ?_, fun h ↦ h ▸ isUnit_one⟩
  have hq : (v : ℚ) * (w : ℚ) = 1 := congrArg Subtype.val hvw
  have hv1 : (1 : ℚ) ≤ v := v.2.resolve_left fun hv ↦ by simp [hv] at hq
  have hw1 : (1 : ℚ) ≤ w := w.2.resolve_left fun hw ↦ by simp [hw] at hq
  exact (congrArg Subtype.val hu.symm).trans (by nlinarith : (v : ℚ) = 1)

private theorem not_ufm_ratGeOne (hufm : UniqueFactorizationMonoid ratGeOneSubsemiring) :
    False := by
  let two : ratGeOneSubsemiring := ⟨2, Or.inr (by norm_num)⟩
  obtain ⟨p, hp_irr, _⟩ := @WfDvdMonoid.exists_irreducible_factor ratGeOneSubsemiring _
    hufm.toWellFounded two
    (fun h ↦ by simpa [two] using congrArg Subtype.val (isUnit_ratGeOne_iff.mp h))
    (fun h ↦ by simpa [two] using congrArg Subtype.val h)
  have hp_gt : (1 : ℚ) < p :=
    lt_of_le_of_ne (p.2.resolve_left fun h0 ↦ hp_irr.ne_zero (Subtype.ext h0))
      fun hEq ↦ hp_irr.not_isUnit (isUnit_ratGeOne_iff.mpr (Subtype.ext hEq.symm))
  let a : ratGeOneSubsemiring := ⟨(1 + (p : ℚ)) / 2, Or.inr (by linarith)⟩
  let b : ratGeOneSubsemiring :=
    ⟨2 * (p : ℚ) / (1 + (p : ℚ)), Or.inr ((le_div_iff₀ (by linarith)).mpr (by linarith))⟩
  have ha_nu : ¬ IsUnit a := fun h ↦ by
    have hq : (1 + (p : ℚ)) / 2 = 1 := congrArg Subtype.val (isUnit_ratGeOne_iff.mp h); linarith
  have hb_nu : ¬ IsUnit b := fun h ↦ by
    have hq : 2 * (p : ℚ) / (1 + (p : ℚ)) = 1 := congrArg Subtype.val (isUnit_ratGeOne_iff.mp h)
    rw [div_eq_one_iff_eq (by linarith)] at hq; linarith
  exact (hp_irr.isUnit_or_isUnit (Subtype.ext (by
    change (p : ℚ) = ((1 + (p : ℚ)) / 2) * (2 * (p : ℚ) / (1 + (p : ℚ)))
    have : (1 + (p : ℚ)) ≠ 0 := by linarith
    field_simp))).elim ha_nu hb_nu

/-- Counterexample to unrestricted Theorem 6.11 (`paper.tex:908-910`, still unfixed in `v2`):
`{q : ℚ | q = 0 ∨ 1 ≤ q}` is a cancellative, totally ordered, zero-sum-free semidomain which is
`k`-ideal simple (so vacuously every nonzero `k`-prime ideal contains a prime), yet is not a
UFM. -/
theorem exists_ordered_conic_semidomain_prime_in_isKPrime_not_ufm :
    ∃ (S : Type) (_ : CommSemiring S) (_ : LinearOrder S) (_ : IsStrictOrderedRing S),
      IsCancelAdd S ∧ IsCancelMulZero S ∧ IsZeroSumFree S ∧
        (∀ P : Ideal S, P ≠ ⊥ → IsKPrime P → ∃ p ∈ P, Prime p) ∧
        ¬ Nonempty (UniqueFactorizationMonoid S) := by
  refine ⟨ratGeOneSubsemiring, inferInstance, inferInstance, inferInstance,
    isCancelAdd_ratGeOne, isCancelMulZero_ratGeOne, isZeroSumFree_ratGeOne, ?_, ?_⟩
  · intro P hPne hP
    obtain ⟨hsub, htop, _⟩ := isKPrime_iff.mp hP
    rcases isKSimpleSemiring_iff.mp isKSimpleSemiring_ratGeOne P hsub with rfl | rfl <;>
      exact absurd rfl (by assumption)
  · rintro ⟨hufm⟩; exact not_ufm_ratGeOne hufm

end CounterexampleTheorem611

section RepairedTheorem611

private def primeProductsSubmonoid (S : Type*) [CommSemiring S] : Submonoid S where
  carrier := {x : S | ∃ f : Multiset S, (∀ p ∈ f, Prime p) ∧ Associated f.prod x}
  one_mem' := ⟨0, fun _ h ↦ False.elim (Multiset.notMem_zero _ h), Associated.refl 1⟩
  mul_mem' := by
    rintro x y ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩
    exact ⟨f + g, fun p hp ↦ (Multiset.mem_add.mp hp).elim (hf p) (hg p),
      by rw [Multiset.prod_add]; exact hfx.mul_mul hgy⟩

private theorem mem_primeProductsSubmonoid_of_prime {S : Type*} [CommSemiring S]
    {p : S} (hp : Prime p) : p ∈ primeProductsSubmonoid S :=
  ⟨{p}, fun q hq ↦ (Multiset.mem_singleton.mp hq) ▸ hp, by simp⟩

private theorem saturated_primeProductsSubmonoid {S : Type*} [CommSemiring S]
    [IsCancelMulZero S] :
    ∀ {f : Multiset S}, (∀ p ∈ f, Prime p) →
      ∀ {r x : S}, Associated f.prod (r * x) → x ∈ primeProductsSubmonoid S := by
  intro f; induction f using Multiset.induction with
  | empty =>
    intro _ r x hrx; rw [Multiset.prod_zero] at hrx
    exact ⟨0, fun _ h ↦ False.elim (Multiset.notMem_zero _ h),
      (associated_one_iff_isUnit.mpr (isUnit_of_mul_isUnit_right
        (associated_one_iff_isUnit.mp hrx.symm))).symm⟩
  | @cons p f ih =>
    intro hf r x hrx
    have hp : Prime p := hf p (Multiset.mem_cons_self p f)
    have hf' : ∀ q ∈ f, Prime q := fun q hq ↦ hf q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons] at hrx; obtain ⟨u, hu⟩ := hrx
    rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right p f.prod) ⟨u, hu.symm⟩) with
      ⟨r', rfl⟩ | ⟨x', rfl⟩
    · exact ih (r := r') hf' ⟨u, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hu, mul_assoc])⟩
    · obtain ⟨g, hg, hgx'⟩ :=
        ih (r := r) (x := x') hf' ⟨u, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hu]; ring)⟩
      exact ⟨p ::ₘ g, fun q hq ↦ (Multiset.mem_cons.mp hq).elim (· ▸ hp) (hg q),
        by rw [Multiset.prod_cons]; exact (Associated.refl p).mul_mul hgx'⟩

/-- Repaired Theorem 6.11 (`paper.tex:908-910`, still unfixed in `v2`): if `S` is a commutative
semidomain in which every principal ideal is subtractive and every nonzero `k`-prime ideal
contains a prime element, then `S` admits a `UniqueFactorizationMonoid` instance. -/
theorem nonempty_ufm_of_isSubtractive_span_singleton_of_prime_mem_isKPrime
    {S : Type*} [CommSemiring S] [IsCancelMulZero S]
    (hsub : ∀ x : S, (Ideal.span ({x} : Set S)).IsSubtractive)
    (hprime : ∀ P : Ideal S, P ≠ ⊥ → IsKPrime P → ∃ p ∈ P, Prime p) :
    Nonempty (UniqueFactorizationMonoid S) := by
  refine ⟨UniqueFactorizationMonoid.of_exists_prime_factors fun x hx0 ↦ ?_⟩
  by_contra hnot
  have : (Ideal.span ({x} : Set S)).IsSubtractive := hsub x
  have hdisj : Disjoint (Ideal.span ({x} : Set S) : Set S)
      ((primeProductsSubmonoid S : Submonoid S) : Set S) := by
    rw [Set.disjoint_left]; rintro y hy ⟨f, hf, hfr⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact hnot (saturated_primeProductsSubmonoid hf (mul_comm x r ▸ hfr))
  obtain ⟨P, hxP, hPk, hPdisj⟩ := exists_isKPrime_disjoint hdisj
  have hPne : P ≠ ⊥ := fun hbot ↦ hx0 (by simpa [hbot] using hxP (Ideal.subset_span rfl))
  obtain ⟨p, hpP, hp⟩ := hprime P hPne hPk
  exact Set.disjoint_left.mp hPdisj hpP (mem_primeProductsSubmonoid_of_prime hp)

/-- Corollary of repaired Theorem 6.11 for positive cones (`paper.tex:908-910`, still unfixed in
`v2`): for any linearly ordered strict commutative ring `R`, if every nonzero `k`-prime ideal of
`positiveCone R` contains a prime element, then `positiveCone R` admits a
`UniqueFactorizationMonoid` instance. -/
theorem nonempty_ufm_positiveCone_of_prime_mem_isKPrime
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hprime : ∀ P : Ideal (positiveCone R), P ≠ ⊥ → IsKPrime P → ∃ p ∈ P, Prime p) :
    Nonempty (UniqueFactorizationMonoid (positiveCone R)) :=
  @nonempty_ufm_of_isSubtractive_span_singleton_of_prime_mem_isKPrime _ _
    (isCancelMulZero_positiveCone R) isSubtractive_span_singleton_positiveCone hprime

end RepairedTheorem611

end Theorem611

/-! ### Section 6.5: Weakly Noetherian Semirings (Proposition 6.12) -/

section WeaklyNoetherianSemirings

variable {S : Type*} [CommSemiring S]

variable (S) in
/-- A commutative semiring `S` is weakly Noetherian if every ascending chain of subtractive
ideals stabilizes (`paper.tex:916`). -/
def IsWeaklyNoetherianSemiring : Prop :=
  ∀ f : ℕ →o {I : Ideal S // I.IsSubtractive}, ∃ m : ℕ, ∀ n : ℕ, m ≤ n → f n = f m

variable (S) in
theorem isWeaklyNoetherianSemiring_def :
    IsWeaklyNoetherianSemiring S =
      ∀ f : ℕ →o {I : Ideal S // I.IsSubtractive}, ∃ m : ℕ, ∀ n : ℕ, m ≤ n → f n = f m := (rfl)

@[simp, grind =]
theorem isWeaklyNoetherianSemiring_iff :
    IsWeaklyNoetherianSemiring S ↔
      ∀ f : ℕ →o {I : Ideal S // I.IsSubtractive}, ∃ m : ℕ, ∀ n : ℕ, m ≤ n → f n = f m := Iff.rfl

/-- Weakly Noetherian semirings are equivalently those whose poset of subtractive ideals satisfies
`WellFoundedGT`. -/
theorem isWeaklyNoetherianSemiring_iff_wellFoundedGT :
    IsWeaklyNoetherianSemiring S ↔ WellFoundedGT {I : Ideal S // I.IsSubtractive} := by
  rw [isWeaklyNoetherianSemiring_iff, wellFoundedGT_iff_monotone_chain_condition]
  constructor <;> intro h f <;> obtain ⟨m, hm⟩ := h f <;> exact ⟨m, fun n h ↦ (hm n h).symm⟩

/-- Every finite commutative semiring is weakly Noetherian. -/
theorem isWeaklyNoetherianSemiring_of_finite [Finite S] : IsWeaklyNoetherianSemiring S := by
  rw [isWeaklyNoetherianSemiring_iff_wellFoundedGT]
  have : Finite {I : Ideal S // I.IsSubtractive} :=
    Finite.of_injective (fun I ↦ (I.1 : Set S)) fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)
  exact Set.wellFoundedOn_univ.mp
    ((Set.finite_univ : (Set.univ : Set {I : Ideal S // I.IsSubtractive}).Finite).wellFoundedOn)

section CounterexampleProposition612

/-- 4-element commutative semiring `{0, 1, b, a}` (`0 < b < a < 1`, `a^2 = a`, `ab = b^2 = 0`). -/
private structure WNCex4 where
  val : Fin 4
  deriving DecidableEq

private def wnCex4Add (a b : WNCex4) : WNCex4 :=
  ⟨if a.val = 0 then b.val else if b.val = 0 then a.val
   else if a.val = 1 ∨ b.val = 1 then 1 else if a.val = 3 ∨ b.val = 3 then 3 else 2⟩

private def wnCex4Mul (a b : WNCex4) : WNCex4 :=
  ⟨if a.val = 0 ∨ b.val = 0 then 0 else if a.val = 1 then b.val
   else if b.val = 1 then a.val else if a.val = 3 ∧ b.val = 3 then 3 else 0⟩

private instance : Zero WNCex4 := ⟨⟨0⟩⟩
private instance : One WNCex4 := ⟨⟨1⟩⟩
private instance : Add WNCex4 := ⟨wnCex4Add⟩
private instance : Mul WNCex4 := ⟨wnCex4Mul⟩

private instance instCommSemiringWNCex4 : CommSemiring WNCex4 where
  add := (· + ·); zero := 0; nsmul := nsmulRec; mul := (· * ·); one := 1; npow := npowRec
  add_assoc := (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
  zero_add := (by rintro ⟨a⟩; revert a; decide); add_zero := (by rintro ⟨a⟩; revert a; decide)
  add_comm := (by rintro ⟨a⟩ ⟨b⟩; revert a b; decide)
  left_distrib := (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
  right_distrib := (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
  zero_mul := (by rintro ⟨a⟩; revert a; decide); mul_zero := (by rintro ⟨a⟩; revert a; decide)
  mul_assoc := (by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide)
  one_mul := (by rintro ⟨a⟩; revert a; decide); mul_one := (by rintro ⟨a⟩; revert a; decide)
  mul_comm := (by rintro ⟨a⟩ ⟨b⟩; revert a b; decide)

private instance instFiniteWNCex4 : Finite WNCex4 :=
  Finite.of_injective WNCex4.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg WNCex4.mk h

private theorem wnCex4_add_dichotomy (x y : WNCex4) : x + y = x ∨ x + y = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; revert x y; decide

private theorem wnCex4_three_pow (n : ℕ) :
    (⟨3⟩ : WNCex4) ^ n = ⟨1⟩ ∨ (⟨3⟩ : WNCex4) ^ n = ⟨3⟩ := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih => rcases ih with h | h <;> rw [pow_succ, h] <;> exact Or.inr (by decide)

/-- Counterexample to unrestricted Proposition 6.12 (`paper.tex:918-920`, still unfixed in
`v2`): there exist a finite (hence weakly Noetherian) commutative semiring `S` and a
`k`-irreducible ideal `I` of `S` that is not `k`-primary. -/
theorem exists_isWeaklyNoetherianSemiring_isKIrreducible_not_isKPrimary :
    ∃ (S : Type) (_ : CommSemiring S) (I : Ideal S),
      IsWeaklyNoetherianSemiring S ∧ IsKIrreducible I ∧ ¬ IsKPrimary I := by
  refine ⟨WNCex4, inferInstance, ⊥, isWeaklyNoetherianSemiring_of_finite, ?_, ?_⟩
  · refine isKIrreducible_iff.mpr ⟨inferInstance,
      by rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_bot]; decide, fun A B hA hB hAB ↦ ?_⟩
    by_cases hle : A ≤ B
    · exact Or.inl (inf_eq_left.mpr hle ▸ hAB)
    · right; obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hle
      have hBA : B ≤ A := fun y hyB ↦ (wnCex4_add_dichotomy x y).elim
        (fun hxy ↦ hA.mem_of_add_mem (add_comm y x ▸ hxy.symm ▸ hxA) hxA)
        (fun hxy ↦ absurd (hB.mem_of_add_mem (hxy.symm ▸ hyB) hyB) hxB)
      exact inf_eq_right.mpr hBA ▸ hAB
  · intro hp; rw [isKPrimary_iff, Ideal.isPrimary_iff] at hp
    have hmul : (⟨2⟩ : WNCex4) * ⟨3⟩ ∈ (⊥ : Ideal WNCex4) := by rw [Submodule.mem_bot]; decide
    have h2 : (⟨2⟩ : WNCex4) ∉ (⊥ : Ideal WNCex4) := fun h ↦ by
      rw [Submodule.mem_bot] at h; revert h; decide
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((hp.2.2 hmul).resolve_left h2)
    rw [Submodule.mem_bot] at hn
    rcases wnCex4_three_pow n with h | h <;> rw [h] at hn <;> revert hn <;> decide

end CounterexampleProposition612

/-- Repaired Proposition 6.12 (`paper.tex:918-920`, still unfixed in
`v2`): in a weakly Noetherian left subtractive (`k`-)semiring, every `k`-irreducible ideal is
`k`-primary. -/
theorem IsKIrreducible.isKPrimary_of_isWeaklyNoetherianSemiring [Semiring.IsLeftSubtractive S]
    (hS : IsWeaklyNoetherianSemiring S) {I : Ideal S} (hI : IsKIrreducible I) :
    IsKPrimary I := by
  obtain ⟨hsub, hne, hirr⟩ := isKIrreducible_iff.mp hI
  refine isKPrimary_iff.mpr ⟨hsub, ?_⟩
  rw [Ideal.isPrimary_iff]; refine ⟨hne, fun {a b} hab ↦ ?_⟩
  by_cases ha : a ∈ I; · exact Or.inl ha
  right
  let f : ℕ →o {J : Ideal S // J.IsSubtractive} :=
    { toFun := fun n ↦ ⟨I.colon ({b ^ n} : Set S), inferInstance⟩
      monotone' := fun m n hmn r (hr : r ∈ I.colon ({b ^ m} : Set S)) ↦ by
        change r ∈ I.colon ({b ^ n} : Set S)
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [pow_add, ← mul_assoc]; exact I.mul_mem_right (b ^ k) hr }
  obtain ⟨m, hm⟩ := (isWeaklyNoetherianSemiring_iff.mp hS) f
  have hm1 : (f (m + 1)).1 = (f m).1 := congrArg Subtype.val (hm (m + 1) (Nat.le_succ m))
  have hAB : (Ideal.span ({a} : Set S) ⊔ I) ⊓ (Ideal.span ({b ^ m} : Set S) ⊔ I) = I := by
    refine le_antisymm ?_ (le_inf le_sup_right le_sup_right)
    intro x ⟨(hxA : x ∈ Ideal.span ({a} : Set S) ⊔ I),
      (hxB : x ∈ Ideal.span ({b ^ m} : Set S) ⊔ I)⟩
    rw [Ideal.mem_span_singleton_sup] at hxA hxB
    obtain ⟨s, i₂, hi₂, hs⟩ := hxA; obtain ⟨r, i₁, hi₁, hr⟩ := hxB
    have hbx : b * x ∈ I := by
      rw [← hs, mul_add]
      exact I.add_mem (by rw [mul_comm b, mul_assoc]; exact I.mul_mem_left s hab)
        (I.mul_mem_left b hi₂)
    have hbm1 : r * b ^ (m + 1) ∈ I := hsub.mem_of_add_mem (by
      rw [show r * b ^ (m + 1) + b * i₁ = b * (r * b ^ m + i₁) by rw [pow_succ]; ring, hr]
      exact hbx) (I.mul_mem_left b hi₁)
    have hr1 : r ∈ (f (m + 1)).1 := by
      change r ∈ I.colon ({b ^ (m + 1)} : Set S)
      rwa [Submodule.mem_colon_singleton, smul_eq_mul]
    rw [hm1] at hr1
    have hrm : r * b ^ m ∈ I := by
      change r ∈ I.colon ({b ^ m} : Set S) at hr1
      rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hr1
    rw [← hr]; exact I.add_mem hrm hi₁
  rcases hirr inferInstance inferInstance hAB with hAI | hBI
  · exact absurd (hAI ▸ Submodule.mem_sup_left (Ideal.subset_span rfl)) ha
  · exact Ideal.mem_radical_iff.mpr ⟨m, hBI ▸ Submodule.mem_sup_left (Ideal.subset_span rfl)⟩

end WeaklyNoetherianSemirings

end Papers.arxiv_2601_02120
