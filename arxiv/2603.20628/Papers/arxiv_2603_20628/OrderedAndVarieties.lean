module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Criteria for existence
   of semigroup homomorphisms and projective rank functions", arXiv:2603.20628,
   https://arxiv.org/abs/2603.20628. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Separability.ZeroExtension
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2603_20628.MainTheorem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Ordered Semigroups, Finitely-Many-to-One Criteria, and Semigroup Varieties

Formalization of the Section 3 conditions, examples, finitely-many-to-one transfer tools,
countable subsemigroup reduction, and semigroup variety results in George M. Bergman,
*Criteria for existence of semigroup homomorphisms and projective rank functions*
(`arXiv:2603.20628`, lines 538–654).

## Main declarations

- `hasNatOrderedSemigroupStructure_implies`: a strict ordering of order-type `ℕ` implies
  cancellativity (`\label{d.cancel}`), power cancellativity (`\label{d.pwr}`), and universal
  finite weak divisors (`\label{d.T_wk_div}`).
- `hasNatOrderedSemigroupStructure_addSubsemigroup_of_unbounded_strictMono`, `bergmanSeq`,
  `freeCommSemigroup_mulEquiv_addSubsemigroup_of_linearIndependent`,
  `hasNatOrderedSemigroupStructure_freeCommSemigroup`,
  `hasNatOrderedSemigroupStructure_freeSemigroup`: examples of `\label{d.ord_like_N}`.
- `hasFiniteWeakDivisorsOn_of_finite_fibers`, `hasFiniteWeakDivisorsOn_univ_of_finite_fibers`,
  `isCancelMul_freeSemigroup`, `isPowerCancellative_freeSemigroup`,
  `hasFiniteWeakDivisorsOn_freeSemigroup_countable`: finitely-many-to-one criteria
  (`\label{d.fin_to_1'}`, `\label{d.fin_to_1}`) and free-semigroup properties.
- `hasFiniteWeakDivisorsOn_univ_iff_countable_subsemigroups`, `IsSemigroupVariety`,
  `SatisfiesNoPowerCollapse`, `satisfiesNoPowerCollapse_iff_freeAlgebra_punit_mulEquiv`,
  `hasFiniteWeakDivisorsOn_freeAlgebra_of_satisfiesNoPowerCollapse`, `centralPairVariety`:
  countable subsemigroup reduction, varieties avoiding `x^m = x^n` (`\label{d.not_x^m=x^n}`), and
  the `x * y * z = z * x * y` counterexample.
-/

public section

namespace Papers.arxiv_2603_20628

open FirstOrder Language

/-! ### Section 1: Strict Ordering of Order-Type `ℕ` -/

section NatOrderedSemigroups

variable {T : Type*} [Semigroup T]

private lemma isLeftCancelMul_of_strictMono [LinearOrder T] [MulLeftStrictMono T] :
    IsLeftCancelMul T := ⟨fun a x y hxy ↦ by
  rcases lt_trichotomy x y with h | h | h
  · exact (ne_of_lt (mul_lt_mul_right h a) hxy).elim
  · exact h
  · exact (ne_of_gt (mul_lt_mul_right h a) hxy).elim⟩

private lemma isRightCancelMul_of_strictMono [LinearOrder T] [MulRightStrictMono T] :
    IsRightCancelMul T := ⟨fun a x y hxy ↦ by
  rcases lt_trichotomy x y with h | h | h
  · exact (ne_of_lt (mul_lt_mul_left h a) hxy).elim
  · exact h
  · exact (ne_of_gt (mul_lt_mul_left h a) hxy).elim⟩

/-- In a linearly ordered semigroup with strictly monotone left and right multiplication, every
idempotent element is a two-sided identity. -/
theorem isIdentity_of_isIdempotent [LinearOrder T] [MulLeftStrictMono T] [MulRightStrictMono T]
    {e : T} (he : e * e = e) : ∀ a : T, e * a = a ∧ a * e = a := fun a ↦ by
  have := isLeftCancelMul_of_strictMono (T := T)
  have := isRightCancelMul_of_strictMono (T := T)
  exact ⟨mul_left_cancel (a := e) (by rw [← mul_assoc, he]),
    mul_right_cancel (b := e) (by rw [mul_assoc, he])⟩

omit [Semigroup T] in
private lemma not_exists_strictAnti_step [LinearOrder T] (eIso : T ≃o ℕ) (step : T → T)
    (hstep : StrictMono step) {b : T} (h0 : step b < b) : False := by
  let seq : ℕ → T := fun n ↦ Nat.rec b (fun _ x ↦ step x) n
  have hdec : ∀ n, eIso (seq (n + 1)) < eIso (seq n) := fun n ↦ eIso.lt_iff_lt.mpr (by
    induction n with
    | zero => exact h0
    | succ _ ih => exact hstep ih)
  have hle : ∀ n, eIso (seq n) + n ≤ eIso (seq 0) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => have := hdec k; omega
  have := hle (eIso (seq 0) + 1); omega

/-- In a semigroup with a strict total ordering of order-type `ℕ`, multiplying on either side by
a non-identity element strictly increases every element. -/
theorem lt_mul_of_not_identity [LinearOrder T] [MulLeftStrictMono T] [MulRightStrictMono T]
    (eIso : T ≃o ℕ) {a : T} (ha : ¬ ∀ x : T, a * x = x ∧ x * a = x) (b : T) :
    b < a * b ∧ b < b * a := by
  have := isLeftCancelMul_of_strictMono (T := T)
  have := isRightCancelMul_of_strictMono (T := T)
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy b (a * b) with hlt | heq | hgt
    · exact hlt
    · exact (ha (isIdentity_of_isIdempotent (mul_right_cancel
        (by rw [mul_assoc, ← heq]; exact heq.symm)))).elim
    · exact (not_exists_strictAnti_step eIso (a * ·) (fun _ _ h ↦ mul_lt_mul_right h a) hgt).elim
  · rcases lt_trichotomy b (b * a) with hlt | heq | hgt
    · exact hlt
    · exact (ha (isIdentity_of_isIdempotent (mul_left_cancel
        (by rw [← mul_assoc, ← heq]; exact heq.symm)))).elim
    · exact (not_exists_strictAnti_step eIso (· * a) (fun _ _ h ↦ mul_lt_mul_left h a) hgt).elim

/-- In a semigroup with a strict total ordering of order-type `ℕ`, multiplying on either side never
decreases an element. -/
theorem le_mul_of_natOrder [LinearOrder T] [MulLeftStrictMono T] [MulRightStrictMono T]
    (eIso : T ≃o ℕ) (a b : T) : b ≤ a * b ∧ b ≤ b * a := by
  by_cases ha : ∀ x : T, a * x = x ∧ x * a = x
  · rw [(ha b).1, (ha b).2]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(lt_mul_of_not_identity eIso ha b).1.le, (lt_mul_of_not_identity eIso ha b).2.le⟩

/-- In a semigroup with a strict total ordering of order-type `ℕ`, every divisor of `b` satisfies
`a ≤ b`. -/
theorem le_of_isSemigroupDivisor [LinearOrder T] [MulLeftStrictMono T] [MulRightStrictMono T]
    (eIso : T ≃o ℕ) {a b : T} (h : IsSemigroupDivisor a b) : a ≤ b := by
  rcases isSemigroupDivisor_iff.mp h with ⟨x, y, hxy⟩
  cases x with
  | one =>
    cases y with
    | one => simp only [one_mul, mul_one, WithOne.coe_inj] at hxy; exact hxy.symm.le
    | coe y' =>
      simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
      exact hxy ▸ (le_mul_of_natOrder eIso y' a).2
  | coe x' =>
    cases y with
    | one =>
      simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
      exact hxy ▸ (le_mul_of_natOrder eIso x' a).1
    | coe y' =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj] at hxy
      exact hxy ▸ (le_mul_of_natOrder eIso x' a).1.trans (le_mul_of_natOrder eIso y' (x' * a)).2

/-- Under strictly monotone left and right multiplication, every positive power map is strictly
monotone. -/
theorem semigroupPow_strictMono [LinearOrder T] [MulLeftStrictMono T] [MulRightStrictMono T]
    (d : ℕ+) : StrictMono (fun x : T ↦ semigroupPow x d) := fun x y hxy ↦ by
  dsimp only
  induction d using PNat.recOn with
  | one => simpa using hxy
  | succ k ih =>
    rw [semigroupPow_succ, semigroupPow_succ]
    exact (mul_lt_mul_left ih x).trans (mul_lt_mul_right hxy (semigroupPow y k))

private lemma le_semigroupPow_of_mem_semigroupPowSet [LinearOrder T] [MulLeftStrictMono T]
    [MulRightStrictMono T] {A : Set T} {m : T} (hm : ∀ a ∈ A, a ≤ m) {d : ℕ+} {t : T}
    (ht : t ∈ semigroupPowSet A d) : t ≤ semigroupPow m d := by
  induction d using PNat.recOn generalizing t with
  | one => rw [semigroupPowSet_one] at ht; simpa using hm t ht
  | succ k ih =>
    rw [mem_semigroupPowSet_succ_iff] at ht
    rcases ht with ⟨x, hx, a, ha, rfl⟩
    rw [semigroupPow_succ]
    have h1 : x * a ≤ semigroupPow m k * a :=
      (eq_or_lt_of_le (ih hx)).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (mul_lt_mul_left h a).le)
    have h2 : semigroupPow m k * a ≤ semigroupPow m k * m :=
      (eq_or_lt_of_le (hm a ha)).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ (mul_lt_mul_right h (semigroupPow m k)).le)
    exact h1.trans h2

/-- Every weak divisor of a finite subset `A` of a strictly `ℕ`-ordered semigroup lies below some
element of `A`. -/
theorem exists_ge_of_isWeakDivisor [LinearOrder T] [MulLeftStrictMono T] [MulRightStrictMono T]
    (eIso : T ≃o ℕ) {s : T} {A : Set T} (hA : A.Finite) (hs : IsWeakDivisor s A) :
    ∃ a ∈ A, s ≤ a := by
  by_cases hAne : A.Nonempty
  · classical
    let m : T := hA.toFinset.max' (hA.toFinset_nonempty.mpr hAne)
    have hmA : m ∈ A := hA.mem_toFinset.mp (Finset.max'_mem _ _)
    have hle : ∀ a ∈ A, a ≤ m := fun a ha ↦ Finset.le_max' _ a (hA.mem_toFinset.mpr ha)
    rcases isWeakDivisor_iff.mp hs with ⟨d, t, ht, hdiv⟩
    have hpow : semigroupPow s d ≤ semigroupPow m d :=
      (le_of_isSemigroupDivisor eIso hdiv).trans (le_semigroupPow_of_mem_semigroupPowSet hle ht)
    exact ⟨m, hmA, (semigroupPow_strictMono d).le_iff_le.mp hpow⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
    exact (not_isWeakDivisor_empty s hs).elim

/-- A semigroup with a strict ordering of order-type `ℕ` is left and right cancellative. -/
theorem isCancelMul_of_hasNatOrderedSemigroupStructure
    (h : HasNatOrderedSemigroupStructure T) : IsCancelMul T := by
  rcases hasNatOrderedSemigroupStructure_iff.mp h with ⟨_, _, _, _⟩
  have := isLeftCancelMul_of_strictMono (T := T)
  have := isRightCancelMul_of_strictMono (T := T)
  exact ⟨⟩

/-- A semigroup with a strict ordering of order-type `ℕ` is power cancellative. -/
theorem isPowerCancellative_of_hasNatOrderedSemigroupStructure
    (h : HasNatOrderedSemigroupStructure T) : IsPowerCancellative T := by
  rcases hasNatOrderedSemigroupStructure_iff.mp h with ⟨_, _, _, _⟩
  rw [isPowerCancellative_iff]
  exact fun _ _ d hxy ↦ (semigroupPow_strictMono d).injective hxy

/-- In a semigroup with a strict ordering of order-type `ℕ`, every finite subset has only finitely
many weak divisors. -/
theorem hasFiniteWeakDivisorsOn_univ_of_hasNatOrderedSemigroupStructure
    (h : HasNatOrderedSemigroupStructure T) : HasFiniteWeakDivisorsOn T Set.univ := by
  rcases hasNatOrderedSemigroupStructure_iff.mp h with ⟨_, ⟨eIso⟩, _, _⟩
  rw [hasFiniteWeakDivisorsOn_iff]
  intro A hA _
  by_cases hAne : A.Nonempty
  · classical
    let m : T := hA.toFinset.max' (hA.toFinset_nonempty.mpr hAne)
    have hle : ∀ a ∈ A, a ≤ m := fun a ha ↦ Finset.le_max' _ a (hA.mem_toFinset.mpr ha)
    have hsub : weakDivisors A ⊆ Set.Iic m := fun _ hs ↦ by
      rcases exists_ge_of_isWeakDivisor eIso hA (mem_weakDivisors_iff.mp hs) with ⟨a, ha, hsa⟩
      exact hsa.trans (hle a ha)
    exact (((Set.finite_Iic (eIso m)).preimage eIso.injective.injOn).subset
      fun _ hx ↦ eIso.monotone hx).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne; simp

/-- A strict ordering of order-type `ℕ` implies cancellativity, power cancellativity, and finite
weak divisors for all finite subsets. -/
theorem hasNatOrderedSemigroupStructure_implies (h : HasNatOrderedSemigroupStructure T) :
    IsCancelMul T ∧ IsPowerCancellative T ∧ HasFiniteWeakDivisorsOn T Set.univ :=
  ⟨isCancelMul_of_hasNatOrderedSemigroupStructure h,
   isPowerCancellative_of_hasNatOrderedSemigroupStructure h,
   hasFiniteWeakDivisorsOn_univ_of_hasNatOrderedSemigroupStructure h⟩

/-- Corollary of the main theorem when `T` admits a strict semigroup ordering of order-type `ℕ`. -/
theorem exists_mulHom_comp_eq_iff_of_hasNatOrderedSemigroupStructure
    {P S : Type*} [Semigroup P] [Semigroup S]
    (f : P →ₙ* S) (g : P →ₙ* T) (X : Set S)
    (hX : Subsemigroup.closure X = ⊤)
    (hdiv : ∀ s : S, ∃ p : P, IsSemigroupDivisor s (f p))
    (hord : HasNatOrderedSemigroupStructure T) :
    IsSingleRelationRealizable f g X ↔ ∃ h : S →ₙ* T, h.comp f = g := by
  have ⟨hcanc, hpwr, hfin⟩ := hasNatOrderedSemigroupStructure_implies hord
  exact @exists_mulHom_comp_eq_iff_of_hasFiniteWeakDivisorsOn_univ _ _ _ _ _ _
    f g X hX hdiv hcanc hpwr hfin

/-- `Multiplicative ℕ` admits a strict semigroup ordering of order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_multiplicative_nat :
    HasNatOrderedSemigroupStructure (Multiplicative ℕ) :=
  hasNatOrderedSemigroupStructure_iff.mpr
    ⟨inferInstance, ⟨⟨Multiplicative.toAdd, Iff.rfl⟩⟩,
      ⟨fun a b c hbc ↦ add_lt_add_right
        (show Multiplicative.toAdd b < Multiplicative.toAdd c from hbc) (Multiplicative.toAdd a)⟩,
      ⟨fun a b c hbc ↦ add_lt_add_left
        (show Multiplicative.toAdd b < Multiplicative.toAdd c from hbc) (Multiplicative.toAdd a)⟩⟩

/-- `Multiplicative ℕ+` admits a strict semigroup ordering of order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_multiplicative_pnat :
    HasNatOrderedSemigroupStructure (Multiplicative ℕ+) :=
  hasNatOrderedSemigroupStructure_iff.mpr
    ⟨inferInstance,
      ⟨(⟨Multiplicative.toAdd, Iff.rfl⟩ : Multiplicative ℕ+ ≃o ℕ+).trans OrderIso.pnatIsoNat⟩,
      ⟨fun a b c hbc ↦ add_lt_add_right
        (show Multiplicative.toAdd b < Multiplicative.toAdd c from hbc) (Multiplicative.toAdd a)⟩,
      ⟨fun a b c hbc ↦ add_lt_add_left
        (show Multiplicative.toAdd b < Multiplicative.toAdd c from hbc) (Multiplicative.toAdd a)⟩⟩

/-- Every finite subset of `Multiplicative ℕ` has only finitely many weak divisors. -/
theorem hasFiniteWeakDivisorsOn_multiplicative_nat :
    HasFiniteWeakDivisorsOn (Multiplicative ℕ) Set.univ :=
  hasFiniteWeakDivisorsOn_univ_of_hasNatOrderedSemigroupStructure
    hasNatOrderedSemigroupStructure_multiplicative_nat

/-- Every finite subset of `Multiplicative ℕ+` has only finitely many weak divisors. -/
theorem hasFiniteWeakDivisorsOn_multiplicative_pnat :
    HasFiniteWeakDivisorsOn (Multiplicative ℕ+) Set.univ :=
  hasFiniteWeakDivisorsOn_univ_of_hasNatOrderedSemigroupStructure
    hasNatOrderedSemigroupStructure_multiplicative_pnat

end NatOrderedSemigroups

/-! ### Section 2: Examples of Strictly `ℕ`-Ordered Semigroups -/

section OrderedExamples

private lemma freeSemigroup_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeSemigroup.map f) := fun _ _ h ↦
  wordLetters_injective (List.map_injective_iff.mpr hf (by simpa using congrArg wordLetters h))

private lemma exists_freeSemigroup_map_val {α : Type*} {S : Set α} (w : FreeSemigroup α)
    (h : ∀ a ∈ wordLetters w, a ∈ S) :
    ∃ w' : FreeSemigroup S, FreeSemigroup.map Subtype.val w' = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => exact ⟨FreeSemigroup.of ⟨a, h a (by simp)⟩, by simp⟩
  | ih2 a _ _ ihr =>
    obtain ⟨wr, hwr⟩ := ihr fun b hb ↦ h b (by simp [hb])
    exact ⟨FreeSemigroup.of ⟨a, h a (by simp)⟩ * wr, by simp [hwr]⟩

private lemma wordLetters_semigroupPow_length {α : Type*} (x : FreeSemigroup α) (d : ℕ+) :
    (wordLetters (semigroupPow x d)).length = d.val * (wordLetters x).length := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, wordLetters_mul, List.length_append, ih, PNat.add_coe, PNat.one_coe,
      add_mul, one_mul]

private lemma freeCommSemigroup_toFinsupp_semigroupPow {α : Type*} (x : FreeCommSemigroup α)
    (d : ℕ+) : (semigroupPow x d).toFinsupp = d.val • x.toFinsupp := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, FreeCommSemigroup.toFinsupp_mul, ih, PNat.add_coe, PNat.one_coe,
      add_nsmul, one_nsmul]

/-- Any infinite linearly ordered type in which every principal lower set `Iic x` is finite is
order-isomorphic to `ℕ`. -/
theorem nonempty_orderIso_nat_of_infinite_finite_Iic {α : Type*} [LinearOrder α] [Infinite α]
    (hfin : ∀ x : α, (Set.Iic x).Finite) : Nonempty (α ≃o ℕ) := by
  classical
  let f : α → ℕ := fun x ↦ (Set.Iio x).ncard
  have hfinIio : ∀ x : α, (Set.Iio x).Finite := fun x ↦ (hfin x).subset Set.Iio_subset_Iic_self
  have hf_strict : StrictMono f := fun x y hxy ↦
    Set.ncard_lt_ncard ⟨fun _ hz ↦ lt_trans hz hxy, fun hsub ↦ lt_irrefl x (hsub hxy)⟩ (hfinIio y)
  have hf_surj : Function.Surjective f := fun n ↦ by
    have hex : ∃ x : α, n ≤ f x := by
      by_contra h; push Not at h
      exact Set.infinite_range_of_injective hf_strict.injective
        ((Set.finite_Iio n).subset fun _ ⟨x, hx⟩ ↦ hx ▸ h x)
    rcases hex with ⟨x, hx⟩
    let S : Set α := {y | y ≤ x ∧ n ≤ f y}
    have hSfin : S.Finite := (hfin x).subset fun _ hy ↦ hy.1
    let x₀ : α := hSfin.toFinset.min' (hSfin.toFinset_nonempty.mpr ⟨x, le_rfl, hx⟩)
    have hx₀S : x₀ ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have hmin : ∀ y ∈ S, x₀ ≤ y := fun y hy ↦ Finset.min'_le _ y (hSfin.mem_toFinset.mpr hy)
    have himg : f '' Set.Iio x₀ ⊆ Set.Iio n := by
      rintro _ ⟨y, hy, rfl⟩
      change f y < n
      by_contra hge; push Not at hge
      exact not_le_of_gt hy (hmin y ⟨hy.le.trans hx₀S.1, hge⟩)
    have hle : f x₀ ≤ n := by
      calc f x₀ = (f '' Set.Iio x₀).ncard :=
            (Set.ncard_image_of_injective _ hf_strict.injective).symm
        _ ≤ (Set.Iio n).ncard := Set.ncard_le_ncard himg (Set.finite_Iio n)
        _ = n := by rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    exact ⟨x₀, le_antisymm hle hx₀S.2⟩
  exact ⟨RelIso.ofSurjective (OrderEmbedding.ofStrictMono f hf_strict) hf_surj⟩

/-- A strict ordering of order-type `ℕ` pulls back along any injective homomorphism from an
infinite semigroup. -/
theorem hasNatOrderedSemigroupStructure_of_injective {S T : Type*} [Semigroup S] [Semigroup T]
    [Infinite S] (f : S →ₙ* T) (hf : Function.Injective f)
    (hT : HasNatOrderedSemigroupStructure T) : HasNatOrderedSemigroupStructure S := by
  rcases hasNatOrderedSemigroupStructure_iff.mp hT with ⟨loT, ⟨eIso⟩, _, _⟩
  let loS : LinearOrder S := LinearOrder.lift' f hf
  have hfinIic : ∀ x : S, (Set.Iic x).Finite := fun x ↦
    ((Set.finite_Iic (eIso (f x))).preimage (eIso.injective.comp hf).injOn).subset
      fun _ hy ↦ eIso.monotone hy
  refine hasNatOrderedSemigroupStructure_iff.mpr
    ⟨loS, nonempty_orderIso_nat_of_infinite_finite_Iic hfinIic,
      ⟨fun a b c hbc ↦ by
        have hbc' : f b < f c := hbc
        change f (a * b) < f (a * c); rw [map_mul, map_mul]; exact mul_lt_mul_right hbc' (f a)⟩,
      ⟨fun a b c hbc ↦ by
        have hbc' : f b < f c := hbc
        change f (b * a) < f (c * a); rw [map_mul, map_mul]; exact mul_lt_mul_left hbc' (f a)⟩⟩

/-- A strict ordering of order-type `ℕ` transfers across a semigroup isomorphism. -/
theorem hasNatOrderedSemigroupStructure_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hT : HasNatOrderedSemigroupStructure T) : HasNatOrderedSemigroupStructure S := by
  rcases hasNatOrderedSemigroupStructure_iff.mp hT with ⟨_, ⟨eIso⟩, _, _⟩
  have : Infinite S := (Equiv.infinite_iff e.toEquiv).mpr
    (Infinite.of_surjective eIso eIso.surjective)
  exact hasNatOrderedSemigroupStructure_of_injective e.toMulHom e.injective hT

private noncomputable def evalRealAdd (a : ℕ → ℝ) (x : FreeCommSemigroup ℕ) : ℝ :=
  x.toFinsupp.sum fun n k ↦ (k : ℝ) * a n

private lemma evalRealAdd_mul (a : ℕ → ℝ) (x y : FreeCommSemigroup ℕ) :
    evalRealAdd a (x * y) = evalRealAdd a x + evalRealAdd a y := by
  simp only [evalRealAdd, FreeCommSemigroup.toFinsupp_mul]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]

private lemma evalRealAdd_mem_closure (a : ℕ → ℝ) (x : FreeCommSemigroup ℕ) :
    evalRealAdd a x ∈ AddSubsemigroup.closure (Set.range a) := by
  induction x with
  | of_case n => simp only [evalRealAdd, FreeCommSemigroup.toFinsupp_of, Finsupp.sum_single_index,
      Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]; exact AddSubsemigroup.subset_closure ⟨n, rfl⟩
  | mul_case _ _ hy hz => rw [evalRealAdd_mul]; exact AddSubsemigroup.add_mem _ hy hz

private lemma exists_evalRealAdd_of_mem_closure {a : ℕ → ℝ} {r : ℝ}
    (hr : r ∈ AddSubsemigroup.closure (Set.range a)) :
    ∃ x : FreeCommSemigroup ℕ, evalRealAdd a x = r :=
  AddSubsemigroup.closure_induction
    (p := fun y _ ↦ ∃ x : FreeCommSemigroup ℕ, evalRealAdd a x = y)
    (by rintro _ ⟨n, rfl⟩; exact ⟨FreeCommSemigroup.of n, by simp [evalRealAdd]⟩)
    (by rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, evalRealAdd_mul a x y⟩) hr

private lemma finite_evalRealAdd_le {a : ℕ → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0)
    (hunb : ∀ M : ℝ, ∃ n : ℕ, M < a n) (B : ℝ) :
    {x : FreeCommSemigroup ℕ | evalRealAdd a x ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := hunb B; obtain ⟨K, hK⟩ := exists_nat_gt (B / a 0)
  have hKB : B < (K : ℝ) * a 0 := (div_lt_iff₀ ha0).mp hK
  have hnn : ∀ x : FreeCommSemigroup ℕ, ∀ m ∈ x.toFinsupp.support,
      0 ≤ (x.toFinsupp m : ℝ) * a m :=
    fun _ m _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha0.le.trans (ha.monotone (Nat.zero_le m)))
  have hterm : ∀ (x : FreeCommSemigroup ℕ) (n : ℕ),
      (x.toFinsupp n : ℝ) * a n ≤ evalRealAdd a x := fun x n ↦ by
    by_cases hn : n ∈ x.toFinsupp.support
    · exact Finset.single_le_sum (f := fun m ↦ (x.toFinsupp m : ℝ) * a m) (hnn x) hn
    · rw [Finsupp.notMem_support_iff.mp hn, Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg (hnn x)
  have hltK : ∀ x : FreeCommSemigroup ℕ, evalRealAdd a x ≤ B → ∀ n : ℕ, x.toFinsupp n < K := by
    intro x hx n
    have h1 := mul_le_mul_of_nonneg_left (ha.monotone (Nat.zero_le n))
      (Nat.cast_nonneg (x.toFinsupp n))
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right
      ((h1.trans (hterm x n)).trans_lt (hx.trans_lt hKB)) ha0.le)
  have hltN : ∀ x : FreeCommSemigroup ℕ, evalRealAdd a x ≤ B →
      ∀ n : ℕ, x.toFinsupp n ≠ 0 → n < N := fun x hx n hn ↦ by
    have hpos : (1 : ℝ) ≤ (x.toFinsupp n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have h1 := le_mul_of_one_le_left (ha0.le.trans (ha.monotone (Nat.zero_le n))) hpos
    exact ha.lt_iff_lt.mp ((h1.trans (hterm x n)).trans_lt (hx.trans_lt hN))
  let ψ : {x : FreeCommSemigroup ℕ | evalRealAdd a x ≤ B} → (Fin N → Fin K) :=
    fun x i ↦ ⟨x.1.toFinsupp i.1, hltK x.1 x.2 i.1⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective ψ fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ ?_)
  apply Subtype.ext; ext n
  by_cases hn : n < N
  · exact congrArg Fin.val (congrFun hxy ⟨n, hn⟩)
  · rw [show x.toFinsupp n = 0 from by_contra fun h ↦ hn (hltN x hx n h),
        show y.toFinsupp n = 0 from by_contra fun h ↦ hn (hltN y hy n h)]

/-- The multiplicative semigroup corresponding to the additive subsemigroup of `ℝ` generated by
an unbounded strictly increasing sequence of positive real numbers admits a strict ordering of
order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_addSubsemigroup_of_unbounded_strictMono
    {a : ℕ → ℝ} (ha : StrictMono a) (ha0 : 0 < a 0) (hunb : ∀ M : ℝ, ∃ n : ℕ, M < a n) :
    HasNatOrderedSemigroupStructure (Multiplicative (AddSubsemigroup.closure (Set.range a))) := by
  let S := AddSubsemigroup.closure (Set.range a)
  have : Infinite (Multiplicative S) := Infinite.of_injective
    (fun n : ℕ ↦ Multiplicative.ofAdd ⟨a n, AddSubsemigroup.subset_closure ⟨n, rfl⟩⟩)
    (fun _ _ h ↦ ha.injective (congrArg Subtype.val (Multiplicative.ofAdd.injective h)))
  have hfinIic : ∀ x : Multiplicative S, (Set.Iic x).Finite := fun x ↦ by
    let f : FreeCommSemigroup ℕ → Multiplicative S :=
      fun w ↦ Multiplicative.ofAdd ⟨evalRealAdd a w, evalRealAdd_mem_closure a w⟩
    refine ((finite_evalRealAdd_le ha ha0 hunb (Multiplicative.toAdd x).1).image f).subset
      fun y hy ↦ ?_
    rcases exists_evalRealAdd_of_mem_closure (Multiplicative.toAdd y).2 with ⟨w, hw⟩
    exact ⟨w, hw.le.trans hy, Multiplicative.toAdd.injective (Subtype.ext (by simpa [f] using hw))⟩
  refine hasNatOrderedSemigroupStructure_iff.mpr
    ⟨inferInstance, nonempty_orderIso_nat_of_infinite_finite_Iic hfinIic,
      ⟨fun x y z hyz ↦ add_lt_add_right
        (show (Multiplicative.toAdd y).1 < (Multiplicative.toAdd z).1 from hyz)
        (Multiplicative.toAdd x).1⟩,
      ⟨fun x y z hyz ↦ add_lt_add_left
        (show (Multiplicative.toAdd y).1 < (Multiplicative.toAdd z).1 from hyz)
        (Multiplicative.toAdd x).1⟩⟩

/-- Bergman's explicit sequence `n ↦ (n + 2) + (n + 2)⁻¹`. -/
noncomputable def bergmanSeq (n : ℕ) : ℝ := (n + 2 : ℝ) + ((n + 2 : ℝ))⁻¹

/-- Definitional equality for `bergmanSeq`. -/
lemma bergmanSeq_def (n : ℕ) : bergmanSeq n = (n + 2 : ℝ) + ((n + 2 : ℝ))⁻¹ := by
  unfold bergmanSeq; rfl

/-- Bergman's sequence generates an additive subsemigroup of `ℝ` admitting a strict ordering of
order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_bergmanSeq :
    HasNatOrderedSemigroupStructure
      (Multiplicative (AddSubsemigroup.closure (Set.range bergmanSeq))) := by
  refine hasNatOrderedSemigroupStructure_addSubsemigroup_of_unbounded_strictMono ?_
    (by simp only [bergmanSeq_def]; positivity) ?_
  · intro m n hmn; simp only [bergmanSeq_def]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    have hinv_m : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm2
    have hinv_n : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  · intro M; obtain ⟨n, hn⟩ := exists_nat_gt M; refine ⟨n, ?_⟩
    simp only [bergmanSeq_def]
    have hinv : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith

/-- Any `ℤ`-linearly independent sequence `a : ℕ → ℝ` induces a semigroup isomorphism between
`FreeCommSemigroup ℕ` and `Multiplicative (AddSubsemigroup.closure (Set.range a))`. -/
noncomputable def freeCommSemigroup_mulEquiv_addSubsemigroup_of_linearIndependent
    {a : ℕ → ℝ} (hli : LinearIndependent ℤ a) :
    FreeCommSemigroup ℕ ≃* Multiplicative (AddSubsemigroup.closure (Set.range a)) := by
  let φ : FreeCommSemigroup ℕ →ₙ* Multiplicative (AddSubsemigroup.closure (Set.range a)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨evalRealAdd a x, evalRealAdd_mem_closure a x⟩
      map_mul' := fun x y ↦
        Multiplicative.toAdd.injective (Subtype.ext (by simp [evalRealAdd_mul])) }
  refine MulEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hEq : evalRealAdd a x = evalRealAdd a y :=
      congrArg Subtype.val (Multiplicative.ofAdd.injective hxy)
    have hcalc : ∀ z : FreeCommSemigroup ℕ,
        Finsupp.linearCombination ℤ a (z.toFinsupp.mapRange Nat.cast rfl) = evalRealAdd a z :=
      fun z ↦ by
        rw [Finsupp.linearCombination_apply, evalRealAdd,
          Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
        exact Finsupp.sum_congr fun _ _ ↦ by simp [zsmul_eq_mul]
    have hfxy : x.toFinsupp.mapRange Nat.cast rfl = y.toFinsupp.mapRange Nat.cast rfl :=
      sub_eq_zero.mp ((linearIndependent_iff.mp hli) _
        (by rw [map_sub, sub_eq_zero, hcalc x, hcalc y, hEq]))
    ext n; simpa using congrArg (fun g : ℕ →₀ ℤ ↦ g n) hfxy
  · rcases exists_evalRealAdd_of_mem_closure (Multiplicative.toAdd y).2 with ⟨x, hx⟩
    exact ⟨x, Multiplicative.toAdd.injective (Subtype.ext (by simpa [φ] using hx))⟩

private lemma one_lt_liouvilleNumber_two : (1 : ℝ) < liouvilleNumber 2 := by
  have hsum := LiouvilleNumber.partialSum_add_remainder (by norm_num : (1 : ℝ) < 2) 1
  have hrem := LiouvilleNumber.remainder_pos (by norm_num : (1 : ℝ) < 2) 1
  have hps : LiouvilleNumber.partialSum 2 1 = 1 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ]; norm_num
  linarith

private lemma linearIndependent_pow_succ_of_transcendental {x : ℝ} (hx : Transcendental ℤ x) :
    LinearIndependent ℤ (fun n : ℕ ↦ x ^ (n + 1)) := by
  rw [linearIndependent_iff]; intro f hf
  let p : Polynomial ℤ := f.sum fun n c ↦ Polynomial.C c * Polynomial.X ^ (n + 1)
  have hp0 : p = 0 := by_contra fun hpne ↦ hx ⟨p, hpne, by
    rw [show p = ∑ n ∈ f.support, Polynomial.C (f n) * Polynomial.X ^ (n + 1) from rfl, map_sum]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using hf⟩
  ext n
  have hcoeff : p.coeff (n + 1) = f n := by
    have h := map_sum (Polynomial.lcoeff ℤ (n + 1))
      (fun m ↦ Polynomial.C (f m) * Polynomial.X ^ (m + 1)) f.support
    change p.coeff (n + 1) = _ at h
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      Nat.add_right_cancel_iff] at h
    rw [h, Finset.sum_ite_eq]; simp only [Finsupp.mem_support_iff, ite_not, ite_eq_right_iff]
    exact Eq.symm
  simp [← hcoeff, hp0]

/-- `FreeCommSemigroup ℕ` admits a strict semigroup ordering of order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_freeCommSemigroup_nat :
    HasNatOrderedSemigroupStructure (FreeCommSemigroup ℕ) := by
  let α : ℝ := liouvilleNumber 2; have hα : 1 < α := one_lt_liouvilleNumber_two
  have hunb : ∀ M : ℝ, ∃ n : ℕ, M < α ^ (n + 1) := fun M ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (α - 1))
    have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (α - 1) ≤ α ^ (n + 1) := by
      simpa [add_sub_cancel] using one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ α) (n + 1)
    have hM : M < (n : ℝ) * (α - 1) := (div_lt_iff₀ (sub_pos.mpr hα)).mp hn
    exact ⟨n, hM.trans ((by push_cast; nlinarith :
      (n : ℝ) * (α - 1) < 1 + ((n + 1 : ℕ) : ℝ) * (α - 1)).trans_le hbern)⟩
  exact hasNatOrderedSemigroupStructure_of_mulEquiv
    (freeCommSemigroup_mulEquiv_addSubsemigroup_of_linearIndependent
      (linearIndependent_pow_succ_of_transcendental (transcendental_liouvilleNumber (le_refl 2))))
    (hasNatOrderedSemigroupStructure_addSubsemigroup_of_unbounded_strictMono
      ((pow_right_strictMono₀ hα).comp fun _ _ h ↦ Nat.succ_lt_succ h)
      (by simp; linarith) hunb)

/-- Every free commutative semigroup on a nonempty countable generating set admits a strict
ordering of order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_freeCommSemigroup {α : Type*} [Countable α] [Nonempty α] :
    HasNatOrderedSemigroupStructure (FreeCommSemigroup α) := by
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat α; obtain ⟨a₀⟩ := ‹Nonempty α›
  have : Infinite (FreeCommSemigroup α) := Infinite.of_injective
    (fun n : ℕ ↦ semigroupPow (FreeCommSemigroup.of a₀) n.succPNat) fun _ _ h ↦ by
      have h' := congrArg (fun x : FreeCommSemigroup α ↦ x.toFinsupp a₀) h
      simp only [freeCommSemigroup_toFinsupp_semigroupPow, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, FreeCommSemigroup.toFinsupp_of, Finsupp.single_eq_same, mul_one,
        Nat.succPNat_coe] at h'; omega
  let f : FreeCommSemigroup α →ₙ* FreeCommSemigroup ℕ :=
    FreeCommSemigroup.lift (fun a ↦ FreeCommSemigroup.of (ι a))
  have hf_toF : ∀ x : FreeCommSemigroup α, (f x).toFinsupp = x.toFinsupp.mapDomain ι := fun x ↦ by
    induction x with
    | of_case a => simp [f, FreeCommSemigroup.lift_of, Finsupp.mapDomain_single]
    | mul_case _ _ hy hz =>
      rw [map_mul, FreeCommSemigroup.toFinsupp_mul, hy, hz, FreeCommSemigroup.toFinsupp_mul,
        Finsupp.mapDomain_add]
  exact hasNatOrderedSemigroupStructure_of_injective f
    (fun x y hxy ↦ FreeCommSemigroup.ext (Finsupp.mapDomain_injective hι
      (by rw [← hf_toF x, ← hf_toF y, hxy])))
    hasNatOrderedSemigroupStructure_freeCommSemigroup_nat

private def wordWeight (w : FreeSemigroup ℕ) : ℕ := ((wordLetters w).map (· + 1)).sum

private lemma wordWeight_mul (u v : FreeSemigroup ℕ) :
    wordWeight (u * v) = wordWeight u + wordWeight v := by simp [wordWeight]

private lemma length_le_wordWeight (w : FreeSemigroup ℕ) :
    (wordLetters w).length ≤ wordWeight w := by
  suffices ∀ l : List ℕ, l.length ≤ (l.map (· + 1)).sum from this (wordLetters w)
  intro l; induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma lt_wordWeight_of_mem {w : FreeSemigroup ℕ} {a : ℕ} (ha : a ∈ wordLetters w) :
    a < wordWeight w := by
  suffices ∀ l : List ℕ, a ∈ l → a + 1 ≤ (l.map (· + 1)).sum by
    have := this (wordLetters w) ha; unfold wordWeight; omega
  intro l hl; induction l with
  | nil => simp at hl
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hl with rfl | hbs
    · omega
    · have := ih hbs; omega

private lemma finite_wordWeight_le (W : ℕ) :
    {w : FreeSemigroup ℕ | wordWeight w ≤ W}.Finite := by
  let ψ : {w : FreeSemigroup ℕ | wordWeight w ≤ W} → (Fin W → Option (Fin W)) := fun w i ↦
    if h : i.1 < (wordLetters w.1).length then
      some ⟨(wordLetters w.1)[i.1], (lt_wordWeight_of_mem (List.getElem_mem h)).trans_le w.2⟩
    else none
  have hnotlt : ∀ {u v : {w : FreeSemigroup ℕ | wordWeight w ≤ W}},
      ψ u = ψ v → ¬ (wordLetters u.1).length < (wordLetters v.1).length := fun {u v} huv hlt ↦ by
    have h := congrFun huv
      ⟨(wordLetters u.1).length, hlt.trans_le ((length_le_wordWeight v.1).trans v.2)⟩
    simp only [ψ, lt_irrefl, ↓reduceDIte, hlt] at h; cases h
  refine Set.finite_coe_iff.mp (Finite.of_injective ψ fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_)
  apply Subtype.ext; apply wordLetters_injective
  refine List.ext_getElem (le_antisymm (not_lt.mp (hnotlt huv.symm)) (not_lt.mp (hnotlt huv)))
    fun i hi₁ hi₂ ↦ ?_
  have h := congrFun huv ⟨i, hi₁.trans_le ((length_le_wordWeight u).trans hu)⟩
  simp only [ψ, hi₁, hi₂, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at h; exact h

private lemma list_lex_append_left (l l₁ l₂ : List ℕ) (h : List.Lex (· < ·) l₁ l₂) :
    List.Lex (· < ·) (l ++ l₁) (l ++ l₂) := by
  induction l with
  | nil => simpa using h
  | cons _ _ ih => exact List.Lex.cons ih

private lemma list_lex_append_right {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : List.Lex (· < ·) l₁ l₂) (l : List ℕ) : List.Lex (· < ·) (l₁ ++ l) (l₂ ++ l) := by
  induction h with
  | nil => simp at hlen
  | rel hab => exact List.Lex.rel hab
  | cons _ ih =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact List.Lex.cons (ih hlen)

/-- `FreeSemigroup ℕ` admits a strict semigroup ordering of order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_freeSemigroup_nat :
    HasNatOrderedSemigroupStructure (FreeSemigroup ℕ) := by
  let key : FreeSemigroup ℕ → ℕ ×ₗ ℕ ×ₗ List ℕ :=
    fun w ↦ toLex (wordWeight w, toLex ((wordLetters w).length, wordLetters w))
  have hkey : Function.Injective key := fun _ _ h ↦
    wordLetters_injective (congrArg (fun p : ℕ ×ₗ ℕ ×ₗ List ℕ ↦ (ofLex (ofLex p).2).2) h)
  let lo : LinearOrder (FreeSemigroup ℕ) := LinearOrder.lift' key hkey
  have : Infinite (FreeSemigroup ℕ) :=
    Infinite.of_injective FreeSemigroup.of fun _ _ h ↦ by simpa using congrArg wordLetters h
  have hfinIic : ∀ w : FreeSemigroup ℕ, (Set.Iic w).Finite := fun w ↦
    (finite_wordWeight_le (wordWeight w)).subset fun u hu ↦
      (Prod.Lex.le_iff.mp hu).elim le_of_lt (fun h ↦ h.1.le)
  have hstep : ∀ {u v u' v' : FreeSemigroup ℕ}, key u < key v →
      (wordWeight u < wordWeight v → wordWeight u' < wordWeight v') →
      (wordWeight u = wordWeight v → wordWeight u' = wordWeight v') →
      ((wordLetters u).length < (wordLetters v).length →
        (wordLetters u').length < (wordLetters v').length) →
      ((wordLetters u).length = (wordLetters v).length →
        (wordLetters u').length = (wordLetters v').length) →
      ((wordLetters u).length = (wordLetters v).length →
        List.Lex (· < ·) (wordLetters u) (wordLetters v) →
        List.Lex (· < ·) (wordLetters u') (wordLetters v')) →
      key u' < key v' := fun huv hwl hwe hll hle hlex ↦ by
    rw [Prod.Lex.lt_iff] at huv ⊢
    rcases huv with hw | ⟨hw, hrest⟩
    · exact Or.inl (hwl hw)
    · refine Or.inr ⟨hwe hw, ?_⟩; rw [Prod.Lex.lt_iff] at hrest ⊢
      rcases hrest with hl | ⟨hl, hlx⟩
      · exact Or.inl (hll hl)
      · exact Or.inr ⟨hle hl, (List.lt_iff_lex_lt _ _).mpr
          (hlex hl ((List.lt_iff_lex_lt _ _).mp hlx))⟩
  refine hasNatOrderedSemigroupStructure_iff.mpr
    ⟨lo, nonempty_orderIso_nat_of_infinite_finite_Iic hfinIic,
      ⟨fun _ _ _ huv ↦ hstep huv (fun h ↦ by simp only [wordWeight_mul]; omega)
        (fun h ↦ by simp only [wordWeight_mul]; omega)
        (fun h ↦ by simp only [wordLetters_mul, List.length_append]; omega)
        (fun h ↦ by simp only [wordLetters_mul, List.length_append]; omega)
        (fun _ h ↦ by simp only [wordLetters_mul]; exact list_lex_append_left _ _ _ h)⟩,
      ⟨fun _ _ _ huv ↦ hstep huv (fun h ↦ by simp only [wordWeight_mul]; omega)
        (fun h ↦ by simp only [wordWeight_mul]; omega)
        (fun h ↦ by simp only [wordLetters_mul, List.length_append]; omega)
        (fun h ↦ by simp only [wordLetters_mul, List.length_append]; omega)
        (fun hl h ↦ by simp only [wordLetters_mul]; exact list_lex_append_right hl h _)⟩⟩

/-- Every free semigroup on a nonempty countable generating set admits a strict ordering of
order-type `ℕ`. -/
theorem hasNatOrderedSemigroupStructure_freeSemigroup {α : Type*} [Countable α] [Nonempty α] :
    HasNatOrderedSemigroupStructure (FreeSemigroup α) := by
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat α; obtain ⟨a₀⟩ := ‹Nonempty α›
  have : Infinite (FreeSemigroup α) := Infinite.of_injective
    (fun n : ℕ ↦ semigroupPow (FreeSemigroup.of a₀) n.succPNat) fun _ _ h ↦ by
      have h' := congrArg (fun w : FreeSemigroup α ↦ (wordLetters w).length) h
      simp only [wordLetters_semigroupPow_length, wordLetters_of, List.length_singleton,
        mul_one, Nat.succPNat_coe] at h'; omega
  exact hasNatOrderedSemigroupStructure_of_injective (FreeSemigroup.map ι)
    (freeSemigroup_map_injective hι) hasNatOrderedSemigroupStructure_freeSemigroup_nat

end OrderedExamples

/-! ### Section 3: Finitely-Many-to-One Transfer and Free Semigroups -/

section FiniteFibersAndFree

/-- If `j : T →ₙ* U` has finite fibers and `U` has finite weak divisors on `j '' B`, then `T` has
finite weak divisors on `B`. -/
theorem hasFiniteWeakDivisorsOn_of_finite_fibers {T U : Type*} [Semigroup T] [Semigroup U]
    (j : T →ₙ* U) (hj : ∀ u : U, (j ⁻¹' {u}).Finite) {B : Set T}
    (hU : HasFiniteWeakDivisorsOn U (j '' B)) : HasFiniteWeakDivisorsOn T B := by
  rw [hasFiniteWeakDivisorsOn_iff]
  intro A hA hAB
  have hfinU : (weakDivisors (j '' A)).Finite :=
    hasFiniteWeakDivisorsOn_iff.mp hU (j '' A) (hA.image j) (Set.image_mono hAB)
  exact (hfinU.biUnion fun u _ ↦ hj u).subset fun _ hs ↦
    Set.mem_biUnion (mem_weakDivisors_iff.mpr ((mem_weakDivisors_iff.mp hs).map j)) rfl

/-- If `j : T →ₙ* U` has finite fibers and every finite subset of `U` has finitely many weak
divisors, then the same holds for `T`. -/
theorem hasFiniteWeakDivisorsOn_univ_of_finite_fibers {T U : Type*} [Semigroup T] [Semigroup U]
    (j : T →ₙ* U) (hj : ∀ u : U, (j ⁻¹' {u}).Finite)
    (hU : HasFiniteWeakDivisorsOn U Set.univ) : HasFiniteWeakDivisorsOn T Set.univ :=
  hasFiniteWeakDivisorsOn_of_finite_fibers j hj (hU.of_univ _)

/-- Every free semigroup is left and right cancellative. -/
theorem isCancelMul_freeSemigroup (α : Type*) : IsCancelMul (FreeSemigroup α) := by
  have : IsLeftCancelMul (FreeSemigroup α) := ⟨fun _ _ _ h ↦
    wordLetters_injective (by simpa using congrArg wordLetters h)⟩
  have : IsRightCancelMul (FreeSemigroup α) := ⟨fun _ _ _ h ↦
    wordLetters_injective (by simpa using congrArg wordLetters h)⟩
  exact ⟨⟩

private lemma wordLetters_semigroupPow_take {α : Type*} (x : FreeSemigroup α) (d : ℕ+) :
    (wordLetters (semigroupPow x d)).take (wordLetters x).length = wordLetters x := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, wordLetters_mul, List.take_append_of_le_length]
    · exact ih
    · rw [wordLetters_semigroupPow_length]; exact Nat.le_mul_of_pos_left _ k.pos

/-- Every free semigroup is power cancellative. -/
theorem isPowerCancellative_freeSemigroup (α : Type*) :
    IsPowerCancellative (FreeSemigroup α) := by
  rw [isPowerCancellative_iff]
  intro x y d hxy
  have hlen : (wordLetters x).length = (wordLetters y).length :=
    Nat.eq_of_mul_eq_mul_left d.pos
      (by rw [← wordLetters_semigroupPow_length x d, ← wordLetters_semigroupPow_length y d, hxy])
  apply wordLetters_injective
  rw [← wordLetters_semigroupPow_take x d, ← wordLetters_semigroupPow_take y d, hxy, hlen]

/-- Every free commutative semigroup is left and right cancellative. -/
theorem isCancelMul_freeCommSemigroup (α : Type*) : IsCancelMul (FreeCommSemigroup α) := by
  have : IsLeftCancelMul (FreeCommSemigroup α) := ⟨fun _ _ _ h ↦
    FreeCommSemigroup.ext (by simpa using congrArg FreeCommSemigroup.toFinsupp h)⟩
  have : IsRightCancelMul (FreeCommSemigroup α) := ⟨fun _ _ _ h ↦
    FreeCommSemigroup.ext (by simpa using congrArg FreeCommSemigroup.toFinsupp h)⟩
  exact ⟨⟩

/-- Every free commutative semigroup is power cancellative. -/
theorem isPowerCancellative_freeCommSemigroup (α : Type*) :
    IsPowerCancellative (FreeCommSemigroup α) := by
  rw [isPowerCancellative_iff]
  intro x y d hxy
  have h := congrArg FreeCommSemigroup.toFinsupp hxy
  rw [freeCommSemigroup_toFinsupp_semigroupPow, freeCommSemigroup_toFinsupp_semigroupPow] at h
  ext a
  exact Nat.eq_of_mul_eq_mul_left d.pos
    (by simpa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun f : α →₀ ℕ ↦ f a) h)

private def natWordWeightHom : FreeSemigroup ℕ →ₙ* Multiplicative ℕ+ :=
  FreeSemigroup.lift fun n ↦ Multiplicative.ofAdd n.succPNat

private lemma natWordWeightHom_apply_val (w : FreeSemigroup ℕ) :
    ((Multiplicative.toAdd (natWordWeightHom w) : ℕ+) : ℕ) = wordWeight w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [natWordWeightHom, wordWeight]
  | ih2 a v _ ih =>
    rw [map_mul, toAdd_mul, PNat.add_coe, ih, wordWeight_mul]
    simp [natWordWeightHom, wordWeight]

private lemma natWordWeightHom_finite_fibers (u : Multiplicative ℕ+) :
    (natWordWeightHom ⁻¹' {u}).Finite :=
  (finite_wordWeight_le ((Multiplicative.toAdd u : ℕ+) : ℕ)).subset fun w hw ↦ by
    have hEq : natWordWeightHom w = u := Set.mem_singleton_iff.mp hw
    change wordWeight w ≤ ((Multiplicative.toAdd u : ℕ+) : ℕ)
    rw [← natWordWeightHom_apply_val w, hEq]

/-- Every free semigroup on a countable generating set has finite weak divisors on all finite
subsets, proved via the finitely-many-to-one weight homomorphism to `Multiplicative ℕ+`. -/
theorem hasFiniteWeakDivisorsOn_freeSemigroup_countable {α : Type*} [Countable α] :
    HasFiniteWeakDivisorsOn (FreeSemigroup α) Set.univ := by
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat α
  let j : FreeSemigroup α →ₙ* Multiplicative ℕ+ := natWordWeightHom.comp (FreeSemigroup.map ι)
  have hj : ∀ u : Multiplicative ℕ+, (j ⁻¹' {u}).Finite := fun u ↦ by
    change (FreeSemigroup.map ι ⁻¹' (natWordWeightHom ⁻¹' {u})).Finite
    exact (natWordWeightHom_finite_fibers u).preimage (freeSemigroup_map_injective hι).injOn
  exact hasFiniteWeakDivisorsOn_univ_of_finite_fibers j hj
    hasFiniteWeakDivisorsOn_multiplicative_pnat

end FiniteFibersAndFree

/-! ### Section 4: Countable Subsemigroup Reduction -/

section CountableReduction

private def subsemigroupValHom {T : Type*} [Semigroup T] (U : Subsemigroup T) : U →ₙ* T :=
  ⟨Subtype.val, fun _ _ ↦ rfl⟩

private lemma exists_mem_semigroupPowSet_subsemigroup {T : Type*} [Semigroup T]
    {U : Subsemigroup T} {A : Set T} (hAU : A ⊆ (U : Set T)) {d : ℕ+} {t : T}
    (ht : t ∈ semigroupPowSet A d) :
    ∃ t' : U, t' ∈ semigroupPowSet (Subtype.val ⁻¹' A) d ∧ t'.val = t := by
  induction d using PNat.recOn generalizing t with
  | one =>
    rw [semigroupPowSet_one] at ht
    exact ⟨⟨t, hAU ht⟩, by simpa [semigroupPowSet_one] using ht, rfl⟩
  | succ k ih =>
    rw [mem_semigroupPowSet_succ_iff] at ht
    rcases ht with ⟨x, hx, a, ha, rfl⟩; rcases ih hx with ⟨x', hx', rfl⟩
    exact ⟨x' * ⟨a, hAU ha⟩,
      (mem_semigroupPowSet_succ_iff _ _ _).mpr ⟨x', hx', ⟨a, hAU ha⟩, ha, rfl⟩, rfl⟩

private lemma countable_closure_of_countable {T : Type*} [Semigroup T] {G : Set T}
    (hG : G.Countable) : Countable (Subsemigroup.closure G) := by
  have : Countable G := hG.to_subtype
  have : Countable (FreeSemigroup G) := Function.Injective.countable wordLetters_injective
  let f : FreeSemigroup G → Subsemigroup.closure G := fun w ↦
    ⟨FreeSemigroup.lift Subtype.val w, by
      induction w using FreeSemigroup.recOnMul with
      | ih1 a => simpa using Subsemigroup.subset_closure a.2
      | ih2 a _ _ ih =>
        rw [map_mul, FreeSemigroup.lift_of]
        exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure a.2) ih⟩
  have hf : Function.Surjective f := fun ⟨y, hy⟩ ↦
    Subsemigroup.closure_induction
      (p := fun z hz ↦ ∃ w : FreeSemigroup G, f w = ⟨z, hz⟩)
      (fun x hx ↦ ⟨FreeSemigroup.of ⟨x, hx⟩, Subtype.ext (by simp [f])⟩)
      (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ * w₂, Subtype.ext (by
        have h1 := congrArg Subtype.val hw₁; have h2 := congrArg Subtype.val hw₂
        simp only [f, map_mul] at h1 h2 ⊢; rw [h1, h2])⟩) hy
  exact hf.countable

/-- A semigroup satisfies the universal finite-weak-divisors property if and only if every one of
its countable subsemigroups does. -/
theorem hasFiniteWeakDivisorsOn_univ_iff_countable_subsemigroups (T : Type*) [Semigroup T] :
    HasFiniteWeakDivisorsOn T Set.univ ↔
      ∀ U : Subsemigroup T, Countable U → HasFiniteWeakDivisorsOn U Set.univ := by
  constructor
  · intro hT U _
    exact hasFiniteWeakDivisorsOn_univ_of_finite_fibers (subsemigroupValHom U)
      (fun t ↦ (Set.finite_singleton t).preimage Subtype.val_injective.injOn) hT
  · intro hsub; rw [hasFiniteWeakDivisorsOn_iff]; intro A hA _; by_contra hinf
    have : Infinite (weakDivisors A) := Set.infinite_coe_iff.mpr hinf
    let f : ℕ ↪ weakDivisors A := Infinite.natEmbedding (weakDivisors A)
    have hdiv : ∀ n : ℕ, ∃ (d : ℕ+) (t : T) (a b : WithOne T), t ∈ semigroupPowSet A d ∧
        (t : WithOne T) = a * ((semigroupPow (f n).1 d : T) : WithOne T) * b := fun n ↦ by
      rcases isWeakDivisor_iff.mp (mem_weakDivisors_iff.mp (f n).2) with ⟨d, t, ht, hd⟩
      rcases isSemigroupDivisor_iff.mp hd with ⟨a, b, hab⟩; exact ⟨d, t, a, b, ht, hab⟩
    choose d t a b ht hab using hdiv
    let G : Set T := A ∪ Set.range (fun n ↦ (f n).1) ∪
      ((WithOne.coe : T → WithOne T) ⁻¹' Set.range a) ∪
      ((WithOne.coe : T → WithOne T) ⁻¹' Set.range b)
    have hG : G.Countable := (((hA.countable.union (Set.countable_range _)).union
      ((Set.countable_range a).preimage WithOne.coe_injective)).union
      ((Set.countable_range b).preimage WithOne.coe_injective))
    let U : Subsemigroup T := Subsemigroup.closure G
    have hAU : A ⊆ (U : Set T) := fun _ hx ↦
      Subsemigroup.subset_closure (Or.inl (Or.inl (Or.inl hx)))
    let A' : Set U := Subtype.val ⁻¹' A
    have hfinU : (weakDivisors A').Finite :=
      hasFiniteWeakDivisorsOn_iff.mp (hsub U (countable_closure_of_countable hG))
        A' (hA.preimage Subtype.val_injective.injOn) (Set.subset_univ A')
    let u : ℕ → U := fun n ↦
      ⟨(f n).1, Subsemigroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨n, rfl⟩)))⟩
    have hu_inj : Function.Injective u := fun _ _ h ↦
      f.injective (Subtype.ext (congrArg (Subtype.val : U → T) h))
    have hliftW : ∀ {w : WithOne T}, (∀ x : T, w = (x : WithOne T) → x ∈ U) →
        ∃ w' : WithOne U, WithOne.map (subsemigroupValHom U) w' = w := by
      rintro (_ | x) hx
      · exact ⟨1, rfl⟩
      · exact ⟨((⟨x, hx x rfl⟩ : U) : WithOne U), rfl⟩
    have hmap_inj : Function.Injective (WithOne.map (subsemigroupValHom U)) := by
      rintro (_ | x) (_ | y) hxy
      · rfl
      · exact (WithOne.one_ne_coe hxy).elim
      · exact (WithOne.coe_ne_one hxy).elim
      · exact congrArg WithOne.coe (Subtype.ext (WithOne.coe_inj.mp hxy))
    have hmulMap : ∀ p q : WithOne U, WithOne.map (subsemigroupValHom U) (p * q) =
        WithOne.map (subsemigroupValHom U) p * WithOne.map (subsemigroupValHom U) q := by
      intro p q; cases p <;> cases q <;> simp [← WithOne.coe_mul, subsemigroupValHom]
    have hu_mem : ∀ n : ℕ, u n ∈ weakDivisors A' := fun n ↦ by
      rcases exists_mem_semigroupPowSet_subsemigroup hAU (ht n) with ⟨t', ht', ht'val⟩
      rcases hliftW (w := a n) (fun _ hx ↦
        Subsemigroup.subset_closure (Or.inl (Or.inr ⟨n, hx⟩))) with ⟨a', ha'⟩
      rcases hliftW (w := b n) (fun _ hy ↦
        Subsemigroup.subset_closure (Or.inr ⟨n, hy⟩)) with ⟨b', hb'⟩
      refine mem_weakDivisors_iff.mpr (isWeakDivisor_iff.mpr ⟨d n, t', ht',
        isSemigroupDivisor_iff.mpr ⟨a', b', hmap_inj ?_⟩⟩)
      rw [WithOne.map_coe, hmulMap, hmulMap, ha', hb', WithOne.map_coe]
      change (t'.val : WithOne T) =
        a n * ((subsemigroupValHom U (semigroupPow (u n) (d n))) : WithOne T) * b n
      rw [ht'val, map_semigroupPow]; exact hab n
    exact Set.infinite_range_of_injective hu_inj (hfinU.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hu_mem n)

/-- Every free semigroup (on an arbitrary, possibly uncountable generating set) has finite weak
divisors on all finite subsets. -/
theorem hasFiniteWeakDivisorsOn_freeSemigroup (α : Type*) :
    HasFiniteWeakDivisorsOn (FreeSemigroup α) Set.univ := by
  rw [hasFiniteWeakDivisorsOn_univ_iff_countable_subsemigroups]; intro U _
  let S : Set α := ⋃ u : U, {a : α | a ∈ wordLetters u.1}
  have : Countable S := (Set.countable_iUnion fun _ ↦ (List.finite_toSet _).countable).to_subtype
  let incl : FreeSemigroup S →ₙ* FreeSemigroup α := FreeSemigroup.map Subtype.val
  have hincl : Function.Injective incl := freeSemigroup_map_injective Subtype.val_injective
  choose g hg using fun u : U ↦
    exists_freeSemigroup_map_val (S := S) u.1 fun _ ha ↦ Set.mem_iUnion.mpr ⟨u, ha⟩
  let φ : U →ₙ* FreeSemigroup S :=
    { toFun := g, map_mul' := fun _ _ ↦ hincl (by rw [map_mul, hg, hg, hg]; rfl) }
  have hφ : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (by rw [← hg x, ← hg y]; exact congrArg incl hxy)
  exact hasFiniteWeakDivisorsOn_univ_of_finite_fibers φ
    (fun w ↦ (Set.finite_singleton w).preimage hφ.injOn)
    hasFiniteWeakDivisorsOn_freeSemigroup_countable

end CountableReduction

/-! ### Section 5: Semigroup Varieties and Power-Collapse Avoidance -/

section SemigroupVarieties

open CategoryTheory

universe w u

/-- The algebraic first-order language with a single binary operation (semigroup multiplication). -/
@[expose] def semigroupLang : Language.{0, 0} where
  Functions
    | 2 => PUnit
    | _ => PEmpty
  Relations _ := PEmpty

/-- `semigroupLang` is an algebraic (relation-free) first-order language. -/
instance instIsAlgebraicSemigroupLang : semigroupLang.IsAlgebraic := fun _ ↦ ⟨PEmpty.elim⟩

/-- The binary multiplication function symbol of `semigroupLang`. -/
@[expose] def semigroupMulSym : semigroupLang.Functions 2 := PUnit.unit

/-- Binary product of two terms in `semigroupLang`. -/
def semigroupMulTerm {α : Type*} (t₁ t₂ : semigroupLang.Term α) : semigroupLang.Term α :=
  Term.func semigroupMulSym ![t₁, t₂]

/-- Definitional equality for `semigroupMulTerm`. -/
lemma semigroupMulTerm_def {α : Type*} (t₁ t₂ : semigroupLang.Term α) :
    semigroupMulTerm t₁ t₂ = Term.func semigroupMulSym ![t₁, t₂] := by unfold semigroupMulTerm; rfl

private lemma realize_semigroupMulTerm {A : Type*} [semigroupLang.Structure A] {α : Type*}
    (v : α → A) (t₁ t₂ : semigroupLang.Term α) :
    (semigroupMulTerm t₁ t₂).realize v =
      Structure.funMap semigroupMulSym ![t₁.realize v, t₂.realize v] := by
  rw [semigroupMulTerm_def, Term.realize_func]; congr 1; ext i; fin_cases i <;> rfl

/-- Left-hand side `(x₀ * x₁) * x₂` of the associativity law. -/
def semigroupAssocLHS : semigroupLang.Term (Fin 3) :=
  semigroupMulTerm (semigroupMulTerm (.var 0) (.var 1)) (.var 2)

/-- Right-hand side `x₀ * (x₁ * x₂)` of the associativity law. -/
def semigroupAssocRHS : semigroupLang.Term (Fin 3) :=
  semigroupMulTerm (.var 0) (semigroupMulTerm (.var 1) (.var 2))

/-- The associativity equation `(x₀ * x₁) * x₂ = x₀ * (x₁ * x₂)` in `semigroupLang`. -/
def semigroupAssocEq : semigroupLang.FinEquation := ⟨3, semigroupAssocLHS, semigroupAssocRHS⟩

/-- Definitional equality for `semigroupAssocEq`. -/
lemma semigroupAssocEq_def : semigroupAssocEq = ⟨3, semigroupAssocLHS, semigroupAssocRHS⟩ := by
  unfold semigroupAssocEq; rfl

/-- The class of all semigroups as bundled `semigroupLang`-structures. -/
def semigroupClass : Set (Bundled.{w} semigroupLang.Structure) :=
  modelsFinEquations.{0, 0, w} {semigroupAssocEq}

/-- Definitional equality for `semigroupClass`. -/
lemma semigroupClass_def :
    semigroupClass.{w} = modelsFinEquations.{0, 0, w} {semigroupAssocEq} := by
  unfold semigroupClass; rfl

/-- A class `V` of `semigroupLang`-structures is a *semigroup variety* if it is an equational
variety contained in `semigroupClass`. -/
def IsSemigroupVariety (V : Set (Bundled.{w} semigroupLang.Structure)) : Prop :=
  IsEquationalVariety V ∧ V ⊆ semigroupClass.{w}

/-- Definitional equality for `IsSemigroupVariety`. -/
lemma isSemigroupVariety_def (V : Set (Bundled.{w} semigroupLang.Structure)) :
    IsSemigroupVariety V = (IsEquationalVariety V ∧ V ⊆ semigroupClass.{w}) := by
  unfold IsSemigroupVariety; rfl

/-- Characterization of `IsSemigroupVariety`. -/
lemma isSemigroupVariety_iff {V : Set (Bundled.{w} semigroupLang.Structure)} :
    IsSemigroupVariety V ↔ IsEquationalVariety V ∧ V ⊆ semigroupClass.{w} := by
  unfold IsSemigroupVariety; rfl

/-- Every semigroup variety is contained in `semigroupClass`. -/
lemma IsSemigroupVariety.subset_semigroupClass {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : IsSemigroupVariety V) : V ⊆ semigroupClass.{w} := (isSemigroupVariety_iff.mp hV).2

/-- The `semigroupLang`-structure associated to a `Semigroup`. -/
@[instance_reducible]
def semigroupStructureOfSemigroup (S : Type w) [Semigroup S] : semigroupLang.Structure S where
  funMap {n} f x := match n, f with
    | 2, PUnit.unit => x 0 * x 1
    | 0, f => PEmpty.elim f
    | 1, f => PEmpty.elim f
    | _ + 3, f => PEmpty.elim f
  RelMap {_} r _ := PEmpty.elim r

/-- The bundled `semigroupLang`-structure associated to a `Semigroup`. -/
def bundledOfSemigroup (S : Type w) [Semigroup S] : Bundled.{w} semigroupLang.Structure :=
  ⟨S, semigroupStructureOfSemigroup S⟩

private lemma funMap_semigroupStructureOfSemigroup {S : Type w} [Semigroup S] (x y : S) :
    @Structure.funMap semigroupLang S (semigroupStructureOfSemigroup S) 2
      semigroupMulSym ![x, y] = x * y := rfl

/-- Every `Semigroup` belongs to `semigroupClass` as a bundled `semigroupLang`-structure. -/
theorem bundledOfSemigroup_mem_semigroupClass (S : Type w) [Semigroup S] :
    bundledOfSemigroup S ∈ semigroupClass.{w} := by
  rw [semigroupClass_def, mem_modelsFinEquations_iff]; intro e he
  rw [Set.mem_singleton_iff.mp he, semigroupAssocEq_def, satisfiesEquation_iff]
  unfold bundledOfSemigroup semigroupAssocLHS semigroupAssocRHS; intro v
  let _ : semigroupLang.Structure S := semigroupStructureOfSemigroup S
  simp only [realize_semigroupMulTerm, Term.realize_var, funMap_semigroupStructureOfSemigroup]
  exact mul_assoc (v 0) (v 1) (v 2)

/-- Extract a `Semigroup` instance from a `semigroupLang`-structure satisfying associativity. -/
@[instance_reducible]
def semigroupOfSatisfiesAssoc {A : Type*} [semigroupLang.Structure A]
    (hassoc : SatisfiesEquation A semigroupAssocLHS semigroupAssocRHS) : Semigroup A where
  mul x y := Structure.funMap semigroupMulSym ![x, y]
  mul_assoc x y z := by
    have h := satisfiesEquation_iff.mp hassoc ![x, y, z]
    unfold semigroupAssocLHS semigroupAssocRHS at h
    simp only [realize_semigroupMulTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h; exact h

private lemma satisfiesAssoc_freeAlgebra {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (α : Type*) :
    SatisfiesEquation (FreeAlgebra V α) semigroupAssocLHS semigroupAssocRHS :=
  FreeAlgebra.satisfiesEquation_of_equationalCongruence α (equationalCongruence_rel.mpr
    fun _ hA ↦ (mem_modelsFinEquations_iff.mp (semigroupClass_def ▸ hV hA))
      semigroupAssocEq (Set.mem_singleton _))

/-- The `Semigroup` structure on `FreeAlgebra V α` whenever `V ⊆ semigroupClass`. -/
@[instance_reducible]
def freeVarietySemigroup {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (α : Type*) : Semigroup (FreeAlgebra V α) :=
  semigroupOfSatisfiesAssoc (satisfiesAssoc_freeAlgebra hV α)

private lemma freeVarietySemigroup_quotMk_mul {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (α : Type*) (t₁ t₂ : semigroupLang.Term α) :
    let _ := freeVarietySemigroup hV α
    FreeAlgebra.quotMk V α (semigroupMulTerm t₁ t₂) =
      FreeAlgebra.quotMk V α t₁ * FreeAlgebra.quotMk V α t₂ := by
  intro _; rw [semigroupMulTerm_def]
  change FreeAlgebra.quotMk V α (Term.func semigroupMulSym ![t₁, t₂]) =
    Structure.funMap semigroupMulSym ![FreeAlgebra.quotMk V α t₁, FreeAlgebra.quotMk V α t₂]
  rw [← FreeAlgebra.funMap_quotMk]; congr 1; ext i; fin_cases i <;> rfl

/-- The `d`-fold product of variable `0 : Fin 1` in `semigroupLang`. -/
def varPowTerm (d : ℕ+) : semigroupLang.Term (Fin 1) :=
  Nat.rec (.var 0) (fun _ acc ↦ semigroupMulTerm acc (.var 0)) (d.val - 1)

/-- Definitional equality for `varPowTerm`. -/
lemma varPowTerm_def (d : ℕ+) :
    varPowTerm d = Nat.rec (.var 0) (fun _ acc ↦ semigroupMulTerm acc (.var 0)) (d.val - 1) := by
  unfold varPowTerm; rfl

@[simp]
lemma varPowTerm_one : varPowTerm 1 = Term.var 0 := by unfold varPowTerm; rfl

lemma varPowTerm_succ (d : ℕ+) :
    varPowTerm (d + 1) = semigroupMulTerm (varPowTerm d) (.var 0) := by
  unfold varPowTerm; rcases d with ⟨n, hn⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); rfl

private def leafWord {α : Type*} : semigroupLang.Term α → FreeSemigroup α
  | .var a => FreeSemigroup.of a
  | @Term.func _ _ 2 PUnit.unit ts => leafWord (ts 0) * leafWord (ts 1)
  | @Term.func _ _ 0 f _ => PEmpty.elim f
  | @Term.func _ _ 1 f _ => PEmpty.elim f
  | @Term.func _ _ (_ + 3) f _ => PEmpty.elim f

private lemma realize_eq_freeSemigroup_lift {α A : Type*} [semigroupLang.Structure A]
    (hassoc : SatisfiesEquation A semigroupAssocLHS semigroupAssocRHS)
    (v : α → A) (t : semigroupLang.Term α) :
    let _ : Semigroup A := semigroupOfSatisfiesAssoc hassoc
    t.realize v = FreeSemigroup.lift v (leafWord t) := by
  intro _; induction t with
  | var _ => simp [leafWord]
  | @func n f ts ih =>
    match n with
    | 0 => exact PEmpty.elim f
    | 1 => exact PEmpty.elim f
    | 2 =>
      rw [Term.realize_func]; cases f
      have hts : (fun i : Fin 2 ↦ (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] := by
        ext i; fin_cases i <;> rfl
      rw [hts, ih 0, ih 1]
      change FreeSemigroup.lift v (leafWord (ts 0)) * FreeSemigroup.lift v (leafWord (ts 1)) = _
      rw [← map_mul]; rfl
    | _ + 3 => exact PEmpty.elim f

private lemma realize_varPowTerm_semigroup {S : Type w} [Semigroup S] (v : Fin 1 → S) (d : ℕ+) :
    @Term.realize semigroupLang S (semigroupStructureOfSemigroup S) _ v (varPowTerm d) =
      semigroupPow (v 0) d := by
  let _ : semigroupLang.Structure S := semigroupStructureOfSemigroup S
  induction d using PNat.recOn with
  | one => rw [varPowTerm_one, semigroupPow_one]; rfl
  | succ _ ih =>
    rw [varPowTerm_succ, semigroupPow_succ, realize_semigroupMulTerm,
      funMap_semigroupStructureOfSemigroup, ih]; rfl

private lemma map_semigroupPow_equiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    (s : S) (d : ℕ+) : e (semigroupPow s d) = semigroupPow (e s) d :=
  map_semigroupPow e.toMulHom s d

/-- Condition that a class `V` of semigroups satisfies no nontrivial power-collapse identity
`x^m = x^n` (`m ≠ n`). -/
def SatisfiesNoPowerCollapse (V : Set (Bundled.{w} semigroupLang.Structure)) : Prop :=
  ∀ (m n : ℕ+), m ≠ n → ¬ ∀ A ∈ V, SatisfiesEquation A (varPowTerm m) (varPowTerm n)

/-- Definitional equality for `SatisfiesNoPowerCollapse`. -/
lemma satisfiesNoPowerCollapse_def (V : Set (Bundled.{w} semigroupLang.Structure)) :
    SatisfiesNoPowerCollapse V =
      ∀ (m n : ℕ+), m ≠ n → ¬ ∀ A ∈ V, SatisfiesEquation A (varPowTerm m) (varPowTerm n) := by
  unfold SatisfiesNoPowerCollapse; rfl

/-- Characterization of `SatisfiesNoPowerCollapse`. -/
lemma satisfiesNoPowerCollapse_iff {V : Set (Bundled.{w} semigroupLang.Structure)} :
    SatisfiesNoPowerCollapse V ↔
      ∀ (m n : ℕ+), m ≠ n → ¬ ∀ A ∈ V, SatisfiesEquation A (varPowTerm m) (varPowTerm n) := by
  unfold SatisfiesNoPowerCollapse; rfl

private lemma freeAlgebra_punit_eq_semigroupPow {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (x : FreeAlgebra V PUnit.{u + 1}) :
    let _ : Semigroup (FreeAlgebra V PUnit.{u + 1}) := freeVarietySemigroup hV PUnit.{u + 1}
    ∃ d : ℕ+, x = semigroupPow (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit) d := by
  intro _; refine FreeAlgebra.induction_on x fun t ↦ ?_
  induction t with
  | var u => cases u; exact ⟨1, by simp [FreeAlgebra.quotMk_var]⟩
  | @func n f ts ih =>
    match n with
    | 0 => exact PEmpty.elim f
    | 1 => exact PEmpty.elim f
    | 2 =>
      cases f; rcases ih 0 with ⟨d₀, hd₀⟩; rcases ih 1 with ⟨d₁, hd₁⟩
      have hts : ts = ![ts 0, ts 1] := by ext i; fin_cases i <;> rfl
      refine ⟨d₀ + d₁, ?_⟩; rw [hts]
      change FreeAlgebra.quotMk V PUnit.{u + 1} (semigroupMulTerm (ts 0) (ts 1)) = _
      rw [freeVarietySemigroup_quotMk_mul hV PUnit.{u + 1}, hd₀, hd₁, semigroupPow_add]
    | _ + 3 => exact PEmpty.elim f

private lemma quotMk_relabel_varPowTerm {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (d : ℕ+) :
    let _ : Semigroup (FreeAlgebra V PUnit.{u + 1}) := freeVarietySemigroup hV PUnit.{u + 1}
    FreeAlgebra.quotMk V PUnit.{u + 1} ((varPowTerm d).relabel (fun _ ↦ PUnit.unit)) =
      semigroupPow (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit) d := by
  intro _; induction d using PNat.recOn with
  | one => simp [FreeAlgebra.quotMk_var]
  | succ k ih =>
    rw [varPowTerm_succ, semigroupPow_succ, semigroupMulTerm_def]
    have hrel : (Term.func semigroupMulSym ![varPowTerm k, Term.var 0]).relabel
        (fun _ ↦ PUnit.unit) =
        semigroupMulTerm ((varPowTerm k).relabel (fun _ ↦ PUnit.unit)) (.var PUnit.unit) := by
      rw [semigroupMulTerm_def]; simp only [Term.relabel]; congr 1; ext i; fin_cases i <;> rfl
    rw [hrel, freeVarietySemigroup_quotMk_mul hV PUnit.{u + 1}, ih, FreeAlgebra.quotMk_var]

private noncomputable def freeAlgebraPUnitMulEquivPNat
    {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (hnc : SatisfiesNoPowerCollapse V) :
    let _ : Semigroup (FreeAlgebra V PUnit.{u + 1}) := freeVarietySemigroup hV PUnit.{u + 1}
    FreeAlgebra V PUnit.{u + 1} ≃* Multiplicative ℕ+ := by
  let _ : Semigroup (FreeAlgebra V PUnit.{u + 1}) := freeVarietySemigroup hV PUnit.{u + 1}
  let φ : Multiplicative ℕ+ →ₙ* FreeAlgebra V PUnit.{u + 1} :=
    { toFun := fun d ↦ semigroupPow (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit)
        (Multiplicative.toAdd d)
      map_mul' := fun _ _ ↦ by simp only [toAdd_mul]; exact semigroupPow_add _ _ _ }
  refine (MulEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩).symm
  · set m : ℕ+ := Multiplicative.toAdd x; set n : ℕ+ := Multiplicative.toAdd y; by_contra hne
    have hq : FreeAlgebra.quotMk V PUnit.{u + 1} ((varPowTerm m).relabel (fun _ ↦ PUnit.unit)) =
        FreeAlgebra.quotMk V PUnit.{u + 1} ((varPowTerm n).relabel (fun _ ↦ PUnit.unit)) := by
      rw [quotMk_relabel_varPowTerm hV m, quotMk_relabel_varPowTerm hV n]; exact hxy
    rw [FreeAlgebra.quotMk_eq_iff, equationalCongruence_rel] at hq
    refine satisfiesNoPowerCollapse_iff.mp hnc m n (fun h ↦ hne (Multiplicative.toAdd.injective h))
      fun A hA ↦ (satisfiesEquation_iff.mpr fun v ↦ ?_)
    have hA' := satisfiesEquation_iff.mp (hq A hA) (fun _ ↦ v 0)
    simp only [Term.realize_relabel, Function.comp_def] at hA'
    rwa [show (fun _ : Fin 1 ↦ v 0) = v from funext fun i ↦ congrArg v (Fin.eq_zero i).symm] at hA'
  · rcases freeAlgebra_punit_eq_semigroupPow hV x with ⟨d, rfl⟩
    exact ⟨Multiplicative.ofAdd d, rfl⟩

private lemma freeAlgebraPUnitMulEquivPNat_iot {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : V ⊆ semigroupClass.{w}) (hnc : SatisfiesNoPowerCollapse V) :
    let _ : Semigroup (FreeAlgebra V PUnit.{u + 1}) := freeVarietySemigroup hV PUnit.{u + 1}
    freeAlgebraPUnitMulEquivPNat.{w, u} hV hnc (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit) =
      Multiplicative.ofAdd (1 : ℕ+) := by
  intro _
  have h := (freeAlgebraPUnitMulEquivPNat.{w, u} hV hnc).apply_symm_apply
    (Multiplicative.ofAdd (1 : ℕ+))
  have hsymm : (freeAlgebraPUnitMulEquivPNat.{w, u} hV hnc).symm (Multiplicative.ofAdd (1 : ℕ+)) =
      FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit := by
    change semigroupPow (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit) 1 = _; exact semigroupPow_one _
  rwa [hsymm] at h

/-- A semigroup variety satisfies no nontrivial power-collapse identity `x^m = x^n` (`m ≠ n`) if
and only if its `1`-generated free semigroup is isomorphic to `Multiplicative ℕ+`. -/
theorem satisfiesNoPowerCollapse_iff_freeAlgebra_punit_mulEquiv
    {V : Set (Bundled.{w} semigroupLang.Structure)} (hV : IsSemigroupVariety V) :
    let _ : Semigroup (FreeAlgebra V PUnit.{u + 1}) :=
      freeVarietySemigroup hV.subset_semigroupClass PUnit.{u + 1}
    SatisfiesNoPowerCollapse V ↔
      Nonempty (FreeAlgebra V PUnit.{u + 1} ≃* Multiplicative ℕ+) := by
  intro _
  refine ⟨fun hnc ↦ ⟨freeAlgebraPUnitMulEquivPNat.{w, u} hV.subset_semigroupClass hnc⟩, ?_⟩
  rintro ⟨e⟩; rw [satisfiesNoPowerCollapse_iff]; intro m n hmn hall
  have hcong : equationalCongruence V PUnit.{u + 1}
      ((varPowTerm m).relabel (fun _ ↦ PUnit.unit))
      ((varPowTerm n).relabel (fun _ ↦ PUnit.unit)) :=
    equationalCongruence_rel.mpr fun A hA ↦ satisfiesEquation_iff.mpr fun v ↦ by
      simpa only [Term.realize_relabel, Function.comp_def] using
        satisfiesEquation_iff.mp (hall A hA) (fun _ ↦ v PUnit.unit)
  have hq : semigroupPow (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit) m =
      semigroupPow (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit) n := by
    rw [← quotMk_relabel_varPowTerm hV.subset_semigroupClass m,
      ← quotMk_relabel_varPowTerm hV.subset_semigroupClass n]
    exact FreeAlgebra.quotMk_eq_iff.mpr hcong
  have he := congrArg e hq; rw [map_semigroupPow_equiv, map_semigroupPow_equiv] at he
  let g := Multiplicative.toAdd (e (FreeAlgebra.iot V PUnit.{u + 1} PUnit.unit))
  have hg : semigroupPow (Multiplicative.ofAdd g) m = semigroupPow (Multiplicative.ofAdd g) n := he
  rw [semigroupPow_multiplicative_pnat, semigroupPow_multiplicative_pnat] at hg
  exact hmn (mul_right_cancel (Multiplicative.ofAdd.injective hg))

/-- Every free semigroup (on an arbitrary, possibly uncountable generating set) in a semigroup
variety satisfying no nontrivial power-collapse identity `x^m = x^n` (`m ≠ n`) satisfies the
universal finite-weak-divisors property. -/
theorem hasFiniteWeakDivisorsOn_freeAlgebra_of_satisfiesNoPowerCollapse
    {V : Set (Bundled.{w} semigroupLang.Structure)}
    (hV : IsSemigroupVariety V) (hnc : SatisfiesNoPowerCollapse V) (α : Type*) :
    let _ : Semigroup (FreeAlgebra V α) := freeVarietySemigroup hV.subset_semigroupClass α
    HasFiniteWeakDivisorsOn (FreeAlgebra V α) Set.univ := by
  intro _; have hVs := hV.subset_semigroupClass
  let _ : Semigroup (FreeAlgebra V PUnit.{1}) := freeVarietySemigroup hVs PUnit.{1}
  rw [hasFiniteWeakDivisorsOn_univ_iff_countable_subsemigroups]; intro U _
  choose rep hrep using fun u : U ↦ FreeAlgebra.quotMk_surjective V α u.1
  let A₀ : Set α := ⋃ u : U, {a : α | a ∈ wordLetters (leafWord (rep u))}
  have : Countable A₀ := (Set.countable_iUnion fun _ ↦ (List.finite_toSet _).countable).to_subtype
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat A₀
  let e : FreeAlgebra V PUnit.{1} ≃* Multiplicative ℕ+ :=
    freeAlgebraPUnitMulEquivPNat.{w, 0} hVs hnc
  classical
  let v : α → FreeAlgebra V PUnit.{1} := fun a ↦
    if ha : a ∈ A₀ then
      semigroupPow (FreeAlgebra.iot V PUnit.{1} PUnit.unit) (ι ⟨a, ha⟩).succPNat
    else FreeAlgebra.iot V PUnit.{1} PUnit.unit
  let ψ : FreeAlgebra V α →[semigroupLang] FreeAlgebra V PUnit.{1} := FreeAlgebra.lift
    (fun _ _ ht ↦ FreeAlgebra.satisfiesEquation_of_equationalCongruence PUnit.{1} ht) v
  let j : U →ₙ* Multiplicative ℕ+ :=
    { toFun := fun u ↦ e (ψ u.1)
      map_mul' := fun x y ↦ by
        have hψmul : ψ (x.1 * y.1) = ψ x.1 * ψ y.1 := by
          change ψ (Structure.funMap semigroupMulSym ![x.1, y.1]) =
            Structure.funMap semigroupMulSym ![ψ x.1, ψ y.1]
          rw [ψ.map_fun]; congr 1; ext i; fin_cases i <;> rfl
        change e (ψ (x.1 * y.1)) = e (ψ x.1) * e (ψ y.1); rw [hψmul, map_mul] }
  choose wordA₀ hwordA₀ using fun u : U ↦
    exists_freeSemigroup_map_val (S := A₀) (leafWord (rep u)) fun _ ha ↦ Set.mem_iUnion.mpr ⟨u, ha⟩
  let z : U → FreeSemigroup ℕ := fun u ↦ FreeSemigroup.map ι (wordA₀ u)
  have hz_inj : Function.Injective z := fun u₁ u₂ h12 ↦ by
    have hleafEq : leafWord (rep u₁) = leafWord (rep u₂) := by
      rw [← hwordA₀ u₁, ← hwordA₀ u₂, freeSemigroup_map_injective hι h12]
    apply Subtype.ext
    rw [← hrep u₁, ← hrep u₂, ← FreeAlgebra.realize_iot, ← FreeAlgebra.realize_iot,
      realize_eq_freeSemigroup_lift (satisfiesAssoc_freeAlgebra hVs α),
      realize_eq_freeSemigroup_lift (satisfiesAssoc_freeAlgebra hVs α), hleafEq]
  have hj_eq : ∀ u : U, j u = natWordWeightHom (z u) := fun u ↦ by
    change e (ψ u.1) = natWordWeightHom (FreeSemigroup.map ι (wordA₀ u))
    rw [← hrep u, FreeAlgebra.lift_quotMk,
      realize_eq_freeSemigroup_lift (satisfiesAssoc_freeAlgebra hVs PUnit.{1}) v (rep u),
      ← hwordA₀ u]
    induction wordA₀ u using FreeSemigroup.recOnMul with
    | ih1 a =>
      simp only [FreeSemigroup.map_of, FreeSemigroup.lift_of, natWordWeightHom]
      have hva : v a.1 =
          semigroupPow (FreeAlgebra.iot V PUnit.{1} PUnit.unit) (ι a).succPNat := by
        simp only [v, a.2, ↓reduceDIte]
      rw [hva, map_semigroupPow_equiv, freeAlgebraPUnitMulEquivPNat_iot.{w, 0} hVs hnc,
        semigroupPow_multiplicative_pnat, mul_one]
    | ih2 _ _ ha ihr => rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, ihr]
  have hj_fib : ∀ m : Multiplicative ℕ+, (j ⁻¹' {m}).Finite := fun m ↦
    ((natWordWeightHom_finite_fibers m).preimage hz_inj.injOn).subset fun u hu ↦ by
      change natWordWeightHom (z u) ∈ ({m} : Set (Multiplicative ℕ+)); rw [← hj_eq u]; exact hu
  exact hasFiniteWeakDivisorsOn_univ_of_finite_fibers j hj_fib
    hasFiniteWeakDivisorsOn_multiplicative_pnat

/-! ### Central-Pair Variety Counterexample (`x * y * z = z * x * y`) -/

/-- Left-hand side `(x₀ * x₁) * x₂` of the central-pair identity. -/
def centralPairLHS : semigroupLang.Term (Fin 3) :=
  semigroupMulTerm (semigroupMulTerm (.var 0) (.var 1)) (.var 2)

/-- Right-hand side `(x₂ * x₀) * x₁` of the central-pair identity. -/
def centralPairRHS : semigroupLang.Term (Fin 3) :=
  semigroupMulTerm (semigroupMulTerm (.var 2) (.var 0)) (.var 1)

/-- The equational axiom `(x₀ * x₁) * x₂ = (x₂ * x₀) * x₁` expressing that products of two
elements are central. -/
def centralPairEq : semigroupLang.FinEquation := ⟨3, centralPairLHS, centralPairRHS⟩

/-- Definitional equality for `centralPairEq`. -/
lemma centralPairEq_def : centralPairEq = ⟨3, centralPairLHS, centralPairRHS⟩ := by
  unfold centralPairEq; rfl

/-- The semigroup variety defined by `(x * y) * z = (z * x) * y` (binary products are central). -/
def centralPairVariety : Set (Bundled.{w} semigroupLang.Structure) :=
  modelsFinEquations.{0, 0, w} {semigroupAssocEq, centralPairEq}

/-- Definitional equality for `centralPairVariety`. -/
lemma centralPairVariety_def :
    centralPairVariety.{w} = modelsFinEquations.{0, 0, w} {semigroupAssocEq, centralPairEq} := by
  unfold centralPairVariety; rfl

/-- `centralPairVariety` is a semigroup variety. -/
theorem isSemigroupVariety_centralPairVariety : IsSemigroupVariety centralPairVariety.{w} := by
  rw [isSemigroupVariety_iff, centralPairVariety_def, semigroupClass_def]
  exact ⟨isEquationalVariety_modelsFinEquations _,
    modelsFinEquations_anti (Set.singleton_subset_iff.mpr (by simp))⟩

private lemma bundledOfSemigroup_mem_centralPairVariety {S : Type w} [Semigroup S]
    (hcp : ∀ x y z : S, (x * y) * z = (z * x) * y) :
    bundledOfSemigroup S ∈ centralPairVariety.{w} := by
  rw [centralPairVariety_def, mem_modelsFinEquations_iff]; intro e he
  rcases Set.mem_insert_iff.mp he with rfl | he'
  · exact (mem_modelsFinEquations_iff.mp (semigroupClass_def ▸
      bundledOfSemigroup_mem_semigroupClass S)) semigroupAssocEq (Set.mem_singleton _)
  · rw [Set.mem_singleton_iff.mp he', centralPairEq_def, satisfiesEquation_iff]
    unfold bundledOfSemigroup centralPairLHS centralPairRHS; intro v
    let _ : semigroupLang.Structure S := semigroupStructureOfSemigroup S
    simp only [realize_semigroupMulTerm, Term.realize_var, funMap_semigroupStructureOfSemigroup]
    exact hcp (v 0) (v 1) (v 2)

/-- `centralPairVariety` satisfies no nontrivial power-collapse identity `x^m = x^n` (`m ≠ n`). -/
theorem satisfiesNoPowerCollapse_centralPairVariety :
    SatisfiesNoPowerCollapse centralPairVariety.{w} := by
  rw [satisfiesNoPowerCollapse_iff]; intro m n hmn hall
  have hmem : bundledOfSemigroup (ULift.{w} (Multiplicative ℕ+)) ∈ centralPairVariety.{w} :=
    bundledOfSemigroup_mem_centralPairVariety fun x y z ↦ by rw [mul_comm (x * y) z, mul_assoc]
  have heval := satisfiesEquation_iff.mp (hall _ hmem)
    (fun _ ↦ ULift.up (Multiplicative.ofAdd (1 : ℕ+)))
  change @Term.realize semigroupLang (ULift.{w} (Multiplicative ℕ+))
      (semigroupStructureOfSemigroup _) _ _ (varPowTerm m) =
    @Term.realize semigroupLang (ULift.{w} (Multiplicative ℕ+))
      (semigroupStructureOfSemigroup _) _ _ (varPowTerm n) at heval
  rw [realize_varPowTerm_semigroup, realize_varPowTerm_semigroup] at heval
  have hmap : ∀ d : ℕ+,
      ULift.down (semigroupPow (ULift.up.{w} (Multiplicative.ofAdd (1 : ℕ+))) d) =
        Multiplicative.ofAdd d := fun d ↦ by
    induction d using PNat.recOn with
    | one => rw [semigroupPow_one]
    | succ k ih =>
      rw [semigroupPow_succ]
      change ULift.down (semigroupPow (ULift.up.{w} (Multiplicative.ofAdd (1 : ℕ+))) k) *
        Multiplicative.ofAdd (1 : ℕ+) = _
      rw [ih, ← ofAdd_add]
  have hdown := congrArg ULift.down heval; rw [hmap m, hmap n] at hdown
  exact hmn (Multiplicative.ofAdd.injective hdown)

private inductive Nilp3 : Type | gen (i : Fin 2) | pair (i j : Fin 2) | zero deriving DecidableEq

private def nilp3Mul : Nilp3 → Nilp3 → Nilp3
  | .gen i, .gen j => .pair i j
  | _, _ => .zero

private local instance instSemigroupNilp3 : Semigroup Nilp3 where
  mul := nilp3Mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

private lemma bundled_ulift_nilp3_mem_centralPairVariety :
    bundledOfSemigroup (ULift.{w} Nilp3) ∈ centralPairVariety.{w} :=
  bundledOfSemigroup_mem_centralPairVariety fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by
    apply congrArg ULift.up; cases x <;> cases y <;> cases z <;> rfl

private lemma centralPairVariety_free2_central
    (x y z : FreeAlgebra centralPairVariety.{w} (Fin 2)) :
    let _ : Semigroup (FreeAlgebra centralPairVariety.{w} (Fin 2)) :=
      freeVarietySemigroup isSemigroupVariety_centralPairVariety.subset_semigroupClass (Fin 2)
    (x * y) * z = (z * x) * y := by
  intro _
  have hsat : SatisfiesEquation (FreeAlgebra centralPairVariety.{w} (Fin 2))
      centralPairLHS centralPairRHS :=
    FreeAlgebra.satisfiesEquation_of_equationalCongruence (Fin 2)
      (equationalCongruence_rel.mpr fun _ hA ↦
        (mem_modelsFinEquations_iff.mp (centralPairVariety_def ▸ hA)) centralPairEq (by simp))
  have h := satisfiesEquation_iff.mp hsat ![x, y, z]
  unfold centralPairLHS centralPairRHS at h
  simp only [realize_semigroupMulTerm, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h; exact h

private lemma centralPairVariety_free2_mul_comm_ne :
    let _ : Semigroup (FreeAlgebra centralPairVariety.{w} (Fin 2)) :=
      freeVarietySemigroup isSemigroupVariety_centralPairVariety.subset_semigroupClass (Fin 2)
    FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 0 *
      FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 1 ≠
    FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 1 *
      FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 0 := by
  intro _ heq
  let _ : semigroupLang.Structure (ULift.{w} Nilp3) :=
    semigroupStructureOfSemigroup (ULift.{w} Nilp3)
  let φ : FreeAlgebra centralPairVariety.{w} (Fin 2) →[semigroupLang] ULift.{w} Nilp3 :=
    FreeAlgebra.liftOfMem bundled_ulift_nilp3_mem_centralPairVariety.{w}
      (fun i ↦ ULift.up (Nilp3.gen i))
  have hmul : ∀ u v : FreeAlgebra centralPairVariety.{w} (Fin 2), φ (u * v) = φ u * φ v := by
    intro u v
    change φ (Structure.funMap semigroupMulSym ![u, v]) =
      Structure.funMap semigroupMulSym ![φ u, φ v]
    rw [φ.map_fun]; congr 1; ext i; fin_cases i <;> rfl
  have hφ := congrArg φ heq; rw [hmul, hmul] at hφ; simp only [φ] at hφ
  have hdown := congrArg ULift.down hφ
  change Nilp3.pair 0 1 = Nilp3.pair 1 0 at hdown; simp at hdown

/-- The `2`-generated free semigroup in `centralPairVariety` fails left cancellativity. -/
theorem not_isLeftCancelMul_freeAlgebra_centralPairVariety :
    let _ : Semigroup (FreeAlgebra centralPairVariety.{w} (Fin 2)) :=
      freeVarietySemigroup isSemigroupVariety_centralPairVariety.subset_semigroupClass (Fin 2)
    ¬ IsLeftCancelMul (FreeAlgebra centralPairVariety.{w} (Fin 2)) := by
  intro _ _
  let a := FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 0
  let b := FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 1
  exact centralPairVariety_free2_mul_comm_ne.{w} (mul_left_cancel (a := a)
    (by rw [← mul_assoc, centralPairVariety_free2_central a b a, mul_assoc])).symm

/-- The `2`-generated free semigroup in `centralPairVariety` fails right cancellativity. -/
theorem not_isRightCancelMul_freeAlgebra_centralPairVariety :
    let _ : Semigroup (FreeAlgebra centralPairVariety.{w} (Fin 2)) :=
      freeVarietySemigroup isSemigroupVariety_centralPairVariety.subset_semigroupClass (Fin 2)
    ¬ IsRightCancelMul (FreeAlgebra centralPairVariety.{w} (Fin 2)) := by
  intro _ _
  let a := FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 0
  let b := FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 1
  exact centralPairVariety_free2_mul_comm_ne.{w}
    (mul_right_cancel (centralPairVariety_free2_central b a a)).symm

/-- The `2`-generated free semigroup in `centralPairVariety` fails power cancellativity. -/
theorem not_isPowerCancellative_freeAlgebra_centralPairVariety :
    let _ : Semigroup (FreeAlgebra centralPairVariety.{w} (Fin 2)) :=
      freeVarietySemigroup isSemigroupVariety_centralPairVariety.subset_semigroupClass (Fin 2)
    ¬ IsPowerCancellative (FreeAlgebra centralPairVariety.{w} (Fin 2)) := by
  intro _ hP
  let a := FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 0
  let b := FreeAlgebra.iot centralPairVariety.{w} (Fin 2) 1
  have h2 : ∀ x : FreeAlgebra centralPairVariety.{w} (Fin 2), semigroupPow x 2 = x * x :=
    fun x ↦ by rw [show (2 : ℕ+) = 1 + 1 from rfl, semigroupPow_succ, semigroupPow_one]
  have hsq : semigroupPow (a * b) 2 = semigroupPow (b * a) 2 := by
    rw [h2, h2, ← mul_assoc (a * b) a b, centralPairVariety_free2_central (a * b) a b,
      ← mul_assoc b a b, mul_assoc (b * a) b a]
  exact centralPairVariety_free2_mul_comm_ne.{w}
    (isPowerCancellative_iff.mp hP (a * b) (b * a) 2 hsq)

end SemigroupVarieties

end Papers.arxiv_2603_20628
