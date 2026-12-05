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

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic

/-!
# Divisors, Weak Divisors, and Semigroup Conditions

Core definitions and API for George M. Bergman, *Criteria for existence of semigroup homomorphisms
and projective rank functions* (`arXiv:2603.20628`).

## Main declarations

- `Papers.«arxiv-2603.20628».semigroupPow`: positive integer powers in an arbitrary semigroup.
- `Papers.«arxiv-2603.20628».IsSemigroupDivisor`, `Papers.«arxiv-2603.20628».semigroupDivisors`:
  the divisor relation `t = a * s * b` (`a, b ∈ WithOne S`) in a semigroup (`\label{D.divisor}`).
- `Papers.«arxiv-2603.20628».semigroupPowSet`: the `d`-fold product set `A^d` in a semigroup.
- `Papers.«arxiv-2603.20628».IsWeakDivisor`, `Papers.«arxiv-2603.20628».weakDivisors`:
  the weak-divisor relation (`∃ d > 0, s^d` divides some element of `A^d`, `\label{D.divisor}`).
- `Papers.«arxiv-2603.20628».IsPowerCancellative`: power cancellativity (`\label{d.pwr}`).
- `Papers.«arxiv-2603.20628».HasFiniteWeakDivisorsOn`: every finite subset of `B` has finitely many
  weak divisors (`\label{d.fin_wk_div}`, `\label{d.T_wk_div}`).
- `Papers.«arxiv-2603.20628».HasFiniteDivisorsOn`: every element of `B` has finitely many divisors
  (hypothesis of `\label{C.varThm}`).
- `Papers.«arxiv-2603.20628».HasNatOrderedSemigroupStructure`: strict order of order-type `ℕ`
  (`\label{d.ord_like_N}`).

## Source correspondence

- `smgp_map.tex` (`arXiv:2603.20628`):
  - `\label{D.divisor}`: `IsSemigroupDivisor`, `semigroupDivisors`, `semigroupPowSet`,
    `IsWeakDivisor`, `weakDivisors`.
  - `\label{d.cancel}`: `isCancelMul_iff_withOne`.
  - `\label{d.pwr}`: `IsPowerCancellative`.
  - `\label{d.fin_wk_div}`, `\label{d.T_wk_div}`: `HasFiniteWeakDivisorsOn`.
  - `\label{C.varThm}`: `HasFiniteDivisorsOn`.
  - `\label{d.ord_like_N}`: `HasNatOrderedSemigroupStructure`.
-/

public section

namespace Papers.arxiv_2603_20628

/-! ### Positive Integer Powers in a Semigroup -/

section SemigroupPow

variable {S : Type*} [Semigroup S]

/-- The `d`-th positive integer power `s^d` of an element `s` in a semigroup `S`. -/
def semigroupPow (s : S) (d : ℕ+) : S :=
  Nat.rec s (fun _ acc ↦ acc * s) (d.val - 1)

/-- Definitional equation for `semigroupPow`. -/
lemma semigroupPow_def (s : S) (d : ℕ+) :
    semigroupPow s d = Nat.rec s (fun _ acc ↦ acc * s) (d.val - 1) := by
  unfold semigroupPow; rfl

@[simp]
lemma semigroupPow_one (s : S) : semigroupPow s 1 = s := by
  unfold semigroupPow; rfl

lemma semigroupPow_succ (s : S) (d : ℕ+) :
    semigroupPow s (d + 1) = semigroupPow s d * s := by
  unfold semigroupPow
  cases d with
  | mk n hn =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rfl

lemma semigroupPow_add (s : S) (m n : ℕ+) :
    semigroupPow s (m + n) = semigroupPow s m * semigroupPow s n := by
  induction n using PNat.recOn with
  | one => exact semigroupPow_succ s m
  | succ k ih =>
    rw [← add_assoc, semigroupPow_succ, ih, semigroupPow_succ, mul_assoc]

lemma semigroupPow_mul_comm_self (s : S) (d : ℕ+) :
    semigroupPow s d * s = s * semigroupPow s d := by
  induction d using PNat.recOn with
  | one => rw [semigroupPow_one]
  | succ k ih =>
    calc semigroupPow s (k + 1) * s
        = (semigroupPow s k * s) * s := by rw [semigroupPow_succ]
      _ = (s * semigroupPow s k) * s := by rw [ih]
      _ = s * (semigroupPow s k * s) := mul_assoc _ _ _
      _ = s * semigroupPow s (k + 1) := by rw [semigroupPow_succ]

lemma semigroupPow_mul (s : S) (m n : ℕ+) :
    semigroupPow s (m * n) = semigroupPow (semigroupPow s m) n := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [mul_add, mul_one, semigroupPow_add, ih, semigroupPow_succ]

/-- Embedding `semigroupPow s d` into `WithOne S` coincides with monoid exponentiation. -/
@[simp]
lemma coe_semigroupPow (s : S) (d : ℕ+) :
    ((semigroupPow s d : S) : WithOne S) = (s : WithOne S) ^ (d : ℕ) := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, WithOne.coe_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

/-- Semigroup homomorphisms preserve positive integer powers. -/
lemma map_semigroupPow {T : Type*} [Semigroup T] (f : S →ₙ* T) (s : S) (d : ℕ+) :
    f (semigroupPow s d) = semigroupPow (f s) d := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, map_mul, ih, semigroupPow_succ]

/-- In a monoid, `semigroupPow` agrees with `Monoid` exponentiation. -/
lemma semigroupPow_eq_pow {M : Type*} [Monoid M] (x : M) (d : ℕ+) :
    semigroupPow x d = x ^ (d : ℕ) := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, ih, PNat.add_coe, PNat.one_coe, pow_succ]

/-- In `Multiplicative A`, `semigroupPow` corresponds to `ℕ`-scalar multiplication. -/
lemma semigroupPow_multiplicative {A : Type*} [AddMonoid A] (a : A) (d : ℕ+) :
    semigroupPow (Multiplicative.ofAdd a) d = Multiplicative.ofAdd ((d : ℕ) • a) := by
  rw [semigroupPow_eq_pow, ofAdd_nsmul]

/-- In `Multiplicative ℕ+`, `semigroupPow` corresponds to multiplication in `ℕ+`. -/
lemma semigroupPow_multiplicative_pnat (a d : ℕ+) :
    semigroupPow (Multiplicative.ofAdd a) d = Multiplicative.ofAdd (d * a) := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, ih, ← ofAdd_add, add_mul, one_mul]

/-- In a commutative semigroup, positive powers distribute over products. -/
lemma mul_semigroupPow_of_comm {C : Type*} [CommSemigroup C] (x y : C) (d : ℕ+) :
    semigroupPow (x * y) d = semigroupPow x d * semigroupPow y d := by
  induction d using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, ih, semigroupPow_succ, semigroupPow_succ]
    ac_rfl

end SemigroupPow

/-! ### Divisors and `WithOne` Cancellativity -/

section Divisors

variable {S : Type*} [Semigroup S]

private lemma withOne_map_mul {T : Type*} [Semigroup T] (f : S →ₙ* T) (a b : WithOne S) :
    WithOne.map f (a * b) = WithOne.map f a * WithOne.map f b := by
  cases a with
  | one => simp
  | coe a' =>
    cases b with
    | one => simp
    | coe b' => simp [← WithOne.coe_mul, map_mul]

/-- An element `s` of a semigroup `S` is a *divisor* of `t ∈ S` if `t = a * s * b` for some
`a, b ∈ WithOne S` (`S^1`). -/
def IsSemigroupDivisor (s t : S) : Prop :=
  ∃ a b : WithOne S, (t : WithOne S) = a * (s : WithOne S) * b

/-- Definitional equality for `IsSemigroupDivisor`. -/
lemma isSemigroupDivisor_def (s t : S) :
    IsSemigroupDivisor s t = ∃ a b : WithOne S, (t : WithOne S) = a * (s : WithOne S) * b := by
  unfold IsSemigroupDivisor; rfl

/-- Characterization of `IsSemigroupDivisor`. -/
lemma isSemigroupDivisor_iff {s t : S} :
    IsSemigroupDivisor s t ↔ ∃ a b : WithOne S, (t : WithOne S) = a * (s : WithOne S) * b := by
  unfold IsSemigroupDivisor; rfl

/-- Every element of a semigroup divides itself. -/
@[simp]
lemma isSemigroupDivisor_refl (s : S) : IsSemigroupDivisor s s :=
  isSemigroupDivisor_iff.mpr ⟨1, 1, by simp⟩

/-- The divisor relation in a semigroup is transitive. -/
lemma IsSemigroupDivisor.trans {r s t : S} (hrs : IsSemigroupDivisor r s)
    (hst : IsSemigroupDivisor s t) : IsSemigroupDivisor r t := by
  rcases isSemigroupDivisor_iff.mp hrs with ⟨a₁, b₁, h₁⟩
  rcases isSemigroupDivisor_iff.mp hst with ⟨a₂, b₂, h₂⟩
  refine isSemigroupDivisor_iff.mpr ⟨a₂ * a₁, b₁ * b₂, ?_⟩
  rw [h₂, h₁]
  simp only [mul_assoc]

lemma isSemigroupDivisor_mul_left (a s : S) : IsSemigroupDivisor s (a * s) :=
  isSemigroupDivisor_iff.mpr ⟨(a : WithOne S), 1, by simp⟩

lemma isSemigroupDivisor_mul_right (s b : S) : IsSemigroupDivisor s (s * b) :=
  isSemigroupDivisor_iff.mpr ⟨1, (b : WithOne S), by simp⟩

lemma IsSemigroupDivisor.mul_left {s t : S} (h : IsSemigroupDivisor s t) (c : S) :
    IsSemigroupDivisor s (c * t) :=
  h.trans (isSemigroupDivisor_mul_left c t)

lemma IsSemigroupDivisor.mul_right {s t : S} (h : IsSemigroupDivisor s t) (c : S) :
    IsSemigroupDivisor s (t * c) :=
  h.trans (isSemigroupDivisor_mul_right t c)

/-- Semigroup homomorphisms preserve the divisor relation. -/
lemma IsSemigroupDivisor.map {T : Type*} [Semigroup T] (f : S →ₙ* T) {s t : S}
    (h : IsSemigroupDivisor s t) : IsSemigroupDivisor (f s) (f t) := by
  rcases isSemigroupDivisor_iff.mp h with ⟨a, b, hab⟩
  refine isSemigroupDivisor_iff.mpr ⟨WithOne.map f a, WithOne.map f b, ?_⟩
  have hmap := congrArg (WithOne.map f) hab
  rw [WithOne.map_coe, withOne_map_mul, withOne_map_mul, WithOne.map_coe] at hmap
  exact hmap

/-- In a commutative semigroup, divisibility is preserved by multiplication. -/
lemma IsSemigroupDivisor.mul_of_comm {C : Type*} [CommSemigroup C] {s₁ t₁ s₂ t₂ : C}
    (h₁ : IsSemigroupDivisor s₁ t₁) (h₂ : IsSemigroupDivisor s₂ t₂) :
    IsSemigroupDivisor (s₁ * s₂) (t₁ * t₂) := by
  rcases isSemigroupDivisor_iff.mp h₁ with ⟨a₁, b₁, h₁⟩
  rcases isSemigroupDivisor_iff.mp h₂ with ⟨a₂, b₂, h₂⟩
  refine isSemigroupDivisor_iff.mpr ⟨a₁ * a₂, b₁ * b₂, ?_⟩
  rw [WithOne.coe_mul, h₁, h₂, WithOne.coe_mul]
  ac_rfl

/-- In a commutative semigroup, divisibility is preserved by positive integer powers. -/
lemma IsSemigroupDivisor.semigroupPow_of_comm {C : Type*} [CommSemigroup C] {s t : C}
    (h : IsSemigroupDivisor s t) (d : ℕ+) :
    IsSemigroupDivisor (semigroupPow s d) (semigroupPow t d) := by
  induction d using PNat.recOn with
  | one => simpa
  | succ k ih =>
    rw [semigroupPow_succ, semigroupPow_succ]
    exact ih.mul_of_comm h

/-- The set of divisors of `t` in `S`. -/
def semigroupDivisors (t : S) : Set S := {s | IsSemigroupDivisor s t}

/-- Definitional equality for `semigroupDivisors`. -/
lemma semigroupDivisors_def (t : S) : semigroupDivisors t = {s | IsSemigroupDivisor s t} := by
  unfold semigroupDivisors; rfl

/-- Membership characterization for `semigroupDivisors`. -/
@[simp]
lemma mem_semigroupDivisors_iff {s t : S} : s ∈ semigroupDivisors t ↔ IsSemigroupDivisor s t := by
  unfold semigroupDivisors; rfl

lemma self_mem_semigroupDivisors (t : S) : t ∈ semigroupDivisors t :=
  mem_semigroupDivisors_iff.mpr (isSemigroupDivisor_refl t)

lemma semigroupDivisors_nonempty (t : S) : (semigroupDivisors t).Nonempty :=
  ⟨t, self_mem_semigroupDivisors t⟩

/-- Characterization of left-and-right cancellativity via two-sided multiplication in `WithOne T`
(equation `(1.2)` in Bergman). -/
lemma isCancelMul_iff_withOne (T : Type*) [Semigroup T] :
    IsCancelMul T ↔
      ∀ (x y : T) (a b : WithOne T),
        a * (x : WithOne T) * b = a * (y : WithOne T) * b → x = y := by
  constructor
  · intro _ x y a b hab
    have h1 : (a * (x : WithOne T)) = a * (y : WithOne T) := by
      cases b with
      | one => simpa using hab
      | coe b' =>
        cases a with
        | one =>
          simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hab
          exact congrArg WithOne.coe (mul_right_cancel hab)
        | coe a' =>
          simp only [← WithOne.coe_mul, WithOne.coe_inj] at hab
          exact congrArg WithOne.coe (mul_right_cancel hab)
    cases a with
    | one => simpa using h1
    | coe a' =>
      simp only [← WithOne.coe_mul, WithOne.coe_inj] at h1
      exact mul_left_cancel h1
  · intro h
    have : IsLeftCancelMul T :=
      ⟨fun a x y hxy ↦ h x y (a : WithOne T) 1 (by simp [← WithOne.coe_mul, hxy])⟩
    have : IsRightCancelMul T :=
      ⟨fun b x y hxy ↦ h x y 1 (b : WithOne T) (by simp [← WithOne.coe_mul, hxy])⟩
    exact ⟨⟩

/-- In `Multiplicative ℕ`, divisibility coincides with `≤`. -/
lemma isSemigroupDivisor_multiplicative_nat_iff {a b : ℕ} :
    IsSemigroupDivisor (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ a ≤ b := by
  rw [isSemigroupDivisor_iff]
  constructor
  · rintro ⟨x, y, hxy⟩
    cases x with
    | one =>
      cases y with
      | one =>
        simp only [one_mul, mul_one, WithOne.coe_inj] at hxy
        have h := Multiplicative.ofAdd.injective hxy
        omega
      | coe y' =>
        simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
        have h := congrArg Multiplicative.toAdd hxy
        simp only [toAdd_mul, toAdd_ofAdd] at h
        omega
    | coe x' =>
      cases y with
      | one =>
        simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
        have h := congrArg Multiplicative.toAdd hxy
        simp only [toAdd_mul, toAdd_ofAdd] at h
        omega
      | coe y' =>
        simp only [← WithOne.coe_mul, WithOne.coe_inj] at hxy
        have h := congrArg Multiplicative.toAdd hxy
        simp only [toAdd_mul, toAdd_ofAdd] at h
        omega
  · intro h
    refine ⟨1, (Multiplicative.ofAdd (b - a) : Multiplicative ℕ), ?_⟩
    rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by omega)

/-- In `Multiplicative ℕ+`, divisibility coincides with `≤`. -/
lemma isSemigroupDivisor_multiplicative_pnat_iff {a b : ℕ+} :
    IsSemigroupDivisor (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ a ≤ b := by
  rw [isSemigroupDivisor_iff]
  constructor
  · rintro ⟨x, y, hxy⟩
    cases x with
    | one =>
      cases y with
      | one =>
        simp only [one_mul, mul_one, WithOne.coe_inj] at hxy
        exact le_of_eq (Multiplicative.ofAdd.injective hxy).symm
      | coe y' =>
        simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
        have hval := congrArg (fun z : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd z : ℕ+) : ℕ)) hxy
        simp only [toAdd_mul, toAdd_ofAdd, PNat.add_coe] at hval
        change (a : ℕ) ≤ (b : ℕ)
        omega
    | coe x' =>
      cases y with
      | one =>
        simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
        have hval := congrArg (fun z : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd z : ℕ+) : ℕ)) hxy
        simp only [toAdd_mul, toAdd_ofAdd, PNat.add_coe] at hval
        change (a : ℕ) ≤ (b : ℕ)
        omega
      | coe y' =>
        simp only [← WithOne.coe_mul, WithOne.coe_inj] at hxy
        have hval := congrArg (fun z : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd z : ℕ+) : ℕ)) hxy
        simp only [toAdd_mul, toAdd_ofAdd, PNat.add_coe] at hval
        change (a : ℕ) ≤ (b : ℕ)
        omega
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact isSemigroupDivisor_iff.mp (isSemigroupDivisor_refl _)
    · refine ⟨1, (Multiplicative.ofAdd (b - a) : Multiplicative ℕ+), ?_⟩
      rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj, ← ofAdd_add]
      apply congrArg Multiplicative.ofAdd
      apply PNat.eq
      have hba : (a : ℕ) < (b : ℕ) := hlt
      rw [PNat.add_coe, PNat.sub_coe]
      split_ifs
      omega

end Divisors

/-! ### Semigroup Set Powers and Weak Divisors -/

section WeakDivisors

variable {S : Type*} [Semigroup S]

/-- The `d`-fold product set `A^d = {a₁ * ⋯ * a_d | aᵢ ∈ A}` for `d : ℕ+`. -/
def semigroupPowSet (A : Set S) (d : ℕ+) : Set S :=
  Nat.rec A (fun _ acc ↦ {t | ∃ x ∈ acc, ∃ a ∈ A, t = x * a}) (d.val - 1)

/-- Definitional equality for `semigroupPowSet`. -/
lemma semigroupPowSet_def (A : Set S) (d : ℕ+) :
    semigroupPowSet A d =
      Nat.rec A (fun _ acc ↦ {t | ∃ x ∈ acc, ∃ a ∈ A, t = x * a}) (d.val - 1) := by
  unfold semigroupPowSet; rfl

@[simp]
lemma semigroupPowSet_one (A : Set S) : semigroupPowSet A 1 = A := by
  unfold semigroupPowSet; rfl

lemma mem_semigroupPowSet_succ_iff (A : Set S) (d : ℕ+) (t : S) :
    t ∈ semigroupPowSet A (d + 1) ↔ ∃ x ∈ semigroupPowSet A d, ∃ a ∈ A, t = x * a := by
  unfold semigroupPowSet
  cases d with
  | mk n hn =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rfl

lemma mul_mem_semigroupPowSet {A : Set S} {m n : ℕ+} {x y : S}
    (hx : x ∈ semigroupPowSet A m) (hy : y ∈ semigroupPowSet A n) :
    x * y ∈ semigroupPowSet A (m + n) := by
  induction n using PNat.recOn generalizing y with
  | one =>
    rw [semigroupPowSet_one] at hy
    rw [mem_semigroupPowSet_succ_iff]
    exact ⟨x, hx, y, hy, rfl⟩
  | succ k ih =>
    rw [mem_semigroupPowSet_succ_iff] at hy
    rcases hy with ⟨z, hz, a, ha, rfl⟩
    rw [← add_assoc, mem_semigroupPowSet_succ_iff]
    exact ⟨x * z, ih hz, a, ha, (mul_assoc x z a).symm⟩

lemma mem_semigroupPowSet_add_iff {A : Set S} {m n : ℕ+} {t : S} :
    t ∈ semigroupPowSet A (m + n) ↔
      ∃ x ∈ semigroupPowSet A m, ∃ y ∈ semigroupPowSet A n, t = x * y := by
  constructor
  · induction n using PNat.recOn generalizing t with
    | one =>
      intro ht
      rw [mem_semigroupPowSet_succ_iff] at ht
      rcases ht with ⟨x, hx, a, ha, rfl⟩
      exact ⟨x, hx, a, by rw [semigroupPowSet_one]; exact ha, rfl⟩
    | succ k ih =>
      intro ht
      rw [← add_assoc, mem_semigroupPowSet_succ_iff] at ht
      rcases ht with ⟨z, hz, a, ha, rfl⟩
      rcases ih hz with ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, hx, y * a, ?_, mul_assoc x y a⟩
      rw [mem_semigroupPowSet_succ_iff]
      exact ⟨y, hy, a, ha, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_semigroupPowSet hx hy

lemma semigroupPow_mem_semigroupPowSet {A : Set S} {a : S} (ha : a ∈ A) (d : ℕ+) :
    semigroupPow a d ∈ semigroupPowSet A d := by
  induction d using PNat.recOn with
  | one => simpa
  | succ k ih =>
    rw [semigroupPow_succ, mem_semigroupPowSet_succ_iff]
    exact ⟨semigroupPow a k, ih, a, ha, rfl⟩

lemma semigroupPowSet_mono {A B : Set S} (hAB : A ⊆ B) (d : ℕ+) :
    semigroupPowSet A d ⊆ semigroupPowSet B d := by
  induction d using PNat.recOn with
  | one => simpa
  | succ k ih =>
    intro t ht
    rw [mem_semigroupPowSet_succ_iff] at ht ⊢
    rcases ht with ⟨x, hx, a, ha, rfl⟩
    exact ⟨x, ih hx, a, hAB ha, rfl⟩

@[simp]
lemma semigroupPowSet_empty (d : ℕ+) : semigroupPowSet (∅ : Set S) d = ∅ := by
  induction d using PNat.recOn with
  | one => exact semigroupPowSet_one ∅
  | succ k _ =>
    ext t
    simp [mem_semigroupPowSet_succ_iff]

lemma map_mem_semigroupPowSet {T : Type*} [Semigroup T] (f : S →ₙ* T) {A : Set S} {d : ℕ+}
    {t : S} (ht : t ∈ semigroupPowSet A d) : f t ∈ semigroupPowSet (f '' A) d := by
  induction d using PNat.recOn generalizing t with
  | one =>
    rw [semigroupPowSet_one] at ht ⊢
    exact ⟨t, ht, rfl⟩
  | succ k ih =>
    rw [mem_semigroupPowSet_succ_iff] at ht ⊢
    rcases ht with ⟨x, hx, a, ha, rfl⟩
    exact ⟨f x, ih hx, f a, ⟨a, ha, rfl⟩, map_mul f x a⟩

/-- Characterization of `semigroupPowSet A d` in terms of `List.prod` in `WithOne S`. -/
lemma mem_semigroupPowSet_iff_list {A : Set S} {d : ℕ+} {t : S} :
    t ∈ semigroupPowSet A d ↔
      ∃ l : List S, l.length = d ∧ (∀ a ∈ l, a ∈ A) ∧
        (t : WithOne S) = (l.map WithOne.coe).prod := by
  induction d using PNat.recOn generalizing t with
  | one =>
    rw [semigroupPowSet_one]
    constructor
    · intro ht
      exact ⟨[t], rfl, fun a ha ↦ by
        simp only [List.mem_singleton] at ha
        exact ha ▸ ht, by simp⟩
    · rintro ⟨l, hlen, hlA, hprod⟩
      cases l with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            WithOne.coe_inj] at hprod
          exact hprod ▸ hlA a (by simp)
        | cons _ _ => simp at hlen
  | succ k ih =>
    rw [mem_semigroupPowSet_succ_iff]
    constructor
    · rintro ⟨x, hx, a, ha, rfl⟩
      rcases (ih.mp hx) with ⟨l, hlen, hlA, hprod⟩
      refine ⟨l ++ [a], by simp [hlen], ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hbl | hba
        · exact hlA b hbl
        · simp only [List.mem_singleton] at hba
          exact hba ▸ ha
      · simp [List.map_append, List.prod_append, ← hprod]
    · rintro ⟨l, hlen, hlA, hprod⟩
      have hl_ne : l ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp at hlen
      rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
      · contradiction
      · simp only [List.concat_eq_append] at hlen hlA hprod
        have hlen' : l'.length = k := by
          simp only [List.length_append, List.length_singleton, PNat.add_coe, PNat.one_coe] at hlen
          omega
        have hl'_ne : l' ≠ [] := by
          intro hnil
          rw [hnil] at hlen'
          exact Nat.ne_of_gt k.pos hlen'.symm
        have hprod_l' : ∃ x : S, (x : WithOne S) = (l'.map WithOne.coe).prod := by
          clear hprod hlen hlen' hlA hl_ne a t
          induction l' with
          | nil => contradiction
          | cons b bs ihb =>
            cases bs with
            | nil => exact ⟨b, by simp⟩
            | cons c cs =>
              obtain ⟨y, hy⟩ := ihb (List.cons_ne_nil c cs)
              exact ⟨b * y, by simp [hy]⟩
        obtain ⟨x, hx_eq⟩ := hprod_l'
        have hx : x ∈ semigroupPowSet A k :=
          ih.mpr ⟨l', hlen', fun b hb ↦ hlA b (List.mem_append_left _ hb), hx_eq⟩
        have ha : a ∈ A := hlA a (by simp)
        refine ⟨x, hx, a, ha, ?_⟩
        have htx : (t : WithOne S) = ((x * a : S) : WithOne S) := by
          rw [hprod, List.map_append, List.prod_append, ← hx_eq]
          simp
        exact WithOne.coe_inj.mp htx

/-- An element `s ∈ S` is a *weak divisor* of `A ⊆ S` if there exists `d : ℕ+` such that
`s^d` is a divisor of some element of `A^d` (`\label{D.divisor}`). -/
def IsWeakDivisor (s : S) (A : Set S) : Prop :=
  ∃ d : ℕ+, ∃ t ∈ semigroupPowSet A d, IsSemigroupDivisor (semigroupPow s d) t

/-- Definitional equality for `IsWeakDivisor`. -/
lemma isWeakDivisor_def (s : S) (A : Set S) :
    IsWeakDivisor s A =
      ∃ d : ℕ+, ∃ t ∈ semigroupPowSet A d, IsSemigroupDivisor (semigroupPow s d) t := by
  unfold IsWeakDivisor; rfl

/-- Characterization of `IsWeakDivisor`. -/
lemma isWeakDivisor_iff {s : S} {A : Set S} :
    IsWeakDivisor s A ↔
      ∃ d : ℕ+, ∃ t ∈ semigroupPowSet A d, IsSemigroupDivisor (semigroupPow s d) t := by
  unfold IsWeakDivisor; rfl

/-- Every divisor of an element `a ∈ A` is a weak divisor of `A` (with `d = 1`). -/
lemma IsSemigroupDivisor.isWeakDivisor {s a : S} {A : Set S} (ha : a ∈ A)
    (h : IsSemigroupDivisor s a) : IsWeakDivisor s A :=
  isWeakDivisor_iff.mpr ⟨1, a, by simpa using ha, by simpa using h⟩

lemma isWeakDivisor_of_mem {a : S} {A : Set S} (ha : a ∈ A) : IsWeakDivisor a A :=
  (isSemigroupDivisor_refl a).isWeakDivisor ha

lemma IsWeakDivisor.mono {s : S} {A B : Set S} (h : IsWeakDivisor s A) (hAB : A ⊆ B) :
    IsWeakDivisor s B := by
  rcases isWeakDivisor_iff.mp h with ⟨d, t, ht, hdiv⟩
  exact isWeakDivisor_iff.mpr ⟨d, t, semigroupPowSet_mono hAB d ht, hdiv⟩

/-- Semigroup homomorphisms preserve weak divisors. -/
lemma IsWeakDivisor.map {T : Type*} [Semigroup T] (f : S →ₙ* T) {s : S} {A : Set S}
    (h : IsWeakDivisor s A) : IsWeakDivisor (f s) (f '' A) := by
  rcases isWeakDivisor_iff.mp h with ⟨d, t, ht, hdiv⟩
  refine isWeakDivisor_iff.mpr ⟨d, f t, map_mem_semigroupPowSet f ht, ?_⟩
  rw [← map_semigroupPow]
  exact hdiv.map f

lemma not_isWeakDivisor_empty (s : S) : ¬ IsWeakDivisor s (∅ : Set S) := by
  rw [isWeakDivisor_iff]
  rintro ⟨d, t, ht, _⟩
  simp at ht

/-- The set of weak divisors of a subset `A ⊆ S`. -/
def weakDivisors (A : Set S) : Set S := {s | IsWeakDivisor s A}

/-- Definitional equality for `weakDivisors`. -/
lemma weakDivisors_def (A : Set S) : weakDivisors A = {s | IsWeakDivisor s A} := by
  unfold weakDivisors; rfl

/-- Membership characterization for `weakDivisors`. -/
@[simp]
lemma mem_weakDivisors_iff {s : S} {A : Set S} : s ∈ weakDivisors A ↔ IsWeakDivisor s A := by
  unfold weakDivisors; rfl

lemma subset_weakDivisors (A : Set S) : A ⊆ weakDivisors A :=
  fun _ ha ↦ mem_weakDivisors_iff.mpr (isWeakDivisor_of_mem ha)

lemma semigroupDivisors_subset_weakDivisors {a : S} {A : Set S} (ha : a ∈ A) :
    semigroupDivisors a ⊆ weakDivisors A :=
  fun _ h ↦ mem_weakDivisors_iff.mpr ((mem_semigroupDivisors_iff.mp h).isWeakDivisor ha)

lemma weakDivisors_mono {A B : Set S} (hAB : A ⊆ B) : weakDivisors A ⊆ weakDivisors B :=
  fun _ hs ↦ mem_weakDivisors_iff.mpr ((mem_weakDivisors_iff.mp hs).mono hAB)

@[simp]
lemma weakDivisors_empty : weakDivisors (∅ : Set S) = ∅ := by
  ext s
  simp [not_isWeakDivisor_empty]

end WeakDivisors

/-! ### Hypotheses for Theorem 1.2, Corollary 3.1, and Section 3 -/

section Conditions

/-- A semigroup `T` is *power cancellative* if `x^d = y^d → x = y` for all `x, y ∈ T` and `d > 0`
(`\label{d.pwr}`). -/
def IsPowerCancellative (T : Type*) [Semigroup T] : Prop :=
  ∀ (x y : T) (d : ℕ+), semigroupPow x d = semigroupPow y d → x = y

/-- Definitional equality for `IsPowerCancellative`. -/
lemma isPowerCancellative_def (T : Type*) [Semigroup T] :
    IsPowerCancellative T =
      ∀ (x y : T) (d : ℕ+), semigroupPow x d = semigroupPow y d → x = y := by
  unfold IsPowerCancellative; rfl

lemma isPowerCancellative_iff {T : Type*} [Semigroup T] :
    IsPowerCancellative T ↔
      ∀ (x y : T) (d : ℕ+), semigroupPow x d = semigroupPow y d → x = y := by
  unfold IsPowerCancellative; rfl

/-- Power cancellativity transfers backwards along injective semigroup homomorphisms. -/
lemma IsPowerCancellative.of_injective {S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (hf : Function.Injective f) (hT : IsPowerCancellative T) :
    IsPowerCancellative S := by
  intro x y d hxy
  apply hf
  apply isPowerCancellative_iff.mp hT (f x) (f y) d
  rw [← map_semigroupPow, ← map_semigroupPow, hxy]

/-- `Multiplicative ℕ` is power cancellative. -/
lemma isPowerCancellative_multiplicative_nat : IsPowerCancellative (Multiplicative ℕ) := by
  intro x y d hxy
  have h : semigroupPow (Multiplicative.ofAdd (Multiplicative.toAdd x)) d =
      semigroupPow (Multiplicative.ofAdd (Multiplicative.toAdd y)) d := hxy
  rw [semigroupPow_multiplicative, semigroupPow_multiplicative] at h
  have h' : (d : ℕ) * Multiplicative.toAdd x = (d : ℕ) * Multiplicative.toAdd y :=
    Multiplicative.ofAdd.injective h
  exact Multiplicative.toAdd.injective (Nat.eq_of_mul_eq_mul_left d.pos h')

/-- `Multiplicative ℕ+` is power cancellative. -/
lemma isPowerCancellative_multiplicative_pnat : IsPowerCancellative (Multiplicative ℕ+) := by
  intro x y d hxy
  have h : semigroupPow (Multiplicative.ofAdd (Multiplicative.toAdd x)) d =
      semigroupPow (Multiplicative.ofAdd (Multiplicative.toAdd y)) d := hxy
  rw [semigroupPow_multiplicative_pnat, semigroupPow_multiplicative_pnat] at h
  have h' := Multiplicative.ofAdd.injective h
  exact Multiplicative.toAdd.injective (mul_left_cancel h')

/-- Condition that every finite subset of `B ⊆ T` has only finitely many weak divisors in `T`
(`\label{d.fin_wk_div}` for `B = Set.range g`, and `\label{d.T_wk_div}` for `B = Set.univ`). -/
def HasFiniteWeakDivisorsOn (T : Type*) [Semigroup T] (B : Set T) : Prop :=
  ∀ A : Set T, A.Finite → A ⊆ B → (weakDivisors A).Finite

/-- Definitional equality for `HasFiniteWeakDivisorsOn`. -/
lemma hasFiniteWeakDivisorsOn_def (T : Type*) [Semigroup T] (B : Set T) :
    HasFiniteWeakDivisorsOn T B =
      ∀ A : Set T, A.Finite → A ⊆ B → (weakDivisors A).Finite := by
  unfold HasFiniteWeakDivisorsOn; rfl

lemma hasFiniteWeakDivisorsOn_iff {T : Type*} [Semigroup T] {B : Set T} :
    HasFiniteWeakDivisorsOn T B ↔
      ∀ A : Set T, A.Finite → A ⊆ B → (weakDivisors A).Finite := by
  unfold HasFiniteWeakDivisorsOn; rfl

lemma HasFiniteWeakDivisorsOn.mono {T : Type*} [Semigroup T] {B₁ B₂ : Set T}
    (h : HasFiniteWeakDivisorsOn T B₂) (hsub : B₁ ⊆ B₂) : HasFiniteWeakDivisorsOn T B₁ :=
  fun A hA hAB ↦ hasFiniteWeakDivisorsOn_iff.mp h A hA (hAB.trans hsub)

lemma HasFiniteWeakDivisorsOn.of_univ {T : Type*} [Semigroup T] (B : Set T)
    (h : HasFiniteWeakDivisorsOn T Set.univ) : HasFiniteWeakDivisorsOn T B :=
  h.mono (Set.subset_univ B)

/-- Condition that every element of `B ⊆ T` has only finitely many divisors in `T`
(weakened hypothesis of Corollary 3.1, `\label{C.varThm}`). -/
def HasFiniteDivisorsOn (T : Type*) [Semigroup T] (B : Set T) : Prop :=
  ∀ b ∈ B, (semigroupDivisors b).Finite

/-- Definitional equality for `HasFiniteDivisorsOn`. -/
lemma hasFiniteDivisorsOn_def (T : Type*) [Semigroup T] (B : Set T) :
    HasFiniteDivisorsOn T B = ∀ b ∈ B, (semigroupDivisors b).Finite := by
  unfold HasFiniteDivisorsOn; rfl

lemma hasFiniteDivisorsOn_iff {T : Type*} [Semigroup T] {B : Set T} :
    HasFiniteDivisorsOn T B ↔ ∀ b ∈ B, (semigroupDivisors b).Finite := by
  unfold HasFiniteDivisorsOn; rfl

/-- Condition `(1.4)` implies that every element of `B` has only finitely many divisors. -/
lemma HasFiniteWeakDivisorsOn.hasFiniteDivisorsOn {T : Type*} [Semigroup T] {B : Set T}
    (h : HasFiniteWeakDivisorsOn T B) : HasFiniteDivisorsOn T B := by
  intro b hb
  have hfin : (weakDivisors ({b} : Set T)).Finite :=
    hasFiniteWeakDivisorsOn_iff.mp h {b} (Set.finite_singleton b) (Set.singleton_subset_iff.mpr hb)
  exact hfin.subset (semigroupDivisors_subset_weakDivisors (Set.mem_singleton b))

/-- Condition `(3.3)` (`\label{d.ord_like_N}`): `T` admits a total ordering of order-type `ℕ`
making left and right multiplication strictly monotone. -/
def HasNatOrderedSemigroupStructure (T : Type*) [Semigroup T] : Prop :=
  ∃ (_ : LinearOrder T), Nonempty (T ≃o ℕ) ∧ MulLeftStrictMono T ∧ MulRightStrictMono T

/-- Definitional equality for `HasNatOrderedSemigroupStructure`. -/
lemma hasNatOrderedSemigroupStructure_def (T : Type*) [Semigroup T] :
    HasNatOrderedSemigroupStructure T =
      ∃ (_ : LinearOrder T), Nonempty (T ≃o ℕ) ∧ MulLeftStrictMono T ∧ MulRightStrictMono T := by
  unfold HasNatOrderedSemigroupStructure; rfl

lemma hasNatOrderedSemigroupStructure_iff {T : Type*} [Semigroup T] :
    HasNatOrderedSemigroupStructure T ↔
      ∃ (_ : LinearOrder T), Nonempty (T ≃o ℕ) ∧ MulLeftStrictMono T ∧ MulRightStrictMono T := by
  unfold HasNatOrderedSemigroupStructure; rfl

end Conditions

/-! ### Free Semigroup Helpers -/

section FreeSemigroupHelpers

/-- The nonempty list of letters occurring in a `FreeSemigroup` word. -/
def wordLetters {α : Type*} (w : FreeSemigroup α) : List α :=
  w.head :: w.tail

/-- Definitional equality for `wordLetters`. -/
lemma wordLetters_def {α : Type*} (w : FreeSemigroup α) :
    wordLetters w = w.head :: w.tail := by
  unfold wordLetters; rfl

@[simp]
lemma wordLetters_of {α : Type*} (a : α) : wordLetters (FreeSemigroup.of a) = [a] := by
  unfold wordLetters; rfl

@[simp]
lemma wordLetters_mul {α : Type*} (u v : FreeSemigroup α) :
    wordLetters (u * v) = wordLetters u ++ wordLetters v := by
  unfold wordLetters; rfl

lemma wordLetters_ne_nil {α : Type*} (w : FreeSemigroup α) : wordLetters w ≠ [] := by
  rw [wordLetters_def]
  exact List.cons_ne_nil _ _

@[simp]
lemma wordLetters_length {α : Type*} (w : FreeSemigroup α) :
    (wordLetters w).length = w.length := by
  rw [wordLetters_def]
  rfl

lemma wordLetters_injective {α : Type*} : Function.Injective (@wordLetters α) := by
  intro u v h
  rw [wordLetters_def, wordLetters_def] at h
  injection h with hh ht
  exact FreeSemigroup.ext hh ht

@[simp]
lemma wordLetters_map {α β : Type*} (f : α → β) (w : FreeSemigroup α) :
    wordLetters (FreeSemigroup.map f w) = (wordLetters w).map f := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a v _ ih =>
    rw [map_mul, wordLetters_mul, FreeSemigroup.map_of, wordLetters_of, ih, wordLetters_mul,
      wordLetters_of, List.map_append, List.map_cons, List.map_nil]

/-- Every letter appearing in a `FreeSemigroup` word evaluates to a divisor of the word's value. -/
lemma isSemigroupDivisor_lift_of_mem_wordLetters {α S : Type*} [Semigroup S] (f : α → S)
    (w : FreeSemigroup α) {a : α} (ha : a ∈ wordLetters w) :
    IsSemigroupDivisor (f a) (FreeSemigroup.lift f w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b =>
    simp only [wordLetters_of, List.mem_singleton] at ha
    subst ha
    simp
  | ih2 b v _ ih =>
    rw [wordLetters_mul, wordLetters_of, List.mem_append, List.mem_singleton] at ha
    rw [map_mul, FreeSemigroup.lift_of]
    rcases ha with rfl | hv
    · exact isSemigroupDivisor_mul_right _ _
    · exact (ih hv).mul_left _

/-- Two evaluations of a `FreeSemigroup` word agree if they agree on all letters in `w`. -/
lemma freeSemigroup_lift_eq_of_eq_on_wordLetters {α S : Type*} [Semigroup S] {f g : α → S}
    (w : FreeSemigroup α) (h : ∀ a ∈ wordLetters w, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b =>
    simp only [FreeSemigroup.lift_of]
    exact h b (by simp)
  | ih2 b v _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h b (by simp),
      ih (fun a ha ↦ h a (by simp [ha]))]

/-- Lifting `Subtype.val : X → S` is surjective whenever `X` generates `S`. -/
lemma freeSemigroup_lift_surjective_of_closure_eq_top {S : Type*} [Semigroup S] {X : Set S}
    (hX : Subsemigroup.closure X = ⊤) :
    Function.Surjective (FreeSemigroup.lift (Subtype.val : X → S)) := by
  intro s
  have hs : s ∈ Subsemigroup.closure X := hX.symm ▸ Subsemigroup.mem_top s
  refine Subsemigroup.closure_induction (p := fun y _ ↦ ∃ w, FreeSemigroup.lift Subtype.val w = y)
    (fun x hx ↦ ⟨FreeSemigroup.of ⟨x, hx⟩, by simp⟩)
    (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ * w₂, by simp [hw₁, hw₂]⟩) hs

end FreeSemigroupHelpers

end Papers.arxiv_2603_20628
