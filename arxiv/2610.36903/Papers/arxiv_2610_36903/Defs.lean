module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Panasenko, "The Kothe Radical
   in Novikov Algebras", arXiv:2610.36903, https://arxiv.org/abs/2610.36903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssociative.IdealQuotient
public import PaperLib.Algebra.NonAssociative.PrimeIdeal
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# Core Definitions, Radical Classes, and Novikov Identities for `arXiv:2610.36903`

Core non-associative algebra definitions, nilpotency/solvability classes, radical-theoretic
predicates, and Novikov associator identities for Alexander S. Panasenko's *The Köthe Radical in
Novikov Algebras* (`arXiv:2610.36903`), formalized under standard Lean axioms:

1. **Left-normed products and right powers** (`leftNormedWord`, `rpow`, `IsLeftNormedOfLen`):
   left-normed words $x_1 \dots x_n = x_1 R_{x_2} \dots R_{x_n}$, right powers $x^n$, tail
   permutation invariance in a left Novikov ring, and functorial preservation under non-unital
   algebra homomorphisms.
2. **Nilpotency, solvability, and radical classes** (`IsRNilpotent`, `IsRNil`,
   `IsRNilOfBoundedIndex`, `IsGeneratedBy`, `IsRightNilpotentWrt`, `IsWeaklyRightNilpotent`,
   `solvableEval`, `IsSolvableWrt`, `IsWeaklySolvable`, `IsNovikovRadicalClass`,
   `IsRadicalSemisimple`, `IsHereditaryNovikovRadical`, `weaklyRightNilpotentRadical`,
   `kotheRadical`, `weaklySolvableRadical`): Shirshov's local right nilpotency ($\mathcal{M}$),
   Shirshov's local solvability ($\mathcal{WS}$), r-nil algebras ($\mathcal{K}$), and radical /
   semisimple / hereditary classes in the variety of Novikov algebras.
3. **Novikov associator identities** (`associator_mul_right_left`, `associator_mul_right_mid`,
   `associator_leftNormedWord_mid`, `mul_leftNormedWord_eq_sub_sum`): the identities
   $(xt, y, z) = (x, yt, z) = (x, y, z)t$ and the Umirbaev–Zhelyabin expansion of
   $a (b x_1 \dots x_t)$.

## Main declarations

- `Papers.arxiv_2610_36903.leftNormedWord`, `Papers.arxiv_2610_36903.rpow`,
  `Papers.arxiv_2610_36903.IsLeftNormedOfLen`.
- `Papers.arxiv_2610_36903.IsRNilpotent`, `Papers.arxiv_2610_36903.IsRNil`,
  `Papers.arxiv_2610_36903.IsRNilOfBoundedIndex`, `Papers.arxiv_2610_36903.IsGeneratedBy`,
  `Papers.arxiv_2610_36903.IsRightNilpotentWrt`,
  `Papers.arxiv_2610_36903.IsWeaklyRightNilpotent`,
  `Papers.arxiv_2610_36903.solvableEval`, `Papers.arxiv_2610_36903.IsSolvableWrt`,
  `Papers.arxiv_2610_36903.IsWeaklySolvable`.
- `Papers.arxiv_2610_36903.IsNovikovRadicalClass`,
  `Papers.arxiv_2610_36903.IsRadicalSemisimple`,
  `Papers.arxiv_2610_36903.IsHereditaryNovikovRadical`,
  `Papers.arxiv_2610_36903.weaklyRightNilpotentRadical`,
  `Papers.arxiv_2610_36903.kotheRadical`,
  `Papers.arxiv_2610_36903.weaklySolvableRadical`.
- `Papers.arxiv_2610_36903.mul_leftNormedWord_eq_sub_sum`.

## Source correspondence

- `main__10_.tex` (`arXiv:2610.36903`, Section 2, Preliminaries;
  Section 3, eq. `\eqref{eq}`; Section 4, associator identity).

## Formalization Notes

None for Section 2 definitions and the identities in this file.
-/

public section

namespace Papers.arxiv_2610_36903

open PaperLib PaperLib.NonAssocIdeal

/-! ### 1. Left-normed products, right powers, and generator words -/

section Words

/-- Left-normed product $a x_1 \dots x_k = a R_{x_1} \dots R_{x_k}$ with explicit head `a` and
tail list `bs`. -/
def leftNormedWord {A : Type*} [Mul A] (a : A) (bs : List A) : A :=
  bs.foldl (· * ·) a

/-- Unfolding equation for `leftNormedWord`. -/
theorem leftNormedWord_def {A : Type*} [Mul A] (a : A) (bs : List A) :
    leftNormedWord a bs = bs.foldl (· * ·) a := by rfl

@[simp, grind =] theorem leftNormedWord_nil {A : Type*} [Mul A] (a : A) :
    leftNormedWord a [] = a := by rfl

@[simp, grind =] theorem leftNormedWord_cons {A : Type*} [Mul A] (a b : A) (bs : List A) :
    leftNormedWord a (b :: bs) = leftNormedWord (a * b) bs := by rfl

@[simp, grind =] theorem leftNormedWord_append {A : Type*} [Mul A] (a : A) (bs cs : List A) :
    leftNormedWord a (bs ++ cs) = leftNormedWord (leftNormedWord a bs) cs :=
  List.foldl_append

/-- Appending a singleton tail `[c]` multiplies `leftNormedWord a bs` on the right by `c`. -/
theorem leftNormedWord_concat {A : Type*} [Mul A] (a : A) (bs : List A) (c : A) :
    leftNormedWord a (bs ++ [c]) = leftNormedWord a bs * c := by
  simp [leftNormedWord_append]

@[simp] theorem leftNormedWord_zero {A : Type*} [NonUnitalNonAssocSemiring A] (bs : List A) :
    leftNormedWord (0 : A) bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Additivity of `leftNormedWord` in its head argument. -/
theorem leftNormedWord_add_left {A : Type*} [NonUnitalNonAssocSemiring A]
    (a₁ a₂ : A) (bs : List A) :
    leftNormedWord (a₁ + a₂) bs = leftNormedWord a₁ bs + leftNormedWord a₂ bs := by
  induction bs generalizing a₁ a₂ with
  | nil => rfl
  | cons b bs ih => simp [add_mul, ih]

/-- Scalar linearity of `leftNormedWord` in its head argument. -/
theorem leftNormedWord_smul_left {R A : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [IsScalarTower R A A] (r : R) (a : A) (bs : List A) :
    leftNormedWord (r • a) bs = r • leftNormedWord a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [smul_mul_assoc, ih]

/-- Negation linearity of `leftNormedWord` in its head argument. -/
theorem leftNormedWord_neg_left {A : Type*} [NonUnitalNonAssocRing A] (a : A) (bs : List A) :
    leftNormedWord (-a) bs = -leftNormedWord a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [neg_mul, ih]

/-- Subtraction linearity of `leftNormedWord` in its head argument. -/
theorem leftNormedWord_sub_left {A : Type*} [NonUnitalNonAssocRing A]
    (a₁ a₂ : A) (bs : List A) :
    leftNormedWord (a₁ - a₂) bs = leftNormedWord a₁ bs - leftNormedWord a₂ bs := by
  induction bs generalizing a₁ a₂ with
  | nil => rfl
  | cons b bs ih => simp [sub_mul, ih]

/-- List-sum linearity of `leftNormedWord` in its head argument. -/
theorem leftNormedWord_list_sum_left {A : Type*} [NonUnitalNonAssocSemiring A]
    (as : List A) (bs : List A) :
    leftNormedWord as.sum bs = (as.map (fun a ↦ leftNormedWord a bs)).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [leftNormedWord_add_left, ih]

/-- Finite-sum linearity of `leftNormedWord` in its head argument. -/
theorem leftNormedWord_sum_left {ι A : Type*} [NonUnitalNonAssocSemiring A]
    (s : Finset ι) (f : ι → A) (bs : List A) :
    leftNormedWord (∑ i ∈ s, f i) bs = ∑ i ∈ s, leftNormedWord (f i) bs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, leftNormedWord_add_left, ih]

/-- Non-unital algebra homomorphisms preserve `leftNormedWord`. -/
theorem map_leftNormedWord {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    (f : A →ₙₐ[R] B) (a : A) (bs : List A) :
    f (leftNormedWord a bs) = leftNormedWord (f a) (bs.map f) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [map_mul, ih]

/-- Iterated right multiplication by `x` agrees with `leftNormedWord` along `List.replicate k x`. -/
theorem leftNormedWord_eq_iterate_mulRight {A : Type*} [NonUnitalNonAssocSemiring A]
    (a x : A) (k : ℕ) :
    leftNormedWord a (List.replicate k x) = (AddMonoid.End.mulRight x ^ k) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, leftNormedWord_cons, ih, pow_succ]
    rfl

/-- Right-absorbing ideals absorb arbitrary `leftNormedWord` tails. -/
theorem leftNormedWord_mem_of_mem {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {I : NonAssocIdeal R A} {a : A} (ha : a ∈ I) (bs : List A) :
    leftNormedWord a bs ∈ I := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih => exact ih (I.mul_mem_right b ha)

/-- Additive subgroups closed under right multiplication by elements of `S` absorb `leftNormedWord`
tails from `S` on `AddSubgroup.closure` heads. -/
theorem leftNormedWord_mem_addSubgroup {A : Type*} [NonUnitalNonAssocRing A]
    (H : AddSubgroup A) {a : A} {bs : List A} (ha : a ∈ H)
    (hright : ∀ u ∈ H, ∀ b ∈ bs, u * b ∈ H) :
    leftNormedWord a bs ∈ H := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    exact ih (hright a ha b List.mem_cons_self)
      (fun u hu c hc ↦ hright u hu c (List.mem_cons_of_mem b hc))

/-- In any left Novikov ring, `leftNormedWord a bs` is invariant under arbitrary permutations of
the tail factors `bs`. -/
theorem leftNormedWord_perm {A : Type*} [LeftNovikovRing A] {a : A} {bs₁ bs₂ : List A}
    (h : bs₁.Perm bs₂) : leftNormedWord a bs₁ = leftNormedWord a bs₂ := by
  induction h generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih
  | swap x y _ => simp [LeftNovikovRing.mul_right_comm a y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Right powers $x^1 = x$, $x^{n+1} = x^n x$ in a non-associative algebra, guarded with `0` at
index `0`. -/
def rpow {A : Type*} [Zero A] [Mul A] (x : A) : ℕ → A
  | 0 => 0
  | 1 => x
  | n + 2 => rpow x (n + 1) * x

@[simp, grind =] theorem rpow_zero {A : Type*} [Zero A] [Mul A] (x : A) : rpow x 0 = 0 := by rfl

@[simp, grind =] theorem rpow_one {A : Type*} [Zero A] [Mul A] (x : A) : rpow x 1 = x := by rfl

@[simp, grind =] theorem rpow_succ_of_pos {A : Type*} [Zero A] [Mul A] (x : A) {n : ℕ}
    (hn : 0 < n) : rpow x (n + 1) = rpow x n * x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rfl

/-- Positive right powers `rpow x n` coincide with `leftNormedWord x (List.replicate (n - 1) x)`. -/
theorem rpow_eq_leftNormedWord {A : Type*} [Zero A] [Mul A] (x : A) {n : ℕ} (hn : 0 < n) :
    rpow x n = leftNormedWord x (List.replicate (n - 1) x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rpow_succ_of_pos x (Nat.succ_pos k), ih (Nat.succ_pos k), Nat.succ_sub_one,
      Nat.succ_sub_one, List.replicate_succ', leftNormedWord_concat]

/-- Right multiplication of `rpow x n` (`n > 0`) by `k` copies of `x` yields `rpow x (n + k)`. -/
theorem leftNormedWord_rpow_replicate {A : Type*} [Zero A] [Mul A] (x : A) {n : ℕ}
    (hn : 0 < n) (k : ℕ) :
    leftNormedWord (rpow x n) (List.replicate k x) = rpow x (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, leftNormedWord_cons, ← rpow_succ_of_pos x hn,
      ih (Nat.succ_pos n), Nat.succ_add]
    rfl

/-- Once `rpow x m = 0` for `m > 0`, all higher right powers `rpow x n` (`m ≤ n`) vanish. -/
theorem rpow_eq_zero_of_le {A : Type*} [NonUnitalNonAssocSemiring A] {x : A} {m n : ℕ}
    (hm : 0 < m) (hxm : rpow x m = 0) (hmn : m ≤ n) : rpow x n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← leftNormedWord_rpow_replicate x hm k, hxm, leftNormedWord_zero]

/-- Non-unital algebra homomorphisms preserve right powers `rpow`. -/
theorem map_rpow {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B] (f : A →ₙₐ[R] B) (x : A) (n : ℕ) :
    f (rpow x n) = rpow (f x) n := by
  rcases n with _ | n
  · simp [map_zero]
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [rpow_succ_of_pos x (Nat.succ_pos n), rpow_succ_of_pos (f x) (Nat.succ_pos n),
        map_mul, ih]

/-- Predicate asserting that `w` is a left-normed word $x_1 \dots x_n$ of length `n` (`n ≥ 1`)
with all factors in `F`. -/
def IsLeftNormedOfLen {A : Type*} [Mul A] (F : Set A) (n : ℕ) (w : A) : Prop :=
  ∃ (a : A) (bs : List A), a ∈ F ∧ (∀ b ∈ bs, b ∈ F) ∧ bs.length + 1 = n ∧ w = leftNormedWord a bs

/-- Unfolding equation for `IsLeftNormedOfLen`. -/
theorem isLeftNormedOfLen_def {A : Type*} [Mul A] (F : Set A) (n : ℕ) (w : A) :
    IsLeftNormedOfLen F n w =
      (∃ (a : A) (bs : List A),
        a ∈ F ∧ (∀ b ∈ bs, b ∈ F) ∧ bs.length + 1 = n ∧ w = leftNormedWord a bs) := by rfl

@[simp, grind =] theorem isLeftNormedOfLen_iff {A : Type*} [Mul A] (F : Set A) (n : ℕ) (w : A) :
    IsLeftNormedOfLen F n w ↔
      ∃ (a : A) (bs : List A),
        a ∈ F ∧ (∀ b ∈ bs, b ∈ F) ∧ bs.length + 1 = n ∧ w = leftNormedWord a bs := by rfl

/-- Any left-normed word has positive length. -/
theorem IsLeftNormedOfLen.pos {A : Type*} [Mul A] {F : Set A} {n : ℕ} {w : A}
    (h : IsLeftNormedOfLen F n w) : 0 < n := by
  rcases h with ⟨_, _, _, _, hlen, _⟩; omega

/-- Left-normed words over a singleton `{y}` are precisely positive right powers `rpow y n`. -/
theorem IsLeftNormedOfLen.singleton_iff {A : Type*} [Zero A] [Mul A] {y w : A} {n : ℕ} :
    IsLeftNormedOfLen ({y} : Set A) n w ↔ 0 < n ∧ w = rpow y n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, bs, ha, hbs, hlen, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    have hrep : bs = List.replicate (n - 1) y := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by omega, fun b hb ↦ by simpa [Set.mem_singleton_iff] using hbs b hb⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hrep, rpow_eq_leftNormedWord y (by omega)]
  · rintro ⟨hn, rfl⟩
    refine ⟨y, List.replicate (n - 1) y, rfl, fun b hb ↦ ?_, ?_, rpow_eq_leftNormedWord y hn⟩
    · simp [List.mem_replicate.mp hb]
    · simp only [List.length_replicate]; omega

/-- Non-unital algebra homomorphisms map left-normed words in `F` to left-normed words in `f '' F`
of the same length. -/
theorem IsLeftNormedOfLen.map {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    (f : A →ₙₐ[R] B) {F : Set A} {n : ℕ} {w : A} (h : IsLeftNormedOfLen F n w) :
    IsLeftNormedOfLen (f '' F) n (f w) := by
  rcases h with ⟨a, bs, ha, hbs, hlen, rfl⟩
  refine ⟨f a, bs.map f, ⟨a, ha, rfl⟩, fun y hy ↦ ?_, by simp [hlen], map_leftNormedWord f a bs⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact ⟨b, hbs b hb, rfl⟩

end Words

/-! ### 2. Nilpotency, solvability, and radical classes -/

section Classes

/-- An element `x` is r-nilpotent if $x^n = 0$ for some $n > 0$. -/
def IsRNilpotent {A : Type*} [Zero A] [Mul A] (x : A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ rpow x n = 0

/-- Unfolding equation for `IsRNilpotent`. -/
theorem isRNilpotent_def {A : Type*} [Zero A] [Mul A] (x : A) :
    IsRNilpotent x = (∃ n : ℕ, 0 < n ∧ rpow x n = 0) := by rfl

@[simp, grind =] theorem isRNilpotent_iff {A : Type*} [Zero A] [Mul A] (x : A) :
    IsRNilpotent x ↔ ∃ n : ℕ, 0 < n ∧ rpow x n = 0 := by rfl

/-- An algebra `A` is r-nil if all of its elements are r-nilpotent. -/
def IsRNil (A : Type*) [Zero A] [Mul A] : Prop :=
  ∀ x : A, IsRNilpotent x

/-- Unfolding equation for `IsRNil`. -/
theorem isRNil_def (A : Type*) [Zero A] [Mul A] : IsRNil A = (∀ x : A, IsRNilpotent x) := by rfl

@[simp, grind =] theorem isRNil_iff (A : Type*) [Zero A] [Mul A] :
    IsRNil A ↔ ∀ x : A, IsRNilpotent x := by rfl

/-- An algebra `A` is r-nil of bounded index `m` (`m > 0`) if $x^m = 0$ for all `x : A`. -/
def IsRNilOfBoundedIndex (A : Type*) [Zero A] [Mul A] (m : ℕ) : Prop :=
  0 < m ∧ ∀ x : A, rpow x m = 0

/-- Unfolding equation for `IsRNilOfBoundedIndex`. -/
theorem isRNilOfBoundedIndex_def (A : Type*) [Zero A] [Mul A] (m : ℕ) :
    IsRNilOfBoundedIndex A m = (0 < m ∧ ∀ x : A, rpow x m = 0) := by rfl

@[simp, grind =] theorem isRNilOfBoundedIndex_iff (A : Type*) [Zero A] [Mul A] (m : ℕ) :
    IsRNilOfBoundedIndex A m ↔ 0 < m ∧ ∀ x : A, rpow x m = 0 := by rfl

/-- Bounded-index r-nil algebras are r-nil. -/
theorem IsRNilOfBoundedIndex.isRNil {A : Type*} [Zero A] [Mul A] {m : ℕ}
    (h : IsRNilOfBoundedIndex A m) : IsRNil A :=
  fun x ↦ ⟨m, h.1, h.2 x⟩

/-- Surjective non-unital algebra homomorphisms preserve `IsRNil`. -/
theorem IsRNil.map_of_surjective {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    {f : A →ₙₐ[R] B} (hf : Function.Surjective f) (hA : IsRNil A) : IsRNil B := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n, hn, hxn⟩ := hA x
  exact ⟨n, hn, by rw [← map_rpow, hxn, map_zero]⟩

/-- Injective non-unital algebra homomorphisms reflect `IsRNil`. -/
theorem IsRNil.of_injective {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    {f : A →ₙₐ[R] B} (hf : Function.Injective f) (hB : IsRNil B) : IsRNil A := by
  intro x
  obtain ⟨n, hn, hxn⟩ := hB (f x)
  exact ⟨n, hn, hf (by rw [map_rpow, hxn, map_zero])⟩

/-- An algebra `A` is generated as a non-unital `R`-algebra by a finite set `F`. -/
def IsGeneratedBy (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (F : Finset A) : Prop :=
  NonUnitalAlgebra.adjoin R (F : Set A) = ⊤

/-- Unfolding equation for `IsGeneratedBy`. -/
theorem isGeneratedBy_def (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (F : Finset A) :
    IsGeneratedBy R F = (NonUnitalAlgebra.adjoin R (F : Set A) = ⊤) := by rfl

@[simp, grind =] theorem isGeneratedBy_iff (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (F : Finset A) : IsGeneratedBy R F ↔ NonUnitalAlgebra.adjoin R (F : Set A) = ⊤ := by rfl

/-- Right nilpotency of index `t` (`t > 0`) with respect to a finite subset `F`: every left-normed
product $x_1 \dots x_t$ of elements of `F` vanishes. -/
def IsRightNilpotentWrt {A : Type*} [Zero A] [Mul A] (F : Finset A) (t : ℕ) : Prop :=
  0 < t ∧ ∀ w : A, IsLeftNormedOfLen (F : Set A) t w → w = 0

/-- Unfolding equation for `IsRightNilpotentWrt`. -/
theorem isRightNilpotentWrt_def {A : Type*} [Zero A] [Mul A] (F : Finset A) (t : ℕ) :
    IsRightNilpotentWrt F t = (0 < t ∧ ∀ w : A, IsLeftNormedOfLen (F : Set A) t w → w = 0) := by
  rfl

@[simp, grind =] theorem isRightNilpotentWrt_iff {A : Type*} [Zero A] [Mul A]
    (F : Finset A) (t : ℕ) :
    IsRightNilpotentWrt F t ↔ 0 < t ∧ ∀ w : A, IsLeftNormedOfLen (F : Set A) t w → w = 0 := by
  rfl

/-- An algebra `A` is weakly right nilpotent (locally right nilpotent in the sense of Shirshov)
if every finite subset `F` generates a subalgebra right nilpotent with respect to `F`. -/
def IsWeaklyRightNilpotent (A : Type*) [Zero A] [Mul A] : Prop :=
  ∀ F : Finset A, ∃ t : ℕ, IsRightNilpotentWrt F t

/-- Unfolding equation for `IsWeaklyRightNilpotent`. -/
theorem isWeaklyRightNilpotent_def (A : Type*) [Zero A] [Mul A] :
    IsWeaklyRightNilpotent A = (∀ F : Finset A, ∃ t : ℕ, IsRightNilpotentWrt F t) := by rfl

@[simp, grind =] theorem isWeaklyRightNilpotent_iff (A : Type*) [Zero A] [Mul A] :
    IsWeaklyRightNilpotent A ↔ ∀ F : Finset A, ∃ t : ℕ, IsRightNilpotentWrt F t := by rfl

/-- Equivalence between `IsWeaklyRightNilpotent A` and right nilpotency of each finitely generated
subalgebra `NonUnitalAlgebra.adjoin R F` with respect to `F`. -/
theorem isWeaklyRightNilpotent_subalgebra_iff (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsWeaklyRightNilpotent A ↔
      ∀ F : Finset A, ∃ t : ℕ, 0 < t ∧
        ∀ w : NonUnitalAlgebra.adjoin R (F : Set A),
          IsLeftNormedOfLen {x : NonUnitalAlgebra.adjoin R (F : Set A) | x.1 ∈ F} t w →
            w = 0 := by
  refine ⟨fun h F ↦ ?_, fun h F ↦ ?_⟩
  · obtain ⟨t, ht, hnil⟩ := h F
    refine ⟨t, ht, fun w hw ↦ ?_⟩
    apply Subtype.ext
    refine hnil w.1 ?_
    rcases hw with ⟨a, bs, ha, hbs, hlen, rfl⟩
    refine ⟨a.1, bs.map Subtype.val, ha, fun b hb ↦ ?_, by simp [hlen], ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      exact hbs u hu
    · simpa using map_leftNormedWord
        (NonUnitalSubalgebraClass.subtype (NonUnitalAlgebra.adjoin R (F : Set A))) a bs
  · obtain ⟨t, ht, hnil⟩ := h F
    refine ⟨t, ht, fun w hw ↦ ?_⟩
    rcases hw with ⟨a, bs, ha, hbs, hlen, rfl⟩
    let S := NonUnitalAlgebra.adjoin R (F : Set A)
    let aS : S := ⟨a, NonUnitalAlgebra.subset_adjoin R ha⟩
    let bsS : List S := bs.pmap (fun b hb ↦ ⟨b, NonUnitalAlgebra.subset_adjoin R hb⟩) hbs
    have hval := congrArg Subtype.val <| hnil (leftNormedWord aS bsS)
      ⟨aS, bsS, ha, fun b hb ↦ ?_, by simpa [bsS] using hlen, rfl⟩
    · have hcoe : (leftNormedWord aS bsS).1 = leftNormedWord a bs := by
        have hmap : bsS.map Subtype.val = bs := by
          clear hval hlen
          induction bs with
          | nil => rfl
          | cons b bs ih =>
            simp [bsS, ih (fun x hx ↦ hbs x (List.mem_cons_of_mem b hx))]
        have hm := map_leftNormedWord (NonUnitalSubalgebraClass.subtype S) aS bsS
        simpa [aS, hmap] using hm
      exact hcoe.symm.trans hval
    · obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hb
      exact hbs y hy

/-- Non-associative solvable polynomial $S_n(x_1, \dots, x_{2^n})$ evaluated on
`Fin (2 ^ n) → A`. -/
def solvableEval {A : Type*} [Mul A] : (n : ℕ) → (Fin (2 ^ n) → A) → A
  | 0, f => f ⟨0, by simp⟩
  | n + 1, f =>
    solvableEval n (fun i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 (by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide))⟩) *
    solvableEval n (fun i ↦ f ⟨2 ^ n + i.1, by
      rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left i.2 _⟩)

@[simp, grind =] theorem solvableEval_zero {A : Type*} [Mul A] (f : Fin (2 ^ 0) → A) :
    solvableEval 0 f = f ⟨0, by simp⟩ := by rfl

@[simp, grind =] theorem solvableEval_succ {A : Type*} [Mul A] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → A) :
    solvableEval (n + 1) f =
      solvableEval n (fun i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 (by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide))⟩) *
      solvableEval n (fun i ↦ f ⟨2 ^ n + i.1, by
        rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left i.2 _⟩) := by rfl

/-- Non-unital algebra homomorphisms preserve `solvableEval`. -/
theorem map_solvableEval {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    (f : A →ₙₐ[R] B) (n : ℕ) (x : Fin (2 ^ n) → A) :
    f (solvableEval n x) = solvableEval n (fun i ↦ f (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [solvableEval_succ, map_mul, ih]

/-- Substitution law for solvable polynomials: $S_{a + b}$ is obtained by evaluating $S_b$ on
$2^b$ blocks of $S_a$. -/
theorem solvableEval_add {A : Type*} [Mul A] (a b : ℕ) (f : Fin (2 ^ (a + b)) → A) :
    solvableEval (a + b) f =
      solvableEval b (fun j ↦ solvableEval a (fun i ↦
        f ⟨j.1 * 2 ^ a + i.1, by
          calc
            j.1 * 2 ^ a + i.1 < j.1 * 2 ^ a + 2 ^ a := Nat.add_lt_add_left i.2 _
            _ = (j.1 + 1) * 2 ^ a := by ring
            _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ j.2
            _ = 2 ^ (a + b) := by rw [Nat.pow_add, Nat.mul_comm]⟩)) := by
  induction b generalizing a with
  | zero =>
    simp only [Nat.add_zero, solvableEval_zero, Nat.zero_mul, Nat.zero_add]
    rfl
  | succ b ih =>
    change solvableEval ((a + b) + 1) f = _
    rw [solvableEval_succ, solvableEval_succ]
    congr 1
    · rw [ih a]
    · rw [ih a]; congr 1; ext j; congr 1; ext i; congr 1; apply Fin.ext; dsimp
      rw [Nat.pow_add, Nat.add_mul, Nat.mul_comm (2 ^ a) (2 ^ b), Nat.add_assoc]

/-- Solvability of index `t` with respect to `F : Finset A`: every $S_t$ evaluation in `F`
is `0`. -/
def IsSolvableWrt {A : Type*} [Zero A] [Mul A] (F : Finset A) (t : ℕ) : Prop :=
  ∀ f : Fin (2 ^ t) → A, (∀ i, f i ∈ F) → solvableEval t f = 0

/-- Unfolding equation for `IsSolvableWrt`. -/
theorem isSolvableWrt_def {A : Type*} [Zero A] [Mul A] (F : Finset A) (t : ℕ) :
    IsSolvableWrt F t = (∀ f : Fin (2 ^ t) → A, (∀ i, f i ∈ F) → solvableEval t f = 0) := by rfl

@[simp, grind =] theorem isSolvableWrt_iff {A : Type*} [Zero A] [Mul A] (F : Finset A) (t : ℕ) :
    IsSolvableWrt F t ↔ ∀ f : Fin (2 ^ t) → A, (∀ i, f i ∈ F) → solvableEval t f = 0 := by rfl

/-- An algebra `A` is weakly solvable (locally solvable in the sense of Shirshov) if every finite
subset `F` generates a subalgebra solvable of some index `t` with respect to `F`. -/
def IsWeaklySolvable (A : Type*) [Zero A] [Mul A] : Prop :=
  ∀ F : Finset A, ∃ t : ℕ, IsSolvableWrt F t

/-- Unfolding equation for `IsWeaklySolvable`. -/
theorem isWeaklySolvable_def (A : Type*) [Zero A] [Mul A] :
    IsWeaklySolvable A = (∀ F : Finset A, ∃ t : ℕ, IsSolvableWrt F t) := by rfl

@[simp, grind =] theorem isWeaklySolvable_iff (A : Type*) [Zero A] [Mul A] :
    IsWeaklySolvable A ↔ ∀ F : Finset A, ∃ t : ℕ, IsSolvableWrt F t := by rfl

/-- Every abelian (zero-multiplication) ideal is weakly solvable of index `1`. -/
theorem isWeaklySolvable_of_isAbelian {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {I : NonAssocIdeal R A} (hI : I.IsAbelian) : IsWeaklySolvable ↥I := by
  intro F
  refine ⟨1, fun f _ ↦ ?_⟩
  rw [solvableEval_succ]
  exact Subtype.ext ((I.isAbelian_iff_mul_eq_zero.mp hI) _ (f _).2 _ (f _).2)

/-- Surjective non-unital algebra homomorphisms preserve `IsWeaklyRightNilpotent`. -/
theorem IsWeaklyRightNilpotent.map_of_surjective {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    {f : A →ₙₐ[R] B} (hf : Function.Surjective f) (hA : IsWeaklyRightNilpotent A) :
    IsWeaklyRightNilpotent B := by
  classical
  intro G
  choose g hg using hf
  obtain ⟨t, ht, hnil⟩ := hA (G.image g)
  refine ⟨t, ht, fun w hw ↦ ?_⟩
  rcases hw with ⟨a, bs, ha, hbs, hlen, rfl⟩
  have h0 : leftNormedWord (g a) (bs.map g) = 0 := by
    apply hnil
    refine ⟨g a, bs.map g, Finset.mem_image_of_mem g ha, fun b hb ↦ ?_, by simp [hlen], rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    exact Finset.mem_image_of_mem g (hbs u hu)
  have hmap := map_leftNormedWord f (g a) (bs.map g)
  rw [h0, map_zero, hg a, List.map_map] at hmap
  have hcomp : bs.map (f ∘ g) = bs := by
    simpa [Function.comp_def] using List.map_congr_left (fun x _ ↦ hg x)
  rw [hcomp] at hmap
  exact hmap.symm

/-- Injective non-unital algebra homomorphisms reflect `IsWeaklyRightNilpotent`. -/
theorem IsWeaklyRightNilpotent.of_injective {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    {f : A →ₙₐ[R] B} (hf : Function.Injective f) (hB : IsWeaklyRightNilpotent B) :
    IsWeaklyRightNilpotent A := by
  classical
  intro F
  obtain ⟨t, ht, hnil⟩ := hB (F.image f)
  refine ⟨t, ht, fun w hw ↦ ?_⟩
  apply hf
  rw [map_zero]
  refine hnil (f w) ?_
  rw [Finset.coe_image]
  exact hw.map f

/-- Surjective non-unital algebra homomorphisms preserve `IsWeaklySolvable`. -/
theorem IsWeaklySolvable.map_of_surjective {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    {f : A →ₙₐ[R] B} (hf : Function.Surjective f) (hA : IsWeaklySolvable A) :
    IsWeaklySolvable B := by
  classical
  intro G
  choose g hg using hf
  obtain ⟨t, hsol⟩ := hA (G.image g)
  refine ⟨t, fun φ hφ ↦ ?_⟩
  have h0 : solvableEval t (fun i ↦ g (φ i)) = 0 :=
    hsol (fun i ↦ g (φ i)) (fun i ↦ Finset.mem_image_of_mem g (hφ i))
  have hmap := map_solvableEval f t (fun i ↦ g (φ i))
  rw [h0, map_zero] at hmap
  have harg : (fun i ↦ f (g (φ i))) = φ := funext fun i ↦ hg (φ i)
  rw [harg] at hmap
  exact hmap.symm

/-- Injective non-unital algebra homomorphisms reflect `IsWeaklySolvable`. -/
theorem IsWeaklySolvable.of_injective {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    {f : A →ₙₐ[R] B} (hf : Function.Injective f) (hB : IsWeaklySolvable B) :
    IsWeaklySolvable A := by
  classical
  intro F
  obtain ⟨t, hsol⟩ := hB (F.image f)
  refine ⟨t, fun φ hφ ↦ ?_⟩
  apply hf
  rw [map_zero, map_solvableEval]
  exact hsol (fun i ↦ f (φ i)) (fun i ↦ Finset.mem_image_of_mem f (hφ i))

end Classes

/-! ### 3. Radical classes, semisimplicity, heredity, and named radicals -/

section Radicals

universe u v

/-- A subclass `P` of Novikov `R`-algebras in universe `u` is *radical* (Section 2) if:
(1) `P` is closed under surjective `R`-algebra homomorphisms;
(2) every Novikov `R`-algebra `A` possesses a `P`-ideal containing all `P`-ideals of `A`; and
(3) for that largest `P`-ideal `R(A)`, the quotient `A ⧸ R(A)` contains no nonzero `P`-ideals. -/
def IsNovikovRadicalClass (R : Type v) [CommRing R]
    (P : ∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A], Prop) : Prop :=
  (∀ {A B : Type u} [LeftNovikovRing A] [LeftNovikovAlgebra R A]
      [LeftNovikovRing B] [LeftNovikovAlgebra R B] (f : A →ₙₐ[R] B),
      Function.Surjective f → P A → P B) ∧
  (∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A],
    ∃ rad : NonAssocIdeal R A,
      P ↥rad ∧
      (∀ I : NonAssocIdeal R A, P ↥I → I ≤ rad) ∧
      (∀ J : NonAssocIdeal R (A ⧸ rad), P ↥J → J = ⊥))

/-- Unfolding equation for `IsNovikovRadicalClass`. -/
theorem isNovikovRadicalClass_def (R : Type v) [CommRing R]
    (P : ∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A], Prop) :
    IsNovikovRadicalClass R P =
      ((∀ {A B : Type u} [LeftNovikovRing A] [LeftNovikovAlgebra R A]
          [LeftNovikovRing B] [LeftNovikovAlgebra R B] (f : A →ₙₐ[R] B),
          Function.Surjective f → P A → P B) ∧
      (∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A],
        ∃ rad : NonAssocIdeal R A,
          P ↥rad ∧
          (∀ I : NonAssocIdeal R A, P ↥I → I ≤ rad) ∧
          (∀ J : NonAssocIdeal R (A ⧸ rad), P ↥J → J = ⊥))) := by rfl

/-- A Novikov `R`-algebra `A` is `P`-semisimple if it contains no nonzero `P`-ideals. -/
def IsRadicalSemisimple (R : Type v) [CommRing R]
    (P : ∀ (B : Type u) [LeftNovikovRing B] [LeftNovikovAlgebra R B], Prop)
    (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] : Prop :=
  ∀ I : NonAssocIdeal R A, P ↥I → I = ⊥

@[simp] theorem isRadicalSemisimple_iff (R : Type v) [CommRing R]
    (P : ∀ (B : Type u) [LeftNovikovRing B] [LeftNovikovAlgebra R B], Prop)
    (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    IsRadicalSemisimple R P A ↔ ∀ I : NonAssocIdeal R A, P ↥I → I = ⊥ := by rfl

/-- A radical operator `rad` on Novikov `R`-algebras is *hereditary* if
$\mathcal{R}(I) = I \cap \mathcal{R}(A)$ for every Novikov `R`-algebra `A` and ideal `I` of `A`. -/
def IsHereditaryNovikovRadical (R : Type v) [CommRing R]
    (rad : ∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A], NonAssocIdeal R A) :
    Prop :=
  ∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] (I : NonAssocIdeal R A),
    rad ↥I = (rad A).comap I.subtype

@[simp] theorem isHereditaryNovikovRadical_iff (R : Type v) [CommRing R]
    (rad : ∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A], NonAssocIdeal R A) :
    IsHereditaryNovikovRadical R rad ↔
      ∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra R A] (I : NonAssocIdeal R A),
        rad ↥I = (rad A).comap I.subtype := by rfl

/-- Sum $\mathcal{M}(A)$ of all weakly right nilpotent ideals of `A`. -/
def weaklyRightNilpotentRadical (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : NonAssocIdeal R A :=
  sSup {I : NonAssocIdeal R A | IsWeaklyRightNilpotent ↥I}

/-- Unfolding equation for `weaklyRightNilpotentRadical`. -/
theorem weaklyRightNilpotentRadical_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] :
    weaklyRightNilpotentRadical R A =
      sSup {I : NonAssocIdeal R A | IsWeaklyRightNilpotent ↥I} := by rfl

/-- Any weakly right nilpotent ideal of `A` is contained in `weaklyRightNilpotentRadical R A`. -/
theorem le_weaklyRightNilpotentRadical {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {I : NonAssocIdeal R A} (hI : IsWeaklyRightNilpotent ↥I) :
    I ≤ weaklyRightNilpotentRadical R A :=
  le_sSup hI

/-- Sum $\mathcal{K}(A)$ of all r-nil ideals of `A` (the Köthe / upper nil radical). -/
def kotheRadical (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    NonAssocIdeal R A :=
  sSup {I : NonAssocIdeal R A | IsRNil ↥I}

/-- Unfolding equation for `kotheRadical`. -/
theorem kotheRadical_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    kotheRadical R A = sSup {I : NonAssocIdeal R A | IsRNil ↥I} := by rfl

/-- Any r-nil ideal of `A` is contained in `kotheRadical R A`. -/
theorem le_kotheRadical {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {I : NonAssocIdeal R A} (hI : IsRNil ↥I) : I ≤ kotheRadical R A :=
  le_sSup hI

/-- Sum $\mathcal{WS}(A)$ of all weakly solvable ideals of `A`. -/
def weaklySolvableRadical (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    NonAssocIdeal R A :=
  sSup {I : NonAssocIdeal R A | IsWeaklySolvable ↥I}

/-- Unfolding equation for `weaklySolvableRadical`. -/
theorem weaklySolvableRadical_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] :
    weaklySolvableRadical R A = sSup {I : NonAssocIdeal R A | IsWeaklySolvable ↥I} := by rfl

/-- Any weakly solvable ideal of `A` is contained in `weaklySolvableRadical R A`. -/
theorem le_weaklySolvableRadical {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {I : NonAssocIdeal R A} (hI : IsWeaklySolvable ↥I) :
    I ≤ weaklySolvableRadical R A :=
  le_sSup hI

end Radicals

/-! ### 4. Core Novikov associator identities -/

section NovikovIdentities

open LeftPreLieRing

variable {A : Type*} [LeftNovikovRing A]

/-- Identity from [P2022]: $(xt, y, z) = (x, y, z) t$. -/
theorem associator_mul_right_left (x y z t : A) :
    associator (x * t) y z = associator x y z * t := by
  simp only [associator_apply, sub_mul]
  rw [LeftNovikovRing.mul_right_comm x t y, LeftNovikovRing.mul_right_comm (x * y) t z,
    LeftNovikovRing.mul_right_comm x t (y * z)]

/-- Identity from [P2022]: $(x, yt, z) = (x, y, z) t$. -/
theorem associator_mul_right_mid (x y z t : A) :
    associator x (y * t) z = associator x y z * t := by
  rw [assoc_symm x (y * t) z, associator_mul_right_left y x z t, assoc_symm y x z]

/-- Inductive form of `(x, b * x_1 ... x_k, z) = (x, b, z) * x_1 ... x_k`. -/
theorem associator_leftNormedWord_mid (x b z : A) (xs : List A) :
    associator x (leftNormedWord b xs) z = leftNormedWord (associator x b z) xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons y xs ih =>
    rw [leftNormedWord_cons, ih (b * y), associator_mul_right_mid, leftNormedWord_cons]

/-- Key identity `\eqref{eq}` (Umirbaev–Zhelyabin [UZ2021], Section 3):
$$a(b x_1 \dots x_t) = a b x_1 \dots x_t -
  \sum_{i=1}^t (a, b, x_i) x_1 \dots x_{i-1} x_{i+1} \dots x_t.$$ -/
theorem mul_leftNormedWord_eq_sub_sum (a b : A) (xs : List A) :
    a * leftNormedWord b xs =
      leftNormedWord (a * b) xs -
        ((List.finRange xs.length).map (fun i : Fin xs.length ↦
          leftNormedWord (associator a b xs[i.1]) (xs.eraseIdx i.1))).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [leftNormedWord_cons, ih (b * x)]
    have habx : a * (b * x) = (a * b) * x - associator a b x := by
      rw [associator_apply]; abel
    rw [habx, leftNormedWord_sub_left, ← leftNormedWord_cons]
    simp only [List.length_cons, List.finRange_succ, List.map_cons, Fin.val_zero,
      List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons, List.map_map, List.sum_cons]
    have hrest :
        (List.map
          ((fun i : Fin (xs.length + 1) ↦
            leftNormedWord (associator a b (x :: xs)[i.1]) ((x :: xs).eraseIdx i.1)) ∘ Fin.succ)
          (List.finRange xs.length)) =
        (List.map (fun i : Fin xs.length ↦
            leftNormedWord (associator a (b * x) xs[i.1]) (xs.eraseIdx i.1))
          (List.finRange xs.length)) := by
      refine List.map_congr_left (fun i _ ↦ ?_)
      simp only [Function.comp_apply, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, leftNormedWord_cons, associator_mul_right_mid]
    rw [hrest]
    abel

end NovikovIdentities

end Papers.arxiv_2610_36903
