module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Hylock, Matthew C. Lettington, Karl
   Michael Schmidt, "On c-polynomial factorisations", arXiv:2609.38567,
   https://arxiv.org/abs/2609.38567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic and Additive-Combinatorial Theory of $c$-Polynomials

This module develops the foundational theory of $c$-polynomials, $c$-factorisations,
$c$-irreducibility, additive sum systems, and ordered/unordered factorisation symmetry on
`Polynomial` and `Finset ℕ` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_38567.cPoly`, `Papers.arxiv_2609_38567.consecCPoly`: $C_A(x) =
  \sum_{a \in A} x^a$ and $C_{\langle n \rangle}(x) = \sum_{j < n} x^j$.
* `Papers.arxiv_2609_38567.IsCPoly`, `Papers.arxiv_2609_38567.IsNontrivialCPoly`: predicates
  for $c$-polynomials and non-trivial $c$-polynomials ($P \neq 0$ and $P \neq 1$).
* `Papers.arxiv_2609_38567.IsCFactorisation`, `Papers.arxiv_2609_38567.IsIndexedCFactorisation`,
  `Papers.arxiv_2609_38567.IsUnorderedCFactorisation`, `Papers.arxiv_2609_38567.IsCIrreducible`:
  list, indexed $m$-tuple, and multiset $c$-factorisations, and $c$-irreducibility.
* `Papers.arxiv_2609_38567.IsSumSystem`,
  `Papers.arxiv_2609_38567.isIndexedCFactorisation_consecCPoly_iff_isSumSystem`: $m$-part
  additive sum systems for $\{0, \dots, n - 1\}$ and equivalence with indexed $c$-factorisations.
* `Papers.arxiv_2609_38567.injective_of_isIndexedCFactorisation_consecCPoly`,
  `Papers.arxiv_2609_38567.equivPermProdUnorderedCFactorisation`,
  `Papers.arxiv_2609_38567.card_ordered_eq_factorial_mul_card_unordered_consecCPoly`: factor
  distinctness and the $m!$-to-$1$ ordered/unordered correspondence.
-/

public section

namespace Papers.arxiv_2609_38567

open Polynomial

/-- An $m$-tuple of finite subsets $A_0, \dots, A_{m - 1} \subseteq \mathbb{N}$ forms an $m$-part
additive sum system for $\{0, 1, \dots, n - 1\}$ if each $A_j$ is non-empty and distinct from
$\{0\}$ and every $k < n$ has a unique representation $k = \sum_j \alpha_j$ with $\alpha_j \in A_j$
while every such sum lies strictly below $n$. -/
def IsSumSystem {m : ℕ} (n : ℕ) (A : Fin m → Finset ℕ) : Prop :=
  (∀ j, (A j).Nonempty ∧ A j ≠ {0}) ∧
    Set.BijOn (fun α : Fin m → ℕ ↦ ∑ j, α j) {α | ∀ j, α j ∈ A j} {k | k < n}

lemma isSumSystem_def {m : ℕ} (n : ℕ) (A : Fin m → Finset ℕ) :
    IsSumSystem n A ↔ (∀ j, (A j).Nonempty ∧ A j ≠ {0}) ∧
      Set.BijOn (fun α : Fin m → ℕ ↦ ∑ j, α j) {α | ∀ j, α j ∈ A j} {k | k < n} := Iff.rfl
lemma IsSumSystem.nonempty {m n : ℕ} {A : Fin m → Finset ℕ} (h : IsSumSystem n A) (j : Fin m) :
    (A j).Nonempty := (h.1 j).1
lemma IsSumSystem.ne_singleton_zero {m n : ℕ} {A : Fin m → Finset ℕ} (h : IsSumSystem n A)
    (j : Fin m) : A j ≠ {0} := (h.1 j).2
lemma IsSumSystem.bijOn {m n : ℕ} {A : Fin m → Finset ℕ} (h : IsSumSystem n A) :
    Set.BijOn (fun α : Fin m → ℕ ↦ ∑ j, α j) {α | ∀ j, α j ∈ A j} {k | k < n} := h.2

section ExplicitSemiring

variable (R : Type*) [Semiring R]

/-- The $c$-polynomial $C_A(x) = \sum_{a \in A} x^a \in R[x]$ associated with `A : Finset ℕ`. -/
noncomputable def cPoly (A : Finset ℕ) : Polynomial R := ∑ a ∈ A, X ^ a

lemma cPoly_def (A : Finset ℕ) : cPoly R A = ∑ a ∈ A, X ^ a := by rfl
@[simp, grind =] lemma cPoly_empty : cPoly R ∅ = 0 := by simp [cPoly_def]
@[simp, grind =] lemma cPoly_singleton (a : ℕ) : cPoly R {a} = X ^ a := by simp [cPoly_def]
lemma cPoly_singleton_zero : cPoly R {0} = 1 := by simp

/-- The consecutive $c$-polynomial $C_{\langle n \rangle}(x) = \sum_{j = 0}^{n - 1} x^j$. -/
noncomputable def consecCPoly (n : ℕ) : Polynomial R := cPoly R (Finset.range n)

lemma consecCPoly_def (n : ℕ) : consecCPoly R n = cPoly R (Finset.range n) := by rfl
lemma consecCPoly_eq_sum (n : ℕ) : consecCPoly R n = ∑ j ∈ Finset.range n, X ^ j := by rfl
@[simp, grind =] lemma consecCPoly_zero : consecCPoly R 0 = 0 := by simp [consecCPoly_def]
@[simp, grind =] lemma consecCPoly_one : consecCPoly R 1 = 1 := by simp [consecCPoly_def]
lemma consecCPoly_two : consecCPoly R 2 = 1 + X := by
  rw [consecCPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
lemma consecCPoly_succ (n : ℕ) : consecCPoly R (n + 1) = consecCPoly R n + X ^ n := by
  rw [consecCPoly_eq_sum, Finset.sum_range_succ, consecCPoly_eq_sum]

end ExplicitSemiring

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

lemma cPoly_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) :
    cPoly R (insert a A) = X ^ a + cPoly R A := by simp [cPoly_def, Finset.sum_insert ha]
lemma cPoly_union_disjoint {A B : Finset ℕ} (h : Disjoint A B) :
    cPoly R (A ∪ B) = cPoly R A + cPoly R B := by simp [cPoly_def, Finset.sum_union h]
@[simp, grind =] lemma coeff_cPoly (A : Finset ℕ) (k : ℕ) :
    (cPoly R A).coeff k = if k ∈ A then 1 else 0 := by
  simp [cPoly_def, coeff_X_pow]
@[simp, grind =] lemma eval_cPoly (A : Finset ℕ) (x : R) :
    (cPoly R A).eval x = ∑ a ∈ A, x ^ a := by
  rw [cPoly_def, eval_finsetSum]; exact Finset.sum_congr rfl fun a _ ↦ eval_X_pow a
lemma eval_zero_cPoly (A : Finset ℕ) : (cPoly R A).eval 0 = if 0 ∈ A then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_cPoly]
@[grind =] lemma eval_one_cPoly (A : Finset ℕ) : (cPoly R A).eval 1 = A.card := by simp [eval_cPoly]
@[simp, grind =] lemma map_cPoly (f : R →+* S) (A : Finset ℕ) :
    (cPoly R A).map f = cPoly S A := by simp [cPoly_def, Polynomial.map_sum]

/-- A polynomial in `R[X]` is a $c$-polynomial if $P = C_A(x)$ for some `A : Finset ℕ`. -/
def IsCPoly (P : Polynomial R) : Prop := ∃ A : Finset ℕ, P = cPoly R A

lemma isCPoly_def (P : Polynomial R) : IsCPoly P ↔ ∃ A : Finset ℕ, P = cPoly R A := Iff.rfl
@[simp] lemma isCPoly_cPoly (A : Finset ℕ) : IsCPoly (cPoly R A) := ⟨A, rfl⟩
@[simp] lemma isCPoly_zero : IsCPoly (0 : Polynomial R) := ⟨∅, by simp⟩
@[simp] lemma isCPoly_one : IsCPoly (1 : Polynomial R) := ⟨{0}, by simp⟩
@[simp] lemma isCPoly_X_pow (a : ℕ) : IsCPoly (X ^ a : Polynomial R) := ⟨{a}, by simp⟩
@[simp] lemma isCPoly_X : IsCPoly (X : Polynomial R) := by simpa using isCPoly_X_pow (R := R) 1
lemma IsCPoly.eval_zero_eq_zero_or_one {P : Polynomial R} (hP : IsCPoly P) :
    P.eval 0 = 0 ∨ P.eval 0 = 1 := by
  rcases hP with ⟨A, rfl⟩; rw [eval_zero_cPoly]; split_ifs <;> simp
lemma IsCPoly.map {P : Polynomial R} (hP : IsCPoly P) (f : R →+* S) : IsCPoly (P.map f) := by
  rcases hP with ⟨A, rfl⟩; rw [map_cPoly]; exact isCPoly_cPoly A

/-- A polynomial is a non-trivial $c$-polynomial if it is a $c$-polynomial distinct from $0$ and
from the trivial constant $c$-polynomial $1 = C_{\{0\}}$. -/
def IsNontrivialCPoly (P : Polynomial R) : Prop := IsCPoly P ∧ P ≠ 0 ∧ P ≠ 1

lemma isNontrivialCPoly_def (P : Polynomial R) :
    IsNontrivialCPoly P ↔ IsCPoly P ∧ P ≠ 0 ∧ P ≠ 1 := Iff.rfl
lemma IsNontrivialCPoly.mk {P : Polynomial R} (hP : IsCPoly P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    IsNontrivialCPoly P := ⟨hP, h0, h1⟩
lemma IsNontrivialCPoly.isCPoly {P : Polynomial R} (hP : IsNontrivialCPoly P) : IsCPoly P := hP.1
lemma IsNontrivialCPoly.ne_zero {P : Polynomial R} (hP : IsNontrivialCPoly P) : P ≠ 0 := hP.2.1
lemma IsNontrivialCPoly.ne_one {P : Polynomial R} (hP : IsNontrivialCPoly P) : P ≠ 1 := hP.2.2
@[simp] lemma not_isNontrivialCPoly_zero : ¬ IsNontrivialCPoly (0 : Polynomial R) :=
  fun h ↦ h.ne_zero rfl
@[simp] lemma not_isNontrivialCPoly_one : ¬ IsNontrivialCPoly (1 : Polynomial R) :=
  fun h ↦ h.ne_one rfl

/-- A list `fs` is a $c$-factorisation of `P` if `P` is a $c$-polynomial, every element of `fs` is
a non-trivial $c$-polynomial, and `fs.prod = P`. -/
def IsCFactorisation (P : Polynomial R) (fs : List (Polynomial R)) : Prop :=
  IsCPoly P ∧ (∀ Q ∈ fs, IsNontrivialCPoly Q) ∧ fs.prod = P

lemma isCFactorisation_def (P : Polynomial R) (fs : List (Polynomial R)) :
    IsCFactorisation P fs ↔ IsCPoly P ∧ (∀ Q ∈ fs, IsNontrivialCPoly Q) ∧ fs.prod = P := Iff.rfl
lemma IsCFactorisation.isCPoly {P : Polynomial R} {fs : List (Polynomial R)}
    (h : IsCFactorisation P fs) : IsCPoly P := h.1
lemma IsCFactorisation.isNontrivialCPoly {P : Polynomial R} {fs : List (Polynomial R)}
    (h : IsCFactorisation P fs) {Q : Polynomial R} (hQ : Q ∈ fs) : IsNontrivialCPoly Q := h.2.1 Q hQ
lemma IsCFactorisation.prod_eq {P : Polynomial R} {fs : List (Polynomial R)}
    (h : IsCFactorisation P fs) : fs.prod = P := h.2.2

/-- A polynomial `P` is $c$-irreducible if it is a non-trivial $c$-polynomial and admits no
$c$-factorisation with two or more factors. -/
def IsCIrreducible (P : Polynomial R) : Prop :=
  IsNontrivialCPoly P ∧ ¬ ∃ fs : List (Polynomial R), 2 ≤ fs.length ∧ IsCFactorisation P fs

lemma isCIrreducible_def (P : Polynomial R) : IsCIrreducible P ↔
    IsNontrivialCPoly P ∧ ¬ ∃ fs : List (Polynomial R), 2 ≤ fs.length ∧ IsCFactorisation P fs :=
  Iff.rfl
lemma IsCIrreducible.isNontrivialCPoly {P : Polynomial R} (hP : IsCIrreducible P) :
    IsNontrivialCPoly P := hP.1
lemma IsCIrreducible.isCPoly {P : Polynomial R} (hP : IsCIrreducible P) : IsCPoly P := hP.1.1
lemma IsCIrreducible.not_exists_isCFactorisation {P : Polynomial R} (hP : IsCIrreducible P) :
    ¬ ∃ fs : List (Polynomial R), 2 ≤ fs.length ∧ IsCFactorisation P fs := hP.2
@[simp] lemma not_isCIrreducible_zero : ¬ IsCIrreducible (0 : Polynomial R) :=
  fun h ↦ not_isNontrivialCPoly_zero h.isNontrivialCPoly
@[simp] lemma not_isCIrreducible_one : ¬ IsCIrreducible (1 : Polynomial R) :=
  fun h ↦ not_isNontrivialCPoly_one h.isNontrivialCPoly

@[simp, grind =] lemma coeff_consecCPoly (n k : ℕ) :
    (consecCPoly R n).coeff k = if k < n then 1 else 0 := by simp [consecCPoly_def]
@[simp] lemma isCPoly_consecCPoly (n : ℕ) : IsCPoly (consecCPoly R n) :=
  isCPoly_cPoly (Finset.range n)
@[simp, grind =] lemma eval_consecCPoly (n : ℕ) (x : R) :
    (consecCPoly R n).eval x = ∑ j ∈ Finset.range n, x ^ j := by simp [consecCPoly_def]
@[grind =] lemma eval_one_consecCPoly (n : ℕ) : (consecCPoly R n).eval 1 = n := by
  simp [consecCPoly_def]

lemma eval_zero_consecCPoly {n : ℕ} (hn : 1 ≤ n) : (consecCPoly R n).eval 0 = 1 := by
  rw [consecCPoly_def, eval_zero_cPoly,
    ite_eq_left_iff.mpr (absurd (Finset.mem_range.mpr (by omega)))]

@[simp, grind =] lemma map_consecCPoly (f : R →+* S) (n : ℕ) :
    (consecCPoly R n).map f = consecCPoly S n := by simp [consecCPoly_def]

end Semiring

section SemiringNontrivial

variable {R : Type*} [Semiring R] [Nontrivial R]

@[simp, grind =] lemma support_cPoly (A : Finset ℕ) : (cPoly R A).support = A := by
  ext k; simp [mem_support_iff]

variable (R) in
/-- Over any nontrivial semiring, the map $A \mapsto C_A(x)$ is injective on `Finset ℕ`. -/
theorem cPoly_injective : Function.Injective (cPoly R) := fun A B h ↦ by
  rw [← support_cPoly (R := R) A, ← support_cPoly (R := R) B, h]

@[simp, grind =] lemma cPoly_inj {A B : Finset ℕ} : cPoly R A = cPoly R B ↔ A = B :=
  (cPoly_injective R).eq_iff
@[simp, grind =] lemma cPoly_eq_zero_iff {A : Finset ℕ} : cPoly R A = 0 ↔ A = ∅ := by
  rw [← cPoly_empty R, cPoly_inj]
@[simp, grind =] lemma cPoly_eq_one_iff {A : Finset ℕ} : cPoly R A = 1 ↔ A = {0} := by
  rw [← cPoly_singleton_zero R, cPoly_inj]

/-- Over a nontrivial semiring, a polynomial is a $c$-polynomial if and only if every coefficient
equals $0$ or $1$. -/
theorem isCPoly_iff_forall_coeff {P : Polynomial R} :
    IsCPoly P ↔ ∀ k, P.coeff k = 0 ∨ P.coeff k = 1 := by
  refine ⟨fun ⟨A, hA⟩ k ↦ by subst hA; rw [coeff_cPoly]; split_ifs <;> simp,
    fun h ↦ ⟨P.support, ?_⟩⟩
  ext k; rw [coeff_cPoly]; split_ifs with hk
  · exact (h k).resolve_left (mem_support_iff.mp hk)
  · simpa [mem_support_iff] using hk

lemma IsCPoly.cPoly_support {P : Polynomial R} (hP : IsCPoly P) : cPoly R P.support = P := by
  rcases hP with ⟨A, rfl⟩; rw [support_cPoly]

@[simp, grind =] lemma isNontrivialCPoly_cPoly_iff {A : Finset ℕ} :
    IsNontrivialCPoly (cPoly R A) ↔ A.Nonempty ∧ A ≠ {0} := by
  simp [IsNontrivialCPoly, Finset.nonempty_iff_ne_empty]

theorem isNontrivialCPoly_iff_exists_finset {P : Polynomial R} :
    IsNontrivialCPoly P ↔ ∃ A : Finset ℕ, A.Nonempty ∧ A ≠ {0} ∧ P = cPoly R A := by
  refine ⟨?_, fun ⟨A, hne, h0, h⟩ ↦ h ▸ isNontrivialCPoly_cPoly_iff.mpr ⟨hne, h0⟩⟩
  rintro ⟨⟨A, rfl⟩, h0, h1⟩
  exact ⟨A, Finset.nonempty_iff_ne_empty.mpr (by simpa using h0), by simpa using h1, rfl⟩

@[simp, grind =] lemma support_consecCPoly (n : ℕ) : (consecCPoly R n).support = Finset.range n :=
  by simp [consecCPoly_def]
@[simp, grind =] lemma consecCPoly_eq_zero_iff {n : ℕ} : consecCPoly R n = 0 ↔ n = 0 := by
  simp [consecCPoly_def]
@[simp, grind =] lemma consecCPoly_eq_one_iff {n : ℕ} : consecCPoly R n = 1 ↔ n = 1 := by
  rw [consecCPoly_def, cPoly_eq_one_iff]
  exact ⟨fun h ↦ by simpa using congrArg Finset.card h, fun h ↦ by subst h; rfl⟩
@[simp, grind =] lemma isNontrivialCPoly_consecCPoly_iff {n : ℕ} :
    IsNontrivialCPoly (consecCPoly R n) ↔ 1 < n := by
  simp only [IsNontrivialCPoly, isCPoly_consecCPoly, ne_eq, consecCPoly_eq_zero_iff,
    consecCPoly_eq_one_iff, true_and]; omega

end SemiringNontrivial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Indexed $m$-factor $c$-factorisations of a polynomial `P` over a commutative semiring. -/
def IsIndexedCFactorisation {m : ℕ} (P : Polynomial R) (F : Fin m → Polynomial R) : Prop :=
  IsCPoly P ∧ (∀ j, IsNontrivialCPoly (F j)) ∧ ∏ j, F j = P

lemma isIndexedCFactorisation_def {m : ℕ} (P : Polynomial R) (F : Fin m → Polynomial R) :
    IsIndexedCFactorisation P F ↔
      IsCPoly P ∧ (∀ j, IsNontrivialCPoly (F j)) ∧ ∏ j, F j = P := Iff.rfl
lemma IsIndexedCFactorisation.isCPoly {m : ℕ} {P : Polynomial R} {F : Fin m → Polynomial R}
    (h : IsIndexedCFactorisation P F) : IsCPoly P := h.1
lemma IsIndexedCFactorisation.isNontrivialCPoly {m : ℕ} {P : Polynomial R}
    {F : Fin m → Polynomial R} (h : IsIndexedCFactorisation P F) (j : Fin m) :
    IsNontrivialCPoly (F j) := h.2.1 j
lemma IsIndexedCFactorisation.prod_eq {m : ℕ} {P : Polynomial R} {F : Fin m → Polynomial R}
    (h : IsIndexedCFactorisation P F) : ∏ j, F j = P := h.2.2

@[simp] lemma isCFactorisation_ofFn_iff {m : ℕ} {P : Polynomial R} {F : Fin m → Polynomial R} :
    IsCFactorisation P (List.ofFn F) ↔ IsIndexedCFactorisation P F := by
  simp [IsCFactorisation, IsIndexedCFactorisation, List.prod_ofFn]

/-- Unordered multiset $c$-factorisations of a polynomial `P` over a commutative semiring. -/
def IsUnorderedCFactorisation (P : Polynomial R) (M : Multiset (Polynomial R)) : Prop :=
  IsCPoly P ∧ (∀ Q ∈ M, IsNontrivialCPoly Q) ∧ M.prod = P

lemma isUnorderedCFactorisation_def (P : Polynomial R) (M : Multiset (Polynomial R)) :
    IsUnorderedCFactorisation P M ↔
      IsCPoly P ∧ (∀ Q ∈ M, IsNontrivialCPoly Q) ∧ M.prod = P := Iff.rfl
lemma IsUnorderedCFactorisation.isCPoly {P : Polynomial R} {M : Multiset (Polynomial R)}
    (h : IsUnorderedCFactorisation P M) : IsCPoly P := h.1
lemma IsUnorderedCFactorisation.isNontrivialCPoly {P : Polynomial R} {M : Multiset (Polynomial R)}
    (h : IsUnorderedCFactorisation P M) {Q : Polynomial R} (hQ : Q ∈ M) :
    IsNontrivialCPoly Q := h.2.1 Q hQ
lemma IsUnorderedCFactorisation.prod_eq {P : Polynomial R} {M : Multiset (Polynomial R)}
    (h : IsUnorderedCFactorisation P M) : M.prod = P := h.2.2

@[simp] lemma isUnorderedCFactorisation_coe_iff {P : Polynomial R} {fs : List (Polynomial R)} :
    IsUnorderedCFactorisation P (fs : Multiset (Polynomial R)) ↔ IsCFactorisation P fs := by
  simp [IsUnorderedCFactorisation, IsCFactorisation]

lemma cPoly_comp_X_pow (A : Finset ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (cPoly R A).comp (X ^ a) = cPoly R (A.image (a * ·)) := by
  rw [cPoly_def, sum_comp, cPoly_def,
    Finset.sum_image fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left (by omega) hxy]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [X_pow_comp, ← pow_mul, mul_comm]

lemma expand_cPoly (A : Finset ℕ) {a : ℕ} (ha : 1 ≤ a) :
    expand R a (cPoly R A) = cPoly R (A.image (a * ·)) := by
  rw [expand_eq_comp_X_pow, cPoly_comp_X_pow A ha]

lemma cPoly_comp_X_pow_zero (A : Finset ℕ) :
    (cPoly R A).comp (X ^ 0) = (A.card : Polynomial R) := by
  rw [← expand_eq_comp_X_pow, expand_zero, eval_one_cPoly, C_eq_natCast]

lemma IsCPoly.comp_X_pow {P : Polynomial R} (hP : IsCPoly P) {a : ℕ} (ha : 1 ≤ a) :
    IsCPoly (P.comp (X ^ a)) := by
  rcases hP with ⟨A, rfl⟩; rw [cPoly_comp_X_pow A ha]; exact isCPoly_cPoly _

lemma consecCPoly_comp_X_pow_eq_cPoly (f : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (consecCPoly R f).comp (X ^ a) = cPoly R ((Finset.range f).image (a * ·)) :=
  cPoly_comp_X_pow (Finset.range f) ha
@[simp] lemma isCPoly_consecCPoly_comp_X_pow (f : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    IsCPoly ((consecCPoly R f).comp (X ^ a)) := (isCPoly_consecCPoly f).comp_X_pow ha
lemma consecCPoly_comp_X_pow_zero (f : ℕ) :
    (consecCPoly R f).comp (X ^ 0) = (f : Polynomial R) := by simp [consecCPoly_def]

/-- Euclidean block multiplication $C_{\langle f \rangle}(x) \cdot C_A(x^f) =
C_{\langle f \rangle + f A}(x)$ over any commutative semiring. -/
theorem consecCPoly_mul_cPoly_comp_X_pow (f : ℕ) (A : Finset ℕ) :
    consecCPoly R f * (cPoly R A).comp (X ^ f) =
      cPoly R ((Finset.range f ×ˢ A).image fun p ↦ p.1 + f * p.2) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [cPoly_def]
  rw [cPoly_def R ((Finset.range f ×ˢ A).image _), Finset.sum_image]
  · rw [consecCPoly_eq_sum, cPoly_def, sum_comp, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [X_pow_comp, ← pow_mul, ← pow_add]
  · rintro ⟨r₁, q₁⟩ h₁ ⟨r₂, q₂⟩ h₂ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have hmod := congrArg (· % f) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] at hmod
    subst hmod
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hf (Nat.add_left_cancel h))

/-- Multiplicative decomposition $C_{\langle f_1 f_2 \rangle}(x) =
C_{\langle f_1 \rangle}(x) \, C_{\langle f_2 \rangle}(x^{f_1})$. -/
theorem consecCPoly_mul (f₁ f₂ : ℕ) :
    consecCPoly R (f₁ * f₂) = consecCPoly R f₁ * (consecCPoly R f₂).comp (X ^ f₁) := by
  rcases Nat.eq_zero_or_pos f₁ with rfl | hf₁
  · simp
  rw [consecCPoly_def R f₂, consecCPoly_mul_cPoly_comp_X_pow, consecCPoly_def]
  congr 1; ext k
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  refine ⟨fun hk ↦ ⟨k % f₁, k / f₁, ⟨Nat.mod_lt k hf₁, Nat.div_lt_of_lt_mul hk⟩,
    (Nat.mod_add_div k f₁).trans (by ring)⟩, ?_⟩
  rintro ⟨r, q, ⟨hr, hq⟩, rfl⟩
  calc r + f₁ * q < f₁ + f₁ * q := by omega
    _ = f₁ * (q + 1) := by ring
    _ ≤ f₁ * f₂ := Nat.mul_le_mul_left f₁ hq

/-- Expanded multiplicative decomposition $C_{\langle f_1 f_2 \rangle}(x^a) =
C_{\langle f_1 \rangle}(x^a) \, C_{\langle f_2 \rangle}(x^{a f_1})$. -/
theorem consecCPoly_mul_comp_X_pow (f₁ f₂ a : ℕ) :
    (consecCPoly R (f₁ * f₂)).comp (X ^ a) =
      (consecCPoly R f₁).comp (X ^ a) * (consecCPoly R f₂).comp (X ^ (a * f₁)) := by
  rw [consecCPoly_mul, ← expand_eq_comp_X_pow, map_mul, expand_eq_comp_X_pow,
    ← expand_eq_comp_X_pow (p := f₁), ← expand_mul, expand_eq_comp_X_pow]

lemma isNontrivialCPoly_consecCPoly_comp_X_pow_iff [Nontrivial R] {f a : ℕ} (ha : 1 ≤ a) :
    IsNontrivialCPoly ((consecCPoly R f).comp (X ^ a)) ↔ 1 < f := by
  rw [consecCPoly_comp_X_pow_eq_cPoly f ha, isNontrivialCPoly_cPoly_iff]
  refine ⟨fun ⟨hne, h0⟩ ↦ ?_, fun hf ↦
    ⟨⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Nat.mul_zero a⟩⟩, fun h ↦ ?_⟩⟩
  · have hf0 : f ≠ 0 := by rintro rfl; simp at hne
    by_contra hf1; obtain rfl : f = 1 := by omega
    exact h0 (by simp)
  · have ha_mem : a ∈ ((Finset.range f).image (a * ·)) :=
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hf, Nat.mul_one a⟩
    rw [h, Finset.mem_singleton] at ha_mem; omega

attribute [simp, grind =] isNontrivialCPoly_consecCPoly_comp_X_pow_iff

end CommSemiring

/-- Geometric-sum identity $C_{\langle n \rangle}(x) (x - 1) = x^n - 1$. -/
theorem consecCPoly_mul_X_sub_one {R : Type*} [Ring R] (n : ℕ) :
    consecCPoly R n * (X - 1) = X ^ n - 1 := geom_sum_mul X n

/-- Geometric-sum identity $(x - 1) C_{\langle n \rangle}(x) = x^n - 1$. -/
theorem X_sub_one_mul_consecCPoly {R : Type*} [Ring R] (n : ℕ) :
    (X - 1) * consecCPoly R n = X ^ n - 1 := mul_geom_sum X n

section DomainRoots

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In an integral domain, any $z \neq 1$ is a root of $C_{\langle n \rangle}(x)$ if and only if
$z^n = 1$. -/
theorem eval_consecCPoly_eq_zero_iff_of_ne_one {n : ℕ} {z : R} (hz : z ≠ 1) :
    (consecCPoly R n).eval z = 0 ↔ z ^ n = 1 := by
  have h := congrArg (eval z) (consecCPoly_mul_X_sub_one (R := R) n)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at h
  rw [← mul_eq_zero_iff_right (sub_ne_zero.mpr hz), h, sub_eq_zero]

/-- In a characteristic-zero integral domain, for $n \ge 1$ the roots of $C_{\langle n \rangle}(x)$
are precisely the $n$-th roots of unity distinct from $1$. -/
theorem isRoot_consecCPoly_iff [CharZero R] {n : ℕ} (hn : 1 ≤ n) {z : R} :
    (consecCPoly R n).IsRoot z ↔ z ^ n = 1 ∧ z ≠ 1 := by
  rw [IsRoot.def]; by_cases hz : z = 1
  · subst hz; rw [eval_one_consecCPoly, Nat.cast_eq_zero]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd rfl h.2⟩
  · exact ⟨fun h ↦ ⟨(eval_consecCPoly_eq_zero_iff_of_ne_one hz).mp h, hz⟩,
      fun h ↦ (eval_consecCPoly_eq_zero_iff_of_ne_one hz).mpr h.1⟩

end DomainRoots

/-! ### Integer $c$-polynomials, subproducts, and additive sum systems -/

section IntCPoly

lemma IsCPoly.coeff_nonneg {P : Polynomial ℤ} (hP : IsCPoly P) (k : ℕ) : 0 ≤ P.coeff k := by
  rcases isCPoly_iff_forall_coeff.mp hP k with hk | hk <;> linarith
lemma IsCPoly.coeff_le_one {P : Polynomial ℤ} (hP : IsCPoly P) (k : ℕ) : P.coeff k ≤ 1 := by
  rcases isCPoly_iff_forall_coeff.mp hP k with hk | hk <;> linarith
lemma IsCPoly.eq_one_of_isUnit {P : Polynomial ℤ} (hP : IsCPoly P) (hu : IsUnit P) : P = 1 := by
  have hdeg := eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu)
  rcases isCPoly_iff_forall_coeff.mp hP 0 with h0 | h0
  · rw [h0, C_0] at hdeg; exact absurd hdeg hu.ne_zero
  · rw [h0, C_1] at hdeg; exact hdeg

private lemma coeff_list_prod_nonneg (fs : List (Polynomial ℤ))
    (hfs : ∀ Q ∈ fs, ∀ k, 0 ≤ Q.coeff k) : ∀ k, 0 ≤ fs.prod.coeff k := by
  induction fs with
  | nil => intro k; rw [List.prod_nil, coeff_one]; split_ifs <;> linarith
  | cons Q fs ih =>
    intro k; rw [List.prod_cons, coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hfs Q List.mem_cons_self p.1)
      (ih (fun R hR ↦ hfs R (List.mem_cons_of_mem Q hR)) p.2)

/-- If $A \cdot B \in \mathbb{Z}[x]$ is a $c$-polynomial, $A$ is a non-zero $c$-polynomial, and $B$
has non-negative coefficients, then $B$ is also a $c$-polynomial. -/
theorem isCPoly_of_mul_isCPoly_left {A B : Polynomial ℤ} (hAB : IsCPoly (A * B))
    (hA : IsCPoly A) (hA0 : A ≠ 0) (hB : ∀ k, 0 ≤ B.coeff k) : IsCPoly B := by
  obtain ⟨a, ha⟩ : A.support.Nonempty := support_nonempty.mpr hA0
  have ha_coeff : A.coeff a = 1 :=
    (isCPoly_iff_forall_coeff.mp hA a).resolve_left (mem_support_iff.mp ha)
  refine isCPoly_iff_forall_coeff.mpr fun k ↦ ?_
  have hle : B.coeff k ≤ (A * B).coeff (a + k) := by
    rw [coeff_mul]
    have hsingle := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ A.coeff p.1 * B.coeff p.2)
      (fun p _ ↦ mul_nonneg (hA.coeff_nonneg p.1) (hB p.2))
      (Finset.mem_antidiagonal.mpr rfl : (a, k) ∈ Finset.antidiagonal (a + k))
    dsimp only at hsingle; rwa [ha_coeff, one_mul] at hsingle
  have h1 : B.coeff k ≤ 1 := le_trans hle (hAB.coeff_le_one (a + k))
  have h0 : 0 ≤ B.coeff k := hB k
  omega

/-- If a product of two non-trivial $c$-polynomials in $\mathbb{Z}[x]$ is a $c$-polynomial, then
that product is itself a non-trivial $c$-polynomial. -/
theorem isNontrivialCPoly_mul_of_isCPoly {A B : Polynomial ℤ}
    (hA : IsNontrivialCPoly A) (hB : IsNontrivialCPoly B) (hAB : IsCPoly (A * B)) :
    IsNontrivialCPoly (A * B) :=
  ⟨hAB, mul_ne_zero hA.ne_zero hB.ne_zero,
    fun h1 ↦ hA.ne_one (hA.isCPoly.eq_one_of_isUnit (.of_mul_eq_one B h1))⟩

/-- Over $\mathbb{Z}[x]$, a polynomial is $c$-irreducible if and only if it is a non-trivial
$c$-polynomial that cannot be written as the product of two non-trivial $c$-polynomials. -/
theorem isCIrreducible_iff_not_exists_mul {P : Polynomial ℤ} :
    IsCIrreducible P ↔ IsNontrivialCPoly P ∧
      ¬ ∃ A B : Polynomial ℤ, IsNontrivialCPoly A ∧ IsNontrivialCPoly B ∧ P = A * B := by
  rw [isCIrreducible_def]
  refine and_congr_right fun hP ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨fs, hlen, _, hnt, hprod⟩
    rcases fs with _ | ⟨A, _ | ⟨B, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have hA : IsNontrivialCPoly A := hnt A List.mem_cons_self
      have hB : IsNontrivialCPoly B := hnt B (List.mem_cons_of_mem A List.mem_cons_self)
      have hrest_nt : ∀ Q ∈ B :: rest, IsNontrivialCPoly Q :=
        fun Q hQ ↦ hnt Q (List.mem_cons_of_mem A hQ)
      have hmul_eq : A * (B :: rest).prod = P := by simpa [List.prod_cons] using hprod
      have hrest_cpoly : IsCPoly (B :: rest).prod :=
        isCPoly_of_mul_isCPoly_left (hmul_eq.symm ▸ hP.isCPoly) hA.isCPoly hA.ne_zero
          (coeff_list_prod_nonneg (B :: rest) fun Q hQ ↦ (hrest_nt Q hQ).isCPoly.coeff_nonneg)
      refine ⟨A, (B :: rest).prod, hA, ⟨hrest_cpoly,
        List.prod_ne_zero fun h0 ↦ (hrest_nt 0 h0).ne_zero rfl, fun h1 ↦ ?_⟩, hmul_eq.symm⟩
      rw [List.prod_cons] at h1
      exact hB.ne_one (hB.isCPoly.eq_one_of_isUnit (.of_mul_eq_one rest.prod h1))
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨[A, B], by simp, hP.isCPoly, fun Q hQ ↦ ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;> assumption

/-- Explicit expansion of $\prod_j C_{A_j}(x)$ over `Fintype.piFinset A`. -/
theorem prod_cPoly_eq_sum_piFinset {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Fin m → Finset ℕ) :
    ∏ j, cPoly R (A j) = ∑ α ∈ Fintype.piFinset A, X ^ (∑ j, α j) := by
  simp only [cPoly_def]; rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_pow_eq_pow_sum Finset.univ α (X : Polynomial R)

/-- The $k$-th coefficient of $\prod_j C_{A_j}(x) \in \mathbb{Z}[x]$ counts tuples in
$\prod_j A_j$ whose entries sum to $k$. -/
theorem coeff_prod_cPoly {m : ℕ} (A : Fin m → Finset ℕ) (k : ℕ) :
    (∏ j, cPoly ℤ (A j)).coeff k =
      ((Fintype.piFinset A).filter fun α ↦ ∑ j, α j = k).card := by
  rw [prod_cPoly_eq_sum_piFinset, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole, eq_comm]

/-- Equivalence between polynomial factorisations $\prod_j C_{A_j}(x) = C_{\langle n \rangle}(x)$
over $\mathbb{Z}[x]$ and unique additive representation of $\{0, \dots, n - 1\}$. -/
theorem prod_cPoly_eq_consecCPoly_iff {m n : ℕ} {A : Fin m → Finset ℕ} :
    ∏ j, cPoly ℤ (A j) = consecCPoly ℤ n ↔
      Set.BijOn (fun α : Fin m → ℕ ↦ ∑ j, α j) {α | ∀ j, α j ∈ A j} {k | k < n} := by
  constructor
  · intro h
    have hcoeff : ∀ k, ((Fintype.piFinset A).filter fun α ↦ ∑ j, α j = k).card =
        if k < n then 1 else 0 := fun k ↦ by
      have hk := congrArg (fun P : Polynomial ℤ ↦ P.coeff k) h
      rw [coeff_prod_cPoly, coeff_consecCPoly] at hk
      split_ifs at hk ⊢ <;> exact_mod_cast hk
    have hlt_of_mem : ∀ α : Fin m → ℕ, (∀ j, α j ∈ A j) → ∑ j, α j < n := fun α hα ↦ by
      by_contra hkn
      have h0 := hcoeff (∑ j, α j)
      rw [ite_eq_right_iff.mpr (absurd · hkn), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at h0
      exact h0 (Fintype.mem_piFinset.mpr hα) rfl
    refine ⟨fun α hα ↦ hlt_of_mem α hα, fun α₁ hα₁ α₂ hα₂ hsum ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := hcoeff (∑ j, α₁ j)
      rw [ite_eq_left_iff.mpr (absurd (hlt_of_mem α₁ hα₁)), Finset.card_eq_one] at h1
      obtain ⟨β, hβ⟩ := h1
      have hm₁ : α₁ ∈ (Fintype.piFinset A).filter (fun α ↦ ∑ j, α j = ∑ j, α₁ j) :=
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hα₁, rfl⟩
      have hm₂ : α₂ ∈ (Fintype.piFinset A).filter (fun α ↦ ∑ j, α j = ∑ j, α₁ j) :=
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hα₂, hsum.symm⟩
      rw [hβ, Finset.mem_singleton] at hm₁ hm₂; exact hm₁.trans hm₂.symm
    · simp only [Set.mem_ofPred_eq] at hk
      have h1 := hcoeff k
      rw [ite_eq_left_iff.mpr (absurd hk), Finset.card_eq_one] at h1
      obtain ⟨α, hα⟩ := h1
      rcases Finset.mem_filter.mp (hα ▸ Finset.mem_singleton_self α) with ⟨hpi, hsum⟩
      exact ⟨α, Fintype.mem_piFinset.mp hpi, hsum⟩
  · rintro ⟨hmaps, hinj, hsurj⟩; ext k; rw [coeff_prod_cPoly, coeff_consecCPoly]
    split_ifs with hk
    · obtain ⟨α, hα, hsum⟩ := hsurj hk
      suffices (Fintype.piFinset A).filter (fun β ↦ ∑ j, β j = k) = {α} by simp [this]
      ext β; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hβ, hβk⟩ ↦ hinj hβ hα (hβk.trans hsum.symm), fun hβα ↦ hβα ▸ ⟨hα, hsum⟩⟩
    · suffices (Fintype.piFinset A).filter (fun β ↦ ∑ j, β j = k) = ∅ by simp [this]
      rw [Finset.filter_eq_empty_iff]
      exact fun β hβ hβk ↦ hk (hβk ▸ hmaps (Fintype.mem_piFinset.mp hβ))

/-- An indexed family $(C_{A_j})_{j < m}$ is an $m$-factor $c$-factorisation of
$C_{\langle n \rangle}(x)$ over $\mathbb{Z}$ if and only if $(A_j)_{j < m}$ is an $m$-part additive
sum system for $\{0, \dots, n - 1\}$. -/
theorem isIndexedCFactorisation_consecCPoly_iff_isSumSystem {m n : ℕ}
    {A : Fin m → Finset ℕ} :
    IsIndexedCFactorisation (consecCPoly ℤ n) (fun j ↦ cPoly ℤ (A j)) ↔ IsSumSystem n A := by
  simp [IsIndexedCFactorisation, IsSumSystem, prod_cPoly_eq_consecCPoly_iff]

/-- If $\prod_j C_{A_j}(x) = C_{\langle n \rangle}(x)$, then $\prod_j |A_j| = n$. -/
theorem prod_card_eq_of_prod_cPoly_eq_consecCPoly {m n : ℕ} {A : Fin m → Finset ℕ}
    (h : ∏ j, cPoly ℤ (A j) = consecCPoly ℤ n) : ∏ j, (A j).card = n := by
  have hev := congrArg (eval 1) h
  simp only [eval_prod, eval_one_cPoly, eval_one_consecCPoly] at hev; exact_mod_cast hev

/-- For $n \ge 1$, $\prod_j C_{A_j}(x) = C_{\langle n \rangle}(x)$ forces $0 \in A_j$ for all
$j$. -/
theorem zero_mem_of_prod_cPoly_eq_consecCPoly {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Finset ℕ} (h : ∏ j, cPoly ℤ (A j) = consecCPoly ℤ n) (j : Fin m) : 0 ∈ A j := by
  by_contra hj0
  have hev := congrArg (eval 0) h
  have hj_ev : (cPoly ℤ (A j)).eval 0 = 0 := by
    rw [eval_zero_cPoly, ite_eq_right_iff.mpr (absurd · hj0)]
  rw [eval_prod, eval_zero_consecCPoly hn, Finset.prod_eq_zero (Finset.mem_univ j) hj_ev] at hev
  omega

/-- Over $\mathbb{Z}[x]$, $\prod_j C_{A_j}(x) = 1$ holds if and only if every $A_j = \{0\}$. -/
@[simp]
theorem prod_cPoly_eq_one_iff {m : ℕ} {A : Fin m → Finset ℕ} :
    ∏ j, cPoly ℤ (A j) = 1 ↔ ∀ j, A j = {0} := by
  refine ⟨fun h j ↦ ?_, fun h ↦ by simp [h]⟩
  have hu : IsUnit (cPoly ℤ (A j)) :=
    isUnit_of_dvd_one ⟨∏ i ∈ Finset.univ.erase j, cPoly ℤ (A i), by
      rw [Finset.mul_prod_erase Finset.univ (fun i ↦ cPoly ℤ (A i)) (Finset.mem_univ j), h]⟩
  exact cPoly_eq_one_iff.mp ((isCPoly_cPoly (A j)).eq_one_of_isUnit hu)

/-! ### Pairwise distinctness of factors and $m!$-to-$1$ ordered/unordered bridge -/

/-- In any indexed $c$-factorisation $\prod_{j < m} F_j = C_{\langle n \rangle}(x)$ over
$\mathbb{Z}$, the factors $F_j$ are pairwise distinct (`Function.Injective F`). -/
theorem injective_of_isIndexedCFactorisation_consecCPoly {m n : ℕ}
    {F : Fin m → Polynomial ℤ} (hF : IsIndexedCFactorisation (consecCPoly ℤ n) F) :
    Function.Injective F := by
  intro i k hik; by_contra hne
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [consecCPoly_zero] at hF
    exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ (hF.2.1 j).ne_zero) hF.2.2
  · let B : Fin m → Finset ℕ := fun j ↦ (F j).support
    have hFB : ∀ j, cPoly ℤ (B j) = F j := fun j ↦ (hF.2.1 j).isCPoly.cPoly_support
    have hprod : ∏ j, cPoly ℤ (B j) = consecCPoly ℤ n := by simpa [hFB] using hF.2.2
    have h0B : ∀ j, 0 ∈ B j := zero_mem_of_prod_cPoly_eq_consecCPoly hn_pos hprod
    have hBi_nt : B i ≠ {0} := fun h0 ↦
      (hF.2.1 i).ne_one (by rw [← hFB i, h0, cPoly_singleton_zero])
    obtain ⟨a, haBi, ha0⟩ : ∃ a ∈ B i, a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hBi_nt (Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.mpr (hall x hx),
        fun hx ↦ Finset.mem_singleton.mp hx ▸ h0B i⟩)
    have haBk : a ∈ B k := by change a ∈ (F k).support; rw [← hik]; exact haBi
    classical
    let α₁ : Fin m → ℕ := Function.update 0 i a
    let α₂ : Fin m → ℕ := Function.update 0 k a
    have hbij := prod_cPoly_eq_consecCPoly_iff.mp hprod
    have hα₁_mem : ∀ j, α₁ j ∈ B j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [α₁] using haBi
      · simpa [α₁, hj] using h0B j
    have hα₂_mem : ∀ j, α₂ j ∈ B j := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa [α₂] using haBk
      · simpa [α₂, hj] using h0B j
    have hsum_eq : ∑ j, α₁ j = ∑ j, α₂ j := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [α₁, hj]),
        Fintype.sum_eq_single k (fun j hj ↦ by simp [α₂, hj])]; simp [α₁, α₂]
    have hi_val := congrFun (hbij.2.1 hα₁_mem hα₂_mem hsum_eq) i
    simp only [α₁, α₂, Function.update_self, Function.update_of_ne hne, Pi.zero_apply] at hi_val
    exact ha0 hi_val

/-- Every list $c$-factorisation of $C_{\langle n \rangle}(x)$ over $\mathbb{Z}$ is
duplicate-free. -/
theorem nodup_of_isCFactorisation_consecCPoly {n : ℕ} {fs : List (Polynomial ℤ)}
    (hfs : IsCFactorisation (consecCPoly ℤ n) fs) : fs.Nodup := by
  have hfn : IsIndexedCFactorisation (consecCPoly ℤ n) fs.get := by
    rwa [← isCFactorisation_ofFn_iff, List.ofFn_get]
  exact List.nodup_iff_injective_get.mpr (injective_of_isIndexedCFactorisation_consecCPoly hfn)

/-- Every unordered multiset $c$-factorisation of $C_{\langle n \rangle}(x)$ over $\mathbb{Z}$ is
duplicate-free. -/
theorem nodup_of_isUnorderedCFactorisation_consecCPoly {n : ℕ} {M : Multiset (Polynomial ℤ)}
    (hM : IsUnorderedCFactorisation (consecCPoly ℤ n) M) : M.Nodup :=
  Quotient.inductionOn M (fun _ h ↦ Multiset.coe_nodup.mpr
    (nodup_of_isCFactorisation_consecCPoly (isUnorderedCFactorisation_coe_iff.mp h))) hM

/-- Equivalence between unordered multiset $m$-factor $c$-factorisations of $C_{\langle n \rangle}$
and cardinality-$m$ `Finset` $c$-factorisations of $C_{\langle n \rangle}$. -/
noncomputable def equivFinsetUnorderedCFactorisation (m n : ℕ) :
    {M : Multiset (Polynomial ℤ) //
      Multiset.card M = m ∧ IsUnorderedCFactorisation (consecCPoly ℤ n) M} ≃
    {S : Finset (Polynomial ℤ) //
      S.card = m ∧ (∀ Q ∈ S, IsNontrivialCPoly Q) ∧ ∏ Q ∈ S, Q = consecCPoly ℤ n} where
  toFun x := by
    classical
    have hnodup := nodup_of_isUnorderedCFactorisation_consecCPoly x.2.2
    exact ⟨x.1.toFinset, by rw [Multiset.toFinset_card_of_nodup hnodup, x.2.1],
      fun Q hQ ↦ x.2.2.2.1 Q (Multiset.mem_toFinset.mp hQ), by
        change x.1.toFinset.prod id = consecCPoly ℤ n
        rw [← Finset.prod_val, Multiset.toFinset_val, hnodup.dedup, x.2.2.2.2]⟩
  invFun y := ⟨y.1.val, y.2.1, isCPoly_consecCPoly n, y.2.2.1, by
    rw [Finset.prod_val]; exact y.2.2.2⟩
  left_inv x := by
    classical ext1
    exact Multiset.dedup_eq_self.mpr (nodup_of_isUnorderedCFactorisation_consecCPoly x.2.2)
  right_inv y := by classical ext1; exact Finset.val_toFinset y.1

@[simp] lemma equivFinsetUnorderedCFactorisation_symm_apply_coe (m n : ℕ)
    (y : {S : Finset (Polynomial ℤ) //
      S.card = m ∧ (∀ Q ∈ S, IsNontrivialCPoly Q) ∧ ∏ Q ∈ S, Q = consecCPoly ℤ n}) :
    ((equivFinsetUnorderedCFactorisation m n).symm y).1 = y.1.val := by rfl
@[simp] lemma val_equivFinsetUnorderedCFactorisation_apply_coe (m n : ℕ)
    (x : {M : Multiset (Polynomial ℤ) //
      Multiset.card M = m ∧ IsUnorderedCFactorisation (consecCPoly ℤ n) M}) :
    (equivFinsetUnorderedCFactorisation m n x).1.val = x.1 :=
  congrArg Subtype.val ((equivFinsetUnorderedCFactorisation m n).symm_apply_apply x)

/-- Canonical $m!$-to-$1$ equivalence identifying ordered $m$-factor $c$-factorisations of
$C_{\langle n \rangle}(x)$ with pairs of a permutation $\sigma \in S_m$ and an unordered $m$-factor
$c$-factorisation of $C_{\langle n \rangle}(x)$. -/
noncomputable def equivPermProdUnorderedCFactorisation (m n : ℕ) :
    Equiv.Perm (Fin m) ×
      {M : Multiset (Polynomial ℤ) //
        Multiset.card M = m ∧ IsUnorderedCFactorisation (consecCPoly ℤ n) M} ≃
    {F : Fin m → Polynomial ℤ // IsIndexedCFactorisation (consecCPoly ℤ n) F} := by
  classical
  refine (Equiv.prodCongr (Equiv.refl _) (equivFinsetUnorderedCFactorisation m n)).trans ?_
  let FinsetCFact :=
    {S : Finset (Polynomial ℤ) //
      S.card = m ∧ (∀ Q ∈ S, IsNontrivialCPoly Q) ∧ ∏ Q ∈ S, Q = consecCPoly ℤ n}
  let baseEquiv (u : FinsetCFact) : Fin m ≃ u.1 :=
    (Fintype.equivFinOfCardEq (by simp [u.2.1])).symm
  let ofOrd (x : {F : Fin m → Polynomial ℤ // IsIndexedCFactorisation (consecCPoly ℤ n) F}) :
      FinsetCFact :=
    let hinj := injective_of_isIndexedCFactorisation_consecCPoly x.2
    ⟨Finset.univ.image x.1, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin],
      fun Q hQ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact x.2.2.1 i,
      by rw [Finset.prod_image (fun i _ j _ hij ↦ hinj hij), x.2.2.2]⟩
  let ordEquiv (x : {F : Fin m → Polynomial ℤ // IsIndexedCFactorisation (consecCPoly ℤ n) F}) :
      Fin m ≃ (ofOrd x).1 :=
    Equiv.ofBijective (fun i ↦ ⟨x.1 i, Finset.mem_image_of_mem x.1 (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ injective_of_isIndexedCFactorisation_consecCPoly x.2 (congrArg Subtype.val h),
        fun ⟨Q, hQ⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨i, rfl⟩⟩
  let toOrd (p : Equiv.Perm (Fin m) × FinsetCFact) :
      {F : Fin m → Polynomial ℤ // IsIndexedCFactorisation (consecCPoly ℤ n) F} :=
    ⟨fun i ↦ (baseEquiv p.2 (p.1 i)).1, isCPoly_consecCPoly n,
      fun i ↦ p.2.2.2.1 _ (baseEquiv p.2 (p.1 i)).2, by
        calc ∏ i : Fin m, (baseEquiv p.2 (p.1 i)).1
            = ∏ x : p.2.1, x.1 := (p.1.trans (baseEquiv p.2)).prod_comp Subtype.val
          _ = ∏ Q ∈ p.2.1, Q := Finset.prod_coe_sort p.2.1 id
          _ = consecCPoly ℤ n := p.2.2.2.2⟩
  have htrans : ∀ (u₁ u₂ : FinsetCFact) (hu : u₁ = u₂) (e : Fin m ≃ u₁.1)
      (σ : Equiv.Perm (Fin m)) (i : Fin m),
      (e i).1 = (baseEquiv u₂ (σ i)).1 → (e.trans (baseEquiv u₁).symm) i = σ i := by
    intro u₁ u₂ hu e σ i hval; cases hu
    exact (baseEquiv u₁).symm_apply_eq.mpr (Subtype.ext hval)
  refine
    { toFun := toOrd
      invFun := fun x ↦ (ordEquiv x |>.trans (baseEquiv (ofOrd x)).symm, ofOrd x)
      left_inv := fun ⟨σ, u⟩ ↦ ?_
      right_inv := fun x ↦ ?_ }
  · have hu : ofOrd (toOrd (σ, u)) = u := Subtype.ext (by
      ext Q; simp only [ofOrd, toOrd, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (baseEquiv u (σ i)).2,
        fun hQ ↦ ⟨σ.symm ((baseEquiv u).symm ⟨Q, hQ⟩), by simp⟩⟩)
    exact Prod.ext (Equiv.ext fun i ↦ htrans (ofOrd (toOrd (σ, u))) u hu
      (ordEquiv (toOrd (σ, u))) σ i rfl) hu
  · ext1; funext i
    change (baseEquiv (ofOrd x) ((baseEquiv (ofOrd x)).symm (ordEquiv x i))).1 = x.1 i
    rw [(baseEquiv (ofOrd x)).apply_symm_apply]; rfl

@[simp]
lemma snd_equivPermProdUnorderedCFactorisation_symm_coe (m n : ℕ)
    (x : {F : Fin m → Polynomial ℤ // IsIndexedCFactorisation (consecCPoly ℤ n) F}) :
    ((equivPermProdUnorderedCFactorisation m n).symm x).2.1 = Finset.univ.val.map x.1 := by
  classical
  have hinj := injective_of_isIndexedCFactorisation_consecCPoly x.2
  change (Finset.univ.image x.1).val = Finset.univ.val.map x.1
  exact Finset.image_val_of_injOn fun i _ j _ hij ↦ hinj hij

/-- The number of ordered $m$-factor $c$-factorisations of $C_{\langle n \rangle}(x)$ equals $m!$
times the number of unordered $m$-factor $c$-factorisations of $C_{\langle n \rangle}(x)$. -/
theorem card_ordered_eq_factorial_mul_card_unordered_consecCPoly (m n : ℕ) :
    Nat.card {F : Fin m → Polynomial ℤ // IsIndexedCFactorisation (consecCPoly ℤ n) F} =
      m.factorial *
        Nat.card {M : Multiset (Polynomial ℤ) //
          Multiset.card M = m ∧ IsUnorderedCFactorisation (consecCPoly ℤ n) M} := by
  rw [Nat.card_congr (equivPermProdUnorderedCFactorisation m n).symm, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm, Fintype.card_fin]

end IntCPoly

end Papers.arxiv_2609_38567
