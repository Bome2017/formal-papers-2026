module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazali Abdalla Fadul, "A Criterion for
   classifying Elliptic curve that are unsolvable in the set integers", arXiv:2609.22344 (v1),
   https://arxiv.org/abs/2609.22344v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2609_22344.ElementaryCriteria

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Integer Point Obstructions for General and Specialized Cubic Curves

This module formalizes Sections 3 and 4 ("The Elliptic Curve in $\mathbb{Z}^+$" and
"Special Cases of Elliptic Curves") of Shazali Abdalla Fadul, *A Criterion for classifying
Elliptic curves that are unsolvable in the set integers $\mathbb{Z}^+$* (`arXiv:2609.22344v1`).

## Main declarations

- `Papers.arxiv_2609_22344.IsPosIntCubicPoint`,
  `Papers.arxiv_2609_22344.posIntCubicPoints`: positive integer points $(x, y)$ with
  $x > 1$ and $y \ge 1$ on the cubic curve $E : y^2 = A x^3 + B x^2 + C x + D$.
- `Papers.arxiv_2609_22344.not_mem_posIntCubicPoints_of_sq_add_sq_ne`: algebraic link between
  $E(\mathbb{Z}^+)$ and $y^2 + k^2 = (x + 1) f(x)$ when $k^2 = A - B + C - D$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty`: the main criterion showing
  $E(\mathbb{Z}^+) = \emptyset$ under $-3A + C \equiv -1 \pmod 4$, $A - B + C \equiv -1 \pmod 4$,
  and $k^2 = A - B + C - D$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_monic_eq_empty`: specialization to $A = 1$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_shortWeierstrass_eq_empty`: specialization to
  $A = 1, B = 0$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_shortWeierstrass_fourMulAddTwo_eq_empty`:
  specialization to $A = 1, B = 0, C = 4t + 2$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_unitDiscriminantParam_eq_empty`: specialization to
  $k = 1$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_primeSqParam_eq_empty`: specialization to $k = p$
  for a prime $p \equiv 1 \pmod 4$.

## Source correspondence

- `main__2_.tex` (`\label{thm4}`, lines 257–266):
  `Papers.arxiv_2609_22344.not_mem_posIntCubicPoints_of_sq_add_sq_ne`.
- `main__2_.tex` (`\label{thm5}`, lines 299–305):
  `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty`.
- `main__2_.tex` (`\label{thm6}`, lines 331–337):
  `Papers.arxiv_2609_22344.posIntCubicPoints_monic_eq_empty`.
- `main__2_.tex` (`\label{thm7}`, lines 342–348):
  `Papers.arxiv_2609_22344.posIntCubicPoints_shortWeierstrass_eq_empty`.
- `main__2_.tex` (`\label{lem1}`, lines 353–359):
  `Papers.arxiv_2609_22344.posIntCubicPoints_shortWeierstrass_fourMulAddTwo_eq_empty`.
- `main__2_.tex` (`\label{thm8}`, lines 364–370):
  `Papers.arxiv_2609_22344.posIntCubicPoints_unitDiscriminantParam_eq_empty`.
- `main__2_.tex` (`\label{lem2}`, lines 375–381):
  `Papers.arxiv_2609_22344.posIntCubicPoints_primeSqParam_eq_empty`.

## Formalization Notes

- None in mathematical content; the prose phrase "and $E(\mathbb{Z}^+)$ has positive integer
  points" in `\label{thm4}`–`\label{thm8}` and `\label{lem1}`–`\label{lem2}` introduces the
  notation $E(\mathbb{Z}^+)$ for the set of positive integer solutions $(x, y)$ with $x > 1$ and
  $y \ge 1$ rather than imposing a nonemptiness hypothesis.
-/

public section

namespace Papers.arxiv_2609_22344

/-! ### Positive integer point locus $E(\mathbb{Z}^+)$ -/

/-- A pair $(x, y) \in \mathbb{Z}^2$ is a positive integer point (with $x > 1, y \ge 1$) on the
cubic curve $E : y^2 = A x^3 + B x^2 + C x + D$. -/
def IsPosIntCubicPoint (A B C D x y : ℤ) : Prop :=
  1 < x ∧ 1 ≤ y ∧ y ^ 2 = A * x ^ 3 + B * x ^ 2 + C * x + D

/-- Definitional unfolding of `IsPosIntCubicPoint`. -/
theorem isPosIntCubicPoint_def (A B C D x y : ℤ) :
    IsPosIntCubicPoint A B C D x y =
      (1 < x ∧ 1 ≤ y ∧ y ^ 2 = A * x ^ 3 + B * x ^ 2 + C * x + D) := (rfl)

/-- Characterization of `IsPosIntCubicPoint`. -/
@[simp, grind =]
theorem isPosIntCubicPoint_iff {A B C D x y : ℤ} :
    IsPosIntCubicPoint A B C D x y ↔
      1 < x ∧ 1 ≤ y ∧ y ^ 2 = A * x ^ 3 + B * x ^ 2 + C * x + D := (Iff.rfl)

/-- The set $E(\mathbb{Z}^+) = \{(x, y) \in \mathbb{Z}^2 \mid x > 1,\, y \ge 1,\,
y^2 = A x^3 + B x^2 + C x + D\}$. -/
def posIntCubicPoints (A B C D : ℤ) : Set (ℤ × ℤ) :=
  {p | IsPosIntCubicPoint A B C D p.1 p.2}

/-- Definitional unfolding of `posIntCubicPoints`. -/
theorem posIntCubicPoints_def (A B C D : ℤ) :
    posIntCubicPoints A B C D = {p | IsPosIntCubicPoint A B C D p.1 p.2} := (rfl)

/-- Membership characterization for `posIntCubicPoints`. -/
@[simp, grind =]
theorem mem_posIntCubicPoints_iff {A B C D : ℤ} {p : ℤ × ℤ} :
    p ∈ posIntCubicPoints A B C D ↔
      1 < p.1 ∧ 1 ≤ p.2 ∧ p.2 ^ 2 = A * p.1 ^ 3 + B * p.1 ^ 2 + C * p.1 + D := (Iff.rfl)

/-- Membership in `posIntCubicPoints A B C D` is equivalent to `IsPosIntCubicPoint`. -/
theorem mem_posIntCubicPoints_iff_isPosIntCubicPoint {A B C D : ℤ} {p : ℤ × ℤ} :
    p ∈ posIntCubicPoints A B C D ↔ IsPosIntCubicPoint A B C D p.1 p.2 := (Iff.rfl)

/-! ### General criterion on $E(\mathbb{Z}^+)$ (Section 3) -/

/-- Polynomial expansion identity: $(x + 1) f(x) = A x^3 + B x^2 + C x + (A - B + C)$. -/
theorem succ_mul_criterionPoly_eq (A B C x : ℤ) :
    (x + 1) * criterionPoly A B C x = A * x ^ 3 + B * x ^ 2 + C * x + (A - B + C) := by
  rw [criterionPoly_eq]
  ring

/-- If $k^2 = A - B + C - D$ and $y^2 + k^2 \ne (x + 1) f(x)$, then
$(x, y) \notin E(\mathbb{Z}^+)$. -/
theorem not_mem_posIntCubicPoints_of_sq_add_sq_ne {A B C D k : ℤ}
    (hk : k ^ 2 = A - B + C - D) {x y : ℤ}
    (hne : y ^ 2 + k ^ 2 ≠ (x + 1) * criterionPoly A B C x) :
    (x, y) ∉ posIntCubicPoints A B C D := by
  intro hmem
  rw [mem_posIntCubicPoints_iff] at hmem
  apply hne
  rw [succ_mul_criterionPoly_eq]
  linear_combination hmem.2.2 + hk

/-- **Main criterion**: if $k \in \mathbb{Z}$ is odd with every prime divisor of $|k|$ congruent to
$1 \pmod 4$, $-3A + C \equiv -1 \pmod 4$, $A - B + C \equiv -1 \pmod 4$, and
$k^2 = A - B + C - D$, then the cubic curve $E : y^2 = A x^3 + B x^2 + C x + D$ has no integer
solutions with $x > 1$ and $y \ge 1$, i.e., $E(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_eq_empty {A B C D k : ℤ} (hk_odd : Odd k)
    (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (hAC : (-3 * A + C) % 4 = 3) (hABC : (A - B + C) % 4 = 3)
    (hk_eq : k ^ 2 = A - B + C - D) :
    posIntCubicPoints A B C D = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hmem' := (mem_posIntCubicPoints_iff.1 hmem)
  have hk_ne : k ≠ 0 := by
    rintro rfl
    exact absurd hk_odd (by decide)
  have hα_pos : 0 < (k.natAbs : ℤ) := Int.natCast_pos.2 (Int.natAbs_pos.2 hk_ne)
  have hα_odd : Odd (k.natAbs : ℤ) := by
    rw [Int.odd_iff] at hk_odd ⊢
    omega
  have hα_primes : ∀ p : ℕ, p.Prime → p ∣ (k.natAbs : ℤ).natAbs → p % 4 = 1 := by
    simpa only [Int.natAbs_natCast] using hk_primes
  have hα_sq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
  have hne := sq_add_sq_ne_succ_mul_criterionPoly hα_pos hα_odd hα_primes hAC hABC
    hmem'.1 hmem'.2.1
  rw [hα_sq] at hne
  exact not_mem_posIntCubicPoints_of_sq_add_sq_ne hk_eq hne hmem

/-! ### Special cases of cubic curves (Section 4) -/

/-- Specialization to monic cubic curves $E : y^2 = x^3 + B x^2 + C x + D$ ($A = 1$). -/
theorem posIntCubicPoints_monic_eq_empty {B C D k : ℤ} (hk_odd : Odd k)
    (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (hC : (-3 + C) % 4 = 3) (hBC : (1 - B + C) % 4 = 3)
    (hk_eq : k ^ 2 = 1 - B + C - D) :
    posIntCubicPoints 1 B C D = ∅ := by
  refine posIntCubicPoints_eq_empty hk_odd hk_primes ?_ ?_ ?_ <;> omega

/-- Specialization to short Weierstrass curves $E : y^2 = x^3 + C x + D$ ($A = 1, B = 0$). -/
theorem posIntCubicPoints_shortWeierstrass_eq_empty {C D k : ℤ} (hk_odd : Odd k)
    (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (hC1 : (-3 + C) % 4 = 3) (hC2 : (1 + C) % 4 = 3)
    (hk_eq : k ^ 2 = 1 + C - D) :
    posIntCubicPoints 1 0 C D = ∅ := by
  refine posIntCubicPoints_monic_eq_empty hk_odd hk_primes hC1 ?_ ?_ <;> omega

/-- Specialization to short Weierstrass curves $E : y^2 = x^3 + (4t + 2) x + D$ where
$k^2 = 4t - D + 3$. -/
theorem posIntCubicPoints_shortWeierstrass_fourMulAddTwo_eq_empty {t D k : ℤ} (hk_odd : Odd k)
    (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (hk_eq : k ^ 2 = 4 * t - D + 3) :
    posIntCubicPoints 1 0 (4 * t + 2) D = ∅ := by
  refine posIntCubicPoints_shortWeierstrass_eq_empty hk_odd hk_primes ?_ ?_ ?_ <;> omega

/-- Specialization to $k = 1$: if $-3A + C \equiv -1 \pmod 4$, $A - B + C \equiv -1 \pmod 4$, and
$1 = A - B + C - D$, then $E(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_unitDiscriminantParam_eq_empty {A B C D : ℤ}
    (hAC : (-3 * A + C) % 4 = 3) (hABC : (A - B + C) % 4 = 3)
    (h1 : 1 = A - B + C - D) :
    posIntCubicPoints A B C D = ∅ := by
  refine posIntCubicPoints_eq_empty (k := 1) odd_one ?_ hAC hABC ?_
  · intro p hp hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  · linarith

/-- Specialization to $k = p$ where $p$ is a prime satisfying $p \equiv 1 \pmod 4$: if
$-3A + C \equiv -1 \pmod 4$, $A - B + C \equiv -1 \pmod 4$, and $p^2 = A - B + C - D$, then
$E(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_primeSqParam_eq_empty {A B C D : ℤ} {p : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hAC : (-3 * A + C) % 4 = 3) (hABC : (A - B + C) % 4 = 3)
    (hp_eq : (p : ℤ) ^ 2 = A - B + C - D) :
    posIntCubicPoints A B C D = ∅ := by
  have hp_odd : Odd (p : ℤ) := by
    rw [Int.odd_iff]
    omega
  refine posIntCubicPoints_eq_empty (k := (p : ℤ)) hp_odd ?_ hAC hABC hp_eq
  intro q hq hdvd
  rw [Int.natAbs_natCast] at hdvd
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hdvd
  subst hqp
  exact hp1

/-! ### Non-vacuity benchmark instances -/

/-- Non-vacuity witness for the $k = 1$ criterion: the nonsingular elliptic curve
$E : y^2 = x^3 + 2x + 2$ satisfies all hypotheses of the criterion and has no integer points with
$x > 1$ and $y \ge 1$. -/
theorem posIntCubicPoints_one_zero_two_two_eq_empty :
    posIntCubicPoints 1 0 2 2 = ∅ :=
  posIntCubicPoints_shortWeierstrass_fourMulAddTwo_eq_empty (t := 0) (D := 2) (k := 1)
    odd_one (fun _ hp hdvd ↦ False.elim (hp.not_dvd_one hdvd)) (by norm_num)

/-- Non-vacuity witness for the prime parameter criterion ($p = 5 \equiv 1 \pmod 4$): the
nonsingular elliptic curve $E : y^2 = x^3 + 2x - 22$ has no integer points with $x > 1$ and
$y \ge 1$. -/
theorem posIntCubicPoints_one_zero_two_neg_twentyTwo_eq_empty :
    posIntCubicPoints 1 0 2 (-22) = ∅ :=
  posIntCubicPoints_primeSqParam_eq_empty (p := 5) (by decide) (by decide) (by decide) (by decide)
    (by norm_num)

end Papers.arxiv_2609_22344
