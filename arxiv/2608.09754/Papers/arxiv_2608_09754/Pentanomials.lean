module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Mallick, Mohit Pal, "A proof of a
   conjecture on permutation pentanomials", arXiv:2608.09754v1, https://arxiv.org/abs/2608.09754.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Papers.arxiv_2608_09754.Preliminaries

/-!
# Permutation Pentanomials over Cubic Extensions of Characteristic Two

This module formalizes the permutation pentanomial characterizations over cubic extensions
$\mathbb{F}_{q^3} / \mathbb{F}_q$ with $q = 2^m$ ($m > 0$):

1. **Pentanomial definitions and trace-coset evaluation**: defines
   `Papers.arxiv_2608_09754.pentanomialF1`, `Papers.arxiv_2608_09754.pentanomialF2`,
   `Papers.arxiv_2608_09754.pentanomialF3`, and the unified trace family
   `Papers.arxiv_2608_09754.tracePentanomial`, proves the polynomial identity
   `Papers.arxiv_2608_09754.pentanomialF1_eq_tracePentanomial_zero` in characteristic `2`,
   establishes pointwise evaluation agreement on cubic finite-field extensions `L / K`
   (`Nat.card K = 2 ^ m`), and evaluates every family on
   `Papers.arxiv_2608_09754.traceCoset K L u` and `algebraMap K L u`.
2. **Trace-kernel injectivity and non-existence**: proves that
   `x ↦ x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1))` has no nontrivial zeros on
   `Papers.arxiv_2608_09754.traceKernel K L` and is injective on
   `Papers.arxiv_2608_09754.traceKernel K L` whenever
   `Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1)`, and deduces that
   `x₁ ^ (2 ^ s + 1) + x₂ ^ (2 ^ s + 1) = algebraMap K L w` has no solutions in
   `Papers.arxiv_2608_09754.traceKernel K L` for nonzero `w : K`.
3. **Permutation criteria and concrete witnesses**: establishes
   `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_iff` for arbitrary `i : ℕ`, derives the
   full characterizations `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_iff`,
   `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_iff`,
   `Papers.arxiv_2608_09754.zhang_et_al_conjecture`, and
   `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_iff` over any finite field of cardinality
   `(2 ^ m) ^ 3`, gives relative cubic-extension and `GaloisField 2 (3 * m)` versions, and
   verifies concrete positive and negative instances on `GaloisField 2 6`.

## Main declarations

* `Papers.arxiv_2608_09754.pentanomialF1`, `Papers.arxiv_2608_09754.pentanomialF2`,
  `Papers.arxiv_2608_09754.pentanomialF3`, `Papers.arxiv_2608_09754.tracePentanomial`,
  `Papers.arxiv_2608_09754.pentanomialF2_eq_conjecture`,
  `Papers.arxiv_2608_09754.pentanomialF1_eq_tracePentanomial_zero`:
  pentanomial definitions and algebraic forms.
* `Papers.arxiv_2608_09754.eval_tracePentanomial_cubic`,
  `Papers.arxiv_2608_09754.eval_pentanomialF1_eq_tracePentanomial`,
  `Papers.arxiv_2608_09754.eval_pentanomialF2_eq_tracePentanomial`,
  `Papers.arxiv_2608_09754.eval_pentanomialF3_eq_tracePentanomial`,
  `Papers.arxiv_2608_09754.eval_tracePentanomial_add_traceKernel`:
  trace and coset evaluation formulas.
* `Papers.arxiv_2608_09754.add_pow_mul_ne_zero_of_mem_traceKernel`,
  `Papers.arxiv_2608_09754.eq_of_add_pow_mul_eq_of_mem_traceKernel`,
  `Papers.arxiv_2608_09754.add_pow_ne_algebraMap_of_mem_traceKernel`: trace-kernel injectivity and
  disjoint-coset-image engine.
* `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_iff`,
  `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_of_mem_iff`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_iff`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_iff`,
  `Papers.arxiv_2608_09754.zhang_et_al_conjecture`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_iff`:
  characterizations over any finite field of size `(2 ^ m) ^ 3`.
* `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_iff_of_finrank`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_iff_of_finrank`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_iff_of_finrank`,
  `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_iff_of_finrank`:
  relative cubic-extension versions.
* `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_galoisField_iff`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_galoisField_iff`,
  `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_galoisField_iff`,
  `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_galoisField_iff`:
  canonical `GaloisField 2 (3 * m)` specializations and concrete witnesses on `GaloisField 2 6`.

## Source correspondence

* `PPent.tex`:
  * Conjecture 1.1 — `Papers.arxiv_2608_09754.pentanomialF1`,
    `Papers.arxiv_2608_09754.pentanomialF2_eq_conjecture`,
    `Papers.arxiv_2608_09754.zhang_et_al_conjecture`
  * Theorem 3.1 — `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_iff`,
    `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_iff_of_finrank`
  * Eqs. (3.1)–(3.2) — `Papers.arxiv_2608_09754.add_pow_ne_algebraMap_of_mem_traceKernel`
  * Eqs. (3.3)–(3.6) — `Papers.arxiv_2608_09754.add_pow_mul_ne_zero_of_mem_traceKernel`,
    `Papers.arxiv_2608_09754.eq_of_add_pow_mul_eq_of_mem_traceKernel`
  * Theorem 3.2, Eqs. (3.8)–(3.9) — `Papers.arxiv_2608_09754.pentanomialF2`,
    `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_iff`,
    `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_iff_of_finrank`
  * Theorem 3.3 — `Papers.arxiv_2608_09754.pentanomialF3`,
    `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_iff`,
    `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_iff_of_finrank`
  * Section 4 — `Papers.arxiv_2608_09754.tracePentanomial`,
    `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_iff`,
    `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_of_mem_iff`,
    `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_iff_of_finrank`
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2608_09754

section Semiring

variable {R : Type*} [Semiring R]

/-- The first permutation pentanomial family
`X ^ (2 ^ k + 1) + X ^ (2 ^ k * q ^ 2 + 1) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +`
`X ^ (2 ^ k * q + 1)`. -/
noncomputable def pentanomialF1 (q k : ℕ) : R[X] :=
  X ^ (2 ^ k + 1) + X ^ (2 ^ k * q ^ 2 + 1) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +
    X ^ (2 ^ k * q + 1)

/-- Definitional unfolding of `Papers.arxiv_2608_09754.pentanomialF1`. -/
theorem pentanomialF1_def (q k : ℕ) :
    (pentanomialF1 q k : R[X]) =
      X ^ (2 ^ k + 1) + X ^ (2 ^ k * q ^ 2 + 1) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +
        X ^ (2 ^ k * q + 1) :=
  rfl

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF1` at `x : R`. -/
@[simp, grind =]
theorem eval_pentanomialF1 (q k : ℕ) (x : R) :
    (pentanomialF1 q k : R[X]).eval x =
      x ^ (2 ^ k + 1) + x ^ (2 ^ k * q ^ 2 + 1) + x ^ (q + 2 ^ k) + x ^ (q ^ 2 + 2 ^ k) +
        x ^ (2 ^ k * q + 1) := by
  simp [pentanomialF1_def, eval_X_pow]

/-- The second permutation pentanomial family
`X ^ (2 ^ k + 1) + X ^ (2 ^ k * q + q) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +`
`X ^ (2 ^ k * q ^ 2 + q)`. -/
noncomputable def pentanomialF2 (q k : ℕ) : R[X] :=
  X ^ (2 ^ k + 1) + X ^ (2 ^ k * q + q) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +
    X ^ (2 ^ k * q ^ 2 + q)

/-- Definitional unfolding of `Papers.arxiv_2608_09754.pentanomialF2`. -/
theorem pentanomialF2_def (q k : ℕ) :
    (pentanomialF2 q k : R[X]) =
      X ^ (2 ^ k + 1) + X ^ (2 ^ k * q + q) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +
        X ^ (2 ^ k * q ^ 2 + q) :=
  rfl

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF2` at `x : R`. -/
@[simp, grind =]
theorem eval_pentanomialF2 (q k : ℕ) (x : R) :
    (pentanomialF2 q k : R[X]).eval x =
      x ^ (2 ^ k + 1) + x ^ (2 ^ k * q + q) + x ^ (q + 2 ^ k) + x ^ (q ^ 2 + 2 ^ k) +
        x ^ (2 ^ k * q ^ 2 + q) := by
  simp [pentanomialF2_def, eval_X_pow]

/-- Equivalence between the conjectured form of the second pentanomial with exponent
`(2 ^ k + 1) * q` and `Papers.arxiv_2608_09754.pentanomialF2`. -/
theorem pentanomialF2_eq_conjecture (q k : ℕ) :
    (X ^ (2 ^ k + 1) + X ^ ((2 ^ k + 1) * q) + X ^ (q + 2 ^ k) + X ^ (q ^ 2 + 2 ^ k) +
        X ^ (2 ^ k * q ^ 2 + q) : R[X]) = pentanomialF2 q k := by
  rw [pentanomialF2_def, Nat.add_mul, one_mul]

/-- The third permutation pentanomial family
`X ^ (2 ^ k + 1) + X ^ (2 ^ k + q) + X ^ (2 ^ k + q ^ 2) + X ^ (q * 2 ^ k + q ^ 2) +`
`X ^ (q ^ 2 * 2 ^ k + q ^ 2)`. -/
noncomputable def pentanomialF3 (q k : ℕ) : R[X] :=
  X ^ (2 ^ k + 1) + X ^ (2 ^ k + q) + X ^ (2 ^ k + q ^ 2) + X ^ (q * 2 ^ k + q ^ 2) +
    X ^ (q ^ 2 * 2 ^ k + q ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2608_09754.pentanomialF3`. -/
theorem pentanomialF3_def (q k : ℕ) :
    (pentanomialF3 q k : R[X]) =
      X ^ (2 ^ k + 1) + X ^ (2 ^ k + q) + X ^ (2 ^ k + q ^ 2) + X ^ (q * 2 ^ k + q ^ 2) +
        X ^ (q ^ 2 * 2 ^ k + q ^ 2) :=
  rfl

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF3` at `x : R`. -/
@[simp, grind =]
theorem eval_pentanomialF3 (q k : ℕ) (x : R) :
    (pentanomialF3 q k : R[X]).eval x =
      x ^ (2 ^ k + 1) + x ^ (2 ^ k + q) + x ^ (2 ^ k + q ^ 2) + x ^ (q * 2 ^ k + q ^ 2) +
        x ^ (q ^ 2 * 2 ^ k + q ^ 2) := by
  simp [pentanomialF3_def, eval_X_pow]

/-- The unified cubic-trace polynomial family
`(X + (X + X ^ q + X ^ (q ^ 2))) ^ (2 ^ k + q ^ i) + (X + X ^ q + X ^ (q ^ 2)) ^ (2 ^ k + q ^ i)`.
-/
noncomputable def tracePentanomial (q k i : ℕ) : R[X] :=
  (X + (X + X ^ q + X ^ (q ^ 2))) ^ (2 ^ k + q ^ i) +
    (X + X ^ q + X ^ (q ^ 2)) ^ (2 ^ k + q ^ i)

/-- Definitional unfolding of `Papers.arxiv_2608_09754.tracePentanomial`. -/
theorem tracePentanomial_def (q k i : ℕ) :
    (tracePentanomial q k i : R[X]) =
      (X + (X + X ^ q + X ^ (q ^ 2))) ^ (2 ^ k + q ^ i) +
        (X + X ^ q + X ^ (q ^ 2)) ^ (2 ^ k + q ^ i) :=
  rfl

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluation of `Papers.arxiv_2608_09754.tracePentanomial` at `x : R`. -/
@[simp, grind =]
theorem eval_tracePentanomial (q k i : ℕ) (x : R) :
    (tracePentanomial q k i : R[X]).eval x =
      (x + (x + x ^ q + x ^ (q ^ 2))) ^ (2 ^ k + q ^ i) +
        (x + x ^ q + x ^ (q ^ 2)) ^ (2 ^ k + q ^ i) := by
  simp [tracePentanomial_def]

end CommSemiring

private lemma add_pow_two_pow {S : Type*} [CommSemiring S] [CharP S 2] (n : ℕ) (a b : S) :
    (a + b) ^ 2 ^ n = a ^ 2 ^ n + b ^ 2 ^ n := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow a b 2 n

private lemma charTwo_add_trace_pow_eq {S : Type*} [CommSemiring S] [CharP S 2]
    (x : S) (q k n : ℕ) (hfix : (x + x ^ q + x ^ (q ^ 2)) ^ 2 ^ n = x + x ^ q + x ^ (q ^ 2)) :
    (x + (x + x ^ q + x ^ (q ^ 2))) ^ (2 ^ k + 2 ^ n) +
        (x + x ^ q + x ^ (q ^ 2)) ^ (2 ^ k + 2 ^ n) =
      x ^ (2 ^ k + 1) + x ^ (2 ^ k + q) + x ^ (2 ^ k + q ^ 2) +
        x ^ (2 ^ k * q + 2 ^ n) + x ^ (2 ^ k * q ^ 2 + 2 ^ n) := by
  set t := x + x ^ q + x ^ (q ^ 2)
  have ht_k : t ^ 2 ^ k = x ^ 2 ^ k + x ^ (2 ^ k * q) + x ^ (2 ^ k * q ^ 2) := by
    simp only [t, add_pow_two_pow, ← pow_mul, mul_comm q (2 ^ k), mul_comm (q ^ 2) (2 ^ k)]
  have h1 : (x + t) ^ (2 ^ k + 2 ^ n) + t ^ (2 ^ k + 2 ^ n) =
      x ^ (2 ^ k + 2 ^ n) + x ^ 2 ^ k * t + x ^ 2 ^ n * t ^ 2 ^ k := by
    calc
      (x + t) ^ (2 ^ k + 2 ^ n) + t ^ (2 ^ k + 2 ^ n)
        = (x + t) ^ 2 ^ k * (x + t) ^ 2 ^ n + t ^ 2 ^ k * t ^ 2 ^ n := by
            rw [pow_add, pow_add]
      _ = (x ^ 2 ^ k + t ^ 2 ^ k) * (x ^ 2 ^ n + t) + t ^ 2 ^ k * t := by
            rw [add_pow_two_pow k x t, add_pow_two_pow n x t, hfix]
      _ = x ^ (2 ^ k + 2 ^ n) + x ^ 2 ^ k * t + x ^ 2 ^ n * t ^ 2 ^ k +
            (t ^ 2 ^ k * t + t ^ 2 ^ k * t) := by
            rw [pow_add]; ring
      _ = x ^ (2 ^ k + 2 ^ n) + x ^ 2 ^ k * t + x ^ 2 ^ n * t ^ 2 ^ k := by
            rw [CharTwo.add_self_eq_zero, add_zero]
  rw [h1, ht_k]
  have h_xk_t : x ^ 2 ^ k * t = x ^ (2 ^ k + 1) + x ^ (2 ^ k + q) + x ^ (2 ^ k + q ^ 2) := by
    simp only [t, mul_add, ← pow_succ, ← pow_add]
  have h_xn_tk : x ^ 2 ^ n * (x ^ 2 ^ k + x ^ (2 ^ k * q) + x ^ (2 ^ k * q ^ 2)) =
      x ^ (2 ^ k + 2 ^ n) + x ^ (2 ^ k * q + 2 ^ n) + x ^ (2 ^ k * q ^ 2 + 2 ^ n) := by
    simp only [mul_add, ← pow_add, add_comm (2 ^ n)]
  rw [h_xk_t, h_xn_tk]
  calc
    x ^ (2 ^ k + 2 ^ n) + (x ^ (2 ^ k + 1) + x ^ (2 ^ k + q) + x ^ (2 ^ k + q ^ 2)) +
        (x ^ (2 ^ k + 2 ^ n) + x ^ (2 ^ k * q + 2 ^ n) + x ^ (2 ^ k * q ^ 2 + 2 ^ n))
      = (x ^ (2 ^ k + 2 ^ n) + x ^ (2 ^ k + 2 ^ n)) +
          (x ^ (2 ^ k + 1) + x ^ (2 ^ k + q) + x ^ (2 ^ k + q ^ 2) +
            x ^ (2 ^ k * q + 2 ^ n) + x ^ (2 ^ k * q ^ 2 + 2 ^ n)) := by
          ac_rfl
    _ = x ^ (2 ^ k + 1) + x ^ (2 ^ k + q) + x ^ (2 ^ k + q ^ 2) +
          x ^ (2 ^ k * q + 2 ^ n) + x ^ (2 ^ k * q ^ 2 + 2 ^ n) := by
          rw [CharTwo.add_self_eq_zero, zero_add]

/-- Over any commutative semiring of characteristic `2`, `pentanomialF1 q k` coincides
as a polynomial with `tracePentanomial q k 0`. -/
theorem pentanomialF1_eq_tracePentanomial_zero {R : Type*} [CommSemiring R] [CharP R 2]
    (q k : ℕ) : (pentanomialF1 q k : R[X]) = tracePentanomial q k 0 := by
  rw [pentanomialF1_def, tracePentanomial_def, pow_zero]
  have h0 := charTwo_add_trace_pow_eq (X : R[X]) q k 0 (pow_one _)
  rw [pow_zero] at h0
  rw [h0]
  simp only [Nat.add_comm, Nat.mul_comm]
  ring

section Evaluation

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

private lemma pow_two_pow_mul_algebraMap {m : ℕ} (hK : Nat.card K = 2 ^ m) (c : ℕ) (u : K) :
    (algebraMap K L u) ^ 2 ^ (c * m) = algebraMap K L u := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have _ : Fintype K := Fintype.ofFinite K
  have h1 : u ^ 2 ^ m = u := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card u
  have hc : u ^ 2 ^ (c * m) = u := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.add_mul, one_mul, pow_add, pow_mul, ih, h1]
  rw [← map_pow, hc]

private lemma pow_two_pow_mul_three_eq {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (t : ℕ) (x : L) :
    x ^ (2 ^ m) ^ (3 * t) = x := by
  have _ : Fintype L := Fintype.ofFinite L
  have hL : Nat.card L = (2 ^ m) ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hK, hKL]
  have h3 : x ^ (2 ^ m) ^ 3 = x := by
    rw [← hL, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_add, mul_one, pow_add, pow_mul, ih, h3]

private lemma charP_of_cubic {m : ℕ} (hK : Nat.card K = 2 ^ m) :
    CharP K 2 ∧ CharP L 2 := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hcharK : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have hcharL : CharP L 2 :=
    (RingHom.charP_iff (algebraMap K L) (algebraMap K L).injective 2).mp hcharK
  exact ⟨hcharK, hcharL⟩

/-- In a cubic extension `L / K` of finite fields, evaluating
`Papers.arxiv_2608_09754.tracePentanomial` at `x : L` expresses it directly in terms of
`Algebra.trace K L x`. -/
theorem eval_tracePentanomial_cubic (hKL : Module.finrank K L = 3) (k i : ℕ) (x : L) :
    (tracePentanomial (Nat.card K) k i).eval x =
      (x + algebraMap K L (Algebra.trace K L x)) ^ (2 ^ k + Nat.card K ^ i) +
        (algebraMap K L (Algebra.trace K L x)) ^ (2 ^ k + Nat.card K ^ i) := by
  simp only [eval_tracePentanomial, algebraMap_cubicTrace_eq hKL]

/-- On a finite-field extension `L / K` with `Nat.card K = 2 ^ m`, `pentanomialF1 (2 ^ m) k`
agrees pointwise with `tracePentanomial (2 ^ m) k 0`. -/
theorem eval_pentanomialF1_eq_tracePentanomial {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (k : ℕ) (x : L) :
    (pentanomialF1 (2 ^ m) k).eval x = (tracePentanomial (2 ^ m) k 0).eval x := by
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  rw [pentanomialF1_eq_tracePentanomial_zero]

/-- On a cubic finite-field extension `L / K` with `Nat.card K = 2 ^ m`, `pentanomialF2 (2 ^ m) k`
agrees pointwise with `tracePentanomial (2 ^ m) k 1`. -/
theorem eval_pentanomialF2_eq_tracePentanomial {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (x : L) :
    (pentanomialF2 (2 ^ m) k).eval x = (tracePentanomial (2 ^ m) k 1).eval x := by
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  have htr : x + x ^ (2 ^ m) + x ^ ((2 ^ m) ^ 2) = algebraMap K L (Algebra.trace K L x) := by
    rw [← hK]
    exact (algebraMap_cubicTrace_eq hKL x).symm
  have hfix : (x + x ^ (2 ^ m) + x ^ ((2 ^ m) ^ 2)) ^ 2 ^ m =
      x + x ^ (2 ^ m) + x ^ ((2 ^ m) ^ 2) := by
    rw [htr]
    simpa [one_mul] using pow_two_pow_mul_algebraMap (L := L) hK 1 (Algebra.trace K L x)
  have h := charTwo_add_trace_pow_eq x (2 ^ m) k m hfix
  rw [eval_tracePentanomial, eval_pentanomialF2, pow_one, h]
  simp only [Nat.add_comm (2 ^ m) (2 ^ k), Nat.add_comm ((2 ^ m) ^ 2) (2 ^ k)]
  ac_rfl

/-- On a cubic finite-field extension `L / K` with `Nat.card K = 2 ^ m`, `pentanomialF3 (2 ^ m) k`
agrees pointwise with `tracePentanomial (2 ^ m) k 2`. -/
theorem eval_pentanomialF3_eq_tracePentanomial {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (x : L) :
    (pentanomialF3 (2 ^ m) k).eval x = (tracePentanomial (2 ^ m) k 2).eval x := by
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  have htr : x + x ^ (2 ^ m) + x ^ ((2 ^ m) ^ 2) = algebraMap K L (Algebra.trace K L x) := by
    rw [← hK]
    exact (algebraMap_cubicTrace_eq hKL x).symm
  have hfix : (x + x ^ (2 ^ m) + x ^ ((2 ^ m) ^ 2)) ^ 2 ^ (2 * m) =
      x + x ^ (2 ^ m) + x ^ ((2 ^ m) ^ 2) := by
    rw [htr]
    exact pow_two_pow_mul_algebraMap (L := L) hK 2 (Algebra.trace K L x)
  have h := charTwo_add_trace_pow_eq x (2 ^ m) k (2 * m) hfix
  have hp2 : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
  rw [hp2] at h
  rw [eval_tracePentanomial, eval_pentanomialF3, hp2, h]
  simp only [Nat.mul_comm]

/-- Evaluation of `Papers.arxiv_2608_09754.tracePentanomial (2 ^ m) k i` on the trace coset
`algebraMap K L u + x` (`x ∈ traceKernel K L`). -/
theorem eval_tracePentanomial_add_traceKernel {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k i : ℕ) (u : K) {x : L} (hx : x ∈ traceKernel K L) :
    (tracePentanomial (2 ^ m) k i).eval (algebraMap K L u + x) =
      x ^ (2 ^ k + (2 ^ m) ^ i) + algebraMap K L (u ^ (2 ^ k + 1)) := by
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  have htr : Algebra.trace K L (algebraMap K L u + x) = u := by
    rw [map_add, trace_algebraMap_cubic_charTwo hKL, mem_traceKernel.mp hx, add_zero]
  have hq : (algebraMap K L u) ^ ((2 ^ m) ^ i) = algebraMap K L u := by
    have hp : (2 ^ m) ^ i = 2 ^ (i * m) := by rw [← pow_mul, mul_comm m i]
    rw [hp]
    exact pow_two_pow_mul_algebraMap hK i u
  rw [← hK, eval_tracePentanomial_cubic hKL, htr, hK]
  have hsum : algebraMap K L u + x + algebraMap K L u = x := by
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have hu : (algebraMap K L u) ^ (2 ^ k + (2 ^ m) ^ i) = algebraMap K L (u ^ (2 ^ k + 1)) := by
    rw [pow_add, hq, ← map_pow, ← map_mul, ← pow_succ]
  rw [hsum, hu]

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF1 (2 ^ m) k` on `algebraMap K L u + x`
(`x ∈ traceKernel K L`). -/
theorem eval_pentanomialF1_add_traceKernel {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (u : K) {x : L} (hx : x ∈ traceKernel K L) :
    (pentanomialF1 (2 ^ m) k).eval (algebraMap K L u + x) =
      x ^ (2 ^ k + 1) + algebraMap K L (u ^ (2 ^ k + 1)) := by
  rw [eval_pentanomialF1_eq_tracePentanomial hK,
    eval_tracePentanomial_add_traceKernel hK hKL k 0 u hx, pow_zero]

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF2 (2 ^ m) k` on `algebraMap K L u + x`
(`x ∈ traceKernel K L`). -/
theorem eval_pentanomialF2_add_traceKernel {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (u : K) {x : L} (hx : x ∈ traceKernel K L) :
    (pentanomialF2 (2 ^ m) k).eval (algebraMap K L u + x) =
      x ^ (2 ^ k + 2 ^ m) + algebraMap K L (u ^ (2 ^ k + 1)) := by
  rw [eval_pentanomialF2_eq_tracePentanomial hK hKL,
    eval_tracePentanomial_add_traceKernel hK hKL k 1 u hx, pow_one]

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF3 (2 ^ m) k` on `algebraMap K L u + x`
(`x ∈ traceKernel K L`). -/
theorem eval_pentanomialF3_add_traceKernel {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (u : K) {x : L} (hx : x ∈ traceKernel K L) :
    (pentanomialF3 (2 ^ m) k).eval (algebraMap K L u + x) =
      x ^ (2 ^ k + (2 ^ m) ^ 2) + algebraMap K L (u ^ (2 ^ k + 1)) := by
  rw [eval_pentanomialF3_eq_tracePentanomial hK hKL,
    eval_tracePentanomial_add_traceKernel hK hKL k 2 u hx]

/-- Evaluation of `Papers.arxiv_2608_09754.tracePentanomial (2 ^ m) k i` on elements of `K`
embedded in `L`. -/
theorem eval_tracePentanomial_algebraMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k i : ℕ) (u : K) :
    (tracePentanomial (2 ^ m) k i).eval (algebraMap K L u) = algebraMap K L (u ^ (2 ^ k + 1)) := by
  have h := eval_tracePentanomial_add_traceKernel hK hKL k i u (traceKernel K L).zero_mem
  have hpos : 2 ^ k + (2 ^ m) ^ i ≠ 0 := by positivity
  simpa [zero_pow hpos] using h

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF1 (2 ^ m) k` on elements of `K`
embedded in `L`. -/
theorem eval_pentanomialF1_algebraMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (u : K) :
    (pentanomialF1 (2 ^ m) k).eval (algebraMap K L u) = algebraMap K L (u ^ (2 ^ k + 1)) := by
  rw [eval_pentanomialF1_eq_tracePentanomial hK,
    eval_tracePentanomial_algebraMap hK hKL k 0 u]

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF2 (2 ^ m) k` on elements of `K`
embedded in `L`. -/
theorem eval_pentanomialF2_algebraMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (u : K) :
    (pentanomialF2 (2 ^ m) k).eval (algebraMap K L u) = algebraMap K L (u ^ (2 ^ k + 1)) := by
  rw [eval_pentanomialF2_eq_tracePentanomial hK hKL,
    eval_tracePentanomial_algebraMap hK hKL k 1 u]

/-- Evaluation of `Papers.arxiv_2608_09754.pentanomialF3 (2 ^ m) k` on elements of `K`
embedded in `L`. -/
theorem eval_pentanomialF3_algebraMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (k : ℕ) (u : K) :
    (pentanomialF3 (2 ^ m) k).eval (algebraMap K L u) = algebraMap K L (u ^ (2 ^ k + 1)) := by
  rw [eval_pentanomialF3_eq_tracePentanomial hK hKL,
    eval_tracePentanomial_algebraMap hK hKL k 2 u]

end Evaluation

section TraceKernelEngine

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

private lemma isPermutation_X_pow_add_one_of_cubic {m s : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (hcop : Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1)) :
    (X ^ (2 ^ s + 1) : L[X]).IsPermutation := by
  have hL : Nat.card L = 2 ^ (3 * m) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hK, hKL, ← pow_mul, mul_comm m 3]
  rw [FiniteField.isPermutation_X_pow_iff (by positivity : 0 < 2 ^ s + 1), hL]
  exact hcop

/-- On a cubic extension `L / K` with `Nat.card K = 2 ^ m`, if
`Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1)`, then `x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1))`
is nonzero for every nonzero `x ∈ traceKernel K L`. -/
theorem add_pow_mul_ne_zero_of_mem_traceKernel {m s : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (hcop : Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1))
    {x : L} (hx : x ∈ traceKernel K L) (hx0 : x ≠ 0) :
    x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1)) ≠ 0 := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  have hperm := isPermutation_X_pow_add_one_of_cubic hK hKL hcop
  intro hzero
  rw [CharTwo.add_eq_zero, pow_mul] at hzero
  have hpow : x ^ 2 ^ m = x :=
    hperm.1 (by simpa only [eval_pow, eval_X] using hzero.symm)
  have hmem : x ∈ IntermediateField.frobeniusPow K L 1 := by
    rw [IntermediateField.mem_frobeniusPow, pow_one, hK]
    exact hpow
  rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hc0 : c = 0 := eq_zero_of_mem_traceKernel_range hKL hx
  exact hx0 (by rw [hc0, map_zero])

private lemma traceKernel_ratio_identities {m s : ℕ} (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) [CharP L 2] {x : L} (hx : x ∈ traceKernel K L)
    (hx0 : x ≠ 0) :
    let r := x ^ 2 ^ m / x
    x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1)) =
      x ^ (2 ^ s + 1) * (1 + r ^ (2 ^ s + 1)) ∧
    (x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1))) ^ 2 ^ m =
      x ^ (2 ^ s + 1) * (1 + r + r ^ 2 ^ s) := by
  intro r
  have hr : x ^ 2 ^ m = r * x := (div_mul_cancel₀ _ hx0).symm
  refine ⟨?_, ?_⟩
  · rw [pow_mul, hr, mul_pow]
    ring
  · have hsq : x ^ (2 ^ m) ^ 2 = x + x ^ 2 ^ m := by
      rw [← hK]
      exact pow_sq_mem_traceKernel hKL hx
    have hxq : (x + x ^ 2 ^ m) ^ (2 ^ s + 1) =
        x ^ (2 ^ s + 1) + x ^ 2 ^ s * x ^ 2 ^ m + (x ^ 2 ^ m) ^ 2 ^ s * x +
          (x ^ 2 ^ m) ^ (2 ^ s + 1) := by
      rw [pow_succ, pow_succ, add_pow_two_pow]
      ring
    have hp1 : (x ^ (2 ^ s + 1)) ^ 2 ^ m = (x ^ 2 ^ m) ^ (2 ^ s + 1) := by
      rw [← pow_mul, mul_comm (2 ^ s + 1) (2 ^ m), pow_mul]
    have hp2 : (x ^ (2 ^ m * (2 ^ s + 1))) ^ 2 ^ m = (x ^ (2 ^ m) ^ 2) ^ (2 ^ s + 1) := by
      rw [← pow_mul, mul_comm (2 ^ m * (2 ^ s + 1)) (2 ^ m), ← mul_assoc, pow_two, pow_mul]
    calc
      (x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1))) ^ 2 ^ m
        = (x ^ (2 ^ s + 1)) ^ 2 ^ m + (x ^ (2 ^ m * (2 ^ s + 1))) ^ 2 ^ m :=
            add_pow_two_pow m _ _
      _ = (x ^ 2 ^ m) ^ (2 ^ s + 1) + (x ^ (2 ^ m) ^ 2) ^ (2 ^ s + 1) := by rw [hp1, hp2]
      _ = (x ^ 2 ^ m) ^ (2 ^ s + 1) + (x + x ^ 2 ^ m) ^ (2 ^ s + 1) := by rw [hsq]
      _ = x ^ (2 ^ s + 1) + x ^ 2 ^ s * x ^ 2 ^ m + (x ^ 2 ^ m) ^ 2 ^ s * x +
            ((x ^ 2 ^ m) ^ (2 ^ s + 1) + (x ^ 2 ^ m) ^ (2 ^ s + 1)) := by
            rw [hxq]; ring
      _ = x ^ (2 ^ s + 1) + x ^ 2 ^ s * x ^ 2 ^ m + (x ^ 2 ^ m) ^ 2 ^ s * x := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = x ^ (2 ^ s + 1) * (1 + r + r ^ 2 ^ s) := by
            rw [hr, mul_pow, pow_succ]; ring

private lemma charTwo_cross_identity {R : Type*} [CommRing R] [CharP R 2] (r t A B : R) :
    (1 + r + A) * (1 + t * B) + (1 + t + B) * (1 + r * A) =
      (1 + A + A * B) * (r + t) + (1 + r + r * t) * (A + B) + (A + B) * (r + t) := by
  rw [← sub_eq_zero]
  calc
    (1 + r + A) * (1 + t * B) + (1 + t + B) * (1 + r * A) -
        ((1 + A + A * B) * (r + t) + (1 + r + r * t) * (A + B) + (A + B) * (r + t))
      = (2 : R) * (1 - r * A - r * B - A * t) := by ring
    _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul]

/-- On a cubic extension `L / K` with `Nat.card K = 2 ^ m`, if `0 < m`, `0 < s`, and
`Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1)`, then `x ↦ x ^ (2 ^ s + 1) + x ^ (2 ^ m * (2 ^ s + 1))`
is injective on `Papers.arxiv_2608_09754.traceKernel K L`. -/
theorem eq_of_add_pow_mul_eq_of_mem_traceKernel {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hK : Nat.card K = 2 ^ m) (hKL : Module.finrank K L = 3)
    (hcop : Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1))
    {x₁ x₂ : L} (hx₁ : x₁ ∈ traceKernel K L) (hx₂ : x₂ ∈ traceKernel K L)
    (heq : x₁ ^ (2 ^ s + 1) + x₁ ^ (2 ^ m * (2 ^ s + 1)) =
      x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1))) :
    x₁ = x₂ := by
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  have hperm := isPermutation_X_pow_add_one_of_cubic hK hKL hcop
  have hpos_m : 2 ^ m * (2 ^ s + 1) ≠ 0 := by positivity
  by_cases hx₁0 : x₁ = 0
  · subst hx₁0
    simp only [zero_pow (Nat.succ_ne_zero _), zero_pow hpos_m, add_zero] at heq
    by_contra hx₂0
    exact add_pow_mul_ne_zero_of_mem_traceKernel hK hKL hcop hx₂ (Ne.symm hx₂0) heq.symm
  by_cases hx₂0 : x₂ = 0
  · subst hx₂0
    simp only [zero_pow (Nat.succ_ne_zero _), zero_pow hpos_m, add_zero] at heq
    exact absurd heq (add_pow_mul_ne_zero_of_mem_traceKernel hK hKL hcop hx₁ hx₁0)
  have hg₂_ne : x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1)) ≠ 0 :=
    add_pow_mul_ne_zero_of_mem_traceKernel hK hKL hcop hx₂ hx₂0
  set r := x₁ ^ 2 ^ m / x₁
  set t := x₂ ^ 2 ^ m / x₂
  obtain ⟨hg₁, hgq₁⟩ := traceKernel_ratio_identities (s := s) hK hKL hx₁ hx₁0
  obtain ⟨hg₂, hgq₂⟩ := traceKernel_ratio_identities (s := s) hK hKL hx₂ hx₂0
  by_cases hrt : r + t = 0
  · have hr_eq : r = t := CharTwo.add_eq_zero.mp hrt
    set u₀ := x₁ / x₂
    have hu₀_x : x₁ = u₀ * x₂ := (div_mul_cancel₀ x₁ hx₂0).symm
    have hu₀_q : u₀ ^ 2 ^ m = u₀ := by
      have hdiv : x₁ ^ 2 ^ m * x₂ = x₂ ^ 2 ^ m * x₁ := by
        have hr' : x₁ ^ 2 ^ m / x₁ = x₂ ^ 2 ^ m / x₂ := hr_eq
        rw [div_eq_div_iff hx₁0 hx₂0] at hr'
        exact hr'
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ hx₂0) hx₂0]
      linear_combination hdiv
    have hg_u₀ : x₁ ^ (2 ^ s + 1) + x₁ ^ (2 ^ m * (2 ^ s + 1)) =
        u₀ ^ (2 ^ s + 1) * (x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1))) := by
      rw [hu₀_x, mul_pow, pow_mul, mul_pow, hu₀_q, mul_pow, ← pow_mul]
      ring
    have hu₀_pow : u₀ ^ (2 ^ s + 1) = 1 := by
      apply mul_right_cancel₀ hg₂_ne
      rw [one_mul, ← hg_u₀, heq]
    have hu₀_one : u₀ = 1 :=
      hperm.1 (by simpa only [eval_pow, eval_X, one_pow] using hu₀_pow)
    rw [hu₀_x, hu₀_one, one_mul]
  · have hcross : (1 + r + r ^ 2 ^ s) * (1 + t * t ^ 2 ^ s) =
        (1 + t + t ^ 2 ^ s) * (1 + r * r ^ 2 ^ s) := by
      have hmul : (x₁ ^ (2 ^ s + 1) + x₁ ^ (2 ^ m * (2 ^ s + 1))) ^ 2 ^ m *
            (x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1))) =
          (x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1))) ^ 2 ^ m *
            (x₁ ^ (2 ^ s + 1) + x₁ ^ (2 ^ m * (2 ^ s + 1))) := by
        rw [heq]
      rw [hgq₁, hgq₂, hg₁, hg₂, pow_succ' r (2 ^ s), pow_succ' t (2 ^ s)] at hmul
      have hnz : x₁ ^ (2 ^ s + 1) * x₂ ^ (2 ^ s + 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hx₁0) (pow_ne_zero _ hx₂0)
      apply mul_left_cancel₀ hnz
      linear_combination hmul
    set A := r ^ 2 ^ s
    set B := t ^ 2 ^ s
    have hAB : A + B = (r + t) ^ 2 ^ s := (add_pow_two_pow s r t).symm
    have hAB_ne : A + B ≠ 0 := by
      rw [hAB]
      exact pow_ne_zero _ hrt
    have hsum0 : (1 + A + A * B) * (r + t) + (1 + r + r * t) * (A + B) + (A + B) * (r + t) = 0 := by
      rw [← charTwo_cross_identity, CharTwo.add_eq_zero]
      exact hcross
    set z := (1 + r + r * t) / (r + t)
    have hz_pow : z ^ 2 ^ s = (1 + A + A * B) / (A + B) := by
      rw [div_pow, ← hAB, add_pow_two_pow, add_pow_two_pow, one_pow, mul_pow]
    have hz_eq : z ^ 2 ^ s + z + 1 = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero hAB_ne hrt)
      calc
        (z ^ 2 ^ s + z + 1) * ((A + B) * (r + t))
          = (z ^ 2 ^ s * (A + B)) * (r + t) + (z * (r + t)) * (A + B) + (A + B) * (r + t) := by
              ring
        _ = (1 + A + A * B) * (r + t) + (1 + r + r * t) * (A + B) + (A + B) * (r + t) := by
              rw [hz_pow, div_mul_cancel₀ _ hAB_ne, div_mul_cancel₀ _ hrt]
        _ = 0 * ((A + B) * (r + t)) := by rw [hsum0, zero_mul]
    have hz_2s : z ^ 2 ^ (2 * s) = z := by
      have h2 := congrArg (· ^ 2 ^ s) hz_eq
      rw [zero_pow (pow_ne_zero s two_ne_zero), add_pow_two_pow, add_pow_two_pow, one_pow,
        ← pow_mul, ← pow_add, ← two_mul] at h2
      have hadd := congrArg₂ (· + ·) h2 hz_eq
      rw [add_zero] at hadd
      have hcancel : z ^ 2 ^ (2 * s) + z ^ 2 ^ s + 1 + (z ^ 2 ^ s + z + 1) =
          z ^ 2 ^ (2 * s) + z := by
        calc
          z ^ 2 ^ (2 * s) + z ^ 2 ^ s + 1 + (z ^ 2 ^ s + z + 1)
            = z ^ 2 ^ (2 * s) + z + (z ^ 2 ^ s + z ^ 2 ^ s) + (1 + 1) := by ac_rfl
          _ = z ^ 2 ^ (2 * s) + z := by
            rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
      rw [hcancel, CharTwo.add_eq_zero] at hadd
      exact hadd
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
    have hL3 : Nat.card L = (2 ^ m) ^ 3 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hK, hKL]
    have hdeg : Module.finrank (ZMod 2) L = 3 * m :=
      finrank_zmod_two_of_natCard_eq_two_pow_cube hL3
    have hv : multiplicity 2 (3 * m) ≤ multiplicity 2 s :=
      (coprime_two_pow_add_one_two_pow_sub_one_iff hs (by positivity)).mp hcop
    have hgcd : Nat.gcd (2 * s) (3 * m) = Nat.gcd s (3 * m) :=
      gcd_two_mul_three_mul_eq hm hs hv
    have hz_s : z ^ 2 ^ s = z := by
      have hz_mem : z ∈ IntermediateField.frobeniusPow (ZMod 2) L (2 * s) := by
        rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
        exact hz_2s
      rw [IntermediateField.frobeniusPow_eq_gcd (2 * s), hdeg, hgcd, ← hdeg,
        ← IntermediateField.frobeniusPow_eq_gcd s, IntermediateField.mem_frobeniusPow,
        Nat.card_zmod] at hz_mem
      exact hz_mem
    rw [hz_s, CharTwo.add_self_eq_zero, zero_add] at hz_eq
    exact (one_ne_zero hz_eq).elim

/-- On a cubic extension `L / K` with `Nat.card K = 2 ^ m`, if `0 < m`, `0 < s`, and
`Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1)`, then `x₁ ^ (2 ^ s + 1) + x₂ ^ (2 ^ s + 1)` cannot
equal `algebraMap K L w` for `x₁, x₂ ∈ traceKernel K L` and nonzero `w : K`. -/
theorem add_pow_ne_algebraMap_of_mem_traceKernel {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hK : Nat.card K = 2 ^ m) (hKL : Module.finrank K L = 3)
    (hcop : Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1))
    {x₁ x₂ : L} (hx₁ : x₁ ∈ traceKernel K L) (hx₂ : x₂ ∈ traceKernel K L)
    {w : K} (hw : w ≠ 0) :
    x₁ ^ (2 ^ s + 1) + x₂ ^ (2 ^ s + 1) ≠ algebraMap K L w := by
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  intro heq
  have hpow := congrArg (· ^ 2 ^ m) heq
  rw [add_pow_two_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ s + 1) (2 ^ m)] at hpow
  have hwq : (algebraMap K L w) ^ 2 ^ m = algebraMap K L w := by
    simpa [one_mul] using pow_two_pow_mul_algebraMap (L := L) hK 1 w
  rw [hwq, ← heq] at hpow
  have hg_eq : x₁ ^ (2 ^ s + 1) + x₁ ^ (2 ^ m * (2 ^ s + 1)) =
      x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1)) := by
    rw [← CharTwo.add_eq_zero]
    calc
      x₁ ^ (2 ^ s + 1) + x₁ ^ (2 ^ m * (2 ^ s + 1)) +
          (x₂ ^ (2 ^ s + 1) + x₂ ^ (2 ^ m * (2 ^ s + 1)))
        = (x₁ ^ (2 ^ m * (2 ^ s + 1)) + x₂ ^ (2 ^ m * (2 ^ s + 1))) +
            (x₁ ^ (2 ^ s + 1) + x₂ ^ (2 ^ s + 1)) := by ac_rfl
      _ = 0 := by rw [hpow, CharTwo.add_self_eq_zero]
  have hx_eq : x₁ = x₂ :=
    eq_of_add_pow_mul_eq_of_mem_traceKernel hm hs hK hKL hcop hx₁ hx₂ hg_eq
  rw [hx_eq, CharTwo.add_self_eq_zero] at heq
  exact hw ((algebraMap K L).injective (heq.symm.trans (map_zero (algebraMap K L)).symm))

end TraceKernelEngine

section PermutationTheorems

universe u

private lemma isPermutation_congr {R : Type*} [Semiring R] {f g : R[X]}
    (h : ∀ x : R, f.eval x = g.eval x) : f.IsPermutation ↔ g.IsPermutation := by
  have hfn : (fun x : R ↦ f.eval x) = (fun x : R ↦ g.eval x) := funext h
  rw [isPermutation_iff, isPermutation_iff, hfn]

private lemma with_cubic_subfield {F : Type u} [Field F] [Finite F] {m : ℕ}
    (hF : Nat.card F = (2 ^ m) ^ 3) {P : Prop}
    (hP : ∀ {K : Type u} [Field K] [Algebra K F],
      Nat.card K = 2 ^ m → Module.finrank K F = 3 → P) : P := by
  have hF2 : Nat.card F = 2 ^ (3 * m) := by rw [hF, ← pow_mul, mul_comm m 3]
  have _ : CharP F 2 := charP_two_of_natCard_eq_two_pow hF2
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  exact hP (K := IntermediateField.frobeniusPow (ZMod 2) F m)
    (natCard_frobeniusPow_two hF) (finrank_frobeniusPow_two hF)

/-- Relative cubic-extension permutation criterion for
`Papers.arxiv_2608_09754.tracePentanomial (2 ^ m) k i` for any `i : ℕ`. -/
theorem isPermutation_tracePentanomial_iff_of_finrank {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) (i : ℕ) :
    (tracePentanomial (2 ^ m) k i : L[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  obtain ⟨_, _⟩ := charP_of_cubic (L := L) hK
  constructor
  · intro hperm
    have hinjK : Function.Injective (fun u : K ↦ (X ^ (2 ^ k + 1) : K[X]).eval u) := by
      intro u₁ u₂ hu
      simp only [eval_pow, eval_X] at hu
      have hev : (tracePentanomial (2 ^ m) k i).eval (algebraMap K L u₁) =
          (tracePentanomial (2 ^ m) k i).eval (algebraMap K L u₂) := by
        rw [eval_tracePentanomial_algebraMap hK hKL, eval_tracePentanomial_algebraMap hK hKL, hu]
      exact (algebraMap K L).injective (hperm.1 hev)
    have hpermK : (X ^ (2 ^ k + 1) : K[X]).IsPermutation :=
      isPermutation_iff_injective.mpr hinjK
    rw [FiniteField.isPermutation_X_pow_iff (by positivity : 0 < 2 ^ k + 1), hK] at hpermK
    exact hpermK
  · intro hcop
    rw [isPermutation_iff_injective]
    let c := (3 - i % 3) % 3
    have hdvd : 3 ∣ i + c := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hdvd with ⟨t, ht⟩
    set s := k + c * m with hs_def
    have hs : 0 < s := by omega
    have hcop_s : Nat.Coprime (2 ^ s + 1) (2 ^ (3 * m) - 1) :=
      coprime_two_pow_add_mul_sub_one_of_coprime hm hk c hcop
    have hperm_s := isPermutation_X_pow_add_one_of_cubic hK hKL hcop_s
    have hperm_k : (X ^ (2 ^ k + 1) : K[X]).IsPermutation := by
      rw [FiniteField.isPermutation_X_pow_iff (by positivity : 0 < 2 ^ k + 1), hK]
      exact hcop
    have hshift : ∀ (u : K) (x : L), x ∈ traceKernel K L →
        ((tracePentanomial (2 ^ m) k i).eval (algebraMap K L u + x)) ^ 2 ^ (c * m) =
          x ^ (2 ^ s + 1) + algebraMap K L (u ^ (2 ^ k + 1)) := by
      intro u x hx
      rw [eval_tracePentanomial_add_traceKernel hK hKL k i u hx, add_pow_two_pow,
        pow_two_pow_mul_algebraMap hK c]
      have hpow_x : (x ^ (2 ^ k + (2 ^ m) ^ i)) ^ 2 ^ (c * m) = x ^ (2 ^ s + 1) := by
        have hcm : 2 ^ (c * m) = (2 ^ m) ^ c := by rw [← pow_mul, mul_comm m c]
        have hs_eq : 2 ^ k * 2 ^ (c * m) = 2 ^ s := by rw [← pow_add, ← hs_def]
        have hqi : (2 ^ m) ^ i * 2 ^ (c * m) = (2 ^ m) ^ (3 * t) := by
          rw [hcm, ← pow_add, ht]
        rw [← pow_mul, Nat.add_mul, hs_eq, hqi, pow_add, pow_two_pow_mul_three_eq hK hKL t x,
          ← pow_succ]
      rw [hpow_x]
    intro y₁ y₂ hy
    have hy' : (tracePentanomial (2 ^ m) k i).eval y₁ =
        (tracePentanomial (2 ^ m) k i).eval y₂ := hy
    obtain ⟨x₁, hx₁, hy₁⟩ := mem_traceCoset_iff.mp
      ((mem_traceCoset_iff_trace_eq hKL).mpr (rfl : Algebra.trace K L y₁ = Algebra.trace K L y₁))
    obtain ⟨x₂, hx₂, hy₂⟩ := mem_traceCoset_iff.mp
      ((mem_traceCoset_iff_trace_eq hKL).mpr (rfl : Algebra.trace K L y₂ = Algebra.trace K L y₂))
    set u := Algebra.trace K L y₁
    set v := Algebra.trace K L y₂
    have hpow_eq : x₁ ^ (2 ^ s + 1) + algebraMap K L (u ^ (2 ^ k + 1)) =
        x₂ ^ (2 ^ s + 1) + algebraMap K L (v ^ (2 ^ k + 1)) := by
      rw [← hshift u x₁ hx₁, ← hshift v x₂ hx₂, ← hy₁, ← hy₂, hy']
    by_cases huv : u = v
    · rw [huv] at hpow_eq
      have hx_pow : x₁ ^ (2 ^ s + 1) = x₂ ^ (2 ^ s + 1) := add_right_cancel hpow_eq
      have hx_eq : x₁ = x₂ :=
        hperm_s.1 (by simpa only [eval_pow, eval_X] using hx_pow)
      rw [hy₁, hy₂, huv, hx_eq]
    · have huv_pow : u ^ (2 ^ k + 1) ≠ v ^ (2 ^ k + 1) := by
        intro heq
        exact huv (hperm_k.1 (by simpa only [eval_pow, eval_X] using heq))
      have hw : u ^ (2 ^ k + 1) + v ^ (2 ^ k + 1) ≠ 0 := by
        rwa [ne_eq, CharTwo.add_eq_zero]
      have hbad : x₁ ^ (2 ^ s + 1) + x₂ ^ (2 ^ s + 1) =
          algebraMap K L (u ^ (2 ^ k + 1) + v ^ (2 ^ k + 1)) := by
        rw [map_add, ← CharTwo.add_eq_zero]
        calc
          x₁ ^ (2 ^ s + 1) + x₂ ^ (2 ^ s + 1) +
              (algebraMap K L (u ^ (2 ^ k + 1)) + algebraMap K L (v ^ (2 ^ k + 1)))
            = (x₁ ^ (2 ^ s + 1) + algebraMap K L (u ^ (2 ^ k + 1))) +
                (x₂ ^ (2 ^ s + 1) + algebraMap K L (v ^ (2 ^ k + 1))) := by ac_rfl
          _ = 0 := by rw [hpow_eq, CharTwo.add_self_eq_zero]
      exact absurd hbad (add_pow_ne_algebraMap_of_mem_traceKernel hm hs hK hKL hcop_s hx₁ hx₂ hw)

/-- Relative cubic-extension permutation criterion for
`Papers.arxiv_2608_09754.pentanomialF1 (2 ^ m) k`. -/
theorem isPermutation_pentanomialF1_iff_of_finrank {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) :
    (pentanomialF1 (2 ^ m) k : L[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) := by
  rw [isPermutation_congr (eval_pentanomialF1_eq_tracePentanomial hK k)]
  exact isPermutation_tracePentanomial_iff_of_finrank hm hk hK hKL 0

/-- Relative cubic-extension permutation criterion for
`Papers.arxiv_2608_09754.pentanomialF2 (2 ^ m) k`. -/
theorem isPermutation_pentanomialF2_iff_of_finrank {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) :
    (pentanomialF2 (2 ^ m) k : L[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) := by
  rw [isPermutation_congr (eval_pentanomialF2_eq_tracePentanomial hK hKL k)]
  exact isPermutation_tracePentanomial_iff_of_finrank hm hk hK hKL 1

/-- Relative cubic-extension permutation criterion for
`Papers.arxiv_2608_09754.pentanomialF3 (2 ^ m) k`. -/
theorem isPermutation_pentanomialF3_iff_of_finrank {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = 2 ^ m)
    (hKL : Module.finrank K L = 3) :
    (pentanomialF3 (2 ^ m) k : L[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) := by
  rw [isPermutation_congr (eval_pentanomialF3_eq_tracePentanomial hK hKL k)]
  exact isPermutation_tracePentanomial_iff_of_finrank hm hk hK hKL 2

/-- Over any finite field `F` of cardinality `(2 ^ m) ^ 3` (`0 < m`, `0 < k`) and any `i : ℕ`,
`Papers.arxiv_2608_09754.tracePentanomial (2 ^ m) k i` is a permutation polynomial of `F`
if and only if `Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`. -/
theorem isPermutation_tracePentanomial_iff {F : Type*} [Field F] [Finite F] {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hF : Nat.card F = (2 ^ m) ^ 3) (i : ℕ) :
    (tracePentanomial (2 ^ m) k i : F[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  with_cubic_subfield hF fun hK hKL ↦ isPermutation_tracePentanomial_iff_of_finrank hm hk hK hKL i

/-- Over any finite field `F` of cardinality `(2 ^ m) ^ 3` (`0 < m`, `0 < k`), the first
pentanomial `Papers.arxiv_2608_09754.pentanomialF1 (2 ^ m) k` is a permutation polynomial of `F`
if and only if `Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`. -/
theorem isPermutation_pentanomialF1_iff {F : Type*} [Field F] [Finite F] {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hF : Nat.card F = (2 ^ m) ^ 3) :
    (pentanomialF1 (2 ^ m) k : F[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  with_cubic_subfield hF fun hK hKL ↦ isPermutation_pentanomialF1_iff_of_finrank hm hk hK hKL

/-- Over any finite field `F` of cardinality `(2 ^ m) ^ 3` (`0 < m`, `0 < k`), the second
pentanomial `Papers.arxiv_2608_09754.pentanomialF2 (2 ^ m) k` is a permutation polynomial of `F`
if and only if `Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`. -/
theorem isPermutation_pentanomialF2_iff {F : Type*} [Field F] [Finite F] {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hF : Nat.card F = (2 ^ m) ^ 3) :
    (pentanomialF2 (2 ^ m) k : F[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  with_cubic_subfield hF fun hK hKL ↦ isPermutation_pentanomialF2_iff_of_finrank hm hk hK hKL

/-- Over any finite field `F` of cardinality `(2 ^ m) ^ 3` (`0 < m`, `0 < k`), the third
pentanomial `Papers.arxiv_2608_09754.pentanomialF3 (2 ^ m) k` is a permutation polynomial of `F`
if and only if `Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`. -/
theorem isPermutation_pentanomialF3_iff {F : Type*} [Field F] [Finite F] {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hF : Nat.card F = (2 ^ m) ^ 3) :
    (pentanomialF3 (2 ^ m) k : F[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  with_cubic_subfield hF fun hK hKL ↦ isPermutation_pentanomialF3_iff_of_finrank hm hk hK hKL

/-- Resolution of the Zhang–Zheng–Wang–Peng–Li conjecture: over any finite field `F` of cardinality
`(2 ^ m) ^ 3` (`0 < m`, `0 < k`), both `pentanomialF1 (2 ^ m) k` and the `(2 ^ k + 1) * 2 ^ m`
form of `pentanomialF2 (2 ^ m) k` are permutation polynomials of `F` if and only if
`Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`. -/
theorem zhang_et_al_conjecture {F : Type*} [Field F] [Finite F] {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hF : Nat.card F = (2 ^ m) ^ 3) :
    ((pentanomialF1 (2 ^ m) k : F[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)) ∧
      ((X ^ (2 ^ k + 1) + X ^ ((2 ^ k + 1) * 2 ^ m) + X ^ (2 ^ m + 2 ^ k) +
          X ^ ((2 ^ m) ^ 2 + 2 ^ k) + X ^ (2 ^ k * (2 ^ m) ^ 2 + 2 ^ m) : F[X]).IsPermutation ↔
        Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)) := by
  refine ⟨isPermutation_pentanomialF1_iff hm hk hF, ?_⟩
  rw [pentanomialF2_eq_conjecture]
  exact isPermutation_pentanomialF2_iff hm hk hF

/-- Over any finite field `F` of cardinality `(2 ^ m) ^ 3` (`0 < m`, `0 < k`), for `i ∈ {0, 1, 2}`,
`Papers.arxiv_2608_09754.tracePentanomial (2 ^ m) k i` is a permutation polynomial of `F`
if and only if `Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`. -/
theorem isPermutation_tracePentanomial_of_mem_iff {F : Type*} [Field F] [Finite F] {m k i : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hF : Nat.card F = (2 ^ m) ^ 3) (hi : i ∈ ({0, 1, 2} : Set ℕ)) :
    (tracePentanomial (2 ^ m) k i : F[X]).IsPermutation ↔ Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) := by
  rcases hi with rfl | rfl | rfl
  · exact isPermutation_tracePentanomial_iff hm hk hF 0
  · exact isPermutation_tracePentanomial_iff hm hk hF 1
  · exact isPermutation_tracePentanomial_iff hm hk hF 2

private lemma natCard_galoisField_two_three_mul {m : ℕ} (hm : 0 < m) :
    Nat.card (GaloisField 2 (3 * m)) = (2 ^ m) ^ 3 := by
  rw [GaloisField.card 2 (3 * m) (by omega), mul_comm 3 m, pow_mul]

/-- Canonical `GaloisField 2 (3 * m)` permutation criterion for
`Papers.arxiv_2608_09754.pentanomialF1`. -/
theorem isPermutation_pentanomialF1_galoisField_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (pentanomialF1 (2 ^ m) k : (GaloisField 2 (3 * m))[X]).IsPermutation ↔
      Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  isPermutation_pentanomialF1_iff hm hk (natCard_galoisField_two_three_mul hm)

/-- Canonical `GaloisField 2 (3 * m)` permutation criterion for
`Papers.arxiv_2608_09754.pentanomialF2`. -/
theorem isPermutation_pentanomialF2_galoisField_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (pentanomialF2 (2 ^ m) k : (GaloisField 2 (3 * m))[X]).IsPermutation ↔
      Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  isPermutation_pentanomialF2_iff hm hk (natCard_galoisField_two_three_mul hm)

/-- Canonical `GaloisField 2 (3 * m)` permutation criterion for
`Papers.arxiv_2608_09754.pentanomialF3`. -/
theorem isPermutation_pentanomialF3_galoisField_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (pentanomialF3 (2 ^ m) k : (GaloisField 2 (3 * m))[X]).IsPermutation ↔
      Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  isPermutation_pentanomialF3_iff hm hk (natCard_galoisField_two_three_mul hm)

/-- Canonical `GaloisField 2 (3 * m)` permutation criterion for
`Papers.arxiv_2608_09754.tracePentanomial`. -/
theorem isPermutation_tracePentanomial_galoisField_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (i : ℕ) :
    (tracePentanomial (2 ^ m) k i : (GaloisField 2 (3 * m))[X]).IsPermutation ↔
      Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) :=
  isPermutation_tracePentanomial_iff hm hk (natCard_galoisField_two_three_mul hm) i

/-- Positive concrete witness on `GaloisField 2 6` (`q = 4`, `k = 2`, `gcd(5, 3) = 1`):
`Papers.arxiv_2608_09754.pentanomialF1 4 2` is a permutation polynomial of `GaloisField 2 6`. -/
theorem isPermutation_pentanomialF1_galoisField_two_six :
    (pentanomialF1 4 2 : (GaloisField 2 6)[X]).IsPermutation :=
  (isPermutation_pentanomialF1_galoisField_iff (m := 2) (k := 2) (by decide) (by decide)).mpr
    (by decide)

/-- Positive concrete witness on `GaloisField 2 6` (`q = 4`, `k = 2`, `gcd(5, 3) = 1`):
`Papers.arxiv_2608_09754.pentanomialF2 4 2` is a permutation polynomial of `GaloisField 2 6`. -/
theorem isPermutation_pentanomialF2_galoisField_two_six :
    (pentanomialF2 4 2 : (GaloisField 2 6)[X]).IsPermutation :=
  (isPermutation_pentanomialF2_galoisField_iff (m := 2) (k := 2) (by decide) (by decide)).mpr
    (by decide)

/-- Positive concrete witness on `GaloisField 2 6` (`q = 4`, `k = 2`, `gcd(5, 3) = 1`):
`Papers.arxiv_2608_09754.pentanomialF3 4 2` is a permutation polynomial of `GaloisField 2 6`. -/
theorem isPermutation_pentanomialF3_galoisField_two_six :
    (pentanomialF3 4 2 : (GaloisField 2 6)[X]).IsPermutation :=
  (isPermutation_pentanomialF3_galoisField_iff (m := 2) (k := 2) (by decide) (by decide)).mpr
    (by decide)

/-- Negative concrete witness on `GaloisField 2 6` (`q = 4`, `k = 1`, `gcd(3, 3) = 3 ≠ 1`):
`Papers.arxiv_2608_09754.pentanomialF1 4 1` is not a permutation polynomial of `GaloisField 2 6`. -/
theorem not_isPermutation_pentanomialF1_galoisField_two_six :
    ¬ (pentanomialF1 4 1 : (GaloisField 2 6)[X]).IsPermutation := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide]
  exact (isPermutation_pentanomialF1_galoisField_iff (m := 2) (k := 1)
    (by decide) (by decide)).not.mpr (by decide)

/-- Negative concrete witness on `GaloisField 2 6` (`q = 4`, `k = 1`, `gcd(3, 3) = 3 ≠ 1`):
`Papers.arxiv_2608_09754.pentanomialF2 4 1` is not a permutation polynomial of `GaloisField 2 6`. -/
theorem not_isPermutation_pentanomialF2_galoisField_two_six :
    ¬ (pentanomialF2 4 1 : (GaloisField 2 6)[X]).IsPermutation := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide]
  exact (isPermutation_pentanomialF2_galoisField_iff (m := 2) (k := 1)
    (by decide) (by decide)).not.mpr (by decide)

/-- Negative concrete witness on `GaloisField 2 6` (`q = 4`, `k = 1`, `gcd(3, 3) = 3 ≠ 1`):
`Papers.arxiv_2608_09754.pentanomialF3 4 1` is not a permutation polynomial of `GaloisField 2 6`. -/
theorem not_isPermutation_pentanomialF3_galoisField_two_six :
    ¬ (pentanomialF3 4 1 : (GaloisField 2 6)[X]).IsPermutation := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide]
  exact (isPermutation_pentanomialF3_galoisField_iff (m := 2) (k := 1)
    (by decide) (by decide)).not.mpr (by decide)

end PermutationTheorems

end Papers.arxiv_2608_09754
