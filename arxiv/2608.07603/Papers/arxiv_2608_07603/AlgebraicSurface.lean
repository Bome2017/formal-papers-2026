module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Order.Real

/-!
# Algebraic Containment for Rational Surfaces and Irreducible Arc Specialization

Formalizes the algebraic-elimination and specialization arguments from the proof of the
algebraicity theorem in Grigoriy Yakovlev's *Mathematical Billiards* (`arXiv:2608.07603`):

1. **Monomial dimension counts**: defines the bounded-degree exponent sets `monomialExpsTwo`
   and `monomialExpsThree`, computes their exact cardinalities (including the cubic count
   $N^2 + 1 + N(N^2 + 11)/6$), and establishes the growth dominance
   `exists_card_monomialExpsTwo_lt_three`.
2. **Algebraic containment of rational surfaces**: proves the field-agnostic elimination
   theorem `rational_surface_contained_in_algebraic_surface_field` and specializes it to `ℝ`
   (both away from denominator zeros and globally when denominators are everywhere nonzero)
   and to `ℂ`.
3. **Constant-level specialization and irreducible factor extraction**: factors out powers of
   the parameter hyperplane $(X_2 - L_0)$ to restrict a vanishing trivariate polynomial along a
   non-constant real-analytic parameter function to a nonzero bivariate polynomial, and extracts
   an irreducible bivariate polynomial factor vanishing identically along an analytic arc.

## Main declarations

- `Papers.arxiv_2608_07603.monomialExpsTwo`
- `Papers.arxiv_2608_07603.monomialExpsThree`
- `Papers.arxiv_2608_07603.two_mul_card_monomialExpsTwo`
- `Papers.arxiv_2608_07603.six_mul_card_monomialExpsThree`
- `Papers.arxiv_2608_07603.card_monomialExpsThree_eq`
- `Papers.arxiv_2608_07603.exists_card_monomialExpsTwo_lt_three`
- `Papers.arxiv_2608_07603.rational_surface_contained_in_algebraic_surface_field`
- `Papers.arxiv_2608_07603.rational_surface_contained_in_algebraic_surface`
- `Papers.arxiv_2608_07603.rational_surface_contained_in_algebraic_surface_univ`
- `Papers.arxiv_2608_07603.rational_surface_contained_in_algebraic_surface_complex`
- `Papers.arxiv_2608_07603.exists_bivariate_eval_eq_zero_of_trivariate_on_open`
- `Papers.arxiv_2608_07603.exists_bivariate_eval_eq_zero_of_trivariate`
- `Papers.arxiv_2608_07603.exists_irreducible_factor_vanishing_on_analytic_set`
- `Papers.arxiv_2608_07603.exists_irreducible_factor_vanishing_on_analytic_arc`
- `Papers.arxiv_2608_07603.lemma1_degree_bound_counterexample_of_m_lt_n`

## Source correspondence

- `main.tex` lines 180–205: monomial counts $K_1(N)$ and $K_2(N)$,
  Lemma 1 (rational surface containment in an algebraic surface), constant-$L$ specialization, and
  factorization into irreducible bivariate components.

## Formalization Notes

In the proof of Lemma 1 (`main.tex` line 196), the cleared-denominator degree bound $N(m + 2n)$
holds when $m \ge n$ but fails when $m < n$ (witnessed by
`lemma1_degree_bound_counterexample_of_m_lt_n`). Replacing $m + 2n$ with $\max(m + 2n, 3n)$
restores the degree bound and proves Lemma 1 unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open scoped Topology

/-! ### 1. Monomial dimension counts -/

private def mkExpTwo (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma mkExpTwo_zero (a b : ℕ) : mkExpTwo a b 0 = a := by
  simp [mkExpTwo]

@[simp]
private lemma mkExpTwo_one (a b : ℕ) : mkExpTwo a b 1 = b := by
  simp [mkExpTwo]

private def mkExpThree (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp]
private lemma mkExpThree_zero (a b c : ℕ) : mkExpThree a b c 0 = a := by
  simp [mkExpThree]

@[simp]
private lemma mkExpThree_one (a b c : ℕ) : mkExpThree a b c 1 = b := by
  simp [mkExpThree]

@[simp]
private lemma mkExpThree_two (a b c : ℕ) : mkExpThree a b c 2 = c := by
  simp [mkExpThree]

/-- Finite set of exponent vectors `s : Fin 2 →₀ ℕ` of total degree at most `M`. -/
def monomialExpsTwo (M : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.univ.filter fun t : Fin (M + 1) × Fin (M + 1) => t.1.1 + t.2.1 ≤ M).image
    fun t => mkExpTwo t.1.1 t.2.1

/-- Membership in `monomialExpsTwo M` holds if and only if `s 0 + s 1 ≤ M`. -/
@[simp]
theorem mem_monomialExpsTwo (M : ℕ) (s : Fin 2 →₀ ℕ) :
    s ∈ monomialExpsTwo M ↔ s 0 + s 1 ≤ M := by
  rw [monomialExpsTwo, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simpa using ht
  · intro hs
    refine ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), ?_, ?_⟩
    · simp [hs]
    · ext i
      fin_cases i <;> simp

/-- Finite set of exponent vectors `s : Fin 3 →₀ ℕ` of total degree at most `N`. -/
def monomialExpsThree (N : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (Finset.univ.filter fun t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) =>
    t.1.1 + t.2.1.1 + t.2.2.1 ≤ N).image
      fun t => mkExpThree t.1.1 t.2.1.1 t.2.2.1

/-- Membership in `monomialExpsThree N` holds if and only if `s 0 + s 1 + s 2 ≤ N`. -/
@[simp]
theorem mem_monomialExpsThree (N : ℕ) (s : Fin 3 →₀ ℕ) :
    s ∈ monomialExpsThree N ↔ s 0 + s 1 + s 2 ≤ N := by
  rw [monomialExpsThree, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simpa using ht
  · intro hs
    refine ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩, ⟨s 2, by omega⟩), ?_, ?_⟩
    · simp [hs]
    · ext i
      fin_cases i <;> simp

private def diagTwo (M : ℕ) (k : Fin (M + 2)) : Fin 2 →₀ ℕ :=
  mkExpTwo k.1 (M + 1 - k.1)

private lemma diagTwo_injective (M : ℕ) : Function.Injective (diagTwo M) := by
  intro a b hab
  have h0 : diagTwo M a 0 = diagTwo M b 0 := congrArg (fun f => f 0) hab
  simp only [diagTwo, mkExpTwo_zero] at h0
  exact Fin.ext h0

private lemma monomialExpsTwo_succ (M : ℕ) :
    monomialExpsTwo (M + 1) = monomialExpsTwo M ∪ Finset.univ.image (diagTwo M) := by
  ext s
  simp only [mem_monomialExpsTwo, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hs
    rcases Nat.lt_or_eq_of_le hs with hlt | heq
    · left; omega
    · right
      refine ⟨⟨s 0, by omega⟩, ?_⟩
      ext i
      fin_cases i <;> simp [diagTwo, ← heq]
  · rintro (h | ⟨k, rfl⟩)
    · omega
    · have hk : k.1 ≤ M + 1 := Nat.le_of_lt_succ k.2
      simp only [diagTwo, mkExpTwo_zero, mkExpTwo_one]
      omega

private lemma disjoint_monomialExpsTwo_diagTwo (M : ℕ) :
    Disjoint (monomialExpsTwo M) (Finset.univ.image (diagTwo M)) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [mem_monomialExpsTwo] at hs₁
  rcases Finset.mem_image.mp hs₂ with ⟨k, _, rfl⟩
  have hk : k.1 ≤ M + 1 := Nat.le_of_lt_succ k.2
  simp only [diagTwo, mkExpTwo_zero, mkExpTwo_one] at hs₁
  omega

/-- Twice the number of bivariate monomials of degree at most `M` equals `(M + 1) * (M + 2)`. -/
theorem two_mul_card_monomialExpsTwo (M : ℕ) :
    2 * (monomialExpsTwo M).card = (M + 1) * (M + 2) := by
  induction M with
  | zero =>
    have h0 : monomialExpsTwo 0 = {0} := by
      ext s
      simp only [mem_monomialExpsTwo, Finset.mem_singleton, Nat.le_zero]
      constructor
      · intro hs
        ext i
        fin_cases i <;> simp <;> omega
      · rintro rfl
        simp
    rw [h0, Finset.card_singleton]
  | succ M ih =>
    rw [monomialExpsTwo_succ,
      Finset.card_union_of_disjoint (disjoint_monomialExpsTwo_diagTwo M),
      Finset.card_image_of_injective _ (diagTwo_injective M), Finset.card_fin]
    linarith

private def liftTwoToThree (N : ℕ) (t : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  mkExpThree (t 0) (t 1) (N + 1 - (t 0 + t 1))

private lemma liftTwoToThree_injective (N : ℕ) : Function.Injective (liftTwoToThree N) := by
  intro a b hab
  have h0 : liftTwoToThree N a 0 = liftTwoToThree N b 0 := congrArg (fun f => f 0) hab
  have h1 : liftTwoToThree N a 1 = liftTwoToThree N b 1 := congrArg (fun f => f 1) hab
  simp only [liftTwoToThree, mkExpThree_zero, mkExpThree_one] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma monomialExpsThree_succ (N : ℕ) :
    monomialExpsThree (N + 1) =
      monomialExpsThree N ∪ (monomialExpsTwo (N + 1)).image (liftTwoToThree N) := by
  ext s
  simp only [mem_monomialExpsThree, Finset.mem_union, Finset.mem_image, mem_monomialExpsTwo]
  constructor
  · intro hs
    rcases Nat.lt_or_eq_of_le hs with hlt | heq
    · left; omega
    · right
      refine ⟨mkExpTwo (s 0) (s 1), by simp; omega, ?_⟩
      ext i
      fin_cases i <;> simp [liftTwoToThree]; omega
  · rintro (h | ⟨t, ht, rfl⟩)
    · omega
    · simp only [liftTwoToThree, mkExpThree_zero, mkExpThree_one, mkExpThree_two]
      omega

private lemma disjoint_monomialExpsThree_lift (N : ℕ) :
    Disjoint (monomialExpsThree N) ((monomialExpsTwo (N + 1)).image (liftTwoToThree N)) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [mem_monomialExpsThree] at hs₁
  rcases Finset.mem_image.mp hs₂ with ⟨t, ht, rfl⟩
  rw [mem_monomialExpsTwo] at ht
  simp only [liftTwoToThree, mkExpThree_zero, mkExpThree_one, mkExpThree_two] at hs₁
  omega

/-- Six times the number of trivariate monomials of degree at most `N` equals
`(N + 1) * (N + 2) * (N + 3)`. -/
theorem six_mul_card_monomialExpsThree (N : ℕ) :
    6 * (monomialExpsThree N).card = (N + 1) * (N + 2) * (N + 3) := by
  induction N with
  | zero =>
    have h0 : monomialExpsThree 0 = {0} := by
      ext s
      simp only [mem_monomialExpsThree, Finset.mem_singleton, Nat.le_zero]
      constructor
      · intro hs
        ext i
        fin_cases i <;> simp <;> omega
      · rintro rfl
        simp
    rw [h0, Finset.card_singleton]
  | succ N ih =>
    rw [monomialExpsThree_succ,
      Finset.card_union_of_disjoint (disjoint_monomialExpsThree_lift N),
      Finset.card_image_of_injective _ (liftTwoToThree_injective N)]
    have h2 := two_mul_card_monomialExpsTwo (N + 1)
    linarith

/-- Exact cardinality formula for trivariate monomials of degree at most `N`:
`N ^ 2 + 1 + N * (N ^ 2 + 11) / 6`. -/
theorem card_monomialExpsThree_eq (N : ℕ) :
    (monomialExpsThree N).card = N ^ 2 + 1 + N * (N ^ 2 + 11) / 6 := by
  have hdiv : 6 ∣ N * (N ^ 2 + 11) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hr : N % 6 < 6 := Nat.mod_lt N (by norm_num)
    have hN : N = 6 * (N / 6) + N % 6 := (Nat.div_add_mod N 6).symm
    conv_lhs => rw [hN]
    set q := N / 6
    set r := N % 6
    have hpoly : (6 * q + r) * ((6 * q + r) ^ 2 + 11) =
        6 * (36 * q ^ 3 + 18 * q ^ 2 * r + 3 * q * r ^ 2 + 11 * q) + r * (r ^ 2 + 11) := by
      ring
    rw [hpoly, Nat.mul_add_mod]
    interval_cases r <;> norm_num
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6)
  have hmul : 6 * (N ^ 2 + 1 + N * (N ^ 2 + 11) / 6) = 6 * N ^ 2 + 6 + N * (N ^ 2 + 11) := by
    rw [mul_add, mul_add, Nat.mul_div_cancel' hdiv]
  rw [six_mul_card_monomialExpsThree, hmul]
  ring

/-- For every `d : ℕ`, there exists `N > 0` such that the bivariate monomial space of degree
`d * N` has strictly smaller dimension than the trivariate monomial space of degree `N`. -/
theorem exists_card_monomialExpsTwo_lt_three (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ (monomialExpsTwo (d * N)).card < (monomialExpsThree N).card := by
  refine ⟨6 * d ^ 2 + 12, by positivity, ?_⟩
  set N := 6 * d ^ 2 + 12
  apply Nat.lt_of_mul_lt_mul_left (a := 6)
  have h2 := two_mul_card_monomialExpsTwo (d * N)
  have h3 := six_mul_card_monomialExpsThree N
  have h62 : 6 * (monomialExpsTwo (d * N)).card = 3 * ((d * N + 1) * (d * N + 2)) := by
    linarith
  rw [h62, h3]
  have hd : d ≤ d ^ 2 + 1 := by
    rcases d with _ | d
    · norm_num
    · nlinarith
  have h1 : 3 * d ^ 2 ≤ N := by dsimp [N]; linarith
  have h2_bound : 9 * d ≤ 6 * N := by dsimp [N]; linarith
  have hterm1 : 3 * d ^ 2 * N ^ 2 ≤ N ^ 3 := by
    calc
      3 * d ^ 2 * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) h1
      _ = N ^ 3 := by ring
  have hterm2 : 9 * d * N ≤ 6 * N ^ 2 := by
    calc
      9 * d * N ≤ 6 * N * N := Nat.mul_le_mul_right N h2_bound
      _ = 6 * N ^ 2 := by ring
  have hN_pos : 0 < 11 * N := by dsimp [N]; positivity
  calc
    3 * ((d * N + 1) * (d * N + 2))
      = 3 * d ^ 2 * N ^ 2 + 9 * d * N + 6 := by ring
    _ ≤ N ^ 3 + 6 * N ^ 2 + 6 := by linarith
    _ < N ^ 3 + 6 * N ^ 2 + 11 * N + 6 := by linarith
    _ = (N + 1) * (N + 2) * (N + 3) := by ring

/-! ### 2. Algebraic containment of rational surfaces -/

private lemma totalDegree_basisTerm_le {K : Type*} [CommRing K]
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) K) (N : ℕ)
    {s : Fin 3 →₀ ℕ} (hs : s ∈ monomialExpsThree N) :
    (P₁ ^ s 0 * P₂ ^ s 1 * P₃ ^ s 2 *
        Q₁ ^ (N - s 0) * Q₂ ^ (N - s 1) * Q₃ ^ (N - s 2)).totalDegree ≤
      max (max P₁.totalDegree (max P₂.totalDegree P₃.totalDegree) +
          2 * max Q₁.totalDegree (max Q₂.totalDegree Q₃.totalDegree))
        (3 * max Q₁.totalDegree (max Q₂.totalDegree Q₃.totalDegree)) * N := by
  rw [mem_monomialExpsThree] at hs
  set m := max P₁.totalDegree (max P₂.totalDegree P₃.totalDegree)
  set n := max Q₁.totalDegree (max Q₂.totalDegree Q₃.totalDegree)
  set d := max (m + 2 * n) (3 * n)
  have hm₁ : P₁.totalDegree ≤ m := le_max_left _ _
  have hm₂ : P₂.totalDegree ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm₃ : P₃.totalDegree ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn₁ : Q₁.totalDegree ≤ n := le_max_left _ _
  have hn₂ : Q₂.totalDegree ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn₃ : Q₃.totalDegree ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdeg :
      (P₁ ^ s 0 * P₂ ^ s 1 * P₃ ^ s 2 *
          Q₁ ^ (N - s 0) * Q₂ ^ (N - s 1) * Q₃ ^ (N - s 2)).totalDegree ≤
        (s 0 + s 1 + s 2) * m + ((N - s 0) + (N - s 1) + (N - s 2)) * n := by
    have hmul : ∀ a b : MvPolynomial (Fin 2) K,
        (a * b).totalDegree ≤ a.totalDegree + b.totalDegree := MvPolynomial.totalDegree_mul
    have hpow : ∀ (a : MvPolynomial (Fin 2) K) (k : ℕ),
        (a ^ k).totalDegree ≤ k * a.totalDegree := MvPolynomial.totalDegree_pow
    have h1 := (hmul _ _).trans (add_le_add
      ((hmul _ _).trans (add_le_add
        ((hmul _ _).trans (add_le_add
          ((hmul _ _).trans (add_le_add
            ((hmul _ _).trans (add_le_add (hpow P₁ (s 0)) (hpow P₂ (s 1))))
            (hpow P₃ (s 2))))
          (hpow Q₁ (N - s 0))))
        (hpow Q₂ (N - s 1))))
      (hpow Q₃ (N - s 2)))
    have h2 :
        s 0 * P₁.totalDegree + s 1 * P₂.totalDegree + s 2 * P₃.totalDegree +
            (N - s 0) * Q₁.totalDegree + (N - s 1) * Q₂.totalDegree +
            (N - s 2) * Q₃.totalDegree ≤
          (s 0 + s 1 + s 2) * m + ((N - s 0) + (N - s 1) + (N - s 2)) * n := by
      nlinarith
    exact h1.trans h2
  refine hdeg.trans ?_
  set r := N - (s 0 + s 1 + s 2)
  have hr : s 0 + s 1 + s 2 + r = N := Nat.add_sub_of_le hs
  have hq : (N - s 0) + (N - s 1) + (N - s 2) = 2 * N + r := by omega
  rw [hq]
  have hd1 : m + 2 * n ≤ d := le_max_left _ _
  have hd2 : 3 * n ≤ d := le_max_right _ _
  rcases le_total m n with hmn | hnm <;> nlinarith

private lemma eval_clear_denoms {K : Type*} [Field K]
    (p₁ p₂ p₃ q₁ q₂ q₃ : K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hq₃ : q₃ ≠ 0)
    (N : ℕ) (c : K) (s : Fin 3 →₀ ℕ) (hs : s ∈ monomialExpsThree N) :
    (q₁ * q₂ * q₃) ^ N *
        MvPolynomial.eval ![p₁ / q₁, p₂ / q₂, p₃ / q₃] (MvPolynomial.monomial s c) =
      c * (p₁ ^ s 0 * p₂ ^ s 1 * p₃ ^ s 2 *
        q₁ ^ (N - s 0) * q₂ ^ (N - s 1) * q₃ ^ (N - s 2)) := by
  rw [mem_monomialExpsThree] at hs
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hq₁_pow : q₁ ^ N = q₁ ^ s 0 * q₁ ^ (N - s 0) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hq₂_pow : q₂ ^ N = q₂ ^ s 1 * q₂ ^ (N - s 1) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hq₃_pow : q₃ ^ N = q₃ ^ s 2 * q₃ ^ (N - s 2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hp₁ : q₁ ^ s 0 * (p₁ / q₁) ^ s 0 = p₁ ^ s 0 := by
    rw [← mul_pow, mul_div_cancel₀ _ hq₁]
  have hp₂ : q₂ ^ s 1 * (p₂ / q₂) ^ s 1 = p₂ ^ s 1 := by
    rw [← mul_pow, mul_div_cancel₀ _ hq₂]
  have hp₃ : q₃ ^ s 2 * (p₃ / q₃) ^ s 2 = p₃ ^ s 2 := by
    rw [← mul_pow, mul_div_cancel₀ _ hq₃]
  calc
    (q₁ * q₂ * q₃) ^ N *
        (c * ((p₁ / q₁) ^ s 0 * (p₂ / q₂) ^ s 1 * (p₃ / q₃) ^ s 2))
      = c * ((q₁ ^ s 0 * (p₁ / q₁) ^ s 0) * (q₂ ^ s 1 * (p₂ / q₂) ^ s 1) *
          (q₃ ^ s 2 * (p₃ / q₃) ^ s 2) *
          q₁ ^ (N - s 0) * q₂ ^ (N - s 1) * q₃ ^ (N - s 2)) := by
        rw [mul_pow, mul_pow, hq₁_pow, hq₂_pow, hq₃_pow]
        ring
    _ = c * (p₁ ^ s 0 * p₂ ^ s 1 * p₃ ^ s 2 *
          q₁ ^ (N - s 0) * q₂ ^ (N - s 1) * q₃ ^ (N - s 2)) := by
        rw [hp₁, hp₂, hp₃]

/-- Field-agnostic algebraic elimination for a rational surface in 3-space parametrized by two
variables: for any `P₁, P₂, P₃, Q₁, Q₂, Q₃ ∈ K[t₁, t₂]`, there is a nonzero trivariate
polynomial `F ∈ K[x, y, z]` vanishing at `(P₁(t)/Q₁(t), P₂(t)/Q₂(t), P₃(t)/Q₃(t))` whenever all
three denominators are nonzero at `t`. -/
theorem rational_surface_contained_in_algebraic_surface_field
    {K : Type*} [Field K]
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) K) :
    ∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧
      ∀ t : Fin 2 → K,
        MvPolynomial.eval t Q₁ ≠ 0 →
        MvPolynomial.eval t Q₂ ≠ 0 →
        MvPolynomial.eval t Q₃ ≠ 0 →
        MvPolynomial.eval
          ![MvPolynomial.eval t P₁ / MvPolynomial.eval t Q₁,
            MvPolynomial.eval t P₂ / MvPolynomial.eval t Q₂,
            MvPolynomial.eval t P₃ / MvPolynomial.eval t Q₃] F = 0 := by
  classical
  set m := max P₁.totalDegree (max P₂.totalDegree P₃.totalDegree)
  set n := max Q₁.totalDegree (max Q₂.totalDegree Q₃.totalDegree)
  set d := max (m + 2 * n) (3 * n)
  obtain ⟨N, _, hN_lt⟩ := exists_card_monomialExpsTwo_lt_three d
  let basisTerm : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 2) K := fun s =>
    P₁ ^ s 0 * P₂ ^ s 1 * P₃ ^ s 2 * Q₁ ^ (N - s 0) * Q₂ ^ (N - s 1) * Q₃ ^ (N - s 2)
  let evalPoly : (monomialExpsThree N → K) →ₗ[K] MvPolynomial (Fin 2) K :=
    { toFun := fun v => ∑ s : monomialExpsThree N, v s • basisTerm s.1
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let coeffs : MvPolynomial (Fin 2) K →ₗ[K] (monomialExpsTwo (d * N) → K) :=
    { toFun := fun p u => p.coeff u.1
      map_add' := fun p q => by ext u; simp
      map_smul' := fun c p => by ext u; simp }
  let Φ : (monomialExpsThree N → K) →ₗ[K] (monomialExpsTwo (d * N) → K) :=
    coeffs.comp evalPoly
  have hfin : Module.finrank K (monomialExpsTwo (d * N) → K) <
      Module.finrank K (monomialExpsThree N → K) := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hN_lt
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hΦv : Φ v = 0 := LinearMap.mem_ker.mp hv_ker
  have hdeg_eval : (evalPoly v).totalDegree ≤ d * N := by
    refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      (totalDegree_basisTerm_le P₁ P₂ P₃ Q₁ Q₂ Q₃ N s.2)
  have hG_zero : evalPoly v = 0 := by
    ext u
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hu : u ∈ (evalPoly v).support
    · have hle : u.sum (fun _ e => e) ≤ (evalPoly v).totalDegree :=
        MvPolynomial.le_totalDegree hu
      have hmem : u ∈ monomialExpsTwo (d * N) := by
        rw [mem_monomialExpsTwo]
        have hsum : u.sum (fun _ e => e) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        omega
      exact congr_fun hΦv ⟨u, hmem⟩
    · exact MvPolynomial.notMem_support_iff.mp hu
  let F : MvPolynomial (Fin 3) K :=
    ∑ s : monomialExpsThree N, MvPolynomial.monomial s.1 (v s)
  have hF_ne : F ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hv_ne
    intro hF0
    have hc : F.coeff s₀.1 = 0 := by
      simp [hF0]
    have hcoeff : F.coeff s₀.1 = v s₀ := by
      simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs_ne
        have hs_val : s.1 ≠ s₀.1 := fun h => hs_ne (Subtype.ext h)
        simp [hs_val]
      · intro hs₀_mem
        exact False.elim (hs₀_mem (Finset.mem_univ s₀))
    exact hs₀ (hcoeff.symm.trans hc)
  refine ⟨F, hF_ne, fun t hq₁ hq₂ hq₃ => ?_⟩
  have hdenom :
      (MvPolynomial.eval t Q₁ * MvPolynomial.eval t Q₂ * MvPolynomial.eval t Q₃) ^ N ≠ 0 :=
    pow_ne_zero N (mul_ne_zero (mul_ne_zero hq₁ hq₂) hq₃)
  apply mul_left_cancel₀ hdenom
  rw [mul_zero]
  have heval_sum :
      (MvPolynomial.eval t Q₁ * MvPolynomial.eval t Q₂ * MvPolynomial.eval t Q₃) ^ N *
          MvPolynomial.eval
            ![MvPolynomial.eval t P₁ / MvPolynomial.eval t Q₁,
              MvPolynomial.eval t P₂ / MvPolynomial.eval t Q₂,
              MvPolynomial.eval t P₃ / MvPolynomial.eval t Q₃] F =
        MvPolynomial.eval t (evalPoly v) := by
    simp only [F, evalPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_clear_denoms (MvPolynomial.eval t P₁) (MvPolynomial.eval t P₂)
      (MvPolynomial.eval t P₃) (MvPolynomial.eval t Q₁) (MvPolynomial.eval t Q₂)
      (MvPolynomial.eval t Q₃) hq₁ hq₂ hq₃ N (v s) s.1 s.2]
    simp only [basisTerm, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow]
  rw [heval_sum, hG_zero, map_zero]

private lemma exists_eval_ne_zero_three {K : Type*} [Field K] [CharZero K]
    {Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) K} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hQ₃ : Q₃ ≠ 0) :
    ∃ t : Fin 2 → K,
      MvPolynomial.eval t Q₁ ≠ 0 ∧ MvPolynomial.eval t Q₂ ≠ 0 ∧ MvPolynomial.eval t Q₃ ≠ 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_contra h
  push Not at h
  have hprod : Q₁ * Q₂ * Q₃ = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_mul, map_mul, map_zero]
    by_cases h1 : MvPolynomial.eval t Q₁ = 0
    · simp [h1]
    · by_cases h2 : MvPolynomial.eval t Q₂ = 0
      · simp [h2]
      · simp [h t h1 h2]
  exact mul_ne_zero (mul_ne_zero hQ₁ hQ₂) hQ₃ hprod

/-- A real surface parametrized by rational functions of two variables (with nonzero denominators
`Q₁`, `Q₂`, `Q₃`) has a nonempty non-vanishing domain and is contained in a nonzero real algebraic
surface wherever all three denominators are nonzero. -/
theorem rational_surface_contained_in_algebraic_surface
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) ℝ)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hQ₃ : Q₃ ≠ 0) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧
      (∃ t : Fin 2 → ℝ, MvPolynomial.eval t Q₁ ≠ 0 ∧ MvPolynomial.eval t Q₂ ≠ 0 ∧
        MvPolynomial.eval t Q₃ ≠ 0) ∧
      ∀ t : Fin 2 → ℝ,
        MvPolynomial.eval t Q₁ ≠ 0 →
        MvPolynomial.eval t Q₂ ≠ 0 →
        MvPolynomial.eval t Q₃ ≠ 0 →
        MvPolynomial.eval
          ![MvPolynomial.eval t P₁ / MvPolynomial.eval t Q₁,
            MvPolynomial.eval t P₂ / MvPolynomial.eval t Q₂,
            MvPolynomial.eval t P₃ / MvPolynomial.eval t Q₃] F = 0 := by
  obtain ⟨F, hF, hFeval⟩ :=
    rational_surface_contained_in_algebraic_surface_field P₁ P₂ P₃ Q₁ Q₂ Q₃
  exact ⟨F, hF, exists_eval_ne_zero_three hQ₁ hQ₂ hQ₃, hFeval⟩

/-- When the denominators `Q₁`, `Q₂`, `Q₃` never vanish on `ℝ²`, the algebraic surface
containment holds at every parameter point `t : Fin 2 → ℝ`. -/
theorem rational_surface_contained_in_algebraic_surface_univ
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) ℝ)
    (hQ₁ : ∀ t : Fin 2 → ℝ, MvPolynomial.eval t Q₁ ≠ 0)
    (hQ₂ : ∀ t : Fin 2 → ℝ, MvPolynomial.eval t Q₂ ≠ 0)
    (hQ₃ : ∀ t : Fin 2 → ℝ, MvPolynomial.eval t Q₃ ≠ 0) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧
      ∀ t : Fin 2 → ℝ,
        MvPolynomial.eval
          ![MvPolynomial.eval t P₁ / MvPolynomial.eval t Q₁,
            MvPolynomial.eval t P₂ / MvPolynomial.eval t Q₂,
            MvPolynomial.eval t P₃ / MvPolynomial.eval t Q₃] F = 0 := by
  have h1 : Q₁ ≠ 0 := fun h => hQ₁ 0 (by simp [h])
  have h2 : Q₂ ≠ 0 := fun h => hQ₂ 0 (by simp [h])
  have h3 : Q₃ ≠ 0 := fun h => hQ₃ 0 (by simp [h])
  obtain ⟨F, hF, -, heval⟩ :=
    rational_surface_contained_in_algebraic_surface P₁ P₂ P₃ Q₁ Q₂ Q₃ h1 h2 h3
  exact ⟨F, hF, fun t => heval t (hQ₁ t) (hQ₂ t) (hQ₃ t)⟩

/-- A complex surface parametrized by rational functions of two variables (with nonzero
denominators `Q₁`, `Q₂`, `Q₃`) has a nonempty non-vanishing domain and is contained in a nonzero
complex algebraic surface wherever all three denominators are nonzero. -/
theorem rational_surface_contained_in_algebraic_surface_complex
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) ℂ)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hQ₃ : Q₃ ≠ 0) :
    ∃ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 ∧
      (∃ t : Fin 2 → ℂ, MvPolynomial.eval t Q₁ ≠ 0 ∧ MvPolynomial.eval t Q₂ ≠ 0 ∧
        MvPolynomial.eval t Q₃ ≠ 0) ∧
      ∀ t : Fin 2 → ℂ,
        MvPolynomial.eval t Q₁ ≠ 0 →
        MvPolynomial.eval t Q₂ ≠ 0 →
        MvPolynomial.eval t Q₃ ≠ 0 →
        MvPolynomial.eval
          ![MvPolynomial.eval t P₁ / MvPolynomial.eval t Q₁,
            MvPolynomial.eval t P₂ / MvPolynomial.eval t Q₂,
            MvPolynomial.eval t P₃ / MvPolynomial.eval t Q₃] F = 0 := by
  obtain ⟨F, hF, hFeval⟩ :=
    rational_surface_contained_in_algebraic_surface_field P₁ P₂ P₃ Q₁ Q₂ Q₃
  exact ⟨F, hF, exists_eval_ne_zero_three hQ₁ hQ₂ hQ₃, hFeval⟩

/-! ### 3. Constant-level specialization and irreducible factor extraction -/

private def equivLast :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (finSuccEquivLast (n := 2))).trans
    (MvPolynomial.optionEquivLeft ℝ (Fin 2))

private lemma equivLast_symm_X_sub_C (L₀ : ℝ) :
    equivLast.symm (Polynomial.X - Polynomial.C (MvPolynomial.C L₀)) =
      MvPolynomial.X 2 - MvPolynomial.C L₀ := by
  rw [equivLast, AlgEquiv.symm_trans_apply, map_sub,
    MvPolynomial.optionEquivLeft_symm_X, MvPolynomial.optionEquivLeft_symm_C_C, map_sub]
  have hX : (MvPolynomial.renameEquiv ℝ (finSuccEquivLast (n := 2))).symm (MvPolynomial.X none) =
      MvPolynomial.X 2 := by
    rw [AlgEquiv.symm_apply_eq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact congrArg MvPolynomial.X finSuccEquivLast_last.symm
  have hC : (MvPolynomial.renameEquiv ℝ (finSuccEquivLast (n := 2))).symm (MvPolynomial.C L₀) =
      MvPolynomial.C L₀ := by
    have ha : MvPolynomial.C L₀ = algebraMap ℝ (MvPolynomial (Option (Fin 2)) ℝ) L₀ := rfl
    rw [ha, AlgEquiv.commutes]
    rfl
  rw [hX, hC]

private lemma eval_equivLast_eval (x y L₀ : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval ![x, y] (Polynomial.eval (MvPolynomial.C L₀) (equivLast P)) =
      MvPolynomial.eval ![x, y, L₀] P := by
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval ![x, y]).comp
      (((Polynomial.aeval (MvPolynomial.C L₀)).restrictScalars ℝ).comp equivLast.toAlgHom)
  have hφ : φ = MvPolynomial.aeval ![x, y, L₀] := by
    apply MvPolynomial.algHom_ext
    intro i
    have h0 : finSuccEquivLast (0 : Fin 3) = some 0 := finSuccEquivLast_castSucc 0
    have h1 : finSuccEquivLast (1 : Fin 3) = some 1 := finSuccEquivLast_castSucc 1
    have h2 : finSuccEquivLast (2 : Fin 3) = none := finSuccEquivLast_last
    fin_cases i
    · simp [φ, equivLast, h0]
    · simp [φ, equivLast, h1]
    · simp [φ, equivLast, h2]
  have hval := congrArg (fun f => f P) hφ
  simpa [φ, Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using hval

private lemma continuousOn_mvPolynomial_eval_three
    {E : Type*} [TopologicalSpace E]
    (P : MvPolynomial (Fin 3) ℝ) {U : Set E} {f₀ f₁ f₂ : E → ℝ}
    (h₀ : ContinuousOn f₀ U) (h₁ : ContinuousOn f₁ U) (h₂ : ContinuousOn f₂ U) :
    ContinuousOn (fun t => MvPolynomial.eval ![f₀ t, f₁ t, f₂ t] P) U := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C] using continuousOn_const
  | add p q hp hq =>
    simp only [map_add]
    let fp : E → ℝ := fun t => MvPolynomial.eval ![f₀ t, f₁ t, f₂ t] p
    let fq : E → ℝ := fun t => MvPolynomial.eval ![f₀ t, f₁ t, f₂ t] q
    rw [show (fun t => fp t + fq t) = fp + fq from funext fun t => (Pi.add_apply fp fq t).symm]
    exact ContinuousOn.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ContinuousOn.mul hp ?_
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

private lemma analyticOnNhd_mvPolynomial_eval_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial (Fin 2) ℝ) {U : Set E} {X Y : E → ℝ}
    (hX : AnalyticOnNhd ℝ X U) (hY : AnalyticOnNhd ℝ Y U) :
    AnalyticOnNhd ℝ (fun s => MvPolynomial.eval ![X s, Y s] P) U := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C] using analyticOnNhd_const
  | add p q hp hq =>
    simp only [map_add]
    let fp : E → ℝ := fun s => MvPolynomial.eval ![X s, Y s] p
    let fq : E → ℝ := fun s => MvPolynomial.eval ![X s, Y s] q
    rw [show (fun s => fp s + fq s) = fp + fq from funext fun s => (Pi.add_apply fp fq s).symm]
    exact AnalyticOnNhd.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine AnalyticOnNhd.mul hp ?_
    fin_cases i
    · exact hX
    · exact hY

/-- Constant-level specialization of a vanishing trivariate polynomial on an open connected
domain: if `F ≠ 0` vanishes on `(X, Y, L)` over a connected open set `U`, with `X, Y` continuous
on `U` and `L` real-analytic and non-constant on `U`, then for every level `L₀ : ℝ` there exists
a nonzero bivariate polynomial `G` vanishing on `(X, Y)` at every point of `U` where `L = L₀`. -/
theorem exists_bivariate_eval_eq_zero_of_trivariate_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : MvPolynomial (Fin 3) ℝ) (hF : F ≠ 0)
    (U : Set E) (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (X Y L : E → ℝ)
    (hX : ContinuousOn X U) (hY : ContinuousOn Y U) (hL : AnalyticOnNhd ℝ L U)
    (hL_nc : ∃ s₁ ∈ U, ∃ s₂ ∈ U, L s₁ ≠ L s₂)
    (hFeval : ∀ s ∈ U, MvPolynomial.eval ![X s, Y s, L s] F = 0)
    (L₀ : ℝ) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧
      ∀ s ∈ U, L s = L₀ → MvPolynomial.eval ![X s, Y s] G = 0 := by
  have hf_ne : equivLast F ≠ 0 := fun h => hF (equivLast.injective (by simpa using h))
  obtain ⟨q, hq_eq, hq_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (equivLast F) hf_ne (MvPolynomial.C L₀)
  set k := (equivLast F).rootMultiplicity (MvPolynomial.C L₀)
  set F' := equivLast.symm q
  have hF_fac : F = (MvPolynomial.X 2 - MvPolynomial.C L₀) ^ k * F' := by
    have hsymm := congrArg equivLast.symm hq_eq
    simpa [F', equivLast_symm_X_sub_C] using hsymm
  set G := q.eval (MvPolynomial.C L₀)
  have hG_ne : G ≠ 0 := by
    intro hG0
    exact hq_ndvd (Polynomial.dvd_iff_isRoot.mpr hG0)
  have h_dense : ∀ s ∈ U, s ∈ closure {t ∈ U | L t ≠ L₀} := by
    intro s hs
    by_contra hnot
    rw [mem_closure_iff_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hV_nhds, hV_disj⟩ := hnot
    have hVU : V ∩ U ∈ 𝓝 s := Filter.inter_mem hV_nhds (hU_open.mem_nhds hs)
    have hev : (fun t => L t - L₀) =ᶠ[𝓝 s] 0 := by
      filter_upwards [hVU] with t ht
      have hnot_ne : ¬ L t ≠ L₀ := fun hne => by
        have hmem : t ∈ V ∩ {t ∈ U | L t ≠ L₀} := ⟨ht.1, ht.2, hne⟩
        rw [hV_disj] at hmem
        exact hmem
      simp [not_not.mp hnot_ne]
    have hconst :=
      (AnalyticOnNhd.sub hL analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hU_conn hs hev
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := hL_nc
    have h1 : L s₁ = L₀ := sub_eq_zero.mp (hconst hs₁)
    have h2 : L s₂ = L₀ := sub_eq_zero.mp (hconst hs₂)
    exact hne (h1.trans h2.symm)
  have hF'_ne : ∀ t ∈ U, L t ≠ L₀ → MvPolynomial.eval ![X t, Y t, L t] F' = 0 := by
    intro t ht hne
    have heval := hFeval t ht
    rw [hF_fac, map_mul, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at heval
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at heval
    have hpow : (L t - L₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hne)
    exact (mul_eq_zero.mp heval).resolve_left hpow
  have hφ_cont : ContinuousOn (fun t => MvPolynomial.eval ![X t, Y t, L t] F') U :=
    continuousOn_mvPolynomial_eval_three F' hX hY hL.continuousOn
  have hF'_all : ∀ s ∈ U, MvPolynomial.eval ![X s, Y s, L s] F' = 0 := by
    intro s hs
    have hne_bot : (𝓝[{t ∈ U | L t ≠ L₀}] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (h_dense s hs)
    have hsub : {t ∈ U | L t ≠ L₀} ⊆ U := fun _ ht => ht.1
    have h1 : Filter.Tendsto (fun t => MvPolynomial.eval ![X t, Y t, L t] F')
        (𝓝[{t ∈ U | L t ≠ L₀}] s)
        (𝓝 (MvPolynomial.eval ![X s, Y s, L s] F')) :=
      (hφ_cont s hs).mono_left (nhdsWithin_mono s hsub)
    have h2 : Filter.Tendsto (fun t => MvPolynomial.eval ![X t, Y t, L t] F')
        (𝓝[{t ∈ U | L t ≠ L₀}] s) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun t ht => (hF'_ne t ht.1 ht.2).symm)
    exact tendsto_nhds_unique h1 h2
  refine ⟨G, hG_ne, fun s hs hLs => ?_⟩
  have hG_eq : MvPolynomial.eval ![X s, Y s] G = MvPolynomial.eval ![X s, Y s, L₀] F' := by
    have hq_eq' : q = equivLast F' := (equivLast.apply_symm_apply q).symm
    simpa [G, hq_eq'] using eval_equivLast_eval (X s) (Y s) L₀ F'
  rw [hG_eq, ← hLs]
  exact hF'_all s hs

/-- Constant-level specialization of a vanishing trivariate polynomial along an open interval
`I = Set.Ioo a b`: if `F ≠ 0` vanishes on `(X, Y, L)` on `I`, with `X, Y` continuous on `I` and
`L` real-analytic and non-constant on `I`, then for any `L₀ : ℝ` there exists a nonzero bivariate
polynomial `G` vanishing on `(X, Y)` whenever `L s = L₀` on `I`. -/
theorem exists_bivariate_eval_eq_zero_of_trivariate
    (F : MvPolynomial (Fin 3) ℝ) (hF : F ≠ 0)
    (a b : ℝ) (X Y L : ℝ → ℝ)
    (hX : ContinuousOn X (Set.Ioo a b))
    (hY : ContinuousOn Y (Set.Ioo a b))
    (hL : AnalyticOnNhd ℝ L (Set.Ioo a b))
    (hL_nc : ∃ s₁ ∈ Set.Ioo a b, ∃ s₂ ∈ Set.Ioo a b, L s₁ ≠ L s₂)
    (hFeval : ∀ s ∈ Set.Ioo a b, MvPolynomial.eval ![X s, Y s, L s] F = 0)
    (L₀ : ℝ) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧
      ∀ s ∈ Set.Ioo a b, L s = L₀ → MvPolynomial.eval ![X s, Y s] G = 0 :=
  exists_bivariate_eval_eq_zero_of_trivariate_on_open F hF (Set.Ioo a b) isOpen_Ioo
    isPreconnected_Ioo X Y L hX hY hL hL_nc hFeval L₀

private lemma analyticOnNhd_eq_zero_or_eq_zero_of_mul_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {f g : E → ℝ} (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hfg : ∀ z ∈ U, f z * g z = 0) :
    (∀ z ∈ U, f z = 0) ∨ (∀ z ∈ U, g z = 0) := by
  by_cases hf0 : ∀ z ∈ U, f z = 0
  · exact Or.inl hf0
  · right
    push Not at hf0
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hf0
    have hcont : ContinuousAt f z₀ := (hf z₀ hz₀_mem).continuousAt
    have hne : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 := hcont.eventually_ne hz₀_ne
    have hg0 : g =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hne, hU_open.mem_nhds hz₀_mem] with z hfz hzU
      exact (mul_eq_zero.mp (hfg z hzU)).resolve_left hfz
    exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hz₀_mem hg0

private lemma exists_mem_vanishing_of_multiset_prod_vanishing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {X Y : E → ℝ} (hX : AnalyticOnNhd ℝ X U) (hY : AnalyticOnNhd ℝ Y U)
    (l : Multiset (MvPolynomial (Fin 2) ℝ))
    (hl : ∀ s ∈ U, MvPolynomial.eval ![X s, Y s] l.prod = 0) :
    ∃ p ∈ l, ∀ s ∈ U, MvPolynomial.eval ![X s, Y s] p = 0 := by
  induction l using Multiset.induction_on with
  | empty =>
    exfalso
    obtain ⟨s₀, hs₀⟩ := hU_ne
    have h0 := hl s₀ hs₀
    simp only [Multiset.prod_zero, map_one] at h0
    exact one_ne_zero h0
  | cons p l ih =>
    rw [Multiset.prod_cons] at hl
    have hmul : ∀ s ∈ U,
        MvPolynomial.eval ![X s, Y s] p * MvPolynomial.eval ![X s, Y s] l.prod = 0 := by
      intro s hs
      simpa only [map_mul] using hl s hs
    rcases analyticOnNhd_eq_zero_or_eq_zero_of_mul_eq_zero hU_open hU_conn
        (analyticOnNhd_mvPolynomial_eval_two p hX hY)
        (analyticOnNhd_mvPolynomial_eval_two l.prod hX hY) hmul with hp | hl'
    · exact ⟨p, Multiset.mem_cons_self p l, hp⟩
    · obtain ⟨q, hq_mem, hq_eval⟩ := ih hl'
      exact ⟨q, Multiset.mem_cons_of_mem hq_mem, hq_eval⟩

/-- If a nonzero bivariate polynomial `G` vanishes on a real-analytic map `(X, Y)` over a
nonempty open connected set `U`, then some irreducible factor of `G` already vanishes identically
on `(X, Y)` over `U`. -/
theorem exists_irreducible_factor_vanishing_on_analytic_set
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0)
    (U : Set E) (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (X Y : E → ℝ)
    (hX : AnalyticOnNhd ℝ X U) (hY : AnalyticOnNhd ℝ Y U)
    (hGeval : ∀ s ∈ U, MvPolynomial.eval ![X s, Y s] G = 0) :
    ∃ F_irr : MvPolynomial (Fin 2) ℝ, Irreducible F_irr ∧
      ∀ s ∈ U, MvPolynomial.eval ![X s, Y s] F_irr = 0 := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hG
  have hprod_eval : ∀ s ∈ U,
      MvPolynomial.eval ![X s, Y s] (UniqueFactorizationMonoid.factors G).prod = 0 := by
    intro s hs
    have hmul : MvPolynomial.eval ![X s, Y s] (UniqueFactorizationMonoid.factors G).prod *
        MvPolynomial.eval ![X s, Y s] (u : MvPolynomial (Fin 2) ℝ) = 0 := by
      rw [← map_mul, hu]
      exact hGeval s hs
    have hu_ne : MvPolynomial.eval ![X s, Y s] (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have h1 : MvPolynomial.eval ![X s, Y s] ((u : MvPolynomial (Fin 2) ℝ) *
          ((u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) : MvPolynomial (Fin 2) ℝ)) = 1 := by
        simp
      rw [map_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (mul_eq_zero.mp hmul).resolve_right hu_ne
  obtain ⟨F_irr, hmem, heval⟩ :=
    exists_mem_vanishing_of_multiset_prod_vanishing hU_ne hU_open hU_conn hX hY
      (UniqueFactorizationMonoid.factors G) hprod_eval
  exact ⟨F_irr, UniqueFactorizationMonoid.irreducible_of_factor F_irr hmem, heval⟩

/-- If a nonzero bivariate polynomial `G` vanishes along a real-analytic arc `(X, Y)` on an
open interval `Set.Ioo a b` (`a < b`), then there exists an irreducible bivariate polynomial
vanishing identically along the arc. -/
theorem exists_irreducible_factor_vanishing_on_analytic_arc
    (G : MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0)
    (a b : ℝ) (hab : a < b) (X Y : ℝ → ℝ)
    (hX : AnalyticOnNhd ℝ X (Set.Ioo a b)) (hY : AnalyticOnNhd ℝ Y (Set.Ioo a b))
    (hGeval : ∀ s ∈ Set.Ioo a b, MvPolynomial.eval ![X s, Y s] G = 0) :
    ∃ F_irr : MvPolynomial (Fin 2) ℝ, Irreducible F_irr ∧
      ∀ s ∈ Set.Ioo a b, MvPolynomial.eval ![X s, Y s] F_irr = 0 :=
  exists_irreducible_factor_vanishing_on_analytic_set G hG (Set.Ioo a b)
    ⟨(a + b) / 2, by constructor <;> linarith⟩ isOpen_Ioo isPreconnected_Ioo X Y hX hY hGeval

/-- Counterexample showing that the cleared-denominator degree bound `N * (m + 2 * n)` fails when
`m < n`: for constant numerators `P₁ = P₂ = P₃ = 1` (`m = 0`), linear denominators
`Q₁ = Q₂ = Q₃ = X 0` (`n = 1`), and degree `N = 1`, the cleared constant term
`(Q₁ * Q₂ * Q₃) ^ 1 = (X 0) ^ 3` has total degree `3 > 2 = 1 * (0 + 2 * 1)`. The sharp bound is
`N * max (m + 2 * n) (3 * n)` (as proved in `rational_surface_contained_in_algebraic_surface`). -/
theorem lemma1_degree_bound_counterexample_of_m_lt_n :
    let P : MvPolynomial (Fin 2) ℝ := 1
    let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let m := max (MvPolynomial.totalDegree P)
      (max (MvPolynomial.totalDegree P) (MvPolynomial.totalDegree P))
    let n := max (MvPolynomial.totalDegree Q)
      (max (MvPolynomial.totalDegree Q) (MvPolynomial.totalDegree Q))
    m = 0 ∧ n = 1 ∧ 1 * (m + 2 * n) < MvPolynomial.totalDegree ((Q * Q * Q) ^ 1) := by
  have hP : MvPolynomial.totalDegree (1 : MvPolynomial (Fin 2) ℝ) = 0 :=
    MvPolynomial.totalDegree_one
  have hQ : MvPolynomial.totalDegree (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 1 :=
    MvPolynomial.totalDegree_X (0 : Fin 2)
  have hpow : MvPolynomial.totalDegree ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.X 0 * MvPolynomial.X 0) = 3 := by
    have hEq :
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) *
          MvPolynomial.X 0 * MvPolynomial.X 0 = MvPolynomial.X 0 ^ 3 := by ring
    rw [hEq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ℝ) ≠ 0)]
    simp
  simp [hP, hQ, hpow]

end Papers.arxiv_2608_07603

end
