module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Krawtchouk.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Binomial
public import TauCeti.FieldTheory.RatFunc.Mobius

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Holonomic Sequences, WZ Certificates, and Asymptotic Shape Infrastructure

Formalizes the algebraic and recurrence-theoretic foundations for proving the $1/3$-phenomenon of
lozenge placement probabilities in the semiregular hexagon in Lean with standard axioms:

1. Integer-upper-index binomial coefficients `intBinom` and rational rising Pochhammer symbols
   `pochhammerQ`, including universal Pascal, absorption, product, and factorial-quotient
   identities across negative and non-negative integer parameters.
2. Factored hypergeometric inner sums `termI`, `sumI`, `termF`, and `sumF` appearing in Fischer's
   placement-probability formula, together with upper-limit truncation and parameter-shift
   identities.
3. Holonomic ($P$-recursive) sequences `IsHolonomicSeq`, the integer shift operator `shiftOp`,
   general Wilf--Zeilberger telescoping recurrence theorems, and an auxiliary Kravchuk polynomial
   benchmark (`kravchukTerm`, `kravchukPoly`) with four recurrence, Ore-annihilator, and
   creative-telescoping identities (retained from the earlier `v1` Section 2 exposition), plus
   direct bridges to `TauCeti.krawtchouk` and `Krawtchouk.coeff`.
4. Guarded rational-function evaluation `ratEval`, eventual rational-multiple equivalence
   `IsEventuallyRatMul`, recurrence preservation of asymptotic shapes, the central binomial
   scaling factor `binomScale` (with factorial prefactor reduction and arbitrary index-shift
   invariance), and the target asymptotic predicate `HasOneThirdShape`.

## Main declarations

- `Papers.arxiv_2607_10449.intBinom`, `Papers.arxiv_2607_10449.pochhammerQ`: generalized
  integer binomial coefficients $\binom{n}{k} \in \mathbb{Q}$ and rising Pochhammer symbols
  $(m)_k \in \mathbb{Q}$.
- `Papers.arxiv_2607_10449.termI`, `Papers.arxiv_2607_10449.sumI`,
  `Papers.arxiv_2607_10449.termF`, `Papers.arxiv_2607_10449.sumF`: factored hypergeometric
  summands and finite sums $I_{a,b,c,x,y}(j; n)$ and $F_{a,b,c,x,y}(j; n)$.
- `Papers.arxiv_2607_10449.IsHolonomicSeq`, `Papers.arxiv_2607_10449.shiftOp`,
  `Papers.arxiv_2607_10449.wz_inhomogeneous_recurrence`,
  `Papers.arxiv_2607_10449.wz_homogeneous_recurrence`: holonomic sequences, shift operators,
  and Wilf--Zeilberger certificate telescoping.
- `Papers.arxiv_2607_10449.kravchukPoly`,
  `Papers.arxiv_2607_10449.kravchukPoly_recurrence_n`,
  `Papers.arxiv_2607_10449.kravchukPoly_annihilator_b`,
  `Papers.arxiv_2607_10449.kravchukPoly_annihilator_a`,
  `Papers.arxiv_2607_10449.kravchukPoly_creativeTelescoping`: auxiliary Kravchuk polynomial
  recurrence and annihilator identities.
- `Papers.arxiv_2607_10449.ratEval`, `Papers.arxiv_2607_10449.IsEventuallyRatMul`,
  `Papers.arxiv_2607_10449.isEventuallyRatMul_of_linearRecurrence`: guarded `RatFunc ℚ`
  evaluation (with denominator guards `denom_add_eval_ne_zero`, `denom_sub_eval_ne_zero`,
  `denom_mul_eval_ne_zero`, `denom_div_eval_ne_zero`, `denom_sum_eval_ne_zero`) and recurrence
  preservation of factored asymptotic shapes.
- `Papers.arxiv_2607_10449.binomScale`, `Papers.arxiv_2607_10449.HasOneThirdShape`: the
  binomial ratio $\binom{2n}{n}^3 / \binom{6n+2}{3n+1}$ and the $1/3$-phenomenon shape
  predicate, closed under difference, index shift, and three-term probability complementation.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- `\label{1/3}` (lines 227--231): `binomScale`, `HasOneThirdShape`,
  `hasOneThirdShape_iff_isEventuallyRatMul_sub`, `HasOneThirdShape.comp_sub`,
  `HasOneThirdShape.of_sum_eq_one`.
- `\label{ZAHA}` (lines 252--304): `IsHolonomicSeq`, `shiftOp`, `sum_Icc_sub_eq`,
  `wz_inhomogeneous_recurrence`, `wz_homogeneous_recurrence` (plus auxiliary Kravchuk polynomial
  benchmark `kravchukTerm`, `kravchukPoly`, `kravchukPoly_natCast_eq_krawtchouk`,
  `kravchukTerm_wz_certificate`, `kravchukPoly_recurrence_n`, `kravchukPoly_annihilator_b`,
  `kravchukPoly_annihilator_a`, `kravchukPoly_creativeTelescoping`, retained from `v1`).
- `\label{IFform}` and `\label{redA}` (lines 350--391): `termI`, `sumI`, `termF`, `sumF`,
  `sumI_eq_sum_Icc_of_le`, `sumI_eq_sub_one_of_le`, `sumI_self_sub_sub_one`, `sumI_succ_n`,
  `sumF_succ_n`.
- `\label{recpreserv}` (lines 409--425): `IsEventuallyRatMul`,
  `isEventuallyRatMul_of_linearRecurrence`, `exists_ratFunc_mul_of_pointwise_linearRecurrence`.
- `\label{pararedA}` prefactor algebra (lines 611--625): `binomScale_eq_factorials`,
  `isEventuallyRatMul_factorial_div_pochhammerQ`, `isEventuallyRatMul_binomScale_of_three_factors`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Polynomial

/-! ### Integer-Upper-Index Binomial Coefficients and Rising Pochhammer Symbols -/

/-- Generalized binomial coefficient $\binom{n}{k} \in \mathbb{Q}$ for $n, k \in \mathbb{Z}$. -/
noncomputable def intBinom (n k : ℤ) : ℚ :=
  if 0 ≤ k then Ring.choose (n : ℚ) k.toNat else 0

/-- Definitional unfolding of `intBinom`. -/
theorem intBinom_def (n k : ℤ) :
    intBinom n k = if 0 ≤ k then Ring.choose (n : ℚ) k.toNat else 0 := by rfl

/-- `intBinom n k` vanishes whenever $k < 0$. -/
@[simp, grind =]
theorem intBinom_of_neg {n k : ℤ} (hk : k < 0) : intBinom n k = 0 := by
  rw [intBinom_def, ite_eq_right_iff]; omega

/-- $\binom{n}{0} = 1$ for every integer $n$. -/
@[simp, grind =]
theorem intBinom_zero_right (n : ℤ) : intBinom n 0 = 1 := by simp [intBinom_def]

/-- $\binom{n}{1} = n$ for every integer $n$. -/
theorem intBinom_one_right (n : ℤ) : intBinom n 1 = (n : ℚ) := by simp [intBinom_def]

/-- On natural numbers, `intBinom` agrees with `Nat.choose`. -/
theorem intBinom_natCast (n k : ℕ) : intBinom n k = (Nat.choose n k : ℚ) := by
  simp only [intBinom_def, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.cast_natCast]
  exact Ring.choose_natCast n k

/-- For $0 \le n < k$, the binomial coefficient $\binom{n}{k}$ vanishes. -/
theorem intBinom_eq_zero_of_nonneg_of_lt {n k : ℤ} (hn : 0 ≤ n) (h : n < k) :
    intBinom n k = 0 := by
  lift n to ℕ using hn
  lift k to ℕ using (by omega)
  rw [intBinom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Helper evaluating `(descPochhammer ℤ k).smeval r` on `ℚ` as a falling product. -/
private theorem descPochhammer_smeval_rat_eq_prod (r : ℚ) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ j ∈ range k, (r - (j : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, prod_range_succ, smeval_sub, smeval_X,
      smeval_natCast]
    simp

/-- Falling-product formula $\binom{m}{k} = \frac{1}{k!} \prod_{j=0}^{k-1} (m - j)$. -/
theorem intBinom_neg_upper (m : ℤ) {k : ℕ} :
    intBinom m k = (∏ j ∈ range k, ((m - j : ℤ) : ℚ)) / (Nat.factorial k : ℚ) := by
  simp only [intBinom_def, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfac, mul_comm]
  have hsm := Ring.descPochhammer_eq_factorial_smul_choose (r := (m : ℚ)) k
  rw [nsmul_eq_mul, descPochhammer_smeval_rat_eq_prod] at hsm
  rw [← hsm]
  exact prod_congr rfl fun j _ ↦ by push_cast; ring

/-- Universal Pascal identity $\binom{n+1}{k} = \binom{n}{k} + \binom{n}{k-1}$ on $\mathbb{Z}$. -/
theorem intBinom_add_one_left (n k : ℤ) :
    intBinom (n + 1) k = intBinom n k + intBinom n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [intBinom_of_neg hk, intBinom_of_neg hk, intBinom_of_neg (by omega), add_zero]
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have hm1 : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
    have hto1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    rw [intBinom_def, intBinom_def, intBinom_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), add_sub_cancel_right,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h), hto1, Int.toNat_natCast, Int.cast_add,
      Int.cast_one, Ring.choose_succ_succ, add_comm]

/-- Lower-index absorption $(k + 1) \binom{n}{k + 1} = (n - k) \binom{n}{k}$ for $k \ge 0$. -/
theorem mul_intBinom_succ_right (n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    ((k + 1 : ℤ) : ℚ) * intBinom n (k + 1) = ((n - k : ℤ) : ℚ) * intBinom n k := by
  lift k to ℕ using hk
  have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, intBinom_neg_upper n (k := k + 1), intBinom_neg_upper n (k := k), prod_range_succ,
    Nat.factorial_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; field_simp [hk1, hfac]

/-- Universal lower-index absorption $k \binom{n}{k} = (n - k + 1) \binom{n}{k - 1}$ on
$\mathbb{Z}$. -/
theorem mul_intBinom_right (n k : ℤ) :
    (k : ℚ) * intBinom n k = ((n - k + 1 : ℤ) : ℚ) * intBinom n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [intBinom_of_neg hk, intBinom_of_neg (by omega), mul_zero, mul_zero]
  · simp
  · have h := mul_intBinom_succ_right n (k := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega, show n - (k - 1) = n - k + 1 by omega] at h

/-- Universal upper-index absorption $(n + 1 - k) \binom{n + 1}{k} = (n + 1) \binom{n}{k}$ on
$\mathbb{Z}$. -/
theorem mul_intBinom_add_one_left (n : ℤ) {k : ℤ} :
    ((n + 1 - k : ℤ) : ℚ) * intBinom (n + 1) k = ((n + 1 : ℤ) : ℚ) * intBinom n k := by
  rw [intBinom_add_one_left, mul_add]
  have h := mul_intBinom_right n k
  push_cast at h ⊢; linear_combination -h

/-- Rising Pochhammer symbol $(m)_k = m (m + 1) \cdots (m + k - 1) \in \mathbb{Q}$. -/
def pochhammerQ (m : ℚ) (k : ℕ) : ℚ := ∏ j ∈ range k, (m + (j : ℚ))

/-- Definitional unfolding of `pochhammerQ`. -/
theorem pochhammerQ_def (m : ℚ) (k : ℕ) : pochhammerQ m k = ∏ j ∈ range k, (m + (j : ℚ)) := by rfl

/-- $(m)_0 = 1$. -/
@[simp, grind =]
theorem pochhammerQ_zero (m : ℚ) : pochhammerQ m 0 = 1 := by simp [pochhammerQ_def]

/-- $(m)_1 = m$. -/
theorem pochhammerQ_one (m : ℚ) : pochhammerQ m 1 = m := by simp [pochhammerQ_def]

/-- Right-step identity $(m)_{k+1} = (m)_k (m + k)$. -/
theorem pochhammerQ_succ_right (m : ℚ) (k : ℕ) :
    pochhammerQ m (k + 1) = pochhammerQ m k * (m + (k : ℚ)) := by
  rw [pochhammerQ_def, pochhammerQ_def, prod_range_succ]

/-- Left-shift identity $m (m + 1)_k = (m + k) (m)_k$. -/
theorem pochhammerQ_succ_left (m : ℚ) (k : ℕ) :
    m * pochhammerQ (m + 1) k = (m + (k : ℚ)) * pochhammerQ m k := by
  have h1 := pochhammerQ_succ_right m k
  have h2 : pochhammerQ m (k + 1) = pochhammerQ (m + 1) k * m := by
    rw [pochhammerQ_def, prod_range_succ', pochhammerQ_def, Nat.cast_zero, add_zero]
    exact congrArg (· * m) (prod_congr rfl fun j _ ↦ by push_cast; ring)
  linear_combination h1 - h2

/-- `pochhammerQ m k` agrees with evaluating `ascPochhammer ℚ k` at `m`. -/
theorem pochhammerQ_eq_eval_ascPochhammer (m : ℚ) (k : ℕ) :
    pochhammerQ m k = (ascPochhammer ℚ k).eval m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pochhammerQ_succ_right, ih, ascPochhammer_succ_eval]

/-- `pochhammerQ m k` is strictly positive whenever $m > 0$. -/
theorem pochhammerQ_pos_of_pos {m : ℚ} (hm : 0 < m) (k : ℕ) : 0 < pochhammerQ m k := by
  rw [pochhammerQ_eq_eval_ascPochhammer]; exact ascPochhammer_pos k m hm

/-- `pochhammerQ m k` is nonzero whenever $m > 0$. -/
theorem pochhammerQ_ne_zero_of_pos {m : ℚ} (hm : 0 < m) (k : ℕ) : pochhammerQ m k ≠ 0 :=
  (pochhammerQ_pos_of_pos hm k).ne'

/-- Factorial-quotient representation $(m)_k = \frac{(m + k - 1)!}{(m - 1)!}$ for $m > 0$. -/
theorem pochhammerQ_natCast_eq_div_factorial {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pochhammerQ (m : ℚ) k = (Nat.factorial (m + k - 1) : ℚ) / (Nat.factorial (m - 1) : ℚ) := by
  have hfac : (Nat.factorial (m - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  rw [pochhammerQ_eq_eval_ascPochhammer, eq_div_iff hfac, mul_comm]
  have hm1 : ((m - 1 : ℕ) + 1 : ℚ) = (m : ℚ) := by exact_mod_cast Nat.sub_add_cancel hm
  have h := factorial_mul_ascPochhammer ℚ (m - 1) k
  rwa [hm1, show (m - 1) + k = m + k - 1 by omega] at h

/-! ### Factored Hypergeometric Sums `termI`, `sumI`, `termF`, and `sumF` -/

/-- Summand of the inner hypergeometric sum $I_{a,b,c,x,y}(j; n)$, supported on $1 \le i \le j$. -/
noncomputable def termI (b c x y j : ℤ) (n : ℕ) (i : ℤ) : ℚ :=
  if 1 ≤ i ∧ i ≤ j then
    (-1 : ℚ) ^ i.toNat *
      intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) *
      pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
      pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (j - i).toNat /
      ((Nat.factorial (j - i).toNat : ℚ) * (Nat.factorial (i - 1).toNat : ℚ))
  else 0

/-- Definitional unfolding of `termI`. -/
theorem termI_def (b c x y j : ℤ) (n : ℕ) (i : ℤ) :
    termI b c x y j n i =
      if 1 ≤ i ∧ i ≤ j then
        (-1 : ℚ) ^ i.toNat *
          intBinom (c + 2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) *
          pochhammerQ ((c + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
          pochhammerQ ((b + c + 4 * (n : ℤ) + i : ℤ) : ℚ) (j - i).toNat /
          ((Nat.factorial (j - i).toNat : ℚ) * (Nat.factorial (i - 1).toNat : ℚ))
      else 0 := by rfl

/-- `termI` vanishes below $i = 1$. -/
@[simp]
theorem termI_of_lt_one {b c x y j : ℤ} {n : ℕ} {i : ℤ} (hi : i < 1) :
    termI b c x y j n i = 0 := by rw [termI_def, ite_eq_right_iff]; omega

/-- `termI` vanishes above $i = j$. -/
@[simp]
theorem termI_of_gt {b c x y j : ℤ} {n : ℕ} {i : ℤ} (hij : j < i) :
    termI b c x y j n i = 0 := by rw [termI_def, ite_eq_right_iff]; omega

/-- First factored hypergeometric sum $I_{a,b,c,x,y}(j; n) = \sum_{i=1}^{a+2n} \mathrm{termI}$. -/
noncomputable def sumI (a b c x y j : ℤ) (n : ℕ) : ℚ :=
  if 1 ≤ a + 2 * (n : ℤ) then ∑ i ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), termI b c x y j n i else 0

/-- Definitional unfolding of `sumI`. -/
theorem sumI_def (a b c x y j : ℤ) (n : ℕ) :
    sumI a b c x y j n =
      if 1 ≤ a + 2 * (n : ℤ) then ∑ i ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), termI b c x y j n i
      else 0 := by rfl

/-- Unconditional interval-sum form of `sumI`. -/
theorem sumI_eq_sum_Icc (a b c x y j : ℤ) (n : ℕ) :
    sumI a b c x y j n = ∑ i ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), termI b c x y j n i := by
  rw [sumI_def]; split_ifs with h
  · rfl
  · exact (sum_eq_zero fun i hi ↦ by rw [mem_Icc] at hi; omega).symm

/-- Summand of the second hypergeometric sum $F_{a,b,c,x,y}(j; n)$, supported on $1 \le s \le j$. -/
noncomputable def termF (b c x y j : ℤ) (n : ℕ) (s : ℤ) : ℚ :=
  if 1 ≤ s ∧ s ≤ j then
    (-1 : ℚ) ^ s.toNat * intBinom (j - 1) (s - 1) *
      intBinom (b + 2 * (n : ℤ) + s - x + y - 1) (b + s - x - 1) *
      pochhammerQ ((b + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat /
      pochhammerQ ((b + c + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat
  else 0

/-- Definitional unfolding of `termF`. -/
theorem termF_def (b c x y j : ℤ) (n : ℕ) (s : ℤ) :
    termF b c x y j n s =
      if 1 ≤ s ∧ s ≤ j then
        (-1 : ℚ) ^ s.toNat * intBinom (j - 1) (s - 1) *
          intBinom (b + 2 * (n : ℤ) + s - x + y - 1) (b + s - x - 1) *
          pochhammerQ ((b + 2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat /
          pochhammerQ ((b + c + 4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat
      else 0 := by rfl

/-- `termF` vanishes below $s = 1$. -/
@[simp]
theorem termF_of_lt_one {b c x y j : ℤ} {n : ℕ} {s : ℤ} (hs : s < 1) :
    termF b c x y j n s = 0 := by rw [termF_def, ite_eq_right_iff]; omega

/-- `termF` vanishes above $s = j$. -/
@[simp]
theorem termF_of_gt {b c x y j : ℤ} {n : ℕ} {s : ℤ} (hjs : j < s) :
    termF b c x y j n s = 0 := by rw [termF_def, ite_eq_right_iff]; omega

/-- Second factored hypergeometric sum $F_{b,c,x,y}(j; n) = \sum_{s=1}^j \mathrm{termF}$. -/
noncomputable def sumF (b c x y j : ℤ) (n : ℕ) : ℚ :=
  if 1 ≤ j then ∑ s ∈ Icc (1 : ℤ) j, termF b c x y j n s else 0

/-- Definitional unfolding of `sumF`. -/
theorem sumF_def (b c x y j : ℤ) (n : ℕ) :
    sumF b c x y j n = if 1 ≤ j then ∑ s ∈ Icc (1 : ℤ) j, termF b c x y j n s else 0 := by rfl

/-- Unconditional interval-sum form of `sumF`. -/
theorem sumF_eq_sum_Icc (b c x y j : ℤ) (n : ℕ) :
    sumF b c x y j n = ∑ s ∈ Icc (1 : ℤ) j, termF b c x y j n s := by
  rw [sumF_def]; split_ifs with h
  · rfl
  · exact (sum_eq_zero fun s hs ↦ by rw [mem_Icc] at hs; omega).symm

/-- Upper-limit truncation of `sumI`: whenever $j \le a + 2n$, all terms with $i > j$ vanish. -/
theorem sumI_eq_sum_Icc_of_le {a b c x y j : ℤ} {n : ℕ} (hj : j ≤ a + 2 * (n : ℤ)) :
    sumI a b c x y j n = if 1 ≤ j then ∑ i ∈ Icc (1 : ℤ) j, termI b c x y j n i else 0 := by
  rw [sumI_eq_sum_Icc]; split_ifs with hj1
  · exact (sum_subset (Icc_subset_Icc_right hj) fun i hi hnot ↦ by
      rw [mem_Icc] at hi hnot; exact termI_of_gt (by omega)).symm
  · exact sum_eq_zero fun i hi ↦ by rw [mem_Icc] at hi; exact termI_of_gt (by omega)

/-- Parameter-$a$ invariance of `sumI` below the top index: for $j \le a - 1 + 2n$,
$I_{a,b,c,x,y}(j; n) = I_{a-1,b,c,x,y}(j; n)$. -/
theorem sumI_eq_sub_one_of_le {a b c x y j : ℤ} {n : ℕ} (hj : j ≤ a - 1 + 2 * (n : ℤ)) :
    sumI a b c x y j n = sumI (a - 1) b c x y j n := by
  rw [sumI_eq_sum_Icc_of_le (by omega), sumI_eq_sum_Icc_of_le hj]

/-- Top-index step of `sumI` at $j = a + 2n$ ($1 \le a + 2n$). -/
theorem sumI_self_sub_sub_one {a b c x y : ℤ} {n : ℕ} (ha : 1 ≤ a + 2 * (n : ℤ)) :
    sumI a b c x y (a + 2 * (n : ℤ)) n - sumI (a - 1) b c x y (a + 2 * (n : ℤ)) n =
      termI b c x y (a + 2 * (n : ℤ)) n (a + 2 * (n : ℤ)) := by
  rw [sumI_eq_sum_Icc, sumI_eq_sum_Icc]
  have hins : Icc (1 : ℤ) (a + 2 * (n : ℤ)) =
      insert (a + 2 * (n : ℤ)) (Icc (1 : ℤ) (a - 1 + 2 * (n : ℤ))) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hins, sum_insert (by rw [mem_Icc]; omega), add_sub_cancel_right]

/-- Shifting $n \mapsto n + 1$ in `termI` translates $(b, c, x, y)$ by $(2, 2, 2, 2)$. -/
theorem termI_succ_n (b c x y j : ℤ) (n : ℕ) (i : ℤ) :
    termI b c x y j (n + 1) i = termI (b + 2) (c + 2) (x + 2) (y + 2) j n i := by
  simp only [termI_def, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [show c + 2 * ((n : ℤ) + 1) + i + x - y - 2 =
      c + 2 + 2 * (n : ℤ) + i + (x + 2) - (y + 2) - 2 by ring,
    show x + 2 * ((n : ℤ) + 1) - 1 = x + 2 + 2 * (n : ℤ) - 1 by ring,
    show ((c + 2 * ((n : ℤ) + 1) + 1 : ℤ) : ℚ) = ((c + 2 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) by
      push_cast; ring,
    show ((b + c + 4 * ((n : ℤ) + 1) + i : ℤ) : ℚ) =
      ((b + 2 + (c + 2) + 4 * (n : ℤ) + i : ℤ) : ℚ) by push_cast; ring]

/-- Shifting $n \mapsto n + 1$ in `sumI` translates $(a, b, c, x, y)$ by $(2, 2, 2, 2, 2)$. -/
theorem sumI_succ_n (a b c x y j : ℤ) (n : ℕ) :
    sumI a b c x y j (n + 1) = sumI (a + 2) (b + 2) (c + 2) (x + 2) (y + 2) j n := by
  rw [sumI_eq_sum_Icc, sumI_eq_sum_Icc,
    show a + 2 * (((n + 1 : ℕ) : ℤ)) = a + 2 + 2 * (n : ℤ) by push_cast; ring]
  exact sum_congr rfl fun i _ ↦ termI_succ_n b c x y j n i

/-- Shifting $n \mapsto n + 1$ in `termF` translates $(b, c, x, y)$ by $(2, 2, 2, 2)$. -/
theorem termF_succ_n (b c x y j : ℤ) (n : ℕ) (s : ℤ) :
    termF b c x y j (n + 1) s = termF (b + 2) (c + 2) (x + 2) (y + 2) j n s := by
  simp only [termF_def, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [show b + 2 * ((n : ℤ) + 1) + s - x + y - 1 =
      b + 2 + 2 * (n : ℤ) + s - (x + 2) + (y + 2) - 1 by ring,
    show b + s - x - 1 = b + 2 + s - (x + 2) - 1 by ring,
    show ((b + 2 * ((n : ℤ) + 1) + 1 : ℤ) : ℚ) = ((b + 2 + 2 * (n : ℤ) + 1 : ℤ) : ℚ) by
      push_cast; ring,
    show ((b + c + 4 * ((n : ℤ) + 1) + 1 : ℤ) : ℚ) =
      ((b + 2 + (c + 2) + 4 * (n : ℤ) + 1 : ℤ) : ℚ) by push_cast; ring]

/-- Shifting $n \mapsto n + 1$ in `sumF` translates $(b, c, x, y)$ by $(2, 2, 2, 2)$. -/
theorem sumF_succ_n (b c x y j : ℤ) (n : ℕ) :
    sumF b c x y j (n + 1) = sumF (b + 2) (c + 2) (x + 2) (y + 2) j n := by
  rw [sumF_eq_sum_Icc, sumF_eq_sum_Icc]
  exact sum_congr rfl fun s _ ↦ termF_succ_n b c x y j n s

/-- Base-origin $n + 1$ shift of `sumI` at $(0, 0, 0, 0, 0)$. -/
theorem sumI_zero_succ_n (n : ℕ) :
    sumI 0 0 0 0 0 (2 * ((n + 1 : ℕ) : ℤ)) (n + 1) = sumI 2 2 2 2 2 (2 + 2 * (n : ℤ)) n := by
  rw [show (2 * ((n + 1 : ℕ) : ℤ)) = 2 + 2 * (n : ℤ) by push_cast; ring, sumI_succ_n]; norm_num

/-- Unit-$a$ $n + 1$ shift of `sumI` at $(1, 0, 0, 0, 0)$. -/
theorem sumI_one_succ_n (n : ℕ) :
    sumI 1 0 0 0 0 (1 + 2 * ((n + 1 : ℕ) : ℤ)) (n + 1) = sumI 3 2 2 2 2 (3 + 2 * (n : ℤ)) n := by
  rw [show (1 + 2 * ((n + 1 : ℕ) : ℤ)) = 3 + 2 * (n : ℤ) by push_cast; ring, sumI_succ_n]
  norm_num

/-- Base-origin $n + 1$ shift of `sumF` at $(0, 0, 0, 0)$ with $j = 2(n + 1)$. -/
theorem sumF_zero_succ_n (n : ℕ) :
    sumF 0 0 0 0 (2 * ((n + 1 : ℕ) : ℤ)) (n + 1) = sumF 2 2 2 2 (2 + 2 * (n : ℤ)) n := by
  rw [show (2 * ((n + 1 : ℕ) : ℤ)) = 2 + 2 * (n : ℤ) by push_cast; ring, sumF_succ_n]; norm_num

/-- Unit-$a$ $n + 1$ shift of `sumF` at $(0, 0, 0, 0)$ with $j = 1 + 2(n + 1)$. -/
theorem sumF_one_succ_n (n : ℕ) :
    sumF 0 0 0 0 (1 + 2 * ((n + 1 : ℕ) : ℤ)) (n + 1) = sumF 2 2 2 2 (3 + 2 * (n : ℤ)) n := by
  rw [show (1 + 2 * ((n + 1 : ℕ) : ℤ)) = 3 + 2 * (n : ℤ) by push_cast; ring, sumF_succ_n]
  norm_num

/-! ### Holonomic Sequences, Shift Operators, and General WZ Telescoping -/

/-- A sequence $F : \mathbb{N} \to \mathbb{Q}$ is holonomic ($P$-recursive) if it satisfies a
nontrivial polynomial-coefficient linear recurrence $\sum_{i=0}^d a_i(n) F(n - i) = 0$. -/
def IsHolonomicSeq (F : ℕ → ℚ) : Prop :=
  ∃ (d : ℕ) (a : Fin (d + 1) → Polynomial ℚ), a 0 ≠ 0 ∧
    ∀ n : ℕ, d ≤ n → ∑ i : Fin (d + 1), (a i).eval (n : ℚ) * F (n - i.val) = 0

/-- Definitional unfolding of `IsHolonomicSeq`. -/
theorem isHolonomicSeq_def (F : ℕ → ℚ) :
    IsHolonomicSeq F ↔ ∃ (d : ℕ) (a : Fin (d + 1) → Polynomial ℚ), a 0 ≠ 0 ∧
      ∀ n : ℕ, d ≤ n → ∑ i : Fin (d + 1), (a i).eval (n : ℚ) * F (n - i.val) = 0 := by rfl

/-- The identically zero sequence is holonomic of order $0$. -/
theorem isHolonomicSeq_zero : IsHolonomicSeq (fun _ ↦ 0) :=
  ⟨0, fun _ ↦ 1, one_ne_zero, fun _ _ ↦ by simp⟩

/-- Every constant rational sequence is holonomic. -/
theorem isHolonomicSeq_const (c : ℚ) : IsHolonomicSeq (fun _ ↦ c) :=
  ⟨1, ![1, -1], one_ne_zero, fun _ _ ↦ by simp [Fin.sum_univ_two]⟩

/-- Integer forward shift operator $S_x F(x) = F(x + 1)$. -/
def shiftOp {α : Type*} (F : ℤ → α) : ℤ → α := fun x ↦ F (x + 1)

/-- Definitional unfolding of `shiftOp`. -/
theorem shiftOp_def {α : Type*} (F : ℤ → α) : shiftOp F = fun x ↦ F (x + 1) := by rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply {α : Type*} (F : ℤ → α) (x : ℤ) : shiftOp F x = F (x + 1) := by rfl

/-- Iterating `shiftOp` $k$ times shifts the integer argument by $k$. -/
theorem shiftOp_iterate_apply {α : Type*} (k : ℕ) (F : ℤ → α) (x : ℤ) :
    (shiftOp^[k] F) x = F (x + (k : ℤ)) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; simp [add_assoc]

/-- Finite telescoping sum over `Finset.Icc k₀ N`: for $k_0 \le N + 1$,
$\sum_{k = k_0}^N (G(k + 1) - G(k)) = G(N + 1) - G(k_0)$. -/
theorem sum_Icc_sub_eq (G : ℤ → ℚ) {k₀ N : ℤ} (h : k₀ ≤ N + 1) :
    (∑ k ∈ Icc k₀ N, (G (k + 1) - G k)) = G (N + 1) - G k₀ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, N + 1 - k₀ = (m : ℤ) := ⟨(N + 1 - k₀).toNat, by omega⟩
  have hN : N = k₀ + (m : ℤ) - 1 := by omega
  subst hN; clear h hm
  induction m with
  | zero =>
    have hempty : Icc k₀ (k₀ + ((0 : ℕ) : ℤ) - 1) = ∅ := by
      ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hempty, sum_empty]; simp
  | succ m ih =>
    have hins : Icc k₀ (k₀ + ((m + 1 : ℕ) : ℤ) - 1) =
        insert (k₀ + (m : ℤ)) (Icc k₀ (k₀ + (m : ℤ) - 1)) := by
      ext k; simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]; omega
    rw [hins, sum_insert (by rw [mem_Icc]; omega), ih]
    have h1 : k₀ + (m : ℤ) - 1 + 1 = k₀ + (m : ℤ) := by omega
    have h2 : k₀ + ((m + 1 : ℕ) : ℤ) - 1 + 1 = k₀ + (m : ℤ) + 1 := by omega
    rw [h1, h2]; ring

/-- Inhomogeneous Wilf--Zeilberger recurrence by summing a certificate relation over
$k \in [k_0, N]$. -/
theorem wz_inhomogeneous_recurrence {d : ℕ} (a : Fin (d + 1) → ℚ) (F : ℕ → ℤ → ℚ)
    (G : ℤ → ℚ) {n : ℕ} {k₀ N : ℤ} (hk : k₀ ≤ N + 1)
    (hcert : ∀ k ∈ Icc k₀ N, (∑ r : Fin (d + 1), a r * F (n + r.val) k) = G (k + 1) - G k) :
    (∑ r : Fin (d + 1), a r * ∑ k ∈ Icc k₀ N, F (n + r.val) k) = G (N + 1) - G k₀ := by
  simp_rw [mul_sum]; rw [sum_comm, sum_congr rfl hcert, sum_Icc_sub_eq G hk]

/-- Homogeneous Wilf--Zeilberger recurrence when $G(N + 1) = 0$ and $G(k_0) = 0$. -/
theorem wz_homogeneous_recurrence {d : ℕ} (a : Fin (d + 1) → ℚ) (F : ℕ → ℤ → ℚ)
    (G : ℤ → ℚ) {n : ℕ} {k₀ N : ℤ} (hk : k₀ ≤ N + 1)
    (hcert : ∀ k ∈ Icc k₀ N, (∑ r : Fin (d + 1), a r * F (n + r.val) k) = G (k + 1) - G k)
    (hGN : G (N + 1) = 0) (hG0 : G k₀ = 0) :
    (∑ r : Fin (d + 1), a r * ∑ k ∈ Icc k₀ N, F (n + r.val) k) = 0 := by
  rw [wz_inhomogeneous_recurrence a F G hk hcert, hGN, hG0, sub_zero]

/-! ### Kravchuk Polynomial Benchmark and Ore-Annihilator / Creative-Telescoping Identities -/

/-- Summand $(-1)^k \binom{b}{k} \binom{n - b}{a - k}$ of $\mathrm{Krav}(a, b; n)$. -/
noncomputable def kravchukTerm (a b n k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k.toNat * intBinom b k * intBinom (n - b) (a - k)

/-- Definitional unfolding of `kravchukTerm`. -/
theorem kravchukTerm_def (a b n k : ℤ) :
    kravchukTerm a b n k = (-1 : ℚ) ^ k.toNat * intBinom b k * intBinom (n - b) (a - k) := by rfl

/-- `kravchukTerm` vanishes for $k < 0$. -/
@[simp]
theorem kravchukTerm_of_neg {a b n k : ℤ} (hk : k < 0) : kravchukTerm a b n k = 0 := by
  simp [kravchukTerm_def, intBinom_of_neg hk]

/-- `kravchukTerm` vanishes for $k > a$. -/
@[simp]
theorem kravchukTerm_of_gt {a b n k : ℤ} (hak : a < k) : kravchukTerm a b n k = 0 := by
  rw [kravchukTerm_def, intBinom_of_neg (k := a - k) (by omega), mul_zero]

/-- Kravchuk polynomial $\mathrm{Krav}(a, b; n) = \sum_{k=0}^a (-1)^k \binom{b}{k}
\binom{n - b}{a - k}$, vanishing for $a < 0$. -/
noncomputable def kravchukPoly (a b n : ℤ) : ℚ :=
  if 0 ≤ a then ∑ k ∈ Icc 0 a, kravchukTerm a b n k else 0

/-- Definitional unfolding of `kravchukPoly`. -/
theorem kravchukPoly_def (a b n : ℤ) :
    kravchukPoly a b n = if 0 ≤ a then ∑ k ∈ Icc 0 a, kravchukTerm a b n k else 0 := by rfl

/-- `kravchukPoly` vanishes for $a < 0$. -/
@[simp]
theorem kravchukPoly_of_neg {a b n : ℤ} (ha : a < 0) : kravchukPoly a b n = 0 := by
  rw [kravchukPoly_def, ite_eq_right_iff]; omega

/-- At degree $a = 0$, $\mathrm{Krav}(0, b; n) = 1$. -/
@[simp]
theorem kravchukPoly_zero_left (b n : ℤ) : kravchukPoly 0 b n = 1 := by
  simp [kravchukPoly_def, kravchukTerm_def]

/-- Bridge between `kravchukPoly` and `TauCeti.krawtchouk 2 N a b` for $b \le N$. -/
theorem kravchukPoly_natCast_eq_krawtchouk {a b N : ℕ} (hb : b ≤ N) :
    kravchukPoly a b N = (TauCeti.krawtchouk 2 N a b : ℚ) := by
  rw [kravchukPoly_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg a) h),
    TauCeti.krawtchouk_def, Int.cast_sum]
  have hbij : Icc (0 : ℤ) (a : ℤ) = (range (a + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext x; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hx ↦ ⟨x.toNat, by omega, Int.toNat_of_nonneg hx.1⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  rw [hbij, sum_map]
  refine sum_congr rfl fun k hk ↦ ?_
  have hka : k ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hNb : (N : ℤ) - (b : ℤ) = ((N - b : ℕ) : ℤ) := (Int.ofNat_sub hb).symm
  have hak : (a : ℤ) - (k : ℤ) = ((a - k : ℕ) : ℤ) := (Int.ofNat_sub hka).symm
  simp only [Function.Embedding.coeFn_mk, kravchukTerm_def, Int.toNat_natCast, hNb, hak,
    intBinom_natCast]
  push_cast; ring

/-- Bridge between `kravchukPoly` and `Krawtchouk.coeff (1 : ℚ) 1 1 a b N` for $b \le N$. -/
theorem kravchukPoly_natCast_eq_coeff {a b N : ℕ} (hb : b ≤ N) :
    kravchukPoly a b N = Krawtchouk.coeff (1 : ℚ) 1 1 a b N := by
  rw [kravchukPoly_natCast_eq_krawtchouk hb, Krawtchouk.coeff_one_one_one_eq_tauCeti_two]

/-- Pole-free WZ certificate $G(a, b, n, k) = -k (-1)^k \binom{b}{k} \binom{n + 1 - b}{a - k}$. -/
noncomputable def kravchukWZCert (a b n k : ℤ) : ℚ :=
  -(k : ℚ) * (-1 : ℚ) ^ k.toNat * intBinom b k * intBinom (n + 1 - b) (a - k)

/-- Definitional unfolding of `kravchukWZCert`. -/
theorem kravchukWZCert_def (a b n k : ℤ) :
    kravchukWZCert a b n k =
      -(k : ℚ) * (-1 : ℚ) ^ k.toNat * intBinom b k * intBinom (n + 1 - b) (a - k) := by rfl

/-- Agreement of `kravchukWZCert` with $R(n, k) = \frac{k (-1 + b - n)}{1 - a - b + k + n}$ away
from its denominator hyperplane. -/
theorem kravchukWZCert_eq_ratCert_mul {a b n k : ℤ}
    (hden : ((1 - a - b + k + n : ℤ) : ℚ) ≠ 0) :
    kravchukWZCert a b n k =
      ((k * (-1 + b - n) : ℤ) : ℚ) / ((1 - a - b + k + n : ℤ) : ℚ) * kravchukTerm a b n k := by
  apply mul_left_cancel₀ hden
  rw [kravchukWZCert_def, kravchukTerm_def]
  conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hden]
  have habs := mul_intBinom_add_one_left (n - b) (k := a - k)
  rw [show n - b + 1 - (a - k) = 1 - a - b + k + n by omega,
    show n - b + 1 = n + 1 - b by omega] at habs
  push_cast at habs ⊢
  linear_combination (-((k : ℚ) * (-1 : ℚ) ^ k.toNat * intBinom b k)) * habs

/-- Summand-level Wilf--Zeilberger certificate identity for `kravchukTerm`. -/
theorem kravchukTerm_wz_certificate (a b n k : ℤ) :
    ((-2 * (-1 + b - n) : ℤ) : ℚ) * kravchukTerm a b n k +
        ((-4 + 2 * a + 2 * b - 3 * n : ℤ) : ℚ) * kravchukTerm a b (n + 1) k +
        ((2 - a + n : ℤ) : ℚ) * kravchukTerm a b (n + 2) k =
      kravchukWZCert a b n (k + 1) - kravchukWZCert a b n k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [kravchukTerm_of_neg hk, kravchukTerm_of_neg hk, kravchukTerm_of_neg hk]
    have hG0 : kravchukWZCert a b n k = 0 := by
      rw [kravchukWZCert_def, intBinom_of_neg (k := k) hk, mul_zero, zero_mul]
    have hG1 : kravchukWZCert a b n (k + 1) = 0 := by
      rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hk) with hk1 | rfl
      · rw [kravchukWZCert_def, intBinom_of_neg (k := k + 1) (by omega), mul_zero, zero_mul]
      · simp [kravchukWZCert_def]
    rw [hG0, hG1]; ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + b := ⟨n - b, by ring⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℤ, a = r + k := ⟨a - k, by ring⟩
    have hpow : (-1 : ℚ) ^ (k + 1).toNat = -((-1 : ℚ) ^ k.toNat) := by
      rw [show (k + 1).toNat = k.toNat + 1 by omega, pow_succ]; ring
    rw [kravchukTerm_def, kravchukTerm_def, kravchukTerm_def, kravchukWZCert_def,
      kravchukWZCert_def, hpow,
      show m + b - b = m by ring, show m + b + 1 - b = m + 1 by ring,
      show m + b + 2 - b = m + 2 by ring, show r + k - k = r by ring,
      show r + k - (k + 1) = r - 1 by ring]
    have habs_b := mul_intBinom_succ_right b hk
    have habs_m1 := mul_intBinom_add_one_left (m + 1) (k := r)
    have habs_m0 := mul_intBinom_add_one_left m (k := r)
    have hpasc := intBinom_add_one_left (m + 1) r
    rw [show m + 1 + 1 = m + 2 by ring] at habs_m1 hpasc
    push_cast at habs_b habs_m1 habs_m0 ⊢
    linear_combination
      (-1 : ℚ) ^ k.toNat * intBinom b k * habs_m1 +
      (-1 : ℚ) ^ k.toNat * intBinom b k * ((b - k : ℚ)) * hpasc -
      2 * (-1 : ℚ) ^ k.toNat * intBinom b k * habs_m0 -
      (-1 : ℚ) ^ k.toNat * intBinom (m + 1) (r - 1) * habs_b

/-- Three-term recurrence in $n$ for $\mathrm{Krav}(a, b; n)$ ($a \ge 0$). -/
theorem kravchukPoly_recurrence_n {a : ℤ} (ha : 0 ≤ a) (b n : ℤ) :
    ((-2 * (-1 + b - n) : ℤ) : ℚ) * kravchukPoly a b n +
        ((-4 + 2 * a + 2 * b - 3 * n : ℤ) : ℚ) * kravchukPoly a b (n + 1) +
        ((2 - a + n : ℤ) : ℚ) * kravchukPoly a b (n + 2) = 0 := by
  simp only [kravchukPoly_def, ha, ↓reduceIte, mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl (fun k _ ↦ kravchukTerm_wz_certificate a b n k),
    sum_Icc_sub_eq (kravchukWZCert a b n) (by omega),
    show kravchukWZCert a b n (a + 1) = 0 by
      rw [kravchukWZCert_def, intBinom_of_neg (k := a - (a + 1)) (by omega), mul_zero],
    show kravchukWZCert a b n 0 = 0 by simp [kravchukWZCert_def], sub_zero]

/-- Certificate for the first Gröbner-basis annihilator of `kravchukPoly`. -/
private noncomputable def kravchukCertB (a b n k : ℤ) : ℚ :=
  (-1 : ℚ) ^ k.toNat * ((n - a + 1 : ℤ) : ℚ) * intBinom b (k - 1) * intBinom (n - b) (a - k)

/-- Summand-level telescoping identity for the $b$-shift annihilator of `kravchukTerm`. -/
private theorem kravchukTerm_annihilator_b_cert (a b n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    ((b - n : ℤ) : ℚ) * kravchukTerm a (b + 1) n k +
        ((-1 + a - n : ℤ) : ℚ) * kravchukTerm a b (n + 1) k +
        ((1 - 2 * a - b + 2 * n : ℤ) : ℚ) * kravchukTerm a b n k =
      kravchukCertB a b n (k + 1) - kravchukCertB a b n k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + b := ⟨n - b, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, a = r + k := ⟨a - k, by ring⟩
  have hpow : (-1 : ℚ) ^ (k + 1).toNat = -((-1 : ℚ) ^ k.toNat) := by
    rw [show (k + 1).toNat = k.toNat + 1 by omega, pow_succ]; ring
  rw [kravchukTerm_def, kravchukTerm_def, kravchukTerm_def, kravchukCertB, kravchukCertB, hpow,
    show m + b - (b + 1) = m - 1 by ring, show m + b + 1 - b = m + 1 by ring,
    show m + b - b = m by ring, show r + k - k = r by ring,
    show r + k - (k + 1) = r - 1 by ring, show k + 1 - 1 = k by ring]
  have hpasc_b := intBinom_add_one_left b k
  have hpasc_m := intBinom_add_one_left m r
  have habs_m1 := mul_intBinom_add_one_left (m - 1) (k := r)
  rw [show m - 1 + 1 = m by ring] at habs_m1
  have habs_bk := mul_intBinom_right b k
  push_cast at habs_m1 habs_bk ⊢
  linear_combination
    (-1 : ℚ) ^ k.toNat * (-(m : ℚ)) * intBinom (m - 1) r * hpasc_b +
    (-1 : ℚ) ^ k.toNat * (-((m + b - (r + k) + 1 : ℚ))) * intBinom b k * hpasc_m +
    (-1 : ℚ) ^ k.toNat * (intBinom b k + intBinom b (k - 1)) * habs_m1 -
    (-1 : ℚ) ^ k.toNat * intBinom m r * habs_bk

/-- First Ore-algebra Gröbner-basis annihilator for $\mathrm{Krav}(a, b; n)$ ($a \ge 0$). -/
theorem kravchukPoly_annihilator_b {a : ℤ} (ha : 0 ≤ a) (b n : ℤ) :
    ((b - n : ℤ) : ℚ) * kravchukPoly a (b + 1) n +
        ((-1 + a - n : ℤ) : ℚ) * kravchukPoly a b (n + 1) +
        ((1 - 2 * a - b + 2 * n : ℤ) : ℚ) * kravchukPoly a b n = 0 := by
  simp only [kravchukPoly_def, ha, ↓reduceIte, mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl (fun k hk ↦ kravchukTerm_annihilator_b_cert a b n (mem_Icc.mp hk).1),
    sum_Icc_sub_eq (kravchukCertB a b n) (by omega),
    show kravchukCertB a b n (a + 1) = 0 by
      rw [kravchukCertB, intBinom_of_neg (k := a - (a + 1)) (by omega), mul_zero],
    show kravchukCertB a b n 0 = 0 by
      rw [kravchukCertB, intBinom_of_neg (k := (0 : ℤ) - 1) (by omega), mul_zero, zero_mul],
    sub_zero]

/-- Certificate for the second Gröbner-basis annihilator of `kravchukPoly`. -/
private noncomputable def kravchukCertA (a b n k : ℤ) : ℚ :=
  (k : ℚ) * (-1 : ℚ) ^ k.toNat * intBinom b k * intBinom (n + 1 - b) (a + 1 - k)

/-- Summand-level telescoping identity for the $a$-shift annihilator of `kravchukTerm`. -/
private theorem kravchukTerm_annihilator_a_cert (a b n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    ((-1 - a : ℤ) : ℚ) * kravchukTerm (a + 1) b n k +
        ((-1 + a - n : ℤ) : ℚ) * kravchukTerm a b (n + 1) k +
        ((1 - a - 2 * b + 2 * n : ℤ) : ℚ) * kravchukTerm a b n k =
      kravchukCertA a b n (k + 1) - kravchukCertA a b n k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + b := ⟨n - b, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, a = r + k := ⟨a - k, by ring⟩
  have hpow : (-1 : ℚ) ^ (k + 1).toNat = -((-1 : ℚ) ^ k.toNat) := by
    rw [show (k + 1).toNat = k.toNat + 1 by omega, pow_succ]; ring
  rw [kravchukTerm_def, kravchukTerm_def, kravchukTerm_def, kravchukCertA, kravchukCertA, hpow,
    show m + b - b = m by ring, show m + b + 1 - b = m + 1 by ring,
    show r + k + 1 - k = r + 1 by ring, show r + k - k = r by ring,
    show r + k + 1 - (k + 1) = r by ring]
  have habs_b := mul_intBinom_succ_right b hk
  have hpasc_m := intBinom_add_one_left m (r + 1)
  have habs_mr := mul_intBinom_right m (r + 1)
  rw [show r + 1 - 1 = r by ring] at hpasc_m habs_mr
  rw [show m - (r + 1) + 1 = m - r by ring] at habs_mr
  have habs_m0 := mul_intBinom_add_one_left m (k := r)
  push_cast at habs_b habs_mr habs_m0 ⊢
  linear_combination
    (-1 : ℚ) ^ k.toNat * intBinom (m + 1) r * habs_b +
    (k : ℚ) * (-1 : ℚ) ^ k.toNat * intBinom b k * hpasc_m -
    (-1 : ℚ) ^ k.toNat * intBinom b k * habs_mr -
    (-1 : ℚ) ^ k.toNat * intBinom b k * habs_m0

/-- Second Ore-algebra Gröbner-basis annihilator for $\mathrm{Krav}(a, b; n)$ ($a \ge 0$). -/
theorem kravchukPoly_annihilator_a {a : ℤ} (ha : 0 ≤ a) (b n : ℤ) :
    ((-1 - a : ℤ) : ℚ) * kravchukPoly (a + 1) b n +
        ((-1 + a - n : ℤ) : ℚ) * kravchukPoly a b (n + 1) +
        ((1 - a - 2 * b + 2 * n : ℤ) : ℚ) * kravchukPoly a b n = 0 := by
  have ha1 : 0 ≤ a + 1 := by omega
  have hext : ∀ m : ℤ, kravchukPoly a b m = ∑ k ∈ Icc 0 (a + 1), kravchukTerm a b m k := fun m ↦ by
    rw [kravchukPoly_def, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    exact sum_subset (Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ by
      rw [mem_Icc] at hk hnot; exact kravchukTerm_of_gt (by omega)
  rw [kravchukPoly_def, ite_eq_left_iff.mpr (fun h ↦ absurd ha1 h), hext (n + 1), hext n]
  simp_rw [mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl (fun k hk ↦ kravchukTerm_annihilator_a_cert a b n (mem_Icc.mp hk).1),
    sum_Icc_sub_eq (kravchukCertA a b n) (by omega),
    show kravchukCertA a b n (a + 1 + 1) = 0 by
      rw [kravchukCertA, intBinom_of_neg (k := a + 1 - (a + 1 + 1)) (by omega), mul_zero],
    show kravchukCertA a b n 0 = 0 by simp [kravchukCertA], sub_zero]

/-- Creative-telescoping annihilator $1 + (S_a - 1)\big(\frac{-1 + a - n}{2b} S_n +
\frac{1 + n}{2b}\big)$ for $\mathrm{Krav}(a, b; n)$ ($a \ge 0$, $b \ne 0$). -/
theorem kravchukPoly_creativeTelescoping {a b : ℤ} (ha : 0 ≤ a) (hb : (b : ℚ) ≠ 0) (n : ℤ) :
    kravchukPoly a b n +
      (((((-1 + (a + 1) - n : ℤ) : ℚ) / (2 * (b : ℚ)) * kravchukPoly (a + 1) b (n + 1) +
          ((1 + n : ℤ) : ℚ) / (2 * (b : ℚ)) * kravchukPoly (a + 1) b n) -
        (((-1 + a - n : ℤ) : ℚ) / (2 * (b : ℚ)) * kravchukPoly a b (n + 1) +
          ((1 + n : ℤ) : ℚ) / (2 * (b : ℚ)) * kravchukPoly a b n))) = 0 := by
  have ha1 : ((a + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < a + 1 by omega).ne'
  have h2b : (2 * (b : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero hb
  have h1 := kravchukPoly_annihilator_a ha b n
  have h2 := kravchukPoly_annihilator_a ha b (n + 1)
  have h3 := kravchukPoly_recurrence_n ha b n
  rw [show n + 1 + 1 = n + 2 by ring] at h2
  apply mul_left_cancel₀ (mul_ne_zero ha1 h2b)
  rw [mul_zero]; push_cast at h1 h2 h3 ⊢; field_simp [h2b]
  linear_combination -((1 + n : ℚ)) * h1 - ((a - n : ℚ)) * (h2 + h3)

/-! ### Guarded Rational-Function Evaluation and Translation Shifts -/

/-- Evaluation of a rational function $q \in \mathbb{Q}(X)$ at $n \in \mathbb{N}$. -/
noncomputable def ratEval (q : RatFunc ℚ) (n : ℕ) : ℚ := q.eval (RingHom.id ℚ) (n : ℚ)

/-- Definitional unfolding of `ratEval`. -/
theorem ratEval_def (q : RatFunc ℚ) (n : ℕ) : ratEval q n = q.eval (RingHom.id ℚ) (n : ℚ) := by
  rfl

/-- Explicit quotient formula `ratEval q n = q.num.eval n / q.denom.eval n`. -/
theorem ratEval_eq_div (q : RatFunc ℚ) (n : ℕ) :
    ratEval q n = q.num.eval (n : ℚ) / q.denom.eval (n : ℚ) := by rfl

/-- Evaluating $0 \in \mathbb{Q}(X)$ gives $0$. -/
@[simp, grind =]
theorem ratEval_zero (n : ℕ) : ratEval 0 n = 0 := by rw [ratEval_def, RatFunc.eval_zero]

/-- Evaluating $1 \in \mathbb{Q}(X)$ gives $1$. -/
@[simp, grind =]
theorem ratEval_one (n : ℕ) : ratEval 1 n = 1 := by rw [ratEval_def, RatFunc.eval_one]

/-- Evaluating a constant rational function `RatFunc.C c` gives `c`. -/
@[grind =]
theorem ratEval_C (c : ℚ) (n : ℕ) : ratEval (RatFunc.C c) n = c := by
  rw [ratEval_def, RatFunc.eval_C]; rfl

/-- Evaluating the indeterminate `RatFunc.X` at `n` gives `(n : ℚ)`. -/
@[simp, grind =]
theorem ratEval_X (n : ℕ) : ratEval RatFunc.X n = (n : ℚ) := by rw [ratEval_def, RatFunc.eval_X]

/-- Evaluating a polynomial coerced to `RatFunc ℚ` agrees with `Polynomial.eval`. -/
@[simp, grind =]
theorem ratEval_algebraMap (p : Polynomial ℚ) (n : ℕ) :
    ratEval (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) n = p.eval (n : ℚ) := by
  rw [ratEval_def, RatFunc.eval_algebraMap]; rfl

/-- Every nonzero polynomial over `ℚ` is nonzero at all sufficiently large natural numbers. -/
private theorem exists_nat_eval_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) ≠ 0 := by
  have hbound : ∀ s : Multiset ℚ, ∃ N : ℕ, ∀ x ∈ s, x < (N : ℚ) := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons a s ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := exists_nat_gt a
      refine ⟨max M N, fun x hx ↦ ?_⟩
      rcases Multiset.mem_cons.mp hx with rfl | hxs
      · exact hM.trans_le (Nat.cast_le.mpr (le_max_left M N))
      · exact (hN x hxs).trans_le (Nat.cast_le.mpr (le_max_right M N))
  obtain ⟨N, hN⟩ := hbound p.roots
  exact ⟨N, fun n hn h0 ↦ not_le_of_gt (hN _ ((mem_roots hp).mpr h0)) (Nat.cast_le.mpr hn)⟩

/-- The denominator of any $q \in \mathbb{Q}(X)$ is nonzero at all sufficiently large $n$. -/
theorem exists_nat_denom_eval_ne_zero (q : RatFunc ℚ) :
    ∃ N : ℕ, ∀ n ≥ N, q.denom.eval (n : ℚ) ≠ 0 :=
  exists_nat_eval_ne_zero q.denom_ne_zero

/-- Any nonzero $q \in \mathbb{Q}(X)$ has nonzero denominator and nonzero `ratEval` eventually. -/
theorem exists_nat_denom_and_ratEval_ne_zero {q : RatFunc ℚ} (hq : q ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, q.denom.eval (n : ℚ) ≠ 0 ∧ ratEval q n ≠ 0 := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_denom_eval_ne_zero q
  obtain ⟨N₂, hN₂⟩ := exists_nat_eval_ne_zero (RatFunc.num_ne_zero hq)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hd := hN₁ n ((le_max_left N₁ N₂).trans hn)
  exact ⟨hd, by rw [ratEval_eq_div]; exact div_ne_zero (hN₂ n ((le_max_right N₁ N₂).trans hn)) hd⟩

/-- Helper transferring non-vanishing of polynomial evaluation across divisibility. -/
private theorem eval_ne_zero_of_dvd {p q : Polynomial ℚ} {x : ℚ} (hdvd : p ∣ q)
    (hq : q.eval x ≠ 0) : p.eval x ≠ 0 := by
  rcases hdvd with ⟨r, rfl⟩; intro hp; exact hq (by rw [eval_mul, hp, zero_mul])

/-- Denominator non-vanishing is preserved under addition in `RatFunc ℚ`. -/
theorem denom_add_eval_ne_zero {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0) :
    (q₁ + q₂).denom.eval (n : ℚ) ≠ 0 :=
  eval_ne_zero_of_dvd (RatFunc.denom_add_dvd q₁ q₂) (by rw [eval_mul]; exact mul_ne_zero hq₁ hq₂)

/-- Guarded additivity of `ratEval`. -/
theorem ratEval_add {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0) :
    ratEval (q₁ + q₂) n = ratEval q₁ n + ratEval q₂ n := by
  rw [ratEval_def, ratEval_def, ratEval_def]
  exact RatFunc.eval_add (RingHom.id ℚ) (n : ℚ) hq₁ hq₂

/-- Denominator non-vanishing is preserved under multiplication in `RatFunc ℚ`. -/
theorem denom_mul_eval_ne_zero {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0) :
    (q₁ * q₂).denom.eval (n : ℚ) ≠ 0 :=
  eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd q₁ q₂) (by rw [eval_mul]; exact mul_ne_zero hq₁ hq₂)

/-- Guarded multiplicativity of `ratEval`. -/
theorem ratEval_mul {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0) :
    ratEval (q₁ * q₂) n = ratEval q₁ n * ratEval q₂ n := by
  rw [ratEval_def, ratEval_def, ratEval_def]
  exact RatFunc.eval_mul (RingHom.id ℚ) (n : ℚ) hq₁ hq₂

/-- Denominator non-vanishing is preserved under negation in `RatFunc ℚ`. -/
theorem denom_neg_eval_ne_zero {q : RatFunc ℚ} {n : ℕ} (hq : q.denom.eval (n : ℚ) ≠ 0) :
    (-q).denom.eval (n : ℚ) ≠ 0 := by
  have hneg : -q = RatFunc.C (-1 : ℚ) * q := by rw [map_neg, map_one, neg_one_mul]
  rw [hneg]
  exact denom_mul_eval_ne_zero (by rw [RatFunc.denom_C, eval_one]; exact one_ne_zero) hq

/-- Guarded negation for `ratEval`. -/
theorem ratEval_neg {q : RatFunc ℚ} {n : ℕ} (hq : q.denom.eval (n : ℚ) ≠ 0) :
    ratEval (-q) n = -ratEval q n := by
  have hneg : -q = RatFunc.C (-1 : ℚ) * q := by rw [map_neg, map_one, neg_one_mul]
  have hdC : (RatFunc.C (-1 : ℚ)).denom.eval (n : ℚ) ≠ 0 := by
    rw [RatFunc.denom_C, eval_one]; exact one_ne_zero
  rw [hneg, ratEval_mul hdC hq, ratEval_C, neg_one_mul]

/-- Denominator non-vanishing is preserved under subtraction in `RatFunc ℚ`. -/
theorem denom_sub_eval_ne_zero {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0) :
    (q₁ - q₂).denom.eval (n : ℚ) ≠ 0 := by
  rw [sub_eq_add_neg]; exact denom_add_eval_ne_zero hq₁ (denom_neg_eval_ne_zero hq₂)

/-- Guarded subtraction for `ratEval`. -/
theorem ratEval_sub {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0) :
    ratEval (q₁ - q₂) n = ratEval q₁ n - ratEval q₂ n := by
  rw [sub_eq_add_neg, ratEval_add hq₁ (denom_neg_eval_ne_zero hq₂), ratEval_neg hq₂,
    sub_eq_add_neg]

/-- Denominator non-vanishing for $q^{-1}$ when `ratEval q n ≠ 0`. -/
theorem denom_inv_eval_ne_zero {q : RatFunc ℚ} {n : ℕ}
    (hr : ratEval q n ≠ 0) :
    (q⁻¹).denom.eval (n : ℚ) ≠ 0 := by
  have hnum : q.num.eval (n : ℚ) ≠ 0 := fun h0 ↦ hr (by rw [ratEval_eq_div, h0, zero_div])
  exact eval_ne_zero_of_dvd (RatFunc.denom_inv_dvd q) hnum

/-- Guarded inversion for `ratEval`. -/
theorem ratEval_inv {q : RatFunc ℚ} {n : ℕ}
    (hq : q.denom.eval (n : ℚ) ≠ 0) (hr : ratEval q n ≠ 0) :
    ratEval q⁻¹ n = (ratEval q n)⁻¹ := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hr (ratEval_zero n)
  have hinv := denom_inv_eval_ne_zero hr
  exact eq_inv_of_mul_eq_one_right
    (by rw [← ratEval_mul hq hinv, mul_inv_cancel₀ hq0, ratEval_one])

/-- Denominator non-vanishing is preserved under division when `ratEval q₂ n ≠ 0`. -/
theorem denom_div_eval_ne_zero {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hr₂ : ratEval q₂ n ≠ 0) :
    (q₁ / q₂).denom.eval (n : ℚ) ≠ 0 := by
  rw [div_eq_mul_inv]; exact denom_mul_eval_ne_zero hq₁ (denom_inv_eval_ne_zero hr₂)

/-- Guarded division for `ratEval`. -/
theorem ratEval_div {q₁ q₂ : RatFunc ℚ} {n : ℕ}
    (hq₁ : q₁.denom.eval (n : ℚ) ≠ 0) (hq₂ : q₂.denom.eval (n : ℚ) ≠ 0)
    (hr₂ : ratEval q₂ n ≠ 0) :
    ratEval (q₁ / q₂) n = ratEval q₁ n / ratEval q₂ n := by
  rw [div_eq_mul_inv, ratEval_mul hq₁ (denom_inv_eval_ne_zero hr₂), ratEval_inv hq₂ hr₂,
    ← div_eq_mul_inv]

/-- Denominator non-vanishing is preserved under finite sums in `RatFunc ℚ`. -/
theorem denom_sum_eval_ne_zero {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) {n : ℕ}
    (hf : ∀ i ∈ s, (f i).denom.eval (n : ℚ) ≠ 0) :
    (∑ i ∈ s, f i).denom.eval (n : ℚ) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact denom_add_eval_ne_zero (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Guarded finite-sum linearity of `ratEval`. -/
theorem ratEval_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) {n : ℕ}
    (hf : ∀ i ∈ s, (f i).denom.eval (n : ℚ) ≠ 0) :
    ratEval (∑ i ∈ s, f i) n = ∑ i ∈ s, ratEval (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      ratEval_add (hf a (mem_insert_self a s))
        (denom_sum_eval_ne_zero s f fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Action of `RatFunc.translationAut c` on coerced polynomials via `Polynomial.comp`. -/
private theorem translationAut_algebraMap (c : ℚ) (p : Polynomial ℚ) :
    RatFunc.translationAut c (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.comp (X + C c)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_comp, map_add]
  | monomial k a =>
    have hCa : RatFunc.translationAut c (RatFunc.C a) = RatFunc.C a := by
      rw [eq_ratCast, map_ratCast]
    rw [RatFunc.algebraMap_monomial, map_mul, map_pow, hCa, RatFunc.translationAut_X,
      monomial_comp, map_mul, map_pow, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]

/-- Pointwise denominator guard and shift formula for `RatFunc.translationAut (-(n₀ : ℚ)) q`. -/
theorem ratEval_translationAut_sub_of_denom_ne_zero (n₀ : ℕ) (q : RatFunc ℚ) {n : ℕ}
    (hn : n₀ ≤ n) (hd : q.denom.eval ((n - n₀ : ℕ) : ℚ) ≠ 0) :
    (RatFunc.translationAut (-(n₀ : ℚ)) q).denom.eval (n : ℚ) ≠ 0 ∧
      ratEval (RatFunc.translationAut (-(n₀ : ℚ)) q) n = ratEval q (n - n₀) := by
  set σ := RatFunc.translationAut (-(n₀ : ℚ))
  set num' := q.num.comp (X + C (-(n₀ : ℚ)))
  set den' := q.denom.comp (X + C (-(n₀ : ℚ)))
  have hσq : σ q = algebraMap (Polynomial ℚ) (RatFunc ℚ) num' /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) den' := by
    conv_lhs => rw [← RatFunc.num_div_denom q]
    rw [map_div₀, translationAut_algebraMap, translationAut_algebraMap]
  have hsub : (n : ℚ) + -(n₀ : ℚ) = ((n - n₀ : ℕ) : ℚ) := by rw [Nat.cast_sub hn, sub_eq_add_neg]
  have hden_eval : den'.eval (n : ℚ) = q.denom.eval ((n - n₀ : ℕ) : ℚ) := by
    simp [den', eval_comp, hsub]
  have hnum_eval : num'.eval (n : ℚ) = q.num.eval ((n - n₀ : ℕ) : ℚ) := by
    simp [num', eval_comp, hsub]
  have hden'_ne : den'.eval (n : ℚ) ≠ 0 := hden_eval.symm ▸ hd
  refine ⟨by rw [hσq]; exact eval_ne_zero_of_dvd (RatFunc.denom_div_dvd num' den') hden'_ne, ?_⟩
  rw [hσq, ratEval_div (by simp) (by simp) (by simpa using hden'_ne), ratEval_algebraMap,
    ratEval_algebraMap, hnum_eval, hden_eval, ratEval_eq_div]

/-- Eventual denominator guard and evaluation shift for `RatFunc.translationAut (-(n₀ : ℚ)) q`. -/
theorem exists_nat_translationAut_sub (n₀ : ℕ) (q : RatFunc ℚ) :
    ∃ N : ℕ, n₀ ≤ N ∧ ∀ n ≥ N,
      (RatFunc.translationAut (-(n₀ : ℚ)) q).denom.eval (n : ℚ) ≠ 0 ∧
        ratEval (RatFunc.translationAut (-(n₀ : ℚ)) q) n = ratEval q (n - n₀) := by
  obtain ⟨M, hM⟩ := exists_nat_denom_eval_ne_zero q
  exact ⟨M + n₀, Nat.le_add_left n₀ M, fun n hn ↦
    ratEval_translationAut_sub_of_denom_ne_zero n₀ q (by omega) (hM (n - n₀) (by omega))⟩

/-! ### `IsEventuallyRatMul` and Recurrence Preservation of Asymptotic Shapes -/

/-- `IsEventuallyRatMul G C` asserts that $G(n) = C(n) \cdot q(n)$ for all large positive $n$ and
a pole-free rational function $q \in \mathbb{Q}(X)$. -/
def IsEventuallyRatMul (G C : ℕ → ℚ) : Prop :=
  ∃ (N : ℕ) (q : RatFunc ℚ), ∀ n ≥ N, 0 < n →
    q.denom.eval (n : ℚ) ≠ 0 ∧ G n = C n * ratEval q n

/-- Definitional unfolding of `IsEventuallyRatMul`. -/
theorem isEventuallyRatMul_def (G C : ℕ → ℚ) :
    IsEventuallyRatMul G C ↔
      ∃ (N : ℕ) (q : RatFunc ℚ), ∀ n ≥ N, 0 < n →
        q.denom.eval (n : ℚ) ≠ 0 ∧ G n = C n * ratEval q n := by rfl

/-- The zero sequence is an eventual rational multiple of any scale $C$. -/
theorem IsEventuallyRatMul.zero (C : ℕ → ℚ) : IsEventuallyRatMul (fun _ ↦ 0) C :=
  ⟨0, 0, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩

/-- Any sequence $C$ is an eventual rational multiple of itself (via $q = 1$). -/
theorem IsEventuallyRatMul.refl (C : ℕ → ℚ) : IsEventuallyRatMul C C :=
  ⟨0, 1, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩

/-- Closure of `IsEventuallyRatMul` under addition. -/
theorem IsEventuallyRatMul.add {G₁ G₂ C : ℕ → ℚ}
    (h₁ : IsEventuallyRatMul G₁ C) (h₂ : IsEventuallyRatMul G₂ C) :
    IsEventuallyRatMul (fun n ↦ G₁ n + G₂ n) C := by
  obtain ⟨N₁, q₁, hq₁⟩ := h₁; obtain ⟨N₂, q₂, hq₂⟩ := h₂
  refine ⟨max N₁ N₂, q₁ + q₂, fun n hn hpos ↦ ?_⟩
  obtain ⟨hd₁, he₁⟩ := hq₁ n ((le_max_left N₁ N₂).trans hn) hpos
  obtain ⟨hd₂, he₂⟩ := hq₂ n ((le_max_right N₁ N₂).trans hn) hpos
  exact ⟨denom_add_eval_ne_zero hd₁ hd₂, by dsimp only; rw [he₁, he₂, ratEval_add hd₁ hd₂, mul_add]⟩

/-- Closure of `IsEventuallyRatMul` under negation. -/
theorem IsEventuallyRatMul.neg {G C : ℕ → ℚ} (h : IsEventuallyRatMul G C) :
    IsEventuallyRatMul (fun n ↦ -G n) C := by
  obtain ⟨N, q, hq⟩ := h
  refine ⟨N, -q, fun n hn hpos ↦ ?_⟩
  obtain ⟨hd, he⟩ := hq n hn hpos
  exact ⟨denom_neg_eval_ne_zero hd, by dsimp only; rw [he, ratEval_neg hd, mul_neg]⟩

/-- Closure of `IsEventuallyRatMul` under subtraction. -/
theorem IsEventuallyRatMul.sub {G₁ G₂ C : ℕ → ℚ}
    (h₁ : IsEventuallyRatMul G₁ C) (h₂ : IsEventuallyRatMul G₂ C) :
    IsEventuallyRatMul (fun n ↦ G₁ n - G₂ n) C := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `IsEventuallyRatMul` under multiplication by an evaluated `RatFunc ℚ`. -/
theorem IsEventuallyRatMul.ratFunc_mul {G C : ℕ → ℚ} (p : RatFunc ℚ)
    (h : IsEventuallyRatMul G C) :
    IsEventuallyRatMul (fun n ↦ ratEval p n * G n) C := by
  obtain ⟨Np, hp⟩ := exists_nat_denom_eval_ne_zero p
  obtain ⟨N, q, hq⟩ := h
  refine ⟨max Np N, p * q, fun n hn hpos ↦ ?_⟩
  have hdp := hp n ((le_max_left Np N).trans hn)
  obtain ⟨hdq, heq⟩ := hq n ((le_max_right Np N).trans hn) hpos
  exact ⟨denom_mul_eval_ne_zero hdp hdq, by dsimp only; rw [heq, ratEval_mul hdp hdq]; ring⟩

/-- Closure of `IsEventuallyRatMul` under scalar multiplication by a constant. -/
theorem IsEventuallyRatMul.const_mul (c : ℚ) {G C : ℕ → ℚ} (h : IsEventuallyRatMul G C) :
    IsEventuallyRatMul (fun n ↦ c * G n) C := by
  have hC := h.ratFunc_mul (RatFunc.C c)
  simpa only [ratEval_C] using hC

/-- Multiplicative compatibility of `IsEventuallyRatMul` across two scale sequences $C_1, C_2$. -/
theorem IsEventuallyRatMul.mul_scale {G₁ C₁ G₂ C₂ : ℕ → ℚ}
    (h₁ : IsEventuallyRatMul G₁ C₁) (h₂ : IsEventuallyRatMul G₂ C₂) :
    IsEventuallyRatMul (fun n ↦ G₁ n * G₂ n) (fun n ↦ C₁ n * C₂ n) := by
  obtain ⟨N₁, q₁, hq₁⟩ := h₁; obtain ⟨N₂, q₂, hq₂⟩ := h₂
  refine ⟨max N₁ N₂, q₁ * q₂, fun n hn hpos ↦ ?_⟩
  obtain ⟨hd₁, he₁⟩ := hq₁ n ((le_max_left N₁ N₂).trans hn) hpos
  obtain ⟨hd₂, he₂⟩ := hq₂ n ((le_max_right N₁ N₂).trans hn) hpos
  exact ⟨denom_mul_eval_ne_zero hd₁ hd₂,
    by dsimp only; rw [he₁, he₂, ratEval_mul hd₁ hd₂]; ring⟩

/-- Eventual congruence invariance of `IsEventuallyRatMul`. -/
theorem IsEventuallyRatMul.congr_eventually {G₁ G₂ C : ℕ → ℚ}
    (h : IsEventuallyRatMul G₁ C) (heq : ∃ M : ℕ, ∀ n ≥ M, 0 < n → G₂ n = G₁ n) :
    IsEventuallyRatMul G₂ C := by
  obtain ⟨N, q, hq⟩ := h; obtain ⟨M, hM⟩ := heq
  refine ⟨max N M, q, fun n hn hpos ↦ ?_⟩
  obtain ⟨hd, he⟩ := hq n ((le_max_left N M).trans hn) hpos
  exact ⟨hd, (hM n ((le_max_right N M).trans hn) hpos).trans he⟩

/-- Index-shift composition for `IsEventuallyRatMul`. -/
theorem IsEventuallyRatMul.comp_sub {G C : ℕ → ℚ} (n₀ : ℕ)
    (hG : IsEventuallyRatMul G C) (hC : IsEventuallyRatMul (fun n ↦ C (n - n₀)) C) :
    IsEventuallyRatMul (fun n ↦ G (n - n₀)) C := by
  obtain ⟨N₁, q, hq⟩ := hG; obtain ⟨N₂, r, hr⟩ := hC
  refine ⟨max (N₁ + n₀ + 1) N₂, r * RatFunc.translationAut (-(n₀ : ℚ)) q, fun n hn hpos ↦ ?_⟩
  have hn1 : N₁ + n₀ + 1 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hdq, heq⟩ := hq (n - n₀) (by omega) (by omega)
  obtain ⟨hdtr, hetr⟩ := ratEval_translationAut_sub_of_denom_ne_zero n₀ q (by omega) hdq
  obtain ⟨hdr, her⟩ := hr n ((le_max_right _ _).trans hn) hpos
  dsimp only at her ⊢
  exact ⟨denom_mul_eval_ne_zero hdr hdtr,
    by rw [heq, her, ← hetr, ratEval_mul hdr hdtr, mul_assoc]⟩

/-- Shared single-step algebraic evaluation for degree-$d$ rational-coefficient recurrences. -/
private theorem recurrence_step_ratEval {d : ℕ} {F : ℕ → ℕ → ℚ} {C : ℕ → ℚ}
    {pj : Fin (d + 1) → RatFunc ℚ} {q_prev : Fin d → RatFunc ℚ} {j n : ℕ}
    (hden : ∀ i : Fin (d + 1), (pj i).denom.eval (n : ℚ) ≠ 0)
    (hr0 : ratEval (pj 0) n ≠ 0)
    (hprev : ∀ r : Fin d,
      (q_prev r).denom.eval (n : ℚ) ≠ 0 ∧ F (j - (r.val + 1)) n = C n * ratEval (q_prev r) n)
    (hrec_n : ∑ i : Fin (d + 1), ratEval (pj i) n * F (j - i.val) n = 0) :
    (-((∑ r : Fin d, pj r.succ * q_prev r) / pj 0)).denom.eval (n : ℚ) ≠ 0 ∧
      F j n = C n * ratEval (-((∑ r : Fin d, pj r.succ * q_prev r) / pj 0)) n := by
  let numSum : RatFunc ℚ := ∑ r : Fin d, pj r.succ * q_prev r
  have hd_sum : numSum.denom.eval (n : ℚ) ≠ 0 :=
    denom_sum_eval_ne_zero univ _ fun r _ ↦ denom_mul_eval_ne_zero (hden r.succ) (hprev r).1
  have hd_div := denom_div_eval_ne_zero hd_sum hr0
  refine ⟨denom_neg_eval_ne_zero hd_div, ?_⟩
  rw [ratEval_neg hd_div, ratEval_div hd_sum (hden 0) hr0,
    ratEval_sum univ _ fun r _ ↦ denom_mul_eval_ne_zero (hden r.succ) (hprev r).1]
  have hsum_eq : (∑ r : Fin d, ratEval (pj r.succ * q_prev r) n) * C n =
      ∑ r : Fin d, ratEval (pj r.succ) n * F (j - (r.val + 1)) n := by
    rw [sum_mul]; refine sum_congr rfl fun r _ ↦ ?_
    rw [ratEval_mul (hden r.succ) (hprev r).1, (hprev r).2]; ring
  rw [Fin.sum_univ_succ] at hrec_n
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at hrec_n
  apply mul_left_cancel₀ hr0
  have hclear : ratEval (pj 0) n *
      (C n * -((∑ r : Fin d, ratEval (pj r.succ * q_prev r) n) / ratEval (pj 0) n)) =
      -((∑ r : Fin d, ratEval (pj r.succ * q_prev r) n) * C n) := by field_simp [hr0]
  rw [hclear, hsum_eq]; linear_combination hrec_n

/-- Pointwise recurrence preservation of rational-multiple shapes on $S \subseteq \mathbb{N}$. -/
theorem exists_ratFunc_mul_of_pointwise_linearRecurrence {d : ℕ} {S : Set ℕ}
    {F : ℕ → ℕ → ℚ} {C : ℕ → ℚ} {p : ℕ → Fin (d + 1) → RatFunc ℚ}
    (hden : ∀ k ≥ d, ∀ i : Fin (d + 1), ∀ n ∈ S, (p k i).denom.eval (n : ℚ) ≠ 0)
    (hp0 : ∀ k ≥ d, ∀ n ∈ S, ratEval (p k 0) n ≠ 0)
    (hrec : ∀ k ≥ d, ∀ n ∈ S, ∑ i : Fin (d + 1), ratEval (p k i) n * F (k - i.val) n = 0)
    (hbase : ∀ i < d, ∃ q : RatFunc ℚ, ∀ n ∈ S,
      q.denom.eval (n : ℚ) ≠ 0 ∧ F i n = C n * ratEval q n) :
    ∀ j : ℕ, ∃ q : RatFunc ℚ, ∀ n ∈ S,
      q.denom.eval (n : ℚ) ≠ 0 ∧ F j n = C n * ratEval q n := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hjd : j < d
    · exact hbase j hjd
    · have hj : d ≤ j := Nat.le_of_not_lt hjd
      choose q_prev hq_prev using fun r : Fin d ↦ ih (j - (r.val + 1)) (by omega)
      exact ⟨-((∑ r : Fin d, p j r.succ * q_prev r) / p j 0), fun n hnS ↦
        recurrence_step_ratEval (fun i ↦ hden j hj i n hnS) (hp0 j hj n hnS)
          (fun r ↦ hq_prev r n hnS) (hrec j hj n hnS)⟩

/-- Eventual recurrence preservation for `IsEventuallyRatMul` along a degree-$d$ recurrence. -/
theorem isEventuallyRatMul_of_linearRecurrence {d : ℕ} {F : ℕ → ℕ → ℚ} {C : ℕ → ℚ}
    {p : ℕ → Fin (d + 1) → RatFunc ℚ}
    (hp0 : ∀ k ≥ d, p k 0 ≠ 0)
    (hrec : ∀ k ≥ d, ∃ N : ℕ, ∀ n ≥ N,
      (∀ i : Fin (d + 1), (p k i).denom.eval (n : ℚ) ≠ 0) →
        ∑ i : Fin (d + 1), ratEval (p k i) n * F (k - i.val) n = 0)
    (hbase : ∀ i < d, IsEventuallyRatMul (F i) C) :
    ∀ j : ℕ, IsEventuallyRatMul (F j) C := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hjd : j < d
    · exact hbase j hjd
    · have hj : d ≤ j := Nat.le_of_not_lt hjd
      choose N_prev q_prev hq_prev using fun r : Fin d ↦ ih (j - (r.val + 1)) (by omega)
      obtain ⟨N_rec, hN_rec⟩ := hrec j hj
      obtain ⟨N_p0, hN_p0⟩ := exists_nat_denom_and_ratEval_ne_zero (hp0 j hj)
      choose N_den hN_den using fun i : Fin (d + 1) ↦ exists_nat_denom_eval_ne_zero (p j i)
      refine ⟨max (max N_rec N_p0) (max (univ.sup N_den) (univ.sup N_prev)),
        -((∑ r : Fin d, p j r.succ * q_prev r) / p j 0), fun n hn hpos ↦ ?_⟩
      have hn_den : ∀ i : Fin (d + 1), (p j i).denom.eval (n : ℚ) ≠ 0 := fun i ↦
        hN_den i n (((le_sup (mem_univ i)).trans (le_max_left _ _)).trans
          ((le_max_right _ _).trans hn))
      exact recurrence_step_ratEval hn_den
        (hN_p0 n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)).2
        (fun r ↦ hq_prev r n (((le_sup (mem_univ r)).trans (le_max_right _ _)).trans
          ((le_max_right _ _).trans hn)) hpos)
        (hN_rec n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hn_den)

/-! ### Binomial Scaling Factor `binomScale` and `HasOneThirdShape` -/

/-- Central binomial scaling factor $\binom{2n}{n}^3 / \binom{6n+2}{3n+1}$. -/
def binomScale (n : ℕ) : ℚ :=
  (Nat.choose (2 * n) n : ℚ) ^ 3 / (Nat.choose (6 * n + 2) (3 * n + 1) : ℚ)

/-- Definitional unfolding of `binomScale`. -/
theorem binomScale_def (n : ℕ) :
    binomScale n = (Nat.choose (2 * n) n : ℚ) ^ 3 / (Nat.choose (6 * n + 2) (3 * n + 1) : ℚ) := by
  rfl

/-- `binomScale n` is strictly positive for all $n \in \mathbb{N}$. -/
theorem binomScale_pos (n : ℕ) : 0 < binomScale n := by
  rw [binomScale_def]
  exact div_pos (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) 3)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

/-- `binomScale n` is nonzero for all $n \in \mathbb{N}$. -/
theorem binomScale_ne_zero (n : ℕ) : binomScale n ≠ 0 := (binomScale_pos n).ne'

/-- Factorial expansion
$\mathrm{binomScale}(n) = \frac{(2n)!^3}{(n!)^6} \cdot \frac{(3n+1)!^2}{(6n+2)!}$. -/
theorem binomScale_eq_factorials (n : ℕ) :
    binomScale n =
      ((Nat.factorial (2 * n) : ℚ) ^ 3 / (Nat.factorial n : ℚ) ^ 6) *
        ((Nat.factorial (3 * n + 1) : ℚ) ^ 2 / (Nat.factorial (6 * n + 2) : ℚ)) := by
  rw [binomScale_def]
  have hc1 : (Nat.choose (2 * n) n : ℚ) * (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ) =
      (Nat.factorial (2 * n) : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [show n + n = 2 * n by omega] at h; exact_mod_cast h
  have hc2 : (Nat.choose (6 * n + 2) (3 * n + 1) : ℚ) *
      (Nat.factorial (3 * n + 1) : ℚ) * (Nat.factorial (3 * n + 1) : ℚ) =
      (Nat.factorial (6 * n + 2) : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (3 * n + 1) (3 * n + 1)
    rw [show (3 * n + 1) + (3 * n + 1) = 6 * n + 2 by omega] at h; exact_mod_cast h
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hf3 : (Nat.factorial (3 * n + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * n + 1))
  have hc2_ne : (Nat.choose (6 * n + 2) (3 * n + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← hc1, ← hc2]; field_simp [hfn, hf3, hc2_ne]

/-- Polynomial $\prod_{j=0}^{m-1} (k X + j + 1) \in \mathbb{Q}[X]$ for $(m + k n)! / (k n)!$. -/
private noncomputable def shiftedFactorialPoly (k m : ℕ) : Polynomial ℚ :=
  ∏ j ∈ range m, (C (k : ℚ) * X + C ((j + 1 : ℕ) : ℚ))

/-- Factorial step $(m + k n)! = (k n)! \cdot P_{k,m}(n)$ and strict positivity of $P_{k,m}(n)$. -/
private theorem factorial_add_mul_eq_eval (k m n : ℕ) :
    (Nat.factorial (m + k * n) : ℚ) =
      (Nat.factorial (k * n) : ℚ) * (shiftedFactorialPoly k m).eval (n : ℚ) ∧
    0 < (shiftedFactorialPoly k m).eval (n : ℚ) := by
  induction m with
  | zero => simp [shiftedFactorialPoly]
  | succ m ih =>
    rw [show m + 1 + k * n = (m + k * n) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, ih.1]
    have hev : (shiftedFactorialPoly k (m + 1)).eval (n : ℚ) =
        (shiftedFactorialPoly k m).eval (n : ℚ) * ((k : ℚ) * (n : ℚ) + ((m + 1 : ℕ) : ℚ)) := by
      simp [shiftedFactorialPoly, prod_range_succ]
    rw [hev]
    exact ⟨by push_cast; ring, mul_pos ih.2 (by positivity)⟩

/-- Factorial prefactor reduction: $(c + 2n)! / (b + 2n + 1)_{c + 2n}$ is an eventual rational
multiple of $(2n)!^2 / (4n)!$. -/
theorem isEventuallyRatMul_factorial_div_pochhammerQ (b c : ℕ) :
    IsEventuallyRatMul
      (fun n ↦ (Nat.factorial (c + 2 * n) : ℚ) /
        pochhammerQ ((b + 2 * n + 1 : ℕ) : ℚ) (c + 2 * n))
      (fun n ↦ (Nat.factorial (2 * n) : ℚ) ^ 2 / (Nat.factorial (4 * n) : ℚ)) := by
  let numP := shiftedFactorialPoly 2 c * shiftedFactorialPoly 2 b
  let denP := shiftedFactorialPoly 4 (b + c)
  let q : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) numP /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) denP
  refine ⟨0, q, fun n _ _ ↦ ?_⟩
  obtain ⟨hc_eq, _⟩ := factorial_add_mul_eq_eval 2 c n
  obtain ⟨hb_eq, hb_pos⟩ := factorial_add_mul_eq_eval 2 b n
  obtain ⟨hbc_eq, hbc_pos⟩ := factorial_add_mul_eq_eval 4 (b + c) n
  have hden_ne : denP.eval (n : ℚ) ≠ 0 := hbc_pos.ne'
  refine ⟨eval_ne_zero_of_dvd (RatFunc.denom_div_dvd numP denP) hden_ne, ?_⟩
  dsimp only
  rw [pochhammerQ_natCast_eq_div_factorial (by omega),
    show b + 2 * n + 1 - 1 = b + 2 * n by omega,
    show b + 2 * n + 1 + (c + 2 * n) - 1 = (b + c) + 4 * n by omega, hc_eq, hb_eq, hbc_eq,
    ratEval_div (by simp) (by simp) (by simpa using hden_ne), ratEval_algebraMap,
    ratEval_algebraMap]
  simp only [numP, eval_mul]
  have hf2b : (Nat.factorial (2 * n) : ℚ) * (shiftedFactorialPoly 2 b).eval (n : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hb_pos.ne'
  have hf4 : (Nat.factorial (4 * n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hden_ne, hf4, hf2b]; ring

/-- Combining the three asymptotic factors of the parameter-$a$ difference formula yields an
eventual rational multiple of `binomScale`. -/
theorem isEventuallyRatMul_binomScale_of_three_factors {G₁ G₂ G₃ : ℕ → ℚ}
    (h₁ : IsEventuallyRatMul G₁
      (fun n ↦ (Nat.factorial (2 * n) : ℚ) ^ 2 / (Nat.factorial (4 * n) : ℚ)))
    (h₂ : IsEventuallyRatMul G₂
      (fun n ↦ (-1 : ℚ) ^ n * (Nat.factorial (3 * n + 1) : ℚ) / (Nat.factorial n : ℚ) ^ 3))
    (h₃ : IsEventuallyRatMul G₃
      (fun n ↦ (-1 : ℚ) ^ n *
        ((Nat.factorial (2 * n) : ℚ) * (Nat.factorial (3 * n + 1) : ℚ) *
          (Nat.factorial (4 * n) : ℚ)) /
        ((Nat.factorial n : ℚ) ^ 3 * (Nat.factorial (6 * n + 2) : ℚ)))) :
    IsEventuallyRatMul (fun n ↦ G₁ n * G₂ n * G₃ n) binomScale := by
  obtain ⟨N, q, hq⟩ := (h₁.mul_scale h₂).mul_scale h₃
  refine ⟨N, q, fun n hn hpos ↦ ?_⟩
  obtain ⟨hd, he⟩ := hq n hn hpos
  refine ⟨hd, he.trans ?_⟩
  dsimp only
  congr 1
  rw [binomScale_eq_factorials]
  have hf4 : (Nat.factorial (4 * n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : (Nat.factorial (6 * n + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hprod :
      (Nat.factorial (2 * n) : ℚ) ^ 2 / (Nat.factorial (4 * n) : ℚ) *
        ((-1 : ℚ) ^ n * (Nat.factorial (3 * n + 1) : ℚ) / (Nat.factorial n : ℚ) ^ 3) *
        ((-1 : ℚ) ^ n * ((Nat.factorial (2 * n) : ℚ) * (Nat.factorial (3 * n + 1) : ℚ) *
          (Nat.factorial (4 * n) : ℚ)) /
          ((Nat.factorial n : ℚ) ^ 3 * (Nat.factorial (6 * n + 2) : ℚ))) =
      ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) *
        (((Nat.factorial (2 * n) : ℚ) ^ 3 / (Nat.factorial n : ℚ) ^ 6) *
          ((Nat.factorial (3 * n + 1) : ℚ) ^ 2 / (Nat.factorial (6 * n + 2) : ℚ))) := by
    field_simp [hf4, hfn, hf6]
  rw [hprod, hsign, one_mul]

/-- Exact rational ratio between `binomScale m` and `binomScale (m + 1)`. -/
theorem binomScale_sub_one_eq (m : ℕ) :
    binomScale m = binomScale (m + 1) *
      (((m + 1 : ℚ) ^ 2 * (6 * (m : ℚ) + 5) * (6 * (m : ℚ) + 7)) /
        ((2 * (m : ℚ) + 1) ^ 2 * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 4))) := by
  rw [binomScale_eq_factorials m, binomScale_eq_factorials (m + 1),
    show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
    show 3 * (m + 1) + 1 = 3 * m + 1 + 1 + 1 + 1 by omega,
    show 6 * (m + 1) + 2 = 6 * m + 2 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfn : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : (Nat.factorial (6 * m + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfn, hf6]; ring

/-- Unit shift `binomScale (n - 1)` is an eventual rational multiple of `binomScale n`. -/
theorem isEventuallyRatMul_binomScale_sub_one :
    IsEventuallyRatMul (fun n ↦ binomScale (n - 1)) binomScale := by
  let numP : Polynomial ℚ := X ^ 2 * (C 6 * X - C 1) * (C 6 * X + C 1)
  let denP : Polynomial ℚ := (C 2 * X - C 1) ^ 2 * (C 3 * X - C 1) * (C 3 * X + C 1)
  let q : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) numP /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) denP
  refine ⟨1, q, fun n hn _ ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hden_eval : denP.eval ((m + 1 : ℕ) : ℚ) =
      (2 * (m : ℚ) + 1) ^ 2 * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 4) := by
    simp only [denP, eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X, Nat.cast_add,
      Nat.cast_one]; ring
  have hnum_eval : numP.eval ((m + 1 : ℕ) : ℚ) =
      ((m : ℚ) + 1) ^ 2 * (6 * (m : ℚ) + 5) * (6 * (m : ℚ) + 7) := by
    simp only [numP, eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X, Nat.cast_add,
      Nat.cast_one]; ring
  have hden_pos : 0 < denP.eval ((m + 1 : ℕ) : ℚ) := by rw [hden_eval]; positivity
  refine ⟨eval_ne_zero_of_dvd (RatFunc.denom_div_dvd numP denP) hden_pos.ne', ?_⟩
  dsimp only
  rw [Nat.add_sub_cancel, binomScale_sub_one_eq m,
    ratEval_div (by simp) (by simp) (by simpa using hden_pos.ne'), ratEval_algebraMap,
    ratEval_algebraMap, hnum_eval, hden_eval]

/-- Arbitrary index shift `binomScale (n - n₀)` is an eventual rational multiple of `binomScale`. -/
theorem isEventuallyRatMul_binomScale_sub (n₀ : ℕ) :
    IsEventuallyRatMul (fun n ↦ binomScale (n - n₀)) binomScale := by
  induction n₀ with
  | zero => exact IsEventuallyRatMul.refl binomScale
  | succ n₀ ih =>
    refine (ih.comp_sub 1 isEventuallyRatMul_binomScale_sub_one).congr_eventually
      ⟨0, fun n _ _ ↦ ?_⟩
    rw [Nat.sub_sub, add_comm 1 n₀]

/-- Asymptotic $1/3$-phenomenon predicate: for all sufficiently large positive $n$,
$P(n) = \frac{1}{3} + f(n) \binom{2n}{n}^3 / \binom{6n+2}{3n+1}$ with $f \in \mathbb{Q}(X)$. -/
def HasOneThirdShape (P : ℕ → ℚ) : Prop :=
  ∃ (N : ℕ) (f : RatFunc ℚ), ∀ n ≥ N, 0 < n →
    f.denom.eval (n : ℚ) ≠ 0 ∧ P n = 1 / 3 + ratEval f n * binomScale n

/-- Definitional unfolding of `HasOneThirdShape`. -/
theorem hasOneThirdShape_def (P : ℕ → ℚ) :
    HasOneThirdShape P ↔
      ∃ (N : ℕ) (f : RatFunc ℚ), ∀ n ≥ N, 0 < n →
        f.denom.eval (n : ℚ) ≠ 0 ∧ P n = 1 / 3 + ratEval f n * binomScale n := by rfl

/-- Characterization of `HasOneThirdShape P` as `IsEventuallyRatMul (P - 1/3) binomScale`. -/
theorem hasOneThirdShape_iff_isEventuallyRatMul_sub {P : ℕ → ℚ} :
    HasOneThirdShape P ↔ IsEventuallyRatMul (fun n ↦ P n - 1 / 3) binomScale := by
  rw [hasOneThirdShape_def, isEventuallyRatMul_def]
  refine ⟨fun ⟨N, f, hf⟩ ↦ ⟨N, f, fun n hn hpos ↦ ?_⟩,
    fun ⟨N, f, hf⟩ ↦ ⟨N, f, fun n hn hpos ↦ ?_⟩⟩
  · obtain ⟨hd, he⟩ := hf n hn hpos; exact ⟨hd, by rw [he]; ring⟩
  · obtain ⟨hd, he⟩ := hf n hn hpos; exact ⟨hd, by linear_combination he⟩

/-- The constant sequence $1/3$ satisfies `HasOneThirdShape`. -/
theorem HasOneThirdShape.const_one_third : HasOneThirdShape (fun _ ↦ 1 / 3) := by
  rw [hasOneThirdShape_iff_isEventuallyRatMul_sub]
  simpa using IsEventuallyRatMul.zero binomScale

/-- Eventual congruence invariance of `HasOneThirdShape`. -/
theorem HasOneThirdShape.congr_eventually {P Q : ℕ → ℚ}
    (hP : HasOneThirdShape P) (heq : ∃ M : ℕ, ∀ n ≥ M, 0 < n → Q n = P n) :
    HasOneThirdShape Q := by
  rw [hasOneThirdShape_iff_isEventuallyRatMul_sub] at hP ⊢
  obtain ⟨M, hM⟩ := heq
  exact hP.congr_eventually ⟨M, fun n hn hpos ↦ by rw [hM n hn hpos]⟩

/-- Closure of `HasOneThirdShape` under `binomScale`-rational-multiple differences. -/
theorem HasOneThirdShape.of_sub_mem {P Q : ℕ → ℚ}
    (hQ : HasOneThirdShape Q) (hdiff : IsEventuallyRatMul (fun n ↦ P n - Q n) binomScale) :
    HasOneThirdShape P := by
  rw [hasOneThirdShape_iff_isEventuallyRatMul_sub] at hQ ⊢
  exact (hdiff.add hQ).congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩

/-- The difference of any two `HasOneThirdShape` sequences is an eventual rational multiple of
`binomScale`. -/
theorem HasOneThirdShape.sub_mem {P Q : ℕ → ℚ}
    (hP : HasOneThirdShape P) (hQ : HasOneThirdShape Q) :
    IsEventuallyRatMul (fun n ↦ P n - Q n) binomScale := by
  rw [hasOneThirdShape_iff_isEventuallyRatMul_sub] at hP hQ
  exact (hP.sub hQ).congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩

/-- Index-shift invariance of `HasOneThirdShape`: $P(n)$ implies $P(n - n_0)$. -/
theorem HasOneThirdShape.comp_sub {P : ℕ → ℚ} (n₀ : ℕ) (h : HasOneThirdShape P) :
    HasOneThirdShape (fun n ↦ P (n - n₀)) := by
  rw [hasOneThirdShape_iff_isEventuallyRatMul_sub] at h ⊢
  exact h.comp_sub n₀ (isEventuallyRatMul_binomScale_sub n₀)

/-- Three-term probability complementation: if $P_1 + P_2 + P_3 = 1$ eventually and $P_2, P_3$
have the $1/3$-shape, then so does $P_1$. -/
theorem HasOneThirdShape.of_sum_eq_one {P₁ P₂ P₃ : ℕ → ℚ}
    (hsum : ∃ N, ∀ n ≥ N, P₁ n + P₂ n + P₃ n = 1)
    (h₂ : HasOneThirdShape P₂) (h₃ : HasOneThirdShape P₃) :
    HasOneThirdShape P₁ := by
  rw [hasOneThirdShape_iff_isEventuallyRatMul_sub] at h₂ h₃ ⊢
  obtain ⟨N, hN⟩ := hsum
  refine (h₂.add h₃).neg.congr_eventually ⟨N, fun n hn _ ↦ ?_⟩
  linear_combination hN n hn

end Papers.arxiv_2607_10449
