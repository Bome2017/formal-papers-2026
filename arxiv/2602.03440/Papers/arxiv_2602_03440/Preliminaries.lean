module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Merve Mutluer, "A New
   Expression for the Bernoulli Numbers and its Applications", arXiv:2602.03440,
   https://arxiv.org/abs/2602.03440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Tactic

/-!
# Preliminaries: Generalized Harmonic Numbers, Falling Harmonic Sums, and Worpitzky Identities

This module develops the foundational definitions and auxiliary identities used in Kargın and
Mutluer's study of Bernoulli-number formulas via Stirling numbers and harmonic numbers (from
`KM-arxiv.tex`):

- Rational generalized harmonic numbers $H_n^{(m)} = \sum_{i=1}^n i^{-m}$ (`generalizedHarmonic`),
  with boundary values, step recurrence, and classical specialization $H_n^{(1)} = H_n$.
- The harmonic-weighted falling-factorial Stirling sum
  ${}_H w_n^{(x)} = \sum_{k=1}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^{\underline{k}} H_k$ (`Hw`) over
  any commutative $\mathbb{Q}$-algebra $R$, with specializations at $0, 1, -1, m \in \mathbb{N}$
  and ring-homomorphism functoriality.
- Stirling–Pochhammer polynomial basis bridges and explicit closed forms for the first three columns
  $\genfrac{[}{]}{0pt}{}{k}{1}$, $\genfrac{[}{]}{0pt}{}{k}{2}$, and $\genfrac{[}{]}{0pt}{}{k}{3}$
  of unsigned Stirling numbers of the first kind.
- Worpitzky's identity for `_root_.bernoulli`, the shifted Stirling–Bernoulli identity used in the
  proof of the main theorem, the generalized Worpitzky identity for `bernoulli'`, and explicit
  counterexamples for the discrepancies noted below.

## Main declarations

- `Papers.arxiv_2602_03440.generalizedHarmonic`, `generalizedHarmonic_def`,
  `generalizedHarmonic_zero`, `generalizedHarmonic_succ`, `generalizedHarmonic_one_eq_harmonic`,
  `generalizedHarmonic_eq_sum_Icc`
- `Papers.arxiv_2602_03440.Hw`, `Hw_def`, `Hw_eq_eval_descPochhammer`, `Hw_eq_sum_range`,
  `Hw_eq_sum_prod`, `Hw_natCast`, `Hw_zero`, `Hw_zero_right`, `Hw_one_right`, `Hw_neg_one`,
  `Hw_map`, `Hw_algebraMap`
- `Papers.arxiv_2602_03440.ascPochhammer_eval_eq_sum_stirlingFirst`,
  `X_pow_eq_sum_signed_stirlingSecond_ascPochhammer`,
  `pow_eq_sum_signed_stirlingSecond_ascPochhammer`,
  `stirlingFirst_one_right_of_pos`, `stirlingFirst_succ_two_right`, `stirlingFirst_two_right`,
  `stirlingFirst_succ_three_right`, `stirlingFirst_three_right`
- `Papers.arxiv_2602_03440.worpitzky_identity_range`, `worpitzky_identity`,
  `shifted_worpitzky_succ`, `shifted_worpitzky`, `shifted_worpitzky_succ_self`,
  `shifted_worpitzky_eq`, `generalized_worpitzky_bernoulliPrime`,
  `not_generalized_worpitzky_bernoulli_at_two_one`, `not_generalized_worpitzky_diag`,
  `not_shifted_worpitzky_diag`

## Source correspondence

- `KM-arxiv.tex`, Eq. `\eqref{5}` (L96–98):
  `worpitzky_identity`, `worpitzky_identity_range`.
- Eq. `\eqref{4}` (L102–104): `generalized_worpitzky_bernoulliPrime` (for $1 \le j < n$ with
  `bernoulli'`), `not_generalized_worpitzky_bernoulli_at_two_one`, `not_generalized_worpitzky_diag`.
- Eq. `\eqref{1tss}` and L117–124: `ascPochhammer_eval_eq_sum_stirlingFirst`,
  `X_pow_eq_sum_signed_stirlingSecond_ascPochhammer`,
  `pow_eq_sum_signed_stirlingSecond_ascPochhammer` (building on `coeff_ascPochhammer`).
- Eq. `\eqref{20}` (L154–166) and L204–215: `stirlingFirst_one_right_of_pos`,
  `stirlingFirst_two_right`, `stirlingFirst_three_right`, `generalizedHarmonic`.
- Eq. `\eqref{17}` (L246–252): `Hw` and its evaluation/functoriality lemmas.
- L987 (Section 3): `shifted_worpitzky`, `shifted_worpitzky_succ`, `shifted_worpitzky_eq`,
  `shifted_worpitzky_succ_self`, `not_shifted_worpitzky_diag`.

## Formalization Notes

- In `KM-arxiv.tex` (`arXiv:2602.03440`), Eq. `\eqref{4}` (L102–104) is stated for $1 \le j \le n$
  using $B_{n-j}$ with the paper's convention $B_1 = -1/2$ (L86, `_root_.bernoulli`). That identity
  requires the opposite-sign convention $B_1^+ = 1/2$ (`bernoulli'`), as shown at $n = 2, j = 1$ by
  `not_generalized_worpitzky_bernoulli_at_two_one` ($1/2 \neq -1/2$).
- Furthermore, at the boundary $j = n$ ($1 \le n$), both Eq. `\eqref{4}` (L102–104) and its shifted
  form (L987) have $n - j = 0$ in the denominator on the right-hand side, whereas the left-hand
  side evaluates to $1/n \neq 0$ (`not_generalized_worpitzky_diag`, `not_shifted_worpitzky_diag`,
  `shifted_worpitzky_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2602_03440

open Finset Polynomial

/-! ### 1. Generalized harmonic numbers -/

section GeneralizedHarmonic

/-- The generalized harmonic number $H_n^{(m)} = \sum_{i=1}^n \frac{1}{i^m} \in \mathbb{Q}$ of
order $m \in \mathbb{N}$ and index $n \in \mathbb{N}$. -/
def generalizedHarmonic (m n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ m)⁻¹

/-- Definitional unfolding of `generalizedHarmonic`. -/
theorem generalizedHarmonic_def (m n : ℕ) :
    generalizedHarmonic m n = ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ m)⁻¹ :=
  rfl

/-- Boundary value $H_0^{(m)} = 0$. -/
@[simp, grind =]
theorem generalizedHarmonic_zero (m : ℕ) : generalizedHarmonic m 0 = 0 := by
  simp [generalizedHarmonic_def]

/-- Step recursion $H_{n+1}^{(m)} = H_n^{(m)} + \frac{1}{(n + 1)^m}$. -/
@[grind =]
theorem generalizedHarmonic_succ (m n : ℕ) :
    generalizedHarmonic m (n + 1) =
      generalizedHarmonic m n + (((n + 1 : ℕ) : ℚ) ^ m)⁻¹ :=
  Finset.sum_range_succ _ n

/-- At order $m = 1$, $H_n^{(1)}$ coincides with the classical harmonic number $H_n$. -/
@[simp, grind =]
theorem generalizedHarmonic_one_eq_harmonic (n : ℕ) :
    generalizedHarmonic 1 n = harmonic n := by
  simp [generalizedHarmonic_def, harmonic]

/-- Reindexed `Finset.Icc` form $H_n^{(m)} = \sum_{k=1}^n k^{-m}$. -/
theorem generalizedHarmonic_eq_sum_Icc (m n : ℕ) :
    generalizedHarmonic m n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ m)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [generalizedHarmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- At order $m = 0$, $H_n^{(0)} = n$. -/
@[simp, grind =]
theorem generalizedHarmonic_zero_left (n : ℕ) : generalizedHarmonic 0 n = (n : ℚ) := by
  simp [generalizedHarmonic_def]

/-- At index $n = 1$, $H_1^{(m)} = 1$ for every order $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem generalizedHarmonic_one_right (m : ℕ) : generalizedHarmonic m 1 = 1 := by
  simp [generalizedHarmonic_def]

end GeneralizedHarmonic

/-! ### 2. Harmonic-weighted falling-factorial Stirling sums -/

section HwPolynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The harmonic-weighted falling-factorial Stirling polynomial
${}_H w_n^{(x)} = \sum_{k=1}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^{\underline{k}} H_k$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def Hw (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Icc 1 n,
    (Nat.stirlingSecond n k : R) * Polynomial.aeval x (descPochhammer ℚ k) *
      algebraMap ℚ R (harmonic k)

/-- Definitional unfolding of `Hw`. -/
theorem Hw_def (n : ℕ) (x : R) :
    Hw n x =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : R) * Polynomial.aeval x (descPochhammer ℚ k) *
          algebraMap ℚ R (harmonic k) :=
  rfl

private lemma aeval_descPochhammer_eq_eval (k : ℕ) (x : R) :
    Polynomial.aeval x (descPochhammer ℚ k) = (descPochhammer R k).eval x := by
  rw [← Polynomial.eval_map_algebraMap, descPochhammer_map]

/-- Evaluation form of `Hw` using `(descPochhammer R k).eval x` directly over $R$. -/
theorem Hw_eq_eval_descPochhammer (n : ℕ) (x : R) :
    Hw n x =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : R) * (descPochhammer R k).eval x *
          algebraMap ℚ R (harmonic k) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [aeval_descPochhammer_eq_eval]

/-- `Finset.range` summation form of `Hw`, including the vanishing $k = 0$ term. -/
theorem Hw_eq_sum_range (n : ℕ) (x : R) :
    Hw n x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : R) * Polynomial.aeval x (descPochhammer ℚ k) *
          algebraMap ℚ R (harmonic k) := by
  rw [Finset.sum_range_succ']
  simp only [harmonic_zero, map_zero, mul_zero, add_zero]
  refine (Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  · intro a _ b _ hab
    omega
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Product expansion of `Hw` writing $x^{\underline{k}} = \prod_{j=0}^{k-1} (x - j)$. -/
theorem Hw_eq_sum_prod (n : ℕ) (x : R) :
    Hw n x =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : R) * (∏ j ∈ Finset.range k, (x - (j : R))) *
          algebraMap ℚ R (harmonic k) := by
  rw [Hw_eq_eval_descPochhammer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [descPochhammer_eval_eq_prod_range]

/-- Specialization of `Hw` at a natural number $m \in \mathbb{N}$ via $\binom{m}{k} k!$. -/
theorem Hw_natCast (n m : ℕ) :
    Hw n (m : R) =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : R) * (m.choose k : R) * (k.factorial : R) *
          algebraMap ℚ R (harmonic k) := by
  rw [Hw_eq_eval_descPochhammer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  ring

/-- Boundary value ${}_H w_0^{(x)} = 0$. -/
@[simp, grind =]
theorem Hw_zero (x : R) : Hw 0 x = 0 := by
  simp [Hw_def]

/-- Evaluation at zero: ${}_H w_n^{(0)} = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem Hw_zero_right (n : ℕ) : Hw n (0 : R) = 0 := by
  rw [Hw_eq_eval_descPochhammer]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  rw [descPochhammer_ne_zero_eval_zero R hk0, mul_zero, zero_mul]

/-- Evaluation at one: ${}_H w_n^{(1)} = 1$ for every $n \ge 1$. -/
theorem Hw_one_right {n : ℕ} (hn : 1 ≤ n) : Hw n (1 : R) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Hw_eq_eval_descPochhammer, Finset.sum_eq_single 1]
  · simp [Nat.stirlingSecond_one_right]
  · intro k hk hne
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1k : 1 < k := lt_of_le_of_ne hk1 hne.symm
    have heval : (descPochhammer R k).eval (1 : R) = 0 := by
      simpa using descPochhammer_eval_natCast_of_lt (R := R) h1k
    rw [heval, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩) hmem

/-- Evaluation at $-1$:
${}_H w_n^{(-1)} = \sum_{k=1}^n (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k} k!\, H_k$. -/
theorem Hw_neg_one (n : ℕ) :
    Hw n (-1 : R) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ k * (Nat.stirlingSecond n k : R) * (k.factorial : R) *
          algebraMap ℚ R (harmonic k) := by
  have heval : ∀ k : ℕ, (descPochhammer R k).eval (-1 : R) = (-1 : R) ^ k * (k.factorial : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ]
      push_cast
      ring
  rw [Hw_eq_eval_descPochhammer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [heval k]
  ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with `Hw`. -/
@[simp]
theorem Hw_map {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) (x : R) :
    f (Hw n x) = Hw n (f x) := by
  simp only [Hw_def, map_sum, map_mul, map_natCast, RingHom.map_rat_algebraMap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]

/-- Compatibility of `Hw` with `algebraMap ℚ R`. -/
theorem Hw_algebraMap (n : ℕ) (q : ℚ) :
    algebraMap ℚ R (Hw n q) = Hw n (algebraMap ℚ R q) :=
  Hw_map (algebraMap ℚ R) n q

end HwPolynomial

/-! ### 3. Stirling polynomial bridges and first-kind column identities -/

section StirlingIdentities

/-- Pointwise polynomial evaluation of the rising Pochhammer expansion
$x^{\overline{n}} = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n}{k} x^k$. -/
theorem ascPochhammer_eval_eq_sum_stirlingFirst {S : Type*} [Semiring S] (n : ℕ) (x : S) :
    (ascPochhammer S n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : S) * x ^ k := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst S n, Polynomial.eval_finsetSum]
  simp

private lemma descPochhammer_int_comp_neg_X (k : ℕ) :
    (descPochhammer ℤ k).comp (-X) = (-1 : ℤ) ^ k • ascPochhammer ℤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, ih, ascPochhammer_succ_right, pow_succ, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

private lemma X_pow_int_eq_sum_signed_stirlingSecond_ascPochhammer (n : ℕ) :
    (X : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.stirlingSecond n k : ℤ)) • ascPochhammer ℤ k := by
  have h := congrArg (fun p : ℤ[X] ↦ (-1 : ℤ) ^ n • p.comp (-X))
    (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ n)
  have hcomp_neg : (-1 : ℤ) ^ n • ((X : ℤ[X]) ^ n).comp (-X) = (X : ℤ[X]) ^ n := by
    rw [X_pow_comp, zsmul_eq_mul, neg_pow (X : ℤ[X]) n, ← mul_assoc]
    simp [← mul_pow]
  have hzcomp : ∀ (c : ℤ) (p : ℤ[X]), (c • p).comp (-X) = c • p.comp (-X) := by
    intro c p
    simp [zsmul_eq_mul, Polynomial.mul_comp, Polynomial.intCast_comp]
  simp only [hcomp_neg, Polynomial.sum_comp, Finset.smul_sum, hzcomp,
    descPochhammer_int_comp_neg_X] at h
  refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [smul_smul, smul_smul, h1]
  congr 1
  rw [mul_assoc ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k),
    mul_comm (Nat.stirlingSecond n k : ℤ) ((-1 : ℤ) ^ k), ← mul_assoc,
    mul_assoc ((-1 : ℤ) ^ (n - k)) ((-1 : ℤ) ^ k), ← mul_pow]
  simp

/-- Rising Pochhammer expansion of monomials
$X^n = \sum_{k=0}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k} X^{\overline{k}}$ over any ring. -/
theorem X_pow_eq_sum_signed_stirlingSecond_ascPochhammer (R : Type*) [Ring R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.stirlingSecond n k : ℤ)) • ascPochhammer R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (X_pow_int_eq_sum_signed_stirlingSecond_ascPochhammer n)
  simpa [Polynomial.coe_mapRingHom, map_sum, map_zsmul] using h

/-- Pointwise evaluation of the rising Pochhammer expansion
$x^n = \sum_{k=0}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n}{k} x^{\overline{k}}$. -/
theorem pow_eq_sum_signed_stirlingSecond_ascPochhammer {R : Type*} [Ring R] (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * (Nat.stirlingSecond n k : R) * (ascPochhammer R k).eval x := by
  have h := congrArg (Polynomial.eval x) (X_pow_eq_sum_signed_stirlingSecond_ascPochhammer R n)
  simp only [eval_X_pow, eval_finsetSum, eval_smul, ← Int.cast_smul_eq_zsmul R,
    smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
  exact h

/-- First-column evaluation $\genfrac{[}{]}{0pt}{}{k}{1} = (k - 1)!$ for $k \ge 1$. -/
theorem stirlingFirst_one_right_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Nat.stirlingFirst k 1 = (k - 1).factorial := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using Nat.stirlingFirst_one_right n

/-- Successor-indexed second-column formula
$\genfrac{[}{]}{0pt}{}{n + 1}{2} = n!\, H_n$. -/
theorem stirlingFirst_succ_two_right (n : ℕ) :
    (Nat.stirlingFirst (n + 1) 2 : ℚ) = (n.factorial : ℚ) * harmonic n := by
  induction n with
  | zero =>
    rw [zero_add, Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < 2), Nat.cast_zero,
      harmonic_zero, mul_zero]
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ (n + 1) 1, Nat.cast_add, Nat.cast_mul, ih,
      Nat.stirlingFirst_one_right n, Nat.factorial_succ n, harmonic_succ]
    push_cast
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp

/-- Second-column evaluation $\genfrac{[}{]}{0pt}{}{k}{2} = (k - 1)!\, H_{k - 1}$ for $k \ge 1$. -/
theorem stirlingFirst_two_right {k : ℕ} (hk : 1 ≤ k) :
    (Nat.stirlingFirst k 2 : ℚ) = ((k - 1).factorial : ℚ) * harmonic (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using stirlingFirst_succ_two_right n

/-- Successor-indexed third-column formula
$\genfrac{[}{]}{0pt}{}{n + 1}{3} = \frac{1}{2} n!\, (H_n^2 - H_n^{(2)})$. -/
theorem stirlingFirst_succ_three_right (n : ℕ) :
    (Nat.stirlingFirst (n + 1) 3 : ℚ) =
      (1 / 2 : ℚ) * (n.factorial : ℚ) * (harmonic n ^ 2 - generalizedHarmonic 2 n) := by
  induction n with
  | zero =>
    rw [zero_add, Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < 3), Nat.cast_zero,
      harmonic_zero, generalizedHarmonic_zero]
    norm_num
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ (n + 1) 2, Nat.cast_add, Nat.cast_mul, ih,
      stirlingFirst_succ_two_right n, Nat.factorial_succ n, harmonic_succ,
      generalizedHarmonic_succ]
    push_cast
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- Third-column evaluation
$\genfrac{[}{]}{0pt}{}{k}{3} = \frac{1}{2} (k - 1)!\, (H_{k-1}^2 - H_{k-1}^{(2)})$ for $k \ge 1$. -/
theorem stirlingFirst_three_right {k : ℕ} (hk : 1 ≤ k) :
    (Nat.stirlingFirst k 3 : ℚ) =
      (1 / 2 : ℚ) * ((k - 1).factorial : ℚ) *
        (harmonic (k - 1) ^ 2 - generalizedHarmonic 2 (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using stirlingFirst_succ_three_right n

end StirlingIdentities

/-! ### 4. Worpitzky, shifted Stirling–Bernoulli, and generalized Worpitzky identities -/

section WorpitzkyIdentities

private lemma coeff_subst_exp_sub_one (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (F.subst (PowerSeries.exp ℚ - 1)) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k F *
          ((k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) := by
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul]
    ring
  · intro k hk
    rw [Function.mem_support, smul_eq_mul,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply,
      smul_eq_mul] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnk
    have hlt : n < k := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt] at hk

private noncomputable def worpitzkyGen : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k / ((k : ℚ) + 1)

private lemma X_mul_worpitzkyGen :
    PowerSeries.X * worpitzkyGen = PowerSeries.log ℚ := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, worpitzkyGen, PowerSeries.coeff_mk, PowerSeries.coeff_log,
      ite_eq_right (Nat.succ_ne_zero k), Algebra.algebraMap_self, RingHom.id_apply]
    have hpow : (-1 : ℚ) ^ (k + 1 + 1) = (-1 : ℚ) ^ k := by
      rw [add_assoc, pow_add]
      norm_num
    rw [hpow]
    push_cast
    rfl

private noncomputable def shiftedStirlingGen (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (Nat.signedStirlingFirst (k + 1) j : ℚ) / ((k + 1).factorial : ℚ)

private lemma X_mul_shiftedStirlingGen {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.X * shiftedStirlingGen j = PowerSeries.stirlingFirstPow ℚ j := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_stirlingFirstPow,
      Nat.signedStirlingFirst_eq_zero_of_lt (by omega : 0 < j)]
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, shiftedStirlingGen, PowerSeries.coeff_mk,
      PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self, RingHom.id_apply]

/-- Worpitzky's identity indexed from $k = 0$:
$\sum_{k=0}^n (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k} \frac{k!}{k + 1} = B_n$ for all
$n \in \mathbb{N}$. -/
theorem worpitzky_identity_range (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) / (k + 1 : ℚ) =
      _root_.bernoulli n := by
  have hsub := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1)) X_mul_worpitzkyGen
  rw [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one,
    PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one,
    PowerSeries.subst_log_exp_sub_one] at hsub
  have hmul := congrArg (_root_.bernoulliPowerSeries ℚ * ·) hsub
  rw [← mul_assoc, _root_.bernoulliPowerSeries_mul_exp_sub_one] at hmul
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hmul
  rw [PowerSeries.coeff_succ_X_mul, mul_comm (_root_.bernoulliPowerSeries ℚ),
    PowerSeries.coeff_succ_X_mul, coeff_subst_exp_sub_one] at hcoeff
  have hber : PowerSeries.coeff n (_root_.bernoulliPowerSeries ℚ) =
      _root_.bernoulli n / (n.factorial : ℚ) := by
    simp [_root_.bernoulliPowerSeries]
  rw [hber] at hcoeff
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hclear := congrArg (· * (n.factorial : ℚ)) hcoeff
  rw [Finset.sum_mul, div_mul_cancel₀ _ hn0] at hclear
  rw [← hclear]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [worpitzkyGen, PowerSeries.coeff_mk]
  field_simp [hn0]

/-- Worpitzky's identity:
$\sum_{k=1}^n (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k} \frac{k!}{k + 1} = B_n$ for all $n \ge 1$. -/
theorem worpitzky_identity {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * (k.factorial : ℚ) / (k + 1 : ℚ) =
      _root_.bernoulli n := by
  have h := worpitzky_identity_range n
  rw [Finset.sum_range_succ'] at h
  have h0 : (-1 : ℚ) ^ 0 * (Nat.stirlingSecond n 0 : ℚ) * ((0 : ℕ).factorial : ℚ) /
      ((0 : ℕ) + 1 : ℚ) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
  rw [h0, add_zero] at h
  refine (Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm.trans h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  · intro a _ b _ hab
    omega
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Shifted Stirling–Bernoulli identity in successor form: for $1 \le j \le m$,
$\sum_{k=j-1}^m \frac{(-1)^{k + 1 - j}}{k + 1} \genfrac{\{}{\}}{0pt}{}{m}{k}
\genfrac{[}{]}{0pt}{}{k + 1}{j} = \binom{m}{j} \frac{B_{m + 1 - j}}{m + 1 - j}$. -/
theorem shifted_worpitzky_succ {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∑ k ∈ Finset.Icc (j - 1) m,
      (-1 : ℚ) ^ (k + 1 - j) / (k + 1 : ℚ) * (Nat.stirlingSecond m k : ℚ) *
        (Nat.stirlingFirst (k + 1) j : ℚ) =
      (m.choose j : ℚ) * _root_.bernoulli (m + 1 - j) / ((m : ℚ) + 1 - (j : ℚ)) := by
  have hsub := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1)) (X_mul_shiftedStirlingGen hj)
  rw [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one,
    PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one,
    PowerSeries.subst_stirlingFirstPow_exp_sub_one j, Algebra.algebraMap_self,
    RingHom.id_apply] at hsub
  have hmul := congrArg (_root_.bernoulliPowerSeries ℚ * ·) hsub
  rw [← mul_assoc, _root_.bernoulliPowerSeries_mul_exp_sub_one] at hmul
  have hxj : (PowerSeries.X : PowerSeries ℚ) ^ j =
      PowerSeries.X * (PowerSeries.X : PowerSeries ℚ) ^ (j - 1) := by
    conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
  rw [hxj, mul_smul_comm, ← mul_assoc, mul_comm (_root_.bernoulliPowerSeries ℚ) PowerSeries.X,
    mul_assoc PowerSeries.X] at hmul
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hmul
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul,
    smul_eq_mul, PowerSeries.coeff_mul_X_pow', ite_eq_left (by omega : j - 1 ≤ m),
    coeff_subst_exp_sub_one] at hcoeff
  have hber : PowerSeries.coeff (m - (j - 1)) (_root_.bernoulliPowerSeries ℚ) =
      _root_.bernoulli (m + 1 - j) / ((m + 1 - j).factorial : ℚ) := by
    rw [show m - (j - 1) = m + 1 - j by omega]
    simp [_root_.bernoulliPowerSeries]
  rw [hber] at hcoeff
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmj0 : ((m - j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
  have hden0 : ((m : ℚ) + 1 - (j : ℚ)) ≠ 0 := by
    have hle : (j : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hjm
    linarith
  have hclear := congrArg (· * (m.factorial : ℚ)) hcoeff
  rw [Finset.sum_mul] at hclear
  have hrhs : (1 / (j.factorial : ℚ) * (_root_.bernoulli (m + 1 - j) /
      ((m + 1 - j).factorial : ℚ))) * (m.factorial : ℚ) =
      (m.choose j : ℚ) * _root_.bernoulli (m + 1 - j) / ((m : ℚ) + 1 - (j : ℚ)) := by
    have hch : ((m.choose j : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ)) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hfac : ((m + 1 - j).factorial : ℚ) =
        ((m : ℚ) + 1 - (j : ℚ)) * ((m - j).factorial : ℚ) := by
      rw [show m + 1 - j = (m - j) + 1 by omega, Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub hjm]
      ring
    rw [hfac, ← hch]
    field_simp [hj0, hmj0, hden0]
  rw [hrhs] at hclear
  rw [← hclear]
  have hsub_range : Finset.Icc (j - 1) m ⊆ Finset.range (m + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hzero :
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k (shiftedStirlingGen j) *
          ((k.factorial : ℚ) * (Nat.stirlingSecond m k : ℚ) / (m.factorial : ℚ)) *
          (m.factorial : ℚ) =
        ∑ k ∈ Finset.Icc (j - 1) m,
          PowerSeries.coeff k (shiftedStirlingGen j) *
            ((k.factorial : ℚ) * (Nat.stirlingSecond m k : ℚ) / (m.factorial : ℚ)) *
            (m.factorial : ℚ) := by
    symm
    refine Finset.sum_subset hsub_range fun k hk hkn ↦ ?_
    have hlt : k + 1 < j := by
      have hk1 : k < m + 1 := Finset.mem_range.mp hk
      simp only [Finset.mem_Icc, not_and, not_le] at hkn
      omega
    simp [shiftedStirlingGen, Nat.signedStirlingFirst_eq_zero_of_lt hlt]
  rw [hzero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkp : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [shiftedStirlingGen, PowerSeries.coeff_mk, Nat.signedStirlingFirst_def,
    Nat.factorial_succ k]
  push_cast
  field_simp [hm0, hk1, hkp]

/-- Shifted Stirling–Bernoulli identity: for $1 \le j < n$,
$\sum_{k=j-1}^{n-1} \frac{(-1)^{k + 1 - j}}{k + 1} \genfrac{\{}{\}}{0pt}{}{n - 1}{k}
\genfrac{[}{]}{0pt}{}{k + 1}{j} = \binom{n - 1}{j} \frac{B_{n - j}}{n - j}$. -/
theorem shifted_worpitzky {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    ∑ k ∈ Finset.Icc (j - 1) (n - 1),
      (-1 : ℚ) ^ (k + 1 - j) / (k + 1 : ℚ) * (Nat.stirlingSecond (n - 1) k : ℚ) *
        (Nat.stirlingFirst (k + 1) j : ℚ) =
      ((n - 1).choose j : ℚ) * _root_.bernoulli (n - j) / ((n : ℚ) - (j : ℚ)) := by
  have h := shifted_worpitzky_succ (m := n - 1) hj (by omega)
  have h1 : n - 1 + 1 - j = n - j := by omega
  have h2 : ((n - 1 : ℕ) : ℚ) + 1 - (j : ℚ) = (n : ℚ) - (j : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  rwa [h1, h2] at h

/-- Diagonal specialization ($j = m + 1$) of the shifted Stirling–Bernoulli sum:
$\sum_{k=m}^m \frac{(-1)^{k + 1 - (m + 1)}}{k + 1} \genfrac{\{}{\}}{0pt}{}{m}{k}
\genfrac{[}{]}{0pt}{}{k + 1}{m + 1} = \frac{1}{m + 1}$. -/
theorem shifted_worpitzky_succ_self (m : ℕ) :
    ∑ k ∈ Finset.Icc m m,
      (-1 : ℚ) ^ (k + 1 - (m + 1)) / (k + 1 : ℚ) * (Nat.stirlingSecond m k : ℚ) *
        (Nat.stirlingFirst (k + 1) (m + 1) : ℚ) =
      1 / (m + 1 : ℚ) := by
  simp [Nat.stirlingSecond_self, Nat.stirlingFirst_self]

/-- Diagonal specialization ($j = n \ge 1$) of the shifted Stirling–Bernoulli sum:
$\sum_{k=n-1}^{n-1} \frac{(-1)^{k + 1 - n}}{k + 1} \genfrac{\{}{\}}{0pt}{}{n - 1}{k}
\genfrac{[}{]}{0pt}{}{k + 1}{n} = \frac{1}{n}$. -/
theorem shifted_worpitzky_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc (n - 1) (n - 1),
      (-1 : ℚ) ^ (k + 1 - n) / (k + 1 : ℚ) * (Nat.stirlingSecond (n - 1) k : ℚ) *
        (Nat.stirlingFirst (k + 1) n : ℚ) =
      1 / (n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using shifted_worpitzky_succ_self m

/-- Generalized Worpitzky identity using `bernoulli'` ($B_1^+ = 1/2$): for $1 \le j < n$,
$\sum_{k=j}^n \frac{(-1)^{k - j}}{k} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j} =
\binom{n - 1}{j} \frac{B_{n - j}^+}{n - j}$. -/
theorem generalized_worpitzky_bernoulliPrime {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    ∑ k ∈ Finset.Icc j n,
      (-1 : ℚ) ^ (k - j) / (k : ℚ) * (Nat.stirlingSecond n k : ℚ) *
        (Nat.stirlingFirst k j : ℚ) =
      ((n - 1).choose j : ℚ) * bernoulli' (n - j) / ((n : ℚ) - (j : ℚ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hnm : n - 1 = m := by omega
  subst hm
  have hjm : j ≤ m := by omega
  have hbij :
      ∑ k ∈ Finset.Icc j (m + 1),
        (-1 : ℚ) ^ (k - j) / (k : ℚ) * (Nat.stirlingSecond (m + 1) k : ℚ) *
          (Nat.stirlingFirst k j : ℚ) =
        ∑ r ∈ Finset.Icc (j - 1) m,
          (-1 : ℚ) ^ (r + 1 - j) / (r + 1 : ℚ) * (Nat.stirlingSecond (m + 1) (r + 1) : ℚ) *
            (Nat.stirlingFirst (r + 1) j : ℚ) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkj, hkm⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r _
      push_cast
      rfl
  rw [hbij]
  have hsplit :
      ∑ r ∈ Finset.Icc (j - 1) m,
        (-1 : ℚ) ^ (r + 1 - j) / (r + 1 : ℚ) * (Nat.stirlingSecond (m + 1) (r + 1) : ℚ) *
          (Nat.stirlingFirst (r + 1) j : ℚ) =
        (∑ r ∈ Finset.Icc (j - 1) m,
          (Nat.stirlingSecond m (r + 1) : ℚ) * (Nat.signedStirlingFirst (r + 1) j : ℚ)) +
        ∑ r ∈ Finset.Icc (j - 1) m,
          (-1 : ℚ) ^ (r + 1 - j) / (r + 1 : ℚ) * (Nat.stirlingSecond m r : ℚ) *
            (Nat.stirlingFirst (r + 1) j : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : j ≤ r + 1 := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    have hr0 : ((r : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.stirlingSecond_succ_succ m r, Nat.signedStirlingFirst_def]
    push_cast
    field_simp [hr0]
  have horth :
      ∑ r ∈ Finset.Icc (j - 1) m,
        (Nat.stirlingSecond m (r + 1) : ℚ) * (Nat.signedStirlingFirst (r + 1) j : ℚ) =
        if m = j then 1 else 0 := by
    have hshift :
        ∑ r ∈ Finset.Icc (j - 1) m,
          (Nat.stirlingSecond m (r + 1) : ℚ) * (Nat.signedStirlingFirst (r + 1) j : ℚ) =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k j : ℚ) := by
      have hre :
          ∑ r ∈ Finset.Icc (j - 1) m,
            (Nat.stirlingSecond m (r + 1) : ℚ) * (Nat.signedStirlingFirst (r + 1) j : ℚ) =
            ∑ k ∈ Finset.Icc j (m + 1),
              (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k j : ℚ) := by
        refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro r hr
          obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab
          omega
        · intro k hk
          obtain ⟨hkj, hkm⟩ := Finset.mem_Icc.mp hk
          exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hre]
      have htop :
          (Nat.stirlingSecond m (m + 1) : ℚ) * (Nat.signedStirlingFirst (m + 1) j : ℚ) = 0 := by
        simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
      have hrange :
          ∑ k ∈ Finset.range (m + 2),
            (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k j : ℚ) =
            ∑ k ∈ Finset.range (m + 1),
              (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k j : ℚ) := by
        rw [Finset.sum_range_succ, htop, add_zero]
      rw [← hrange]
      refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hk).2; omega)) fun k hk hkn ↦ ?_
      have hlt : k < j := by
        have hk2 : k < m + 2 := Finset.mem_range.mp hk
        simp only [Finset.mem_Icc, not_and, not_le] at hkn
        omega
      simp [Nat.signedStirlingFirst_eq_zero_of_lt hlt]
    rw [hshift]
    have hZ := Nat.sum_stirlingSecond_mul_signedStirlingFirst m j
    have hQ :
        (∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k j : ℚ)) =
          ((if m = j then (1 : ℤ) else 0 : ℤ) : ℚ) := by
      exact_mod_cast hZ
    rw [hQ]
    split_ifs <;> simp
  rw [hsplit, horth, shifted_worpitzky_succ hj hjm, hnm]
  have hcast : ((m + 1 : ℕ) : ℚ) - (j : ℚ) = (m : ℚ) + 1 - (j : ℚ) := by
    push_cast
    rfl
  rw [hcast]
  by_cases hmj : m = j
  · subst hmj
    have hsub : m + 1 - m = 1 := by omega
    have hden : (m : ℚ) + 1 - (m : ℚ) = 1 := by ring
    rw [ite_eq_left rfl, hsub, hden, Nat.choose_self, Nat.cast_one, one_mul, div_one, div_one,
      _root_.bernoulli_one, bernoulli'_one]
    norm_num
  · have hne1 : m + 1 - j ≠ 1 := by omega
    rw [ite_eq_right hmj, zero_add, bernoulli_eq_bernoulli'_of_ne_one hne1]

/-- Counterexample showing that the generalized Worpitzky formula fails at $(n, j) = (2, 1)$ when
evaluated with `_root_.bernoulli` ($B_1 = -1/2$): the left-hand side is $1/2$ while the
right-hand side is $-1/2$. -/
theorem not_generalized_worpitzky_bernoulli_at_two_one :
    ∑ k ∈ Finset.Icc (1 : ℕ) 2,
      (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (Nat.stirlingSecond 2 k : ℚ) *
        (Nat.stirlingFirst k 1 : ℚ) ≠
      ((2 - 1).choose 1 : ℚ) * _root_.bernoulli (2 - 1) / ((2 : ℚ) - (1 : ℚ)) := by
  have hlhs :
      ∑ k ∈ Finset.Icc (1 : ℕ) 2,
        (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (Nat.stirlingSecond 2 k : ℚ) *
          (Nat.stirlingFirst k 1 : ℚ) = 1 / 2 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [Nat.stirlingSecond, Nat.stirlingFirst]
  rw [hlhs, _root_.bernoulli_one]
  norm_num

/-- Diagonal counterexample ($j = n \ge 1$) for the generalized Worpitzky formula: the left-hand
side evaluates to $1 / n \neq 0$, whereas the right-hand side vanishes (and divides by
$n - n = 0$). -/
theorem not_generalized_worpitzky_diag {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc n n,
      (-1 : ℚ) ^ (k - n) / (k : ℚ) * (Nat.stirlingSecond n k : ℚ) *
        (Nat.stirlingFirst k n : ℚ) ≠
      ((n - 1).choose n : ℚ) * bernoulli' (n - n) / ((n : ℚ) - (n : ℚ)) := by
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
    Nat.stirlingSecond_self, Nat.stirlingFirst_self, Nat.cast_one, mul_one, sub_self, div_zero]
  exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- Diagonal counterexample ($j = n \ge 1$) for the shifted Worpitzky formula: the left-hand side
evaluates to $1 / n \neq 0$, whereas the right-hand side has denominator $n - n = 0$. -/
theorem not_shifted_worpitzky_diag {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc (n - 1) (n - 1),
      (-1 : ℚ) ^ (k + 1 - n) / (k + 1 : ℚ) * (Nat.stirlingSecond (n - 1) k : ℚ) *
        (Nat.stirlingFirst (k + 1) n : ℚ) ≠
      ((n - 1).choose n : ℚ) * _root_.bernoulli (n - n) / ((n : ℚ) - (n : ℚ)) := by
  rw [shifted_worpitzky_eq hn, sub_self, div_zero]
  exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

end WorpitzkyIdentities

end Papers.arxiv_2602_03440
