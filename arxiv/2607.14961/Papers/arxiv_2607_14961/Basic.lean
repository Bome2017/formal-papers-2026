module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Stumpenhusen, "On the Log-Concavity
   of the D'Arcais Polynomials for Normalised Functions", arXiv:2607.14961,
   https://arxiv.org/abs/2607.14961v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# D'Arcais Polynomials and Normalised Arithmetic Functions

This module defines normalised arithmetic functions on canonical `ArithmeticFunction` carriers,
the standard arithmetic functions ($e$, $E$, $I_\ell$, $\sigma_\ell$) and Möbius-rescaled
convolution $f_g(n) = \frac{1}{n}\sum_{d \mid n} \mu(d) g(n/d)$, the renormalised D'Arcais
polynomials $A_n^g(X)$ over any commutative ring, and the D'Arcais polynomials
$P_n^g(X) = \frac{1}{n!} A_n^g(X)$ over any commutative $\mathbb{Q}$-algebra. It establishes
the exponential generating function identity, finite Euler-product logarithm expansion,
coefficient recurrences, degree formula $\deg P_n^g = \deg A_n^g = n$, and diagonal boundary
values $a_n^g(n) = 1$.

## Main declarations

- `IsNormalised`, `isNormalised_def`, `isNormalised_iff`, `isUnit_iff_exists_normalised_smul`:
  normalised arithmetic functions ($g(1) = 1$) and Dirichlet-invertibility characterization.
- `moebiusRescaledConv`, `moebiusRescaledConv_def`, `moebiusRescaledConv_apply`,
  `sum_mul_moebiusRescaledConv`, `moebiusRescaledConv_sigma_one`: Möbius-rescaled convolution
  $f_g$ and Möbius inversion $f_\sigma(n) = 1$ for $n \ge 1$.
- `dArcaisRenormPoly`, `dArcaisRenormPoly_zero`, `dArcaisRenormPoly_succ`,
  `dArcaisRenormCoeff`, `dArcaisRenormCoeff_def`: renormalised D'Arcais polynomials $A_n^g(X)$
  and coefficients $a_n^g(k)$.
- `dArcaisPoly`, `dArcaisPoly_def`, `dArcaisCoeff`, `dArcaisCoeff_def`,
  `dArcaisRenormPoly_eq_factorial_smul`, `dArcaisRenormCoeff_eq_factorial_mul`: D'Arcais
  polynomials $P_n^g(X)$ and relation $A_n^g(X) = n! P_n^g(X)$.
- `dArcaisExpGenSeries`, `dArcaisSeries`, `dArcaisSeries_eq_subst_exp`,
  `sum_moebiusRescaledConv_log_trunc_eq`: formal exponential generating function and truncated
  Euler-product logarithm identity.
- `dArcaisPoly_succ`, `dArcaisCoeff_succ`, `dArcaisRenormCoeff_succ`,
  `dArcaisRenormCoeff_self`, `dArcaisRenormCoeff_eq_zero_of_lt`,
  `natDegree_dArcaisRenormPoly`, `natDegree_dArcaisPoly`: recurrences, diagonal values, and
  degrees for normalised $g$.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.14961`):

- `\label{eq:DefD'ArcaisPolynomials}` (Section 1.1): `moebiusRescaledConv_sigma_one`,
  `dArcaisPoly`.
- `\label{eq:ExponentialFormula}` (Section 1.1): `dArcaisSeries_eq_subst_exp`,
  `sum_moebiusRescaledConv_log_trunc_eq`.
- Section 2: `dArcaisRenormPoly`,
  `dArcaisRenormPoly_eq_factorial_smul`.
- Section 3.1: `IsNormalised`, `isUnit_iff_exists_normalised_smul`.
- `\label{subsec:RelationDArcais}`,
  `\label{eq:CoeffcientRecurrenceA}` (Section 3.2): `dArcaisPoly_succ`, `dArcaisCoeff_succ`,
  `dArcaisRenormCoeff_succ`, `natDegree_dArcaisRenormPoly`, `natDegree_dArcaisPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_14961

open ArithmeticFunction Finset Nat Polynomial
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma ArithmeticFunction.zeta

/-! ### Normalised arithmetic functions and Möbius-rescaled convolution -/

section Normalised

variable {R : Type*}

/-- An arithmetic function $g : \mathbb{N} \to R$ is *normalised* if $g(1) = 1$. -/
def IsNormalised [Zero R] [One R] (g : ArithmeticFunction R) : Prop :=
  g 1 = 1

/-- Definitional equation for `IsNormalised`. -/
lemma isNormalised_def [Zero R] [One R] (g : ArithmeticFunction R) :
    IsNormalised g = (g 1 = 1) := rfl

/-- Simplification characterization of `IsNormalised`. -/
@[simp, grind =]
lemma isNormalised_iff [Zero R] [One R] {g : ArithmeticFunction R} :
    IsNormalised g ↔ g 1 = 1 := Iff.rfl

/-- The Dirichlet convolution identity $e = 1$ is normalised. -/
lemma isNormalised_one [Semiring R] :
    IsNormalised (1 : ArithmeticFunction R) :=
  ArithmeticFunction.one_one

/-- The constant-one arithmetic function $E = \zeta$ is normalised. -/
lemma isNormalised_zeta [Semiring R] :
    IsNormalised (ζ : ArithmeticFunction R) := by
  simp [IsNormalised]

/-- The $\ell$-th power arithmetic function $I_\ell = \mathrm{pow}\ \ell$ is normalised. -/
lemma isNormalised_pow (ℓ : ℕ) :
    IsNormalised (ArithmeticFunction.pow ℓ) := by
  simp [IsNormalised]

/-- The $\ell$-th sum-of-divisors function $\sigma_\ell$ is normalised. -/
lemma isNormalised_sigma (ℓ : ℕ) :
    IsNormalised (σ ℓ) := by
  simp [IsNormalised]

/-- Over a field, an arithmetic function is invertible under Dirichlet convolution if and only if
it is a nonzero scalar multiple of a normalised arithmetic function. -/
theorem isUnit_iff_exists_normalised_smul {K : Type*} [Field K] (f : ArithmeticFunction K) :
    IsUnit f ↔ ∃ (c : K) (g : ArithmeticFunction K), c ≠ 0 ∧ IsNormalised g ∧ f = c • g := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, isUnit_iff_ne_zero]
  constructor
  · intro hf1
    refine ⟨f 1, (f 1)⁻¹ • f, hf1, ?_, ?_⟩
    · simp [IsNormalised, inv_mul_cancel₀ hf1]
    · ext n
      simp [smul_smul, mul_inv_cancel₀ hf1]
  · rintro ⟨c, g, hc, hg, rfl⟩
    rw [isNormalised_iff] at hg
    simp [hc, hg]

end Normalised

section MoebiusConv

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The Möbius-rescaled convolution $f_g(n) = \frac{1}{n} \sum_{d \mid n} \mu(d) g(n / d)$
appearing in the Euler-product expansion $\prod_{n \ge 1} (1 - q^n)^{-f_g(n) X}$. -/
noncomputable def moebiusRescaledConv (g : ArithmeticFunction R) : ArithmeticFunction R where
  toFun n := algebraMap ℚ R ((n : ℚ)⁻¹) * (((μ : ArithmeticFunction R) * g) n)
  map_zero' := by simp

/-- Definitional unfolding of `moebiusRescaledConv`. -/
lemma moebiusRescaledConv_def (g : ArithmeticFunction R) (n : ℕ) :
    moebiusRescaledConv g n =
      algebraMap ℚ R ((n : ℚ)⁻¹) * (((μ : ArithmeticFunction R) * g) n) := rfl

/-- Evaluation of `moebiusRescaledConv` as a divisor sum. -/
theorem moebiusRescaledConv_apply (g : ArithmeticFunction R) (n : ℕ) :
    moebiusRescaledConv g n =
      algebraMap ℚ R ((n : ℚ)⁻¹) * ∑ d ∈ n.divisorsAntidiagonal, (μ d.1 : R) * g d.2 := by
  rw [moebiusRescaledConv_def, ArithmeticFunction.mul_apply]
  rfl

/-- Möbius inversion identity $g(n) = \sum_{d \mid n} d \, f_g(d)$ for $n \ge 1$. -/
theorem sum_mul_moebiusRescaledConv (g : ArithmeticFunction R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : R) * moebiusRescaledConv g d = g n := by
  have hconv : (ζ : ArithmeticFunction R) * ((μ : ArithmeticFunction R) * g) = g := by
    rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  have hsum : ∑ d ∈ n.divisors, (d : R) * moebiusRescaledConv g d =
      ((ζ : ArithmeticFunction R) * ((μ : ArithmeticFunction R) * g)) n := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal'
        (fun d e ↦ (ζ : ArithmeticFunction R) d * ((μ : ArithmeticFunction R) * g) e)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hnd0 : n / d ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega))
    rw [moebiusRescaledConv_def]
    have hcancel : (d : R) * algebraMap ℚ R ((d : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0), map_one]
    calc
      (d : R) * (algebraMap ℚ R ((d : ℚ)⁻¹) * ((μ : ArithmeticFunction R) * g) d)
        = ((d : R) * algebraMap ℚ R ((d : ℚ)⁻¹)) * ((μ : ArithmeticFunction R) * g) d := by ring
      _ = 1 * ((μ : ArithmeticFunction R) * g) d := by rw [hcancel]
      _ = (ζ : ArithmeticFunction R) (n / d) * ((μ : ArithmeticFunction R) * g) d := by simp [hnd0]
  rw [hsum, hconv]

/-- For the sum-of-divisors function $\sigma = \sigma_1$, $f_\sigma(n) = 1$ for every $n \ge 1$. -/
theorem moebiusRescaledConv_sigma_one {n : ℕ} (hn : 1 ≤ n) :
    moebiusRescaledConv ((σ 1 : ArithmeticFunction ℕ) : ArithmeticFunction R) n = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hsig : ((σ 1 : ArithmeticFunction ℕ) : ArithmeticFunction R) =
      (ζ : ArithmeticFunction R) * (ArithmeticFunction.id : ArithmeticFunction R) := by
    ext m
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply,
      ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal'
        (fun d e ↦ (ζ : ArithmeticFunction R) d * (ArithmeticFunction.id : ArithmeticFunction R) e)]
    push_cast
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdvd, hm0⟩ := Nat.mem_divisors.mp hd
    have hmd0 : m / d ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)
        (Nat.pos_of_mem_divisors hd))
    simp [hmd0]
  rw [moebiusRescaledConv_def, hsig, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), map_one]

end MoebiusConv

/-! ### Renormalised and standard D'Arcais polynomials -/

section DArcaisDefinitions

variable {R : Type*} [CommRing R]

/-- Fuel-bounded recursion helper for `dArcaisRenormPoly`. -/
noncomputable def dArcaisRenormPolyFuel (g : ArithmeticFunction R) : ℕ → ℕ → Polynomial R
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 =>
      Polynomial.X * ∑ m ∈ Finset.Icc 1 (n + 1),
        (((n.descFactorial (m - 1) : ℕ) : R) * g m) • dArcaisRenormPolyFuel g fuel (n + 1 - m)

private lemma dArcaisRenormPolyFuel_congr (g : ArithmeticFunction R) :
    ∀ {fuel₁ fuel₂ n : ℕ}, n ≤ fuel₁ → n ≤ fuel₂ →
      dArcaisRenormPolyFuel g fuel₁ n = dArcaisRenormPolyFuel g fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ n h1 h2
    have hn : n = 0 := by omega
    subst hn
    cases fuel₂ <;> rfl
  | succ fuel₁ ih =>
    intro fuel₂ n h1 h2
    cases n with
    | zero =>
      cases fuel₂ <;> rfl
    | succ n =>
      cases fuel₂ with
      | zero => omega
      | succ fuel₂ =>
        simp only [dArcaisRenormPolyFuel]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [ih (fuel₂ := fuel₂) (n := n + 1 - m) (by omega) (by omega)]

/-- The renormalised D'Arcais polynomials $A_n^g(X) = n! P_n^g(X) \in R[X]$, defined recursively
by $A_0^g(X) = 1$ and
$A_{n+1}^g(X) = X \sum_{m=1}^{n+1} \frac{n!}{(n+1-m)!} g(m) A_{n+1-m}^g(X)$. -/
noncomputable def dArcaisRenormPoly (g : ArithmeticFunction R) (n : ℕ) : Polynomial R :=
  dArcaisRenormPolyFuel g n n

/-- Base case $A_0^g(X) = 1$. -/
@[simp]
theorem dArcaisRenormPoly_zero (g : ArithmeticFunction R) :
    dArcaisRenormPoly g 0 = 1 := rfl

/-- Recursive formula for $A_{n+1}^g(X)$. -/
theorem dArcaisRenormPoly_succ (g : ArithmeticFunction R) (n : ℕ) :
    dArcaisRenormPoly g (n + 1) =
      Polynomial.X * ∑ m ∈ Finset.Icc 1 (n + 1),
        (((n.descFactorial (m - 1) : ℕ) : R) * g m) • dArcaisRenormPoly g (n + 1 - m) := by
  simp only [dArcaisRenormPoly, dArcaisRenormPolyFuel]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [dArcaisRenormPolyFuel_congr g (by omega) le_rfl]

/-- The $k$-th coefficient $a_n^g(k)$ of the renormalised D'Arcais polynomial $A_n^g(X)$. -/
noncomputable def dArcaisRenormCoeff (g : ArithmeticFunction R) (n k : ℕ) : R :=
  (dArcaisRenormPoly g n).coeff k

/-- Definitional equation for `dArcaisRenormCoeff`. -/
lemma dArcaisRenormCoeff_def (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisRenormCoeff g n k = (dArcaisRenormPoly g n).coeff k := rfl

/-- Base evaluation $a_0^g(0) = 1$. -/
@[simp]
theorem dArcaisRenormCoeff_zero_zero (g : ArithmeticFunction R) :
    dArcaisRenormCoeff g 0 0 = 1 := by
  simp [dArcaisRenormCoeff]

/-- Base vanishing $a_0^g(k + 1) = 0$. -/
@[simp]
theorem dArcaisRenormCoeff_zero_succ (g : ArithmeticFunction R) (k : ℕ) :
    dArcaisRenormCoeff g 0 (k + 1) = 0 := by
  simp [dArcaisRenormCoeff, Polynomial.coeff_one]

/-- Constant-term vanishing $a_{n+1}^g(0) = 0$. -/
@[simp]
theorem dArcaisRenormCoeff_succ_zero (g : ArithmeticFunction R) (n : ℕ) :
    dArcaisRenormCoeff g (n + 1) 0 = 0 := by
  simp [dArcaisRenormCoeff, dArcaisRenormPoly_succ]

/-- Coefficient recurrence `\eqref{eq:CoeffcientRecurrenceA}`:
$a_{n+1}^g(k+1) = \sum_{m=1}^{n+1} \frac{n!}{(n+1-m)!} g(m) a_{n+1-m}^g(k)$. -/
theorem dArcaisRenormCoeff_succ (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisRenormCoeff g (n + 1) (k + 1) =
      ∑ m ∈ Finset.Icc 1 (n + 1),
        ((n.descFactorial (m - 1) : ℕ) : R) * g m * dArcaisRenormCoeff g (n + 1 - m) k := by
  rw [dArcaisRenormCoeff_def, dArcaisRenormPoly_succ, Polynomial.coeff_X_mul,
    ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    dArcaisRenormCoeff_def]

/-- Upper vanishing $a_n^g(k) = 0$ whenever $n < k$. -/
theorem dArcaisRenormCoeff_eq_zero_of_lt (g : ArithmeticFunction R) {n k : ℕ} (h : n < k) :
    dArcaisRenormCoeff g n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => omega
      | succ k => exact dArcaisRenormCoeff_zero_succ g k
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        rw [dArcaisRenormCoeff_succ]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hlt : n + 1 - m < k := by omega
        rw [ih (n + 1 - m) (by omega) hlt, mul_zero]

/-- Sharp-limit coefficient recurrence `\eqref{eq:CoeffcientRecurrenceA}`:
$a_{n+1}^g(k+1) = \sum_{m=1}^{n + 1 - k} \frac{n!}{(n+1-m)!} g(m) a_{n+1-m}^g(k)$. -/
theorem dArcaisRenormCoeff_succ_Icc (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisRenormCoeff g (n + 1) (k + 1) =
      ∑ m ∈ Finset.Icc 1 (n + 1 - k),
        ((n.descFactorial (m - 1) : ℕ) : R) * g m * dArcaisRenormCoeff g (n + 1 - m) k := by
  rw [dArcaisRenormCoeff_succ]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot ↦ ?_
  rw [Finset.mem_Icc] at hm hnot
  have hlt : n + 1 - m < k := by omega
  rw [dArcaisRenormCoeff_eq_zero_of_lt g hlt, mul_zero]

/-- Diagonal evaluation $a_n^g(n) = g(1)^n$. -/
theorem dArcaisRenormCoeff_self_eq_pow (g : ArithmeticFunction R) (n : ℕ) :
    dArcaisRenormCoeff g n n = g 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dArcaisRenormCoeff_succ_Icc]
    have hsub : n + 1 - n = 1 := by omega
    rw [hsub, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.descFactorial_zero,
      Nat.cast_one, one_mul, Nat.add_sub_cancel n 1, ih]
    ring

/-- For normalised $g$ ($g(1) = 1$), $a_n^g(n) = 1$ for every $n \in \mathbb{N}$. -/
theorem dArcaisRenormCoeff_self {g : ArithmeticFunction R} (hg : IsNormalised g) (n : ℕ) :
    dArcaisRenormCoeff g n n = 1 := by
  rw [isNormalised_iff] at hg
  rw [dArcaisRenormCoeff_self_eq_pow, hg, one_pow]

/-- Degree bound $\deg A_n^g \le n$. -/
theorem natDegree_dArcaisRenormPoly_le (g : ArithmeticFunction R) (n : ℕ) :
    (dArcaisRenormPoly g n).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  exact dArcaisRenormCoeff_eq_zero_of_lt g hk

/-- For normalised $g$ over a nontrivial ring, $\deg A_n^g = n$. -/
theorem natDegree_dArcaisRenormPoly [Nontrivial R] {g : ArithmeticFunction R}
    (hg : IsNormalised g) (n : ℕ) :
    (dArcaisRenormPoly g n).natDegree = n := by
  refine le_antisymm (natDegree_dArcaisRenormPoly_le g n) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  change dArcaisRenormCoeff g n n ≠ 0
  rw [dArcaisRenormCoeff_self hg]
  exact one_ne_zero

end DArcaisDefinitions

section RationalDArcais

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The D'Arcais polynomials $P_n^g(X) = \frac{1}{n!} A_n^g(X) \in R[X]$. -/
noncomputable def dArcaisPoly (g : ArithmeticFunction R) (n : ℕ) : Polynomial R :=
  algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • dArcaisRenormPoly g n

/-- Definitional unfolding of `dArcaisPoly`. -/
lemma dArcaisPoly_def (g : ArithmeticFunction R) (n : ℕ) :
    dArcaisPoly g n = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • dArcaisRenormPoly g n := rfl

/-- Renormalisation identity $A_n^g(X) = n! P_n^g(X)$. -/
theorem dArcaisRenormPoly_eq_factorial_smul (g : ArithmeticFunction R) (n : ℕ) :
    dArcaisRenormPoly g n = (n.factorial : R) • dArcaisPoly g n := by
  rw [dArcaisPoly_def, smul_smul]
  have hfac : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [hfac, one_smul]

/-- Base case $P_0^g(X) = 1$. -/
@[simp]
theorem dArcaisPoly_zero (g : ArithmeticFunction R) :
    dArcaisPoly g 0 = 1 := by
  simp [dArcaisPoly_def]

/-- Polynomial recurrence $P_{n+1}^g(X) = \frac{X}{n+1} \sum_{m=1}^{n+1} g(m) P_{n+1-m}^g(X)$
from Section 3.2. -/
theorem dArcaisPoly_succ (g : ArithmeticFunction R) (n : ℕ) :
    dArcaisPoly g (n + 1) =
      (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) • Polynomial.X) *
        ∑ m ∈ Finset.Icc 1 (n + 1), g m • dArcaisPoly g (n + 1 - m) := by
  rw [dArcaisPoly_def, dArcaisRenormPoly_succ, Polynomial.smul_eq_C_mul, ← mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [dArcaisPoly_def]
  have hdesc_nat : ∀ k ≤ n, n.descFactorial k * (n - k)! = n ! := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      calc
        (n - k) * n.descFactorial k * (n - (k + 1))!
          = n.descFactorial k * ((n - (k + 1) + 1) * (n - (k + 1))!) := by
              rw [hsub]; ring
        _ = n.descFactorial k * (n - k)! := by
              rw [← Nat.factorial_succ, ← hsub]
        _ = n ! := ih (by omega)
  have hdesc : ((n.descFactorial (m - 1) : ℕ) : ℚ) * ((n + 1 - m).factorial : ℚ) =
      (n.factorial : ℚ) := by
    have hle : m - 1 ≤ n := by omega
    have hsub : n - (m - 1) = n + 1 - m := by omega
    have hnat := hdesc_nat (m - 1) hle
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hrat : ((n + 1).factorial : ℚ)⁻¹ * ((n.descFactorial (m - 1) : ℕ) : ℚ) =
      (((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 - m).factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hne : ((n + 1 - m).factorial : ℚ) ≠ 0 :=
      (Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero _)
    have hfn : (n.factorial : ℚ) ≠ 0 :=
      (Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero n)
    have hdesc' : ((n.descFactorial (m - 1) : ℕ) : ℚ) =
        (n.factorial : ℚ) * ((n + 1 - m).factorial : ℚ)⁻¹ := by
      rw [← hdesc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hdesc']
    calc
      (((n + 1 : ℕ) : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) *
          ((n.factorial : ℚ) * ((n + 1 - m).factorial : ℚ)⁻¹)
        = (((n + 1 : ℕ) : ℚ)⁻¹) * ((n.factorial : ℚ) * (n.factorial : ℚ)⁻¹) *
            ((n + 1 - m).factorial : ℚ)⁻¹ := by ring
      _ = (((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 - m).factorial : ℚ)⁻¹ := by
            rw [mul_inv_cancel₀ hfn, mul_one]
  have hmap : algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
      ((n.descFactorial (m - 1) : ℕ) : R) =
      algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) *
        algebraMap ℚ R ((n + 1 - m).factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, hrat]
  simp only [Polynomial.smul_eq_C_mul]
  calc
    C (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹) * X *
        (C (((n.descFactorial (m - 1) : ℕ) : R) * g m) * dArcaisRenormPoly g (n + 1 - m))
      = (C (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
            ((n.descFactorial (m - 1) : ℕ) : R)) * X) *
          (C (g m) * dArcaisRenormPoly g (n + 1 - m)) := by
        rw [map_mul, map_mul]; ring
    _ = (C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) * X) *
          (C (g m) * (C (algebraMap ℚ R ((n + 1 - m).factorial : ℚ)⁻¹) *
            dArcaisRenormPoly g (n + 1 - m))) := by
        rw [hmap, map_mul]; ring

/-- The $k$-th coefficient $p_n^g(k)$ of the D'Arcais polynomial $P_n^g(X)$. -/
noncomputable def dArcaisCoeff (g : ArithmeticFunction R) (n k : ℕ) : R :=
  (dArcaisPoly g n).coeff k

/-- Definitional equation for `dArcaisCoeff`. -/
lemma dArcaisCoeff_def (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisCoeff g n k = (dArcaisPoly g n).coeff k := rfl

/-- Coefficient relation $a_n^g(k) = n! p_n^g(k)$. -/
theorem dArcaisRenormCoeff_eq_factorial_mul (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisRenormCoeff g n k = (n.factorial : R) * dArcaisCoeff g n k := by
  rw [dArcaisRenormCoeff_def, dArcaisCoeff_def, dArcaisRenormPoly_eq_factorial_smul,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- Coefficient relation $p_n^g(k) = \frac{1}{n!} a_n^g(k)$. -/
theorem dArcaisCoeff_eq_inv_factorial_mul (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisCoeff g n k = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * dArcaisRenormCoeff g n k := by
  rw [dArcaisCoeff_def, dArcaisRenormCoeff_def, dArcaisPoly_def,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- Upper vanishing $p_n^g(k) = 0$ whenever $n < k$. -/
theorem dArcaisCoeff_eq_zero_of_lt (g : ArithmeticFunction R) {n k : ℕ} (h : n < k) :
    dArcaisCoeff g n k = 0 := by
  rw [dArcaisCoeff_eq_inv_factorial_mul, dArcaisRenormCoeff_eq_zero_of_lt g h, mul_zero]

/-- Coefficient recurrence `\eqref{eq:CoefficientRecurrenceP}`:
$p_{n+1}^g(k+1) = \frac{1}{n+1} \sum_{m=1}^{n + 1 - k} g(m) p_{n+1-m}^g(k)$. -/
theorem dArcaisCoeff_succ (g : ArithmeticFunction R) (n k : ℕ) :
    dArcaisCoeff g (n + 1) (k + 1) =
      algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) *
        ∑ m ∈ Finset.Icc 1 (n + 1 - k), g m * dArcaisCoeff g (n + 1 - m) k := by
  rw [dArcaisCoeff_def, dArcaisPoly_succ, Polynomial.smul_eq_C_mul, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ← Polynomial.lcoeff_apply, map_sum]
  congr 1
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot ↦ ?_
  rw [Finset.mem_Icc] at hm hnot
  have hlt : n + 1 - m < k := by omega
  have h0 : dArcaisCoeff g (n + 1 - m) k = 0 := dArcaisCoeff_eq_zero_of_lt g hlt
  rw [h0, mul_zero]

/-- For normalised $g$ over a nontrivial ring, $\deg P_n^g = n$. -/
theorem natDegree_dArcaisPoly [Nontrivial R] {g : ArithmeticFunction R}
    (hg : IsNormalised g) (n : ℕ) :
    (dArcaisPoly g n).natDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [dArcaisPoly_def]
    exact le_trans (Polynomial.natDegree_smul_le _ _) (natDegree_dArcaisRenormPoly_le g n)
  · calc
      n = (dArcaisRenormPoly g n).natDegree := (natDegree_dArcaisRenormPoly hg n).symm
      _ = ((n.factorial : R) • dArcaisPoly g n).natDegree := by
            rw [dArcaisRenormPoly_eq_factorial_smul]
      _ ≤ (dArcaisPoly g n).natDegree := Polynomial.natDegree_smul_le _ _

/-! ### Formal exponential generating function and Euler-product logarithm identity -/

/-- The formal logarithmic generating series $X \sum_{n=1}^\infty g(n) \frac{q^n}{n}$ in
`PowerSeries (Polynomial R)`. -/
noncomputable def dArcaisExpGenSeries (g : ArithmeticFunction R) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else (algebraMap ℚ R ((n : ℚ)⁻¹) * g n) • Polynomial.X

/-- Constant coefficient of `dArcaisExpGenSeries g` is zero. -/
@[simp]
theorem constantCoeff_dArcaisExpGenSeries (g : ArithmeticFunction R) :
    PowerSeries.constantCoeff (dArcaisExpGenSeries g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dArcaisExpGenSeries, PowerSeries.coeff_mk]
  simp

/-- The $n$-th coefficient ($n \ge 1$) of `dArcaisExpGenSeries g`. -/
theorem coeff_dArcaisExpGenSeries_succ (g : ArithmeticFunction R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (dArcaisExpGenSeries g) =
      (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) * g (n + 1)) • Polynomial.X := by
  rw [dArcaisExpGenSeries, PowerSeries.coeff_mk]
  simp

/-- The formal generating series $\sum_{n=0}^\infty P_n^g(X) q^n$ in
`PowerSeries (Polynomial R)`. -/
noncomputable def dArcaisSeries (g : ArithmeticFunction R) : PowerSeries (Polynomial R) :=
  PowerSeries.mk (dArcaisPoly g)

/-- The $n$-th coefficient of `dArcaisSeries g` is $P_n^g(X)$. -/
@[simp]
theorem coeff_dArcaisSeries (g : ArithmeticFunction R) (n : ℕ) :
    PowerSeries.coeff n (dArcaisSeries g) = dArcaisPoly g n := by
  rw [dArcaisSeries, PowerSeries.coeff_mk]

/-- Exponential generating function identity `\eqref{eq:ExponentialFormula}`:
$\sum_{n=0}^\infty P_n^g(X) q^n = \exp\!\left(X \sum_{n=1}^\infty g(n) \frac{q^n}{n}\right)$. -/
theorem dArcaisSeries_eq_subst_exp (g : ArithmeticFunction R) :
    dArcaisSeries g =
      PowerSeries.subst (dArcaisExpGenSeries g) (PowerSeries.exp (Polynomial R)) := by
  have hsub : PowerSeries.HasSubst (dArcaisExpGenSeries g) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_dArcaisExpGenSeries g)
  set E := PowerSeries.subst (dArcaisExpGenSeries g) (PowerSeries.exp (Polynomial R))
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0
      (PowerSeries.subst (dArcaisExpGenSeries g) (PowerSeries.exp (Polynomial R))) = 1
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp (Polynomial R))
      (constantCoeff_dArcaisExpGenSeries g) 0, Finset.sum_range_one]
    simp
  have hderiv : PowerSeries.derivative E =
      PowerSeries.derivative (dArcaisExpGenSeries g) * E := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, mul_comm]
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_dArcaisSeries, dArcaisPoly_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hE0]
    | succ n =>
      have hlhs : ((n + 1 : ℕ) : Polynomial R) *
          PowerSeries.coeff (n + 1) (dArcaisSeries g) =
          PowerSeries.coeff n (PowerSeries.derivative (dArcaisExpGenSeries g) * E) := by
        rw [coeff_dArcaisSeries, dArcaisPoly_succ, PowerSeries.coeff_mul]
        have hnat : ((n + 1 : ℕ) : Polynomial R) =
            Polynomial.C (algebraMap ℚ R ((n + 1 : ℕ) : ℚ)) := by
          rw [map_natCast, Polynomial.C_eq_natCast]
        have hcancel : Polynomial.C (algebraMap ℚ R ((n + 1 : ℕ) : ℚ)) *
            (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) • Polynomial.X) = Polynomial.X := by
          rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, ← map_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one, map_one, one_mul]
        calc
          ((n + 1 : ℕ) : Polynomial R) *
              ((algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) • Polynomial.X) *
                ∑ m ∈ Finset.Icc 1 (n + 1), g m • dArcaisPoly g (n + 1 - m))
            = Polynomial.X * ∑ m ∈ Finset.Icc 1 (n + 1), g m • dArcaisPoly g (n + 1 - m) := by
              rw [hnat, ← mul_assoc, hcancel]
          _ = ∑ ab ∈ Finset.antidiagonal n,
                PowerSeries.coeff ab.1 (PowerSeries.derivative (dArcaisExpGenSeries g)) *
                  PowerSeries.coeff ab.2 E := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
              have hshift : ∑ m ∈ Finset.Icc 1 (n + 1),
                  Polynomial.X * (g m • dArcaisPoly g (n + 1 - m)) =
                  ∑ j ∈ Finset.range (n + 1),
                    Polynomial.X * (g (j + 1) • dArcaisPoly g (n + 1 - (j + 1))) := by
                symm
                refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_range] at hj
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                · intro j₁ _ j₂ _ h
                  omega
                · intro m hm
                  rw [Finset.mem_Icc] at hm
                  exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
                · intro _ _
                  rfl
              rw [hshift]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              dsimp only
              rw [PowerSeries.coeff_derivative, coeff_dArcaisExpGenSeries_succ,
                ← ih (n - j) (by omega), coeff_dArcaisSeries]
              have hsub_eq : n + 1 - (j + 1) = n - j := by omega
              rw [hsub_eq]
              have hnatj : ((j + 1 : ℕ) : Polynomial R) =
                  Polynomial.C (algebraMap ℚ R ((j + 1 : ℕ) : ℚ)) := by
                rw [map_natCast, Polynomial.C_eq_natCast]
              have hj_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
              have hcancelj : Polynomial.C (algebraMap ℚ R ((j + 1 : ℕ) : ℚ)) *
                  ((algebraMap ℚ R (((j + 1 : ℕ) : ℚ)⁻¹) * g (j + 1)) • Polynomial.X) =
                  Polynomial.X * Polynomial.C (g (j + 1)) := by
                rw [Polynomial.smul_eq_C_mul, map_mul, ← mul_assoc, ← mul_assoc, ← map_mul,
                  ← map_mul (algebraMap ℚ R), mul_inv_cancel₀ hj_ne, map_one, map_one, one_mul,
                  mul_comm]
              have hcastj : ((j : Polynomial R) + 1) = ((j + 1 : ℕ) : Polynomial R) := by
                push_cast; ring
              rw [hcastj, hnatj, Polynomial.smul_eq_C_mul]
              calc
                X * (C (g (j + 1)) * dArcaisPoly g (n - j))
                  = (X * C (g (j + 1))) * dArcaisPoly g (n - j) := by ring
                _ = (C (algebraMap ℚ R ((j + 1 : ℕ) : ℚ)) *
                      ((algebraMap ℚ R (((j + 1 : ℕ) : ℚ)⁻¹) * g (j + 1)) • X)) *
                      dArcaisPoly g (n - j) := by
                    rw [← hcancelj]
                _ = (algebraMap ℚ R (((j + 1 : ℕ) : ℚ)⁻¹) * g (j + 1)) • X *
                      C (algebraMap ℚ R ((j + 1 : ℕ) : ℚ)) * dArcaisPoly g (n - j) := by ring
      have hrhs : ((n + 1 : ℕ) : Polynomial R) * PowerSeries.coeff (n + 1) E =
          PowerSeries.coeff n (PowerSeries.derivative (dArcaisExpGenSeries g) * E) := by
        rw [← hderiv, PowerSeries.coeff_derivative]
        push_cast
        ring
      have hrat_inv : Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) *
          ((n + 1 : ℕ) : Polynomial R) = 1 := by
        have hnat : ((n + 1 : ℕ) : Polynomial R) =
            Polynomial.C (algebraMap ℚ R ((n + 1 : ℕ) : ℚ)) := by
          rw [map_natCast, Polynomial.C_eq_natCast]
        rw [hnat, ← map_mul, ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one, map_one]
      calc
        PowerSeries.coeff (n + 1) (dArcaisSeries g)
          = 1 * PowerSeries.coeff (n + 1) (dArcaisSeries g) := (one_mul _).symm
        _ = Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) *
              (((n + 1 : ℕ) : Polynomial R) * PowerSeries.coeff (n + 1) (dArcaisSeries g)) := by
            rw [← hrat_inv, mul_assoc]
        _ = Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) *
              (((n + 1 : ℕ) : Polynomial R) * PowerSeries.coeff (n + 1) E) := by
            rw [hlhs, hrhs]
        _ = (Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) *
              ((n + 1 : ℕ) : Polynomial R)) * PowerSeries.coeff (n + 1) E := by
            rw [mul_assoc]
        _ = PowerSeries.coeff (n + 1) E := by
            rw [hrat_inv, one_mul]

/-- Truncated Euler-product logarithm identity: for every $N \ge 1$, summing the formal logarithms
$\sum_{d=1}^N f_g(d) X \sum_{m=1}^{\lfloor N / d \rfloor} \frac{q^{d m}}{m}$ equals the
$N$-th truncation $X \sum_{n=1}^N g(n) \frac{q^n}{n}$ of `dArcaisExpGenSeries g`. -/
theorem sum_moebiusRescaledConv_log_trunc_eq (g : ArithmeticFunction R) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
      PowerSeries.monomial (R := Polynomial R) (d * m)
        ((moebiusRescaledConv g d * algebraMap ℚ R ((m : ℚ)⁻¹)) • Polynomial.X) =
    ∑ n ∈ Finset.Icc 1 N,
      PowerSeries.monomial (R := Polynomial R) n
        ((algebraMap ℚ R ((n : ℚ)⁻¹) * g n) • Polynomial.X) := by
  calc
    ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        PowerSeries.monomial (R := Polynomial R) (d * m)
          ((moebiusRescaledConv g d * algebraMap ℚ R ((m : ℚ)⁻¹)) • Polynomial.X)
      = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if d ∣ n then
            PowerSeries.monomial (R := Polynomial R) n
              ((moebiusRescaledConv g d *
                algebraMap ℚ R (((n / d : ℕ) : ℚ)⁻¹)) • Polynomial.X)
          else 0 := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Finset.mem_Icc] at hd
          rw [← Finset.sum_filter (p := fun n : ℕ ↦ d ∣ n)]
          refine Finset.sum_bij (fun m _ ↦ d * m) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_Icc] at hm
            have hmd_le : m * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hm.2
            have hdm_le : d * m ≤ N := by linarith [Nat.mul_comm d m]
            have hdm_pos : 1 ≤ d * m := Nat.mul_pos hd.1 hm.1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hdm_pos, hdm_le⟩, dvd_mul_right d m⟩
          · intro m₁ _ m₂ _ h
            exact Nat.mul_left_cancel (by omega) h
          · intro n hn
            obtain ⟨hn_icc, hdvd⟩ := Finset.mem_filter.mp hn
            obtain ⟨m, rfl⟩ := hdvd
            rw [Finset.mem_Icc] at hn_icc
            have hm1 : 1 ≤ m := by
              by_contra h0
              simp only [not_le, Nat.lt_one_iff] at h0
              rw [h0, mul_zero] at hn_icc
              omega
            have hm_le : m ≤ N / d :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [Nat.mul_comm d m])
            exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, rfl⟩
          · intro m hm
            rw [Finset.mem_Icc] at hm
            rw [Nat.mul_div_cancel_left m (by omega)]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ n then
            PowerSeries.monomial (R := Polynomial R) n
              ((moebiusRescaledConv g d *
                algebraMap ℚ R (((n / d : ℕ) : ℚ)⁻¹)) • Polynomial.X)
          else 0 := Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc 1 N,
          PowerSeries.monomial (R := Polynomial R) n
            ((algebraMap ℚ R ((n : ℚ)⁻¹) * g n) • Polynomial.X) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hdiv_filter : ∑ d ∈ Finset.Icc 1 N,
              (if d ∣ n then
                PowerSeries.monomial (R := Polynomial R) n
                  ((moebiusRescaledConv g d *
                    algebraMap ℚ R (((n / d : ℕ) : ℚ)⁻¹)) • Polynomial.X)
              else 0) =
              ∑ d ∈ n.divisors,
                PowerSeries.monomial (R := Polynomial R) n
                  ((moebiusRescaledConv g d *
                    algebraMap ℚ R (((n / d : ℕ) : ℚ)⁻¹)) • Polynomial.X) := by
            rw [← Finset.sum_filter (p := fun d : ℕ ↦ d ∣ n)]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨_, _⟩, hdvd⟩
              exact ⟨hdvd, by omega⟩
            · rintro ⟨hdvd, _⟩
              have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hdvd; omega
              exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0,
                le_trans (Nat.le_of_dvd (by omega) hdvd) hn.2⟩, hdvd⟩
          rw [hdiv_filter, ← map_sum, ← Finset.sum_smul]
          congr 2
          have hterm : ∀ d ∈ n.divisors,
              moebiusRescaledConv g d * algebraMap ℚ R (((n / d : ℕ) : ℚ)⁻¹) =
                algebraMap ℚ R ((n : ℚ)⁻¹) * ((d : R) * moebiusRescaledConv g d) := by
            intro d hd
            obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
            have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hdvd; omega
            have hq : ((n / d : ℕ) : ℚ)⁻¹ = (n : ℚ)⁻¹ * (d : ℚ) := by
              have hmul : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
                exact_mod_cast Nat.div_mul_cancel hdvd
              have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hd0' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
              apply inv_eq_of_mul_eq_one_right
              calc
                ((n / d : ℕ) : ℚ) * ((n : ℚ)⁻¹ * (d : ℚ))
                  = (((n / d : ℕ) : ℚ) * (d : ℚ)) * (n : ℚ)⁻¹ := by ring
                _ = (n : ℚ) * (n : ℚ)⁻¹ := by rw [hmul]
                _ = 1 := mul_inv_cancel₀ hn0
            rw [hq, map_mul, map_natCast]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_mul_moebiusRescaledConv g hn.1]

end RationalDArcais

end Papers.arxiv_2607_14961
