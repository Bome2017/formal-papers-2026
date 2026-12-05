module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco, "Hypergeometric Bernoulli
   Polynomials Defined on Simplicial $d$-Polytopic Numbers", arXiv:2603.28940,
   https://arxiv.org/abs/2603.28940. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2603_28940.SimplicialNumbers

import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Simplicial Polytopic Differential Calculus

This module formalizes under standard Lean axioms the differential calculus associated with
simplicial $d$-polytopic numbers from Ronald Orozco, *"Hypergeometric Bernoulli Polynomials
Defined on Simplicial $d$-Polytopic Numbers"* (`arXiv:2603.28940`):

1. **First simplicial $d$-polytopic derivative** (`simplicialDeriv`): operator definition
   $\mathrm{D}_{\mathrm{S}_d} =
   \sum_{k=0}^{d-1} \binom{d-1}{k} \frac{1}{(k+1)!} X^k \mathrm{D}^{k+1}$
   via `iteratedDeriv`, local germ congruence, vanishing on constants, figurate specializations for
   $d = 1, 2, 3, 4, 5$ (ordinary, triangular, tetrahedral, pentachoron, and hexateron derivatives),
   and linearity on $C^d$ functions.
2. **Power rules and iterated simplicial derivatives** (`iterSimplicialDeriv`): monomial
   differentiation $\mathrm{D}_{\mathrm{S}_d}(x^n) = \langle n \rangle_d x^{n-1}$, affine-scaled
   monomial differentiation, and iterated monomial differentiation
   $\mathrm{D}_{\mathrm{S}_d}^k(x^n)$ in terms of $d$-simplitorials.
3. **Second simplicial $d$-polytopic derivative and operator equivalence** (`eulerOp`,
   `iterEulerOp`, `simplicialDerivPrime`): the Euler operator $X \mathrm{D}$, its Stirling
   second-kind expansion, the second operator
   $\mathrm{D}_{\mathrm{S}_d'} = \frac{1}{d!} \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k}
   X^{-1} (X \mathrm{D})^k$, monomial action, unconditional equivalence
   $\mathrm{D}_{\mathrm{S}_d'} f(x) = \mathrm{D}_{\mathrm{S}_d} f(x)$ for $d \ge 1$ and $f$ of
   class $C^d$ at $x \ne 0$ via the Lah--Stirling factorization, and the unconditional
   Kummer--Touchard identity
   ${}_1F_1(1 - d; 2; -x) =
   \frac{x^{-1}}{d!} \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} \mathrm{T}_k(x)$
   over $\mathbb{R}$ and $\mathbb{C}$.
4. **Generalized Leibniz rule and bivariate Hoggatt differentiation**: higher-order product rule for
   $\mathrm{D}_{\mathrm{S}_d}(f g)$, counterexample to the printed source typo, and the Appell-type
   simplicial differentiation rule
   $\mathrm{D}_{\mathrm{S}_d}(x \oplus_d a)^{(n)} = \langle n \rangle_d (x \oplus_d a)^{(n - 1)}$
   for bivariate and univariate $d$-Hoggatt polynomials.

## Main declarations

* `Papers.arxiv_2603_28940.simplicialDeriv`, `simplicialDeriv_one_left`, `simplicialDeriv_two`,
  `simplicialDeriv_three`, `simplicialDeriv_four`, `simplicialDeriv_five`,
  `simplicialDeriv_add_of_contDiffAt`, `simplicialDeriv_add`, `simplicialDeriv_const_mul`,
  `simplicialDeriv_sum`.
* `Papers.arxiv_2603_28940.simplicialDeriv_pow`, `simplicialDeriv_mul_pow`,
  `iterSimplicialDeriv`, `iterSimplicialDeriv_pow_of_le`, `iterSimplicialDeriv_pow_of_lt`,
  `iterSimplicialDeriv_pow`.
* `Papers.arxiv_2603_28940.eulerOp`, `iterEulerOp`, `iterEulerOp_eq_sum_stirlingSecond`,
  `simplicialDerivPrime`, `simplicialDerivPrime_pow`, `simplicialDerivPrime_eq_simplicialDeriv`.
* `Papers.arxiv_2603_28940.simplicialDeriv_exp`, `simplicialDerivPrime_exp`,
  `kummerM_one_sub_nat_two_neg`, `simplicialDeriv_cexp`, `simplicialDerivPrime_cexp`,
  `complex_kummerM_one_sub_nat_two_neg`.
* `Papers.arxiv_2603_28940.simplicialDeriv_mul`,
  `simplicialDeriv_mul_source_typo_counterexample`, `simplicialDeriv_bivariateHoggattPoly`,
  `simplicialDeriv_hoggattPoly`, `iterSimplicialDeriv_bivariateHoggattPoly`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.28940v1`):
* Section 3.1 (`main.tex:325-350`, Definition 1): `simplicialDeriv`, `simplicialDeriv_zero_left`,
  `simplicialDeriv_const`, `simplicialDeriv_one_left`, `simplicialDeriv_two`,
  `simplicialDeriv_three`, `simplicialDeriv_four`, `simplicialDeriv_five`.
* Section 3.1 (`main.tex:352-361`, Theorem 1): `simplicialDeriv_add_of_contDiffAt`,
  `simplicialDeriv_add`, `simplicialDeriv_const_mul`, `simplicialDeriv_const_smul`,
  `simplicialDeriv_sum`.
* Section 3.1 (`main.tex:362-389`, Theorems 2--3): `simplicialDeriv_pow`,
  `simplicialDeriv_mul_pow`, `iterSimplicialDeriv`, `iterSimplicialDeriv_pow_of_le`,
  `iterSimplicialDeriv_pow_of_lt`, `iterSimplicialDeriv_pow`.
* Section 3.1 (`main.tex:391-412`, Definition 2, Theorem 4, equivalence remark): `eulerOp`,
  `iterEulerOp`, `iterEulerOp_eq_sum_stirlingSecond`, `simplicialDerivPrime`,
  `simplicialDerivPrime_pow`, `simplicialDerivPrime_eq_simplicialDeriv` (proving unconditionally the
  operator equivalence posed at `main.tex:412` for $C^d$ functions at $x \ne 0$).
* Section 3.1 (`main.tex:414-435`, Example 1): `simplicialDeriv_exp`,
  `simplicialDerivPrime_exp`, `kummerM_one_sub_nat_two_neg`, `simplicialDeriv_cexp`,
  `simplicialDerivPrime_cexp`, `complex_kummerM_one_sub_nat_two_neg`.
* Section 3.1 (`main.tex:439-452`, Theorem 5): `simplicialDeriv_mul`,
  `simplicialDeriv_mul_of_contDiff`, `simplicialDeriv_mul_source_typo_counterexample`.
* Section 3.2 (`main.tex:500-516`, Theorem 7): `simplicialDeriv_bivariateHoggattPoly`,
  `simplicialDeriv_hoggattPoly`, `iterSimplicialDeriv_bivariateHoggattPoly`.

## Formalization Notes

* In `main.tex:442` and `main.tex:450` (Theorem 5), the second boundary term of the generalized
  Leibniz formula for $\mathrm{D}_{\mathrm{S}_d}(fg)$ is printed as $f \mathrm{D}_{\mathrm{S}_d} f$
  rather than $f \mathrm{D}_{\mathrm{S}_d} g$ (compare `main.tex:449`, which correctly expands
  $f g^{(k+1)}$). At $d = 2$, $f(y) = y$, $g(y) = 1$, and $x = 1$ (with $f, g \in C^2(\mathbb{R})$),
  the left-hand side equals $1$ whereas the literal printed right-hand side equals $2$
  (`simplicialDeriv_mul_source_typo_counterexample`); the repaired identity is proved in
  `simplicialDeriv_mul`.
-/

public section

namespace Papers.arxiv_2603_28940

open Finset Filter Polynomial
open scoped ContDiff Topology

/-! ### 1. First simplicial $d$-polytopic derivative and linearity -/

section SimplicialDerivBasic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The first simplicial $d$-polytopic derivative operator
$\mathrm{D}_{\mathrm{S}_d} f(x) =
\sum_{k=0}^{d-1} \binom{d - 1}{k} \frac{1}{(k + 1)!} x^k f^{(k + 1)}(x)$
over a nontrivially normed field `𝕜`. -/
@[expose] noncomputable def simplicialDeriv (d : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.range d,
    (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k * iteratedDeriv (k + 1) f x

/-- Function-level unfolding of `simplicialDeriv`. -/
theorem simplicialDeriv_def (d : ℕ) (f : 𝕜 → 𝕜) :
    simplicialDeriv d f = fun x ↦
      ∑ k ∈ Finset.range d,
        (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
          iteratedDeriv (k + 1) f x := rfl

/-- Pointwise unfolding of `simplicialDeriv`. -/
theorem simplicialDeriv_apply (d : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDeriv d f x =
      ∑ k ∈ Finset.range d,
        (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
          iteratedDeriv (k + 1) f x := rfl

@[simp, grind =]
theorem simplicialDeriv_zero_left (f : 𝕜 → 𝕜) (x : 𝕜) : simplicialDeriv 0 f x = 0 := by
  simp [simplicialDeriv_apply]

/-- The simplicial $d$-polytopic derivative of any constant function vanishes everywhere. -/
@[simp]
theorem simplicialDeriv_const (d : ℕ) (c x : 𝕜) : simplicialDeriv d (fun _ ↦ c) x = 0 := by
  rw [simplicialDeriv_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [iteratedDeriv_const]

/-- Local congruence: if $f$ and $g$ agree on a neighborhood of $x$, then their simplicial
$d$-polytopic derivatives at $x$ coincide. -/
theorem simplicialDeriv_congr_eventuallyEq {d : ℕ} {f g : 𝕜 → 𝕜} {x : 𝕜} (h : f =ᶠ[𝓝 x] g) :
    simplicialDeriv d f x = simplicialDeriv d g x := by
  rw [simplicialDeriv_apply, simplicialDeriv_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h.iteratedDeriv_eq (k + 1)]

/-- At dimension $d = 1$, $\mathrm{D}_{\mathrm{S}_1}$ coincides with the ordinary derivative
$\mathrm{D}$. -/
@[simp, grind =]
theorem simplicialDeriv_one_left (f : 𝕜 → 𝕜) (x : 𝕜) : simplicialDeriv 1 f x = deriv f x := by
  simp [simplicialDeriv_apply]

/-- Triangular derivative specialization ($d = 2$):
$\mathrm{D}_{\mathrm{S}_2} f(x) = \frac{1}{2} x f''(x) + f'(x)$. -/
theorem simplicialDeriv_two (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDeriv 2 f x = (1 / 2 : 𝕜) * x * iteratedDeriv 2 f x + deriv f x := by
  rw [simplicialDeriv_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (2 : ℕ) - 1 = 1 by rfl, zero_add, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, pow_zero, pow_one, iteratedDeriv_one]
  norm_num [Nat.factorial]
  ring

/-- Pointwise additivity of $\mathrm{D}_{\mathrm{S}_d}$ at $x$ for functions of class $C^d$ at
$x$. -/
theorem simplicialDeriv_add_of_contDiffAt {d : ℕ} {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 d f x) (hg : ContDiffAt 𝕜 d g x) :
    simplicialDeriv d (f + g) x = simplicialDeriv d f x + simplicialDeriv d g x := by
  rw [simplicialDeriv_apply, simplicialDeriv_apply, simplicialDeriv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) :=
    Nat.cast_le.mpr (Finset.mem_range.mp hk)
  rw [iteratedDeriv_add (hf.of_le hkd) (hg.of_le hkd), mul_add]

/-- Lambda-form pointwise additivity of $\mathrm{D}_{\mathrm{S}_d}$ at $x$ for functions of class
$C^d$ at $x$. -/
theorem simplicialDeriv_fun_add_of_contDiffAt {d : ℕ} {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 d f x) (hg : ContDiffAt 𝕜 d g x) :
    simplicialDeriv d (fun y ↦ f y + g y) x = simplicialDeriv d f x + simplicialDeriv d g x :=
  simplicialDeriv_add_of_contDiffAt hf hg

/-- Homogeneity $\mathrm{D}_{\mathrm{S}_d}(c f)(x) = c\, \mathrm{D}_{\mathrm{S}_d} f(x)$ with
respect to constant scalar multiplication. -/
theorem simplicialDeriv_const_mul (d : ℕ) (c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDeriv d (fun y ↦ c * f y) x = c * simplicialDeriv d f x := by
  rw [simplicialDeriv_apply, simplicialDeriv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  ring

/-- Finite-sum linearity of $\mathrm{D}_{\mathrm{S}_d}$ at $x$ for families of functions of class
$C^d$ at $x$. -/
theorem simplicialDeriv_sum_of_contDiffAt {ι : Type*} (s : Finset ι) {d : ℕ} {F : ι → 𝕜 → 𝕜}
    {x : 𝕜} (hF : ∀ i ∈ s, ContDiffAt 𝕜 d (F i) x) :
    simplicialDeriv d (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, simplicialDeriv d (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : ContDiffAt 𝕜 d (F a) x := hF a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, ContDiffAt 𝕜 d (F i) x :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiffAt 𝕜 d (fun y ↦ ∑ i ∈ t, F i y) x := ContDiffAt.sum ht
    simp_rw [Finset.sum_insert hat]
    rw [simplicialDeriv_fun_add_of_contDiffAt ha hsum, ih ht]

/-- Finite-sum linearity of $\mathrm{D}_{\mathrm{S}_d}$ for globally $C^d$ families of functions. -/
theorem simplicialDeriv_sum {ι : Type*} (s : Finset ι) {d : ℕ} {F : ι → 𝕜 → 𝕜}
    (hF : ∀ i ∈ s, ContDiff 𝕜 d (F i)) (x : 𝕜) :
    simplicialDeriv d (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, simplicialDeriv d (F i) x :=
  simplicialDeriv_sum_of_contDiffAt s (fun i hi ↦ (hF i hi).contDiffAt)

end SimplicialDerivBasic

section SimplicialDerivRealAndCharZero

/-- Additivity of $\mathrm{D}_{\mathrm{S}_d}$ on $C^d(\mathbb{R})$. -/
theorem simplicialDeriv_add {d : ℕ} {f g : ℝ → ℝ} (hf : ContDiff ℝ d f) (hg : ContDiff ℝ d g)
    (x : ℝ) :
    simplicialDeriv d (f + g) x = simplicialDeriv d f x + simplicialDeriv d g x :=
  simplicialDeriv_add_of_contDiffAt hf.contDiffAt hg.contDiffAt

/-- Scalar homogeneity
$\mathrm{D}_{\mathrm{S}_d}(c \bullet f)(x) = c\, \mathrm{D}_{\mathrm{S}_d} f(x)$ on $\mathbb{R}$. -/
theorem simplicialDeriv_const_smul (d : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    simplicialDeriv d (c • f) x = c * simplicialDeriv d f x :=
  simplicialDeriv_const_mul d c f x

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Tetrahedral derivative specialization ($d = 3$):
$\mathrm{D}_{\mathrm{S}_3} f(x) = \frac{1}{6} x^2 f^{(3)}(x) + x f''(x) + f'(x)$. -/
theorem simplicialDeriv_three (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDeriv 3 f x =
      (1 / 6 : 𝕜) * x ^ 2 * iteratedDeriv 3 f x + x * iteratedDeriv 2 f x + deriv f x := by
  rw [simplicialDeriv_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h20 : ((2 : ℕ).choose 0 : 𝕜) / ((1 : ℕ).factorial : 𝕜) = 1 := by norm_num
  have h21 : ((2 : ℕ).choose 1 : 𝕜) / ((2 : ℕ).factorial : 𝕜) = 1 := by norm_num
  have h22 : ((2 : ℕ).choose 2 : 𝕜) / ((3 : ℕ).factorial : 𝕜) = 1 / 6 := by
    rw [show (3 : ℕ).factorial = 6 by decide]; norm_num
  simp only [show (3 : ℕ) - 1 = 2 by rfl, zero_add, h20, h21, h22, pow_zero, pow_one,
    iteratedDeriv_one]
  ring

/-- Pentachoron derivative specialization ($d = 4$):
$\mathrm{D}_{\mathrm{S}_4} f(x) =
\frac{1}{24} x^3 f^{(4)}(x) + \frac{1}{2} x^2 f^{(3)}(x) + \frac{3}{2} x f''(x) + f'(x)$. -/
theorem simplicialDeriv_four (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDeriv 4 f x =
      (1 / 24 : 𝕜) * x ^ 3 * iteratedDeriv 4 f x +
        (1 / 2 : 𝕜) * x ^ 2 * iteratedDeriv 3 f x +
        (3 / 2 : 𝕜) * x * iteratedDeriv 2 f x + deriv f x := by
  rw [simplicialDeriv_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h30 : ((3 : ℕ).choose 0 : 𝕜) / ((1 : ℕ).factorial : 𝕜) = 1 := by norm_num
  have h31 : ((3 : ℕ).choose 1 : 𝕜) / ((2 : ℕ).factorial : 𝕜) = 3 / 2 := by
    rw [show (3 : ℕ).choose 1 = 3 by decide, Nat.factorial_two]; norm_num
  have h32 : ((3 : ℕ).choose 2 : 𝕜) / ((3 : ℕ).factorial : 𝕜) = 1 / 2 := by
    rw [show (3 : ℕ).choose 2 = 3 by decide, show (3 : ℕ).factorial = 6 by decide]; norm_num
  have h33 : ((3 : ℕ).choose 3 : 𝕜) / ((4 : ℕ).factorial : 𝕜) = 1 / 24 := by
    rw [Nat.choose_self, show (4 : ℕ).factorial = 24 by decide]; norm_num
  simp only [show (4 : ℕ) - 1 = 3 by rfl, zero_add, h30, h31, h32, h33, pow_zero, pow_one,
    iteratedDeriv_one]
  ring

/-- Hexateron derivative specialization ($d = 5$):
$\mathrm{D}_{\mathrm{S}_5} f(x) = \frac{1}{120} x^4 f^{(5)}(x) + \frac{1}{6} x^3 f^{(4)}(x) +
x^2 f^{(3)}(x) + 2 x f''(x) + f'(x)$. -/
theorem simplicialDeriv_five (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDeriv 5 f x =
      (1 / 120 : 𝕜) * x ^ 4 * iteratedDeriv 5 f x +
        (1 / 6 : 𝕜) * x ^ 3 * iteratedDeriv 4 f x +
        x ^ 2 * iteratedDeriv 3 f x +
        2 * x * iteratedDeriv 2 f x + deriv f x := by
  rw [simplicialDeriv_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h40 : ((4 : ℕ).choose 0 : 𝕜) / ((1 : ℕ).factorial : 𝕜) = 1 := by norm_num
  have h41 : ((4 : ℕ).choose 1 : 𝕜) / ((2 : ℕ).factorial : 𝕜) = 2 := by
    rw [show (4 : ℕ).choose 1 = 4 by decide, Nat.factorial_two]; norm_num
  have h42 : ((4 : ℕ).choose 2 : 𝕜) / ((3 : ℕ).factorial : 𝕜) = 1 := by
    rw [show (4 : ℕ).choose 2 = 6 by decide, show (3 : ℕ).factorial = 6 by decide]; norm_num
  have h43 : ((4 : ℕ).choose 3 : 𝕜) / ((4 : ℕ).factorial : 𝕜) = 1 / 6 := by
    rw [show (4 : ℕ).choose 3 = 4 by decide, show (4 : ℕ).factorial = 24 by decide]; norm_num
  have h44 : ((4 : ℕ).choose 4 : 𝕜) / ((5 : ℕ).factorial : 𝕜) = 1 / 120 := by
    rw [Nat.choose_self, show (5 : ℕ).factorial = 120 by decide]; norm_num
  simp only [show (5 : ℕ) - 1 = 4 by rfl, zero_add, h40, h41, h42, h43, h44, pow_zero, pow_one,
    iteratedDeriv_one]
  ring

end SimplicialDerivRealAndCharZero

/-! ### 2. Monomial power rules and iterated simplicial derivatives -/

section PowerRules

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The $k$-fold iterated simplicial $d$-polytopic derivative $\mathrm{D}_{\mathrm{S}_d}^k$. -/
@[expose] noncomputable def iterSimplicialDeriv (d k : ℕ) (f : 𝕜 → 𝕜) : 𝕜 → 𝕜 :=
  (simplicialDeriv d)^[k] f

/-- Definitional unfolding of `iterSimplicialDeriv`. -/
theorem iterSimplicialDeriv_def (d k : ℕ) (f : 𝕜 → 𝕜) :
    iterSimplicialDeriv d k f = (simplicialDeriv d)^[k] f := rfl

@[simp, grind =]
theorem iterSimplicialDeriv_zero (d : ℕ) (f : 𝕜 → 𝕜) : iterSimplicialDeriv d 0 f = f := rfl

@[simp, grind =]
theorem iterSimplicialDeriv_succ (d k : ℕ) (f : 𝕜 → 𝕜) :
    iterSimplicialDeriv d (k + 1) f = simplicialDeriv d (iterSimplicialDeriv d k f) :=
  Function.iterate_succ_apply' (simplicialDeriv d) k f

theorem iterSimplicialDeriv_succ' (d k : ℕ) (f : 𝕜 → 𝕜) :
    iterSimplicialDeriv d (k + 1) f = iterSimplicialDeriv d k (simplicialDeriv d f) :=
  Function.iterate_succ_apply (simplicialDeriv d) k f

variable [CharZero 𝕜]

/-- Simplicial $d$-polytopic power rule ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(x^n) = \langle n \rangle_d x^{n - 1}$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{K}$. -/
theorem simplicialDeriv_pow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : 𝕜) :
    simplicialDeriv d (fun t : 𝕜 ↦ t ^ n) x = (simplicialNumber d n : 𝕜) * x ^ (n - 1) := by
  cases n with
  | zero =>
    simp [simplicialNumber_zero_right hd]
  | succ m =>
    rw [simplicialDeriv_apply, Nat.add_sub_cancel, simplicialNumber_eq_sum_choose (m + 1) hd,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_add_right]
    have hkf : ((k + 1).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    rcases le_or_gt (k + 1) (m + 1) with hkm | hmk
    · have hexp : x ^ k * x ^ (m - k) = x ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_succ_le_succ hkm)]
      push_cast
      calc (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
            (((k + 1).factorial : 𝕜) * ((m + 1).choose (k + 1) : 𝕜) * x ^ (m - k))
          = (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜) * ((k + 1).factorial : 𝕜)) *
              ((m + 1).choose (k + 1) : 𝕜) * (x ^ k * x ^ (m - k)) := by ring
        _ = ((d - 1).choose k : 𝕜) * ((m + 1).choose (k + 1) : 𝕜) * x ^ m := by
            rw [div_mul_cancel₀ _ hkf, hexp]
    · rw [Nat.choose_eq_zero_of_lt hmk]
      simp

/-- Right-scaled monomial power rule ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}((y a)^n)(x) = a \langle n \rangle_d (x a)^{n - 1}$. -/
theorem simplicialDeriv_mul_pow {d : ℕ} (hd : 1 ≤ d) (a : 𝕜) (n : ℕ) (x : 𝕜) :
    simplicialDeriv d (fun y : 𝕜 ↦ (y * a) ^ n) x =
      a * (simplicialNumber d n : 𝕜) * (x * a) ^ (n - 1) := by
  cases n with
  | zero =>
    simp [simplicialNumber_zero_right hd]
  | succ m =>
    have hfun : (fun y : 𝕜 ↦ (y * a) ^ (m + 1)) = fun y ↦ a ^ (m + 1) * y ^ (m + 1) := by
      ext y; rw [mul_pow, mul_comm]
    rw [hfun, simplicialDeriv_const_mul, simplicialDeriv_pow hd, Nat.add_sub_cancel, mul_pow,
      pow_succ' a m]
    ring

/-- Left-scaled monomial power rule ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}((a y)^n)(x) = a \langle n \rangle_d (a x)^{n - 1}$. -/
theorem simplicialDeriv_const_mul_pow {d : ℕ} (hd : 1 ≤ d) (a : 𝕜) (n : ℕ) (x : 𝕜) :
    simplicialDeriv d (fun y : 𝕜 ↦ (a * y) ^ n) x =
      a * (simplicialNumber d n : 𝕜) * (a * x) ^ (n - 1) := by
  have hfun : (fun y : 𝕜 ↦ (a * y) ^ n) = fun y ↦ (y * a) ^ n := by
    ext y; rw [mul_comm]
  rw [hfun, mul_comm a x]
  exact simplicialDeriv_mul_pow hd a n x

/-- Iterated simplicial $d$-polytopic derivative of a monomial in the non-vanishing regime
$k \le n$ ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}^k(x^n) =
\frac{\langle n \rangle_d!}{\langle n - k \rangle_d!} x^{n - k}$. -/
theorem iterSimplicialDeriv_pow_of_le {d : ℕ} (hd : 1 ≤ d) {k n : ℕ} (hkn : k ≤ n) (x : 𝕜) :
    iterSimplicialDeriv d k (fun t : 𝕜 ↦ t ^ n) x =
      ((simplitorial d n : 𝕜) / (simplitorial d (n - k) : 𝕜)) * x ^ (n - k) := by
  induction k generalizing x with
  | zero =>
    have hne : (simplitorial d n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
    simp [div_self hne]
  | succ m ih =>
    have hmn : m ≤ n := Nat.le_of_succ_le hkn
    have hfun : iterSimplicialDeriv d m (fun t : 𝕜 ↦ t ^ n) =
        fun y : 𝕜 ↦ ((simplitorial d n : 𝕜) / (simplitorial d (n - m) : 𝕜)) * y ^ (n - m) :=
      _root_.funext (ih hmn)
    rw [iterSimplicialDeriv_succ, hfun, simplicialDeriv_const_mul, simplicialDeriv_pow hd,
      show n - m - 1 = n - (m + 1) by omega]
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hsimp : (simplitorial d (n - m) : 𝕜) =
        (simplitorial d (n - (m + 1)) : 𝕜) * (simplicialNumber d (n - m) : 𝕜) := by
      conv_lhs => rw [hsub, simplitorial_succ, ← hsub]
      exact Nat.cast_mul _ _
    have hsn_ne : (simplicialNumber d (n - m) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega : 1 ≤ n - m)).ne'
    have hst_ne : (simplitorial d (n - (m + 1)) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (simplitorial_pos d (n - (m + 1))).ne'
    rw [hsimp]
    field_simp [hsn_ne, hst_ne]

/-- Diagonal evaluation $\mathrm{D}_{\mathrm{S}_d}^n(x^n) = \langle n \rangle_d!$ ($d \ge 1$). -/
theorem iterSimplicialDeriv_pow_self {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : 𝕜) :
    iterSimplicialDeriv d n (fun t : 𝕜 ↦ t ^ n) x = (simplitorial d n : 𝕜) := by
  rw [iterSimplicialDeriv_pow_of_le hd le_rfl, Nat.sub_self, simplitorial_zero, Nat.cast_one,
    div_one, pow_zero, mul_one]

/-- Iterated simplicial $d$-polytopic derivative of a monomial above the degree ($n < k$,
$d \ge 1$): $\mathrm{D}_{\mathrm{S}_d}^k(x^n) = 0$. -/
theorem iterSimplicialDeriv_pow_of_lt {d : ℕ} (hd : 1 ≤ d) {k n : ℕ} (hnk : n < k) (x : 𝕜) :
    iterSimplicialDeriv d k (fun t : 𝕜 ↦ t ^ n) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hnk
  clear hnk
  have hbase : iterSimplicialDeriv d (n + 1) (fun t : 𝕜 ↦ t ^ n) = fun _ ↦ 0 := by
    ext y
    rw [iterSimplicialDeriv_succ, _root_.funext (iterSimplicialDeriv_pow_self hd n),
      simplicialDeriv_const]
  induction r generalizing x with
  | zero =>
    simpa using congrFun hbase x
  | succ m ih =>
    rw [show n + (m + 1) + 1 = (n + m + 1) + 1 by omega, iterSimplicialDeriv_succ,
      _root_.funext ih, simplicialDeriv_const]

/-- Complete piecewise formula for $\mathrm{D}_{\mathrm{S}_d}^k(x^n)$ across all
$k, n \in \mathbb{N}$ ($d \ge 1$). -/
theorem iterSimplicialDeriv_pow {d : ℕ} (hd : 1 ≤ d) (k n : ℕ) (x : 𝕜) :
    iterSimplicialDeriv d k (fun t : 𝕜 ↦ t ^ n) x =
      if k ≤ n then ((simplitorial d n : 𝕜) / (simplitorial d (n - k) : 𝕜)) * x ^ (n - k)
      else 0 := by
  split_ifs with hkn
  · exact iterSimplicialDeriv_pow_of_le hd hkn x
  · exact iterSimplicialDeriv_pow_of_lt hd (Nat.lt_of_not_ge hkn) x

end PowerRules

/-! ### 3. Euler operator, second simplicial derivative, and operator equivalence -/

section EulerAndPrimeOperator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The Euler differential operator $(X \mathrm{D}) f(x) = x f'(x)$ on functions `𝕜 → 𝕜`. -/
@[expose] noncomputable def eulerOp (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  x * deriv f x

/-- Function-level unfolding of `eulerOp`. -/
theorem eulerOp_def (f : 𝕜 → 𝕜) : eulerOp f = fun x ↦ x * deriv f x := rfl

@[simp, grind =]
theorem eulerOp_apply (f : 𝕜 → 𝕜) (x : 𝕜) : eulerOp f x = x * deriv f x := rfl

/-- The $k$-fold iterated Euler differential operator $(X \mathrm{D})^k$. -/
@[expose] noncomputable def iterEulerOp (k : ℕ) (f : 𝕜 → 𝕜) : 𝕜 → 𝕜 :=
  eulerOp^[k] f

/-- Definitional unfolding of `iterEulerOp`. -/
theorem iterEulerOp_def (k : ℕ) (f : 𝕜 → 𝕜) : iterEulerOp k f = eulerOp^[k] f := rfl

@[simp, grind =]
theorem iterEulerOp_zero (f : 𝕜 → 𝕜) : iterEulerOp 0 f = f := rfl

@[simp, grind =]
theorem iterEulerOp_succ (k : ℕ) (f : 𝕜 → 𝕜) :
    iterEulerOp (k + 1) f = eulerOp (iterEulerOp k f) :=
  Function.iterate_succ_apply' eulerOp k f

theorem iterEulerOp_succ' (k : ℕ) (f : 𝕜 → 𝕜) :
    iterEulerOp (k + 1) f = iterEulerOp k (eulerOp f) :=
  Function.iterate_succ_apply eulerOp k f

/-- The second simplicial $d$-polytopic derivative operator
$\mathrm{D}_{\mathrm{S}_d'} f(x) =
\frac{1}{d!} \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} x^{-1} (X \mathrm{D})^k f(x)$. -/
@[expose] noncomputable def simplicialDerivPrime (d : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (1 / (d.factorial : 𝕜)) *
    ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * iterEulerOp k f x

/-- Function-level unfolding of `simplicialDerivPrime`. -/
theorem simplicialDerivPrime_def (d : ℕ) (f : 𝕜 → 𝕜) :
    simplicialDerivPrime d f = fun x ↦
      (1 / (d.factorial : 𝕜)) *
        ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * iterEulerOp k f x := rfl

/-- Pointwise unfolding of `simplicialDerivPrime`. -/
theorem simplicialDerivPrime_apply (d : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    simplicialDerivPrime d f x =
      (1 / (d.factorial : 𝕜)) *
        ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * iterEulerOp k f x := rfl

/-- Monomial eigenfunction action $(X \mathrm{D})(x^n) = n x^n$. -/
theorem eulerOp_pow (n : ℕ) (x : 𝕜) : eulerOp (fun t : 𝕜 ↦ t ^ n) x = (n : 𝕜) * x ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [eulerOp_apply, (hasDerivAt_pow (m + 1) x).deriv, Nat.add_sub_cancel, pow_succ' x m]
    ring

/-- Iterated Euler monomial action $(X \mathrm{D})^k(x^n) = n^k x^n$. -/
theorem iterEulerOp_pow (k n : ℕ) (x : 𝕜) :
    iterEulerOp k (fun t : 𝕜 ↦ t ^ n) x = (n : 𝕜) ^ k * x ^ n := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterEulerOp_succ, _root_.funext ih, eulerOp_apply, deriv_const_mul_field]
    calc x * ((n : 𝕜) ^ m * deriv (fun y : 𝕜 ↦ y ^ n) x)
        = (n : 𝕜) ^ m * eulerOp (fun y : 𝕜 ↦ y ^ n) x := by rw [eulerOp_apply]; ring
      _ = (n : 𝕜) ^ (m + 1) * x ^ n := by rw [eulerOp_pow, pow_succ]; ring

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {n m : ℕ} {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 n f x) (hmn : m < n) : DifferentiableAt 𝕜 (iteratedDeriv m f) x := by
  simpa only [differentiableWithinAt_univ, iteratedDerivWithin_univ] using
    hf.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (s := Set.univ) (Nat.cast_lt.mpr hmn) (by simp [uniqueDiffOn_univ])

private lemma mul_pow_sub_one_mul_self (i : ℕ) (x : 𝕜) :
    (i : 𝕜) * (x * x ^ (i - 1)) = (i : 𝕜) * x ^ i := by
  cases i with
  | zero => simp
  | succ r => rw [Nat.add_sub_cancel, ← pow_succ']

/-- Stirling second-kind expansion of the iterated Euler operator: if $f$ is $C^k$ at $x$, then
$(X \mathrm{D})^k f(x) = \sum_{i=0}^{k} \genfrac{\{}{\}}{0pt}{}{k}{i} x^i f^{(i)}(x)$. -/
theorem iterEulerOp_eq_sum_stirlingSecond {k : ℕ} {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 k f x) :
    iterEulerOp k f x =
      ∑ i ∈ Finset.range (k + 1), (Nat.stirlingSecond k i : 𝕜) * x ^ i * iteratedDeriv i f x := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    have hev : iterEulerOp m f =ᶠ[𝓝 x] fun y ↦
        ∑ i ∈ Finset.range (m + 1), (Nat.stirlingSecond m i : 𝕜) * y ^ i * iteratedDeriv i f y := by
      filter_upwards [hf.eventually (by simp)] with y hfy
      exact ih (hfy.of_le (Nat.cast_le.mpr (Nat.le_succ m)))
    have hsum_deriv : HasDerivAt
        (fun y ↦ ∑ i ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m i : 𝕜) * (y ^ i * iteratedDeriv i f y))
        (∑ i ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m i : 𝕜) *
            ((i : 𝕜) * x ^ (i - 1) * iteratedDeriv i f x +
              x ^ i * iteratedDeriv (i + 1) f x)) x := by
      refine HasDerivAt.fun_sum fun i hi ↦ ?_
      have him : i < m + 1 := Finset.mem_range.mp hi
      have hdi : HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_of_contDiffAt hf him).hasDerivAt
      exact ((hasDerivAt_pow i x).mul hdi).const_mul (Nat.stirlingSecond m i : 𝕜)
    have hfun_assoc :
        (fun y ↦ ∑ i ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m i : 𝕜) * y ^ i * iteratedDeriv i f y) =
        fun y ↦ ∑ i ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m i : 𝕜) * (y ^ i * iteratedDeriv i f y) := by
      ext y; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [iterEulerOp_succ, eulerOp_apply, hev.deriv_eq, hfun_assoc, hsum_deriv.deriv, Finset.mul_sum]
    have hsplit :
        ∑ i ∈ Finset.range (m + 1),
          x * ((Nat.stirlingSecond m i : 𝕜) *
            ((i : 𝕜) * x ^ (i - 1) * iteratedDeriv i f x +
              x ^ i * iteratedDeriv (i + 1) f x)) =
        (∑ i ∈ Finset.range (m + 1),
          ((i * Nat.stirlingSecond m i : ℕ) : 𝕜) * x ^ i * iteratedDeriv i f x) +
        ∑ i ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m i : 𝕜) * x ^ (i + 1) * iteratedDeriv (i + 1) f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx_pow := mul_pow_sub_one_mul_self i x
      have hx_succ : x * x ^ i = x ^ (i + 1) := (pow_succ' x i).symm
      push_cast
      linear_combination
        (Nat.stirlingSecond m i : 𝕜) * iteratedDeriv i f x * hx_pow +
        (Nat.stirlingSecond m i : 𝕜) * iteratedDeriv (i + 1) f x * hx_succ
    have hshift :
        ∑ i ∈ Finset.range (m + 1),
          ((i * Nat.stirlingSecond m i : ℕ) : 𝕜) * x ^ i * iteratedDeriv i f x =
        ∑ i ∈ Finset.range (m + 1),
          (((i + 1) * Nat.stirlingSecond m (i + 1) : ℕ) : 𝕜) *
            x ^ (i + 1) * iteratedDeriv (i + 1) f x := by
      have htop : (((m + 1) * Nat.stirlingSecond m (m + 1) : ℕ) : 𝕜) *
          x ^ (m + 1) * iteratedDeriv (m + 1) f x = 0 := by
        simp [Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self]
      rw [← add_zero (∑ i ∈ Finset.range (m + 1), _), ← htop,
        ← Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ']
      simp
    rw [hsplit, hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

variable [CharZero 𝕜]

/-- Monomial power rule for the second simplicial $d$-polytopic derivative ($d \ge 1$, $x \ne 0$):
$\mathrm{D}_{\mathrm{S}_d'}(x^n) = \langle n \rangle_d x^{n - 1}$. -/
theorem simplicialDerivPrime_pow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    simplicialDerivPrime d (fun t : 𝕜 ↦ t ^ n) x = (simplicialNumber d n : 𝕜) * x ^ (n - 1) := by
  rw [simplicialDerivPrime_apply]
  simp_rw [iterEulerOp_pow]
  cases n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [simplicialNumber_zero_right (Nat.succ_pos m), Nat.cast_zero, zero_mul,
      Finset.sum_range_succ']
    simp
  | succ r =>
    have hdf : (d.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    have hsum :
        ∑ k ∈ Finset.range (d + 1),
          (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * (((r + 1 : ℕ) : 𝕜) ^ k * x ^ (r + 1)) =
        (∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * ((r + 1 : ℕ) : 𝕜) ^ k) *
          x ^ r := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ' x r]
      calc (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * (((r + 1 : ℕ) : 𝕜) ^ k * (x * x ^ r))
          = (Nat.stirlingFirst d k : 𝕜) * ((r + 1 : ℕ) : 𝕜) ^ k * (x⁻¹ * x) * x ^ r := by ring
        _ = (Nat.stirlingFirst d k : 𝕜) * ((r + 1 : ℕ) : 𝕜) ^ k * x ^ r := by
            rw [inv_mul_cancel₀ hx, mul_one]
    have hstirl :
        ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * ((r + 1 : ℕ) : 𝕜) ^ k =
          (d.factorial : 𝕜) * (simplicialNumber d (r + 1) : 𝕜) := by
      exact_mod_cast (factorial_mul_simplicialNumber_eq_sum_stirlingFirst d (r + 1)).symm
    rw [hsum, hstirl, Nat.add_sub_cancel]
    field_simp [hdf]

/-- Pointwise equivalence of the two simplicial $d$-polytopic derivatives: for $d \ge 1$, any
function $f$ of class $C^d$ at $x \ne 0$ satisfies
$\mathrm{D}_{\mathrm{S}_d'} f(x) = \mathrm{D}_{\mathrm{S}_d} f(x)$. -/
theorem simplicialDerivPrime_eq_simplicialDeriv {d : ℕ} (hd : 1 ≤ d) {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 d f x) (hx : x ≠ 0) :
    simplicialDerivPrime d f x = simplicialDeriv d f x := by
  rw [simplicialDerivPrime_apply, simplicialDeriv_apply]
  have hexpand :
      ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * iterEulerOp k f x =
        ∑ i ∈ Finset.range (d + 1),
          (Nat.lahNumber d i : 𝕜) * (x⁻¹ * x ^ i * iteratedDeriv i f x) := by
    calc ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : 𝕜) * x⁻¹ * iterEulerOp k f x
        = ∑ k ∈ Finset.range (d + 1),
            ∑ i ∈ Finset.range (d + 1),
              (Nat.stirlingFirst d k : 𝕜) * (Nat.stirlingSecond k i : 𝕜) *
                (x⁻¹ * x ^ i * iteratedDeriv i f x) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [iterEulerOp_eq_sum_stirlingSecond (hf.of_le (Nat.cast_le.mpr hkd)), Finset.mul_sum]
          have hsub :
              ∑ i ∈ Finset.range (k + 1),
                (Nat.stirlingFirst d k : 𝕜) * x⁻¹ *
                  ((Nat.stirlingSecond k i : 𝕜) * x ^ i * iteratedDeriv i f x) =
              ∑ i ∈ Finset.range (d + 1),
                (Nat.stirlingFirst d k : 𝕜) * x⁻¹ *
                  ((Nat.stirlingSecond k i : 𝕜) * x ^ i * iteratedDeriv i f x) := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
            have hki : k < i := by simp only [Finset.mem_range, not_lt] at hi; omega
            simp [Nat.stirlingSecond_eq_zero_of_lt hki]
          rw [hsub]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ Finset.range (d + 1),
            (∑ k ∈ Finset.range (d + 1),
              (Nat.stirlingFirst d k : 𝕜) * (Nat.stirlingSecond k i : 𝕜)) *
              (x⁻¹ * x ^ i * iteratedDeriv i f x) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i ∈ Finset.range (d + 1),
            (Nat.lahNumber d i : 𝕜) * (x⁻¹ * x ^ i * iteratedDeriv i f x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlah : (Nat.lahNumber d i : 𝕜) =
              ∑ k ∈ Finset.range (d + 1),
                (Nat.stirlingFirst d k : 𝕜) * (Nat.stirlingSecond k i : 𝕜) := by
            exact_mod_cast Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond d i
          rw [hlah]
  have hlah0 : Nat.lahNumber d 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact Nat.lahNumber_succ_zero m
  rw [hexpand, Finset.sum_range_succ', hlah0, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have hdf : (d.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjf : ((j + 1).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
  have hlah_fac : ((j + 1).factorial : 𝕜) * (Nat.lahNumber d (j + 1) : 𝕜) =
      (d.factorial : 𝕜) * ((d - 1).choose j : 𝕜) := by
    exact_mod_cast Nat.factorial_mul_lahNumber hd (Nat.succ_pos j)
  have hcoeff : (1 / (d.factorial : 𝕜)) * (Nat.lahNumber d (j + 1) : 𝕜) =
      ((d - 1).choose j : 𝕜) / ((j + 1).factorial : 𝕜) := by
    field_simp [hdf, hjf]
    linear_combination hlah_fac
  rw [pow_succ' x j, inv_mul_cancel_left₀ hx, ← mul_assoc, ← mul_assoc, hcoeff]

end EulerAndPrimeOperator

/-! ### 4. Exponential action and the Kummer--Touchard identity -/

section KummerTouchard

private lemma complex_ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

private lemma complex_ascPochhammer_eval_neg_nat (m n : ℕ) :
    (ascPochhammer ℂ n).eval (-(m : ℂ)) = (-1 : ℂ) ^ n * (m.descFactorial n : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih]
    rcases le_or_gt k m with hkm | hmk
    · have hsub : -(m : ℂ) + (k : ℂ) = -((m - k : ℕ) : ℂ) := by
        rw [Nat.cast_sub hkm]; ring
      rw [hsub, Nat.descFactorial_succ, pow_succ]
      push_cast
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hmk)]
      simp

private lemma complex_kummerM_one_sub_nat_two_neg_eq_sum {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    Complex.kummerM (1 - (d : ℂ)) 2 (-z) =
      ∑ k ∈ Finset.range d, (((d - 1).choose k : ℂ) / ((k + 1).factorial : ℂ)) * z ^ k := by
  have h1d : (1 : ℂ) - (d : ℂ) = -((d - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [Complex.kummerM_def, h1d]
  have hterm : ∀ k : ℕ,
      (ascPochhammer ℂ k).eval (-((d - 1 : ℕ) : ℂ)) /
        ((ascPochhammer ℂ k).eval (2 : ℂ) * (k.factorial : ℂ)) * (-z) ^ k =
      (((d - 1).choose k : ℂ) / ((k + 1).factorial : ℂ)) * z ^ k := by
    intro k
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [complex_ascPochhammer_eval_neg_nat, complex_ascPochhammer_eval_two,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, show (-z) ^ k = (-1 : ℂ) ^ k * z ^ k
      by rw [← mul_pow]; simp]
    have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ k * ((k.factorial : ℂ) * ((d - 1).choose k : ℂ)) /
            (((k + 1).factorial : ℂ) * (k.factorial : ℂ)) * ((-1 : ℂ) ^ k * z ^ k)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
            (((k.factorial : ℂ) * ((d - 1).choose k : ℂ)) /
              ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))) * z ^ k := by ring
      _ = (((d - 1).choose k : ℂ) / ((k + 1).factorial : ℂ)) * z ^ k := by
          rw [hneg, one_mul, mul_div_mul_left _ _ hkf]
  simp_rw [hterm]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hlt : d - 1 < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma real_kummerM_one_sub_nat_two_neg_eq_sum {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    Real.kummerM (1 - (d : ℝ)) 2 (-x) =
      ∑ k ∈ Finset.range d, (((d - 1).choose k : ℝ) / ((k + 1).factorial : ℝ)) * x ^ k := by
  have hc := complex_kummerM_one_sub_nat_two_neg_eq_sum hd (x : ℂ)
  have hlhs : Complex.kummerM (1 - (d : ℂ)) 2 (-(x : ℂ)) =
      (Real.kummerM (1 - (d : ℝ)) 2 (-x) : ℂ) := by
    simpa using Real.complex_kummerM_ofReal (1 - (d : ℝ)) 2 (-x)
  rw [hlhs] at hc
  exact Complex.ofReal_injective (by simpa using hc)

private lemma iteratedDeriv_complex_exp (n : ℕ) :
    iteratedDeriv n Complex.exp = Complex.exp := by
  rw [iteratedDeriv_eq_iterate]
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Complex.deriv_exp]

private lemma iteratedDeriv_real_exp (n : ℕ) :
    iteratedDeriv n Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

/-- First simplicial $d$-polytopic derivative of the real exponential function ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(e^x) = e^x\, {}_1F_1(1 - d; 2; -x)$. -/
theorem simplicialDeriv_exp {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    simplicialDeriv d Real.exp x = Real.exp x * Real.kummerM (1 - (d : ℝ)) 2 (-x) := by
  rw [simplicialDeriv_apply, real_kummerM_one_sub_nat_two_neg_eq_sum hd x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_real_exp]
  ring

/-- First simplicial $d$-polytopic derivative of the complex exponential function ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(e^z) = e^z\, {}_1F_1(1 - d; 2; -z)$. -/
theorem simplicialDeriv_cexp {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    simplicialDeriv d Complex.exp z = Complex.exp z * Complex.kummerM (1 - (d : ℂ)) 2 (-z) := by
  rw [simplicialDeriv_apply, complex_kummerM_one_sub_nat_two_neg_eq_sum hd z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_complex_exp]
  ring

/-- Action of the iterated Euler operator on `Real.exp` in terms of Touchard polynomials:
$(X \mathrm{D})^k(e^x) = e^x \mathrm{T}_k(x)$. -/
theorem iterEulerOp_exp (k : ℕ) (x : ℝ) :
    iterEulerOp k Real.exp x = Real.exp x * Combinatorics.touchardBellPoly k x := by
  rw [iterEulerOp_eq_sum_stirlingSecond (Real.contDiff_exp.contDiffAt),
    Combinatorics.touchardBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_real_exp]
  ring

/-- Action of the iterated Euler operator on `Complex.exp` in terms of Touchard polynomials:
$(X \mathrm{D})^k(e^z) = e^z \mathrm{T}_k(z)$. -/
theorem iterEulerOp_cexp (k : ℕ) (z : ℂ) :
    iterEulerOp k Complex.exp z = Complex.exp z * Combinatorics.touchardBellPoly k z := by
  rw [iterEulerOp_eq_sum_stirlingSecond (Complex.contDiff_exp.contDiffAt),
    Combinatorics.touchardBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_complex_exp]
  ring

/-- Second simplicial $d$-polytopic derivative of the real exponential function:
$\mathrm{D}_{\mathrm{S}_d'}(e^x) =
\frac{x^{-1}}{d!} e^x \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} \mathrm{T}_k(x)$. -/
theorem simplicialDerivPrime_exp (d : ℕ) (x : ℝ) :
    simplicialDerivPrime d Real.exp x =
      (x⁻¹ / (d.factorial : ℝ)) * Real.exp x *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.stirlingFirst d k : ℝ) * Combinatorics.touchardBellPoly k x := by
  rw [simplicialDerivPrime_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterEulerOp_exp]
  ring

/-- Second simplicial $d$-polytopic derivative of the complex exponential function:
$\mathrm{D}_{\mathrm{S}_d'}(e^z) =
\frac{z^{-1}}{d!} e^z \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} \mathrm{T}_k(z)$. -/
theorem simplicialDerivPrime_cexp (d : ℕ) (z : ℂ) :
    simplicialDerivPrime d Complex.exp z =
      (z⁻¹ / (d.factorial : ℂ)) * Complex.exp z *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.stirlingFirst d k : ℂ) * Combinatorics.touchardBellPoly k z := by
  rw [simplicialDerivPrime_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterEulerOp_cexp]
  ring

/-- Real Kummer--Touchard identity ($d \ge 1$, $x \ne 0$):
${}_1F_1(1 - d; 2; -x) =
\frac{x^{-1}}{d!} \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} \mathrm{T}_k(x)$. -/
theorem kummerM_one_sub_nat_two_neg {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    Real.kummerM (1 - (d : ℝ)) 2 (-x) =
      (x⁻¹ / (d.factorial : ℝ)) *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.stirlingFirst d k : ℝ) * Combinatorics.touchardBellPoly k x := by
  have heq := simplicialDerivPrime_eq_simplicialDeriv hd Real.contDiff_exp.contDiffAt hx
  rw [simplicialDeriv_exp hd x, simplicialDerivPrime_exp d x] at heq
  refine mul_left_cancel₀ (Real.exp_ne_zero x) ?_
  linarith

/-- Complex Kummer--Touchard identity ($d \ge 1$, $z \ne 0$):
${}_1F_1(1 - d; 2; -z) =
\frac{z^{-1}}{d!} \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} \mathrm{T}_k(z)$. -/
theorem complex_kummerM_one_sub_nat_two_neg {d : ℕ} (hd : 1 ≤ d) {z : ℂ} (hz : z ≠ 0) :
    Complex.kummerM (1 - (d : ℂ)) 2 (-z) =
      (z⁻¹ / (d.factorial : ℂ)) *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.stirlingFirst d k : ℂ) * Combinatorics.touchardBellPoly k z := by
  have heq := simplicialDerivPrime_eq_simplicialDeriv hd Complex.contDiff_exp.contDiffAt hz
  rw [simplicialDeriv_cexp hd z, simplicialDerivPrime_cexp d z] at heq
  refine mul_left_cancel₀ (Complex.exp_ne_zero z) ?_
  linear_combination -heq

end KummerTouchard

/-! ### 5. Generalized Leibniz rule and bivariate Hoggatt polynomial derivative -/

section LeibnizAndHoggatt

private lemma sum_range_succ_eq_zero_add_Icc_add_last {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (m + 2), f i = f 0 + (∑ i ∈ Finset.Icc 1 m, f i) + f (m + 1) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ r ih =>
    rw [Finset.sum_range_succ _ (r + 2), ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
    ac_rfl

private lemma sum_range_eq_sum_Icc_of_zero {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M)
    (h0 : f 0 = 0) :
    ∑ k ∈ Finset.range d, f k = ∑ k ∈ Finset.Icc 1 (d - 1), f k := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    induction m with
    | zero => simp [h0]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]

section LeibnizGeneral

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Generalized Leibniz product rule for the simplicial $d$-polytopic derivative of functions of
class $C^d$ at $x$:
$\mathrm{D}_{\mathrm{S}_d}(f g)(x) = (\mathrm{D}_{\mathrm{S}_d} f)(x) g(x) +
f(x) (\mathrm{D}_{\mathrm{S}_d} g)(x) + \sum_{k=1}^{d-1} \binom{d-1}{k} \frac{1}{(k+1)!} x^k
\sum_{i=1}^{k} \binom{k+1}{i} f^{(k+1-i)}(x) g^{(i)}(x)$. -/
theorem simplicialDeriv_mul {d : ℕ} {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 d f x) (hg : ContDiffAt 𝕜 d g x) :
    simplicialDeriv d (fun y ↦ f y * g y) x =
      simplicialDeriv d f x * g x + f x * simplicialDeriv d g x +
        ∑ k ∈ Finset.Icc 1 (d - 1),
          (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
            ∑ i ∈ Finset.Icc 1 k,
              ((k + 1).choose i : 𝕜) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x := by
  have hcomm : (fun y ↦ f y * g y) = fun y ↦ g y * f y := funext fun y ↦ mul_comm (f y) (g y)
  rw [hcomm, simplicialDeriv_apply, simplicialDeriv_apply, simplicialDeriv_apply,
    Finset.sum_mul, Finset.mul_sum]
  have hterm :
      ∑ k ∈ Finset.range d,
        (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
          iteratedDeriv (k + 1) (fun y ↦ g y * f y) x =
      (∑ k ∈ Finset.range d,
        (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
          iteratedDeriv (k + 1) f x * g x) +
      (∑ k ∈ Finset.range d,
        f x * ((((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
          iteratedDeriv (k + 1) g x)) +
      ∑ k ∈ Finset.range d,
        (((d - 1).choose k : 𝕜) / ((k + 1).factorial : 𝕜)) * x ^ k *
          ∑ i ∈ Finset.Icc 1 k,
            ((k + 1).choose i : 𝕜) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) :=
      Nat.cast_le.mpr (Finset.mem_range.mp hk)
    rw [iteratedDeriv_fun_mul (hg.of_le hkd) (hf.of_le hkd),
      sum_range_succ_eq_zero_add_Icc_add_last k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, iteratedDeriv_zero]
    have hmid :
        ∑ i ∈ Finset.Icc 1 k,
          ((k + 1).choose i : 𝕜) * iteratedDeriv i g x * iteratedDeriv (k + 1 - i) f x =
        ∑ i ∈ Finset.Icc 1 k,
          ((k + 1).choose i : 𝕜) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmid]
    ring
  rw [hterm]
  congr 1
  exact sum_range_eq_sum_Icc_of_zero d _ (by simp)

/-- Global $C^d(\mathbb{R})$ specialization of `simplicialDeriv_mul`. -/
theorem simplicialDeriv_mul_of_contDiff {d : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ d f) (hg : ContDiff ℝ d g) (x : ℝ) :
    simplicialDeriv d (fun y ↦ f y * g y) x =
      simplicialDeriv d f x * g x + f x * simplicialDeriv d g x +
        ∑ k ∈ Finset.Icc 1 (d - 1),
          (((d - 1).choose k : ℝ) / ((k + 1).factorial : ℝ)) * x ^ k *
            ∑ i ∈ Finset.Icc 1 k,
              ((k + 1).choose i : ℝ) * iteratedDeriv (k + 1 - i) f x * iteratedDeriv i g x :=
  simplicialDeriv_mul hf.contDiffAt hg.contDiffAt

end LeibnizGeneral

/-- Counterexample at $d = 2$, $f(y) = y$, $g(y) = 1$, $x = 1$ (with $f, g \in C^2(\mathbb{R})$)
showing that printing $f \mathrm{D}_{\mathrm{S}_d} f$ instead of $f \mathrm{D}_{\mathrm{S}_d} g$ in
the generalized Leibniz rule yields $2$ on the right-hand side whereas
$\mathrm{D}_{\mathrm{S}_2}(f g)(1) = 1$. -/
theorem simplicialDeriv_mul_source_typo_counterexample :
    simplicialDeriv 2 (fun y : ℝ ↦ y * 1) 1 ≠
      simplicialDeriv 2 (fun y : ℝ ↦ y) 1 * 1 +
        (1 : ℝ) * simplicialDeriv 2 (fun y : ℝ ↦ y) 1 +
        ∑ k ∈ Finset.Icc 1 (2 - 1),
          (((2 - 1).choose k : ℝ) / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ k *
            ∑ i ∈ Finset.Icc 1 k,
              ((k + 1).choose i : ℝ) *
                iteratedDeriv (k + 1 - i) (fun y : ℝ ↦ y) 1 *
                iteratedDeriv i (fun _ : ℝ ↦ (1 : ℝ)) 1 := by
  have hy : (fun y : ℝ ↦ y * 1) = fun y : ℝ ↦ y ^ 1 := by ext y; ring
  have hid : (fun y : ℝ ↦ y) = fun y : ℝ ↦ y ^ 1 := by ext y; ring
  rw [hy, hid, simplicialDeriv_pow (by omega : 1 ≤ 2) 1 1]
  simp only [simplicialNumber_one_right, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
    Finset.Icc_self, Finset.sum_singleton, iteratedDeriv_const]
  norm_num

section BivariateHoggattDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Simplicial $d$-polytopic derivative of the bivariate $d$-Hoggatt polynomial ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(x \oplus_d a)^{(n)} = \langle n \rangle_d (x \oplus_d a)^{(n - 1)}$
for all $n \in \mathbb{N}$ and $a, x \in \mathbb{K}$. -/
theorem simplicialDeriv_bivariateHoggattPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (a x : 𝕜) :
    simplicialDeriv d (fun y : 𝕜 ↦ bivariateHoggattPoly d n y a) x =
      (simplicialNumber d n : 𝕜) * bivariateHoggattPoly d (n - 1) x a := by
  cases n with
  | zero =>
    simp [simplicialNumber_zero_right hd]
  | succ m =>
    have hfun : (fun y : 𝕜 ↦ bivariateHoggattPoly d (m + 1) y a) =
        fun y : 𝕜 ↦ ∑ k ∈ Finset.range (m + 2),
          (algebraMap ℚ 𝕜 (hoggattBinom d (m + 1) k) * a ^ k) * y ^ (m + 1 - k) := by
      ext y
      rw [bivariateHoggattPoly_def]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcd : ∀ k ∈ Finset.range (m + 2),
        ContDiff 𝕜 d (fun y : 𝕜 ↦
          (algebraMap ℚ 𝕜 (hoggattBinom d (m + 1) k) * a ^ k) * y ^ (m + 1 - k)) :=
      fun _ _ ↦ by fun_prop
    rw [hfun, simplicialDeriv_sum _ hcd x, Finset.sum_range_succ, Nat.sub_self,
      simplicialDeriv_const_mul, simplicialDeriv_pow hd 0 x, simplicialNumber_zero_right hd,
      Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel, bivariateHoggattPoly_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    rw [simplicialDeriv_const_mul, simplicialDeriv_pow hd, show m + 1 - k - 1 = m - k by omega]
    have habs :
        algebraMap ℚ 𝕜 (hoggattBinom d (m + 1) k) * (simplicialNumber d (m + 1 - k) : 𝕜) =
          (simplicialNumber d (m + 1) : 𝕜) * algebraMap ℚ 𝕜 (hoggattBinom d m k) := by
      have hq := congrArg (algebraMap ℚ 𝕜) (hoggattBinom_mul_simplicialNumber (d := d) hkm)
      simpa only [map_mul, map_natCast, Nat.add_sub_cancel] using hq
    linear_combination a ^ k * x ^ (m - k) * habs

/-- Simplicial $d$-polytopic derivative of the univariate $d$-Hoggatt polynomial ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(1 \oplus_d x)^{(n)} = \langle n \rangle_d (1 \oplus_d x)^{(n - 1)}$. -/
theorem simplicialDeriv_hoggattPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : 𝕜) :
    simplicialDeriv d (fun y : 𝕜 ↦ hoggattPoly d n y) x =
      (simplicialNumber d n : 𝕜) * hoggattPoly d (n - 1) x := by
  have hfun : (fun y : 𝕜 ↦ hoggattPoly d n y) = fun y : 𝕜 ↦ bivariateHoggattPoly d n y 1 := by
    ext y; rw [hoggattPoly_def, bivariateHoggattPoly_symm]
  rw [hfun, simplicialDeriv_bivariateHoggattPoly hd, hoggattPoly_def, bivariateHoggattPoly_symm]

/-- Iterated simplicial $d$-polytopic derivative of the bivariate $d$-Hoggatt polynomial
($d \ge 1$) across all $k, n \in \mathbb{N}$. -/
theorem iterSimplicialDeriv_bivariateHoggattPoly {d : ℕ} (hd : 1 ≤ d) (k n : ℕ) (a x : 𝕜) :
    iterSimplicialDeriv d k (fun y : 𝕜 ↦ bivariateHoggattPoly d n y a) x =
      if k ≤ n then
        ((simplitorial d n : 𝕜) / (simplitorial d (n - k) : 𝕜)) *
          bivariateHoggattPoly d (n - k) x a
      else 0 := by
  induction k generalizing x with
  | zero =>
    have hne : (simplitorial d n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
    simp [div_self hne]
  | succ m ih =>
    rw [iterSimplicialDeriv_succ, _root_.funext ih]
    rcases le_or_gt (m + 1) n with hmn | hnm
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmn hc]
      have hm_le : m ≤ n := Nat.le_of_succ_le hmn
      have hfun :
          (fun x_1 : 𝕜 ↦
            if m ≤ n then
              ((simplitorial d n : 𝕜) / (simplitorial d (n - m) : 𝕜)) *
                bivariateHoggattPoly d (n - m) x_1 a
            else 0) =
          fun y : 𝕜 ↦
            ((simplitorial d n : 𝕜) / (simplitorial d (n - m) : 𝕜)) *
              bivariateHoggattPoly d (n - m) y a := by
        ext y; exact ite_eq_left_iff.mpr fun hc ↦ absurd hm_le hc
      rw [hfun, simplicialDeriv_const_mul, simplicialDeriv_bivariateHoggattPoly hd,
        show n - m - 1 = n - (m + 1) by omega]
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      have hsimp : (simplitorial d (n - m) : 𝕜) =
          (simplitorial d (n - (m + 1)) : 𝕜) * (simplicialNumber d (n - m) : 𝕜) := by
        conv_lhs => rw [hsub, simplitorial_succ, ← hsub]
        exact Nat.cast_mul _ _
      have hsn_ne : (simplicialNumber d (n - m) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplicialNumber_pos (by omega : 1 ≤ n - m)).ne'
      have hst_ne : (simplitorial d (n - (m + 1)) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplitorial_pos d (n - (m + 1))).ne'
      rw [hsimp]
      field_simp [hsn_ne, hst_ne]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le_of_lt hnm)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hnm) with hmeq | hlt
      · subst hmeq
        have hconst :
            (fun x_1 : 𝕜 ↦
              if n ≤ n then
                ((simplitorial d n : 𝕜) / (simplitorial d (n - n) : 𝕜)) *
                  bivariateHoggattPoly d (n - n) x_1 a
              else 0) =
            fun _ : 𝕜 ↦ (simplitorial d n : 𝕜) := by
          ext y; simp
        rw [hconst, simplicialDeriv_const]
      · have hzero :
            (fun x_1 : 𝕜 ↦
              if m ≤ n then
                ((simplitorial d n : 𝕜) / (simplitorial d (n - m) : 𝕜)) *
                  bivariateHoggattPoly d (n - m) x_1 a
              else 0) =
            fun _ : 𝕜 ↦ 0 := by
          ext y; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le_of_lt hlt)
        rw [hzero, simplicialDeriv_const]

end BivariateHoggattDeriv

end LeibnizAndHoggatt

end Papers.arxiv_2603_28940
