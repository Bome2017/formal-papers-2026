module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "A study of
   degenerate Bernoulli and Euler numbers via operators", arXiv:2608.12927,
   https://arxiv.org/abs/2608.12927. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.12927/README.md.
-/

public import Papers.arxiv_2608_12927.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Field
import Mathlib.Tactic.Ring

/-!
# Degenerate Differential Operators and Theorems 2.1 and 2.2

This module formalizes the operators $\left(x^{1-\lambda}\frac{d}{dx}\right)^n$,
$x^{n\lambda}\left(x^{1-\lambda}\frac{d}{dx}\right)^n$, and
$\left(x\frac{d}{dx}\right)_{n,\lambda}$ from Section 2 of Taekyun Kim and Dae san Kim, *A study
of degenerate Bernoulli and Euler numbers via operators* (`arXiv:2608.12927`), both as genuine
real-variable differential operators on smooth functions on $(0, \infty)$ and as formal power
series operators on $R\llbracket X \rrbracket$.

## Main declarations

- `degDiffOp`, `degEulerFallingOp`: the real-variable operators
  $x^{1-\lambda}\frac{d}{dx}$ and $\left(x\frac{d}{dx}\right)_{n,\lambda}$ on $\mathbb{R} \to
  \mathbb{R}$.
- `iterate_degDiffOp_eq_sum`, `iterate_degDiffOp_pow`, `theorem_2_1_real`: Eqs. (15)–(17)
  and Theorem 2.1 for $C^n$ real functions on $(0, \infty)$.
- `iterate_degDiffOp_succ_eq_sum`, `theorem_2_2_real`, `degStirlingSecond_recurrence_of_one_le`:
  Eqs. (18)–(19), Theorem 2.2, and the triangular recurrence for
  $\genfrac{\{}{\}}{0pt}{}{n+1}{l}_\lambda$ ($1 \le l$, in particular $1 \le l \le n$).
- `iteratedDeriv_comp_degenerateExp`: exact change-of-variables law
  $\left(\frac{d}{dz}\right)^n F(e_\lambda(z)) =
  \left(\left(u^{1-\lambda}\frac{d}{du}\right)^n F\right)(e_\lambda(z))$ for $1 + \lambda z > 0$,
  used in Eqs. (23) and (40).
- `thetaOp`, `degThetaFalling`, `coeff_degThetaFalling`, `theorem_2_1_powerSeries`,
  `theorem_2_2_powerSeries`: formal power series counterparts of Theorems 2.1 and 2.2 over any
  commutative ring $R$.

## Source correspondence

- Section 2 (`arXiv:2608.12927`):
  - Eqs. (1), (2), (6): `degDiffOp`, `degEulerFallingOp`,
    `degEulerFallingOp_eq_sum`, `thetaOp`, `degThetaFalling`.
  - Eqs. (15), (16), (17) & Theorem 2.1:
    `iterate_degDiffOp_pow`, `iterate_degDiffOp_eq_sum`, `theorem_2_1_real`,
    `theorem_2_1_powerSeries`.
  - Eqs. (18), (19) & Theorem 2.2:
    `iterate_degDiffOp_succ_eq_sum`, `theorem_2_2_real`, `degStirlingSecond_recurrence_of_one_le`,
    `theorem_2_2_powerSeries`.
  - Substitution rule in Eqs. (23) and (40): `iteratedDeriv_comp_degenerateExp`.
-/

public section

namespace Papers.arxiv_2608_12927

open Finset PowerSeries
open scoped Topology PowerSeries

/-! ### Real-variable differential operators -/

section RealOperators

/-- The first-order degenerate differential operator
$f \mapsto \left(x \mapsto x^{1 - \lambda} f'(x)\right)$ on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def degDiffOp (lam : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ x ^ (1 - lam) * deriv f x

/-- Unfolding identity for `degDiffOp`. -/
theorem degDiffOp_def (lam : ℝ) (f : ℝ → ℝ) :
    degDiffOp lam f = fun x ↦ x ^ (1 - lam) * deriv f x := by rfl

@[simp]
theorem degDiffOp_apply (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    degDiffOp lam f x = x ^ (1 - lam) * deriv f x := by rfl

/-- The degenerate falling Euler operator
$\left(x \frac{d}{dx}\right)_{n,\lambda} = \prod_{j=0}^{n-1} \left(x \frac{d}{dx} - j\lambda\right)$
acting on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def degEulerFallingOp (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x ↦
      x * deriv (degEulerFallingOp lam n f) x - (n : ℝ) * lam * degEulerFallingOp lam n f x

@[simp]
theorem degEulerFallingOp_zero (lam : ℝ) (f : ℝ → ℝ) :
    degEulerFallingOp lam 0 f = f := by rfl

/-- Successor recurrence for `degEulerFallingOp`. -/
theorem degEulerFallingOp_succ (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    degEulerFallingOp lam (n + 1) f x =
      x * deriv (degEulerFallingOp lam n f) x - (n : ℝ) * lam * degEulerFallingOp lam n f x := by
  rfl

/-- Local $C^{n-k}$-regularity of `iteratedDeriv k f` from `ContDiffAt ℝ n f x`. -/
private lemma contDiffAt_iteratedDeriv_of_le {n k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : k ≤ n) :
    ContDiffAt ℝ (n - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    have hpos : 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
    have hprev : ContDiffAt ℝ (m + 1 - k : ℕ) (iteratedDeriv k f) x := ih hf (by omega)
    have hle : ((m - k : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 1 - k : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : m - k + 1 ≤ m + 1 - k)
    have hderiv : ContDiffAt ℝ (m - k : ℕ) (deriv (iteratedDeriv k f)) x :=
      hprev.derivWithin hle
    rw [iteratedDeriv_succ]
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rwa [hsub]

/-- Differentiability of `iteratedDeriv l f` when `l < n` and `ContDiffAt ℝ n f x`. -/
private lemma hasDerivAt_iteratedDeriv_of_lt {n l : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hl : l < n) :
    HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f x) x := by
  have hcd := contDiffAt_iteratedDeriv_of_le hf (Nat.le_of_lt hl)
  have h1 : (1 : WithTop ℕ∞) ≤ ((n - l : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ n - l)
  have hdiff : DifferentiableAt ℝ (iteratedDeriv l f) x :=
    (hcd.of_le h1).differentiableAt one_ne_zero
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-- Product-rule step for $x^{1-\lambda} \frac{d}{dx}$ applied to a linear combination of
$x^{l - n\lambda} f^{(l)}(x)$. -/
private lemma hasDerivAt_degDiffOp_term (lam : ℝ) (n l : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ (n + 1) f x) (hl : l ≤ n) :
    HasDerivAt
      (fun y : ℝ ↦
        degStirlingSecond lam n l * y ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f y)
      (degStirlingSecond lam n l *
        ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) * iteratedDeriv l f x +
          x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ((l : ℝ) - (n : ℝ) * lam))
      (((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hf' : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f x) x :=
    hasDerivAt_iteratedDeriv_of_lt hf (Nat.lt_succ_of_le hl)
  have hmul := (hpow.mul hf').const_mul (degStirlingSecond lam n l)
  simpa [mul_assoc] using hmul

/-- Expansion of the $n$-fold degenerate differential operator for any $x > 0$ and $f$ of class
$C^n$ at $x$:
$$\left(x^{1-\lambda}\frac{d}{dx}\right)^n f(x) =
\sum_{l=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda x^{l - n\lambda} f^{(l)}(x).$$ -/
theorem iterate_degDiffOp_eq_sum (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ n f x) :
    ((degDiffOp lam)^[n] f) x =
      ∑ l ∈ Finset.range (n + 1),
        degStirlingSecond lam n l * x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', degDiffOp_apply]
    have hev_pos : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds hx
    have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 1) f y := hf.eventually (by simp)
    have hloc : (degDiffOp lam)^[n] f =ᶠ[𝓝 x]
        fun y ↦ ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * y ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f y := by
      filter_upwards [hev_pos, hev_cd] with y hy hfy
      exact ih hy (hfy.of_le (by exact_mod_cast Nat.le_succ n))
    have hsum_deriv : HasDerivAt
        (fun y ↦ ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * y ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f y)
        (∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l *
            ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) *
              iteratedDeriv l f x +
              x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x)) x :=
      HasDerivAt.fun_sum fun l hl ↦
        hasDerivAt_degDiffOp_term lam n l hx hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    rw [hloc.deriv_eq, hsum_deriv.deriv, Finset.mul_sum]
    have hsplit : ∀ l ∈ Finset.range (n + 1),
        x ^ (1 - lam) * (degStirlingSecond lam n l *
          ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) *
            iteratedDeriv l f x +
            x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x)) =
          degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) *
            x ^ ((l : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv l f x +
          degStirlingSecond lam n l *
            x ^ (((l + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv (l + 1) f x := by
      intro l _
      have hp1 : x ^ (1 - lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1) =
          x ^ ((l : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) := by
        rw [← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      have hp2 : x ^ (1 - lam) * x ^ ((l : ℝ) - (n : ℝ) * lam) =
          x ^ (((l + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) := by
        rw [← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      calc
        x ^ (1 - lam) * (degStirlingSecond lam n l *
            ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) *
              iteratedDeriv l f x +
              x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x))
          = degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) *
              (x ^ (1 - lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) * iteratedDeriv l f x +
            degStirlingSecond lam n l *
              (x ^ (1 - lam) * x ^ ((l : ℝ) - (n : ℝ) * lam)) * iteratedDeriv (l + 1) f x := by
            ring
        _ = _ := by rw [hp1, hp2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 :
        ∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) *
              x ^ ((l : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv l f x =
          ∑ l ∈ Finset.range (n + 2),
            degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) *
              x ^ ((l : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv l f x := by
      symm
      rw [Finset.sum_range_succ, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        ∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l *
              x ^ (((l + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv (l + 1) f x =
          ∑ l ∈ Finset.range (n + 2),
            (if l = 0 then 0 else degStirlingSecond lam n (l - 1)) *
              x ^ ((l : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv l f x := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    cases l with
    | zero =>
      cases n <;> simp
    | succ l =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [degStirlingSecond_succ_succ]
      push_cast
      ring

/-- Action of $\left(x^{1-\lambda}\frac{d}{dx}\right)^n$ on monomials $x^k$ for $x > 0$:
$$\left(x^{1-\lambda}\frac{d}{dx}\right)^n x^k = (k)_{n,\lambda} x^{k - n\lambda} =
\sum_{l=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda x^{l - n\lambda}
\left(\frac{d}{dx}\right)^l x^k.$$ -/
theorem iterate_degDiffOp_pow (lam : ℝ) (n k : ℕ) {x : ℝ} (hx : 0 < x) :
    ((degDiffOp lam)^[n] (fun t : ℝ ↦ t ^ k)) x =
        degenerateDescFactorial lam (k : ℝ) n * x ^ ((k : ℝ) - (n : ℝ) * lam) ∧
      ((degDiffOp lam)^[n] (fun t : ℝ ↦ t ^ k)) x =
        ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * x ^ ((l : ℝ) - (n : ℝ) * lam) *
            iteratedDeriv l (fun t : ℝ ↦ t ^ k) x := by
  have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ k) x := (contDiff_id.pow k).contDiffAt
  have h2 := iterate_degDiffOp_eq_sum lam n hx hcd
  refine ⟨?_, h2⟩
  rw [h2, degenerateDescFactorial_eq_sum_degStirlingSecond lam (k : ℝ) n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedDeriv_pow k l, degenerateDescFactorial_natCast_one_left]
  by_cases hlk : l ≤ k
  · have hpow : x ^ ((l : ℝ) - (n : ℝ) * lam) * x ^ (k - l) =
        x ^ ((k : ℝ) - (n : ℝ) * lam) := by
      rw [← Real.rpow_natCast x (k - l), ← Real.rpow_add hx]
      congr 1
      rw [Nat.cast_sub hlk]
      ring
    calc
      degStirlingSecond lam n l * x ^ ((l : ℝ) - (n : ℝ) * lam) *
          ((k.descFactorial l : ℝ) * x ^ (k - l))
        = degStirlingSecond lam n l * (k.descFactorial l : ℝ) *
            (x ^ ((l : ℝ) - (n : ℝ) * lam) * x ^ (k - l)) := by ring
      _ = degStirlingSecond lam n l * (k.descFactorial l : ℝ) *
            x ^ ((k : ℝ) - (n : ℝ) * lam) := by rw [hpow]
  · push Not at hlk
    rw [Nat.descFactorial_of_lt hlk, Nat.cast_zero]
    ring

/-- Normal-ordering expansion of the real-variable falling Euler operator:
$\left(x \frac{d}{dx}\right)_{n,\lambda} f(x) =
\sum_{l=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda x^l f^{(l)}(x)$. -/
theorem degEulerFallingOp_eq_sum (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) :
    degEulerFallingOp lam n f x =
      ∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * x ^ l * iteratedDeriv l f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [degEulerFallingOp_succ]
    have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 1) f y := hf.eventually (by simp)
    have hloc : degEulerFallingOp lam n f =ᶠ[𝓝 x]
        fun y ↦ ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * y ^ l * iteratedDeriv l f y := by
      filter_upwards [hev_cd] with y hfy
      exact ih (hfy.of_le (by exact_mod_cast Nat.le_succ n))
    have hsum_deriv : HasDerivAt
        (fun y ↦ ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * y ^ l * iteratedDeriv l f y)
        (∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l *
            (((l : ℝ) * x ^ (l - 1)) * iteratedDeriv l f x +
              x ^ l * iteratedDeriv (l + 1) f x)) x := by
      refine HasDerivAt.fun_sum fun l hl ↦ ?_
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ l) ((l : ℝ) * x ^ (l - 1)) x :=
        hasDerivAt_pow l x
      have hf' := hasDerivAt_iteratedDeriv_of_lt hf (Finset.mem_range.mp hl)
      simpa [mul_assoc] using (hpow.mul hf').const_mul (degStirlingSecond lam n l)
    rw [hloc.deriv_eq, hsum_deriv.deriv, ih (hf.of_le (by exact_mod_cast Nat.le_succ n)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ l ∈ Finset.range (n + 1),
        x * (degStirlingSecond lam n l *
            (((l : ℝ) * x ^ (l - 1)) * iteratedDeriv l f x +
              x ^ l * iteratedDeriv (l + 1) f x)) -
          (n : ℝ) * lam * (degStirlingSecond lam n l * x ^ l * iteratedDeriv l f x) =
          degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) * x ^ l * iteratedDeriv l f x +
            degStirlingSecond lam n l * x ^ (l + 1) * iteratedDeriv (l + 1) f x := by
      intro l _
      cases l with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, pow_zero, zero_add, one_mul, pow_one, mul_one]
        ring
      | succ l =>
        have hxp : x * x ^ l = x ^ (l + 1) := by ring
        have hxp2 : x * x ^ (l + 1) = x ^ (l + 2) := by ring
        simp only [Nat.add_sub_cancel]
        calc
          x * (degStirlingSecond lam n (l + 1) *
              ((((l + 1 : ℕ) : ℝ) * x ^ l) * iteratedDeriv (l + 1) f x +
                x ^ (l + 1) * iteratedDeriv (l + 2) f x)) -
            (n : ℝ) * lam *
              (degStirlingSecond lam n (l + 1) * x ^ (l + 1) * iteratedDeriv (l + 1) f x)
            = degStirlingSecond lam n (l + 1) * ((l + 1 : ℕ) : ℝ) * (x * x ^ l) *
                iteratedDeriv (l + 1) f x -
              (n : ℝ) * lam *
                (degStirlingSecond lam n (l + 1) * x ^ (l + 1) * iteratedDeriv (l + 1) f x) +
              degStirlingSecond lam n (l + 1) * (x * x ^ (l + 1)) * iteratedDeriv (l + 2) f x := by
              ring
          _ = _ := by
              rw [hxp, hxp2]
              ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 :
        ∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) * x ^ l *
              iteratedDeriv l f x =
          ∑ l ∈ Finset.range (n + 2),
            degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) * x ^ l *
              iteratedDeriv l f x := by
      symm
      rw [Finset.sum_range_succ, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        ∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l * x ^ (l + 1) * iteratedDeriv (l + 1) f x =
          ∑ l ∈ Finset.range (n + 2),
            (if l = 0 then 0 else degStirlingSecond lam n (l - 1)) * x ^ l *
              iteratedDeriv l f x := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    cases l with
    | zero => cases n <;> simp
    | succ l =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [degStirlingSecond_succ_succ]
      push_cast
      ring

/-- Real-variable operator expansion: for any integer $n \ge 0$, $x > 0$, and $f$ of class $C^n$
at $x$,
$$x^{n\lambda}\left(x^{1-\lambda}\frac{d}{dx}\right)^n f(x) =
\sum_{l=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda x^l f^{(l)}(x) =
\left(x\frac{d}{dx}\right)_{n,\lambda} f(x).$$ -/
theorem theorem_2_1_real (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ n f x) :
    x ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] f) x =
        ∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * x ^ l * iteratedDeriv l f x ∧
      ∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * x ^ l * iteratedDeriv l f x =
        degEulerFallingOp lam n f x := by
  refine ⟨?_, (degEulerFallingOp_eq_sum lam n hf).symm⟩
  rw [iterate_degDiffOp_eq_sum lam n hx hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow : x ^ ((n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam) = x ^ l := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_natCast]
  calc
    x ^ ((n : ℝ) * lam) *
        (degStirlingSecond lam n l * x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f x)
      = degStirlingSecond lam n l *
          (x ^ ((n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam)) * iteratedDeriv l f x := by ring
    _ = degStirlingSecond lam n l * x ^ l * iteratedDeriv l f x := by rw [hpow]

/-- One-step differentiation of the $n$-fold operator expansion by $x^{1-\lambda}\frac{d}{dx}$,
rescaled by $x^{(n+1)\lambda}$. -/
theorem iterate_degDiffOp_succ_eq_sum (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ (n + 1) f x) :
    x ^ (((n + 1 : ℕ) : ℝ) * lam) * ((degDiffOp lam)^[n + 1] f) x =
      ∑ l ∈ Finset.range (n + 2),
        (degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) +
          if l = 0 then 0 else degStirlingSecond lam n (l - 1)) *
          x ^ l * iteratedDeriv l f x := by
  rw [Function.iterate_succ_apply', degDiffOp_apply]
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds hx
  have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 1) f y := hf.eventually (by simp)
  have hloc : (degDiffOp lam)^[n] f =ᶠ[𝓝 x]
      fun y ↦ ∑ l ∈ Finset.range (n + 1),
        degStirlingSecond lam n l * y ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f y := by
    filter_upwards [hev_pos, hev_cd] with y hy hfy
    exact iterate_degDiffOp_eq_sum lam n hy (hfy.of_le (by exact_mod_cast Nat.le_succ n))
  have hsum_deriv : HasDerivAt
      (fun y ↦ ∑ l ∈ Finset.range (n + 1),
        degStirlingSecond lam n l * y ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv l f y)
      (∑ l ∈ Finset.range (n + 1),
        degStirlingSecond lam n l *
          ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) *
            iteratedDeriv l f x +
            x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x)) x :=
    HasDerivAt.fun_sum fun l hl ↦
      hasDerivAt_degDiffOp_term lam n l hx hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  rw [hloc.deriv_eq, hsum_deriv.deriv, ← mul_assoc, ← Real.rpow_add hx, Finset.mul_sum]
  have hsplit : ∀ l ∈ Finset.range (n + 1),
      x ^ ((((n + 1 : ℕ) : ℝ) * lam) + (1 - lam)) * (degStirlingSecond lam n l *
        ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) *
          iteratedDeriv l f x +
          x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x)) =
        degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) * x ^ l * iteratedDeriv l f x +
          degStirlingSecond lam n l * x ^ (l + 1) * iteratedDeriv (l + 1) f x := by
    intro l _
    have hp1 : x ^ ((((n + 1 : ℕ) : ℝ) * lam) + (1 - lam)) *
        x ^ ((l : ℝ) - (n : ℝ) * lam - 1) = x ^ l := by
      rw [← Real.rpow_add hx, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have hp2 : x ^ ((((n + 1 : ℕ) : ℝ) * lam) + (1 - lam)) *
        x ^ ((l : ℝ) - (n : ℝ) * lam) = x ^ (l + 1) := by
      rw [← Real.rpow_add hx, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    calc
      x ^ ((((n + 1 : ℕ) : ℝ) * lam) + (1 - lam)) * (degStirlingSecond lam n l *
          ((((l : ℝ) - (n : ℝ) * lam) * x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) *
            iteratedDeriv l f x +
            x ^ ((l : ℝ) - (n : ℝ) * lam) * iteratedDeriv (l + 1) f x))
        = degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) *
            (x ^ ((((n + 1 : ℕ) : ℝ) * lam) + (1 - lam)) *
              x ^ ((l : ℝ) - (n : ℝ) * lam - 1)) * iteratedDeriv l f x +
          degStirlingSecond lam n l *
            (x ^ ((((n + 1 : ℕ) : ℝ) * lam) + (1 - lam)) *
              x ^ ((l : ℝ) - (n : ℝ) * lam)) * iteratedDeriv (l + 1) f x := by ring
      _ = _ := by rw [hp1, hp2]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hsum1 :
      ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) * x ^ l * iteratedDeriv l f x =
        ∑ l ∈ Finset.range (n + 2),
          degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) * x ^ l * iteratedDeriv l f x := by
    symm
    rw [Finset.sum_range_succ, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
    simp
  have hsum2 :
      ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * x ^ (l + 1) * iteratedDeriv (l + 1) f x =
        ∑ l ∈ Finset.range (n + 2),
          (if l = 0 then 0 else degStirlingSecond lam n (l - 1)) * x ^ l *
            iteratedDeriv l f x := by
    symm
    rw [Finset.sum_range_succ']
    simp
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Real-variable operator recurrence identity: for any integer $n \ge 0$, $x > 0$, and $f$ of
class $C^{n+1}$ at $x$,
$$\sum_{l=0}^{n+1} \genfrac{\{}{\}}{0pt}{}{n+1}{l}_\lambda x^l f^{(l)}(x) =
\sum_{l=0}^{n+1} \left(\genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda (l - n\lambda) +
\genfrac{\{}{\}}{0pt}{}{n}{l-1}_\lambda\right) x^l f^{(l)}(x),$$
where the $l = 0$ boundary term $\genfrac{\{}{\}}{0pt}{}{n}{-1}_\lambda$ is $0$. -/
theorem theorem_2_2_real (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ (n + 1) f x) :
    ∑ l ∈ Finset.range (n + 2),
        degStirlingSecond lam (n + 1) l * x ^ l * iteratedDeriv l f x =
      ∑ l ∈ Finset.range (n + 2),
        (degStirlingSecond lam n l * ((l : ℝ) - (n : ℝ) * lam) +
          if l = 0 then 0 else degStirlingSecond lam n (l - 1)) *
          x ^ l * iteratedDeriv l f x := by
  rw [← (theorem_2_1_real lam (n + 1) hx hf).1, iterate_degDiffOp_succ_eq_sum lam n hx hf]

/-- Triangular recurrence for degenerate Stirling numbers of the second kind: for $1 \le l$ over
any commutative ring $R$,
$\genfrac{\{}{\}}{0pt}{}{n+1}{l}_\lambda =
\genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda (l - n\lambda) + \genfrac{\{}{\}}{0pt}{}{n}{l-1}_\lambda$. -/
theorem degStirlingSecond_recurrence_of_one_le {R : Type*} [CommRing R] (lam : R) {n l : ℕ}
    (hl1 : 1 ≤ l) :
    degStirlingSecond lam (n + 1) l =
      degStirlingSecond lam n l * ((l : R) - (n : R) * lam) + degStirlingSecond lam n (l - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
  rw [degStirlingSecond_succ_succ, Nat.add_sub_cancel]
  push_cast
  ring

/-- Regularity preservation for `degDiffOp`: if $F$ is $C^{n+1}$ at $u > 0$, then
`degDiffOp lam F` is $C^n$ at $u$. -/
private lemma contDiffAt_degDiffOp {lam u : ℝ} {n : ℕ} {F : ℝ → ℝ}
    (hu : 0 < u) (hF : ContDiffAt ℝ (n + 1) F u) :
    ContDiffAt ℝ n (degDiffOp lam F) u := by
  have hrpow : ContDiffAt ℝ n (fun y : ℝ ↦ y ^ (1 - lam)) u :=
    Real.contDiffAt_rpow_const_of_ne (ne_of_gt hu)
  have hderiv : ContDiffAt ℝ n (deriv F) u := hF.derivWithin le_rfl
  exact hrpow.mul hderiv

/-- Change-of-variables operator identity along $u = e_\lambda(z)$: on $\{1 + \lambda z > 0\}$ and
for any $F$ of class $C^n$ at $e_\lambda(z)$,
$$\left(\frac{d}{dz}\right)^n \bigl(F(e_\lambda(z))\bigr) =
\left(\left(u^{1-\lambda}\frac{d}{du}\right)^n F\right)(e_\lambda(z)).$$ -/
theorem iteratedDeriv_comp_degenerateExp (lam : ℝ) (n : ℕ) {F : ℝ → ℝ} {z : ℝ}
    (hpos : 0 < 1 + lam * z) (hF : ContDiffAt ℝ n F (Real.degenerateExp lam 1 z)) :
    iteratedDeriv n (fun w ↦ F (Real.degenerateExp lam 1 w)) z =
      ((degDiffOp lam)^[n] F) (Real.degenerateExp lam 1 z) := by
  induction n generalizing F z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hev_pos : ∀ᶠ w in 𝓝 z, 0 < 1 + lam * w := by
      have hc : Continuous (fun w : ℝ ↦ 1 + lam * w) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact (hc.tendsto z).eventually (Ioi_mem_nhds hpos)
    have hcont_u : ContinuousAt (Real.degenerateExp lam 1) z :=
      (contDiffAt_degenerateExp 0 hpos).continuousAt
    have hev_F : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ (n + 1) F (Real.degenerateExp lam 1 w) :=
      hcont_u.eventually (hF.eventually (by simp))
    have hloc : deriv (fun w ↦ F (Real.degenerateExp lam 1 w)) =ᶠ[𝓝 z]
        fun w ↦ degDiffOp lam F (Real.degenerateExp lam 1 w) := by
      filter_upwards [hev_pos, hev_F] with w hw hFw
      have hdiffF : DifferentiableAt ℝ F (Real.degenerateExp lam 1 w) :=
        hFw.differentiableAt (by simp)
      have hdu := hasDerivAt_degenerateExp (lam := lam) (x := 1) hw
      have hcomp := hdiffF.hasDerivAt.comp w hdu
      change deriv (F ∘ Real.degenerateExp lam 1) w = _
      rw [hcomp.deriv, degDiffOp_apply, one_mul]
      have hpow : Real.degenerateExp lam (1 - lam) w =
          (Real.degenerateExp lam 1 w) ^ (1 - lam) := by
        by_cases hlam : lam = 0
        · subst hlam
          simp
        · rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
            ← Real.rpow_mul (le_of_lt hw)]
          congr 1
          ring
      rw [hpow, mul_comm]
    rw [hloc.iteratedDeriv_eq]
    exact ih hpos (contDiffAt_degDiffOp (degenerateExp_pos hpos) hF)

end RealOperators

/-! ### Formal power series operators -/

section PowerSeriesOperators

variable {R : Type*} [CommRing R]

/-- The Euler homogeneity operator $\theta = X \frac{d}{dX}$ on $R\llbracket X \rrbracket$. -/
noncomputable def thetaOp : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := (PowerSeries.X : R⟦X⟧) * PowerSeries.derivative f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' r f := by
    simp only [RingHom.id_apply]
    have hsmul : PowerSeries.derivative (r • f) = r • PowerSeries.derivative f :=
      PowerSeries.derivative.map_smul r f
    rw [hsmul, Algebra.mul_smul_comm]

/-- Unfolding identity for `thetaOp`. -/
theorem thetaOp_def (f : R⟦X⟧) : thetaOp f = (PowerSeries.X : R⟦X⟧) * PowerSeries.derivative f := by
  rfl

@[simp]
theorem coeff_thetaOp (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (thetaOp f) = (k : R) * PowerSeries.coeff k f := by
  rw [thetaOp_def]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast
    rfl

/-- The formal degenerate falling Euler operator
$\left(X \frac{d}{dX}\right)_{n,\lambda} = \prod_{j=0}^{n-1} (\theta - j\lambda\,\mathrm{id})$
on $R\llbracket X \rrbracket$. -/
noncomputable def degThetaFalling (lam : R) : ℕ → R⟦X⟧ →ₗ[R] R⟦X⟧
  | 0 => LinearMap.id
  | n + 1 =>
      LinearMap.comp (thetaOp - ((n : R) * lam) • LinearMap.id) (degThetaFalling lam n)

@[simp]
theorem degThetaFalling_zero (lam : R) (f : R⟦X⟧) : degThetaFalling lam 0 f = f := by rfl

/-- Successor recurrence for `degThetaFalling`. -/
theorem degThetaFalling_succ (lam : R) (n : ℕ) (f : R⟦X⟧) :
    degThetaFalling lam (n + 1) f =
      thetaOp (degThetaFalling lam n f) - ((n : R) * lam) • degThetaFalling lam n f := by
  simp [degThetaFalling]

/-- Coefficient evaluation of `degThetaFalling`:
$[X^k] \left(X \frac{d}{dX}\right)_{n,\lambda} f = (k)_{n,\lambda} [X^k] f$. -/
@[simp]
theorem coeff_degThetaFalling (lam : R) (n k : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff k (degThetaFalling lam n f) =
      degenerateDescFactorial lam (k : R) n * PowerSeries.coeff k f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degThetaFalling_succ, map_sub, coeff_thetaOp, PowerSeries.coeff_smul, smul_eq_mul, ih,
      degenerateDescFactorial_succ]
    ring

/-- Coefficient evaluation of $X^l (d/dX)^l f$:
$[X^k] \left(X^l \left(\frac{d}{dX}\right)^l f\right) = (k)_l [X^k] f$. -/
private lemma coeff_X_pow_mul_iterate_derivative (l k : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ l * (PowerSeries.derivative^[l] f)) =
      degenerateDescFactorial (1 : R) (k : R) l * PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_X_pow_mul', degenerateDescFactorial_natCast_one_left]
  split_ifs with hlk
  · rw [PowerSeries.coeff_iterate_derivative, Nat.sub_add_cancel hlk]
    have hfac : (k - l + 1).ascFactorial l = k.descFactorial l := by
      have h1 := Nat.add_descFactorial_eq_ascFactorial (k - l) l
      rw [Nat.sub_add_cancel hlk] at h1
      exact h1.symm
    rw [hfac]
  · push Not at hlk
    rw [Nat.descFactorial_of_lt hlk, Nat.cast_zero, zero_mul]

/-- Formal power series operator expansion over any commutative ring $R$:
$$\left(X \frac{d}{dX}\right)_{n,\lambda} f =
\sum_{l=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda X^l \left(\frac{d}{dX}\right)^l f.$$ -/
theorem theorem_2_1_powerSeries (lam : R) (n : ℕ) (f : R⟦X⟧) :
    degThetaFalling lam n f =
      ∑ l ∈ Finset.range (n + 1),
        degStirlingSecond lam n l •
          ((PowerSeries.X : R⟦X⟧) ^ l * (PowerSeries.derivative^[l] f)) := by
  ext k
  rw [coeff_degThetaFalling, map_sum,
    degenerateDescFactorial_eq_sum_degStirlingSecond lam (k : R) n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_X_pow_mul_iterate_derivative, mul_assoc]

/-- Formal power series operator recurrence identity over any commutative ring $R$: for any
$n \ge 0$ and $f \in R\llbracket X \rrbracket$,
$$\sum_{l=0}^{n+1} \genfrac{\{}{\}}{0pt}{}{n+1}{l}_\lambda X^l \left(\frac{d}{dX}\right)^l f =
\sum_{l=0}^{n+1} \left(\genfrac{\{}{\}}{0pt}{}{n}{l}_\lambda (l - n\lambda) +
\genfrac{\{}{\}}{0pt}{}{n}{l-1}_\lambda\right) X^l \left(\frac{d}{dX}\right)^l f.$$ -/
theorem theorem_2_2_powerSeries (lam : R) (n : ℕ) (f : R⟦X⟧) :
    ∑ l ∈ Finset.range (n + 2),
        degStirlingSecond lam (n + 1) l •
          ((PowerSeries.X : R⟦X⟧) ^ l * (PowerSeries.derivative^[l] f)) =
      ∑ l ∈ Finset.range (n + 2),
        (degStirlingSecond lam n l * ((l : R) - (n : R) * lam) +
          if l = 0 then 0 else degStirlingSecond lam n (l - 1)) •
          ((PowerSeries.X : R⟦X⟧) ^ l * (PowerSeries.derivative^[l] f)) := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases l with
  | zero => cases n <;> simp
  | succ l =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [degStirlingSecond_succ_succ]
    congr 1
    push_cast
    ring

end PowerSeriesOperators

end Papers.arxiv_2608_12927
