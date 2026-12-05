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

public import Papers.arxiv_2607_14961.MainTheorems

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exemplary Computations, Interdependence Inequalities, and Benchmarks

This module formalizes Section 5 of Stumpenhusen (`arXiv:2607.14961`), together with the
counterexample for Proposition 4.3(a) and joint non-vacuity checks on $\sigma_1$:

1. **Section 5.1 (`Some examples`)**: closed-form polynomial formulas for $a_n^g(n - 1)$ and
   $a_n^g(n - 2)$ for a general normalised arithmetic function $g$, specialized to the
   Dirichlet identity $e = 1$, the constant function $E = \zeta$, the power functions
   $I_\ell = \mathrm{pow}\ \ell$, and the divisor-sum functions $\sigma_\ell = \sigma\ \ell$.
2. **Section 5.2 (`Interdependence`)**: the four-term inequality
   $f_{n-1}(k-1) f_{n-1}(k+1) f_{n+1}(k-1) f_{n+1}(k+1) \le f_{n-1}(k)^2 f_{n+1}(k)^2 \le f_n(k)^4$
   and the deduction of skew log-concavity from vertical log-concavity, horizontal
   log-concavity at $n \pm 1$, and anti-skew log-convexity $f_n(k)^2 \le f_{n-1}(k+1) f_{n+1}(k-1)$.
3. **Errata & non-vacuity witnesses**:
   - `errata_prop_4_3_a_counterexample`: for $g = 1 + \delta_3$ ($\kappa = 3$), $a_n^g(n - 1) = 0$
     for all $n \ge 1$, so $\deg c_1^g = 0 < 1 = 1 + \lfloor 1/2 \rfloor$.
   - `nonvacuity_sigma_one_dArcais`: joint instantiation of `general_logConcavity` and
     `skewLogConcavity_all_nonneg` on the classical divisor-sum function $\sigma_1$
     (Nekrasov–Okounkov / Dedekind $\eta$-power case).

## Main declarations

- `dArcaisRenormCoeff_sub_one`, `dArcaisRenormCoeff_sub_two`: closed forms of $a_n^g(n - 1)$
  and $a_n^g(n - 2)$ for general normalised $g$.
- `dArcaisRenormCoeff_one_sub_eq_zero`, `dArcaisRenormCoeff_zeta_sub_one`,
  `dArcaisRenormCoeff_zeta_sub_two`, `dArcaisRenormCoeff_pow_sub_one`,
  `dArcaisRenormCoeff_pow_sub_two`, `dArcaisRenormCoeff_sigma_sub_one`,
  `dArcaisRenormCoeff_sigma_sub_two`: specializations matching the Section 5.1 table.
- `four_term_logConcave_ineq`, `isSkewLogConcaveAt_of_vert_horiz_antiSkew`: Section 5.2
  interdependence inequalities.
- `errata_prop_4_3_a_counterexample`, `nonvacuity_sigma_one_dArcais`: errata witness and
  non-degenerate domain benchmark.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.14961`):

- Section 5.1 (table of $a_n^g(n)$, $a_n^g(n - 1)$, $a_n^g(n - 2)$):
  `dArcaisRenormCoeff_sub_one`, `dArcaisRenormCoeff_sub_two`, and the `one`/`zeta`/`pow`/`sigma`
  specializations.
- Section 5.2 (`Interdependence`): `four_term_logConcave_ineq`,
  `isSkewLogConcaveAt_of_vert_horiz_antiSkew`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14961

open ArithmeticFunction Finset Nat Polynomial

/-! ### Section 5.1: Closed forms of $a_n^g(n - 1)$ and $a_n^g(n - 2)$ -/

section Section5Examples

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Section 5.1 table (row 1, column 2): for any normalised $g$ and $n \ge 1$,
$a_n^g(n - 1) = \frac{g(2)(n - 1)n}{2}$. -/
theorem dArcaisRenormCoeff_sub_one {g : ArithmeticFunction R} (hg : IsNormalised g)
    {n : ℕ} (hn : 1 ≤ n) :
    dArcaisRenormCoeff g n (n - 1) = g 2 * ((n - 1 : ℕ) : R) * (n : R) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hdiff := dArcaisRenormCoeff_sub_diff hg 0 (m + 1 + 1) (by omega)
    have hicc : Finset.Icc 2 (0 + 2) = {2} := by decide
    rw [hicc, Finset.sum_singleton] at hdiff
    have hpred : m + 1 + 1 - 1 = m + 1 := by omega
    have hsub2 : m + 1 + 1 - 2 = m := by omega
    have hsub0 : m - (0 + 2 - 2) = m := by omega
    have hdesc : (((m + 1).descFactorial (2 - 1) : ℕ) : R) = ((m + 1 : ℕ) : R) := by
      simp
    rw [hpred, hsub2, hsub0, hdesc, dArcaisRenormCoeff_self hg, ih (by omega)] at hdiff
    have hpred' : m + 1 - 1 = m := by omega
    rw [hpred'] at hdiff
    push_cast at hdiff ⊢
    calc
      dArcaisRenormCoeff g (m + 1 + 1) (m + 1)
          = (dArcaisRenormCoeff g (m + 1 + 1) (m + 1) -
              g 2 * (m : R) * ((m : R) + 1) / 2) +
            g 2 * (m : R) * ((m : R) + 1) / 2 := by ring
      _ = g 2 * ((m : R) + 1) * 1 + g 2 * (m : R) * ((m : R) + 1) / 2 := by rw [hdiff]
      _ = g 2 * ((m : R) + 1) * ((m : R) + 1 + 1) / 2 := by ring

/-- Section 5.1 table (row 1, column 3): for any normalised $g$ and $n \ge 2$,
$a_n^g(n - 2) = \frac{(n - 2)(n - 1)n\bigl(3 g(2)^2 (n - 3) + 8 g(3)\bigr)}{24}$. -/
theorem dArcaisRenormCoeff_sub_two {g : ArithmeticFunction R} (hg : IsNormalised g)
    {n : ℕ} (hn : 2 ≤ n) :
    dArcaisRenormCoeff g n (n - 2) =
      ((n - 2 : ℕ) : R) * ((n - 1 : ℕ) : R) * (n : R) *
        (3 * g 2 ^ 2 * (((n - 3 : ℕ) : R)) + 8 * g 3) / 24 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hdiff := dArcaisRenormCoeff_sub_diff hg 1 (m + 1 + 2) (by omega)
    have hicc : Finset.Icc 2 (1 + 2) = {2, 3} := by decide
    rw [hicc, Finset.sum_pair (by decide)] at hdiff
    have hpred : m + 1 + 2 - 1 = m + 2 := by omega
    have hsub2 : m + 1 + 2 - 2 = m + 1 := by omega
    have hsub3 : m + 1 + 2 - 3 = m := by omega
    have hk2 : 1 + 2 - 2 = 1 := by omega
    have hk3 : 1 + 2 - 3 = 0 := by omega
    have hdesc2 : (((m + 2).descFactorial (2 - 1) : ℕ) : R) = ((m + 2 : ℕ) : R) := by
      simp
    have hdesc3 : (((m + 2).descFactorial (3 - 1) : ℕ) : R) =
        ((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R) := by
      have h21 : 3 - 1 = 2 := by omega
      rw [h21, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, mul_comm]
    have hm0 : m - 0 = m := Nat.sub_zero m
    rw [hpred, hsub2, hsub3, hk2, hk3, hm0, hdesc2, hdesc3, dArcaisRenormCoeff_self hg,
      dArcaisRenormCoeff_sub_one hg (by omega : 1 ≤ m + 1), ih (by omega)] at hdiff
    have hs1 : m + 1 + 2 - 2 = m + 1 := by omega
    have hs2 : m + 1 + 2 - 1 = m + 2 := by omega
    have hs3 : m + 1 + 2 - 3 = m := by omega
    have hs4 : m + 2 - 2 = m := by omega
    have hs5 : m + 2 - 1 = m + 1 := by omega
    have hs6 : m + 2 - 3 = m - 1 := by omega
    have hs7 : m + 1 - 1 = m := by omega
    rw [hs1, hs2, hs3]
    rw [hs4, hs5, hs6, hs7] at hdiff
    cases m with
    | zero =>
      simp only [Nat.zero_sub, Nat.cast_zero, zero_add] at hdiff ⊢
      push_cast at hdiff ⊢
      linear_combination hdiff
    | succ r =>
      have hr : r + 1 - 1 = r := by omega
      rw [hr] at hdiff
      push_cast at hdiff ⊢
      calc
        dArcaisRenormCoeff g (r + 1 + 1 + 2) (r + 1 + 1)
            = (dArcaisRenormCoeff g (r + 1 + 1 + 2) (r + 1 + 1) -
                ((r : R) + 1) * ((r : R) + 1 + 1) * ((r : R) + 1 + 2) *
                  (3 * g 2 ^ 2 * (r : R) + 8 * g 3) / 24) +
              ((r : R) + 1) * ((r : R) + 1 + 1) * ((r : R) + 1 + 2) *
                (3 * g 2 ^ 2 * (r : R) + 8 * g 3) / 24 := by ring
        _ = (g 2 * ((r : R) + 1 + 2) * (g 2 * ((r : R) + 1) * ((r : R) + 1 + 1) / 2) +
              g 3 * (((r : R) + 1 + 2) * ((r : R) + 1 + 1)) * 1) +
            ((r : R) + 1) * ((r : R) + 1 + 1) * ((r : R) + 1 + 2) *
              (3 * g 2 ^ 2 * (r : R) + 8 * g 3) / 24 := by rw [hdiff]
        _ = ((r : R) + 1 + 1) * ((r : R) + 1 + 2) * ((r : R) + 1 + 1 + 2) *
              (3 * g 2 ^ 2 * ((r : R) + 1) + 8 * g 3) / 24 := by ring

/-- Section 5.1 table (row 2): for $g = e = 1$, $a_n^e(n - k) = 0$ for all $1 \le k \le n$. -/
theorem dArcaisRenormCoeff_one_sub_eq_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    dArcaisRenormCoeff (1 : ArithmeticFunction R) n (n - k) = 0 := by
  have hg1 : IsNormalised (1 : ArithmeticFunction R) := isNormalised_one
  have hg0 : ∀ m ≥ 2, (1 : ArithmeticFunction R) m = 0 := by
    intro m hm
    rw [ArithmeticFunction.one_apply]
    exact ite_eq_right_iff.mpr (fun h ↦ by omega)
  rw [dArcaisRenormCoeff_sub_eq_of_eq_zero hg1 hg0 hkn]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Section 5.1 table (row 3, column 2): for $g = E = \zeta$ and $n \ge 1$,
$a_n^E(n - 1) = \frac{(n - 1)n}{2}$. -/
theorem dArcaisRenormCoeff_zeta_sub_one {n : ℕ} (hn : 1 ≤ n) :
    dArcaisRenormCoeff (ArithmeticFunction.zeta : ArithmeticFunction R) n (n - 1) =
      ((n - 1 : ℕ) : R) * (n : R) / 2 := by
  rw [dArcaisRenormCoeff_sub_one isNormalised_zeta hn]
  simp [ArithmeticFunction.zeta_apply]

/-- Section 5.1 table (row 3, column 3): for $g = E = \zeta$ and $n \ge 2$,
$a_n^E(n - 2) = \frac{(n - 2)(n - 1)n(3 n - 1)}{24}$. -/
theorem dArcaisRenormCoeff_zeta_sub_two {n : ℕ} (hn : 2 ≤ n) :
    dArcaisRenormCoeff (ArithmeticFunction.zeta : ArithmeticFunction R) n (n - 2) =
      ((n - 2 : ℕ) : R) * ((n - 1 : ℕ) : R) * (n : R) * (3 * (n : R) - 1) / 24 := by
  rw [dArcaisRenormCoeff_sub_two isNormalised_zeta hn]
  have hζ2 : (ArithmeticFunction.zeta : ArithmeticFunction R) 2 = 1 := by
    simp [ArithmeticFunction.zeta_apply]
  have hζ3 : (ArithmeticFunction.zeta : ArithmeticFunction R) 3 = 1 := by
    simp [ArithmeticFunction.zeta_apply]
  rw [hζ2, hζ3]
  cases h : n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero => simp
      | succ s =>
        have hsub : s + 1 + 1 + 1 - 3 = s := by omega
        rw [hsub]
        push_cast
        ring

/-- Section 5.1 table (row 4, column 2): for $g = I_\ell = \mathrm{pow}\ \ell$ ($\ell \ge 1$) and
$n \ge 1$, $a_n^{I_\ell}(n - 1) = 2^{\ell - 1} (n - 1) n$. -/
theorem dArcaisRenormCoeff_pow_sub_one {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    dArcaisRenormCoeff (ArithmeticFunction.pow ℓ : ArithmeticFunction R) n (n - 1) =
      (2 : R) ^ (ℓ - 1) * ((n - 1 : ℕ) : R) * (n : R) := by
  have hnorm : IsNormalised (ArithmeticFunction.pow ℓ : ArithmeticFunction R) := by
    simp [isNormalised_iff]
  rw [dArcaisRenormCoeff_sub_one hnorm hn]
  have hp2 : (ArithmeticFunction.pow ℓ : ArithmeticFunction R) 2 = (2 : R) ^ ℓ := by
    simp [ArithmeticFunction.pow_apply]
  have h2pow : (2 : R) ^ ℓ = 2 * (2 : R) ^ (ℓ - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    simp [_root_.pow_succ']
  rw [hp2, h2pow]
  ring

/-- Section 5.1 table (row 4, column 3): for $g = I_\ell = \mathrm{pow}\ \ell$ ($\ell \ge 2$) and
$n \ge 2$,
$a_n^{I_\ell}(n - 2) = (n - 2)(n - 1)n\bigl(2^{2\ell - 3}(n - 3) + 3^{\ell - 1}\bigr)$. -/
theorem dArcaisRenormCoeff_pow_sub_two {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    dArcaisRenormCoeff (ArithmeticFunction.pow ℓ : ArithmeticFunction R) n (n - 2) =
      ((n - 2 : ℕ) : R) * ((n - 1 : ℕ) : R) * (n : R) *
        ((2 : R) ^ (2 * ℓ - 3) * (((n - 3 : ℕ) : R)) + (3 : R) ^ (ℓ - 1)) := by
  have hnorm : IsNormalised (ArithmeticFunction.pow ℓ : ArithmeticFunction R) := by
    simp [isNormalised_iff]
  rw [dArcaisRenormCoeff_sub_two hnorm hn]
  have hp2 : (ArithmeticFunction.pow ℓ : ArithmeticFunction R) 2 = (2 : R) ^ ℓ := by
    simp [ArithmeticFunction.pow_apply]
  have hp3 : (ArithmeticFunction.pow ℓ : ArithmeticFunction R) 3 = (3 : R) ^ ℓ := by
    simp [ArithmeticFunction.pow_apply]
  have h2pow : ((2 : R) ^ ℓ) ^ 2 = 8 * (2 : R) ^ (2 * ℓ - 3) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have h1 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    rw [h1]
    have h2 : ((2 : R) ^ (m + 2)) ^ 2 = (2 : R) ^ (2 * m + 4) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [h2]
    have h3 : (2 : R) ^ (2 * m + 4) = 8 * (2 : R) ^ (2 * m + 1) := by
      have h4 : 2 * m + 4 = (2 * m + 1) + 3 := by omega
      rw [h4, pow_add]
      norm_num
      ring
    exact h3
  have h3pow : (3 : R) ^ ℓ = 3 * (3 : R) ^ (ℓ - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ ℓ)
    simp [_root_.pow_succ']
  rw [hp2, hp3, h2pow, h3pow]
  ring

/-- Section 5.1 table (row 5, column 2): for $g = \sigma_\ell$ and $n \ge 1$,
$a_n^{\sigma_\ell}(n - 1) = \frac{(2^\ell + 1)(n - 1)n}{2}$. -/
theorem dArcaisRenormCoeff_sigma_sub_one (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dArcaisRenormCoeff (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) n (n - 1) =
      ((2 : R) ^ ℓ + 1) * ((n - 1 : ℕ) : R) * (n : R) / 2 := by
  have hnorm : IsNormalised (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) := by
    simp [isNormalised_iff]
  rw [dArcaisRenormCoeff_sub_one hnorm hn]
  have hdiv2 : Nat.divisors 2 = {1, 2} := by decide
  have hs2 : (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) 2 = (2 : R) ^ ℓ + 1 := by
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply, hdiv2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    push_cast
    ring
  rw [hs2]

/-- Section 5.1 table (row 5, column 3): for $g = \sigma_\ell$ and $n \ge 2$,
$a_n^{\sigma_\ell}(n - 2) =
\frac{(n - 2)(n - 1)n\bigl(3(2^\ell + 1)^2(n - 3) + 8(3^\ell + 1)\bigr)}{24}$. -/
theorem dArcaisRenormCoeff_sigma_sub_two (ℓ : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    dArcaisRenormCoeff (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) n (n - 2) =
      ((n - 2 : ℕ) : R) * ((n - 1 : ℕ) : R) * (n : R) *
        (3 * ((2 : R) ^ ℓ + 1) ^ 2 * (((n - 3 : ℕ) : R)) + 8 * ((3 : R) ^ ℓ + 1)) / 24 := by
  have hnorm : IsNormalised (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) := by
    simp [isNormalised_iff]
  rw [dArcaisRenormCoeff_sub_two hnorm hn]
  have hdiv2 : Nat.divisors 2 = {1, 2} := by decide
  have hdiv3 : Nat.divisors 3 = {1, 3} := by decide
  have hs2 : (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) 2 = (2 : R) ^ ℓ + 1 := by
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply, hdiv2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    push_cast
    ring
  have hs3 : (ArithmeticFunction.sigma ℓ : ArithmeticFunction R) 3 = (3 : R) ^ ℓ + 1 := by
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply, hdiv3,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    push_cast
    ring
  rw [hs2, hs3]

end Section5Examples

/-! ### Section 5.2: Interdependence of horizontal, vertical, and skew log-concavity -/

section Section5Interdependence

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Section 5.2 (four-term inequality)**: if $(F_n(X))_{n \in \mathbb{N}}$ is vertically
log-concave at $n \ge 1$ for $k \ge 1$ and horizontally log-concave at $k$ for $n - 1$ and
$n + 1$, with non-negative coefficients, then
$$f_{n-1}(k-1) f_{n-1}(k+1) f_{n+1}(k-1) f_{n+1}(k+1)
  \le f_{n-1}(k)^2 f_{n+1}(k)^2 \le f_n(k)^4.$$ -/
theorem four_term_logConcave_ineq {F : ℕ → Polynomial R} {n k : ℕ}
    (hvert : IsVertLogConcaveAt F k n)
    (hhoriz_prev : IsHorizLogConcaveAt F (n - 1) k)
    (hhoriz_next : IsHorizLogConcaveAt F (n + 1) k)
    (hnonneg_next_m : 0 ≤ (F (n + 1)).coeff (k - 1))
    (hnonneg_next_p : 0 ≤ (F (n + 1)).coeff (k + 1))
    (hnonneg_prev : 0 ≤ (F (n - 1)).coeff k)
    (hnonneg_next : 0 ≤ (F (n + 1)).coeff k) :
    (F (n - 1)).coeff (k - 1) * (F (n - 1)).coeff (k + 1) *
        ((F (n + 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) ≤
      (F (n - 1)).coeff k ^ 2 * (F (n + 1)).coeff k ^ 2 ∧
    (F (n - 1)).coeff k ^ 2 * (F (n + 1)).coeff k ^ 2 ≤ (F n).coeff k ^ 4 := by
  rw [isVertLogConcaveAt_iff] at hvert
  rw [isHorizLogConcaveAt_iff] at hhoriz_prev hhoriz_next
  refine ⟨?_, ?_⟩
  · exact mul_le_mul hhoriz_prev.2 hhoriz_next.2
      (mul_nonneg hnonneg_next_m hnonneg_next_p) (sq_nonneg _)
  · have hsq : ((F (n - 1)).coeff k * (F (n + 1)).coeff k) ^ 2 ≤ ((F n).coeff k ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hnonneg_prev hnonneg_next) hvert.2 2
    have h1 : ((F (n - 1)).coeff k * (F (n + 1)).coeff k) ^ 2 =
        (F (n - 1)).coeff k ^ 2 * (F (n + 1)).coeff k ^ 2 := by ring
    have h2 : ((F n).coeff k ^ 2) ^ 2 = (F n).coeff k ^ 4 := by ring
    rwa [h1, h2] at hsq

/-- **Section 5.2 (interdependence criterion)**: under the hypotheses of
`four_term_logConcave_ineq`, if additionally $0 < f_n(k)$ and the anti-skew log-convexity
inequality $f_n(k)^2 \le f_{n-1}(k+1) f_{n+1}(k-1)$ holds, then
$f_{n-1}(k-1) f_{n+1}(k+1) \le f_n(k)^2$, so $(F_n(X))_{n \in \mathbb{N}}$ is skewly log-concave
at $n - k$ for $n$ whenever $k \le n$. -/
theorem isSkewLogConcaveAt_of_vert_horiz_antiSkew {F : ℕ → Polynomial R} {n k : ℕ}
    (hvert : IsVertLogConcaveAt F k n)
    (hhoriz_prev : IsHorizLogConcaveAt F (n - 1) k)
    (hhoriz_next : IsHorizLogConcaveAt F (n + 1) k)
    (hnonneg_prev_m : 0 ≤ (F (n - 1)).coeff (k - 1))
    (hnonneg_next_m : 0 ≤ (F (n + 1)).coeff (k - 1))
    (hnonneg_next_p : 0 ≤ (F (n + 1)).coeff (k + 1))
    (hnonneg_prev : 0 ≤ (F (n - 1)).coeff k)
    (hnonneg_next : 0 ≤ (F (n + 1)).coeff k)
    (hfn_pos : 0 < (F n).coeff k)
    (hanti : (F n).coeff k ^ 2 ≤ (F (n - 1)).coeff (k + 1) * (F (n + 1)).coeff (k - 1)) :
    (F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1) ≤ (F n).coeff k ^ 2 ∧
      (k ≤ n → IsSkewLogConcaveAt F (n - k) n) := by
  obtain ⟨h4_left, h4_right⟩ := four_term_logConcave_ineq hvert hhoriz_prev hhoriz_next
    hnonneg_next_m hnonneg_next_p hnonneg_prev hnonneg_next
  have h4_tot :
      ((F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) *
        ((F (n - 1)).coeff (k + 1) * (F (n + 1)).coeff (k - 1)) ≤
      (F n).coeff k ^ 2 * (F n).coeff k ^ 2 := by
    have hrearr :
        ((F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) *
          ((F (n - 1)).coeff (k + 1) * (F (n + 1)).coeff (k - 1)) =
        (F (n - 1)).coeff (k - 1) * (F (n - 1)).coeff (k + 1) *
          ((F (n + 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) := by ring
    have hpow4 : (F n).coeff k ^ 4 = (F n).coeff k ^ 2 * (F n).coeff k ^ 2 := by ring
    rw [hrearr, ← hpow4]
    exact le_trans h4_left h4_right
  have hskew_ineq :
      (F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1) ≤ (F n).coeff k ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hfn_sq_pos : 0 < (F n).coeff k ^ 2 := sq_pos_of_pos hfn_pos
    have h1 : (F n).coeff k ^ 2 * (F n).coeff k ^ 2 <
        ((F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) * (F n).coeff k ^ 2 :=
      mul_lt_mul_of_pos_right hlt hfn_sq_pos
    have h2 : ((F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) * (F n).coeff k ^ 2 ≤
        ((F (n - 1)).coeff (k - 1) * (F (n + 1)).coeff (k + 1)) *
          ((F (n - 1)).coeff (k + 1) * (F (n + 1)).coeff (k - 1)) :=
      mul_le_mul_of_nonneg_left hanti (mul_nonneg hnonneg_prev_m hnonneg_next_p)
    linarith
  refine ⟨hskew_ineq, fun hkn ↦ ?_⟩
  rw [isVertLogConcaveAt_iff] at hvert
  rw [isHorizLogConcaveAt_iff] at hhoriz_prev
  rw [isSkewLogConcaveAt_iff]
  have hidx0 : n - (n - k) = k := by omega
  have hidx1 : n - 1 - (n - k) = k - 1 := by omega
  have hidx2 : n + 1 - (n - k) = k + 1 := by omega
  have hbound : (n - k) + 1 ≤ n := by omega
  rw [hidx0, hidx1, hidx2]
  exact ⟨hbound, hskew_ineq⟩

end Section5Interdependence

/-! ### Errata counterexample for Proposition 4.3(a) & non-vacuity benchmark on $\sigma_1$ -/

section CounterexamplesAndBenchmarks

/-- Counterexample to the exact degree equality
$\deg c_k^g(X) = k + \lfloor k / (\kappa - 1) \rfloor$ stated in Proposition 4.3(a) of
Stumpenhusen (`arXiv:2607.14961`): for the normalised non-negative arithmetic function
$g = 1 + \delta_3 : \mathbb{N} \to \mathbb{Q}$ ($\kappa = 3$, $g(1) = 1$, $g(2) = 0$, $g(3) = 1$)
and $k = 1$, we have $a_n^g(n - 1) = 0$ for all $n \ge 1$, so any polynomial
$c_1^g \in \mathbb{Q}[X]$ agreeing with $a_n^g(n - 1)$ on $n \ge 1$ must be $0$, which has degree
$0 \ne 1 = 1 + \lfloor 1 / (3 - 1) \rfloor$. -/
theorem errata_prop_4_3_a_counterexample :
    let g : ArithmeticFunction ℚ := ⟨fun n ↦ if n = 1 then 1 else if n = 3 then 1 else 0, by simp⟩
    IsNormalised g ∧
      (∀ m, 0 ≤ g m) ∧
      g 3 ≠ 0 ∧
      (∀ m, 2 ≤ m → m ≤ 3 - 1 → g m = 0) ∧
      (∀ n ≥ 1, dArcaisRenormCoeff g n (n - 1) = 0) ∧
      (∀ c : Polynomial ℚ, (∀ n ≥ 1, dArcaisRenormCoeff g n (n - 1) = c.eval (n : ℚ)) →
        c.natDegree ≠ 1 + 1 / (3 - 1)) := by
  dsimp only
  set g : ArithmeticFunction ℚ := ⟨fun n ↦ if n = 1 then 1 else if n = 3 then 1 else 0, by simp⟩
  have hg_norm : IsNormalised g := by
    rw [isNormalised_iff]
    simp [g]
  have hg_nonneg : ∀ m, 0 ≤ g m := by
    intro m
    change 0 ≤ (if m = 1 then (1 : ℚ) else if m = 3 then 1 else 0)
    split_ifs <;> norm_num
  have hg3 : g 3 ≠ 0 := by
    change (if (3 : ℕ) = 1 then (1 : ℚ) else if (3 : ℕ) = 3 then 1 else 0) ≠ 0
    norm_num
  have hg2_zero : ∀ m, 2 ≤ m → m ≤ 3 - 1 → g m = 0 := by
    intro m hm1 hm2
    have hm : m = 2 := by omega
    subst hm
    change (if (2 : ℕ) = 1 then (1 : ℚ) else if (2 : ℕ) = 3 then 1 else 0) = 0
    norm_num
  have ha_zero : ∀ n ≥ 1, dArcaisRenormCoeff g n (n - 1) = 0 := by
    intro n hn
    rw [dArcaisRenormCoeff_sub_one hg_norm hn, hg2_zero 2 le_rfl (by omega)]
    ring
  refine ⟨hg_norm, hg_nonneg, hg3, hg2_zero, ha_zero, fun c hc ↦ ?_⟩
  have h1 : c.eval (1 : ℚ) = 0 := by
    have h := hc 1 le_rfl
    rw [ha_zero 1 le_rfl] at h
    exact h.symm
  have h2 : c.eval (2 : ℚ) = 0 := by
    have h := hc 2 (by omega)
    rw [ha_zero 2 (by omega)] at h
    exact h.symm
  have hdeg_ne_one : c.natDegree ≠ 1 := by
    intro hdeg1
    have hc_lin : c = Polynomial.C (c.coeff 1) * Polynomial.X + Polynomial.C (c.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
    rw [hc_lin] at h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      at h1 h2
    have hc1_zero : c.coeff 1 = 0 := by linarith
    have hc1_ne : c.coeff 1 ≠ 0 := by
      rw [← hdeg1]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0
        simp [h0] at hdeg1)
    exact hc1_ne hc1_zero
  omega

/-- Non-vacuity benchmark on a genuine non-degenerate object from the paper's domain:
for the classical sum-of-divisors function $\sigma_1 : \mathbb{N} \to \mathbb{Q}$ (corresponding to
the Nekrasov–Okounkov / Dedekind $\eta$-power polynomials), $\sigma_1$ is normalised,
non-negative, satisfies $\sigma_1(2) = 3 \ne 0$, has explicit values $a_3^{\sigma_1}(2) = 9$ and
$a_3^{\sigma_1}(1) = 8$, and jointly satisfies Theorems 2.1 (`general_logConcavity`) and 2.2
(`skewLogConcavity_all_nonneg`). -/
theorem nonvacuity_sigma_one_dArcais (k : ℕ) :
    let g : ArithmeticFunction ℚ := (ArithmeticFunction.sigma 1 : ArithmeticFunction ℚ)
    IsNormalised g ∧
      (∀ m, 0 ≤ g m) ∧
      g 2 = 3 ∧
      dArcaisRenormCoeff g 3 2 = 9 ∧
      dArcaisRenormCoeff g 3 1 = 8 ∧
      (∃ nh : ℕ, ∀ n ≥ nh,
        IsHorizLogConcaveAt (dArcaisRenormPoly g) n (n - k) ∧
          IsHorizLogConcaveAt (dArcaisPoly g) n (n - k)) ∧
      (∃ nv : ℕ, ∀ n ≥ nv,
        IsVertLogConcaveAt (dArcaisRenormPoly g) (n - k) n ∧
          IsVertLogConcaveAt (dArcaisPoly g) (n - k) n) ∧
      (∃ n₀ : ℕ, ∀ n ≥ n₀,
        IsSkewLogConcaveAt (dArcaisRenormPoly g) k n ∧
          IsSkewLogConcaveAt (dArcaisPoly g) k n) := by
  dsimp only
  set g : ArithmeticFunction ℚ := (ArithmeticFunction.sigma 1 : ArithmeticFunction ℚ)
  have hg_norm : IsNormalised g := by
    simp [g, isNormalised_iff]
  have hg_nonneg : ∀ m, 0 ≤ g m := by
    intro m
    simp only [g, ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply]
    positivity
  have hdiv2 : Nat.divisors 2 = {1, 2} := by decide
  have hdiv3 : Nat.divisors 3 = {1, 3} := by decide
  have hg2 : g 2 = 3 := by
    simp only [g, ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply, hdiv2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  have hg3 : g 3 = 4 := by
    simp only [g, ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply, hdiv3,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    norm_num
  have ha32 : dArcaisRenormCoeff g 3 2 = 9 := by
    have h := dArcaisRenormCoeff_sub_one hg_norm (by omega : 1 ≤ 3)
    have hsub : 3 - 1 = 2 := by omega
    rw [hsub, hg2] at h
    norm_num at h
    exact h
  have ha31 : dArcaisRenormCoeff g 3 1 = 8 := by
    have h := dArcaisRenormCoeff_sub_two hg_norm (by omega : 2 ≤ 3)
    have hsub : 3 - 2 = 1 := by omega
    rw [hsub, hg2, hg3] at h
    norm_num at h
    exact h
  obtain ⟨hh, hv⟩ := general_logConcavity hg_norm (by rw [hg2]; norm_num) k
  have hskew := skewLogConcavity_all_nonneg hg_norm hg_nonneg k
  exact ⟨hg_norm, hg_nonneg, hg2, ha32, ha31, hh, hv, hskew⟩

end CounterexamplesAndBenchmarks

end Papers.arxiv_2607_14961
