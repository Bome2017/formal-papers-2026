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

public import Papers.arxiv_2608_12927.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degenerate Bell and Fubini Polynomials and Theorems 2.3 and 2.4

This module formalizes the degenerate Bell polynomials $\phi_{n,\lambda}(x)$, the degenerate
Fubini polynomials $F_{n,\lambda}(x)$, the shifted degenerate Fubini polynomials
$S_{n,\lambda}(x; a, b)$, the Dobinski-like formula (Theorem 2.3), and the rational-power
differential identity (Theorem 2.4) from Sections 1 and 2 of Taekyun Kim and Dae san Kim,
*A study of degenerate Bernoulli and Euler numbers via operators* (`arXiv:2608.12927`), under
standard Lean axioms.

## Main declarations

- `degBellPoly`, `eval_degBellPoly`, `degBellPoly_zero_param`, `tendsto_degBellPoly_zero`:
  degenerate Bell polynomials
  $\phi_{n,\lambda}(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda x^k$ and their
  $\lambda \to 0$ specialization and limit.
- `theorem_2_3_powerSeries`, `theorem_2_3_real`, `theorem_2_3_tsum`, `theorem_2_3_degDiffOp`:
  formal power series, real-variable `HasSum`/`tsum`, and differential-operator forms of the
  Dobinski-like formula
  $e^x \phi_{n,\lambda}(x) = \sum_{j=0}^{\infty} \frac{(j)_{n,\lambda}}{j!} x^j$.
- `degFubiniPoly`, `degFubiniPoly_gen_powerSeries`, `degFubiniPoly_gen_eval_powerSeries`,
  `eq_6_powerSeries`, `eq_6_hasSum`, `eq_6_degEulerFallingOp`, `eq_6_degDiffOp`, `eq_6_tsum`:
  degenerate Fubini polynomials $F_{n,\lambda}(x)$, their exponential generating function, and
  their geometric-series operator identities.
- `degFubiniShiftPoly`, `degFubiniPoly_succ_eval`, `degFubiniShiftPoly_succ_eval`,
  `theorem_2_4`, `eq_17_hasSum`, `theorem_2_4_hasSum`, `theorem_2_4_tsum`:
  the polynomial $S_{n,\lambda}(x; a, b)$, differential recurrences, and the action of
  $x^{n\lambda}\left(x^{1-\lambda}\frac{d}{dx}\right)^n$ on $\frac{x^a}{1 - x^b}$ together with
  its power-series expansion for $x^b < 1$.

## Source correspondence

- Section 1 (`arXiv:2608.12927`):
  - Eqs. (7), (8): `degFubiniPoly`, `degFubiniPoly_gen_powerSeries`,
    `degFubiniPoly_gen_eval_powerSeries`.
  - Eq. (9): `eq_6_powerSeries`, `eq_6_hasSum`, `eq_6_degEulerFallingOp`,
    `eq_6_degDiffOp`, `eq_6_tsum`, `tendsto_degFubiniPoly_zero`.
  - Eq. (14): `degBellPoly`, `degBellPoly_zero_param`, `tendsto_degBellPoly_zero`.
- Section 2 (`arXiv:2608.12927`):
  - Theorem 2.3: `theorem_2_3_powerSeries`, `theorem_2_3_real`, `theorem_2_3_tsum`,
    `theorem_2_3_degDiffOp`.
  - Eqs. (20), (21), (22) & Theorem 2.4:
    `degFubiniShiftPoly`, `degFubiniShiftPoly_zero_one`, `theorem_2_4`, `eq_17_hasSum`,
    `theorem_2_4_hasSum`, `theorem_2_4_tsum`.
-/

public section

namespace Papers.arxiv_2608_12927

open Finset Polynomial PowerSeries
open scoped Topology PowerSeries

/-! ### Degenerate Bell polynomials and Dobinski-like formula -/

section DegBellPoly

/-- The degenerate Bell polynomial
$\phi_{n,\lambda}(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda X^k \in R[X]$
over a commutative ring $R$. -/
noncomputable def degBellPoly {R : Type*} [CommRing R] (lam : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (degStirlingSecond lam n k) * Polynomial.X ^ k

/-- Unfolding identity for `degBellPoly`. -/
theorem degBellPoly_def {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    degBellPoly lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degStirlingSecond lam n k) * Polynomial.X ^ k := by
  rfl

@[simp]
theorem eval_degBellPoly {R : Type*} [CommRing R] (lam x : R) (n : ℕ) :
    (degBellPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * x ^ k := by
  rw [degBellPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

@[simp]
theorem degBellPoly_zero {R : Type*} [CommRing R] (lam : R) :
    degBellPoly lam 0 = 1 := by
  simp [degBellPoly_def]

/-- Classical specialization $\phi_{n,0}(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k$
in $R[X]$. -/
theorem degBellPoly_zero_param {R : Type*} [CommRing R] (n : ℕ) :
    degBellPoly (0 : R) n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.stirlingSecond n k : R) * Polynomial.X ^ k := by
  simp [degBellPoly_def]

private lemma tendsto_sum_range_zero {m : ℕ} {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ k < m, Filter.Tendsto (f k) (𝓝 0) (𝓝 (g k))) :
    Filter.Tendsto (fun lam : ℝ ↦ ∑ k ∈ Finset.range m, f k lam) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range m, g k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))

/-- Pointwise limit $\lim_{\lambda \to 0} \phi_{n,\lambda}(x) =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ on $\mathbb{R}$. -/
theorem tendsto_degBellPoly_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degBellPoly lam n).eval x) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k)) := by
  simp only [eval_degBellPoly]
  exact tendsto_sum_range_zero fun k _ ↦ (tendsto_degStirlingSecond_zero n k).mul_const (x ^ k)

private lemma iterate_derivative_exp {R : Type*} [CommRing R] [Algebra ℚ R] (l : ℕ) :
    (PowerSeries.derivative^[l] (PowerSeries.exp R)) = PowerSeries.exp R := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, PowerSeries.derivative_exp]

/-- Formal power series Dobinski-like identity over any commutative $\mathbb{Q}$-algebra $R$:
$\exp(X) \cdot \phi_{n,\lambda}(X) = \sum_{j=0}^{\infty} \frac{(j)_{n,\lambda}}{j!} X^j$. -/
theorem theorem_2_3_powerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    PowerSeries.exp R * Polynomial.toPowerSeries (degBellPoly lam n) =
      PowerSeries.mk fun j ↦ (j.factorial : ℚ)⁻¹ • degenerateDescFactorial lam (j : R) n := by
  have hbell : Polynomial.toPowerSeries (degBellPoly lam n) =
      ∑ l ∈ Finset.range (n + 1),
        PowerSeries.C (degStirlingSecond lam n l) * (PowerSeries.X : R⟦X⟧) ^ l := by
    rw [degBellPoly_def]
    have hcoe : ∀ m : ℕ,
        Polynomial.toPowerSeries (∑ l ∈ Finset.range m,
          Polynomial.C (degStirlingSecond lam n l) * Polynomial.X ^ l) =
          ∑ l ∈ Finset.range m,
            PowerSeries.C (degStirlingSecond lam n l) * (PowerSeries.X : R⟦X⟧) ^ l := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        simp
    exact hcoe (n + 1)
  have hmul : PowerSeries.exp R * Polynomial.toPowerSeries (degBellPoly lam n) =
      degThetaFalling lam n (PowerSeries.exp R) := by
    rw [hbell, Finset.mul_sum, theorem_2_1_powerSeries]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iterate_derivative_exp, PowerSeries.smul_eq_C_mul]
    ring
  rw [hmul]
  ext j
  rw [coeff_degThetaFalling, PowerSeries.coeff_mk, PowerSeries.coeff_exp, one_div,
    Algebra.smul_def, mul_comm]

private lemma hasSum_descFactorial_div_factorial_mul_pow (k : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (j.descFactorial k : ℝ) / (j.factorial : ℝ) * x ^ j)
      (Real.exp x * x ^ k) := by
  have hexp : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ) * x ^ k) (Real.exp x * x ^ k) := by
    have h0 := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x
    have hs : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (Summable.hasSum_iff (Real.summable_pow_div_factorial x)).mpr h0.symm
    exact hs.mul_right (x ^ k)
  have hshift : HasSum
      (fun m : ℕ ↦ ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) * x ^ (m + k))
      (Real.exp x * x ^ k) := by
    have hfun : (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ) * x ^ k) =
        fun m : ℕ ↦ ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) * x ^ (m + k) := by
      ext m
      have hfac : (m + k).descFactorial k * m.factorial = (m + k).factorial := by
        rw [Nat.add_descFactorial_eq_ascFactorial, mul_comm, Nat.factorial_mul_ascFactorial]
      have hfacR : ((m + k).descFactorial k : ℝ) * (m.factorial : ℝ) =
          ((m + k).factorial : ℝ) := by
        exact_mod_cast hfac
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hmk0 : ((m + k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
      symm
      rw [pow_add, ← hfacR]
      field_simp [hm0, hmk0]
    rwa [hfun] at hexp
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k,
      (i.descFactorial k : ℝ) / (i.factorial : ℝ) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_div, zero_mul]
  simpa [hzero] using hshift

/-- Real-variable Dobinski-like `HasSum` identity: for all $\lambda, x \in \mathbb{R}$ and
$n \in \mathbb{N}$, the series $\sum_{j=0}^{\infty} \frac{(j)_{n,\lambda}}{j!} x^j$ converges to
$e^x \phi_{n,\lambda}(x)$. -/
theorem theorem_2_3_real (lam x : ℝ) (n : ℕ) :
    HasSum (fun j : ℕ ↦ degenerateDescFactorial lam (j : ℝ) n / (j.factorial : ℝ) * x ^ j)
      (Real.exp x * (degBellPoly lam n).eval x) := by
  have hsum : HasSum
      (fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * ((j.descFactorial k : ℝ) / (j.factorial : ℝ) * x ^ j))
      (∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (Real.exp x * x ^ k)) :=
    hasSum_sum fun k _ ↦
      (hasSum_descFactorial_div_factorial_mul_pow k x).mul_left (degStirlingSecond lam n k)
  have hfun : (fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * ((j.descFactorial k : ℝ) / (j.factorial : ℝ) * x ^ j)) =
      fun j : ℕ ↦ degenerateDescFactorial lam (j : ℝ) n / (j.factorial : ℝ) * x ^ j := by
    ext j
    rw [degenerateDescFactorial_eq_sum_degStirlingSecond lam (j : ℝ) n, Finset.sum_div,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degenerateDescFactorial_natCast_one_left]
    ring
  have hval : (∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (Real.exp x * x ^ k)) =
      Real.exp x * (degBellPoly lam n).eval x := by
    rw [eval_degBellPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hfun, hval] at hsum

/-- `tsum` and polynomial expansion form of the Dobinski-like formula: for all
$\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$,
$e^x \phi_{n,\lambda}(x) = e^x \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda x^k =
\sum_{j=0}^{\infty} \frac{(j)_{n,\lambda}}{j!} x^j$. -/
theorem theorem_2_3_tsum (lam x : ℝ) (n : ℕ) :
    Real.exp x * (degBellPoly lam n).eval x =
        Real.exp x * ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * x ^ k ∧
      Real.exp x * ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * x ^ k =
        ∑' j : ℕ, degenerateDescFactorial lam (j : ℝ) n / (j.factorial : ℝ) * x ^ j := by
  refine ⟨by rw [eval_degBellPoly], ?_⟩
  rw [← eval_degBellPoly]
  exact (theorem_2_3_real lam x n).tsum_eq.symm

/-- Differential-operator form of the Dobinski-like identity: for $x > 0$,
$x^{n\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^n e^x = e^x \phi_{n,\lambda}(x)$. -/
theorem theorem_2_3_degDiffOp (lam : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] Real.exp) x =
      Real.exp x * (degBellPoly lam n).eval x := by
  rw [(theorem_2_1_real lam n hx Real.contDiff_exp.contDiffAt).1, eval_degBellPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  ring

end DegBellPoly

/-! ### Degenerate Fubini polynomials and geometric-series operator identities -/

section DegFubiniPoly

/-- The degenerate Fubini polynomial
$F_{n,\lambda}(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda k! \, X^k \in R[X]$
over a commutative ring $R$. -/
noncomputable def degFubiniPoly {R : Type*} [CommRing R] (lam : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (degStirlingSecond lam n k * (k.factorial : R)) * Polynomial.X ^ k

/-- Unfolding identity for `degFubiniPoly`. -/
theorem degFubiniPoly_def {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    degFubiniPoly lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degStirlingSecond lam n k * (k.factorial : R)) * Polynomial.X ^ k := by
  rfl

@[simp]
theorem eval_degFubiniPoly {R : Type*} [CommRing R] (lam x : R) (n : ℕ) :
    (degFubiniPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (k.factorial : R) * x ^ k := by
  rw [degFubiniPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp [mul_assoc]

@[simp]
theorem degFubiniPoly_zero {R : Type*} [CommRing R] (lam : R) :
    degFubiniPoly lam 0 = 1 := by
  simp [degFubiniPoly_def]

/-- Classical specialization $F_{n,0}(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} k! \, X^k$
in $R[X]$. -/
theorem degFubiniPoly_zero_param {R : Type*} [CommRing R] (n : ℕ) :
    degFubiniPoly (0 : R) n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((Nat.stirlingSecond n k : R) * (k.factorial : R)) * Polynomial.X ^ k := by
  simp [degFubiniPoly_def]

/-- Pointwise limit $\lim_{\lambda \to 0} F_{n,\lambda}(x) =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} k! \, x^k$ on $\mathbb{R}$. -/
theorem tendsto_degFubiniPoly_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degFubiniPoly lam n).eval x) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * (k.factorial : ℝ) * x ^ k)) := by
  simp only [eval_degFubiniPoly]
  refine tendsto_sum_range_zero fun k _ ↦ ?_
  exact ((tendsto_degStirlingSecond_zero n k).mul_const (k.factorial : ℝ)).mul_const (x ^ k)

/-- General exponential generating function identity in $S\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $S$:
$(1 - x (e_\mu(t) - 1)) \sum_{k=0}^{\infty} F_{k,\mu}(x) \frac{t^k}{k!} = 1$. -/
theorem degFubiniPoly_gen_eval_powerSeries {S : Type*} [CommRing S] [Algebra ℚ S] (mu x : S) :
    (1 - PowerSeries.C x * (PowerSeries.degExp mu 1 - 1)) *
        PowerSeries.mk (fun k ↦ (k.factorial : ℚ)⁻¹ • (degFubiniPoly mu k).eval x) = 1 := by
  let g : S⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp mu 1 - 1)
  let F : S⟦X⟧ := PowerSeries.mk fun k ↦ (k.factorial : ℚ)⁻¹ • (degFubiniPoly mu k).eval x
  change (1 - g) * F = 1
  have hcoeff_g : ∀ k m : ℕ, PowerSeries.coeff m (g ^ k) =
      (m.factorial : ℚ)⁻¹ • (degStirlingSecond mu m k * (k.factorial : S) * x ^ k) := by
    intro k m
    dsimp [g]
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, coeff_degExp_sub_one_pow, Algebra.smul_def,
      Algebra.smul_def]
    ring
  ext N
  let G : S⟦X⟧ := ∑ k ∈ Finset.range (N + 1), g ^ k
  have hFG : ∀ m ≤ N, PowerSeries.coeff m F = PowerSeries.coeff m G := by
    intro m hm
    dsimp [F, G]
    rw [PowerSeries.coeff_mk, eval_degFubiniPoly, Finset.smul_sum, map_sum]
    simp_rw [hcoeff_g]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ ?_
    have hlt : m < k := by
      simp only [Finset.mem_range] at hkm
      omega
    rw [degStirlingSecond_eq_zero_of_lt mu hlt, zero_mul, zero_mul, smul_zero]
  have hmul_eq : PowerSeries.coeff N ((1 - g) * F) = PowerSeries.coeff N ((1 - g) * G) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ N := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [hFG p.2 hp2]
  have hgeom : (1 - g) * G = 1 - g ^ (N + 1) := by
    dsimp [G]
    simpa [sub_eq_neg_add] using mul_neg_geom_sum g (N + 1)
  rw [hmul_eq, hgeom, map_sub, hcoeff_g (N + 1) N,
    degStirlingSecond_eq_zero_of_lt mu (Nat.lt_succ_self N), zero_mul, zero_mul, smul_zero,
    sub_zero]

/-- Exponential generating function of `degFubiniPoly` in $(R[X])\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $R$:
$(1 - X (e_\lambda(t) - 1)) \sum_{k=0}^{\infty} F_{k,\lambda}(X) \frac{t^k}{k!} = 1$. -/
theorem degFubiniPoly_gen_powerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial R) *
          (PowerSeries.degExp (Polynomial.C lam) 1 - 1)) *
        PowerSeries.mk (fun k ↦ (k.factorial : ℚ)⁻¹ • degFubiniPoly lam k) = 1 := by
  have h := degFubiniPoly_gen_eval_powerSeries (S := Polynomial R) (Polynomial.C lam) Polynomial.X
  have heval : ∀ k : ℕ,
      (degFubiniPoly (Polynomial.C lam) k).eval (Polynomial.X : Polynomial R) =
        degFubiniPoly lam k := by
    intro k
    rw [eval_degFubiniPoly, degFubiniPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_degStirlingSecond Polynomial.C lam k j, Polynomial.C_mul, map_natCast]
  simpa [heval] using h

private lemma coeff_invOfUnit_one_sub_X {R : Type*} [CommRing R] (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧)) 1) = 1 := by
  let u : R⟦X⟧ := PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧)) 1
  have hc : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧)) = ((1 : Rˣ) : R) := by simp
  have hmul : (1 - (PowerSeries.X : R⟦X⟧)) * u = 1 := PowerSeries.mul_invOfUnit _ 1 hc
  induction j with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  | succ j ih =>
    have hj := congrArg (PowerSeries.coeff (j + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j))] at hj
    exact (sub_eq_zero.mp hj).trans ih

private lemma iterate_derivative_invOfUnit_one_sub_X {R : Type*} [CommRing R] (k : ℕ) :
    (PowerSeries.derivative^[k] (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧)) 1)) =
      (k.factorial : R) • PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧)) 1 ^ (k + 1) := by
  let u : R⟦X⟧ := PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧)) 1
  change (PowerSeries.derivative^[k] u) = (k.factorial : R) • u ^ (k + 1)
  have hc : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧)) = ((1 : Rˣ) : R) := by simp
  have hmul1 : (1 - (PowerSeries.X : R⟦X⟧)) * u = 1 := PowerSeries.mul_invOfUnit _ 1 hc
  have hmul2 : u * (1 - (PowerSeries.X : R⟦X⟧)) = 1 := PowerSeries.invOfUnit_mul _ 1 hc
  have hdu : PowerSeries.derivative u = u ^ 2 := by
    have hd := congrArg PowerSeries.derivative hmul1
    rw [PowerSeries.derivative_one, (PowerSeries.derivative (R := R)).leibniz, smul_eq_mul,
      smul_eq_mul, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_sub] at hd
    have hd' : (1 - (PowerSeries.X : R⟦X⟧)) * PowerSeries.derivative u = u := by
      linear_combination hd
    calc
      PowerSeries.derivative u = (u * (1 - (PowerSeries.X : R⟦X⟧))) * PowerSeries.derivative u := by
        rw [hmul2, one_mul]
      _ = u * ((1 - (PowerSeries.X : R⟦X⟧)) * PowerSeries.derivative u) := by ring
      _ = u ^ 2 := by rw [hd', sq]
  have hpow : ∀ m : ℕ, PowerSeries.derivative (u ^ m) = (m : R) • u ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, (PowerSeries.derivative (R := R)).leibniz, smul_eq_mul, smul_eq_mul, ihm, hdu]
      simp only [PowerSeries.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, PowerSeries.derivative.map_smul, hpow (k + 1), smul_smul,
      Nat.factorial_succ, Nat.cast_mul, mul_comm (k.factorial : R)]

/-- Formal power series identity for $\left(X \frac{d}{dX}\right)_{n,\lambda} (1 - X)^{-1}$ over
any commutative ring $R$:
$\sum_{j=0}^{\infty} (j)_{n,\lambda} X^j = \left(X \frac{d}{dX}\right)_{n,\lambda} (1 - X)^{-1} =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda k! \, X^k (1 - X)^{-(k+1)}$. -/
theorem eq_6_powerSeries {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    degThetaFalling lam n (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) =
        ∑ k ∈ Finset.range (n + 1),
          (degStirlingSecond lam n k * (k.factorial : R)) •
            (PowerSeries.X ^ k * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ (k + 1)) ∧
      ∀ j : ℕ, PowerSeries.coeff j
          (degThetaFalling lam n (PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) =
        degenerateDescFactorial lam (j : R) n := by
  refine ⟨?_, fun j ↦ by rw [coeff_degThetaFalling, coeff_invOfUnit_one_sub_X, mul_one]⟩
  rw [theorem_2_1_powerSeries]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_derivative_invOfUnit_one_sub_X, Algebra.mul_smul_comm, smul_smul]

private lemma hasSum_descFactorial_mul_pow (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ (j.descFactorial k : ℝ) * x ^ j)
      ((k.factorial : ℝ) * x ^ k / (1 - x) ^ (k + 1)) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hch := (hasSum_choose_mul_geometric_of_norm_lt_one k hnorm).mul_left
    ((k.factorial : ℝ) * x ^ k)
  have hshift : HasSum (fun m : ℕ ↦ ((m + k).descFactorial k : ℝ) * x ^ (m + k))
      ((k.factorial : ℝ) * x ^ k / (1 - x) ^ (k + 1)) := by
    have hval : (k.factorial : ℝ) * x ^ k * (1 / (1 - x) ^ (k + 1)) =
        (k.factorial : ℝ) * x ^ k / (1 - x) ^ (k + 1) := by ring
    have hfun : (fun m : ℕ ↦ (k.factorial : ℝ) * x ^ k * (((m + k).choose k : ℝ) * x ^ m)) =
        fun m : ℕ ↦ ((m + k).descFactorial k : ℝ) * x ^ (m + k) := by
      ext m
      have hd : ((m + k).descFactorial k : ℝ) = (k.factorial : ℝ) * ((m + k).choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m + k) k
      rw [hd, pow_add]
      ring
    rwa [hfun, hval] at hch
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, (i.descFactorial k : ℝ) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  simpa [hzero] using hshift

/-- Real-variable `HasSum` identity for $|x| < 1$:
$\sum_{k=0}^{\infty} (k)_{n,\lambda} x^k =
\frac{1}{1 - x} F_{n,\lambda}\left(\frac{x}{1 - x}\right)$. -/
theorem eq_6_hasSum (lam : ℝ) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n * x ^ k)
      ((1 - x)⁻¹ * (degFubiniPoly lam n).eval (x / (1 - x))) := by
  have h1x : 1 - x ≠ 0 := by
    have hlt : x < 1 := (abs_lt.mp hx).2
    linarith
  have hsum : HasSum
      (fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * ((j.descFactorial k : ℝ) * x ^ j))
      (∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * ((k.factorial : ℝ) * x ^ k / (1 - x) ^ (k + 1))) :=
    hasSum_sum fun k _ ↦
      (hasSum_descFactorial_mul_pow k hx).mul_left (degStirlingSecond lam n k)
  have hfun : (fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * ((j.descFactorial k : ℝ) * x ^ j)) =
      fun j : ℕ ↦ degenerateDescFactorial lam (j : ℝ) n * x ^ j := by
    ext j
    rw [degenerateDescFactorial_eq_sum_degStirlingSecond lam (j : ℝ) n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degenerateDescFactorial_natCast_one_left, mul_assoc]
  have hval : (∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * ((k.factorial : ℝ) * x ^ k / (1 - x) ^ (k + 1))) =
      (1 - x)⁻¹ * (degFubiniPoly lam n).eval (x / (1 - x)) := by
    rw [eval_degFubiniPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow]
    field_simp [h1x]
    ring
  rwa [hfun, hval] at hsum

private lemma iteratedDeriv_inv_one_sub (k : ℕ) {x : ℝ} (hx1 : x ≠ 1) :
    iteratedDeriv k (fun t : ℝ ↦ (1 - t)⁻¹) x = (k.factorial : ℝ) / (1 - x) ^ (k + 1) := by
  induction k generalizing x with
  | zero => simp [div_eq_mul_inv]
  | succ k ih =>
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hev : ∀ᶠ y in 𝓝 x, y ≠ 1 := eventually_ne_nhds hx1
    have hloc_k : iteratedDeriv k (fun t : ℝ ↦ (1 - t)⁻¹) =ᶠ[𝓝 x]
        fun y ↦ (k.factorial : ℝ) * (1 / (1 - y) ^ (k + 1)) := by
      filter_upwards [hev] with y hy
      rw [ih hy]
      ring
    rw [iteratedDeriv_succ, hloc_k.deriv_eq]
    have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      have hlin : (fun y : ℝ ↦ 1 - y) = fun y : ℝ ↦ 1 + (-1 : ℝ) * y := by
        ext y
        ring
      rw [hlin]
      simpa using ((hasDerivAt_id x).const_mul (-1 : ℝ)).const_add (1 : ℝ)
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - x) ^ k * (-1)) x :=
      (hasDerivAt_pow (k + 1) (1 - x)).comp x hd_sub
    have hd_full : HasDerivAt (fun y : ℝ ↦ (k.factorial : ℝ) * (1 / (1 - y) ^ (k + 1)))
        ((k.factorial : ℝ) *
          ((0 * (1 - x) ^ (k + 1) - 1 * (((k + 1 : ℕ) : ℝ) * (1 - x) ^ k * (-1))) /
            ((1 - x) ^ (k + 1)) ^ 2)) x :=
      ((hasDerivAt_const x (1 : ℝ)).div hd_pow (pow_ne_zero (k + 1) h1x)).const_mul
        (k.factorial : ℝ)
    rw [hd_full.deriv, Nat.factorial_succ, Nat.cast_mul]
    field_simp [h1x]
    ring

/-- Action of `degEulerFallingOp` on $(1 - x)^{-1}$ for $x \neq 1$:
$\left(x \frac{d}{dx}\right)_{n,\lambda} \left(\frac{1}{1 - x}\right) =
\frac{1}{1 - x} F_{n,\lambda}\left(\frac{x}{1 - x}\right)$. -/
theorem eq_6_degEulerFallingOp (lam : ℝ) (n : ℕ) {x : ℝ} (hx1 : x ≠ 1) :
    degEulerFallingOp lam n (fun t : ℝ ↦ (1 - t)⁻¹) x =
      (1 - x)⁻¹ * (degFubiniPoly lam n).eval (x / (1 - x)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t)⁻¹) x :=
    (contDiff_const.sub contDiff_id).contDiffAt.inv h1x
  rw [degEulerFallingOp_eq_sum lam n hcd, eval_degFubiniPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_inv_one_sub k hx1, div_pow]
  field_simp [h1x]
  ring

/-- Action of $x^{n\lambda}\left(x^{1-\lambda}\frac{d}{dx}\right)^n$ on $(1 - x)^{-1}$ for $x > 0$
with $x \neq 1$:
$x^{n\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^n \left(\frac{1}{1 - x}\right) =
\frac{1}{1 - x} F_{n,\lambda}\left(\frac{x}{1 - x}\right)$. -/
theorem eq_6_degDiffOp (lam : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    x ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] (fun t : ℝ ↦ (1 - t)⁻¹)) x =
      (1 - x)⁻¹ * (degFubiniPoly lam n).eval (x / (1 - x)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t)⁻¹) x :=
    (contDiff_const.sub contDiff_id).contDiffAt.inv h1x
  have h21 := theorem_2_1_real lam n hx hcd
  rw [h21.1, h21.2, eq_6_degEulerFallingOp lam n hx1]

/-- Combined operator-and-series identity for $0 < x < 1$:
$x^{n\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^n \left(\frac{1}{1 - x}\right) =
\frac{1}{1 - x} F_{n,\lambda}\left(\frac{x}{1 - x}\right) =
\sum_{k=0}^{\infty} (k)_{n,\lambda} x^k$. -/
theorem eq_6_tsum (lam : ℝ) (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] (fun t : ℝ ↦ (1 - t)⁻¹)) x =
        (1 - x)⁻¹ * (degFubiniPoly lam n).eval (x / (1 - x)) ∧
      (1 - x)⁻¹ * (degFubiniPoly lam n).eval (x / (1 - x)) =
        ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n * x ^ k := by
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  exact ⟨eq_6_degDiffOp lam n hx0 (ne_of_lt hx1), (eq_6_hasSum lam n habs).tsum_eq.symm⟩

end DegFubiniPoly

/-! ### Shifted degenerate Fubini polynomials and rational-power identity -/

section DegFubiniShiftPoly

/-- The shifted degenerate Fubini polynomial
$S_{n,\lambda}(X; a, b) = b^n \sum_{k=0}^{n} \binom{n}{k}
\left(\frac{a}{b}\right)_{n-k, \lambda/b} F_{k, \lambda/b}(X) \in F[X]$ over a field $F$. -/
noncomputable def degFubiniShiftPoly {F : Type*} [Field F] (lam a b : F) (n : ℕ) : Polynomial F :=
  Polynomial.C (b ^ n) *
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : F) * degenerateDescFactorial (lam / b) (a / b) (n - k)) *
        degFubiniPoly (lam / b) k

/-- Unfolding identity for `degFubiniShiftPoly`. -/
theorem degFubiniShiftPoly_def {F : Type*} [Field F] (lam a b : F) (n : ℕ) :
    degFubiniShiftPoly lam a b n =
      Polynomial.C (b ^ n) *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((n.choose k : F) * degenerateDescFactorial (lam / b) (a / b) (n - k)) *
            degFubiniPoly (lam / b) k := by
  rfl

@[simp]
theorem eval_degFubiniShiftPoly {F : Type*} [Field F] (lam a b x : F) (n : ℕ) :
    (degFubiniShiftPoly lam a b n).eval x =
      b ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : F) * degenerateDescFactorial (lam / b) (a / b) (n - k) *
          (degFubiniPoly (lam / b) k).eval x := by
  rw [degFubiniShiftPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]

@[simp]
theorem degFubiniShiftPoly_zero {F : Type*} [Field F] (lam a b : F) :
    degFubiniShiftPoly lam a b 0 = 1 := by
  simp [degFubiniShiftPoly_def]

/-- Specialization $S_{n,\lambda}(X; 0, 1) = F_{n,\lambda}(X)$ in $F[X]$. -/
theorem degFubiniShiftPoly_zero_one {F : Type*} [Field F] (lam : F) (n : ℕ) :
    degFubiniShiftPoly lam 0 1 n = degFubiniPoly lam n := by
  rw [degFubiniShiftPoly_def, one_pow, map_one, one_mul, div_one, zero_div, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      Polynomial.C ((n.choose k : F) * degenerateDescFactorial lam 0 (n - k)) *
        degFubiniPoly lam k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < n := Finset.mem_range.mp hk
    have hpos : 1 ≤ n - k := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hm, degenerateDescFactorial_zero_arg_succ, mul_zero, map_zero, zero_mul]
  rw [hzero, zero_add, Nat.choose_self, Nat.cast_one, Nat.sub_self, degenerateDescFactorial_zero,
    mul_one, map_one, one_mul]

/-- Differential recurrence for `degFubiniPoly` in $R[X]$:
$F_{n+1,\mu}(X) = (X - n\mu) F_{n,\mu}(X) + X(1 + X) F'_{n,\mu}(X)$. -/
theorem degFubiniPoly_succ {R : Type*} [CommRing R] (mu : R) (n : ℕ) :
    degFubiniPoly mu (n + 1) =
      (Polynomial.X - Polynomial.C ((n : R) * mu)) * degFubiniPoly mu n +
        Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative (degFubiniPoly mu n) := by
  rw [degFubiniPoly_def, degFubiniPoly_def, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Polynomial.X - Polynomial.C ((n : R) * mu)) *
          (Polynomial.C (degStirlingSecond mu n k * (k.factorial : R)) * Polynomial.X ^ k) +
        Polynomial.X * (1 + Polynomial.X) *
          Polynomial.derivative
            (Polynomial.C (degStirlingSecond mu n k * (k.factorial : R)) * Polynomial.X ^ k) =
      Polynomial.C ((((k : R) - (n : R) * mu) * degStirlingSecond mu n k) * (k.factorial : R)) *
          Polynomial.X ^ k +
        Polynomial.C (degStirlingSecond mu n k * ((k + 1).factorial : R)) *
          Polynomial.X ^ (k + 1) := by
    intro k _
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Polynomial.derivative_C, mul_zero, add_zero, Nat.cast_zero,
        zero_sub, Nat.factorial_zero, Nat.cast_one, zero_add, Nat.factorial_one, pow_one,
        map_neg, map_mul]
      ring
    | succ k =>
      rw [Polynomial.derivative_C_mul_X_pow]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        map_mul, map_sub, map_add, map_one]
      have hx1 : (Polynomial.X : Polynomial R) * Polynomial.X ^ k = Polynomial.X ^ (k + 1) := by
        ring
      have hx2 : (Polynomial.X : Polynomial R) * Polynomial.X ^ (k + 1) =
          Polynomial.X ^ (k + 2) := by
        ring
      linear_combination
        Polynomial.C (degStirlingSecond mu n (k + 1)) * Polynomial.C (k.factorial : R) *
          Polynomial.C ((k : R) + 1) * ((1 + Polynomial.X) * hx1) +
        Polynomial.C (degStirlingSecond mu n (k + 1)) * Polynomial.C (k.factorial : R) *
          Polynomial.C ((k : R) + 1) * hx2
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((((k : R) - (n : R) * mu) * degStirlingSecond mu n k) *
            (k.factorial : R)) * Polynomial.X ^ k =
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C ((((k : R) - (n : R) * mu) * degStirlingSecond mu n k) *
            (k.factorial : R)) * Polynomial.X ^ k := by
    symm
    rw [Finset.sum_range_succ, degStirlingSecond_eq_zero_of_lt mu (Nat.lt_succ_self n)]
    simp
  have hsum2 :
      ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (degStirlingSecond mu n k * ((k + 1).factorial : R)) *
            Polynomial.X ^ (k + 1) =
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C ((if k = 0 then 0 else degStirlingSecond mu n (k - 1)) *
            (k.factorial : R)) * Polynomial.X ^ k := by
    symm
    rw [Finset.sum_range_succ']
    simp
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => cases n <;> simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_mul, ← map_add]
    rw [degStirlingSecond_succ_succ]
    congr 2
    push_cast
    ring

/-- Pointwise evaluation form of `degFubiniPoly_succ`:
$F_{n+1,\mu}(u) = (u - n\mu) F_{n,\mu}(u) + u(1 + u) F'_{n,\mu}(u)$. -/
theorem degFubiniPoly_succ_eval {R : Type*} [CommRing R] (mu u : R) (n : ℕ) :
    (degFubiniPoly mu (n + 1)).eval u =
      (u - (n : R) * mu) * (degFubiniPoly mu n).eval u +
        u * (1 + u) * (Polynomial.derivative (degFubiniPoly mu n)).eval u := by
  have h := congrArg (Polynomial.eval u) (degFubiniPoly_succ mu n)
  simpa using h

/-- Differential recurrence for `degFubiniShiftPoly` in $F[X]$ for $b \neq 0$:
$S_{n+1,\lambda}(X; a, b) = (a - n\lambda + b X) S_{n,\lambda}(X; a, b) +
b X (1 + X) S'_{n,\lambda}(X; a, b)$. -/
theorem degFubiniShiftPoly_succ {F : Type*} [Field F] {b : F} (hb : b ≠ 0) (lam a : F)
    (n : ℕ) :
    degFubiniShiftPoly lam a b (n + 1) =
      (Polynomial.C (a - (n : F) * lam) + Polynomial.C b * Polynomial.X) *
          degFubiniShiftPoly lam a b n +
        Polynomial.C b * Polynomial.X * (1 + Polynomial.X) *
          Polynomial.derivative (degFubiniShiftPoly lam a b n) := by
  let mu := lam / b
  let al := a / b
  have ha : a = b * al := (mul_div_cancel₀ a hb).symm
  have hlam : lam = b * mu := (mul_div_cancel₀ lam hb).symm
  rw [degFubiniShiftPoly_def lam a b (n + 1), degFubiniShiftPoly_def lam a b n]
  change Polynomial.C (b ^ (n + 1)) *
      ∑ k ∈ Finset.range (n + 2),
        Polynomial.C (((n + 1).choose k : F) * degenerateDescFactorial mu al (n + 1 - k)) *
          degFubiniPoly mu k =
    (Polynomial.C (a - (n : F) * lam) + Polynomial.C b * Polynomial.X) *
        (Polynomial.C (b ^ n) *
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
              degFubiniPoly mu k) +
      Polynomial.C b * Polynomial.X * (1 + Polynomial.X) *
        Polynomial.derivative
          (Polynomial.C (b ^ n) *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
                degFubiniPoly mu k)
  rw [Polynomial.derivative_C_mul, map_sum]
  have hcoef : Polynomial.C (a - (n : F) * lam) + Polynomial.C b * Polynomial.X =
      Polynomial.C b * (Polynomial.C (al - (n : F) * mu) + Polynomial.X) := by
    rw [ha, hlam]
    simp only [map_sub, map_mul]
    ring
  rw [hcoef]
  have hpull :
      Polynomial.C b * (Polynomial.C (al - (n : F) * mu) + Polynomial.X) *
          (Polynomial.C (b ^ n) *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
                degFubiniPoly mu k) +
        Polynomial.C b * Polynomial.X * (1 + Polynomial.X) *
          (Polynomial.C (b ^ n) *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.derivative
                (Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
                  degFubiniPoly mu k)) =
      Polynomial.C (b ^ (n + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          ((Polynomial.C (al - (n : F) * mu) + Polynomial.X) *
              (Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
                degFubiniPoly mu k) +
            Polynomial.X * (1 + Polynomial.X) *
              Polynomial.derivative
                (Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
                  degFubiniPoly mu k)) := by
    rw [pow_succ, map_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull]
  congr 1
  have hsplit : ∀ k ∈ Finset.range (n + 1),
      (Polynomial.C (al - (n : F) * mu) + Polynomial.X) *
          (Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
            degFubiniPoly mu k) +
        Polynomial.X * (1 + Polynomial.X) *
          Polynomial.derivative
            (Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
              degFubiniPoly mu k) =
      Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k + 1)) *
          degFubiniPoly mu k +
        Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
          degFubiniPoly mu (k + 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : (n : F) = ((n - k : ℕ) : F) + (k : F) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hkn]
    rw [Polynomial.derivative_C_mul, degFubiniPoly_succ mu k,
      degenerateDescFactorial_succ mu al (n - k), hcast]
    simp only [map_add, map_sub, map_mul]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ
      (fun k ↦ Polynomial.C (((n + 1).choose k : F) * degenerateDescFactorial mu al (n + 1 - k)) *
        degFubiniPoly mu k) (n + 1),
    Finset.sum_range_succ'
      (fun k ↦ Polynomial.C (((n + 1).choose k : F) * degenerateDescFactorial mu al (n + 1 - k)) *
        degFubiniPoly mu k) n,
    Finset.sum_range_succ'
      (fun k ↦ Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k + 1)) *
        degFubiniPoly mu k) n,
    Finset.sum_range_succ
      (fun k ↦ Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
        degFubiniPoly mu (k + 1)) n]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, degenerateDescFactorial_zero,
    Nat.choose_zero_right, Nat.sub_zero, Nat.add_sub_add_right]
  have hmid :
      (∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose (k + 1) : F) *
            degenerateDescFactorial mu al (n - (k + 1) + 1)) * degFubiniPoly mu (k + 1)) +
        (∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose k : F) * degenerateDescFactorial mu al (n - k)) *
            degFubiniPoly mu (k + 1)) =
      ∑ k ∈ Finset.range n,
        Polynomial.C (((n + 1).choose (k + 1) : F) * degenerateDescFactorial mu al (n - k)) *
          degFubiniPoly mu (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < n := Finset.mem_range.mp hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
    simp only [map_add, map_mul]
    ring
  linear_combination -hmid

/-- Pointwise evaluation form of `degFubiniShiftPoly_succ` for $b \neq 0$:
$S_{n+1,\lambda}(u; a, b) = (a - n\lambda + b u) S_{n,\lambda}(u; a, b) +
b u (1 + u) S'_{n,\lambda}(u; a, b)$. -/
theorem degFubiniShiftPoly_succ_eval {F : Type*} [Field F] {b : F} (hb : b ≠ 0) (lam a u : F)
    (n : ℕ) :
    (degFubiniShiftPoly lam a b (n + 1)).eval u =
      (a - (n : F) * lam + b * u) * (degFubiniShiftPoly lam a b n).eval u +
        b * u * (1 + u) * (Polynomial.derivative (degFubiniShiftPoly lam a b n)).eval u := by
  have h := congrArg (Polynomial.eval u) (degFubiniShiftPoly_succ hb lam a n)
  simpa [add_assoc] using h

private lemma hasDerivAt_rpow_div_one_sub_rpow (a b : ℝ) {y : ℝ} (hy : 0 < y) (hyb : y ^ b ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ a / (1 - t ^ b))
      ((a * y ^ (a - 1) * (1 - y ^ b) + b * y ^ a * y ^ (b - 1)) / (1 - y ^ b) ^ 2) y := by
  have h1yb : 1 - y ^ b ≠ 0 := sub_ne_zero.mpr hyb.symm
  have hda : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * y ^ (a - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))
  have hdb : HasDerivAt (fun t : ℝ ↦ 1 - t ^ b) (-(b * y ^ (b - 1))) y := by
    have hlin : (fun t : ℝ ↦ 1 - t ^ b) = fun t : ℝ ↦ 1 + (-1 : ℝ) * t ^ b := by
      ext t
      ring
    rw [hlin]
    simpa using
      ((Real.hasDerivAt_rpow_const (p := b) (Or.inl (ne_of_gt hy))).const_mul
        (-1 : ℝ)).const_add (1 : ℝ)
  have hdiv := hda.div hdb h1yb
  convert hdiv using 1
  ring

/-- Action of `degEulerFallingOp` on $t \mapsto \frac{t^a}{1 - t^b}$ for $b \neq 0$, $x > 0$,
and $x^b \neq 1$:
$\left(x \frac{d}{dx}\right)_{n,\lambda} \left(\frac{x^a}{1 - x^b}\right) =
\frac{x^a}{1 - x^b} S_{n,\lambda}\left(\frac{x^b}{1 - x^b}; a, b\right)$. -/
theorem degEulerFallingOp_rpow_div_one_sub_rpow (lam a b : ℝ) (n : ℕ) {x : ℝ}
    (hb : b ≠ 0) (hx : 0 < x) (hxb : x ^ b ≠ 1) :
    degEulerFallingOp lam n (fun t : ℝ ↦ t ^ a / (1 - t ^ b)) x =
      (x ^ a / (1 - x ^ b)) * (degFubiniShiftPoly lam a b n).eval (x ^ b / (1 - x ^ b)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [degEulerFallingOp_succ]
    have hcont_rpow : ContinuousAt (fun y : ℝ ↦ y ^ b) x :=
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx) (n := 0)).continuousAt
    have hev_pos : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds hx
    have hev_ne : ∀ᶠ y in 𝓝 x, y ^ b ≠ 1 := hcont_rpow.eventually_ne hxb
    let g : ℝ → ℝ := fun y ↦ y ^ a / (1 - y ^ b)
    let u : ℝ → ℝ := fun y ↦ y ^ b / (1 - y ^ b)
    let P : Polynomial ℝ := degFubiniShiftPoly lam a b n
    have hloc : degEulerFallingOp lam n g =ᶠ[𝓝 x] fun y ↦ g y * P.eval (u y) := by
      filter_upwards [hev_pos, hev_ne] with y hy hyb
      exact ih hy hyb
    have hdg := hasDerivAt_rpow_div_one_sub_rpow a b hx hxb
    have hdu := hasDerivAt_rpow_div_one_sub_rpow b b hx hxb
    have hdP : HasDerivAt (fun y ↦ P.eval (u y))
        ((Polynomial.derivative P).eval (u x) *
          ((b * x ^ (b - 1) * (1 - x ^ b) + b * x ^ b * x ^ (b - 1)) / (1 - x ^ b) ^ 2)) x :=
      (P.hasDerivAt (u x)).comp x hdu
    have hd_prod : HasDerivAt (fun y ↦ g y * P.eval (u y)) _ x := hdg.mul hdP
    change x * deriv (degEulerFallingOp lam n g) x - (n : ℝ) * lam * degEulerFallingOp lam n g x =
      g x * (degFubiniShiftPoly lam a b (n + 1)).eval (u x)
    rw [hloc.deriv_eq, hd_prod.deriv, ih hx hxb, degFubiniShiftPoly_succ_eval hb lam a (u x) n]
    have hxa : x * x ^ (a - 1) = x ^ a := by
      calc
        x * x ^ (a - 1) = x ^ (1 : ℝ) * x ^ (a - 1) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + (a - 1)) := (Real.rpow_add hx 1 (a - 1)).symm
        _ = x ^ a := by congr 1; ring
    have hxb_pow : x * x ^ (b - 1) = x ^ b := by
      calc
        x * x ^ (b - 1) = x ^ (1 : ℝ) * x ^ (b - 1) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + (b - 1)) := (Real.rpow_add hx 1 (b - 1)).symm
        _ = x ^ b := by congr 1; ring
    have h1xb : 1 - x ^ b ≠ 0 := sub_ne_zero.mpr hxb.symm
    have hxg' : x * ((a * x ^ (a - 1) * (1 - x ^ b) + b * x ^ a * x ^ (b - 1)) /
        (1 - x ^ b) ^ 2) = g x * (a + b * u x) := by
      dsimp [g, u]
      have hnum : x * (a * x ^ (a - 1) * (1 - x ^ b) + b * x ^ a * x ^ (b - 1)) =
          a * (x * x ^ (a - 1)) * (1 - x ^ b) + b * x ^ a * (x * x ^ (b - 1)) := by ring
      rw [← mul_div_assoc, hnum, hxa, hxb_pow]
      field_simp [h1xb]
    have hxu' : x * ((b * x ^ (b - 1) * (1 - x ^ b) + b * x ^ b * x ^ (b - 1)) /
        (1 - x ^ b) ^ 2) = b * u x * (1 + u x) := by
      dsimp [u]
      have hnum : x * (b * x ^ (b - 1) * (1 - x ^ b) + b * x ^ b * x ^ (b - 1)) =
          b * (x * x ^ (b - 1)) * (1 - x ^ b) + b * x ^ b * (x * x ^ (b - 1)) := by ring
      rw [← mul_div_assoc, hnum, hxb_pow]
      field_simp [h1xb]
    change x *
        (((a * x ^ (a - 1) * (1 - x ^ b) + b * x ^ a * x ^ (b - 1)) / (1 - x ^ b) ^ 2) *
            P.eval (u x) +
          g x *
            ((Polynomial.derivative P).eval (u x) *
              ((b * x ^ (b - 1) * (1 - x ^ b) + b * x ^ b * x ^ (b - 1)) /
                (1 - x ^ b) ^ 2))) -
        (n : ℝ) * lam * (g x * P.eval (u x)) =
      g x * ((a - (n : ℝ) * lam + b * u x) * P.eval (u x) +
        b * u x * (1 + u x) * (Polynomial.derivative P).eval (u x))
    linear_combination P.eval (u x) * hxg' + g x * (Polynomial.derivative P).eval (u x) * hxu'

/-- Action of $x^{n\lambda}\left(x^{1-\lambda}\frac{d}{dx}\right)^n$ on $\frac{x^a}{1 - x^b}$ for
$b \neq 0$, $x > 0$, and $x^b \neq 1$:
$x^{n\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^n \left(\frac{x^a}{1 - x^b}\right) =
\frac{x^a}{1 - x^b} S_{n,\lambda}\left(\frac{x^b}{1 - x^b}; a, b\right)$. -/
theorem theorem_2_4 (lam a b : ℝ) (n : ℕ) {x : ℝ}
    (hb : b ≠ 0) (hx : 0 < x) (hxb : x ^ b ≠ 1) :
    x ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] (fun t : ℝ ↦ t ^ a / (1 - t ^ b))) x =
      (x ^ a / (1 - x ^ b)) * (degFubiniShiftPoly lam a b n).eval (x ^ b / (1 - x ^ b)) := by
  have h1xb : 1 - x ^ b ≠ 0 := sub_ne_zero.mpr hxb.symm
  have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ a / (1 - t ^ b)) x :=
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).div
      (contDiffAt_const.sub (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx))) h1xb
  have h21 := theorem_2_1_real lam n hx hcd
  rw [h21.1, h21.2, degEulerFallingOp_rpow_div_one_sub_rpow lam a b n hb hx hxb]

/-- Geometric series expansion $\sum_{k=0}^{\infty} x^{a + b k} = \frac{x^a}{1 - x^b}$ for $x > 0$
with $x^b < 1$. -/
theorem eq_17_hasSum (a b : ℝ) {x : ℝ} (hx : 0 < x) (hxb : x ^ b < 1) :
    HasSum (fun k : ℕ ↦ x ^ (a + b * (k : ℝ))) (x ^ a / (1 - x ^ b)) := by
  have hpos : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have habs : |x ^ b| < 1 := abs_lt.mpr ⟨by linarith, hxb⟩
  have hgeom := (hasSum_geometric_of_abs_lt_one habs).mul_left (x ^ a)
  rw [div_eq_mul_inv]
  have hfun : (fun k : ℕ ↦ x ^ a * (x ^ b) ^ k) = fun k : ℕ ↦ x ^ (a + b * (k : ℝ)) := by
    ext k
    rw [Real.rpow_add hx, Real.rpow_mul (le_of_lt hx), Real.rpow_natCast]
  rwa [hfun] at hgeom

/-- Series expansion of $\frac{x^a}{1 - x^b} S_{n,\lambda}\left(\frac{x^b}{1 - x^b}; a, b\right)$
for $b \neq 0$, $x > 0$, and $x^b < 1$:
$\sum_{k=0}^{\infty} (a + b k)_{n,\lambda} x^{a + b k} =
\frac{x^a}{1 - x^b} S_{n,\lambda}\left(\frac{x^b}{1 - x^b}; a, b\right)$. -/
theorem theorem_2_4_hasSum (lam a b : ℝ) (n : ℕ) {x : ℝ}
    (hb : b ≠ 0) (hx : 0 < x) (hxb : x ^ b < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (a + b * (k : ℝ)) n * x ^ (a + b * (k : ℝ)))
      ((x ^ a / (1 - x ^ b)) * (degFubiniShiftPoly lam a b n).eval (x ^ b / (1 - x ^ b))) := by
  have hpos : 0 < x ^ b := Real.rpow_pos_of_pos hx b
  have habs : |x ^ b| < 1 := abs_lt.mpr ⟨by linarith, hxb⟩
  have hsum : HasSum
      (fun k : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
        (x ^ a * b ^ n * (n.choose l : ℝ) *
          degenerateDescFactorial (lam / b) (a / b) (n - l)) *
          (degenerateDescFactorial (lam / b) (k : ℝ) l * (x ^ b) ^ k))
      (∑ l ∈ Finset.range (n + 1),
        (x ^ a * b ^ n * (n.choose l : ℝ) *
          degenerateDescFactorial (lam / b) (a / b) (n - l)) *
          ((1 - x ^ b)⁻¹ * (degFubiniPoly (lam / b) l).eval (x ^ b / (1 - x ^ b)))) :=
    hasSum_sum fun l _ ↦
      (eq_6_hasSum (lam / b) l habs).mul_left
        (x ^ a * b ^ n * (n.choose l : ℝ) * degenerateDescFactorial (lam / b) (a / b) (n - l))
  have hfun : (fun k : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
        (x ^ a * b ^ n * (n.choose l : ℝ) *
          degenerateDescFactorial (lam / b) (a / b) (n - l)) *
          (degenerateDescFactorial (lam / b) (k : ℝ) l * (x ^ b) ^ k)) =
      fun k : ℕ ↦ degenerateDescFactorial lam (a + b * (k : ℝ)) n * x ^ (a + b * (k : ℝ)) := by
    ext k
    have hdiv : (a + b * (k : ℝ)) / b = (k : ℝ) + a / b := by
      field_simp [hb]
      ring
    rw [degenerateDescFactorial_div hb lam (a + b * (k : ℝ)) n, hdiv,
      degenerateDescFactorial_add (lam / b) (k : ℝ) (a / b) n,
      Real.rpow_add hx, Real.rpow_mul (le_of_lt hx), Real.rpow_natCast,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hval : (∑ l ∈ Finset.range (n + 1),
        (x ^ a * b ^ n * (n.choose l : ℝ) *
          degenerateDescFactorial (lam / b) (a / b) (n - l)) *
          ((1 - x ^ b)⁻¹ * (degFubiniPoly (lam / b) l).eval (x ^ b / (1 - x ^ b)))) =
      (x ^ a / (1 - x ^ b)) * (degFubiniShiftPoly lam a b n).eval (x ^ b / (1 - x ^ b)) := by
    rw [eval_degFubiniShiftPoly, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rwa [hfun, hval] at hsum

/-- Combined operator-and-`tsum` identity for $b \neq 0$, $x > 0$, and $x^b < 1$:
$x^{n\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^n \left(\frac{x^a}{1 - x^b}\right) =
\sum_{k=0}^{\infty} (a + b k)_{n,\lambda} x^{a + b k} =
\frac{x^a}{1 - x^b} S_{n,\lambda}\left(\frac{x^b}{1 - x^b}; a, b\right)$. -/
theorem theorem_2_4_tsum (lam a b : ℝ) (n : ℕ) {x : ℝ}
    (hb : b ≠ 0) (hx : 0 < x) (hxb : x ^ b < 1) :
    x ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] (fun t : ℝ ↦ t ^ a / (1 - t ^ b))) x =
        ∑' k : ℕ, degenerateDescFactorial lam (a + b * (k : ℝ)) n * x ^ (a + b * (k : ℝ)) ∧
      (∑' k : ℕ, degenerateDescFactorial lam (a + b * (k : ℝ)) n * x ^ (a + b * (k : ℝ))) =
        (x ^ a / (1 - x ^ b)) * (degFubiniShiftPoly lam a b n).eval (x ^ b / (1 - x ^ b)) := by
  have htsum := (theorem_2_4_hasSum lam a b n hb hx hxb).tsum_eq
  refine ⟨?_, htsum⟩
  rw [htsum]
  exact theorem_2_4 lam a b n hb hx (ne_of_lt hxb)

end DegFubiniShiftPoly

end Papers.arxiv_2608_12927
