module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenming Tang and Hao Zhong,
   "Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products",
   arXiv:2607.11113 (dated 2026-07-13), https://arxiv.org/abs/2607.11113.
   Original paper copyright (c) 2026 Zhenming Tang and Hao Zhong, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Bisnomial.PolynomialConvention
public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import PaperLib.NumberTheory.LegendreSymbol.JacobiSymbol
public import PaperLib.NumberTheory.Supercongruence.Wolstenholme
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Higher-Order Reciprocal Sums and Lehmer-Type Products

This module defines the fundamental arithmetic functions, truncated reciprocal power sums,
complete exponential Bell polynomials, and Lehmer-type binomial products used in Zhenming Tang
and Hao Zhong, *Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type
Products* (`arXiv:2607.11113`, dated `2026-07-13`).

## Main declarations

- `Papers.arxiv_2607_11113.jacobiModSign`: the residue sign character $J_e(n)$ taking
  value $1$ when $n \equiv 1 \pmod e$ and $-1$ when $n \equiv e - 1 \pmod e$ (and $0$ otherwise),
  together with multiplicativity for $e \in \{2, 3, 4, 6\}$ and bridges to `jacobiSym _ 3` and
  `ZMod.χ₄`.
- `Papers.arxiv_2607_11113.genTotient`: generalized Euler totient
  $\varphi_f^{(k)}(n) = \sum_{d \mid n} (n/d)^k f(d) \mu(d)$, with its Euler-product formula for
  multiplicative $f$ and Jordan-totient specialization.
- `Papers.arxiv_2607_11113.truncCoprimeCount`: truncated coprime count $\varphi_e(n)$ of
  integers $1 \le r \le \lfloor n / e \rfloor$ coprime to $n$.
- `Papers.arxiv_2607_11113.recipPowerSum`: truncated reciprocal power sum
  $S_m(n) = \sum_{1 \le r \le \lfloor n / e \rfloor,\, (r, n) = 1} r^{-m}$ and its integrality.
- `Papers.arxiv_2607_11113.completeExpBellPoly`: complete exponential Bell polynomial
  $\bar{B}_m(a_1, \dots, a_m)$ built from `Combinatorics.expBellPoly`, with explicit low-degree
  evaluations.
- `Papers.arxiv_2607_11113.lehmerRecurrenceCoeff`: recursive coefficients $C_t$ of the
  higher-order Lehmer product expansion.
- `Papers.arxiv_2607_11113.lehmerTruncProd`, `Papers.arxiv_2607_11113.genLehmerBinom`:
  truncated rational product $T_n = \prod_{(r,n)=1} \frac{kn - r}{r}$ and binomial coefficient
  $G_e(n) = \binom{kn - 1}{\lfloor n / e \rfloor}$.

## Source correspondence

- Section 1 (`lines 65–88`): `jacobiModSign`, `genTotient`, `genTotient_const_one_eq_jordanTotient`,
  `genTotient_eq_prod_primeFactors`.
- Section 2.1: `recipPowerSum`, `recipPowerSum_prime_pow_eq`.
- Section 3 (`\label{eq:46}`–`\label{eq:47}`): `truncCoprimeCount`,
  `completeExpBellPoly`, `lehmerRecurrenceCoeff`, `lehmerTruncProd`, `genLehmerBinom`.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source discrepancies regarding the prose
identification of $J_e(n)$ with the Jacobi symbol $\left(\frac{n}{e}\right)$.
-/

@[expose] public section

namespace Papers.arxiv_2607_11113

open Finset

/-! ### 1. Residue Sign Character $J_e(n)$ -/

/-- Piecewise residue sign character $J_e(n)$ taking value $1$ if $n \equiv 1 \pmod e$, $-1$ if
$n \equiv e - 1 \pmod e$ (and $n \not\equiv 1 \pmod e$), and $0$ otherwise. For $e \in \{2, 3, 4,
6\}$ and $\gcd(n, 6) = 1$, this matches the piecewise specification of $J_e(n)$ in the paper. -/
def jacobiModSign (e n : ℕ) : ℤ :=
  if n % e = 1 then 1 else if n % e = e - 1 then -1 else 0

/-- Definitional unfolding of `jacobiModSign`. -/
theorem jacobiModSign_def (e n : ℕ) :
    jacobiModSign e n = if n % e = 1 then 1 else if n % e = e - 1 then -1 else 0 :=
  rfl

/-- At $n = 1$, `jacobiModSign e 1 = 1` for every $e \ge 2$. -/
@[simp, grind =]
theorem jacobiModSign_one {e : ℕ} (he : 2 ≤ e) : jacobiModSign e 1 = 1 := by
  rw [jacobiModSign_def, Nat.mod_eq_of_lt (by omega), ite_eq_left rfl]

/-- If $n \equiv 1 \pmod e$ and $2 \le e$, then `jacobiModSign e n = 1`. -/
theorem jacobiModSign_of_modEq_one {e n : ℕ} (he : 2 ≤ e) (hn : n ≡ 1 [MOD e]) :
    jacobiModSign e n = 1 := by
  have hmod : n % e = 1 := by
    have h : n % e = 1 % e := hn
    rwa [Nat.mod_eq_of_lt (show 1 < e by omega)] at h
  rw [jacobiModSign_def, ite_eq_left hmod]

/-- If $n \equiv e - 1 \pmod e$ and $3 \le e$, then `jacobiModSign e n = -1`. -/
theorem jacobiModSign_of_modEq_sub_one {e n : ℕ} (he : 3 ≤ e) (hn : n ≡ e - 1 [MOD e]) :
    jacobiModSign e n = -1 := by
  have hmod : n % e = e - 1 := by
    have h : n % e = (e - 1) % e := hn
    rwa [Nat.mod_eq_of_lt (show e - 1 < e by omega)] at h
  rw [jacobiModSign_def, ite_eq_right (by omega : n % e ≠ 1), ite_eq_left hmod]

/-- Every $n$ coprime to $e \in \{2, 3, 4, 6\}$ satisfies $n \bmod e = 1$ or $n \bmod e = e - 1$. -/
theorem emod_eq_one_or_sub_one_of_mem {e n : ℕ} (he : e ∈ ({2, 3, 4, 6} : Finset ℕ))
    (hn : n.Coprime e) : n % e = 1 ∨ n % e = e - 1 := by
  have hcop : (n % e).Coprime e := (ZMod.coprime_mod_iff_coprime n e).mpr hn
  rcases Finset.mem_insert.mp he with rfl | he
  · have hlt := Nat.mod_lt n (by decide : 0 < 2)
    have hne0 : n % 2 ≠ 0 := fun h0 ↦ by rw [h0] at hcop; simp at hcop
    omega
  rcases Finset.mem_insert.mp he with rfl | he
  · have hlt := Nat.mod_lt n (by decide : 0 < 3)
    have hne0 : n % 3 ≠ 0 := fun h0 ↦ by rw [h0] at hcop; simp at hcop
    omega
  rcases Finset.mem_insert.mp he with rfl | he
  · have hlt := Nat.mod_lt n (by decide : 0 < 4)
    have h0 : n % 4 ≠ 0 := fun h ↦ by rw [h] at hcop; simp at hcop
    have h2 : n % 4 ≠ 2 := fun h ↦ by rw [h] at hcop; simp [Nat.Coprime] at hcop
    omega
  · rw [Finset.mem_singleton] at he; subst he
    have hlt := Nat.mod_lt n (by decide : 0 < 6)
    have h0 : n % 6 ≠ 0 := fun h ↦ by rw [h] at hcop; simp at hcop
    have h2 : n % 6 ≠ 2 := fun h ↦ by rw [h] at hcop; simp [Nat.Coprime] at hcop
    have h3 : n % 6 ≠ 3 := fun h ↦ by rw [h] at hcop; simp [Nat.Coprime] at hcop
    have h4 : n % 6 ≠ 4 := fun h ↦ by rw [h] at hcop; simp [Nat.Coprime] at hcop
    omega

/-- Coprimality with $6$ implies coprimality with every $e \in \{2, 3, 4, 6\}$. -/
theorem coprime_of_coprime_six {e n : ℕ} (he : e ∈ ({2, 3, 4, 6} : Finset ℕ))
    (hn : n.Coprime 6) : n.Coprime e := by
  have h2 : n.Coprime 2 := hn.coprime_dvd_right (by decide : 2 ∣ 6)
  have h3 : n.Coprime 3 := hn.coprime_dvd_right (by decide : 3 ∣ 6)
  rcases Finset.mem_insert.mp he with rfl | he
  · exact h2
  rcases Finset.mem_insert.mp he with rfl | he
  · exact h3
  rcases Finset.mem_insert.mp he with rfl | he
  · exact show n.Coprime (2 * 2) from h2.mul_right h2
  · rw [Finset.mem_singleton] at he; subst he; exact hn

/-- For $e \in \{2, 3, 4, 6\}$ and integers $a, b$ coprime to $e$, `jacobiModSign e` is
completely multiplicative: $J_e(a b) = J_e(a) J_e(b)$. -/
theorem jacobiModSign_mul {e a b : ℕ} (he : e ∈ ({2, 3, 4, 6} : Finset ℕ))
    (ha : a.Coprime e) (hb : b.Coprime e) :
    jacobiModSign e (a * b) = jacobiModSign e a * jacobiModSign e b := by
  have he2 : 2 ≤ e := by
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    · rw [Finset.mem_singleton] at he; omega
  rcases emod_eq_one_or_sub_one_of_mem he ha with ha1 | ha_sub <;>
    rcases emod_eq_one_or_sub_one_of_mem he hb with hb1 | hb_sub
  · have hmod : (a * b) % e = 1 := by
      rw [Nat.mul_mod, ha1, hb1, mul_one, Nat.mod_eq_of_lt (by omega)]
    rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha1, hb1]; simp
  · have hmod : (a * b) % e = e - 1 := by
      rw [Nat.mul_mod, ha1, hb_sub, one_mul, Nat.mod_eq_of_lt (by omega)]
    rcases eq_or_ne e 2 with rfl | he3
    · rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha1, hb_sub]
      norm_num
    · rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha1, hb_sub]
      simp [show e - 1 ≠ 1 by omega]
  · have hmod : (a * b) % e = e - 1 := by
      rw [Nat.mul_mod, ha_sub, hb1, mul_one, Nat.mod_eq_of_lt (by omega)]
    rcases eq_or_ne e 2 with rfl | he3
    · rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha_sub, hb1]
      norm_num
    · rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha_sub, hb1]
      simp [show e - 1 ≠ 1 by omega]
  · have he_sq : (e - 1) * (e - 1) = (e - 2) * e + 1 := by
      zify [show 1 ≤ e by omega, show 2 ≤ e by omega]; ring
    have hmod : (a * b) % e = 1 := by
      rw [Nat.mul_mod, ha_sub, hb_sub, he_sq, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rcases eq_or_ne e 2 with rfl | he3
    · rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha_sub, hb_sub]
      norm_num
    · rw [jacobiModSign_def, jacobiModSign_def, jacobiModSign_def, hmod, ha_sub, hb_sub]
      simp [show e - 1 ≠ 1 by omega]

/-- For $e \in \{2, 3, 4, 6\}$ and $a$ coprime to $e$, $J_e(a)^2 = 1$. -/
theorem jacobiModSign_sq {e a : ℕ} (he : e ∈ ({2, 3, 4, 6} : Finset ℕ))
    (ha : a.Coprime e) : jacobiModSign e a ^ 2 = 1 := by
  rcases emod_eq_one_or_sub_one_of_mem he ha with h1 | hsub
  · rw [jacobiModSign_def, ite_eq_left h1, one_pow]
  · rw [jacobiModSign_def]
    split_ifs <;> norm_num

/-- At $e = 2$, `jacobiModSign 2 n = 1` for every odd $n$. -/
theorem jacobiModSign_two_of_odd {n : ℕ} (hn : n.Coprime 2) : jacobiModSign 2 n = 1 := by
  have hmod : n % 2 = 1 := by
    have := emod_eq_one_or_sub_one_of_mem (by decide) hn; omega
  rw [jacobiModSign_def, ite_eq_left hmod]

/-- At $e = 3$, `jacobiModSign 3 n` agrees with the Jacobi symbol `jacobiSym n 3` when
$\gcd(n, 3) = 1$. -/
theorem jacobiModSign_three_eq_jacobiSym {n : ℕ} (hn : n.Coprime 3) :
    jacobiModSign 3 n = jacobiSym n 3 := by
  have hmod : n % 3 = 1 ∨ n % 3 = 2 :=
    emod_eq_one_or_sub_one_of_mem (by decide) hn
  rw [jacobiSym.mod_left (n : ℤ) 3]
  have hcast : ((n : ℤ) % (3 : ℕ)) = ((n % 3 : ℕ) : ℤ) := Int.natCast_emod n 3
  rw [hcast]
  rcases hmod with h1 | h2
  · rw [h1, jacobiModSign_of_modEq_one (by decide) (by simpa [Nat.ModEq] using h1)]
    norm_num [jacobiSym]
  · rw [h2, jacobiModSign_of_modEq_sub_one (by decide) (by simpa [Nat.ModEq] using h2),
      show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num

/-- At $e = 4$, `jacobiModSign 4 n` agrees with Dirichlet's character `ZMod.χ₄ n` for odd $n$. -/
theorem jacobiModSign_four_eq_chi4 {n : ℕ} (hn : n.Coprime 2) :
    jacobiModSign 4 n = ZMod.χ₄ n := by
  have hn4 : n.Coprime 4 := show n.Coprime (2 * 2) from hn.mul_right hn
  rcases emod_eq_one_or_sub_one_of_mem (by decide) hn4 with h1 | h3
  · rw [jacobiModSign_of_modEq_one (by decide) (by simpa [Nat.ModEq] using h1),
      ZMod.χ₄_nat_one_mod_four h1]
  · rw [jacobiModSign_of_modEq_sub_one (by decide) (by simpa [Nat.ModEq] using h3),
      ZMod.χ₄_nat_three_mod_four h3]

/-! ### 2. Generalized Euler Totient $\varphi_f^{(k)}(n)$ -/

/-- Generalized Euler totient $\varphi_f^{(k)}(n) = \sum_{d \mid n} (n / d)^k f(d) \mu(d)$ for an
arithmetic weight $f : \mathbb{N} \to \mathbb{Q}$ and integer exponent $k \in \mathbb{Z}$. -/
def genTotient (f : ℕ → ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ k * f d * (ArithmeticFunction.moebius d : ℚ)

/-- Definitional unfolding of `genTotient`. -/
theorem genTotient_def (f : ℕ → ℚ) (k : ℤ) (n : ℕ) :
    genTotient f k n =
      ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ^ k * f d * (ArithmeticFunction.moebius d : ℚ) :=
  rfl

/-- At $n = 0$, `genTotient f k 0 = 0`. -/
@[simp, grind =]
theorem genTotient_zero (f : ℕ → ℚ) (k : ℤ) : genTotient f k 0 = 0 := by
  simp [genTotient]

/-- At $n = 1$, `genTotient f k 1 = f 1`. -/
@[simp, grind =]
theorem genTotient_one (f : ℕ → ℚ) (k : ℤ) : genTotient f k 1 = f 1 := by
  simp [genTotient]

/-- When $f \equiv 1$ and $k \in \mathbb{N}$, `genTotient` coincides with Jordan's totient
`ArithmeticFunction.jordanTotient k n`. -/
theorem genTotient_const_one_eq_jordanTotient (k n : ℕ) :
    genTotient (fun _ ↦ 1) (k : ℤ) n = (ArithmeticFunction.jordanTotient k n : ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hcast := congrFun (congrArg DFunLike.coe
    (ArithmeticFunction.coe_jordanTotient_eq_pow_mul_moebius (R := ℚ) k)) n
  rw [ArithmeticFunction.natCoe_apply] at hcast
  rw [hcast, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b ↦ (ArithmeticFunction.pow k : ArithmeticFunction ℚ) a *
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) b)]
  rw [genTotient_def, ← Nat.sum_div_divisors]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hn_div_div : n / (n / d) = d := Nat.div_div_self hdvd hn0
  rw [hn_div_div, ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
    ite_eq_right (fun hc ↦ (Nat.ne_of_gt hd_pos) hc.2), ArithmeticFunction.intCoe_apply,
    zpow_natCast, mul_one, Nat.cast_pow]

/-- Euler-product representation for `genTotient`: if $n \ne 0$, $f(1) = 1$, and $f$ is
multiplicative on coprime arguments, then
$\varphi_f^{(k)}(n) = n^k \prod_{p \mid n} \bigl(1 - f(p) p^{-k}\bigr)$. -/
theorem genTotient_eq_prod_primeFactors {f : ℕ → ℚ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b)
    (k : ℤ) {n : ℕ} (hn : n ≠ 0) :
    genTotient f k n =
      (n : ℚ) ^ k * ∏ p ∈ n.primeFactors, (1 - f p * (p : ℚ) ^ (-k)) := by
  rw [genTotient_def]
  have hterm : ∀ d ∈ n.divisors,
      ((n / d : ℕ) : ℚ) ^ k * f d * (ArithmeticFunction.moebius d : ℚ) =
        (n : ℚ) ^ k * ((ArithmeticFunction.moebius d : ℚ) * ((d : ℚ) ^ (-k) * f d)) := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hnd : ((n / d : ℕ) : ℚ) = (n : ℚ) / (d : ℚ) := Nat.cast_div hdvd hd0
    rw [hnd, div_eq_mul_inv, mul_zpow, inv_zpow, zpow_neg]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  let g : ArithmeticFunction ℚ := ⟨fun d ↦ if d = 0 then 0 else (d : ℚ) ^ (-k) * f d, rfl⟩
  have hg : g.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [g, hf1], fun {a b} ha hb hab ↦ ?_⟩
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte, Nat.cast_mul,
      mul_zpow, hfmul hab]
    ring
  have hprod := hg.prodPrimeFactors_one_sub g hn
  have hlhs : ∏ p ∈ n.primeFactors, (1 - f p * (p : ℚ) ^ (-k)) =
      ∏ p ∈ n.primeFactors, (1 - g p) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp only [g, ArithmeticFunction.coe_mk, ite_eq_right hp0]
    ring
  have hrhs : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * g d) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℚ) * ((d : ℚ) ^ (-k) * f d) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp only [g, ArithmeticFunction.coe_mk, ite_eq_right hd0]
  rw [hlhs, hprod, hrhs]

/-- Prime-factor product identity $n^k \varphi_1^{(-k)}(n) = \prod_{p \mid n} (1 - p^k)$ for
$n \ne 0$ and $k \in \mathbb{Z}$. -/
theorem pow_mul_genTotient_one {k : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) ^ k * genTotient (fun _ ↦ 1) (-k) n =
      ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ k) := by
  have hprod := genTotient_eq_prod_primeFactors (f := fun _ ↦ (1 : ℚ)) rfl
    (fun _ ↦ (mul_one 1).symm) (-k) hn
  rw [hprod, ← mul_assoc, ← zpow_add₀ (Nat.cast_ne_zero.mpr hn), add_neg_cancel, zpow_zero,
    one_mul]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [one_mul, neg_neg]

/-- Prime-factor product identity
$n^k \varphi_{J_e}^{(-k)}(n) = \prod_{p \mid n} (1 - J_e(p) p^k)$ for $e \in \{2, 3, 4, 6\}$,
$\gcd(n, 6) = 1$, $n \ne 0$, and $k \in \mathbb{Z}$. -/
theorem pow_mul_genTotient_jacobi {e : ℕ} (he : e ∈ ({2, 3, 4, 6} : Finset ℕ))
    (k : ℤ) {n : ℕ} (hn : n ≠ 0) (hn6 : n.Coprime 6) :
    (n : ℚ) ^ k * genTotient (fun d ↦ (jacobiModSign e d : ℚ)) (-k) n =
      ∏ p ∈ n.primeFactors, (1 - (jacobiModSign e p : ℚ) * (p : ℚ) ^ k) := by
  let f : ℕ → ℚ := fun d ↦ if d.Coprime e then (jacobiModSign e d : ℚ) else 0
  have he2 : 2 ≤ e := by
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    · rw [Finset.mem_singleton] at he; omega
  have hf1 : f 1 = 1 := by simp [f, jacobiModSign_one he2]
  have hfmul : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b := by
    intro a b _
    by_cases ha : a.Coprime e <;> by_cases hb : b.Coprime e
    · have hab : (a * b).Coprime e := ha.mul_left hb
      simp only [f, ite_eq_left hab, ite_eq_left ha, ite_eq_left hb]
      exact_mod_cast jacobiModSign_mul he ha hb
    · have hab : ¬ (a * b).Coprime e := fun h ↦ hb (Nat.coprime_mul_iff_left.mp h).2
      simp [f, hab, hb]
    · have hab : ¬ (a * b).Coprime e := fun h ↦ ha (Nat.coprime_mul_iff_left.mp h).1
      simp [f, hab, ha]
    · have hab : ¬ (a * b).Coprime e := fun h ↦ ha (Nat.coprime_mul_iff_left.mp h).1
      simp [f, hab, ha]
  have hne : n.Coprime e := coprime_of_coprime_six he hn6
  have hgen : genTotient (fun d ↦ (jacobiModSign e d : ℚ)) (-k) n = genTotient f (-k) n := by
    rw [genTotient_def, genTotient_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdcop : d.Coprime e := hne.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    simp [f, hdcop]
  rw [hgen, genTotient_eq_prod_primeFactors hf1 hfmul (-k) hn, ← mul_assoc,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr hn), add_neg_cancel, zpow_zero, one_mul]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpcop : p.Coprime e := hne.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  simp [f, hpcop]

/-! ### 3. Truncated Coprime Count $\varphi_e(n)$ and Reciprocal Power Sums $S_m(n)$ -/

/-- Truncated coprime count
$\varphi_e(n) = \#\{1 \le r \le \lfloor n / e \rfloor : (r, n) = 1\}$. -/
def truncCoprimeCount (e n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n)).card

/-- Definitional unfolding of `truncCoprimeCount`. -/
theorem truncCoprimeCount_def (e n : ℕ) :
    truncCoprimeCount e n = ((Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n)).card :=
  rfl

/-- At $n = 0$, `truncCoprimeCount e 0 = 0`. -/
@[simp, grind =]
theorem truncCoprimeCount_zero_right (e : ℕ) : truncCoprimeCount e 0 = 0 := by
  simp [truncCoprimeCount]

/-- At $e = 0$, `truncCoprimeCount 0 n = 0`. -/
@[simp, grind =]
theorem truncCoprimeCount_zero_left (n : ℕ) : truncCoprimeCount 0 n = 0 := by
  simp [truncCoprimeCount]

/-- For every odd $n > 1$, $\varphi_2(n) = \varphi(n) / 2$ (specifically $2 \varphi_2(n) =
\varphi(n)$). -/
theorem two_mul_truncCoprimeCount_two {n : ℕ} (hn1 : 1 < n) (hnOdd : n % 2 = 1) :
    2 * truncCoprimeCount 2 n = n.totient := by
  rw [truncCoprimeCount_def, Nat.totient_eq_card_coprime]
  set s₁ := (Finset.Icc 1 (n / 2)).filter (fun r ↦ r.Coprime n)
  set s₂ := (Finset.Icc (n / 2 + 1) (n - 1)).filter (fun r ↦ r.Coprime n)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
    omega
  have hunion : s₁ ∪ s₂ = (Finset.range n).filter (fun r ↦ n.Coprime r) := by
    ext r
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro (⟨⟨hr1, hr2⟩, hcop⟩ | ⟨⟨hr1, hr2⟩, hcop⟩)
      · exact ⟨by omega, hcop.symm⟩
      · exact ⟨by omega, hcop.symm⟩
    · rintro ⟨hrn, hcop⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hcop
        omega
      by_cases hle : r ≤ n / 2
      · left; exact ⟨⟨by omega, hle⟩, hcop.symm⟩
      · right; exact ⟨⟨by omega, by omega⟩, hcop.symm⟩
  have hbij : s₁.card = s₂.card := by
    refine Finset.card_bij (fun r _ ↦ n - r) ?_ ?_ ?_
    · intro r hr
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Nat.coprime_self_sub_left (show r ≤ n by omega)).mpr hr.2
    · intro a ha b hb hab
      simp only [s₁, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro y hy
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      refine ⟨n - y, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      exact (Nat.coprime_self_sub_left (show y ≤ n by omega)).mpr hy.2
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij, two_mul]

/-- Exact half-totient formula $\varphi_2(n) = \varphi(n) / 2$ for odd $n > 1$. -/
theorem truncCoprimeCount_two_eq_totient_div_two {n : ℕ} (hn1 : 1 < n) (hnOdd : n % 2 = 1) :
    truncCoprimeCount 2 n = n.totient / 2 := by
  have h := two_mul_truncCoprimeCount_two hn1 hnOdd
  omega

/-- Truncated reciprocal power sum
$S_m(n) = \sum_{\substack{r = 1 \\ (r, n) = 1}}^{\lfloor n / e \rfloor} r^{-m} \in \mathbb{Q}$,
parameterized by denominator step $e \in \mathbb{N}$, integer exponent $m \in \mathbb{Z}$, and
modulus $n \in \mathbb{N}$. -/
def recipPowerSum (e : ℕ) (m : ℤ) (n : ℕ) : ℚ :=
  ∑ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n), ((r : ℚ) ^ m)⁻¹

/-- Definitional unfolding of `recipPowerSum`. -/
theorem recipPowerSum_def (e : ℕ) (m : ℤ) (n : ℕ) :
    recipPowerSum e m n =
      ∑ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n), ((r : ℚ) ^ m)⁻¹ :=
  rfl

/-- At $n = 0$, `recipPowerSum e m 0 = 0`. -/
@[simp, grind =]
theorem recipPowerSum_zero_right (e : ℕ) (m : ℤ) : recipPowerSum e m 0 = 0 := by
  simp [recipPowerSum]

/-- At $e = 0$, `recipPowerSum 0 m n = 0`. -/
@[simp, grind =]
theorem recipPowerSum_zero_left (m : ℤ) (n : ℕ) : recipPowerSum 0 m n = 0 := by
  simp [recipPowerSum]

/-- At $m = 0$, `recipPowerSum e 0 n = truncCoprimeCount e n`. -/
@[simp, grind =]
theorem recipPowerSum_zero_mid (e n : ℕ) :
    recipPowerSum e 0 n = (truncCoprimeCount e n : ℚ) := by
  simp [recipPowerSum, truncCoprimeCount]

/-- Prime-power specialization of `recipPowerSum`: for prime $p$ and $l \ge 1$, coprimality with
$p^l$ reduces to $p \nmid r$, matching Eq. (7) of the paper. -/
theorem recipPowerSum_prime_pow_eq (e : ℕ) (m : ℤ) {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) :
    recipPowerSum e m (p ^ l) =
      ∑ r ∈ (Finset.Icc 1 (p ^ l / e)).filter (fun r ↦ ¬ p ∣ r), ((r : ℚ) ^ m)⁻¹ := by
  rw [recipPowerSum_def]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro _
  rw [Nat.coprime_pow_right_iff hl, Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- For every divisor $M \mid n$ (in particular $M = n$, $M = n^K$, or $M = p^l \mid n$), the
truncated reciprocal power sum `recipPowerSum e m n` is $M$-integral. -/
theorem isModIntegral_recipPowerSum (e : ℕ) (m : ℤ) {M n : ℕ} (hMn : M ∣ n) :
    Rat.IsModIntegral M (recipPowerSum e m n) := by
  rw [recipPowerSum_def]
  refine Rat.isModIntegral_sum _ _ fun r hr ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hr
  have hr_pos : 0 < r := hr.1.1
  have hrcop : r.Coprime M := hr.2.coprime_dvd_right hMn
  cases m with
  | ofNat k =>
    change Rat.IsModIntegral M (((r : ℚ) ^ (k : ℤ))⁻¹)
    rw [zpow_natCast]
    have hrk0 : r ^ k ≠ 0 := pow_ne_zero k hr_pos.ne'
    have hEq : (((r : ℚ) ^ k)⁻¹) = (1 : ℚ) / (((r ^ k : ℕ) : ℚ)) := by
      push_cast; rw [one_div]
    rw [hEq]
    exact (Rat.isModIntegral_one M).div_natCast hrk0 (hrcop.pow_left k)
  | negSucc k =>
    rw [zpow_negSucc, inv_inv]
    exact (Rat.isModIntegral_natCast M r).pow (k + 1)

/-! ### 4. Complete Exponential Bell Polynomials and Recurrence Coefficients -/

/-- Complete exponential Bell polynomial $\bar{B}_m(a_1, \dots, a_m)$ over $\mathbb{Q}$, defined
by summing `Combinatorics.expBellPoly m k a` for $0 \le k \le m$. -/
noncomputable def completeExpBellPoly (m : ℕ) (a : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), PaperLib.Combinatorics.expBellPoly m k a

/-- Definitional unfolding of `completeExpBellPoly`. -/
theorem completeExpBellPoly_def (m : ℕ) (a : ℕ → ℚ) :
    completeExpBellPoly m a =
      ∑ k ∈ Finset.range (m + 1), PaperLib.Combinatorics.expBellPoly m k a :=
  rfl

/-- Base value $\bar{B}_0(a) = 1$. -/
@[simp, grind =]
theorem completeExpBellPoly_zero (a : ℕ → ℚ) : completeExpBellPoly 0 a = 1 := by
  rw [completeExpBellPoly_def, Finset.sum_range_one,
    PaperLib.Combinatorics.expBellPoly_zero_zero]

/-- Explicit first complete exponential Bell polynomial: $\bar{B}_1(a) = a_1$. -/
@[simp, grind =]
theorem completeExpBellPoly_one (a : ℕ → ℚ) : completeExpBellPoly 1 a = a 1 := by
  rw [completeExpBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
    PaperLib.Combinatorics.expBellPoly_succ_zero, PaperLib.Combinatorics.expBellPoly_self,
    zero_add, pow_one]

/-- Explicit second complete exponential Bell polynomial:
$\bar{B}_2(a) = a_1^2 + a_2$. -/
theorem completeExpBellPoly_two (a : ℕ → ℚ) : completeExpBellPoly 2 a = a 1 ^ 2 + a 2 := by
  rw [completeExpBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [PaperLib.Combinatorics.expBellPoly_succ_zero,
    PaperLib.Combinatorics.expBellPoly_self, zero_add]
  have h1 : PaperLib.Combinatorics.expBellPoly 2 1 a = a 2 := by
    rw [PaperLib.Combinatorics.expBellPoly_def, ordBellPoly_two_one]
    norm_num [Nat.factorial]
    ring
  rw [h1]
  ring

/-- Explicit third complete exponential Bell polynomial:
$\bar{B}_3(a) = a_1^3 + 3 a_1 a_2 + a_3$. -/
theorem completeExpBellPoly_three (a : ℕ → ℚ) :
    completeExpBellPoly 3 a = a 1 ^ 3 + 3 * a 1 * a 2 + a 3 := by
  rw [completeExpBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [PaperLib.Combinatorics.expBellPoly_succ_zero,
    PaperLib.Combinatorics.expBellPoly_self, zero_add]
  have h1 : PaperLib.Combinatorics.expBellPoly 3 1 a = a 3 := by
    rw [PaperLib.Combinatorics.expBellPoly_def, ordBellPoly_three_one]
    norm_num [Nat.factorial]
    ring
  have h2 : PaperLib.Combinatorics.expBellPoly 3 2 a = 3 * a 1 * a 2 := by
    rw [PaperLib.Combinatorics.expBellPoly_def, ordBellPoly_three_two]
    norm_num [Nat.factorial]
    ring
  rw [h1, h2]
  ring

/-- Support congruence: `completeExpBellPoly m a` depends only on $a_1, \dots, a_m$. -/
theorem completeExpBellPoly_congr {m : ℕ} {a b : ℕ → ℚ}
    (h : ∀ j, 1 ≤ j → j ≤ m → a j = b j) :
    completeExpBellPoly m a = completeExpBellPoly m b := by
  rw [completeExpBellPoly_def, completeExpBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ PaperLib.Combinatorics.expBellPoly_congr h

/-- Recursive coefficients $C_t$ of the higher-order Lehmer product expansion (`eq:53`),
defined by $C_0 = 1$ and $C_t = -\frac{1}{t} \sum_{j=1}^t k^j S_j(n) C_{t-j}$ for $t \ge 1$. -/
def lehmerRecurrenceCoeff (k e n : ℕ) : ℕ → ℚ
  | 0 => 1
  | t + 1 =>
    -(1 / ((t + 1 : ℕ) : ℚ)) *
      ∑ j ∈ (Finset.Icc 1 (t + 1)).attach,
        (k : ℚ) ^ j.1 * recipPowerSum e j.1 n *
          lehmerRecurrenceCoeff k e n (t + 1 - j.1)
termination_by t => t
decreasing_by
  have hj := Finset.mem_Icc.mp j.2
  omega

/-- Base value $C_0 = 1$ for `lehmerRecurrenceCoeff`. -/
@[simp, grind =]
theorem lehmerRecurrenceCoeff_zero (k e n : ℕ) : lehmerRecurrenceCoeff k e n 0 = 1 := by
  simp [lehmerRecurrenceCoeff]

/-- Step recurrence for `lehmerRecurrenceCoeff` (`eq:53`):
$C_{t+1} = -\frac{1}{t+1} \sum_{j=1}^{t+1} k^j S_j(n) C_{t+1-j}$. -/
theorem lehmerRecurrenceCoeff_succ (k e n t : ℕ) :
    lehmerRecurrenceCoeff k e n (t + 1) =
      -(1 / ((t + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.Icc 1 (t + 1),
          (k : ℚ) ^ j * recipPowerSum e j n *
            lehmerRecurrenceCoeff k e n (t + 1 - j) := by
  conv_lhs => rw [lehmerRecurrenceCoeff]
  rw [Finset.sum_attach (Finset.Icc 1 (t + 1))
    (fun j ↦ (k : ℚ) ^ j * recipPowerSum e j n * lehmerRecurrenceCoeff k e n (t + 1 - j))]

/-- Explicit evaluation $C_1 = -k S_1(n)$. -/
theorem lehmerRecurrenceCoeff_one (k e n : ℕ) :
    lehmerRecurrenceCoeff k e n 1 = -(k : ℚ) * recipPowerSum e 1 n := by
  rw [lehmerRecurrenceCoeff_succ k e n 0, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.cast_one, pow_one, tsub_self, lehmerRecurrenceCoeff_zero, mul_one]
  ring

/-- Explicit evaluation $C_2 = \frac{k^2}{2}\bigl(S_1(n)^2 - S_2(n)\bigr)$. -/
theorem lehmerRecurrenceCoeff_two (k e n : ℕ) :
    lehmerRecurrenceCoeff k e n 2 =
      (k : ℚ) ^ 2 / 2 * (recipPowerSum e 1 n ^ 2 - recipPowerSum e 2 n) := by
  rw [lehmerRecurrenceCoeff_succ k e n 1, show Finset.Icc 1 2 = {1, 2} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, pow_one, tsub_self, lehmerRecurrenceCoeff_zero, mul_one]
  norm_num [lehmerRecurrenceCoeff_one]
  ring

/-- Explicit evaluation
$C_3 = -\frac{k^3}{6}\bigl(S_1(n)^3 - 3 S_1(n) S_2(n) + 2 S_3(n)\bigr)$. -/
theorem lehmerRecurrenceCoeff_three (k e n : ℕ) :
    lehmerRecurrenceCoeff k e n 3 =
      -(k : ℚ) ^ 3 / 6 *
        (recipPowerSum e 1 n ^ 3 - 3 * recipPowerSum e 1 n * recipPowerSum e 2 n +
          2 * recipPowerSum e 3 n) := by
  rw [lehmerRecurrenceCoeff_succ k e n 2, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one, tsub_self,
    lehmerRecurrenceCoeff_zero, mul_one]
  norm_num [lehmerRecurrenceCoeff_two, lehmerRecurrenceCoeff_one]
  ring

/-! ### 5. Lehmer-Type Truncated Products $T_n$ and Generalized Binomials $G_e(n)$ -/

/-- Truncated rational product $T_n = \prod_{\substack{r=1 \\ (r,n)=1}}^{\lfloor n/e \rfloor}
\frac{kn - r}{r} \in \mathbb{Q}$ (`eq:46`). -/
def lehmerTruncProd (k e n : ℕ) : ℚ :=
  ∏ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n),
    (((k : ℚ) * (n : ℚ) - (r : ℚ)) / (r : ℚ))

/-- Definitional unfolding of `lehmerTruncProd`. -/
theorem lehmerTruncProd_def (k e n : ℕ) :
    lehmerTruncProd k e n =
      ∏ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n),
        (((k : ℚ) * (n : ℚ) - (r : ℚ)) / (r : ℚ)) :=
  rfl

/-- Sign-factored form of `lehmerTruncProd` (`eq:46`):
$T_n = (-1)^{\varphi_e(n)} \prod_{\substack{r=1 \\ (r,n)=1}}^{\lfloor n/e \rfloor}
\left(1 - \frac{kn}{r}\right)$. -/
theorem lehmerTruncProd_eq_neg_one_pow_mul (k e n : ℕ) :
    lehmerTruncProd k e n =
      (-1 : ℚ) ^ truncCoprimeCount e n *
        ∏ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime n),
          (1 - (k : ℚ) * (n : ℚ) / (r : ℚ)) := by
  rw [lehmerTruncProd_def, truncCoprimeCount_def,
    ← Finset.prod_const (-1 : ℚ), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  field_simp [hr0]
  ring

/-- For every divisor $M \mid n$, `lehmerTruncProd k e n` is $M$-integral. -/
theorem isModIntegral_lehmerTruncProd (k e : ℕ) {M n : ℕ} (hMn : M ∣ n) :
    Rat.IsModIntegral M (lehmerTruncProd k e n) := by
  rw [lehmerTruncProd_def]
  refine Rat.isModIntegral_prod _ _ fun r hr ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hr
  have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr.1.1
  exact ((Rat.isModIntegral_natCast M k).mul (Rat.isModIntegral_natCast M n) |>.sub
    (Rat.isModIntegral_natCast M r)).div_natCast hr0 (hr.2.coprime_dvd_right hMn)

/-- Generalized Lehmer-type binomial coefficient
$G_e(n) = \binom{kn - 1}{\lfloor n / e \rfloor} \in \mathbb{Q}$. -/
def genLehmerBinom (k e n : ℕ) : ℚ :=
  (((k * n - 1).choose (n / e) : ℕ) : ℚ)

/-- Definitional unfolding of `genLehmerBinom`. -/
theorem genLehmerBinom_def (k e n : ℕ) :
    genLehmerBinom k e n = (((k * n - 1).choose (n / e) : ℕ) : ℚ) :=
  rfl

/-- Falling-factorial product formula for `genLehmerBinom`: for $k \ge 1$, $n \ge 1$, and any $e$,
$G_e(n) = \prod_{r=1}^{\lfloor n / e \rfloor} \frac{kn - r}{r}$. -/
theorem genLehmerBinom_eq_prod {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (e : ℕ) :
    genLehmerBinom k e n =
      ∏ r ∈ Finset.Icc 1 (n / e), (((k : ℚ) * (n : ℚ) - (r : ℚ)) / (r : ℚ)) := by
  rw [genLehmerBinom_def]
  have hkn1 : 1 ≤ k * n := Nat.mul_pos hk hn
  by_cases hle : n / e ≤ k * n - 1
  · have hr_lt : n / e < k * n := by omega
    rw [NumberTheory.choose_sub_one_eq_neg_one_pow_mul_prod hr_lt,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
      show (-1 : ℚ) ^ (n / e) = ∏ _j ∈ Finset.range (n / e), (-1 : ℚ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hj0]
    ring
  · have hzero : (k * n - 1).choose (n / e) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hkn1, by omega⟩) ?_
    push_cast
    rw [sub_self, zero_div]

/-- Nonvanishing of `genLehmerBinom`: for $k \ge 1$, $e \ge 1$, $n \ge 1$ with $(k, e) \ne (1, 1)$,
$G_e(n) \ne 0$. -/
theorem genLehmerBinom_ne_zero {k e n : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hke : (k, e) ≠ (1, 1)) : genLehmerBinom k e n ≠ 0 := by
  rw [genLehmerBinom_def, Nat.cast_ne_zero]
  refine (Nat.choose_pos ?_).ne'
  by_cases hk2 : 2 ≤ k
  · have h1 : n / e ≤ n := Nat.div_le_self n e
    have h2 : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk2
    omega
  · have hk1 : k = 1 := by omega
    subst hk1
    have he2 : 2 ≤ e := by
      rcases eq_or_ne e 1 with rfl | hene
      · exact absurd rfl hke
      · omega
    have hdiv : n / e ≤ n / 2 := Nat.div_le_div_left he2 (by decide)
    omega

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity and sharpness sanity check for `jacobiModSign` vs `jacobiSym`: on $n = 7, e = 4$,
`jacobiModSign 4 7 = -1` while `jacobiSym 7 4 = 1`, and on $n = 35, e = 6$,
`jacobiModSign 6 35 = -1`. -/
theorem jacobiModSign_intended_domain_witness :
    jacobiModSign 4 7 = -1 ∧ jacobiSym 7 4 = 1 ∧ jacobiModSign 6 35 = -1 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [show (4 : ℕ) = 2 ^ 2 by decide, jacobiSym.pow_right, jacobiSym.sq_one (by decide)]

end Papers.arxiv_2607_11113
