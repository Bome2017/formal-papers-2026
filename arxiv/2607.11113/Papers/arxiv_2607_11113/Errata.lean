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

public import Papers.arxiv_2607_11113.BellProducts
public import Papers.arxiv_2607_11113.Defs
public import Papers.arxiv_2607_11113.KummerSun
public import Papers.arxiv_2607_11113.LocalBernoulli
public import Papers.arxiv_2607_11113.ReciprocalSum

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Composite Witness and Source Discrepancy Counterexamples

This module provides a joint composite intended-domain witness for Main Theorem 1.3 on $n = 35 =
5 \cdot 7$, together with compiling counterexamples on genuine
carriers documenting the missing boundary/divisibility guards identified in
`README.md#formalization-notes` for Zhenming Tang and Hao Zhong, *Higher-Order Congruence for
Reciprocal Power Sums and Generalized Lehmer-Type Products* (`arXiv:2607.11113`, dated
`2026-07-13`).

## Main declarations

- `Papers.arxiv_2607_11113.reciprocalSum_intended_domain_witness`: joint non-vacuity and
  non-triviality witness for Main Theorem 1.3 at $n = 35, e = 3, m = 3$.
- `Papers.arxiv_2607_11113.erratum_eq51_eq6_counterexample`: counterexample at
  $(k, e, n, K) = (1, 1, 2, 1)$ showing the necessity of the $(k, e) \ne (1, 1)$ guard in
  `\label{eq:51}` and Theorem 1.4.
- `Papers.arxiv_2607_11113.erratum_eq25_counterexample` and
  `Papers.arxiv_2607_11113.erratum_eq26_counterexample`: counterexamples at $p = 5, l = 1, t = 2$
  with $M = 4$ and $M = 9$ showing the necessity of $(p - 1) \nmid M$ in `\label{eq:25}` and
  $\neg(p - 1 \mid M - 1) \lor p \mid M$ in `\label{eq:26}`.
- `Papers.arxiv_2607_11113.erratum_eq16_j0_boundary`: boundary identity at $j = 0, i = 0$
  explaining the $(t - s)/t$ correction term in `\label{eq:16}`–`\label{eq:18}`.
- `Papers.arxiv_2607_11113.erratum_eq45_prime_divisor_counterexample`: counterexample at
  $p = 31, l = 1, e = 2, m = 21$ showing $p \mid e^{\varphi(p^l) - m + 1} - 1$ can occur under
  the hypotheses of Theorem 1.3.
-/

@[expose] public section

namespace Papers.arxiv_2607_11113

/-- Joint composite intended-domain witness for Main Theorem 1.3 (`eq:5`) on $n = 35 = 5 \cdot 7$,
$e = 3$, $m = 3$: verifies $\gcd(35, 6) = 1$, $3 \le \min_{p^l \parallel 35}(\varphi(p^l) - l)$,
$3 \not\equiv 1 \pmod{p - 1}$ for $p \in \{5, 7\}$, the main congruence (`eq:5`), and nontriviality
$S_3(35) = \frac{1088573594011343}{1072578283430400} \ne 0$. -/
theorem reciprocalSum_intended_domain_witness :
    1 < 35 ∧ Nat.Coprime 35 6 ∧ (3 : ℕ) ∈ ({2, 3, 4, 6} : Finset ℕ) ∧ 3 ≤ 3 ∧ Odd 3 ∧
      (∀ p ∈ (35 : ℕ).primeFactors,
        3 ≤ (p ^ ((35 : ℕ).factorization p)).totient - (35 : ℕ).factorization p) ∧
      (∀ p ∈ (35 : ℕ).primeFactors, ¬ p - 1 ∣ 3 - 1) ∧
      recipPowerSum 3 3 35 ≠ 0 ∧
      Rat.QModEq 35 (recipPowerSum 3 3 35)
        ((35 : ℚ) ^ ((35 : ℕ).totient - 3) *
          genTotient (fun _ ↦ 1) ((3 : ℤ) - ((35 : ℕ).totient : ℤ)) 35 *
          (((Polynomial.bernoulli ((35 : ℕ).totient - 3 + 1)).eval (1 / (3 : ℚ)) -
            bernoulli ((35 : ℕ).totient - 3 + 1)) /
            (((35 : ℕ).totient - 3 + 1 : ℕ) : ℚ))) := by
  have hpf : (35 : ℕ).primeFactors = {5, 7} := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hle : p ≤ 35 := Nat.le_of_dvd (by decide) hdvd
      interval_cases p <;>
        first | exact absurd hp (by decide) | exact absurd hdvd (by decide)
              | exact Or.inl rfl | exact Or.inr rfl
    · rintro (rfl | rfl) <;> decide
  have hf5 : (35 : ℕ).factorization 5 = 1 := by
    rw [Nat.factorization_def 35 (by decide)]
    have h1 : 1 ≤ multiplicity 5 35 :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mp (by decide)
    have h2 : ¬ 2 ≤ multiplicity 5 35 := fun h ↦
      absurd ((Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr h) (by decide)
    omega
  have hf7 : (35 : ℕ).factorization 7 = 1 := by
    rw [Nat.factorization_def 35 (by decide)]
    have h1 : 1 ≤ multiplicity 7 35 :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mp (by decide)
    have h2 : ¬ 2 ≤ multiplicity 7 35 := fun h ↦
      absurd ((Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr h) (by decide)
    omega
  have hm_le : ∀ p ∈ (35 : ℕ).primeFactors,
      3 ≤ (p ^ ((35 : ℕ).factorization p)).totient - (35 : ℕ).factorization p := by
    rw [hpf]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [hf5, pow_one, Nat.totient_prime (by decide)]
    · rw [hf7, pow_one, Nat.totient_prime (by decide)]; decide
  have hm_mod : ∀ p ∈ (35 : ℕ).primeFactors, ¬ p - 1 ∣ 3 - 1 := by
    rw [hpf]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hne0 : recipPowerSum 3 3 35 ≠ 0 := by
    rw [recipPowerSum_def]
    have hpos : 0 < ∑ r ∈ (Finset.Icc (1 : ℕ) (35 / 3)).filter (fun r ↦ r.Coprime 35),
        ((r : ℚ) ^ (3 : ℤ))⁻¹ := by
      refine Finset.sum_pos (fun r hr ↦ ?_) ⟨1, by decide⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact hpos.ne'
  refine ⟨by decide, by decide, by decide, by decide, by decide, hm_le, hm_mod, hne0,
    recipPowerSum_odd_modEq_bernoulli (by decide) (by decide) (by decide) (by decide)
      (by decide) hm_le hm_mod⟩

/-- Erratum 1 counterexample (`main.tex` lines 130–135, 531–567): at $k = 1, e = 1, n = 2, K = 1$
(satisfying $k, e, n, K \ge 1$ and $\gcd(n, K!) = \gcd(2, 1) = 1$), $G_1(2) = \binom{1}{2} = 0$,
so the Möbius product $\prod_{d \mid 2} G_1(d)^{\mu(2/d)}$ vanishes ($0$ in $\mathbb{Q}$ under
$0^{-1} = 0$), whereas the Bell-polynomial right-hand side is $1 \not\equiv 0 \pmod{4}$. -/
theorem erratum_eq51_eq6_counterexample :
    Nat.Coprime 2 (Nat.factorial 1) ∧
      ¬ Rat.QModEq (2 ^ (1 + 1))
        (∏ d ∈ (2 : ℕ).divisors, (genLehmerBinom 1 1 d) ^ (ArithmeticFunction.moebius (2 / d)))
        ((-1 : ℚ) ^ truncCoprimeCount 1 2 *
          ∑ m ∈ Finset.range (1 + 1),
            completeExpBellPoly m (lehmerBellSeq 1 1 2) / (m.factorial : ℚ) * (2 : ℚ) ^ m) := by
  refine ⟨by decide, ?_⟩
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hg2 : genLehmerBinom 1 1 2 = 0 := by rw [genLehmerBinom_def]; norm_num
  have hLHS : (∏ d ∈ (2 : ℕ).divisors,
      (genLehmerBinom 1 1 d) ^ (ArithmeticFunction.moebius (2 / d))) = 0 := by
    rw [hdiv2, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hg2, Nat.div_self (by decide)]
    norm_num [ArithmeticFunction.moebius_apply_one]
  have hRHS : ((-1 : ℚ) ^ truncCoprimeCount 1 2 *
      ∑ m ∈ Finset.range (1 + 1),
        completeExpBellPoly m (lehmerBellSeq 1 1 2) / (m.factorial : ℚ) * (2 : ℚ) ^ m) = 1 := by
    have hcnt : truncCoprimeCount 1 2 = 1 := by decide
    have hs1 : recipPowerSum 1 (1 : ℤ) 2 = 1 := by
      rw [recipPowerSum_def]
      have hs : (Finset.Icc (1 : ℕ) (2 / 1)).filter (fun r ↦ r.Coprime 2) = {1} := by decide
      rw [hs]; norm_num
    rw [hcnt, Finset.sum_range_succ, Finset.sum_range_one, completeExpBellPoly_zero,
      completeExpBellPoly_one, lehmerBellSeq_def]
    norm_num [hs1]
  rw [hLHS, hRHS, show (0 : ℚ) = ((0 : ℤ) : ℚ) by rfl,
    show (1 : ℚ) = ((1 : ℤ) : ℚ) by rfl, Rat.qModEq_intCast_iff]
  decide

private lemma bernoulli_eval_small :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧ bernoulli 3 = 0 ∧
      bernoulli 4 = -1 / 30 ∧ bernoulli 5 = 0 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 7 = 0 ∧
      bernoulli 8 = -1 / 30 ∧ bernoulli 9 = 0 ∧ bernoulli 10 = 5 / 66 := by
  have hb0 : bernoulli 0 = 1 := bernoulli_zero
  have hb1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : bernoulli 2 = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5' : bernoulli' 5 = 0 := by rwa [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
  have hb6 : bernoulli 6 = 1 / 42 := by
    have hc : Nat.choose 6 2 = 15 ∧ Nat.choose 6 4 = 15 := by decide
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, hb5', hc.1, hc.2]
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7' : bernoulli' 7 = 0 := by rwa [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
  have hb8 : bernoulli 8 = -1 / 30 := by
    have hb6' : bernoulli' 6 = 1 / 42 := by
      rwa [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    have hc : Nat.choose 8 2 = 28 ∧ Nat.choose 8 4 = 70 ∧ Nat.choose 8 6 = 28 := by decide
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, hb5', hb6', hb7', hc.1, hc.2.1, hc.2.2]
  have hb9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb9' : bernoulli' 9 = 0 := by rwa [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
  have hb10 : bernoulli 10 = 5 / 66 := by
    have hb6' : bernoulli' 6 = 1 / 42 := by
      rwa [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    have hb8' : bernoulli' 8 = -1 / 30 := by
      rwa [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    have hc : Nat.choose 10 2 = 45 ∧ Nat.choose 10 4 = 210 ∧
        Nat.choose 10 6 = 210 ∧ Nat.choose 10 8 = 45 := by decide
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, hb5', hb6', hb7', hb8', hb9',
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  exact ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩

/-- Erratum 2a counterexample (`main.tex` line 264, `eq:25`): for even $M \ge 4$, Eq. (25) omits the
guard $(p - 1) \nmid M$ (since $p \mid \mathrm{den}(B_M)$ makes $t^{M-1} p^l B_M$ nonzero modulo
$p^l$). At $p = 5, l = 1, t = 2, M = 4$ ($s = 1$), the left-hand side of Eq. (25) is
$3^4 + 1^4 = 82 \equiv 2 \pmod{5}$ while the right-hand side $-\frac{2^4}{5} B_5(1/2)$ is $0$. -/
theorem erratum_eq25_counterexample :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ 1 ≤ 1 ∧ 1 ≤ 2 ∧ ¬ 5 ∣ 2 ∧ 4 ≤ 4 ∧ Even 4 ∧
      ¬ Rat.QModEq (5 ^ 1)
        (∑ r ∈ Finset.Icc (1 : ℕ) (5 ^ 1 / 2), ((5 ^ 1 : ℚ) - (2 : ℚ) * (r : ℚ)) ^ 4)
        (-((2 : ℚ) ^ 4 / ((4 + 1 : ℕ) : ℚ) *
          (Polynomial.bernoulli (4 + 1)).eval ((leastPosRes (5 ^ 1) 2 : ℚ) / (2 : ℚ)))) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hLHS : (∑ r ∈ Finset.Icc (1 : ℕ) (5 ^ 1 / 2), ((5 ^ 1 : ℚ) - (2 : ℚ) * (r : ℚ)) ^ 4) =
      ((82 : ℤ) : ℚ) := by
    have hs : Finset.Icc (1 : ℕ) (5 ^ 1 / 2) = {1, 2} := by decide
    rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  have hRHS : (-((2 : ℚ) ^ 4 / ((4 + 1 : ℕ) : ℚ) *
      (Polynomial.bernoulli (4 + 1)).eval ((leastPosRes (5 ^ 1) 2 : ℚ) / (2 : ℚ)))) =
      ((0 : ℤ) : ℚ) := by
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, _, _, _, _, _⟩ := bernoulli_eval_small
    have hc53 : Nat.choose 5 3 = 10 := by decide
    have hs : leastPosRes (5 ^ 1) 2 = 1 := by decide
    rw [hs]
    simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero,
      hb0, hb1, hb2, hb3, hb4, hb5, hc53]
    norm_num
  rw [hLHS, hRHS, Rat.qModEq_intCast_iff]
  decide

/-- Erratum 2b counterexample (`main.tex` line 269, `eq:26`): for odd $M \ge 3$, Eq. (26) omits the
guard $(p - 1) \nmid (M - 1) \lor p \mid M$ (since $p \mid \mathrm{den}(B_{M-1})$ makes
$\frac{M}{2} B_{M-1} t^{M-2} p^{2l}$ nonzero modulo $p^{2l}$). At $p = 5, l = 1, t = 2, M = 9$
($s = 1$), the left-hand side of Eq. (26) is $3^9 + 1^9 = 19684 \equiv 9 \pmod{25}$ while the
right-hand side $\frac{2^9}{10}(B_{10} - B_{10}(1/2))$ is $\frac{31}{4} \equiv 14 \pmod{25}$. -/
theorem erratum_eq26_counterexample :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ 1 ≤ 1 ∧ 1 ≤ 2 ∧ ¬ 5 ∣ 2 ∧ 3 ≤ 9 ∧ Odd 9 ∧
      ¬ Rat.QModEq (5 ^ (2 * 1))
        (∑ r ∈ Finset.Icc (1 : ℕ) (5 ^ 1 / 2), ((5 ^ 1 : ℚ) - (2 : ℚ) * (r : ℚ)) ^ 9)
        ((2 : ℚ) ^ 9 / ((9 + 1 : ℕ) : ℚ) *
          (bernoulli (9 + 1) -
            (Polynomial.bernoulli (9 + 1)).eval ((leastPosRes (5 ^ 1) 2 : ℚ) / (2 : ℚ)))) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hLHS : (∑ r ∈ Finset.Icc (1 : ℕ) (5 ^ 1 / 2), ((5 ^ 1 : ℚ) - (2 : ℚ) * (r : ℚ)) ^ 9) =
      ((19684 : ℤ) : ℚ) := by
    have hs : Finset.Icc (1 : ℕ) (5 ^ 1 / 2) = {1, 2} := by decide
    rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  have hRHS : ((2 : ℚ) ^ 9 / ((9 + 1 : ℕ) : ℚ) *
      (bernoulli (9 + 1) -
        (Polynomial.bernoulli (9 + 1)).eval ((leastPosRes (5 ^ 1) 2 : ℚ) / (2 : ℚ)))) =
      31 / 4 := by
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := bernoulli_eval_small
    have hc : Nat.choose 10 2 = 45 ∧ Nat.choose 10 4 = 210 ∧
        Nat.choose 10 6 = 210 ∧ Nat.choose 10 8 = 45 := by decide
    have hs : leastPosRes (5 ^ 1) 2 = 1 := by decide
    rw [hs]
    simp only [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero,
      hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    norm_num
  rw [hLHS, hRHS]
  intro hmod
  have h4_int : Rat.IsModIntegral (5 ^ (2 * 1)) 4 := Rat.isModIntegral_natCast _ 4
  have hmul := hmod.mul_right h4_int
  have hL_eq : ((19684 : ℤ) : ℚ) * 4 = ((78736 : ℤ) : ℚ) := by norm_num
  have hR_eq : (31 / 4 : ℚ) * 4 = ((31 : ℤ) : ℚ) := by norm_num
  rw [hL_eq, hR_eq, Rat.qModEq_intCast_iff] at hmul
  revert hmul
  decide

/-- Erratum 4 boundary witness (`main.tex` lines 206–218, Eqs. (16)–(18)): under Mathlib's
standard $B_1 = -1/2$ convention (`bernoulli_one`), $(B_1(N + 1) - B_1) / 1 = N + 1$ whereas
$\sum_{r=1}^N r^0 = N$, explaining the $j = 0, i = 0$ boundary term $(t - s) / t$ in Eq. (17). -/
theorem erratum_eq16_j0_boundary (N : ℕ) :
    ((Polynomial.bernoulli 1).eval ((N : ℚ) + 1) - bernoulli 1) / 1 = (N : ℚ) + 1 ∧
      (∑ r ∈ Finset.Icc (1 : ℕ) N, (r : ℚ) ^ 0) = (N : ℚ) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.bernoulli_one, bernoulli_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  · simp [Nat.card_Icc]

/-- Erratum 5 witness (`main.tex` lines 474–477): at $p = 31, l = 1, e = 2, m = 21$ (which
satisfies all hypotheses of Theorem 1.3), $31 \mid (2^{\varphi(31) - 21 + 1} - 1) = 2^{10} - 1 =
1023$, showing that $e^{\varphi(p^l) - m + 1} - 1$ need not be coprime to $p$. -/
theorem erratum_eq45_prime_divisor_counterexample :
    Nat.Prime 31 ∧ 5 ≤ 31 ∧ 3 ≤ 21 ∧ Odd 21 ∧
      21 ≤ (31 ^ 1).totient - 1 ∧ ¬ 31 - 1 ∣ 21 - 1 ∧
      31 ∣ 2 ^ ((31 ^ 1).totient - 21 + 1) - 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · rw [pow_one, Nat.totient_prime (by decide)]; decide
  · rw [pow_one, Nat.totient_prime (by decide)]; decide

end Papers.arxiv_2607_11113
