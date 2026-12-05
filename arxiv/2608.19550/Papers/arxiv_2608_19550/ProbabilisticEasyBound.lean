module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.WeakArcBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2608_19550.PlanarQuasiArcs

/-!
# Easy Probabilistic Bound and Section 2.1.2 Remark Discrepancy

This module formalizes the Remark immediately following Proposition  in
Section 2.1.2 of `arxivversion19Aug.tex`, under standard Lean axioms.

The printed remark states that a balanced quasi-arc of parameter $a$ exists for $a$ at most
$\frac{(q - 1)^n}{9n}$. On genuine projective spaces this literal exponent $n$ is false: for
$n = 2$ and $q = 13$ (`ZMod 13`), $\frac{(13 - 1)^2}{9 \cdot 2} = 8$, yet every balanced
quasi-arc in $\mathrm{PG}(2, 13)$ has parameter $a \le \lfloor (13 - 1) / 2 \rfloor = 6$.
Replacing the exponent $n$ by the intended $1 / n$ gives the valid bound
$a \le \frac{(q - 1)^{1/n}}{9n}$, proved unconditionally here for all $n \ge 2$ and every finite
field $F$, together with a non-vacuity witness over $\mathbb{F}_{331}$ ($n = 2$, $a = 1$).

## Main declarations

* `Papers.arxiv_2608_19550.probabilistic_remark_counterexample_zmod_thirteen`,
  `Papers.arxiv_2608_19550.not_forall_probabilistic_remark_literal`: genuine-carrier disproof
  over $\mathrm{PG}(2, \mathbb{F}_{13})$ ($a = 8$) of the literal bound $(q - 1)^n / (9n)$.
* `Papers.arxiv_2608_19550.two_pow_add_one_mul_choose_le_nine_mul_pow`: elementary bound
  $2^{n+1} \binom{\binom{n+1}{2}}{n+1} \le (9n)^n$ for all $n \ge 2$.
* `Papers.arxiv_2608_19550.exists_isBalancedQuasiArc_of_le_easyBound`: repaired Theorem for the
  remark: for all $n \ge 2$, finite fields $F$, and $1 \le a \le (|F| - 1)^{1/n} / (9n)$,
  $\mathrm{PG}(n, F)$ admits a balanced quasi-arc of parameter $a$.
* `Papers.arxiv_2608_19550.exists_easyBound_witness_zmod_331`: joint non-vacuity witness over
  $\mathbb{F}_{331}$ ($n = 2$, $a = 1$) satisfying all hypotheses of the repaired theorem.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`), Section 2.1.2,
Remark following Proposition  (lines 438–440).

## Formalization notes

See `Papers/arxiv_2608_19550/README.md#formalization-notes` for details of the exponent
$n \mapsto 1/n$ correction in `arxivversion19Aug.tex` (`arXiv:2608.19550v1`, lines 438–440).
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Disproof of the Literal Printed Exponent -/

section Counterexample

/-- Local primality witness `Fact (Nat.Prime 13)` providing `Field (ZMod 13)`. -/
local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- **Statement Discrepancy Disproof**: In $\mathrm{PG}(2, \mathbb{F}_{13})$ ($q = 13$, $n = 2$),
parameter $a = 8$ satisfies $1 \le a \le (13 - 1)^2 / (9 \cdot 2) = 8$, yet no balanced quasi-arc
of parameter $8$ exists in $\mathrm{PG}(2, \mathbb{F}_{13})$ because Lemma
forces $a \le (13 - 1) / 2 = 6$. -/
theorem probabilistic_remark_counterexample_zmod_thirteen :
    ∃ a : ℕ, 1 ≤ a ∧
      (a : ℝ) ≤ ((Fintype.card (ZMod 13) : ℝ) - 1) ^ (2 : ℕ) / (9 * (2 : ℝ)) ∧
      ¬ ∃ S : Set (PG 2 (ZMod 13)), IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 13)) a S := by
  refine ⟨8, by omega, ?_, ?_⟩
  · rw [ZMod.card]; norm_num
  · rintro ⟨S, hS⟩
    have hle := le_half_card_sub_one_of_isBalancedQuasiArc_pg_two hS
    rw [ZMod.card] at hle; omega

/-- Universally quantified negation of the literal Remark statement in Section 2.1.2
(`arxivversion19Aug.tex`, lines 438–440). -/
theorem not_forall_probabilistic_remark_literal :
    ¬ ∀ (n a : ℕ) (F : Type) [Field F] [Fintype F], 2 ≤ n → 1 ≤ a →
      (a : ℝ) ≤ ((Fintype.card F : ℝ) - 1) ^ n / (9 * (n : ℝ)) →
      ∃ S : Set (PG n F), IsBalancedQuasiArc (fundamentalPoint n F) a S := by
  intro h
  obtain ⟨a, ha1, hale, hno⟩ := probabilistic_remark_counterexample_zmod_thirteen
  exact hno (h 2 a (ZMod 13) le_rfl ha1 hale)

end Counterexample

/-! ### 2. Sharp Repair with Exponent $1/n$ -/

section SharpRepair

private lemma add_one_pow_le_three_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) ^ n ≤ 3 * n ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : (1 + 1 / (n : ℝ)) ^ n ≤ 3 := by
    have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    rw [← Real.exp_nat_mul, show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne']] at h2
    exact h2.trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  have hreal : (((n + 1) ^ n : ℕ) : ℝ) ≤ ((3 * n ^ n : ℕ) : ℝ) := by
    push_cast
    calc ((n : ℝ) + 1) ^ n
        = ((n : ℝ) * (1 + 1 / (n : ℝ))) ^ n := by
          congr 1; field_simp [hn_pos.ne']
      _ = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := mul_pow _ _ _
      _ ≤ (n : ℝ) ^ n * 3 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * (n : ℝ) ^ n := by ring
  exact Nat.cast_le.mp hreal

private lemma pow_le_three_pow_mul_factorial : ∀ n : ℕ, n ^ n ≤ 3 ^ n * Nat.factorial n
  | 0 => by simp
  | n + 1 => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := add_one_pow_le_three_mul_pow hn
      have h2 := pow_le_three_pow_mul_factorial n
      calc (n + 1) ^ (n + 1)
          = (n + 1) * (n + 1) ^ n := by rw [pow_succ']
        _ ≤ (n + 1) * (3 * n ^ n) := Nat.mul_le_mul_left (n + 1) h1
        _ ≤ (n + 1) * (3 * (3 ^ n * Nat.factorial n)) :=
          Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_left 3 h2)
        _ = 3 ^ (n + 1) * Nat.factorial (n + 1) := by
          rw [Nat.factorial_succ, pow_succ']; ring

private lemma three_mul_le_three_pow : ∀ {n : ℕ}, 2 ≤ n → 3 * n ≤ 3 ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by norm_num
  | n + 3, _ => by
    have ih := three_mul_le_three_pow (n := n + 2) (by omega)
    have hpow : 3 ≤ 3 ^ (n + 2) :=
      le_trans (by decide : 3 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    calc 3 * (n + 3) = 3 * (n + 2) + 3 := by ring
      _ ≤ 3 ^ (n + 2) + 3 ^ (n + 2) := Nat.add_le_add ih hpow
      _ ≤ 3 * 3 ^ (n + 2) := by omega
      _ = 3 ^ (n + 3) := by rw [pow_succ' 3 (n + 2)]

/-- Elementary combinatorial bound $2^{n+1} \binom{\binom{n+1}{2}}{n+1} \le (9n)^n$ for all
$n \ge 2$. -/
theorem two_pow_add_one_mul_choose_le_nine_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n + 1) * ((n + 1).choose 2).choose (n + 1) ≤ (9 * n) ^ n := by
  let m : ℕ := (n + 1).choose 2
  have h2m : 2 * m = n * (n + 1) := by
    dsimp only [m]
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hdesc : m.choose (n + 1) * Nat.factorial (n + 1) ≤ m ^ (n + 1) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m (n + 1)
  have hstep1 :
      2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial (n + 1) ≤ (n * (n + 1)) ^ (n + 1) := by
    calc 2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial (n + 1)
        = 2 ^ (n + 1) * (m.choose (n + 1) * Nat.factorial (n + 1)) := by ring
      _ ≤ 2 ^ (n + 1) * m ^ (n + 1) := Nat.mul_le_mul_left _ hdesc
      _ = (2 * m) ^ (n + 1) := by rw [← mul_pow]
      _ = (n * (n + 1)) ^ (n + 1) := by rw [h2m]
  have hstep2 : 2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial n ≤ n * n ^ n * (n + 1) ^ n := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
    calc 2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial n * (n + 1)
        = 2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial (n + 1) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (n * (n + 1)) ^ (n + 1) := hstep1
      _ = n * n ^ n * (n + 1) ^ n * (n + 1) := by rw [mul_pow, pow_succ', pow_succ']; ring
  have hstep3 : 2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial n ≤ (9 * n) ^ n * Nat.factorial n :=
    calc 2 ^ (n + 1) * m.choose (n + 1) * Nat.factorial n
        ≤ n * n ^ n * (n + 1) ^ n := hstep2
      _ ≤ n * n ^ n * (3 * n ^ n) :=
          Nat.mul_le_mul_left _ (add_one_pow_le_three_mul_pow (by omega))
      _ = (3 * n) * n ^ n * n ^ n := by ring
      _ ≤ 3 ^ n * (3 ^ n * Nat.factorial n) * n ^ n :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (three_mul_le_three_pow hn) (pow_le_three_pow_mul_factorial n))
      _ = (9 * n) ^ n * Nat.factorial n := by
          rw [show (9 : ℕ) = 3 * 3 by decide, mul_pow, mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hstep3 (Nat.factorial_pos n)

/-- Whenever $a \le (q - 1)^{1/n} / (9n)$ with $n \ge 2$, the probabilistic sample size
$k = \mathrm{probabilisticEdgeSampleSize}(n, q)$ satisfies $2a \le k$. -/
theorem two_mul_le_probabilisticEdgeSampleSize_of_le_easyBound {n a q : ℕ} (hn : 2 ≤ n)
    (ha : (a : ℝ) ≤ ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) / (9 * (n : ℝ))) :
    2 * a ≤ probabilisticEdgeSampleSize n q := by
  let M : ℕ := ((n + 1).choose 2).choose (n + 1)
  have hM_pos : (0 : ℝ) < (2 * (M : ℝ)) := by
    have : 1 ≤ M := by
      dsimp only [M]
      have hsub : n + 1 ≤ (n + 1).choose 2 := by
        rw [Nat.choose_two_right]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.mul_le_mul_left (n + 1) hn)
      simpa [Nat.choose_self] using Nat.choose_le_choose (n + 1) hsub
    exact_mod_cast (by omega : 0 < 2 * M)
  have hq_nn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2a_r :
      ((2 * a : ℕ) : ℝ) ≤ (2 / (9 * (n : ℝ))) * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
    push_cast
    calc 2 * (a : ℝ)
        ≤ 2 * (((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) / (9 * (n : ℝ))) := by linarith
      _ = (2 / (9 * (n : ℝ))) * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by ring
  have hpow_le : (((2 * a : ℕ) : ℝ)) ^ n * (2 * (M : ℝ)) ≤ ((q - 1 : ℕ) : ℝ) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h2a_r n
    have hrpow : (((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ n = ((q - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn,
        show (1 / (n : ℝ)) * (n : ℝ) = 1 by field_simp [hn_pos.ne'], Real.rpow_one]
    have hcomb : (2 ^ (n + 1) * M : ℝ) ≤ ((9 * n) ^ n : ℝ) := by
      exact_mod_cast two_pow_add_one_mul_choose_le_nine_mul_pow hn
    calc (((2 * a : ℕ) : ℝ)) ^ n * (2 * (M : ℝ))
        ≤ ((2 / (9 * (n : ℝ))) * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ n * (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow hM_pos.le
      _ = (2 ^ (n + 1) * (M : ℝ) / (9 * (n : ℝ)) ^ n) * ((q - 1 : ℕ) : ℝ) := by
          rw [mul_pow, div_pow, hrpow, pow_succ']; ring
      _ ≤ 1 * ((q - 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hq_nn
          rw [div_le_one (by positivity)]
          simpa [mul_pow] using hcomb
      _ = ((q - 1 : ℕ) : ℝ) := one_mul _
  have hdiv_le : ((2 * a : ℕ) : ℝ) ≤ (((q - 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ (1 / (n : ℝ)) := by
    have hle1 : ((2 * a : ℕ) : ℝ) ^ n ≤ ((q - 1 : ℕ) : ℝ) / (2 * (M : ℝ)) :=
      (le_div_iff₀ hM_pos).mpr hpow_le
    have hle2 := Real.rpow_le_rpow (by positivity) hle1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rwa [← Real.rpow_natCast ((2 * a : ℕ) : ℝ) n,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne'], Real.rpow_one] at hle2
  rw [probabilisticEdgeSampleSize_def]
  refine Nat.le_floor ?_
  convert hdiv_le using 1
  rw [probabilisticConst_def]
  have hinv : ((q - 1 : ℕ) : ℝ) / (2 * (M : ℝ)) = ((q - 1 : ℕ) : ℝ) * (2 * (M : ℝ))⁻¹ :=
    div_eq_mul_inv _ _
  rw [hinv, Real.mul_rpow hq_nn (inv_nonneg.mpr hM_pos.le),
    ← Real.rpow_neg_one (2 * (M : ℝ)), ← Real.rpow_mul hM_pos.le,
    show (-1 : ℝ) * (1 / (n : ℝ)) = -(1 / (n : ℝ)) by ring]
  ring

/-- **Repaired Section 2.1.2 Remark Theorem**: For every finite field $F$ of order $q$, every
dimension $n \ge 2$, and every integer $a$ with $1 \le a \le (q - 1)^{1/n} / (9n)$,
$\mathrm{PG}(n, F)$ contains a balanced quasi-arc of parameter $a$. -/
theorem exists_isBalancedQuasiArc_of_le_easyBound {n a : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    (ha : (a : ℝ) ≤ ((Fintype.card F : ℝ) - 1) ^ (1 / (n : ℝ)) / (9 * (n : ℝ))) :
    ∃ S : Set (PG n F), IsBalancedQuasiArc (fundamentalPoint n F) a S := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have ha' : (a : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) / (9 * (n : ℝ)) := by
    rwa [Nat.cast_sub hq, Nat.cast_one]
  have h2a := two_mul_le_probabilisticEdgeSampleSize_of_le_easyBound hn ha'
  exact exists_isBalancedQuasiArc_of_le_probabilisticBound hn ha1 (by omega)

/-- Local primality witness `Fact (Nat.Prime 331)` providing `Field (ZMod 331)`. -/
local instance instFactPrime331 : Fact (Nat.Prime 331) := ⟨by norm_num⟩

/-- Non-vacuity witness for the repaired Section 2.1.2 Remark theorem over $\mathbb{F}_{331}$
($n = 2$, $a = 1$, where $(331 - 1)^{1/2} / 18 = \sqrt{330} / 18 \ge 1$). -/
theorem exists_easyBound_witness_zmod_331 :
    (1 : ℝ) ≤ ((Fintype.card (ZMod 331) : ℝ) - 1) ^ (1 / (2 : ℝ)) / (9 * (2 : ℝ)) ∧
      ∃ S : Set (PG 2 (ZMod 331)), IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 331)) 1 S := by
  have hbound :
      (1 : ℝ) ≤ ((Fintype.card (ZMod 331) : ℝ) - 1) ^ (1 / (2 : ℝ)) / (9 * (2 : ℝ)) := by
    rw [ZMod.card]; norm_num only
    rw [one_le_div (by positivity)]
    have hbase : (18 : ℝ) ^ (2 : ℕ) ≤ 330 := by norm_num
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / 2)
    have h18 : ((18 : ℝ) ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) = 18 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h18] at hpow
  exact ⟨hbound, exists_isBalancedQuasiArc_of_le_easyBound (n := 2) (a := 1) le_rfl le_rfl
    (by simpa using hbound)⟩

end SharpRepair

end Papers.arxiv_2608_19550
