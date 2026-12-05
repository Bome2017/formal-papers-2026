module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A $q$-recurrence for a
   finite Apéry limit", arXiv:2609.18271, https://arxiv.org/abs/2609.18271. Original paper
   copyright (c) 2026 Henrik Bachmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18271.Recurrence
public import Papers.arxiv_2609_18271.QuarterRange
public import Papers.arxiv_2609_18271.CyclotomicLocalRing
public import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $q$-Recurrence Family and Evaluation at Primitive Roots of Unity

Formalization of Sections 4.1–4.2 (`def:q-family`, `prop:q-root`) and the Section 5 definitions
and part (i) of `prop:odd-weights` of Henrik Bachmann,
*A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`).

## Main declarations

- `qAltOddSum`, `qAltCubicSum`, `qWeightH`, `qTransCoeff`, `qRhoCoeff`, `qOddPair`, `qPair`,
  `qFiniteLimitOdd`, `qFiniteLimit`: the $q$-deformed sums, coefficients, two-index families
  $U_m^{(k,w)}(q)$ and $U_m^{(k)}(q)$, and finite limits $\mathcal{E}_N^{(w)}$ and $\mathcal{E}_N$.
- `qAltOddSum_one`, `qAltCubicSum_one`, `qWeightH_one`, `qTransCoeff_one`, `qRhoCoeff_one`,
  `qPair_one`, `qPair_diag_one`, `qPair_zero_zero`, `qPair_one_zero`, `qOddPair_snd_eq`:
  specialization at $q = 1$, base values, and weight independence of the second coordinate.
- `qAltOddSum_qRoot_mem_cyclotomicLocalRing`, `cyclotomicMod_qAltOddSum_qRoot`,
  `qWeightH_qRoot_mem_cyclotomicLocalRing`, `cyclotomicMod_qWeightH_qRoot`,
  `qTransCoeff_qRoot_mem_cyclotomicLocalRing`, `cyclotomicMod_qTransCoeff_qRoot`,
  `qRhoCoeff_qRoot_mem_cyclotomicLocalRing`, `cyclotomicMod_qRhoCoeff_qRoot`,
  `qOddPair_qRoot_mem_cyclotomicLocalRing`, `qPair_qRoot_mem_cyclotomicLocalRing`,
  `cyclotomicMod_qPair_qRoot`: integrality in $\mathcal{O}_p$ and reduction mod $(1 - q_p)$.
- `qOddPair_quarter_one_mod_four`, `exists_qOddPair_quarter_proportional`,
  `qOddPair_quarter_root_of_unity`, `qPair_quarter_root_of_unity`: proportionality
  $U_r^{(r,w)}(q_p) = \gamma_p U_M^{(0,w)}(q_p)$ and coordinate ratios for prime $p \ge 11$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18271

/-! ### Definitions of the $q$-recurrence family and finite limits -/

/-- Truncated $q$-alternating sum $E_m^{(w)}(q) = \sum_{n=1}^m (-1)^{n-1} q^{2n} / [n]_q^w$. -/
def qAltOddSum {K : Type*} [Field K] (w : ℕ) (q : K) (m : ℕ) : K :=
  ∑ n ∈ Finset.Icc 1 m, (-1 : K) ^ (n - 1) * q ^ (2 * n) / (QAnalogue.qInt q n) ^ w

/-- Definitional equation for `qAltOddSum`. -/
theorem qAltOddSum_def {K : Type*} [Field K] (w : ℕ) (q : K) (m : ℕ) :
    qAltOddSum w q m =
      ∑ n ∈ Finset.Icc 1 m, (-1 : K) ^ (n - 1) * q ^ (2 * n) / (QAnalogue.qInt q n) ^ w := by
  rfl

/-- Truncated $q$-alternating cubic sum $E_m(q) = E_m^{(3)}(q)$. -/
def qAltCubicSum {K : Type*} [Field K] (q : K) (m : ℕ) : K := qAltOddSum 3 q m

/-- Definitional equation for `qAltCubicSum`. -/
theorem qAltCubicSum_def {K : Type*} [Field K] (q : K) (m : ℕ) :
    qAltCubicSum q m = qAltOddSum 3 q m := by rfl

/-- Weight factor $h_m(q) = [m]_q!^2 [2m]_q! / [2]_q^{3m}$. -/
def qWeightH {K : Type*} [Field K] (q : K) (m : ℕ) : K :=
  (QAnalogue.qFactorial q m) ^ 2 * QAnalogue.qFactorial q (2 * m) / (QAnalogue.qInt q 2) ^ (3 * m)

/-- Definitional equation for `qWeightH`. -/
theorem qWeightH_def {K : Type*} [Field K] (q : K) (m : ℕ) :
    qWeightH q m =
      (QAnalogue.qFactorial q m) ^ 2 * QAnalogue.qFactorial q (2 * m) /
        (QAnalogue.qInt q 2) ^ (3 * m) := by rfl

/-- Transformation scaling factor $T_m^{(k)}(q) = \langle 2 \rangle_q / \langle 2m - 2k - 1
\rangle_q$. -/
def qTransCoeff {K : Type*} [Field K] (q : K) (m k : ℕ) : K :=
  qBracket q 2 / qBracket q (2 * (m : ℤ) - 2 * (k : ℤ) - 1)

/-- Definitional equation for `qTransCoeff`. -/
theorem qTransCoeff_def {K : Type*} [Field K] (q : K) (m k : ℕ) :
    qTransCoeff q m k = qBracket q 2 / qBracket q (2 * (m : ℤ) - 2 * (k : ℤ) - 1) := by rfl

/-- Transformation shift coefficient $\rho_m^{(k)}(q)$. -/
def qRhoCoeff {K : Type*} [Field K] (q : K) (m k : ℕ) : K :=
  (qBracket q ((m : ℤ) - 2 * (k : ℤ) - 2) * qBracket q (2 * (m : ℤ) + 2 * (k : ℤ) + 1) /
    (qBracket q 2) ^ 2) *
    (qBracket q (m : ℤ) * qBracket q ((m : ℤ) - 2 * (k : ℤ) - 2) +
      (qBracket q (2 * (k : ℤ) + 2)) ^ 2)

/-- Definitional equation for `qRhoCoeff`. -/
theorem qRhoCoeff_def {K : Type*} [Field K] (q : K) (m k : ℕ) :
    qRhoCoeff q m k =
      (qBracket q ((m : ℤ) - 2 * (k : ℤ) - 2) * qBracket q (2 * (m : ℤ) + 2 * (k : ℤ) + 1) /
        (qBracket q 2) ^ 2) *
        (qBracket q (m : ℤ) * qBracket q ((m : ℤ) - 2 * (k : ℤ) - 2) +
          (qBracket q (2 * (k : ℤ) + 2)) ^ 2) := by rfl

/-- General-weight two-index $q$-family $U_m^{(k,w)}(q) \in K^2$ defined by
$U_m^{(0,w)}(q) = h_m(q) (E_m^{(w)}(q), 1)$ and the $q$-recursion in $k$. -/
def qOddPair {K : Type*} [Field K] (w : ℕ) (q : K) : ℕ → ℕ → K × K
  | m, 0 => (qWeightH q m * qAltOddSum w q m, qWeightH q m)
  | m, k + 1 =>
    let t := qTransCoeff q m k
    let r := qRhoCoeff q (m + 1) k
    let u1 := qOddPair w q (m + 1) k
    let u0 := qOddPair w q m k
    (t * (u1.1 + r * u0.1), t * (u1.2 + r * u0.2))

/-- Base row equation $U_m^{(0,w)}(q) = h_m(q) (E_m^{(w)}(q), 1)$. -/
theorem qOddPair_zero {K : Type*} [Field K] (w : ℕ) (q : K) (m : ℕ) :
    qOddPair w q m 0 = (qWeightH q m * qAltOddSum w q m, qWeightH q m) := by rfl

/-- Recursive step equation for `qOddPair`. -/
theorem qOddPair_succ {K : Type*} [Field K] (w : ℕ) (q : K) (m k : ℕ) :
    qOddPair w q m (k + 1) =
      (qTransCoeff q m k *
         ((qOddPair w q (m + 1) k).1 + qRhoCoeff q (m + 1) k * (qOddPair w q m k).1),
       qTransCoeff q m k *
         ((qOddPair w q (m + 1) k).2 + qRhoCoeff q (m + 1) k * (qOddPair w q m k).2)) := by rfl

/-- Weight-$3$ two-index $q$-family $U_m^{(k)}(q) = U_m^{(k,3)}(q) \in K^2$. -/
def qPair {K : Type*} [Field K] (q : K) (m k : ℕ) : K × K := qOddPair 3 q m k

/-- Definitional equation for `qPair`. -/
theorem qPair_def {K : Type*} [Field K] (q : K) (m k : ℕ) :
    qPair q m k = qOddPair 3 q m k := by rfl

/-- Base row equation $U_m^{(0)}(q) = h_m(q) (E_m(q), 1)$. -/
theorem qPair_zero {K : Type*} [Field K] (q : K) (m : ℕ) :
    qPair q m 0 = (qWeightH q m * qAltCubicSum q m, qWeightH q m) := by rfl

/-- Recursive step equation for `qPair`. -/
theorem qPair_succ {K : Type*} [Field K] (q : K) (m k : ℕ) :
    qPair q m (k + 1) =
      (qTransCoeff q m k *
         ((qPair q (m + 1) k).1 + qRhoCoeff q (m + 1) k * (qPair q m k).1),
       qTransCoeff q m k *
         ((qPair q (m + 1) k).2 + qRhoCoeff q (m + 1) k * (qPair q m k).2)) := by rfl

/-- Finite root-of-unity sum $\mathcal{E}_N^{(w)} = E_{(N-1)/2}^{(w)}(q_N)$ of weight `w`. -/
noncomputable def qFiniteLimitOdd (w N : ℕ) : ℂ := qAltOddSum w (qRoot N) (halfIndex N)

/-- Definitional equation for `qFiniteLimitOdd`. -/
theorem qFiniteLimitOdd_def (w N : ℕ) :
    qFiniteLimitOdd w N = qAltOddSum w (qRoot N) (halfIndex N) := by rfl

/-- Weight-$3$ finite root-of-unity sum $\mathcal{E}_N = \mathcal{E}_N^{(3)}$. -/
noncomputable def qFiniteLimit (N : ℕ) : ℂ := qFiniteLimitOdd 3 N

/-- Definitional equation for `qFiniteLimit`. -/
theorem qFiniteLimit_def (N : ℕ) : qFiniteLimit N = qFiniteLimitOdd 3 N := by rfl

/-! ### Specialization at $q = 1$, base values, and weight independence -/

/-- At $q = 1$, $E_m^{(w)}(1) = E_m^{(w)}$. -/
theorem qAltOddSum_one (w m : ℕ) : qAltOddSum w (1 : ℚ) m = altOddSum w m := by
  rw [qAltOddSum_def, altOddSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [one_pow, mul_one, QAnalogue.qInt_one_left]

/-- At $q = 1$, $E_m(1) = E_m$. -/
theorem qAltCubicSum_one (m : ℕ) : qAltCubicSum (1 : ℚ) m = altCubicSum m := by
  rw [qAltCubicSum_def, qAltOddSum_one, altOddSum_three]

/-- At $q = 1$, $h_m(1) = h_m$. -/
theorem qWeightH_one (m : ℕ) : qWeightH (1 : ℚ) m = weightH m := by
  rw [qWeightH_def, weightH_def, QAnalogue.qFactorial_one_left, QAnalogue.qFactorial_one_left,
    QAnalogue.qInt_one_left, Nat.cast_ofNat, pow_mul]
  norm_num

/-- At $q = 1$, $T_m^{(k)}(1) = T_m^{(k)}$. -/
theorem qTransCoeff_one (m k : ℕ) : qTransCoeff (1 : ℚ) m k = transCoeff m k := by
  rw [qTransCoeff_def, transCoeff_def, qBracket_one_left, qBracket_one_left]
  push_cast; rfl

/-- At $q = 1$, $\rho_m^{(k)}(1) = \rho_m^{(k)}$. -/
theorem qRhoCoeff_one (m k : ℕ) : qRhoCoeff (1 : ℚ) m k = rhoCoeff m k := by
  rw [qRhoCoeff_def, rhoCoeff_def]
  simp only [qBracket_one_left]
  push_cast; ring

/-- At $q = 1$, $U_m^{(k)}(1) = U_m^{(k)}$. -/
theorem qPair_one (m k : ℕ) : qPair (1 : ℚ) m k = classicalPair m k := by
  induction k generalizing m with
  | zero => rw [qPair_zero, classicalPair_zero, qWeightH_one, qAltCubicSum_one]
  | succ k ih =>
    rw [qPair_succ, classicalPair_succ, qTransCoeff_one, qRhoCoeff_one, ih (m + 1), ih m]

/-- Diagonal evaluation at $q = 1$:
$U_n^{(n)}(1) = \frac{(n!)^7}{2^n} (\frac{21}{4} C_n, A_n)$. -/
theorem qPair_diag_one (n : ℕ) :
    qPair (1 : ℚ) n n =
      (((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) * ((21 / 4 : ℚ) * seqC n),
       ((n.factorial : ℚ) ^ 7 / (2 : ℚ) ^ n) * seqA n) := by
  rw [qPair_one, ← classicalDiag_def]
  exact Prod.ext (classicalDiag_eq n).1 (classicalDiag_eq n).2

/-- Initial example $U_0^{(0)}(q) = (0, 1)$. -/
theorem qPair_zero_zero {K : Type*} [Field K] (q : K) : qPair q 0 0 = (0, 1) := by
  rw [qPair_zero, qWeightH_def, qAltCubicSum_def, qAltOddSum_def]
  simp [QAnalogue.qFactorial_zero]

/-- Initial example $U_1^{(0)}(q) = (q^2 / (1 + q)^2, 1 / (1 + q)^2)$ whenever $1 + q \ne 0$. -/
theorem qPair_one_zero {K : Type*} [Field K] (q : K) (hq : 1 + q ≠ 0) :
    qPair q 1 0 = (q ^ 2 / (1 + q) ^ 2, 1 / (1 + q) ^ 2) := by
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  have hH1 : qWeightH q 1 = 1 / (1 + q) ^ 2 := by
    rw [qWeightH_def, QAnalogue.qFactorial_one_right, show 2 * 1 = 2 by rfl,
      QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right, hq2]
    field_simp
  have hE1 : qAltCubicSum q 1 = q ^ 2 := by
    rw [qAltCubicSum_def, qAltOddSum_def]; simp [QAnalogue.qInt_one_right]
  rw [qPair_zero, hH1, hE1]
  exact Prod.ext (by field_simp) rfl

/-- The second coordinate of `qOddPair w q m k` is independent of the weight `w`. -/
theorem qOddPair_snd_eq {K : Type*} [Field K] (w : ℕ) (q : K) (m k : ℕ) :
    (qOddPair w q m k).2 = (qPair q m k).2 := by
  induction k generalizing m with
  | zero => rw [qOddPair_zero, qPair_zero]
  | succ k ih => rw [qOddPair_succ, qPair_succ, ih (m + 1), ih m]

/-! ### Integrality in $\mathcal{O}_p$ and reduction modulo $(1 - q_p)$ on $\mathcal{T}$ -/

private lemma zmod_natCast_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (h0 : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt h0 hlt)

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  simpa using zmod_natCast_ne_zero (p := p) (n := 2) (by omega) hp2

private lemma zmod_intCast_ne_zero {p : ℕ} [Fact p.Prime] {a : ℤ} (h0 : a ≠ 0)
    (hlt : |a| < (p : ℤ)) : (a : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := fun h ↦ h0 (by rw [h, mul_zero] at ht; exact ht)
  have h1 : 1 ≤ |t| := Int.one_le_abs ht0
  have hge : (p : ℤ) ≤ |a| := by
    rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]; nlinarith
  omega

private lemma isPIntegral_ofNat {p : ℕ} [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    IsPIntegral p (OfNat.ofNat n : ℚ) := by
  rw [← Nat.cast_ofNat]; exact isPIntegral_natCast n

private lemma cyclotomicMod_qInt_ne_zero {p n : ℕ} [Fact p.Prime] (h0 : 0 < n) (hlt : n < p) :
    cyclotomicMod p (QAnalogue.qInt (qRoot p) n) ≠ 0 := by
  rw [cyclotomicMod_qInt_qRoot]; exact zmod_natCast_ne_zero h0 hlt

private lemma cyclotomicMod_qBracket_ne_zero {p : ℕ} [Fact p.Prime] {a : ℤ} (h0 : a ≠ 0)
    (hlt : |a| < (p : ℤ)) : cyclotomicMod p (qBracket (qRoot p) a) ≠ 0 := by
  rw [cyclotomicMod_qBracket_qRoot]; exact zmod_intCast_ne_zero h0 hlt

private lemma qTransCoeff_denom_bounds {p m k : ℕ} (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1)) :
    (2 * (m : ℤ) - 2 * (k : ℤ) - 1) ≠ 0 ∧
    |2 * (m : ℤ) - 2 * (k : ℤ) - 1| < (p : ℤ) := by
  have h3r := three_le_quarterIndex hp
  have h2r := two_mul_quarterIndex_lt hp
  have h4r := four_mul_quarterIndex_sub_three_lt hp
  exact ⟨by omega, by rw [abs_lt]; omega⟩

private lemma qAltOddSum_term_mem_and_mod {p w n : ℕ} [Fact p.Prime] (h0 : 0 < n) (hlt : n < p) :
    (-1 : ℂ) ^ (n - 1) * qRoot p ^ (2 * n) / (QAnalogue.qInt (qRoot p) n) ^ w ∈
      cyclotomicLocalRing p ∧
    IsPIntegral p ((-1 : ℚ) ^ (n - 1) / (n : ℚ) ^ w) ∧
    cyclotomicMod p ((-1 : ℂ) ^ (n - 1) * qRoot p ^ (2 * n) / (QAnalogue.qInt (qRoot p) n) ^ w) =
      (((-1 : ℚ) ^ (n - 1) / (n : ℚ) ^ w : ℚ) : ZMod p) := by
  set O := cyclotomicLocalRing p
  have hneg1 : (-1 : ℂ) ∈ O := O.neg_mem O.one_mem
  have hnum : (-1 : ℂ) ^ (n - 1) * qRoot p ^ (2 * n) ∈ O :=
    O.mul_mem (O.pow_mem hneg1 _) (O.pow_mem (qRoot_mem_cyclotomicLocalRing p) _)
  have hqint := qInt_qRoot_mem_cyclotomicLocalRing p n
  have hden0 : cyclotomicMod p ((QAnalogue.qInt (qRoot p) n) ^ w) ≠ 0 := by
    rw [cyclotomicMod_pow hqint]; exact pow_ne_zero w (cyclotomicMod_qInt_ne_zero h0 hlt)
  have hqden0 : (((n : ℚ) ^ w : ℚ) : ZMod p) ≠ 0 := by
    rw [ratCast_zmod_pow (isPIntegral_natCast n), Rat.cast_natCast]
    exact pow_ne_zero w (zmod_natCast_ne_zero h0 hlt)
  refine ⟨div_mem_cyclotomicLocalRing hnum (O.pow_mem hqint w) hden0,
    isPIntegral_div (isPIntegral_pow (isPIntegral_neg isPIntegral_one) _)
      (isPIntegral_pow (isPIntegral_natCast n) w) hqden0, ?_⟩
  rw [cyclotomicMod_div hnum (O.pow_mem hqint w) hden0,
    cyclotomicMod_mul (O.pow_mem hneg1 _) (O.pow_mem (qRoot_mem_cyclotomicLocalRing p) _),
    cyclotomicMod_pow hneg1, cyclotomicMod_neg O.one_mem, cyclotomicMod_one,
    cyclotomicMod_pow (qRoot_mem_cyclotomicLocalRing p), cyclotomicMod_qRoot, one_pow, mul_one,
    cyclotomicMod_pow hqint, cyclotomicMod_qInt_qRoot,
    ratCast_zmod_div (isPIntegral_pow (isPIntegral_neg isPIntegral_one) _)
      (isPIntegral_pow (isPIntegral_natCast n) w) hqden0,
    ratCast_zmod_pow (isPIntegral_neg isPIntegral_one), ratCast_zmod_neg isPIntegral_one,
    Rat.cast_one, ratCast_zmod_pow (isPIntegral_natCast n), Rat.cast_natCast]

/-- For any prime `p` and `m < p`, $E_m^{(w)}(q_p) \in \mathcal{O}_p$. -/
theorem qAltOddSum_qRoot_mem_cyclotomicLocalRing {p m : ℕ} [Fact p.Prime] (hm : m < p) (w : ℕ) :
    qAltOddSum w (qRoot p) m ∈ cyclotomicLocalRing p := by
  rw [qAltOddSum_def]
  exact sum_mem_cyclotomicLocalRing _ fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; exact (qAltOddSum_term_mem_and_mod (by omega) (by omega)).1

/-- For any prime `p` and `m < p`, $E_m^{(w)}(q_p) \equiv E_m^{(w)} \pmod{1 - q_p}$. -/
theorem cyclotomicMod_qAltOddSum_qRoot {p m : ℕ} [Fact p.Prime] (hm : m < p) (w : ℕ) :
    cyclotomicMod p (qAltOddSum w (qRoot p) m) = (altOddSum w m : ZMod p) := by
  rw [qAltOddSum_def, altOddSum_def,
    cyclotomicMod_sum _ fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; exact (qAltOddSum_term_mem_and_mod (by omega) (by omega)).1,
    ratCast_zmod_sum fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; exact (qAltOddSum_term_mem_and_mod (by omega) (by omega)).2.1]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; exact (qAltOddSum_term_mem_and_mod (by omega) (by omega)).2.2

/-- For any prime `p` and `m < p`, $E_m(q_p) \in \mathcal{O}_p$. -/
theorem qAltCubicSum_qRoot_mem_cyclotomicLocalRing {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    qAltCubicSum (qRoot p) m ∈ cyclotomicLocalRing p := by
  rw [qAltCubicSum_def]; exact qAltOddSum_qRoot_mem_cyclotomicLocalRing hm 3

/-- For any prime `p` and `m < p`, $E_m(q_p) \equiv E_m \pmod{1 - q_p}$. -/
theorem cyclotomicMod_qAltCubicSum_qRoot {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    cyclotomicMod p (qAltCubicSum (qRoot p) m) = (altCubicSum m : ZMod p) := by
  rw [qAltCubicSum_def, cyclotomicMod_qAltOddSum_qRoot hm 3, altOddSum_three]

/-- For every prime `p`, $\mathcal{E}_p^{(w)} \in \mathcal{O}_p$. -/
theorem qFiniteLimitOdd_mem_cyclotomicLocalRing {p : ℕ} [Fact p.Prime] (w : ℕ) :
    qFiniteLimitOdd w p ∈ cyclotomicLocalRing p := by
  rw [qFiniteLimitOdd_def]
  exact qAltOddSum_qRoot_mem_cyclotomicLocalRing (halfIndex_lt (Fact.out : p.Prime).one_le) w

/-- For every prime `p`, $\mathcal{E}_p^{(w)} \equiv E_{(p-1)/2}^{(w)} \pmod{1 - q_p}$. -/
theorem cyclotomicMod_qFiniteLimitOdd {p : ℕ} [Fact p.Prime] (w : ℕ) :
    cyclotomicMod p (qFiniteLimitOdd w p) = (altOddSum w (halfIndex p) : ZMod p) := by
  rw [qFiniteLimitOdd_def]
  exact cyclotomicMod_qAltOddSum_qRoot (halfIndex_lt (Fact.out : p.Prime).one_le) w

/-- For every prime `p`, $\mathcal{E}_p \in \mathcal{O}_p$. -/
theorem qFiniteLimit_mem_cyclotomicLocalRing {p : ℕ} [Fact p.Prime] :
    qFiniteLimit p ∈ cyclotomicLocalRing p := by
  rw [qFiniteLimit_def]; exact qFiniteLimitOdd_mem_cyclotomicLocalRing 3

/-- For every prime `p`, $\mathcal{E}_p \equiv E_{(p-1)/2} \pmod{1 - q_p}$. -/
theorem cyclotomicMod_qFiniteLimit {p : ℕ} [Fact p.Prime] :
    cyclotomicMod p (qFiniteLimit p) = (altCubicSum (halfIndex p) : ZMod p) := by
  rw [qFiniteLimit_def, cyclotomicMod_qFiniteLimitOdd, altOddSum_three]

private lemma isPIntegral_weightH_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    IsPIntegral p (weightH m) := by
  rw [weightH_def]
  refine isPIntegral_div
    (isPIntegral_mul (isPIntegral_pow (isPIntegral_natCast _) 2) (isPIntegral_natCast _))
    (isPIntegral_pow (isPIntegral_ofNat 8) m) ?_
  rw [ratCast_zmod_pow (isPIntegral_ofNat 8), Rat.cast_ofNat,
    show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
  exact pow_ne_zero m (pow_ne_zero 3 (zmod_two_ne_zero hp))

/-- For any odd prime `p` and any `m`, $h_m(q_p) \in \mathcal{O}_p$. -/
theorem qWeightH_qRoot_mem_cyclotomicLocalRing {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    qWeightH (qRoot p) m ∈ cyclotomicLocalRing p := by
  set O := cyclotomicLocalRing p
  rw [qWeightH_def]
  refine div_mem_cyclotomicLocalRing
    (O.mul_mem (O.pow_mem (qFactorial_qRoot_mem_cyclotomicLocalRing p m) 2)
      (qFactorial_qRoot_mem_cyclotomicLocalRing p (2 * m)))
    (O.pow_mem (qInt_qRoot_mem_cyclotomicLocalRing p 2) (3 * m)) ?_
  rw [cyclotomicMod_pow (qInt_qRoot_mem_cyclotomicLocalRing p 2), cyclotomicMod_qInt_qRoot]
  exact pow_ne_zero _ (by simpa using zmod_two_ne_zero hp)

/-- For any odd prime `p` and any `m`, $h_m(q_p) \equiv h_m \pmod{1 - q_p}$. -/
theorem cyclotomicMod_qWeightH_qRoot {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    cyclotomicMod p (qWeightH (qRoot p) m) = (weightH m : ZMod p) := by
  set O := cyclotomicLocalRing p
  have h2ne := zmod_two_ne_zero (p := p) hp
  have hfm := qFactorial_qRoot_mem_cyclotomicLocalRing p m
  have hf2m := qFactorial_qRoot_mem_cyclotomicLocalRing p (2 * m)
  have hq2 := qInt_qRoot_mem_cyclotomicLocalRing p 2
  have hden0 : cyclotomicMod p ((QAnalogue.qInt (qRoot p) 2) ^ (3 * m)) ≠ 0 := by
    rw [cyclotomicMod_pow hq2, cyclotomicMod_qInt_qRoot]; exact pow_ne_zero _ (by simpa using h2ne)
  have h8den0 : (((8 : ℚ) ^ m : ℚ) : ZMod p) ≠ 0 := by
    rw [ratCast_zmod_pow (isPIntegral_ofNat 8), Rat.cast_ofNat,
      show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]
    exact pow_ne_zero m (pow_ne_zero 3 h2ne)
  rw [qWeightH_def, weightH_def,
    cyclotomicMod_div (O.mul_mem (O.pow_mem hfm 2) hf2m) (O.pow_mem hq2 (3 * m)) hden0,
    cyclotomicMod_mul (O.pow_mem hfm 2) hf2m, cyclotomicMod_pow hfm,
    cyclotomicMod_qFactorial_qRoot, cyclotomicMod_qFactorial_qRoot,
    cyclotomicMod_pow hq2, cyclotomicMod_qInt_qRoot,
    ratCast_zmod_div
      (isPIntegral_mul (isPIntegral_pow (isPIntegral_natCast _) 2) (isPIntegral_natCast _))
      (isPIntegral_pow (isPIntegral_ofNat 8) m) h8den0,
    ratCast_zmod_mul (isPIntegral_pow (isPIntegral_natCast _) 2) (isPIntegral_natCast _),
    ratCast_zmod_pow (isPIntegral_natCast _), Rat.cast_natCast, Rat.cast_natCast,
    ratCast_zmod_pow (isPIntegral_ofNat 8), Rat.cast_ofNat,
    show ((2 : ℕ) : ZMod p) ^ (3 * m) = (8 : ZMod p) ^ m by rw [pow_mul]; norm_num]

/-- For prime `p ≥ 11`, the residue of $h_{(p-1)/2}(q_p)$ modulo $(1 - q_p)$ is nonzero. -/
theorem cyclotomicMod_qWeightH_half_ne_zero {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    cyclotomicMod p (qWeightH (qRoot p) (halfIndex p)) ≠ 0 := by
  rw [cyclotomicMod_qWeightH_qRoot (by omega)]; exact weightH_half_zmod_ne_zero hp

/-- For prime `p ≥ 11`, $h_{(p-1)/2}(q_p) \ne 0$. -/
theorem qWeightH_half_ne_zero {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    qWeightH (qRoot p) (halfIndex p) ≠ 0 :=
  ne_zero_of_cyclotomicMod_ne_zero (qWeightH_qRoot_mem_cyclotomicLocalRing (by omega) _)
    (cyclotomicMod_qWeightH_half_ne_zero hp)

private lemma isPIntegral_transCoeff_local {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1)) :
    IsPIntegral p (transCoeff m k) := by
  have hb := qTransCoeff_denom_bounds hp hk hm
  rw [transCoeff_def,
    show 2 * (m : ℚ) - 2 * (k : ℚ) - 1 = ((2 * (m : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℚ) by
      push_cast; ring]
  exact isPIntegral_div (isPIntegral_ofNat 2) (isPIntegral_intCast _)
    (by rw [Rat.cast_intCast]; exact zmod_intCast_ne_zero hb.1 hb.2)

/-- On the triangle `k + 1 ≤ r`, `m ≤ 2r - (k + 1)` for prime `p ≥ 11`,
$T_m^{(k)}(q_p) \in \mathcal{O}_p$. -/
theorem qTransCoeff_qRoot_mem_cyclotomicLocalRing {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1)) :
    qTransCoeff (qRoot p) m k ∈ cyclotomicLocalRing p := by
  have hb := qTransCoeff_denom_bounds hp hk hm
  rw [qTransCoeff_def]
  exact div_mem_cyclotomicLocalRing (qBracket_qRoot_mem_cyclotomicLocalRing p 2)
    (qBracket_qRoot_mem_cyclotomicLocalRing p _) (cyclotomicMod_qBracket_ne_zero hb.1 hb.2)

/-- On the triangle `k + 1 ≤ r`, `m ≤ 2r - (k + 1)` for prime `p ≥ 11`,
$T_m^{(k)}(q_p) \equiv T_m^{(k)} \pmod{1 - q_p}$. -/
theorem cyclotomicMod_qTransCoeff_qRoot {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k + 1 ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - (k + 1)) :
    cyclotomicMod p (qTransCoeff (qRoot p) m k) = (transCoeff m k : ZMod p) := by
  have hb := qTransCoeff_denom_bounds hp hk hm
  have ha0 : (((2 * (m : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℚ) : ZMod p) ≠ 0 := by
    rw [Rat.cast_intCast]; exact zmod_intCast_ne_zero hb.1 hb.2
  rw [qTransCoeff_def, transCoeff_def,
    show 2 * (m : ℚ) - 2 * (k : ℚ) - 1 = ((2 * (m : ℤ) - 2 * (k : ℤ) - 1 : ℤ) : ℚ) by
      push_cast; ring,
    cyclotomicMod_div (qBracket_qRoot_mem_cyclotomicLocalRing p 2)
      (qBracket_qRoot_mem_cyclotomicLocalRing p _) (cyclotomicMod_qBracket_ne_zero hb.1 hb.2),
    cyclotomicMod_qBracket_qRoot, cyclotomicMod_qBracket_qRoot,
    ratCast_zmod_div (isPIntegral_ofNat 2) (isPIntegral_intCast _) ha0,
    Rat.cast_ofNat, Rat.cast_intCast]
  push_cast; rfl

private lemma rhoCoeff_eq_int_div_four (m k : ℕ) :
    rhoCoeff m k =
      ((((m : ℤ) - 2 * (k : ℤ) - 2) * (2 * (m : ℤ) + 2 * (k : ℤ) + 1) *
        ((m : ℤ) ^ 2 - 2 * ((k : ℤ) + 1) * (m : ℤ) + 4 * ((k : ℤ) + 1) ^ 2) : ℤ) : ℚ) / 4 := by
  rw [rhoCoeff_def]; push_cast; ring

private lemma isPIntegral_rhoCoeff_local {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m k : ℕ) :
    IsPIntegral p (rhoCoeff m k) := by
  rw [rhoCoeff_eq_int_div_four]
  refine isPIntegral_div (isPIntegral_intCast _) (isPIntegral_ofNat 4) ?_
  rw [Rat.cast_ofNat, show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num]
  exact pow_ne_zero 2 (zmod_two_ne_zero hp)

/-- For any odd prime `p` and any `m, k`, $\rho_m^{(k)}(q_p) \in \mathcal{O}_p$. -/
theorem qRhoCoeff_qRoot_mem_cyclotomicLocalRing {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m k : ℕ) :
    qRhoCoeff (qRoot p) m k ∈ cyclotomicLocalRing p := by
  set O := cyclotomicLocalRing p
  have hb := qBracket_qRoot_mem_cyclotomicLocalRing p
  rw [qRhoCoeff_def]
  refine O.mul_mem
    (div_mem_cyclotomicLocalRing (O.mul_mem (hb _) (hb _)) (O.pow_mem (hb 2) 2) ?_)
    (O.add_mem (O.mul_mem (hb _) (hb _)) (O.pow_mem (hb _) 2))
  rw [cyclotomicMod_pow (hb 2), cyclotomicMod_qBracket_qRoot]
  exact pow_ne_zero 2 (by simpa using zmod_two_ne_zero hp)

/-- For any odd prime `p` and any `m, k`, $\rho_m^{(k)}(q_p) \equiv \rho_m^{(k)}
\pmod{1 - q_p}$. -/
theorem cyclotomicMod_qRhoCoeff_qRoot {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m k : ℕ) :
    cyclotomicMod p (qRhoCoeff (qRoot p) m k) = (rhoCoeff m k : ZMod p) := by
  set O := cyclotomicLocalRing p
  have hb := qBracket_qRoot_mem_cyclotomicLocalRing p
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp
  have hden0 : cyclotomicMod p ((qBracket (qRoot p) 2) ^ 2) ≠ 0 := by
    rw [cyclotomicMod_pow (hb 2), cyclotomicMod_qBracket_qRoot]
    exact pow_ne_zero 2 (by simpa using h2ne)
  have h4ne : ((4 : ℚ) : ZMod p) ≠ 0 := by
    rw [Rat.cast_ofNat, show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num]
    exact pow_ne_zero 2 h2ne
  rw [qRhoCoeff_def, rhoCoeff_eq_int_div_four,
    cyclotomicMod_mul
      (div_mem_cyclotomicLocalRing (O.mul_mem (hb _) (hb _)) (O.pow_mem (hb 2) 2) hden0)
      (O.add_mem (O.mul_mem (hb _) (hb _)) (O.pow_mem (hb _) 2)),
    cyclotomicMod_div (O.mul_mem (hb _) (hb _)) (O.pow_mem (hb 2) 2) hden0,
    cyclotomicMod_mul (hb _) (hb _), cyclotomicMod_pow (hb 2),
    cyclotomicMod_add (O.mul_mem (hb _) (hb _)) (O.pow_mem (hb _) 2),
    cyclotomicMod_mul (hb _) (hb _), cyclotomicMod_pow (hb _),
    cyclotomicMod_qBracket_qRoot, cyclotomicMod_qBracket_qRoot, cyclotomicMod_qBracket_qRoot,
    cyclotomicMod_qBracket_qRoot, cyclotomicMod_qBracket_qRoot,
    ratCast_zmod_div (isPIntegral_intCast _) (isPIntegral_ofNat 4) h4ne,
    Rat.cast_intCast, Rat.cast_ofNat]
  push_cast
  rw [show (2 : ZMod p) ^ 2 = 4 by norm_num, div_mul_eq_mul_div]
  congr 1; ring

/-- Both coordinates of $U_m^{(k,w)}(q_p)$ lie in $\mathcal{O}_p$ on the triangle
`k ≤ quarterIndex p`, `m ≤ 2 * quarterIndex p - k` for prime `p ≥ 11`. -/
theorem qOddPair_qRoot_mem_cyclotomicLocalRing {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - k) (w : ℕ) :
    (qOddPair w (qRoot p) m k).1 ∈ cyclotomicLocalRing p ∧
    (qOddPair w (qRoot p) m k).2 ∈ cyclotomicLocalRing p := by
  set O := cyclotomicLocalRing p
  induction k generalizing m with
  | zero =>
    rw [qOddPair_zero]
    have hlt : m < p := lt_of_le_of_lt (by omega) (two_mul_quarterIndex_lt hp)
    exact ⟨O.mul_mem (qWeightH_qRoot_mem_cyclotomicLocalRing (by omega) m)
        (qAltOddSum_qRoot_mem_cyclotomicLocalRing hlt w),
      qWeightH_qRoot_mem_cyclotomicLocalRing (by omega) m⟩
  | succ k ih =>
    rw [qOddPair_succ]
    have h1 := ih (by omega) (by omega : m + 1 ≤ 2 * quarterIndex p - k)
    have h0 := ih (by omega) (by omega : m ≤ 2 * quarterIndex p - k)
    have ht := qTransCoeff_qRoot_mem_cyclotomicLocalRing hp hk hm
    have hr := qRhoCoeff_qRoot_mem_cyclotomicLocalRing (p := p) (by omega) (m + 1) k
    exact ⟨O.mul_mem ht (O.add_mem h1.1 (O.mul_mem hr h0.1)),
      O.mul_mem ht (O.add_mem h1.2 (O.mul_mem hr h0.2))⟩

/-- Both coordinates of $U_m^{(k)}(q_p)$ lie in $\mathcal{O}_p$ on the triangle
`k ≤ quarterIndex p`, `m ≤ 2 * quarterIndex p - k` for prime `p ≥ 11`. -/
theorem qPair_qRoot_mem_cyclotomicLocalRing {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - k) :
    (qPair (qRoot p) m k).1 ∈ cyclotomicLocalRing p ∧
    (qPair (qRoot p) m k).2 ∈ cyclotomicLocalRing p := by
  rw [qPair_def]; exact qOddPair_qRoot_mem_cyclotomicLocalRing hp hk hm 3

/-- Modulo $(1 - q_p)$, $U_m^{(k)}(q_p)$ reduces to $U_m^{(k)}$ on the triangle
`k ≤ quarterIndex p`, `m ≤ 2 * quarterIndex p - k` for prime `p ≥ 11`. -/
theorem cyclotomicMod_qPair_qRoot {p m k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hk : k ≤ quarterIndex p) (hm : m ≤ 2 * quarterIndex p - k) :
    cyclotomicMod p (qPair (qRoot p) m k).1 = ((classicalPair m k).1 : ZMod p) ∧
    cyclotomicMod p (qPair (qRoot p) m k).2 = ((classicalPair m k).2 : ZMod p) := by
  induction k generalizing m with
  | zero =>
    rw [qPair_zero, classicalPair_zero]
    have hlt : m < p := lt_of_le_of_lt (by omega) (two_mul_quarterIndex_lt hp)
    have hEint : IsPIntegral p (altCubicSum m) := by
      rw [← altOddSum_three]; exact isPIntegral_altOddSum hlt
    exact ⟨by
      rw [cyclotomicMod_mul (qWeightH_qRoot_mem_cyclotomicLocalRing (by omega) m)
        (qAltCubicSum_qRoot_mem_cyclotomicLocalRing hlt),
        cyclotomicMod_qWeightH_qRoot (by omega), cyclotomicMod_qAltCubicSum_qRoot hlt,
        ratCast_zmod_mul (isPIntegral_weightH_of_ne_two (by omega) m) hEint],
      cyclotomicMod_qWeightH_qRoot (by omega) m⟩
  | succ k ih =>
    set r := quarterIndex p; set O := cyclotomicLocalRing p
    have h1 := ih (by omega) (by omega : m + 1 ≤ 2 * r - k)
    have h0 := ih (by omega) (by omega : m ≤ 2 * r - k)
    have h1m := qPair_qRoot_mem_cyclotomicLocalRing hp (by omega) (by omega : m + 1 ≤ 2 * r - k)
    have h0m := qPair_qRoot_mem_cyclotomicLocalRing hp (by omega) (by omega : m ≤ 2 * r - k)
    have h1p := isPIntegral_classicalPair (p := p) hp (by omega) (by omega : m + 1 ≤ 2 * r - k)
    have h0p := isPIntegral_classicalPair (p := p) hp (by omega) (by omega : m ≤ 2 * r - k)
    have htm := qTransCoeff_qRoot_mem_cyclotomicLocalRing hp hk hm
    have hrm := qRhoCoeff_qRoot_mem_cyclotomicLocalRing (p := p) (by omega) (m + 1) k
    have htp := isPIntegral_transCoeff_local hp hk hm
    have hrp := isPIntegral_rhoCoeff_local (p := p) (by omega) (m + 1) k
    have hstep : ∀ (x y : ℂ) (a b : ℚ), x ∈ O → y ∈ O → IsPIntegral p a → IsPIntegral p b →
        cyclotomicMod p x = (a : ZMod p) → cyclotomicMod p y = (b : ZMod p) →
        cyclotomicMod p (qTransCoeff (qRoot p) m k * (x + qRhoCoeff (qRoot p) (m + 1) k * y)) =
          ((transCoeff m k * (a + rhoCoeff (m + 1) k * b) : ℚ) : ZMod p) :=
      fun x y a b hx hy ha hb hxa hyb ↦ by
        rw [cyclotomicMod_mul htm (O.add_mem hx (O.mul_mem hrm hy)),
          cyclotomicMod_add hx (O.mul_mem hrm hy), cyclotomicMod_mul hrm hy,
          cyclotomicMod_qTransCoeff_qRoot hp hk hm, cyclotomicMod_qRhoCoeff_qRoot (by omega),
          hxa, hyb, ratCast_zmod_mul htp (isPIntegral_add ha (isPIntegral_mul hrp hb)),
          ratCast_zmod_add ha (isPIntegral_mul hrp hb), ratCast_zmod_mul hrp hb]
    rw [qPair_succ, classicalPair_succ]
    exact ⟨hstep _ _ _ _ h1m.1 h0m.1 h1p.1 h0p.1 h1.1 h0.1,
      hstep _ _ _ _ h1m.2 h0m.2 h1p.2 h0p.2 h1.2 h0.2⟩

/-! ### Proportionality and coordinate ratios at primitive roots of unity -/

private lemma qFactorial_qRoot_eq_zero_of_le {p n : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    QAnalogue.qFactorial (qRoot p) n = 0 := by
  rw [QAnalogue.qFactorial_eq_prod_Icc]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, hpn⟩) (qInt_qRoot_self hp)

private lemma qRhoCoeff_qRoot_eq_zero {p m k : ℕ} (hp : 2 ≤ p)
    (hsum : 2 * (m + 1) + 2 * k + 1 = p) : qRhoCoeff (qRoot p) (m + 1) k = 0 := by
  rw [qRhoCoeff_def,
    show (2 * ((m + 1 : ℕ) : ℤ) + 2 * (k : ℤ) + 1) = (p : ℤ) by omega,
    qBracket_natCast, qInt_qRoot_self hp, mul_zero, zero_div, zero_mul]

private noncomputable def diagScalar (p S k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, qTransCoeff (qRoot p) (S - (j + 1)) j

private lemma diagScalar_succ (p S k : ℕ) :
    diagScalar p S (k + 1) = diagScalar p S k * qTransCoeff (qRoot p) (S - (k + 1)) k := by
  rw [diagScalar, Finset.prod_range_succ]; rfl

private lemma diagScalar_mem_cyclotomicLocalRing {p S k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hS : S ≤ 2 * quarterIndex p) (hk : k ≤ quarterIndex p) :
    diagScalar p S k ∈ cyclotomicLocalRing p :=
  prod_mem_cyclotomicLocalRing _ fun j hj ↦ by
    rw [Finset.mem_range] at hj
    exact qTransCoeff_qRoot_mem_cyclotomicLocalRing hp (by omega) (by omega)

private lemma cyclotomicMod_diagScalar_ne_zero {p S k : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hS : S ≤ 2 * quarterIndex p) (hk : k ≤ quarterIndex p) :
    cyclotomicMod p (diagScalar p S k) ≠ 0 := by
  rw [diagScalar, cyclotomicMod_prod _ fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact qTransCoeff_qRoot_mem_cyclotomicLocalRing hp (by omega) (by omega),
    Finset.prod_ne_zero_iff]
  intro j hj; rw [Finset.mem_range] at hj
  have hb := qTransCoeff_denom_bounds hp (by omega : j + 1 ≤ quarterIndex p)
    (by omega : S - (j + 1) ≤ 2 * quarterIndex p - (j + 1))
  rw [qTransCoeff_def, cyclotomicMod_div (qBracket_qRoot_mem_cyclotomicLocalRing p 2)
    (qBracket_qRoot_mem_cyclotomicLocalRing p _) (cyclotomicMod_qBracket_ne_zero hb.1 hb.2),
    cyclotomicMod_qBracket_qRoot, cyclotomicMod_qBracket_qRoot]
  exact div_ne_zero (by simpa using zmod_two_ne_zero (p := p) (by omega))
    (zmod_intCast_ne_zero hb.1 hb.2)

private lemma qOddPair_diag_zero_rho {p S : ℕ} (hp : 2 ≤ p) (hsum : 2 * S + 1 = p) :
    ∀ k ≤ S, ∀ w : ℕ,
      (qOddPair w (qRoot p) (S - k) k).1 =
        diagScalar p S k * (qOddPair w (qRoot p) S 0).1 ∧
      (qOddPair w (qRoot p) (S - k) k).2 =
        diagScalar p S k * (qOddPair w (qRoot p) S 0).2
  | 0, _, w => by simp [diagScalar]
  | k + 1, hk, w => by
    have ih := qOddPair_diag_zero_rho hp hsum k (by omega) w
    have hm1 : S - (k + 1) + 1 = S - k := by omega
    have hrho : qRhoCoeff (qRoot p) (S - (k + 1) + 1) k = 0 :=
      qRhoCoeff_qRoot_eq_zero hp (by omega)
    rw [qOddPair_succ, hrho, hm1, zero_mul, add_zero, zero_mul, add_zero, diagScalar_succ]
    exact ⟨by rw [ih.1]; ring, by rw [ih.2]; ring⟩

private noncomputable def secondDiagScalar (p : ℕ) : ℕ → ℂ
  | 0 => 0
  | k + 1 =>
    qTransCoeff (qRoot p) (2 * quarterIndex p - (k + 1)) k *
      (secondDiagScalar p k +
        qRhoCoeff (qRoot p) (2 * quarterIndex p - k) k * diagScalar p (halfIndex p) k)

private lemma secondDiagScalar_mem_cyclotomicLocalRing {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hM : 2 * quarterIndex p - 1 = halfIndex p) :
    ∀ k ≤ quarterIndex p, secondDiagScalar p k ∈ cyclotomicLocalRing p
  | 0, _ => (cyclotomicLocalRing p).zero_mem
  | k + 1, hk => by
    set O := cyclotomicLocalRing p
    have ih := secondDiagScalar_mem_cyclotomicLocalRing hp hM k (by omega)
    exact O.mul_mem (qTransCoeff_qRoot_mem_cyclotomicLocalRing hp hk le_rfl)
      (O.add_mem ih (O.mul_mem (qRhoCoeff_qRoot_mem_cyclotomicLocalRing (by omega) _ _)
        (diagScalar_mem_cyclotomicLocalRing hp (by omega) (by omega))))

private lemma qOddPair_second_diag {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (h3 : p = 4 * quarterIndex p - 1) (hM : 2 * quarterIndex p - 1 = halfIndex p) :
    ∀ k ≤ quarterIndex p, ∀ w : ℕ,
      (qOddPair w (qRoot p) (2 * quarterIndex p - k) k).1 =
        secondDiagScalar p k * (qOddPair w (qRoot p) (halfIndex p) 0).1 ∧
      (qOddPair w (qRoot p) (2 * quarterIndex p - k) k).2 =
        secondDiagScalar p k * (qOddPair w (qRoot p) (halfIndex p) 0).2
  | 0, _, w => by
    have h4r : p ≤ 2 * (2 * quarterIndex p) := by omega
    have hH0 : qWeightH (qRoot p) (2 * quarterIndex p) = 0 := by
      rw [qWeightH_def, qFactorial_qRoot_eq_zero_of_le (by omega) h4r, mul_zero, zero_div]
    simp [secondDiagScalar, qOddPair_zero, hH0]
  | k + 1, hk, w => by
    have h3r := three_le_quarterIndex hp
    have ih := qOddPair_second_diag hp h3 hM k (by omega) w
    have hdiag := qOddPair_diag_zero_rho (p := p) (S := halfIndex p) (by omega) (by omega)
      k (by omega) w
    have hm1 : 2 * quarterIndex p - (k + 1) + 1 = 2 * quarterIndex p - k := by omega
    have hm0 : 2 * quarterIndex p - (k + 1) = halfIndex p - k := by omega
    rw [← hm0] at hdiag
    rw [qOddPair_succ, hm1, ih.1, ih.2, hdiag.1, hdiag.2, secondDiagScalar]
    exact ⟨by ring, by ring⟩

private lemma zmod_21_ne_zero {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) : (21 : ZMod p) ≠ 0 := by
  have hnd : ¬ p ∣ 21 := fun hd ↦ by
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3 * 7 from hd) with h | h <;>
      have := Nat.le_of_dvd (by omega) h <;> omega
  simpa using (ZMod.natCast_eq_zero_iff 21 p).not.mpr hnd

/-- Explicit proportionality at $q = q_p$ when $p = 4r + 1$:
$U_r^{(r,w)}(q_p) = \bigl(\prod_{j=0}^{r-1} [2]_{q_p} / [4j+1]_{q_p}\bigr) U_M^{(0,w)}(q_p)$. -/
theorem qOddPair_quarter_one_mod_four {p : ℕ} (hp : 2 ≤ p)
    (h1 : p = 4 * quarterIndex p + 1) (w : ℕ) :
    let γ : ℂ := ∏ j ∈ Finset.range (quarterIndex p),
      QAnalogue.qInt (qRoot p) 2 / QAnalogue.qInt (qRoot p) (4 * j + 1)
    (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).1 =
      γ * (qOddPair w (qRoot p) (halfIndex p) 0).1 ∧
    (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).2 =
      γ * (qOddPair w (qRoot p) (halfIndex p) 0).2 := by
  set r := quarterIndex p with hr_def
  have hM : 2 * r = halfIndex p := by rw [hr_def, quarterIndex_def, halfIndex_def] at *; omega
  have hdiag := qOddPair_diag_zero_rho (p := p) (S := halfIndex p) (by omega) (by omega)
    r (by omega) w
  rw [show halfIndex p - r = r by omega] at hdiag
  have hγ : diagScalar p (halfIndex p) r =
      ∏ j ∈ Finset.range r, QAnalogue.qInt (qRoot p) 2 / QAnalogue.qInt (qRoot p) (4 * j + 1) := by
    rw [diagScalar,
      ← Finset.prod_range_reflect
        (fun j ↦ QAnalogue.qInt (qRoot p) 2 / QAnalogue.qInt (qRoot p) (4 * j + 1)) r]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have harg : (2 * ((halfIndex p - (j + 1) : ℕ) : ℤ) - 2 * (j : ℤ) - 1) =
        ((4 * (r - 1 - j) + 1 : ℕ) : ℤ) := by omega
    rw [qTransCoeff_def, harg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      qBracket_natCast, qBracket_natCast]
  simpa only [hγ] using hdiag

/-- Unified proportionality theorem at primitive $p$-th roots of unity: for every prime $p \ge 11$,
there exists a weight-independent unit $\gamma \in \mathcal{O}_p^\times$ such that
$U_r^{(r,w)}(q_p) = \gamma \, U_{(p-1)/2}^{(0,w)}(q_p)$ for every `w : ℕ`. -/
theorem exists_qOddPair_quarter_proportional {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ γ : ℂ, γ ∈ cyclotomicLocalRing p ∧ cyclotomicMod p γ ≠ 0 ∧ γ ≠ 0 ∧
      ∀ w : ℕ,
        (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).1 =
          γ * (qOddPair w (qRoot p) (halfIndex p) 0).1 ∧
        (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).2 =
          γ * (qOddPair w (qRoot p) (halfIndex p) 0).2 := by
  set r := quarterIndex p; set M := halfIndex p
  have h3r : 3 ≤ r := three_le_quarterIndex hp; have h2r : 2 * r < p := two_mul_quarterIndex_lt hp
  rcases prime_four_cases (p := p) (by omega) with ⟨h1, hM⟩ | ⟨h3, hM⟩
  · have hmem := diagScalar_mem_cyclotomicLocalRing hp (S := M) (by omega) le_rfl
    have hne := cyclotomicMod_diagScalar_ne_zero hp (S := M) (by omega) le_rfl
    refine ⟨diagScalar p M r, hmem, hne, ne_zero_of_cyclotomicMod_ne_zero hmem hne, fun w ↦ ?_⟩
    have hdiag := qOddPair_diag_zero_rho (p := p) (S := M) (by omega) (by omega) r (by omega) w
    rwa [show M - r = r by omega] at hdiag
  · have hd_mem := secondDiagScalar_mem_cyclotomicLocalRing hp hM r le_rfl
    have hprop : ∀ w : ℕ, (qOddPair w (qRoot p) r r).1 =
        secondDiagScalar p r * (qOddPair w (qRoot p) M 0).1 ∧
        (qOddPair w (qRoot p) r r).2 =
          secondDiagScalar p r * (qOddPair w (qRoot p) M 0).2 := fun w ↦ by
      have h := qOddPair_second_diag hp h3 hM r le_rfl w
      rwa [show 2 * r - r = r by omega] at h
    have hd_mod : cyclotomicMod p (secondDiagScalar p r) =
        (21 * (r : ZMod p) ^ 3 / 2) *
          ∏ j ∈ Finset.range (r - 1), (2 : ZMod p) / (4 * (j : ZMod p) + 3) := by
      have h2 := (hprop 3).2; rw [← qPair_def, qOddPair_zero] at h2
      have hmod_eq := congrArg (cyclotomicMod p) h2
      rw [(cyclotomicMod_qPair_qRoot hp le_rfl (by omega)).2, ← classicalDiag_def,
        (classicalDiag_quarter_zmod_three_mod_four hp h3).2, classicalPair_zero,
        cyclotomicMod_mul hd_mem (qWeightH_qRoot_mem_cyclotomicLocalRing (by omega) M),
        cyclotomicMod_qWeightH_qRoot (by omega) M] at hmod_eq
      exact (mul_right_cancel₀ (weightH_half_zmod_ne_zero hp) hmod_eq).symm
    have hd_mod_ne : cyclotomicMod p (secondDiagScalar p r) ≠ 0 := by
      rw [hd_mod]
      have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
      have hrne : (r : ZMod p) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
      refine mul_ne_zero
        (div_ne_zero (mul_ne_zero (zmod_21_ne_zero hp) (pow_ne_zero 3 hrne)) h2ne) ?_
      rw [Finset.prod_ne_zero_iff]; intro j hj; rw [Finset.mem_range] at hj
      exact div_ne_zero h2ne (by
        simpa [Nat.cast_add, Nat.cast_mul] using
          zmod_natCast_ne_zero (p := p) (n := 4 * j + 3) (by omega) (by omega))
    exact ⟨secondDiagScalar p r, hd_mem, hd_mod_ne,
      ne_zero_of_cyclotomicMod_ne_zero hd_mem hd_mod_ne, hprop⟩

/-- Evaluation of the general-weight $q$-family at a primitive $p$-th root of unity (`p ≥ 11`
prime): $(U_r^{(r,w)}(q_p))_2 \ne 0$ and $(U_r^{(r,w)}(q_p))_1 / (U_r^{(r,w)}(q_p))_2 =
E_{(p-1)/2}^{(w)}(q_p)$. -/
theorem qOddPair_quarter_root_of_unity {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (w : ℕ) :
    (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).2 ≠ 0 ∧
    (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).1 /
      (qOddPair w (qRoot p) (quarterIndex p) (quarterIndex p)).2 =
      qAltOddSum w (qRoot p) (halfIndex p) := by
  rcases exists_qOddPair_quarter_proportional hp with ⟨γ, _, _, hγ0, hprop⟩
  rcases hprop w with ⟨h1, h2⟩; rw [qOddPair_zero] at h1 h2
  have hden0 : γ * qWeightH (qRoot p) (halfIndex p) ≠ 0 :=
    mul_ne_zero hγ0 (qWeightH_half_ne_zero hp)
  exact ⟨by rw [h2]; exact hden0, by rw [h1, h2, ← mul_assoc, mul_div_cancel_left₀ _ hden0]⟩

/-- Evaluation of the weight-$3$ $q$-family at a primitive $p$-th root of unity (`p ≥ 11` prime):
$(U_r^{(r)}(q_p))_2 \ne 0$ and $(U_r^{(r)}(q_p))_1 / (U_r^{(r)}(q_p))_2 = E_{(p-1)/2}(q_p)$. -/
theorem qPair_quarter_root_of_unity {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    (qPair (qRoot p) (quarterIndex p) (quarterIndex p)).2 ≠ 0 ∧
    (qPair (qRoot p) (quarterIndex p) (quarterIndex p)).1 /
      (qPair (qRoot p) (quarterIndex p) (quarterIndex p)).2 =
      qAltCubicSum (qRoot p) (halfIndex p) := by
  rw [qPair_def, qAltCubicSum_def]; exact qOddPair_quarter_root_of_unity hp 3

end Papers.arxiv_2609_18271
