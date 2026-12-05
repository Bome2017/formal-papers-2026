module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Misra, Bidisha Roy, B. Sury, "On
   existence of generalised Lehmer numbers modulo primes", arXiv:2609.24082,
   https://arxiv.org/abs/2609.24082. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_24082/README.md.
-/

public import Papers.arxiv_2609_24082.CombinatorialSum
public import Papers.arxiv_2609_24082.CotangentBound
public import Papers.arxiv_2609_24082.FourierDecomposition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Asymptotic Theorems for Generalised Lehmer Tuples Modulo Primes

Main asymptotic formula with explicit error terms for the count $\mathcal{M}_{p,q}$ of generalised
Lehmer $q$-tuples modulo primes $p$, the simplification for $p \equiv 1 \pmod{q}$, the sharpened
specialization to $q = 3$, and concrete non-vacuity checks for Bikram Misra, Bidisha Roy, and
B. Sury, *On existence of generalised Lehmer numbers modulo primes* (`arXiv:2609.24082`).

All proofs use standard Lean axioms.

## Main declarations

- Power-sum estimates for $A_{q,m}$:
  `Papers.arxiv_2609_24082.sum_lehmerMixedAbsSum_pow_le`,
  `Papers.arxiv_2609_24082.sum_lehmerMixedAbsSum_pow_le_coarse`.
- Main asymptotic formula:
  `Papers.arxiv_2609_24082.norm_lehmerTupleCount_asymptotic`,
  `Papers.arxiv_2609_24082.abs_lehmerTupleCount_asymptotic`,
  `Papers.arxiv_2609_24082.generalisedLehmerTuple_asymptotic`.
- Vanishing secondary term when $p \equiv 1 \pmod{q}$:
  `Papers.arxiv_2609_24082.abs_lehmerTupleCount_asymptotic_modEq_one`.
- Sharpened $q = 3$ asymptotic formulas:
  `Papers.arxiv_2609_24082.abs_lehmerTupleCount_three_modEq_one`,
  `Papers.arxiv_2609_24082.abs_lehmerTupleCount_three_modEq_two`.
- Intended-domain non-vacuity witnesses:
  `Papers.arxiv_2609_24082.lehmerTupleCount_two_three`,
  `Papers.arxiv_2609_24082.exists_odd_primes_asymptotic_witness`.

## Source correspondence

`main.tex`:
- Section 1, Theorem 1.1 (`\label{thm:main thm q}`, lines 276–288) & Section 3.2 (lines 823–827):
  `sum_lehmerMixedAbsSum_pow_le`, `sum_lehmerMixedAbsSum_pow_le_coarse`,
  `norm_lehmerTupleCount_asymptotic`, `abs_lehmerTupleCount_asymptotic`,
  `generalisedLehmerTuple_asymptotic`.
- Section 1, Remark 1.1 (lines 289–292): `abs_lehmerTupleCount_asymptotic_modEq_one`.
- Section 1, Corollary 1.1 (`\label{cor:q=3}`, lines 294–319 & 828):
  `abs_lehmerTupleCount_three_modEq_one`, `abs_lehmerTupleCount_three_modEq_two`.

## Formalization Notes

None for the statements proved in this module. (The two minor proof/display discrepancies in
Sections 1.1 and 2 are documented in `CotangentBound.lean`, `CombinatorialSum.lean`, and
`README.md#formalization-notes`.)
-/

public section

namespace Papers.arxiv_2609_24082

open Finset

/-! ### Power-sum bounds for $A_{q,m}$ -/

/-- Upper bound $\sum_{m=1}^{q-1} A_{q,m}^q \le (q - 1) p^q (3 + \frac{2}{\pi} \log p)^q$ for
primes $p, q$ with $p$ odd, $1 \le h \le q - 1$, and $p \equiv h \pmod{q}$. -/
theorem sum_lehmerMixedAbsSum_pow_le {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    ∑ m ∈ Finset.Ico 1 q, lehmerMixedAbsSum p q m ^ q ≤
      ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ q * (3 + 2 / Real.pi * Real.log p) ^ q := by
  calc
    ∑ m ∈ Finset.Ico 1 q, lehmerMixedAbsSum p q m ^ q
        ≤ ∑ _m ∈ Finset.Ico 1 q, ((p : ℝ) * (3 + 2 / Real.pi * Real.log p)) ^ q := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hmq : m ≤ q - 1 := by omega
      exact pow_le_pow_left₀ (lehmerMixedAbsSum_nonneg p q m)
        (lehmerMixedAbsSum_le hp_odd hm.1 hmq hh1 hhq hph) q
    _ = ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ q * (3 + 2 / Real.pi * Real.log p) ^ q := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_pow, mul_assoc]

/-- Coarser bound $\sum_{m=1}^{q-1} A_{q,m}^q \le (q - 1) p^q (3 + \log p)^q$ for primes $p, q$
with $p$ odd, $1 \le h \le q - 1$, and $p \equiv h \pmod{q}$. -/
theorem sum_lehmerMixedAbsSum_pow_le_coarse {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    ∑ m ∈ Finset.Ico 1 q, lehmerMixedAbsSum p q m ^ q ≤
      ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ q * (3 + Real.log p) ^ q := by
  have hp : p.Prime := Fact.out
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have h2pi_le : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hbase_le : 3 + 2 / Real.pi * Real.log p ≤ 3 + Real.log p := by
    have hmul : 2 / Real.pi * Real.log p ≤ 1 * Real.log p :=
      mul_le_mul_of_nonneg_right h2pi_le hlog_nonneg
    linarith
  have hbase_nonneg : 0 ≤ 3 + 2 / Real.pi * Real.log (p : ℝ) := by
    have : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) (le_of_lt Real.pi_pos)
    nlinarith
  have hpow := pow_le_pow_left₀ hbase_nonneg hbase_le q
  exact (sum_lehmerMixedAbsSum_pow_le hp_odd hh1 hhq hph).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))

/-! ### Main asymptotic theorem for generalised Lehmer $q$-tuples -/

/-- Complex-norm asymptotic bound for $\mathcal{M}_{p,q}$: for primes $p, q$ with $p$ odd,
$1 \le h \le q - 1$, and $p \equiv h \pmod{q}$,
$$\left|\mathcal{M}_{p,q} - \frac{q - 1}{q}(p - 1)^{q - 1} +
\frac{1 + p + \cdots + p^{q - 1}}{q p^q} \mathcal{C}_q(h)\right|
\le (q - 1) p^{(q - 1)/2} \left(3 + \frac{2}{\pi} \log p\right)^q.$$ -/
theorem norm_lehmerTupleCount_asymptotic {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    ‖(lehmerTupleCount p q : ℂ) -
        ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) +
        ((∑ i ∈ Finset.range q, (p : ℂ) ^ i) / ((q : ℂ) * (p : ℂ) ^ q)) *
          lehmerRootPowerSum q h‖ ≤
      ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2) *
        (3 + 2 / Real.pi * Real.log p) ^ q := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpq_ne : (p : ℝ) ^ q ≠ 0 := pow_ne_zero q hp_pos.ne'
  have hcoeff_nonneg : 0 ≤ (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q := by positivity
  calc
    ‖(lehmerTupleCount p q : ℂ) -
        ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) +
        ((∑ i ∈ Finset.range q, (p : ℂ) ^ i) / ((q : ℂ) * (p : ℂ) ^ q)) *
          lehmerRootPowerSum q h‖
        ≤ (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q *
            ∑ m ∈ Finset.Ico 1 q, lehmerMixedAbsSum p q m ^ q :=
      norm_lehmerTupleCount_shifted_le_sum_absSum_pow hh1 hhq hph
    _ ≤ (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q *
          (((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ q * (3 + 2 / Real.pi * Real.log p) ^ q) :=
      mul_le_mul_of_nonneg_left (sum_lehmerMixedAbsSum_pow_le hp_odd hh1 hhq hph) hcoeff_nonneg
    _ = ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2) *
          (3 + 2 / Real.pi * Real.log p) ^ q := by
      field_simp [hpq_ne]

/-- Real-valued asymptotic bound for $\mathcal{M}_{p,q}$: for primes $p, q$ with $p$ odd,
$1 \le h \le q - 1$, and $p \equiv h \pmod{q}$,
$$\left|\mathcal{M}_{p,q} - \frac{q - 1}{q}(p - 1)^{q - 1} +
\frac{1 + p + \cdots + p^{q - 1}}{q p^q} \mathcal{C}_q(h)\right|
\le (q - 1) p^{(q - 1)/2} \left(3 + \frac{2}{\pi} \log p\right)^q,$$
where $\mathcal{C}_q(h) = \mathrm{lehmerRootPowerSumInt}(q, h) \in \mathbb{Z}$. -/
theorem abs_lehmerTupleCount_asymptotic {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    |(lehmerTupleCount p q : ℝ) -
        ((q - 1 : ℕ) : ℝ) / (q : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (q - 1) +
        ((∑ i ∈ Finset.range q, (p : ℝ) ^ i) / ((q : ℝ) * (p : ℝ) ^ q)) *
          (lehmerRootPowerSumInt q h : ℝ)| ≤
      ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2) *
        (3 + 2 / Real.pi * Real.log p) ^ q := by
  have hq : q.Prime := Fact.out
  have hmain := norm_lehmerTupleCount_asymptotic hp_odd hh1 hhq hph
  rw [lehmerRootPowerSum_eq_intCast hq.one_le hh1] at hmain
  have hcast :
      (((lehmerTupleCount p q : ℝ) -
          ((q - 1 : ℕ) : ℝ) / (q : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (q - 1) +
          ((∑ i ∈ Finset.range q, (p : ℝ) ^ i) / ((q : ℝ) * (p : ℝ) ^ q)) *
            (lehmerRootPowerSumInt q h : ℝ) : ℝ) : ℂ) =
        (lehmerTupleCount p q : ℂ) -
          ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) +
          ((∑ i ∈ Finset.range q, (p : ℂ) ^ i) / ((q : ℂ) * (p : ℂ) ^ q)) *
            (lehmerRootPowerSumInt q h : ℂ) := by
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  exact hmain

/-- Bundled asymptotic formula for $\mathcal{M}_{p,q}$ together with the explicit combinatorial
inclusion-exclusion evaluation of $\mathcal{C}_q(h)$ for primes $p, q$ with $p$ odd,
$1 \le h \le q - 1$, and $p \equiv h \pmod{q}$. -/
theorem generalisedLehmerTuple_asymptotic {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    |(lehmerTupleCount p q : ℝ) -
        ((q - 1 : ℕ) : ℝ) / (q : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (q - 1) +
        ((∑ i ∈ Finset.range q, (p : ℝ) ^ i) / ((q : ℝ) * (p : ℝ) ^ q)) *
          (lehmerRootPowerSumInt q h : ℝ)| ≤
      ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2) *
        (3 + 2 / Real.pi * Real.log p) ^ q ∧
    lehmerRootPowerSum q h =
      (q : ℂ) *
          (∑ t ∈ Finset.Ico 1 h,
            ∑ j ∈ Finset.Icc 0 (q * (t - 1) / (h - 1)),
              (-1 : ℂ) ^ j * (q.choose j : ℂ) *
                ((t * q - j * (h - 1) - 1).choose (q - 1) : ℂ)) -
        ((h - 1 : ℕ) : ℂ) ^ q :=
  ⟨abs_lehmerTupleCount_asymptotic hp_odd hh1 hhq hph,
    lehmerRootPowerSum_eq_formula (Fact.out : q.Prime).one_le hh1⟩

/-! ### Simplification when $p \equiv 1 \pmod{q}$ -/

/-- When $p \equiv 1 \pmod{q}$ ($h = 1$), the secondary main term involving $\mathcal{C}_q(1)$
vanishes and
$\left|\mathcal{M}_{p,q} - \frac{q - 1}{q}(p - 1)^{q - 1}\right| \le
(q - 1) p^{(q - 1)/2} (3 + \frac{2}{\pi}\log p)^q$. -/
theorem abs_lehmerTupleCount_asymptotic_modEq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : Odd p) (hp1 : p ≡ 1 [MOD q]) :
    |(lehmerTupleCount p q : ℝ) -
        ((q - 1 : ℕ) : ℝ) / (q : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (q - 1)| ≤
      ((q - 1 : ℕ) : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2) *
        (3 + 2 / Real.pi * Real.log p) ^ q := by
  have hq : q.Prime := Fact.out
  have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  have hmain := abs_lehmerTupleCount_asymptotic hp_odd le_rfl hq1 hp1
  have hC1 : lehmerRootPowerSumInt q 1 = 0 := by
    rw [lehmerRootPowerSumInt_def, lehmerInclusionExclusionCount_def]
    simp [zero_pow hq.ne_zero]
  rw [hC1, Int.cast_zero, mul_zero, add_zero] at hmain
  exact hmain

/-! ### Specialization to $q = 3$ -/

/-- There are $0$ generalised Lehmer $3$-tuples modulo $2$. -/
theorem lehmerTupleCount_two_three : lehmerTupleCount 2 3 = 0 := by
  classical
  rw [lehmerTupleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  rw [isGeneralisedLehmerTuple_def, lehmerTupleSum_def, not_not]
  have hu : ∀ u : (ZMod 2)ˣ, u = 1 := by
    intro u
    fin_cases u
    rfl
  have ha : ∀ i : Fin 2, a i = 1 := fun i ↦ hu (a i)
  simp only [ha, Units.val_one, Finset.prod_const_one, inv_one, ZMod.val_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  decide

private lemma odd_of_prime_modEq_one_mod_three {p : ℕ} [Fact p.Prime] (hp1 : p ≡ 1 [MOD 3]) :
    Odd p := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · exfalso
    norm_num [Nat.ModEq] at hp1
  · exact Nat.odd_iff.mpr hodd

private lemma sum_lehmerMixedAbsSum_three_pow_le {p h : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hph : p ≡ h [MOD 3]) :
    ∑ m ∈ Finset.Ico 1 3, lehmerMixedAbsSum p 3 m ^ 3 ≤
      2 * (p : ℝ) ^ 3 *
        (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3 := by
  calc
    ∑ m ∈ Finset.Ico 1 3, lehmerMixedAbsSum p 3 m ^ 3
        ≤ ∑ _m ∈ Finset.Ico 1 3,
            ((p : ℝ) * (Real.sqrt 3 / (2 * Real.pi) *
              ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2)) ^ 3 := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      exact pow_le_pow_left₀ (lehmerMixedAbsSum_nonneg p 3 m)
        (lehmerMixedAbsSum_three_le hp_odd hm.1 (by omega) hh1 hh2 hph) 3
    _ = 2 * (p : ℝ) ^ 3 *
          (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3 := by
      rw [Finset.sum_const, Nat.card_Ico]
      norm_num
      ring

/-- Sharpened asymptotic bound for generalised Lehmer $3$-tuples modulo primes
$p \equiv 1 \pmod{3}$:
$$\left|\mathcal{M}_{p,3} - \frac{2}{3}(p - 1)^2\right| \le
2 p \left(\frac{\sqrt{3}}{2\pi}\left(\frac{9}{2} + 2\log p\right) + \frac{1}{2}\right)^3.$$ -/
theorem abs_lehmerTupleCount_three_modEq_one {p : ℕ} [Fact p.Prime] (hp1 : p ≡ 1 [MOD 3]) :
    |(lehmerTupleCount p 3 : ℝ) - (2 : ℝ) / 3 * ((p : ℝ) - 1) ^ 2| ≤
      2 * (p : ℝ) *
        (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3 := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_odd : Odd p := odd_of_prime_modEq_one_mod_three hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp3_ne : (p : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hp_pos.ne'
  have hmaster := norm_lehmerTupleCount_shifted_le_sum_absSum_pow (p := p) (q := 3) (h := 1)
    le_rfl (by omega) hp1
  rw [lehmerRootPowerSum_one, mul_zero, add_zero] at hmaster
  have hcast :
      (((lehmerTupleCount p 3 : ℝ) - (2 : ℝ) / 3 * ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) =
        (lehmerTupleCount p 3 : ℂ) -
          ((3 - 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (3 - 1) := by
    rw [Nat.cast_sub hp.one_le]
    push_cast
    norm_num
  have hrpow : (p : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / 2) = (p : ℝ) := by
    norm_num
  rw [hrpow] at hmaster
  have hbound := sum_lehmerMixedAbsSum_three_pow_le hp_odd le_rfl (by omega) hp1
  have hcoeff_nonneg : 0 ≤ (p : ℝ) / (p : ℝ) ^ 3 := by positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  calc
    ‖(lehmerTupleCount p 3 : ℂ) -
        ((3 - 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (3 - 1)‖
        ≤ (p : ℝ) / (p : ℝ) ^ 3 * ∑ m ∈ Finset.Ico 1 3, lehmerMixedAbsSum p 3 m ^ 3 := hmaster
    _ ≤ (p : ℝ) / (p : ℝ) ^ 3 *
          (2 * (p : ℝ) ^ 3 *
            (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3) :=
      mul_le_mul_of_nonneg_left hbound hcoeff_nonneg
    _ = 2 * (p : ℝ) *
          (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3 := by
      field_simp [hp3_ne]

/-- Sharpened asymptotic bound for generalised Lehmer $3$-tuples modulo primes
$p \equiv 2 \pmod{3}$:
$$\left|\mathcal{M}_{p,3} - \frac{2}{3}(p - 1)^2 + \frac{2(1 + p + p^2)}{3 p^3}\right| \le
2 p \left(\frac{\sqrt{3}}{2\pi}\left(\frac{9}{2} + 2\log p\right) + \frac{1}{2}\right)^3.$$ -/
theorem abs_lehmerTupleCount_three_modEq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≡ 2 [MOD 3]) :
    |(lehmerTupleCount p 3 : ℝ) - (2 : ℝ) / 3 * ((p : ℝ) - 1) ^ 2 +
        2 * (1 + (p : ℝ) + (p : ℝ) ^ 2) / (3 * (p : ℝ) ^ 3)| ≤
      2 * (p : ℝ) *
        (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3 := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [lehmerTupleCount_two_three]
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hterm_nonneg :
        0 ≤ Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log (2 : ℝ)) := by
      have h1 : 0 ≤ Real.sqrt 3 / (2 * Real.pi) :=
        div_nonneg (Real.sqrt_nonneg 3) (by positivity)
      have h2 : 0 ≤ (9 : ℝ) / 2 + 2 * Real.log (2 : ℝ) := by linarith
      exact mul_nonneg h1 h2
    have hcube :
        ((1 : ℝ) / 2) ^ 3 ≤
          (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log (2 : ℝ)) + 1 / 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hlhs :
        |((0 : ℕ) : ℝ) - (2 : ℝ) / 3 * (((2 : ℕ) : ℝ) - 1) ^ 2 +
            2 * (1 + ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) ^ 2) / (3 * ((2 : ℕ) : ℝ) ^ 3)| =
          1 / 12 := by
      norm_num
    rw [hlhs]
    have hnum : (1 : ℝ) / 12 ≤ 2 * ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ 3 := by norm_num
    exact hnum.trans (mul_le_mul_of_nonneg_left hcube (by norm_num))
  · have hp_odd : Odd p := Nat.odd_iff.mpr hodd
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp3_ne : (p : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hp_pos.ne'
    have hmaster := norm_lehmerTupleCount_shifted_le_sum_absSum_pow (p := p) (q := 3) (h := 2)
      (by omega) (by omega) hp2
    rw [lehmerRootPowerSum_three_two] at hmaster
    have hsum3 : (∑ i ∈ Finset.range 3, (p : ℂ) ^ i) = 1 + (p : ℂ) + (p : ℂ) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hsum3] at hmaster
    have hcast :
        (((lehmerTupleCount p 3 : ℝ) - (2 : ℝ) / 3 * ((p : ℝ) - 1) ^ 2 +
            2 * (1 + (p : ℝ) + (p : ℝ) ^ 2) / (3 * (p : ℝ) ^ 3) : ℝ) : ℂ) =
          (lehmerTupleCount p 3 : ℂ) -
            ((3 - 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (3 - 1) +
            ((1 + (p : ℂ) + (p : ℂ) ^ 2) / (((3 : ℕ) : ℂ) * (p : ℂ) ^ 3)) * 2 := by
      rw [Nat.cast_sub hp.one_le]
      push_cast
      norm_num
      ring
    have hrpow : (p : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / 2) = (p : ℝ) := by
      norm_num
    rw [hrpow] at hmaster
    have hbound := sum_lehmerMixedAbsSum_three_pow_le hp_odd (by omega) le_rfl hp2
    have hcoeff_nonneg : 0 ≤ (p : ℝ) / (p : ℝ) ^ 3 := by positivity
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    calc
      ‖(lehmerTupleCount p 3 : ℂ) -
          ((3 - 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (3 - 1) +
          ((1 + (p : ℂ) + (p : ℂ) ^ 2) / (((3 : ℕ) : ℂ) * (p : ℂ) ^ 3)) * 2‖
          ≤ (p : ℝ) / (p : ℝ) ^ 3 * ∑ m ∈ Finset.Ico 1 3, lehmerMixedAbsSum p 3 m ^ 3 := hmaster
      _ ≤ (p : ℝ) / (p : ℝ) ^ 3 *
            (2 * (p : ℝ) ^ 3 *
              (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hbound hcoeff_nonneg
      _ = 2 * (p : ℝ) *
            (Real.sqrt 3 / (2 * Real.pi) * ((9 : ℝ) / 2 + 2 * Real.log p) + 1 / 2) ^ 3 := by
        field_simp [hp3_ne]

/-! ### Intended-domain joint non-vacuity check -/

/-- Joint non-vacuity witness on concrete odd primes $p = 5 > q = 3$ ($h = 2$,
$\mathcal{M}_{5,3} = 6$, $\mathcal{C}_3(2) = 2$) satisfying all hypotheses of the main asymptotic
theorems and $q = 3$ specializations. -/
theorem exists_odd_primes_asymptotic_witness :
    ∃ (p q h : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime),
      Odd p ∧ Odd q ∧ q < p ∧ 1 ≤ h ∧ h ≤ q - 1 ∧ p ≡ h [MOD q] ∧
        lehmerTupleCount p q = 6 ∧ lehmerRootPowerSumInt q h = 2 := by
  refine ⟨5, 3, 2, ⟨by decide⟩, ⟨Nat.prime_three⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, by omega, by omega,
    by omega, by decide, lehmerTupleCount_five_three, ?_⟩
  rw [lehmerRootPowerSumInt_def, lehmerInclusionExclusionCount_def]
  decide

end Papers.arxiv_2609_24082
