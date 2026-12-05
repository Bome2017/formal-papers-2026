module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "The equality cases
   $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures", arXiv:2608.24948,
   https://arxiv.org/abs/2608.24948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_24948.MeasuresAndTrees

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Sum-of-Digits Asymptotic Measures and Deconvolution Identities

This module formalizes the asymptotic sum-of-digits difference measures $\mu_t$ on $\mathbb{Z}$,
their unit-difference measure $\mu_1$, the convolution decomposition $\mu_t = \mu_1 * P_t$ for
$t \ge 1$, the recurrence relations for $\{\mu_t\}_{t \ge 0}$, integrability and the mean-zero
property of $\mu_1$, $P_t$, and $\mu_t$, the existence of the asymptotic natural densities of the
level sets $\{n \in \mathbb{N} : s(n + t) - s(n) = d\}$ and
$\{n \in \mathbb{N} : s(n) \le s(n + t)\}$, the upper support bound for $P_t$, and the first
equality of Tarłowski's reduction lemma expressing $\mu_{(1 u 1)_2}(\mathbb{N})$ as
$P_{(1 u 1 0^k 1)_2}(\mathbb{N})$ for $k \ge \ell_1(u) + 2$, under standard Lean axioms.

## Main declarations

- `binDigitSum_add_le`, `binDigitSum_succ_le`, `binDigitSum_succ_sub_eq_one_sub_iff`:
  subadditivity bounds for the binary sum of digits $s(n)$ and the exact level-set
  characterization of $s(n + 1) - s(n) = 1 - j$.
- `unitDiffMeasure`: the unit-difference probability measure
  $\mu_1 = \sum_{j=0}^\infty 2^{-(j+1)} \delta_{1-j}$ on $\mathbb{Z}$, with
  $\mu_1(\mathbb{N}) = \tfrac34$.
- `digitDiffMeasure`: the asymptotic sum-of-digits measure family $\{\mu_t\}_{t \ge 0}$,
  together with $\mu_t = \mu_1 * P_t$ ($t \ge 1$) and the recurrence relations
  $\mu_{2t} = \mu_t$ and $\mu_{2t+1} = \Phi(\mu_{t+1}, \mu_t)$.
- `integrable_coe_unitDiffMeasure`, `integral_coe_unitDiffMeasure`,
  `integrable_coe_deconvMeasure`, `integral_coe_deconvMeasure`,
  `integrable_coe_digitDiffMeasure`, `integral_coe_digitDiffMeasure`,
  `hasSum_coe_mul_digitDiffMeasure`: integrability and zero expectation of $\mu_1$, $P_t$, and
  $\mu_t$ on $\mathbb{Z}$.
- `hasAsymptoticDensity_binDigitSum_sub`, `hasAsymptoticDensity_binDigitSum_le`,
  `digitDiffMeasure_real_Ici_zero_eq_setAsymptoticDensity`: existence of asymptotic natural
  densities matching $\mu_t(\{d\})$ and $\mu_t(\mathbb{N})$.
- `deconvMeasure_Ici_binDigitSum`, `wordMeasure_append_one_append_replicate_zero`,
  `digitDiffMeasure_oddCode_Ici_zero_eq`, `digitDiffMeasure_oddCode_real_Ici_zero_eq`,
  `exists_odd_digitDiffMeasure_real_Ici_zero_eq`: support bound $P_t([s(t), \infty)) = 0$,
  the reduction $\mu_{(1 u 1)_2}(\mathbb{N}) = P_{(1 u 1 0^k 1)_2}(\mathbb{N})$ for
  $k \ge \ell_1(u) + 2$, and the value inclusion
  $\{\mu_t(\mathbb{N}) : t \in \mathbb{N}\} \subseteq \{P_r(\mathbb{N}) : r \in 2\mathbb{N} + 1\}$.

## Source correspondence

- `main2.tex`:
  - Section 1 (`\eqref{eq:mut}`, mean zero, `\eqref{eq:murec}`): `digitDiffMeasure`,
    `digitDiffMeasure_two_mul`, `digitDiffMeasure_two_mul_add_one`,
    `integrable_coe_unitDiffMeasure`, `integral_coe_unitDiffMeasure`,
    `integrable_coe_deconvMeasure`, `integral_coe_deconvMeasure`,
    `integrable_coe_digitDiffMeasure`, `integral_coe_digitDiffMeasure`,
    `hasSum_coe_mul_digitDiffMeasure`, `hasAsymptoticDensity_binDigitSum_sub`,
    `hasAsymptoticDensity_binDigitSum_le`.
  - Section 2.3 (`\eqref{eq:deconv}`): `unitDiffMeasure`, `digitDiffMeasure_eq_conv_deconvMeasure`.
  - Section 1 (`\eqref{ll}`, `\eqref{M1}`, `\eqref{M2}`):
    `deconvMeasure_singleton_eq_zero_of_le`, `deconvMeasure_Ici_binDigitSum`,
    `digitDiffMeasure_oddCode_real_Ici_zero_eq`, `digitDiffMeasure_zero_real_Ici_zero`,
    `digitDiffMeasure_one_real_Ici_zero`, `wordMeasure_zero_real_Ici_zero`,
    `exists_odd_digitDiffMeasure_real_Ici_zero_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2608_24948

/-! ### Binary sum-of-digits arithmetic bounds -/

/-- Subadditivity of the binary sum of digits: $s(a + b) \le s(a) + s(b)$. -/
lemma binDigitSum_add_le (a b : ℕ) : binDigitSum (a + b) ≤ binDigitSum a + binDigitSum b := by
  suffices h : ∀ n : ℕ, ∀ a b : ℕ, a + b = n →
      binDigitSum (a + b) ≤ binDigitSum a + binDigitSum b from h (a + b) a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab
    rcases eq_or_ne n 0 with rfl | hn
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      simp
    · rw [binDigitSum_eq_div_two_add_mod_two (a + b), binDigitSum_eq_div_two_add_mod_two a,
        binDigitSum_eq_div_two_add_mod_two b]
      have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have hb_eq : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hmod : (a + b) % 2 = 0 := by omega
        have hlt : a / 2 + b / 2 < n := by omega
        have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        rw [hdiv, hmod, ha0, hb0]
        omega
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hmod : (a + b) % 2 = 1 := by omega
        have hlt : a / 2 + b / 2 < n := by omega
        have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        rw [hdiv, hmod, ha0, hb1]
        omega
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hmod : (a + b) % 2 = 1 := by omega
        have hlt : a / 2 + b / 2 < n := by omega
        have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        rw [hdiv, hmod, ha1, hb0]
        omega
      · have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
        have hmod : (a + b) % 2 = 0 := by omega
        have hlt1 : (a / 2 + b / 2) + 1 < n := by omega
        have hlt2 : a / 2 + b / 2 < n := by omega
        have hih1 := ih ((a / 2 + b / 2) + 1) hlt1 (a / 2 + b / 2) 1 rfl
        have hih2 := ih (a / 2 + b / 2) hlt2 (a / 2) (b / 2) rfl
        rw [hdiv, hmod, ha1, hb1]
        simp only [binDigitSum_one] at hih1
        omega

/-- One-step bound for the binary sum of digits: $s(n + 1) \le s(n) + 1$. -/
lemma binDigitSum_succ_le (n : ℕ) : binDigitSum (n + 1) ≤ binDigitSum n + 1 :=
  (binDigitSum_add_le n 1).trans_eq (by simp)

/-- Signed one-step upper bound: $s(n + 1) - s(n) \le 1$ in $\mathbb{Z}$. -/
lemma binDigitSum_succ_sub_le_one (n : ℕ) : (binDigitSum (n + 1) : ℤ) - binDigitSum n ≤ 1 := by
  have h := binDigitSum_succ_le n
  omega

/-- Binary sum of digits of $2^j - 1$ equals $j$. -/
lemma binDigitSum_two_pow_sub_one (j : ℕ) : binDigitSum (2 ^ j - 1) = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hEq : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [hEq, binDigitSum_two_mul_add_one, ih]

/-- Multiplication by a power of two preserves the binary sum of digits:
$s(2^k m) = s(m)$. -/
lemma binDigitSum_two_pow_mul (k m : ℕ) : binDigitSum (2 ^ k * m) = binDigitSum m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, binDigitSum_two_mul, ih]

private lemma exists_mod_two_pow_eq (n : ℕ) : ∃ k : ℕ, n % 2 ^ (k + 1) = 2 ^ k - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact ⟨0, by simpa using h0⟩
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨k, hk⟩ := ih (n / 2) hlt
      refine ⟨k + 1, ?_⟩
      have hn : n = 2 * (n / 2) + 1 := by omega
      have hdm : n / 2 = (n / 2) % 2 ^ (k + 1) + 2 ^ (k + 1) * ((n / 2) / 2 ^ (k + 1)) :=
        (Nat.mod_add_div (n / 2) (2 ^ (k + 1))).symm
      have h1le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      set q := (n / 2) / 2 ^ (k + 1)
      have hsplit : n = (2 ^ (k + 1) - 1) + 2 ^ (k + 2) * q := by
        calc n = 2 * (n / 2) + 1 := hn
          _ = 2 * ((2 ^ k - 1) + 2 ^ (k + 1) * q) + 1 := by rw [hdm, hk]
          _ = (2 * 2 ^ k - 1) + 2 * (2 ^ (k + 1) * q) := by omega
          _ = (2 ^ (k + 1) - 1) + 2 ^ (k + 2) * q := by rw [← hpow1, ← mul_assoc, ← hpow2]
      have hlt_pow : 2 ^ (k + 1) - 1 < 2 ^ (k + 2) := by
        have h1le' : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pow]

/-- Exact congruence characterization of unit differences:
$s(n + 1) - s(n) = 1 - j$ if and only if $n \bmod 2^{j+1} = 2^j - 1$. -/
lemma binDigitSum_succ_sub_eq_one_sub_iff (n j : ℕ) :
    (binDigitSum (n + 1) : ℤ) - binDigitSum n = 1 - (j : ℤ) ↔
      n % 2 ^ (j + 1) = 2 ^ j - 1 := by
  have forward : ∀ k : ℕ, n % 2 ^ (k + 1) = 2 ^ k - 1 →
      (binDigitSum (n + 1) : ℤ) - binDigitSum n = 1 - (k : ℤ) := by
    intro k hk
    set m := n / 2 ^ (k + 1)
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hn : n = (2 ^ k - 1) + 2 ^ (k + 1) * m := by
      have hdm := (Nat.mod_add_div n (2 ^ (k + 1))).symm
      rw [hk] at hdm
      exact hdm
    have hn_lt : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
    have hs_n : binDigitSum n = k + binDigitSum m := by
      conv_lhs => rw [hn]
      rw [binDigitSum_add_two_pow_mul hn_lt, binDigitSum_two_pow_sub_one]
    have hsucc : n + 1 = 2 ^ k * (2 * m + 1) := by
      calc n + 1 = (2 ^ k - 1) + 2 ^ (k + 1) * m + 1 := by rw [hn]
        _ = 2 ^ k + (2 * 2 ^ k) * m := by rw [hpow2]; omega
        _ = 2 ^ k * (2 * m + 1) := by ring
    have hs_succ : binDigitSum (n + 1) = binDigitSum m + 1 := by
      rw [hsucc, binDigitSum_two_pow_mul, binDigitSum_two_mul_add_one]
    rw [hs_succ, hs_n]
    omega
  refine ⟨fun h ↦ ?_, forward j⟩
  obtain ⟨k, hk⟩ := exists_mod_two_pow_eq n
  have hk_eq := forward k hk
  have hjk : j = k := by omega
  rwa [hjk]

/-! ### The unit-difference measure $\mu_1$ -/

/-- Unit-difference probability measure $\mu_1 = \sum_{j=0}^\infty 2^{-(j+1)} \delta_{1-j}$
on $\mathbb{Z}$. -/
noncomputable def unitDiffMeasure : Measure ℤ :=
  Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (1 - (j : ℤ))

/-- Unfolding formula for `unitDiffMeasure`. -/
lemma unitDiffMeasure_def :
    unitDiffMeasure =
      Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (1 - (j : ℤ)) :=
  rfl

private lemma tsum_half_pow_add_one_ennreal :
    ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ (j + 1) = 1 := by
  have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (j + 1)) =
      fun j : ℕ ↦ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ j := by
    ext j
    rw [pow_succ']
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by simp)]
  rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_div, hsub,
    ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- The unit-difference measure `unitDiffMeasure` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasure_unitDiffMeasure : IsProbabilityMeasure unitDiffMeasure := by
  refine ⟨?_⟩
  rw [unitDiffMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsum_half_pow_add_one_ennreal

lemma isProbabilityMeasure_unitDiffMeasure : IsProbabilityMeasure unitDiffMeasure :=
  inferInstance

/-- Singleton mass $\mu_1(\{1 - j\}) = 2^{-(j+1)}$ for $j \in \mathbb{N}$. -/
@[simp, grind =]
lemma unitDiffMeasure_singleton_one_sub (j : ℕ) :
    unitDiffMeasure {1 - (j : ℤ)} = (1 / 2 : ℝ≥0∞) ^ (j + 1) := by
  rw [unitDiffMeasure_def, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [hk]

/-- Vanishing of $\mu_1(\{d\})$ for $d > 1$. -/
lemma unitDiffMeasure_singleton_eq_zero_of_one_lt {d : ℤ} (hd : 1 < d) :
    unitDiffMeasure {d} = 0 := by
  rw [unitDiffMeasure_def, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_zero_iff]
  intro j
  have hne : d ≠ 1 - (j : ℤ) := by omega
  simp [hne]

/-- Real singleton mass $\mu_1(\{1 - j\}) = 2^{-(j+1)}$ for $j \in \mathbb{N}$. -/
@[simp, grind =]
lemma unitDiffMeasure_real_singleton_one_sub (j : ℕ) :
    unitDiffMeasure.real {1 - (j : ℤ)} = (1 / 2 : ℝ) ^ (j + 1) := by
  rw [Measure.real, unitDiffMeasure_singleton_one_sub, ENNReal.toReal_pow, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Vanishing of the real singleton mass $\mu_1(\{d\})$ for $d > 1$. -/
lemma unitDiffMeasure_real_singleton_eq_zero_of_one_lt {d : ℤ} (hd : 1 < d) :
    unitDiffMeasure.real {d} = 0 := by
  rw [Measure.real, unitDiffMeasure_singleton_eq_zero_of_one_lt hd, ENNReal.toReal_zero]

/-- Exact nonnegative mass $\mu_1(\mathbb{N}) = \tfrac34$ in $\mathbb{R}_{\ge 0}^\infty$. -/
lemma unitDiffMeasure_Ici_zero : unitDiffMeasure (Set.Ici 0) = 3 / 4 := by
  rw [unitDiffMeasure_def, Measure.sum_apply _ measurableSet_Ici]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici,
    Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
  have hsum : (∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ (j + 1) * if 0 ≤ 1 - (j : ℤ) then 1 else 0) =
      ∑ j ∈ ({0, 1} : Finset ℕ),
        (1 / 2 : ℝ≥0∞) ^ (j + 1) * if 0 ≤ 1 - (j : ℤ) then 1 else 0 := by
    refine tsum_eq_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      omega
    have hnot : ¬ (0 ≤ 1 - (j : ℤ)) := by omega
    split_ifs
    simp
  rw [hsum, Finset.sum_pair (by decide)]
  simp only [Nat.cast_zero, sub_zero, zero_le_one, ↓reduceIte, mul_one, zero_add, Nat.cast_one,
    sub_self, le_refl, one_add_one_eq_two, pow_one, one_div]
  calc (2⁻¹ : ℝ≥0∞) + 2⁻¹ ^ 2
      = 2 * 2⁻¹ ^ 2 + 1 * 2⁻¹ ^ 2 := by
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_mul]
    _ = 3 * 2⁻¹ ^ 2 := by rw [← add_mul]; norm_num
    _ = 3 / 4 := by rw [div_eq_mul_inv, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ENNReal.inv_pow]

/-- Exact nonnegative mass $\mu_1(\mathbb{N}) = \tfrac34$ in $\mathbb{R}$. -/
lemma unitDiffMeasure_real_Ici_zero : unitDiffMeasure.real (Set.Ici 0) = 3 / 4 := by
  rw [Measure.real, unitDiffMeasure_Ici_zero]
  norm_num

/-! ### Asymptotic sum-of-digits measures $\mu_t$ and recurrences -/

/-- Asymptotic sum-of-digits measure $\mu_t$ on $\mathbb{Z}$ for $t \in \mathbb{N}$:
$\mu_0 = \delta_0$ and $\mu_t = \mu_1 * P_t$ for $t \ge 1$. -/
noncomputable def digitDiffMeasure : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | t + 1 => unitDiffMeasure ∗ deconvMeasure (t + 1)

@[simp]
lemma digitDiffMeasure_zero : digitDiffMeasure 0 = Measure.dirac 0 := rfl

lemma digitDiffMeasure_succ (t : ℕ) :
    digitDiffMeasure (t + 1) = unitDiffMeasure ∗ deconvMeasure (t + 1) :=
  rfl

/-- Unfolding formula for `digitDiffMeasure`. -/
lemma digitDiffMeasure_def (t : ℕ) :
    digitDiffMeasure t =
      match t with
      | 0 => Measure.dirac 0
      | k + 1 => unitDiffMeasure ∗ deconvMeasure (k + 1) := by
  cases t <;> rfl

/-- Deconvolution representation $\mu_t = \mu_1 * P_t$ for all $t \ge 1$. -/
lemma digitDiffMeasure_eq_conv_deconvMeasure {t : ℕ} (ht : 1 ≤ t) :
    digitDiffMeasure t = unitDiffMeasure ∗ deconvMeasure t := by
  rcases t with _ | t
  · omega
  · exact digitDiffMeasure_succ t

@[simp]
lemma digitDiffMeasure_one : digitDiffMeasure 1 = unitDiffMeasure := by
  rw [digitDiffMeasure_eq_conv_deconvMeasure le_rfl, deconvMeasure_one, Measure.conv_dirac_zero]

/-- Each asymptotic sum-of-digits measure `digitDiffMeasure t` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasure_digitDiffMeasure (t : ℕ) :
    IsProbabilityMeasure (digitDiffMeasure t) := by
  rcases t with _ | t
  · rw [digitDiffMeasure_zero]; infer_instance
  · rw [digitDiffMeasure_succ]; infer_instance

lemma isProbabilityMeasure_digitDiffMeasure (t : ℕ) :
    IsProbabilityMeasure (digitDiffMeasure t) :=
  inferInstance

private lemma phiMeasure_unitDiffMeasure_dirac_zero :
    phiMeasure unitDiffMeasure (Measure.dirac 0) = unitDiffMeasure := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [phiMeasure_apply_singleton]
  rcases lt_trichotomy k 1 with hk | rfl | hk
  · have hkj : ∃ j : ℕ, k = 1 - ((j + 1 : ℕ) : ℤ) :=
      ⟨(-k).toNat, by omega⟩
    rcases hkj with ⟨j, rfl⟩
    have hkne : (1 - ((j + 1 : ℕ) : ℤ)) - 1 ≠ (0 : ℤ) := by omega
    have hplus : 1 - ((j + 1 : ℕ) : ℤ) + 1 = 1 - (j : ℤ) := by omega
    rw [hplus, unitDiffMeasure_singleton_one_sub, unitDiffMeasure_singleton_one_sub,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, one_div]
    split_ifs with h
    · exact (hkne h.symm).elim
    · rw [mul_zero, add_zero, ← pow_succ']
  · have h2 : unitDiffMeasure {(1 : ℤ) + 1} = 0 :=
      unitDiffMeasure_singleton_eq_zero_of_one_lt (by omega)
    have h1 : (1 : ℤ) = 1 - ((0 : ℕ) : ℤ) := by simp
    rw [h2, mul_zero, zero_add, h1, unitDiffMeasure_singleton_one_sub]
    simp
  · have h1 : unitDiffMeasure {k + 1} = 0 :=
      unitDiffMeasure_singleton_eq_zero_of_one_lt (by omega)
    have h2 : unitDiffMeasure {k} = 0 :=
      unitDiffMeasure_singleton_eq_zero_of_one_lt hk
    have hne : k - 1 ≠ (0 : ℤ) := by omega
    rw [h1, h2, mul_zero, zero_add, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hne]

/-- Even recurrence $\mu_{2t} = \mu_t$ for all $t \in \mathbb{N}$. -/
lemma digitDiffMeasure_two_mul (t : ℕ) : digitDiffMeasure (2 * t) = digitDiffMeasure t := by
  rcases t with _ | t
  · simp
  · have ht : 1 ≤ t + 1 := by omega
    rw [digitDiffMeasure_eq_conv_deconvMeasure (by omega), deconvMeasure_two_mul ht,
      digitDiffMeasure_eq_conv_deconvMeasure ht]

/-- Odd recurrence $\mu_{2t+1} = \Phi(\mu_{t+1}, \mu_t)$ for all $t \in \mathbb{N}$. -/
lemma digitDiffMeasure_two_mul_add_one (t : ℕ) :
    digitDiffMeasure (2 * t + 1) = phiMeasure (digitDiffMeasure (t + 1)) (digitDiffMeasure t) := by
  rcases t with _ | t
  · simp [phiMeasure_unitDiffMeasure_dirac_zero]
  · have ht : 1 ≤ t + 1 := by omega
    rw [digitDiffMeasure_eq_conv_deconvMeasure (by omega), deconvMeasure_two_mul_add_one ht,
      Measure.conv_comm, phiMeasure_conv_left,
      Measure.conv_comm (deconvMeasure (t + 1 + 1)) unitDiffMeasure,
      Measure.conv_comm (deconvMeasure (t + 1)) unitDiffMeasure,
      ← digitDiffMeasure_eq_conv_deconvMeasure (by omega),
      ← digitDiffMeasure_eq_conv_deconvMeasure ht]

private lemma phiMeasure_real_singleton (μ ν : Measure ℤ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (d : ℤ) :
    (phiMeasure μ ν).real {d} =
      (1 / 2 : ℝ) * μ.real {d + 1} + (1 / 2 : ℝ) * ν.real {d - 1} := by
  have h1 : (1 / 2 : ℝ≥0∞) * μ {d + 1} ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)
  have h2 : (1 / 2 : ℝ≥0∞) * ν {d - 1} ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top ν _)
  rw [Measure.real, phiMeasure_apply_singleton, ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp [Measure.real]

/-! ### Asymptotic natural densities of level sets -/

private lemma natInitialCount_image_two_mul (B : Set ℕ) (n : ℕ) :
    natInitialCount {2 * m | m ∈ B} n = natInitialCount B ((n + 1) / 2) := by
  classical
  rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter]
  refine (Finset.card_bij (fun m _ ↦ 2 * m) ?_ (fun _ _ _ _ h ↦ by omega) ?_).symm
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
    exact ⟨by omega, m, hm.2, rfl⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨m, hmB, rfl⟩ := hk.2
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmB⟩, rfl⟩

private lemma natInitialCount_image_two_mul_add_one (B : Set ℕ) (n : ℕ) :
    natInitialCount {2 * m + 1 | m ∈ B} n = natInitialCount B (n / 2) := by
  classical
  rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter]
  refine (Finset.card_bij (fun m _ ↦ 2 * m + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_).symm
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
    exact ⟨by omega, m, hm.2, rfl⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨m, hmB, rfl⟩ := hk.2
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmB⟩, rfl⟩

private lemma tendsto_add_one_div_two_atTop :
    Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨2 * b, fun n hn ↦ by omega⟩

private lemma tendsto_div_two_atTop :
    Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨2 * b, fun n hn ↦ by omega⟩

private lemma tendsto_add_one_div_two_ratio :
    Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hhi : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn0]
    have hle : n ≤ 2 * ((n + 1) / 2) := by omega
    have hcast : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn0]
    have hle : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    have hcast : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle
    have hmul : ((1 / 2 : ℝ) + (1 / 2 : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 2 + 1 / 2 := by
      field_simp
    linarith

private lemma tendsto_div_two_ratio :
    Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn0]
    have hle : n ≤ 2 * (n / 2) + 1 := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hle
    have hmul : ((1 / 2 : ℝ) - (1 / 2 : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 2 - 1 / 2 := by
      field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn0]
    have hle : 2 * (n / 2) ≤ n := by omega
    have hcast : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

private lemma hasAsymptoticDensity_image_two_mul {B : Set ℕ} {p : ℝ}
    (hB : HasAsymptoticDensity B p) :
    HasAsymptoticDensity {2 * m | m ∈ B} (p / 2) := by
  rw [hasAsymptoticDensity_iff] at hB ⊢
  have hprod : Tendsto (fun n : ℕ ↦
      ((((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) * natInitialDensity B ((n + 1) / 2))
      atTop (𝓝 ((1 / 2 : ℝ) * p)) :=
    tendsto_add_one_div_two_ratio.mul (hB.comp tendsto_add_one_div_two_atTop)
  rw [show (1 / 2 : ℝ) * p = p / 2 by ring] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq : (n + 1) / 2 ≠ 0 := by omega
  have hqr : (((n + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [natInitialDensity_def, natInitialDensity_def, natInitialCount_image_two_mul, mul_comm,
    div_mul_div_cancel₀ hqr]

private lemma hasAsymptoticDensity_image_two_mul_add_one {B : Set ℕ} {p : ℝ}
    (hB : HasAsymptoticDensity B p) :
    HasAsymptoticDensity {2 * m + 1 | m ∈ B} (p / 2) := by
  rw [hasAsymptoticDensity_iff] at hB ⊢
  have hprod : Tendsto (fun n : ℕ ↦
      (((n / 2 : ℕ) : ℝ) / (n : ℝ)) * natInitialDensity B (n / 2))
      atTop (𝓝 ((1 / 2 : ℝ) * p)) :=
    tendsto_div_two_ratio.mul (hB.comp tendsto_div_two_atTop)
  rw [show (1 / 2 : ℝ) * p = p / 2 by ring] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hq : n / 2 ≠ 0 := by omega
  have hqr : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [natInitialDensity_def, natInitialDensity_def, natInitialCount_image_two_mul_add_one,
    mul_comm, div_mul_div_cancel₀ hqr]

private lemma hasAsymptoticDensity_preimage_div_two {B : Set ℕ} {p : ℝ}
    (hB : HasAsymptoticDensity B p) :
    HasAsymptoticDensity {n : ℕ | n / 2 ∈ B} p := by
  have hunion : {n : ℕ | n / 2 ∈ B} = {2 * m | m ∈ B} ∪ {2 * m + 1 | m ∈ B} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hn
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left; exact ⟨m, by simpa using hn, rfl⟩
      · right; exact ⟨m, by simpa [show (2 * m + 1) / 2 = m by omega] using hn, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · simpa using hm
      · simpa [show (2 * m + 1) / 2 = m by omega] using hm
  have hdisj : Disjoint {2 * m | m ∈ B} {2 * m + 1 | m ∈ B} := by
    rw [Set.disjoint_left]
    rintro n ⟨m₁, _, rfl⟩ ⟨m₂, _, h⟩
    omega
  rw [hunion, show p = p / 2 + p / 2 by ring]
  exact (hasAsymptoticDensity_image_two_mul hB).union_disjoint hdisj
    (hasAsymptoticDensity_image_two_mul_add_one hB)

/-- Existence and formula for the asymptotic natural density of the sum-of-digits level set
$\{n \in \mathbb{N} : s(n + t) - s(n) = d\} = \mu_t(\{d\})$. -/
lemma hasAsymptoticDensity_binDigitSum_sub (t : ℕ) (d : ℤ) :
    HasAsymptoticDensity {n : ℕ | (binDigitSum (n + t) : ℤ) - binDigitSum n = d}
      ((digitDiffMeasure t).real {d}) := by
  induction t using Nat.strong_induction_on generalizing d with
  | ind t ih =>
    rcases t with _ | _ | t
    · simp only [Nat.add_zero, sub_self, digitDiffMeasure_zero]
      rcases eq_or_ne d 0 with rfl | hd
      · have hset : {n : ℕ | (0 : ℤ) = 0} = Set.univ := by ext; simp
        rw [hset, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte,
          ENNReal.toReal_one]
        exact hasAsymptoticDensity_univ
      · have hset : {n : ℕ | (0 : ℤ) = d} = ∅ := by ext; simp [hd.symm]
        rw [hset, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
        split_ifs with h
        · exact (hd h.symm).elim
        · rw [ENNReal.toReal_zero]
          exact hasAsymptoticDensity_empty
    · rw [digitDiffMeasure_one]
      rcases lt_or_ge 1 d with hd | hd
      · have hset : {n : ℕ | (binDigitSum (n + 1) : ℤ) - binDigitSum n = d} = ∅ := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have hle := binDigitSum_succ_sub_le_one n
          omega
        rw [hset, unitDiffMeasure_real_singleton_eq_zero_of_one_lt hd]
        exact hasAsymptoticDensity_empty
      · set j : ℕ := (1 - d).toNat
        have hj : d = 1 - (j : ℤ) := by omega
        rw [hj, unitDiffMeasure_real_singleton_one_sub]
        have hlt_pow : 2 ^ j - 1 < 2 ^ (j + 1) := by
          have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
          omega
        have hset : {n : ℕ | (binDigitSum (n + 1) : ℤ) - binDigitSum n = 1 - (j : ℤ)} =
            {n : ℕ | n % 2 ^ (j + 1) = (2 ^ j - 1) % 2 ^ (j + 1)} := by
          ext n
          simp only [Set.mem_ofPred_eq]
          rw [binDigitSum_succ_sub_eq_one_sub_iff, Nat.mod_eq_of_lt hlt_pow]
        have hval : (1 / 2 : ℝ) ^ (j + 1) = 1 / ((2 ^ (j + 1) : ℕ) : ℝ) := by
          push_cast
          rw [one_div, inv_pow, one_div]
        rw [hset, hval]
        exact hasAsymptoticDensity_mod (pow_ne_zero (j + 1) (by decide)) (2 ^ j - 1)
    · rcases Nat.even_or_odd' (t + 2) with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        have hklt : k < t + 2 := by omega
        have hset : {n : ℕ | (binDigitSum (n + (t + 2)) : ℤ) - binDigitSum n = d} =
            {n : ℕ | n / 2 ∈ {m : ℕ | (binDigitSum (m + k) : ℤ) - binDigitSum m = d}} := by
          ext n
          simp only [Set.mem_ofPred_eq]
          rw [hk, binDigitSum_eq_div_two_add_mod_two (n + 2 * k),
            binDigitSum_eq_div_two_add_mod_two n]
          have hdiv : (n + 2 * k) / 2 = n / 2 + k := by omega
          have hmod : (n + 2 * k) % 2 = n % 2 := by omega
          rw [hdiv, hmod]
          omega
        rw [hset, hk, digitDiffMeasure_two_mul k]
        exact hasAsymptoticDensity_preimage_div_two (ih k hklt d)
      · have hk1 : 1 ≤ k := by omega
        have hklt : k < t + 2 := by omega
        have hk1lt : k + 1 < t + 2 := by omega
        let Beven : Set ℕ := {m : ℕ | (binDigitSum (m + k) : ℤ) - binDigitSum m = d - 1}
        let Bodd : Set ℕ := {m : ℕ | (binDigitSum (m + (k + 1)) : ℤ) - binDigitSum m = d + 1}
        have hunion : {n : ℕ | (binDigitSum (n + (t + 2)) : ℤ) - binDigitSum n = d} =
            {2 * m | m ∈ Beven} ∪ {2 * m + 1 | m ∈ Bodd} := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_union, Beven, Bodd]
          rw [hk]
          constructor
          · intro hn
            rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
            · left
              refine ⟨m, ?_, rfl⟩
              rw [show 2 * m + (2 * k + 1) = 2 * (m + k) + 1 by omega,
                binDigitSum_two_mul_add_one, binDigitSum_two_mul] at hn
              omega
            · right
              refine ⟨m, ?_, rfl⟩
              rw [show (2 * m + 1) + (2 * k + 1) = 2 * (m + (k + 1)) by omega,
                binDigitSum_two_mul, binDigitSum_two_mul_add_one] at hn
              omega
          · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
            · rw [show 2 * m + (2 * k + 1) = 2 * (m + k) + 1 by omega,
                binDigitSum_two_mul_add_one, binDigitSum_two_mul]
              omega
            · rw [show (2 * m + 1) + (2 * k + 1) = 2 * (m + (k + 1)) by omega,
                binDigitSum_two_mul, binDigitSum_two_mul_add_one]
              omega
        have hdisj : Disjoint {2 * m | m ∈ Beven} {2 * m + 1 | m ∈ Bodd} := by
          rw [Set.disjoint_left]
          rintro n ⟨m₁, _, rfl⟩ ⟨m₂, _, h⟩
          omega
        have hdens : (digitDiffMeasure (2 * k + 1)).real {d} =
            (digitDiffMeasure k).real {d - 1} / 2 +
              (digitDiffMeasure (k + 1)).real {d + 1} / 2 := by
          rw [digitDiffMeasure_two_mul_add_one k, phiMeasure_real_singleton]
          ring
        rw [hunion, hk, hdens]
        exact (hasAsymptoticDensity_image_two_mul (ih k hklt (d - 1))).union_disjoint hdisj
          (hasAsymptoticDensity_image_two_mul_add_one (ih (k + 1) hk1lt (d + 1)))

/-- Vanishing of $\mu_t(\{d\})$ whenever $d > s(t)$. -/
lemma digitDiffMeasure_singleton_eq_zero_of_lt {t : ℕ} {d : ℤ} (hd : (binDigitSum t : ℤ) < d) :
    digitDiffMeasure t {d} = 0 := by
  have hset : {n : ℕ | (binDigitSum (n + t) : ℤ) - binDigitSum n = d} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle := binDigitSum_add_le n t
    omega
  have hdens := hasAsymptoticDensity_binDigitSum_sub t d
  rw [hset] at hdens
  have hreal : (digitDiffMeasure t).real {d} = 0 :=
    hdens.unique hasAsymptoticDensity_empty
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right (measure_ne_top _ _)

/-- Vanishing of $\mu_t([s(t) + 1, \infty))$. -/
lemma digitDiffMeasure_Ici_succ_binDigitSum (t : ℕ) :
    digitDiffMeasure t (Set.Ici ((binDigitSum t : ℤ) + 1)) = 0 := by
  have hcov : Set.Ici ((binDigitSum t : ℤ) + 1) =
      ⋃ d : {d : ℤ // (binDigitSum t : ℤ) < d}, {d.1} := by
    ext d
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun hd ↦ ⟨d, by omega, rfl⟩, fun ⟨d', hd', hdd⟩ ↦ by subst hdd; omega⟩
  rw [hcov]
  exact measure_iUnion_null fun d ↦ digitDiffMeasure_singleton_eq_zero_of_lt d.2

/-- Existence and formula for the asymptotic natural density of
$\{n \in \mathbb{N} : s(n) \le s(n + t)\}$, matching $\mu_t(\mathbb{N})$. -/
lemma hasAsymptoticDensity_binDigitSum_le (t : ℕ) :
    HasAsymptoticDensity {n : ℕ | binDigitSum n ≤ binDigitSum (n + t)}
      ((digitDiffMeasure t).real (Set.Ici 0)) := by
  let s : Finset ℤ := Finset.Icc 0 (binDigitSum t : ℤ)
  have hunion : {n : ℕ | binDigitSum n ≤ binDigitSum (n + t)} =
      ⋃ d ∈ s, {n : ℕ | (binDigitSum (n + t) : ℤ) - binDigitSum n = d} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop, s]
    constructor
    · intro hle
      have hup := binDigitSum_add_le n t
      exact ⟨(binDigitSum (n + t) : ℤ) - binDigitSum n, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨d, ⟨hd0, _⟩, hd⟩
      omega
  have hdisj : (s : Set ℤ).PairwiseDisjoint
      (fun d ↦ {n : ℕ | (binDigitSum (n + t) : ℤ) - binDigitSum n = d}) := by
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro n hn₁ hn₂
    rw [Set.mem_ofPred_eq] at hn₁ hn₂
    exact hne (hn₁.symm.trans hn₂)
  have hsum : ∑ d ∈ s, (digitDiffMeasure t).real {d} = (digitDiffMeasure t).real (Set.Ici 0) := by
    have hdecomp : Set.Ici (0 : ℤ) = (⋃ d ∈ s, ({d} : Set ℤ)) ∪
        Set.Ici ((binDigitSum t : ℤ) + 1) := by
      ext d
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc,
        Set.mem_singleton_iff, exists_prop, s]
      constructor
      · intro hd
        by_cases hle : d ≤ (binDigitSum t : ℤ)
        · left; exact ⟨d, ⟨hd, hle⟩, rfl⟩
        · right; omega
      · rintro (⟨d', ⟨hd'0, _⟩, rfl⟩ | hd) <;> omega
    have hdisj_sets : Disjoint (⋃ d ∈ s, ({d} : Set ℤ)) (Set.Ici ((binDigitSum t : ℤ) + 1)) := by
      rw [Set.disjoint_left]
      intro d hd₁ hd₂
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff,
        exists_prop, Set.mem_Ici, s] at hd₁ hd₂
      rcases hd₁ with ⟨d', ⟨_, hd'⟩, rfl⟩
      omega
    have hdisj_sing : (s : Set ℤ).PairwiseDisjoint (fun d ↦ ({d} : Set ℤ)) := by
      intro d₁ _ d₂ _ hne
      exact Set.disjoint_singleton.mpr hne
    have htail : (digitDiffMeasure t).real (Set.Ici ((binDigitSum t : ℤ) + 1)) = 0 := by
      rw [Measure.real, digitDiffMeasure_Ici_succ_binDigitSum, ENNReal.toReal_zero]
    rw [hdecomp, measureReal_union hdisj_sets MeasurableSet.of_discrete (measure_ne_top _ _)
      (measure_ne_top _ _), htail, add_zero]
    exact (measureReal_biUnion_finset hdisj_sing (fun _ _ ↦ measurableSet_singleton _)).symm
  rw [hunion, ← hsum]
  exact hasAsymptoticDensity_biUnion_disjoint s hdisj
    fun d _ ↦ hasAsymptoticDensity_binDigitSum_sub t d

/-- Identification of $\mu_t(\mathbb{N})$ with the totalized asymptotic density
$\delta(\{n \in \mathbb{N} : s(n) \le s(n + t)\})$. -/
lemma digitDiffMeasure_real_Ici_zero_eq_setAsymptoticDensity (t : ℕ) :
    (digitDiffMeasure t).real (Set.Ici 0) =
      setAsymptoticDensity {n : ℕ | binDigitSum n ≤ binDigitSum (n + t)} :=
  (hasAsymptoticDensity_binDigitSum_le t).setAsymptoticDensity_eq.symm

/-! ### Support bound for $P_t$ and Tarłowski's reduction lemma -/

/-- Vanishing of $P_t(\{x\})$ for $t \ge 1$ and $x \ge s(t)$. -/
lemma deconvMeasure_singleton_eq_zero_of_le {t : ℕ} (ht : 1 ≤ t) {x : ℤ}
    (hx : (binDigitSum t : ℤ) ≤ x) : deconvMeasure t {x} = 0 := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    rcases t with _ | _ | t
    · omega
    · rw [deconvMeasure_one, Measure.dirac_apply' _ (measurableSet_singleton _)]
      have h1 : binDigitSum (0 + 1) = 1 := binDigitSum_one
      have hne : x ≠ 0 := by omega
      simp [hne.symm]
    · rcases Nat.even_or_odd' (t + 2) with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        have hklt : k < t + 2 := by omega
        rw [hk, deconvMeasure_two_mul hk1]
        rw [hk, binDigitSum_two_mul] at hx
        exact ih k hklt hk1 hx
      · have hk1 : 1 ≤ k := by omega
        have hklt : k < t + 2 := by omega
        have hk1lt : k + 1 < t + 2 := by omega
        rw [hk, deconvMeasure_two_mul_add_one hk1, phiMeasure_apply_singleton]
        rw [hk, binDigitSum_two_mul_add_one] at hx
        have hx_sub : (binDigitSum k : ℤ) ≤ x - 1 := by omega
        have hsucc := binDigitSum_succ_le k
        have hx_add : (binDigitSum (k + 1) : ℤ) ≤ x + 1 := by omega
        rw [ih (k + 1) hk1lt (by omega) hx_add, ih k hklt hk1 hx_sub]
        simp

/-- Vanishing of $P_t([s(t), \infty))$ for all $t \ge 1$. -/
lemma deconvMeasure_Ici_binDigitSum {t : ℕ} (ht : 1 ≤ t) :
    deconvMeasure t (Set.Ici (binDigitSum t : ℤ)) = 0 := by
  have hcov : Set.Ici (binDigitSum t : ℤ) =
      ⋃ x : {x : ℤ // (binDigitSum t : ℤ) ≤ x}, {x.1} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hxx⟩ ↦ by subst hxx; exact hx'⟩
  rw [hcov]
  exact measure_iUnion_null fun x ↦ deconvMeasure_singleton_eq_zero_of_le ht x.2

private lemma deconvMeasure_two_pow_mul (r : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    deconvMeasure (2 ^ r * t) = deconvMeasure t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ 2 ^ r * t := Nat.mul_pos Nat.one_le_two_pow ht
    rw [pow_succ', mul_assoc, deconvMeasure_two_mul hpow, ih]

private lemma oddPrefixCode_append_replicate_zero (u : List (Fin 2)) (k : ℕ) :
    oddPrefixCode (u ++ List.replicate k 0) = 2 ^ k * oddPrefixCode u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, oddPrefixCode_append_zero, ih, pow_succ']
    ring

/-- Identity $P_{(1 w 1 0^k 1)_2 - 1} = P_w$ for all $w \in \{0,1\}^\star$ and
$k \in \mathbb{N}$. -/
lemma deconvMeasure_oddCode_append_one_append_zero_sub_one (w : List (Fin 2)) (k : ℕ) :
    deconvMeasure (oddCode (w ++ [1] ++ List.replicate k 0) - 1) = wordMeasure w := by
  have hpref : oddPrefixCode (w ++ [1] ++ List.replicate k 0) = 2 ^ k * oddCode w := by
    rw [oddPrefixCode_append_replicate_zero, oddPrefixCode_append_one,
      oddCode_eq_two_mul_oddPrefixCode_add_one]
  have hsub : oddCode (w ++ [1] ++ List.replicate k 0) - 1 = 2 ^ (k + 1) * oddCode w := by
    rw [oddCode_eq_two_mul_oddPrefixCode_add_one, hpref, pow_succ', Nat.add_sub_cancel, mul_assoc]
  rw [hsub, deconvMeasure_two_pow_mul (k + 1) (by have := three_le_oddCode w; omega),
    wordMeasure_def]

private lemma shiftMeasure_finset_sum {ι : Type*} (d : ℤ) (s : Finset ι) (μ : ι → Measure ℤ) :
    shiftMeasure d (∑ i ∈ s, μ i) = ∑ i ∈ s, shiftMeasure d (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, shiftMeasure_add, ih]

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℤ)
    (A : Set ℤ) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Explicit expansion of $P_{w \cdot 1 \cdot 0^k}$ in terms of $P_{(1 w)_2 + 1}$ and
shifts of $P_w$. -/
lemma wordMeasure_append_one_append_replicate_zero (w : List (Fin 2)) (k : ℕ) :
    wordMeasure (w ++ [1] ++ List.replicate k 0) =
      ((1 / 2 : ℝ≥0∞) ^ (k + 1)) •
          shiftMeasure (-((k : ℤ) + 1)) (deconvMeasure (oddPrefixCode w + 1)) +
        ∑ j ∈ Finset.range (k + 1),
          ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • shiftMeasure (1 - (j : ℤ)) (wordMeasure w) := by
  induction k with
  | zero =>
    have h1 : 1 ≤ oddCode w := by have := three_le_oddCode w; omega
    have heven : oddCode w + 1 = 2 * (oddPrefixCode w + 1) := by
      rw [oddCode_eq_two_mul_oddPrefixCode_add_one]
      omega
    rw [List.replicate_zero, List.append_nil, wordMeasure_def, oddCode_append_one,
      deconvMeasure_two_mul_add_one h1, heven,
      deconvMeasure_two_mul (by have := one_le_oddPrefixCode w; omega),
      ← wordMeasure_def, phiMeasure_def]
    simp [pow_one]
  | succ k ih =>
    set u := w ++ [1] ++ List.replicate k 0
    have hlist : w ++ [1] ++ List.replicate (k + 1) 0 = u ++ [0] := by
      rw [List.replicate_succ', ← List.append_assoc]
    have hu3 : 3 ≤ oddCode u := three_le_oddCode u
    have hodd : oddCode (u ++ [0]) = 2 * (oddCode u - 1) + 1 := by
      rw [oddCode_append_zero]
      omega
    have hsub1 : 1 ≤ oddCode u - 1 := by omega
    have hplus1 : oddCode u - 1 + 1 = oddCode u := by omega
    have hstep : wordMeasure (u ++ [0]) = phiMeasure (wordMeasure u) (wordMeasure w) := by
      rw [wordMeasure_def, hodd, deconvMeasure_two_mul_add_one hsub1, hplus1, ← wordMeasure_def,
        deconvMeasure_oddCode_append_one_append_zero_sub_one]
    rw [hlist, hstep, phiMeasure_def, ih, shiftMeasure_add, shiftMeasure_smul,
      shiftMeasure_finset_sum]
    simp_rw [shiftMeasure_smul, ← shiftMeasure_add_shift]
    rw [smul_add, smul_smul, Finset.smul_sum]
    simp_rw [smul_smul]
    have hpowk : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (k + 1) = (1 / 2 : ℝ≥0∞) ^ (k + 1 + 1) :=
      (pow_succ' (1 / 2 : ℝ≥0∞) (k + 1)).symm
    have hneg : (-1 : ℤ) + -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ) + 1) := by omega
    rw [hpowk, hneg, add_assoc]
    congr 1
    have hsum : (∑ j ∈ Finset.range (k + 1),
        ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (j + 1)) •
          shiftMeasure (-1 + (1 - (j : ℤ))) (wordMeasure w)) +
        (1 / 2 : ℝ≥0∞) • shiftMeasure 1 (wordMeasure w) =
        ∑ j ∈ Finset.range (k + 1 + 1),
          ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • shiftMeasure (1 - (j : ℤ)) (wordMeasure w) := by
      conv_rhs => rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(pow_succ' (1 / 2 : ℝ≥0∞) (j + 1)).symm,
          show (-1 : ℤ) + (1 - (j : ℤ)) = 1 - ((j + 1 : ℕ) : ℤ) by omega]
      · simp
    exact hsum

/-- Convolution formula for $(\mu_1 * P)(\mathbb{N})$ for any measure $P$ on $\mathbb{Z}$. -/
lemma conv_unitDiffMeasure_Ici_zero (P : Measure ℤ) :
    (unitDiffMeasure ∗ P) (Set.Ici 0) =
      ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ (j + 1) * P (Set.Ici ((j : ℤ) - 1)) := by
  have hf : Measurable ((Set.Ici (0 : ℤ)).indicator (1 : ℤ → ℝ≥0∞)) := Measurable.of_discrete
  rw [← lintegral_indicator_one measurableSet_Ici, Measure.lintegral_conv hf]
  have hinner : ∀ x : ℤ,
      ∫⁻ y : ℤ, (Set.Ici (0 : ℤ)).indicator (1 : ℤ → ℝ≥0∞) (x + y) ∂P = P (Set.Ici (-x)) := by
    intro x
    have hind : (fun y : ℤ ↦ (Set.Ici (0 : ℤ)).indicator (1 : ℤ → ℝ≥0∞) (x + y)) =
        (Set.Ici (-x)).indicator 1 := by
      ext y
      simp only [Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [hind, lintegral_indicator_one measurableSet_Ici]
  simp_rw [hinner]
  rw [unitDiffMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun j ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete]
  simp only [smul_eq_mul, neg_sub]

/-- First equality of Tarłowski's reduction lemma:
$\mu_{(1 u 1)_2}(\mathbb{N}) = P_{(1 u 1 0^k 1)_2}(\mathbb{N})$ in $\mathbb{R}_{\ge 0}^\infty$
for all $u \in \{0,1\}^\star$ and $k \ge \ell_1(u) + 2$. -/
lemma digitDiffMeasure_oddCode_Ici_zero_eq (u : List (Fin 2)) {k : ℕ}
    (hk : oneCount u + 2 ≤ k) :
    digitDiffMeasure (oddCode u) (Set.Ici 0) =
      wordMeasure (u ++ [1] ++ List.replicate k 0) (Set.Ici 0) := by
  have hu1 : 1 ≤ oddCode u := by have := three_le_oddCode u; omega
  rw [digitDiffMeasure_eq_conv_deconvMeasure hu1, ← wordMeasure_def, conv_unitDiffMeasure_Ici_zero]
  have htail : ∀ j : ℕ, j ∉ Finset.range (k + 1) →
      (1 / 2 : ℝ≥0∞) ^ (j + 1) * wordMeasure u (Set.Ici ((j : ℤ) - 1)) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hsub : Set.Ici ((j : ℤ) - 1) ⊆ Set.Ici (binDigitSum (oddCode u) : ℤ) := by
      intro x hx
      rw [Set.mem_Ici] at hx ⊢
      rw [binDigitSum_oddCode]
      omega
    have hzero : wordMeasure u (Set.Ici ((j : ℤ) - 1)) = 0 := by
      rw [wordMeasure_def]
      exact measure_mono_null hsub (deconvMeasure_Ici_binDigitSum hu1)
    simp [hzero]
  rw [tsum_eq_sum htail, wordMeasure_append_one_append_replicate_zero, add_apply, smul_apply,
    smul_eq_mul, measure_finset_sum_apply]
  have hpref_sum : binDigitSum (oddPrefixCode u + 1) ≤ oneCount u + 2 := by
    have h1 : binDigitSum (oddCode u) = binDigitSum (oddPrefixCode u) + 1 := by
      rw [oddCode_eq_two_mul_oddPrefixCode_add_one, binDigitSum_two_mul_add_one]
    have h2 := binDigitSum_oddCode u
    have h3 := binDigitSum_succ_le (oddPrefixCode u)
    omega
  have hshift0 :
      shiftMeasure (-((k : ℤ) + 1)) (deconvMeasure (oddPrefixCode u + 1)) (Set.Ici 0) = 0 := by
    rw [shiftMeasure_Ici, show (0 : ℤ) - -((k : ℤ) + 1) = (k : ℤ) + 1 by omega]
    refine measure_mono_null (fun x hx ↦ ?_)
      (deconvMeasure_Ici_binDigitSum (by have := one_le_oddPrefixCode u; omega))
    rw [Set.mem_Ici] at hx ⊢
    omega
  rw [hshift0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, shiftMeasure_Ici,
    show (0 : ℤ) - (1 - (j : ℤ)) = (j : ℤ) - 1 by omega]

/-- First equality of Tarłowski's reduction lemma in $\mathbb{R}$:
$\mu_{(1 u 1)_2}(\mathbb{N}) = P_{(1 u 1 0^k 1)_2}(\mathbb{N})$ for all $u \in \{0,1\}^\star$
and $k \ge \ell_1(u) + 2$. -/
lemma digitDiffMeasure_oddCode_real_Ici_zero_eq (u : List (Fin 2)) {k : ℕ}
    (hk : oneCount u + 2 ≤ k) :
    (digitDiffMeasure (oddCode u)).real (Set.Ici 0) =
      (wordMeasure (u ++ [1] ++ List.replicate k 0)).real (Set.Ici 0) := by
  rw [Measure.real, Measure.real, digitDiffMeasure_oddCode_Ici_zero_eq u hk]

/-- Exact nonnegative mass $\mu_0(\mathbb{N}) = 1$. -/
lemma digitDiffMeasure_zero_real_Ici_zero : (digitDiffMeasure 0).real (Set.Ici 0) = 1 := by
  rw [digitDiffMeasure_zero, Measure.real, Measure.dirac_apply' _ measurableSet_Ici]
  simp

/-- Exact nonnegative mass $\mu_1(\mathbb{N}) = \tfrac34$. -/
lemma digitDiffMeasure_one_real_Ici_zero : (digitDiffMeasure 1).real (Set.Ici 0) = 3 / 4 := by
  rw [digitDiffMeasure_one, unitDiffMeasure_real_Ici_zero]

/-- Exact nonnegative mass $P_{[0]}(\mathbb{N}) = P_5(\mathbb{N}) = \tfrac34$. -/
lemma wordMeasure_zero_real_Ici_zero : (wordMeasure [0]).real (Set.Ici 0) = 3 / 4 := by
  have hodd : oddCode [0] = 5 := by
    rw [← List.nil_append [0], oddCode_append_zero, oddCode_nil]
  rw [wordMeasure_def, hodd, show (5 : ℕ) = 2 * 2 + 1 by rfl,
    deconvMeasure_two_mul_add_one (by omega), show (2 + 1 : ℕ) = 3 by rfl, deconvMeasure_two,
    phiMeasure_real_Ici_zero, deconvMeasure_three, phiMeasure_real_Ici]
  have hdirac (k : ℤ) :
      (Measure.dirac (0 : ℤ)).real (Set.Ici k) = if k ≤ 0 then 1 else 0 := by
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Ici]
    split_ifs <;> simp [*]
  simp only [hdirac]
  norm_num

/-- Power-of-two invariance $\mu_{2^a t} = \mu_t$ for all $a, t \in \mathbb{N}$. -/
lemma digitDiffMeasure_two_pow_mul (a t : ℕ) :
    digitDiffMeasure (2 ^ a * t) = digitDiffMeasure t := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, digitDiffMeasure_two_mul, ih]

/-- For every $a \in \mathbb{N}$, $\mu_{2^a} = \mu_1$. -/
lemma digitDiffMeasure_two_pow (a : ℕ) : digitDiffMeasure (2 ^ a) = unitDiffMeasure := by
  simpa using digitDiffMeasure_two_pow_mul a 1

/-- Exact nonnegative mass $\mu_{2^a}(\mathbb{N}) = \tfrac34$ for all $a \in \mathbb{N}$. -/
lemma digitDiffMeasure_two_pow_real_Ici_zero (a : ℕ) :
    (digitDiffMeasure (2 ^ a)).real (Set.Ici 0) = 3 / 4 := by
  rw [digitDiffMeasure_two_pow, unitDiffMeasure_real_Ici_zero]

/-- Exact nonnegative mass $P_1(\mathbb{N}) = 1$. -/
lemma deconvMeasure_one_real_Ici_zero : (deconvMeasure 1).real (Set.Ici 0) = 1 := by
  rw [deconvMeasure_one, Measure.real, Measure.dirac_apply' _ measurableSet_Ici]
  simp

private lemma exists_two_pow_mul_odd {t : ℕ} (ht : 1 ≤ t) :
    ∃ a m : ℕ, Odd m ∧ 1 ≤ m ∧ t = 2 ^ a * m := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.even_or_odd' t with ⟨k, rfl | hk⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨a, m, hm_odd, hm1, hk_eq⟩ := ih k (by omega) hk1
      refine ⟨a + 1, m, hm_odd, hm1, ?_⟩
      rw [pow_succ', mul_assoc, ← hk_eq]
    · exact ⟨0, t, ⟨k, hk⟩, ht, by simp⟩

/-- Inclusion of values $\{\mu_t(\mathbb{N}) : t \in \mathbb{N}\} \subseteq
\{P_r(\mathbb{N}) : r \in 2\mathbb{N} + 1\}$: every $\mu_t(\mathbb{N})$ equals $P_r(\mathbb{N})$
for an odd positive integer $r$. -/
lemma exists_odd_digitDiffMeasure_real_Ici_zero_eq (t : ℕ) :
    ∃ r : ℕ, Odd r ∧ 1 ≤ r ∧ (digitDiffMeasure t).real (Set.Ici 0) =
      (deconvMeasure r).real (Set.Ici 0) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨1, ⟨0, by omega⟩, le_rfl,
      digitDiffMeasure_zero_real_Ici_zero.trans deconvMeasure_one_real_Ici_zero.symm⟩
  · obtain ⟨a, m, hm_odd, hm1, rfl⟩ := exists_two_pow_mul_odd (Nat.pos_of_ne_zero ht0)
    rw [digitDiffMeasure_two_pow_mul]
    rcases eq_or_ne m 1 with rfl | hm_ne
    · have h5 : oddCode [0] = 5 := by
        rw [← List.nil_append [0], oddCode_append_zero, oddCode_nil]
      refine ⟨5, ⟨2, by omega⟩, by omega, ?_⟩
      rw [digitDiffMeasure_one_real_Ici_zero, ← wordMeasure_zero_real_Ici_zero, wordMeasure_def,
        h5]
    · have hm3 : 3 ≤ m := by
        rcases hm_odd with ⟨q, rfl⟩
        omega
      let u : List (Fin 2) := oddCodeEquiv.symm ⟨m, hm_odd, hm3⟩
      have hu : oddCode u = m := oddCode_oddCodeEquiv_symm ⟨m, hm_odd, hm3⟩
      let v : List (Fin 2) := u ++ [1] ++ List.replicate (oneCount u + 2) 0
      refine ⟨oddCode v, odd_oddCode v, by have := three_le_oddCode v; omega, ?_⟩
      rw [← hu, digitDiffMeasure_oddCode_real_Ici_zero_eq u le_rfl, wordMeasure_def]

/-! ### Integrability and mean zero of $\mu_1$, $P_t$, and $\mu_t$ -/

private lemma sum_one_sub_mul_half_pow (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 - (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) =
      (N : ℝ) * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ']
    ring

private lemma sum_abs_one_sub_mul_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ‖(1 - (j : ℝ))‖ * (1 / 2 : ℝ) ^ (j + 1) ≤ 2 := by
  have hterm : ∀ j : ℕ, ‖(1 - (j : ℝ))‖ * (1 / 2 : ℝ) ^ (j + 1) ≤
      (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    have h1 : ‖(1 - (j : ℝ))‖ ≤ 1 + (j : ℝ) := by
      rw [Real.norm_eq_abs]
      calc |(1 : ℝ) - (j : ℝ)| ≤ |(1 : ℝ)| + |(j : ℝ)| := abs_sub 1 (j : ℝ)
        _ = 1 + (j : ℝ) := by rw [abs_one, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum_le : ∑ j ∈ Finset.range N, ‖(1 - (j : ℝ))‖ * (1 / 2 : ℝ) ^ (j + 1) ≤
      ∑ j ∈ Finset.range N, (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsplit : ∑ j ∈ Finset.range N, (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) =
      2 * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) -
        ∑ j ∈ Finset.range N, (1 - (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hgeom N, sum_one_sub_mul_half_pow] at hsum_le
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hN : (0 : ℝ) ≤ (N : ℝ) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Integrability of the coordinate function $d \mapsto d$ with respect to $\mu_1$. -/
lemma integrable_coe_unitDiffMeasure :
    Integrable (fun d : ℤ ↦ (d : ℝ)) unitDiffMeasure := by
  rw [unitDiffMeasure_def]
  refine integrable_sum_measure ?_ ?_
  · intro j
    exact (integrable_dirac (by simp)).smul_measure (ENNReal.pow_lt_top (by norm_num)).ne
  · have hsum : Summable (fun j : ℕ ↦ ‖(1 - (j : ℝ))‖ * (1 / 2 : ℝ) ^ (j + 1)) :=
      summable_of_sum_range_le (fun j ↦ by positivity) sum_abs_one_sub_mul_half_pow_le
    refine hsum.congr fun j ↦ ?_
    rw [integral_smul_measure, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
    simp [ENNReal.toReal_pow, mul_comm]

/-- Mean-zero property of the unit-difference measure $\mu_1$: $\int_{\mathbb{Z}} d\, d\mu_1 = 0$.
-/
lemma integral_coe_unitDiffMeasure :
    ∫ d : ℤ, (d : ℝ) ∂unitDiffMeasure = 0 := by
  have h1 := hasSum_integral_measure (μ := fun j : ℕ ↦
      ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (1 - (j : ℤ)))
    (f := fun d : ℤ ↦ (d : ℝ)) integrable_coe_unitDiffMeasure
  have h1' : HasSum (fun j : ℕ ↦ (1 - (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1))
      (∫ d : ℤ, (d : ℝ) ∂unitDiffMeasure) := by
    refine h1.congr_fun fun j ↦ ?_
    rw [integral_smul_measure, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
    simp [ENNReal.toReal_pow, mul_comm]
  have hs : Summable (fun j : ℕ ↦ (1 - (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1)) :=
    Summable.of_norm_bounded (g := fun j : ℕ ↦ ‖(1 - (j : ℝ))‖ * (1 / 2 : ℝ) ^ (j + 1))
      (summable_of_sum_range_le (fun _ ↦ by positivity) sum_abs_one_sub_mul_half_pow_le)
      fun j ↦ by simp
  have h2 : HasSum (fun j : ℕ ↦ (1 - (j : ℝ)) * (1 / 2 : ℝ) ^ (j + 1)) 0 := by
    rw [hs.hasSum_iff_tendsto_nat]
    simp_rw [sum_one_sub_mul_half_pow]
    exact tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num)
  exact h1'.unique h2

private lemma integrable_coe_shiftMeasure {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun d : ℤ ↦ (d : ℝ)) μ) (c : ℤ) :
    Integrable (fun d : ℤ ↦ (d : ℝ)) (shiftMeasure c μ) := by
  rw [shiftMeasure_def, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (measurable_add_const c).aemeasurable]
  have hcomp : (fun d : ℤ ↦ ((d + c : ℤ) : ℝ)) = fun d : ℤ ↦ (d : ℝ) + (c : ℝ) := by
    ext d; push_cast; ring
  rw [Function.comp_def, hcomp]
  exact hμ.add (integrable_const _)

private lemma integral_coe_shiftMeasure {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun d : ℤ ↦ (d : ℝ)) μ) (c : ℤ) :
    ∫ d : ℤ, (d : ℝ) ∂(shiftMeasure c μ) = (∫ d : ℤ, (d : ℝ) ∂μ) + (c : ℝ) := by
  rw [shiftMeasure_def, integral_map (measurable_add_const c).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  have hcomp : (fun d : ℤ ↦ ((d + c : ℤ) : ℝ)) = fun d : ℤ ↦ (d : ℝ) + (c : ℝ) := by
    ext d; push_cast; ring
  simp_rw [hcomp]
  rw [integral_add hμ (integrable_const _), integral_const, probReal_univ, one_smul]

private lemma integrable_coe_phiMeasure {μ ν : Measure ℤ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun d : ℤ ↦ (d : ℝ)) μ) (hν : Integrable (fun d : ℤ ↦ (d : ℝ)) ν) :
    Integrable (fun d : ℤ ↦ (d : ℝ)) (phiMeasure μ ν) := by
  rw [phiMeasure_def]
  exact ((integrable_coe_shiftMeasure hμ (-1)).smul_measure (by simp)).add_measure
    ((integrable_coe_shiftMeasure hν 1).smul_measure (by simp))

private lemma integral_coe_phiMeasure {μ ν : Measure ℤ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun d : ℤ ↦ (d : ℝ)) μ) (hν : Integrable (fun d : ℤ ↦ (d : ℝ)) ν) :
    ∫ d : ℤ, (d : ℝ) ∂(phiMeasure μ ν) =
      (1 / 2 : ℝ) * ((∫ d : ℤ, (d : ℝ) ∂μ) - 1) +
        (1 / 2 : ℝ) * ((∫ d : ℤ, (d : ℝ) ∂ν) + 1) := by
  rw [phiMeasure_def, integral_add_measure
    ((integrable_coe_shiftMeasure hμ (-1)).smul_measure (by simp))
    ((integrable_coe_shiftMeasure hν 1).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_coe_shiftMeasure hμ (-1), integral_coe_shiftMeasure hν 1]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    Int.cast_neg, Int.cast_one]
  ring

/-- Integrability of $d \mapsto d$ with respect to the deconvolved measure $P_t$ for all
$t \in \mathbb{N}$. -/
lemma integrable_coe_deconvMeasure (t : ℕ) :
    Integrable (fun d : ℤ ↦ (d : ℝ)) (deconvMeasure t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t
    · rw [deconvMeasure_zero]
      exact integrable_dirac (by norm_num)
    · rw [deconvMeasure_one]
      exact integrable_dirac (by norm_num)
    · rcases Nat.even_or_odd' (t + 2) with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        rw [hk, deconvMeasure_two_mul hk1]
        exact ih k (by omega)
      · have hk1 : 1 ≤ k := by omega
        rw [hk, deconvMeasure_two_mul_add_one hk1]
        exact integrable_coe_phiMeasure (ih (k + 1) (by omega)) (ih k (by omega))

/-- Mean-zero property of the deconvolved measures $P_t$: $\int_{\mathbb{Z}} d\, dP_t = 0$ for
all $t \in \mathbb{N}$. -/
lemma integral_coe_deconvMeasure (t : ℕ) :
    ∫ d : ℤ, (d : ℝ) ∂(deconvMeasure t) = 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t
    · rw [deconvMeasure_zero, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
      simp
    · rw [deconvMeasure_one, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
      simp
    · rcases Nat.even_or_odd' (t + 2) with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        rw [hk, deconvMeasure_two_mul hk1]
        exact ih k (by omega)
      · have hk1 : 1 ≤ k := by omega
        rw [hk, deconvMeasure_two_mul_add_one hk1,
          integral_coe_phiMeasure (integrable_coe_deconvMeasure _)
            (integrable_coe_deconvMeasure _),
          ih (k + 1) (by omega), ih k (by omega)]
        norm_num

private lemma integrable_coe_conv {μ ν : Measure ℤ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun d : ℤ ↦ (d : ℝ)) μ) (hν : Integrable (fun d : ℤ ↦ (d : ℝ)) ν) :
    Integrable (fun d : ℤ ↦ (d : ℝ)) (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (measurable_add).aemeasurable]
  have hcomp : (fun p : ℤ × ℤ ↦ ((p.1 + p.2 : ℤ) : ℝ)) =
      fun p : ℤ × ℤ ↦ (p.1 : ℝ) + (p.2 : ℝ) := by
    ext p; push_cast; rfl
  rw [Function.comp_def, hcomp]
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

private lemma integral_coe_conv {μ ν : Measure ℤ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun d : ℤ ↦ (d : ℝ)) μ) (hν : Integrable (fun d : ℤ ↦ (d : ℝ)) ν) :
    ∫ d : ℤ, (d : ℝ) ∂(μ ∗ ν) = (∫ x : ℤ, (x : ℝ) ∂μ) + (∫ y : ℤ, (y : ℝ) ∂ν) := by
  rw [Measure.conv, integral_map (measurable_add).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  have hcomp : (fun p : ℤ × ℤ ↦ ((p.1 + p.2 : ℤ) : ℝ)) =
      fun p : ℤ × ℤ ↦ (p.1 : ℝ) + (p.2 : ℝ) := by
    ext p; push_cast; rfl
  simp_rw [hcomp]
  rw [integral_add (hμ.comp_fst ν) (hν.comp_snd μ),
    integral_prod (fun p : ℤ × ℤ ↦ (p.1 : ℝ)) (hμ.comp_fst ν),
    integral_prod (fun p : ℤ × ℤ ↦ (p.2 : ℝ)) (hν.comp_snd μ)]
  simp [integral_const, probReal_univ]

/-- Integrability of $d \mapsto d$ with respect to the asymptotic sum-of-digits measure $\mu_t$
for every $t \in \mathbb{N}$. -/
lemma integrable_coe_digitDiffMeasure (t : ℕ) :
    Integrable (fun d : ℤ ↦ (d : ℝ)) (digitDiffMeasure t) := by
  rcases t with _ | t
  · rw [digitDiffMeasure_zero]
    exact integrable_dirac (by norm_num)
  · rw [digitDiffMeasure_succ]
    exact integrable_coe_conv integrable_coe_unitDiffMeasure (integrable_coe_deconvMeasure _)

/-- Mean-zero property of the asymptotic sum-of-digits measures $\mu_t$:
$\int_{\mathbb{Z}} d\, d\mu_t = 0$ for every $t \in \mathbb{N}$. -/
lemma integral_coe_digitDiffMeasure (t : ℕ) :
    ∫ d : ℤ, (d : ℝ) ∂(digitDiffMeasure t) = 0 := by
  rcases t with _ | t
  · rw [digitDiffMeasure_zero, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
    simp
  · rw [digitDiffMeasure_succ,
      integral_coe_conv integrable_coe_unitDiffMeasure (integrable_coe_deconvMeasure _),
      integral_coe_unitDiffMeasure, integral_coe_deconvMeasure, add_zero]

/-- Series form of the mean-zero property for $\mu_t$:
$\sum_{d \in \mathbb{Z}} d\, \mu_t(\{d\}) = 0$ for every $t \in \mathbb{N}$. -/
lemma hasSum_coe_mul_digitDiffMeasure (t : ℕ) :
    HasSum (fun d : ℤ ↦ (d : ℝ) * (digitDiffMeasure t).real {d}) 0 := by
  have hint : Integrable (fun d : ℤ ↦ (d : ℝ))
      (Measure.sum fun d : ℤ ↦ digitDiffMeasure t {d} • Measure.dirac d) := by
    rw [Measure.sum_smul_dirac]
    exact integrable_coe_digitDiffMeasure t
  have hsum := hasSum_integral_measure hint
  rw [Measure.sum_smul_dirac, integral_coe_digitDiffMeasure t] at hsum
  refine hsum.congr_fun fun d ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
  simp [Measure.real, mul_comm]

end Papers.arxiv_2608_24948
