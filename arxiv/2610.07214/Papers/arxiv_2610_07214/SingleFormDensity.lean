module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Basic
public import Papers.arxiv_2610_07214.Moments
public import Papers.arxiv_2610_07214.Numerics
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import Papers.arxiv_2610_07214.SingleFormDensityBase
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Form Squarefree Densities for Primes and Primes $p \equiv 7 \pmod{36}$

This module formalizes Mirsky's theorem (Section 2.2) on the asymptotic
density of primes $p$ such that $p - 1$ is squarefree, and the single-form asymptotic density
(Section 4) of primes $p \equiv 7 \pmod{36}$ such that $p - 2^a$ is
squarefree for any admissible exponent $a$ ($a \not\equiv 4 \pmod{6}$), including the four forms
$c \in \{1, 2, 4, 8\}$ and the linear forms `fourFormNat (xCoord p) i`.

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).

## Main declarations

- `mirsky_squarefree_sub_one_density`: relative density `artinConstant` of primes `p` with
  `Squarefree (p - 1)`.
- `tendsto_single_admissible_form_density`: relative density `eFactor 1` of primes
  `p ≡ 7 [MOD 36]` with `2 ^ a < p` and `Squarefree (p - 2 ^ a)` for `IsAdmissibleExponent a`.
- `tendsto_single_admissible_form_density_unrestricted`: same density without `2 ^ a < p`.
- `tendsto_single_form_c_density`: specialization to shifts `c ∈ ({1, 2, 4, 8} : Finset ℕ)`.
- `tendsto_single_fourFormNat_density`: density `eFactor 1` for each linear form
  `fourFormNat (xCoord p) i` (`i : Fin 4`).

## Source correspondence

- `Harman-Paquin-arXiv.tex`:
  - Section 2.2: `mirsky_squarefree_sub_one_density`.
  - Section 4: `tendsto_single_admissible_form_density`,
    `tendsto_single_admissible_form_density_unrestricted`, `tendsto_single_form_c_density`,
    `tendsto_single_fourFormNat_density`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_07214

public section

/-! ### 1. Large-Divisor Bound and Unified Mirsky Asymptotic -/

private lemma mirsky_large_d_bound
    {m r c m₀ : ℕ} (hm : 1 ≤ m) {N : ℝ} (hN_pos : 0 < N)
    (hlog_pos : 0 < Real.log N)
    (hM1 : 1 ≤ ⌊(Real.log N) ^ 2⌋₊)
    (hy_half : (Real.log N) ^ 2 / 2 ≤ (⌊(Real.log N) ^ 2⌋₊ : ℝ))
    (res : ℕ → ℤ)
    (hcrt : ∀ p d : ℕ, c < p → Squarefree d → 1 ≤ d → (∀ q ∈ d.primeFactors, m₀ ≤ q) →
      ((p ≡ r [MOD m] ∧ d ^ 2 ∣ p - c) ↔ (p : ℤ) ≡ res d [ZMOD ((m * d ^ 2 : ℕ) : ℤ)])) :
    let M := ⌊(Real.log N) ^ 2⌋₊
    let K := Nat.sqrt ⌊N⌋₊
    let A := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ r [MOD m] ∧ c < p
    let I_large := (Finset.Ioc M K).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q)
    |∑ d ∈ I_large,
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)| ≤
      2 * N / (Real.log N) ^ 2 + Real.sqrt N := by
  intro M K A I_large
  have hterm : ∀ d ∈ I_large,
      |(ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)| ≤
      N / (d : ℝ) ^ 2 + 1 := by
    intro d hd
    obtain ⟨hd_Ioc, hd_sq, hd_m⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := by
      have := (Finset.mem_Ioc.mp hd_Ioc).1
      omega
    have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
    have hsub_Ioc : A.filter (fun p ↦ d ^ 2 ∣ p - c) ⊆
        (Finset.Ioc 0 ⌊N⌋₊).filter
          (fun p : ℕ ↦ (p : ℤ) ≡ res d [ZMOD ((m * d ^ 2 : ℕ) : ℤ)]) := by
      intro p hp
      obtain ⟨hpA, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_Icc, _, hp_r, hp_c⟩ := Finset.mem_filter.mp hpA
      have hp_Ioc : p ∈ Finset.Ioc 0 ⌊N⌋₊ := by
        rw [Finset.mem_Ioc]
        have := Finset.mem_Icc.mp hp_Icc
        omega
      exact Finset.mem_filter.mpr ⟨hp_Ioc, (hcrt p d hp_c hd_sq hd1 hd_m).mp ⟨hp_r, hdvd⟩⟩
    have hcard_le := (Finset.card_le_card hsub_Ioc).trans
      (Nat.card_Ioc_filter_modEq_le (Nat.mul_pos hm (pow_pos hd1 2)) (res d))
    have hcard_r : ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) ≤ N / (d : ℝ) ^ 2 + 1 := by
      have hcast : ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) ≤
          ((⌊N⌋₊ / (m * d ^ 2) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      have hdiv_le : ((⌊N⌋₊ / (m * d ^ 2) : ℕ) : ℝ) ≤ N / (d : ℝ) ^ 2 := by
        have hd_posR : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc ((⌊N⌋₊ / (m * d ^ 2) : ℕ) : ℝ)
            ≤ (⌊N⌋₊ : ℝ) / ((m * d ^ 2 : ℕ) : ℝ) :=
              Nat.cast_div_le (m := ⌊N⌋₊) (n := m * d ^ 2)
          _ ≤ N / (1 * (d : ℝ) ^ 2) := by
              push_cast
              exact div_le_div₀ hN_pos.le (Nat.floor_le hN_pos.le) (mul_pos zero_lt_one hd_posR)
                (mul_le_mul_of_nonneg_right hm1 hd_posR.le)
          _ = N / (d : ℝ) ^ 2 := by rw [one_mul]
      linarith
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((A.filter _).card))]
    calc |(ArithmeticFunction.moebius d : ℝ)| * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)
        ≤ 1 * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) :=
          mul_le_mul_of_nonneg_right hmu_le (Nat.cast_nonneg _)
      _ ≤ N / (d : ℝ) ^ 2 + 1 := by rwa [one_mul]
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt N := by
    have hK_sq : (K : ℝ) ^ 2 ≤ (⌊N⌋₊ : ℝ) := by
      exact_mod_cast show K ^ 2 ≤ ⌊N⌋₊ by rw [sq]; exact Nat.sqrt_le ⌊N⌋₊
    exact (Real.le_sqrt_of_sq_le hK_sq).trans (Real.sqrt_le_sqrt (Nat.floor_le hN_pos.le))
  calc |∑ d ∈ I_large,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)|
      ≤ ∑ d ∈ I_large,
          |(ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ioc M K, (N / (d : ℝ) ^ 2 + 1) :=
        (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity)
    _ = N * (∑ d ∈ Finset.Ioc M K, 1 / (d : ℝ) ^ 2) + ((Finset.Ioc M K).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ N * (1 / (M : ℝ)) + (K : ℝ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (singleForm_sum_Ioc_inv_sq_le hM1)
          hN_pos.le) ?_
        have hcard_K : (Finset.Ioc M K).card ≤ K := by
          rw [Nat.card_Ioc]
          exact Nat.sub_le K M
        exact_mod_cast hcard_K
    _ ≤ N * (2 / (Real.log N) ^ 2) + Real.sqrt N := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hN_pos.le) hK_le_sqrt
        rw [div_le_div_iff₀ (by exact_mod_cast hM1) (by positivity)]
        linarith
    _ = 2 * N / (Real.log N) ^ 2 + Real.sqrt N := by ring

private lemma tendsto_mirsky_gen
    {m r c m₀ : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c)
    (res : ℕ → ℤ)
    (hexcl : ∀ p d : ℕ, p.Prime → p ≡ r [MOD m] → c < p →
      Squarefree d → d ^ 2 ∣ p - c → ∀ q ∈ d.primeFactors, m₀ ≤ q)
    (hcop : ∀ d : ℕ, Squarefree d → 1 ≤ d → (∀ q ∈ d.primeFactors, m₀ ≤ q) →
      Nat.Coprime m d ∧ IsCoprime (res d) ((m * d ^ 2 : ℕ) : ℤ))
    (hcrt : ∀ p d : ℕ, c < p → Squarefree d → 1 ≤ d → (∀ q ∈ d.primeFactors, m₀ ≤ q) →
      ((p ≡ r [MOD m] ∧ d ^ 2 ∣ p - c) ↔ (p : ℤ) ≡ res d [ZMOD ((m * d ^ 2 : ℕ) : ℤ)])) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ r [MOD m] ∧ c < p ∧ Squarefree (p - c)).card : ℝ) /
          (TauCeti.Real.logIntegral N / (m.totient : ℝ)))
      Filter.atTop
      (nhds (∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)},
        (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))))) := by
  obtain ⟨c₃, hc₃, hsw_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, hC_pos, hsw⟩ := hsw_all 5 (by norm_num)
  let L := ∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)}, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))
  let coef : ℕ → ℝ := fun M ↦
    ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q),
      (ArithmeticFunction.moebius d : ℝ) / (((d ^ 2).totient : ℕ) : ℝ)
  have hcoef : Filter.Tendsto (fun N : ℝ ↦ coef ⌊(Real.log N) ^ 2⌋₊) Filter.atTop (nhds L) :=
    (singleForm_tendsto_sum_moebius_div_totient_sq m₀).comp
      (tendsto_nat_floor_atTop.comp
        ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop))
  have htot_m_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have h_err1 : Filter.Tendsto
      (fun N : ℝ ↦ 2 * (m.totient : ℝ) *
        (C * (Real.log N) ^ 3 * Real.exp (-c₃ * Real.sqrt (Real.log N)) +
          (c : ℝ) * ((Real.log N) ^ 3 / N)))
      Filter.atTop (nhds 0) := by
    have h1 := ((singleForm_tendsto_log_pow_mul_exp_neg_sqrt_log hc₃ 3).const_mul C).add
      ((singleForm_tendsto_log_pow_div_self 3).const_mul (c : ℝ))
    simpa [mul_assoc, mul_zero] using h1.const_mul (2 * (m.totient : ℝ))
  have h_err2 : Filter.Tendsto
      (fun N : ℝ ↦ 2 * (m.totient : ℝ) * (2 / Real.log N + Real.log N / Real.sqrt N))
      Filter.atTop (nhds 0) := by
    have hlog_inv : Filter.Tendsto (fun N : ℝ ↦ 2 / Real.log N) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa [mul_zero] using
      (hlog_inv.add singleForm_tendsto_log_div_sqrt).const_mul (2 * (m.totient : ℝ))
  have h_coef_diff : Filter.Tendsto (fun N : ℝ ↦ |coef ⌊(Real.log N) ^ 2⌋₊ - L|)
      Filter.atTop (nhds 0) := by
    simpa using (hcoef.sub (tendsto_const_nhds (x := L))).abs
  have h_sum_zero : Filter.Tendsto
      (fun N : ℝ ↦
        (2 * (m.totient : ℝ) *
          (C * (Real.log N) ^ 3 * Real.exp (-c₃ * Real.sqrt (Real.log N)) +
            (c : ℝ) * ((Real.log N) ^ 3 / N))) +
        (2 * (m.totient : ℝ) * (2 / Real.log N + Real.log N / Real.sqrt N)) +
        |coef ⌊(Real.log N) ^ 2⌋₊ - L|)
      Filter.atTop (nhds 0) := by
    simpa using (h_err1.add h_err2).add h_coef_diff
  have hN_logm : ∀ᶠ N : ℝ in Filter.atTop, (m : ℝ) ≤ Real.log N :=
    Real.tendsto_log_atTop.eventually_ge_atTop (m : ℝ)
  have hN_log4 : ∀ᶠ N : ℝ in Filter.atTop, (Real.log N) ^ 4 + 1 ≤ N := by
    have hdiv : ∀ᶠ N : ℝ in Filter.atTop, (Real.log N) ^ 4 / N ≤ 1 / 2 :=
      (singleForm_tendsto_log_pow_div_self 4).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [hdiv, Filter.eventually_ge_atTop (4 : ℝ)] with N h1 h4
    have hpow : (Real.log N) ^ 4 ≤ (1 / 2 : ℝ) * N := (div_le_iff₀ (by linarith)).mp h1
    linarith
  have hN_large : ∀ᶠ N : ℝ in Filter.atTop, max 4 (Real.exp (max 2 (m : ℝ))) ≤ N :=
    Filter.eventually_ge_atTop _
  have h_abs_tendsto : Filter.Tendsto
      (fun N : ℝ ↦
        |(((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
              p.Prime ∧ p ≡ r [MOD m] ∧ c < p ∧ Squarefree (p - c)).card : ℝ) /
            (TauCeti.Real.logIntegral N / (m.totient : ℝ)) - L|)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_zero
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hN_large, hN_logm, hN_log4] with N hN hlog_m hlog4
    have h4 : 4 ≤ N := le_trans (le_max_left _ _) hN
    have hexp2 : Real.exp 2 ≤ N :=
      le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
    have hlog2 : 2 ≤ Real.log N := by
      have := Real.log_le_log (Real.exp_pos 2) hexp2
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log N := by linarith
    have hy4 : 4 ≤ (Real.log N) ^ 2 := by nlinarith
    have hN_pos : 0 < N := by linarith
    set M := ⌊(Real.log N) ^ 2⌋₊
    set K := Nat.sqrt ⌊N⌋₊
    have hM2 : 4 ≤ M := Nat.le_floor hy4
    have hM1 : 1 ≤ M := by omega
    have hy_half_le_M : (Real.log N) ^ 2 / 2 ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((Real.log N) ^ 2)
      linarith
    have hM_le_K : M ≤ K := by
      refine Nat.le_sqrt.mpr ?_
      have hM_le_y : (M : ℝ) ≤ (Real.log N) ^ 2 := Nat.floor_le (by positivity)
      have hM_sq : ((M ^ 2 : ℕ) : ℝ) ≤ (Real.log N) ^ 4 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have hfl : N - 1 < (⌊N⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one N
        linarith
      rw [← sq]
      exact_mod_cast (hM_sq.trans (by linarith : (Real.log N) ^ 4 ≤ N - 1)).trans hfl.le
    have hli_ge : N / (2 * Real.log N) ≤ TauCeti.Real.logIntegral N := by
      have hli := TauCeti.Real.le_logIntegral (by linarith : 2 ≤ N)
      have hN2 : N / 2 ≤ N - 2 := by linarith
      calc N / (2 * Real.log N) = (N / 2) / Real.log N := by ring
        _ ≤ (N - 2) / Real.log N := div_le_div_of_nonneg_right hN2 hlog_pos.le
        _ ≤ TauCeti.Real.logIntegral N := hli
    have hli_pos : 0 < TauCeti.Real.logIntegral N :=
      lt_of_lt_of_le (div_pos hN_pos (by linarith)) hli_ge
    have hden_pos : 0 < TauCeti.Real.logIntegral N / (m.totient : ℝ) :=
      div_pos hli_pos htot_m_pos
    set A := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ r [MOD m] ∧ c < p
    set Sf := A.filter fun p : ℕ ↦ Squarefree (p - c)
    have hSf_eq : Sf = (Finset.Icc 1 ⌊N⌋₊).filter
        fun p : ℕ ↦ p.Prime ∧ p ≡ r [MOD m] ∧ c < p ∧ Squarefree (p - c) := by
      ext p
      simp only [Sf, A, Finset.mem_filter, and_assoc]
    have hcard_sum := singleForm_card_squarefree_sub_eq_sum_moebius
      (m := m) (r := r) (c := c) (m₀ := m₀) N hexcl
    let I_all := (Finset.Icc 1 K).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q)
    let I_small := (Finset.Icc 1 M).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q)
    let I_large := (Finset.Ioc M K).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q)
    have hsplit : ∑ d ∈ I_all,
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) =
        (∑ d ∈ I_small,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)) +
        (∑ d ∈ I_large,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)) := by
      have hIcc : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Ioc M K := by
        ext d
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hun : I_all = I_small ∪ I_large := by
        dsimp only [I_all, I_small, I_large]
        rw [hIcc, Finset.filter_union]
      have hdisj : Disjoint I_small I_large := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [I_small, I_large, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2
        omega
      rw [hun, Finset.sum_union hdisj]
    have h_small_err := singleForm_mirsky_small_d_bound hm hN_pos hlog_pos hlog_m
      (hsw N (by linarith)) hC_pos.le res hcop hcrt
    have h_large_err := mirsky_large_d_bound hm hN_pos hlog_pos hM1 hy_half_le_M res hcrt
    have hnum_err : |(Sf.card : ℝ) - (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef M| ≤
        (Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) +
        (2 * N / (Real.log N) ^ 2 + Real.sqrt N) := by
      rw [hcard_sum, hsplit]
      have heq : (∑ d ∈ I_small,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)) +
          (∑ d ∈ I_large,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ)) -
          (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef M =
          (∑ d ∈ I_small,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
            (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef M) +
          ∑ d ∈ I_large,
            (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) := by
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add h_small_err h_large_err)
    have hdiv_err :
        |(Sf.card : ℝ) / (TauCeti.Real.logIntegral N / (m.totient : ℝ)) - coef M| ≤
        ((Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) +
          (2 * N / (Real.log N) ^ 2 + Real.sqrt N)) /
          (N / (2 * (m.totient : ℝ) * Real.log N)) := by
      have hden_ge : N / (2 * (m.totient : ℝ) * Real.log N) ≤
          TauCeti.Real.logIntegral N / (m.totient : ℝ) := by
        rw [show N / (2 * (m.totient : ℝ) * Real.log N) =
            (N / (2 * Real.log N)) / (m.totient : ℝ) by ring]
        exact div_le_div_of_nonneg_right hli_ge htot_m_pos.le
      have hden_eq : (Sf.card : ℝ) / (TauCeti.Real.logIntegral N / (m.totient : ℝ)) - coef M =
          ((Sf.card : ℝ) - (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef M) /
            (TauCeti.Real.logIntegral N / (m.totient : ℝ)) := by
        field_simp [hden_pos.ne']
      rw [hden_eq, abs_div, abs_of_pos hden_pos]
      have hden_lb_pos : 0 < N / (2 * (m.totient : ℝ) * Real.log N) := by positivity
      calc |(Sf.card : ℝ) - (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef M| /
            (TauCeti.Real.logIntegral N / (m.totient : ℝ))
          ≤ ((Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) +
              (2 * N / (Real.log N) ^ 2 + Real.sqrt N)) /
              (TauCeti.Real.logIntegral N / (m.totient : ℝ)) :=
            div_le_div_of_nonneg_right hnum_err hden_pos.le
        _ ≤ ((Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) +
              (2 * N / (Real.log N) ^ 2 + Real.sqrt N)) /
              (N / (2 * (m.totient : ℝ) * Real.log N)) :=
            div_le_div_of_nonneg_left (by positivity) hden_lb_pos hden_ge
    have hdiv_simp :
        ((Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) +
          (2 * N / (Real.log N) ^ 2 + Real.sqrt N)) /
          (N / (2 * (m.totient : ℝ) * Real.log N)) =
        2 * (m.totient : ℝ) *
          (C * (Real.log N) ^ 3 * Real.exp (-c₃ * Real.sqrt (Real.log N)) +
            (c : ℝ) * ((Real.log N) ^ 3 / N)) +
        2 * (m.totient : ℝ) * (2 / Real.log N + Real.log N / Real.sqrt N) := by
      have hsqrt_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      field_simp [hN_pos.ne', hlog_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
      nlinarith [hsqrt_sq]
    rw [← hSf_eq]
    calc |(Sf.card : ℝ) / (TauCeti.Real.logIntegral N / (m.totient : ℝ)) - L|
        ≤ |(Sf.card : ℝ) / (TauCeti.Real.logIntegral N / (m.totient : ℝ)) - coef M| +
            |coef M - L| := abs_sub_le _ _ _
      _ ≤ 2 * (m.totient : ℝ) *
            (C * (Real.log N) ^ 3 * Real.exp (-c₃ * Real.sqrt (Real.log N)) +
              (c : ℝ) * ((Real.log N) ^ 3 / N)) +
          2 * (m.totient : ℝ) * (2 / Real.log N + Real.log N / Real.sqrt N) +
          |coef M - L| := by
          rw [← hdiv_simp]
          exact add_le_add hdiv_err le_rfl
  have hzero : Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ r [MOD m] ∧ c < p ∧ Squarefree (p - c)).card : ℝ) /
          (TauCeti.Real.logIntegral N / (m.totient : ℝ)) - L)
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h_abs_tendsto)
  simpa [L] using hzero.add_const L

/-! ### 2. Public Single-Form Density Theorems -/

private noncomputable def crtResidue (a d : ℕ) : ℤ :=
  if h : Nat.Coprime 36 (d ^ 2) then ((Nat.chineseRemainder h 7 (2 ^ a)).1 : ℤ) else 0

private lemma coprime_thirtysix_of_primeFactors_five_le {d : ℕ} (hd : 1 ≤ d)
    (hm : ∀ q ∈ d.primeFactors, 5 ≤ q) :
    Nat.Coprime 36 d := by
  have hd0 : d ≠ 0 := by omega
  have h2 : ¬ 2 ∣ d := fun h ↦ by
    have := hm 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hd0⟩)
    omega
  have h3 : ¬ 3 ∣ d := fun h ↦ by
    have := hm 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hd0⟩)
    omega
  have hc2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have hc3 : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num]
  exact (hc2.pow_left 2).mul_left (hc3.pow_left 2)

private lemma crtResidue_coprime {a d : ℕ} (hd : 1 ≤ d)
    (hm : ∀ q ∈ d.primeFactors, 5 ≤ q) :
    Nat.Coprime 36 d ∧ IsCoprime (crtResidue a d) ((36 * d ^ 2 : ℕ) : ℤ) := by
  have hcop36d := coprime_thirtysix_of_primeFactors_five_le hd hm
  have hcop36 : Nat.Coprime 36 (d ^ 2) := hcop36d.pow_right 2
  refine ⟨hcop36d, ?_⟩
  rw [crtResidue, dite_eq_left hcop36, Nat.isCoprime_iff_coprime]
  set r := (Nat.chineseRemainder hcop36 7 (2 ^ a)).1
  have hr36 : r ≡ 7 [MOD 36] := (Nat.chineseRemainder hcop36 7 (2 ^ a)).2.1
  have hrd2 : r ≡ 2 ^ a [MOD d ^ 2] := (Nat.chineseRemainder hcop36 7 (2 ^ a)).2.2
  have hc_r36 : Nat.Coprime r 36 := by
    rw [Nat.coprime_iff_gcd_eq_one, hr36.gcd_eq]
    decide
  have h2_ndvd : ¬ 2 ∣ d := fun h ↦ by
    have := hm 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, by omega⟩)
    omega
  have hc_2d : Nat.Coprime (2 ^ a) (d ^ 2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd).pow_left a).pow_right 2
  have hc_rd2 : Nat.Coprime r (d ^ 2) := by
    rw [Nat.coprime_iff_gcd_eq_one, hrd2.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
    exact hc_2d
  exact hc_r36.mul_right hc_rd2

private lemma crtResidue_iff {p a d : ℕ} (hlt : 2 ^ a < p) (hd : 1 ≤ d)
    (hm : ∀ q ∈ d.primeFactors, 5 ≤ q) :
    (p ≡ 7 [MOD 36] ∧ d ^ 2 ∣ p - 2 ^ a) ↔
      (p : ℤ) ≡ crtResidue a d [ZMOD ((36 * d ^ 2 : ℕ) : ℤ)] := by
  have hcop36d := coprime_thirtysix_of_primeFactors_five_le hd hm
  have hcop36 : Nat.Coprime 36 (d ^ 2) := hcop36d.pow_right 2
  have hcopZ : IsCoprime (36 : ℤ) ((d ^ 2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop36
  have hr_eq : crtResidue a d = ((Nat.chineseRemainder hcop36 7 (2 ^ a)).1 : ℤ) := by
    rw [crtResidue, dite_eq_left hcop36]
  have h36Z : crtResidue a d ≡ 7 [ZMOD 36] := by
    rw [hr_eq]
    exact Int.natCast_modEq_iff.mpr (Nat.chineseRemainder hcop36 7 (2 ^ a)).2.1
  have hdZ : crtResidue a d ≡ ((2 ^ a : ℕ) : ℤ) [ZMOD ((d ^ 2 : ℕ) : ℤ)] := by
    rw [hr_eq]
    exact Int.natCast_modEq_iff.mpr (Nat.chineseRemainder hcop36 7 (2 ^ a)).2.2
  have hd_dvd : ((d ^ 2 : ℕ) : ℤ) ∣ crtResidue a d - ((2 ^ a : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp hdZ.symm
  have hdvd_iff : (d ^ 2 ∣ p - 2 ^ a) ↔
      ((d ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - ((2 ^ a : ℕ) : ℤ) := by
    rw [← Int.natCast_dvd_natCast (m := d ^ 2) (n := p - 2 ^ a), Int.ofNat_sub hlt.le]
  have hp36_iff : (p ≡ 7 [MOD 36]) ↔ ((p : ℤ) ≡ 7 [ZMOD 36]) := Int.natCast_modEq_iff.symm
  rw [hdvd_iff, hp36_iff]
  nth_rw 2 [Int.modEq_iff_dvd]
  rw [show ((36 * d ^ 2 : ℕ) : ℤ) = (36 : ℤ) * ((d ^ 2 : ℕ) : ℤ) by push_cast; rfl]
  have hmul : (36 : ℤ) * ((d ^ 2 : ℕ) : ℤ) ∣ crtResidue a d - (p : ℤ) ↔
      (36 : ℤ) ∣ crtResidue a d - (p : ℤ) ∧
        ((d ^ 2 : ℕ) : ℤ) ∣ crtResidue a d - (p : ℤ) :=
    ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun ⟨h1, h2⟩ ↦ hcopZ.mul_dvd h1 h2⟩
  rw [hmul]
  refine and_congr ?_ ?_
  · rw [← Int.modEq_iff_dvd]
    exact ⟨fun hp ↦ hp.trans h36Z.symm, fun hp ↦ hp.trans h36Z⟩
  · constructor
    · intro hp
      have hs := dvd_sub hd_dvd hp
      rwa [show crtResidue a d - ((2 ^ a : ℕ) : ℤ) - ((p : ℤ) - ((2 ^ a : ℕ) : ℤ)) =
        crtResidue a d - (p : ℤ) by ring] at hs
    · intro hp
      have hs := dvd_sub hd_dvd hp
      rwa [show crtResidue a d - ((2 ^ a : ℕ) : ℤ) - (crtResidue a d - (p : ℤ)) =
        (p : ℤ) - ((2 ^ a : ℕ) : ℤ) by ring] at hs

/-- Mirsky's theorem: the asymptotic relative density of primes `p ≤ N` such that `p - 1` is
squarefree equals Artin's constant `artinConstant`. -/
theorem mirsky_squarefree_sub_one_density :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ Squarefree (p - 1)).card : ℝ) /
          (Nat.primeCounting ⌊N⌋₊ : ℝ))
      Filter.atTop (nhds artinConstant) := by
  have hmain := tendsto_mirsky_gen (m := 1) (r := 1) (c := 1) (m₀ := 2)
    (by decide) (by decide) (fun _ ↦ 1)
    (fun p d _ _ _ _ _ q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le)
    (fun d _ _ _ ↦ ⟨Nat.coprime_one_left d, isCoprime_one_left⟩)
    (fun p d h1p _ _ _ ↦ by
      have hm1 : p ≡ 1 [MOD 1] := Nat.modEq_one
      have hdvd : (d ^ 2 ∣ p - 1) ↔
          (p : ℤ) ≡ (1 : ℤ) [ZMOD ((1 * d ^ 2 : ℕ) : ℤ)] := by
        rw [← Int.natCast_dvd_natCast (m := d ^ 2) (n := p - 1), Int.ofNat_sub h1p.le]
        push_cast
        rw [one_mul, Int.modEq_iff_dvd]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩
      exact ⟨fun ⟨_, h⟩ ↦ hdvd.mp h, fun h ↦ ⟨hm1, hdvd.mpr h⟩⟩)
  rw [← singleForm_artinConstant_eq_tprod_ge_two] at hmain
  have htot1 : ((1 : ℕ).totient : ℝ) = 1 := by simp
  have hratio : Filter.Tendsto
      (fun N : ℝ ↦ TauCeti.Real.logIntegral N / (Nat.primeCounting ⌊N⌋₊ : ℝ))
      Filter.atTop (nhds 1) := by
    have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
    have hpi := Nat.tendsto_primeCounting_floor_div_div_log
    have hdiv := hli.div hpi one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with N hN
    have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
    have hN_pos : 0 < N := by linarith
    have hdiv_ne : N / Real.log N ≠ 0 := (div_pos hN_pos hlog_pos).ne'
    calc (TauCeti.Real.logIntegral N * Real.log N / N) /
          ((Nat.primeCounting ⌊N⌋₊ : ℝ) / (N / Real.log N))
        = (TauCeti.Real.logIntegral N / (N / Real.log N)) /
            ((Nat.primeCounting ⌊N⌋₊ : ℝ) / (N / Real.log N)) := by
          congr 1; field_simp [hN_pos.ne', hlog_pos.ne']
      _ = TauCeti.Real.logIntegral N / (Nat.primeCounting ⌊N⌋₊ : ℝ) :=
          div_div_div_cancel_right₀ hdiv_ne _ _
  have hmul := hmain.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with N hN
  have hli_pos : 0 < TauCeti.Real.logIntegral N := by
    have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
    exact lt_of_lt_of_le (div_pos (by linarith) hlog_pos)
      (TauCeti.Real.le_logIntegral (by linarith))
  have hset : (Finset.Icc 1 ⌊N⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ p ≡ 1 [MOD 1] ∧ 1 < p ∧ Squarefree (p - 1)) =
      (Finset.Icc 1 ⌊N⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Squarefree (p - 1)) := by
    ext p
    simp only [Finset.mem_filter, Nat.modEq_one, true_and]
    constructor
    · rintro ⟨hI, hp, _, hsq⟩
      exact ⟨hI, hp, hsq⟩
    · rintro ⟨hI, hp, hsq⟩
      exact ⟨hI, hp, hp.one_lt, hsq⟩
  rw [htot1, div_one, hset, div_mul_div_cancel₀ hli_pos.ne']

/-- Single-form asymptotic density: for any admissible exponent `a` (`a % 6 ≠ 4`), the relative
density of primes `p ≡ 7 [MOD 36]` with `2 ^ a < p` and `Squarefree (p - 2 ^ a)` within all primes
`p ≡ 7 [MOD 36]` equals `eFactor 1`. -/
theorem tendsto_single_admissible_form_density {a : ℕ} (ha : IsAdmissibleExponent a) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor 1)) := by
  have hc1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hmain := tendsto_mirsky_gen (m := 36) (r := 7) (c := 2 ^ a) (m₀ := 5)
    (by decide) hc1 (crtResidue a)
    (fun p d hp hp36 hlt hsq hdvd q hq ↦ by
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hqdvd : q ^ 2 ∣ p - 2 ^ a :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq) 2) hdvd
      exact five_le_prime_of_sq_dvd_nat_sub_two_pow hp36 hlt ha hq_pr hqdvd)
    (fun d _ hd1 hm ↦ crtResidue_coprime hd1 hm)
    (fun p d hlt _ hd1 hm ↦ crtResidue_iff hlt hd1 hm)
  rw [← singleForm_eFactor_one_eq_tprod_ge_five] at hmain
  have hcop36 : IsCoprime (7 : ℤ) ((36 : ℕ) : ℤ) := ⟨-5, 1, by norm_num⟩
  have hratio : Filter.Tendsto
      (fun N : ℝ ↦
        (TauCeti.Real.logIntegral N / ((36 : ℕ).totient : ℝ)) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds 1) := by
    have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
    have hpi := Nat.tendsto_primeCounting_floor_div_div_log
    have hmod := Nat.tendsto_primeCountingMod_div_primeCounting_floor (q := 36) (by decide) hcop36
    have htot_ne : ((36 : ℕ).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (by decide : 0 < 36)).ne'
    have hnum := hli.div_const ((36 : ℕ).totient : ℝ)
    have hden := hpi.mul hmod
    rw [one_mul] at hden
    have hdiv := hnum.div hden (by simp [htot_ne])
    rw [div_self (by simp [htot_ne])] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with N hN
    have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
    have hN_pos : 0 < N := by linarith
    have hdiv_ne : N / Real.log N ≠ 0 := (div_pos hN_pos hlog_pos).ne'
    have hpi_pos : 0 < Nat.primeCounting ⌊N⌋₊ := by
      have h2 : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting h2)
    have hpi_ne : (Nat.primeCounting ⌊N⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hpi_pos.ne'
    calc (TauCeti.Real.logIntegral N * Real.log N / N / ((36 : ℕ).totient : ℝ)) /
          ((Nat.primeCounting ⌊N⌋₊ : ℝ) / (N / Real.log N) *
            ((Nat.primeCountingMod N 36 7 : ℝ) / (Nat.primeCounting ⌊N⌋₊ : ℝ)))
        = (TauCeti.Real.logIntegral N / ((36 : ℕ).totient : ℝ) / (N / Real.log N)) /
            ((Nat.primeCountingMod N 36 7 : ℝ) / (N / Real.log N)) := by
          congr 1
          · field_simp [hN_pos.ne', hlog_pos.ne', htot_ne]
          · field_simp [hpi_ne, hdiv_ne]
      _ = (TauCeti.Real.logIntegral N / ((36 : ℕ).totient : ℝ)) /
            (Nat.primeCountingMod N 36 7 : ℝ) :=
          div_div_div_cancel_right₀ hdiv_ne _ _
  have hmul := hmain.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with N hN
  have hli_pos : 0 < TauCeti.Real.logIntegral N := by
    have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
    exact lt_of_lt_of_le (div_pos (by linarith) hlog_pos)
      (TauCeti.Real.le_logIntegral (by linarith))
  have htot_ne : ((36 : ℕ).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by decide : 0 < 36)).ne'
  exact div_mul_div_cancel₀ (div_ne_zero hli_pos.ne' htot_ne)

/-- Unrestricted version of `tendsto_single_admissible_form_density` without the explicit
condition `2 ^ a < p` (which holds automatically whenever `Squarefree (p - 2 ^ a)`). -/
theorem tendsto_single_admissible_form_density_unrestricted {a : ℕ}
    (ha : IsAdmissibleExponent a) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ Squarefree (p - 2 ^ a)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor 1)) := by
  refine (tendsto_single_admissible_form_density ha).congr fun N ↦
    congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (Nat.primeCountingMod N 36 7 : ℝ)) ?_
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hI, hp, hmod, _, hsq⟩
    exact ⟨hI, hp, hmod, hsq⟩
  · rintro ⟨hI, hp, hmod, hsq⟩
    refine ⟨hI, hp, hmod, ?_, hsq⟩
    by_contra hle
    push Not at hle
    rw [Nat.sub_eq_zero_of_le hle] at hsq
    exact not_squarefree_zero hsq

/-- Single-form density specialization for the four primary/fallback shifts `c ∈ {1, 2, 4, 8}`. -/
theorem tendsto_single_form_c_density {c : ℕ} (hc : c ∈ ({1, 2, 4, 8} : Finset ℕ)) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ Squarefree (p - c)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor 1)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · simpa using tendsto_single_admissible_form_density_unrestricted (a := 0) (by decide)
  · simpa using tendsto_single_admissible_form_density_unrestricted (a := 1) (by decide)
  · simpa using tendsto_single_admissible_form_density_unrestricted (a := 2) (by decide)
  · simpa using tendsto_single_admissible_form_density_unrestricted (a := 3) (by decide)

/-- Single-form density specialization for each of the four linear forms
`fourFormNat (xCoord p) i` (`i : Fin 4`). -/
theorem tendsto_single_fourFormNat_density (i : Fin 4) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ Squarefree (fourFormNat (xCoord p) i)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor 1)) := by
  have ha : IsAdmissibleExponent (i : ℕ) := by
    rw [isAdmissibleExponent_iff]
    omega
  refine (tendsto_single_admissible_form_density_unrestricted ha).congr fun N ↦
    congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (Nat.primeCountingMod N 36 7 : ℝ)) ?_
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hp_mod ↦ ?_
  fin_cases i
  · simpa using squarefree_sub_one_iff hp_mod
  · simpa using squarefree_sub_two_iff hp_mod
  · simpa using squarefree_sub_four_iff hp_mod
  · by_cases hp8 : 8 < p
    · simpa using squarefree_sub_eight_iff hp_mod hp8
    · obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp_mod
      have hk0 : k = 0 := by omega
      rw [hk0, xCoord_36_mul_add_7]
      simp

end

end Papers.arxiv_2610_07214
