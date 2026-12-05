module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure

import PaperLib.NumberTheory.SelbergDelange.SatheSelbergLower
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.PadicValNat
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2604_15042.PowerMomentBounds
import Papers.arxiv_2604_15042.PowerTailBounds
import Papers.arxiv_2604_15042.ShiftOneMoment

/-!
# Main Theorems: Uniform `O(log k)` Bounds for `ω(n ± k)` and `Ω(n ± k)`

This module assembles the main results of `main__1_.tex` (v3):
Proposition `\label{prop:mainlargedeviations}` (`prop_mainlargedeviations` and the sharper
`1 / (4 k²)` variant `prop_mainlargedeviations_sharp`), Theorems `\label{thm:mainthm}`
(`main_theorem_plus`) and `\label{thm:mainthm_minus}` (`main_theorem_minus`), their shift-by-2
corollaries (`main_theorem_plus_zero` and `main_theorem_minus_zero`), the elementary `Ω(n ± k)`
sharpness proposition (`prop_sharpness_cardFactors`), Corollary `\label{cor:826divisor}`
(`cor_826_divisor`), Erdős #248 / Tao–Teräväinen (`erdos_248_tao_teravainen`), the unnumbered
`ω(n - k) ≤ k` corollary (`cor_413_weak`), and the Sathe–Selberg density lower bound
`\label{thm:densitysemiprimes}` (`density_semiprimes`).

## Main declarations

- `Papers.arxiv_2604_15042.prop_mainlargedeviations_sharp`,
  `Papers.arxiv_2604_15042.prop_mainlargedeviations`: Proposition
  `\label{prop:mainlargedeviations}` for both signs `σ : Bool` under `sieveMeasure σ x A`.
- `Papers.arxiv_2604_15042.main_theorem_plus`,
  `Papers.arxiv_2604_15042.main_theorem_minus`,
  `Papers.arxiv_2604_15042.main_theorem_plus_zero`,
  `Papers.arxiv_2604_15042.main_theorem_minus_zero`: Theorems `\label{thm:mainthm}` and
  `\label{thm:mainthm_minus}` and their shift-by-2 `O(log (k + 2))` corollaries.
- `Papers.arxiv_2604_15042.prop_sharpness_cardFactors`: elementary `(1 - ε) * log k / log 2`
  sharpness lower bound for `Ω(n ± k)`.
- `Papers.arxiv_2604_15042.cor_826_divisor`, `Papers.arxiv_2604_15042.cor_413_weak`,
  `Papers.arxiv_2604_15042.erdos_248_tao_teravainen`: polynomial divisor bound, weak Erdős
  #413 corollary, and linear `O(k)` Tao–Teräväinen bound.
- `Papers.arxiv_2604_15042.density_semiprimes`: Theorem `\label{thm:densitysemiprimes}` for
  `x ≥ X₀(A)` and `1 ≤ k ≤ A * log (log x)`.
- `Papers.arxiv_2604_15042.signedShift_cardFactors_witness_twelve`: non-vacuity arithmetic
  witness.

## Source correspondence

- `main__1_.tex` (v3), Section 1, Section 5, and Section 7:
  - Section 5, Proposition `\label{prop:mainlargedeviations}`: `prop_mainlargedeviations_sharp`,
    `prop_mainlargedeviations`.
  - Section 1, Theorem `\label{thm:mainthm}`: `main_theorem_plus`, `main_theorem_plus_zero`.
  - Section 1, Corollary `\label{cor:826divisor}`: `cor_826_divisor`.
  - Section 1, Conjecture 1 (Erdős #248 / Tao–Teräväinen): `erdos_248_tao_teravainen`.
  - Section 1, Theorem `\label{thm:mainthm_minus}`: `main_theorem_minus`,
    `main_theorem_minus_zero`.
  - Section 1, unnumbered Proposition (`Ω(n ± k) > (1 - ε) * log k / log 2`):
    `prop_sharpness_cardFactors`.
  - Section 1, unnumbered Corollary (`ω(n - k) ≤ k` for `k₀ ≤ k < n`): `cor_413_weak`.
  - Section 7, Theorem `\label{thm:densitysemiprimes}`: `density_semiprimes`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

/-! ### 1. Deterministic Multiplicative and Divisor Helpers -/

section DetHelpers

private lemma cardDistinctFactors_le_cardFactors_nat (m : ℕ) :
    ArithmeticFunction.cardDistinctFactors m ≤ ArithmeticFunction.cardFactors m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦
      Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).1 hm0
        (Nat.mem_primeFactors.mp hp).2.1

private lemma two_pow_cardFactors_le (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ^ ArithmeticFunction.cardFactors m ≤ (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ by push_cast; rfl
  rw [hm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  exact pow_le_pow_left₀ (by norm_num) hp2 _

private lemma cardFactors_le_two_mul_log {m : ℕ} (hm : 1 ≤ m) :
    (ArithmeticFunction.cardFactors m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow := Real.log_le_log (by positivity) (two_pow_cardFactors_le m hm)
  rw [Real.log_pow] at hpow
  nlinarith

private lemma card_divisors_le_two_pow_cardFactors {m : ℕ} (hm : 1 ≤ m) :
    (m.divisors.card : ℝ) ≤ (2 : ℝ) ^ ArithmeticFunction.cardFactors m := by
  have hm0 : m ≠ 0 := by omega
  have hcard := Nat.card_divisors hm0
  have hpow : (m.divisors.card : ℕ) ≤ 2 ^ ArithmeticFunction.cardFactors m := by
    rw [hcard, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun p _ ↦ ?_
    exact Nat.succ_le_of_lt Nat.lt_two_pow_self
  exact_mod_cast hpow

private lemma prod_filter_primeFactors_dvd {P : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hP : P ⊆ m.primeFactors) :
    (∏ p ∈ P, p ^ m.factorization p) ∣ m := by
  have hm0 : m ≠ 0 := by omega
  calc ∏ p ∈ P, p ^ m.factorization p
      ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p ^ m.factorization p) hP
    _ = m := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self hm0

private lemma sum_factorization_rpow_gt_le {P : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hP : P ⊆ m.primeFactors) {L : ℝ} (hL1 : 1 < L) (hPL : ∀ p ∈ P, L < (p : ℝ))
    {R : ℝ} (hmR : (m : ℝ) ≤ R) :
    ((∑ p ∈ P, m.factorization p : ℕ) : ℝ) * Real.log L ≤ Real.log R := by
  have hL0 : 0 < L := zero_lt_one.trans hL1
  have hprod_le : L ^ (∑ p ∈ P, m.factorization p) ≤ (m : ℝ) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have h1 : ∏ p ∈ P, L ^ m.factorization p ≤ ∏ p ∈ P, (p : ℝ) ^ m.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
        pow_le_pow_left₀ hL0.le (hPL p hp).le _
    have h2 : (∏ p ∈ P, (p : ℝ) ^ m.factorization p) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hm (prod_filter_primeFactors_dvd hm hP)
    exact h1.trans h2
  have hlog := Real.log_le_log (by positivity) (hprod_le.trans hmR)
  rwa [Real.log_pow] at hlog

private lemma sum_inv_sq_Icc_two_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  have htele : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 - (M : ℝ)⁻¹ := fun M hM ↦ by
    induction M, hM using Nat.le_induction with
    | base =>
      have hemp : Finset.Icc 2 1 = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]
      norm_num
    | succ r hr ihr =>
      have hsplit : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
      have hineq : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        rw [inv_sub_inv hr_pos.ne' hr1_pos.ne',
          div_le_div_iff₀ (sq_pos_of_pos hr1_pos) (mul_pos hr_pos hr1_pos)]
        nlinarith
      linarith
  cases N with
  | zero =>
    have hemp : Finset.Icc 2 0 = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    norm_num
  | succ M =>
    have h1 := htele (M + 1) (by omega)
    have hpos : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma cardFactors_signedShift_det_le {x A : ℝ} (hx16 : 16 ≤ x) (hA : 1 ≤ A)
    (hw2 : 2 ≤ wParam x)
    (hsum_inv : ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ KPlusParam x →
      ∑ p ∈ (Finset.Icc 1 ⌊TParam x A k⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A k < (p : ℝ)),
        (p : ℝ)⁻¹ ≤ 1001 * Real.log k)
    {σ : Bool} {kStar : ℕ} (hk2 : 2 ≤ kStar) (hkPlus : (kStar : ℝ) ≤ KPlusParam x)
    (hk_lt_x : (kStar : ℝ) < x) {n : ℕ} (hnx : x ≤ (n : ℝ)) (hn2x : (n : ℝ) ≤ 2 * x)
    (hp4_n : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n) :
    (ArithmeticFunction.cardFactors (signedShift σ n kStar) : ℝ) ≤
      (1003 + 20 * A) * Real.log kStar +
      (∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) +
      (∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
        ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) +
      (∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0) +
      (∑ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ^ 4 ∣ kStar),
        ((padicValNat p (signedShift σ n kStar) : ℝ) - (padicValNat p kStar : ℝ))) := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_ge : Real.log 2 ≤ Real.log (kStar : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
  have hlogk_pos : 0 < Real.log (kStar : ℝ) := hlog2_pos.trans_le hlogk_ge
  let m : ℕ := signedShift σ n kStar
  have hkn : σ = false → kStar < n := fun _ ↦ by exact_mod_cast hk_lt_x.trans_le hnx
  have hm_pos : 1 ≤ m := signedShift_pos (by exact_mod_cast (by linarith : (0 : ℝ) < n)) hkn
  have hm_ne : m ≠ 0 := by omega
  have hk_ne : kStar ≠ 0 := by omega
  have hm_le_sq : (m : ℝ) ≤ x ^ 2 := by
    have h1 : (m : ℝ) ≤ (n : ℝ) + (kStar : ℝ) := by exact_mod_cast signedShift_le_add σ n kStar
    nlinarith
  let P_tiny : Finset ℕ := m.primeFactors.filter (fun p ↦ (p : ℝ) ≤ wParam x)
  let P_gt : Finset ℕ := m.primeFactors.filter (fun p ↦ wParam x < (p : ℝ))
  have hm_split : m.primeFactors = P_tiny ∪ P_gt := by
    ext p; simp only [P_tiny, P_gt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hp : (p : ℝ) ≤ wParam x then Or.inl ⟨h, hp⟩
      else Or.inr ⟨h, lt_of_not_ge hp⟩, fun h ↦ h.elim And.left And.left⟩
  have hdisj_tg : Disjoint P_tiny P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hcard_split : ArithmeticFunction.cardFactors m =
      (∑ p ∈ P_tiny, m.factorization p) + ∑ p ∈ P_gt, m.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization, hm_split, Finset.sum_union hdisj_tg]
  -- Tiny primes `p ≤ w(x)`
  let Q : Finset ℕ := (Finset.Icc 1 ⌊wParam x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ^ 4 ∣ kStar)
  have htiny_bd : ((∑ p ∈ P_tiny, m.factorization p : ℕ) : ℝ) ≤
      2 * Real.log kStar +
      ∑ p ∈ Q, ((padicValNat p m : ℝ) - (padicValNat p kStar : ℝ)) := by
    have hQ_sub : Q ⊆ P_tiny := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr, hp4_k⟩
      have hpw : (p : ℝ) ≤ wParam x :=
        (Nat.le_floor_iff hw0).mp (Finset.mem_Icc.mp hpI).2
      have hp4_m : p ^ 4 ∣ m :=
        (pow_dvd_signedShift_iff (hp4_n p hp_pr hpw) le_rfl hkn).mpr hp4_k
      have hp_m : p ∣ m := (dvd_pow_self p (by norm_num)).trans hp4_m
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_m, hm_ne⟩, hpw⟩
    have hfac_eq_of_not_dvd : ∀ p ∈ P_tiny, ¬ p ^ 4 ∣ kStar →
        m.factorization p = kStar.factorization p := fun p hp hndvd ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_m, hpw⟩
      have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp_m).1
      have hp4_np : p ^ 4 ∣ n := hp4_n p hp_pr hpw
      have hw3 : kStar.factorization p ≤ 3 := by
        by_contra! hle
        exact hndvd ((hp_pr.pow_dvd_iff_le_factorization hk_ne).mpr (by omega))
      have hv3 : m.factorization p ≤ 3 := by
        by_contra! hle
        have hp4_m : p ^ 4 ∣ m := (hp_pr.pow_dvd_iff_le_factorization hm_ne).mpr (by omega)
        exact hndvd ((pow_dvd_signedShift_iff hp4_np le_rfl hkn).mp hp4_m)
      have hvw : m.factorization p ≤ kStar.factorization p := by
        have h1 : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
        have h2 : p ^ m.factorization p ∣ kStar :=
          (pow_dvd_signedShift_iff hp4_np (by omega) hkn).mp h1
        exact (hp_pr.pow_dvd_iff_le_factorization hk_ne).mp h2
      have hwv : kStar.factorization p ≤ m.factorization p := by
        have h1 : p ^ kStar.factorization p ∣ kStar := Nat.ordProj_dvd kStar p
        have h2 : p ^ kStar.factorization p ∣ m :=
          (pow_dvd_signedShift_iff hp4_np (by omega) hkn).mpr h1
        exact (hp_pr.pow_dvd_iff_le_factorization hm_ne).mp h2
      omega
    have hpt_tiny : ∀ p ∈ P_tiny, (m.factorization p : ℝ) =
        (kStar.factorization p : ℝ) +
          if p ∈ Q then ((padicValNat p m : ℝ) - (padicValNat p kStar : ℝ)) else 0 :=
      fun p hp ↦ by
        by_cases hpQ : p ∈ Q
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpQ h]
          have hp_pr : p.Prime := (Finset.mem_filter.mp hpQ).2.1
          have hm_val : m.factorization p = padicValNat p m := by
            rw [Nat.factorization_def m hp_pr, Nat.padicValNat_def]
          have hk_val : kStar.factorization p = padicValNat p kStar := by
            rw [Nat.factorization_def kStar hp_pr, Nat.padicValNat_def]
          rw [hm_val, hk_val]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpQ, add_zero]
          rcases Finset.mem_filter.mp hp with ⟨hp_m, hpw⟩
          have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp_m).1
          have hndvd : ¬ p ^ 4 ∣ kStar := fun hdvd ↦ hpQ (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, (Nat.le_floor_iff hw0).mpr hpw⟩, hp_pr, hdvd⟩)
          exact_mod_cast hfac_eq_of_not_dvd p hp hndvd
    have hsum_cast : ((∑ p ∈ P_tiny, m.factorization p : ℕ) : ℝ) =
        (∑ p ∈ P_tiny, (kStar.factorization p : ℝ)) +
          ∑ p ∈ Q, ((padicValNat p m : ℝ) - (padicValNat p kStar : ℝ)) := by
      push_cast
      rw [Finset.sum_congr rfl hpt_tiny, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hQ_sub]
    have htiny_k : ∑ p ∈ P_tiny, kStar.factorization p ≤ ArithmeticFunction.cardFactors kStar := by
      rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
        Nat.support_factorization]
      calc ∑ p ∈ P_tiny, kStar.factorization p
          ≤ ∑ p ∈ P_tiny ∪ kStar.primeFactors, kStar.factorization p :=
            Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = ∑ p ∈ kStar.primeFactors, kStar.factorization p := by
            refine (Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ ?_).symm
            exact Finsupp.notMem_support_iff.mp (Nat.support_factorization kStar ▸ hp)
    have htiny_kR : ∑ p ∈ P_tiny, (kStar.factorization p : ℝ) ≤ 2 * Real.log kStar := by
      have h1 : ∑ p ∈ P_tiny, (kStar.factorization p : ℝ) ≤
          (ArithmeticFunction.cardFactors kStar : ℝ) := by
        exact_mod_cast htiny_k
      exact h1.trans (cardFactors_le_two_mul_log (by omega : 1 ≤ kStar))
    linarith
  -- Primes `p > w(x)` split at `T(x, A, kStar)`
  let P_med : Finset ℕ := P_gt.filter (fun p ↦ (p : ℝ) ≤ TParam x A kStar)
  let P_vlarge : Finset ℕ := P_gt.filter (fun p ↦ TParam x A kStar < (p : ℝ))
  have hPgt_eq : P_gt = P_med ∪ P_vlarge := by
    ext p; simp only [P_med, P_vlarge, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hT : (p : ℝ) ≤ TParam x A kStar then Or.inl ⟨h, hT⟩
      else Or.inr ⟨h, lt_of_not_ge hT⟩, fun h ↦ h.elim And.left And.left⟩
  have hdisj_mv : Disjoint P_med P_vlarge :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hPgt_sum_eq : ∑ p ∈ P_gt, m.factorization p =
      (∑ p ∈ P_med, m.factorization p) + ∑ p ∈ P_vlarge, m.factorization p := by
    rw [hPgt_eq, Finset.sum_union hdisj_mv]
  have hP_med_bd : ((∑ p ∈ P_med, m.factorization p : ℕ) : ℝ) ≤
      1001 * Real.log kStar +
      (∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        if p ∣ m then (1 : ℝ) else 0) +
      (∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
        ((if p ∣ m then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) +
      (∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0) := by
    have hpt1 : ∀ p ∈ P_med, m.factorization p = 1 + (m.factorization p - 1) := fun p hp ↦ by
      have hm_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hmem := Nat.mem_primeFactors.mp hm_p
      have hpos := Nat.Prime.factorization_pos_of_dvd hmem.1 hm_ne hmem.2.1
      omega
    have hsum1 : ∑ p ∈ P_med, m.factorization p =
        P_med.card + ∑ p ∈ P_med, (m.factorization p - 1) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpt1
    let S_pow : Finset ℕ := (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
    have hPmed_pow_sub : P_med ⊆ S_pow := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_gt, hpT⟩
      rcases Finset.mem_filter.mp hp_gt with ⟨hp_m, hpw⟩
      have hp_pr := (Nat.mem_primeFactors.mp hp_m).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le,
        (Nat.le_floor_iff (TParam_pos hx0 kStar).le).mpr hpT⟩, hp_pr, hpw⟩
    have hpow_exc : ((∑ p ∈ P_med, (m.factorization p - 1) : ℕ) : ℝ) ≤
        ∑ p ∈ S_pow, ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0 := by
      push_cast
      calc ∑ p ∈ P_med, ((m.factorization p - 1 : ℕ) : ℝ)
          = ∑ p ∈ P_med, ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun p hp ↦ by
              have hp_pr := (Finset.mem_filter.mp (hPmed_pow_sub hp)).2.1
              exact factorization_sub_one_eq_tsum_dvd hm_pos hp_pr
        _ ≤ ∑ p ∈ S_pow, ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hPmed_pow_sub fun _ _ _ ↦
              tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    let P_med₁ : Finset ℕ := P_med.filter (fun p ↦ (p : ℝ) ≤ RParam x A kStar)
    let P_med₂ : Finset ℕ := P_med.filter (fun p ↦ RParam x A kStar < (p : ℝ))
    have hPmed_part : P_med = P_med₁ ∪ P_med₂ := by
      ext p; simp only [P_med₁, P_med₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ if hp : (p : ℝ) ≤ RParam x A kStar then Or.inl ⟨h, hp⟩
        else Or.inr ⟨h, lt_of_not_ge hp⟩, fun h ↦ h.elim And.left And.left⟩
    have hPmed_disj : Disjoint P_med₁ P_med₂ :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hcard_split1 : P_med.card = P_med₁.card + P_med₂.card := by
      rw [hPmed_part, Finset.card_union_of_disjoint hPmed_disj]
    let S_med : Finset ℕ := (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
    let S_large : Finset ℕ := (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ))
    have hSmed_sub : P_med₁ ⊆ S_med := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp1, hpR⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1 with ⟨hp_m, hpw⟩
      have hp_pr := (Nat.mem_primeFactors.mp hp_m).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le,
        (Nat.le_floor_iff (RParam_pos (by linarith) kStar).le).mpr hpR⟩, hp_pr, hpw⟩
    have hSlarge_sub : P_med₂ ⊆ S_large := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp1, hpR⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hp_gt, hpT⟩
      have hp_m := (Finset.mem_filter.mp hp_gt).1
      have hp_pr := (Nat.mem_primeFactors.mp hp_m).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le,
        (Nat.le_floor_iff (TParam_pos hx0 kStar).le).mpr hpT⟩, hp_pr, hpR⟩
    have hPm1_le : (P_med₁.card : ℝ) ≤ ∑ p ∈ S_med, if p ∣ m then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones]; push_cast
      calc ∑ p ∈ P_med₁, (1 : ℝ)
          = ∑ p ∈ P_med₁, if p ∣ m then (1 : ℝ) else 0 := Finset.sum_congr rfl fun p hp ↦ by
            have hm_p := (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_filter.mp hp).1).1).1
            exact (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mem_primeFactors.mp hm_p).2.1 h).symm
        _ ≤ ∑ p ∈ S_med, if p ∣ m then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hSmed_sub fun _ _ _ ↦ by split_ifs <;> positivity
    have hPm2_le : (P_med₂.card : ℝ) ≤
        (∑ p ∈ S_large, ((if p ∣ m then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) + 1001 * Real.log kStar := by
      have h1 : (P_med₂.card : ℝ) ≤ ∑ p ∈ S_large, if p ∣ m then (1 : ℝ) else 0 := by
        rw [Finset.card_eq_sum_ones]; push_cast
        calc ∑ p ∈ P_med₂, (1 : ℝ)
            = ∑ p ∈ P_med₂, if p ∣ m then (1 : ℝ) else 0 := Finset.sum_congr rfl fun p hp ↦ by
              have hm_p := (Finset.mem_filter.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp hp).1).1).1
              exact (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mem_primeFactors.mp hm_p).2.1 h).symm
          _ ≤ ∑ p ∈ S_large, if p ∣ m then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hSlarge_sub
                fun _ _ _ ↦ by split_ifs <;> positivity
      have h2 : ∑ p ∈ S_large, (if p ∣ m then (1 : ℝ) else 0) =
          (∑ p ∈ S_large, ((if p ∣ m then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) +
            ∑ p ∈ S_large, (p : ℝ)⁻¹ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3 := hsum_inv kStar hk2 hkPlus
      linarith
    rw [hsum1, hcard_split1, Nat.cast_add, Nat.cast_add]
    linarith
  have hP_vlarge_bd : ((∑ p ∈ P_vlarge, m.factorization p : ℕ) : ℝ) ≤ 20 * A * Real.log kStar := by
    have hP_sub : P_vlarge ⊆ m.primeFactors :=
      fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hT_gt1 : 1 < TParam x A kStar := by
      rw [TParam_def]
      exact Real.one_lt_rpow (by linarith) (by positivity)
    have hlog_rpow := sum_factorization_rpow_gt_le hm_pos hP_sub hT_gt1
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) hm_le_sq
    have hlogT : Real.log (TParam x A kStar) = Real.log x / (10 * A * Real.log kStar) := by
      rw [TParam_def, Real.log_rpow hx0]; ring
    have hlog_sq : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
    rw [hlogT, hlog_sq] at hlog_rpow
    have hmul := mul_le_mul_of_nonneg_right hlog_rpow
      (by positivity : 0 ≤ 10 * A * Real.log kStar / Real.log x)
    have hlhs : ((∑ p ∈ P_vlarge, m.factorization p : ℕ) : ℝ) *
        (Real.log x / (10 * A * Real.log kStar)) * (10 * A * Real.log kStar / Real.log x) =
        ((∑ p ∈ P_vlarge, m.factorization p : ℕ) : ℝ) := by
      field_simp [hlogx_pos.ne', hlogk_pos.ne', (by linarith : A ≠ 0)]
    have hrhs : (2 * Real.log x) * (10 * A * Real.log kStar / Real.log x) =
        20 * A * Real.log kStar := by
      field_simp [hlogx_pos.ne']
      ring
    linarith
  have hcard_cast : (ArithmeticFunction.cardFactors m : ℝ) =
      ((∑ p ∈ P_tiny, m.factorization p : ℕ) : ℝ) +
        ((∑ p ∈ P_med, m.factorization p : ℕ) : ℝ) +
        ((∑ p ∈ P_vlarge, m.factorization p : ℕ) : ℝ) := by
    rw [hcard_split, hPgt_sum_eq]; push_cast; ring
  change (ArithmeticFunction.cardFactors m : ℝ) ≤ _
  linarith

end DetHelpers

/-! ### 2. Main Large-Deviation Proposition (`prop:mainlargedeviations`) -/

section MainLargeDeviations

/-- Sharp form of Proposition `\label{prop:mainlargedeviations}`: there exist `A ≥ 1` and `C₀ > 0`
such that for all `C ≥ C₀` and all sufficiently large `x`, for both signs `σ : Bool` and every
integer `2 ≤ k ≤ K₊(x)`, `sieveMeasure σ x A` concentrates on `[x, 2x]` and
`(sieveMeasure σ x A).real {n | C * log k < Ω(signedShift σ n k)} ≤ 1 / (4 * k^2)`. -/
theorem prop_mainlargedeviations_sharp :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ σ : Bool,
        sieveMeasure σ x A {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x} = 1 ∧
        ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ KPlusParam x →
          (sieveMeasure σ x A).real
              {n : ℕ | C * Real.log k <
                (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ)} ≤
            1 / (4 * (k : ℝ) ^ 2) := by
  obtain ⟨K_impl, hK_pos, hld⟩ := eventually_prop_largedeviations
  let C₂ : ℝ := max 16 (50 * K_impl)
  have hC₂ : 16 ≤ C₂ := le_max_left _ _
  have hK_div_le : ∀ k : ℕ, 2 ≤ k → K_impl / (C₂ * (k : ℝ) ^ 2) ≤ 1 / (50 * (k : ℝ) ^ 2) := by
    intro k hk2
    have h50K : 50 * K_impl ≤ C₂ := le_max_right _ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity]
  obtain ⟨A, hA334, C₁₀, hC₁₀, hld_ev⟩ := hld hC₂
  have hA1 : 1 ≤ A := by linarith
  let C₀ : ℝ := 1003 + 20 * A + 4 * C₁₀
  refine ⟨A, hA1, C₀, by positivity, fun {C} hC ↦ ?_⟩
  have hx_lt : ∀ᶠ x : ℝ in atTop, KPlusParam x < x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    rw [KPlusParam_def]
    calc x ^ (1 / 100 : ℝ)
        < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have h2_le_KPlus : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ KPlusParam x := by
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ 100)] with x hx2
    rw [KPlusParam_def]
    have h1 : ((2 : ℝ) ^ 100) ^ (1 / 100 : ℝ) = (2 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 100, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ)
        = ((2 : ℝ) ^ 100) ^ (1 / 100 : ℝ) := h1.symm
      _ ≤ x ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hx2 (by norm_num)
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_two_le_wParam,
    eventually_sum_inv_primes_RParam_TParam_le hA1, hx_lt, h2_le_KPlus, hld_ev le_rfl] with
    x hx16 hw2 hsum_inv hK_lt h2K hprop σ
  refine ⟨?_, fun k hk2 hkPlus ↦ ?_⟩
  · have h1 := (hprop σ 2 le_rfl h2K).1
    have hsub : {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n} ⊆
        {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x} := fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩
    exact le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
      (h1.symm.trans_le (measure_mono hsub))
  · let S_supp : Set ℕ := {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n}
    obtain ⟨hS_supp, hP_med, hP_large, hP_medpw, hP_tiny⟩ := hprop σ k hk2 hkPlus
    let E_main : Set ℕ :=
      {n : ℕ | C * Real.log k < (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ)}
    let E₁ : Set ℕ := {n : ℕ | C₁₀ * Real.log k ≤
      ∑ p ∈ (Finset.Icc 1 ⌊RParam x A k⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        if p ∣ signedShift σ n k then (1 : ℝ) else 0}
    let E₂ : Set ℕ := {n : ℕ | C₁₀ * Real.log k ≤
      ∑ p ∈ (Finset.Icc 1 ⌊TParam x A k⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A k < (p : ℝ)),
        ((if p ∣ signedShift σ n k then (1 : ℝ) else 0) - (p : ℝ)⁻¹)}
    let E₃ : Set ℕ := {n : ℕ | C₁₀ * Real.log k ≤
      ∑ p ∈ (Finset.Icc 1 ⌊TParam x A k⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ signedShift σ n k then (1 : ℝ) else 0}
    let E₄ : Set ℕ := {n : ℕ | C₁₀ * Real.log k ≤
      ∑ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ^ 4 ∣ k),
        ((padicValNat p (signedShift σ n k) : ℝ) - (padicValNat p k : ℝ))}
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hsub : ∀ n ∈ S_supp, n ∈ E_main → n ∈ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
      intro n ⟨hnx, hn2x, hp4_n⟩ hn_main
      by_contra hnot
      simp only [Set.mem_union, not_or, E₁, E₂, E₃, E₄, Set.mem_ofPred_eq, not_le] at hnot
      rcases hnot with ⟨h1, h2, h3, h4⟩
      have hdet := cardFactors_signedShift_det_le hx16 hA1 hw2 hsum_inv (σ := σ)
        hk2 hkPlus (hkPlus.trans_lt hK_lt) hnx hn2x hp4_n
      have hC_log : C₀ * Real.log k ≤ C * Real.log k := mul_le_mul_of_nonneg_right hC hlogk_nn
      dsimp only [E_main, Set.mem_ofPred_eq] at hn_main
      dsimp only [C₀] at hC_log
      linarith
    have hle_union := sieveMeasure_real_le_of_support_subset hS_supp hsub
    have hunion : (sieveMeasure σ x A).real (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) ≤
        (sieveMeasure σ x A).real E₁ + (sieveMeasure σ x A).real E₂ +
          (sieveMeasure σ x A).real E₃ + (sieveMeasure σ x A).real E₄ := by
      have u1 := measureReal_union_le (μ := sieveMeasure σ x A) E₁ (E₂ ∪ (E₃ ∪ E₄))
      have u2 := measureReal_union_le (μ := sieveMeasure σ x A) E₂ (E₃ ∪ E₄)
      have u3 := measureReal_union_le (μ := sieveMeasure σ x A) E₃ E₄
      linarith
    have h1_bd : (sieveMeasure σ x A).real E₁ ≤ 1 / (50 * (k : ℝ) ^ 2) :=
      hP_med.trans (hK_div_le k hk2)
    have h2_bd : (sieveMeasure σ x A).real E₂ ≤ 1 / (50 * (k : ℝ) ^ 2) :=
      hP_large.trans (hK_div_le k hk2)
    have h3_bd : (sieveMeasure σ x A).real E₃ ≤ 1 / (50 * (k : ℝ) ^ 2) :=
      hP_medpw.trans (hK_div_le k hk2)
    have hpi3 : (18 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4_bd : (sieveMeasure σ x A).real E₄ ≤ 1 / (6 * (k : ℝ) ^ 2) := by
      have hle_six : 3 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) ≤ 1 / (6 * (k : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity]
      exact hP_tiny.trans hle_six
    have hsum_le : 3 * (1 / (50 * (k : ℝ) ^ 2)) + 1 / (6 * (k : ℝ) ^ 2) ≤
        1 / (4 * (k : ℝ) ^ 2) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      calc 3 * (1 / (50 * (k : ℝ) ^ 2)) + 1 / (6 * (k : ℝ) ^ 2)
          = (17 / 75 : ℝ) / (k : ℝ) ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) hk_pos.le
        _ = 1 / (4 * (k : ℝ) ^ 2) := by ring
    linarith

/-- Proposition `\label{prop:mainlargedeviations}`: there exist `A ≥ 1` and `C₀ > 0` such that
for every `C ≥ C₀` and all sufficiently large `x`, for both signs `σ : Bool` and every integer
`2 ≤ k ≤ K₊(x)`,
`(sieveMeasure σ x A).real {n | C * log k < Ω(signedShift σ n k)} < 6 / (π^2 * k^2)`. -/
theorem prop_mainlargedeviations :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ σ : Bool,
        sieveMeasure σ x A {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x} = 1 ∧
        ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ KPlusParam x →
          (sieveMeasure σ x A).real
              {n : ℕ | C * Real.log k <
                (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ)} <
            6 / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
  obtain ⟨A, hA1, C₀, hC₀, hsharp⟩ := prop_mainlargedeviations_sharp
  refine ⟨A, hA1, C₀, hC₀, fun {C} hC ↦ ?_⟩
  filter_upwards [hsharp hC] with x hx σ
  refine ⟨(hx σ).1, fun k hk2 hkPlus ↦ ?_⟩
  have hle := (hx σ).2 k hk2 hkPlus
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hstrict : 1 / (4 * (k : ℝ) ^ 2) < 6 / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hle.trans_lt hstrict

end MainLargeDeviations

/-! ### 3. Main Theorems and Corollaries (`thm:mainthm`, `cor:826divisor`, `thm:mainthm_minus`) -/

section MainResults

private lemma eventually_exists_good_sieve_int :
    ∃ B₀ C₀ : ℝ, 1 ≤ B₀ ∧ 0 < C₀ ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ σ : Bool,
      ∃ n : ℕ, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
        (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ) ≤ 4 * B₀ ∧
        ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ KPlusParam x →
          (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ) ≤ C₀ * Real.log k := by
  obtain ⟨A, hA1, C₀, hC₀, hsharp⟩ := prop_mainlargedeviations_sharp
  obtain ⟨B₀, hB₀, hm1⟩ := eventually_expected_cardFactors_one_le hA1
  refine ⟨B₀, C₀, hB₀, hC₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hm1, hsharp le_rfl] with x hx1 hm1_x hsharp_x σ
  have hx0 : 0 ≤ x := by linarith
  let N : ℕ := ⌊KPlusParam x⌋₊
  let E₁ : Set ℕ := {n : ℕ | 4 * B₀ < (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ)}
  let E_k : ℕ → Set ℕ := fun k ↦
    {n : ℕ | C₀ * Real.log k < (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ)}
  let S_supp : Set ℕ := {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x}
  let Bad : Set ℕ := E₁ ∪ ⋃ k ∈ Finset.Icc 2 N, E_k k
  have hE₁_le : (sieveMeasure σ x A).real E₁ ≤ 1 / 4 := by
    have hsub : E₁ ⊆
        {n : ℕ | 4 * B₀ ≤ (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ)} := by
      intro _ hn
      rw [Set.mem_ofPred_eq]
      dsimp only [E₁] at hn
      rw [Set.mem_ofPred_eq] at hn
      exact le_of_lt hn
    have hmark := sieveMeasure_real_ge_le_integral_div (σ := σ) (x := x) (A := A)
      (f := fun n ↦ (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ))
      (by linarith : 0 < 4 * B₀) (fun n ↦ Nat.cast_nonneg _)
    have h1 := measureReal_mono (μ := sieveMeasure σ x A) hsub (measure_ne_top _ _)
    have h2 : (∫ n, (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ)
          ∂(sieveMeasure σ x A)) / (4 * B₀) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hm1_x σ]
    exact h1.trans (hmark.trans h2)
  have hEk_sum : (sieveMeasure σ x A).real (⋃ k ∈ Finset.Icc 2 N, E_k k) ≤ 1 / 4 := by
    have hbi := measureReal_biUnion_finset_le (μ := sieveMeasure σ x A) (Finset.Icc 2 N) E_k
    have hpt : ∀ k ∈ Finset.Icc 2 N,
        (sieveMeasure σ x A).real (E_k k) ≤ 1 / (4 * (k : ℝ) ^ 2) := fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkPlus : (k : ℝ) ≤ KPlusParam x :=
        (Nat.le_floor_iff (KPlusParam_pos (by linarith)).le).mp (Finset.mem_Icc.mp hk).2
      exact (hsharp_x σ).2 k hk2 hkPlus
    have hsum_inv := sum_inv_sq_Icc_two_le_one N
    calc (sieveMeasure σ x A).real (⋃ k ∈ Finset.Icc 2 N, E_k k)
        ≤ ∑ k ∈ Finset.Icc 2 N, (sieveMeasure σ x A).real (E_k k) := hbi
      _ ≤ ∑ k ∈ Finset.Icc 2 N, 1 / (4 * (k : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
      _ = 1 / 4 := mul_one _
  have hBad_lt : (sieveMeasure σ x A).real Bad < 1 := by
    have hu := measureReal_union_le (μ := sieveMeasure σ x A) E₁ (⋃ k ∈ Finset.Icc 2 N, E_k k)
    linarith
  have hS_eq1 : (sieveMeasure σ x A).real S_supp = 1 := by
    dsimp only [S_supp]
    simp [Measure.real, (hsharp_x σ).1]
  have hnot_sub : ¬ S_supp ⊆ Bad := fun hsub ↦ by
    have hle := measureReal_mono (μ := sieveMeasure σ x A) hsub (measure_ne_top _ _)
    linarith
  obtain ⟨n, hnS, hnBad⟩ := Set.not_subset.mp hnot_sub
  refine ⟨n, hnS.1, hnS.2, ?_, fun k hk2 hkPlus ↦ ?_⟩
  · by_contra! hgt
    exact hnBad (Or.inl hgt)
  · by_contra! hgt
    have hkN : k ∈ Finset.Icc 2 N :=
      Finset.mem_Icc.mpr ⟨hk2, (Nat.le_floor_iff (KPlusParam_pos (by linarith)).le).mpr hkPlus⟩
    exact hnBad (Or.inr (Set.mem_biUnion hkN hgt))

private lemma cardFactors_large_shift_le {σ : Bool} {x : ℝ} (hx4 : 4 ≤ x) {n k : ℕ}
    (hn2x : (n : ℝ) ≤ 2 * x) (hk_gt : KPlusParam x < (k : ℝ))
    (hkn : σ = false → k < n) (hk2 : 2 ≤ k) :
    (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ) ≤ 400 * Real.log k := by
  have hx0 : 0 < x := by linarith
  have hk_real2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hk100 : x ≤ (k : ℝ) ^ 100 := by
    have h1 := pow_le_pow_left₀ (KPlusParam_pos hx0).le hk_gt.le 100
    have h2 : (KPlusParam x) ^ 100 = x := by
      rw [KPlusParam_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have hm_pos : 1 ≤ signedShift σ n k := by
    cases σ
    · simp only [signedShift_false]; have := hkn rfl; omega
    · simp only [signedShift_true]; omega
  have hm_le : (signedShift σ n k : ℝ) ≤ (k : ℝ) ^ 200 := by
    cases σ
    · simp only [signedShift_false]
      have h1 : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
      have hx2 : 2 * x ≤ x ^ 2 := by nlinarith
      have hpow : x ^ 2 ≤ ((k : ℝ) ^ 100) ^ 2 := pow_le_pow_left₀ hx0.le hk100 2
      have h200 : ((k : ℝ) ^ 100) ^ 2 = (k : ℝ) ^ 200 := by ring
      linarith
    · simp only [signedShift_true]
      push_cast
      by_cases hk2x : (k : ℝ) ≤ 2 * x
      · have hx4_sq : 4 * x ≤ x ^ 2 := by nlinarith
        have hpow : x ^ 2 ≤ ((k : ℝ) ^ 100) ^ 2 := pow_le_pow_left₀ hx0.le hk100 2
        have h200 : ((k : ℝ) ^ 100) ^ 2 = (k : ℝ) ^ 200 := by ring
        linarith
      · have hk_gt_2x : 2 * x < (k : ℝ) := lt_of_not_ge hk2x
        have h2k : 2 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have h2_200 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 200 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
  have hlog2 := cardFactors_le_two_mul_log hm_pos
  have hlog_bd : Real.log (signedShift σ n k : ℝ) ≤ 200 * Real.log k := by
    have hm_posR : (0 : ℝ) < (signedShift σ n k : ℝ) := by exact_mod_cast hm_pos
    calc Real.log (signedShift σ n k : ℝ)
        ≤ Real.log ((k : ℝ) ^ 200) := Real.log_le_log hm_posR hm_le
      _ = 200 * Real.log k := by rw [Real.log_pow]; push_cast; ring
  linarith

private lemma exists_good_sieve_int_all_shifts :
    ∃ B₀ C₀ : ℝ, 1 ≤ B₀ ∧ 0 < C₀ ∧ ∀ (σ : Bool) (N : ℕ),
      ∃ n : ℕ, N < n ∧
        (ArithmeticFunction.cardFactors (signedShift σ n 1) : ℝ) ≤ 4 * B₀ ∧
        ∀ k : ℕ, 2 ≤ k → (σ = false → k < n) →
          (ArithmeticFunction.cardFactors (signedShift σ n k) : ℝ) ≤ max C₀ 400 * Real.log k := by
  obtain ⟨B₀, C₀, hB₀, hC₀, hev⟩ := eventually_exists_good_sieve_int
  refine ⟨B₀, C₀, hB₀, hC₀, fun σ N ↦ ?_⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  let x : ℝ := max (max X₀ 4) ((N : ℝ) + 1)
  have hxX₀ : X₀ ≤ x := (le_max_left X₀ 4).trans (le_max_left _ _)
  have hx4 : 4 ≤ x := (le_max_right X₀ 4).trans (le_max_left _ _)
  have hxN : (N : ℝ) + 1 ≤ x := le_max_right _ _
  obtain ⟨n, hnx, hn2x, h1_bd, hk_good⟩ := hX₀ x hxX₀ σ
  refine ⟨n, by exact_mod_cast (by linarith : (N : ℝ) < (n : ℝ)), h1_bd, fun k hk2 hkn ↦ ?_⟩
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  by_cases hkPlus : (k : ℝ) ≤ KPlusParam x
  · exact (hk_good k hk2 hkPlus).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogk_nn)
  · exact (cardFactors_large_shift_le hx4 hn2x (lt_of_not_ge hkPlus) hkn hk2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogk_nn)

/-- Theorem `\label{thm:mainthm}`: there exists a constant `C > 0` such that for infinitely many
positive integers `n`, `ω(n + k) ≤ Ω(n + k) ≤ C * log k` for every integer `k ≥ 2`. -/
theorem main_theorem_plus :
    ∃ C : ℝ, 0 < C ∧
      {n : ℕ | ∀ k : ℕ, 2 ≤ k →
        ArithmeticFunction.cardDistinctFactors (n + k) ≤ ArithmeticFunction.cardFactors (n + k) ∧
        (ArithmeticFunction.cardFactors (n + k) : ℝ) ≤ C * Real.log k}.Infinite := by
  obtain ⟨_, C₀, _, _, hall⟩ := exists_good_sieve_int_all_shifts
  refine ⟨max C₀ 400, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨n, hnN, _, hk_bd⟩ := hall true N
  refine ⟨n, fun k hk2 ↦ ⟨cardDistinctFactors_le_cardFactors_nat (n + k), ?_⟩, hnN⟩
  simpa only [signedShift_true] using hk_bd k hk2 (fun h ↦ Bool.noConfusion h)

/-- Shift-by-2 corollary of Theorem `\label{thm:mainthm}` (Section 1): there exists a constant
`C > 0` such that for infinitely many integers `n`, `ω(n + k) ≤ Ω(n + k) ≤ C * log (k + 2)`
for every integer `k ≥ 0`. -/
theorem main_theorem_plus_zero :
    ∃ C : ℝ, 0 < C ∧
      {n : ℕ | ∀ k : ℕ,
        ArithmeticFunction.cardDistinctFactors (n + k) ≤ ArithmeticFunction.cardFactors (n + k) ∧
        (ArithmeticFunction.cardFactors (n + k) : ℝ) ≤ C * Real.log (k + 2)}.Infinite := by
  obtain ⟨C, hC, hinf⟩ := main_theorem_plus
  refine ⟨C, hC, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨m, hm, hmN⟩ := hinf.exists_gt N
  refine ⟨m + 2, fun k ↦ ?_, by omega⟩
  have hk2 : 2 ≤ k + 2 := by omega
  have hadd : m + 2 + k = m + (k + 2) := by omega
  rw [hadd]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hm (k + 2) hk2

/-- Corollary `\label{cor:826divisor}`: there exist constants `C > 0` and `K > 0` such that
infinitely many `n` satisfy `τ(n + k) ≤ K * k^C` for every integer `k ≥ 1`. -/
theorem cor_826_divisor :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
      {n : ℕ | ∀ k : ℕ, 1 ≤ k →
        ((n + k).divisors.card : ℝ) ≤ K * (k : ℝ) ^ C}.Infinite := by
  obtain ⟨B₀, C₀, _, _, hall⟩ := exists_good_sieve_int_all_shifts
  let C_om : ℝ := max C₀ 400
  let C : ℝ := C_om * Real.log 2
  let K : ℝ := Real.exp (Real.log 2 * (4 * B₀))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hlog2_pos
  have hK_ge1 : 1 ≤ K := Real.one_le_exp (by positivity)
  refine ⟨C, hC_pos, K, Real.exp_pos _, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨n, hnN, h1_bd, hk_bd⟩ := hall true N
  refine ⟨n, fun k hk1 ↦ ?_, hnN⟩
  have hdiv_le : ((n + k).divisors.card : ℝ) ≤ (2 : ℝ) ^ ArithmeticFunction.cardFactors (n + k) :=
    card_divisors_le_two_pow_cardFactors (by omega)
  have h2pow_exp : ∀ t : ℝ, (2 : ℝ) ^ t = Real.exp (Real.log 2 * t) := fun t ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  by_cases hk2 : 2 ≤ k
  · have hOm_le : (ArithmeticFunction.cardFactors (n + k) : ℝ) ≤ C_om * Real.log k := by
      simpa only [signedShift_true] using hk_bd k hk2 (fun h ↦ Bool.noConfusion h)
    have h2_le : (2 : ℝ) ^ ArithmeticFunction.cardFactors (n + k) ≤ (k : ℝ) ^ C := by
      rw [← Real.rpow_natCast (2 : ℝ), h2pow_exp,
        Real.rpow_def_of_pos (by exact_mod_cast hk1 : (0 : ℝ) < (k : ℝ))]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log 2 * (ArithmeticFunction.cardFactors (n + k) : ℝ)
          ≤ Real.log 2 * (C_om * Real.log k) := mul_le_mul_of_nonneg_left hOm_le hlog2_pos.le
        _ = Real.log k * C := by dsimp only [C]; ring
    have hkC_nn : 0 ≤ (k : ℝ) ^ C := by positivity
    calc ((n + k).divisors.card : ℝ)
        ≤ (2 : ℝ) ^ ArithmeticFunction.cardFactors (n + k) := hdiv_le
      _ ≤ (k : ℝ) ^ C := h2_le
      _ ≤ K * (k : ℝ) ^ C := le_mul_of_one_le_left hkC_nn hK_ge1
  · have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    rw [signedShift_true] at h1_bd
    have h2_le : (2 : ℝ) ^ ArithmeticFunction.cardFactors (n + 1) ≤ K * ((1 : ℕ) : ℝ) ^ C := by
      rw [Nat.cast_one, Real.one_rpow, mul_one, ← Real.rpow_natCast (2 : ℝ), h2pow_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1_bd hlog2_pos.le)
    exact hdiv_le.trans h2_le

/-- Erdős Problem #248 (linear `ω(n + k) ≤ Ω(n + k) ≤ C * k` bound of Tao–Teräväinen), deduced
unconditionally from our `O(log k)` bounds: there exists `C > 0` such that infinitely many `n`
satisfy `ω(n + k) ≤ Ω(n + k) ≤ C * k` for all `k ≥ 1`. -/
theorem erdos_248_tao_teravainen :
    ∃ C : ℝ, 0 < C ∧
      {n : ℕ | ∀ k : ℕ, 1 ≤ k →
        ArithmeticFunction.cardDistinctFactors (n + k) ≤ ArithmeticFunction.cardFactors (n + k) ∧
        (ArithmeticFunction.cardFactors (n + k) : ℝ) ≤ C * (k : ℝ)}.Infinite := by
  obtain ⟨B₀, C₀, _, _, hall⟩ := exists_good_sieve_int_all_shifts
  let C : ℝ := max (max C₀ 400) (4 * B₀)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_trans (le_max_right C₀ 400) (le_max_left _ _)),
    Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨n, hnN, h1_bd, hk_bd⟩ := hall true N
  refine ⟨n, fun k hk1 ↦ ⟨cardDistinctFactors_le_cardFactors_nat (n + k), ?_⟩, hnN⟩
  by_cases hk2 : 2 ≤ k
  · have hlogk_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hOm_le : (ArithmeticFunction.cardFactors (n + k) : ℝ) ≤ max C₀ 400 * Real.log k := by
      simpa only [signedShift_true] using hk_bd k hk2 (fun h ↦ Bool.noConfusion h)
    calc (ArithmeticFunction.cardFactors (n + k) : ℝ)
        ≤ max C₀ 400 * Real.log k := hOm_le
      _ ≤ C * Real.log k := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogk_nn
      _ ≤ C * (k : ℝ) := mul_le_mul_of_nonneg_left hlogk_le_k (by positivity)
  · have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    rw [signedShift_true] at h1_bd
    calc (ArithmeticFunction.cardFactors (n + 1) : ℝ)
        ≤ 4 * B₀ := h1_bd
      _ ≤ C := le_max_right _ _
      _ = C * ((1 : ℕ) : ℝ) := by simp

/-- Theorem `\label{thm:mainthm_minus}`: there exists a constant `C > 0` such that for infinitely
many positive integers `n`, `ω(n - k) ≤ Ω(n - k) ≤ C * log k` for every integer `1 < k < n`. -/
theorem main_theorem_minus :
    ∃ C : ℝ, 0 < C ∧
      {n : ℕ | ∀ k : ℕ, 1 < k → k < n →
        ArithmeticFunction.cardDistinctFactors (n - k) ≤ ArithmeticFunction.cardFactors (n - k) ∧
        (ArithmeticFunction.cardFactors (n - k) : ℝ) ≤ C * Real.log k}.Infinite := by
  obtain ⟨_, C₀, _, _, hall⟩ := exists_good_sieve_int_all_shifts
  refine ⟨max C₀ 400, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨n, hnN, _, hk_bd⟩ := hall false N
  refine ⟨n, fun k hk1 hkn ↦ ⟨cardDistinctFactors_le_cardFactors_nat (n - k), ?_⟩, hnN⟩
  simpa only [signedShift_false] using hk_bd k hk1 (fun _ ↦ hkn)

/-- Shift-by-2 corollary of Theorem `\label{thm:mainthm_minus}` (Section 1): there exists a
constant `C > 0` such that for infinitely many integers `n`,
`ω(n - k) ≤ Ω(n - k) ≤ C * log (k + 2)` for every integer `0 ≤ k < n`. -/
theorem main_theorem_minus_zero :
    ∃ C : ℝ, 0 < C ∧
      {n : ℕ | ∀ k : ℕ, k < n →
        ArithmeticFunction.cardDistinctFactors (n - k) ≤ ArithmeticFunction.cardFactors (n - k) ∧
        (ArithmeticFunction.cardFactors (n - k) : ℝ) ≤ C * Real.log (k + 2)}.Infinite := by
  obtain ⟨C, hC, hinf⟩ := main_theorem_minus
  refine ⟨C, hC, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨m, hm, hmN⟩ := hinf.exists_gt (N + 2)
  refine ⟨m - 2, fun k hkn ↦ ?_, by omega⟩
  have hk1 : 1 < k + 2 := by omega
  have hk_lt_m : k + 2 < m := by omega
  have hsub : m - 2 - k = m - (k + 2) := by omega
  rw [hsub]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hm (k + 2) hk1 hk_lt_m

/-- Unnumbered Proposition (Section 1): for every `ε > 0` and all sufficiently large `n : ℕ`,
there exist `kPlus ≥ 2` and `1 < kMinus < n` such that
`Ω(n + kPlus) > (1 - ε) * (log kPlus / log 2)` and
`Ω(n - kMinus) > (1 - ε) * (log kMinus / log 2)`. -/
theorem prop_sharpness_cardFactors :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ kPlus kMinus : ℕ, 2 ≤ kPlus ∧ 1 < kMinus ∧ kMinus < n ∧
        (1 - ε) * (Real.log kPlus / Real.log 2) <
          (ArithmeticFunction.cardFactors (n + kPlus) : ℝ) ∧
        (1 - ε) * (Real.log kMinus / Real.log 2) <
          (ArithmeticFunction.cardFactors (n - kMinus) : ℝ) := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 2)
  let B : ℕ := ⌈2 / ε'⌉₊ + 3
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (B + 1), fun n hn ↦ ?_⟩
  have hm_ge : B + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  let m : ℕ := Nat.log 2 n
  have hm_ge4 : 4 ≤ m := by omega
  have hn_pos : n ≠ 0 := by
    have h16 : 2 ^ 4 ≤ n := (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ B + 1)).trans hn
    omega
  have hm_lo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn_pos
  have hm_hi : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  let a : ℕ := m + 2
  let b : ℕ := m - 1
  let kPlus : ℕ := 2 ^ a - n
  let kMinus : ℕ := n - 2 ^ b
  have h2m_mul : 2 ^ m = 2 * 2 ^ b := by
    have hm1 : m = b + 1 := by omega
    rw [hm1, pow_succ']
  have h2a_gt : 2 * n < 2 ^ a := by
    have ha_eq : 2 ^ a = 2 * 2 ^ (m + 1) := by rw [show a = m + 1 + 1 by omega, pow_succ']
    omega
  have h2a_le : 2 ^ a ≤ 4 * n := by
    have ha_eq : 2 ^ a = 4 * 2 ^ m := by
      rw [show a = m + 2 by rfl, pow_add]
      ring
    omega
  have hkPlus_ge2 : 2 ≤ kPlus := by
    have hn16 : 16 ≤ n := by
      have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge4
      omega
    omega
  have hn_add : n + kPlus = 2 ^ a := by omega
  have hkPlus_lt : kPlus < 2 ^ (a + 1) := by
    have h4n : 4 * n < 2 ^ (a + 1) := by
      have ha1 : 2 ^ (a + 1) = 4 * 2 ^ (m + 1) := by
        rw [show a + 1 = m + 1 + 2 by omega, pow_add]
        ring
      omega
    omega
  have h2b_ge8 : 8 ≤ 2 ^ b := by
    have hb3 : 3 ≤ b := by omega
    exact le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hb3)
  have hkMinus_gt1 : 1 < kMinus := by omega
  have hkMinus_lt_n : kMinus < n := by omega
  have hn_sub : n - kMinus = 2 ^ b := by omega
  have hkMinus_lt : kMinus < 2 ^ (b + 2) := by
    have hb2 : b + 2 = m + 1 := by omega
    rw [hb2]
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_kPlus_nn : 0 ≤ Real.log (kPlus : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ kPlus))) hlog2_pos.le
  have hlog_kMinus_nn : 0 ≤ Real.log (kMinus : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ kMinus))) hlog2_pos.le
  have hlog_kPlus_lt : Real.log (kPlus : ℝ) / Real.log 2 < (a : ℝ) + 1 := by
    have hkPlus_posR : (0 : ℝ) < (kPlus : ℝ) := by exact_mod_cast (by omega : 0 < kPlus)
    have hpowR : (kPlus : ℝ) < (2 : ℝ) ^ (a + 1) := by exact_mod_cast hkPlus_lt
    have hlog := Real.log_lt_log hkPlus_posR hpowR
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    exact (div_lt_iff₀ hlog2_pos).mpr hlog
  have hlog_kMinus_lt : Real.log (kMinus : ℝ) / Real.log 2 < (b : ℝ) + 2 := by
    have hkMinus_posR : (0 : ℝ) < (kMinus : ℝ) := by exact_mod_cast (by omega : 0 < kMinus)
    have hpowR : (kMinus : ℝ) < (2 : ℝ) ^ (b + 2) := by exact_mod_cast hkMinus_lt
    have hlog := Real.log_lt_log hkMinus_posR hpowR
    rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
    exact (div_lt_iff₀ hlog2_pos).mpr hlog
  have hb_gt : 2 / ε' < (b : ℝ) := by
    have h1 : 2 / ε' ≤ (⌈2 / ε'⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈2 / ε'⌉₊ < b := by omega
    have h3 : (⌈2 / ε'⌉₊ : ℝ) < (b : ℝ) := by exact_mod_cast h2
    linarith
  have h2_lt_εb : 2 < ε' * (b : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε'_pos).mp hb_gt
  have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : b ≤ a)
  have h1mε'_pos : 0 < 1 - ε' := by linarith
  have h1mε'_lt1 : 1 - ε' < 1 := by linarith
  have ha_strict : (1 - ε') * ((a : ℝ) + 1) < (a : ℝ) := by
    have h2_lt_εa : 2 < ε' * (a : ℝ) := h2_lt_εb.trans_le (mul_le_mul_of_nonneg_left hba hε'_pos.le)
    nlinarith
  have hb_strict : (1 - ε') * ((b : ℝ) + 2) < (b : ℝ) := by nlinarith
  have hΩ_plus : ArithmeticFunction.cardFactors (n + kPlus) = a := by
    rw [hn_add, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
  have hΩ_minus : ArithmeticFunction.cardFactors (n - kMinus) = b := by
    rw [hn_sub, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
  refine ⟨kPlus, kMinus, hkPlus_ge2, hkMinus_gt1, hkMinus_lt_n, ?_, ?_⟩
  · rw [hΩ_plus]
    have h1 : (1 - ε) * (Real.log (kPlus : ℝ) / Real.log 2) ≤
        (1 - ε') * (Real.log (kPlus : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_kPlus_nn
    have h2 : (1 - ε') * (Real.log (kPlus : ℝ) / Real.log 2) < (1 - ε') * ((a : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hlog_kPlus_lt h1mε'_pos
    exact h1.trans_lt (h2.trans ha_strict)
  · rw [hΩ_minus]
    have h1 : (1 - ε) * (Real.log (kMinus : ℝ) / Real.log 2) ≤
        (1 - ε') * (Real.log (kMinus : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_kMinus_nn
    have h2 : (1 - ε') * (Real.log (kMinus : ℝ) / Real.log 2) < (1 - ε') * ((b : ℝ) + 2) :=
      mul_lt_mul_of_pos_left hlog_kMinus_lt h1mε'_pos
    exact h1.trans_lt (h2.trans hb_strict)

/-- Unnumbered Corollary (Section 1): there exists `k₀ ≥ 2` such that infinitely many `n` satisfy
`ω(n - k) ≤ k` for all integers `k₀ ≤ k < n`. -/
theorem cor_413_weak :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
        ArithmeticFunction.cardDistinctFactors (n - k) ≤ k}.Infinite := by
  obtain ⟨C, hC, hinf⟩ := main_theorem_minus
  let k₀ : ℕ := max 2 ⌈4 * C ^ 2⌉₊
  refine ⟨k₀, le_max_left _ _, hinf.mono fun n hn k hk0 hkn ↦ ?_⟩
  have hk1 : 1 < k := lt_of_lt_of_le (by norm_num) ((le_max_left 2 _).trans hk0)
  obtain ⟨hω, hΩ⟩ := hn k hk1 hkn
  have hk_sq : (2 * C) ^ 2 ≤ (k : ℝ) := by
    have h4 : 4 * C ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans hk0))
    linarith
  have hsqrt_ge : 2 * C ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le hk_sq
  have hlog_le_sqrt : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hlog_s : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    have hsq_eq : (k : ℝ) = (Real.sqrt (k : ℝ)) ^ 2 := (Real.sq_sqrt hk_pos.le).symm
    calc Real.log (k : ℝ)
        = Real.log ((Real.sqrt (k : ℝ)) ^ 2) := by rw [← hsq_eq]
      _ = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * Real.sqrt (k : ℝ) := by linarith
  have hCk_le : C * Real.log (k : ℝ) ≤ (k : ℝ) := by
    calc C * Real.log (k : ℝ)
        ≤ C * (2 * Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_le_sqrt hC.le
      _ = (2 * C) * Real.sqrt (k : ℝ) := by ring
      _ ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      _ = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hω_real : (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) ≤ (k : ℝ) :=
    ((Nat.cast_le (α := ℝ)).mpr hω).trans (hΩ.trans hCk_le)
  exact_mod_cast hω_real

/-- Theorem `\label{thm:densitysemiprimes}` (Tenenbaum II.6): for every `A > 0`, there exist `c > 0`
and `X₀ ≥ 3` such that for all `x ≥ X₀` and `1 ≤ k ≤ A * log (log x)`,
`π_k(x) ≥ c * (x / log x) * (log (log x))^(k - 1) / (k - 1)!`. -/
theorem density_semiprimes {A : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ A * Real.log (Real.log x) →
        c * (x / Real.log x) * (Real.log (Real.log x)) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun m ↦ ArithmeticFunction.cardDistinctFactors m = k)).card : ℝ) := by
  simpa only [← ArithmeticFunction.cardDistinctFactorsCount_def] using
    ArithmeticFunction.exists_satheSelberg_cardDistinctFactorsCount_lower hA

end MainResults

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete arithmetic sanity witness for `signedShift`, `ω`, `Ω`, and `τ` at `n = 12, k = 2`. -/
theorem signedShift_cardFactors_witness_twelve :
    signedShift true 12 2 = 14 ∧ signedShift false 12 2 = 10 ∧
      ArithmeticFunction.cardDistinctFactors 14 = 2 ∧
      ArithmeticFunction.cardFactors 14 = 2 ∧
      (14 : ℕ).divisors.card = 4 := by
  have h14_sf : (14 : ℕ) = 2 * 7 := by norm_num
  have h14_cop : Nat.Coprime 2 7 := by decide
  refine ⟨rfl, rfl, ?_, ?_, by decide⟩
  · rw [h14_sf, ArithmeticFunction.cardDistinctFactors_mul h14_cop,
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardDistinctFactors_apply_prime (by decide : Nat.Prime 7)]
  · rw [h14_sf, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 7)]

end NonVacuity

end Papers.arxiv_2604_15042
