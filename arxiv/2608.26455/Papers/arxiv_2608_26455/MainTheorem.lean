module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, "A Neighboring-Denominator
   Variant of the Erdős--Mahler Conjecture", arXiv:2608.26455,
   https://arxiv.org/abs/2608.26455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_26455.ContinuedFractions
import Papers.arxiv_2608_26455.SmoothEstimates

/-!
# Neighboring-Denominator Variant of the Erdős--Mahler Conjecture

This module formalizes the main theorem and its polynomial-growth and Liouville-number consequences
from Diego Marques, *A Neighboring-Denominator Variant of the Erdős--Mahler Conjecture*
(`arXiv:2608.26455`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_26455.main_theorem`: for any finite set of primes $S$, there exists
  $c = c(S) > 0$ such that whenever $\xi \in \mathbb{R} \setminus \mathbb{Q}$ has $S$-smooth
  convergent products $p_n q_n q_{n+1}$ along an infinite index set $\mathcal{N}$, there exists
  $C = C(\xi, S) > 0$ with $\log q_{n+1} \ge C q_n^c$ and $|q_n \xi - p_n| < \exp(-C q_n^c)$
  for all $n \in \mathcal{N}$ with $n \ge 2$, and $\xi$ is a Liouville number.
- `Papers.arxiv_2608_26455.polynomial_growth_of_smooth_convergents`: quantitative exponential
  lower bound $\log q_{n+1} \ge C q_n^c$ and resulting polynomial growth $q_{n+1} > q_n^m$ along
  $\mathcal{N}$ without requiring $\mathcal{N}$ to be infinite.

## Source correspondence

- `05SET.tex` (`thm:main`, `eq:central-congruence`,
  `eq:logqn-loglogA`, `eq:logA-power`, `eq:quant`, Section 3):
  `Papers.arxiv_2608_26455.main_theorem`,
  `Papers.arxiv_2608_26455.polynomial_growth_of_smooth_convergents`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26455

open Filter

private theorem exists_smooth_convergent_growth (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (ξ : ℝ), Irrational ξ →
      ∀ (𝒩 : Set ℕ),
        (∀ n ∈ 𝒩, ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
          ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈ Nat.factoredNumbers S) →
        ∃ C : ℝ, 0 < C ∧ ∀ n ∈ 𝒩, 2 ≤ n →
          C * ((ξ.convergent n).den : ℝ) ^ c ≤
            Real.log ((ξ.convergent (n + 1)).den : ℝ) := by
  classical
  obtain ⟨C_S, hC_S_pos, A₀, hA₀, hSmoothCong⟩ := smooth_congruence_log_le_nat S hS
  refine ⟨1 / C_S, one_div_pos.mpr hC_S_pos, fun ξ hξ 𝒩 hSmooth => ?_⟩
  set c : ℝ := 1 / C_S
  have hc_pos : 0 < c := one_div_pos.mpr hC_S_pos
  have hlog_littleO : Real.log =o[atTop] fun x : ℝ => x ^ c :=
    isLittleO_log_rpow_atTop hc_pos
  have hlog_ev : ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ (1 / 2 : ℝ) * x ^ c - Real.log (|ξ| + 1) := by
    have hbound := hlog_littleO.bound (by norm_num : (0 : ℝ) < 1 / 4)
    have hrpow_top : Tendsto (fun x : ℝ => x ^ c) atTop atTop := tendsto_rpow_atTop hc_pos
    have hrpow_ev : ∀ᶠ x : ℝ in atTop, 4 * Real.log (|ξ| + 1) ≤ x ^ c :=
      hrpow_top.eventually_ge_atTop _
    filter_upwards [hbound, hrpow_ev, eventually_gt_atTop (1 : ℝ)] with x hx h4 hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hrpow_nn : 0 ≤ x ^ c := Real.rpow_nonneg (zero_le_one.trans hx1.le) c
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hx
    linarith
  have hq_top : Tendsto (fun n => ((ξ.convergent n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hξ)
  have hden_ev : ∀ᶠ n : ℕ in atTop,
      A₀ ≤ (ξ.convergent n).den ∧
      Real.log ((ξ.convergent n).den : ℝ) ≤
        (1 / 2 : ℝ) * ((ξ.convergent n).den : ℝ) ^ c - Real.log (|ξ| + 1) :=
    ((Real.tendsto_den_convergent hξ).eventually_ge_atTop A₀).and
      (hq_top.eventually hlog_ev)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hden_ev
  let N : ℕ := max 2 N₀
  let F : Finset ℕ := (Finset.Ico 2 N).filter (fun n => n ∈ 𝒩)
  let C_fin : ℝ :=
    if hF : F.Nonempty then
      F.inf' hF fun n =>
        Real.log ((ξ.convergent (n + 1)).den : ℝ) / ((ξ.convergent n).den : ℝ) ^ c
    else 1
  have hC_fin_pos : 0 < C_fin := by
    dsimp only [C_fin]
    split_ifs with hF
    · rw [Finset.lt_inf'_iff]
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
      have hq_pos : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by
        exact_mod_cast (ξ.convergent n).pos
      have hq1_ge : 3 ≤ (ξ.convergent (n + 1)).den :=
        three_le_convergent_den_succ_of_two_le hξ hn2
      have hlog_pos : 0 < Real.log ((ξ.convergent (n + 1)).den : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < (ξ.convergent (n + 1)).den))
      exact div_pos hlog_pos (Real.rpow_pos_of_pos hq_pos c)
    · exact zero_lt_one
  refine ⟨min (1 / 2) C_fin, lt_min (by norm_num) hC_fin_pos, fun n hnN hn2 => ?_⟩
  by_cases hn_lt : n < N
  · have hnF : n ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn2, hn_lt⟩, hnN⟩
    have hFne : F.Nonempty := ⟨n, hnF⟩
    have hq_pos : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by
      exact_mod_cast (ξ.convergent n).pos
    have hC_le_fin : min (1 / 2) C_fin ≤ C_fin := min_le_right _ _
    have hfin_le : C_fin ≤
        Real.log ((ξ.convergent (n + 1)).den : ℝ) / ((ξ.convergent n).den : ℝ) ^ c := by
      dsimp only [C_fin]
      rw [dite_eq_left hFne]
      exact Finset.inf'_le _ hnF
    have hdiv := hC_le_fin.trans hfin_le
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hq_pos c)).mp hdiv
  · push Not at hn_lt
    have hnN₀ : N₀ ≤ n := (le_max_right 2 N₀).trans hn_lt
    obtain ⟨hA₀_le_q, hlog_q_le⟩ := hN₀ n hnN₀
    have hprod_smooth := hSmooth n hnN
    set p : ℤ := (ξ.convergent n).num
    set q : ℕ := (ξ.convergent n).den
    set q1 : ℕ := (ξ.convergent (n + 1)).den
    set A : ℕ := p.natAbs * q1
    have hprod_eq :
        (p * (q : ℤ) * (q1 : ℤ)).natAbs = A * q := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      ring
    have hAS : A ∈ Nat.factoredNumbers S :=
      Nat.mem_factoredNumbers_of_dvd hprod_smooth (hprod_eq ▸ dvd_mul_right A q)
    have hqS : q ∈ Nat.factoredNumbers S :=
      Nat.mem_factoredNumbers_of_dvd hprod_smooth (hprod_eq ▸ dvd_mul_left q A)
    have hp_ne : p.natAbs ≠ 0 := by
      have hA_ne : A * q ≠ 0 := hprod_eq ▸ Nat.ne_zero_of_mem_factoredNumbers hprod_smooth
      exact left_ne_zero_of_mul (left_ne_zero_of_mul hA_ne)
    have hp1 : 1 ≤ p.natAbs := Nat.pos_of_ne_zero hp_ne
    have hq_le_q1 : q ≤ q1 := Real.monotone_den_convergent ξ n.le_succ
    have hA₀_le_A : A₀ ≤ A := by
      calc A₀ ≤ q := hA₀_le_q
        _ ≤ q1 := hq_le_q1
        _ = 1 * q1 := (one_mul q1).symm
        _ ≤ p.natAbs * q1 := Nat.mul_le_mul_right q1 hp1
    have hcop_pq : Nat.Coprime p.natAbs q := coprime_convergent_num_den ξ n
    have hcop_qq1 : Nat.Coprime q q1 := coprime_convergent_den_succ hξ n
    have hcop_Aq : Nat.Coprime A q := hcop_pq.mul_left hcop_qq1.symm
    have hdvd_q : (q : ℤ) ∣ (A : ℤ) ^ 2 - 1 := by
      have hdet := convergent_det_eq hξ n
      have hsign : (p : ℤ) ^ 2 = (p.natAbs : ℤ) ^ 2 := (Int.natAbs_sq p).symm
      have hsq : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      have hpq_eq : p * (q1 : ℤ) = (ξ.convergent (n + 1)).num * (q : ℤ) - (-1 : ℤ) ^ n := by
        linarith
      have hA_eq : (A : ℤ) ^ 2 = (p * (q1 : ℤ)) ^ 2 := by
        simp only [A, Nat.cast_mul, mul_pow, ← hsign]
      have hid : (A : ℤ) ^ 2 - 1 =
          (q : ℤ) * ((ξ.convergent (n + 1)).num ^ 2 * (q : ℤ) -
            2 * (-1 : ℤ) ^ n * (ξ.convergent (n + 1)).num) := by
        rw [hA_eq, hpq_eq]
        calc ((ξ.convergent (n + 1)).num * (q : ℤ) - (-1 : ℤ) ^ n) ^ 2 - 1
          _ = (ξ.convergent (n + 1)).num ^ 2 * (q : ℤ) ^ 2 -
                2 * (-1 : ℤ) ^ n * (ξ.convergent (n + 1)).num * (q : ℤ) +
                (((-1 : ℤ) ^ n) ^ 2 - 1) := by ring
          _ = (q : ℤ) * ((ξ.convergent (n + 1)).num ^ 2 * (q : ℤ) -
                2 * (-1 : ℤ) ^ n * (ξ.convergent (n + 1)).num) := by
              rw [hsq, sub_self, add_zero]; ring
      exact ⟨_, hid⟩
    have hlogq_le := hSmoothCong A q hA₀_le_A hcop_Aq hAS hqS hdvd_q
    have hA_ge3 : 3 ≤ A := hA₀.trans hA₀_le_A
    have hlogA_pos : 0 < Real.log (A : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < A))
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (ξ.convergent n).pos
    have hc_logq_le : c * Real.log (q : ℝ) ≤ Real.log (Real.log (A : ℝ)) := by
      have hdiv := (div_le_iff₀ hC_S_pos).mpr (hlogq_le.trans_eq (mul_comm _ _))
      simpa only [c, one_div, inv_mul_eq_div] using hdiv
    have hqc_le_logA : (q : ℝ) ^ c ≤ Real.log (A : ℝ) := by
      rw [Real.rpow_def_of_pos hq_posR, mul_comm (Real.log (q : ℝ)) c,
        ← Real.exp_log hlogA_pos]
      exact Real.exp_le_exp.mpr hc_logq_le
    have hp_posR : (0 : ℝ) < (p.natAbs : ℝ) := by exact_mod_cast hp1
    have hq1_posR : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (ξ.convergent (n + 1)).pos
    have hlogA_eq : Real.log (A : ℝ) = Real.log (p.natAbs : ℝ) + Real.log (q1 : ℝ) := by
      rw [show (A : ℝ) = (p.natAbs : ℝ) * (q1 : ℝ) by exact_mod_cast rfl,
        Real.log_mul hp_posR.ne' hq1_posR.ne']
    have hlogp_le : Real.log (p.natAbs : ℝ) ≤ Real.log (|ξ| + 1) + Real.log (q : ℝ) := by
      have hξ1_pos : 0 < |ξ| + 1 := by positivity
      calc Real.log (p.natAbs : ℝ)
        _ ≤ Real.log ((|ξ| + 1) * (q : ℝ)) :=
            Real.log_le_log hp_posR (convergent_num_natAbs_le hξ n)
        _ = Real.log (|ξ| + 1) + Real.log (q : ℝ) :=
            Real.log_mul hξ1_pos.ne' hq_posR.ne'
    have hhalf_le : (1 / 2 : ℝ) * (q : ℝ) ^ c ≤ Real.log (q1 : ℝ) := by linarith
    have hmin_le : min (1 / 2) C_fin ≤ (1 / 2 : ℝ) := min_le_left _ _
    have hqc_nn : 0 ≤ (q : ℝ) ^ c := Real.rpow_nonneg hq_posR.le c
    exact (mul_le_mul_of_nonneg_right hmin_le hqc_nn).trans hhalf_le

/-- **Main theorem (neighboring-denominator Erdős--Mahler theorem)**: for any finite set `S`
of primes, there exists a constant $c = c(S) > 0$ such that whenever $\xi \in \mathbb{R} \setminus
\mathbb{Q}$ has $S$-smooth convergent products $p_n q_n q_{n+1}$ along an infinite set
$\mathcal{N} \subseteq \mathbb{N}$, there exists $C = C(\xi, S) > 0$ such that for all
$n \in \mathcal{N}$ with $n \ge 2$,
\[
  \log q_{n+1} \ge C q_n^c
  \qquad\text{and}\qquad
  |q_n \xi - p_n| < \exp(-C q_n^c),
\]
and consequently $\xi$ is a Liouville number. -/
theorem main_theorem (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (ξ : ℝ), Irrational ξ →
      ∀ (𝒩 : Set ℕ), 𝒩.Infinite →
        (∀ n ∈ 𝒩, ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
          ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈ Nat.factoredNumbers S) →
        (∃ C : ℝ, 0 < C ∧ ∀ n ∈ 𝒩, 2 ≤ n →
          C * ((ξ.convergent n).den : ℝ) ^ c ≤
            Real.log ((ξ.convergent (n + 1)).den : ℝ) ∧
          |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| <
            Real.exp (-C * ((ξ.convergent n).den : ℝ) ^ c)) ∧
        Liouville ξ := by
  obtain ⟨c, hc_pos, hGrowth⟩ := exists_smooth_convergent_growth S hS
  refine ⟨c, hc_pos, fun ξ hξ 𝒩 hN_inf hSmooth => ?_⟩
  obtain ⟨C, hC_pos, hC_bound⟩ := hGrowth ξ hξ 𝒩 hSmooth
  have hApprox : ∀ n ∈ 𝒩, 2 ≤ n →
      C * ((ξ.convergent n).den : ℝ) ^ c ≤
        Real.log ((ξ.convergent (n + 1)).den : ℝ) ∧
      |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| <
        Real.exp (-C * ((ξ.convergent n).den : ℝ) ^ c) := by
    intro n hnN hn2
    have hlog := hC_bound n hnN hn2
    refine ⟨hlog, ?_⟩
    have hq1_pos : (0 : ℝ) < ((ξ.convergent (n + 1)).den : ℝ) := by
      exact_mod_cast (ξ.convergent (n + 1)).pos
    have hq1_ge : Real.exp (C * ((ξ.convergent n).den : ℝ) ^ c) ≤
        ((ξ.convergent (n + 1)).den : ℝ) := by
      rw [← Real.exp_log hq1_pos]
      exact Real.exp_le_exp.mpr hlog
    have hinv : 1 / ((ξ.convergent (n + 1)).den : ℝ) ≤
        Real.exp (-C * ((ξ.convergent n).den : ℝ) ^ c) := by
      rw [show -C * ((ξ.convergent n).den : ℝ) ^ c =
          -(C * ((ξ.convergent n).den : ℝ) ^ c) by ring,
        Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hq1_ge
    exact (abs_mul_den_sub_num_lt hξ n).trans_le hinv
  refine ⟨⟨C, hC_pos, hApprox⟩, fun m => ?_⟩
  have hlog_littleO : Real.log =o[atTop] fun x : ℝ => x ^ c :=
    isLittleO_log_rpow_atTop hc_pos
  have hpow_ev : ∀ᶠ x : ℝ in atTop, (m : ℝ) * Real.log x ≤ C * x ^ c := by
    by_cases hm : m = 0
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [hm, Nat.cast_zero, zero_mul]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg hx c)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hbound := hlog_littleO.bound (div_pos hC_pos hm_pos)
      filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      have hrpow_nn : 0 ≤ x ^ c := Real.rpow_nonneg (zero_le_one.trans hx1.le) c
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hx
      have hmul := mul_le_mul_of_nonneg_left hx hm_pos.le
      have hrhs : (m : ℝ) * (C / (m : ℝ) * x ^ c) = C * x ^ c := by
        rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
      exact hmul.trans_eq hrhs
  have hq_top : Tendsto (fun n => ((ξ.convergent n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hξ)
  have hev_n : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 2 ≤ (ξ.convergent n).den ∧
      (m : ℝ) * Real.log ((ξ.convergent n).den : ℝ) ≤
        C * ((ξ.convergent n).den : ℝ) ^ c :=
    (eventually_ge_atTop 2).and
      (((Real.tendsto_den_convergent hξ).eventually_ge_atTop 2).and
        (hq_top.eventually hpow_ev))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_n
  obtain ⟨n, hnN, hn_gt⟩ := hN_inf.exists_gt K
  obtain ⟨hn2, hq2, hm_le⟩ := hK n hn_gt.le
  set p : ℤ := (ξ.convergent n).num
  set q : ℕ := (ξ.convergent n).den
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (ξ.convergent n).pos
  have hexp_le : Real.exp (-C * (q : ℝ) ^ c) ≤ 1 / (q : ℝ) ^ m := by
    have hneg : -C * (q : ℝ) ^ c ≤ -(m : ℝ) * Real.log (q : ℝ) := by linarith
    calc Real.exp (-C * (q : ℝ) ^ c)
      _ ≤ Real.exp (-(m : ℝ) * Real.log (q : ℝ)) := Real.exp_le_exp.mpr hneg
      _ = 1 / (q : ℝ) ^ m := by
          rw [show -(m : ℝ) * Real.log (q : ℝ) = -((m : ℝ) * Real.log (q : ℝ)) by ring,
            Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hq_pos m), one_div]
  have hmul_lt := (hApprox n hnN hn2).2.trans_le hexp_le
  have hconv_real : ((p : ℝ) / (q : ℝ)) = (ξ.convergent n : ℝ) := by
    rw [Rat.cast_def]
  have habs_div : |ξ - (p : ℝ) / ((q : ℤ) : ℝ)| = |(q : ℝ) * ξ - (p : ℝ)| / (q : ℝ) := by
    rw [Int.cast_natCast, show (q : ℝ) * ξ - (p : ℝ) = (q : ℝ) * (ξ - (p : ℝ) / (q : ℝ)) by
      field_simp [hq_pos.ne']]
    rw [abs_mul, abs_of_pos hq_pos, mul_div_cancel_left₀ _ hq_pos.ne']
  have hdiv_lt : |ξ - (p : ℝ) / ((q : ℤ) : ℝ)| < 1 / ((q : ℤ) : ℝ) ^ m := by
    rw [habs_div, Int.cast_natCast]
    calc |(q : ℝ) * ξ - (p : ℝ)| / (q : ℝ)
      _ < (1 / (q : ℝ) ^ m) / (q : ℝ) := div_lt_div_of_pos_right hmul_lt hq_pos
      _ ≤ 1 / (q : ℝ) ^ m := div_le_self (by positivity) hq_ge1
  refine ⟨p, (q : ℤ), by exact_mod_cast hq2, ?_, hdiv_lt⟩
  intro heq
  apply hξ.ne_rat (ξ.convergent n)
  rwa [← hconv_real, ← Int.cast_natCast q]

/-- **Quantitative exponential and arbitrary polynomial growth along `𝒩`**: for any finite set
`S` of primes, any irrational $\xi \in \mathbb{R} \setminus \mathbb{Q}$, and any index set
$\mathcal{N} \subseteq \mathbb{N}$ on which the convergent products $p_n q_n q_{n+1}$ are
$S$-smooth, there exist $c > 0$ and $C > 0$ such that $\log q_{n+1} \ge C q_n^c$ for all
$n \in \mathcal{N}$ with $n \ge 2$, and consequently $q_{n+1} > q_n^m$ for every $m \in \mathbb{N}$
and sufficiently large $n \in \mathcal{N}$. -/
theorem polynomial_growth_of_smooth_convergents (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {ξ : ℝ} (hξ : Irrational ξ) {𝒩 : Set ℕ}
    (hSmooth : ∀ n ∈ 𝒩, ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
      ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈ Nat.factoredNumbers S) :
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n ∈ 𝒩, 2 ≤ n →
      C * ((ξ.convergent n).den : ℝ) ^ c ≤ Real.log ((ξ.convergent (n + 1)).den : ℝ)) ∧
    ∀ m : ℕ, ∃ N : ℕ, ∀ n ∈ 𝒩, N ≤ n →
      ((ξ.convergent n).den : ℝ) ^ m < ((ξ.convergent (n + 1)).den : ℝ) := by
  obtain ⟨c, hc_pos, hGrowth⟩ := exists_smooth_convergent_growth S hS
  obtain ⟨C, hC_pos, hC_bound⟩ := hGrowth ξ hξ 𝒩 hSmooth
  refine ⟨⟨c, hc_pos, C, hC_pos, hC_bound⟩, fun m => ?_⟩
  have hlog_littleO : Real.log =o[atTop] fun x : ℝ => x ^ c :=
    isLittleO_log_rpow_atTop hc_pos
  have hpow_ev : ∀ᶠ x : ℝ in atTop, (m : ℝ) * Real.log x < C * x ^ c := by
    have hm_le : (m : ℝ) < (m + 1 : ℝ) := lt_add_one (m : ℝ)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hbound := hlog_littleO.bound (div_pos hC_pos hm1_pos)
    filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hrpow_nn : 0 ≤ x ^ c := Real.rpow_nonneg (zero_le_one.trans hx1.le) c
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hrpow_nn] at hx
    have h1 : (m : ℝ) * Real.log x < (m + 1 : ℝ) * Real.log x :=
      mul_lt_mul_of_pos_right hm_le hlog_pos
    have h2 : (m + 1 : ℝ) * Real.log x ≤ C * x ^ c := by
      have hmul := mul_le_mul_of_nonneg_left hx hm1_pos.le
      have hrhs : (m + 1 : ℝ) * (C / (m + 1 : ℝ) * x ^ c) = C * x ^ c := by
        rw [← mul_assoc, mul_div_cancel₀ _ hm1_pos.ne']
      exact hmul.trans_eq hrhs
    exact h1.trans_le h2
  have hq_top : Tendsto (fun n => ((ξ.convergent n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hξ)
  have hev_n : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (m : ℝ) * Real.log ((ξ.convergent n).den : ℝ) <
        C * ((ξ.convergent n).den : ℝ) ^ c :=
    (eventually_ge_atTop 2).and (hq_top.eventually hpow_ev)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_n
  refine ⟨N, fun n hnN hn => ?_⟩
  obtain ⟨hn2, hm_lt⟩ := hN n hn
  have hq_pos : (0 : ℝ) < ((ξ.convergent n).den : ℝ) := by
    exact_mod_cast (ξ.convergent n).pos
  have hq1_pos : (0 : ℝ) < ((ξ.convergent (n + 1)).den : ℝ) := by
    exact_mod_cast (ξ.convergent (n + 1)).pos
  have hlog_lt : Real.log (((ξ.convergent n).den : ℝ) ^ m) <
      Real.log ((ξ.convergent (n + 1)).den : ℝ) := by
    rw [Real.log_pow]
    exact hm_lt.trans_le (hC_bound n hnN hn2)
  rw [← Real.exp_log (pow_pos hq_pos m), ← Real.exp_log hq1_pos]
  exact Real.exp_lt_exp.mpr hlog_lt

end Papers.arxiv_2608_26455
