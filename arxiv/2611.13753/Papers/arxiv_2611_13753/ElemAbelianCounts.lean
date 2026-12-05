module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.GroupCounts
public import Papers.arxiv_2611_13753.LocalSylow
public import Papers.arxiv_2611_13753.Truncation

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2611_13753.KubiliusModel
import Papers.arxiv_2611_13753.KubiliusSieve
import Papers.arxiv_2611_13753.PrimeSums

/-!
# Elementary Abelian Sylow Counts (`eq:elementaryLtwo`) and Full Coordinate L2 Bridge

Formalizes equation `eq:elementaryLtwo` of Lemma `lem:groups` (`E_r - (C_r - C_{r+1})` in
`L^2(P_x)`) and combines `GroupCounts`, `Truncation`, and `eq:elementaryLtwo` to bound
`‖(T(n) - \widehat{T}(n))_i‖_{L^2(P_x)}^2` for all `i : Fin (K + 1)` under standard
Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section SmallOutputBound

private lemma primeFactors_truncProd_eq {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p).primeFactors =
      (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ 1 ≤ n.factorization p) := by
  have hprimes : ∀ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  rw [Nat.primeFactors_prod hprimes]; ext p
  simp only [mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, Nat.le_floor_iff hy]
  refine ⟨fun ⟨⟨hp, hdvd, hn0⟩, hpy⟩ ↦
      ⟨⟨hpy, hp⟩, (hp.dvd_iff_one_le_factorization hn0).mp hdvd⟩,
    fun ⟨⟨hpy, hp⟩, hfac⟩ ↦ ?_⟩
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hfac
  exact ⟨⟨hp, (hp.dvd_iff_one_le_factorization hn0).mpr hfac, hn0⟩, hpy⟩

private lemma posClassWitnessCount_truncProd_eq {y : ℝ} (hy : 0 ≤ y) (q n : ℕ) :
    posClassWitnessCount q
        (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p) =
      modelClassCountPlus y q (fun p ↦ decide (1 ≤ primeValVec y n p)) := by
  rw [posClassWitnessCount_def, primeFactors_truncProd_eq hy, modelClassCountPlus_def]
  refine Finset.card_bij (fun p hp ↦ ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1⟩)
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2,
      decide_eq_true (mem_filter.mp (mem_filter.mp hp).1).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨_, hmod, hdec⟩
    exact ⟨p.1,
      mem_filter.mpr ⟨mem_filter.mpr ⟨p.2, of_decide_eq_true hdec⟩, hmod⟩, rfl⟩

private lemma posClassWitnessCount_truncProd_le (y : ℝ) (q n : ℕ) :
    posClassWitnessCount q
        (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p) ≤
      posClassWitnessCount q n := by
  rw [posClassWitnessCount_def, posClassWitnessCount_def]
  refine card_le_card (filter_subset_filter _ ?_)
  have hprimes : ∀ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  rw [Nat.primeFactors_prod hprimes]
  exact filter_subset _ _

private lemma bernoulliMeasure_integral_bool (θ : unitInterval) (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(bernoulliMeasure true false θ) =
      (θ : ℝ) * f true + (1 - (θ : ℝ)) * f false := by
  simp only [integral_bernoulliMeasure, smul_eq_mul]

private lemma bernoulliPrimeMeasure_modelClassCountPlus_le_bound (K : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      cutoffZ x * ∑ q ∈ (Nat.primesLE ⌊cutoffZ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
        ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0)
          ∂bernoulliPrimeMeasure (cutoffY x) ≤ 1 := by
  obtain ⟨C_m, hC_m, hm_ev⟩ := abs_reciprocalPrimeClassSum_sub_le_main
  set c0 : ℝ := (1 - Real.exp (-1)) / 4
  have hc0 : 0 < c0 := by
    have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [c0]; linarith
  have ht_ev : ∀ᶠ t : ℝ in atTop, (K : ℝ) + 2 * t - c0 * t ^ 2 ≤ 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ (K : ℝ) + 2 * t - c0 * t ^ 2) atTop atBot := by
      have h2 : Tendsto (fun t : ℝ ↦ t * (2 - c0 * t)) atTop atBot :=
        Tendsto.atTop_mul_atBot₀ tendsto_id
          (tendsto_const_nhds.add_atBot
            (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc0)))
      simpa [show ∀ t : ℝ, (K : ℝ) + 2 * t - c0 * t ^ 2 = (K : ℝ) + t * (2 - c0 * t) by
        intro t; ring] using tendsto_const_nhds.add_atBot h2
    exact hlim.eventually_le_atBot 0
  filter_upwards [hm_ev, eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (4 * C_m + 1),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop (max 2 (4 * C_m + 1)),
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually ht_ev] with
    x hmx hx_exp hl2_ge hl3_ge hl4_ge hquad
  have hl2_pos : 0 < Real.iterLog 2 x := by linarith
  have hl3_2 : 2 ≤ Real.iterLog 3 x := (le_max_left _ _).trans hl3_ge
  have hl3_4Cm : 4 * C_m + 1 ≤ Real.iterLog 3 x := (le_max_right _ _).trans hl3_ge
  have hl3_pos : 0 < Real.iterLog 3 x := by linarith
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_exp
  have hy_nn : 0 ≤ cutoffY x := (cutoffY_pos_of_pos hx_pos).le
  have h42 : Real.iterLog 4 x ≤ (1 / 2 : ℝ) * Real.iterLog 2 x := by
    have h43 : Real.iterLog 4 x ≤ Real.iterLog 3 x := by
      rw [Real.iterLog_succ 3 x]; exact (Real.log_le_sub_one_of_pos hl3_pos).trans (by linarith)
    have hlog2 : Real.log (Real.iterLog 2 x / 2) ≤ Real.iterLog 2 x / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hl2_pos.ne' two_ne_zero] at hlog2
    have h3 : Real.iterLog 3 x ≤ (1 / 2 : ℝ) * Real.iterLog 2 x := by
      rw [Real.iterLog_succ 2 x]; linarith [Real.log_two_le_one]
    exact h43.trans h3
  have hz_le_l2 : cutoffZ x ≤ Real.iterLog 2 x := by
    rw [cutoffZ_def]; exact div_le_self hl2_pos.le (by nlinarith)
  have hz_le_Q : cutoffZ x ≤ cutoffQ x :=
    hz_le_l2.trans (by rw [cutoffQ_def]; exact le_self_pow₀ (by linarith) (by omega))
  let Zsmall :=
    (Nat.primesLE ⌊cutoffZ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
  let J := ↥(Nat.primesLE ⌊cutoffY x⌋₊)
  let P := bernoulliPrimeMeasure (cutoffY x)
  have hq_bd : ∀ q ∈ Zsmall,
      ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ∂P ≤
        Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq5, hqz⟩
    have hqp := (Nat.mem_primesLE.mp hqP).2
    have hq_pos : (0 : ℝ) < q := by positivity
    have hqQ : (q : ℝ) ≤ cutoffQ x := hqz.le.trans hz_le_Q
    have hlam_abs := hmx q hqp hq5 hqQ 1 (Or.inl rfl)
    have hlog2q : Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos, Real.log_mul two_ne_zero hq_pos.ne']
      linarith [Real.log_two_le_one, Real.log_le_sub_one_of_pos hq_pos]
    have hlam_ge : (1 / 4 : ℝ) * (Real.iterLog 3 x) ^ 2 ≤
        reciprocalPrimeClassSum q 1 (cutoffY x) := by
      have h1 : (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) -
          C_m * Real.log (2 * (q : ℝ)) / (q : ℝ) ≤
          reciprocalPrimeClassSum q 1 (cutoffY x) := by
        linarith [(abs_le.mp hlam_abs).1]
      have h2 : (1 / 2 : ℝ) * (Real.iterLog 2 x / (q : ℝ)) ≤
          (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) := by
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
          have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
          linarith
        have hnum : (1 / 2 : ℝ) * Real.iterLog 2 x ≤ Real.iterLog 2 x - Real.iterLog 4 x := by
          linarith
        have hden : (q : ℝ) - 1 ≤ (q : ℝ) := by linarith
        exact (div_le_div_of_nonneg_left (by linarith) hq1_pos hden).trans'
          (div_le_div_of_nonneg_right hnum hq_pos.le) |>.trans_eq' (by ring)
      have h3 : (Real.iterLog 3 x) ^ 2 ≤ Real.iterLog 2 x / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        have hqz' := mul_le_mul_of_nonneg_left hqz.le (sq_nonneg (Real.iterLog 3 x))
        rw [cutoffZ_def, mul_div_cancel₀ _ (pow_ne_zero 2 hl3_pos.ne')] at hqz'
        linarith
      have h4 : C_m * Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ C_m := by
        rw [mul_div_assoc]; exact mul_le_of_le_one_right hC_m.le hlog2q
      have h5 : C_m ≤ (1 / 4 : ℝ) * (Real.iterLog 3 x) ^ 2 := by nlinarith
      linarith
    have hpt_exp : ∀ ω : J → Bool,
        (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ≤
          Real.exp K * ∏ p : J,
            if p.1 ≡ 1 [MOD q] ∧ ω p = true then Real.exp (-1) else 1 :=
      fun ω ↦ by
        have hprod_eq : (∏ p : J,
              (if p.1 ≡ 1 [MOD q] ∧ ω p = true then Real.exp (-1) else 1)) =
            Real.exp (- (modelClassCountPlus (cutoffY x) q ω : ℝ)) := by
          rw [show (∏ p : J,
                  if p.1 ≡ 1 [MOD q] ∧ ω p = true then Real.exp (-1) else 1) =
                ∏ p : J,
                  Real.exp (if p.1 ≡ 1 [MOD q] ∧ ω p = true then (-1 : ℝ) else 0) from
            Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp]
          rw [← Real.exp_sum]; congr 1
          rw [modelClassCountPlus_def, card_filter, Nat.cast_sum, ← sum_neg_distrib]
          refine sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [hprod_eq, ← Real.exp_add]
        split_ifs with hk
        · rw [Real.one_le_exp_iff]; exact sub_nonneg.mpr (Nat.cast_le.mpr hk)
        · exact (Real.exp_pos _).le
    have hint_le :
        ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ∂P ≤
        Real.exp K * ∫ ω, (∏ p : J,
          if p.1 ≡ 1 [MOD q] ∧ ω p = true then Real.exp (-1) else 1) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono Integrable.of_finite Integrable.of_finite hpt_exp
    have hprod_int : ∫ ω, (∏ p : J,
          if p.1 ≡ 1 [MOD q] ∧ ω p = true then Real.exp (-1) else 1) ∂P =
        ∏ p : J, ∫ b : Bool, (if p.1 ≡ 1 [MOD q] ∧ b = true then Real.exp (-1) else 1)
          ∂(bernoulliMeasure true false (primeInvUnitInterval p.1)) := by
      dsimp [P]; rw [bernoulliPrimeMeasure_def]
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (p : J) (b : Bool) ↦
          if p.1 ≡ 1 [MOD q] ∧ b = true then Real.exp (-1) else 1)
    have hfac_bd : ∀ p : J,
        ∫ b : Bool, (if p.1 ≡ 1 [MOD q] ∧ b = true then Real.exp (-1) else 1)
            ∂(bernoulliMeasure true false (primeInvUnitInterval p.1)) ≤
          Real.exp (if p.1 ≡ 1 [MOD q] then -(1 - Real.exp (-1)) / (p.1 : ℝ) else 0) :=
      fun p ↦ by
        rw [bernoulliMeasure_integral_bool, primeInvUnitInterval_def]
        by_cases hmod : p.1 ≡ 1 [MOD q]
        · simp only [hmod, true_and, ↓reduceIte, Bool.false_eq_true, and_false]
          have h1 : (1 / (p.1 : ℝ)) * Real.exp (-1) + (1 - 1 / (p.1 : ℝ)) * 1 =
              -(1 - Real.exp (-1)) / (p.1 : ℝ) + 1 := by ring
          rw [h1]; exact Real.add_one_le_exp _
        · simp only [hmod, false_and, ↓reduceIte]; norm_num
    have hprod_bd : (∏ p : J,
          ∫ b : Bool, (if p.1 ≡ 1 [MOD q] ∧ b = true then Real.exp (-1) else 1)
            ∂(bernoulliMeasure true false (primeInvUnitInterval p.1))) ≤
        Real.exp (-(1 - Real.exp (-1)) * reciprocalPrimeClassSum q 1 (cutoffY x)) := by
      have h1 : (∏ p : J,
            ∫ b : Bool, (if p.1 ≡ 1 [MOD q] ∧ b = true then Real.exp (-1) else 1)
              ∂(bernoulliMeasure true false (primeInvUnitInterval p.1))) ≤
          ∏ p : J, Real.exp
            (if p.1 ≡ 1 [MOD q] then -(1 - Real.exp (-1)) / (p.1 : ℝ) else 0) :=
          Finset.prod_le_prod₀
            (fun p _ ↦ integral_nonneg fun _ ↦ by split_ifs <;> positivity)
            (fun p _ ↦ hfac_bd p)
      have hsum_eq : (∑ p : J,
            (if p.1 ≡ 1 [MOD q] then -(1 - Real.exp (-1)) / (p.1 : ℝ) else 0)) =
          -(1 - Real.exp (-1)) * reciprocalPrimeClassSum q 1 (cutoffY x) := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (Nat.primesLE ⌊cutoffY x⌋₊)
            (fun p ↦ if p ≡ 1 [MOD q] then -(1 - Real.exp (-1)) / (p : ℝ) else 0),
          ← Finset.sum_filter, reciprocalPrimeClassSum_def, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun p _ ↦ by ring
        ext p
        simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primesMod_iff,
          Nat.le_floor_iff hy_nn, ← Int.natCast_modEq_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩⟩
      exact h1.trans_eq (by rw [← Real.exp_sum, hsum_eq])
    have hexp_mon : Real.exp (-(1 - Real.exp (-1)) * reciprocalPrimeClassSum q 1 (cutoffY x)) ≤
        Real.exp (-c0 * (Real.iterLog 3 x) ^ 2) := by
      rw [Real.exp_le_exp]
      have h1e : 0 < 1 - Real.exp (-1) := by
        have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
      have hm := mul_le_mul_of_nonneg_left hlam_ge h1e.le
      change -(1 - Real.exp (-1)) * reciprocalPrimeClassSum q 1 (cutoffY x) ≤
        -((1 - Real.exp (-1)) / 4) * (Real.iterLog 3 x) ^ 2
      linarith
    calc ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ∂P
        ≤ Real.exp K * ∫ ω, (∏ p : J,
            if p.1 ≡ 1 [MOD q] ∧ ω p = true then Real.exp (-1) else 1) ∂P := hint_le
      _ = Real.exp K * _ := by rw [hprod_int]
      _ ≤ Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hprod_bd.trans hexp_mon) (Real.exp_pos _).le
  have hZcard : (Zsmall.card : ℝ) ≤ cutoffZ x := by
    have hsub : Zsmall ⊆ Icc 1 ⌊cutoffZ x⌋₊ := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqP, hq5, _⟩
      exact mem_Icc.mpr ⟨by omega, (Nat.mem_primesLE.mp hqP).1⟩
    calc (Zsmall.card : ℝ) ≤ ((Icc 1 ⌊cutoffZ x⌋₊).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊cutoffZ x⌋₊ : ℝ) := by simp
      _ ≤ cutoffZ x := Nat.floor_le (div_nonneg hl2_pos.le (sq_nonneg _))
  have hz_sq_exp : (cutoffZ x) ^ 2 ≤ Real.exp (2 * Real.iterLog 3 x) := by
    have h2 : Real.iterLog 2 x = Real.exp (Real.iterLog 3 x) := by
      rw [Real.iterLog_succ 2 x, Real.exp_log hl2_pos]
    calc (cutoffZ x) ^ 2
        ≤ (Real.iterLog 2 x) ^ 2 := pow_le_pow_left₀ (div_nonneg hl2_pos.le (sq_nonneg _))
          hz_le_l2 2
      _ = (Real.exp (Real.iterLog 3 x)) ^ 2 := by rw [h2]
      _ = Real.exp (2 * Real.iterLog 3 x) := by rw [← Real.exp_nat_mul]; ring_nf
  have hz_pos : 0 ≤ cutoffZ x := div_nonneg hl2_pos.le (sq_nonneg _)
  calc cutoffZ x * ∑ q ∈ Zsmall,
        ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ∂P
      ≤ cutoffZ x *
          ((Zsmall.card : ℝ) * (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hz_pos
        calc ∑ q ∈ Zsmall,
                ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ∂P
            ≤ ∑ _q ∈ Zsmall, Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2) :=
              sum_le_sum hq_bd
          _ = (Zsmall.card : ℝ) * (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2)) := by
              rw [sum_const, nsmul_eq_mul]
    _ ≤ (cutoffZ x) ^ 2 * (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2)) := by
        have hmul : cutoffZ x * (Zsmall.card : ℝ) ≤ (cutoffZ x) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hZcard hz_pos
        calc cutoffZ x *
              ((Zsmall.card : ℝ) * (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2)))
            = (cutoffZ x * (Zsmall.card : ℝ)) *
                (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2)) := by ring
          _ ≤ (cutoffZ x) ^ 2 * (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2)) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
    _ ≤ Real.exp (2 * Real.iterLog 3 x) *
          (Real.exp K * Real.exp (-c0 * (Real.iterLog 3 x) ^ 2)) :=
        mul_le_mul_of_nonneg_right hz_sq_exp (by positivity)
    _ = Real.exp ((K : ℝ) + 2 * Real.iterLog 3 x - c0 * (Real.iterLog 3 x) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr hquad

private lemma smallOutput_elemAbelian_sq_le (K : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∫ n, (∑ q ∈ (Nat.primesLE ⌊cutoffZ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
        if posClassWitnessCount q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K
        then (1 : ℝ) else 0) ^ 2 ∂unifIntMeasure x ≤ 3 := by
  have htv_ev : ∀ᶠ x : ℝ in atTop, (cutoffZ x) ^ 2 * kubiliusTV x (cutoffY x) ≤ 1 :=
    tendsto_cutoffZ_sq_mul_kubiliusTV_zero.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [bernoulliPrimeMeasure_modelClassCountPlus_le_bound K, htv_ev,
    eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
    eventually_ge_atTop (1 : ℝ)] with x hber htv hx_exp hx1
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_exp
  have hy_nn : 0 ≤ cutoffY x := (cutoffY_pos_of_pos hx_pos).le
  have hz_pos : 0 ≤ cutoffZ x := (cutoffZ_pos_of_exp3_lt hx_exp).le
  let Zsmall :=
    (Nat.primesLE ⌊cutoffZ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
  let J := ↥(Nat.primesLE ⌊cutoffY x⌋₊)
  let F : (J → Bool) → ℝ := fun ω ↦
    (∑ q ∈ Zsmall, if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ^ 2
  let g : (J → ℕ) → ℝ := fun v ↦ F (fun p ↦ decide (1 ≤ v p))
  have hZcard : (Zsmall.card : ℝ) ≤ cutoffZ x := by
    have hsub : Zsmall ⊆ Icc 1 ⌊cutoffZ x⌋₊ := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqP, hq5, _⟩
      exact mem_Icc.mpr ⟨by omega, (Nat.mem_primesLE.mp hqP).1⟩
    calc (Zsmall.card : ℝ) ≤ ((Icc 1 ⌊cutoffZ x⌋₊).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊cutoffZ x⌋₊ : ℝ) := by simp
      _ ≤ cutoffZ x := Nat.floor_le hz_pos
  have hF_bd : ∀ ω, ‖F ω‖ ≤ (cutoffZ x) ^ 2 := fun ω ↦ by
    have h0 : 0 ≤ F ω := sq_nonneg _
    rw [Real.norm_of_nonneg h0]
    have h1 :
        (∑ q ∈ Zsmall,
            if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0) ≤
        (Zsmall.card : ℝ) := by
      calc (∑ q ∈ Zsmall, if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0)
          ≤ ∑ _q ∈ Zsmall, (1 : ℝ) := sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (Zsmall.card : ℝ) := by simp
    exact pow_le_pow_left₀
      (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (h1.trans hZcard) 2
  have hg_bd : ∀ v, g v ≤ (cutoffZ x) ^ 2 := fun v ↦ by
    have h1 := hF_bd (fun p ↦ decide (1 ≤ v p))
    rwa [Real.norm_of_nonneg (sq_nonneg _)] at h1
  have hcomp_eq : (fun n ↦ (∑ q ∈ Zsmall,
        if posClassWitnessCount q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K
        then (1 : ℝ) else 0) ^ 2) = g ∘ primeValVec (cutoffY x) := by
    ext n; dsimp [g, F]
    congr 1; refine sum_congr rfl fun q _ ↦ ?_
    rw [posClassWitnessCount_truncProd_eq hy_nn q n]
  have hm_pv : Measurable (primeValVec (cutoffY x)) := measurable_of_countable _
  have hm_pos : Measurable (fun (v : J → ℕ) p ↦ decide (1 ≤ v p)) :=
    measurable_of_countable _
  have hint_arith : ∫ n, (∑ q ∈ Zsmall,
        if posClassWitnessCount q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K
        then (1 : ℝ) else 0) ^ 2 ∂unifIntMeasure x =
      ∫ v, g v ∂((unifIntMeasure x).map (primeValVec (cutoffY x))) := by
    rw [hcomp_eq]
    exact (integral_map hm_pv.aemeasurable
      (Measurable.of_discrete (f := g)).aestronglyMeasurable).symm
  have hint_ber : ∫ ω, F ω ∂bernoulliPrimeMeasure (cutoffY x) =
      ∫ v, g v ∂(geomPrimeMeasure (cutoffY x)) := by
    rw [← map_geomPrimeMeasure_pos_eq_bernoulliPrimeMeasure (cutoffY x),
      integral_map hm_pos.aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable]
  have hprob1 : IsProbabilityMeasure ((unifIntMeasure x).map (primeValVec (cutoffY x))) :=
    (Measure.isProbabilityMeasure_map_iff hm_pv.aemeasurable).mpr inferInstance
  have hg0 : ∀ v, 0 ≤ g v := fun _ ↦ sq_nonneg _
  have hgM : ∀ v, g v ≤ (cutoffZ x) ^ 2 := fun v ↦ by
    simpa [Real.norm_of_nonneg (hg0 v)] using hg_bd v
  have htv_diff := abs_integral_sub_integral_le_mul_tvDist
    ((unifIntMeasure x).map (primeValVec (cutoffY x)))
    (geomPrimeMeasure (cutoffY x))
    (Measurable.of_discrete (f := g)) hg0 hgM
  rw [← hint_arith, ← hint_ber, ← kubiliusTV_def] at htv_diff
  have hF_le : ∀ ω, F ω ≤ (Zsmall.card : ℝ) * ∑ q ∈ Zsmall,
      if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0 := fun ω ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Zsmall)
      (f := fun q ↦ if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0)
    refine hcs.trans_eq (congrArg _ (sum_congr rfl fun q _ ↦ by split_ifs <;> norm_num))
  have hint_F : ∫ ω, F ω ∂bernoulliPrimeMeasure (cutoffY x) ≤ 1 := by
    calc ∫ ω, F ω ∂bernoulliPrimeMeasure (cutoffY x)
        ≤ ∫ ω, (Zsmall.card : ℝ) * (∑ q ∈ Zsmall,
            if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0)
            ∂bernoulliPrimeMeasure (cutoffY x) :=
          integral_mono Integrable.of_finite Integrable.of_finite hF_le
      _ = (Zsmall.card : ℝ) * ∑ q ∈ Zsmall,
            ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0)
              ∂bernoulliPrimeMeasure (cutoffY x) := by
          rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      _ ≤ cutoffZ x * ∑ q ∈ Zsmall,
            ∫ ω, (if modelClassCountPlus (cutoffY x) q ω ≤ K then (1 : ℝ) else 0)
              ∂bernoulliPrimeMeasure (cutoffY x) :=
          mul_le_mul_of_nonneg_right hZcard (sum_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ by split_ifs <;> norm_num)
      _ ≤ 1 := hber
  have htv_nn : 0 ≤ (cutoffZ x) ^ 2 * kubiliusTV x (cutoffY x) :=
    (abs_nonneg _).trans htv_diff
  have hdiff_le : ∫ n, (∑ q ∈ Zsmall,
        if posClassWitnessCount q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K
        then (1 : ℝ) else 0) ^ 2 ∂unifIntMeasure x -
      ∫ ω, F ω ∂bernoulliPrimeMeasure (cutoffY x) ≤
      2 * ((cutoffZ x) ^ 2 * kubiliusTV x (cutoffY x)) := by
    linarith [(abs_le.mp htv_diff).2]
  linarith

end SmallOutputBound

section LargeOutputAndMain

private lemma sum_sq_Jz_bound (Px : Finset ℕ) (κ : ℕ → ℕ) (hP_pr : ∀ p ∈ Px, p.Prime)
    {x C_J1 C_J2 L3 : ℝ} (hx0 : 0 ≤ x) (hfl_pos : (0 : ℝ) < ⌊x⌋₊)
    (hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2) (hL3 : 1 ≤ L3)
    (hJ1 : (∑ p ∈ Px, (κ p : ℝ) / (p : ℝ)) ≤ C_J1 * L3)
    (hJ2_diag : (∑ p ∈ Px, (κ p : ℝ) ^ 2 / (p : ℝ)) ≤ C_J2 * L3) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (∑ p ∈ Px, if p ∣ n then (κ p : ℝ) else 0) ^ 2) /
        (⌊x⌋₊ : ℝ) ≤
      (2 * C_J2 + 2 * C_J1 ^ 2) * L3 ^ 2 := by
  have hsplit : ∀ n : ℕ, (∑ p ∈ Px, if p ∣ n then (κ p : ℝ) else 0) ^ 2 =
      (∑ p ∈ Px, if p ∣ n then (κ p : ℝ) ^ 2 else 0) +
        ∑ p ∈ Px, ∑ t ∈ Px.erase p,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0 := fun n ↦ by
    rw [sq, sum_mul]
    have h1 : (∑ p ∈ Px, (if p ∣ n then (κ p : ℝ) else 0) *
          ∑ t ∈ Px, if t ∣ n then (κ t : ℝ) else 0) =
        ∑ p ∈ Px, ((if p ∣ n then (κ p : ℝ) ^ 2 else 0) +
          ∑ t ∈ Px.erase p, if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [mul_sum, ← add_sum_erase Px _ hp]
      congr 1
      · split_ifs <;> simp [sq]
      · refine sum_congr rfl fun t ht ↦ ?_
        have hne : p ≠ t := (ne_of_mem_erase ht).symm
        have hcop : Nat.Coprime p t :=
          (Nat.coprime_primes (hP_pr p hp) (hP_pr t (mem_of_mem_erase ht))).mpr hne
        by_cases hpn : p ∣ n <;> by_cases htn : t ∣ n
        · simp [hpn, htn, hcop.mul_dvd_of_dvd_of_dvd hpn htn]
        · have : ¬ p * t ∣ n := fun h ↦ htn ((dvd_mul_left t p).trans h)
          simp [hpn, htn, this]
        · have : ¬ p * t ∣ n := fun h ↦ hpn ((dvd_mul_right p t).trans h)
          simp [hpn, htn, this]
        · have : ¬ p * t ∣ n := fun h ↦ hpn ((dvd_mul_right p t).trans h)
          simp [hpn, htn, this]
    rw [h1, sum_add_distrib]
  have hdiag :
      (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Px, if p ∣ n then (κ p : ℝ) ^ 2 else 0) /
      (⌊x⌋₊ : ℝ) ≤ 2 * C_J2 * L3 := by
    rw [sum_comm]
    have hs :
        (∑ p ∈ Px, ∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then (κ p : ℝ) ^ 2 else 0) ≤
        x * ∑ p ∈ Px, (κ p : ℝ) ^ 2 / (p : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard := Nat.card_filter_dvd_Icc_le (hP_pr p hp).pos hx0
      calc (((Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ) * (κ p : ℝ) ^ 2
          ≤ (x / (p : ℝ)) * (κ p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = x * ((κ p : ℝ) ^ 2 / (p : ℝ)) := by ring
    calc (∑ p ∈ Px, ∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then (κ p : ℝ) ^ 2 else 0) /
          (⌊x⌋₊ : ℝ)
        ≤ (x / (⌊x⌋₊ : ℝ)) * ∑ p ∈ Px, (κ p : ℝ) ^ 2 / (p : ℝ) := by
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hs hfl_pos.le
      _ ≤ 2 * (C_J2 * L3) :=
          mul_le_mul hdiv_fl hJ2_diag (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 2 * C_J2 * L3 := by ring
  have hoff : (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Px, ∑ t ∈ Px.erase p,
        if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) /
      (⌊x⌋₊ : ℝ) ≤ 2 * C_J1 ^ 2 * L3 ^ 2 := by
    rw [sum_comm]
    have hcomm : (∑ p ∈ Px, ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ t ∈ Px.erase p,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) =
        ∑ p ∈ Px, ∑ t ∈ Px.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hcomm]
    have hs : (∑ p ∈ Px, ∑ t ∈ Px.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) ≤
        x * (∑ p ∈ Px, (κ p : ℝ) / (p : ℝ)) ^ 2 := by
      calc (∑ p ∈ Px, ∑ t ∈ Px.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
              if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0)
          ≤ ∑ p ∈ Px, ∑ t ∈ Px.erase p,
              x * (((κ p : ℝ) / (p : ℝ)) * ((κ t : ℝ) / (t : ℝ))) := by
            refine sum_le_sum fun p hp ↦ sum_le_sum fun t ht ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have hcard := Nat.card_filter_dvd_Icc_le
              (mul_pos (hP_pr p hp).pos (hP_pr t (mem_of_mem_erase ht)).pos) hx0
            calc (((Icc 1 ⌊x⌋₊).filter (p * t ∣ ·)).card : ℝ) *
                  ((κ p : ℝ) * (κ t : ℝ))
                ≤ (x / ((p * t : ℕ) : ℝ)) * ((κ p : ℝ) * (κ t : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = x * (((κ p : ℝ) / (p : ℝ)) * ((κ t : ℝ) / (t : ℝ))) := by
                  push_cast; ring
        _ ≤ ∑ p ∈ Px, ∑ t ∈ Px,
              x * (((κ p : ℝ) / (p : ℝ)) * ((κ t : ℝ) / (t : ℝ))) :=
            sum_le_sum fun p _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset p Px)
              fun _ _ _ ↦ by positivity
        _ = x * (∑ p ∈ Px, (κ p : ℝ) / (p : ℝ)) ^ 2 := by
            rw [sq, sum_mul, mul_sum]; simp_rw [mul_sum]
    calc (∑ p ∈ Px, ∑ t ∈ Px.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
            if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) / (⌊x⌋₊ : ℝ)
        ≤ (x / (⌊x⌋₊ : ℝ)) * (∑ p ∈ Px, (κ p : ℝ) / (p : ℝ)) ^ 2 := by
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hs hfl_pos.le
      _ ≤ 2 * (C_J1 * L3) ^ 2 :=
          mul_le_mul hdiv_fl (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hJ1 2)
            (sq_nonneg _) (by positivity)
      _ = 2 * C_J1 ^ 2 * L3 ^ 2 := by ring
  have hL3_sq : L3 ≤ L3 ^ 2 := le_self_pow₀ hL3 (by decide)
  have hdiag' :
      (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Px, if p ∣ n then (κ p : ℝ) ^ 2 else 0) /
        (⌊x⌋₊ : ℝ) ≤ 2 * C_J2 * L3 ^ 2 := by
    have hC2_nn : 0 ≤ 2 * C_J2 := by
      have hnn : 0 ≤ ∑ p ∈ Px, (κ p : ℝ) ^ 2 / (p : ℝ) :=
        sum_nonneg fun _ _ ↦ by positivity
      have : 0 ≤ C_J2 := nonneg_of_mul_nonneg_left (hnn.trans hJ2_diag) (by linarith)
      linarith
    exact hdiag.trans (mul_le_mul_of_nonneg_left hL3_sq hC2_nn)
  have hsplit_sum :
      (∑ n ∈ Icc 1 ⌊x⌋₊, (∑ p ∈ Px, if p ∣ n then (κ p : ℝ) else 0) ^ 2) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Px, if p ∣ n then (κ p : ℝ) ^ 2 else 0) +
        ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Px, ∑ t ∈ Px.erase p,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ ↦ hsplit n
  rw [hsplit_sum, add_div]
  linarith

private lemma largeOutput_elemAbelian_sq_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, (∑ q ∈ (Nat.primesLE (n + 1)).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        if (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) then (1 : ℝ) else 0) ^ 2
        ∂unifIntMeasure x ≤ C * (1 + Real.iterLog 3 x) ^ 2 := by
  obtain ⟨C₁, hC₁, hAP⟩ := ArithmeticFunction.reciprocalPrimeClassSum_le_all
  have hlog_z_ev : ∀ᶠ x : ℝ in atTop,
      6 ≤ cutoffZ x ∧ (1 / 2 : ℝ) * Real.iterLog 3 x ≤ Real.log (cutoffZ x / 2) ∧
        1 + Real.log (Real.log (3 * x)) ≤ 2 * Real.iterLog 2 x ∧
        48 ≤ Real.iterLog 3 x ∧ 0 < Real.iterLog 2 x := by
    have h6 : ∀ᶠ t : ℝ in atTop, 6 ≤ Real.exp t / t ^ 2 := by
      have ht3 : ∀ t : ℝ, 48 ≤ t → 6 ≤ Real.exp t / t ^ 2 := fun t ht ↦ by
        have ht0 : 0 < t := by linarith
        have hs := Real.sum_le_exp_of_nonneg ht0.le 4
        have hterm : t ^ 3 / 6 ≤ Real.exp t := by
          have h1 : t ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
              ∑ i ∈ range 4, t ^ i / (i.factorial : ℝ) :=
            single_le_sum (f := fun i : ℕ ↦ t ^ i / (i.factorial : ℝ))
              (fun _ _ ↦ by positivity) (mem_range.mpr (by decide))
          have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
          linarith
        rw [le_div_iff₀ (sq_pos_of_pos ht0)]
        nlinarith [sq_nonneg t]
      filter_upwards [eventually_ge_atTop (48 : ℝ)] with t ht using ht3 t ht
    filter_upwards [(Real.tendsto_iterLog_atTop 3).eventually h6,
      (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop (Real.exp 1),
      (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 48,
      (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0,
      eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hz6 hl2 hl3 hl4 hx_exp
    have hl2_pos : 0 < Real.iterLog 2 x := lt_trans (Real.exp_pos _) hl2
    have hzeq : cutoffZ x = Real.exp (Real.iterLog 3 x) / (Real.iterLog 3 x) ^ 2 := by
      rw [cutoffZ_def, Real.iterLog_succ 2 x, Real.exp_log hl2_pos]
    have h6z : 6 ≤ cutoffZ x := by rwa [hzeq]
    have hlogz : (1 / 2 : ℝ) * Real.iterLog 3 x ≤ Real.log (cutoffZ x / 2) := by
      rw [hzeq, div_div, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      have h4_le : 2 * Real.iterLog 4 x + Real.log 2 ≤ (1 / 2 : ℝ) * Real.iterLog 3 x := by
        have h1 : Real.iterLog 4 x = Real.log (Real.iterLog 3 x) := Real.iterLog_succ 3 x
        have h2 : Real.log (Real.iterLog 3 x / 16) ≤ Real.iterLog 3 x / 16 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h2
        have hlog16 : Real.log 16 ≤ 4 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
          push_cast; linarith [Real.log_two_le_one]
        linarith [Real.log_two_le_one]
      rw [← Real.iterLog_succ 3 x]
      push_cast
      linarith
    have hexpx : Real.exp 1 ≤ x := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      exact (Real.exp_le_exp.mpr (h1.trans (Real.exp_le_exp.mpr h1))).trans hx_exp.le
    have hlog3x : 1 + Real.log (Real.log (3 * x)) ≤ 2 * Real.iterLog 2 x := by
      have hx0' : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexpx
      have hlogx1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0').mpr hexpx
      have hlogx : 2 ≤ Real.log x := by
        rw [Real.iterLog_two] at hl2
        have h1 := (Real.lt_log_iff_exp_lt (by linarith)).mp hl2
        have h2 : (1 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        have h3 : Real.exp 1 + 1 < Real.exp (Real.exp 1) :=
          Real.add_one_lt_exp (Real.exp_pos 1).ne'
        linarith
      have h3x : Real.log (3 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul (by norm_num) hx0'.ne']
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        linarith
      have hll : Real.log (Real.log (3 * x)) ≤ Real.iterLog 2 x + Real.log 2 := by
        calc Real.log (Real.log (3 * x)) ≤ Real.log (2 * Real.log x) :=
              Real.log_le_log (Real.log_pos (by
                linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])) h3x
          _ = Real.log 2 + Real.iterLog 2 x := by
              rw [Real.log_mul two_ne_zero (by linarith), Real.iterLog_two]
          _ = Real.iterLog 2 x + Real.log 2 := by ring
      linarith [Real.log_two_le_one, Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact ⟨h6z, hlogz, hlog3x, hl3, hl2_pos⟩
  let C_J1 : ℝ := 16 * C₁ * 4 * Real.log 4 * 2
  let C_J2 : ℝ := C_J1 + 64 * C₁ * (4 * Real.log 4) ^ 2
  refine ⟨2 * C_J2 + 2 * C_J1 ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hlog_z_ev, eventually_ge_atTop (3 : ℝ)]
    with x ⟨h6z, hlogz, hlog3x, hl3, hl2_pos⟩ hx3
  have h4z : 4 ≤ cutoffZ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by exact_mod_cast hx1))
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
    rw [div_le_iff₀ hfl_pos]; linarith
  have hl3_pos : 0 < Real.iterLog 3 x := by linarith
  let Qz := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  let Px := Nat.primesLE ⌊x⌋₊
  let κz : ℕ → ℕ := fun p ↦ (Qz.filter (fun q ↦ q ^ 2 ∣ p - 1)).card
  let Jz : ℕ → ℝ := fun n ↦ ∑ p ∈ Px, if p ∣ n then (κz p : ℝ) else 0
  have hez : Real.exp 1 < cutoffZ x / 2 :=
    Real.exp_one_lt_d9.trans (by linarith)
  have hQz_sq : (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) ≤
      4 * Real.log 4 / ((cutoffZ x / 2) * ((1 / 2 : ℝ) * Real.iterLog 3 x)) := by
    have htail := _root_.EulerProduct.tsum_prime_gt_one_div_sq_le hez
    have h1 : (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) ≤
        4 * Real.log 4 / ((cutoffZ x / 2) * Real.log (cutoffZ x / 2)) := by
      calc (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2))
          = ∑ q ∈ Qz,
              if q.Prime ∧ cutoffZ x / 2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 := by
            refine sum_congr rfl fun q hq ↦ ?_
            rcases mem_filter.mp hq with ⟨hqP, _, hqz⟩
            symm
            exact ite_eq_left_iff.mpr fun hnot ↦
              False.elim (hnot ⟨(Nat.mem_primesLE.mp hqP).2, by linarith⟩)
        _ ≤ ∑' q : ℕ,
              if q.Prime ∧ cutoffZ x / 2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 :=
            (_root_.EulerProduct.summable_prime_gt_one_div_sq (cutoffZ x / 2)).sum_le_tsum Qz
              fun _ _ ↦ by split_ifs <;> positivity
        _ ≤ 4 * Real.log 4 / ((cutoffZ x / 2) * Real.log (cutoffZ x / 2)) := htail
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlogz (by linarith)))
  have hQz_l3 : (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) ≤
      (4 * Real.log 4 * 4) * (Real.iterLog 3 x / Real.iterLog 2 x) := by
    have hrew : (cutoffZ x / 2) * ((1 / 2 : ℝ) * Real.iterLog 3 x) =
        Real.iterLog 2 x / (4 * Real.iterLog 3 x) := by
      rw [cutoffZ_def]; have h3ne := hl3_pos.ne'; field_simp [h3ne]; norm_num
    rw [hrew] at hQz_sq
    refine hQz_sq.trans_eq ?_
    have h3ne := hl3_pos.ne'; have h2ne := hl2_pos.ne'
    field_simp [h3ne, h2ne]
  have hQz_le_1 : (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) ≤ 4 * Real.log 4 := by
    have h2z : 2 ≤ cutoffZ x / 2 := by linarith
    have hlog2 : Real.log 2 ≤ Real.log (cutoffZ x / 2) := Real.log_le_log two_pos h2z
    have h1 : (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) ≤
        4 * Real.log 4 / ((cutoffZ x / 2) * Real.log (cutoffZ x / 2)) := by
      calc (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2))
          = ∑ q ∈ Qz,
              if q.Prime ∧ cutoffZ x / 2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 := by
            refine sum_congr rfl fun q hq ↦ ?_
            rcases mem_filter.mp hq with ⟨hqP, _, hqz⟩
            symm
            exact ite_eq_left_iff.mpr fun hnot ↦
              False.elim (hnot ⟨(Nat.mem_primesLE.mp hqP).2, by linarith⟩)
        _ ≤ ∑' q : ℕ,
              if q.Prime ∧ cutoffZ x / 2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 :=
            (_root_.EulerProduct.summable_prime_gt_one_div_sq (cutoffZ x / 2)).sum_le_tsum Qz
              fun _ _ ↦ by split_ifs <;> positivity
        _ ≤ 4 * Real.log 4 / ((cutoffZ x / 2) * Real.log (cutoffZ x / 2)) :=
            _root_.EulerProduct.tsum_prime_gt_one_div_sq_le hez
    have hden : 1 ≤ (cutoffZ x / 2) * Real.log (cutoffZ x / 2) := by
      have := Real.half_le_log_two
      nlinarith [Real.log_pos one_lt_two]
    exact h1.trans (div_le_self (by positivity) hden)
  have htot_q2 : ∀ q ∈ Qz, (q : ℝ) ^ 2 / 2 ≤ ((q ^ 2).totient : ℝ) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq5, _⟩
    have hqp := (Nat.mem_primesLE.mp hqP).2
    rw [Nat.totient_prime_pow hqp (by decide : 0 < 2)]
    have h1 : q * q ≤ 2 * (q * (q - 1)) := by
      have hq_le : q ≤ 2 * (q - 1) := by omega
      calc q * q ≤ q * (2 * (q - 1)) := Nat.mul_le_mul_left q hq_le
        _ = 2 * (q * (q - 1)) := by ring
    have hcast : (q : ℝ) ^ 2 ≤ 2 * ((q ^ (2 - 1) * (q - 1) : ℕ) : ℝ) := by
      rw [show 2 - 1 = 1 by decide, pow_one]
      exact_mod_cast (by simpa [sq] using h1 : q ^ 2 ≤ 2 * (q * (q - 1)))
    linarith
  have hsingle_q : ∀ q ∈ Qz,
      (∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) ≤
      4 * C₁ * Real.iterLog 2 x / (q : ℝ) ^ 2 := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq5, _⟩
    have hq2_ge : 2 ≤ q ^ 2 := by nlinarith
    have htot_pos : (0 : ℝ) < (q ^ 2).totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hle_ap : (∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) ≤
        reciprocalPrimeClassSum (q ^ 2) 1 x := by
      rw [reciprocalPrimeClassSum_def]
      have hrew : (∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) =
          ∑ p ∈ Px.filter (fun p : ℕ ↦ (p : ℤ) ≡ 1 [ZMOD ((q ^ 2 : ℕ) : ℤ)]),
            (1 / (p : ℝ)) := by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [mem_filter, Px, Nat.mem_primesLE]
        refine and_congr_right fun ⟨_, hp⟩ ↦ ?_
        rw [← Nat.cast_one (R := ℤ), Int.natCast_modEq_iff, Nat.ModEq.comm,
          Nat.modEq_iff_dvd' hp.one_le]
      rw [hrew]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases mem_filter.mp hp with ⟨hpP, hmod⟩
      rcases Nat.mem_primesLE.mp hpP with ⟨hpx, hpp⟩
      exact Nat.mem_primesMod_iff.mpr ⟨hpp, (Nat.le_floor_iff hx0).mp hpx, hmod⟩
    have h1 := (hle_ap.trans (hAP (q ^ 2) hq2_ge 1 (Or.inl rfl) x hx3)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3x hC₁.le) htot_pos.le)
    have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (htot_q2 q hq))
    exact h2.trans_eq (by ring)
  have hJ1 : (∑ p ∈ Px, (κz p : ℝ) / (p : ℝ)) ≤ C_J1 * (1 + Real.iterLog 3 x) := by
    have hrew : (∑ p ∈ Px, (κz p : ℝ) / (p : ℝ)) =
        ∑ q ∈ Qz, ∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
      dsimp [κz]; rw [card_filter, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun q _ ↦ by split_ifs <;> simp [one_div]
    rw [hrew]
    calc (∑ q ∈ Qz, ∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0)
        ≤ ∑ q ∈ Qz, 4 * C₁ * Real.iterLog 2 x / (q : ℝ) ^ 2 := sum_le_sum hsingle_q
      _ = 4 * C₁ * Real.iterLog 2 x * ∑ q ∈ Qz, (1 / (q : ℝ) ^ 2) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 4 * C₁ * Real.iterLog 2 x *
            ((4 * Real.log 4 * 4) * (Real.iterLog 3 x / Real.iterLog 2 x)) :=
          mul_le_mul_of_nonneg_left hQz_l3 (by positivity)
      _ = 64 * C₁ * Real.log 4 * Real.iterLog 3 x := by
          have h2ne := hl2_pos.ne'; field_simp [h2ne]; ring
      _ ≤ C_J1 * (1 + Real.iterLog 3 x) := by
          have hcl0 : 0 ≤ C₁ * Real.log 4 :=
            mul_nonneg hC₁.le (Real.log_nonneg (by norm_num))
          have hcl3 : 0 ≤ C₁ * Real.log 4 * Real.iterLog 3 x :=
            mul_nonneg hcl0 hl3_pos.le
          have hsub : C_J1 * (1 + Real.iterLog 3 x) -
              64 * C₁ * Real.log 4 * Real.iterLog 3 x =
              128 * (C₁ * Real.log 4) + 64 * (C₁ * Real.log 4 * Real.iterLog 3 x) := by
            dsimp [C_J1]; ring
          linarith
  have hJ2_diag :
      (∑ p ∈ Px, (κz p : ℝ) ^ 2 / (p : ℝ)) ≤ C_J2 * (1 + Real.iterLog 3 x) := by
    have hrew : (∑ p ∈ Px, (κz p : ℝ) ^ 2 / (p : ℝ)) =
        ∑ q ∈ Qz, ∑ ℓ ∈ Qz, ∑ p ∈ Px,
          if q ^ 2 ∣ p - 1 ∧ ℓ ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0 := by
      have h1 : ∀ p ∈ Px, (κz p : ℝ) ^ 2 / (p : ℝ) =
          ∑ q ∈ Qz, ∑ ℓ ∈ Qz,
            if q ^ 2 ∣ p - 1 ∧ ℓ ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0 :=
        fun p _ ↦ by
          dsimp [κz]; rw [sq, card_filter, Nat.cast_sum, sum_mul, sum_div]
          refine sum_congr rfl fun q _ ↦ ?_
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun ℓ _ ↦ by
            by_cases hq : q ^ 2 ∣ p - 1 <;> by_cases hℓ : ℓ ^ 2 ∣ p - 1 <;>
              simp [hq, hℓ, one_div]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun q _ ↦ sum_comm
    have hdiag_split : ∀ q ∈ Qz,
        (∑ ℓ ∈ Qz, ∑ p ∈ Px,
            if q ^ 2 ∣ p - 1 ∧ ℓ ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) ≤
          (∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) +
            ∑ ℓ ∈ Qz.erase q,
              8 * C₁ * Real.iterLog 2 x / ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2) := by
      intro q hq
      rw [← add_sum_erase Qz _ hq]
      refine add_le_add (sum_le_sum fun p _ ↦ by simp only [and_self]; exact le_rfl)
        (sum_le_sum fun ℓ hℓ ↦ ?_)
      have hne : q ≠ ℓ := (ne_of_mem_erase hℓ).symm
      have hℓQ := mem_of_mem_erase hℓ
      have hqp := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      have hℓp := (Nat.mem_primesLE.mp (mem_filter.mp hℓQ).1).2
      have hq5 := (mem_filter.mp hq).2.1
      have hℓ5 := (mem_filter.mp hℓQ).2.1
      have hcop : Nat.Coprime (q ^ 2) (ℓ ^ 2) :=
        ((Nat.coprime_primes hqp hℓp).mpr hne).pow 2 2
      have hq2_ge : 25 ≤ q ^ 2 := by nlinarith
      have hℓ2_ge : 25 ≤ ℓ ^ 2 := by nlinarith
      have hd_ge : 2 ≤ q ^ 2 * ℓ ^ 2 := by nlinarith
      have htot_pos : (0 : ℝ) < (q ^ 2 * ℓ ^ 2).totient := by
        exact_mod_cast Nat.totient_pos.mpr (by positivity)
      have htot_ge :
          (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / 4 ≤ ((q ^ 2 * ℓ ^ 2).totient : ℝ) := by
        rw [Nat.totient_mul hcop]
        have hq2 := htot_q2 q hq
        have hℓ2 := htot_q2 ℓ hℓQ
        push_cast; nlinarith
      have hle_ap :
          (∑ p ∈ Px, if q ^ 2 ∣ p - 1 ∧ ℓ ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) ≤
          reciprocalPrimeClassSum (q ^ 2 * ℓ ^ 2) 1 x := by
        have hrew2 :
            (∑ p ∈ Px, if q ^ 2 ∣ p - 1 ∧ ℓ ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) =
            ∑ p ∈ Px.filter
                (fun p : ℕ ↦ (p : ℤ) ≡ 1 [ZMOD ((q ^ 2 * ℓ ^ 2 : ℕ) : ℤ)]),
              (1 / (p : ℝ)) := by
          rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
          ext p; simp only [mem_filter, Px, Nat.mem_primesLE]
          refine and_congr_right fun ⟨_, hp⟩ ↦ ?_
          rw [← Nat.cast_one (R := ℤ), Int.natCast_modEq_iff, Nat.ModEq.comm,
            Nat.modEq_iff_dvd' hp.one_le]
          exact ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩
        rw [hrew2, reciprocalPrimeClassSum_def]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
        rcases mem_filter.mp hp with ⟨hpP, hmod⟩
        rcases Nat.mem_primesLE.mp hpP with ⟨hpx, hpp⟩
        exact Nat.mem_primesMod_iff.mpr
          ⟨hpp, (Nat.cast_le.mpr hpx).trans (Nat.floor_le hx0), hmod⟩
      have h1 := (hle_ap.trans (hAP (q ^ 2 * ℓ ^ 2) hd_ge 1 (Or.inl rfl) x hx3)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3x hC₁.le) htot_pos.le)
      exact (h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        htot_ge)).trans_eq (by ring)
    rw [hrew]
    calc (∑ q ∈ Qz, ∑ ℓ ∈ Qz, ∑ p ∈ Px,
            if q ^ 2 ∣ p - 1 ∧ ℓ ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0)
        ≤ ∑ q ∈ Qz, ((∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) +
            ∑ ℓ ∈ Qz.erase q,
              8 * C₁ * Real.iterLog 2 x / ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2)) :=
          sum_le_sum hdiag_split
      _ ≤ ∑ q ∈ Qz, ((∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) +
            ∑ ℓ ∈ Qz, 8 * C₁ * Real.iterLog 2 x / ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2)) :=
          sum_le_sum fun q _ ↦ add_le_add le_rfl
            (sum_le_sum_of_subset_of_nonneg (erase_subset q Qz) fun _ _ _ ↦ by positivity)
      _ = (∑ q ∈ Qz, ∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0) +
            8 * C₁ * Real.iterLog 2 x * (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) *
              (∑ ℓ ∈ Qz, (1 / (ℓ : ℝ) ^ 2)) := by
          rw [sum_add_distrib]; congr 1
          calc (∑ q ∈ Qz, ∑ ℓ ∈ Qz,
                  8 * C₁ * Real.iterLog 2 x / ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2))
              = ∑ q ∈ Qz, (8 * C₁ * Real.iterLog 2 x * (1 / (q : ℝ) ^ 2)) *
                  ∑ ℓ ∈ Qz, (1 / (ℓ : ℝ) ^ 2) := by
                refine sum_congr rfl fun q _ ↦ ?_
                rw [Finset.mul_sum]; refine sum_congr rfl fun ℓ _ ↦ by ring
            _ = (∑ q ∈ Qz, 8 * C₁ * Real.iterLog 2 x * (1 / (q : ℝ) ^ 2)) *
                  ∑ ℓ ∈ Qz, (1 / (ℓ : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
            _ = 8 * C₁ * Real.iterLog 2 x * (∑ q ∈ Qz, (1 / (q : ℝ) ^ 2)) *
                  ∑ ℓ ∈ Qz, (1 / (ℓ : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ C_J1 * (1 + Real.iterLog 3 x) +
            8 * C₁ * Real.iterLog 2 x *
              ((4 * Real.log 4 * 4) * (Real.iterLog 3 x / Real.iterLog 2 x)) *
              (4 * Real.log 4) := by
          refine add_le_add ?_ ?_
          · calc (∑ q ∈ Qz, ∑ p ∈ Px, if q ^ 2 ∣ p - 1 then (1 / (p : ℝ)) else 0)
                = ∑ p ∈ Px, (κz p : ℝ) / (p : ℝ) := by
                  rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
                  dsimp [κz]; rw [card_filter, Nat.cast_sum, sum_div]
                  refine sum_congr rfl fun q _ ↦ by split_ifs <;> simp [one_div]
              _ ≤ C_J1 * (1 + Real.iterLog 3 x) := hJ1
          · refine mul_le_mul (mul_le_mul_of_nonneg_left hQz_l3 (by positivity)) hQz_le_1
              (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C_J1 * (1 + Real.iterLog 3 x) + 512 * C₁ * (Real.log 4) ^ 2 * Real.iterLog 3 x := by
          have h2ne := hl2_pos.ne'; field_simp [h2ne]; ring
      _ ≤ C_J2 * (1 + Real.iterLog 3 x) := by
          have hcl2 : 0 ≤ C₁ * (Real.log 4) ^ 2 := by positivity
          have hcl23 : 0 ≤ C₁ * (Real.log 4) ^ 2 * Real.iterLog 3 x :=
            mul_nonneg hcl2 hl3_pos.le
          have hsub : C_J2 * (1 + Real.iterLog 3 x) -
              (C_J1 * (1 + Real.iterLog 3 x) +
                512 * C₁ * (Real.log 4) ^ 2 * Real.iterLog 3 x) =
              1024 * (C₁ * (Real.log 4) ^ 2) +
                512 * (C₁ * (Real.log 4) ^ 2 * Real.iterLog 3 x) := by
            dsimp [C_J2, C_J1]; ring
          linarith
  have hP_pr : ∀ p ∈ Px, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hL3_ge1 : 1 ≤ 1 + Real.iterLog 3 x := by linarith [hl3_pos]
  have hJ_sq := sum_sq_Jz_bound Px κz hP_pr hx0 hfl_pos hdiv_fl hL3_ge1 hJ1 hJ2_diag
  rw [integral_unifIntMeasure hx1]
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊,
      (∑ q ∈ (Nat.primesLE (n + 1)).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        if (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) then (1 : ℝ) else 0) ≤
        Jz n := fun n hn ↦ by
    have hn_le : n ≤ ⌊x⌋₊ := (mem_Icc.mp hn).2
    have hsub_Q :
        (Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)) ∩
        (Nat.primesLE (n + 1)).filter (fun q ↦ ∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) ⊆
          Qz := by
      intro q hq
      rcases mem_inter.mp hq with ⟨hq1, hq2⟩
      rcases mem_filter.mp hq1 with ⟨hqP, hq5, hqz⟩
      rcases mem_filter.mp hq2 with ⟨_, p, hp_pf, hqd⟩
      have hqp := (Nat.mem_primesLE.mp hqP).2
      have hpn : p ≤ n := Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp_pf)
      have hqp_le : q ≤ p := (Nat.le_self_pow (by decide) q).trans
        ((Nat.le_of_dvd (Nat.sub_pos_of_lt
          (Nat.prime_of_mem_primeFactors hp_pf).one_lt) hqd).trans
          (Nat.sub_le p 1))
      exact mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hqp_le.trans (hpn.trans hn_le), hqp⟩, hq5, hqz⟩
    calc (∑ q ∈ (Nat.primesLE (n + 1)).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
            if (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) then (1 : ℝ) else 0)
        ≤ ∑ q ∈ Qz,
            if (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) then (1 : ℝ) else 0 := by
          rw [← sum_filter, ← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun _ _ _ ↦ by norm_num)
          rcases mem_filter.mp hq with ⟨hq1, hqex⟩
          have hqQz :=
            hsub_Q (mem_inter.mpr ⟨hq1, mem_filter.mpr ⟨(mem_filter.mp hq1).1, hqex⟩⟩)
          exact mem_filter.mpr ⟨hqQz, hqex⟩
      _ ≤ ∑ q ∈ Qz, ∑ p ∈ Px, if p ∣ n ∧ q ^ 2 ∣ p - 1 then (1 : ℝ) else 0 := by
          refine sum_le_sum fun q _ ↦ ?_
          by_cases h : ∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1
          · obtain ⟨p, hp_pf, hqd⟩ := h
            have hp_dvd := Nat.dvd_of_mem_primeFactors hp_pf
            have hp_mem : p ∈ Px := Nat.mem_primesLE.mpr
              ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 hp_dvd).trans hn_le,
                Nat.prime_of_mem_primeFactors hp_pf⟩
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨p, hp_pf, hqd⟩ hnot]
            have hf : (1 : ℝ) = if p ∣ n ∧ q ^ 2 ∣ p - 1 then (1 : ℝ) else 0 := by
              simp [hp_dvd, hqd]
            exact le_trans (le_of_eq hf)
              (single_le_sum
                (f := fun p' ↦ if p' ∣ n ∧ q ^ 2 ∣ p' - 1 then (1 : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> norm_num) hp_mem)
          · rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
            exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      _ = Jz n := by
          rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
          by_cases hd : p ∣ n
          · dsimp [Jz, κz]; rw [card_filter, Nat.cast_sum]
            simp only [hd, true_and, ↓reduceIte]
            exact sum_congr rfl fun q _ ↦ by split_ifs <;> norm_num
          · simp [hd]
  calc (∑ n ∈ Icc 1 ⌊x⌋₊, (∑ q ∈ (Nat.primesLE (n + 1)).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
          if (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) then (1 : ℝ) else 0) ^ 2) /
        (⌊x⌋₊ : ℝ)
      ≤ (∑ n ∈ Icc 1 ⌊x⌋₊, Jz n ^ 2) / (⌊x⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right
          (sum_le_sum fun n hn ↦ pow_le_pow_left₀
            (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (hpt n hn) 2) hfl_pos.le
    _ ≤ (2 * C_J2 + 2 * C_J1 ^ 2) * (1 + Real.iterLog 3 x) ^ 2 := hJ_sq
    _ ≤ (2 * C_J2 + 2 * C_J1 ^ 2 + 1) * (1 + Real.iterLog 3 x) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Third part of Lemma `lem:groups` (`eq:elementaryLtwo`): for `2 ≤ r ≤ K`,
`E_r(n) - (C_r(n) - C_{r+1}(n))` has `L^2(P_x)` norm bounded by `O_K((log_3 x)^2)`. -/
theorem integral_sq_elemAbelianSylow_sub_occupancy_le (K r : ℕ) (hr : 2 ≤ r) (hrK : r ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∫ n, ((elemAbelianSylowCount r n : ℝ) -
        ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
          occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)) ^ 2 ∂unifIntMeasure x ≤
        C * (1 + Real.iterLog 3 x) ^ 2 := by
  obtain ⟨C_sq, hC_sq, hsq_ev⟩ := integral_sq_squarefullPrimeCount_le
  obtain ⟨C_lg, hC_lg, hlg_ev⟩ := largeOutput_elemAbelian_sq_le
  refine ⟨4 * 4 + 4 * C_sq + 4 * 3 + 4 * C_lg + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0,
    hsq_ev, smallOutput_elemAbelian_sq_le K, hlg_ev] with x hx1 hl3 hsq_x hsm_x hlg_x
  let E2_fn : ℕ → ℝ := fun n ↦
    (((Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)).card : ℝ)
  let Sm_fn : ℕ → ℝ := fun n ↦
    ∑ q ∈ (Nat.primesLE ⌊cutoffZ x⌋₊).filter
        (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
      if posClassWitnessCount q
          (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K
      then (1 : ℝ) else 0
  let Lg_fn : ℕ → ℝ := fun n ↦
    ∑ q ∈ (Nat.primesLE (n + 1)).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
      if (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) then (1 : ℝ) else 0
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((elemAbelianSylowCount r n : ℝ) -
        ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
          occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)) ^ 2 ≤
        4 * (2 : ℝ) ^ 2 + 4 * (E2_fn n) ^ 2 + 4 * (Sm_fn n) ^ 2 + 4 * (Lg_fn n) ^ 2 :=
    fun n hn ↦ by
      classical
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have htot_pos : 0 < n.totient := Nat.totient_pos.mpr hn1
      let A := n.totient.primeFactors.filter (fun q ↦
        ∃ S : Sylow q (ZMod n)ˣ, Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q))))
      let B := (Nat.primesLE (n + 1)).filter
        (fun q : ℕ ↦ 5 ≤ q ∧ posClassWitnessCount q n = r)
      let E23 : Finset ℕ := {2, 3}
      let E2 := (Nat.primesLE (n + 1)).filter (fun q ↦ q ^ 2 ∣ n)
      let Zsm := (Nat.primesLE ⌊cutoffZ x⌋₊).filter
        (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
      let Esm := Zsm.filter (fun q ↦ posClassWitnessCount q
        (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K)
      let Elg := ((Nat.primesLE (n + 1)).filter
        (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))).filter
          (fun q ↦ ∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1)
      have hA_eq : (elemAbelianSylowCount r n : ℝ) = (A.card : ℝ) := by
        rw [elemAbelianSylowCount_def]
      have hB_eq : ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
          occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n) = (B.card : ℝ) := by
        rw [occupancyCount_def, occupancyCount_def, Nat.cast_sum, Nat.cast_sum,
          ← sum_sub_distrib]
        have hrew : (∑ q ∈ (Nat.primesLE (n + 1)).filter (5 ≤ ·),
              ((occupancyIndicator
                  (Sum.inl ⟨r - 2, by omega⟩ : Fin (K + 1) ⊕ Unit) q n : ℝ) -
                (occupancyIndicator
                  (Sum.inl ⟨r - 1, by omega⟩ : Fin (K + 1) ⊕ Unit) q n : ℝ))) =
            ∑ q ∈ (Nat.primesLE (n + 1)).filter (5 ≤ ·),
              if posClassWitnessCount q n = r then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun q _ ↦ ?_
          simp only [occupancyIndicator_inl,
            show r - 2 + 2 = r by omega, show r - 1 + 2 = r + 1 by omega]
          by_cases heq : posClassWitnessCount q n = r
          · simp [heq]
          · by_cases hle : r ≤ posClassWitnessCount q n
            · have : r + 1 ≤ posClassWitnessCount q n := by omega
              simp [hle, this, heq]
            · have : ¬ r + 1 ≤ posClassWitnessCount q n := by omega
              simp [hle, this, heq]
        rw [hrew, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hset : ((Nat.primesLE (n + 1)).filter (5 ≤ ·)).filter
            (fun q ↦ posClassWitnessCount q n = r) = B := by ext q; simp [B, and_assoc]
        rw [hset]
      have hA_sub : A ⊆ B ∪ (E23 ∪ (E2 ∪ (Esm ∪ Elg))) := fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hq_tot, hsy⟩
        have hqp := Nat.prime_of_mem_primeFactors hq_tot
        have hqn : q ≤ n := (Nat.le_of_dvd htot_pos
          (Nat.dvd_of_mem_primeFactors hq_tot)).trans (Nat.totient_le n)
        have hqP : q ∈ Nat.primesLE (n + 1) := Nat.mem_primesLE.mpr ⟨by omega, hqp⟩
        by_cases hq5 : 5 ≤ q
        · have hq2 : q ≠ 2 := by omega
          obtain ⟨hcnt, _, _⟩ :=
            (exists_sylow_zmod_units_iso_elemAbelian_iff hn1 hqp hq2).mp hsy
          by_cases hq2d : q ^ 2 ∣ n
          · exact mem_union_right _ (mem_union_right _
              (mem_union_left _ (mem_filter.mpr ⟨hqP, hq2d⟩)))
          · simp only [hq2d, ↓reduceIte, add_zero] at hcnt
            exact mem_union_left _ (mem_filter.mpr ⟨hqP, hq5, hcnt⟩)
        · have hq23 : q = 2 ∨ q = 3 := by
            have := hqp.two_le
            interval_cases q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hqp (by decide)
          rcases hq23 with rfl | rfl
          · exact mem_union_right _ (mem_union_left _ (by simp [E23]))
          · exact mem_union_right _ (mem_union_left _ (by simp [E23]))
      have hB_sub : B ⊆ A ∪ (E23 ∪ (E2 ∪ (Esm ∪ Elg))) := fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, hq5, hcnt⟩
        have hqp := (Nat.mem_primesLE.mp hqP).2
        have hq2 : q ≠ 2 := by omega
        by_cases hq2d : q ^ 2 ∣ n
        · exact mem_union_right _ (mem_union_right _
            (mem_union_left _ (mem_filter.mpr ⟨hqP, hq2d⟩)))
        · by_cases hqex : ∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1
          · by_cases hqz : (q : ℝ) < cutoffZ x
            · have hq_fl : q ≤ ⌊cutoffZ x⌋₊ := by
                by_contra hgt; push Not at hgt
                have h1 : (⌊cutoffZ x⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast hgt
                linarith [Nat.lt_floor_add_one (cutoffZ x)]
              have hqZ : q ∈ Zsm :=
                mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_fl, hqp⟩, hq5, hqz⟩
              have hle_K : posClassWitnessCount q
                  (∏ p ∈ n.primeFactors.filter
                    (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) ≤ K :=
                (posClassWitnessCount_truncProd_le (cutoffY x) q n).trans (by omega)
              exact mem_union_right _ (mem_union_right _ (mem_union_right _
                (mem_union_left _ (mem_filter.mpr ⟨hqZ, hle_K⟩))))
            · have hqz_ge : cutoffZ x ≤ (q : ℝ) := not_lt.mp hqz
              exact mem_union_right _ (mem_union_right _ (mem_union_right _
                (mem_union_right _
                  (mem_filter.mpr ⟨mem_filter.mpr ⟨hqP, hq5, hqz_ge⟩, hqex⟩))))
          · have hq3d : ¬ q ^ 3 ∣ n :=
              fun hd3 ↦ hq2d ((Nat.pow_dvd_pow q (by decide : 2 ≤ 3)).trans hd3)
            have hp_all : ∀ p ∈ n.primeFactors, ¬ q ^ 2 ∣ p - 1 := fun p hp hpd ↦
              hqex ⟨p, hp, hpd⟩
            have hsy := (exists_sylow_zmod_units_iso_elemAbelian_iff (r := r) hn1 hqp hq2).mpr
              ⟨by simp [hq2d, hcnt], hq3d, hp_all⟩
            have hq1 : 1 ≤ posClassWitnessCount q n := by omega
            have hq_tot : q ∈ n.totient.primeFactors := by
              obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp
                (by rw [posClassWitnessCount_def] at hq1; exact hq1)
              rcases mem_filter.mp hp_mem with ⟨hp_pf, hmod⟩
              have hpp := Nat.prime_of_mem_primeFactors hp_pf
              have hqd_p : q ∣ p - 1 := (Nat.modEq_iff_dvd' hpp.one_le).mp hmod.symm
              have hqd_tot : q ∣ n.totient := by
                have hp_tot : p - 1 ∣ n.totient := by
                  have hdiv_p : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
                  rw [← Nat.totient_prime hpp]
                  exact Nat.totient_dvd_of_dvd hdiv_p
                exact hqd_p.trans hp_tot
              exact Nat.mem_primeFactors.mpr ⟨hqp, hqd_tot, htot_pos.ne'⟩
            exact mem_union_left _ (mem_filter.mpr ⟨hq_tot, hsy⟩)
      have hcard_le_err : ∀ (X Y : Finset ℕ), X ⊆ Y ∪ (E23 ∪ (E2 ∪ (Esm ∪ Elg))) →
          (X.card : ℝ) ≤ (Y.card : ℝ) + 2 + E2_fn n + Sm_fn n + Lg_fn n :=
        fun X Y hsub ↦ by
        have h1 : X.card ≤ Y.card + (E23.card + (E2.card + (Esm.card + Elg.card))) :=
          (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
            ((card_union_le _ _).trans (Nat.add_le_add_left
              ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _))
        have hE23 : (E23.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
        have hE2_eq : (E2.card : ℝ) = E2_fn n := rfl
        have hEsm_eq : (Esm.card : ℝ) = Sm_fn n := by
          dsimp [Esm, Sm_fn]; rw [card_filter, Nat.cast_sum]
          refine sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        have hElg_eq : (Elg.card : ℝ) = Lg_fn n := by
          dsimp [Elg, Lg_fn]; rw [card_filter, Nat.cast_sum]
          refine sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        have h1R : (X.card : ℝ) ≤
            (Y.card : ℝ) + ((E23.card : ℝ) +
              ((E2.card : ℝ) + ((Esm.card : ℝ) + (Elg.card : ℝ)))) := by
          exact_mod_cast h1
        linarith
      have hAB := hcard_le_err A B hA_sub
      have hBA := hcard_le_err B A hB_sub
      have habs : |(elemAbelianSylowCount r n : ℝ) -
          ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
            occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)| ≤
          2 + E2_fn n + Sm_fn n + Lg_fn n := by
        rw [hA_eq, hB_eq, abs_sub_le_iff]; constructor <;> linarith
      have hsq4 : ∀ a b c d : ℝ,
          (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
        intro a b c d
        have h1 := sq_nonneg (a - b); have h2 := sq_nonneg (a - c); have h3 := sq_nonneg (a - d)
        have h4 := sq_nonneg (b - c); have h5 := sq_nonneg (b - d); have h6 := sq_nonneg (c - d)
        linarith
      calc ((elemAbelianSylowCount r n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)) ^ 2
          = |(elemAbelianSylowCount r n : ℝ) -
              ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
                occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 + E2_fn n + Sm_fn n + Lg_fn n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 4 * (2 : ℝ) ^ 2 + 4 * (E2_fn n) ^ 2 + 4 * (Sm_fn n) ^ 2 + 4 * (Lg_fn n) ^ 2 :=
            hsq4 _ _ _ _
  have hint_le : ∫ n, ((elemAbelianSylowCount r n : ℝ) -
        ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
          occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)) ^ 2 ∂unifIntMeasure x ≤
      ∫ n, (4 * (2 : ℝ) ^ 2 + 4 * (E2_fn n) ^ 2 + 4 * (Sm_fn n) ^ 2 + 4 * (Lg_fn n) ^ 2)
        ∂unifIntMeasure x := by
    rw [integral_unifIntMeasure hx1, integral_unifIntMeasure hx1]
    exact div_le_div_of_nonneg_right (sum_le_sum hpt) (by positivity)
  rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
    integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
    integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have h1sq : (1 : ℝ) ≤ (1 + Real.iterLog 3 x) ^ 2 := by nlinarith
  have hterm1 : 4 * (2 : ℝ) ^ 2 + 4 * C_sq + 4 * 3 ≤
      (4 * 4 + 4 * C_sq + 4 * 3) * (1 + Real.iterLog 3 x) ^ 2 := by
    nlinarith
  nlinarith

/-- Combining `GroupCounts`, `Truncation`, and `eq:elementaryLtwo`: every coordinate
`(T(n) - \widehat{T}(n))_i` (`i : Fin (K + 1)`) has `L^2(P_x)` norm bounded by
`O_K((1 + log_4 x)^4 + (log_2 x / log_3 x)^(2/3) + (1 + log_3 x)^2)`. -/
theorem integral_sq_arithCoordVec_sub_truncArithCoordVec_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1),
      ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x ≤
        C * ((1 + Real.iterLog 4 x) ^ 4 +
          (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) +
          (1 + Real.iterLog 3 x) ^ 2) := by
  obtain ⟨Cw, hCw, hw_ev⟩ := integral_sq_nonCyclicSylow_sub_occupancy_le K hK
  obtain ⟨Cc, hCc, hc_ev⟩ := integral_sq_commonTotientDedekind_sub_occupancy_le K
  obtain ⟨Ct1, hCt1, ht1_ev⟩ := integral_sq_occupancyCount_sub_trunc_le K hK
  obtain ⟨Ct2, hCt2, ht2_ev⟩ := integral_sq_occupancyCount_sub_trunc_le (K + 1) (by omega)
  have he_ev : ∀ (r : ℕ) (hr : 2 ≤ r) (hrK : r ≤ K),
      ∃ C > 0, ∀ᶠ x : ℝ in atTop,
        ∫ n, ((elemAbelianSylowCount r n : ℝ) -
          ((occupancyCount (K + 1) (Sum.inl ⟨r - 2, by omega⟩) n : ℝ) -
            occupancyCount (K + 1) (Sum.inl ⟨r - 1, by omega⟩) n)) ^ 2 ∂unifIntMeasure x ≤
          C * (1 + Real.iterLog 3 x) ^ 2 :=
    fun r hr hrK ↦ integral_sq_elemAbelianSylow_sub_occupancy_le K r hr hrK
  choose Ce hCe he_ev_fn using he_ev
  let CeMax : ℝ := ∑ i : Fin (K + 1),
    if h2 : 2 ≤ i.1 then Ce i.1 h2 (Nat.lt_succ_iff.mp i.2) else 0
  have he_all : ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1), 2 ≤ i.1 →
      ∫ n, ((elemAbelianSylowCount i.1 n : ℝ) -
        ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
          occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) ^ 2 ∂unifIntMeasure x ≤
        CeMax * (1 + Real.iterLog 3 x) ^ 2 := by
    have hfin : ∀ i : Fin (K + 1),
        ∀ᶠ x : ℝ in atTop, 2 ≤ i.1 →
          ∫ n, ((elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) ^ 2
            ∂unifIntMeasure x ≤
            CeMax * (1 + Real.iterLog 3 x) ^ 2 := fun i ↦ by
      by_cases h2 : 2 ≤ i.1
      · filter_upwards [he_ev_fn i.1 h2 (Nat.lt_succ_iff.mp i.2)] with x hx _
        have hle : Ce i.1 h2 (Nat.lt_succ_iff.mp i.2) ≤ CeMax := by
          refine (single_le_sum (f := fun j : Fin (K + 1) ↦
            if h : 2 ≤ j.1 then Ce j.1 h (Nat.lt_succ_iff.mp j.2) else 0)
            (fun j _ ↦ by split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl])
            (mem_univ i)).trans' ?_
          split_ifs; rfl
        exact hx.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
      · filter_upwards with _ h2'; exact absurd h2' h2
    exact Filter.eventually_all.mpr hfin
  have hCeMax_nn : 0 ≤ CeMax := sum_nonneg fun j _ ↦ by
    split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl]
  let Ctot : ℝ := 2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1
  refine ⟨Ctot, by positivity, ?_⟩
  filter_upwards [hw_ev, hc_ev, ht1_ev, ht2_ev, he_all,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 0,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 0] with
    x hw hc ht1 ht2 he hl3 hl4 hl2 i
  let E_tot : ℝ := (1 + Real.iterLog 4 x) ^ 4 +
    (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) + (1 + Real.iterLog 3 x) ^ 2
  let E_tr : ℝ := (1 + Real.iterLog 4 x) ^ 4 +
    (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ)
  have h1_nn : 0 ≤ (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg hl2 hl3) _
  have h4_nn : 0 ≤ (1 + Real.iterLog 4 x) ^ 4 := by positivity
  have h3_ge1 : 1 ≤ (1 + Real.iterLog 3 x) ^ 2 := by
    have : 1 ≤ 1 + Real.iterLog 3 x := le_add_of_nonneg_right hl3
    nlinarith
  have hE_ge1 : 1 ≤ E_tot :=
    le_add_of_nonneg_of_le (add_nonneg h4_nn h1_nn) h3_ge1
  have hE_nn : 0 ≤ E_tot := zero_le_one.trans hE_ge1
  have hT_bd : E_tr ≤ E_tot :=
    le_add_of_nonneg_right (sq_nonneg (1 + Real.iterLog 3 x))
  have hL3_bd : (1 + Real.iterLog 3 x) ^ 2 ≤ E_tot :=
    le_add_of_nonneg_left (add_nonneg h4_nn h1_nn)
  by_cases h0 : i.1 = 0
  · have hdiff : ∀ n : ℕ, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ≤
        2 * ((nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 +
          2 * ((occupancyCount K (Sum.inl ⟨0, hK⟩) n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, hK⟩) n) ^ 2 :=
      fun n ↦ by
        have h_a : arithCoordVec K n i = (nonCyclicSylowCount n : ℝ) := by
          rw [arithCoordVec_def]; dsimp only; split_ifs; rfl
        have h_t : truncArithCoordVec K x n i =
            (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, hK⟩) n : ℝ) := by
          rw [truncArithCoordVec_def]; dsimp only; split_ifs <;> first | rfl | omega
        rw [h_a, h_t]
        have : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
          nlinarith [sq_nonneg (a + b)]
        have heq : (nonCyclicSylowCount n : ℝ) -
              (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, hK⟩) n : ℝ) =
            ((nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n) +
              ((occupancyCount K (Sum.inl ⟨0, hK⟩) n : ℝ) -
                truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inl ⟨0, hK⟩) n) := by ring
        calc ((nonCyclicSylowCount n : ℝ) -
                (truncOccupancyCount K (cutoffY x) (cutoffQ x)
                  (Sum.inl ⟨0, hK⟩) n : ℝ)) ^ 2
            = (((nonCyclicSylowCount n : ℝ) - occupancyCount K (Sum.inl ⟨0, hK⟩) n) -
                (-((occupancyCount K (Sum.inl ⟨0, hK⟩) n : ℝ) -
                  truncOccupancyCount K (cutoffY x) (cutoffQ x)
                    (Sum.inl ⟨0, hK⟩) n))) ^ 2 := by ring
          _ ≤ 2 * ((nonCyclicSylowCount n : ℝ) -
                  occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 +
                2 * (-((occupancyCount K (Sum.inl ⟨0, hK⟩) n : ℝ) -
                  truncOccupancyCount K (cutoffY x) (cutoffQ x)
                    (Sum.inl ⟨0, hK⟩) n)) ^ 2 := this _ _
          _ = _ := by ring
    have hint :
        ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x ≤
        2 * ∫ n, ((nonCyclicSylowCount n : ℝ) -
          occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 ∂unifIntMeasure x +
        2 * ∫ n, ((occupancyCount K (Sum.inl ⟨0, hK⟩) n : ℝ) -
          truncOccupancyCount K (cutoffY x) (cutoffQ x)
            (Sum.inl ⟨0, hK⟩) n) ^ 2 ∂unifIntMeasure x := by
      calc ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x
          ≤ ∫ n, (2 * ((nonCyclicSylowCount n : ℝ) -
                occupancyCount K (Sum.inl ⟨0, hK⟩) n) ^ 2 +
              2 * ((occupancyCount K (Sum.inl ⟨0, hK⟩) n : ℝ) -
                truncOccupancyCount K (cutoffY x) (cutoffQ x)
                  (Sum.inl ⟨0, hK⟩) n) ^ 2) ∂unifIntMeasure x :=
            integral_mono (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _) hdiff
        _ = _ := by
            rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
              integral_const_mul, integral_const_mul]
    have ht_i := ht1 (Sum.inl ⟨0, hK⟩)
    have hCw_bd : 2 * Cw ≤ 2 * Cw * E_tot := by
      calc 2 * Cw = (2 * Cw) * 1 := by ring
        _ ≤ (2 * Cw) * E_tot := mul_le_mul_of_nonneg_left hE_ge1 (by linarith)
    have hCt1_bd : 2 * (Ct1 * E_tr) ≤ 2 * Ct1 * E_tot := by
      rw [mul_assoc 2 Ct1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_bd hCt1.le) (by norm_num)
    have hCtot_bd : 2 * Cw * E_tot + 2 * Ct1 * E_tot ≤ Ctot * E_tot := by
      dsimp [Ctot]
      have : 2 * Cw + 2 * Ct1 ≤ 2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1 := by
        have : 0 ≤ CeMax := sum_nonneg fun j _ ↦ by
          split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl]
        linarith
      calc 2 * Cw * E_tot + 2 * Ct1 * E_tot = (2 * Cw + 2 * Ct1) * E_tot := by ring
        _ ≤ (2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1) * E_tot :=
            mul_le_mul_of_nonneg_right this hE_nn
    linarith
  · by_cases h1 : i.1 = 1
    · have hdiff : ∀ n : ℕ, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ≤
          2 * ((commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n) ^ 2 +
            2 * ((occupancyCount K (Sum.inr ()) n : ℝ) -
              truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n) ^ 2 :=
        fun n ↦ by
          have h_a : arithCoordVec K n i = (commonTotientDedekindPrimes n : ℝ) := by
            rw [arithCoordVec_def]; dsimp only; split_ifs; rfl
          have h_t : truncArithCoordVec K x n i =
              (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n : ℝ) := by
            rw [truncArithCoordVec_def]; dsimp only; split_ifs; rfl
          rw [h_a, h_t]
          have : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
            nlinarith [sq_nonneg (a + b)]
          calc ((commonTotientDedekindPrimes n : ℝ) -
                  (truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n : ℝ)) ^ 2
              = (((commonTotientDedekindPrimes n : ℝ) - occupancyCount K (Sum.inr ()) n) -
                  (-((occupancyCount K (Sum.inr ()) n : ℝ) -
                    truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n))) ^ 2 := by ring
            _ ≤ 2 * ((commonTotientDedekindPrimes n : ℝ) -
                  occupancyCount K (Sum.inr ()) n) ^ 2 +
                2 * (-((occupancyCount K (Sum.inr ()) n : ℝ) -
                  truncOccupancyCount K (cutoffY x) (cutoffQ x) (Sum.inr ()) n)) ^ 2 := this _ _
            _ = _ := by ring
      have hint :
          ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x ≤
          2 * ∫ n, ((commonTotientDedekindPrimes n : ℝ) -
            occupancyCount K (Sum.inr ()) n) ^ 2 ∂unifIntMeasure x +
          2 * ∫ n, ((occupancyCount K (Sum.inr ()) n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x)
              (Sum.inr ()) n) ^ 2 ∂unifIntMeasure x := by
        calc ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x
            ≤ ∫ n, (2 * ((commonTotientDedekindPrimes n : ℝ) -
                  occupancyCount K (Sum.inr ()) n) ^ 2 +
                2 * ((occupancyCount K (Sum.inr ()) n : ℝ) -
                  truncOccupancyCount K (cutoffY x) (cutoffQ x)
                    (Sum.inr ()) n) ^ 2) ∂unifIntMeasure x :=
              integral_mono (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _) hdiff
          _ = _ := by
              rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
                integral_const_mul, integral_const_mul]
      have ht_i := ht1 (Sum.inr ())
      have hCc_bd : 2 * Cc ≤ 2 * Cc * E_tot := by
        calc 2 * Cc = (2 * Cc) * 1 := by ring
          _ ≤ (2 * Cc) * E_tot := mul_le_mul_of_nonneg_left hE_ge1 (by linarith)
      have hCt1_bd : 2 * (Ct1 * E_tr) ≤ 2 * Ct1 * E_tot := by
        rw [mul_assoc 2 Ct1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_bd hCt1.le) (by norm_num)
      have hCtot_bd : 2 * Cc * E_tot + 2 * Ct1 * E_tot ≤ Ctot * E_tot := by
        dsimp [Ctot]
        have : 2 * Cc + 2 * Ct1 ≤ 2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1 := by
          have : 0 ≤ CeMax := sum_nonneg fun j _ ↦ by
            split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl]
          linarith
        calc 2 * Cc * E_tot + 2 * Ct1 * E_tot = (2 * Cc + 2 * Ct1) * E_tot := by ring
          _ ≤ (2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1) * E_tot :=
              mul_le_mul_of_nonneg_right this hE_nn
      linarith
    · have h2 : 2 ≤ i.1 := by omega
      have hdiff : ∀ n : ℕ, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ≤
          3 * ((elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) ^ 2 +
          3 * ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 2, by omega⟩) n) ^ 2 +
          3 * ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n) ^ 2 := fun n ↦ by
        have h_a : arithCoordVec K n i = (elemAbelianSylowCount i.1 n : ℝ) := by
          rw [arithCoordVec_def]; dsimp only; split_ifs; rfl
        have h_t : truncArithCoordVec K x n i =
            (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) := by
          rw [truncArithCoordVec_def]; dsimp only; split_ifs; rfl
        rw [h_a, h_t]
        have h3 : ∀ a b c : ℝ, (a + b - c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
          fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
        have heq : (elemAbelianSylowCount i.1 n : ℝ) -
              ((truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                  (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
                (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                  (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ)) =
            ((elemAbelianSylowCount i.1 n : ℝ) -
              ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
                occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) +
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                (Sum.inl ⟨i.1 - 2, by omega⟩) n) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
              truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                (Sum.inl ⟨i.1 - 1, by omega⟩) n) := by ring
        rw [heq]; exact h3 _ _ _
      have hint :
          ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x ≤
          3 * ∫ n, ((elemAbelianSylowCount i.1 n : ℝ) -
            ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
              occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) ^ 2
            ∂unifIntMeasure x +
          3 * ∫ n, ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 2, by omega⟩) n) ^ 2 ∂unifIntMeasure x +
          3 * ∫ n, ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
            truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
              (Sum.inl ⟨i.1 - 1, by omega⟩) n) ^ 2 ∂unifIntMeasure x := by
        calc ∫ n, (arithCoordVec K n i - truncArithCoordVec K x n i) ^ 2 ∂unifIntMeasure x
            ≤ ∫ n, (3 * ((elemAbelianSylowCount i.1 n : ℝ) -
                  ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
                    occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n)) ^ 2 +
                3 * ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 2, by omega⟩) n : ℝ) -
                  truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                    (Sum.inl ⟨i.1 - 2, by omega⟩) n) ^ 2 +
                3 * ((occupancyCount (K + 1) (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) -
                  truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
                    (Sum.inl ⟨i.1 - 1, by omega⟩) n) ^ 2) ∂unifIntMeasure x :=
              integral_mono (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _) hdiff
          _ = _ := by
              rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
                integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _),
                integral_const_mul, integral_const_mul, integral_const_mul]
      have he_i := he i h2
      have ht_i1 := ht2 (Sum.inl ⟨i.1 - 2, by omega⟩)
      have ht_i2 := ht2 (Sum.inl ⟨i.1 - 1, by omega⟩)
      have hCe_nn : 0 ≤ CeMax := sum_nonneg fun j _ ↦ by
        split_ifs with hj <;> [exact (hCe j.1 hj _).le; exact le_rfl]
      have hCe_bd : 3 * (CeMax * (1 + Real.iterLog 3 x) ^ 2) ≤ 3 * CeMax * E_tot := by
        rw [mul_assoc 3 CeMax]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3_bd hCe_nn) (by norm_num)
      have hCt2_bd : 3 * (Ct2 * E_tr) ≤ 3 * Ct2 * E_tot := by
        rw [mul_assoc 3 Ct2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_bd hCt2.le) (by norm_num)
      have hCtot_bd : 3 * CeMax * E_tot + 3 * Ct2 * E_tot + 3 * Ct2 * E_tot ≤ Ctot * E_tot := by
        dsimp [Ctot]
        have : 3 * CeMax + 6 * Ct2 ≤ 2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1 := by
          linarith
        calc 3 * CeMax * E_tot + 3 * Ct2 * E_tot + 3 * Ct2 * E_tot
            = (3 * CeMax + 6 * Ct2) * E_tot := by ring
          _ ≤ (2 * Cw + 2 * Cc + 3 * CeMax + 6 * Ct1 + 6 * Ct2 + 1) * E_tot :=
              mul_le_mul_of_nonneg_right this hE_nn
      linarith

end LargeOutputAndMain

end ProbabilityTheory
