module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2608_09756.LinearLyapunov

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Infinite-Exponent Counterexample, Repaired Theorems, and Section 5 Linear Benchmarks

Complete formalization under standard Lean axioms of the infinite-exponent analysis (showing
that `¬ HasFiniteDriftLyapunov` alone is insufficient for $+\infty$ discrete Milstein Lyapunov
exponents and proving the sharp repaired theorems under divergent discrete logarithmic drift) and
the Section 5 linear non-autonomous benchmarks of Hue, Tang, and Thuan (`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.spikeUnboundedDrift`,
  `Papers.arxiv_2608_09756.not_hasFiniteDriftLyapunov_spikeUnboundedDrift`,
  `Papers.arxiv_2608_09756.finite_lyapunov_spikeUnboundedDrift`: counterexample showing that
  `SatisfiesDriftLowerBound` with `¬ HasFiniteDriftLyapunov` can yield finite discrete Lyapunov
  exponents for every step size `h ∈ (0, 1]` and `p ∈ (0, 1)`.
* `Papers.arxiv_2608_09756.thm1_linear_infinite_of_discrete_drift`,
  `Papers.arxiv_2608_09756.thm2_linear_infinite_of_discrete_drift`,
  `Papers.arxiv_2608_09756.erealLiminf_discrete_log_eq_top_of_tendsto_atTop`: sharp repaired
  infinite-exponent theorems and coercive sufficient condition $a(t) \to +\infty$.
* `Papers.arxiv_2608_09756.ratDrift`,
  `Papers.arxiv_2608_09756.ratDrift_milstein_stabilization_and_instability`,
  `Papers.arxiv_2608_09756.discontinuousUnboundedDrift`,
  `Papers.arxiv_2608_09756.satisfiesDriftBound_discontinuousUnboundedDrift`,
  `Papers.arxiv_2608_09756.tendsto_time_avg_discontinuousUnboundedDrift`,
  `Papers.arxiv_2608_09756.ae_stabilization_discontinuousUnboundedDrift`: Section 5 rational
  stabilization / instability dichotomy and discontinuous unbounded drift benchmark.

## Source correspondence

* `\label{Thm1}` and `\label{Thm2}` (infinite-exponent clauses): `spikeUnboundedDrift`,
  `not_hasFiniteDriftLyapunov_spikeUnboundedDrift`, `finite_lyapunov_spikeUnboundedDrift`,
  `thm1_linear_infinite_of_discrete_drift`, `thm2_linear_infinite_of_discrete_drift`,
  `erealLiminf_discrete_log_eq_top_of_tendsto_atTop`.
* `\label{sec:num}` and `\eqref{discontinuousa}`: `ratDrift`, `satisfiesDriftBound_ratDrift`,
  `tendsto_time_avg_ratDrift`, `ratDrift_milstein_stabilization_and_instability`,
  `discontinuousUnboundedDrift`, `satisfiesDriftBound_discontinuousUnboundedDrift`,
  `tendsto_time_avg_discontinuousUnboundedDrift`, `ae_stabilization_discontinuousUnboundedDrift`.

## Formalization Notes

* Even when two-sided `\eqref{lowerbound_a}` is relaxed to `SatisfiesDriftLowerBound`,
  `spikeUnboundedDrift` satisfies all standing local-integrability and lower-bound hypotheses with
  `¬ HasFiniteDriftLyapunov spikeUnboundedDrift`, yet both the almost-sure and $p$-moment discrete
  Milstein Lyapunov exponents remain finite for every $h \in (0, 1]$ and $p \in (0, 1)$ because
  $\log(1 + \Delta A_k)$ compresses sparse tall spikes logarithmically. Divergence to $+\infty$
  holds sharply when $\liminf_{n \to \infty} \frac{1}{t_n} \sum_{k=0}^{n-1} \log(1 + \Delta A_k) =
  +\infty$ (in particular whenever $a(t) \to +\infty$).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 2. Infinite-Exponent Analysis and Linear Non-Autonomous Benchmarks -/

section InfiniteExponentAndBenchmarks

/-- Cubic tower epochs `T_0 = 2`, `T_{m+1} = (T_m + 1) ^ 3` spacing the sparse spikes of
`spikeUnboundedDrift`. -/
def towerEpoch : ℕ → ℕ
  | 0 => 2
  | m + 1 => (towerEpoch m + 1) ^ 3

private lemma two_le_towerEpoch : ∀ m, 2 ≤ towerEpoch m
  | 0 => le_rfl
  | m + 1 => by
      have h := two_le_towerEpoch m; simp only [towerEpoch]; nlinarith [sq_nonneg (towerEpoch m)]

private lemma strictMono_towerEpoch : StrictMono towerEpoch :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have h := two_le_towerEpoch m; simp only [towerEpoch]; nlinarith [sq_nonneg (towerEpoch m)]

/-- Nonnegative sparse-spike unbounded drift equal to `⌊t⌋₊ ^ 2` on unit intervals `[T_m, T_m + 1)`
at cubic tower epochs `T_0 = 2`, `T_{m+1} = (T_m + 1) ^ 3`, and `0` elsewhere. -/
def spikeUnboundedDrift (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ ∃ m ≤ ⌊t⌋₊, ⌊t⌋₊ = towerEpoch m then (⌊t⌋₊ : ℝ) ^ 2 else 0

theorem spikeUnboundedDrift_def (t : ℝ) :
    spikeUnboundedDrift t =
      if 0 ≤ t ∧ ∃ m ≤ ⌊t⌋₊, ⌊t⌋₊ = towerEpoch m then (⌊t⌋₊ : ℝ) ^ 2 else 0 := by
  unfold spikeUnboundedDrift; rfl

@[simp, grind =] theorem spikeUnboundedDrift_apply (t : ℝ) :
    spikeUnboundedDrift t =
      if 0 ≤ t ∧ ∃ m ≤ ⌊t⌋₊, ⌊t⌋₊ = towerEpoch m then (⌊t⌋₊ : ℝ) ^ 2 else 0 :=
  spikeUnboundedDrift_def t

private lemma locallyIntegrableOn_spikeUnboundedDrift :
    LocallyIntegrableOn spikeUnboundedDrift (Set.Ici 0) volume := by
  have hm : Measurable spikeUnboundedDrift := by
    have heq : spikeUnboundedDrift = fun t ↦ if 0 ≤ t then
        (fun k : ℕ ↦ if ∃ m ≤ k, k = towerEpoch m then (k : ℝ) ^ 2 else 0) ⌊t⌋₊ else 0 := by
      ext t; unfold spikeUnboundedDrift
      by_cases ht : 0 ≤ t <;> by_cases hex : ∃ m ≤ ⌊t⌋₊, ⌊t⌋₊ = towerEpoch m <;> simp [ht, hex]
    rw [heq]
    exact Measurable.ite measurableSet_Ici
      ((measurable_of_countable
        (fun k : ℕ ↦ if ∃ m ≤ k, k = towerEpoch m then (k : ℝ) ^ 2 else 0)).comp
        Nat.measurable_floor) measurable_const
  have hdom : ContinuousOn (fun t : ℝ ↦ (|t| + 1) ^ 2) (Set.Ici 0) :=
    (continuous_abs.add continuous_const).pow 2 |>.continuousOn
  refine (hdom.locallyIntegrableOn measurableSet_Ici).mono hm.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  unfold spikeUnboundedDrift; split_ifs with h
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((Nat.floor_le h.1).trans (by linarith [le_abs_self t])) 2
  · rw [Real.norm_eq_abs, abs_zero]; positivity

/-- `spikeUnboundedDrift` satisfies `SatisfiesDriftLowerBound` with `h₀ = 1` and `γ_low = 0`. -/
theorem satisfiesDriftLowerBound_spikeUnboundedDrift :
    SatisfiesDriftLowerBound spikeUnboundedDrift 1 0 := by
  refine ⟨locallyIntegrableOn_spikeUnboundedDrift, zero_lt_one, by norm_num, fun h hh k ↦ ?_⟩
  rw [driftIncrement_def]
  exact intervalIntegral.integral_nonneg (gridTime_mono hh.1.le (Nat.le_succ k))
    fun s _ ↦ by unfold spikeUnboundedDrift; split_ifs <;> positivity

/-- `spikeUnboundedDrift` violates `HasFiniteDriftLyapunov` (`limsup_{t→∞} t⁻¹ ∫_0^t a = ⊤`). -/
theorem not_hasFiniteDriftLyapunov_spikeUnboundedDrift :
    ¬ HasFiniteDriftLyapunov spikeUnboundedDrift := by
  rw [hasFiniteDriftLyapunov_iff]; intro ⟨_, hne_top⟩; apply hne_top
  have hnot_lt : ∀ R : ℝ, ¬ (erealLimsup
      (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, spikeUnboundedDrift s) atTop < (R : EReal)) := by
    intro R hlt
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
    let m : ℕ := ⌈max M R⌉₊ + 2
    have hm_ge : (towerEpoch m : ℝ) ≥ m := by exact_mod_cast strictMono_towerEpoch.id_le m
    let T : ℝ := (towerEpoch m : ℝ) + 1
    have hT_geM : M ≤ T := by
      have : max M R ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [m]; push_cast; linarith)
      linarith [le_max_left M R]
    have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable spikeUnboundedDrift volume a b := fun a b ha hab ↦
      intervalIntegrable_of_locallyIntegrableOn_Ici locallyIntegrableOn_spikeUnboundedDrift ha
        (ha.trans hab)
    have hsub : (towerEpoch m : ℝ) ^ 2 ≤ ∫ s in (0 : ℝ)..T, spikeUnboundedDrift s := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_all 0 (towerEpoch m) le_rfl (by positivity))
        (hint_all (towerEpoch m) T (by positivity) (by dsimp [T]; linarith))
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..(towerEpoch m : ℝ), spikeUnboundedDrift s :=
        intervalIntegral.integral_nonneg (by positivity) fun s _ ↦ by
          unfold spikeUnboundedDrift; split_ifs <;> positivity
      have hspike : ∫ s in (towerEpoch m : ℝ)..T, spikeUnboundedDrift s =
          (towerEpoch m : ℝ) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by dsimp [T]; linarith),
          ← integral_Ico_eq_integral_Ioc]
        have hcongr : EqOn spikeUnboundedDrift (fun _ ↦ (towerEpoch m : ℝ) ^ 2)
            (Set.Ico (towerEpoch m : ℝ) T) := fun s hs ↦ by
          have hfl : ⌊s⌋₊ = towerEpoch m :=
            (Nat.floor_eq_iff (le_trans (by positivity) hs.1)).mpr ⟨hs.1, hs.2⟩
          unfold spikeUnboundedDrift
          rw [ite_eq_left ⟨le_trans (by positivity) hs.1, m, hfl ▸ strictMono_towerEpoch.id_le m,
            hfl⟩, hfl]
        rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, Real.volume_real_Ico,
          show max (T - (towerEpoch m : ℝ)) 0 = 1 by dsimp [T]; simp, one_smul]
      linarith
    have hT_pos : 0 < T := by dsimp [T]; positivity
    have hval : R < T⁻¹ * ∫ s in (0 : ℝ)..T, spikeUnboundedDrift s := by
      have hR_le : R + 2 ≤ (m : ℝ) := by
        have := Nat.le_ceil (max M R)
        dsimp [m]; push_cast; linarith [le_max_right M R]
      have h2 : 2 ≤ (towerEpoch m : ℝ) := by exact_mod_cast two_le_towerEpoch m
      have hTe_ge : (m : ℝ) + 1 ≤ (towerEpoch m : ℝ) := by
        have : m + 1 ≤ towerEpoch m := by
          cases m with
          | zero => simp [towerEpoch]
          | succ k =>
            have hk := two_le_towerEpoch k
            have hk_ge : k ≤ towerEpoch k := strictMono_towerEpoch.id_le k
            have hcub : (towerEpoch k + 1) ^ 3 =
                towerEpoch k ^ 3 + 3 * towerEpoch k ^ 2 + 3 * towerEpoch k + 1 := by ring
            rw [towerEpoch, hcub]; omega
        exact_mod_cast this
      have hsq : R * ((towerEpoch m : ℝ) + 1) < (towerEpoch m : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((towerEpoch m : ℝ) - 1)]
      have hrat : R < (towerEpoch m : ℝ) ^ 2 / T :=
        (lt_div_iff₀ hT_pos).mpr (by dsimp [T]; exact hsq)
      exact hrat.trans_le ((div_eq_inv_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hT_pos.le)))
    exact not_lt_of_ge hval.le (EReal.coe_lt_coe_iff.mp (hM T hT_geM))
  induction hls : erealLimsup
      (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, spikeUnboundedDrift s) atTop using EReal.rec with
  | top => rfl
  | bot => exact absurd (hls ▸ EReal.bot_lt_coe 0) (hnot_lt 0)
  | coe r => exact absurd (hls ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one r)) (hnot_lt (r + 1))

/-- Despite `¬ HasFiniteDriftLyapunov spikeUnboundedDrift`, on every filtered pre-Brownian space
and for every `h ∈ (0, 1]` and `p ∈ (0, 1)`, both the almost-sure and $p$-moment discrete
`liminf` Lyapunov exponents of `spikeUnboundedDrift` are strictly less than `⊤`. -/
theorem finite_lyapunov_spikeUnboundedDrift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {h : ℝ} (hh : h ∈ Set.Ioc 0 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (∀ᵐ ω ∂P, erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω|) atTop < ⊤) ∧
      erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log (∫ ω, |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω| ^ p ∂P)) atTop <
        ⊤ := by
  have : IsProbabilityMeasure P := (hW.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  have hx₀_pos : 0 < |x₀| := abs_pos.mpr hx₀
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, hh.2⟩
  have hΔ_nn : ∀ k, 0 ≤ driftIncrement spikeUnboundedDrift h k := fun k ↦ by
    rw [driftIncrement_def]
    exact intervalIntegral.integral_nonneg (gridTime_mono hh.1.le (Nat.le_succ k))
      fun s _ ↦ by unfold spikeUnboundedDrift; split_ifs <;> positivity
  have hsubseq : ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧
      (1 / gridTime h n) * ∑ k ∈ Finset.range n, driftIncrement spikeUnboundedDrift h k ≤ 2 := by
    intro N
    let m : ℕ := N + 1
    let n : ℕ := ⌊((towerEpoch (m + 1) : ℝ) - 1) / h⌋₊
    have hTm : (2 : ℝ) ≤ (towerEpoch m : ℝ) := by exact_mod_cast two_le_towerEpoch m
    have hTm1_eq : (towerEpoch (m + 1) : ℝ) = ((towerEpoch m : ℝ) + 1) ^ 3 := by
      simp [towerEpoch]
    have hTm1 : (27 : ℝ) ≤ (towerEpoch (m + 1) : ℝ) := by
      rw [hTm1_eq]; nlinarith [sq_nonneg (towerEpoch m : ℝ)]
    have hn_ge : N ≤ n := by
      have h1 : (N + 2 : ℝ) ≤ (towerEpoch (m + 1) : ℝ) := by
        exact_mod_cast strictMono_towerEpoch.id_le (m + 1)
      have hm_le : (N : ℝ) ≤ ((towerEpoch (m + 1) : ℝ) - 1) / h :=
        (by linarith : (N : ℝ) ≤ (towerEpoch (m + 1) : ℝ) - 1).trans
          (le_div_self (by linarith) hh.1 hh.2)
      exact Nat.le_floor hm_le
    have hn1 : 1 ≤ n :=
      Nat.le_floor (by rw [le_div_iff₀ hh.1, Nat.cast_one, one_mul]; linarith [hh.2])
    have hnh_le : gridTime h n ≤ (towerEpoch (m + 1) : ℝ) - 1 := by
      rw [gridTime_def]; exact (mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (by linarith) hh.1.le))
        hh.1.le).trans_eq (div_mul_cancel₀ _ hh.1.ne')
    have hnh_ge : (towerEpoch (m + 1) : ℝ) / 2 ≤ gridTime h n := by
      rw [gridTime_def]
      have hlt := mul_lt_mul_of_pos_right
        (Nat.lt_floor_add_one (((towerEpoch (m + 1) : ℝ) - 1) / h)) hh.1
      rw [div_mul_cancel₀ _ hh.1.ne', add_mul, one_mul] at hlt; linarith [hh.2]
    have hu_le_nh : (towerEpoch m : ℝ) + 1 ≤ gridTime h n := by
      rw [hTm1_eq] at hnh_ge; nlinarith [sq_nonneg (towerEpoch m : ℝ)]
    have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable spikeUnboundedDrift volume a b := fun a b ha hab ↦
      intervalIntegrable_of_locallyIntegrableOn_Ici locallyIntegrableOn_spikeUnboundedDrift ha
        (ha.trans hab)
    have hsum_int : ∑ k ∈ Finset.range n, driftIncrement spikeUnboundedDrift h k ≤
        (towerEpoch (m + 1) : ℝ) := by
      rw [sum_driftIncrement_range (fun k _ ↦ hint_all _ _ (gridTime_nonneg hh.1.le k)
        (gridTime_mono hh.1.le (Nat.le_succ k))),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_all 0 ((towerEpoch m : ℝ) + 1) le_rfl (by positivity))
          (hint_all ((towerEpoch m : ℝ) + 1) (gridTime h n) (by positivity) hu_le_nh)]
      have h1 : ∫ s in (0 : ℝ)..((towerEpoch m : ℝ) + 1), spikeUnboundedDrift s ≤
          ((towerEpoch m : ℝ) + 1) * (towerEpoch m : ℝ) ^ 2 := by
        have hm_int := intervalIntegral.integral_mono_on
          (g := fun _ ↦ (towerEpoch m : ℝ) ^ 2) (by positivity)
          (hint_all 0 ((towerEpoch m : ℝ) + 1) le_rfl (by positivity)) intervalIntegrable_const
          fun s hs ↦ by
            unfold spikeUnboundedDrift; split_ifs with hc
            · obtain ⟨j, _, hj⟩ := hc.2
              have hlt : j < m + 1 := strictMono_towerEpoch.lt_iff_lt.mp (by
                have : (towerEpoch j : ℝ) ≤ s := hj ▸ Nat.floor_le hs.1
                have : (towerEpoch m : ℝ) + 1 < (towerEpoch (m + 1) : ℝ) := by
                  rw [hTm1_eq]; nlinarith [sq_nonneg (towerEpoch m : ℝ)]
                exact_mod_cast (by linarith [hs.2] : (towerEpoch j : ℝ) < (towerEpoch (m + 1) : ℝ)))
              have hfl_le : ⌊s⌋₊ ≤ towerEpoch m :=
                hj ▸ strictMono_towerEpoch.monotone (Nat.lt_succ_iff.mp hlt)
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hfl_le) 2
            · positivity
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hm_int
      have h2 : ∫ s in ((towerEpoch m : ℝ) + 1)..(gridTime h n), spikeUnboundedDrift s = 0 := by
        rw [intervalIntegral.integral_of_le hu_le_nh, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        unfold spikeUnboundedDrift; split_ifs with hc
        · exfalso; obtain ⟨j, _, hj⟩ := hc.2
          have hgt : towerEpoch m < ⌊s⌋₊ := by
            by_contra hle; push Not at hle
            linarith [Nat.lt_floor_add_one s, (Nat.cast_le (α := ℝ)).mpr hle, hs.1]
          have hjm : m + 1 ≤ j := strictMono_towerEpoch.lt_iff_lt.mp (hj ▸ hgt)
          have hge : (towerEpoch (m + 1) : ℝ) ≤ s :=
            le_trans (by exact_mod_cast hj ▸ strictMono_towerEpoch.monotone hjm) (Nat.floor_le hc.1)
          linarith [hs.2, hnh_le]
        · rfl
      rw [h2, add_zero, hTm1_eq]; nlinarith [sq_nonneg (towerEpoch m : ℝ)]
    refine ⟨n, hn_ge, hn1, ?_⟩
    have hgt_pos : 0 < gridTime h n := by linarith
    rw [one_div_mul_eq_div, div_le_iff₀ hgt_pos]; linarith
  have hprod_le_range : ∀ {f g : ℕ → ℝ}, (∀ k, 0 ≤ f k) → (∀ k, f k ≤ g k) → ∀ n,
      ∏ k ∈ Finset.range n, f k ≤ ∏ k ∈ Finset.range n, g k := fun {f g} hf hfg n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hfg n) (hf n) (Finset.prod_nonneg fun k _ ↦ (hf k).trans (hfg k))
  let 𝒢 := gridFiltration ℱ h hh.1.le
  let gZ : ℝ → ℝ := fun x ↦ (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) ^ 2
  let Z : ℕ → Ω → ℝ := fun k ω ↦ gZ (brownianIncrement W h k ω)
  have hZ_eq : ∀ k ω, Z k ω = (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 := fun _ _ ↦ rfl
  have hgZ_meas : Measurable gZ := by fun_prop
  have hZ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (Z k) := fun k ↦
    hgZ_meas.stronglyMeasurable.comp_measurable
      (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh.1.le k).1.measurable
  have hZ_indep : ∀ k, Indep (MeasurableSpace.comap (Z k) inferInstance) (𝒢 k) P := fun k ↦
    indep_of_indep_of_le_left
      (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh.1.le k).2
      (by change MeasurableSpace.comap (gZ ∘ brownianIncrement W h k) _ ≤ _
          rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hgZ_meas.comap_le)
  have hZ_L2 : ∀ k, MemLp (Z k) 2 P ∧
      ∫ ω, (Z k ω) ^ 2 ∂P ≤ linearCenteredMomentBound α 4 * h ^ 2 := fun k ↦ by
    have hsm : AEStronglyMeasurable (Z k) P := hgZ_meas.aestronglyMeasurable.comp_aemeasurable
      (hasLaw_brownianIncrement hW.toIsPreBrownianReal hh.1.le k).aemeasurable
    have hsq : (fun ω ↦ (Z k ω) ^ 2) = fun ω ↦ (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * 2) :=
      funext fun ω ↦ by rw [hZ_eq]; ring
    rw [hsq]
    have hint4 : Integrable (fun ω ↦ (Z k ω) ^ 2) P := by
      have : IsProbabilityMeasure P := (hW.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
      let CZ : ℝ := |α| + α ^ 2 + 1
      have hCZ_nn : 0 ≤ CZ := by dsimp only [CZ]; positivity
      have hdom := ((integrable_const (1 : ℝ)).add
        (integrable_brownianIncrement_pow hW.toIsPreBrownianReal hh.1.le k 8)).const_mul
        ((2 * CZ) ^ 4)
      refine hdom.mono' (by
        have hcomp : (fun ω ↦ (Z k ω) ^ 2) = (fun x ↦ gZ x ^ 2) ∘ brownianIncrement W h k := rfl
        rw [hcomp]; exact (hgZ_meas.pow_const 2).aestronglyMeasurable.comp_aemeasurable
          (hasLaw_brownianIncrement hW.toIsPreBrownianReal hh.1.le k).aemeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      let x := brownianIncrement W h k ω
      have hx_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have h1_nn : 0 ≤ α ^ 2 / 2 * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
      have h2_nn : 0 ≤ α ^ 2 / 2 * h := mul_nonneg (by positivity) hh.1.le
      have hz_le : |linearY α W h k ω - α ^ 2 / 2 * h| ≤ CZ * (1 + x ^ 2) := by
        have htri : |α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h| ≤
            |α| * |x| + α ^ 2 / 2 * x ^ 2 + α ^ 2 / 2 * h := by
          calc |α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h|
              ≤ |α * x + α ^ 2 / 2 * x ^ 2| + |α ^ 2 / 2 * h| := abs_sub _ _
            _ ≤ |α * x| + |α ^ 2 / 2 * x ^ 2| + |α ^ 2 / 2 * h| := by
                linarith [abs_add_le (α * x) (α ^ 2 / 2 * x ^ 2)]
            _ = _ := by rw [abs_mul, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
        rw [linearY_apply]; dsimp only [CZ, x] at hx_le htri ⊢
        nlinarith [abs_nonneg α, sq_nonneg α, sq_nonneg x, hh_Icc.2]
      have h1x : (1 + x ^ 2) ^ 4 ≤ (2 : ℝ) ^ 4 * (1 + x ^ 8) := by
        let mx := max (1 : ℝ) (x ^ 2)
        have hs : 1 + x ^ 2 ≤ 2 * mx := by
          linarith [le_max_left (1 : ℝ) (x ^ 2), le_max_right 1 (x ^ 2)]
        have hmp : mx ^ 4 ≤ 1 + x ^ 8 := by
          dsimp only [mx]; rcases max_choice (1 : ℝ) (x ^ 2) with h1 | h1 <;> rw [h1]
          · rw [one_pow]; linarith [pow_nonneg (sq_nonneg x) 4]
          · rw [← pow_mul, show 2 * 4 = 8 by rfl]; linarith
        exact (pow_le_pow_left₀ (by positivity) hs 4).trans
          ((mul_pow 2 mx 4).trans_le (mul_le_mul_of_nonneg_left hmp (by positivity)))
      rw [Real.norm_eq_abs, Pi.add_apply, abs_pow, hZ_eq, abs_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
      exact (pow_le_pow_left₀ (abs_nonneg _) hz_le 4).trans
        ((mul_pow CZ (1 + x ^ 2) 4).trans_le
          ((mul_le_mul_of_nonneg_left h1x (pow_nonneg hCZ_nn _)).trans_eq
            (by rw [← mul_assoc, ← mul_pow, mul_comm CZ 2])))
    refine ⟨(memLp_two_iff_integrable_sq hsm).mpr (hsq.symm ▸ hint4), ?_⟩
    rw [show 2 * 2 = 4 by rfl, integral_linearY_sub_pow hW.toIsPreBrownianReal α hh.1.le k 4]
    exact (le_abs_self _).trans (abs_linearCenteredMoment_le α hh_Icc (by omega : 3 ≤ 4))
  have hslln_Z := ae_tendsto_gridTime_inv_sum_sub_integral_zero hh.1 𝒢 hZ_meas hZ_indep
    (fun k ↦ (hZ_L2 k).1) ⟨_, fun k ↦ (hZ_L2 k).2⟩
  let EZ : ℝ := α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2
  have hEZ_nn : 0 ≤ EZ := add_nonneg (mul_nonneg (sq_nonneg α) hh.1.le) (by positivity)
  have hZ_int_eq : ∀ k, ∫ ω, Z k ω ∂P = EZ := fun k ↦
    integral_linearY_sub_pow_two hW.toIsPreBrownianReal α hh.1.le k
  refine ⟨?_, ?_⟩
  · refine hslln_Z.mono fun ω hω ↦ ?_
    have hZ_lim : Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, Z k ω)
        atTop (𝓝 (EZ / h)) := by
      have hconst : Tendsto (fun n : ℕ ↦
          (1 / gridTime h n) * ∑ k ∈ Finset.range n, ∫ ω', Z k ω' ∂P) atTop (𝓝 (EZ / h)) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          simp only [hZ_int_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, gridTime_def]
          field_simp [hh.1.ne', hn_pos.ne'])
      simpa using hω.add hconst
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hZ_lim.eventually (gt_mem_nhds (lt_add_one (EZ / h)))).and
        ((tendsto_inv_gridTime_mul_const hh.1 (Real.log (max |x₀| 1))).eventually
          (gt_mem_nhds zero_lt_one)))
    let B : ℝ := 1 + 2 + 1 / (2 * h) + (EZ / h + 1) / 2
    refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault))
      (EReal.coe_lt_top B)
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨n, hn_ge, hn1, hsum_le⟩ := hsubseq (max N N₀)
    refine ⟨n, (le_max_left N N₀).trans hn_ge, EReal.coe_le_coe_iff.mpr ?_⟩
    obtain ⟨hZ_n, hx₀_n⟩ := hN₀ n ((le_max_right N N₀).trans hn_ge)
    have hgt_pos : 0 < gridTime h n := mul_pos (Nat.cast_pos.mpr hn1) hh.1
    have hmax_grid : max |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω| 1 ≤
        max |x₀| 1 * ∏ k ∈ Finset.range n,
          ((1 + driftIncrement spikeUnboundedDrift h k) * (1 + (1 + Z k ω) / 2)) := by
      rw [linearMilsteinGrid_eq_prod, abs_mul, Finset.abs_prod]
      have hfac_ge1 : ∀ k, 1 ≤ (1 + driftIncrement spikeUnboundedDrift h k) *
          (1 + (1 + Z k ω) / 2) := fun k ↦ by
        have := hΔ_nn k; have : 0 ≤ Z k ω := sq_nonneg _; nlinarith
      have hfac_le : ∀ k, |linearStepFactor spikeUnboundedDrift α W h k ω| ≤
          (1 + driftIncrement spikeUnboundedDrift h k) * (1 + (1 + Z k ω) / 2) := fun k ↦ by
        rw [linearStepFactor_def]
        set z := linearY α W h k ω - α ^ 2 / 2 * h
        have hz : |z| ≤ (1 + Z k ω) / 2 := by
          have hz2 : z ^ 2 = Z k ω := (hZ_eq k ω).symm
          nlinarith [sq_nonneg (|z| - 1), sq_abs z, hz2]
        have htri : |1 + driftIncrement spikeUnboundedDrift h k - α ^ 2 / 2 * h +
            linearY α W h k ω| ≤ (1 + driftIncrement spikeUnboundedDrift h k) + |z| := by
          rw [show 1 + driftIncrement spikeUnboundedDrift h k - α ^ 2 / 2 * h + linearY α W h k ω =
            (1 + driftIncrement spikeUnboundedDrift h k) + z by dsimp [z]; ring]
          exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos (by linarith [hΔ_nn k])])
        nlinarith [hΔ_nn k, abs_nonneg z]
      have hp1 := hprod_le_range (fun _ ↦ abs_nonneg _) hfac_le n
      have hp2 : (1 : ℝ) ≤ ∏ k ∈ Finset.range n,
          ((1 + driftIncrement spikeUnboundedDrift h k) * (1 + (1 + Z k ω) / 2)) := by
        simpa using hprod_le_range (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hfac_ge1 n
      exact max_le (mul_le_mul (le_max_left _ _) hp1
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (zero_le_one.trans (le_max_right _ _)))
        ((one_mul (1 : ℝ)).symm.trans_le (mul_le_mul (le_max_right _ _) hp2 zero_le_one
          (zero_le_one.trans (le_max_right _ _))))
    have hlog_le : Real.log |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω| ≤
        Real.log (max |x₀| 1) + ∑ k ∈ Finset.range n, driftIncrement spikeUnboundedDrift h k +
          ∑ k ∈ Finset.range n, ((1 + Z k ω) / 2) := by
      have hl1 : Real.log |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω| ≤
          Real.log (max |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω| 1) := by
        rcases le_or_gt |linearMilsteinGrid spikeUnboundedDrift α x₀ W h n ω| 1 with hle | hgt
        · rw [max_eq_right hle, Real.log_one]; exact Real.log_nonpos (abs_nonneg _) hle
        · rw [max_eq_left hgt.le]
      refine hl1.trans ((Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        hmax_grid).trans ?_)
      have hp_pos : ∀ k ∈ Finset.range n,
          (1 + driftIncrement spikeUnboundedDrift h k) * (1 + (1 + Z k ω) / 2) ≠ 0 := fun k _ ↦
        (mul_pos (by linarith [hΔ_nn k]) (by have : 0 ≤ Z k ω := sq_nonneg _; linarith)).ne'
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
        (Finset.prod_ne_zero_iff.mpr hp_pos), Real.log_prod hp_pos]
      have hsum_step : ∑ k ∈ Finset.range n,
          Real.log ((1 + driftIncrement spikeUnboundedDrift h k) * (1 + (1 + Z k ω) / 2)) ≤
          ∑ k ∈ Finset.range n,
            (driftIncrement spikeUnboundedDrift h k + (1 + Z k ω) / 2) :=
        Finset.sum_le_sum fun k _ ↦ by
          have ha1 : 0 < 1 + driftIncrement spikeUnboundedDrift h k := by linarith [hΔ_nn k]
          have hb1 : 0 < 1 + (1 + Z k ω) / 2 := by have : 0 ≤ Z k ω := sq_nonneg _; linarith
          rw [Real.log_mul ha1.ne' hb1.ne']
          linarith [Real.log_le_sub_one_of_pos ha1, Real.log_le_sub_one_of_pos hb1]
      rw [Finset.sum_add_distrib] at hsum_step; linarith
    have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / gridTime h n)
    have hsplit_z : (1 / gridTime h n) * ∑ k ∈ Finset.range n, ((1 + Z k ω) / 2) =
        1 / (2 * h) + ((1 / gridTime h n) * ∑ k ∈ Finset.range n, Z k ω) / 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_div, gridTime_def]
      field_simp [hh.1.ne', hn_pos.ne']
    rw [mul_add, mul_add, hsplit_z] at hm; dsimp only [B] at hm ⊢; exact hm.trans (by linarith)
  · let C_step : ℝ := 3 + 2 * EZ
    have hC_gt1 : 1 < C_step := by dsimp [C_step]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((tendsto_inv_gridTime_mul_const hh.1 (max (Real.log (|x₀| ^ p)) 0)).eventually
        (gt_mem_nhds zero_lt_one))
    let B : ℝ := 1 + Real.log C_step / h + 4
    refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault))
      (EReal.coe_lt_top B)
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨n, hn_ge, hn1, hsum_le⟩ := hsubseq (max N N₀)
    refine ⟨n, (le_max_left N N₀).trans hn_ge, EReal.coe_le_coe_iff.mpr ?_⟩
    have hx₀_n := hN₀ n ((le_max_right N N₀).trans hn_ge)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hgt_pos : 0 < gridTime h n := mul_pos hn_pos hh.1
    dsimp only
    rw [integral_rpow_abs_linearMilsteinGrid hW.toIsPreBrownianReal spikeUnboundedDrift α x₀
      hh.1.le hp.1.le n]
    have harg_nn : ∀ k ω,
        0 ≤ (1 + driftIncrement spikeUnboundedDrift h k) ^ 2 +
          linearN spikeUnboundedDrift α W h k ω := fun k ω ↦ by
      rw [linearN_apply, show (1 + driftIncrement spikeUnboundedDrift h k) ^ 2 +
        (2 * (1 + driftIncrement spikeUnboundedDrift h k) * (linearY α W h k ω - α ^ 2 / 2 * h) +
          (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2) =
        (1 + driftIncrement spikeUnboundedDrift h k + (linearY α W h k ω - α ^ 2 / 2 * h)) ^ 2 by
        ring]
      positivity
    have hIk_le : ∀ k, ∫ ω, ((1 + driftIncrement spikeUnboundedDrift h k) ^ 2 +
        linearN spikeUnboundedDrift α W h k ω) ^ (p / 2) ∂P ≤
        C_step * (1 + driftIncrement spikeUnboundedDrift h k) ^ 2 := fun k ↦ by
      let A := 1 + driftIncrement spikeUnboundedDrift h k
      have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith [hΔ_nn k]
      have hpw : ∀ ω, (A ^ 2 + linearN spikeUnboundedDrift α W h k ω) ^ (p / 2) ≤
          1 + 2 * A ^ 2 + 2 * Z k ω := fun ω ↦ by
        have hsq_eq : A ^ 2 + linearN spikeUnboundedDrift α W h k ω =
            (A + (linearY α W h k ω - α ^ 2 / 2 * h)) ^ 2 := by
          dsimp only [A]; rw [linearN_apply]; ring
        set u := A ^ 2 + linearN spikeUnboundedDrift α W h k ω
        have hu_nn : 0 ≤ u := by rw [hsq_eq]; positivity
        have hrpow : u ^ (p / 2) ≤ 1 + u := by
          rcases le_or_gt u 1 with h1 | h1
          · linarith [Real.rpow_le_one hu_nn h1 (by linarith [hp.1] : 0 ≤ p / 2)]
          · have hr1 := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hp.2] : p / 2 ≤ 1)
            rw [Real.rpow_one] at hr1; linarith
        have hu_le : u ≤ 2 * A ^ 2 + 2 * Z k ω := by
          rw [hsq_eq, hZ_eq]
          nlinarith [sq_nonneg (A - (linearY α W h k ω - α ^ 2 / 2 * h))]
        linarith
      by_cases hint : Integrable (fun ω ↦
          (A ^ 2 + linearN spikeUnboundedDrift α W h k ω) ^ (p / 2)) P
      · have hdom_int : Integrable (fun ω ↦ (1 + 2 * A ^ 2) + 2 * Z k ω) P :=
          (integrable_const _).add (((hZ_L2 k).1.integrable one_le_two).const_mul 2)
        have hm := integral_mono hint hdom_int fun ω ↦ by
          simpa only [Pi.add_apply, add_assoc] using hpw ω
        rw [integral_add (integrable_const _) (((hZ_L2 k).1.integrable one_le_two).const_mul 2),
          integral_const, probReal_univ, one_smul, integral_const_mul, hZ_int_eq] at hm
        have hA2_ge1 : 1 ≤ A ^ 2 := by nlinarith
        dsimp [C_step] at hm ⊢; nlinarith
      · rw [integral_undef hint]; positivity
    set P_prod := ∏ k ∈ Finset.range n, ∫ ω, ((1 + driftIncrement spikeUnboundedDrift h k) ^ 2 +
      linearN spikeUnboundedDrift α W h k ω) ^ (p / 2) ∂P
    have hP_nn : 0 ≤ P_prod := Finset.prod_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ Real.rpow_nonneg (harg_nn k ω) _
    rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
    · rw [← hP0, mul_zero, Real.log_zero, mul_zero]
      have : 0 < Real.log C_step / h := div_pos (Real.log_pos hC_gt1) hh.1
      dsimp [B]; linarith
    · have hx₀p_pos : 0 < |x₀| ^ p := Real.rpow_pos_of_pos hx₀_pos p
      have hprod_le : P_prod ≤ ∏ k ∈ Finset.range n,
          (C_step * (1 + driftIncrement spikeUnboundedDrift h k) ^ 2) :=
        hprod_le_range (fun k ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (harg_nn k ω) _)
          hIk_le n
      have hrhs_ne : ∀ k ∈ Finset.range n,
          C_step * (1 + driftIncrement spikeUnboundedDrift h k) ^ 2 ≠ 0 := fun k _ ↦
        (mul_pos ( zero_lt_one.trans hC_gt1) (sq_pos_of_pos (by linarith [hΔ_nn k]))).ne'
      have hlog_P : Real.log P_prod ≤
          (n : ℝ) * Real.log C_step + 2 * ∑ k ∈ Finset.range n,
            driftIncrement spikeUnboundedDrift h k := by
        refine (Real.log_le_log hP_pos hprod_le).trans ?_
        rw [Real.log_prod hrhs_ne]
        have hs : ∑ k ∈ Finset.range n,
            Real.log (C_step * (1 + driftIncrement spikeUnboundedDrift h k) ^ 2) ≤
            ∑ k ∈ Finset.range n, (Real.log C_step + 2 * driftIncrement spikeUnboundedDrift h k) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hA : 0 < 1 + driftIncrement spikeUnboundedDrift h k := by linarith [hΔ_nn k]
            rw [Real.log_mul (zero_lt_one.trans hC_gt1).ne' (sq_pos_of_pos hA).ne',
              Real.log_pow, Nat.cast_ofNat]
            linarith [Real.log_le_sub_one_of_pos hA]
        rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum] at hs
      rw [Real.log_mul hx₀p_pos.ne' hP_pos.ne']
      have h1 : Real.log (|x₀| ^ p) ≤ max (Real.log (|x₀| ^ p)) 0 := le_max_left _ _
      have hm := mul_le_mul_of_nonneg_left (add_le_add h1 hlog_P)
        (by positivity : 0 ≤ 1 / gridTime h n)
      have hc : (1 / gridTime h n) * ((n : ℝ) * Real.log C_step) = Real.log C_step / h := by
        rw [gridTime_def]; field_simp [hh.1.ne', hn_pos.ne']
      have hrew : (1 / gridTime h n) * (max (Real.log (|x₀| ^ p)) 0 +
          ((n : ℝ) * Real.log C_step + 2 * ∑ k ∈ Finset.range n,
            driftIncrement spikeUnboundedDrift h k)) =
          (1 / gridTime h n) * max (Real.log (|x₀| ^ p)) 0 + Real.log C_step / h +
            2 * ((1 / gridTime h n) * ∑ k ∈ Finset.range n,
              driftIncrement spikeUnboundedDrift h k) := by rw [← hc]; ring
      rw [hrew] at hm; dsimp only [B]; linarith

/-- Sharp repaired almost-sure infinite-exponent theorem: under `SatisfiesDriftLowerBound`, if the
discrete logarithmic drift average diverges (`erealLiminf = ⊤`), then the almost-sure Milstein
Lyapunov exponent is `⊤`. -/
theorem thm1_linear_infinite_of_discrete_drift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {a : ℝ → ℝ} {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∀ h ∈ Set.Ioo 0 h_star,
      erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, Real.log (1 + driftIncrement a h k) / h) atTop = ⊤ →
      ∀ᵐ ω ∂P, erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log |linearMilsteinGrid a α x₀ W h n ω|) atTop = ⊤ := by
  obtain ⟨_, hh₀_pos, hγ_gt, hinc⟩ := satisfiesDriftLowerBound_iff.mp ha
  obtain ⟨m, hm, h_star, hh_star, _, hh_step_all⟩ := step_threshold_exists hh₀_pos hγ_gt α
  refine ⟨h_star, hh_star, fun h hh htop ↦ ae_of_all P fun ω ↦ ?_⟩
  obtain ⟨hh_min, hh_step⟩ := hh_step_all h hh
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh_min.2).1⟩
  have hm_pos : 0 < m := by linarith
  rw [erealLiminf_eq_top_iff, tendsto_atTop] at htop ⊢; intro M
  filter_upwards [eventually_ge_atTop 1, htop (M + Real.log m / (2 * h) + 1),
    (tendsto_inv_gridTime_mul_const hh.1 (Real.log |x₀|)).eventually
      (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn hL hx₀_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : ∀ k < n, 0 < (1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω := fun k _ ↦
    (linearStepFactor_sq_pos_and_grid_ne_zero ha hm α hx₀ hh_h₀ hh_step n k ω).1
  rw [log_abs_linearMilsteinGrid hx₀ W hh.1 hn hpos]
  have hstep : ∀ k ∈ Finset.range n,
      2 * Real.log (1 + driftIncrement a h k) - Real.log m ≤
        Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) := fun k _ ↦ by
    let A := 1 + driftIncrement a h k
    have hA_pos : 0 < A := by dsimp [A]; linarith [hinc h hh_h₀ k, hγ_gt]
    have hcut := linearN_gt_neg_cutoff (W := W) ha hm α hh_h₀ hh_step k ω
    rw [neg_div] at hcut
    have hid : A ^ 2 - (m - 1) / m * A ^ 2 = A ^ 2 / m := by field_simp [hm_pos.ne']; ring
    have hgt : A ^ 2 / m < A ^ 2 + linearN a α W h k ω := by dsimp only [A] at hid ⊢; linarith
    have hlog := Real.log_le_log (div_pos (sq_pos_of_pos hA_pos) hm_pos) hgt.le
    rw [Real.log_div (sq_pos_of_pos hA_pos).ne' hm_pos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
    exact hlog
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep)
    (div_nonneg zero_le_one (mul_nonneg zero_le_two (gridTime_nonneg hh.1.le n)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    gridTime_def] at hsum
  have halg : (1 / (2 * ((n : ℝ) * h))) *
      (2 * ∑ x ∈ Finset.range n, Real.log (1 + driftIncrement a h x) - (n : ℝ) * Real.log m) =
      (1 / (n : ℝ)) * (∑ x ∈ Finset.range n, Real.log (1 + driftIncrement a h x) / h) -
        Real.log m / (2 * h) := by rw [← Finset.sum_div]; field_simp [hh.1.ne', hn_pos.ne']
  rw [halg] at hsum; rw [gridTime_def] at hx₀_n ⊢; linarith

/-- Sharp repaired $p$-moment infinite-exponent theorem: under `SatisfiesDriftLowerBound`, if the
discrete logarithmic drift average diverges (`erealLiminf = ⊤`), then the $p$-moment Milstein
Lyapunov exponent is `⊤` for every `p ∈ (0, 1)`. -/
theorem thm2_linear_infinite_of_discrete_drift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {a : ℝ → ℝ} {h₀ γ_low : ℝ}
    (ha : SatisfiesDriftLowerBound a h₀ γ_low) (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∀ h ∈ Set.Ioo 0 h_star,
      erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, Real.log (1 + driftIncrement a h k) / h) atTop = ⊤ →
      erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log (∫ ω, |linearMilsteinGrid a α x₀ W h n ω| ^ p ∂P)) atTop = ⊤ := by
  have : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure
  obtain ⟨_, hh₀_pos, hγ_gt, hinc⟩ := satisfiesDriftLowerBound_iff.mp ha
  obtain ⟨m, hm, h_star, hh_star, _, hh_step_all⟩ := step_threshold_exists hh₀_pos hγ_gt α
  refine ⟨h_star, hh_star, fun h hh htop ↦ ?_⟩
  obtain ⟨hh_min, hh_step⟩ := hh_step_all h hh
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh_min.2).1⟩
  have hm_pos : 0 < m := by linarith
  rw [erealLiminf_eq_top_iff, tendsto_atTop] at htop ⊢; intro M
  filter_upwards [eventually_ge_atTop 1, htop ((M + p * Real.log m / (2 * h) + 1) / p),
    (tendsto_inv_gridTime_mul_const hh.1 (Real.log (|x₀| ^ p))).eventually
      (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn hL hx₀_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx₀p : 0 < |x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p
  have hIk_ge : ∀ k, (1 + driftIncrement a h k) ^ p / m ^ (p / 2) ≤
      ∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P := fun k ↦ by
    let A := 1 + driftIncrement a h k
    have hA_pos : 0 < A := by dsimp [A]; linarith [hinc h hh_h₀ k, hγ_gt]
    have hgt_m : ∀ ω, A ^ 2 / m < A ^ 2 + linearN a α W h k ω := fun ω ↦ by
      have hcut := linearN_gt_neg_cutoff (W := W) ha hm α hh_h₀ hh_step k ω
      rw [neg_div] at hcut
      have hid : A ^ 2 - (m - 1) / m * A ^ 2 = A ^ 2 / m := by field_simp [hm_pos.ne']; ring
      dsimp only [A] at hid ⊢; linarith
    have hint_rpow : Integrable (fun ω ↦ (A ^ 2 + linearN a α W h k ω) ^ (p / 2)) P := by
      have hN1 := (integrable_linearN_pow hW a α hh.1.le k 1).congr (ae_of_all _ fun _ ↦ pow_one _)
      have hN2 := integrable_linearN_pow hW a α hh.1.le k 2
      have hN3 := integrable_linearN_pow hW a α hh.1.le k 3
      have hdom := (((integrable_const (A ^ p)).add
        (hN1.div_const (A ^ (2 - p)) |>.const_mul (p / 2))).add
        (hN2.div_const (A ^ (4 - p)) |>.const_mul (Ring.choose (p / 2) 2))).add
        (hN3.div_const (A ^ (6 - p)) |>.const_mul (Ring.choose (p / 2) 3))
      have hcomp : (fun ω ↦ (A ^ 2 + linearN a α W h k ω) ^ (p / 2)) =
          (fun x ↦ (A ^ 2 + (2 * A * (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) +
            (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) ^ 2)) ^ (p / 2)) ∘
            brownianIncrement W h k := rfl
      refine hdom.mono' (by
        rw [hcomp]; exact (by fun_prop : Measurable _).aestronglyMeasurable.comp_aemeasurable
          (hasLaw_brownianIncrement hW hh.1.le k).aemeasurable) (ae_of_all _ fun ω ↦ ?_)
      have hpos : 0 < A ^ 2 + linearN a α W h k ω := (div_pos (sq_pos_of_pos hA_pos) hm_pos).trans
        (hgt_m ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      exact rpow_sq_add_le hA_pos hp.1 hp.2 (by linarith)
    have hlow_pw : ∀ ω, A ^ p / m ^ (p / 2) ≤ (A ^ 2 + linearN a α W h k ω) ^ (p / 2) := fun ω ↦ by
      have hr := Real.rpow_le_rpow (div_nonneg (sq_nonneg A) hm_pos.le) (hgt_m ω).le
        (div_nonneg hp.1.le zero_le_two)
      have hAp : (A ^ 2) ^ (p / 2) = A ^ p := by
        rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le]; congr 1; push_cast; ring
      rwa [Real.div_rpow (sq_nonneg A) hm_pos.le, hAp] at hr
    simpa using integral_mono (integrable_const _) hint_rpow hlow_pw
  have hIk_ne : ∀ k ∈ Finset.range n,
      (∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P) ≠ 0 := fun k _ ↦ by
    have hA_pos : 0 < 1 + driftIncrement a h k := by linarith [hinc h hh_h₀ k, hγ_gt]
    exact ((div_pos (Real.rpow_pos_of_pos hA_pos p) (Real.rpow_pos_of_pos hm_pos _)).trans_le
      (hIk_ge k)).ne'
  rw [integral_rpow_abs_linearMilsteinGrid hW a α x₀ hh.1.le hp.1.le n,
    Real.log_mul hx₀p.ne' (Finset.prod_ne_zero_iff.mpr hIk_ne), Real.log_prod hIk_ne, mul_add]
  have hlog_step : ∀ k ∈ Finset.range n,
      p * Real.log (1 + driftIncrement a h k) - (p / 2) * Real.log m ≤
        Real.log (∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P) :=
    fun k _ ↦ by
      have hA_pos : 0 < 1 + driftIncrement a h k := by linarith [hinc h hh_h₀ k, hγ_gt]
      have hl := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hA_pos p)
        (Real.rpow_pos_of_pos hm_pos _)) (hIk_ge k)
      rwa [Real.log_div (Real.rpow_pos_of_pos hA_pos p).ne' (Real.rpow_pos_of_pos hm_pos _).ne',
        Real.log_rpow hA_pos, Real.log_rpow hm_pos] at hl
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlog_step)
    (div_nonneg zero_le_one (gridTime_nonneg hh.1.le n))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    gridTime_def] at hsum
  have halg : (1 / ((n : ℝ) * h)) *
      (p * ∑ x ∈ Finset.range n, Real.log (1 + driftIncrement a h x) -
        (n : ℝ) * (p / 2 * Real.log m)) =
      p * ((1 / (n : ℝ)) * ∑ x ∈ Finset.range n, Real.log (1 + driftIncrement a h x) / h) -
        p * Real.log m / (2 * h) := by rw [← Finset.sum_div]; field_simp [hh.1.ne', hn_pos.ne']
  rw [halg] at hsum
  have hpL := (div_le_iff₀ hp.1).mp hL
  rw [mul_comm, show Real.log m * p = p * Real.log m from mul_comm _ _] at hpL
  rw [gridTime_def] at hx₀_n ⊢; linarith

/-- Coercive sufficient condition: if `a(t) → +∞` as `t → +∞`, then the discrete logarithmic drift
Cesàro average diverges to `⊤` for every step size `h > 0` with `1 + ΔA_k > 0`. -/
theorem erealLiminf_discrete_log_eq_top_of_tendsto_atTop {a : ℝ → ℝ}
    (hloc : LocallyIntegrableOn a (Set.Ici 0) volume) (ha_top : Tendsto a atTop atTop)
    {h : ℝ} (hh : 0 < h) (hpos : ∀ k : ℕ, 0 < 1 + driftIncrement a h k) :
    erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, Real.log (1 + driftIncrement a h k) / h) atTop = ⊤ := by
  rw [erealLiminf_eq_top_iff, tendsto_atTop]; intro M
  let u : ℕ → ℝ := fun k ↦ Real.log (1 + driftIncrement a h k) / h
  let R : ℝ := max (2 * M + 2) 1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (tendsto_atTop.mp ha_top ((Real.exp (R * h) - 1) / h))
  let K : ℕ := ⌈max T₀ 0 / h⌉₊ + 1
  have hu_ge : ∀ k ≥ K, R ≤ u k := fun k hk ↦ by
    have htk : T₀ ≤ gridTime h k := by
      have hk_le : (⌈max T₀ 0 / h⌉₊ : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr ((Nat.le_succ _).trans hk)
      have hm := (div_le_iff₀ hh).mp ((Nat.le_ceil (max T₀ 0 / h)).trans hk_le)
      rw [gridTime_def]; linarith [le_max_left T₀ 0]
    have hint := intervalIntegrable_of_locallyIntegrableOn_Ici hloc (gridTime_nonneg hh.le k)
      (gridTime_nonneg hh.le (k + 1))
    have hinc_ge : Real.exp (R * h) - 1 ≤ driftIncrement a h k := by
      rw [driftIncrement_def]
      have hm := intervalIntegral.integral_mono_on (gridTime_mono hh.le (Nat.le_succ k))
        intervalIntegrable_const hint fun s hs ↦ hT₀ s (htk.trans hs.1)
      rw [intervalIntegral.integral_const, gridTime_succ, add_sub_cancel_left, smul_eq_mul,
        ← gridTime_succ] at hm
      exact (by field_simp [hh.ne'] : Real.exp (R * h) - 1 =
        h * ((Real.exp (R * h) - 1) / h)).trans_le hm
    dsimp [u]; rw [le_div_iff₀ hh, ← Real.exp_le_exp, Real.exp_log (hpos k)]; linarith
  let C : ℝ := ∑ k ∈ Finset.range K, |u k|
  filter_upwards [eventually_ge_atTop (max (2 * K + 1) (⌈C⌉₊ + 1))] with n hn
  have hKn : K ≤ n := by have := le_max_left (2 * K + 1) (⌈C⌉₊ + 1); omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKn
  have hn_pos : (0 : ℝ) < (K + d : ℕ) := by
    have := le_max_left (2 * K + 1) (⌈C⌉₊ + 1); exact_mod_cast (by omega : 0 < K + d)
  rw [Finset.sum_range_add]
  have hs1 : -C ≤ ∑ k ∈ Finset.range K, u k := by
    have := Finset.abs_sum_le_sum_abs u (Finset.range K); dsimp [C]; linarith [(abs_le.mp this).1]
  have hs2 : (d : ℝ) * R ≤ ∑ x ∈ Finset.range d, u (K + x) := by
    simpa using Finset.sum_le_sum fun x (_ : x ∈ Finset.range d) ↦
      hu_ge (K + x) (Nat.le_add_right _ _)
  have hd_ge : (K : ℝ) + 1 ≤ (d : ℝ) := by
    have := le_max_left (2 * K + 1) (⌈C⌉₊ + 1); exact_mod_cast (by omega : K + 1 ≤ d)
  have hC_le : C ≤ (K + d : ℕ) := by
    have hceil_le : ⌈C⌉₊ ≤ K + d :=
      (Nat.le_succ ⌈C⌉₊).trans ((le_max_right (2 * K + 1) (⌈C⌉₊ + 1)).trans hn)
    exact (Nat.le_ceil C).trans (by exact_mod_cast hceil_le)
  have hR_pos : 1 ≤ R := le_max_right _ _
  have hR_2M : 2 * M + 2 ≤ R := le_max_left _ _
  rw [one_div_mul_eq_div, le_div_iff₀ hn_pos]; push_cast at hn_pos hC_le ⊢; nlinarith

/-- Non-autonomous rational linear drift benchmark $a_L(t) = \frac{Lt}{t + L}$ on $[0, \infty)$. -/
def ratDrift (L t : ℝ) : ℝ := if 0 ≤ t then L * t / (t + L) else 0

theorem ratDrift_def (L t : ℝ) : ratDrift L t = if 0 ≤ t then L * t / (t + L) else 0 := by
  unfold ratDrift; rfl

@[simp, grind =] theorem ratDrift_apply (L t : ℝ) :
    ratDrift L t = if 0 ≤ t then L * t / (t + L) else 0 := ratDrift_def L t

private lemma continuousOn_ratDrift {L : ℝ} (hL : 0 < L) :
    ContinuousOn (ratDrift L) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ L * t / (t + L)) (Set.Ici 0) :=
    ((by fun_prop : ContinuousOn (fun t : ℝ ↦ L * t) (Set.Ici 0))).div
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ t + L) (Set.Ici 0))
      fun t ht ↦ by linarith [Set.mem_Ici.mp ht]
  exact hcont.congr fun t ht ↦ by unfold ratDrift; simp [Set.mem_Ici.mp ht]

/-- `ratDrift L` satisfies `HasUniformDriftBound` for every `L > 0`. -/
theorem satisfiesDriftBound_ratDrift {L : ℝ} (hL : 0 < L) :
    HasUniformDriftBound (ratDrift L) :=
  hasUniformDriftBound_of_bdd_on_Ici
    ((continuousOn_ratDrift hL).locallyIntegrableOn (μ := volume) measurableSet_Ici) zero_lt_one
    fun t ht ↦ by
      have ht0 : 0 ≤ t := ht; simp only [ratDrift_apply, ht0, ↓reduceIte]
      exact ⟨by linarith [div_nonneg (mul_nonneg hL.le ht0) (by linarith : 0 ≤ t + L)],
        (div_le_iff₀ (by linarith : 0 < t + L)).mpr (by nlinarith)⟩

/-- Time-averaged drift convergence $\frac{1}{t}\int_0^t \frac{Ls}{s + L}\,ds \to L$ as
$t \to \infty$. -/
theorem tendsto_time_avg_ratDrift {L : ℝ} (hL : 0 < L) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, ratDrift L s) atTop (𝓝 L) := by
  have hloc := (continuousOn_ratDrift hL).locallyIntegrableOn (μ := volume) measurableSet_Ici
  have hlow_lim : Tendsto (fun t : ℝ ↦ (1 - 1 / Real.sqrt t) *
      (L * Real.sqrt t / (Real.sqrt t + L))) atTop (𝓝 L) := by
    have hsq_inv : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h1 : Tendsto (fun t : ℝ ↦ 1 - 1 / Real.sqrt t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hsq_inv
    have h2 : Tendsto (fun t : ℝ ↦ L / (1 + L * (1 / Real.sqrt t))) atTop
        (𝓝 (L / (1 + L * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (hsq_inv.const_mul L)) (by norm_num)
    simpa using (h1.mul h2).congr' ((eventually_gt_atTop 0).mono fun t ht ↦ by
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      field_simp [hs.ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hst_le : Real.sqrt t ≤ t := by
      have := Real.sqrt_le_sqrt ht; rw [Real.sqrt_one] at this
      nlinarith [Real.sq_sqrt ht_pos.le, Real.sqrt_nonneg t]
    have hint1 := intervalIntegrable_of_locallyIntegrableOn_Ici hloc le_rfl (Real.sqrt_nonneg t)
    have hint2 := intervalIntegrable_of_locallyIntegrableOn_Ici hloc (Real.sqrt_nonneg t) ht_pos.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..Real.sqrt t, ratDrift L s :=
      intervalIntegral.integral_nonneg (Real.sqrt_nonneg t) fun s hs ↦ by
        have hs0 : 0 ≤ s := hs.1
        simp only [ratDrift_apply, hs0, ↓reduceIte]
        exact div_nonneg (mul_nonneg hL.le hs0) (by linarith)
    have hge2 : (t - Real.sqrt t) * (L * Real.sqrt t / (Real.sqrt t + L)) ≤
        ∫ s in Real.sqrt t..t, ratDrift L s := by
      let c : ℝ := L * Real.sqrt t / (Real.sqrt t + L)
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ c) volume (Real.sqrt t) t :=
        intervalIntegrable_const
      have hm := intervalIntegral.integral_mono_on hst_le hc_int hint2 fun s hs ↦ by
        have hs0 : 0 ≤ s := (Real.sqrt_nonneg t).trans hs.1
        simp only [ratDrift_apply, hs0, ↓reduceIte]
        exact (div_le_div_iff₀ (add_pos (Real.sqrt_pos.mpr ht_pos) hL)
          (add_pos_of_nonneg_of_pos hs0 hL)).mpr (by nlinarith [hs.1, sq_nonneg L])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm
    have halg : (1 - 1 / Real.sqrt t) * (L * Real.sqrt t / (Real.sqrt t + L)) =
        t⁻¹ * ((t - Real.sqrt t) * (L * Real.sqrt t / (Real.sqrt t + L))) := by
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      field_simp [ht_pos.ne', hs]; nlinarith
    rw [halg]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hint := intervalIntegrable_of_locallyIntegrableOn_Ici hloc le_rfl ht.le
    have hL_int : IntervalIntegrable (fun _ : ℝ ↦ L) volume 0 t := intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on ht.le hint hL_int fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1
      simp only [ratDrift_apply, hs0, ↓reduceIte]
      exact (div_le_iff₀ (by linarith : 0 < s + L)).mpr (by nlinarith)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have hmul : t⁻¹ * (t * L) = L := by field_simp [ht.ne']
    exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr ht.le)).trans_eq hmul

private lemma tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k) atTop (𝓝 l) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  let C : ℝ := ∑ k ∈ Finset.range K, |u k - l|
  refine ⟨max K (⌈2 * C / ε⌉₊ + 1), fun n hn ↦ ?_⟩
  have hKn : K ≤ n := (le_max_left _ _).trans hn
  have hn_gt_C : 2 * C / ε < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr ((Nat.lt_succ_self _).trans_le
      ((le_max_right _ _).trans hn)))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn_pos : (0 : ℝ) < n := (div_nonneg (mul_nonneg zero_le_two hC_nn) hε.le).trans_lt hn_gt_C
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKn
  rw [Real.dist_eq]
  have hid : (1 / ((K + d : ℕ) : ℝ)) * (∑ k ∈ Finset.range (K + d), u k) - l =
      (1 / ((K + d : ℕ) : ℝ)) * ∑ k ∈ Finset.range (K + d), (u k - l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hid, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div_mul_eq_div, div_lt_iff₀ hn_pos]
  have htri : |∑ k ∈ Finset.range (K + d), (u k - l)| ≤ C + (d : ℝ) * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_range_add]
    have hd_le : ∑ x ∈ Finset.range d, |u (K + x) - l| ≤ (d : ℝ) * (ε / 2) :=
      (Finset.sum_le_sum fun x (_ : x ∈ Finset.range d) ↦
        (Real.dist_eq (u (K + x)) l ▸ hK (K + x) (Nat.le_add_right K x)).le).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    dsimp only [C]; linarith
  have hC_lt : 2 * C < ε * ((K + d : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hε).mp hn_gt_C
    linarith
  push_cast at hC_lt ⊢; nlinarith

private lemma tendsto_driftIncrement_ratDrift {L : ℝ} (hL : 0 < L) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun k : ℕ ↦ driftIncrement (ratDrift L) h k) atTop (𝓝 (L * h)) := by
  have hloc := (continuousOn_ratDrift hL).locallyIntegrableOn (μ := volume) measurableSet_Ici
  have ha_lim : Tendsto (ratDrift L) atTop (𝓝 L) := by
    have h1 : Tendsto (fun t : ℝ ↦ L / (1 + L * t⁻¹)) atTop (𝓝 (L / (1 + L * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.const_mul L)) (by norm_num)
    rw [mul_zero, add_zero, div_one] at h1
    exact h1.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ by
      simp only [ratDrift_apply, ht.le, ↓reduceIte]; field_simp [ht.ne'])
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp ha_lim (ε / (2 * h)) (div_pos hε (by positivity))
  refine ⟨⌈max T₀ 0 / h⌉₊ + 1, fun k hk ↦ ?_⟩
  have htk : max T₀ 0 ≤ gridTime h k := by
    have hk_ge : (⌈max T₀ 0 / h⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hk
    have := (div_le_iff₀ hh).mp ((Nat.le_ceil (max T₀ 0 / h)).trans hk_ge)
    rwa [gridTime_def]
  have hint := intervalIntegrable_of_locallyIntegrableOn_Ici hloc (gridTime_nonneg hh.le k)
    (gridTime_nonneg hh.le (k + 1))
  rw [Real.dist_eq, driftIncrement_def]
  have hsub : (∫ s in gridTime h k..gridTime h (k + 1), ratDrift L s) - L * h =
      ∫ s in gridTime h k..gridTime h (k + 1), (ratDrift L s - L) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, gridTime_succ, add_sub_cancel_left, smul_eq_mul, mul_comm]
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * h))
    fun s hs ↦ by
      rw [Set.uIoc_of_le (gridTime_mono hh.le (Nat.le_succ k))] at hs
      have hd := hT₀ s ((le_max_left T₀ 0).trans (htk.trans hs.1.le))
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hd; exact hd.le
  rw [Real.norm_eq_abs] at hnorm
  have hlen : |gridTime h (k + 1) - gridTime h k| = h := by
    rw [gridTime_succ, add_sub_cancel_left, abs_of_pos hh]
  rw [hlen] at hnorm
  have hmul : ε / (2 * h) * h = ε / 2 := by field_simp [hh.ne']
  linarith

private lemma tendsto_ratDrift_continuum_exponent (L α : ℝ) :
    Tendsto (fun h : ℝ ↦ Real.log (1 + L * h) / h - α ^ 2 / (2 * (1 + L * h) ^ 2))
      (𝓝[>] 0) (𝓝 (L - α ^ 2 / 2)) := by
  have hd : HasDerivAt (fun h : ℝ ↦ Real.log (1 + L * h)) L 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul L).const_add 1).log (by norm_num)
  have hs : Tendsto (fun h : ℝ ↦ Real.log (1 + L * h) / h) (𝓝[>] 0) (𝓝 L) :=
    hd.tendsto_slope_zero_right.congr fun h ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hc : ContinuousAt (fun h : ℝ ↦ α ^ 2 / (2 * (1 + L * h) ^ 2)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
  exact hs.sub (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)

private lemma ratDrift_milstein_dichotomy_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {L : ℝ} (hL : 0 < L) (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    (α ^ 2 < 2 * L → ∃ h_pos > 0, ∀ h ∈ Set.Ioo 0 h_pos, ∀ᵐ ω ∂P,
      (0 : EReal) < erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log |linearMilsteinGrid (ratDrift L) α x₀ W h n ω|) atTop) ∧
    (2 * L < α ^ 2 → (ratDrift L, α) ∈ nonautStableRegion ∧
      ∃ h_neg > 0, ∀ h ∈ Set.Ioo 0 h_neg, ∀ᵐ ω ∂P,
        erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
          Real.log |linearMilsteinGrid (ratDrift L) α x₀ W h n ω|) atTop < (0 : EReal)) := by
  obtain ⟨h₀, γ_low, γ_high, ha⟩ := satisfiesDriftBound_ratDrift hL
  obtain ⟨h_star, hh_star, C_up, _, C_low, _, hrem⟩ :=
    thm1_linear_of_tendsto_inv_sq hW ha α hx₀
  have hbase_lim := tendsto_ratDrift_continuum_exponent L α
  have hstep_sq : ∀ {h : ℝ}, h ∈ Set.Ioo 0 (min h_star h₀) → ∀ᵐ ω ∂P,
      erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
          Real.log |linearMilsteinGrid (ratDrift L) α x₀ W h n ω|) atTop ≤
        ((Real.log (1 + L * h) / h - α ^ 2 / (2 * (1 + L * h) ^ 2) + C_up * h : ℝ) : EReal) ∧
      ((Real.log (1 + L * h) / h - α ^ 2 / (2 * (1 + L * h) ^ 2) -
          C_low * Real.sqrt h : ℝ) : EReal) ≤
        erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
          Real.log |linearMilsteinGrid (ratDrift L) α x₀ W h n ω|) atTop := by
    intro h hh
    have hh1 : h ∈ Set.Ioo 0 h_star := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    have hh2 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
    have h1Lh : 0 < 1 + L * h := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL.le hh.1.le)
    have hS : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement (ratDrift L) h k) ^ 2) atTop
        (𝓝 (1 / (1 + L * h) ^ 2)) :=
      tendsto_cesaro_of_tendsto (((ContinuousAt.div continuousAt_const
        ((continuousAt_const.add continuousAt_id).pow 2)
        (sq_pos_of_pos h1Lh).ne').tendsto).comp (tendsto_driftIncrement_ratDrift hL hh.1))
    have hL_seq : Tendsto (fun k : ℕ ↦ Real.log (1 + driftIncrement (ratDrift L) h k) / h)
        atTop (𝓝 (Real.log (1 + L * h) / h)) :=
      (((Real.continuousAt_log h1Lh.ne').comp (continuousAt_const.add continuousAt_id)).tendsto.comp
        (tendsto_driftIncrement_ratDrift hL hh.1)).div_const h
    have hL_abs : Tendsto (fun k : ℕ ↦ Real.log |1 + driftIncrement (ratDrift L) h k| / h)
        atTop (𝓝 (Real.log (1 + L * h) / h)) :=
      hL_seq.congr fun k ↦ by rw [abs_of_pos (by linarith [(ha.2.2.2 h hh2 k).1, ha.2.2.1])]
    have hls := erealLimsup_of_tendsto (tendsto_cesaro_of_tendsto hL_abs)
    have hli := erealLiminf_of_tendsto (tendsto_cesaro_of_tendsto hL_seq)
    have halg : α ^ 2 / 2 * (1 / (1 + L * h) ^ 2) = α ^ 2 / (2 * (1 + L * h) ^ 2) := by
      field_simp [h1Lh.ne']
    refine (hrem h hh1 _ hS).mono fun ω ⟨hu, hl⟩ ↦ ?_
    rw [hls, halg, ← EReal.coe_sub, ← EReal.coe_add] at hu
    rw [hli, halg, ← EReal.coe_sub, ← EReal.coe_sub] at hl
    exact ⟨hu, hl⟩
  refine ⟨fun hsmall ↦ ?_, fun hlarge ↦ ⟨?_, ?_⟩⟩
  · have hlim : Tendsto (fun h : ℝ ↦ Real.log (1 + L * h) / h -
        α ^ 2 / (2 * (1 + L * h) ^ 2) - C_low * Real.sqrt h) (𝓝[>] 0) (𝓝 (L - α ^ 2 / 2)) := by
      have hc : Continuous (fun h : ℝ ↦ C_low * Real.sqrt h) := by fun_prop
      simpa using hbase_lim.sub ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp
      (hlim.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < L - α ^ 2 / 2)))
    refine ⟨min δ (min h_star h₀), lt_min hδ (lt_min hh_star.1 ha.2.1), fun h hh ↦ ?_⟩
    have hh_mem : h ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hh.1]
          exact hh.2.trans_le (min_le_left _ _), hh.1⟩
    exact (hstep_sq ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩).mono fun _ ⟨_, hl⟩ ↦
      (EReal.coe_pos.mpr (hmem hh_mem)).trans_le hl
  · refine ⟨ha.1, ?_⟩
    rw [erealLimsup_of_tendsto (tendsto_time_avg_ratDrift hL), ← EReal.coe_sub]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · have hlim : Tendsto (fun h : ℝ ↦ Real.log (1 + L * h) / h -
        α ^ 2 / (2 * (1 + L * h) ^ 2) + C_up * h) (𝓝[>] 0) (𝓝 (L - α ^ 2 / 2)) := by
      have hc : Continuous (fun h : ℝ ↦ C_up * h) := by fun_prop
      simpa using hbase_lim.add ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp
      (hlim.eventually (gt_mem_nhds (by linarith : L - α ^ 2 / 2 < 0)))
    refine ⟨min δ (min h_star h₀), lt_min hδ (lt_min hh_star.1 ha.2.1), fun h hh ↦ ?_⟩
    have hh_mem : h ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hh.1]
          exact hh.2.trans_le (min_le_left _ _), hh.1⟩
    exact (hstep_sq ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩).mono fun _ ⟨hu, _⟩ ↦
      hu.trans_lt (EReal.coe_neg'.mpr (hmem hh_mem))

/-- Linear stabilization and instability dichotomy on canonical Wiener space `stdWienerInfinitePi`
with `gluedWienerProcess` for `ratDrift L` ($L > 0$): small noise ($\alpha^2 < 2L$) leaves the
discrete Milstein scheme almost surely exponentially unstable for small step sizes, whereas large
noise ($\alpha^2 > 2L$) places `(ratDrift L, α)` in `nonautStableRegion` and makes the discrete
Milstein scheme almost surely exponentially stable. -/
theorem ratDrift_milstein_stabilization_and_instability {L : ℝ} (hL : 0 < L)
    (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    (α ^ 2 < 2 * L → ∃ h_pos > 0, ∀ h ∈ Set.Ioo 0 h_pos, ∀ᵐ ω ∂stdWienerInfinitePi,
      (0 : EReal) < erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log |linearMilsteinGrid (ratDrift L) α x₀ gluedWienerProcess h n ω|) atTop) ∧
    (2 * L < α ^ 2 → (ratDrift L, α) ∈ nonautStableRegion ∧
      ∃ h_neg > 0, ∀ h ∈ Set.Ioo 0 h_neg, ∀ᵐ ω ∂stdWienerInfinitePi,
        erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
          Real.log |linearMilsteinGrid (ratDrift L) α x₀ gluedWienerProcess h n ω|) atTop <
          (0 : EReal)) :=
  ratDrift_milstein_dichotomy_general
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable) hL α hx₀

/-- Discontinuous unbounded linear drift equal to `⌊t⌋₊ + 1` on `[n, n + 1 / n]` for integers
`n ≥ 1`, and `0` elsewhere. -/
def discontinuousUnboundedDrift (t : ℝ) : ℝ :=
  if 1 ≤ t ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 / (⌊t⌋₊ : ℝ) then (⌊t⌋₊ : ℝ) + 1 else 0

theorem discontinuousUnboundedDrift_def (t : ℝ) :
    discontinuousUnboundedDrift t =
      if 1 ≤ t ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 / (⌊t⌋₊ : ℝ) then (⌊t⌋₊ : ℝ) + 1 else 0 := by
  unfold discontinuousUnboundedDrift; rfl

@[simp, grind =] theorem discontinuousUnboundedDrift_apply (t : ℝ) :
    discontinuousUnboundedDrift t =
      if 1 ≤ t ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 / (⌊t⌋₊ : ℝ) then (⌊t⌋₊ : ℝ) + 1 else 0 :=
  discontinuousUnboundedDrift_def t

private lemma locallyIntegrableOn_discontinuousUnboundedDrift :
    LocallyIntegrableOn discontinuousUnboundedDrift (Set.Ici 0) volume := by
  have hm_fl : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp Nat.measurable_floor
  have hm : Measurable discontinuousUnboundedDrift := by
    unfold discontinuousUnboundedDrift
    exact Measurable.ite (measurableSet_Ici.inter
      (measurableSet_le (measurable_id.sub hm_fl) (measurable_const.div hm_fl)))
      (hm_fl.add measurable_const) measurable_const
  have hdom : ContinuousOn (fun t : ℝ ↦ |t| + 1) (Set.Ici 0) :=
    (continuous_abs.add continuous_const).continuousOn
  refine (hdom.locallyIntegrableOn (μ := volume) measurableSet_Ici).mono hm.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  unfold discontinuousUnboundedDrift; split_ifs with h
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by linarith [abs_nonneg t])]
    linarith [Nat.floor_le (zero_le_one.trans h.1), le_abs_self t]
  · simp

private lemma integral_unit_discontinuousUnboundedDrift {k : ℕ} (hk : 1 ≤ k) :
    ∫ s in (k : ℝ)..((k : ℝ) + 1), discontinuousUnboundedDrift s = 1 + 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1k_pos : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
  have h1k_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
  have hint := fun a b (ha : 0 ≤ a) (hab : a ≤ b) ↦
    intervalIntegrable_of_locallyIntegrableOn_Ici locallyIntegrableOn_discontinuousUnboundedDrift
      ha (ha.trans hab)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint (k : ℝ) ((k : ℝ) + 1 / (k : ℝ)) hk_pos.le (by linarith))
    (hint ((k : ℝ) + 1 / (k : ℝ)) ((k : ℝ) + 1) (by linarith) (by linarith))]
  have hp1 : ∫ s in (k : ℝ)..((k : ℝ) + 1 / (k : ℝ)), discontinuousUnboundedDrift s =
      1 + 1 / (k : ℝ) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn discontinuousUnboundedDrift (fun _ ↦ (k : ℝ) + 1)
        (Set.Ioo (k : ℝ) ((k : ℝ) + 1 / (k : ℝ))) := fun s hs ↦ by
      have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff (hk_pos.trans hs.1).le).mpr
        ⟨hs.1.le, by linarith [hs.2]⟩
      rw [discontinuousUnboundedDrift_apply,
        ite_eq_left ⟨(by exact_mod_cast hk : (1 : ℝ) ≤ k).trans hs.1.le,
          by rw [hfl]; linarith [hs.2]⟩, hfl]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith), smul_eq_mul]
    field_simp [hk_pos.ne']; ring
  have hp2 : ∫ s in ((k : ℝ) + 1 / (k : ℝ))..((k : ℝ) + 1), discontinuousUnboundedDrift s = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff (by linarith [hs.1])).mpr
      ⟨by linarith [hs.1], hs.2⟩
    rw [discontinuousUnboundedDrift_apply]
    exact ite_eq_right fun hc ↦ by rw [hfl] at hc; linarith [hs.1, hc.2]
  rw [hp1, hp2, add_zero]

private lemma integral_unit_discontinuousUnboundedDrift_le (j : ℕ) :
    ∫ s in (j : ℝ)..((j : ℝ) + 1), discontinuousUnboundedDrift s ≤ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.cast_zero, zero_add, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [discontinuousUnboundedDrift_apply]
        exact ite_eq_right fun hc ↦ by linarith [hs.2, hc.1]]
    norm_num
  · rw [integral_unit_discontinuousUnboundedDrift hj]
    have : 1 / (j : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg j)
    linarith

/-- `discontinuousUnboundedDrift` is unbounded on `[0, ∞)` yet satisfies `SatisfiesDriftBound`
with `h₀ = 1`, `γ_low = 0`, and `γ_high = 4`. -/
theorem satisfiesDriftBound_discontinuousUnboundedDrift :
    (∀ M : ℝ, ∃ t ≥ 0, M < discontinuousUnboundedDrift t) ∧
      SatisfiesDriftBound discontinuousUnboundedDrift 1 0 4 := by
  refine ⟨fun M ↦ ?_, locallyIntegrableOn_discontinuousUnboundedDrift, zero_lt_one,
    by norm_num, fun h hh k ↦ ?_⟩
  · let m : ℕ := max ⌈M⌉₊ 1
    refine ⟨(m : ℝ), by positivity, ?_⟩
    rw [discontinuousUnboundedDrift_apply, Nat.floor_natCast, sub_self,
      ite_eq_left ⟨by exact_mod_cast le_max_right ⌈M⌉₊ 1, by positivity⟩]
    linarith [(Nat.le_ceil M).trans (by exact_mod_cast le_max_left ⌈M⌉₊ 1 : (⌈M⌉₊ : ℝ) ≤ m)]
  · have hnn : ∀ s, 0 ≤ discontinuousUnboundedDrift s := fun s ↦ by
      rw [discontinuousUnboundedDrift_apply]; split_ifs <;> positivity
    have hint := fun a b (ha : 0 ≤ a) (hab : a ≤ b) ↦
      intervalIntegrable_of_locallyIntegrableOn_Ici locallyIntegrableOn_discontinuousUnboundedDrift
        ha (ha.trans hab)
    rw [driftIncrement_def]
    refine ⟨intervalIntegral.integral_nonneg (gridTime_mono hh.1.le (Nat.le_succ k))
      fun s _ ↦ hnn s, ?_⟩
    let m : ℕ := ⌊gridTime h k⌋₊
    have hm_le : (m : ℝ) ≤ gridTime h k := Nat.floor_le (gridTime_nonneg hh.1.le k)
    have hle_b : gridTime h (k + 1) ≤ (m : ℝ) + 2 := by
      rw [gridTime_succ]; linarith [Nat.lt_floor_add_one (gridTime h k), hh.2]
    have hsub : ∫ s in gridTime h k..gridTime h (k + 1), discontinuousUnboundedDrift s ≤
        ∫ s in (m : ℝ)..((m : ℝ) + 2), discontinuousUnboundedDrift s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint (m : ℝ) (gridTime h k) (Nat.cast_nonneg m) hm_le)
        (hint (gridTime h k) ((m : ℝ) + 2) (gridTime_nonneg hh.1.le k)
          ((gridTime_mono hh.1.le (Nat.le_succ k)).trans hle_b)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint (gridTime h k) (gridTime h (k + 1)) (gridTime_nonneg hh.1.le k)
            (gridTime_mono hh.1.le (Nat.le_succ k)))
          (hint (gridTime h (k + 1)) ((m : ℝ) + 2) (gridTime_nonneg hh.1.le (k + 1)) hle_b)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hm_le fun s _ ↦ hnn s,
        intervalIntegral.integral_nonneg (μ := volume) hle_b fun s _ ↦ hnn s]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint (m : ℝ) ((m : ℝ) + 1) (Nat.cast_nonneg m) (by linarith))
      (hint ((m : ℝ) + 1) ((m : ℝ) + 2) (by positivity) (by linarith))
    have hu2 : ∫ s in ((m : ℝ) + 1)..((m : ℝ) + 2), discontinuousUnboundedDrift s ≤ 2 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        integral_unit_discontinuousUnboundedDrift_le (m + 1)
    linarith [integral_unit_discontinuousUnboundedDrift_le m]

/-- Time-averaged drift convergence $\frac{1}{t}\int_0^t a(s)\,ds \to 1$ for
`discontinuousUnboundedDrift`. -/
theorem tendsto_time_avg_discontinuousUnboundedDrift :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s) atTop (𝓝 1) := by
  have hnn : ∀ s, 0 ≤ discontinuousUnboundedDrift s := fun s ↦ by
    rw [discontinuousUnboundedDrift_apply]; split_ifs <;> positivity
  have hint := fun a b (ha : 0 ≤ a) (hab : a ≤ b) ↦
    intervalIntegrable_of_locallyIntegrableOn_Ici locallyIntegrableOn_discontinuousUnboundedDrift
      ha (ha.trans hab)
  let I : ℕ → ℝ := fun n ↦ ∫ s in (0 : ℝ)..(n : ℝ), discontinuousUnboundedDrift s
  have hI_diff : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - (n : ℝ))⁻¹ • (I (n + 1) - I n))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hstep := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (n : ℝ) le_rfl (Nat.cast_nonneg n))
      (hint (n : ℝ) ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n))
    have hunit : ∫ s in (n : ℝ)..((n + 1 : ℕ) : ℝ), discontinuousUnboundedDrift s =
        1 + 1 / (n : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using integral_unit_discontinuousUnboundedDrift hn
    have hb : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    dsimp only; rw [hb, inv_one, one_smul]; dsimp [I]; linarith
  have hI_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * I n) atTop (𝓝 1) :=
    tendsto_stolz_cesaro_atTop Nat.strictMono_cast tendsto_natCast_atTop_atTop hI_diff
  have hfl_top : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ ht ↦ Nat.le_floor ht⟩
  have hlow_t : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) / ((⌊t⌋₊ : ℝ) + 1)) *
      ((⌊t⌋₊ : ℝ)⁻¹ * I ⌊t⌋₊)) atTop (𝓝 1) := by
    have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / (1 + (n : ℝ)⁻¹)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [add_zero, div_one] at h1
      exact h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        field_simp [hn_pos.ne'])
    have hm : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ)⁻¹ * I n)) atTop (𝓝 1) := by
      simpa using hrat.mul hI_lim
    exact (hm.comp hfl_top).congr fun _ ↦ rfl
  have hhigh_t : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)⁻¹ * I ⌊t⌋₊ + 2 * (⌊t⌋₊ : ℝ)⁻¹)
      atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    have ha_sum : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * I n + (2 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using hI_lim.add h2
    exact (ha_sum.comp hfl_top).congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hhigh_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    let n : ℕ := ⌊t⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have htn1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hI_le : I n ≤ ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (n : ℝ) le_rfl hn_pos.le)
        (hint (n : ℝ) t hn_pos.le hnt)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hnt fun s _ ↦ hnn s]
    have hI_nn : 0 ≤ I n := intervalIntegral.integral_nonneg hn_pos.le fun s _ ↦ hnn s
    calc ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ)⁻¹ * I n)
        = ((n : ℝ) + 1)⁻¹ * I n := by field_simp [hn_pos.ne']
      _ ≤ t⁻¹ * I n := mul_le_mul_of_nonneg_right
          (inv_anti₀ ht_pos htn1) hI_nn
      _ ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s :=
          mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr ht_pos.le)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    let n : ℕ := ⌊t⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht_pos.le
    have htn1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hint_le : ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s ≤ I n + 2 := by
      have h1 : ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s ≤
          ∫ s in (0 : ℝ)..((n : ℝ) + 1), discontinuousUnboundedDrift s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t le_rfl ht_pos.le)
          (hint t ((n : ℝ) + 1) ht_pos.le htn1)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) htn1 fun s _ ↦ hnn s]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (n : ℝ) le_rfl hn_pos.le)
        (hint (n : ℝ) ((n : ℝ) + 1) hn_pos.le (by linarith))] at h1
      linarith [integral_unit_discontinuousUnboundedDrift_le n]
    have hinv_le : t⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos hnt
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s :=
      intervalIntegral.integral_nonneg ht_pos.le fun s _ ↦ hnn s
    calc t⁻¹ * ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s
        ≤ (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..t, discontinuousUnboundedDrift s :=
          mul_le_mul_of_nonneg_right hinv_le hint_nn
      _ ≤ (n : ℝ)⁻¹ * (I n + 2) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * I n + 2 * (n : ℝ)⁻¹ := by ring

/-- For $|\alpha| > \sqrt{2}$ (`2 < α ^ 2`), `(discontinuousUnboundedDrift, α)` lies in
`nonautStableRegion` and the continuous linear non-autonomous SDE is almost surely exponentially
stable. -/
theorem ae_stabilization_discontinuousUnboundedDrift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {α : ℝ} (hα : 2 < α ^ 2) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    (discontinuousUnboundedDrift, α) ∈ nonautStableRegion ∧
      ∀ᵐ ω ∂P, erealLimsup (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ *
          Real.log |linearNonautSolution discontinuousUnboundedDrift α x₀ W t ω|) atTop < 0 ∧
        Tendsto (fun t : ℝ≥0 ↦ linearNonautSolution discontinuousUnboundedDrift α x₀ W t ω)
          atTop (𝓝 0) := by
  have hstab : (discontinuousUnboundedDrift, α) ∈ nonautStableRegion := by
    refine ⟨satisfiesDriftBound_discontinuousUnboundedDrift.2.1, ?_⟩
    rw [erealLimsup_of_tendsto tendsto_time_avg_discontinuousUnboundedDrift, ← EReal.coe_sub,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    linarith
  exact ⟨hstab, ae_erealLimsup_log_linearNonautSolution_lt_zero hstab hx₀ hW hcont⟩

end InfiniteExponentAndBenchmarks

end Papers.arxiv_2608_09756

end
