module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2606_11992.Defs
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.RandomModels
import Papers.arxiv_2606_11992.HypergeometricTail
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Properties 1–2 and Hitting-Time Window Setup for Lemma 3.3

This module provides internal lemmas for `Papers.«arxiv-2606.11992».SmallProperties`:
* **Property 1** (`whp_maxDeg_bound`): with high probability `Δ(G_τ) ≤ 20 log n`.
* **Property 2** (`whp_smallVertices_card_bound`): with high probability
  `|SMALL(G_τ)| ≤ n^{(1-ε)/2}`.
* **Hitting Window Bounds** (`HittingWindowBounds`, `eventually_windowSetup`): bundled asymptotic
  parameter bounds on the hitting-time window `[m⁻, m⁺]` used for Properties 3 and 4.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Properties 1 and 2: Maximum Degree and Number of Low-Degree Vertices -/

section DegreeProperties

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

lemma eventually_edgeBounds_and_window_thresholds
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    (∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n)) ∧
    (∀ᶠ n : ℕ in atTop,
      Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ edgeCount (G n)) ∧
    (∀ᶠ n : ℕ in atTop,
      Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ edgeCount (G n)) := by
  have hG_edges_lb : ∀ᶠ n : ℕ in atTop,
      ((1 / 2 + ε) * (n : ℝ) ^ 2) ≤ (edgeCount (G n) : ℝ) := by
    filter_upwards [hbal, hdirac] with n hbn hdn
    exact (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hG_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n) := by
    filter_upwards [hG_edges_lb, eventually_ge_atTop 2] with n hlb hn2
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpos_r : (0 : ℝ) < (edgeCount (G n) : ℝ) := by nlinarith
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos_r)
  have hmMinus_le : ∀ᶠ n : ℕ in atTop,
      Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ edgeCount (G n) := by
    filter_upwards [hG_pos, eventually_ge_atTop 3] with n _ hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hlog_le
    exact Nat.floor_le_of_le (by nlinarith [show (0 : ℝ) ≤ (edgeCount (G n) : ℝ) by positivity])
  have hmPlus_le : ∀ᶠ n : ℕ in atTop,
      Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ edgeCount (G n) := by
    filter_upwards [hG_pos, eventually_ge_atTop 10] with n _ hn10
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_le : 2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        calc
          Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ (2 : ℕ)) := by
            rw [Real.sq_sqrt (by positivity)]
          _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
      have hlin := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 4 + 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity),
          sq_nonneg ((n : ℝ) / 4 - 1)]
      linarith
    have hdiv_le : 2 * Real.log (n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hlog_le
    exact Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) ≤ (edgeCount (G n) : ℝ) by positivity])
  exact ⟨hG_pos, hmMinus_le, hmPlus_le⟩

private lemma two_le_log_of_ten_le {n : ℕ} (hn10 : 10 ≤ n) : (2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  rw [← Real.log_exp 2]
  refine Real.log_le_log (Real.exp_pos 2) ?_
  have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

/-- **Lemma 3.3 (Property 1)**: With high probability, `Δ(G_τ) ≤ 20 log n`. -/
lemma whp_maxDeg_bound (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        (maxDeg (processGraph (G n) σ (tauTwo (G n) σ)) : ℝ) ≤ 20 * Real.log (n : ℝ)}) := by
  classical
  let mPlus : ℕ → ℕ := fun n ↦
    Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let pPlus : ℕ → unitInterval := fun n ↦
    ⟨min ((mPlus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨hG_pos, _, hmPlus_le⟩ := eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hpPlus_eq : ∀ᶠ n : ℕ in atTop,
      (pPlus n : ℝ) = (mPlus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmPlus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have htau_le : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n}) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hitting_time_window_nat G A B hε0 hbal hdirac) tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    filter_upwards with n
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    exact measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  refine whp_processGraph_tauTwo_of_antitone G pPlus mPlus
    (fun n H ↦ (maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ))
    (fun n ↦ antitone_maxDeg_bound n) hG_pos hmPlus_le hpPlus_eq htau_le ?_
  have hbad_zero : Tendsto (fun n ↦
      (subgraphBinomial (G n) (pPlus n)).real
        {H : SimpleGraph (V n) | ¬ ((maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ))})
      atTop (nhds 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-9 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (9 : ℝ))⁻¹) atTop (nhds 0) :=
        ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9)).comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      have h2 := h1.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards with n
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hbal, hdirac, hG_pos, hpPlus_eq, eventually_ge_atTop 10] with
      n hbn hdn hpos hp_eq hn10
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_log_of_ten_le hn10
    have hne_V : Nonempty (V n) := by
      rw [← Fintype.card_pos_iff, hbn.card_eq]
      omega
    have : Countable (V n) := inferInstance
    have _ := isProbabilityMeasure_subgraphBinomial (G n) (pPlus n)
    have hunion_sub : {H : SimpleGraph (V n) | ¬ ((maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ))} ⊆
        ⋃ v ∈ (Finset.univ : Finset (V n)),
          {H : SimpleGraph (V n) | 20 * Real.log (n : ℝ) ≤ (deg H v : ℝ)} := by
      intro H hH
      simp only [Set.mem_ofPred_eq, not_le] at hH
      obtain ⟨v, _, hv⟩ :=
        Finset.exists_max_image Finset.univ (fun v ↦ H.degree v) Finset.univ_nonempty
      have hmax_le : H.maxDegree ≤ H.degree v := by
        unfold SimpleGraph.maxDegree
        have hm : (Finset.univ.image fun w ↦ H.degree w).max ≤ (H.degree v : WithBot ℕ) := by
          rw [Finset.max_le_iff]
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨w, _, rfl⟩
          exact WithBot.coe_le_coe.mpr (hv w (Finset.mem_univ w))
        cases hm_eq : (Finset.univ.image fun w ↦ H.degree w).max with
        | bot => simp
        | coe k =>
          rw [hm_eq] at hm
          exact WithBot.coe_le_coe.mp hm
      have hmax_r : (maxDeg H : ℝ) ≤ (deg H v : ℝ) := by
        change (H.maxDegree : ℝ) ≤ (H.degree v : ℝ)
        exact_mod_cast hmax_le
      exact Set.mem_biUnion (Finset.mem_univ v) (by simp only [Set.mem_ofPred_eq]; linarith)
    let k₀ : ℕ := Nat.ceil (20 * Real.log (n : ℝ))
    have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (by linarith)
    have hv_bound : ∀ v : V n,
        (subgraphBinomial (G n) (pPlus n)).real
          {H : SimpleGraph (V n) | 20 * Real.log (n : ℝ) ≤ (deg H v : ℝ)} ≤
        (Bin(n, pPlus n)).real {k : ℕ | 20 * Real.log (n : ℝ) ≤ (k : ℝ)} := by
      intro v
      have hset_G : {H : SimpleGraph (V n) | 20 * Real.log (n : ℝ) ≤ (deg H v : ℝ)} =
          {H : SimpleGraph (V n) | deg H v ≤ k₀ - 1}ᶜ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, k₀]
        constructor
        · intro h1 h2
          have hceil : Nat.ceil (20 * Real.log (n : ℝ)) ≤ deg H v := Nat.ceil_le.mpr h1
          omega
        · intro h1
          have hgt : Nat.ceil (20 * Real.log (n : ℝ)) ≤ deg H v := by omega
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hgt)
      have hset_B : {k : ℕ | 20 * Real.log (n : ℝ) ≤ (k : ℝ)} = (Set.Iic (k₀ - 1))ᶜ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, k₀]
        constructor
        · intro h1 h2
          have hceil : Nat.ceil (20 * Real.log (n : ℝ)) ≤ k := Nat.ceil_le.mpr h1
          omega
        · intro h1
          have hgt : Nat.ceil (20 * Real.log (n : ℝ)) ≤ k := by omega
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hgt)
      rw [hset_G, hset_B, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
        probReal_compl_eq_one_sub measurableSet_Iic,
        subgraphBinomial_deg_le_real_eq (G n) (pPlus n) v (k₀ - 1)]
      linarith [binomial_real_Iic_anti (pPlus n) (k₀ - 1)
        ((balanced_bipartite_deg_le_and_edges hbn hdn).1 v)]
    have hec_lb : (1 / 2 + ε) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) :=
      (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
    have hec_ge_n : (n : ℝ) ≤ (edgeCount (G n) : ℝ) := by nlinarith
    have hp_ub : (pPlus n : ℝ) ≤ 2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (edgeCount (G n) : ℝ) := by
      rw [hp_eq, div_le_iff₀ (by exact_mod_cast hpos)]
      have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) by positivity)
      have h1 : 1 / (edgeCount (G n) : ℝ) * (edgeCount (G n) : ℝ) = 1 :=
        one_div_mul_cancel (by exact_mod_cast (by omega : edgeCount (G n) ≠ 0))
      linarith
    have hnp_le : 2 * Real.exp 1 * ((n : ℝ) * (pPlus n : ℝ)) ≤ 20 * Real.log (n : ℝ) := by
      have hp0 : (0 : ℝ) ≤ (pPlus n : ℝ) := (pPlus n).2.1
      have hnp : (n : ℝ) * (pPlus n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        calc
          (n : ℝ) * (pPlus n : ℝ)
              ≤ (n : ℝ) * (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (edgeCount (G n) : ℝ)) :=
                mul_le_mul_of_nonneg_left hp_ub (by positivity)
          _ = 2 * Real.log (n : ℝ) + (n : ℝ) / (edgeCount (G n) : ℝ) := by
                rw [mul_add, mul_div_cancel₀ _ hn_pos.ne', mul_one_div]
          _ ≤ 2 * Real.log (n : ℝ) + 1 := by linarith [(div_le_one (by positivity)).mpr hec_ge_n]
          _ ≤ 3 * Real.log (n : ℝ) := by linarith
      have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos 1]
    have hchern : (Bin(n, pPlus n)).real {k : ℕ | 20 * Real.log (n : ℝ) ≤ (k : ℝ)} ≤
        (n : ℝ) ^ (-10 : ℝ) := by
      have hc := binomial_chernoff_large n (pPlus n) hnp_le
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2)]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [← Real.log_exp (1 / 2)]
        exact Real.log_le_log (Real.exp_pos _) hexp_half
      have hrpow_le : (2 : ℝ) ^ (-(20 * Real.log (n : ℝ))) ≤ (n : ℝ) ^ (-10 : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact hc.trans hrpow_le
    calc
      (subgraphBinomial (G n) (pPlus n)).real
          {H : SimpleGraph (V n) | ¬ ((maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ))}
          ≤ (subgraphBinomial (G n) (pPlus n)).real
              (⋃ v ∈ (Finset.univ : Finset (V n)),
                {H : SimpleGraph (V n) | 20 * Real.log (n : ℝ) ≤ (deg H v : ℝ)}) :=
            measureReal_mono hunion_sub (measure_ne_top _ _)
      _ ≤ ∑ v ∈ (Finset.univ : Finset (V n)),
            (subgraphBinomial (G n) (pPlus n)).real
              {H : SimpleGraph (V n) | 20 * Real.log (n : ℝ) ≤ (deg H v : ℝ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset (V n)), (n : ℝ) ^ (-10 : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ (hv_bound v).trans hchern
      _ = (2 * (n : ℝ)) * (n : ℝ) ^ (-10 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, hbn.card_eq, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat]
      _ = 2 * ((n : ℝ) * (n : ℝ) ^ (-10 : ℝ)) := by ring
      _ = 2 * (n : ℝ) ^ (-9 : ℝ) := by
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
  have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (pPlus n)
  have hcompl : Tendsto (fun n ↦
      1 - (subgraphBinomial (G n) (pPlus n)).real
        {H : SimpleGraph (V n) | ¬ ((maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ))})
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hbad_zero
  rw [sub_zero] at hcompl
  refine hcompl.congr' ?_
  filter_upwards with n
  have : Countable (V n) := inferInstance
  have hadd := measureReal_add_measureReal_compl
    (μ := subgraphBinomial (G n) (pPlus n))
    (s := {H : SimpleGraph (V n) | (maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ)})
    (Set.toFinite _).measurableSet
  rw [probReal_univ] at hadd
  change (subgraphBinomial (G n) (pPlus n)).real
      {H | (maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ)} +
    (subgraphBinomial (G n) (pPlus n)).real
      {H | ¬ ((maxDeg H : ℝ) ≤ 20 * Real.log (n : ℝ))} = 1 at hadd
  linarith

lemma real_lower_tail_exp_arg {n ε ξ p dMin t : ℝ}
    (hn_pos : 0 < n) (hn_ge : 2 ≤ n) (hlog_ge : 2 ≤ Real.log n)
    (hε0 : 0 < ε) (hξ0 : 0 < ξ) (hξ_quarter : ξ ≤ 1 / 4)
    (hp_lb : Real.log n / n - 2 / n ^ 2 ≤ p)
    (hd_ge : (1 / 2 + ε) * n ≤ dMin) (ht_le : t ≤ ξ * Real.log n)
    (hsmall_n : 2 * (1 / 2 + ε) / n ≤ 1)
    (hsmall_sq : ξ * ((Real.log n) ^ 2 * n ^ (-1 : ℝ)) ≤ 1) :
    (1 / 2 + ε) * Real.log n - 2 ≤ p * (dMin - t) := by
  have hdiff_ge : (1 / 2 + ε) * n - ξ * Real.log n ≤ dMin - t := by linarith
  have hp_lb0 : 0 ≤ Real.log n / n - 2 / n ^ 2 := by
    have : 2 / n ^ 2 ≤ Real.log n / n := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    linarith
  have hdiff0 : 0 ≤ (1 / 2 + ε) * n - ξ * Real.log n := by
    have hlog_le : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    nlinarith
  have hmul : (Real.log n / n - 2 / n ^ 2) * ((1 / 2 + ε) * n - ξ * Real.log n) ≤
      p * (dMin - t) :=
    mul_le_mul hp_lb hdiff_ge hdiff0 (by linarith)
  have hexpand : (Real.log n / n - 2 / n ^ 2) * ((1 / 2 + ε) * n - ξ * Real.log n) =
      (1 / 2 + ε) * Real.log n -
        (2 * (1 / 2 + ε) / n + ξ * ((Real.log n) ^ 2 * n ^ (-1 : ℝ))) +
        2 * ξ * Real.log n / n ^ 2 := by
    rw [Real.rpow_neg_one]
    field_simp [hn_pos.ne']
    ring
  have hnonneg_tail : 0 ≤ 2 * ξ * Real.log n / n ^ 2 := by positivity
  linarith

/-- Lower-tail bound `ℙ(Bin(dMin, pMinus) ≤ ⌊ξ log n⌋) ≤ n^{-1/2 - 3ε/4}` for large `n`. -/
lemma eventually_binom_lower_tail_small
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε ξ : ℝ} (hε0 : 0 < ε) (hξ_pos : 0 < ξ) (hξ_quarter : ξ ≤ 1 / 4)
    (hξ_log : ξ * Real.log (2 * Real.exp 1 / ξ) ≤ ε / 8)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    let mMinus : ℕ → ℕ := fun n ↦
      Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
    let pMinus : ℕ → unitInterval := fun n ↦
      ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
        Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
    ∀ᶠ n in atTop, ∀ v : V n,
      (Bin(deg (G n) v, pMinus n)).real (Set.Iic (Nat.floor (ξ * Real.log (n : ℝ)))) ≤
        (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
  intro mMinus pMinus
  obtain ⟨hG_pos, hmMinus_le, _⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hpMinus_eq : ∀ᶠ n : ℕ in atTop,
      (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have hlog_small_eps : ∀ᶠ n : ℕ in atTop,
      2 * Real.exp 2 * Real.log (n : ℝ) * (n : ℝ) ^ (-(ε / 16)) ≤ 1 := by
    have hlim :=
      ((tendsto_log_mul_rpow_neg_zero (show 0 < ε / 16 by positivity)).const_mul (2 * Real.exp 2))
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    linarith
  have hlog_sq_small : ∀ᶠ n : ℕ in atTop,
      ξ * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ)) ≤ 1 := by
    have hlim := ((tendsto_log_pow_mul_rpow_neg_zero 2 zero_lt_one).const_mul ξ)
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    linarith
  filter_upwards [hbal, hdirac, hG_pos, hpMinus_eq, hlog_small_eps, hlog_sq_small,
    eventually_ge_atTop 10] with n hbn hdn hpos hp_eq hsmall1 hsmall2 hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_log_of_ten_le hn10
  have hec_lb : (1 / 2 + ε) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) :=
    (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hec_ge_half : (1 / 2) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) := by nlinarith
  have hp_ub : (pMinus n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
    rw [hp_eq, div_le_iff₀ (by exact_mod_cast hpos)]
    exact Nat.floor_le (by positivity)
  have hp_lb : Real.log (n : ℝ) / (n : ℝ) - 2 / (n : ℝ) ^ 2 ≤ (pMinus n : ℝ) := by
    have h1 : Real.log (n : ℝ) / (n : ℝ) - 1 / (edgeCount (G n) : ℝ) ≤ (pMinus n : ℝ) := by
      rw [hp_eq, le_div_iff₀ (by exact_mod_cast hpos)]
      have hfl := Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
      have hmul1 : 1 / (edgeCount (G n) : ℝ) * (edgeCount (G n) : ℝ) = 1 :=
        one_div_mul_cancel (by exact_mod_cast (by omega : edgeCount (G n) ≠ 0))
      linarith
    have hinv : 1 / (edgeCount (G n) : ℝ) ≤ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let dMin : ℕ := Nat.ceil ((1 / 2 + ε) * (n : ℝ))
  have hdMin_ge : (1 / 2 + ε) * (n : ℝ) ≤ (dMin : ℝ) := Nat.le_ceil _
  have hdMin_le_n : (dMin : ℝ) ≤ (n : ℝ) := by
    have hle : dMin ≤ n := by
      obtain ⟨a, _⟩ := Finset.card_pos.mp (by rw [hbn.2.2.1]; omega : 0 < #(A n))
      exact (Nat.ceil_le.mpr (hdn a)).trans ((balanced_bipartite_deg_le_and_edges hbn hdn).1 a)
    exact_mod_cast hle
  let t : ℕ := Nat.floor (ξ * Real.log (n : ℝ))
  have ht_le_r : (t : ℝ) ≤ ξ * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have ht_le_dp : (t : ℝ) ≤ (dMin : ℝ) * (pMinus n : ℝ) := by
    have hp_ge34 : (3 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (pMinus n : ℝ) := by
      have h2n : 2 / (n : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : (1 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 =
            (1 / 4 : ℝ) * Real.log (n : ℝ) * (n : ℝ) := by
          field_simp [hn_pos.ne']
        nlinarith
      linarith
    have hd_ge_half : (1 / 2 : ℝ) * (n : ℝ) ≤ (dMin : ℝ) := by nlinarith
    calc
      (t : ℝ) ≤ ξ * Real.log (n : ℝ) := ht_le_r
      _ ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by nlinarith
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) * ((3 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) := by
            have hcancel : (1 / 2 : ℝ) * (n : ℝ) * ((3 / 4 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) =
                (3 / 8 : ℝ) * Real.log (n : ℝ) := by
              field_simp [hn_pos.ne']
              ring
            linarith
      _ ≤ (dMin : ℝ) * (pMinus n : ℝ) :=
            mul_le_mul hd_ge_half hp_ge34 (by positivity) (by positivity)
  have hbase_ge1 : (1 : ℝ) ≤ 2 * Real.exp 1 / ξ := by
    rw [le_div_iff₀ hξ_pos]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith
  have hcomb_bound : (dMin.choose t : ℝ) * (pMinus n : ℝ) ^ t ≤
      (n : ℝ) ^ (ξ * Real.log (2 * Real.exp 1 / ξ)) := by
    rcases eq_or_ne t 0 with ht0 | ht_ne
    · simp only [ht0, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      exact Real.one_le_rpow (by linarith)
        (mul_nonneg hξ_pos.le (Real.log_nonneg hbase_ge1))
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht_ne
      have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hp0 : (0 : ℝ) ≤ (pMinus n : ℝ) := (pMinus n).2.1
      have hlog_div_t : Real.log (n : ℝ) / (t : ℝ) ≤ 2 / ξ := by
        have hlt : ξ * Real.log (n : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
        have ht1_r : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
        have h2t : ξ * Real.log (n : ℝ) ≤ 2 * (t : ℝ) := by linarith
        rw [div_le_div_iff₀ ht_rpos hξ_pos]
        linarith
      have hbase_le : Real.exp 1 * (dMin : ℝ) / (t : ℝ) * (pMinus n : ℝ) ≤
          2 * Real.exp 1 / ξ := by
        calc
          Real.exp 1 * (dMin : ℝ) / (t : ℝ) * (pMinus n : ℝ)
              ≤ Real.exp 1 * (n : ℝ) / (t : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
                gcongr
          _ = Real.exp 1 * (Real.log (n : ℝ) / (t : ℝ)) := by
                field_simp [hn_pos.ne', ht_rpos.ne']
          _ ≤ Real.exp 1 * (2 / ξ) := mul_le_mul_of_nonneg_left hlog_div_t (by positivity)
          _ = 2 * Real.exp 1 / ξ := by ring
      calc
        (dMin.choose t : ℝ) * (pMinus n : ℝ) ^ t
            ≤ (Real.exp 1 * (dMin : ℝ) / (t : ℝ)) ^ t * (pMinus n : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow dMin ht1) (by positivity)
        _ = (Real.exp 1 * (dMin : ℝ) / (t : ℝ) * (pMinus n : ℝ)) ^ t := by rw [← mul_pow]
        _ ≤ (2 * Real.exp 1 / ξ) ^ t := pow_le_pow_left₀ (by positivity) hbase_le t
        _ = (2 * Real.exp 1 / ξ) ^ (t : ℝ) := (Real.rpow_natCast _ t).symm
        _ ≤ (2 * Real.exp 1 / ξ) ^ (ξ * Real.log (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 ht_le_r
        _ = (n : ℝ) ^ (ξ * Real.log (2 * Real.exp 1 / ξ)) := by
              rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hn_pos]
              congr 1
              ring
  have hq0 : (0 : ℝ) ≤ 1 - (pMinus n : ℝ) := sub_nonneg.mpr (pMinus n).2.2
  have hq_bound : (1 - (pMinus n : ℝ)) ^ (dMin - t) ≤
      Real.exp 2 * (n : ℝ) ^ (-1 / 2 - ε) := by
    have htd : t ≤ dMin := by
      have hp1 : (pMinus n : ℝ) ≤ 1 := (pMinus n).2.2
      have : (t : ℝ) ≤ (dMin : ℝ) := ht_le_dp.trans (by nlinarith)
      exact Nat.cast_le.mp this
    have hsmall_n : 2 * (1 / 2 + ε) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hexp_arg : (1 / 2 + ε) * Real.log (n : ℝ) - 2 ≤
        (pMinus n : ℝ) * ((dMin - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub htd]
      exact real_lower_tail_exp_arg hn_pos (by linarith) hlog_ge2 hε0 hξ_pos hξ_quarter
        hp_lb hdMin_ge ht_le_r hsmall_n hsmall2
    calc
      (1 - (pMinus n : ℝ)) ^ (dMin - t)
          ≤ (Real.exp (-(pMinus n : ℝ))) ^ (dMin - t) :=
            pow_le_pow_left₀ hq0 (one_sub_le_exp_neg _) _
      _ = Real.exp (-((pMinus n : ℝ) * ((dMin - t : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
            ring_nf
      _ ≤ Real.exp (-((1 / 2 + ε) * Real.log (n : ℝ) - 2)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 2 * Real.exp ((-1 / 2 - ε) * Real.log (n : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ = Real.exp 2 * (n : ℝ) ^ (-1 / 2 - ε) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  have hdMin_pmf : (Bin(dMin, pMinus n)).real (Set.Iic t) ≤
      (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
    have hξlog_le : ξ * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by nlinarith
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      push_cast
      linarith
    have hcoeff : ((t + 1 : ℕ) : ℝ) * Real.exp 2 ≤ (n : ℝ) ^ (ε / 16) := by
      calc
        ((t + 1 : ℕ) : ℝ) * Real.exp 2
            = (((t + 1 : ℕ) : ℝ) * Real.exp 2 * (n : ℝ) ^ (-(ε / 16))) *
                (n : ℝ) ^ (ε / 16) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]
              simp
        _ ≤ 1 * (n : ℝ) ^ (ε / 16) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc
                ((t + 1 : ℕ) : ℝ) * Real.exp 2 * (n : ℝ) ^ (-(ε / 16))
                    ≤ (2 * Real.log (n : ℝ)) * Real.exp 2 * (n : ℝ) ^ (-(ε / 16)) := by gcongr
                _ = 2 * Real.exp 2 * Real.log (n : ℝ) * (n : ℝ) ^ (-(ε / 16)) := by ring
                _ ≤ 1 := hsmall1
        _ = (n : ℝ) ^ (ε / 16) := one_mul _
    have hcomb_eps : (n : ℝ) ^ (ξ * Real.log (2 * Real.exp 1 / ξ)) ≤ (n : ℝ) ^ (ε / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hξ_log
    calc
      (Bin(dMin, pMinus n)).real (Set.Iic t)
          ≤ ((t + 1 : ℕ) : ℝ) *
              ((dMin.choose t : ℝ) * (pMinus n : ℝ) ^ t * (1 - (pMinus n : ℝ)) ^ (dMin - t)) :=
            binomial_real_le_le_succ_mul_pmf dMin t (pMinus n) ht_le_dp
      _ = (((t + 1 : ℕ) : ℝ) * Real.exp 2) *
            ((dMin.choose t : ℝ) * (pMinus n : ℝ) ^ t) *
            ((1 - (pMinus n : ℝ)) ^ (dMin - t) / Real.exp 2) := by
            field_simp [Real.exp_ne_zero]
      _ ≤ (n : ℝ) ^ (ε / 16) * (n : ℝ) ^ (ε / 8) * (n : ℝ) ^ (-1 / 2 - ε) := by
            have hq_div : (1 - (pMinus n : ℝ)) ^ (dMin - t) / Real.exp 2 ≤
                (n : ℝ) ^ (-1 / 2 - ε) := by
              rw [div_le_iff₀ (Real.exp_pos 2)]
              linarith
            have h1 : ((t + 1 : ℕ) : ℝ) * Real.exp 2 *
                ((dMin.choose t : ℝ) * (pMinus n : ℝ) ^ t) ≤
                (n : ℝ) ^ (ε / 16) * (n : ℝ) ^ (ε / 8) :=
              mul_le_mul hcoeff (hcomb_bound.trans hcomb_eps) (by positivity) (by positivity)
            exact mul_le_mul h1 hq_div
              (div_nonneg (pow_nonneg hq0 _) (Real.exp_pos 2).le) (by positivity)
      _ = (n : ℝ) ^ (-1 / 2 - 13 * ε / 16) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 1
            ring
      _ ≤ (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  intro v
  exact (binomial_real_Iic_anti (pMinus n) t (Nat.ceil_le.mpr (hdn v))).trans hdMin_pmf

/-- **Lemma 3.3 (Property 2)**: With high probability, `|SMALL(G_τ)| ≤ n^{(1 - ε)/2}`. -/
lemma whp_smallVertices_card_bound (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε ξ : ℝ} (hε0 : 0 < ε) (hξ_pos : 0 < ξ) (hξ_quarter : ξ ≤ 1 / 4)
    (hξ_log : ξ * Real.log (2 * Real.exp 1 / ξ) ≤ ε / 8)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        (#(smallVertices (processGraph (G n) σ (tauTwo (G n) σ)) ξ n) : ℝ) ≤
          (n : ℝ) ^ ((1 - ε) / 2)}) := by
  classical
  let mMinus : ℕ → ℕ := fun n ↦
    Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let pMinus : ℕ → unitInterval := fun n ↦
    ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨hG_pos, hmMinus_le, _⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hpMinus_eq : ∀ᶠ n : ℕ in atTop,
      (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have htau_ge : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ}) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hitting_time_window_nat G A B hε0 hbal hdirac) tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    filter_upwards with n
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    exact measureReal_mono (fun _ h ↦ h.1) (measure_ne_top _ _)
  refine whp_processGraph_tauTwo_of_monotone G pMinus mMinus
    (fun n H ↦ (#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))
    (fun n ↦ monotone_smallVertices_card_bound ε ξ n) hG_pos hmMinus_le hpMinus_eq htau_ge ?_
  have htail := eventually_binom_lower_tail_small G A B hε0 hξ_pos hξ_quarter hξ_log hbal hdirac
  have hbad_zero : Tendsto (fun n ↦
      (subgraphBinomial (G n) (pMinus n)).real
        {H : SimpleGraph (V n) | ¬ ((#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))})
      atTop (nhds 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(ε / 4))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (ε / 4))⁻¹) atTop (nhds 0) :=
        ((_root_.tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 4)).comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      have h2 := h1.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards with n
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hbal, htail, eventually_ge_atTop 2] with n hbn htail_n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : Countable (V n) := inferInstance
    let μ := subgraphBinomial (G n) (pMinus n)
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
    let badH : Finset (SimpleGraph (V n)) := Finset.univ.filter fun H ↦
      ¬ ((#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))
    have hbad_eq : μ.real {H : SimpleGraph (V n) |
        ¬ ((#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))} =
        ∑ H ∈ badH, μ.real {H} := by
      have hset : {H : SimpleGraph (V n) |
          ¬ ((#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))} =
          (badH : Set (SimpleGraph (V n))) := by
        ext H; simp [badH]
      rw [hset, measureReal_coe_finset_eq_sum]
    have hmarkov : (n : ℝ) ^ ((1 - ε) / 2) * (∑ H ∈ badH, μ.real {H}) ≤
        ∑ v ∈ (Finset.univ : Finset (V n)), μ.real {H | v ∈ smallVertices H ξ n} := by
      calc
        (n : ℝ) ^ ((1 - ε) / 2) * (∑ H ∈ badH, μ.real {H})
            = ∑ H ∈ badH, μ.real {H} * (n : ℝ) ^ ((1 - ε) / 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun H _ ↦ by ring
        _ ≤ ∑ H ∈ badH, μ.real {H} * (#(smallVertices H ξ n) : ℝ) := by
              refine Finset.sum_le_sum fun H hH ↦ ?_
              have hgt : (n : ℝ) ^ ((1 - ε) / 2) < (#(smallVertices H ξ n) : ℝ) :=
                lt_of_not_ge (Finset.mem_filter.mp hH).2
              exact mul_le_mul_of_nonneg_left hgt.le measureReal_nonneg
        _ ≤ ∑ H ∈ (Finset.univ : Finset (SimpleGraph (V n))),
              μ.real {H} * (#(smallVertices H ξ n) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ ↦ by positivity)
        _ = ∑ H ∈ (Finset.univ : Finset (SimpleGraph (V n))),
              ∑ v ∈ (Finset.univ : Finset (V n)),
                if v ∈ smallVertices H ξ n then μ.real {H} else 0 := by
              refine Finset.sum_congr rfl fun H _ ↦ ?_
              have hfilt : (Finset.univ.filter fun v ↦ v ∈ smallVertices H ξ n) =
                  smallVertices H ξ n := by ext v; simp
              rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ v ∈ (Finset.univ : Finset (V n)),
              ∑ H ∈ (Finset.univ : Finset (SimpleGraph (V n))),
                if v ∈ smallVertices H ξ n then μ.real {H} else 0 := Finset.sum_comm
        _ = ∑ v ∈ (Finset.univ : Finset (V n)), μ.real {H | v ∈ smallVertices H ξ n} := by
              conv_lhs => arg 2; ext v; rw [← Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              have hset_v : {H : SimpleGraph (V n) | v ∈ smallVertices H ξ n} =
                  ((Finset.univ.filter fun H ↦ v ∈ smallVertices H ξ n :
                    Finset (SimpleGraph (V n))) : Set (SimpleGraph (V n))) := by
                ext H; simp
              rw [hset_v, measureReal_coe_finset_eq_sum]
    have hv_small : ∀ v : V n,
        μ.real {H | v ∈ smallVertices H ξ n} ≤ (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
      intro v
      let t : ℕ := Nat.floor (ξ * Real.log (n : ℝ))
      have hset_eq : {H : SimpleGraph (V n) | v ∈ smallVertices H ξ n} =
          {H : SimpleGraph (V n) | deg H v ≤ t} := by
        ext H
        simp only [mem_smallVertices_iff, Set.mem_ofPred_eq, t]
        exact (Nat.le_floor_iff (by positivity)).symm
      rw [hset_eq, subgraphBinomial_deg_le_real_eq (G n) (pMinus n) v t]
      exact htail_n v
    have hsum_le : (∑ v ∈ (Finset.univ : Finset (V n)), μ.real {H | v ∈ smallVertices H ξ n}) ≤
        (2 * (n : ℝ)) * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
      calc
        ∑ v ∈ (Finset.univ : Finset (V n)), μ.real {H | v ∈ smallVertices H ξ n}
            ≤ ∑ _v ∈ (Finset.univ : Finset (V n)), (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) :=
              Finset.sum_le_sum fun v _ ↦ hv_small v
        _ = (2 * (n : ℝ)) * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
              rw [Finset.sum_const, Finset.card_univ, hbn.card_eq, nsmul_eq_mul, Nat.cast_mul,
                Nat.cast_ofNat]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 - ε) / 2) := Real.rpow_pos_of_pos hn_pos _
    rw [hbad_eq]
    refine le_of_mul_le_mul_left ?_ hpow_pos
    calc
      (n : ℝ) ^ ((1 - ε) / 2) * (∑ H ∈ badH, μ.real {H})
          ≤ ∑ v ∈ (Finset.univ : Finset (V n)), μ.real {H | v ∈ smallVertices H ξ n} := hmarkov
      _ ≤ (2 * (n : ℝ)) * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := hsum_le
      _ = (n : ℝ) ^ ((1 - ε) / 2) * (2 * (n : ℝ) ^ (-(ε / 4))) := by
            have h1 : (n : ℝ) ^ ((1 - ε) / 2) * (n : ℝ) ^ (-(ε / 4)) =
                (n : ℝ) * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
              conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 1
              ring
            linarith
  have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
  have hcompl : Tendsto (fun n ↦
      1 - (subgraphBinomial (G n) (pMinus n)).real
        {H : SimpleGraph (V n) | ¬ ((#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))})
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hbad_zero
  rw [sub_zero] at hcompl
  refine hcompl.congr' ?_
  filter_upwards with n
  have : Countable (V n) := inferInstance
  have hadd := measureReal_add_measureReal_compl
    (μ := subgraphBinomial (G n) (pMinus n))
    (s := {H : SimpleGraph (V n) | (#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2)})
    (Set.toFinite _).measurableSet
  rw [probReal_univ] at hadd
  change (subgraphBinomial (G n) (pMinus n)).real
      {H | (#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2)} +
    (subgraphBinomial (G n) (pMinus n)).real
      {H | ¬ ((#(smallVertices H ξ n) : ℝ) ≤ (n : ℝ) ^ ((1 - ε) / 2))} = 1 at hadd
  linarith

end DegreeProperties

/-! ### 2. Asymptotic Hitting-Window Bounds for Bounded-Length Cycles and Paths -/

section HittingWindowBoundsSection

/-- Bundled asymptotic parameter bounds for the hitting-time window `[m⁻, m⁺]` on `G`. -/
structure HittingWindowBounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (ε ξ : ℝ) where
  hn10 : 10 ≤ n
  hlog_ge2 : 2 ≤ Real.log (n : ℝ)
  hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ)
  hG_pos : 1 ≤ edgeCount G
  hec_lb : (1 / 2) * (n : ℝ) ^ 2 ≤ (edgeCount G : ℝ)
  /-- Lower edge-count threshold `m⁻ = ⌊(log n / n) e(G)⌋` of the hitting-time window. -/
  mMinus : ℕ
  /-- Upper edge-count threshold `m⁺ = ⌈(2 log n / n) e(G)⌉` of the hitting-time window. -/
  mPlus : ℕ
  /-- Lower binomial edge-retention probability `p⁻ = m⁻ / e(G)`. -/
  pMinus : unitInterval
  /-- Low-degree integer cutoff `t = ⌊ξ log n⌋`. -/
  t : ℕ
  hmMinus_def : mMinus = Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ))
  hmPlus_def : mPlus = Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount G : ℝ))
  hpMinus_def : (pMinus : ℝ) = (mMinus : ℝ) / (edgeCount G : ℝ)
  ht_def : t = Nat.floor (ξ * Real.log (n : ℝ))
  hm12 : mMinus ≤ mPlus
  hm2M : mPlus ≤ edgeCount G
  hm1_ge_100 : 100 ≤ mMinus
  hm1_le_halfM : (mMinus : ℝ) ≤ (edgeCount G : ℝ) / 2
  hp_half : (pMinus : ℝ) ≤ 1 / 2
  hp_ub : (pMinus : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ)
  ht_le_log : (t : ℝ) ≤ Real.log (n : ℝ)
  ht_le_m1 : t + 10 ≤ mMinus
  hquad_n : 2 * (pMinus : ℝ) ^ 2 * (n : ℝ) ≤ 1
  hexp_rem1 : 2 * (n : ℝ) * ((t : ℝ) / (edgeCount G : ℝ)) ≤ 1
  hgap_ratio : ∀ d ≤ 4, d ≤ mPlus - mMinus →
    (((mPlus - mMinus).choose d : ℝ) / ((edgeCount G - mMinus).choose d : ℝ)) ≤
      (6 * Real.log (n : ℝ) / (n : ℝ)) ^ d
  hdeg_bounds : ∀ u : V,
    1 ≤ deg G u ∧ (1 / 2) * (n : ℝ) ≤ (deg G u : ℝ) ∧ deg G u ≤ n
  hIv'_bounds : ∀ u v : V, u ≠ v →
    let Iu := (edgeFin G).filter fun e ↦ u ∈ e
    let Iv := (edgeFin G).filter fun e ↦ v ∈ e
    let Iv' := Iv \ Iu
    deg G v - 1 ≤ #Iv' ∧ (1 / 3) * (n : ℝ) ≤ (#Iv' : ℝ) ∧ #Iv' ≤ n
  hbinom_one : ∀ u : V,
    (Bin(deg G u, pMinus)).real (Set.Iic t) ≤ (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)
  hbinom_two : ∀ u v : V, u ≠ v →
    let Iu := (edgeFin G).filter fun e ↦ u ∈ e
    let Iv := (edgeFin G).filter fun e ↦ v ∈ e
    let Iv' := Iv \ Iu
    (Bin(#Iv', pMinus)).real (Set.Iic t) ≤ 2 * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4)

lemma eventually_windowSetup {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε ξ : ℝ} (hε0 : 0 < ε) (hξ_pos : 0 < ξ) (hξ_quarter : ξ ≤ 1 / 4)
    (hξ_log : ξ * Real.log (2 * Real.exp 1 / ξ) ≤ ε / 8)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (HittingWindowBounds (G n) n ε ξ) := by
  obtain ⟨hG_pos, hmMinus_le, hmPlus_le⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have htail := eventually_binom_lower_tail_small G A B hε0 hξ_pos hξ_quarter hξ_log hbal hdirac
  have hlog_sq : ∀ᶠ n : ℕ in atTop, 2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ) ≤ 1 := by
    have hlim := ((tendsto_log_pow_mul_rpow_neg_zero 2 zero_lt_one).const_mul (2 : ℝ))
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    linarith
  have hlog_div : ∀ᶠ n : ℕ in atTop, 4 * Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ) ≤ 1 := by
    have hlim := ((tendsto_log_mul_rpow_neg_zero zero_lt_one).const_mul (4 : ℝ))
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    linarith
  filter_upwards [hbal, hdirac, hG_pos, hmMinus_le, hmPlus_le, htail, hlog_sq, hlog_div,
    eventually_ge_atTop 110] with n hbn hdn hpos hm1_M hm2_M htail_n hquad_ev hdiv_ev hn110
  have hn10 : 10 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge110 : (110 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn110
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_log_of_ten_le hn10
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hec_lb0 : (1 / 2 + ε) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) :=
    (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hec_lb : (1 / 2) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) := by nlinarith
  obtain ⟨m1, hm1_def⟩ : ∃ m1,
      Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) = m1 := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ m2,
      Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) = m2 := ⟨_, rfl⟩
  let p1 : unitInterval := ⟨min ((m1 : ℝ) / (edgeCount (G n) : ℝ)) 1,
    Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  let t0 : ℕ := Nat.floor (ξ * Real.log (n : ℝ))
  have hm1_M' : m1 ≤ edgeCount (G n) := hm1_def ▸ hm1_M
  have hm2_M' : m2 ≤ edgeCount (G n) := hm2_def ▸ hm2_M
  have hp1_eq : (p1 : ℝ) = (m1 : ℝ) / (edgeCount (G n) : ℝ) :=
    min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hm1_M'))
  have hm1_r_le : (m1 : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) :=
    hm1_def ▸ Nat.floor_le (by positivity)
  have hm2_r_ge : (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) ≤ (m2 : ℝ) :=
    hm2_def ▸ Nat.le_ceil _
  have hm12 : m1 ≤ m2 := by
    have hmid : (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) ≤
        (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) := by
      have h0 : 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) := by positivity
      have h2x : (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) =
          2 * ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) := by ring
      linarith
    exact Nat.cast_le.mp (hm1_r_le.trans (hmid.trans hm2_r_ge))
  have hm1_le_halfM : (m1 : ℝ) ≤ (edgeCount (G n) : ℝ) / 2 := by
    have hlog_half : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have : 4 * Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
        simpa [Real.rpow_neg_one, div_eq_mul_inv] using hdiv_ev
      rw [div_le_one hn_pos] at this
      linarith
    nlinarith [show (0 : ℝ) ≤ (edgeCount (G n) : ℝ) by positivity]
  have hp_half : (p1 : ℝ) ≤ 1 / 2 := by
    rw [hp1_eq, div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)]
    linarith
  have hp_ub : (p1 : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
    rw [hp1_eq, div_le_iff₀ (by exact_mod_cast hpos)]
    exact hm1_r_le
  have ht_le_r : (t0 : ℝ) ≤ ξ * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have ht_le_log : (t0 : ℝ) ≤ Real.log (n : ℝ) := by nlinarith
  have hm1_ge : (1 / 2) * (n : ℝ) * Real.log (n : ℝ) - 1 ≤ (m1 : ℝ) := by
    have hfl := hm1_def ▸
      Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
    have hprod : (1 / 2) * (n : ℝ) * Real.log (n : ℝ) ≤
        (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) := by
      have : (Real.log (n : ℝ) / (n : ℝ)) * ((1 / 2) * (n : ℝ) ^ 2) =
          (1 / 2) * (n : ℝ) * Real.log (n : ℝ) := by
        field_simp [hn_pos.ne']
      nlinarith [show 0 ≤ Real.log (n : ℝ) / (n : ℝ) by positivity]
    linarith
  have hm1_ge_100 : 100 ≤ m1 := by
    have h220 : (220 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have h100 : (100 : ℝ) ≤ (m1 : ℝ) := by linarith
    exact_mod_cast h100
  have ht_le_m1 : t0 + 10 ≤ m1 := by
    have : ((t0 + 10 : ℕ) : ℝ) ≤ (m1 : ℝ) := by
      push_cast
      nlinarith
    exact Nat.cast_le.mp this
  have hquad_n : 2 * (p1 : ℝ) ^ 2 * (n : ℝ) ≤ 1 := by
    have h1 : 2 * (p1 : ℝ) ^ 2 * (n : ℝ) ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 * (n : ℝ) := by
      gcongr
    have h2 : 2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 * (n : ℝ) =
        2 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      field_simp [hn_pos.ne']
    linarith
  have hexp_rem1 : 2 * (n : ℝ) * ((t0 : ℝ) / (edgeCount (G n) : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by exact_mod_cast hpos)]
    have h4 : 4 * Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
      simpa [Real.rpow_neg_one, div_eq_mul_inv] using hdiv_ev
    rw [div_le_one hn_pos] at h4
    nlinarith [show (0 : ℝ) ≤ (t0 : ℝ) by positivity]
  have htail_m1 : ∀ v : V n, Bin(deg (G n) v, p1).real (Set.Iic t0) ≤
      (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) := by
    intro v
    have hv := htail_n v
    simpa only [hm1_def] using hv
  have hec_pos_r : (0 : ℝ) < (edgeCount (G n) : ℝ) := Nat.cast_pos.mpr hpos
  have hec_ge10 : (10 : ℝ) ≤ (edgeCount (G n) : ℝ) := by nlinarith only [hec_lb, hn_ge110]
  refine ⟨⟨hn10, hlog_ge2, hlog_le_n, hpos, hec_lb, m1, m2, p1, t0,
    hm1_def.symm, hm2_def.symm, hp1_eq, rfl, hm12, hm2_M', hm1_ge_100, hm1_le_halfM, hp_half, hp_ub,
    ht_le_log, ht_le_m1, hquad_n, hexp_rem1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d _hd4 hd_gap
    have hM_sub_pos : 1 ≤ edgeCount (G n) - m1 := by
      have h1 : (1 : ℝ) ≤ ((edgeCount (G n) - m1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hm12.trans hm2_M')]
        linarith only [hec_ge10, hm1_le_halfM]
      exact_mod_cast h1
    have hch := choose_ratio_le_div_pow (Nat.sub_le_sub_right hm2_M' m1) hM_sub_pos hd_gap
    have hbase : ((m2 - m1 : ℕ) : ℝ) / ((edgeCount (G n) - m1 : ℕ) : ℝ) ≤
        6 * Real.log (n : ℝ) / (n : ℝ) := by
      have hnum_rhs_nn : 0 ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) + 1 :=
        add_nonneg (mul_nonneg (div_nonneg (by linarith only [hlog_ge2]) hn_pos.le) hec_pos_r.le)
          zero_le_one
      have hnum : ((m2 - m1 : ℕ) : ℝ) ≤
          (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) + 1 := by
        rw [Nat.cast_sub hm12]
        have hceil := hm2_def ▸ Nat.ceil_lt_add_one (show 0 ≤
          (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) from
          mul_nonneg (div_nonneg (by linarith only [hlog_ge2]) hn_pos.le) hec_pos_r.le)
        have hm1_nn : (0 : ℝ) ≤ (m1 : ℝ) := Nat.cast_nonneg _
        linarith only [hceil, hm1_nn]
      have hden : (edgeCount (G n) : ℝ) / 2 ≤ ((edgeCount (G n) - m1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hm12.trans hm2_M')]
        linarith only [hm1_le_halfM]
      have hhalf_pos : (0 : ℝ) < (edgeCount (G n) : ℝ) / 2 := half_pos hec_pos_r
      calc
        ((m2 - m1 : ℕ) : ℝ) / ((edgeCount (G n) - m1 : ℕ) : ℝ)
            ≤ ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) + 1) /
                ((edgeCount (G n) : ℝ) / 2) :=
              div_le_div₀ hnum_rhs_nn hnum hhalf_pos hden
        _ = 4 * Real.log (n : ℝ) / (n : ℝ) + 2 / (edgeCount (G n) : ℝ) := by
              field_simp [hn_pos.ne', hec_pos_r.ne']
              ring
        _ ≤ 4 * Real.log (n : ℝ) / (n : ℝ) + 2 * Real.log (n : ℝ) / (n : ℝ) := by
              have h2M : 2 / (edgeCount (G n) : ℝ) ≤ 2 * Real.log (n : ℝ) / (n : ℝ) := by
                rw [div_le_div_iff₀ hec_pos_r hn_pos]
                nlinarith only [hec_lb, hlog_ge2, hn_ge110]
              linarith only [h2M]
        _ = 6 * Real.log (n : ℝ) / (n : ℝ) := by ring
    exact hch.trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbase d)
  · intro u
    have hdu_ge : (1 / 2 + ε) * (n : ℝ) ≤ (deg (G n) u : ℝ) := hdn u
    have hdu_le : deg (G n) u ≤ n := (balanced_bipartite_deg_le_and_edges hbn hdn).1 u
    have hdu_pos : 1 ≤ deg (G n) u := by
      have h1 : (1 : ℝ) ≤ (deg (G n) u : ℝ) := by nlinarith only [hdu_ge, hε0, hn_ge110]
      exact_mod_cast h1
    exact ⟨hdu_pos, by nlinarith only [hdu_ge, hε0, hn_pos], hdu_le⟩
  · intro u v huv Iu Iv Iv'
    have hsub : Iv ∩ Iu ⊆ {s(u, v)} := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
      have hv := (Finset.mem_filter.mp he1).2
      have hu := (Finset.mem_filter.mp he2).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · exact Finset.mem_singleton.mpr rfl
        · exact Finset.mem_singleton.mpr Sym2.eq_swap
        · exact (huv rfl).elim
    have hcap_le : #(Iv ∩ Iu) ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have hIv_card : #Iv = deg (G n) v := by convert card_incidentEdges_eq_deg (G n) v
    have hIv'_card : #Iv' = deg (G n) v - #(Iv ∩ Iu) := by
      dsimp only [Iv']
      rw [Finset.card_sdiff, hIv_card, Finset.inter_comm]
    have hlb1 : deg (G n) v - 1 ≤ #Iv' := by omega
    have hdv_ge : (1 / 2 + ε) * (n : ℝ) ≤ (deg (G n) v : ℝ) := hdn v
    have hdv_le : deg (G n) v ≤ n := (balanced_bipartite_deg_le_and_edges hbn hdn).1 v
    have hIv'_ge : (1 / 3) * (n : ℝ) ≤ (#Iv' : ℝ) := by
      have hdv1 : 1 ≤ deg (G n) v := by
        have h1 : (1 : ℝ) ≤ (deg (G n) v : ℝ) := by nlinarith only [hdv_ge, hε0, hn_ge110]
        exact_mod_cast h1
      have hlb1_r : ((deg (G n) v - 1 : ℕ) : ℝ) ≤ (#Iv' : ℝ) := Nat.cast_le.mpr hlb1
      rw [Nat.cast_sub hdv1, Nat.cast_one] at hlb1_r
      nlinarith only [hlb1_r, hdv_ge, hε0, hn_ge110]
    exact ⟨hlb1, hIv'_ge, by omega⟩
  · intro u
    exact htail_m1 u
  · intro u v huv Iu Iv Iv'
    have hdv_ge : (1 / 2 + ε) * (n : ℝ) ≤ (deg (G n) v : ℝ) := hdn v
    have hdv1 : 1 ≤ deg (G n) v := by
      have h1 : (1 : ℝ) ≤ (deg (G n) v : ℝ) := by nlinarith only [hdv_ge, hε0, hn_ge110]
      exact_mod_cast h1
    have hlb1 : deg (G n) v - 1 ≤ #Iv' := by
      have hsub : Iv ∩ Iu ⊆ {s(u, v)} := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
        have hv := (Finset.mem_filter.mp he1).2
        have hu := (Finset.mem_filter.mp he2).2
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · exact Finset.mem_singleton.mpr rfl
          · exact Finset.mem_singleton.mpr Sym2.eq_swap
          · exact (huv rfl).elim
      have hcap_le : #(Iv ∩ Iu) ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      have hIv_card : #Iv = deg (G n) v := by convert card_incidentEdges_eq_deg (G n) v
      have hIv'_card : #Iv' = deg (G n) v - #(Iv ∩ Iu) := by
        dsimp only [Iv']; rw [Finset.card_sdiff, hIv_card, Finset.inter_comm]
      omega
    calc
      (Bin(#Iv', p1)).real (Set.Iic t0)
          ≤ (Bin(deg (G n) v - 1, p1)).real (Set.Iic t0) :=
            binomial_real_Iic_anti p1 t0 hlb1
      _ ≤ 2 * (Bin(deg (G n) v, p1)).real (Set.Iic t0) :=
            binomial_real_Iic_pred_le_two_mul p1 hp_half hdv1 t0
      _ ≤ 2 * (n : ℝ) ^ (-1 / 2 - 3 * ε / 4) :=
            mul_le_mul_of_nonneg_left (htail_m1 v) (by norm_num)

end HittingWindowBoundsSection

end Papers.arxiv_2606_11992
