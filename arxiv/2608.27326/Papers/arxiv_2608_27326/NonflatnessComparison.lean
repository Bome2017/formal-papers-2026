module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_27326.C1VanDerCorput

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Section 4.2 Comparisons: Nonflatness, Flat-Exponential Example, and Graph Dimension

Formalization of Section 4.2 (`\S\,\ref{sec:earlyvdc}`, `CCrystals.tex:972-997`) of
Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under
standard Lean axioms.

## Main declarations

- `frostman_of_isDeltaNonflat`: `δ`-nonflatness implies the Frostman condition for all `γ < δ`.
- `c1_vanDerCorput_flatExpPhase`, `volume_sublevel_flatExpDeriv`, `not_frostman_flatExpDeriv`:
  Section 4.2 Example (ii) (`flatExpDeriv`, `flatExpPhase`).
- `dimH_graph_eq_one_of_isDeltaNonflat`: Section 4.2 Example (iii) (`dimH (graph f) = 1`).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

namespace Papers.arxiv_2608_27326

/-! ### Section 4.2: Nonflatness, flat-exponential example, and graph dimension -/

/-- **Section 4.2 (`CCrystals.tex:986`)**: every `δ`-nonflat function on `[0, 1]` satisfies the
Frostman sublevel estimate of Theorem 4.3 for every exponent `0 < γ < δ`. -/
theorem frostman_of_isDeltaNonflat {δ γ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγδ : γ < δ) {f : ℝ → ℝ} (hflat : IsDeltaNonflat δ f (Set.Icc 0 1)) :
    ∃ C > 0, ∀ u v : ℝ, u ≤ v →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u v) ≤ C * (v - u) ^ γ := by
  obtain ⟨n₀, hn₀⟩ := (isDeltaNonflat_iff _ _ _).mp hflat (δ - γ) (sub_pos.mpr hγδ)
  let C : ℝ := max ((2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1))) 4
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u v huv ↦ ?_⟩
  have hpos_case : ∀ a b : ℝ, a < b →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc a b) ≤ C * (b - a) ^ γ := by
    intro a b hab
    have hba : 0 < b - a := sub_pos.mpr hab
    by_cases hbig : (2 : ℝ) ^ (-((n₀ + 1 : ℕ) : ℤ)) ≤ b - a
    · have hle1 : volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc a b) ≤ 1 :=
        (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq
          (by simp [Real.volume_real_Icc])
      have h1 : 1 ≤ (2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1)) * (b - a) ^ γ := by
        have hba' : (2 : ℝ) ^ (-((n₀ : ℝ) + 1)) ≤ b - a := by
          rw [zpow_neg, zpow_natCast] at hbig
          rw [Real.rpow_neg zero_le_two, ← Nat.cast_add_one, Real.rpow_natCast]
          exact hbig
        have hpow := Real.rpow_le_rpow (by positivity) hba' hγ0.le
        rw [← Real.rpow_mul zero_le_two] at hpow
        calc (1 : ℝ) = (2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1)) * (2 : ℝ) ^ (-((n₀ : ℝ) + 1) * γ) := by
              rw [← Real.rpow_add two_pos]; ring_nf; simp
          _ ≤ (2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1)) * (b - a) ^ γ :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      exact hle1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hba.le γ)))
    · push Not at hbig
      have hinv_gt : (2 : ℝ) ^ (n₀ + 1) < (b - a)⁻¹ := by
        rw [zpow_neg, zpow_natCast] at hbig
        exact (lt_inv_comm₀ hba (by positivity)).mp hbig
      have hlog_gt : ((n₀ + 1 : ℕ) : ℝ) < Real.logb 2 (b - a)⁻¹ := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (inv_pos.mpr hba), Real.rpow_natCast]
        exact hinv_gt
      have hlog_nn : 0 ≤ Real.logb 2 (b - a)⁻¹ :=
        le_trans (Nat.cast_nonneg _) hlog_gt.le
      let m : ℕ := Nat.floor (Real.logb 2 (b - a)⁻¹)
      have hm_ge : n₀ + 1 ≤ m := Nat.le_floor hlog_gt.le
      let n : ℕ := m - 1
      have hn_ge : n₀ ≤ n := by omega
      have hmn : m = n + 1 := by omega
      have hba_lt : b - a < (2 : ℝ) ^ (-(n : ℤ)) := by
        have h1 : (2 : ℝ) ^ m ≤ (b - a)⁻¹ := by
          calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
            _ ≤ (2 : ℝ) ^ Real.logb 2 (b - a)⁻¹ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (Nat.floor_le hlog_nn)
            _ = (b - a)⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hba)
        have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ m := by
          rw [hmn, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        rw [zpow_neg, zpow_natCast]
        exact (lt_inv_comm₀ hba (by positivity)).mpr (h2.trans_le h1)
      have hba_gt : (2 : ℝ) ^ (-((n : ℝ) + 2)) < b - a := by
        have h1 : (b - a)⁻¹ < (2 : ℝ) ^ ((m : ℝ) + 1) := by
          calc (b - a)⁻¹ = (2 : ℝ) ^ Real.logb 2 (b - a)⁻¹ :=
                (Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hba)).symm
            _ < (2 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
                (Nat.lt_floor_add_one _)
        rw [Real.rpow_neg zero_le_two]
        have hm2 : ((n : ℝ) + 2) = (m : ℝ) + 1 := by
          rw [hmn, Nat.cast_add, Nat.cast_one]; ring
        rw [hm2]
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
        have h1' := (inv_lt_iff_one_lt_mul₀ hba).mp h1
        linarith
      let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc a b
      have hdiam : Metric.diam (f '' A) < (2 : ℝ) ^ (-(n : ℤ)) := by
        have hsub : f '' A ⊆ Set.Icc a b := by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        calc Metric.diam (f '' A) ≤ Metric.diam (Set.Icc a b) :=
              Metric.diam_mono hsub (Metric.isBounded_Icc a b)
          _ = b - a := Real.diam_Icc hab.le
          _ < (2 : ℝ) ^ (-(n : ℤ)) := hba_lt
      obtain ⟨I, hI_card, hI_cov⟩ := hn₀ n hn_ge A Set.inter_subset_left
        ((Metric.isBounded_Icc (0 : ℝ) 1).subset Set.inter_subset_left) hdiam
      have hvol_le : volume.real A ≤ (I.card : ℝ) * (2 : ℝ) ^ (-δ * (n : ℝ)) := by
        have hU_fin : volume (⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) ≠ ⊤ :=
          ((measure_biUnion_finset_le _ _).trans_lt
            (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Icc_lt_top)).ne
        have h1 : volume.real A ≤
            volume.real (⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) :=
          measureReal_mono hI_cov hU_fin
        have h2 : volume.real (⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) ≤
            ∑ x ∈ I, volume.real (Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) :=
          measureReal_biUnion_finset_le I _
        refine h1.trans (h2.trans_eq ?_)
        have hlen (x : ℝ) : volume.real (Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) =
            (2 : ℝ) ^ (-δ * (n : ℝ)) := by
          have hpos := Real.rpow_pos_of_pos two_pos (-δ * (n : ℝ))
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring
        rw [Finset.sum_congr rfl fun x _ ↦ hlen x, Finset.sum_const, nsmul_eq_mul]
      have hpow_bd : (2 : ℝ) ^ (-γ * (n : ℝ)) ≤ 4 * (b - a) ^ γ := by
        have h2γ : (2 : ℝ) ^ (2 * γ) ≤ 4 := by
          have hle : (2 : ℝ) ^ (2 * γ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          norm_num at hle; exact hle
        have hba_γ := Real.rpow_le_rpow (by positivity) hba_gt.le hγ0.le
        rw [← Real.rpow_mul zero_le_two] at hba_γ
        calc (2 : ℝ) ^ (-γ * (n : ℝ))
            = (2 : ℝ) ^ (2 * γ) * (2 : ℝ) ^ (-((n : ℝ) + 2) * γ) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ 4 * (b - a) ^ γ := mul_le_mul h2γ hba_γ (by positivity) (by norm_num)
      calc volume.real A ≤ (I.card : ℝ) * (2 : ℝ) ^ (-δ * (n : ℝ)) := hvol_le
        _ ≤ (2 : ℝ) ^ ((δ - γ) * (n : ℝ)) * (2 : ℝ) ^ (-δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hI_card.le (by positivity)
        _ = (2 : ℝ) ^ (-γ * (n : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ 4 * (b - a) ^ γ := hpow_bd
        _ ≤ C * (b - a) ^ γ := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hba.le γ)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [sub_self, Real.zero_rpow hγ0.ne', mul_zero]
    have h0 : volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u u) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (show Tendsto (fun k : ℕ ↦ C * ((u + ((k : ℝ) + 1)⁻¹) - u) ^ γ) atTop (𝓝 0) by
          simp_rw [add_sub_cancel_left]
          simpa [Real.zero_rpow hγ0.ne'] using
            ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              ).rpow_const (Or.inr hγ0.le)).const_mul C) fun k ↦ ?_
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos k)
      have hfin_k :
          volume (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u (u + ((k : ℝ) + 1)⁻¹)) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
      refine (measureReal_mono (Set.inter_subset_inter_right _ (Set.preimage_mono
        (Set.Icc_subset_Icc le_rfl (by linarith)))) hfin_k).trans
        (hpos_case u (u + ((k : ℝ) + 1)⁻¹) (by linarith))
    exact h0
  · exact hpos_case u v hlt

private lemma flatExpDeriv_continuous : Continuous flatExpDeriv := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact (flatExpDeriv_of_nonpos hy.le).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    rw [flatExpDeriv_of_nonpos le_rfl]
    refine ⟨min 1 (Real.sqrt ε), lt_min zero_lt_one (Real.sqrt_pos.mpr hε), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy ⊢
    by_cases hy0 : y ≤ 0
    · rw [flatExpDeriv_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      rw [flatExpDeriv_of_pos hy0, abs_of_pos (Real.exp_pos _)]
      have hy_lt : y < Real.sqrt ε := (abs_of_pos hy0 ▸ hy).trans_le (min_le_right _ _)
      have hsq : y ^ 2 < ε := by
        calc y ^ 2 < (Real.sqrt ε) ^ 2 := sq_lt_sq' (by linarith) hy_lt
          _ = ε := Real.sq_sqrt hε.le
      calc Real.exp (-(y ^ 2)⁻¹) = (Real.exp ((y ^ 2)⁻¹))⁻¹ := Real.exp_neg _
        _ ≤ ((y ^ 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (y ^ 2)⁻¹])
        _ = y ^ 2 := inv_inv _
        _ < ε := hsq
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
    have hc : ContinuousAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)⁻¹)) x := by
      fun_prop (disch := assumption)
    refine ContinuousAt.congr hc ?_
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (flatExpDeriv_of_pos hy).symm

private lemma flatExpDeriv_strictMonoOn : StrictMonoOn flatExpDeriv (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [flatExpDeriv_of_nonpos le_rfl, flatExpDeriv_of_pos hxy]; exact Real.exp_pos _
  · rw [flatExpDeriv_of_pos hx0, flatExpDeriv_of_pos (hx0.trans hxy)]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ (sq_pos_of_pos hx0)
      (sq_lt_sq' (by linarith) hxy)))

/-- **Section 4.2 Example (ii), part 1 (`CCrystals.tex:993`)**: `flatExpPhase` satisfies Theorem 4.1
(`c1_vanDerCorput`). -/
theorem c1_vanDerCorput_flatExpPhase {χ : ℝ → ℂ} (hχ : ContinuousOn χ (Set.Icc 0 1)) :
    Tendsto (fun ξ : ℝ ↦ ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * flatExpPhase θ - m * θ : ℝ) : ℂ)) * χ θ‖)
      (cocompact ℝ) (𝓝 0) := by
  refine c1_vanDerCorput (h := flatExpPhase) (h' := flatExpDeriv)
    (fun θ _ ↦ by
      rw [flatExpPhase_def]
      exact (intervalIntegral.integral_hasDerivAt_right
        (flatExpDeriv_continuous.intervalIntegrable 0 θ)
        (flatExpDeriv_continuous.stronglyMeasurableAtFilter _ _)
        flatExpDeriv_continuous.continuousAt).hasDerivWithinAt)
    flatExpDeriv_continuous.continuousOn hχ fun y ↦ ?_
  have hsub : (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | flatExpDeriv θ = y}).Subsingleton := fun a ha b hb ↦
    flatExpDeriv_strictMonoOn.injOn ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
  exact hsub.measure_zero volume

/-- **Section 4.2 Example (ii), sublevel measure identity (`CCrystals.tex:993`)**:
for `0 < r ≤ e^{-1}`, `|{θ ∈ [0,1] : flatExpDeriv θ ∈ [0, r]}| = 1 / √(log(1/r))`. -/
theorem volume_sublevel_flatExpDeriv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ flatExpDeriv ⁻¹' Set.Icc 0 r) =
      (Real.sqrt (Real.log (1 / r)))⁻¹ := by
  have hlog_ge1 : 1 ≤ Real.log (1 / r) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hr0 hr1
    rw [Real.log_exp] at this; linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (1 / r)) := by
    simpa using Real.sqrt_le_sqrt hlog_ge1
  have hset : Set.Icc (0 : ℝ) 1 ∩ flatExpDeriv ⁻¹' Set.Icc 0 r =
      Set.Icc 0 (Real.sqrt (Real.log (1 / r)))⁻¹ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hθ0, _⟩, _, hle⟩
      refine ⟨hθ0, ?_⟩
      rcases eq_or_lt_of_le hθ0 with rfl | hpos
      · positivity
      · rw [flatExpDeriv_of_pos hpos] at hle
        have h1 : -(θ ^ 2)⁻¹ ≤ Real.log r := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
        have h2 : Real.log (1 / r) ≤ (θ ^ 2)⁻¹ := by
          rw [one_div, Real.log_inv]; linarith
        have h3 : θ ^ 2 ≤ (Real.log (1 / r))⁻¹ := by
          simpa using inv_anti₀ (by linarith) h2
        calc θ = Real.sqrt (θ ^ 2) := (Real.sqrt_sq hpos.le).symm
          _ ≤ Real.sqrt ((Real.log (1 / r))⁻¹) := Real.sqrt_le_sqrt h3
          _ = (Real.sqrt (Real.log (1 / r)))⁻¹ := Real.sqrt_inv _
    · rintro ⟨hθ0, hθu⟩
      refine ⟨⟨hθ0, hθu.trans (inv_le_one_of_one_le₀ hsqrt_ge1)⟩, ?_, ?_⟩
      · rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · simp
        · rw [flatExpDeriv_of_pos hpos]; exact (Real.exp_pos _).le
      · rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · simp [hr0.le]
        · rw [flatExpDeriv_of_pos hpos]
          have hsq : θ ^ 2 ≤ (Real.log (1 / r))⁻¹ := by
            calc θ ^ 2 ≤ ((Real.sqrt (Real.log (1 / r)))⁻¹) ^ 2 :=
                  pow_le_pow_left₀ hpos.le hθu 2
              _ = (Real.log (1 / r))⁻¹ := by rw [inv_pow, Real.sq_sqrt (by linarith)]
          have h1 : Real.log (1 / r) ≤ (θ ^ 2)⁻¹ := by
            simpa using inv_anti₀ (sq_pos_of_pos hpos) hsq
          have h2 : -(θ ^ 2)⁻¹ ≤ Real.log r := by rw [one_div, Real.log_inv] at h1; linarith
          simpa [Real.exp_log hr0] using Real.exp_le_exp.mpr h2
  rw [hset, Real.volume_real_Icc_of_le (by positivity), sub_zero]

/-- **Section 4.2 Example (ii), part 2 (`CCrystals.tex:993`)**: `flatExpDeriv` does not satisfy
any polynomial Frostman sublevel bound, so neither Theorem 4.3 nor `δ`-nonflatness applies. -/
theorem not_frostman_flatExpDeriv :
    ¬ ∃ (C : ℝ), 0 < C ∧ ∃ (γ : ℝ), 0 < γ ∧ ∀ u v : ℝ, u ≤ v →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ flatExpDeriv ⁻¹' Set.Icc u v) ≤ C * (v - u) ^ γ := by
  rintro ⟨C, hC0, γ, hγ0, hbd⟩
  let M : ℝ := max 2 (2 * (C + 1) / γ)
  have hM1 : 1 ≤ M := by linarith [le_max_left (2 : ℝ) (2 * (C + 1) / γ)]
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let r : ℝ := Real.exp (-(M ^ 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
  have hvol := volume_sublevel_flatExpDeriv hr0 hr1
  have hlog : Real.log (1 / r) = M ^ 2 := by
    dsimp only [r]; rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog, Real.sqrt_sq hM_pos.le] at hvol
  have hspec := hbd 0 r hr0.le
  rw [hvol, sub_zero] at hspec
  have hexp_le : r ^ γ ≤ (γ * M ^ 2)⁻¹ := by
    dsimp only [r]
    rw [← Real.exp_mul, show -(M ^ 2) * γ = -(γ * M ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (γ * M ^ 2)])
  have hM_ge : 2 * (C + 1) / γ ≤ M := le_max_right _ _
  have h1 : C * (γ * M ^ 2)⁻¹ < M⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have h2 : 2 * (C + 1) ≤ γ * M := by
      have := (div_le_iff₀ hγ0).mp hM_ge; linarith
    calc C < 2 * (C + 1) := by linarith
      _ ≤ γ * M := h2
      _ = M⁻¹ * (γ * M ^ 2) := by field_simp [hM_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hexp_le hC0.le]

/-- **Section 4.2 Example (iii) (`CCrystals.tex:994-996`)**: if `f : ℝ → ℝ` is continuous and
`δ`-nonflat on `[0, 1]` (`0 < δ ≤ 1`), then its graph `{(x, f x) | x ∈ [0, 1]}` has Hausdorff
dimension `1`. -/
theorem dimH_graph_eq_one_of_isDeltaNonflat {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hflat : IsDeltaNonflat δ f (Set.Icc 0 1)) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = f p.1} = 1 := by
  classical
  let G : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = f p.1}
  refine le_antisymm ?_ ?_
  · refine dimH_le fun d' hd' ↦ ?_
    by_contra hlt
    push Not at hlt
    have hs1 : (1 : ℝ) < (d' : ℝ) := by exact_mod_cast hlt
    have hs0 : (0 : ℝ) < (d' : ℝ) := zero_lt_one.trans hs1
    let ε : ℝ := δ * ((d' : ℝ) - 1) / 2
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    obtain ⟨n₀, hn₀⟩ := (isDeltaNonflat_iff _ _ _).mp hflat ε hε0
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    let M : ℝ := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hf_bd (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ∈ Set.Icc (-M) M := by
      have h := (hM₀ x hx).trans (le_max_left M₀ 1)
      rw [Real.norm_eq_abs, abs_le] at h; exact h
    have hmu_le : μH[(d' : ℝ)] G ≤ 0 := by
      let r : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-δ * (n : ℝ))
      let Nx : ℕ → ℕ := fun n ↦ Nat.ceil ((r n)⁻¹)
      let Ny : ℕ → ℕ := fun n ↦ Nat.ceil (2 * M * (r n)⁻¹)
      have hcover (n : ℕ) (hn : n₀ ≤ n) :
          ∃ (S : Finset (ℕ × ℕ)),
            (S.card : ℝ) ≤ (20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) ∧
            G ⊆ ⋃ p ∈ S,
              Set.Icc ((p.1 : ℝ) * r n) (((p.1 : ℝ) + 1) * r n) ×ˢ
              Set.Icc (-M + (p.2 : ℝ) * r n) (-M + ((p.2 : ℝ) + 1) * r n) := by
        have hr_pos : 0 < r n := by dsimp only [r]; positivity
        let hstep : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
        have hhstep_pos : 0 < hstep := by dsimp only [hstep]; positivity
        let K : ℕ := Nat.ceil (2 * M / hstep)
        let J : ℕ → Set ℝ := fun k ↦ Set.Icc ((k : ℝ) * r n) (((k : ℝ) + 1) * r n)
        let Iy : ℕ → Set ℝ := fun i ↦ Set.Icc (-M + (i : ℝ) * hstep) (-M + ((i : ℝ) + 1) * hstep)
        let hits : ℕ → Finset ℕ := fun k ↦
          (Finset.range K).filter fun i ↦ (Set.Icc (0 : ℝ) 1 ∩ J k ∩ f ⁻¹' Iy i).Nonempty
        have hcol_hit (i : ℕ) (_hi : i ∈ Finset.range K) :
            (((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k).card : ℝ) ≤
              3 * (2 : ℝ) ^ (ε * (n : ℝ)) := by
          let Ai : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Iy i
          have hdiam : Metric.diam (f '' Ai) < (2 : ℝ) ^ (-(n : ℤ)) := by
            have hsub : f '' Ai ⊆ Iy i := by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
            calc Metric.diam (f '' Ai) ≤ Metric.diam (Iy i) :=
                  Metric.diam_mono hsub (Metric.isBounded_Icc _ _)
              _ = hstep := by
                  dsimp only [Iy]
                  rw [Real.diam_Icc (by linarith)]; ring
              _ < (2 : ℝ) ^ (-(n : ℤ)) := by
                  dsimp only [hstep]; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                  exact inv_strictAnti₀ (by positivity)
                    (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
          obtain ⟨Cset, hC_card, hC_cov⟩ := hn₀ n hn Ai Set.inter_subset_left
            ((Metric.isBounded_Icc (0 : ℝ) 1).subset Set.inter_subset_left) hdiam
          have hsub_fin : ((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k) ⊆
              Cset.biUnion fun c ↦ (Finset.range (Nx n)).filter fun k ↦
                (J k ∩ Set.Icc c (c + r n)).Nonempty := by
            intro k hk
            obtain ⟨hk_r, hki⟩ := Finset.mem_filter.mp hk
            have hne := (Finset.mem_filter.mp (by simpa only [hits] using hki)).2
            obtain ⟨x, ⟨hx01, hxk⟩, hxf⟩ := hne
            have hxc := hC_cov ⟨hx01, hxf⟩
            simp only [Set.mem_iUnion, exists_prop] at hxc
            obtain ⟨c, hcC, hxc⟩ := hxc
            exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hk_r, ⟨x, hxk, hxc⟩⟩⟩
          have hcard_each (c : ℝ) :
              ((Finset.range (Nx n)).filter fun k ↦ (J k ∩ Set.Icc c (c + r n)).Nonempty).card ≤
                3 := by
            let F : Finset ℕ :=
              (Finset.range (Nx n)).filter fun k ↦ (J k ∩ Set.Icc c (c + r n)).Nonempty
            by_cases hne : F.Nonempty
            · let k₀ := F.min' hne
              have hk₀ : k₀ ∈ F := F.min'_mem hne
              have hF_sub : F ⊆ Finset.Icc k₀ (k₀ + 2) := by
                intro k hk
                refine Finset.mem_Icc.mpr ⟨F.min'_le k hk, ?_⟩
                obtain ⟨x₀, ⟨_, hx₀r⟩, hx₀c1, _⟩ := (Finset.mem_filter.mp hk₀).2
                obtain ⟨x, ⟨hxl, _⟩, _, hxc2⟩ := (Finset.mem_filter.mp hk).2
                have hle : (k : ℝ) ≤ (k₀ : ℝ) + 2 := by
                  have hmul : ((k : ℝ) - ((k₀ : ℝ) + 1)) * r n ≤ 1 * r n := by linarith
                  have := (mul_le_mul_iff_left₀ hr_pos).mp hmul
                  linarith
                exact_mod_cast hle
              exact (Finset.card_le_card hF_sub).trans (by simp [Nat.card_Icc]; omega)
            · change F.card ≤ 3; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          have h1 : (((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k).card : ℝ) ≤
              (Cset.card : ℝ) * 3 := by
            have hle := (Finset.card_le_card hsub_fin).trans
              (Finset.card_biUnion_le.trans
                (Finset.sum_le_card_nsmul Cset _ 3 fun c _ ↦ hcard_each c))
            simpa [nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).mpr hle
          nlinarith [hC_card]
        have hsum_hits : (∑ k ∈ Finset.range (Nx n), ((hits k).card : ℝ)) ≤
            3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ)) := by
          have hswap : (∑ k ∈ Finset.range (Nx n), ((hits k).card : ℝ)) =
              ∑ i ∈ Finset.range K,
                (((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k).card : ℝ) := by
            norm_cast
            have hcard_k (k : ℕ) : (hits k).card =
                ∑ i ∈ Finset.range K, if i ∈ hits k then 1 else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext i; simp only [Finset.mem_filter]
              exact ⟨fun hi ↦ ⟨(Finset.mem_filter.mp hi).1, hi⟩, fun h ↦ h.2⟩
            simp_rw [hcard_k]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [hswap]
          exact (Finset.sum_le_sum fun i hi ↦ hcol_hit i hi).trans_eq (by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
        let boxCols : ℕ → Finset (ℕ × ℕ) := fun k ↦
          ((Finset.range (Ny n)).filter fun (j : ℕ) ↦
            (Set.Icc (0 : ℝ) 1 ∩ J k ∩
              f ⁻¹' Set.Icc (-M + (j : ℝ) * r n) (-M + ((j : ℝ) + 1) * r n)).Nonempty).map
            ⟨fun j ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        let S : Finset (ℕ × ℕ) := (Finset.range (Nx n)).biUnion boxCols
        have hbox_card (k : ℕ) : ((boxCols k).card : ℝ) ≤
            2 + (hstep / r n) * ((hits k).card : ℝ) := by
          let B : Finset ℕ := (Finset.range (Ny n)).filter fun (j : ℕ) ↦
            (Set.Icc (0 : ℝ) 1 ∩ J k ∩
              f ⁻¹' Set.Icc (-M + (j : ℝ) * r n) (-M + ((j : ℝ) + 1) * r n)).Nonempty
          have hcard_eq : (boxCols k).card = B.card := Finset.card_map _
          rw [hcard_eq]
          by_cases hB : B.Nonempty
          · let j₀ : ℕ := B.min' hB
            let j₁ : ℕ := B.max' hB
            have hj₀ : j₀ ∈ B := B.min'_mem hB
            have hj₁ : j₁ ∈ B := B.max'_mem hB
            have hj01 : j₀ ≤ j₁ := B.min'_le j₁ hj₁
            have hB_le : B.card ≤ j₁ - j₀ + 1 := by
              have hsub : B ⊆ Finset.Icc j₀ j₁ := fun j hj ↦
                Finset.mem_Icc.mpr ⟨B.min'_le j hj, B.le_max' j hj⟩
              exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
            obtain ⟨x₀, ⟨hx₀01, hx₀J⟩, _, hx₀f2⟩ := (Finset.mem_filter.mp hj₀).2
            obtain ⟨x₁, ⟨hx₁01, hx₁J⟩, hx₁f1, _⟩ := (Finset.mem_filter.mp hj₁).2
            by_cases hgap : j₁ ≤ j₀ + 1
            · have : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB_le.trans (by omega)
              linarith [mul_nonneg (div_nonneg hhstep_pos.le hr_pos.le)
                (Nat.cast_nonneg (α := ℝ) (hits k).card)]
            · push Not at hgap
              have hlow : f x₀ ≤ f x₁ := by
                have hle : ((j₀ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ j₁)
                nlinarith [hx₀f2, hx₁f1]
              have hint_sub : Set.Icc (f x₀) (f x₁) ⊆ f '' (Set.Icc (0 : ℝ) 1 ∩ J k) := by
                have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1 ∩ J k) :=
                  ((convex_Icc (0 : ℝ) 1).inter (convex_Icc _ _)).isPreconnected
                exact (hconn.image f (hf_cont.mono Set.inter_subset_left)).Icc_subset
                  ⟨x₀, ⟨hx₀01, hx₀J⟩, rfl⟩ ⟨x₁, ⟨hx₁01, hx₁J⟩, rfl⟩
              have hcov_Icc : Set.Icc (f x₀) (f x₁) ⊆ ⋃ i ∈ hits k, Iy i := by
                intro y hy
                have hyM : y ∈ Set.Icc (-M) M :=
                  ⟨(hf_bd x₀ hx₀01).1.trans hy.1, hy.2.trans (hf_bd x₁ hx₁01).2⟩
                let i : ℕ := min (K - 1) (Nat.floor ((y + M) / hstep))
                have hK_pos : 0 < K := Nat.ceil_pos.mpr (by positivity)
                have hi_lt : i < K :=
                  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos zero_lt_one)
                have hy_mem : y ∈ Iy i := by
                  dsimp only [Iy]
                  by_cases hfl : Nat.floor ((y + M) / hstep) ≤ K - 1
                  · have hi_eq : i = Nat.floor ((y + M) / hstep) := min_eq_right hfl
                    rw [hi_eq]
                    have h1 := Nat.floor_le (div_nonneg (show 0 ≤ y + M by linarith [hyM.1])
                      hhstep_pos.le)
                    have h2 := Nat.lt_floor_add_one ((y + M) / hstep)
                    constructor
                    · have := (le_div_iff₀ hhstep_pos).mp h1; linarith
                    · have := (div_lt_iff₀ hhstep_pos).mp h2; linarith
                  · push Not at hfl
                    have hi_eq : i = K - 1 := min_eq_left hfl.le
                    rw [hi_eq]
                    have h1 : ((K - 1 : ℕ) : ℝ) ≤ (y + M) / hstep :=
                      (Nat.cast_le.mpr hfl.le).trans
                        (Nat.floor_le (div_nonneg (show 0 ≤ y + M by linarith [hyM.1])
                          hhstep_pos.le))
                    have h2 : 2 * M / hstep ≤ (K : ℝ) := Nat.le_ceil _
                    have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
                      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
                    constructor
                    · have := (le_div_iff₀ hhstep_pos).mp h1; linarith
                    · rw [hK1]; have := (div_le_iff₀ hhstep_pos).mp h2; linarith [hyM.2]
                obtain ⟨x, hx_mem, hfx⟩ := hint_sub hy
                refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr hi_lt,
                    ⟨x, hx_mem, by simpa [Set.mem_preimage, hfx] using hy_mem⟩⟩, hy_mem⟩
              have hvol_le : f x₁ - f x₀ ≤ ((hits k).card : ℝ) * hstep := by
                have hU_fin : volume (⋃ i ∈ hits k, Iy i) ≠ ⊤ :=
                  ((measure_biUnion_finset_le _ _).trans_lt
                    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Icc_lt_top)).ne
                have h1 : volume.real (Set.Icc (f x₀) (f x₁)) ≤
                    volume.real (⋃ i ∈ hits k, Iy i) := measureReal_mono hcov_Icc hU_fin
                have h2 : volume.real (⋃ i ∈ hits k, Iy i) ≤
                    ∑ i ∈ hits k, volume.real (Iy i) := measureReal_biUnion_finset_le _ _
                have hlen (i : ℕ) : volume.real (Iy i) = hstep := by
                  dsimp only [Iy]; rw [Real.volume_real_Icc_of_le (by linarith)]; ring
                rw [Real.volume_real_Icc_of_le hlow] at h1
                refine (h1.trans h2).trans_eq ?_
                rw [Finset.sum_congr rfl fun i _ ↦ hlen i, Finset.sum_const, nsmul_eq_mul]
              have hdiff_j : ((j₁ : ℝ) - (j₀ : ℝ) - 1) * r n ≤ f x₁ - f x₀ := by linarith
              have hdiv_le : (j₁ : ℝ) - (j₀ : ℝ) - 1 ≤ (hstep / r n) * ((hits k).card : ℝ) := by
                rw [show (hstep / r n) * ((hits k).card : ℝ) =
                  (((hits k).card : ℝ) * hstep) / r n by ring]
                exact (le_div_iff₀ hr_pos).mpr (hdiff_j.trans hvol_le)
              have hB_real : (B.card : ℝ) ≤ (j₁ : ℝ) - (j₀ : ℝ) + 1 := by
                have := (Nat.cast_le (α := ℝ)).mpr hB_le
                rw [Nat.cast_add, Nat.cast_sub hj01, Nat.cast_one] at this
                exact this
              linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero]
            positivity
        refine ⟨S, ?_, ?_⟩
        · have hS_le : (S.card : ℝ) ≤ ∑ k ∈ Finset.range (Nx n), ((boxCols k).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          have hNx_le : (Nx n : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) + 1 := by
            have hinv : (r n)⁻¹ = (2 : ℝ) ^ (δ * (n : ℝ)) := by
              dsimp only [r]; rw [← Real.rpow_neg zero_le_two, neg_mul, neg_neg]
            rw [← hinv]
            exact (Nat.ceil_lt_add_one (inv_nonneg.mpr hr_pos.le)).le
          have hK_le : (K : ℝ) ≤ 2 * M / hstep + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hhstep_le1 : hstep ≤ 1 := by
            dsimp only [hstep]; rw [zpow_neg, zpow_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have h1_le_powε : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hinv_r : (r n)⁻¹ = (2 : ℝ) ^ (δ * (n : ℝ)) := by
            dsimp only [r]; rw [← Real.rpow_neg zero_le_two, neg_mul, neg_neg]
          calc (S.card : ℝ)
              ≤ ∑ k ∈ Finset.range (Nx n), (2 + (hstep / r n) * ((hits k).card : ℝ)) :=
                hS_le.trans (Finset.sum_le_sum fun k _ ↦ hbox_card k)
            _ = 2 * (Nx n : ℝ) +
                (hstep / r n) * ∑ k ∈ Finset.range (Nx n), ((hits k).card : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← Finset.mul_sum]; ring
            _ ≤ 2 * ((2 : ℝ) ^ (δ * (n : ℝ)) + 1) +
                (hstep / r n) * (3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ))) := by
                gcongr
            _ ≤ 4 * (2 : ℝ) ^ (δ * (n : ℝ)) +
                3 * (2 * M + hstep) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by
                have hKh : (hstep / r n) * (3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ))) ≤
                    3 * (2 * M + hstep) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by
                  have hK' : hstep * (K : ℝ) ≤ 2 * M + hstep := by
                    calc hstep * (K : ℝ) ≤ hstep * (2 * M / hstep + 1) :=
                          mul_le_mul_of_nonneg_left hK_le hhstep_pos.le
                      _ = 2 * M + hstep := by field_simp [hhstep_pos.ne']
                  calc (hstep / r n) * (3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ)))
                      = 3 * (hstep * (K : ℝ)) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by ring
                    _ ≤ 3 * (2 * M + hstep) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by gcongr
                linarith
            _ ≤ 4 * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) +
                3 * (3 * M) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) := by
                rw [hinv_r, show (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) =
                  (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) by
                    rw [← Real.rpow_add two_pos]; congr 1; ring]
                have h2M : 2 * M + hstep ≤ 3 * M := by linarith
                have h4 : 4 * (2 : ℝ) ^ (δ * (n : ℝ)) ≤
                    4 * ((2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_right (by positivity) h1_le_powε) (by norm_num)
                have h9 : 3 * (2 * M + hstep) * (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) ≤
                    3 * (3 * M) * ((2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ))) := by
                  rw [mul_assoc (3 * (2 * M + hstep))]
                  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                linarith
            _ ≤ (20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) := by
                nlinarith [Real.rpow_pos_of_pos two_pos ((δ + ε) * (n : ℝ))]
        · rintro ⟨x, y⟩ ⟨hx01, hy⟩
          dsimp only at hx01 hy; subst hy
          let k : ℕ := min (Nx n - 1) (Nat.floor (x / r n))
          have hNx_pos : 0 < Nx n := Nat.ceil_pos.mpr (inv_pos.mpr hr_pos)
          have hk_lt : k < Nx n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNx_pos zero_lt_one)
          have hxk : x ∈ J k := by
            dsimp only [J]
            by_cases hfl : Nat.floor (x / r n) ≤ Nx n - 1
            · have hk_eq : k = Nat.floor (x / r n) := min_eq_right hfl
              rw [hk_eq]
              have h1 := Nat.floor_le (div_nonneg hx01.1 hr_pos.le)
              have h2 := Nat.lt_floor_add_one (x / r n)
              exact ⟨(le_div_iff₀ hr_pos).mp h1, ((div_lt_iff₀ hr_pos).mp h2).le⟩
            · push Not at hfl
              have hk_eq : k = Nx n - 1 := min_eq_left hfl.le
              rw [hk_eq]
              have h1 : ((Nx n - 1 : ℕ) : ℝ) ≤ x / r n :=
                (Nat.cast_le.mpr hfl.le).trans (Nat.floor_le (div_nonneg hx01.1 hr_pos.le))
              have h2 : (r n)⁻¹ ≤ (Nx n : ℝ) := Nat.le_ceil _
              have hN1 : ((Nx n - 1 : ℕ) : ℝ) + 1 = (Nx n : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ Nx n), Nat.cast_one]; ring
              refine ⟨(le_div_iff₀ hr_pos).mp h1, ?_⟩
              rw [hN1]
              exact hx01.2.trans (by
                have := mul_le_mul_of_nonneg_right h2 hr_pos.le
                rwa [inv_mul_cancel₀ hr_pos.ne'] at this)
          have hfxM := hf_bd x hx01
          let j : ℕ := min (Ny n - 1) (Nat.floor ((f x + M) / r n))
          have hNy_pos : 0 < Ny n := Nat.ceil_pos.mpr (by positivity)
          have hj_lt : j < Ny n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNy_pos zero_lt_one)
          have hfxj : f x ∈ Set.Icc (-M + (j : ℝ) * r n) (-M + ((j : ℝ) + 1) * r n) := by
            by_cases hfl : Nat.floor ((f x + M) / r n) ≤ Ny n - 1
            · have hj_eq : j = Nat.floor ((f x + M) / r n) := min_eq_right hfl
              rw [hj_eq]
              have h1 := Nat.floor_le (div_nonneg (show 0 ≤ f x + M by linarith [hfxM.1])
                hr_pos.le)
              have h2 := Nat.lt_floor_add_one ((f x + M) / r n)
              exact ⟨by linarith [(le_div_iff₀ hr_pos).mp h1],
                by linarith [(div_lt_iff₀ hr_pos).mp h2]⟩
            · push Not at hfl
              have hj_eq : j = Ny n - 1 := min_eq_left hfl.le
              rw [hj_eq]
              have h1 : ((Ny n - 1 : ℕ) : ℝ) ≤ (f x + M) / r n :=
                (Nat.cast_le.mpr hfl.le).trans
                  (Nat.floor_le (div_nonneg (show 0 ≤ f x + M by linarith [hfxM.1]) hr_pos.le))
              have h2 : 2 * M * (r n)⁻¹ ≤ (Ny n : ℝ) := Nat.le_ceil _
              have hN1 : ((Ny n - 1 : ℕ) : ℝ) + 1 = (Ny n : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ Ny n), Nat.cast_one]; ring
              refine ⟨by linarith [(le_div_iff₀ hr_pos).mp h1], ?_⟩
              rw [hN1]
              have hmul := mul_le_mul_of_nonneg_right h2 hr_pos.le
              rw [mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one] at hmul
              linarith [hfxM.2]
          refine Set.mem_iUnion₂.mpr ⟨(k, j), Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_map.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ⟨x, ⟨hx01, hxk⟩, hfxj⟩⟩,
                rfl⟩⟩, hxk, hfxj⟩
      let Sfun : ℕ → Finset (ℕ × ℕ) := fun n ↦
        if h : n₀ ≤ n then (hcover n h).choose else ∅
      have hS_spec (n : ℕ) (hn : n₀ ≤ n) :
          ((Sfun n).card : ℝ) ≤ (20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) ∧
          G ⊆ ⋃ p ∈ Sfun n,
            Set.Icc ((p.1 : ℝ) * r n) (((p.1 : ℝ) + 1) * r n) ×ˢ
            Set.Icc (-M + (p.2 : ℝ) * r n) (-M + ((p.2 : ℝ) + 1) * r n) := by
        simpa [Sfun, hn] using (hcover n hn).choose_spec
      let t : ∀ n : ℕ, Sfun n → Set (ℝ × ℝ) := fun n p ↦
        Set.Icc ((p.1.1 : ℝ) * r n) (((p.1.1 : ℝ) + 1) * r n) ×ˢ
        Set.Icc (-M + (p.1.2 : ℝ) * r n) (-M + ((p.1.2 : ℝ) + 1) * r n)
      have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r n)) atTop (𝓝 0) := by
        have h0 : Tendsto r atTop (𝓝 0) := by
          have hmul : Tendsto (fun n : ℕ ↦ -δ * (n : ℝ)) atTop atBot :=
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ0) tendsto_natCast_atTop_atTop)
          have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * (-δ * (n : ℝ)))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) hmul)
          exact h1.congr fun n ↦ by
            dsimp only [r]; rw [Real.rpow_def_of_pos two_pos]
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      have hdiam_le (n : ℕ) (p : Sfun n) : ediam (t n p) ≤ ENNReal.ofReal (r n) := by
        refine ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
        rw [Prod.dist_eq, max_le_iff]
        constructor
        · rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
        · rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
      have hcov_ev : ∀ᶠ n in atTop, G ⊆ ⋃ p : Sfun n, t n p := by
        filter_upwards [eventually_ge_atTop n₀] with n hn
        intro x hx
        have hmem := (hS_spec n hn).2 hx
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨p, hp, hxp⟩ := hmem
        exact ⟨⟨p, hp⟩, hxp⟩
      have hlim := Measure.hausdorffMeasure_le_liminf_sum (d' : ℝ) G
        (fun n ↦ ENNReal.ofReal (r n)) hr_tend t
        (Eventually.of_forall hdiam_le) hcov_ev
      refine hlim.trans ?_
      have hsum_tend :
          Tendsto (fun n : ℕ ↦ ∑ p : Sfun n, ediam (t n p) ^ (d' : ℝ)) atTop (𝓝 0) := by
        have hdom_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((20 * M + 4) *
            (2 : ℝ) ^ (-(ε * (n : ℝ))))) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ (20 * M + 4) * (2 : ℝ) ^ (-(ε * (n : ℝ))))
              atTop (𝓝 0) := by
            have hmul : Tendsto (fun n : ℕ ↦ -(ε * (n : ℝ))) atTop atBot := by
              simpa [neg_mul] using
                Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε0) tendsto_natCast_atTop_atTop
            have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * -(ε * (n : ℝ)))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) hmul)
            have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(ε * (n : ℝ)))) atTop (𝓝 0) :=
              h1.congr fun n ↦ (Real.rpow_def_of_pos two_pos _).symm
            simpa using h2.const_mul (20 * M + 4)
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_tend
          (Eventually.of_forall fun _ ↦ bot_le) ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        calc ∑ p : Sfun n, ediam (t n p) ^ (d' : ℝ)
            ≤ ∑ _p : Sfun n, (ENNReal.ofReal (r n)) ^ (d' : ℝ) :=
              Finset.sum_le_sum fun p _ ↦ ENNReal.rpow_le_rpow (hdiam_le n p) hs0.le
          _ = ((Sfun n).card : ℝ≥0∞) * ENNReal.ofReal ((r n) ^ (d' : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
                ENNReal.ofReal_rpow_of_pos (by dsimp only [r]; positivity)]
          _ = ENNReal.ofReal (((Sfun n).card : ℝ) * (r n) ^ (d' : ℝ)) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((20 * M + 4) * (2 : ℝ) ^ (-(ε * (n : ℝ)))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hr_pow : (r n) ^ (d' : ℝ) = (2 : ℝ) ^ (-δ * (d' : ℝ) * (n : ℝ)) := by
                dsimp only [r]; rw [← Real.rpow_mul zero_le_two]; congr 1; ring
              calc ((Sfun n).card : ℝ) * (r n) ^ (d' : ℝ)
                  ≤ ((20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ))) *
                      (2 : ℝ) ^ (-δ * (d' : ℝ) * (n : ℝ)) := by
                    rw [hr_pow]
                    exact mul_le_mul_of_nonneg_right (hS_spec n hn).1 (by positivity)
                _ = (20 * M + 4) * (2 : ℝ) ^ (-(ε * (n : ℝ))) := by
                    rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; dsimp only [ε]; ring
      exact hsum_tend.liminf_eq.le
    exact (ne_of_lt (hmu_le.trans_lt (by simp))) hd'
  · have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝 ((1 / 2 : ℝ)) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hdim_Icc : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Real.dimH_of_mem_nhds hmem, Module.finrank_self, Nat.cast_one]
    have himg : Prod.fst '' G = Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_image, G, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨hx, _⟩, h1⟩ ↦ h1 ▸ hx, fun hx ↦ ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩⟩
    calc (1 : ℝ≥0∞) = dimH (Set.Icc (0 : ℝ) 1) := hdim_Icc.symm
      _ = dimH (Prod.fst '' G) := by rw [himg]
      _ ≤ dimH G := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).dimH_image_le G

/-- Non-degenerate witness: the identity function `fun x : ℝ ↦ x` is `1`-nonflat on
`[0, 1]`, hence satisfies both `frostman_of_isDeltaNonflat` and
`dimH_graph_eq_one_of_isDeltaNonflat`. -/
theorem witness_isDeltaNonflat_id :
    IsDeltaNonflat 1 (fun x : ℝ ↦ x) (Set.Icc 0 1) ∧
      dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = p.1} = 1 := by
  have hflat : IsDeltaNonflat 1 (fun x : ℝ ↦ x) (Set.Icc 0 1) := by
    rw [isDeltaNonflat_iff]
    intro ε hε
    refine ⟨1, fun n hn A _ hAbdd hdiam ↦ ?_⟩
    by_cases hne : A.Nonempty
    · let a : ℝ := sInf A
      refine ⟨{a}, ?_, fun x hxA ↦ ?_⟩
      · have h0 : 0 < ε * (n : ℝ) := mul_pos hε (by exact_mod_cast hn)
        have hlt : (1 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) :=
          Real.one_lt_rpow (by norm_num) h0
        simpa using hlt
      · refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self a, ?_⟩
        have hax : a ≤ x := csInf_le hAbdd.bddBelow hxA
        have hxa : x - a ≤ Metric.diam A :=
          sub_le_iff_le_add'.mpr (by
            have hle : ∀ y ∈ A, x - Metric.diam A ≤ y := fun y hy ↦ by
              have hd : dist x y ≤ Metric.diam A := Metric.dist_le_diam_of_mem hAbdd hxA hy
              rw [Real.dist_eq] at hd
              linarith [(abs_le.mp hd).2]
            have hinf : x - Metric.diam A ≤ a := le_csInf hne hle
            linarith)
        have hdiam_le : Metric.diam A ≤ (2 : ℝ) ^ (-1 * (n : ℝ)) := by
          simpa [Set.image_id, Real.rpow_neg zero_le_two, zpow_neg, zpow_natCast] using hdiam.le
        exact ⟨hax, by linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨∅, by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity, by simp⟩
  exact ⟨hflat, dimH_graph_eq_one_of_isDeltaNonflat zero_lt_one le_rfl continuousOn_id hflat⟩

end Papers.arxiv_2608_27326
