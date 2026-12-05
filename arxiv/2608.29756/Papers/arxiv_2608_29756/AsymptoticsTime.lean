module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2608_29756.AsymptoticsEps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-Time Asymptotic Scaling & Non-Commutativity of Limits (`Λ T → ∞`, Appendix C.5)

This file formalizes the long-time limit `Λ T → ∞` at fixed `0 < ε < 2 e²` from Appendix C
(`main.tex:793-845`) of *Pathwise Random Hamiltonian Simulation* (`arXiv:2608.29756`):

- `segmentsN_one_isEquivalent_atTop` (`eq:N1asym`): `N(1) ~ 2 (Λ T)² / ε`.
- `LT_to_infty_unique_minimizer_of_one_lt_eta` (`eq:Tinfresult`): for every fixed `η > 1`,
  eventually as `Λ T → ∞`, `M* = 1` uniquely minimizes `C(N(M), M)` on `[1, M_max]`, giving
  quadratic cost `C* = N(1) ~ 2 (Λ T)² / ε`.
- `eta_one_interior_optimum_scaling` (`main.tex:834-844`): at `η = 1`, every minimizer
  `M* ∈ [1, M_max]` is eventually strictly interior with
  `M* ~ a (Λ T)^{2/3}`, `N(M*) ~ b (Λ T)^{1/3}`, and `C* ~ (2 / W₀(1/e)) Λ T`, establishing
  the non-commutativity of the limits `η → 1⁺` and `Λ T → ∞`.

## Main results

- `Papers.arxiv_2608_29756.segmentsN_one_isEquivalent_atTop`: Eq. `eq:N1asym`.
- `Papers.arxiv_2608_29756.LT_to_infty_unique_minimizer_of_one_lt_eta`: Eq. `eq:Tinfresult`.
- `Papers.arxiv_2608_29756.eta_one_interior_optimum_scaling`: degenerate `η = 1` scaling and
  non-commutativity of limits (`main.tex:834-844`).
-/

namespace Papers.arxiv_2608_29756

open Asymptotics Filter Real Set
open scoped Topology

public section

private lemma tendsto_log_div_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ ↦ Real.log u / u ^ p) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero

/-! ### Long-Time Limit `Λ T → ∞` at Fixed `0 < ε < 2 e²` (`main.tex:793-845`) -/

/-- **Quadratic `M = 1` scaling (`eq:N1asym`, `main.tex:820`)**: for fixed `ε > 0`, as `Λ T → ∞`,
`N(1) = 2 Λ T / W₀(ε / Λ T) ~ 2 (Λ T)² / ε`. -/
theorem segmentsN_one_isEquivalent_atTop {ε : ℝ} (hε : 0 < ε) :
    (fun LT : ℝ ↦ segmentsN LT ε 1) ~[atTop] fun LT : ℝ ↦ 2 * LT ^ 2 / ε := by
  have harg : Tendsto (fun LT : ℝ ↦ ε / LT) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
    exact div_pos hε hLT
  have hW_rat : Tendsto (fun LT : ℝ ↦ lambertW0 (ε / LT) / (ε / LT)) atTop (𝓝 1) := by
    have h := (isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact ne_of_gt hx)).mp
      lambertW0_isEquivalent_id_atZero
    exact h.comp harg
  rw [isEquivalent_iff_tendsto_one]
  · have hinv := hW_rat.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
    simp only [Pi.div_apply]
    rw [segmentsN_one]
    have hLT0 : LT ≠ 0 := ne_of_gt hLT
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hW0 : lambertW0 (ε / LT) ≠ 0 := ne_of_gt (lambertW0_pos (div_pos hε hLT))
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
    exact ne_of_gt (by positivity)

private lemma eventually_one_le_segmentsN_one_atTop {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ LT : ℝ in atTop, 1 ≤ segmentsN LT ε 1 := by
  have hrat := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT; positivity)).mp
    (segmentsN_one_isEquivalent_atTop hε)
  filter_upwards [hrat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_gt_atTop (Real.sqrt ε + 1)] with LT hgt hLT
  have hLT_pos : 0 < LT := by linarith [Real.sqrt_nonneg ε]
  have hpos : 0 < 2 * LT ^ 2 / ε := by positivity
  have h1 := (lt_div_iff₀ hpos).mp hgt
  dsimp only at h1
  have hsq : ε ≤ LT ^ 2 := by
    have h2 : Real.sqrt ε ≤ LT := by linarith
    simpa [Real.sq_sqrt (le_of_lt hε)] using pow_le_pow_left₀ (Real.sqrt_nonneg ε) h2 2
  have h2 : 1 ≤ LT ^ 2 / ε := (one_le_div hε).mpr hsq
  linarith [show 1 / 2 * (2 * LT ^ 2 / ε) = LT ^ 2 / ε by ring]

/-- **Long-time unique optimum for `η > 1` (`eq:Tinfresult`, `main.tex:824-832`)**: for fixed
`0 < ε < 2 e²` and `η > 1`, eventually as `Λ T → ∞`, `M* = 1` is the unique strict global minimizer
of `M ↦ C(N(M), M)` on `[1, mMax LT ε]` (giving quadratic cost `C* = N(1) ~ 2 (Λ T)² / ε`). -/
theorem LT_to_infty_unique_minimizer_of_one_lt_eta {ε η : ℝ} (hε : 0 < ε)
    (hε_ub : ε < 2 * Real.exp 2) (hη : 1 < η) :
    ∀ᶠ LT : ℝ in atTop,
      0 < LT ∧ 1 ≤ segmentsN LT ε 1 ∧ 1 < mMax LT ε ∧
      ∀ M ∈ Ioc 1 (mMax LT ε),
        totalCost η (segmentsN LT ε 1) 1 < totalCost η (segmentsN LT ε M) M := by
  have hlogη_pos : 0 < Real.log η := Real.log_pos hη
  have hN1_ub : ∀ᶠ LT : ℝ in atTop, segmentsN LT ε 1 ≤ 4 * LT ^ 2 / ε := by
    have hrat := (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT; positivity)).mp
      (segmentsN_one_isEquivalent_atTop hε)
    filter_upwards [hrat.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_gt_atTop (0 : ℝ)] with LT hlt hLT
    have hpos : 0 < 2 * LT ^ 2 / ε := by positivity
    have h1 := (div_lt_iff₀ hpos).mp hlt
    dsimp only at h1
    linarith [show 2 * (2 * LT ^ 2 / ε) = 4 * LT ^ 2 / ε by ring]
  have hN1_ge1 := eventually_one_le_segmentsN_one_atTop hε
  have hsmall_term : ∀ᶠ LT : ℝ in atTop,
      (1 / Real.sqrt (2 * LT)) * (Real.log (4 * LT / ε) + 2) < 1 / 2 := by
    have h1 : Tendsto (fun LT : ℝ ↦ Real.log (4 * LT / ε) / Real.sqrt (2 * LT)) atTop (𝓝 0) := by
      have h0 := tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      have hcomp := h0.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 4 / ε))
      have hsc := hcomp.const_mul (Real.sqrt (2 / ε))
      rw [mul_zero] at hsc
      refine hsc.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      simp only [Function.comp_def, id_eq]
      rw [show (4 / ε) * LT = 4 * LT / ε by ring, Real.sqrt_eq_rpow (2 * LT),
        show 4 * LT / ε = (2 / ε) * (2 * LT) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow (2 / ε)]
      have hne : Real.sqrt (2 / ε) ≠ 0 := by positivity
      field_simp
    have h2 : Tendsto (fun LT : ℝ ↦ (2 : ℝ) / Real.sqrt (2 * LT)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have hsum := h1.add h2
    rw [add_zero] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with LT hlt
    linarith [show (1 / Real.sqrt (2 * LT)) * (Real.log (4 * LT / ε) + 2) =
      Real.log (4 * LT / ε) / Real.sqrt (2 * LT) + 2 / Real.sqrt (2 * LT) by ring]
  have hlin_beats_log : ∀ᶠ LT : ℝ in atTop,
      Real.log (4 * LT / ε) + 2 < LT * Real.log η := by
    have hdiv : Tendsto (fun LT : ℝ ↦ (Real.log (4 * LT / ε) + 2) / LT) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun u ↦ by simp
      have h1 := (h0.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 4 / ε))).const_mul
        (4 / ε)
      rw [mul_zero] at h1
      have h2 : Tendsto (fun LT : ℝ ↦ (2 : ℝ) / LT) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hs := h1.add h2
      rw [add_zero] at hs
      refine hs.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      simp only [Function.comp_def, id_eq]
      have hε0 : ε ≠ 0 := ne_of_gt hε
      have hLT0 : LT ≠ 0 := ne_of_gt hLT
      rw [show 4 / ε * LT = 4 * LT / ε by ring]
      field_simp
    filter_upwards [hdiv.eventually (gt_mem_nhds hlogη_pos),
      eventually_gt_atTop (0 : ℝ)] with LT hlt hLT
    linarith [(div_lt_iff₀ hLT).mp hlt]
  have hexp_beats_poly : ∀ᶠ LT : ℝ in atTop,
      4 * LT ^ 2 / ε < η ^ (Real.sqrt (2 * LT) / 3) := by
    have hlog_div : Tendsto (fun LT : ℝ ↦
        Real.log (4 * LT ^ 2 / ε) / (Real.sqrt (2 * LT) / 3)) atTop (𝓝 0) := by
      have h0 := tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      have h1 : Tendsto (fun LT : ℝ ↦ Real.log LT / Real.sqrt (2 * LT)) atTop (𝓝 0) := by
        have hm := h0.const_mul (1 / Real.sqrt 2)
        rw [mul_zero] at hm
        refine hm.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow LT]; ring
      have h2 : Tendsto (fun LT : ℝ ↦ Real.log (4 / ε) / Real.sqrt (2 * LT)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      have hs := ((h1.const_mul 2).add h2).const_mul 3
      simp only [mul_zero, add_zero] at hs
      refine hs.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      rw [show 4 * LT ^ 2 / ε = (4 / ε) * LT ^ 2 by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    filter_upwards [hlog_div.eventually (gt_mem_nhds hlogη_pos),
      eventually_gt_atTop (0 : ℝ)] with LT hlt hLT
    have hpos_den : 0 < Real.sqrt (2 * LT) / 3 := by positivity
    have hlog_lt : Real.log (4 * LT ^ 2 / ε) < (Real.sqrt (2 * LT) / 3) * Real.log η := by
      linarith [(div_lt_iff₀ hpos_den).mp hlt]
    rw [← Real.log_rpow (by linarith)] at hlog_lt
    exact (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos (by linarith) _)).mp hlog_lt
  have hN2_ge : ∀ᶠ LT : ℝ in atTop, 2 * LT ≤ segmentsN LT ε 2 := by
    filter_upwards [eventually_gt_atTop (max (3 * ε) 1)] with LT hLT
    have hLT_pos : 0 < LT :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_of_lt hLT))
    have hLT_gt : 3 * ε < LT := lt_of_le_of_lt (le_max_left _ _) hLT
    by_contra hlt; push Not at hlt
    have hacc := (strictAntiOn_accRHS_N hLT_pos (by norm_num : (0 : ℝ) < 2)).antitoneOn
      (segmentsN_pos hLT_pos hε (by norm_num)) (by positivity : 0 < 2 * LT) (le_of_lt hlt)
    rw [accRHS_segmentsN hLT_pos hε (by norm_num)] at hacc
    have h2 : ε < accRHS LT (2 * LT) 2 := by
      rw [accRHS_two, div_self (by linarith : 2 * LT ≠ 0)]
      have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hfrac : (2 * LT) ^ 3 / (6 * (2 * LT) ^ 2) = LT / 3 := by field_simp; ring
      rw [hfrac]
      nlinarith
    linarith
  filter_upwards [eventually_gt_atTop (max (ε / 4) 1), hN1_ge1, hN1_ub, hN2_ge, hsmall_term,
    hlin_beats_log, hexp_beats_poly] with LT hLT_big hN1 hN1_le hN2 hsmall hlin hexp
  have hLT1 : 1 < LT := lt_of_le_of_lt (le_max_right _ _) hLT_big
  have hLT_eps : ε / 4 < LT := lt_of_le_of_lt (le_max_left _ _) hLT_big
  have hLT : 0 < LT := by linarith
  obtain ⟨hMmax_ge1, hNMmax⟩ := mMax_spec hLT hε hε_ub hN1
  obtain ⟨hfeas_iff, hanti⟩ :=
    feasibleM_eq_Icc_and_strictAntiOn hLT hε hε_ub hMmax_ge1 hNMmax
  have h2_le_Mmax : 2 ≤ mMax LT ε := (hfeas_iff 2 (by norm_num)).mp (by linarith)
  refine ⟨hLT, hN1, by linarith, ?_⟩
  set M₁ : ℝ := 1 + 1 / Real.sqrt (2 * LT)
  have hM₁_gt1 : 1 < M₁ := by
    simp only [M₁]
    linarith [div_pos one_pos (Real.sqrt_pos.mpr (by linarith : 0 < 2 * LT))]
  have hM₁_le2 : M₁ ≤ 2 := by
    simp only [M₁]
    have hsq : 1 ≤ Real.sqrt (2 * LT) := by
      rw [Real.one_le_sqrt]; linarith
    have : 1 / Real.sqrt (2 * LT) ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
    linarith
  -- Region 1: `log C` is strictly increasing on `[1, M₁]`
  have hlogC_mono : StrictMonoOn (fun M ↦ Real.log (totalCost η (segmentsN LT ε M) M))
      (Icc 1 M₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 M₁) ?_ ?_
    · intro M hM
      exact (hasDerivAt_log_totalCost_segmentsN hLT hε (by linarith)
        (by linarith [hM.1])).continuousAt.continuousWithinAt
    · intro M hM
      rw [interior_Icc] at hM
      have hM_pos : 0 < M := by linarith [hM.1]
      set N := segmentsN LT ε M
      set u := 2 * LT / N
      have hN_ge : 2 * LT ≤ N := le_trans hN2
        (hanti.antitoneOn ⟨le_of_lt hM.1, le_trans (le_of_lt hM.2) (le_trans hM₁_le2 h2_le_Mmax)⟩
          ⟨by norm_num, h2_le_Mmax⟩ (le_trans (le_of_lt hM.2) hM₁_le2))
      have hN_le : N ≤ 4 * LT ^ 2 / ε := le_trans
        (hanti.antitoneOn ⟨le_rfl, hMmax_ge1⟩ ⟨le_of_lt hM.1, le_trans (le_of_lt hM.2)
          (le_trans hM₁_le2 h2_le_Mmax)⟩ (le_of_lt hM.1)) hN1_le
      have hN_pos : 0 < N := by linarith
      have hu_pos : 0 < u := by positivity
      have hu_ge : ε / (2 * LT) ≤ u := by
        simp only [u]
        calc
          ε / (2 * LT) = 2 * LT / (4 * LT ^ 2 / ε) := by field_simp; ring
          _ ≤ 2 * LT / N := div_le_div_of_nonneg_left (by linarith) hN_pos hN_le
      have hdig_le : Real.digamma (M + 2) ≤ 2 := by
        have h1 : Real.digamma (M + 2) ≤ Real.log (M + 2) :=
          (Real.digamma_le_log_le (by linarith)).1
        have h2 : Real.log (M + 2) ≤ Real.log 4 :=
          Real.log_le_log (by linarith) (by linarith [hM.2])
        have h3 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
            nlinarith
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
        linarith
      have hlog_lb : -(Real.log (4 * LT / ε) + 2) ≤ Real.log u - Real.digamma (M + 2) := by
        have h1 : Real.log (ε / (2 * LT)) ≤ Real.log u := Real.log_le_log (by positivity) hu_ge
        have h2 : -Real.log (4 * LT / ε) ≤ Real.log (ε / (2 * LT)) := by
          rw [Real.log_div (ne_of_gt hε) (by linarith), Real.log_div (by linarith) (ne_of_gt hε)]
          have : Real.log (2 * LT) ≤ Real.log (4 * LT) :=
            Real.log_le_log (by linarith) (by linarith)
          linarith
        linarith
      rw [(hasDerivAt_log_totalCost_segmentsN hLT hε (by linarith) hM_pos).deriv]
      have hMu_pos : 0 < M + u := by positivity
      suffices hpos : 0 < ((1 / N + (M - 1) * Real.log η) *
          (N * (Real.log u - Real.digamma (M + 2)) / (M + u)) + (1 / M + N * Real.log η)) *
          (M + u) by
        exact ((mul_pos_iff.mp hpos).resolve_right fun h ↦ by linarith).1
      have hexpand : ((1 / N + (M - 1) * Real.log η) *
          (N * (Real.log u - Real.digamma (M + 2)) / (M + u)) + (1 / M + N * Real.log η)) *
          (M + u) =
          (1 + u / M + (Real.log u - Real.digamma (M + 2))) +
          N * Real.log η * (M + u + (M - 1) * (Real.log u - Real.digamma (M + 2))) := by
        have hN0 : N ≠ 0 := ne_of_gt hN_pos
        have hM0 : M ≠ 0 := ne_of_gt hM_pos
        have hMu0 : M + u ≠ 0 := ne_of_gt hMu_pos
        field_simp; ring
      rw [hexpand]
      have hbr_ge : 1 / 2 ≤ M + u + (M - 1) * (Real.log u - Real.digamma (M + 2)) := by
        have hmul1 : (M - 1) * (-(Real.log (4 * LT / ε) + 2)) ≤
            (M - 1) * (Real.log u - Real.digamma (M + 2)) :=
          mul_le_mul_of_nonneg_left hlog_lb (by linarith [hM.1])
        have hmul2 : -(1 / 2 : ℝ) < (M - 1) * (-(Real.log (4 * LT / ε) + 2)) := by
          have hpos_l : 0 ≤ Real.log (4 * LT / ε) + 2 := by
            have h1 : 1 ≤ 4 * LT / ε := by rw [one_le_div hε]; linarith
            linarith [Real.log_nonneg h1]
          have hleM : M - 1 ≤ 1 / Real.sqrt (2 * LT) := by linarith [hM.2]
          nlinarith
        linarith [hM.1]
      have hNlog : LT * Real.log η ≤ N * Real.log η * (1 / 2) := by
        have h1 : 2 * LT * Real.log η ≤ N * Real.log η :=
          mul_le_mul_of_nonneg_right hN_ge (le_of_lt hlogη_pos)
        linarith
      have hterm2 : LT * Real.log η ≤
          N * Real.log η * (M + u + (M - 1) * (Real.log u - Real.digamma (M + 2))) :=
        le_trans hNlog (mul_le_mul_of_nonneg_left hbr_ge (by positivity))
      have huM_nn : 0 ≤ u / M := by positivity
      linarith
  intro M hM
  by_cases hle : M ≤ M₁
  · have hlt := hlogC_mono ⟨le_rfl, le_of_lt hM₁_gt1⟩ ⟨le_of_lt hM.1, hle⟩ hM.1
    exact (Real.log_lt_log_iff
      (totalCost_pos (by linarith) (segmentsN_pos hLT hε zero_lt_one) zero_lt_one)
      (totalCost_pos (by linarith) (segmentsN_pos hLT hε (by linarith [hM.1]))
        (by linarith [hM.1]))).mp hlt
  · push Not at hle
    have hNM_ge1 : 1 ≤ segmentsN LT ε M := (hfeas_iff M (le_of_lt hM.1)).mpr hM.2
    have hu_lt := (deriv_segmentsN_neg_of_one_le hLT hε hε_ub (le_of_lt hM.1) hNM_ge1).1
    have hNM_pos : 0 < segmentsN LT ε M := by linarith
    have hNM_gt : 2 * LT / (M + 1) < segmentsN LT ε M := by
      rw [div_lt_iff₀ hNM_pos] at hu_lt
      exact (div_lt_iff₀ (by linarith [hM.1])).mpr (by linarith)
    have hexp_ge : Real.sqrt (2 * LT) / 3 ≤ segmentsN LT ε M * (M - 1) := by
      have hM1_sub : 1 / Real.sqrt (2 * LT) ≤ M - 1 := by linarith
      have hratio_mono : (1 / Real.sqrt (2 * LT)) / (2 + 1 / Real.sqrt (2 * LT)) ≤
          (M - 1) / (M + 1) := by
        have hM1_ne : M + 1 ≠ 0 := by linarith [hM.1]
        have h1 : (M - 1) / (M + 1) = 1 - 2 / (M + 1) := by field_simp; ring
        have h2 : (1 / Real.sqrt (2 * LT)) / (2 + 1 / Real.sqrt (2 * LT)) =
            1 - 2 / (2 + 1 / Real.sqrt (2 * LT)) := by
          have hne : 2 + 1 / Real.sqrt (2 * LT) ≠ 0 := by positivity
          field_simp; ring
        rw [h1, h2]
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : 0 < 2 + 1 / Real.sqrt (2 * LT))
          (by linarith : 2 + 1 / Real.sqrt (2 * LT) ≤ M + 1)
        linarith
      have hden_le : 2 + 1 / Real.sqrt (2 * LT) ≤ 3 := by
        have hsq : 1 ≤ Real.sqrt (2 * LT) := by rw [Real.one_le_sqrt]; linarith
        have : 1 / Real.sqrt (2 * LT) ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
        linarith
      have hratio_lb : 1 / (3 * Real.sqrt (2 * LT)) ≤ (M - 1) / (M + 1) := by
        refine le_trans ?_ hratio_mono
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hs : 0 < Real.sqrt (2 * LT) := Real.sqrt_pos.mpr (by linarith)
        have hne : Real.sqrt (2 * LT) ≠ 0 := ne_of_gt hs
        have h1 : 1 * (2 + 1 / Real.sqrt (2 * LT)) ≤ 3 := by linarith
        calc
          1 * (2 + 1 / Real.sqrt (2 * LT)) ≤ 3 := h1
          _ = 1 / Real.sqrt (2 * LT) * (3 * Real.sqrt (2 * LT)) := by field_simp
      calc
        Real.sqrt (2 * LT) / 3 = (2 * LT) * (1 / (3 * Real.sqrt (2 * LT))) := by
          have hs : 0 < Real.sqrt (2 * LT) := Real.sqrt_pos.mpr (by linarith)
          have hsq : Real.sqrt (2 * LT) * Real.sqrt (2 * LT) = 2 * LT :=
            Real.mul_self_sqrt (by linarith)
          field_simp
          linarith
        _ ≤ (2 * LT) * ((M - 1) / (M + 1)) := mul_le_mul_of_nonneg_left hratio_lb (by linarith)
        _ = (2 * LT / (M + 1)) * (M - 1) := by ring
        _ ≤ segmentsN LT ε M * (M - 1) :=
            mul_le_mul_of_nonneg_right (le_of_lt hNM_gt) (by linarith [hM.1])
    have hC_ge : η ^ (Real.sqrt (2 * LT) / 3) ≤ totalCost η (segmentsN LT ε M) M := by
      have h1 : 1 ≤ segmentsN LT ε M * M := by nlinarith [hM.1]
      have h2 : η ^ (Real.sqrt (2 * LT) / 3) ≤ η ^ (segmentsN LT ε M * (M - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hη) hexp_ge
      exact le_trans h2 (rpow_le_totalCost (by linarith) h1)
    rw [totalCost_at_one]
    linarith

/-! ### Degenerate Case `η = 1` and Non-Commutativity of Limits (`main.tex:834-844`) -/

private lemma hasDerivAt_log_omegaParam {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hM : 0 < M) :
    HasDerivAt (fun t ↦ Real.log (omegaParam LT ε t))
      ((M * Real.digamma (M + 2) - M - Real.log (Real.Gamma (M + 2)) +
        Real.log (2 * LT / ε)) / M ^ 2) M := by
  let f : ℝ → ℝ :=
    fun t ↦ -Real.log t + (Real.log (Real.Gamma (t + 2)) - Real.log (2 * LT / ε)) / t
  have hf_eq : ∀ᶠ t in 𝓝 M, Real.log (omegaParam LT ε t) = f t := by
    filter_upwards [Ioi_mem_nhds hM] with t ht
    exact log_omegaParam hLT hε ht
  have hnot_neg : ∀ m : ℕ, M + 2 ≠ -(m : ℝ) := fun m h ↦ by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have hlogG : HasDerivAt (fun t ↦ Real.log (Real.Gamma (t + 2))) (Real.digamma (M + 2)) M := by
    have h1 := Real.hasDerivAt_log_Gamma hnot_neg
    have h2 : HasDerivAt (fun t : ℝ ↦ t + 2) 1 M := (hasDerivAt_id M).add_const 2
    have h := h1.comp M h2
    rw [mul_one] at h; exact h
  have hdiv : HasDerivAt
      (fun t ↦ (Real.log (Real.Gamma (t + 2)) - Real.log (2 * LT / ε)) / t)
      ((Real.digamma (M + 2) * M -
        (Real.log (Real.Gamma (M + 2)) - Real.log (2 * LT / ε))) / M ^ 2) M := by
    have h := (hlogG.sub_const (Real.log (2 * LT / ε))).div (hasDerivAt_id M) (ne_of_gt hM)
    simp only [id_eq, mul_one] at h; exact h
  have hneg : HasDerivAt (fun t ↦ -Real.log t) (-(1 / M)) M := by
    have h := (Real.hasDerivAt_log (ne_of_gt hM)).neg
    rwa [← one_div] at h
  have hf_deriv := (hneg.add hdiv).congr_of_eventuallyEq hf_eq
  refine hf_deriv.congr_deriv ?_
  have hM0 : M ≠ 0 := ne_of_gt hM
  field_simp; ring

private lemma eta_one_hh_bound {M : ℝ} (hM : 1 ≤ M) :
    |(M * Real.digamma (M + 2) - M - Real.log (Real.Gamma (M + 2))) -
      (-(3 / 2) * Real.log (M + 2) + (3 / 2 - Real.log (2 * Real.pi) / 2))| ≤
      6 / (M + 2) := by
  have hM2 : 0 < M + 2 := by linarith
  have hdig := abs_digamma_sub_log_add_inv_two_mul_le_real hM2
  have hst := abs_log_Gamma_sub_stirling_le_real hM2
  have hident :
      (M * Real.digamma (M + 2) - M - Real.log (Real.Gamma (M + 2))) -
        (-(3 / 2) * Real.log (M + 2) + (3 / 2 - Real.log (2 * Real.pi) / 2)) =
      M * (Real.digamma (M + 2) - Real.log (M + 2) + (2 * (M + 2))⁻¹) -
      (Real.log (Real.Gamma (M + 2)) -
        ((M + 2 - 1 / 2) * Real.log (M + 2) - (M + 2) + Real.log (2 * Real.pi) / 2)) +
      1 / (M + 2) := by
    have hne : M + 2 ≠ 0 := ne_of_gt hM2
    field_simp; ring
  rw [hident]
  have h1 : |M * (Real.digamma (M + 2) - Real.log (M + 2) + (2 * (M + 2))⁻¹)| ≤ 2 / (M + 2) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc
      M * |Real.digamma (M + 2) - Real.log (M + 2) + (2 * (M + 2))⁻¹|
        ≤ M * (2 / (M + 2) ^ 2) := mul_le_mul_of_nonneg_left hdig (by linarith)
      _ ≤ (M + 2) * (2 / (M + 2) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / (M + 2) := by field_simp
  have h3 : |1 / (M + 2)| = 1 / (M + 2) := abs_of_pos (by positivity)
  have hab1 := abs_add_le
    (M * (Real.digamma (M + 2) - Real.log (M + 2) + (2 * (M + 2))⁻¹) -
      (Real.log (Real.Gamma (M + 2)) -
        ((M + 2 - 1 / 2) * Real.log (M + 2) - (M + 2) + Real.log (2 * Real.pi) / 2)))
    (1 / (M + 2))
  have hab2 := abs_sub
    (M * (Real.digamma (M + 2) - Real.log (M + 2) + (2 * (M + 2))⁻¹))
    (Real.log (Real.Gamma (M + 2)) -
      ((M + 2 - 1 / 2) * Real.log (M + 2) - (M + 2) + Real.log (2 * Real.pi) / 2))
  have h56 : 2 / (M + 2) + 2 / (M + 2) + 1 / (M + 2) ≤ 6 / (M + 2) := by
    rw [show 2 / (M + 2) + 2 / (M + 2) + 1 / (M + 2) = 5 / (M + 2) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hM2)
  linarith

private lemma eta_one_Mhi_lt_mMax {ε c : ℝ} (hε : 0 < ε) (hε_ub : ε < 2 * Real.exp 2)
    (hc : 0 < c) :
    ∀ᶠ LT : ℝ in atTop, c * LT ^ (2 / 3 : ℝ) < mMax LT ε ∧ 1 ≤ segmentsN LT ε 1 := by
  have hN1_ev := eventually_one_le_segmentsN_one_atTop hε
  have hMhi_atTop : Tendsto (fun LT : ℝ ↦ c * LT ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop hc
  have hMhi_div_LT : Tendsto (fun LT : ℝ ↦
      (c * LT ^ (2 / 3 : ℝ) + 2) * Real.log (c * LT ^ (2 / 3 : ℝ) + 2) / LT) atTop (𝓝 0) := by
    have h0 := tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have h1 : Tendsto (fun LT : ℝ ↦ (c * LT ^ (2 / 3 : ℝ) + 2) / LT ^ (2 / 3 : ℝ)) atTop (𝓝 c) := by
      have h := (tendsto_const_nhds (x := c)).add
        (tendsto_const_nhds (x := (2 : ℝ)).div_atTop
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      have hne : LT ^ (2 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLT _)
      field_simp
    have h2 : Tendsto (fun LT : ℝ ↦
        Real.log (c * LT ^ (2 / 3 : ℝ) + 2) / LT ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using h0.const_mul 2)
      · filter_upwards [hMhi_atTop.eventually (eventually_gt_atTop 1),
          eventually_gt_atTop (0 : ℝ)] with LT hM hLT
        exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
      · filter_upwards [hMhi_atTop.eventually (eventually_gt_atTop 1),
          eventually_gt_atTop (max (c + 3) 2)] with LT hM hLT
        have hLT_pos : 0 < LT := by linarith [le_max_right (c + 3) 2]
        have hLT_gt : c + 3 < LT := lt_of_le_of_lt (le_max_left _ _) hLT
        have hpow_le : LT ^ (2 / 3 : ℝ) ≤ LT := by
          have h1' : LT ^ (2 / 3 : ℝ) ≤ LT ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right (c + 3) 2]) (by norm_num)
          simpa using h1'
        have hlt_sq : c * LT ^ (2 / 3 : ℝ) + 2 ≤ LT ^ 2 := by nlinarith
        have hlog_le : Real.log (c * LT ^ (2 / 3 : ℝ) + 2) ≤ 2 * Real.log LT := by
          have := Real.log_le_log (by linarith) hlt_sq
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        have h13 : (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := one_div 3
        rw [← mul_div_assoc, ← h13]
        exact div_le_div_of_nonneg_right hlog_le (by positivity : 0 ≤ LT ^ (1 / 3 : ℝ))
    have hmul := h1.mul h2
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
    have hpow : LT ^ (2 / 3 : ℝ) * LT ^ (1 / 3 : ℝ) = LT := by
      rw [← Real.rpow_add hLT]; norm_num
    rw [div_mul_div_comm, hpow]
  filter_upwards [hN1_ev, eventually_gt_atTop (max 2 (|Real.log ε| + 2)),
    hMhi_atTop.eventually (eventually_gt_atTop 2),
    hMhi_div_LT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
    LT hN1 hLT_big hMhi2 hrat
  have hLT : 0 < LT := by linarith [le_max_left (2 : ℝ) (|Real.log ε| + 2)]
  have hLT_ge2 : 2 < LT := lt_of_le_of_lt (le_max_left _ _) hLT_big
  have hLT_eps : |Real.log ε| + 2 < LT := lt_of_le_of_lt (le_max_right _ _) hLT_big
  set Mhi := c * LT ^ (2 / 3 : ℝ)
  have hMhi_pos : 0 < Mhi := by linarith
  have hacc_gt : ε < accRHS LT 1 Mhi := by
    have hst := abs_log_Gamma_sub_stirling_le_real (show 0 < Mhi + 2 by linarith)
    have hlogG_le : Real.log (Real.Gamma (Mhi + 2)) ≤ (Mhi + 2) * Real.log (Mhi + 2) := by
      have h1 : Real.log (Real.Gamma (Mhi + 2)) ≤
          (Mhi + 2 - 1 / 2) * Real.log (Mhi + 2) - (Mhi + 2) +
            Real.log (2 * Real.pi) / 2 + 2 / (Mhi + 2) := by
        linarith [(abs_le.mp hst).2]
      have h2 : Real.log (2 * Real.pi) / 2 ≤ 2 := by
        have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
        have hexp4 : (7 : ℝ) ≤ Real.exp 4 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
          calc
            (7 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        have hl := Real.log_le_log (by positivity) (le_of_lt (lt_of_lt_of_le hpi hexp4))
        rw [Real.log_exp] at hl; linarith
      have h3 : 2 / (Mhi + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hlog_nn : 0 ≤ Real.log (Mhi + 2) := Real.log_nonneg (by linarith)
      nlinarith
    have hlog_acc : Real.log ε < Real.log (accRHS LT 1 Mhi) := by
      rw [log_accRHS_one hLT hMhi_pos]
      have hlog2LT : 0 ≤ (Mhi + 1) * Real.log (2 * LT) :=
        mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      have hbd : (Mhi + 2) * Real.log (Mhi + 2) < LT := by simpa using (div_lt_iff₀ hLT).mp hrat
      have hle_abs : Real.log ε ≤ |Real.log ε| := le_abs_self _
      linarith
    exact (Real.log_lt_log_iff hε (accRHS_pos hLT zero_lt_one hMhi_pos)).mp hlog_acc
  have hN_gt1 : 1 < segmentsN LT ε Mhi := by
    by_contra hle; push Not at hle
    have h := (strictAntiOn_accRHS_N hLT hMhi_pos).antitoneOn
      (segmentsN_pos hLT hε hMhi_pos) zero_lt_one hle
    rw [accRHS_segmentsN hLT hε hMhi_pos] at h
    linarith
  obtain ⟨hMmax_ge1, hNMmax⟩ := mMax_spec hLT hε hε_ub hN1
  obtain ⟨hfeas_iff, _⟩ := feasibleM_eq_Icc_and_strictAntiOn hLT hε hε_ub hMmax_ge1 hNMmax
  have hle := (hfeas_iff Mhi (by linarith)).mp (le_of_lt hN_gt1)
  have hne : Mhi ≠ mMax LT ε := fun heq ↦ by rw [heq, hNMmax] at hN_gt1; linarith
  exact ⟨lt_of_le_of_ne hle hne, hN1⟩

private lemma eta_one_Mstar_isEquivalent {ε : ℝ} (hε : 0 < ε) (hε_ub : ε < 2 * Real.exp 2)
    (Mstar : ℝ → ℝ)
    (hmin : ∀ᶠ LT : ℝ in atTop,
      Mstar LT ∈ Icc 1 (mMax LT ε) ∧
      IsMinOn (fun M ↦ totalCost 1 (segmentsN LT ε M) M) (Icc 1 (mMax LT ε)) (Mstar LT)) :
    Mstar ~[atTop]
      (fun LT : ℝ ↦ (2 * Real.exp (3 / 2) / (ε * Real.sqrt (2 * Real.pi))) ^ (2 / 3 : ℝ) *
        LT ^ (2 / 3 : ℝ)) := by
  set a : ℝ := (2 * Real.exp (3 / 2) / (ε * Real.sqrt (2 * Real.pi))) ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hlog_a : (3 / 2) * Real.log a =
      Real.log (2 / ε) + 3 / 2 - Real.log (2 * Real.pi) / 2 := by
    simp only [a]
    rw [Real.log_rpow (by positivity)]
    have h1 : 2 * Real.exp (3 / 2) / (ε * Real.sqrt (2 * Real.pi)) =
        (2 / ε) * Real.exp (3 / 2) / Real.sqrt (2 * Real.pi) := by ring
    rw [h1, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      Real.log_sqrt (by positivity)]
    ring
  rw [isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    set δ' := min (δ / 2) (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by norm_num)
    have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
    have hlo_pos : 0 < -(3 / 2) * Real.log (1 - δ') := by
      have h1 : Real.log (1 - δ') < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    have hhi_pos : 0 < (3 / 2) * Real.log (1 + δ') := by
      have h1 : 0 < Real.log (1 + δ') := Real.log_pos (by linarith)
      linarith
    set η₀ : ℝ := min (-(3 / 2) * Real.log (1 - δ')) ((3 / 2) * Real.log (1 + δ'))
    have hη₀_pos : 0 < η₀ := lt_min hlo_pos hhi_pos
    have hMhi_lt_mMax := eta_one_Mhi_lt_mMax hε hε_ub (mul_pos (by linarith : 0 < 1 + δ') ha_pos)
    have hMlo_atTop : Tendsto (fun LT : ℝ ↦ (1 - δ') * a * LT ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos (by linarith) ha_pos)
    have hev_all : ∀ᶠ LT : ℝ in atTop,
        dist (Mstar LT / (a * LT ^ (2 / 3 : ℝ))) 1 < δ := by
      filter_upwards [hmin, hMhi_lt_mMax,
        hMlo_atTop.eventually (eventually_gt_atTop (max 20 (100 / η₀ + 10))),
        eventually_gt_atTop (0 : ℝ)] with
        LT ⟨hMstar_Icc, hMstar_min⟩ ⟨hMhi_lt, _⟩ hMlo_big hLT
      set Mlo := (1 - δ') * a * LT ^ (2 / 3 : ℝ)
      set Mhi := (1 + δ') * a * LT ^ (2 / 3 : ℝ)
      have hMlo_gt20 : 20 < Mlo := lt_of_le_of_lt (le_max_left _ _) hMlo_big
      have hMlo_eta : 100 / η₀ + 10 < Mlo := lt_of_le_of_lt (le_max_right _ _) hMlo_big
      have hMlo_lt_hi : Mlo < Mhi := by
        have : 0 < a * LT ^ (2 / 3 : ℝ) := mul_pos ha_pos (Real.rpow_pos_of_pos hLT _)
        nlinarith
      have hMstar_max_logω : ∀ M ∈ Icc 1 (mMax LT ε),
          Real.log (omegaParam LT ε M) ≤ Real.log (omegaParam LT ε (Mstar LT)) := by
        intro M hM
        have hC_le : totalCost 1 (segmentsN LT ε (Mstar LT)) (Mstar LT) ≤
            totalCost 1 (segmentsN LT ε M) M := hMstar_min hM
        rw [totalCost_one_segmentsN (by linarith [hMstar_Icc.1]),
          totalCost_one_segmentsN (by linarith [hM.1])] at hC_le
        have hW1 := lambertW0_pos (omegaParam_pos hLT hε (by linarith [hM.1] : 0 < M))
        have hW2 := lambertW0_pos
          (omegaParam_pos hLT hε (by linarith [hMstar_Icc.1] : 0 < Mstar LT))
        have hW_le : lambertW0 (omegaParam LT ε M) ≤ lambertW0 (omegaParam LT ε (Mstar LT)) := by
          rw [div_le_div_iff₀ hW2 hW1] at hC_le
          nlinarith
        have hω_le : omegaParam LT ε M ≤ omegaParam LT ε (Mstar LT) := by
          by_contra hgt; push Not at hgt
          have := strictMonoOn_lambertW0
            (le_of_lt (omegaParam_pos hLT hε (by linarith [hMstar_Icc.1])))
            (le_of_lt (omegaParam_pos hLT hε (by linarith [hM.1]))) hgt
          linarith
        exact Real.log_le_log (omegaParam_pos hLT hε (by linarith [hM.1])) hω_le
      have hpos_left : ∀ M ∈ Icc 1 Mlo,
          0 < (M * Real.digamma (M + 2) - M - Real.log (Real.Gamma (M + 2)) +
            Real.log (2 * LT / ε)) / M ^ 2 := by
        intro M hM
        have hM_pos : 0 < M := by linarith [hM.1]
        refine div_pos ?_ (by positivity)
        have hbd := (abs_le.mp (eta_one_hh_bound hM.1)).1
        have hlog_Mlo : Real.log (Mlo + 2) =
            Real.log (1 - δ') + Real.log a + (2 / 3) * Real.log LT +
              Real.log (1 + 2 / Mlo) := by
          have h1 : Mlo + 2 = Mlo * (1 + 2 / Mlo) := by
            have hne : Mlo ≠ 0 := by linarith
            field_simp
          have hfac_pos : 0 < (1 - δ') * a * LT ^ (2 / 3 : ℝ) :=
            mul_pos (mul_pos (by linarith) ha_pos) (Real.rpow_pos_of_pos hLT _)
          rw [h1, Real.log_mul (by linarith) (by positivity)]
          simp only [Mlo]
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) ha_pos))
              (ne_of_gt (Real.rpow_pos_of_pos hLT _)),
            Real.log_mul (by linarith) (ne_of_gt ha_pos), Real.log_rpow hLT]
        have hlog12 : (3 / 2 : ℝ) * Real.log (1 + 2 / Mlo) ≤ 3 / Mlo := by
          have h1 : Real.log (1 + 2 / Mlo) ≤ 2 / Mlo := by
            simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / Mlo by positivity)
          have h32 : (3 / 2 : ℝ) * (2 / Mlo) = 3 / Mlo := by ring
          linarith
        have hlog_2LT : Real.log (2 * LT / ε) = Real.log (2 / ε) + Real.log LT := by
          rw [show 2 * LT / ε = (2 / ε) * LT by ring,
            Real.log_mul (by positivity) (ne_of_gt hLT)]
        have hη_le : η₀ ≤ -(3 / 2) * Real.log (1 - δ') := min_le_left _ _
        by_cases hten : Mlo / 10 ≤ M
        · have hlog_M_le : Real.log (M + 2) ≤ Real.log (Mlo + 2) :=
            Real.log_le_log (by linarith) (by linarith [hM.2])
          have h6 : 6 / (M + 2) + 3 / Mlo < η₀ := by
            have h1 : 6 / (M + 2) ≤ 6 / (Mlo / 10) :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
            have h2 : 6 / (Mlo / 10) + 3 / Mlo = 63 / Mlo := by field_simp; ring
            have h3 : 63 / Mlo < η₀ := by
              rw [div_lt_iff₀ (by linarith)]
              have h4 := (div_lt_iff₀ hη₀_pos).mp (by linarith : 100 / η₀ < Mlo)
              linarith
            linarith
          linarith
        · push Not at hten
          have h6 : 6 / (M + 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith [hM.1]
          have h3Mlo : 3 / Mlo < η₀ := by
            rw [div_lt_iff₀ (by linarith)]
            have h4 := (div_lt_iff₀ hη₀_pos).mp (by linarith : 100 / η₀ < Mlo)
            linarith
          have hlog5 : (2 : ℝ) < (3 / 2) * Real.log 5 := by
            have hexp4 : Real.exp 4 < (5 : ℝ) ^ 3 := by
              have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
              have hpow : (Real.exp 1) ^ 4 < (2.8 : ℝ) ^ 4 :=
                pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
              norm_num at hpow ⊢; linarith
            have hl := Real.log_lt_log (Real.exp_pos 4) hexp4
            rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl
            linarith
          have hratio5 : 5 ≤ (Mlo + 2) / (M + 2) := by
            rw [le_div_iff₀ (by linarith)]
            linarith
          have hlog_gap : Real.log 5 ≤ Real.log (Mlo + 2) - Real.log (M + 2) := by
            rw [← Real.log_div (by linarith) (by linarith)]
            exact Real.log_le_log (by norm_num) hratio5
          linarith
      have hneg_right : ∀ M ∈ Icc Mhi (mMax LT ε),
          (M * Real.digamma (M + 2) - M - Real.log (Real.Gamma (M + 2)) +
            Real.log (2 * LT / ε)) / M ^ 2 < 0 := by
        intro M hM
        have hM_pos : 0 < M := by linarith [hM.1]
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        have hbd := (abs_le.mp (eta_one_hh_bound (by linarith [hM.1]))).2
        have hlog_M_ge : Real.log Mhi ≤ Real.log (M + 2) :=
          Real.log_le_log (by linarith) (by linarith [hM.1])
        have hlog_Mhi : Real.log Mhi =
            Real.log (1 + δ') + Real.log a + (2 / 3) * Real.log LT := by
          simp only [Mhi]
          rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hLT _)),
            Real.log_mul (by positivity) (ne_of_gt ha_pos), Real.log_rpow hLT]
        have hlog_2LT : Real.log (2 * LT / ε) = Real.log (2 / ε) + Real.log LT := by
          rw [show 2 * LT / ε = (2 / ε) * LT by ring,
            Real.log_mul (by positivity) (ne_of_gt hLT)]
        have h6 : 6 / (M + 2) < η₀ := by
          have h1 : 6 / (M + 2) ≤ 6 / Mlo :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hM.1])
          have h2 : 6 / Mlo < η₀ := by
            rw [div_lt_iff₀ (by linarith)]
            have := (div_lt_iff₀ hη₀_pos).mp (by linarith : 100 / η₀ < Mlo)
            linarith
          linarith
        have hη_le : η₀ ≤ (3 / 2) * Real.log (1 + δ') := min_le_right _ _
        linarith
      have hmono_left : StrictMonoOn (fun M ↦ Real.log (omegaParam LT ε M)) (Icc 1 Mlo) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 1 Mlo) ?_ ?_
        · intro M hM
          exact (hasDerivAt_log_omegaParam hLT hε
            (by linarith [hM.1])).continuousAt.continuousWithinAt
        · intro M hM
          rw [interior_Icc] at hM
          rw [(hasDerivAt_log_omegaParam hLT hε (by linarith [hM.1])).deriv]
          exact hpos_left M ⟨le_of_lt hM.1, le_of_lt hM.2⟩
      have hanti_right : StrictAntiOn (fun M ↦ Real.log (omegaParam LT ε M))
          (Icc Mhi (mMax LT ε)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc Mhi (mMax LT ε)) ?_ ?_
        · intro M hM
          exact (hasDerivAt_log_omegaParam hLT hε
            (by linarith [hM.1])).continuousAt.continuousWithinAt
        · intro M hM
          rw [interior_Icc] at hM
          rw [(hasDerivAt_log_omegaParam hLT hε (by linarith [hM.1])).deriv]
          exact hneg_right M ⟨le_of_lt hM.1, le_of_lt hM.2⟩
      have hMstar_ge : Mlo ≤ Mstar LT := by
        by_contra hlt; push Not at hlt
        have h1 := hmono_left ⟨hMstar_Icc.1, le_of_lt hlt⟩ ⟨by linarith, le_rfl⟩ hlt
        have h2 := hMstar_max_logω Mlo ⟨by linarith, le_of_lt (lt_trans hMlo_lt_hi hMhi_lt)⟩
        linarith
      have hMstar_le : Mstar LT ≤ Mhi := by
        by_contra hgt; push Not at hgt
        have h1 := hanti_right ⟨le_rfl, le_of_lt hMhi_lt⟩ ⟨le_of_lt hgt, hMstar_Icc.2⟩ hgt
        have h2 := hMstar_max_logω Mhi ⟨by linarith, le_of_lt hMhi_lt⟩
        linarith
      have hpos_den : 0 < a * LT ^ (2 / 3 : ℝ) := mul_pos ha_pos (Real.rpow_pos_of_pos hLT _)
      rw [Real.dist_eq, abs_lt]
      have hlo' : 1 - δ' ≤ Mstar LT / (a * LT ^ (2 / 3 : ℝ)) := by
        rw [le_div_iff₀ hpos_den]; simpa only [Mlo, mul_assoc] using hMstar_ge
      have hhi' : Mstar LT / (a * LT ^ (2 / 3 : ℝ)) ≤ 1 + δ' := by
        rw [div_le_iff₀ hpos_den]; simpa only [Mhi, mul_assoc] using hMstar_le
      have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      constructor <;> linarith
    exact Filter.eventually_atTop.mp hev_all
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
    exact ne_of_gt (mul_pos ha_pos (Real.rpow_pos_of_pos hLT _))

/-- Exact asymptotic scaling of every `η = 1` global minimizer on `[1, mMax LT ε]` as `Λ T → ∞`
(`main.tex:834-844`):
- `M* ~ a · (Λ T)^{2/3}` with `a = (2 e^{3/2} / (ε √(2π)))^{2/3}`,
- `N(M*) ~ b · (Λ T)^{1/3}` with `b = (2 / W₀(1/e)) / a`,
- `C*(1, Λ T) = N(M*) M* ~ (2 / W₀(1/e)) · Λ T` (linear in `Λ T`, whereas for every fixed
  `η > 1`, `C*(η, Λ T) ~ 2 (Λ T)² / ε` is quadratic, showing the limits `η → 1⁺` and `Λ T → ∞`
  do not commute). -/
theorem eta_one_interior_optimum_scaling {ε : ℝ} (hε : 0 < ε) (hε_ub : ε < 2 * Real.exp 2)
    (Mstar : ℝ → ℝ)
    (hmin : ∀ᶠ LT : ℝ in atTop,
      Mstar LT ∈ Icc 1 (mMax LT ε) ∧
      IsMinOn (fun M ↦ totalCost 1 (segmentsN LT ε M) M) (Icc 1 (mMax LT ε)) (Mstar LT)) :
    let a : ℝ := (2 * Real.exp (3 / 2) / (ε * Real.sqrt (2 * Real.pi))) ^ (2 / 3 : ℝ)
    let b : ℝ := (2 / lambertW0 (Real.exp (-1))) / a
    Mstar ~[atTop] (fun LT : ℝ ↦ a * LT ^ (2 / 3 : ℝ)) ∧
    (fun LT : ℝ ↦ segmentsN LT ε (Mstar LT)) ~[atTop] (fun LT : ℝ ↦ b * LT ^ (1 / 3 : ℝ)) ∧
    (fun LT : ℝ ↦ totalCost 1 (segmentsN LT ε (Mstar LT)) (Mstar LT)) ~[atTop]
      (fun LT : ℝ ↦ (2 / lambertW0 (Real.exp (-1))) * LT) := by
  intro a b
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hMstar_equiv : Mstar ~[atTop] (fun LT : ℝ ↦ a * LT ^ (2 / 3 : ℝ)) :=
    eta_one_Mstar_isEquivalent hε hε_ub Mstar hmin
  have hMstar_atTop : Tendsto Mstar atTop atTop := by
    have hr := (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      exact ne_of_gt (mul_pos ha_pos (Real.rpow_pos_of_pos hLT _)))).mp hMstar_equiv
    have hpow : Tendsto (fun LT : ℝ ↦ (1 / 2) * (a * LT ^ (2 / 3 : ℝ))) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop ha_pos).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hpow
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with LT hgt hLT
    exact le_of_lt ((lt_div_iff₀ (mul_pos ha_pos (Real.rpow_pos_of_pos hLT _))).mp hgt)
  have hω_lim : Tendsto (fun LT : ℝ ↦ omegaParam LT ε (Mstar LT)) atTop (𝓝 (Real.exp (-1))) := by
    have h1 := (tendsto_omegaParam_atTop zero_lt_one hε).comp hMstar_atTop
    have hlog1 : Tendsto (fun LT : ℝ ↦ Real.log (omegaParam 1 ε (Mstar LT))) atTop (𝓝 (-1)) := by
      have h := (Real.continuousAt_log (ne_of_gt (Real.exp_pos (-1)))).tendsto.comp h1
      rw [Real.log_exp] at h; exact h
    have hlogLT_div : Tendsto (fun LT : ℝ ↦ Real.log LT / Mstar LT) atTop (𝓝 0) := by
      have h0 : Tendsto (fun LT : ℝ ↦ Real.log LT / (a * LT ^ (2 / 3 : ℝ))) atTop (𝓝 0) := by
        have h := (tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).div_const a
        rw [zero_div] at h
        exact h.congr fun LT ↦ by ring
      have hr := (isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
        exact ne_of_gt (mul_pos ha_pos (Real.rpow_pos_of_pos hLT _)))).mp hMstar_equiv
      have h := h0.div hr one_ne_zero
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hMstar_atTop.eventually (eventually_gt_atTop 0)] with LT hLT hM
      simp only [Pi.div_apply]
      have h1' : a * LT ^ (2 / 3 : ℝ) ≠ 0 :=
        ne_of_gt (mul_pos ha_pos (Real.rpow_pos_of_pos hLT _))
      have h2' : Mstar LT ≠ 0 := ne_of_gt hM
      field_simp
    have hsub := hlog1.sub hlogLT_div
    rw [sub_zero] at hsub
    have hexp := (Real.continuous_exp.tendsto (-1)).comp hsub
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hMstar_atTop.eventually (eventually_gt_atTop 0)] with LT hLT hM
    simp only [Function.comp_def]
    rw [Real.exp_sub, Real.exp_log (omegaParam_pos zero_lt_one hε hM),
      omegaParam_eq_div_rpow hLT hε hM, Real.rpow_def_of_pos hLT,
      show Real.log LT * (1 / Mstar LT) = Real.log LT / Mstar LT by ring]
  have hC_equiv : (fun LT : ℝ ↦ totalCost 1 (segmentsN LT ε (Mstar LT)) (Mstar LT)) ~[atTop]
      (fun LT : ℝ ↦ (2 / lambertW0 (Real.exp (-1))) * LT) := by
    rw [isEquivalent_iff_tendsto_one]
    · have hW := (continuousAt_lambertW0 (Real.exp_pos (-1))).tendsto.comp hω_lim
      have hrat := (tendsto_const_nhds (x := lambertW0 (Real.exp (-1)))).div hW
        (ne_of_gt lambertW0_inv_exp_pos)
      rw [div_self (ne_of_gt lambertW0_inv_exp_pos)] at hrat
      refine hrat.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hMstar_atTop.eventually (eventually_gt_atTop 0)] with LT hLT hM
      simp only [Pi.div_apply, Function.comp_def]
      rw [totalCost_one_segmentsN (ne_of_gt hM)]
      have h1 : LT ≠ 0 := ne_of_gt hLT
      have h2 : lambertW0 (Real.exp (-1)) ≠ 0 := ne_of_gt lambertW0_inv_exp_pos
      have h3 : lambertW0 (omegaParam LT ε (Mstar LT)) ≠ 0 :=
        ne_of_gt (lambertW0_pos (omegaParam_pos hLT hε hM))
      field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      exact ne_of_gt (mul_pos (div_pos two_pos lambertW0_inv_exp_pos) hLT)
  have hN_equiv : (fun LT : ℝ ↦ segmentsN LT ε (Mstar LT)) ~[atTop]
      (fun LT : ℝ ↦ b * LT ^ (1 / 3 : ℝ)) := by
    have hdiv := hC_equiv.div hMstar_equiv
    refine (hdiv.congr_left ?_).congr_right ?_
    · filter_upwards [hMstar_atTop.eventually (eventually_gt_atTop 0)] with LT hM
      simp only [Pi.div_apply]
      rw [totalCost_one_base, mul_div_cancel_right₀ _ (ne_of_gt hM)]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with LT hLT
      simp only [Pi.div_apply, b]
      have hpow : LT / LT ^ (2 / 3 : ℝ) = LT ^ (1 / 3 : ℝ) := by
        rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hLT _)), ← Real.rpow_add hLT]
        norm_num
      rw [mul_div_mul_comm, hpow]
  exact ⟨hMstar_equiv, hN_equiv, hC_equiv⟩

end

end Papers.arxiv_2608_29756
