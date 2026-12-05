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
public import Papers.arxiv_2608_29756.Optimization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Accuracy Asymptotic Scaling of Optimal PRHS Cost (`ε → 0⁺`, Appendix C.4)

This file formalizes the upper endpoint function `mMax` and the high-accuracy limit `ε → 0⁺`
at fixed `Λ T > 0` from Appendix C (`main.tex:765-792`) of *Pathwise Random Hamiltonian Simulation*
(`arXiv:2608.29756`):

- `mMax`: the unique `M_max(Λ T, ε) ≥ 1` solving `N(M_max) = 1` when `0 < Λ T`,
  `0 < ε < 2 e²`, and `1 ≤ N(1)`.
- `mMax_add_one_isEquivalent_atZero` (`eq:Mmaxasym`):
  `M_max + 1 ~ log(1/ε) / W₀(log(1/ε) / (2 Λ T e))`.
- `eps_to_zero_unique_minimizer` (`eq:eps0result`): for every `η ≥ 1`, eventually as `ε → 0⁺`,
  `M* = M_max` and `N* = 1` uniquely minimizes `C(N(M), M)` on `[1, M_max]`.
- `log_totalCost_opt_isEquivalent_atZero` (`eq:eps0scaling`),
  `totalCost_opt_subpolynomial_atZero`, `totalCost_opt_superpolylog_atZero`: for `η > 1`,
  `log C* ~ (log η) · log(1/ε) / W₀(log(1/ε) / (2 Λ T e))`, growing slower than any fixed
  power `(1/ε)^α` and faster than any fixed power `(log(1/ε))^k`.

## Main definitions

- `Papers.arxiv_2608_29756.mMax`: the unique `M_max(Λ T, ε) ≥ 1` solving `N(M_max) = 1`.

## Main results

- `Papers.arxiv_2608_29756.mMax_add_one_isEquivalent_atZero`: Eq. `eq:Mmaxasym`.
- `Papers.arxiv_2608_29756.eps_to_zero_unique_minimizer`: Eq. `eq:eps0result`.
- `Papers.arxiv_2608_29756.log_totalCost_opt_isEquivalent_atZero`: Eq. `eq:eps0scaling`.
- `Papers.arxiv_2608_29756.totalCost_opt_subpolynomial_atZero`: sub-polynomial scaling in `1/ε`.
- `Papers.arxiv_2608_29756.totalCost_opt_superpolylog_atZero`: super-polylogarithmic scaling.
-/

namespace Papers.arxiv_2608_29756

open Asymptotics Filter Real Set
open scoped Topology

public section

/-! ### The Upper Endpoint Function `mMax` -/

/-- The unique maximal feasible order `M_max(Λ T, ε) ≥ 1` solving `segmentsN LT ε M_max = 1`
(`main.tex:718-722`), defined as `0` outside the feasible parameter domain. -/
noncomputable def mMax (LT ε : ℝ) : ℝ :=
  if h : 0 < LT ∧ 0 < ε ∧ ε < 2 * Real.exp 2 ∧ 1 ≤ segmentsN LT ε 1 then
    Classical.choose (existsUnique_Mmax h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Specification of `mMax LT ε` on the feasible parameter domain: `1 ≤ mMax LT ε` and
`segmentsN LT ε (mMax LT ε) = 1`. -/
theorem mMax_spec {LT ε : ℝ} (hLT : 0 < LT) (hε : 0 < ε) (hε_ub : ε < 2 * Real.exp 2)
    (hN1 : 1 ≤ segmentsN LT ε 1) :
    1 ≤ mMax LT ε ∧ segmentsN LT ε (mMax LT ε) = 1 := by
  have h : 0 < LT ∧ 0 < ε ∧ ε < 2 * Real.exp 2 ∧ 1 ≤ segmentsN LT ε 1 :=
    ⟨hLT, hε, hε_ub, hN1⟩
  simp only [mMax, h]
  exact (Classical.choose_spec (existsUnique_Mmax hLT hε hε_ub hN1)).1

/-- Uniqueness characterization of `mMax LT ε`. -/
theorem mMax_eq_of_segmentsN_eq_one {LT ε M : ℝ} (hLT : 0 < LT) (hε : 0 < ε)
    (hε_ub : ε < 2 * Real.exp 2) (hN1 : 1 ≤ segmentsN LT ε 1) (hM : 1 ≤ M)
    (hNM : segmentsN LT ε M = 1) :
    M = mMax LT ε :=
  (existsUnique_Mmax hLT hε hε_ub hN1).unique ⟨hM, hNM⟩ (mMax_spec hLT hε hε_ub hN1)

/-! ### High-Accuracy Limit `ε → 0⁺` at Fixed `Λ T > 0` (`main.tex:765-792`) -/

/-- For fixed `Λ T > 0`, `N(1) → ∞` as `ε → 0⁺`. -/
theorem tendsto_segmentsN_one_atZero {LT : ℝ} (hLT : 0 < LT) :
    Tendsto (fun ε : ℝ ↦ segmentsN LT ε 1) (𝓝[>] 0) atTop := by
  have hdiv0 : Tendsto (fun ε : ℝ ↦ ε / LT) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ε : ℝ ↦ ε / LT) 0 :=
        (continuous_id.div_const LT).continuousAt
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_div] at ht
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos hε hLT
  have hW0 : Tendsto (fun ε : ℝ ↦ lambertW0 (ε / LT)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto lambertW0 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Tendsto lambertW0 (𝓝[≥] (0 : ℝ)) (𝓝 (lambertW0 0)) :=
          continuousOn_lambertW0.continuousWithinAt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        rw [lambertW0_zero] at h
        exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      exact hc.comp hdiv0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact lambertW0_pos (div_pos hε hLT)
  have hinv := (tendsto_inv_nhdsGT_zero.comp hW0).const_mul_atTop (by linarith : (0 : ℝ) < 2 * LT)
  refine hinv.congr fun ε ↦ ?_
  simp only [Function.comp_def]
  rw [segmentsN_one, ← div_eq_mul_inv]

/-- Eventually as `ε → 0⁺`, `ε < 2 e²` and `1 ≤ N(1)`. -/
private lemma eventually_feasible_atZero {LT : ℝ} (hLT : 0 < LT) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 2 * Real.exp 2 ∧ 1 ≤ segmentsN LT ε 1 := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 2 * Real.exp 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 ≤ segmentsN LT ε 1 :=
    (tendsto_segmentsN_one_atZero hLT).eventually (eventually_ge_atTop 1)
  filter_upwards [h1, h2, h3] with ε hε1 hε2 hε3 using ⟨hε1, hε2, hε3⟩

/-- For fixed `Λ T > 0`, `mMax LT ε → ∞` as `ε → 0⁺`. -/
theorem tendsto_mMax_atZero {LT : ℝ} (hLT : 0 < LT) :
    Tendsto (fun ε : ℝ ↦ mMax LT ε) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  set B' := max B 1
  have hB' : 1 ≤ B' := le_max_right B 1
  have hacc_pos : 0 < accRHS LT 1 B' := accRHS_pos hLT zero_lt_one (by linarith)
  filter_upwards [eventually_feasible_atZero hLT,
    nhdsWithin_le_nhds (Iio_mem_nhds hacc_pos)] with ε hfeas hε_lt
  obtain ⟨hε_pos, hε_ub, hN1⟩ := hfeas
  have hspec := mMax_spec hLT hε_pos hε_ub hN1
  have hNB'_ge : 1 ≤ segmentsN LT ε B' := by
    by_contra hlt; push Not at hlt
    have h := (strictAntiOn_accRHS_N hLT (by linarith : 0 < B')).antitoneOn
      (segmentsN_pos hLT hε_pos (by linarith)) zero_lt_one (le_of_lt hlt)
    rw [accRHS_segmentsN hLT hε_pos (by linarith)] at h
    linarith [mem_Iio.mp hε_lt]
  have hle : B' ≤ mMax LT ε :=
    ((feasibleM_eq_Icc_and_strictAntiOn hLT hε_pos hε_ub hspec.1 hspec.2).1 B' hB').mp hNB'_ge
  exact le_trans (le_max_left B 1) hle

/-- **Asymptotic `M_max` (`eq:Mmaxasym`, `main.tex:782`)**: at fixed `Λ T > 0`, as `ε → 0⁺`,
`M_max + 1 ~ log (1 / ε) / W₀(log (1 / ε) / (2 Λ T e))`. -/
theorem mMax_add_one_isEquivalent_atZero {LT : ℝ} (hLT : 0 < LT) :
    (fun ε : ℝ ↦ mMax LT ε + 1) ~[𝓝[>] 0]
      fun ε : ℝ ↦ Real.log (1 / ε) / lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)) := by
  set c : ℝ := 2 * LT * Real.exp 1
  have hc_pos : 0 < c := by positivity
  have hlog1_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have hY_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε) / c) (𝓝[>] 0) atTop :=
    hlog1_atTop.atTop_div_const hc_pos
  have hx_atTop : Tendsto (fun ε : ℝ ↦ mMax LT ε + 1) (𝓝[>] 0) atTop :=
    (tendsto_mMax_atZero hLT).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hz_atTop : Tendsto (fun ε : ℝ ↦ (mMax LT ε + 1) / c) (𝓝[>] 0) atTop :=
    hx_atTop.atTop_div_const hc_pos
  -- Step 1: `log (1 / ε) / ((M_max + 1) * log ((M_max + 1) / c)) → 1`
  have hstirling_ratio : Tendsto (fun ε : ℝ ↦
      Real.log (1 / ε) / ((mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c))) (𝓝[>] 0) (𝓝 1) := by
    have hlogx_div_x : Tendsto (fun ε : ℝ ↦
        Real.log (mMax LT ε + 2) / (mMax LT ε + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.log (t + 1) / t) atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have h2 : Tendsto (fun t : ℝ ↦ (t + 1) / t) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)
          rw [add_zero] at h
          refine h.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          simp only [id_eq]
          have ht0 : t ≠ 0 := ne_of_gt ht; field_simp
        have hm := h1.mul h2
        rw [zero_mul] at hm
        refine hm.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have ht1 : t + 1 ≠ 0 := by linarith
        simp only [Function.comp_def, id_eq, pow_one, one_mul, add_zero]
        field_simp
      refine (h0.comp hx_atTop).congr fun ε ↦ ?_
      simp only [Function.comp_def]; ring_nf
    have hlogz_atTop : Tendsto (fun ε : ℝ ↦ Real.log ((mMax LT ε + 1) / c)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hz_atTop
    have hrem : Tendsto (fun ε : ℝ ↦
        (Real.log (1 / ε) - (mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c)) /
          ((mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c))) (𝓝[>] 0) (𝓝 0) := by
      have hdom : Tendsto (fun ε : ℝ ↦
          2 * (Real.log (mMax LT ε + 2) / (mMax LT ε + 1)) +
            (|Real.log (2 * Real.pi) / 2| + 2 * LT + 4) / (mMax LT ε + 1)) (𝓝[>] 0) (𝓝 0) := by
        have ht1 := hlogx_div_x.const_mul 2
        have ht2 : Tendsto (fun ε : ℝ ↦
            (|Real.log (2 * Real.pi) / 2| + 2 * LT + 4) / (mMax LT ε + 1)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.div_atTop hx_atTop
        simpa using ht1.add ht2
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_feasible_atZero hLT,
        hx_atTop.eventually (eventually_gt_atTop (max (Real.exp 1 * c) 2))] with ε hfeas hx_big
      obtain ⟨hε_pos, hε_ub, hN1⟩ := hfeas
      obtain ⟨hM1, hNM⟩ := mMax_spec hLT hε_pos hε_ub hN1
      set x := mMax LT ε + 1
      have hx_gt2 : 2 < x := lt_of_le_of_lt (le_max_right _ _) hx_big
      have hx_gtc : Real.exp 1 * c < x := lt_of_le_of_lt (le_max_left _ _) hx_big
      have hx_pos : 0 < x := by linarith
      have hx1_pos : 0 < x + 1 := by linarith
      have hlogz_ge1 : 1 ≤ Real.log (x / c) := by
        have h1 : Real.exp 1 ≤ x / c := by rw [le_div_iff₀ hc_pos]; linarith
        have := Real.log_le_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at this
      have hlogz_pos : 0 < Real.log (x / c) := by linarith
      have hMmax_eq := (segmentsN_eq_one_iff_Mmaxeq hLT hε_pos (by linarith)).mp hNM
      have hlog_eq : Real.log (1 / ε) =
          Real.log (Real.Gamma (x + 1)) - x * Real.log (2 * LT) - 2 * LT := by
        have hG : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1_pos
        have hlog := congrArg Real.log hMmax_eq
        rw [show mMax LT ε + 1 = x from rfl, show mMax LT ε + 2 = x + 1 by ring] at hlog
        rw [Real.log_div (by positivity) (ne_of_gt hG),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (by linarith) x))
            (ne_of_gt (Real.exp_pos _)),
          Real.log_rpow (by linarith), Real.log_exp] at hlog
        rw [Real.log_div one_ne_zero (ne_of_gt hε_pos), Real.log_one, zero_sub, ← hlog]
        ring
      have hst := abs_log_Gamma_sub_stirling_le_real hx1_pos
      have hlog_c : Real.log (x / c) = Real.log x - Real.log (2 * LT) - 1 := by
        simp only [c]
        rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hc_pos),
          Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
        ring
      have hlog_diff : 0 ≤ x * Real.log ((x + 1) / x) ∧ x * Real.log ((x + 1) / x) ≤ 1 := by
        constructor
        · exact mul_nonneg (le_of_lt hx_pos) (Real.log_nonneg (by rw [one_le_div hx_pos]; linarith))
        · calc
            x * Real.log ((x + 1) / x) ≤ x * ((x + 1) / x - 1) :=
                mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
                  (le_of_lt hx_pos)
            _ = 1 := by field_simp; ring
      have hnum_eq :
          Real.log (1 / ε) - x * Real.log (x / c) =
          (Real.log (Real.Gamma (x + 1)) -
            ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2)) +
          x * Real.log ((x + 1) / x) + (1 / 2) * Real.log (x + 1) - 1 +
          Real.log (2 * Real.pi) / 2 - 2 * LT := by
        rw [hlog_eq, hlog_c, Real.log_div (ne_of_gt hx1_pos) (ne_of_gt hx_pos)]
        ring
      have habs_num : |Real.log (1 / ε) - x * Real.log (x / c)| ≤
          2 * Real.log (x + 1) + (|Real.log (2 * Real.pi) / 2| + 2 * LT + 4) := by
        rw [hnum_eq]
        have hlogx1_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        have h2div : 2 / (x + 1) ≤ 1 := by rw [div_le_one hx1_pos]; linarith
        have hst' : |Real.log (Real.Gamma (x + 1)) -
            ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2)| ≤ 1 :=
          le_trans hst h2div
        have hab1 := abs_add_le
          ((Real.log (Real.Gamma (x + 1)) -
            ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2)) +
            x * Real.log ((x + 1) / x) + (1 / 2) * Real.log (x + 1) - 1)
          (Real.log (2 * Real.pi) / 2 - 2 * LT)
        have hab2 := abs_sub
          ((Real.log (Real.Gamma (x + 1)) -
            ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2)) +
            x * Real.log ((x + 1) / x) + (1 / 2) * Real.log (x + 1)) 1
        have hab3 := abs_add_le
          ((Real.log (Real.Gamma (x + 1)) -
            ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2)) +
            x * Real.log ((x + 1) / x)) ((1 / 2) * Real.log (x + 1))
        have hab4 := abs_add_le
          (Real.log (Real.Gamma (x + 1)) -
            ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2))
          (x * Real.log ((x + 1) / x))
        have hab5 := abs_sub (Real.log (2 * Real.pi) / 2) (2 * LT)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hab2
        rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * Real.log (x + 1))] at hab3
        rw [abs_of_nonneg hlog_diff.1] at hab4
        rw [abs_of_nonneg (by linarith : 0 ≤ 2 * LT)] at hab5
        rw [← add_sub_assoc] at hab1
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx_pos hlogz_pos)]
      have hmx : mMax LT ε + 2 = x + 1 := by simp only [x]; ring
      rw [hmx]
      calc
        |Real.log (1 / ε) - x * Real.log (x / c)| / (x * Real.log (x / c))
          ≤ |Real.log (1 / ε) - x * Real.log (x / c)| / x :=
            div_le_div_of_nonneg_left (abs_nonneg _) hx_pos (by nlinarith)
        _ ≤ (2 * Real.log (x + 1) + (|Real.log (2 * Real.pi) / 2| + 2 * LT + 4)) / x :=
            div_le_div_of_nonneg_right habs_num (le_of_lt hx_pos)
        _ = 2 * (Real.log (x + 1) / x) + (|Real.log (2 * Real.pi) / 2| + 2 * LT + 4) / x := by
            ring
    have h1 := hrem.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hx_atTop.eventually (eventually_gt_atTop (2 * c))] with ε hx_big
    have hx_pos : 0 < mMax LT ε + 1 := by linarith
    have hlogz_pos : 0 < Real.log ((mMax LT ε + 1) / c) :=
      Real.log_pos (by rw [one_lt_div hc_pos]; linarith)
    have hne : (mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c) ≠ 0 :=
      ne_of_gt (mul_pos hx_pos hlogz_pos)
    field_simp; ring
  -- Step 2: `lambertW0 Y / log z → 1` since `W₀(Y) ~ log Y` and `Y ~ z * log z`
  have hW_div_logY : Tendsto (fun ε : ℝ ↦
      lambertW0 (Real.log (1 / ε) / c) / Real.log (Real.log (1 / ε) / c)) (𝓝[>] 0) (𝓝 1) := by
    have h := (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      exact ne_of_gt (Real.log_pos hy))).mp lambertW0_isEquivalent_log_atTop
    exact h.comp hY_atTop
  have hlogY_div_logz : Tendsto (fun ε : ℝ ↦
      Real.log (Real.log (1 / ε) / c) / Real.log ((mMax LT ε + 1) / c)) (𝓝[>] 0) (𝓝 1) := by
    have hlog_ratio : Tendsto (fun ε : ℝ ↦
        Real.log (Real.log (1 / ε) / ((mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c))))
        (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hstirling_ratio
      rw [Real.log_one] at h; exact h
    have hlogz_atTop : Tendsto (fun ε : ℝ ↦ Real.log ((mMax LT ε + 1) / c)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hz_atTop
    have ht1 : Tendsto (fun ε : ℝ ↦
        Real.log (Real.log ((mMax LT ε + 1) / c)) / Real.log ((mMax LT ε + 1) / c))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun u ↦ by simp
      exact h0.comp hlogz_atTop
    have ht2 : Tendsto (fun ε : ℝ ↦
        Real.log (Real.log (1 / ε) / ((mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c))) /
          Real.log ((mMax LT ε + 1) / c)) (𝓝[>] 0) (𝓝 0) :=
      hlog_ratio.div_atTop hlogz_atTop
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add ht1).add ht2
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0),
      hx_atTop.eventually (eventually_gt_atTop (2 * c))] with ε hl1 hx_big
    have hz_gt2 : 2 < (mMax LT ε + 1) / c := by rw [lt_div_iff₀ hc_pos]; linarith
    have hz_pos : 0 < (mMax LT ε + 1) / c := by linarith
    have hlogz_pos : 0 < Real.log ((mMax LT ε + 1) / c) := Real.log_pos (by linarith)
    have hquot : Real.log (1 / ε) / c =
        ((mMax LT ε + 1) / c) * Real.log ((mMax LT ε + 1) / c) *
          (Real.log (1 / ε) / ((mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c))) := by
      have h1 : mMax LT ε + 1 ≠ 0 := by linarith
      have h2 : Real.log ((mMax LT ε + 1) / c) ≠ 0 := ne_of_gt hlogz_pos
      have h3 : c ≠ 0 := ne_of_gt hc_pos
      field_simp
    have hrat_pos : 0 < Real.log (1 / ε) / ((mMax LT ε + 1) * Real.log ((mMax LT ε + 1) / c)) :=
      div_pos hl1 (mul_pos (by linarith) hlogz_pos)
    conv_rhs => rw [hquot]
    rw [Real.log_mul (ne_of_gt (mul_pos hz_pos hlogz_pos)) (ne_of_gt hrat_pos),
      Real.log_mul (ne_of_gt hz_pos) (ne_of_gt hlogz_pos)]
    have h2 : Real.log ((mMax LT ε + 1) / c) ≠ 0 := ne_of_gt hlogz_pos
    field_simp
  -- Step 3: combine `(x / (log(1/ε) / W₀(Y))) = (W₀(Y)/log Y) * (log Y/log z) / (log(1/ε)/(x log
  -- z)) → 1`
  rw [isEquivalent_iff_tendsto_one]
  · have hcomb := (hW_div_logY.mul hlogY_div_logz).div hstirling_ratio one_ne_zero
    simp only [mul_one, div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hY_atTop.eventually (eventually_gt_atTop 1),
      hx_atTop.eventually (eventually_gt_atTop (2 * c))] with ε hY1 hx_big
    have hY_pos : 0 < Real.log (1 / ε) / c := by linarith
    have hl1_pos : 0 < Real.log (1 / ε) := by
      have := (lt_div_iff₀ hc_pos).mp hY_pos; linarith
    have hlogY_ne : Real.log (Real.log (1 / ε) / c) ≠ 0 := ne_of_gt (Real.log_pos hY1)
    have hlogz_ne : Real.log ((mMax LT ε + 1) / c) ≠ 0 :=
      ne_of_gt (Real.log_pos (by rw [one_lt_div hc_pos]; linarith))
    have hW_ne : lambertW0 (Real.log (1 / ε) / c) ≠ 0 := ne_of_gt (lambertW0_pos hY_pos)
    have hx_ne : mMax LT ε + 1 ≠ 0 := by linarith
    have hl1_ne : Real.log (1 / ε) ≠ 0 := ne_of_gt hl1_pos
    simp only [Pi.div_apply]
    field_simp
  · filter_upwards [hY_atTop.eventually (eventually_gt_atTop 0)] with ε hY_pos
    have hl1_pos : 0 < Real.log (1 / ε) := by
      have := (lt_div_iff₀ hc_pos).mp hY_pos; linarith
    exact ne_of_gt (div_pos hl1_pos (lambertW0_pos hY_pos))

/-- **High-accuracy unique optimum (`eq:eps0result`, `main.tex:775-778`)**: for fixed `Λ T > 0`
and `η ≥ 1`, eventually as `ε → 0⁺`, `M* = mMax LT ε` (`N* = 1`) is the unique strict global
minimizer of `M ↦ C(N(M), M)` on `[1, mMax LT ε]`. -/
theorem eps_to_zero_unique_minimizer {LT η : ℝ} (hLT : 0 < LT) (hη : 1 ≤ η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 ≤ mMax LT ε ∧
      ∀ M ∈ Ico 1 (mMax LT ε),
        totalCost η 1 (mMax LT ε) < totalCost η (segmentsN LT ε M) M := by
  set M₀ : ℝ := max 3 (2 * LT * Real.exp (2 + 2 * LT) + 2)
  have hM₀_ge3 : 3 ≤ M₀ := le_max_left _ _
  have hM₀_ge1 : 1 ≤ M₀ := by linarith
  have hM₀_pos : 0 < M₀ := by linarith
  have hM₀_exp : 2 * LT * Real.exp (2 + 2 * LT) < M₀ + 1 := by
    have h := le_max_right (3 : ℝ) (2 * LT * Real.exp (2 + 2 * LT) + 2)
    linarith
  -- Upper bound on `log C(1, Mmax)`: `mMax / log(1/ε) → 0`
  have hlog1_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun ε ↦ (one_div ε).symm)
  have hmMax_div_log : Tendsto (fun ε : ℝ ↦ mMax LT ε / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc_pos : (0 : ℝ) < 2 * LT * Real.exp 1 := by positivity
    have hW_atTop : Tendsto (fun ε : ℝ ↦ lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)))
        (𝓝[>] 0) atTop :=
      tendsto_lambertW0_atTop.comp (hlog1_atTop.atTop_div_const hc_pos)
    have hrat := (isEquivalent_iff_tendsto_one (by
      filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hl1
      exact ne_of_gt (div_pos hl1 (lambertW0_pos (div_pos hl1 hc_pos))))).mp
      (mMax_add_one_isEquivalent_atZero hLT)
    have h1 := hrat.div_atTop hW_atTop
    have h2 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog1_atTop
    have hdiff := h1.sub h2
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hl1
    simp only [Pi.div_apply]
    have hW_ne : lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)) ≠ 0 :=
      ne_of_gt (lambertW0_pos (div_pos hl1 hc_pos))
    have hl1_ne : Real.log (1 / ε) ≠ 0 := ne_of_gt hl1
    field_simp; ring
  -- Hence `log C(1, Mmax) / log(1/ε) → 0`
  have hlogC_div : Tendsto (fun ε : ℝ ↦
      Real.log (totalCost η 1 (mMax LT ε)) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun ε : ℝ ↦
        (1 + Real.log η) * (mMax LT ε / Real.log (1 / ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hmMax_div_log.const_mul (1 + Real.log η)
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards [eventually_feasible_atZero hLT,
        hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hfeas hl1
      obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
      have hC1 : 1 ≤ totalCost η 1 (mMax LT ε) := by
        rw [totalCost_one_left]
        have h1 : 1 ≤ η ^ (mMax LT ε - 1) := Real.one_le_rpow hη (by linarith)
        nlinarith
      exact div_nonneg (Real.log_nonneg hC1) (le_of_lt hl1)
    · filter_upwards [eventually_feasible_atZero hLT,
        hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hfeas hl1
      obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
      have hlogM_le : Real.log (mMax LT ε) ≤ mMax LT ε :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have hClog : Real.log (totalCost η 1 (mMax LT ε)) ≤ (1 + Real.log η) * mMax LT ε := by
        rw [log_totalCost_one_left (by linarith) (by linarith)]
        have hlogη_nn : 0 ≤ Real.log η := Real.log_nonneg hη
        nlinarith
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hClog (le_of_lt hl1)
  -- Lower bound on `log N(M₀)`: `log N(M₀) ≥ (1 / M₀) * log (1 / ε) + const`
  set c₀ : ℝ := ((2 * LT) ^ (M₀ + 1) / Real.Gamma (M₀ + 2)) ^ (1 / M₀)
  have hG0 : 0 < Real.Gamma (M₀ + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hev_log : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Real.log (totalCost η 1 (mMax LT ε)) < (1 / M₀) * Real.log (1 / ε) + Real.log c₀ := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Real.log (totalCost η 1 (mMax LT ε)) / Real.log (1 / ε) < 1 / (2 * M₀) :=
      hlogC_div.eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        max (2 * M₀ * |Real.log c₀| + 1) 1 < Real.log (1 / ε) :=
      hlog1_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [h1, h2] with ε hlt1 hlt2
    have hl1_pos : 0 < Real.log (1 / ε) :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_of_lt hlt2))
    have hl1_big : 2 * M₀ * |Real.log c₀| + 1 < Real.log (1 / ε) :=
      lt_of_le_of_lt (le_max_left _ _) hlt2
    have hC_lt := (div_lt_iff₀ hl1_pos).mp hlt1
    have h2M₀_pos : 0 < 2 * M₀ := by positivity
    have hgap : |Real.log c₀| < Real.log (1 / ε) / (2 * M₀) := by
      rw [lt_div_iff₀ h2M₀_pos]; linarith
    have hneg_le : -Real.log c₀ ≤ |Real.log c₀| := neg_le_abs _
    have hhalf : 1 / (2 * M₀) * Real.log (1 / ε) + Real.log (1 / ε) / (2 * M₀) =
        (1 / M₀) * Real.log (1 / ε) := by ring
    linarith
  filter_upwards [eventually_feasible_atZero hLT,
    (tendsto_mMax_atZero hLT).eventually (eventually_gt_atTop M₀), hev_log] with
    ε hfeas hM_gt hlog_cmp
  obtain ⟨hε_pos, hε_ub, hN1⟩ := hfeas
  obtain ⟨hMmax_ge1, hNMmax⟩ := mMax_spec hLT hε_pos hε_ub hN1
  refine ⟨hMmax_ge1, ?_⟩
  obtain ⟨hfeas_iff, hanti⟩ :=
    feasibleM_eq_Icc_and_strictAntiOn hLT hε_pos hε_ub hMmax_ge1 hNMmax
  -- On `[M₀, mMax LT ε]`, `d/dM log C < 0`, so `C` is strictly decreasing
  have hlogC_anti : StrictAntiOn (fun M ↦ Real.log (totalCost η (segmentsN LT ε M) M))
      (Icc M₀ (mMax LT ε)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc M₀ (mMax LT ε)) ?_ ?_
    · intro M hM
      have hM_pos : 0 < M := by linarith [hM.1]
      exact (hasDerivAt_log_totalCost_segmentsN hLT hε_pos (by linarith)
        hM_pos).continuousAt.continuousWithinAt
    · intro M hM
      rw [interior_Icc] at hM
      have hM_ge3 : 3 ≤ M := by linarith [hM.1]
      have hM_pos : 0 < M := by linarith
      have hNM_ge1 : 1 ≤ segmentsN LT ε M := (hfeas_iff M (by linarith)).mpr (le_of_lt hM.2)
      set N := segmentsN LT ε M
      set u := 2 * LT / N
      have hN_pos : 0 < N := by linarith
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 2 * LT := div_le_self (by linarith) hNM_ge1
      have hlog_u_le : Real.log u - Real.digamma (M + 2) ≤ -(2 + 2 * LT) := by
        have h1 : Real.log u ≤ Real.log (2 * LT) := Real.log_le_log hu_pos hu_le
        have h2 : Real.log (M + 1) ≤ Real.digamma (M + 2) := by
          have := (Real.digamma_le_log_le (show (0 : ℝ) < M + 1 by linarith)).2
          rwa [show M + 1 + 1 = M + 2 by ring] at this
        have h3 : 2 * LT * Real.exp (2 + 2 * LT) < M + 1 := by linarith [hM.1]
        have h4 : Real.log (2 * LT) + (2 + 2 * LT) < Real.log (M + 1) := by
          have hl := Real.log_lt_log (by positivity) h3
          rwa [Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hl
        linarith
      rw [(hasDerivAt_log_totalCost_segmentsN hLT hε_pos (by linarith) hM_pos).deriv]
      have hMu_pos : 0 < M + u := by positivity
      suffices hneg : ((1 / N + (M - 1) * Real.log η) *
          (N * (Real.log u - Real.digamma (M + 2)) / (M + u)) + (1 / M + N * Real.log η)) *
          (M + u) < 0 by
        exact ((mul_neg_iff.mp hneg).resolve_left fun h ↦ by linarith).1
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
      have ht1 : 1 + u / M + (Real.log u - Real.digamma (M + 2)) < 0 := by
        have huM : u / M ≤ 2 * LT := le_trans (div_le_self (le_of_lt hu_pos) (by linarith)) hu_le
        linarith
      have ht2 : N * Real.log η * (M + u + (M - 1) * (Real.log u - Real.digamma (M + 2))) ≤ 0 := by
        have hbr : M + u + (M - 1) * (Real.log u - Real.digamma (M + 2)) ≤ 0 := by
          have hmul : (M - 1) * (Real.log u - Real.digamma (M + 2)) ≤ (M - 1) * (-(2 + 2 * LT)) :=
            mul_le_mul_of_nonneg_left hlog_u_le (by linarith)
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (le_of_lt hN_pos) (Real.log_nonneg hη)) hbr
      linarith
  intro M hM
  by_cases hge : M₀ ≤ M
  · have hlt := hlogC_anti ⟨hge, le_of_lt hM.2⟩ ⟨le_of_lt hM_gt, le_rfl⟩ hM.2
    dsimp only at hlt
    rw [hNMmax] at hlt
    exact (Real.log_lt_log_iff (totalCost_pos (by linarith) zero_lt_one (by linarith))
      (totalCost_pos (by linarith) (segmentsN_pos hLT hε_pos (by linarith [hM.1]))
        (by linarith [hM.1]))).mp hlt
  · push Not at hge
    have hNM₀_le_NM : segmentsN LT ε M₀ ≤ segmentsN LT ε M :=
      hanti.antitoneOn ⟨hM.1, le_of_lt hM.2⟩ ⟨hM₀_ge1, le_of_lt hM_gt⟩ (le_of_lt hge)
    have hNM₀_pos : 0 < segmentsN LT ε M₀ := segmentsN_pos hLT hε_pos hM₀_pos
    have hNM₀_lb : c₀ * (1 / ε) ^ (1 / M₀) ≤ segmentsN LT ε M₀ := by
      have hpow_le : (2 * LT) ^ (M₀ + 1) / (Real.Gamma (M₀ + 2) * (segmentsN LT ε M₀) ^ M₀) ≤
          ε :=
        (div_le_accRHS hLT hNM₀_pos hM₀_pos).trans_eq (accRHS_segmentsN hLT hε_pos hM₀_pos)
      have hNM₀_pow : (2 * LT) ^ (M₀ + 1) / (Real.Gamma (M₀ + 2) * ε) ≤
          (segmentsN LT ε M₀) ^ M₀ := by
        rw [div_le_iff₀ (by positivity)] at hpow_le
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hNM₀_pow (by positivity : 0 ≤ 1 / M₀)
      rw [← Real.rpow_mul (le_of_lt hNM₀_pos), mul_one_div_cancel (ne_of_gt hM₀_pos),
        Real.rpow_one] at hrpow
      have heq_lhs : ((2 * LT) ^ (M₀ + 1) / (Real.Gamma (M₀ + 2) * ε)) ^ (1 / M₀) =
          c₀ * (1 / ε) ^ (1 / M₀) := by
        simp only [c₀]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      rwa [heq_lhs] at hrpow
    have hlog_NM₀ : (1 / M₀) * Real.log (1 / ε) + Real.log c₀ ≤ Real.log (segmentsN LT ε M₀) := by
      have hl := Real.log_le_log (mul_pos hc₀_pos (Real.rpow_pos_of_pos (by positivity) _)) hNM₀_lb
      rw [Real.log_mul (ne_of_gt hc₀_pos) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)),
        Real.log_rpow (div_pos one_pos hε_pos)] at hl
      linarith
    have hNM₀_le_C : segmentsN LT ε M₀ ≤ totalCost η (segmentsN LT ε M) M :=
      le_trans hNM₀_le_NM
        (le_totalCost_of_one_le hη (segmentsN_pos hLT hε_pos (by linarith [hM.1])) hM.1)
    have hC_lt_NM₀ : totalCost η 1 (mMax LT ε) < segmentsN LT ε M₀ :=
      (Real.log_lt_log_iff (totalCost_pos (by linarith) zero_lt_one (by linarith)) hNM₀_pos).mp
        (lt_of_lt_of_le hlog_cmp hlog_NM₀)
    exact lt_of_lt_of_le hC_lt_NM₀ hNM₀_le_C

/-- **Quasi-polynomial log-cost scaling (`eq:eps0scaling`, `main.tex:787`)**: for fixed `Λ T > 0`
and `η > 1`, as `ε → 0⁺`,
`log C*(ε, Λ T) ~ (log η) · log(1/ε) / W₀(log(1/ε) / (2 Λ T e))`. -/
theorem log_totalCost_opt_isEquivalent_atZero {LT η : ℝ} (hLT : 0 < LT) (hη : 1 < η) :
    (fun ε : ℝ ↦ Real.log (totalCost η 1 (mMax LT ε))) ~[𝓝[>] 0]
      fun ε : ℝ ↦
        Real.log η * (Real.log (1 / ε) / lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1))) := by
  have hlogη_pos : 0 < Real.log η := Real.log_pos hη
  have hM_atTop := tendsto_mMax_atZero hLT
  have h1 : (fun ε : ℝ ↦ Real.log (totalCost η 1 (mMax LT ε))) ~[𝓝[>] 0]
      fun ε : ℝ ↦ Real.log η * (mMax LT ε + 1) := by
    rw [isEquivalent_iff_tendsto_one]
    · have hlogM_div : Tendsto (fun ε : ℝ ↦ Real.log (mMax LT ε) / (mMax LT ε + 1))
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.log t / (t + 1)) atTop (𝓝 0) :=
          (Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).congr fun t ↦ by simp
        exact h0.comp hM_atTop
      have h2_div : Tendsto (fun ε : ℝ ↦ (2 : ℝ) / (mMax LT ε + 1)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hM_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hlim := ((hlogM_div.div_const (Real.log η)).add
        (tendsto_const_nhds (x := (1 : ℝ)))).sub h2_div
      simp only [zero_div, zero_add, sub_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_feasible_atZero hLT] with ε hfeas
      obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
      simp only [Pi.div_apply]
      rw [log_totalCost_one_left (by linarith) (by linarith)]
      have hne1 : Real.log η ≠ 0 := ne_of_gt hlogη_pos
      have hne2 : mMax LT ε + 1 ≠ 0 := by linarith
      field_simp; ring
    · filter_upwards [eventually_feasible_atZero hLT] with ε hfeas
      obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
      exact ne_of_gt (mul_pos hlogη_pos (by linarith))
  exact h1.trans (IsEquivalent.refl.mul (mMax_add_one_isEquivalent_atZero hLT))

/-- **Sub-polynomial growth in `1 / ε` (`main.tex:790`)**: for fixed `Λ T > 0`, `η > 1`, and any
`α > 0`, `C*(ε, Λ T) / (1 / ε)^α → 0` as `ε → 0⁺`. -/
theorem totalCost_opt_subpolynomial_atZero {LT η α : ℝ} (hLT : 0 < LT) (hη : 1 < η) (hα : 0 < α) :
    Tendsto (fun ε : ℝ ↦ totalCost η 1 (mMax LT ε) / (1 / ε) ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hlog1_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun ε ↦ (one_div ε).symm)
  have hc_pos : (0 : ℝ) < 2 * LT * Real.exp 1 := by positivity
  have hW_atTop : Tendsto (fun ε : ℝ ↦ lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)))
      (𝓝[>] 0) atTop :=
    tendsto_lambertW0_atTop.comp (hlog1_atTop.atTop_div_const hc_pos)
  have hratio : Tendsto (fun ε : ℝ ↦
      Real.log (totalCost η 1 (mMax LT ε)) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    have heq := (isEquivalent_iff_tendsto_one (by
      filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hl1
      exact ne_of_gt (mul_pos (Real.log_pos hη)
        (div_pos hl1 (lambertW0_pos (div_pos hl1 hc_pos)))))).mp
      (log_totalCost_opt_isEquivalent_atZero hLT hη)
    have h := (heq.const_mul (Real.log η)).div_atTop hW_atTop
    refine h.congr' ?_
    filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hl1
    simp only [Pi.div_apply]
    have h1 : Real.log η ≠ 0 := ne_of_gt (Real.log_pos hη)
    have h2 : Real.log (1 / ε) ≠ 0 := ne_of_gt hl1
    have h3 : lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)) ≠ 0 :=
      ne_of_gt (lambertW0_pos (div_pos hl1 hc_pos))
    field_simp
  have hlog_neg : Tendsto (fun ε : ℝ ↦
      Real.log (totalCost η 1 (mMax LT ε)) - α * Real.log (1 / ε)) (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun ε : ℝ ↦
        Real.log (totalCost η 1 (mMax LT ε)) / Real.log (1 / ε) - α) (𝓝[>] 0) (𝓝 (-α)) := by
      simpa using hratio.sub_const α
    have hmul := hlog1_atTop.atTop_mul_neg (by linarith : -α < 0) h1
    refine hmul.congr' ?_
    filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hl1
    have hne : Real.log (1 / ε) ≠ 0 := ne_of_gt hl1
    field_simp
  have hexp := Real.tendsto_exp_atBot.comp hlog_neg
  refine hexp.congr' ?_
  filter_upwards [eventually_feasible_atZero hLT] with ε hfeas
  obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
  have hC_pos : 0 < totalCost η 1 (mMax LT ε) :=
    totalCost_pos (by linarith) zero_lt_one (by linarith)
  simp only [Function.comp_def]
  rw [Real.exp_sub, Real.exp_log hC_pos, Real.rpow_def_of_pos (div_pos one_pos hfeas.1), mul_comm]

/-- **Super-polylogarithmic growth in `log (1 / ε)` (`main.tex:791`)**: for fixed `Λ T > 0`,
`η > 1`, and any `k : ℕ`, `(log (1 / ε))^k / C*(ε, Λ T) → 0` as `ε → 0⁺`. -/
theorem totalCost_opt_superpolylog_atZero {LT η : ℝ} (hLT : 0 < LT) (hη : 1 < η) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε)) ^ k / totalCost η 1 (mMax LT ε)) (𝓝[>] 0) (𝓝 0) := by
  have hlog1_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun ε ↦ (one_div ε).symm)
  have hc_pos : (0 : ℝ) < 2 * LT * Real.exp 1 := by positivity
  have hY_atTop : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε) / (2 * LT * Real.exp 1)) (𝓝[>] 0) atTop :=
    hlog1_atTop.atTop_div_const hc_pos
  have hlog_div : Tendsto (fun ε : ℝ ↦
      Real.log (Real.log (1 / ε)) / Real.log (totalCost η 1 (mMax LT ε))) (𝓝[>] 0) (𝓝 0) := by
    have heq := (isEquivalent_iff_tendsto_one (by
      filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hl1
      exact ne_of_gt (mul_pos (Real.log_pos hη)
        (div_pos hl1 (lambertW0_pos (div_pos hl1 hc_pos)))))).mp
      (log_totalCost_opt_isEquivalent_atZero hLT hη)
    have hW_log : Tendsto (fun ε : ℝ ↦
        lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)) /
          Real.log (Real.log (1 / ε) / (2 * LT * Real.exp 1))) (𝓝[>] 0) (𝓝 1) := by
      have h := (isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
        exact ne_of_gt (Real.log_pos hy))).mp lambertW0_isEquivalent_log_atTop
      exact h.comp hY_atTop
    have hlog2_div : Tendsto (fun ε : ℝ ↦
        (Real.log (Real.log (1 / ε))) ^ 2 / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t) atTop (𝓝 0) :=
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).congr fun t ↦ by simp
      exact h0.comp hlog1_atTop
    have hlogY_div : Tendsto (fun ε : ℝ ↦
        Real.log (Real.log (1 / ε) / (2 * LT * Real.exp 1)) / Real.log (Real.log (1 / ε)))
        (𝓝[>] 0) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := Real.log (2 * LT * Real.exp 1)).div_atTop
          (Real.tendsto_log_atTop.comp hlog1_atTop))
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop 1)] with ε hl1
      simp only [Function.comp_def]
      rw [Real.log_div (by linarith) (ne_of_gt hc_pos)]
      have hne : Real.log (Real.log (1 / ε)) ≠ 0 := ne_of_gt (Real.log_pos hl1)
      field_simp
    have hprod :=
      (((hW_log.mul hlogY_div).mul hlog2_div).div heq one_ne_zero).div_const (Real.log η)
    simp only [mul_one, mul_zero, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [hlog1_atTop.eventually (eventually_gt_atTop (max (2 * LT * Real.exp 1 * 2) 2)),
      eventually_feasible_atZero hLT,
      (tendsto_mMax_atZero hLT).eventually (eventually_gt_atTop 2)] with ε hl1 hfeas hMgt2
    simp only [Pi.div_apply]
    have hl1_gt2 : 2 < Real.log (1 / ε) := lt_of_le_of_lt (le_max_right _ _) hl1
    have hY_gt2 : 2 < Real.log (1 / ε) / (2 * LT * Real.exp 1) := by
      rw [lt_div_iff₀ hc_pos]; linarith [le_max_left (2 * LT * Real.exp 1 * 2) 2]
    have h1 : Real.log η ≠ 0 := ne_of_gt (Real.log_pos hη)
    have h2 : Real.log (1 / ε) ≠ 0 := by linarith
    have h3 : Real.log (Real.log (1 / ε)) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have h4 : Real.log (Real.log (1 / ε) / (2 * LT * Real.exp 1)) ≠ 0 :=
      ne_of_gt (Real.log_pos (by linarith))
    have h5 : lambertW0 (Real.log (1 / ε) / (2 * LT * Real.exp 1)) ≠ 0 :=
      ne_of_gt (lambertW0_pos (by linarith))
    have hC_gt1 : 1 < totalCost η 1 (mMax LT ε) := by
      rw [totalCost_one_left]
      have h1' : 1 ≤ η ^ (mMax LT ε - 1) := Real.one_le_rpow (le_of_lt hη) (by linarith)
      nlinarith
    have h6 : Real.log (totalCost η 1 (mMax LT ε)) ≠ 0 := ne_of_gt (Real.log_pos hC_gt1)
    field_simp
  have hlogC_atTop : Tendsto (fun ε : ℝ ↦ Real.log (totalCost η 1 (mMax LT ε))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ (mMax LT ε - 1) * Real.log η) (𝓝[>] 0) atTop :=
      ((tendsto_mMax_atZero hLT).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
        (Real.log_pos hη)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_feasible_atZero hLT] with ε hfeas
    obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
    rw [log_totalCost_one_left (by linarith) (by linarith)]
    linarith [Real.log_nonneg hM1]
  have hdiff_atBot : Tendsto (fun ε : ℝ ↦
      (k : ℝ) * Real.log (Real.log (1 / ε)) - Real.log (totalCost η 1 (mMax LT ε)))
      (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun ε : ℝ ↦
        (k : ℝ) * (Real.log (Real.log (1 / ε)) / Real.log (totalCost η 1 (mMax LT ε))) - 1)
        (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using (hlog_div.const_mul (k : ℝ)).sub_const 1
    have hm := hlogC_atTop.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) h1
    refine hm.congr' ?_
    filter_upwards [hlogC_atTop.eventually (eventually_gt_atTop 0)] with ε hC
    have hne : Real.log (totalCost η 1 (mMax LT ε)) ≠ 0 := ne_of_gt hC
    field_simp
  have hexp := Real.tendsto_exp_atBot.comp hdiff_atBot
  refine hexp.congr' ?_
  filter_upwards [eventually_feasible_atZero hLT,
    hlog1_atTop.eventually (eventually_gt_atTop 0)] with ε hfeas hl1
  obtain ⟨hM1, _⟩ := mMax_spec hLT hfeas.1 hfeas.2.1 hfeas.2.2
  simp only [Function.comp_def]
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hl1,
    Real.exp_log (totalCost_pos (by linarith) zero_lt_one (by linarith))]

end

end Papers.arxiv_2608_29756
