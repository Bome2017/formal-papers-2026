module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.Adaptedness
public import Papers.arxiv_2603_10230.FundamentalLemmas

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Lyapunov Potential Reduction and Expected Drift Recursion

Single-step pathwise and conditional-expectation descent bounds for the rescaled $\ell_2$
log-barrier Lyapunov potential `lyapunovPhi` for the TR-IP-SSQP method of Fang, Kim, Na, Demmel,
and Lavaei (`arXiv:2603.10230v1`, Section 4.1):

1. **Pathwise single-step Lyapunov bounds (`lyapunovPhi_diff_le_of_barMu_eq_of_eventB`,
   `lyapunovPhi_diff_le_of_eventB`, `lyapunovPhi_diff_le_of_barMu_eq`, `lyapunovPhi_diff_le`,
   `lyapunovPhi_diff_le_indicator_compl_eventB`, `lyapunovPhi_diff_le_of_compl_eventB`)**:
   case analysis across reliable, unreliable, and unsuccessful iterations bounding
   `Φ^{k+1}_{μ̄, θ_{k+1}} - Φ^k_{μ̄, θ_k}` both on the zeroth-order accuracy event `ℬ_k` and across
   arbitrary outcomes.
2. **Conditional Young / Cauchy–Schwarz tail bound (`integrable_err_mul_compl_eventB`,
   `condExp_err_mul_compl_eventB_le`)**: annular `barEps_k` localization establishing
   `𝔼[(e_k + e_{s_k}) 1_{ℬ_k^c} ∣ ℱ_{k-1/2}] ≤ 2 √p_f ε̄_k` almost surely without global inverse
   integrability assumptions on `1 / ε̄_k`.
3. **Expected one-step Lyapunov recursion (`condExp_half_lyapunovPhi_diff_le`,
   `condExp_prev_lyapunovPhi_diff_le`, `condExp_prev_lyapunovPhi_diff_le_of_lt`)**: both the
   `ℱ_{k-1/2}` stopped-event supermartingale drift bound for all `k ≥ 0` and stochastic `K̄`, and
   the `ℱ_{k-1}`-conditioned recursion when `μ̄_{K̄}` is `ℱ_{k-1}`-measurable (in particular for all
   `k > K_0` under deterministic stabilization `K_0`).

## Main declarations

- `Papers.arxiv_2603_10230.lyapunovPhi_diff_le_of_barMu_eq_of_eventB`,
  `lyapunovPhi_diff_le_of_eventB`
- `Papers.arxiv_2603_10230.lyapunovPhi_diff_le_of_barMu_eq`, `lyapunovPhi_diff_le`,
  `lyapunovPhi_diff_le_indicator_compl_eventB`, `lyapunovPhi_diff_le_of_compl_eventB`
- `Papers.arxiv_2603_10230.integrable_err_mul_compl_eventB`,
  `condExp_err_mul_compl_eventB_le`
- `Papers.arxiv_2603_10230.condExp_half_lyapunovPhi_diff_le`,
  `condExp_prev_lyapunovPhi_diff_le`, `condExp_prev_lyapunovPhi_diff_le_of_lt`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4_fundamental_lemmas.tex`):

- `sec4_fundamental_lemmas.tex:169-221`: `lyapunovPhi_diff_le_of_barMu_eq_of_eventB`,
  `lyapunovPhi_diff_le_of_eventB`.
- `sec4_fundamental_lemmas.tex:227-266`: `lyapunovPhi_diff_le_of_barMu_eq`,
  `lyapunovPhi_diff_le`, `lyapunovPhi_diff_le_indicator_compl_eventB`,
  `lyapunovPhi_diff_le_of_compl_eventB`.
- `sec4_fundamental_lemmas.tex:272-293`: `integrable_err_mul_compl_eventB`,
  `condExp_err_mul_compl_eventB_le`, `condExp_half_lyapunovPhi_diff_le`,
  `condExp_prev_lyapunovPhi_diff_le`, `condExp_prev_lyapunovPhi_diff_le_of_lt`.

## Formalization notes

In `sec4_fundamental_lemmas.tex:272-278`, `barMu_k` is
`ℱ_{k-1/2}`-measurable rather than `ℱ_{k-1}`-measurable because the merit-parameter `while` loop
depends on `ḡ_k`; accordingly, the `ℱ_{k-1}`-conditioned inequality holds whenever `barMu_{KBar}`
is `ℱ_{k-1}`-measurable (in particular for `k > K_0` under deterministic `K_0`), while the
`ℱ_{k-1/2}` stopped-event inequality holds for all `k ≥ 0` and stochastic `KBar`, yielding the
almost-sure trust-region radius convergence (`RadiusConvergence.lean`) unconditionally; see
`Papers/arxiv_2603_10230/Counterexamples.lean` and `Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Pathwise Single-Step Lyapunov Potential Bounds -/

private lemma isLyapunovWeight_algebra {inp : TRIPSQPInput} {ν : ℝ}
    (hν : IsLyapunovWeight inp ν) :
    0 < ν ∧ ν < 1 ∧
      ((1 - ν) / 2) * (inp.gamma - 1) ≤ (1 / 4 : ℝ) * ν * inp.eta ∧
      -(1 / 4 : ℝ) * ν * inp.eta ≤ ((1 - ν) / 2) * (1 / inp.gamma - 1) ∧
      -(ν * inp.kappaFcd / 8) * min 1 (inp.epsS / inp.deltaMax) * inp.eta ^ 3 +
          ((1 - ν) / 2) * (inp.gamma ^ 2 - 1) ≤
        ((1 - ν) / 2) * (1 / inp.gamma ^ 2 - 1) := by
  rw [isLyapunovWeight_def] at hν
  obtain ⟨hν0, hν1, hmax⟩ := hν
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  have hη : 0 < inp.eta := inp.heta.1
  have hγ0 : 0 < inp.gamma := zero_lt_one.trans inp.hgamma
  have hcmin : 0 < min 1 (inp.epsS / inp.deltaMax) :=
    lt_min zero_lt_one (div_pos inp.hepsS.1 inp.hdeltaMax)
  have hb1 : 2 * (inp.gamma - 1) / inp.eta ≤ ν / (1 - ν) := (le_max_left _ _).trans hmax
  have hb2 :
      4 * inp.gamma ^ 2 / (inp.kappaFcd * inp.eta ^ 3 * min 1 (inp.epsS / inp.deltaMax)) ≤
        ν / (1 - ν) := (le_max_right _ _).trans hmax
  have hrel_eps : ((1 - ν) / 2) * (inp.gamma - 1) ≤ (1 / 4 : ℝ) * ν * inp.eta := by
    rw [div_le_div_iff₀ hη h1mν] at hb1; linarith
  have h1_sub_inv_le : 1 - 1 / inp.gamma ≤ inp.gamma - 1 := by
    have hsq : 0 ≤ (inp.gamma - 1) ^ 2 / inp.gamma := div_nonneg (sq_nonneg _) hγ0.le
    have heq : (inp.gamma - 1) - (1 - 1 / inp.gamma) = (inp.gamma - 1) ^ 2 / inp.gamma := by
      field_simp [hγ0.ne']
    linarith
  have hinv_eps : -(1 / 4 : ℝ) * ν * inp.eta ≤ ((1 - ν) / 2) * (1 / inp.gamma - 1) := by
    have hstep := mul_le_mul_of_nonneg_left h1_sub_inv_le (half_pos h1mν).le; linarith
  have hden_pos : 0 < inp.kappaFcd * inp.eta ^ 3 * min 1 (inp.epsS / inp.deltaMax) := by
    have := inp.hkappaFcd.1; positivity
  have hgam_sq :
      ((1 - ν) / 2) * inp.gamma ^ 2 ≤
        (ν * inp.kappaFcd / 8) * min 1 (inp.epsS / inp.deltaMax) * inp.eta ^ 3 := by
    rw [div_le_div_iff₀ hden_pos h1mν] at hb2; linarith
  have hpos_inv : 0 ≤ ((1 - ν) / 2) * (1 / inp.gamma ^ 2) := by positivity
  exact ⟨hν0, hν1, hrel_eps, hinv_eps, by linarith⟩

private lemma merit_diff_le_err_add_eta_mul_predVal_of_barMu_eq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    {μ : ℝ} {k : ℕ} {ω : Ω} (hmu : run.barMu k ω = μ)
    (hthresh : run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω)
    (hsucc : run.IsSuccessfulIter k ω) :
    meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x (k + 1) ω) (run.s (k + 1) ω) -
      meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x k ω) (run.s k ω) ≤
      run.errFs k ω + run.inp.eta * run.predVal k ω + run.errF k ω := by
  have hsucc' := hsucc; rw [run.isSuccessfulIter_def] at hsucc'
  obtain ⟨hacc, hrat⟩ := hsucc'
  obtain ⟨hx1, hs1, _, _⟩ := run.step_of_successful hsucc
  have hpred_quad := predVal_le_of_acc1At hacc (hthresh hacc)
  have hpred_neg : run.predVal k ω < 0 := by
    have hcmin : 0 < min 1 (run.inp.epsS / run.inp.deltaMax) :=
      lt_min zero_lt_one (div_pos run.inp.hepsS.1 run.inp.hdeltaMax)
    have hp : 0 < (run.inp.kappaFcd / 2) * min 1 (run.inp.epsS / run.inp.deltaMax) *
        run.inp.eta ^ 2 * (run.delta k ω) ^ 2 := by
      have := run.inp.hkappaFcd.1; have := run.inp.heta.1; have := (run.delta_bounds k ω).1
      positivity
    linarith
  have hared_le : run.aredVal k ω ≤ run.inp.eta * run.predVal k ω :=
    (le_div_iff_of_neg hpred_neg).mp hrat
  have hident :
      meritFunc run.f run.c run.h μ (run.inp.theta k) (run.xTrial k ω) (run.sTrial k ω) -
        meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x k ω) (run.s k ω) =
      (run.f (run.xTrial k ω) - run.barFs k ω) + run.aredVal k ω +
        (run.barF k ω - run.f (run.x k ω)) := by
    rw [run.aredVal_def, hmu, aredReduction_eq, Finset.sum_sub_distrib, meritFunc_def,
      meritFunc_def]; ring
  have heFs : run.f (run.xTrial k ω) - run.barFs k ω ≤ run.errFs k ω := by
    rw [run.errFs_def, abs_sub_comm]; exact le_abs_self _
  have heF : run.barF k ω - run.f (run.x k ω) ≤ run.errF k ω := by
    rw [run.errF_def]; exact le_abs_self _
  rw [hx1, hs1, hident]; linarith

private lemma lyapunovPhi_diff_cases_of_barMu_eq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {ν μ : ℝ} (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hmu : run.barMu k ω = μ)
    (hthresh : run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω) :
    (¬ run.IsSuccessfulIter k ω →
        lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω ≤
          ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
            ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω) ∧
      (run.IsSuccessfulIter k ω →
        lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω ≤
          ν * (run.errF k ω + run.errFs k ω -
              (run.inp.kappaFcd / 4) * min 1 (run.inp.epsS / run.inp.deltaMax) *
                run.inp.eta ^ 3 * (run.delta k ω) ^ 2) +
            ((1 - ν) / 2) * (run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
            ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω) := by
  obtain ⟨hν0, hν1, hrel_eps, hinv_eps, _⟩ := isLyapunovWeight_algebra hν
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  have hmono := mul_le_mul_of_nonneg_left (rescaledMerit_theta_succ_le reg μ k ω) hν0.le
  have hshift := rescaledMerit_sub_eq run.f run.c run.h reg.upsilonS_zero_or_pos μ
    (run.inp.theta k) (run.x (k + 1) ω) (run.x k ω)
    (run.slack_pos_and_fraction_to_boundary (k + 1) ω).1
    (run.slack_pos_and_fraction_to_boundary k ω).1
  have hν_shift :
      ν * rescaledMerit run.f run.c run.h reg.upsilonS μ (run.inp.theta k)
            (run.x (k + 1) ω) (run.s (k + 1) ω) -
          ν * rescaledMerit run.f run.c run.h reg.upsilonS μ (run.inp.theta k)
            (run.x k ω) (run.s k ω) =
        ν * (meritFunc run.f run.c run.h μ (run.inp.theta k)
              (run.x (k + 1) ω) (run.s (k + 1) ω) -
            meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x k ω) (run.s k ω)) := by
    rw [← mul_sub, hshift]
  have hbase :
      lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω ≤
        ν * (meritFunc run.f run.c run.h μ (run.inp.theta k)
              (run.x (k + 1) ω) (run.s (k + 1) ω) -
            meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x k ω) (run.s k ω)) +
          ((1 - ν) / 2) * ((run.delta (k + 1) ω) ^ 2 - (run.delta k ω) ^ 2) +
          ((1 - ν) / 2) * (run.barEps (k + 1) ω - run.barEps k ω) := by
    rw [lyapunovPhi_def, lyapunovPhi_def]; linarith
  refine ⟨fun hunsucc ↦ ?_, fun hsucc ↦ ?_⟩
  · obtain ⟨hx1, hs1, hδ1, hε1⟩ := run.step_of_unsuccessful hunsucc
    rw [hx1, hs1, hδ1, hε1, sub_self, mul_zero, zero_add] at hbase
    have hδ_eq : (1 - ν) / 2 * ((run.delta k ω / run.inp.gamma) ^ 2 - run.delta k ω ^ 2) =
        ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 := by ring
    have hε_eq : (1 - ν) / 2 * (run.barEps k ω / run.inp.gamma - run.barEps k ω) =
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by ring
    linarith
  · obtain ⟨_, _, hδ1, hε1⟩ := run.step_of_successful hsucc
    have hacc : run.acc1At k ω := (run.isSuccessfulIter_def k ω ▸ hsucc).1
    have hpred_quad := predVal_le_of_acc1At hacc (hthresh hacc)
    have hmerit_raw := merit_diff_le_err_add_eta_mul_predVal_of_barMu_eq hmu hthresh hsucc
    have hδ_term :
        ((1 - ν) / 2) * ((run.delta (k + 1) ω) ^ 2 - (run.delta k ω) ^ 2) ≤
          ((1 - ν) / 2) * (run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 := by
      have hle : run.delta (k + 1) ω ≤ run.inp.gamma * run.delta k ω :=
        hδ1 ▸ min_le_left _ _
      have hsq := (sq_le_sq₀ (run.delta_bounds (k + 1) ω).1.le
        (mul_pos (zero_lt_one.trans run.inp.hgamma) (run.delta_bounds k ω).1).le).mpr hle
      have hm := mul_le_mul_of_nonneg_left
        (show (run.delta (k + 1) ω) ^ 2 - (run.delta k ω) ^ 2 ≤
          (run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 by
          linarith [show (run.inp.gamma * run.delta k ω) ^ 2 =
            run.inp.gamma ^ 2 * (run.delta k ω) ^ 2 by ring])
        (half_pos h1mν).le
      linarith
    by_cases hrel : run.IsReliableIter k ω
    · have hrel_le : run.barEps k ω ≤ -run.predVal k ω :=
        (run.isReliableIter_def k ω ▸ hrel).2
      have hε_step : run.barEps (k + 1) ω = run.inp.gamma * run.barEps k ω := by
        rw [hε1]; simp only [hrel_le, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_left hpred_quad
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) run.inp.heta.1.le)
      have h2 := mul_le_mul_of_nonneg_left (show run.predVal k ω ≤ -run.barEps k ω by linarith)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) run.inp.heta.1.le)
      have hm := mul_le_mul_of_nonneg_left
        (show meritFunc run.f run.c run.h μ (run.inp.theta k)
              (run.x (k + 1) ω) (run.s (k + 1) ω) -
            meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x k ω) (run.s k ω) ≤
          (run.errF k ω + run.errFs k ω -
            (run.inp.kappaFcd / 4) * min 1 (run.inp.epsS / run.inp.deltaMax) *
              run.inp.eta ^ 3 * (run.delta k ω) ^ 2) -
            (1 / 2 : ℝ) * run.inp.eta * run.barEps k ω by linarith) hν0.le
      have hc := mul_le_mul_of_nonneg_right
        (show -(1 / 2 : ℝ) * ν * run.inp.eta + ((1 - ν) / 2) * (run.inp.gamma - 1) ≤
          ((1 - ν) / 2) * (1 / run.inp.gamma - 1) by linarith)
        (run.barEps_pos k ω).le
      rw [hε_step] at hbase; linarith
    · have hunrel : ¬ run.barEps k ω ≤ -run.predVal k ω := fun hle ↦
        hrel ((run.isReliableIter_def k ω).symm ▸ ⟨hsucc, hle⟩)
      have hε_step : run.barEps (k + 1) ω = run.barEps k ω / run.inp.gamma := by
        rw [hε1]; simp only [hunrel, ↓reduceIte]
      have hcmin : 0 < min 1 (run.inp.epsS / run.inp.deltaMax) :=
        lt_min zero_lt_one (div_pos run.inp.hepsS.1 run.inp.hdeltaMax)
      have hpos : 0 ≤ (run.inp.kappaFcd / 4) * min 1 (run.inp.epsS / run.inp.deltaMax) *
          run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
        have := run.inp.hkappaFcd.1; have := run.inp.heta.1; positivity
      have hη_pred := mul_le_mul_of_nonneg_left hpred_quad run.inp.heta.1.le
      have hm := mul_le_mul_of_nonneg_left
        (show meritFunc run.f run.c run.h μ (run.inp.theta k)
              (run.x (k + 1) ω) (run.s (k + 1) ω) -
            meritFunc run.f run.c run.h μ (run.inp.theta k) (run.x k ω) (run.s k ω) ≤
          run.errF k ω + run.errFs k ω -
            (run.inp.kappaFcd / 4) * min 1 (run.inp.epsS / run.inp.deltaMax) *
              run.inp.eta ^ 3 * (run.delta k ω) ^ 2 by linarith) hν0.le
      have hε_eq : (1 - ν) / 2 * (run.barEps k ω / run.inp.gamma - run.barEps k ω) =
          ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by ring
      rw [hε_step, hε_eq] at hbase
      linarith

/-- Pathwise single-step Lyapunov reduction at candidate merit parameter `μ` on the zeroth-order
accuracy event `ℬ_k` when `barMu_k = μ` and the predicted-reduction threshold holds. -/
theorem lyapunovPhi_diff_le_of_barMu_eq_of_eventB
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {ν μ : ℝ} (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hmu : run.barMu k ω = μ)
    (hthresh : run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω)
    (hB : ω ∈ run.eventB k) :
    lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω ≤
      ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  obtain ⟨hν0, _, _, _, hdelta_coeff⟩ := isLyapunovWeight_algebra hν
  obtain ⟨hunsucc, hsucc_bd⟩ := lyapunovPhi_diff_cases_of_barMu_eq reg hν hmu hthresh
  by_cases hsucc : run.IsSuccessfulIter k ω
  · have hB_max : max (run.errF k ω) (run.errFs k ω) ≤ run.inp.kappaF * (run.delta k ω) ^ 2 := by
      simpa [TRIPSQPRun.eventB_def] using hB
    have hκf_le := mul_le_mul_of_nonneg_right (two_mul_kappaF_le run.inp)
      (sq_nonneg (run.delta k ω))
    have herr_le :
        run.errF k ω + run.errFs k ω -
            (run.inp.kappaFcd / 4) * min 1 (run.inp.epsS / run.inp.deltaMax) *
              run.inp.eta ^ 3 * (run.delta k ω) ^ 2 ≤
          -(run.inp.kappaFcd / 8) * min 1 (run.inp.epsS / run.inp.deltaMax) *
            run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
      linarith [le_max_left (run.errF k ω) (run.errFs k ω),
        le_max_right (run.errF k ω) (run.errFs k ω)]
    have hm := mul_le_mul_of_nonneg_left herr_le hν0.le
    have hδ := mul_le_mul_of_nonneg_right hdelta_coeff (sq_nonneg (run.delta k ω))
    linarith [hsucc_bd hsucc]
  · exact hunsucc hsucc

/-- Under `BarrierRegularity`, `MeritStabilizes`, an admissible weight `ν`, and the zeroth-order
accuracy event `ℬ_k`, for all `k ≥ K̄(ω)` the Lyapunov potential decreases according to
`Φ^{k+1} - Φ^k ≤ ((1 - ν) / 2) (1 / γ² - 1) Δ_k² + ((1 - ν) / 2) (1 / γ - 1) ε̄_k`. -/
theorem lyapunovPhi_diff_le_of_eventB
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat) (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) (hB : ω ∈ run.eventB k) :
    lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω -
        lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω ≤
      ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  rw [meritStabilizes_def] at hStab
  obtain ⟨hmu, _, hthresh⟩ := hStab.2 ω k hk
  exact lyapunovPhi_diff_le_of_barMu_eq_of_eventB reg hν hmu hthresh hB

/-- Pathwise single-step Lyapunov bound at candidate merit parameter `μ` across all outcomes `ω`
when `barMu_k = μ` and the predicted-reduction threshold holds. -/
theorem lyapunovPhi_diff_le_of_barMu_eq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {ν μ : ℝ} (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hmu : run.barMu k ω = μ)
    (hthresh : run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω) :
    lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω ≤
      ν * (run.errF k ω + run.errFs k ω) +
        ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  obtain ⟨hν0, _, _, _, hdelta_coeff⟩ := isLyapunovWeight_algebra hν
  obtain ⟨hunsucc, hsucc_bd⟩ := lyapunovPhi_diff_cases_of_barMu_eq reg hν hmu hthresh
  by_cases hsucc : run.IsSuccessfulIter k ω
  · have hcmin : 0 < min 1 (run.inp.epsS / run.inp.deltaMax) :=
      lt_min zero_lt_one (div_pos run.inp.hepsS.1 run.inp.hdeltaMax)
    have hpos : 0 ≤ (ν * run.inp.kappaFcd / 8) * min 1 (run.inp.epsS / run.inp.deltaMax) *
        run.inp.eta ^ 3 * (run.delta k ω) ^ 2 := by
      have := run.inp.hkappaFcd.1; have := run.inp.heta.1; positivity
    have hδ := mul_le_mul_of_nonneg_right hdelta_coeff (sq_nonneg (run.delta k ω))
    linarith [hsucc_bd hsucc]
  · have herr_nn : 0 ≤ ν * (run.errF k ω + run.errFs k ω) := by
      have he1 : 0 ≤ run.errF k ω := by rw [run.errF_def]; exact abs_nonneg _
      have he2 : 0 ≤ run.errFs k ω := by rw [run.errFs_def]; exact abs_nonneg _
      positivity
    linarith [hunsucc hsucc]

private lemma lyapunovPhi_diff_le_indicator_compl_eventB_of_barMu_eq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {ν μ : ℝ} (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hmu : run.barMu k ω = μ)
    (hthresh : run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω) :
    lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω ≤
      ν * ((run.errF k ω + run.errFs k ω) * (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) +
        ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  by_cases hB : ω ∈ run.eventB k
  · have hnot : ω ∉ (run.eventB k)ᶜ := fun hc ↦ hc hB
    rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero, zero_add]
    exact lyapunovPhi_diff_le_of_barMu_eq_of_eventB reg hν hmu hthresh hB
  · have hc : ω ∈ (run.eventB k)ᶜ := hB
    rw [Set.indicator_of_mem hc, mul_one]
    exact lyapunovPhi_diff_le_of_barMu_eq reg hν hmu hthresh

/-- Under `BarrierRegularity`, `MeritStabilizes`, and an admissible weight `ν`, for all `k ≥ K̄(ω)`
and every outcome `ω` the one-step Lyapunov change satisfies
`Φ^{k+1} - Φ^k ≤ ν (e_k + e_{s_k}) + ((1 - ν) / 2) (1 / γ² - 1) Δ_k² +
((1 - ν) / 2) (1 / γ - 1) ε̄_k`. -/
theorem lyapunovPhi_diff_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat) (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) :
    lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω -
        lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω ≤
      ν * (run.errF k ω + run.errFs k ω) +
        ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  rw [meritStabilizes_def] at hStab
  obtain ⟨hmu, _, hthresh⟩ := hStab.2 ω k hk
  exact lyapunovPhi_diff_le_of_barMu_eq reg hν hmu hthresh

/-- Unified pathwise single-step Lyapunov bound combining the `ℬ_k` and `ℬ_k^c` regimes via the
complement indicator `(run.eventB k)ᶜ.indicator 1`. -/
theorem lyapunovPhi_diff_le_indicator_compl_eventB
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat) (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) :
    lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω -
        lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω ≤
      ν * ((run.errF k ω + run.errFs k ω) * (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) +
        ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  rw [meritStabilizes_def] at hStab
  obtain ⟨hmu, _, hthresh⟩ := hStab.2 ω k hk
  exact lyapunovPhi_diff_le_indicator_compl_eventB_of_barMu_eq reg hν hmu hthresh

/-- Under `BarrierRegularity`, `MeritStabilizes`, an admissible weight `ν`, and the complement
event `ℬ_k^c`, for all `k ≥ K̄(ω)` the Lyapunov change is bounded by
`ν (e_k + e_{s_k}) + ((1 - ν) / 2) (1 / γ² - 1) Δ_k² + ((1 - ν) / 2) (1 / γ - 1) ε̄_k`. -/
theorem lyapunovPhi_diff_le_of_compl_eventB
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat) (hν : IsLyapunovWeight run.inp ν)
    {k : ℕ} {ω : Ω} (hk : KBar ω ≤ k) (hBc : ω ∈ (run.eventB k)ᶜ) :
    lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω -
        lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω ≤
      ν * (run.errF k ω + run.errFs k ω) +
        ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 +
        ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω := by
  have h := lyapunovPhi_diff_le_indicator_compl_eventB reg hStab hν hk
  rwa [Set.indicator_of_mem hBc, mul_one] at h

/-! ### 2. Conditional Cauchy–Schwarz / Young Bound on Oracle Tail Error -/

private lemma integrable_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    (he_meas : Measurable e) (he_sq : Integrable (fun ω ↦ (e ω) ^ 2) P) :
    Integrable e P := by
  refine (he_sq.add (integrable_const (1 : ℝ))).const_mul (1 / 2 : ℝ) |>.mono'
    he_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|e ω| - 1), sq_abs (e ω)]

/-- Integrability of the zeroth-order tail error `(e_k + e_{s_k}) 1_{ℬ_k^c}` on a probability
space under `BarrierRegularity` and `IsZerothOrderOracle`. -/
theorem integrable_err_mul_compl_eventB
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hZO : IsZerothOrderOracle run P) (k : ℕ) :
    Integrable
      (fun ω ↦ (run.errF k ω + run.errFs k ω) *
        (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
  rw [isZerothOrderOracle_def] at hZO
  obtain ⟨_, hF_sq, hFs_sq, _, _⟩ := hZO k
  have hF_meas := (reg.measurable_errF k).mono (run.ℱ_prev.le (k + 1)) le_rfl
  have hFs_meas := (reg.measurable_errFs k).mono (run.ℱ_prev.le (k + 1)) le_rfl
  have hBc_meas := (run.ℱ_prev.le (k + 1) _ (reg.measurableSet_eventB k)).compl
  have heq :
      (fun ω ↦ (run.errF k ω + run.errFs k ω) *
          (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) =
        (run.eventB k)ᶜ.indicator (fun ω ↦ run.errF k ω + run.errFs k ω) := by
    ext ω; by_cases h : ω ∈ (run.eventB k)ᶜ <;> simp [h]
  rw [heq]
  exact ((integrable_of_sq_integrable hF_meas hF_sq).add
    (integrable_of_sq_integrable hFs_meas hFs_sq)).indicator hBc_meas

private lemma condExp_compl_eventB_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hZO : IsZerothOrderOracle run P) (k : ℕ) :
    P[(run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) | run.ℱ_half k] ≤ᵐ[P]
      fun _ ↦ run.inp.pf := by
  rw [isZerothOrderOracle_def] at hZO
  have hB_meas : MeasurableSet (run.eventB k) :=
    run.ℱ_prev.le (k + 1) _ (reg.measurableSet_eventB k)
  have hB_int : Integrable ((run.eventB k).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hBc_int : Integrable ((run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hB_meas.compl
  have hsum_eq :
      (run.eventB k).indicator (fun _ ↦ (1 : ℝ)) +
          (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext ω; by_cases h : ω ∈ run.eventB k <;> simp [h]
  have hce_add := condExp_add hB_int hBc_int (run.ℱ_half k)
  rw [hsum_eq, condExp_const (run.ℱ_half.le k) (1 : ℝ)] at hce_add
  filter_upwards [hce_add, (hZO k).1] with ω hsum hge
  simp only [Pi.add_apply] at hsum; linarith

private lemma condExp_single_err_mul_compl_eventB_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hZO : IsZerothOrderOracle run P) (k : ℕ)
    {e : Ω → ℝ} (he_meas : Measurable e)
    (he_sq_int : Integrable (fun ω ↦ (e ω) ^ 2) P)
    (he_sq_ce : P[fun ω ↦ (e ω) ^ 2 | run.ℱ_half k] ≤ᵐ[P] fun ω ↦ (run.barEps k ω) ^ 2) :
    P[fun ω ↦ e ω * (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω | run.ℱ_half k] ≤ᵐ[P]
      fun ω ↦ Real.sqrt run.inp.pf * run.barEps k ω := by
  let χ : Ω → ℝ := (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hBc_meas : MeasurableSet (run.eventB k)ᶜ :=
    (run.ℱ_prev.le (k + 1) _ (reg.measurableSet_eventB k)).compl
  have hχ_int : Integrable χ P := (integrable_const (1 : ℝ)).indicator hBc_meas
  have hχ_ce := condExp_compl_eventB_le reg hZO k
  have heχ_int : Integrable (fun ω ↦ e ω * χ ω) P := by
    have heq : (fun ω ↦ e ω * χ ω) = (run.eventB k)ᶜ.indicator e := by
      ext ω; by_cases h : ω ∈ (run.eventB k)ᶜ <;> simp [χ, h]
    rw [heq]; exact (integrable_of_sq_integrable he_meas he_sq_int).indicator hBc_meas
  have hpf_pos : 0 < run.inp.pf := run.inp.hpf.1
  let s : ℝ := Real.sqrt run.inp.pf
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpf_pos
  have hs_sq : s ^ 2 = run.inp.pf := Real.sq_sqrt hpf_pos.le
  have hε_half_meas : Measurable[run.ℱ_half k] (run.barEps k) :=
    (reg.measurable_barEps k).mono (run.h_filt_half k) le_rfl
  let A : ℕ → Set Ω := fun j ↦
    {ω | ((j : ℝ) + 1)⁻¹ ≤ run.barEps k ω ∧ run.barEps k ω ≤ (j : ℝ) + 1}
  have hA_meas_half : ∀ j : ℕ, MeasurableSet[run.ℱ_half k] (A j) := fun j ↦
    (measurableSet_le measurable_const hε_half_meas).inter
      (measurableSet_le hε_half_meas measurable_const)
  have hloc : ∀ j : ℕ,
      (A j).indicator (P[fun ω ↦ e ω * χ ω | run.ℱ_half k]) ≤ᵐ[P]
        (A j).indicator (fun ω ↦ s * run.barEps k ω) := by
    intro j
    have hAj_amb : MeasurableSet (A j) := run.ℱ_half.le k _ (hA_meas_half j)
    let α : Ω → ℝ := (A j).indicator (fun ω ↦ s / (2 * run.barEps k ω))
    let β : Ω → ℝ := (A j).indicator (fun ω ↦ run.barEps k ω / (2 * s))
    have hα_smeas : StronglyMeasurable[run.ℱ_half k] α :=
      ((measurable_const.div (measurable_const.mul hε_half_meas)).indicator
        (hA_meas_half j)).stronglyMeasurable
    have hβ_smeas : StronglyMeasurable[run.ℱ_half k] β :=
      ((hε_half_meas.div measurable_const).indicator (hA_meas_half j)).stronglyMeasurable
    have hα_nonneg : ∀ ω, 0 ≤ α ω := fun ω ↦ by
      by_cases h : ω ∈ A j
      · simp only [α, Set.indicator_of_mem h]
        exact div_nonneg hs_pos.le (mul_pos two_pos (run.barEps_pos k ω)).le
      · simp [α, h]
    have hβ_nonneg : ∀ ω, 0 ≤ β ω := fun ω ↦ by
      by_cases h : ω ∈ A j
      · simp only [β, Set.indicator_of_mem h]
        exact div_nonneg (run.barEps_pos k ω).le (mul_pos two_pos hs_pos).le
      · simp [β, h]
    have hα_bdd : ∀ ω, ‖α ω‖ ≤ (s / 2) * ((j : ℝ) + 1) := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hα_nonneg ω)]
      by_cases h : ω ∈ A j
      · simp only [α, Set.indicator_of_mem h]
        have hj_pos : 0 < (j : ℝ) + 1 := by positivity
        have hinv_le := (inv_le_comm₀ (run.barEps_pos k ω) hj_pos).mpr h.1
        calc s / (2 * run.barEps k ω) = (s / 2) * (run.barEps k ω)⁻¹ := by ring
          _ ≤ (s / 2) * ((j : ℝ) + 1) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      · simp only [α, Set.indicator_of_notMem h]; positivity
    have hβ_bdd : ∀ ω, ‖β ω‖ ≤ ((j : ℝ) + 1) / (2 * s) := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hβ_nonneg ω)]
      by_cases h : ω ∈ A j
      · simp only [β, Set.indicator_of_mem h]; exact div_le_div_of_nonneg_right h.2 (by positivity)
      · simp only [β, Set.indicator_of_notMem h]; positivity
    have hαe2_int : Integrable (α * fun ω ↦ (e ω) ^ 2) P :=
      he_sq_int.bdd_mul (hα_smeas.mono (run.ℱ_half.le k)).aestronglyMeasurable
        (ae_of_all P hα_bdd)
    have hβχ_int : Integrable (β * χ) P :=
      hχ_int.bdd_mul (hβ_smeas.mono (run.ℱ_half.le k)).aestronglyMeasurable
        (ae_of_all P hβ_bdd)
    have hyoung : ∀ ω,
        (A j).indicator (fun ω' ↦ e ω' * χ ω') ω ≤
          (α * fun ω' ↦ (e ω') ^ 2) ω + (β * χ) ω := fun ω ↦ by
      by_cases hAj : ω ∈ A j
      · simp only [Set.indicator_of_mem hAj, Pi.mul_apply, α, β]
        by_cases hBc : ω ∈ (run.eventB k)ᶜ
        · simp only [χ, Set.indicator_of_mem hBc, mul_one]
          have hε_pos : 0 < run.barEps k ω := run.barEps_pos k ω
          have hden_pos : 0 < 2 * s * run.barEps k ω := by positivity
          have hdiv := (le_div_iff₀ hden_pos).mpr
            (show e ω * (2 * s * run.barEps k ω) ≤ s ^ 2 * (e ω) ^ 2 + (run.barEps k ω) ^ 2 by
              nlinarith [sq_nonneg (s * e ω - run.barEps k ω)])
          have hrhs : (s ^ 2 * (e ω) ^ 2 + (run.barEps k ω) ^ 2) / (2 * s * run.barEps k ω) =
              s / (2 * run.barEps k ω) * (e ω) ^ 2 + run.barEps k ω / (2 * s) := by
            field_simp [hs_pos.ne', hε_pos.ne']
          linarith
        · simp only [χ, Set.indicator_of_notMem hBc, mul_zero, add_zero]
          exact mul_nonneg (div_nonneg hs_pos.le (mul_pos two_pos (run.barEps_pos k ω)).le)
            (sq_nonneg _)
      · simp [hAj, α, β]
    have hce_ind := condExp_indicator heχ_int (hA_meas_half j)
    have hce_mono := condExp_mono (m := run.ℱ_half k) (heχ_int.indicator hAj_amb)
      (hαe2_int.add hβχ_int) (ae_of_all P hyoung)
    have hce_add := condExp_add hαe2_int hβχ_int (run.ℱ_half k)
    have hce_α := condExp_mul_of_stronglyMeasurable_left hα_smeas hαe2_int he_sq_int
    have hce_β := condExp_mul_of_stronglyMeasurable_left hβ_smeas hβχ_int hχ_int
    filter_upwards [hce_ind, hce_mono, hce_add, hce_α, hce_β, he_sq_ce, hχ_ce] with
      ω hind hmon hadd hαm hβm he2 hχb
    rw [← hind]
    simp only [Pi.add_apply, Pi.mul_apply] at hadd hαm hβm
    have h2 := add_le_add (mul_le_mul_of_nonneg_left he2 (hα_nonneg ω))
      (mul_le_mul_of_nonneg_left hχb (hβ_nonneg ω))
    have h3 : α ω * (run.barEps k ω) ^ 2 + β ω * run.inp.pf =
        (A j).indicator (fun ω' ↦ s * run.barEps k ω') ω := by
      by_cases hAj : ω ∈ A j
      · simp only [α, β, Set.indicator_of_mem hAj]
        have hε_pos : 0 < run.barEps k ω := run.barEps_pos k ω
        rw [← hs_sq]; field_simp [hs_pos.ne', hε_pos.ne']; ring
      · simp [α, β, hAj]
    linarith
  have hloc_ae :
      ∀ᵐ ω ∂P, ∀ j : ℕ,
        (A j).indicator (P[fun ω' ↦ e ω' * χ ω' | run.ℱ_half k]) ω ≤
          (A j).indicator (fun ω' ↦ s * run.barEps k ω') ω := ae_all_iff.mpr hloc
  filter_upwards [hloc_ae] with ω hω
  have hε_pos : 0 < run.barEps k ω := run.barEps_pos k ω
  let j : ℕ := max ⌈(run.barEps k ω)⁻¹⌉₊ ⌈run.barEps k ω⌉₊
  have hmem : ω ∈ A j := by
    have hj1 : (run.barEps k ω)⁻¹ ≤ (j : ℝ) + 1 := by
      have h1 : (run.barEps k ω)⁻¹ ≤ (⌈(run.barEps k ω)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(run.barEps k ω)⁻¹⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_left _ _
      linarith
    have hj2 : run.barEps k ω ≤ (j : ℝ) + 1 := by
      have h1 : run.barEps k ω ≤ (⌈run.barEps k ω⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈run.barEps k ω⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    have hj_pos : 0 < (j : ℝ) + 1 := by positivity
    exact ⟨(inv_le_comm₀ hj_pos hε_pos).mpr hj1, hj2⟩
  simpa [s, Set.indicator_of_mem hmem] using hω j

/-- Conditional Young / Cauchy–Schwarz bound on the zeroth-order tail error:
`𝔼[(e_k + e_{s_k}) 1_{ℬ_k^c} ∣ ℱ_{k-1/2}] ≤ 2 √p_f ε̄_k` almost surely. -/
theorem condExp_err_mul_compl_eventB_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hZO : IsZerothOrderOracle run P) (k : ℕ) :
    P[fun ω ↦ (run.errF k ω + run.errFs k ω) *
        (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω | run.ℱ_half k] ≤ᵐ[P]
      fun ω ↦ 2 * Real.sqrt run.inp.pf * run.barEps k ω := by
  have hZO_def := hZO; rw [isZerothOrderOracle_def] at hZO_def
  obtain ⟨_, hF_sq, hFs_sq, hF_ce, hFs_ce⟩ := hZO_def k
  have hF_meas := (reg.measurable_errF k).mono (run.ℱ_prev.le (k + 1)) le_rfl
  have hFs_meas := (reg.measurable_errFs k).mono (run.ℱ_prev.le (k + 1)) le_rfl
  have h1 := condExp_single_err_mul_compl_eventB_le reg hZO k hF_meas hF_sq hF_ce
  have h2 := condExp_single_err_mul_compl_eventB_le reg hZO k hFs_meas hFs_sq hFs_ce
  let χ : Ω → ℝ := (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hBc_meas := (run.ℱ_prev.le (k + 1) _ (reg.measurableSet_eventB k)).compl
  have hFχ_int : Integrable (fun ω ↦ run.errF k ω * χ ω) P := by
    have heq : (fun ω ↦ run.errF k ω * χ ω) = (run.eventB k)ᶜ.indicator (run.errF k) := by
      ext ω; by_cases h : ω ∈ (run.eventB k)ᶜ <;> simp [χ, h]
    rw [heq]; exact (integrable_of_sq_integrable hF_meas hF_sq).indicator hBc_meas
  have hFsχ_int : Integrable (fun ω ↦ run.errFs k ω * χ ω) P := by
    have heq : (fun ω ↦ run.errFs k ω * χ ω) = (run.eventB k)ᶜ.indicator (run.errFs k) := by
      ext ω; by_cases h : ω ∈ (run.eventB k)ᶜ <;> simp [χ, h]
    rw [heq]; exact (integrable_of_sq_integrable hFs_meas hFs_sq).indicator hBc_meas
  have hsplit : (fun ω ↦ (run.errF k ω + run.errFs k ω) * χ ω) =
      (fun ω ↦ run.errF k ω * χ ω) + (fun ω ↦ run.errFs k ω * χ ω) := by
    ext ω; simp [add_mul]
  rw [hsplit]
  filter_upwards [condExp_add hFχ_int hFsχ_int (run.ℱ_half k), h1, h2] with ω ha h1_ω h2_ω
  simp only [Pi.add_apply] at ha; linarith

/-! ### 3. Expected One-Step Lyapunov Reduction -/

private lemma drift_barEps_add_sqrt_pf_nonpos {inp : TRIPSQPInput} {ν : ℝ}
    (hν : IsLyapunovWeight inp ν)
    (hpf : inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / inp.gamma) ^ 2) :
    ((1 - ν) / 2) * (1 / inp.gamma - 1) + 2 * ν * Real.sqrt inp.pf ≤ 0 := by
  obtain ⟨hν0, hν1, _, _, _⟩ := isLyapunovWeight_algebra hν
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ0 : 0 < inp.gamma := zero_lt_one.trans inp.hgamma
  have h1m_inv : 0 < 1 - 1 / inp.gamma := sub_pos.mpr ((div_lt_one hγ0).mpr inp.hgamma)
  let t : ℝ := ((1 - ν) / (4 * ν)) * (1 - 1 / inp.gamma)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_sq : ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / inp.gamma) ^ 2 = t ^ 2 := by
    dsimp [t]; ring
  have hsqrt : Real.sqrt inp.pf ≤ t :=
    (Real.sqrt_le_sqrt (ht_sq ▸ hpf)).trans_eq (Real.sqrt_sq ht_nonneg)
  have hmul : 2 * ν * Real.sqrt inp.pf ≤ ((1 - ν) / 2) * (1 - 1 / inp.gamma) := by
    calc 2 * ν * Real.sqrt inp.pf
        ≤ 2 * ν * t := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = ((1 - ν) / 2) * (1 - 1 / inp.gamma) := by dsimp [t]; field_simp [hν0.ne']; ring
  linarith

private lemma barEps_le_of_lyapunovPhi
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) {ν μ : ℝ} (hν : IsLyapunovWeight run.inp ν)
    (hmu : 0 ≤ μ) (k : ℕ) (ω : Ω) :
    run.barEps k ω ≤ (2 / (1 - ν)) * (lyapunovPhi reg ν μ k k ω - ν * reg.fInf) := by
  obtain ⟨hν0, hν1, _, _, _⟩ := isLyapunovWeight_algebra hν
  have h1mν : 0 < 1 - ν := sub_pos.mpr hν1
  have hfInf := reg.fInf_le_rescaledMerit hmu (run.inp.htheta_pos k).le k ω
  have h1 : ((1 - ν) / 2) * run.barEps k ω ≤ lyapunovPhi reg ν μ k k ω - ν * reg.fInf := by
    rw [lyapunovPhi_def]; nlinarith [sq_nonneg (run.delta k ω)]
  have hmul := mul_le_mul_of_nonneg_left h1 (div_pos two_pos h1mν).le
  have hlhs : (2 / (1 - ν)) * (((1 - ν) / 2) * run.barEps k ω) = run.barEps k ω := by
    field_simp [h1mν.ne']
  rwa [hlhs] at hmul

private lemma integrable_delta_sq
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) :
    Integrable (fun ω ↦ (run.delta k ω) ^ 2) P := by
  have hm : Measurable (fun ω ↦ (run.delta k ω) ^ 2) :=
    ((reg.measurable_delta k).mono (run.ℱ_prev.le k) le_rfl).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable (run.inp.deltaMax ^ 2)
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (run.delta_bounds k ω).1.le run.inp.hdeltaMax.le).mpr
    (run.delta_bounds k ω).2

private lemma measurable_lyapunovPhi_of_measurable
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
    (reg : BarrierRegularity run) (ν : ℝ) {μ_fn : Ω → ℝ} (thetaIdx iterIdx : ℕ)
    (hμ : Measurable[run.ℱ_prev iterIdx] μ_fn) :
    Measurable[run.ℱ_prev iterIdx]
      (fun ω ↦ lyapunovPhi reg ν (μ_fn ω) thetaIdx iterIdx ω) := by
  have hx := reg.stronglyMeasurable_x iterIdx
  have hs := reg.stronglyMeasurable_s iterIdx
  have hf : Measurable[run.ℱ_prev iterIdx] (fun ω ↦ run.f (run.x iterIdx ω)) :=
    (reg.hf_c1.continuous.comp_stronglyMeasurable hx).measurable
  have hlog : Measurable[run.ℱ_prev iterIdx]
      (fun ω ↦ ∑ i : Fin n, Real.log (run.s iterIdx ω i / reg.upsilonS)) :=
    Finset.measurable_sum _ fun i _ ↦
      ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hs).measurable).div_const
        reg.upsilonS).log
  have hviol : Measurable[run.ℱ_prev iterIdx]
      (fun ω ↦ ‖constraintResidual run.c run.h (run.x iterIdx ω) (run.s iterIdx ω)‖) := by
    have hc := reg.hc_c1.continuous.comp_stronglyMeasurable hx
    have hh := reg.hh_c1.continuous.comp_stronglyMeasurable hx
    have heq :
        (fun ω ↦ ‖constraintResidual run.c run.h (run.x iterIdx ω) (run.s iterIdx ω)‖) =
          fun ω ↦ Real.sqrt
            (‖run.c (run.x iterIdx ω)‖ ^ 2 +
              ‖run.h (run.x iterIdx ω) + run.s iterIdx ω‖ ^ 2) := by
      ext ω; rw [constraintResidual_def, ← norm_vcat_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact ((hc.norm.measurable.pow_const 2).add ((hh.add hs).norm.measurable.pow_const 2)).sqrt
  have heq :
      (fun ω ↦ lyapunovPhi reg ν (μ_fn ω) thetaIdx iterIdx ω) =
        fun ω ↦ ν * (run.f (run.x iterIdx ω) -
              run.inp.theta thetaIdx *
                (∑ i : Fin n, Real.log (run.s iterIdx ω i / reg.upsilonS)) +
              μ_fn ω * ‖constraintResidual run.c run.h (run.x iterIdx ω) (run.s iterIdx ω)‖) +
          ((1 - ν) / 2) * (run.delta iterIdx ω) ^ 2 +
          ((1 - ν) / 2) * run.barEps iterIdx ω := by
    ext ω; rw [lyapunovPhi_def, rescaledMerit_def]
  rw [heq]
  exact ((measurable_const.mul ((hf.sub (measurable_const.mul hlog)).add (hμ.mul hviol))).add
    (measurable_const.mul ((reg.measurable_delta iterIdx).pow_const 2))).add
      (measurable_const.mul (reg.measurable_barEps iterIdx))

/-- Stopped-event `ℱ_{k-1/2}`-conditioned one-step Lyapunov supermartingale drift bound: for any
`μ ≥ 0` and any `ℱ_{k-1/2}`-measurable event `E` on which `barMu_k = μ` and the predicted-reduction
threshold holds, `𝔼[1_E (Φ^{k+1}_{μ, θ_{k+1}} - Φ^k_{μ, θ_k}) ∣ ℱ_{k-1/2}] ≤
1_E ((1 - ν) / 2) (1 / γ² - 1) Δ_k²` almost surely whenever
`p_f ≤ ((1 - ν)² / (16 ν²)) (1 - 1 / γ)²`. -/
theorem condExp_half_lyapunovPhi_diff_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (hZO : IsZerothOrderOracle run P)
    {ν μ : ℝ} (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    (k : ℕ) (hmu : 0 ≤ μ) {E : Set Ω}
    (hE_meas : MeasurableSet[run.ℱ_half k] E)
    (hE_stab : ∀ ω ∈ E, run.barMu k ω = μ ∧
      (run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω))
    (hint_cur : Integrable (E.indicator (lyapunovPhi reg ν μ k k)) P)
    (hint_next : Integrable (E.indicator (lyapunovPhi reg ν μ (k + 1) (k + 1))) P) :
    P[E.indicator (fun ω ↦ lyapunovPhi reg ν μ (k + 1) (k + 1) ω -
        lyapunovPhi reg ν μ k k ω) | run.ℱ_half k] ≤ᵐ[P]
      E.indicator (fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2) := by
  have hE_amb : MeasurableSet E := run.ℱ_half.le k E hE_meas
  obtain ⟨hν0, hν1, _, _, _⟩ := isLyapunovWeight_algebra hν
  have hε_ind_int : Integrable (E.indicator (run.barEps k)) P := by
    have hdom_int :
        Integrable (E.indicator (fun ω ↦ lyapunovPhi reg ν μ k k ω - ν * reg.fInf)) P := by
      have heq : E.indicator (fun ω ↦ lyapunovPhi reg ν μ k k ω - ν * reg.fInf) =
          E.indicator (lyapunovPhi reg ν μ k k) - E.indicator (fun _ ↦ ν * reg.fInf) := by
        ext ω; by_cases h : ω ∈ E <;> simp [h]
      rw [heq]; exact hint_cur.sub ((integrable_const _).indicator hE_amb)
    refine (hdom_int.const_mul (2 / (1 - ν))).mono'
      (((reg.measurable_barEps k).mono (run.ℱ_prev.le k) le_rfl).indicator
        hE_amb).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_pos (run.barEps_pos k ω)]
      exact barEps_le_of_lyapunovPhi reg hν hmu k ω
    · simp [h]
  let gδ : Ω → ℝ := fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2
  let gε : Ω → ℝ := fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω
  let gerr : Ω → ℝ := fun ω ↦
    ν * ((run.errF k ω + run.errFs k ω) * (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hgδ_int : Integrable (E.indicator gδ) P :=
    ((integrable_delta_sq P reg k).const_mul (((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1))).congr
      (ae_of_all P fun ω ↦ by simp [gδ]) |>.indicator hE_amb
  have hgε_int : Integrable (E.indicator gε) P := by
    have heq : E.indicator gε =
        fun ω ↦ (((1 - ν) / 2) * (1 / run.inp.gamma - 1)) * E.indicator (run.barEps k) ω := by
      ext ω; by_cases h : ω ∈ E <;> simp [gε, h, mul_assoc]
    rw [heq]; exact hε_ind_int.const_mul _
  have hgerr_raw_int : Integrable gerr P :=
    (integrable_err_mul_compl_eventB reg hZO k).const_mul ν
  have hgerr_int : Integrable (E.indicator gerr) P := hgerr_raw_int.indicator hE_amb
  have hdΦ_int :
      Integrable (E.indicator (fun ω ↦
        lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω)) P := by
    have heq :
        E.indicator (fun ω ↦
          lyapunovPhi reg ν μ (k + 1) (k + 1) ω - lyapunovPhi reg ν μ k k ω) =
        E.indicator (lyapunovPhi reg ν μ (k + 1) (k + 1)) -
          E.indicator (lyapunovPhi reg ν μ k k) := by
      ext ω; by_cases h : ω ∈ E <;> simp [h]
    rw [heq]; exact hint_next.sub hint_cur
  have hpwise : ∀ ω,
      E.indicator (fun ω' ↦
        lyapunovPhi reg ν μ (k + 1) (k + 1) ω' - lyapunovPhi reg ν μ k k ω') ω ≤
      (E.indicator gδ + E.indicator gε + E.indicator gerr) ω := fun ω ↦ by
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h, Pi.add_apply, gδ, gε, gerr]
      obtain ⟨hmu_ω, hth_ω⟩ := hE_stab ω h
      linarith [lyapunovPhi_diff_le_indicator_compl_eventB_of_barMu_eq reg hν hmu_ω hth_ω]
    · simp [h]
  have hce_mono := condExp_mono (m := run.ℱ_half k) hdΦ_int
    ((hgδ_int.add hgε_int).add hgerr_int) (ae_of_all P hpwise)
  have hce_add1 := condExp_add (hgδ_int.add hgε_int) hgerr_int (run.ℱ_half k)
  have hce_add2 := condExp_add hgδ_int hgε_int (run.ℱ_half k)
  have hce_gδ : P[E.indicator gδ | run.ℱ_half k] = E.indicator gδ :=
    condExp_of_stronglyMeasurable (run.ℱ_half.le k)
      (((measurable_const.mul
        (((reg.measurable_delta k).mono (run.h_filt_half k) le_rfl).pow_const 2)).indicator
        hE_meas).stronglyMeasurable) hgδ_int
  have hce_gε : P[E.indicator gε | run.ℱ_half k] = E.indicator gε :=
    condExp_of_stronglyMeasurable (run.ℱ_half.le k)
      (((measurable_const.mul
        ((reg.measurable_barEps k).mono (run.h_filt_half k) le_rfl)).indicator
        hE_meas).stronglyMeasurable) hgε_int
  have hce_ind_err := condExp_indicator hgerr_raw_int hE_meas
  have hce_smul_err :
      P[gerr | run.ℱ_half k] =ᵐ[P]
        ν • P[fun ω ↦ (run.errF k ω + run.errFs k ω) *
          (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω | run.ℱ_half k] :=
    condExp_smul ν _ (run.ℱ_half k)
  have herr_tail := condExp_err_mul_compl_eventB_le reg hZO k
  have hcoeff := drift_barEps_add_sqrt_pf_nonpos hν hpf
  filter_upwards [hce_mono, hce_add1, hce_add2, hce_ind_err, hce_smul_err, herr_tail] with
    ω hmon ha1 ha2 hind hsmul htail
  rw [hce_gδ, hce_gε] at ha2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hsmul
  have hdrift : E.indicator gε ω + E.indicator (P[gerr | run.ℱ_half k]) ω ≤ 0 := by
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h, gε]
      have hm := mul_le_mul_of_nonneg_left htail hν0.le
      have hc := mul_le_mul_of_nonneg_right hcoeff (run.barEps_pos k ω).le
      linarith
    · simp [h]
  linarith

/-- Pre-iteration `ℱ_{k-1}`-conditioned one-step Lyapunov reduction when `K̄(ω) ≤ k` everywhere
and the stabilized merit parameter `μ̄_{K̄(ω)}(ω)` is `ℱ_{k-1}`-measurable:
`𝔼[Φ^{k+1}_{μ̄_{K̄}, θ_{k+1}} ∣ ℱ_{k-1}] - Φ^k_{μ̄_{K̄}, θ_k} ≤ ((1 - ν) / 2) (1 / γ² - 1) Δ_k²`
almost surely. -/
theorem condExp_prev_lyapunovPhi_diff_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {KBar : Ω → ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run KBar muHat)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    {k : ℕ} (hK : ∀ ω, KBar ω ≤ k)
    (hmu_meas : Measurable[run.ℱ_prev k] (fun ω ↦ run.barMu (KBar ω) ω))
    (hint_cur : Integrable (fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω) P)
    (hint_next : Integrable
      (fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω) P) :
    P[fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω | run.ℱ_prev k] -
        (fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω) ≤ᵐ[P]
      fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 := by
  obtain ⟨hν0, _, _, _, _⟩ := isLyapunovWeight_algebra hν
  let Φk : Ω → ℝ := fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω
  let Φk1 : Ω → ℝ := fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) (k + 1) (k + 1) ω
  have hΦk_smeas : StronglyMeasurable[run.ℱ_prev k] Φk :=
    (measurable_lyapunovPhi_of_measurable reg ν k k hmu_meas).stronglyMeasurable
  have hε_int : Integrable (run.barEps k) P := by
    refine ((hint_cur.sub (integrable_const (ν * reg.fInf))).const_mul (2 / (1 - ν))).mono'
      ((reg.measurable_barEps k).mono (run.ℱ_prev.le k) le_rfl).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (run.barEps_pos k ω)]
    exact barEps_le_of_lyapunovPhi reg hν (run.barMu_pos (KBar ω) ω).le k ω
  let gδ : Ω → ℝ := fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2
  let gε : Ω → ℝ := fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma - 1) * run.barEps k ω
  let gerr : Ω → ℝ := fun ω ↦
    ν * ((run.errF k ω + run.errFs k ω) * (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hgδ_int : Integrable gδ P :=
    ((integrable_delta_sq P reg k).const_mul (((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1))).congr
      (ae_of_all P fun ω ↦ by simp [gδ])
  have hgε_int : Integrable gε P :=
    (hε_int.const_mul (((1 - ν) / 2) * (1 / run.inp.gamma - 1))).congr
      (ae_of_all P fun ω ↦ by simp [gε])
  have hgerr_int : Integrable gerr P :=
    (integrable_err_mul_compl_eventB reg hZO k).const_mul ν
  have hpwise : ∀ ω, (Φk1 - Φk) ω ≤ (gδ + gε + gerr) ω := fun ω ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Φk, Φk1, gδ, gε, gerr]
    linarith [lyapunovPhi_diff_le_indicator_compl_eventB reg hStab hν (hK ω)]
  have hhalf_le : P[Φk1 - Φk | run.ℱ_half k] ≤ᵐ[P] gδ := by
    have hmon := condExp_mono (m := run.ℱ_half k) (hint_next.sub hint_cur)
      ((hgδ_int.add hgε_int).add hgerr_int) (ae_of_all P hpwise)
    have ha1 := condExp_add (hgδ_int.add hgε_int) hgerr_int (run.ℱ_half k)
    have ha2 := condExp_add hgδ_int hgε_int (run.ℱ_half k)
    have hce_gδ : P[gδ | run.ℱ_half k] = gδ :=
      condExp_of_stronglyMeasurable (run.ℱ_half.le k)
        (measurable_const.mul
          (((reg.measurable_delta k).mono (run.h_filt_half k) le_rfl).pow_const
            2)).stronglyMeasurable hgδ_int
    have hce_gε : P[gε | run.ℱ_half k] = gε :=
      condExp_of_stronglyMeasurable (run.ℱ_half.le k)
        (measurable_const.mul
          ((reg.measurable_barEps k).mono (run.h_filt_half k) le_rfl)).stronglyMeasurable hgε_int
    have hsmul :
        P[gerr | run.ℱ_half k] =ᵐ[P]
          ν • P[fun ω ↦ (run.errF k ω + run.errFs k ω) *
            (run.eventB k)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω | run.ℱ_half k] :=
      condExp_smul ν _ (run.ℱ_half k)
    have htail := condExp_err_mul_compl_eventB_le reg hZO k
    have hcoeff := drift_barEps_add_sqrt_pf_nonpos hν hpf
    filter_upwards [hmon, ha1, ha2, hsmul, htail] with ω hmon_ω ha1_ω ha2_ω hsmul_ω htail_ω
    rw [hce_gδ, hce_gε] at ha2_ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gε] at ha1_ω ha2_ω hsmul_ω
    have hm := mul_le_mul_of_nonneg_left htail_ω hν0.le
    have hc := mul_le_mul_of_nonneg_right hcoeff (run.barEps_pos k ω).le
    linarith
  have hprev_mono := condExp_mono (m := run.ℱ_prev k) integrable_condExp hgδ_int hhalf_le
  have htower :
      P[P[Φk1 - Φk | run.ℱ_half k] | run.ℱ_prev k] =ᵐ[P] P[Φk1 - Φk | run.ℱ_prev k] :=
    condExp_condExp_of_le (run.h_filt_half k) (run.ℱ_half.le k)
  have hce_gδ_prev : P[gδ | run.ℱ_prev k] = gδ :=
    condExp_of_stronglyMeasurable (run.ℱ_prev.le k)
      (measurable_const.mul ((reg.measurable_delta k).pow_const 2)).stronglyMeasurable hgδ_int
  have hce_sub : P[Φk1 - Φk | run.ℱ_prev k] =ᵐ[P]
      P[Φk1 | run.ℱ_prev k] - P[Φk | run.ℱ_prev k] :=
    condExp_sub hint_next hint_cur (run.ℱ_prev k)
  have hce_Φk : P[Φk | run.ℱ_prev k] = Φk :=
    condExp_of_stronglyMeasurable (run.ℱ_prev.le k) hΦk_smeas hint_cur
  filter_upwards [hprev_mono, htower, hce_sub] with ω hmon_ω htow_ω hsub_ω
  rw [hce_gδ_prev] at hmon_ω
  rw [hce_Φk] at hsub_ω
  simp only [Pi.sub_apply] at hsub_ω ⊢
  dsimp only [Φk1, Φk, gδ] at hmon_ω htow_ω hsub_ω
  linarith

/-- Deterministic-stabilization specialization of `condExp_prev_lyapunovPhi_diff_le`: when
`MeritStabilizes run (fun _ ↦ K₀) muHat` holds for a deterministic index `K₀` and `K₀ < k`,
`barMu_{K₀}` is automatically `ℱ_{k-1}`-measurable and the `ℱ_{k-1}`-conditioned one-step
Lyapunov recursion holds. -/
theorem condExp_prev_lyapunovPhi_diff_le_of_lt
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {K₀ : ℕ} {muHat ν : ℝ}
    (hStab : MeritStabilizes run (fun _ ↦ K₀) muHat)
    (hZO : IsZerothOrderOracle run P)
    (hν : IsLyapunovWeight run.inp ν)
    (hpf : run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2)
    {k : ℕ} (hk : K₀ < k)
    (hint_cur : Integrable (fun ω ↦ lyapunovPhi reg ν (run.barMu K₀ ω) k k ω) P)
    (hint_next : Integrable (fun ω ↦ lyapunovPhi reg ν (run.barMu K₀ ω) (k + 1) (k + 1) ω) P) :
    P[fun ω ↦ lyapunovPhi reg ν (run.barMu K₀ ω) (k + 1) (k + 1) ω | run.ℱ_prev k] -
        (fun ω ↦ lyapunovPhi reg ν (run.barMu K₀ ω) k k ω) ≤ᵐ[P]
      fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta k ω) ^ 2 := by
  have hmu_meas : Measurable[run.ℱ_prev k] (run.barMu K₀) :=
    (reg.measurable_barMu K₀).mono
      ((run.h_filt_next K₀).trans (run.ℱ_prev.mono (Nat.succ_le_of_lt hk))) le_rfl
  exact condExp_prev_lyapunovPhi_diff_le reg hStab hZO hν hpf (fun _ ↦ hk.le) hmu_meas
    hint_cur hint_next

end Papers.arxiv_2603_10230
