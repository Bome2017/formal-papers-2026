module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_40077.EpochPolicy
public import Papers.arxiv_2609_40077.RegretCalibration

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `O(\sqrt{n} \log^2 n)` Regret and Minimax Oracle Regret for Geometric Epoch Learning

This module completes the formalization of Section 7.3 of Gałązka and Wdowicka, *Robust and Learned
Online Matching in Growing Trees* (`arXiv:2609.40077v1`), building on `EpochPolicy` and
`RegretCalibration`:

1. **Asymptotic `O(\sqrt{n} \log^2 n)` regret rates**: using Mathlib's harmonic upper bound
   `harmonic_le_one_add_log`, we derive the explicit bound
   `geoRegretBound n ≤ 547 * Real.sqrt n * (Real.log n) ^ 2` for `n ≥ 4`, the asymptotic bound
   `geoRegretBound_isBigO`, and direct `O(\sqrt{n} \log^2 n)` worst-case mixture regret bounds on
   both the computable rational bisection policy `bisectGeoUpdatePolicy` and the ideal inverse
   policy `canonicalGeoUpdatePolicy`.
2. **Minimax oracle regret over all randomized policies**: `randWorstCaseMixtureRegret` and
   `minimaxOracleRegret` define the minimax oracle regret
   `\mathfrak{R}_n = \inf_A \sup_{\theta \in [0, 1]}
   (\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_{\theta,\mu} |M_n^A|)`
   over all measure-theoretic randomized nonanticipating online matching policies `(Ω, μ, A)`.
   Realizing `bisectGeoUpdatePolicy n` on the uniform `[0, 1]` product space via `coinMeasure n`
   and `OnlinePolicy.toRandPolicy`, we prove `\mathfrak{R}_n \le \mathrm{geoRegretBound}(n)`,
   `\mathfrak{R}_n = O(\sqrt{n} \log^2 n)`, and `\mathfrak{R}_n = o(n^{2/3})`.

## Main declarations

* `Papers.arxiv_2609_40077.one_le_log_of_four_le`: lower bound `1 ≤ Real.log n` for `n ≥ 4`.
* `Papers.arxiv_2609_40077.geoRegretBound_le_mul_sqrt_mul_sq_log`,
  `Papers.arxiv_2609_40077.geoRegretBound_isBigO`: explicit and `Asymptotics.IsBigO`
  `O(\sqrt{n} \log^2 n)` bounds on `geoRegretBound`.
* `Papers.arxiv_2609_40077.worstCaseMixtureRegret_bisectGeoUpdatePolicy_le`,
  `Papers.arxiv_2609_40077.worstCaseMixtureRegret_canonicalGeoUpdatePolicy_le`,
  `Papers.arxiv_2609_40077.isBigO_worstCaseMixtureRegret_bisectGeoUpdatePolicy`,
  `Papers.arxiv_2609_40077.isBigO_worstCaseMixtureRegret_canonicalGeoUpdatePolicy`:
  finite-horizon and asymptotic `O(\sqrt{n} \log^2 n)` worst-case mixture regret bounds for
  `bisectGeoUpdatePolicy` and `canonicalGeoUpdatePolicy`.
* `Papers.arxiv_2609_40077.randWorstCaseMixtureRegret`,
  `Papers.arxiv_2609_40077.randWorstCaseMixtureRegret_def`,
  `Papers.arxiv_2609_40077.randWorstCaseMixtureRegret_nonneg`,
  `Papers.arxiv_2609_40077.randWorstCaseMixtureRegret_le`,
  `Papers.arxiv_2609_40077.sub_le_randWorstCaseMixtureRegret`,
  `Papers.arxiv_2609_40077.randWorstCaseMixtureRegret_toRandPolicy`:
  worst-case mixture regret of general randomized nonanticipating policies and behavioral
  coin-flip realization.
* `Papers.arxiv_2609_40077.minimaxOracleRegret`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_def`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_nonneg`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_le_worstCaseMixtureRegret`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_le_geoRegretBound`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_le_mul_sqrt_mul_sq_log`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_isBigO`,
  `Papers.arxiv_2609_40077.minimaxOracleRegret_isLittleO_rpow_two_thirds`:
  minimax oracle regret `\mathfrak{R}_n` over all randomized nonanticipating policies, its
  `O(\sqrt{n} \log^2 n)` upper bound, and `\mathfrak{R}_n = o(n^{2/3})`.

## Source correspondence

* `\label{thm:epoch}` (Theorem 7.3), `\label{eq:epoch-rate}`:
  `geoRegretBound_le_mul_sqrt_mul_sq_log`, `geoRegretBound_isBigO`,
  `worstCaseMixtureRegret_bisectGeoUpdatePolicy_le`,
  `worstCaseMixtureRegret_canonicalGeoUpdatePolicy_le`,
  `isBigO_worstCaseMixtureRegret_bisectGeoUpdatePolicy`,
  `isBigO_worstCaseMixtureRegret_canonicalGeoUpdatePolicy`.
* `\label{sec:epoch}` (Section 7.3, minimax oracle regret):
  `randWorstCaseMixtureRegret`, `minimaxOracleRegret`,
  `minimaxOracleRegret_le_geoRegretBound`, `minimaxOracleRegret_le_mul_sqrt_mul_sq_log`,
  `minimaxOracleRegret_isBigO`, `minimaxOracleRegret_isLittleO_rpow_two_thirds`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Asymptotic `O(\sqrt{n} \log^2 n)` regret bounds for geometric epoch learning -/

/-- For every `n ≥ 4`, the natural logarithm `\log n` is at least `1`. -/
theorem one_le_log_of_four_le {n : ℕ} (hn4 : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h4 : (harmonic 4 : ℝ) ≤ 1 + Real.log ((4 : ℕ) : ℝ) := harmonic_le_one_add_log 4
  have hharm4 : (harmonic 4 : ℝ) = 25 / 12 := by
    rw [harmonic_eq_sum_Icc]
    norm_num [Finset.sum_Icc_succ_top]
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    push_cast at h4
    linarith
  refine le_trans hlog4 (Real.log_le_log (by norm_num) ?_)
  exact_mod_cast hn4

/-- Explicit finite-horizon `O(\sqrt{n} \log^2 n)` bound on `geoRegretBound`: for every `n ≥ 4`,
`geoRegretBound n ≤ 547 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2`. -/
theorem geoRegretBound_le_mul_sqrt_mul_sq_log {n : ℕ} (hn4 : 4 ≤ n) :
    geoRegretBound n ≤ 547 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
  have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
    have hle : (3 : ℝ) ≤ 2 ^ 2 := by norm_num
    have hsq := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hterm : ∀ t ∈ Finset.Ico 4 n,
      epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n *
        (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) ≤
      (272 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * (t : ℝ)⁻¹ := by
    intro t ht
    have ht4 : 4 ≤ t := (Finset.mem_Ico.mp ht).1
    have htn : t < n := (Finset.mem_Ico.mp ht).2
    have ht_real : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have htn_real : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt htn)
    have ht_pos : 0 < (t : ℝ) := by linarith
    have hsqrt_t_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hsqrt_t_le_n : Real.sqrt (t : ℝ) ≤ (n : ℝ) := by
      have h1 : Real.sqrt (t : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt htn_real
      have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * 1 ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge_one (Real.sqrt_nonneg _)
        rwa [mul_one, Real.mul_self_sqrt hn_pos.le] at hsq
      exact le_trans h1 h2
    have hinv_n_le : 1 / (n : ℝ) ≤ 1 / Real.sqrt (t : ℝ) :=
      one_div_le_one_div_of_le hsqrt_t_pos hsqrt_t_le_n
    have heps : epochErrorBound (lastEpoch t) n ≤ 17 / Real.sqrt (t : ℝ) := by
      have h1 := epochErrorBound_lastEpoch_le (n := n) ht4
      have h17 :
          16 / Real.sqrt (t : ℝ) + 1 / Real.sqrt (t : ℝ) = 17 / Real.sqrt (t : ℝ) := by ring
      linarith
    have hsens : sensitivityFactor (t + 1) n ≤ 2 * Real.sqrt (n : ℝ) / Real.sqrt (t : ℝ) := by
      have h1 := sensitivityFactor_succ_le_two_mul_sqrt ht4 htn
      rw [Real.sqrt_div hn_pos.le, mul_div_assoc'] at h1
      exact h1
    have hprod12 :
        epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n ≤
          34 * Real.sqrt (n : ℝ) * (t : ℝ)⁻¹ := by
      have hmul := mul_le_mul heps hsens
        (sensitivityFactor_nonneg (by omega)) (by positivity)
      have hsimp :
          (17 / Real.sqrt (t : ℝ)) * (2 * Real.sqrt (n : ℝ) / Real.sqrt (t : ℝ)) =
            34 * Real.sqrt (n : ℝ) * (t : ℝ)⁻¹ := by
        rw [div_mul_div_comm, Real.mul_self_sqrt ht_pos.le]
        ring
      linarith
    have hharm_le : (harmonic (t - 1) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
      have h1 : (harmonic (t - 1) : ℝ) ≤ 1 + Real.log ((t - 1 : ℕ) : ℝ) :=
        harmonic_le_one_add_log (t - 1)
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < t - 1)
      have h2 : Real.log ((t - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        refine Real.log_le_log ht1_pos ?_
        exact_mod_cast (by omega : t - 1 ≤ n)
      linarith
    have hfactor3 : 4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ) ≤ 8 * Real.log (n : ℝ) := by
      have h1 : Real.sqrt 3 * (harmonic (t - 1) : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) :=
        mul_le_mul hsqrt3_le hharm_le (harmonic_real_nonneg _) (by norm_num)
      linarith
    have hfactor3_nonneg : 0 ≤ 4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ) :=
      add_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (harmonic_real_nonneg _))
    have hmul3 := mul_le_mul hprod12 hfactor3 hfactor3_nonneg (by positivity)
    have hring :
        (34 * Real.sqrt (n : ℝ) * (t : ℝ)⁻¹) * (8 * Real.log (n : ℝ)) =
          (272 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * (t : ℝ)⁻¹ := by ring
    linarith
  have hsum_inv : ∑ t ∈ Finset.Ico 4 n, (t : ℝ)⁻¹ ≤ 2 * Real.log (n : ℝ) := by
    have hsub : Finset.Ico 4 n ⊆ Finset.Icc 1 n := by
      intro t ht
      simp only [Finset.mem_Ico, Finset.mem_Icc] at ht ⊢
      omega
    have hle_harm : ∑ t ∈ Finset.Ico 4 n, (t : ℝ)⁻¹ ≤ (harmonic n : ℝ) := by
      have hcast : (harmonic n : ℝ) = ∑ t ∈ Finset.Icc 1 n, (t : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      rw [hcast]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    have hharm_n : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
    linarith
  have hsum_bound :
      ∑ t ∈ Finset.Ico 4 n,
        epochErrorBound (lastEpoch t) n * sensitivityFactor (t + 1) n *
          (4 + Real.sqrt 3 * (harmonic (t - 1) : ℝ)) ≤
      544 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum_inv
      (by positivity : 0 ≤ 272 * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    linarith
  have h3_bound : (3 : ℝ) ≤ 3 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hsq_ge_one : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hprod_ge_one : 1 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hsqrt_ge_one hsq_ge_one
    linarith
  rw [geoRegretBound_def]
  linarith

/-- The finite-horizon geometric-update regret bound satisfies
`\mathrm{geoRegretBound}(n) = O(\sqrt{n} \log^2 n)` as `n \to \infty`. -/
theorem geoRegretBound_isBigO :
    geoRegretBound =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 547 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hnonneg_lhs : 0 ≤ geoRegretBound n := geoRegretBound_nonneg n
  have hnonneg_rhs : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs, ← mul_assoc]
  exact geoRegretBound_le_mul_sqrt_mul_sq_log hn4

/-- Finite-horizon bound on `worstCaseMixtureRegret` for the computable rational bisection
geometric-update policy `bisectGeoUpdatePolicy`: for every `n ≥ 4`,
`worstCaseMixtureRegret n (bisectGeoUpdatePolicy n) ≤ geoRegretBound n`. -/
theorem worstCaseMixtureRegret_bisectGeoUpdatePolicy_le {n : ℕ} (hn4 : 4 ≤ n) :
    worstCaseMixtureRegret n (bisectGeoUpdatePolicy n) ≤ geoRegretBound n :=
  worstCaseMixtureRegret_le (fun θ hθ0 hθ1 ↦
    optOn_sub_expectedMatchingCard_bisectGeoUpdatePolicy_le hn4 θ hθ0 hθ1)

/-- Finite-horizon bound on `worstCaseMixtureRegret` for `canonicalGeoUpdatePolicy`: for every
`n ≥ 4`, `worstCaseMixtureRegret n (canonicalGeoUpdatePolicy n) ≤ geoRegretBound n`. -/
theorem worstCaseMixtureRegret_canonicalGeoUpdatePolicy_le {n : ℕ} (hn4 : 4 ≤ n) :
    worstCaseMixtureRegret n (canonicalGeoUpdatePolicy n) ≤ geoRegretBound n :=
  worstCaseMixtureRegret_le (fun θ hθ0 hθ1 ↦
    optOn_sub_expectedMatchingCard_canonicalGeoUpdatePolicy_le hn4 θ hθ0 hθ1)

/-- Asymptotic `O(\sqrt{n} \log^2 n)` worst-case mixture regret rate for the computable rational
bisection geometric-update policy `bisectGeoUpdatePolicy`. -/
theorem isBigO_worstCaseMixtureRegret_bisectGeoUpdatePolicy :
    (fun n : ℕ ↦ worstCaseMixtureRegret n (bisectGeoUpdatePolicy n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 547 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hnonneg_lhs : 0 ≤ worstCaseMixtureRegret n (bisectGeoUpdatePolicy n) :=
    worstCaseMixtureRegret_nonneg n _
  have hnonneg_rhs : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs, ← mul_assoc]
  exact le_trans (worstCaseMixtureRegret_bisectGeoUpdatePolicy_le hn4)
    (geoRegretBound_le_mul_sqrt_mul_sq_log hn4)

/-- Asymptotic `O(\sqrt{n} \log^2 n)` worst-case mixture regret rate for
`canonicalGeoUpdatePolicy`. -/
theorem isBigO_worstCaseMixtureRegret_canonicalGeoUpdatePolicy :
    (fun n : ℕ ↦ worstCaseMixtureRegret n (canonicalGeoUpdatePolicy n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 547 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hnonneg_lhs : 0 ≤ worstCaseMixtureRegret n (canonicalGeoUpdatePolicy n) :=
    worstCaseMixtureRegret_nonneg n _
  have hnonneg_rhs : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs, ← mul_assoc]
  exact le_trans (worstCaseMixtureRegret_canonicalGeoUpdatePolicy_le hn4)
    (geoRegretBound_le_mul_sqrt_mul_sq_log hn4)

/-! ### 2. Minimax oracle regret `\mathfrak{R}_n` over all randomized online policies -/

/-- Worst-case mixture regret
`\sup_{\theta \in [0, 1]} (\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_{\theta,\mu} |M_n^A|)`
of a randomized nonanticipating online matching policy `A : RandOnlinePolicy Ω` over sample space
`(Ω, μ)` across the constant-parameter uniform--preferential attachment mixture family. -/
noncomputable def randWorstCaseMixtureRegret {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (μ : MeasureTheory.Measure Ω) (A : RandOnlinePolicy Ω) : ℝ :=
  sSup {r : ℝ | ∃ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
    r = optOn (mixtureLaw θ hθ0 hθ1) n -
      randExpectedMatchingCard (mixtureLaw θ hθ0 hθ1) μ A n}

/-- Definitional expansion of `randWorstCaseMixtureRegret`. -/
theorem randWorstCaseMixtureRegret_def {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (μ : MeasureTheory.Measure Ω) (A : RandOnlinePolicy Ω) :
    randWorstCaseMixtureRegret n μ A =
      sSup {r : ℝ | ∃ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
        r = optOn (mixtureLaw θ hθ0 hθ1) n -
          randExpectedMatchingCard (mixtureLaw θ hθ0 hθ1) μ A n} := by
  unfold randWorstCaseMixtureRegret
  rfl

/-- For every randomized policy `A : RandOnlinePolicy Ω` over a probability space `(Ω, μ)` and
horizon `n : ℕ`, its worst-case mixture regret `randWorstCaseMixtureRegret n μ A` is
nonnegative. -/
theorem randWorstCaseMixtureRegret_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A : RandOnlinePolicy Ω) :
    0 ≤ randWorstCaseMixtureRegret n μ A := by
  rw [randWorstCaseMixtureRegret_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨θ, hθ0, hθ1, rfl⟩
  exact sub_nonneg.mpr (randExpectedMatchingCard_le_optOn (mixtureLaw θ hθ0 hθ1) μ A n)

/-- If the regret of a randomized policy `(μ, A)` under `mixtureLaw θ hθ0 hθ1` is bounded above
by `B` uniformly for all `θ ∈ [0, 1]`, then `randWorstCaseMixtureRegret n μ A ≤ B`. -/
theorem randWorstCaseMixtureRegret_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : MeasureTheory.Measure Ω} {A : RandOnlinePolicy Ω} {B : ℝ}
    (hB : ∀ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
      optOn (mixtureLaw θ hθ0 hθ1) n -
        randExpectedMatchingCard (mixtureLaw θ hθ0 hθ1) μ A n ≤ B) :
    randWorstCaseMixtureRegret n μ A ≤ B := by
  rw [randWorstCaseMixtureRegret_def]
  refine csSup_le ⟨_, 0, le_rfl, zero_le_one, rfl⟩ ?_
  rintro _ ⟨θ, hθ0, hθ1, rfl⟩
  exact hB θ hθ0 hθ1

private lemma randExpectedMatchingCard_nonneg_aux {Ω : Type*} [MeasurableSpace Ω]
    (P : GrowthLaw) (μ : MeasureTheory.Measure Ω) (A : RandOnlinePolicy Ω) (n : ℕ) :
    0 ≤ randExpectedMatchingCard P μ A n := by
  rw [randExpectedMatchingCard_def]
  refine MeasureTheory.integral_nonneg (fun _ ↦ ?_)
  exact Finset.sum_nonneg (fun h _ ↦ mul_nonneg (histProb_nonneg P h) (Nat.cast_nonneg _))

private lemma optOn_le_natCast_aux (P : GrowthLaw) (n : ℕ) : optOn P n ≤ (n : ℝ) := by
  rw [optOn_eq_optInitValue']
  by_cases hn : 2 ≤ n
  · rw [optInitValue_def P hn]
    have h0 := optContValue_le_sub P n le_rfl initHistory ∅
    have h1 := optContValue_le_sub P n le_rfl initHistory Finset.univ
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]
      norm_num
    exact max_le (by linarith) (by linarith)
  · rw [optInitValue_of_lt P (lt_of_not_ge hn)]
    exact Nat.cast_nonneg n

/-- For every `θ ∈ [0, 1]`, the regret of a randomized policy `(μ, A)` under
`mixtureLaw θ hθ0 hθ1` is bounded above by `randWorstCaseMixtureRegret n μ A`. -/
theorem sub_le_randWorstCaseMixtureRegret {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : MeasureTheory.Measure Ω} {A : RandOnlinePolicy Ω}
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        randExpectedMatchingCard (mixtureLaw θ hθ0 hθ1) μ A n ≤
      randWorstCaseMixtureRegret n μ A := by
  rw [randWorstCaseMixtureRegret_def]
  refine le_csSup ?_ ⟨θ, hθ0, hθ1, rfl⟩
  refine ⟨(n : ℝ), ?_⟩
  rintro _ ⟨θ', hθ'0, hθ'1, rfl⟩
  have hopt := optOn_le_natCast_aux (mixtureLaw θ' hθ'0 hθ'1) n
  have hexp := randExpectedMatchingCard_nonneg_aux (mixtureLaw θ' hθ'0 hθ'1) μ A n
  linarith

/-- Realizing a behavioral policy `π : OnlinePolicy` on the `[0, 1]` product coin-flip space
`(Fin (n + 1) → unitInterval, coinMeasure n)` preserves its worst-case mixture regret. -/
theorem randWorstCaseMixtureRegret_toRandPolicy (n : ℕ) (π : OnlinePolicy) :
    randWorstCaseMixtureRegret n (coinMeasure n) (π.toRandPolicy n) =
      worstCaseMixtureRegret n π := by
  rw [randWorstCaseMixtureRegret_def, worstCaseMixtureRegret_def]
  congr 1
  ext r
  simp [randExpectedMatchingCard_toRandPolicy]

/-- Minimax oracle regret
`\mathfrak{R}_n = \inf_A \sup_{\theta \in [0, 1]}
(\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_{\theta,\mu} |M_n^A|)`
over all measure-theoretic randomized nonanticipating online matching policies `(Ω, μ, A)` that
know the horizon `n` but not the unknown constant parameter `θ ∈ [0, 1]`. -/
noncomputable def minimaxOracleRegret (n : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
    (_ : MeasureTheory.IsProbabilityMeasure μ) (A : RandOnlinePolicy Ω),
    m = randWorstCaseMixtureRegret n μ A}

/-- Definitional expansion of `minimaxOracleRegret`. -/
theorem minimaxOracleRegret_def (n : ℕ) :
    minimaxOracleRegret n =
      sInf {m : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (A : RandOnlinePolicy Ω),
        m = randWorstCaseMixtureRegret n μ A} := by
  unfold minimaxOracleRegret
  rfl

/-- For every horizon `n : ℕ`, the minimax oracle regret `\mathfrak{R}_n` is nonnegative. -/
theorem minimaxOracleRegret_nonneg (n : ℕ) : 0 ≤ minimaxOracleRegret n := by
  rw [minimaxOracleRegret_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨Ω, _, μ, _, A, rfl⟩
  exact randWorstCaseMixtureRegret_nonneg n μ A

/-- For every behavioral policy `π : OnlinePolicy` and horizon `n : ℕ`, the minimax oracle regret
`\mathfrak{R}_n` over all randomized nonanticipating policies is at most
`worstCaseMixtureRegret n π`. -/
theorem minimaxOracleRegret_le_worstCaseMixtureRegret (n : ℕ) (π : OnlinePolicy) :
    minimaxOracleRegret n ≤ worstCaseMixtureRegret n π := by
  rw [minimaxOracleRegret_def, ← randWorstCaseMixtureRegret_toRandPolicy n π]
  refine csInf_le ⟨0, ?_⟩ ⟨Fin (n + 1) → unitInterval, inferInstance, coinMeasure n,
    inferInstance, π.toRandPolicy n, rfl⟩
  rintro _ ⟨Ω, _, μ, _, A, rfl⟩
  exact randWorstCaseMixtureRegret_nonneg n μ A

/-- For every `n ≥ 4`, the minimax oracle regret `\mathfrak{R}_n` over all randomized
nonanticipating online policies is bounded above by `geoRegretBound n`, witnessed by the unit-cube
realization of the computable rational bisection policy `bisectGeoUpdatePolicy n`. -/
theorem minimaxOracleRegret_le_geoRegretBound {n : ℕ} (hn4 : 4 ≤ n) :
    minimaxOracleRegret n ≤ geoRegretBound n :=
  le_trans (minimaxOracleRegret_le_worstCaseMixtureRegret n (bisectGeoUpdatePolicy n))
    (worstCaseMixtureRegret_bisectGeoUpdatePolicy_le hn4)

/-- For every `n ≥ 4`, the minimax oracle regret satisfies
`\mathfrak{R}_n \le 547 \sqrt{n} \log^2 n`. -/
theorem minimaxOracleRegret_le_mul_sqrt_mul_sq_log {n : ℕ} (hn4 : 4 ≤ n) :
    minimaxOracleRegret n ≤ 547 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
  le_trans (minimaxOracleRegret_le_geoRegretBound hn4) (geoRegretBound_le_mul_sqrt_mul_sq_log hn4)

/-- The minimax oracle regret satisfies `\mathfrak{R}_n = O(\sqrt{n} \log^2 n)` as
`n \to \infty`. -/
theorem minimaxOracleRegret_isBigO :
    minimaxOracleRegret =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 547 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hnonneg_lhs : 0 ≤ minimaxOracleRegret n := minimaxOracleRegret_nonneg n
  have hnonneg_rhs : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs, ← mul_assoc]
  exact minimaxOracleRegret_le_mul_sqrt_mul_sq_log hn4

/-- For every `x ≥ 1`, `\sqrt{x} (\log x)^2 x^{1/18} \le 324 x^{2/3}`. -/
private lemma sqrt_mul_sq_log_mul_rpow_le {x : ℝ} (hx1 : 1 ≤ x) :
    Real.sqrt x * (Real.log x) ^ 2 * x ^ ((1 : ℝ) / 18) ≤ 324 * x ^ ((2 : ℝ) / 3) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hy_pos : 0 < x ^ ((1 : ℝ) / 18) := Real.rpow_pos_of_pos hx0 _
  have hlog_y : Real.log (x ^ ((1 : ℝ) / 18)) ≤ x ^ ((1 : ℝ) / 18) := by
    have h1 := Real.add_one_le_exp (Real.log (x ^ ((1 : ℝ) / 18)))
    rw [Real.exp_log hy_pos] at h1
    linarith
  have hlog_x : Real.log x ≤ 18 * x ^ ((1 : ℝ) / 18) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 18)) = ((1 : ℝ) / 18) * Real.log x :=
      Real.log_rpow hx0 ((1 : ℝ) / 18)
    linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsq_log : (Real.log x) ^ 2 ≤ 324 * x ^ ((1 : ℝ) / 9) := by
    have hmul := mul_self_le_mul_self hlog_nonneg hlog_x
    have hrpow_sq : (x ^ ((1 : ℝ) / 18)) ^ (2 : ℕ) = x ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    calc
      (Real.log x) ^ 2 = Real.log x * Real.log x := sq _
      _ ≤ (18 * x ^ ((1 : ℝ) / 18)) * (18 * x ^ ((1 : ℝ) / 18)) := hmul
      _ = 324 * (x ^ ((1 : ℝ) / 18)) ^ (2 : ℕ) := by ring
      _ = 324 * x ^ ((1 : ℝ) / 9) := by rw [hrpow_sq]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq_log (Real.sqrt_nonneg x)) hy_pos.le
  have hrpow_comb :
      Real.sqrt x * (324 * x ^ ((1 : ℝ) / 9)) * x ^ ((1 : ℝ) / 18) =
        324 * x ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    have hrew :
        x ^ ((1 : ℝ) / 2) * (324 * x ^ ((1 : ℝ) / 9)) * x ^ ((1 : ℝ) / 18) =
          324 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 9) * x ^ ((1 : ℝ) / 18)) := by ring
    rw [hrew, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  linarith

/-- The minimax oracle regret satisfies `\mathfrak{R}_n = o(n^{2/3})` as `n \to \infty`. -/
theorem minimaxOracleRegret_isLittleO_rpow_two_thirds :
    minimaxOracleRegret =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine Asymptotics.IsLittleO.of_bound (fun c hc ↦ ?_)
  let M : ℝ := 547 * 324 / c
  have hM_pos : 0 < M := div_pos (by norm_num) hc
  let N : ℕ := max 4 (Nat.ceil (M ^ (18 : ℕ)))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn
  have hnM : M ^ (18 : ℕ) ≤ (n : ℝ) := by
    have hceil : Nat.ceil (M ^ (18 : ℕ)) ≤ n := le_trans (le_max_right 4 _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hM_le_rpow : M ≤ (n : ℝ) ^ ((1 : ℝ) / 18) := by
    have h1 : (M ^ (18 : ℕ)) ^ ((1 : ℝ) / 18) ≤ (n : ℝ) ^ ((1 : ℝ) / 18) :=
      Real.rpow_le_rpow (by positivity) hnM (by positivity)
    have h2 : (M ^ (18 : ℕ)) ^ ((1 : ℝ) / 18) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      norm_num
    rwa [h2] at h1
  have hrpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 18) := Real.rpow_pos_of_pos hn_pos _
  have hnonneg_lhs : 0 ≤ minimaxOracleRegret n := minimaxOracleRegret_nonneg n
  have hnonneg_rhs : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn_pos.le _
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs]
  have hreg := minimaxOracleRegret_le_mul_sqrt_mul_sq_log hn4
  have hlog_rpow := sqrt_mul_sq_log_mul_rpow_le hn1
  have hreg_mul :
      minimaxOracleRegret n * (n : ℝ) ^ ((1 : ℝ) / 18) ≤
        547 * 324 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 := mul_le_mul_of_nonneg_right hreg hrpow_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlog_rpow (by norm_num : (0 : ℝ) ≤ 547)
    linarith
  have hMc : 547 * 324 = c * M := by
    dsimp [M]
    exact (mul_div_cancel₀ _ hc.ne').symm
  have htarget :
      547 * 324 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
        (c * (n : ℝ) ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 18) := by
    rw [hMc]
    have hmul := mul_le_mul_of_nonneg_left hM_le_rpow
      (mul_nonneg hc.le hnonneg_rhs)
    linarith
  exact le_of_mul_le_mul_right (le_trans hreg_mul htarget) hrpow_pos

end Papers.arxiv_2609_40077

end
