module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Uri Yechiali,
   "Equilibrium Joining Strategies for Queues in Two-Phase Random Environment",
   arXiv:2609.32345 (v1), https://arxiv.org/abs/2609.32345v1. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2609_32345.FullyObservable
public import Papers.arxiv_2609_32345.QbdMatrixGeometric

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Environment-Observable (EO) Two-Phase Queue: Conditional PASTA, Singular Limits, and Equilibria

Expected joining utilities, conditional PASTA equivalence, best-response equilibrium conditions and
their variational inequality characterization, rapid-oscillation and slow-transition singular
perturbation limits, complete equilibrium classifications in both limiting regimes, and the
numerical example algebraic identities for an `M/M/1`-type queue operating in a two-phase random
environment when arriving customers observe the environment phase but not the queue length.

## Main declarations

* **General EO expected utility and conditional PASTA**: `eoUtility`, `eoUtility_eq_palm`,
  `eoQbdUtility`, `summable_twoPhaseSojourn_mul_qbdStationaryDist`.
* **EO best-response equilibrium conditions**: `IsEoEquilibrium`,
  `isEoEquilibrium_iff_variational`.
* **Rapid-oscillation limit (`η₁, η₂ → ∞`, `η₁ / η₂ → C`)**: `eoRapidDist`, `eoRapidUtility`,
  `eoRapidUtility_eq_tsum_geom`, `eoRapidUtility_eq_series`, `tendsto_eoQbdUtility_rapid`,
  `eoRapidEquilibrium_case1`, `eoRapidEquilibrium_case2`, `isEoEquilibrium_eoRapidSymm`,
  `eoRapidEquilibrium_case3`.
* **Slow-transition limit (`η₁, η₂ → 0`, `η₁ / η₂ → C`)**: `eoSlowDist`, `eoSlowUtility`,
  `eoUtility_eoSlowDist_series`, `tendsto_eoQbdUtility_slow`, `eoSlowEquilibrium`,
  `eoSlowEquilibrium_mem_Icc`, `eoSlowEquilibrium_lt_mu_div_lam`,
  `isEoEquilibrium_eoSlowEquilibrium`, `eq_eoSlowEquilibrium_of_isEoEquilibrium`.
* **Numerical example identities**: `numExampleLam`, `numExampleMu`, `numExampleR`, `numExampleCw`,
  `numExampleC`, `numExample_ratioEnvMarginal`, `numExample_eoSlowEquilibrium`,
  `numExample_eoRapidEquilibrium_iff`, `numExample_eoRapidSymm`.

## Source correspondence

Corresponds to Konstantin Avrachenkov and Uri Yechiali, *"Equilibrium Joining Strategies for Queues
in Two-Phase Random Environment"*, `arXiv:2609.32345v1` (`StrategicEnvConfarxiv.tex`):
* Section 4 (`EO case: only the environment is observable`, lines 554–655):
  `eoUtility`, `eoUtility_eq_palm`, `eoQbdUtility`,
  `summable_twoPhaseSojourn_mul_qbdStationaryDist`, `IsEoEquilibrium`,
  `isEoEquilibrium_iff_variational`.
* Section 4.1 (`EO case: rapid oscillations of the environment`, lines 657–708):
  `eoRapidDist`, `eoRapidUtility`, `eoRapidUtility_eq_tsum_geom`, `eoRapidUtility_eq_series`,
  `tendsto_eoQbdUtility_rapid`, `eoRapidEquilibrium_case1`, `eoRapidEquilibrium_case2`,
  `isEoEquilibrium_eoRapidSymm`, `eoRapidEquilibrium_case3`.
* Section 4.2 (`EO case: very slow transitions between the environment phases`, lines 710–754):
  `eoSlowDist`, `eoSlowUtility`, `eoUtility_eoSlowDist_series`, `tendsto_eoQbdUtility_slow`,
  `eoSlowEquilibrium`, `eoSlowEquilibrium_mem_Icc`, `eoSlowEquilibrium_lt_mu_div_lam`,
  `isEoEquilibrium_eoSlowEquilibrium`, `eq_eoSlowEquilibrium_of_isEoEquilibrium`.
* Section 6 (`Numerical example`, lines 942–972):
  `numExampleLam`, `numExampleMu`, `numExampleR`, `numExampleCw`, `numExampleC`,
  `numExample_ratioEnvMarginal`, `numExample_eoSlowEquilibrium`,
  `numExample_eoRapidEquilibrium_iff`, `numExample_eoRapidSymm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_32345

open Filter Finset ProbabilityTheory
open scoped Matrix Topology

private lemma fin_two_eq_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma summable_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * r ^ n) := by
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  refine ((hasSum_succ_mul_geomQueueDist hr0 hr1).summable.mul_left (1 - r)⁻¹).congr fun n ↦ ?_
  rw [geomQueueDist_apply]
  field_simp [h1r]

/-! ### 1. General EO expected utility and conditional PASTA -/

section GeneralEoUtility

/-- Expected joining utility `R - c_w ∑' n, s_i(n) * (p i n / pEnv i)` in the environment-observable
(EO) queue when an arriving customer observes environment phase `i`. -/
@[expose] noncomputable def eoUtility (R cw : ℝ) (mu eta pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (i : Fin 2) : ℝ :=
  R - cw * ∑' n : ℕ, twoPhaseSojourn mu eta i n * (p i n / pEnv i)

theorem eoUtility_def (R cw : ℝ) (mu eta pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    eoUtility R cw mu eta pEnv p =
      fun i ↦ R - cw * ∑' n : ℕ, twoPhaseSojourn mu eta i n * (p i n / pEnv i) := rfl

@[simp, grind =] theorem eoUtility_apply (R cw : ℝ) (mu eta pEnv : Fin 2 → ℝ)
    (p : Fin 2 → ℕ → ℝ) (i : Fin 2) :
    eoUtility R cw mu eta pEnv p i =
      R - cw * ∑' n : ℕ, twoPhaseSojourn mu eta i n * (p i n / pEnv i) := rfl

/-- **Conditional PASTA identity**: in the environment-observable queue,
conditioning the Palm distribution on environment phase `i` cancels the phase arrival rate `lam i`
and overall arrival rate `avgRate pEnv lam`, so `eoUtility` written with Palm conditional
probabilities equals `eoUtility` written with time-stationary probabilities. -/
theorem eoUtility_eq_palm (R cw : ℝ) (lam mu eta pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    {i : Fin 2} (hlam : lam i ≠ 0) (hpEnv : pEnv i ≠ 0) (havg : avgRate pEnv lam ≠ 0) :
    eoUtility R cw mu eta pEnv p i =
      R - cw * ∑' n : ℕ, twoPhaseSojourn mu eta i n *
        (twoPhasePalmDist lam pEnv p i n / twoPhasePalmPhaseMarginal lam pEnv i) := by
  rw [eoUtility_apply]
  simp_rw [twoPhasePalmDist_div_phaseMarginal p _ hlam hpEnv havg]

/-- Expected joining utility in the EO queue under the exact matrix-geometric QBD stationary
distribution `qbdStationaryDist (fun j ↦ a j * lam j) mu eta` and stationary phase marginal
`twoPhaseEnvMarginal eta`. -/
@[expose] noncomputable def eoQbdUtility (R cw : ℝ) (lam mu eta a : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  eoUtility R cw mu eta (twoPhaseEnvMarginal eta)
    (qbdStationaryDist (fun j ↦ a j * lam j) mu eta) i

theorem eoQbdUtility_def (R cw : ℝ) (lam mu eta a : Fin 2 → ℝ) :
    eoQbdUtility R cw lam mu eta a = fun i ↦
      eoUtility R cw mu eta (twoPhaseEnvMarginal eta)
        (qbdStationaryDist (fun j ↦ a j * lam j) mu eta) i := rfl

@[simp, grind =] theorem eoQbdUtility_apply (R cw : ℝ) (lam mu eta a : Fin 2 → ℝ) (i : Fin 2) :
    eoQbdUtility R cw lam mu eta a i =
      eoUtility R cw mu eta (twoPhaseEnvMarginal eta)
        (qbdStationaryDist (fun j ↦ a j * lam j) mu eta) i := rfl

/-- Summability of the expected-sojourn series defining `eoQbdUtility` under negative average
queue drift. -/
theorem summable_twoPhaseSojourn_mul_qbdStationaryDist {lam mu eta a : Fin 2 → ℝ}
    (heff : ∀ j, 0 ≤ a j * lam j) (hmu : ∀ j, 0 < mu j) (heta : ∀ j, 0 < eta j)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) (fun j ↦ a j * lam j) <
      avgRate (twoPhaseEnvMarginal eta) mu) (i : Fin 2) :
    Summable (fun n : ℕ ↦ twoPhaseSojourn mu eta i n *
      (qbdStationaryDist (fun j ↦ a j * lam j) mu eta i n / twoPhaseEnvMarginal eta i)) := by
  let effLam : Fin 2 → ℝ := fun j ↦ a j * lam j
  obtain ⟨r, ⟨hr0, hr1⟩, M, _, hpow⟩ :=
    exists_geom_bound_qbdRateMatrix_pow heff hmu heta hdrift
  have hp0_pos := qbdStationaryZero_pos heff hmu heta hdrift
  have hmin_pos : 0 < min (mu 0) (mu 1) := lt_min (hmu 0) (hmu 1)
  have hmarg_pos : 0 < twoPhaseEnvMarginal eta i := twoPhaseEnvMarginal_pos heta i
  have heta_nn : ∀ j, 0 ≤ eta j := fun j ↦ (heta j).le
  let K : ℝ := (qbdStationaryZero effLam mu eta 0 + qbdStationaryZero effLam mu eta 1) * M /
    (min (mu 0) (mu 1) * twoPhaseEnvMarginal eta i)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (twoPhaseSojourn_pos hmu heta_nn i n).le
      (div_nonneg (qbdStationaryDist_nonneg heff hmu heta hdrift i n) hmarg_pos.le))
    (fun n ↦ ?_) ((summable_succ_mul_pow hr0.le hr1).mul_left K)
  have hp_le : qbdStationaryDist effLam mu eta i n ≤
      (qbdStationaryZero effLam mu eta 0 + qbdStationaryZero effLam mu eta 1) * (M * r ^ n) := by
    rw [qbdStationaryDist_def]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    calc qbdStationaryZero effLam mu eta 0 * (qbdRateMatrix effLam mu eta ^ n) 0 i +
            qbdStationaryZero effLam mu eta 1 * (qbdRateMatrix effLam mu eta ^ n) 1 i
        ≤ qbdStationaryZero effLam mu eta 0 * (M * r ^ n) +
            qbdStationaryZero effLam mu eta 1 * (M * r ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (hpow n 0 i) (hp0_pos 0).le)
            (mul_le_mul_of_nonneg_left (hpow n 1 i) (hp0_pos 1).le)
      _ = (qbdStationaryZero effLam mu eta 0 + qbdStationaryZero effLam mu eta 1) * (M * r ^ n) :=
          by ring
  have hs_le := twoPhaseSojourn_le_div_min hmu heta_nn i n
  have hs_nn := (twoPhaseSojourn_pos hmu heta_nn i n).le
  have hp_nn := qbdStationaryDist_nonneg heff hmu heta hdrift i n
  calc twoPhaseSojourn mu eta i n * (qbdStationaryDist effLam mu eta i n /
          twoPhaseEnvMarginal eta i)
      ≤ ((n + 1 : ℝ) / min (mu 0) (mu 1)) *
          (((qbdStationaryZero effLam mu eta 0 + qbdStationaryZero effLam mu eta 1) *
            (M * r ^ n)) / twoPhaseEnvMarginal eta i) :=
        mul_le_mul hs_le (div_le_div_of_nonneg_right hp_le hmarg_pos.le)
          (div_nonneg hp_nn hmarg_pos.le) (div_nonneg (by positivity) hmin_pos.le)
    _ = K * ((n + 1 : ℝ) * r ^ n) := by
        dsimp only [K]; ring

private lemma tendsto_eoQbdUtility_of_dominated {α : Type*} {l : Filter α} (R cw : ℝ)
    {lam mu a : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C θ M : ℝ}
    (heff : ∀ j, 0 ≤ a j * lam j) (hmu : ∀ j, 0 < mu j) (hC : 0 < C)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hev_pos : ∀ᶠ x in l, ∀ j, 0 < etaFam x j)
    (hev_drift : ∀ᶠ x in l, avgRate (twoPhaseEnvMarginal (etaFam x)) (fun j ↦ a j * lam j) <
      avgRate (twoPhaseEnvMarginal (etaFam x)) mu)
    (hev_geom : ∀ᶠ x in l, ∀ j n,
      qbdStationaryDist (fun j ↦ a j * lam j) mu (etaFam x) j n ≤ M * θ ^ n)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2)
    {sLim pLim : ℕ → ℝ} {uLim : ℝ}
    (hs_lim : ∀ n : ℕ, Tendsto (fun x ↦ twoPhaseSojourn mu (etaFam x) i n) l (𝓝 (sLim n)))
    (hp_lim : ∀ n : ℕ, Tendsto (fun x ↦
      qbdStationaryDist (fun j ↦ a j * lam j) mu (etaFam x) i n) l (𝓝 (pLim n)))
    (hu_eq : R - cw * ∑' n : ℕ, sLim n * (pLim n / ratioEnvMarginal C i) = uLim) :
    Tendsto (fun x ↦ eoQbdUtility R cw lam mu (etaFam x) a i) l (𝓝 uLim) := by
  let effLam : Fin 2 → ℝ := fun j ↦ a j * lam j
  have h1C_pos : 0 < 1 + C := by linarith
  have hpC_pos : 0 < ratioEnvMarginal C i := ratioEnvMarginal_pos hC i
  have hmarg_lim := tendsto_twoPhaseEnvMarginal_of_tendsto_div h1C_pos.ne'
    (hev_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have hmarg_i : Tendsto (fun x ↦ twoPhaseEnvMarginal (etaFam x) i) l
      (𝓝 (ratioEnvMarginal C i)) := tendsto_pi_nhds.mp hmarg_lim i
  have hev_marg : ∀ᶠ x in l, ratioEnvMarginal C i / 2 < twoPhaseEnvMarginal (etaFam x) i :=
    hmarg_i.eventually (lt_mem_nhds (half_lt_self hpC_pos))
  have hmin_pos : 0 < min (mu 0) (mu 1) := lt_min (hmu 0) (hmu 1)
  let K : ℝ := M / (min (mu 0) (mu 1) * (ratioEnvMarginal C i / 2))
  have htsum_lim :
      Tendsto (fun x ↦ ∑' n : ℕ, twoPhaseSojourn mu (etaFam x) i n *
          (qbdStationaryDist effLam mu (etaFam x) i n / twoPhaseEnvMarginal (etaFam x) i)) l
        (𝓝 (∑' n : ℕ, sLim n * (pLim n / ratioEnvMarginal C i))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_succ_mul_pow hθ0 hθ1).mul_left K)
      (fun n ↦ (hs_lim n).mul ((hp_lim n).div hmarg_i hpC_pos.ne')) ?_
    refine (hev_pos.and (hev_drift.and (hev_marg.and hev_geom))).mono fun x hx n ↦ ?_
    rcases hx with ⟨hx_pos, hx_drift, hx_marg, hx_geom⟩
    have hx_nn : ∀ j, 0 ≤ etaFam x j := fun j ↦ (hx_pos j).le
    have hs_nn := (twoPhaseSojourn_pos hmu hx_nn i n).le
    have hp_nn := qbdStationaryDist_nonneg heff hmu hx_pos hx_drift i n
    have hmarg_x_pos : 0 < twoPhaseEnvMarginal (etaFam x) i :=
      twoPhaseEnvMarginal_pos hx_pos i
    have hhalf_pos : 0 < ratioEnvMarginal C i / 2 := half_pos hpC_pos
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs_nn (div_nonneg hp_nn hmarg_x_pos.le))]
    have hdiv_le : qbdStationaryDist effLam mu (etaFam x) i n / twoPhaseEnvMarginal (etaFam x) i ≤
        (M * θ ^ n) / (ratioEnvMarginal C i / 2) :=
      (div_le_div_of_nonneg_right (hx_geom i n) hmarg_x_pos.le).trans
        (div_le_div_of_nonneg_left (hp_nn.trans (hx_geom i n)) hhalf_pos hx_marg.le)
    calc twoPhaseSojourn mu (etaFam x) i n *
            (qbdStationaryDist effLam mu (etaFam x) i n / twoPhaseEnvMarginal (etaFam x) i)
        ≤ ((n + 1 : ℝ) / min (mu 0) (mu 1)) *
            ((M * θ ^ n) / (ratioEnvMarginal C i / 2)) :=
          mul_le_mul (twoPhaseSojourn_le_div_min hmu hx_nn i n) hdiv_le
            (div_nonneg hp_nn hmarg_x_pos.le) (div_nonneg (by positivity) hmin_pos.le)
      _ = K * ((n + 1 : ℝ) * θ ^ n) := by dsimp only [K]; ring
  have hutil_lim :=
    (tendsto_const_nhds (x := R)).sub ((tendsto_const_nhds (x := cw)).mul htsum_lim)
  rw [hu_eq] at hutil_lim
  exact hutil_lim

end GeneralEoUtility

/-! ### 2. EO best-response equilibrium conditions -/

section EoEquilibrium

/-- Best-response equilibrium condition for an environment-observable
(EO) two-phase strategy `a : Fin 2 → ℝ` with respect to phase-dependent joining utilities
`U : Fin 2 → (Fin 2 → ℝ) → ℝ`. -/
@[expose] def IsEoEquilibrium (U : Fin 2 → (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ) : Prop :=
  (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i, (a i = 0 → U i a ≤ 0) ∧ (a i ∈ Set.Ioo (0 : ℝ) 1 → U i a = 0) ∧ (a i = 1 → 0 ≤ U i a)

theorem isEoEquilibrium_def (U : Fin 2 → (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ) :
    IsEoEquilibrium U a ↔
      (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ i, (a i = 0 → U i a ≤ 0) ∧ (a i ∈ Set.Ioo (0 : ℝ) 1 → U i a = 0) ∧
          (a i = 1 → 0 ≤ U i a) := Iff.rfl

@[simp, grind =] theorem isEoEquilibrium_iff {U : Fin 2 → (Fin 2 → ℝ) → ℝ} {a : Fin 2 → ℝ} :
    IsEoEquilibrium U a ↔
      (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ i, (a i = 0 → U i a ≤ 0) ∧ (a i ∈ Set.Ioo (0 : ℝ) 1 → U i a = 0) ∧
          (a i = 1 → 0 ≤ U i a) := Iff.rfl

/-- Variational inequality characterization of `IsEoEquilibrium`: `a ∈ [0, 1]^2` is an EO
best-response equilibrium iff `0 ≤ (a i - b) * U i a` for every phase `i` and every alternative
joining probability `b ∈ [0, 1]`. -/
theorem isEoEquilibrium_iff_variational {U : Fin 2 → (Fin 2 → ℝ) → ℝ} {a : Fin 2 → ℝ} :
    IsEoEquilibrium U a ↔
      (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ i (b : ℝ), b ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ (a i - b) * U i a := by
  rw [isEoEquilibrium_iff]
  refine and_congr_right fun ha ↦ ⟨fun hbr i b hb ↦ ?_, fun hvar i ↦ ⟨fun h0 ↦ ?_, fun hoo ↦ ?_,
    fun h1 ↦ ?_⟩⟩
  · obtain ⟨h0, hoo, h1⟩ := hbr i
    rcases eq_or_lt_of_le (ha i).1 with ha0 | hapos
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hb.1]) (h0 ha0.symm)
    · rcases eq_or_lt_of_le (ha i).2 with ha1 | halt1
      · exact mul_nonneg (by linarith [hb.2]) (h1 ha1)
      · rw [hoo ⟨hapos, halt1⟩, mul_zero]
  · have h := hvar i 1 ⟨zero_le_one, le_rfl⟩
    rw [h0] at h
    linarith
  · have h0 := hvar i 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hvar i 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_zero] at h0
    have hge : 0 ≤ U i a := nonneg_of_mul_nonneg_right h0 hoo.1
    have hle : U i a ≤ 0 := by
      have hneg : 0 ≤ (1 - a i) * (-U i a) := by linarith
      linarith [nonneg_of_mul_nonneg_right hneg (sub_pos.mpr hoo.2)]
    exact le_antisymm hle hge
  · have h := hvar i 0 ⟨le_rfl, zero_le_one⟩
    rw [h1, sub_zero, one_mul] at h
    exact h

end EoEquilibrium

/-! ### 3. EO rapid oscillations of the environment (Subsection 4.1) -/

section EoRapidOscillations

/-- Product-form stationary distribution `p_{in} = p_{i•} (1 - ρ̄) ρ̄^n` in the EO rapid-oscillation
limit, where `ρ̄ = avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) /
avgRate (ratioEnvMarginal C) mu`. -/
@[expose] noncomputable def eoRapidDist (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ) (i : Fin 2)
    (n : ℕ) : ℝ :=
  ratioEnvMarginal C i *
    geomQueueDist
      (avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) / avgRate (ratioEnvMarginal C) mu) n

theorem eoRapidDist_def (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ) :
    eoRapidDist lam mu C a = fun i n ↦ ratioEnvMarginal C i *
      geomQueueDist
        (avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) / avgRate (ratioEnvMarginal C) mu) n :=
  rfl

@[simp, grind =] theorem eoRapidDist_apply (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ)
    (i : Fin 2) (n : ℕ) :
    eoRapidDist lam mu C a i n = ratioEnvMarginal C i *
      geomQueueDist
        (avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) / avgRate (ratioEnvMarginal C) mu) n :=
  rfl

/-- Limiting expected joining utility `R - c_w / (μ̄ - λ̄)` in the EO rapid-oscillation regime,
independent of the observed environment phase `i`. -/
@[expose] noncomputable def eoRapidUtility (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ)
    (a : Fin 2 → ℝ) : ℝ :=
  R - cw / (avgRate (ratioEnvMarginal C) mu - avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j))

theorem eoRapidUtility_def (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ) :
    eoRapidUtility R cw lam mu C a =
      R - cw /
        (avgRate (ratioEnvMarginal C) mu - avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j)) :=
  rfl

/-- Geometric-moment series identity `R - (c_w / μ̄) ∑' n, (n + 1) * geomQueueDist (λ̄ / μ̄) n =
eoRapidUtility R cw lam mu C a` under rapid-oscillation stability `λ̄ < μ̄`. -/
theorem eoRapidUtility_eq_tsum_geom {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hmu : ∀ j, 0 < mu j) (heff : ∀ j, 0 ≤ a j * lam j) (hC : 0 < C)
    (hdrift : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) :
    R - (cw / avgRate (ratioEnvMarginal C) mu) *
      ∑' n : ℕ, (n + 1 : ℝ) *
        geomQueueDist
          (avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) /
            avgRate (ratioEnvMarginal C) mu) n =
      eoRapidUtility R cw lam mu C a := by
  let lamBar := avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j)
  let muBar := avgRate (ratioEnvMarginal C) mu
  have hmuBar_pos : 0 < muBar := avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hlamBar_nn : 0 ≤ lamBar := avgRate_nonneg (ratioEnvMarginal_nonneg hC.le) heff
  have hρ0 : 0 ≤ lamBar / muBar := div_nonneg hlamBar_nn hmuBar_pos.le
  have hρ1 : lamBar / muBar < 1 := (div_lt_one hmuBar_pos).mpr hdrift
  have hsub_ne : muBar - lamBar ≠ 0 := (sub_pos.mpr hdrift).ne'
  rw [tsum_succ_mul_geomQueueDist hρ0 hρ1, eoRapidUtility_def]
  change R - (cw / muBar) * (1 - lamBar / muBar)⁻¹ = R - cw / (muBar - lamBar)
  congr 1
  field_simp [hmuBar_pos.ne', hsub_ne]

/-- Series identity expressing `eoRapidUtility` from the rapid-oscillation sojourn times
`(n + 1) / μ̄` and conditional geometric stationary distribution `eoRapidDist`. -/
theorem eoRapidUtility_eq_series {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hmu : ∀ j, 0 < mu j) (heff : ∀ j, 0 ≤ a j * lam j) (hC : 0 < C)
    (hdrift : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) (i : Fin 2) :
    R - cw * ∑' n : ℕ,
      ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) *
        (eoRapidDist lam mu C a i n / ratioEnvMarginal C i) =
      eoRapidUtility R cw lam mu C a := by
  have hp_ne : ratioEnvMarginal C i ≠ 0 := (ratioEnvMarginal_pos hC i).ne'
  have hterm (n : ℕ) :
      ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) *
        (eoRapidDist lam mu C a i n / ratioEnvMarginal C i) =
      (avgRate (ratioEnvMarginal C) mu)⁻¹ * ((n + 1 : ℝ) *
        geomQueueDist
          (avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) /
            avgRate (ratioEnvMarginal C) mu) n) := by
    rw [eoRapidDist_apply, mul_div_cancel_left₀ _ hp_ne]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← mul_assoc, ← div_eq_mul_inv,
    eoRapidUtility_eq_tsum_geom hmu heff hC hdrift]

/-- **EO rapid-oscillation utility limit**: as `etaFam x 1 → ∞` with `etaFam x 0 / etaFam x 1 → C`
(`0 < C`) under rapid-oscillation stability `λ̄ < μ̄`, the exact QBD joining utility
`eoQbdUtility R cw lam mu (etaFam x) a i` converges to `eoRapidUtility R cw lam mu C a`. -/
theorem tendsto_eoQbdUtility_rapid {α : Type*} {l : Filter α} (R cw : ℝ)
    {lam mu a : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C : ℝ}
    (heff : ∀ j, 0 ≤ a j * lam j) (hmu : ∀ j, 0 < mu j) (hC : 0 < C)
    (hdrift : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu)
    (heta_pos : ∀ᶠ x in l, ∀ j, 0 < etaFam x j)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) :
    Tendsto (fun x ↦ eoQbdUtility R cw lam mu (etaFam x) a i) l
      (𝓝 (eoRapidUtility R cw lam mu C a)) := by
  let effLam : Fin 2 → ℝ := fun j ↦ a j * lam j
  have h1C_pos : 0 < 1 + C := by linarith
  have hmarg_lim := tendsto_twoPhaseEnvMarginal_of_tendsto_div h1C_pos.ne'
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have hev_drift : ∀ᶠ x in l, avgRate (twoPhaseEnvMarginal (etaFam x)) effLam <
      avgRate (twoPhaseEnvMarginal (etaFam x)) mu := by
    have hlim (r : Fin 2 → ℝ) :
        Tendsto (fun x ↦ avgRate (twoPhaseEnvMarginal (etaFam x)) r) l
          (𝓝 (avgRate (ratioEnvMarginal C) r)) := by
      simp_rw [avgRate_def]
      exact ((tendsto_pi_nhds.mp hmarg_lim 0).mul tendsto_const_nhds).add
        ((tendsto_pi_nhds.mp hmarg_lim 1).mul tendsto_const_nhds)
    exact (hlim effLam).eventually_lt (hlim mu) hdrift
  obtain ⟨θ, ⟨hθ0, hθ1⟩, M, _, hev_geom⟩ :=
    eventually_qbdStationaryDist_le_geom_rapid heff hmu hC hdrift heta_pos heta_top heta_ratio
  exact tendsto_eoQbdUtility_of_dominated R cw heff hmu hC hθ0.le hθ1 heta_pos hev_drift
    hev_geom heta_ratio i
    (tendsto_twoPhaseSojourn_rapid hmu hC heta_top heta_ratio i)
    (tendsto_qbdStationaryDist_rapid heff hmu hC hdrift heta_pos heta_top heta_ratio i)
    (eoRapidUtility_eq_series hmu heff hC hdrift i)

private lemma eoRapidUtility_pos_iff {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R)
    (hstab : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) :
    0 < eoRapidUtility R cw lam mu C a ↔
      avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
        avgRate (ratioEnvMarginal C) mu - cw / R := by
  have hsub_pos : 0 < avgRate (ratioEnvMarginal C) mu -
      avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) := sub_pos.mpr hstab
  rw [eoRapidUtility_def, sub_pos, div_lt_iff₀ hsub_pos]
  constructor
  · intro h
    have hlt : cw / R < avgRate (ratioEnvMarginal C) mu -
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) := (div_lt_iff₀ hR).mpr (by linarith)
    linarith
  · intro h
    have hlt : cw < (avgRate (ratioEnvMarginal C) mu -
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j)) * R := (div_lt_iff₀ hR).mp (by linarith)
    linarith

private lemma eoRapidUtility_neg_iff {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R)
    (hstab : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) :
    eoRapidUtility R cw lam mu C a < 0 ↔
      avgRate (ratioEnvMarginal C) mu - cw / R <
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) := by
  have hsub_pos : 0 < avgRate (ratioEnvMarginal C) mu -
      avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) := sub_pos.mpr hstab
  rw [eoRapidUtility_def, sub_lt_zero, lt_div_iff₀ hsub_pos]
  constructor
  · intro h
    have hlt : avgRate (ratioEnvMarginal C) mu -
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) < cw / R :=
      (lt_div_iff₀ hR).mpr (by linarith)
    linarith
  · intro h
    have hlt : (avgRate (ratioEnvMarginal C) mu -
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j)) * R < cw :=
      (lt_div_iff₀ hR).mp (by linarith)
    linarith

private lemma eoRapidUtility_eq_zero_iff {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R)
    (hstab : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) :
    eoRapidUtility R cw lam mu C a = 0 ↔
      avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) =
        avgRate (ratioEnvMarginal C) mu - cw / R := by
  have hsub_pos : 0 < avgRate (ratioEnvMarginal C) mu -
      avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) := sub_pos.mpr hstab
  rw [eoRapidUtility_def, sub_eq_zero, eq_div_iff hsub_pos.ne']
  constructor
  · intro h
    have heq : cw / R = avgRate (ratioEnvMarginal C) mu -
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) :=
      (div_eq_iff hR.ne').mpr (by linarith)
    linarith
  · intro h
    have heq : cw = (avgRate (ratioEnvMarginal C) mu -
        avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j)) * R :=
      (div_eq_iff hR.ne').mp (by linarith)
    linarith

/-- **EO rapid-oscillation equilibrium classification, Case 1**: when
`λ_max ≤ μ̄ - c_w / R`, all-joining `a = (1, 1)` is the unique EO best-response equilibrium. -/
theorem eoRapidEquilibrium_case1 {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hC : 0 < C)
    (hcase1 : avgRate (ratioEnvMarginal C) lam ≤ avgRate (ratioEnvMarginal C) mu - cw / R) :
    IsEoEquilibrium (fun _ b ↦ eoRapidUtility R cw lam mu C b) a ↔ a = fun _ ↦ 1 := by
  have hcwR : 0 < cw / R := div_pos hcw hR
  have hp_pos : ∀ i, 0 < ratioEnvMarginal C i := ratioEnvMarginal_pos hC
  constructor
  · rintro ⟨ha_mem, hbr⟩
    have hlam_le : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) ≤
        avgRate (ratioEnvMarginal C) lam := by
      simp only [avgRate_def]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hlam 0).le (ha_mem 0).2)
          (hp_pos 0).le)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hlam 1).le (ha_mem 1).2)
          (hp_pos 1).le)
    have hstab : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
        avgRate (ratioEnvMarginal C) mu := by linarith
    ext i
    by_contra hne1
    have hai_lt1 : a i < 1 := lt_of_le_of_ne (ha_mem i).2 hne1
    have hstrict : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
        avgRate (ratioEnvMarginal C) lam := by
      rcases fin_two_eq_cases i with rfl | rfl
      · simp only [avgRate_def]
        exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left ((mul_lt_iff_lt_one_left (hlam 0)).mpr hai_lt1) (hp_pos 0))
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hlam 1).le (ha_mem 1).2)
            (hp_pos 1).le)
      · simp only [avgRate_def]
        exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hlam 0).le (ha_mem 0).2)
            (hp_pos 0).le)
          (mul_lt_mul_of_pos_left ((mul_lt_iff_lt_one_left (hlam 1)).mpr hai_lt1) (hp_pos 1))
    have hupos : 0 < eoRapidUtility R cw lam mu C a :=
      (eoRapidUtility_pos_iff hR hstab).mpr (hstrict.trans_le hcase1)
    rcases eq_or_lt_of_le (ha_mem i).1 with ha0 | hapos
    · linarith [(hbr i).1 ha0.symm]
    · linarith [(hbr i).2.1 ⟨hapos, hai_lt1⟩]
  · rintro rfl
    have heq : (fun j : Fin 2 ↦ (1 : ℝ) * lam j) = lam := by ext j; exact one_mul (lam j)
    have hstab : avgRate (ratioEnvMarginal C) (fun j : Fin 2 ↦ (1 : ℝ) * lam j) <
        avgRate (ratioEnvMarginal C) mu := by rw [heq]; linarith
    have hunn : 0 ≤ eoRapidUtility R cw lam mu C (fun _ ↦ 1) := by
      rcases lt_or_eq_of_le hcase1 with hlt | heq_c
      · exact ((eoRapidUtility_pos_iff hR hstab).mpr (by rw [heq]; exact hlt)).le
      · exact ((eoRapidUtility_eq_zero_iff hR hstab).mpr (by rw [heq]; exact heq_c)).ge
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ ⟨fun h ↦ by norm_num at h,
      fun h ↦ by linarith [h.2], fun _ ↦ hunn⟩⟩

/-- **EO rapid-oscillation equilibrium classification, Case 2**: when
`0 ≤ μ̄ - c_w / R < λ_max`, a stable strategy `a ∈ [0, 1]^2` is an EO best-response equilibrium if
and only if `p_{1•} λ₁ a₁ + p_{2•} λ₂ a₂ = μ̄ - c_w / R`. -/
theorem eoRapidEquilibrium_case2 {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R)
    (hlow : 0 ≤ avgRate (ratioEnvMarginal C) mu - cw / R)
    (hhigh : avgRate (ratioEnvMarginal C) mu - cw / R < avgRate (ratioEnvMarginal C) lam)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hstab : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) :
    IsEoEquilibrium (fun _ b ↦ eoRapidUtility R cw lam mu C b) a ↔
      avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) =
        avgRate (ratioEnvMarginal C) mu - cw / R := by
  constructor
  · rintro ⟨_, hbr⟩
    refine (eoRapidUtility_eq_zero_iff hR hstab).mp ?_
    rcases lt_trichotomy (eoRapidUtility R cw lam mu C a) 0 with hneg | hzero | hpos
    · exfalso
      have ha0 (i : Fin 2) : a i = 0 := by
        rcases eq_or_lt_of_le (ha i).1 with h0 | hapos
        · exact h0.symm
        · rcases eq_or_lt_of_le (ha i).2 with h1 | halt1
          · linarith [(hbr i).2.2 h1]
          · linarith [(hbr i).2.1 ⟨hapos, halt1⟩]
      have hrate0 : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) = 0 := by
        simp [avgRate_def, ha0]
      have hgt := (eoRapidUtility_neg_iff hR hstab).mp hneg
      linarith
    · exact hzero
    · exfalso
      have ha1 (i : Fin 2) : a i = 1 := by
        rcases eq_or_lt_of_le (ha i).2 with h1 | halt1
        · exact h1
        · rcases eq_or_lt_of_le (ha i).1 with h0 | hapos
          · linarith [(hbr i).1 h0.symm]
          · linarith [(hbr i).2.1 ⟨hapos, halt1⟩]
      have hratemax : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) =
          avgRate (ratioEnvMarginal C) lam := by
        simp [avgRate_def, ha1]
      have hlt := (eoRapidUtility_pos_iff hR hstab).mp hpos
      linarith
  · intro heq
    have hu0 : eoRapidUtility R cw lam mu C a = 0 :=
      (eoRapidUtility_eq_zero_iff hR hstab).mpr heq
    exact ⟨ha, fun _ ↦ ⟨fun _ ↦ hu0.le, fun _ ↦ hu0, fun _ ↦ hu0.ge⟩⟩

/-- Existence of the symmetric equilibrium `a^* = (μ̄ - c_w / R) / λ_max` in Case 2 of the EO
rapid-oscillation regime. -/
theorem isEoEquilibrium_eoRapidSymm {R cw : ℝ} {lam mu : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hC : 0 < C)
    (hlow : 0 ≤ avgRate (ratioEnvMarginal C) mu - cw / R)
    (hhigh : avgRate (ratioEnvMarginal C) mu - cw / R < avgRate (ratioEnvMarginal C) lam) :
    IsEoEquilibrium (fun _ b ↦ eoRapidUtility R cw lam mu C b)
      (fun _ ↦ (avgRate (ratioEnvMarginal C) mu - cw / R) /
        avgRate (ratioEnvMarginal C) lam) := by
  let lamMax := avgRate (ratioEnvMarginal C) lam
  let muBar := avgRate (ratioEnvMarginal C) mu
  have hlamMax_pos : 0 < lamMax := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  let aStar : Fin 2 → ℝ := fun _ ↦ (muBar - cw / R) / lamMax
  have ha_mem : ∀ i, aStar i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨div_nonneg hlow hlamMax_pos.le, (div_le_one hlamMax_pos).mpr hhigh.le⟩
  have hrate : avgRate (ratioEnvMarginal C) (fun j ↦ aStar j * lam j) = muBar - cw / R := by
    simp only [aStar, avgRate_def]
    calc ratioEnvMarginal C 0 * ((muBar - cw / R) / lamMax * lam 0) +
            ratioEnvMarginal C 1 * ((muBar - cw / R) / lamMax * lam 1)
        = ((muBar - cw / R) / lamMax) *
            (ratioEnvMarginal C 0 * lam 0 + ratioEnvMarginal C 1 * lam 1) := by ring
      _ = ((muBar - cw / R) / lamMax) * lamMax := rfl
      _ = muBar - cw / R := div_mul_cancel₀ _ hlamMax_pos.ne'
  have hstab : avgRate (ratioEnvMarginal C) (fun j ↦ aStar j * lam j) < muBar := by
    rw [hrate]
    linarith [div_pos hcw hR]
  exact (eoRapidEquilibrium_case2 hR hlow hhigh ha_mem hstab).mpr hrate

/-- **EO rapid-oscillation equilibrium classification, Case 3**: when `μ̄ - c_w / R < 0`,
zero-joining `a = (0, 0)` is the unique stable EO best-response equilibrium. -/
theorem eoRapidEquilibrium_case3 {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {C : ℝ}
    (hR : 0 < R) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hcase3 : avgRate (ratioEnvMarginal C) mu - cw / R < 0)
    (hstab : avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) <
      avgRate (ratioEnvMarginal C) mu) :
    IsEoEquilibrium (fun _ b ↦ eoRapidUtility R cw lam mu C b) a ↔ a = fun _ ↦ 0 := by
  have hp_pos : ∀ i, 0 < ratioEnvMarginal C i := ratioEnvMarginal_pos hC
  constructor
  · rintro ⟨ha_mem, hbr⟩
    have hlam_nn : 0 ≤ avgRate (ratioEnvMarginal C) (fun j ↦ a j * lam j) :=
      avgRate_nonneg (fun j ↦ (hp_pos j).le) fun j ↦ mul_nonneg (ha_mem j).1 (hlam j).le
    have huneg : eoRapidUtility R cw lam mu C a < 0 :=
      (eoRapidUtility_neg_iff hR hstab).mpr (hcase3.trans_le hlam_nn)
    ext i
    rcases eq_or_lt_of_le (ha_mem i).1 with ha0 | hapos
    · exact ha0.symm
    · rcases eq_or_lt_of_le (ha_mem i).2 with ha1 | halt1
      · linarith [(hbr i).2.2 ha1]
      · linarith [(hbr i).2.1 ⟨hapos, halt1⟩]
  · rintro rfl
    have hrate0 : avgRate (ratioEnvMarginal C) (fun j : Fin 2 ↦ (0 : ℝ) * lam j) = 0 := by
      simp [avgRate_def]
    have hmuBar_pos : 0 < avgRate (ratioEnvMarginal C) mu := avgRate_pos hp_pos hmu
    have hstab0 : avgRate (ratioEnvMarginal C) (fun j : Fin 2 ↦ (0 : ℝ) * lam j) <
        avgRate (ratioEnvMarginal C) mu := by rwa [hrate0]
    have huneg : eoRapidUtility R cw lam mu C (fun _ ↦ 0) < 0 :=
      (eoRapidUtility_neg_iff hR hstab0).mpr (by rwa [hrate0])
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨fun _ ↦ huneg.le,
      fun h ↦ by linarith [h.1], fun h ↦ by norm_num at h⟩⟩

end EoRapidOscillations

/-! ### 4. EO very slow transitions between environment phases (Subsection 4.2) -/

section EoSlowTransitions

/-- Product-form stationary distribution `p_{in} = p_{i•} (1 - a_i λ_i / μ_i) (a_i λ_i / μ_i)^n`
in the EO slow-transition limit. -/
@[expose] noncomputable def eoSlowDist (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ) (i : Fin 2)
    (n : ℕ) : ℝ :=
  ratioEnvMarginal C i * geomQueueDist (a i * lam i / mu i) n

theorem eoSlowDist_def (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ) :
    eoSlowDist lam mu C a =
      fun i n ↦ ratioEnvMarginal C i * geomQueueDist (a i * lam i / mu i) n := rfl

@[simp, grind =] theorem eoSlowDist_apply (lam mu : Fin 2 → ℝ) (C : ℝ) (a : Fin 2 → ℝ)
    (i : Fin 2) (n : ℕ) :
    eoSlowDist lam mu C a i n = ratioEnvMarginal C i * geomQueueDist (a i * lam i / mu i) n := rfl

/-- Limiting expected joining utility `R - c_w / (μ_i - a_i λ_i)` in the EO slow-transition
regime when observing environment phase `i`. -/
@[expose] noncomputable def eoSlowUtility (R cw : ℝ) (lam mu a : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  R - cw / (mu i - a i * lam i)

theorem eoSlowUtility_def (R cw : ℝ) (lam mu a : Fin 2 → ℝ) :
    eoSlowUtility R cw lam mu a = fun i ↦ R - cw / (mu i - a i * lam i) := rfl

@[simp, grind =] theorem eoSlowUtility_apply (R cw : ℝ) (lam mu a : Fin 2 → ℝ) (i : Fin 2) :
    eoSlowUtility R cw lam mu a i = R - cw / (mu i - a i * lam i) := rfl

/-- Series evaluation `R - c_w ∑' n, ((n + 1) / μ_i) * geomQueueDist (a_i λ_i / μ_i) n =
eoSlowUtility R cw lam mu a i` under within-phase stability `0 ≤ a_i λ_i < μ_i`. -/
theorem eoUtility_eoSlowDist_series {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {i : Fin 2}
    (heff : 0 ≤ a i * lam i) (hstab : a i * lam i < mu i) :
    R - cw * ∑' n : ℕ, ((n + 1 : ℝ) / mu i) * geomQueueDist (a i * lam i / mu i) n =
      eoSlowUtility R cw lam mu a i := by
  have hmu_pos : 0 < mu i := heff.trans_lt hstab
  have hρ0 : 0 ≤ a i * lam i / mu i := div_nonneg heff hmu_pos.le
  have hρ1 : a i * lam i / mu i < 1 := (div_lt_one hmu_pos).mpr hstab
  have hsub_ne : mu i - a i * lam i ≠ 0 := (sub_pos.mpr hstab).ne'
  have hterm (n : ℕ) : ((n + 1 : ℝ) / mu i) * geomQueueDist (a i * lam i / mu i) n =
      (mu i)⁻¹ * ((n + 1 : ℝ) * geomQueueDist (a i * lam i / mu i) n) := by ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_succ_mul_geomQueueDist hρ0 hρ1, eoSlowUtility_apply]
  congr 1
  field_simp [hmu_pos.ne', hsub_ne]

/-- **EO slow-transition utility limit**: as `etaFam x 1 → 0` with `etaFam x 0 / etaFam x 1 → C`
(`0 < C`) under within-phase stability `0 ≤ a_j λ_j < μ_j`, the exact QBD joining utility
`eoQbdUtility R cw lam mu (etaFam x) a i` converges to `eoSlowUtility R cw lam mu a i`. -/
theorem tendsto_eoQbdUtility_slow {α : Type*} {l : Filter α} (R cw : ℝ)
    {lam mu a : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C : ℝ}
    (heff : ∀ j, 0 ≤ a j * lam j) (hmu : ∀ j, 0 < mu j) (hstab : ∀ j, a j * lam j < mu j)
    (hC : 0 < C)
    (heta_pos : ∀ᶠ x in l, ∀ j, 0 < etaFam x j)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) :
    Tendsto (fun x ↦ eoQbdUtility R cw lam mu (etaFam x) a i) l
      (𝓝 (eoSlowUtility R cw lam mu a i)) := by
  let effLam : Fin 2 → ℝ := fun j ↦ a j * lam j
  have hev_drift : ∀ᶠ x in l, avgRate (twoPhaseEnvMarginal (etaFam x)) effLam <
      avgRate (twoPhaseEnvMarginal (etaFam x)) mu :=
    heta_pos.mono fun x hx ↦ by
      have hp := twoPhaseEnvMarginal_pos hx
      rw [avgRate_def, avgRate_def]
      exact add_lt_add (mul_lt_mul_of_pos_left (hstab 0) (hp 0))
        (mul_lt_mul_of_pos_left (hstab 1) (hp 1))
  obtain ⟨θ, ⟨hθ0, hθ1⟩, M, _, hev_geom⟩ :=
    eventually_qbdStationaryDist_le_geom_slow heff hmu hstab heta_pos heta_zero heta_ratio
  have hp_ne : ratioEnvMarginal C i ≠ 0 := (ratioEnvMarginal_pos hC i).ne'
  have hu_eq : R - cw * ∑' n : ℕ, ((n + 1 : ℝ) / mu i) *
      (eoSlowDist lam mu C a i n / ratioEnvMarginal C i) = eoSlowUtility R cw lam mu a i := by
    have hdiv (n : ℕ) : eoSlowDist lam mu C a i n / ratioEnvMarginal C i =
        geomQueueDist (a i * lam i / mu i) n := by
      rw [eoSlowDist_apply, mul_div_cancel_left₀ _ hp_ne]
    simp_rw [hdiv]
    exact eoUtility_eoSlowDist_series (heff i) (hstab i)
  exact tendsto_eoQbdUtility_of_dominated R cw heff hmu hC hθ0.le hθ1 heta_pos hev_drift
    hev_geom heta_ratio i
    (tendsto_twoPhaseSojourn_slow_of_tendsto_div hmu heta_pos heta_zero heta_ratio i)
    (tendsto_qbdStationaryDist_slow heff hmu hstab hC heta_pos heta_zero heta_ratio i) hu_eq

/-- Limiting equilibrium joining strategy `a_i^* = min 1 (max 0 ((μ_i - c_w / R) / λ_i))` in
the EO slow-transition regime. -/
@[expose] noncomputable def eoSlowEquilibrium (R cw : ℝ) (lam mu : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  min 1 (max 0 ((mu i - cw / R) / lam i))

theorem eoSlowEquilibrium_def (R cw : ℝ) (lam mu : Fin 2 → ℝ) :
    eoSlowEquilibrium R cw lam mu = fun i ↦ min 1 (max 0 ((mu i - cw / R) / lam i)) := rfl

@[simp, grind =] theorem eoSlowEquilibrium_apply (R cw : ℝ) (lam mu : Fin 2 → ℝ) (i : Fin 2) :
    eoSlowEquilibrium R cw lam mu i = min 1 (max 0 ((mu i - cw / R) / lam i)) := rfl

/-- Each coordinate of `eoSlowEquilibrium R cw lam mu` lies in `[0, 1]`. -/
theorem eoSlowEquilibrium_mem_Icc (R cw : ℝ) (lam mu : Fin 2 → ℝ) (i : Fin 2) :
    eoSlowEquilibrium R cw lam mu i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Automatic within-phase stability `a_i^* λ_i < μ_i` of the EO slow-transition equilibrium
strategy whenever `R, cw, λ_i, μ_i > 0`. -/
theorem eoSlowEquilibrium_lt_mu_div_lam {R cw : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (i : Fin 2) :
    eoSlowEquilibrium R cw lam mu i * lam i < mu i := by
  have h1 : (mu i - cw / R) / lam i < mu i / lam i :=
    div_lt_div_of_pos_right (by linarith [div_pos hcw hR]) (hlam i)
  have h2 : max 0 ((mu i - cw / R) / lam i) < mu i / lam i :=
    max_lt (div_pos (hmu i) (hlam i)) h1
  have h3 : eoSlowEquilibrium R cw lam mu i < mu i / lam i :=
    (min_le_right _ _).trans_lt h2
  exact (lt_div_iff₀ (hlam i)).mp h3

private lemma eoSlowUtility_pos_iff {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {i : Fin 2}
    (hR : 0 < R) (hlam : 0 < lam i) (hstab : a i * lam i < mu i) :
    0 < eoSlowUtility R cw lam mu a i ↔ a i < (mu i - cw / R) / lam i := by
  have hsub_pos : 0 < mu i - a i * lam i := sub_pos.mpr hstab
  rw [eoSlowUtility_apply, sub_pos, div_lt_iff₀ hsub_pos, lt_div_iff₀ hlam]
  constructor
  · intro h
    have hlt : cw / R < mu i - a i * lam i := (div_lt_iff₀ hR).mpr (by linarith)
    linarith
  · intro h
    have hlt : cw < (mu i - a i * lam i) * R := (div_lt_iff₀ hR).mp (by linarith)
    linarith

private lemma eoSlowUtility_neg_iff {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {i : Fin 2}
    (hR : 0 < R) (hlam : 0 < lam i) (hstab : a i * lam i < mu i) :
    eoSlowUtility R cw lam mu a i < 0 ↔ (mu i - cw / R) / lam i < a i := by
  have hsub_pos : 0 < mu i - a i * lam i := sub_pos.mpr hstab
  rw [eoSlowUtility_apply, sub_lt_zero, lt_div_iff₀ hsub_pos, div_lt_iff₀ hlam]
  constructor
  · intro h
    have hlt : mu i - a i * lam i < cw / R := (lt_div_iff₀ hR).mpr (by linarith)
    linarith
  · intro h
    have hlt : (mu i - a i * lam i) * R < cw := (lt_div_iff₀ hR).mp (by linarith)
    linarith

private lemma eoSlowUtility_eq_zero_iff {R cw : ℝ} {lam mu a : Fin 2 → ℝ} {i : Fin 2}
    (hR : 0 < R) (hlam : 0 < lam i) (hstab : a i * lam i < mu i) :
    eoSlowUtility R cw lam mu a i = 0 ↔ a i = (mu i - cw / R) / lam i := by
  have hsub_pos : 0 < mu i - a i * lam i := sub_pos.mpr hstab
  rw [eoSlowUtility_apply, sub_eq_zero, eq_div_iff hsub_pos.ne', eq_div_iff hlam.ne']
  constructor
  · intro h
    have heq : cw / R = mu i - a i * lam i := (div_eq_iff hR.ne').mpr (by linarith)
    linarith
  · intro h
    have heq : cw = (mu i - a i * lam i) * R := (div_eq_iff hR.ne').mp (by linarith)
    linarith

/-- **Existence of the EO slow-transition equilibrium**:
`eoSlowEquilibrium R cw lam mu` is an EO best-response equilibrium with respect to
`eoSlowUtility R cw lam mu`. -/
theorem isEoEquilibrium_eoSlowEquilibrium {R cw : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) :
    IsEoEquilibrium (fun i b ↦ eoSlowUtility R cw lam mu b i) (eoSlowEquilibrium R cw lam mu) := by
  refine ⟨eoSlowEquilibrium_mem_Icc R cw lam mu, fun i ↦ ?_⟩
  let x := (mu i - cw / R) / lam i
  have hstab := eoSlowEquilibrium_lt_mu_div_lam hR hcw hlam hmu i
  refine ⟨fun h0 ↦ ?_, fun hoo ↦ ?_, fun h1 ↦ ?_⟩
  · have h0' : min 1 (max 0 x) = 0 := h0
    have hlt1 : min 1 (max 0 x) < 1 := by rw [h0']; exact zero_lt_one
    have hmax_lt1 : max 0 x < 1 := (min_lt_iff.mp hlt1).resolve_left (lt_irrefl 1)
    have hmax0 : max 0 x = 0 := by rwa [min_eq_right hmax_lt1.le] at h0'
    have hx_le : x ≤ 0 := max_eq_left_iff.mp hmax0
    by_contra hgt; push Not at hgt
    have hlt := (eoSlowUtility_pos_iff hR (hlam i) hstab).mp hgt
    rw [h0] at hlt
    linarith
  · have hmax_lt1 : max 0 x < 1 := (min_lt_iff.mp hoo.2).resolve_left (lt_irrefl 1)
    have hx_lt1 : x < 1 := (le_max_right 0 x).trans_lt hmax_lt1
    have hmax_pos : 0 < max 0 x := (lt_min_iff.mp hoo.1).2
    have hx_pos : 0 < x := (lt_max_iff.mp hmax_pos).resolve_left (lt_irrefl 0)
    have hai_eq : eoSlowEquilibrium R cw lam mu i = x := by
      rw [eoSlowEquilibrium_apply, max_eq_right hx_pos.le, min_eq_right hx_lt1.le]
    exact (eoSlowUtility_eq_zero_iff hR (hlam i) hstab).mpr hai_eq
  · have hmax_ge1 : 1 ≤ max 0 x := by rw [← h1]; exact min_le_right 1 (max 0 x)
    have hx_ge1 : 1 ≤ x := (le_max_iff.mp hmax_ge1).resolve_left (by norm_num)
    by_contra hlt; push Not at hlt
    have hgt := (eoSlowUtility_neg_iff hR (hlam i) hstab).mp hlt
    rw [h1] at hgt
    linarith

/-- **Uniqueness of the EO slow-transition equilibrium**: any stable
strategy `a` satisfying `IsEoEquilibrium (fun i b ↦ eoSlowUtility R cw lam mu b i) a` equals
`eoSlowEquilibrium R cw lam mu`. -/
theorem eq_eoSlowEquilibrium_of_isEoEquilibrium {R cw : ℝ} {lam mu a : Fin 2 → ℝ}
    (hR : 0 < R) (hlam : ∀ i, 0 < lam i)
    (ha_eq : IsEoEquilibrium (fun i b ↦ eoSlowUtility R cw lam mu b i) a)
    (hstab : ∀ i, a i * lam i < mu i) :
    a = eoSlowEquilibrium R cw lam mu := by
  obtain ⟨ha_mem, hbr⟩ := ha_eq
  ext i
  let x := (mu i - cw / R) / lam i
  rw [eoSlowEquilibrium_apply]
  rcases eq_or_lt_of_le (ha_mem i).1 with ha0 | hapos
  · have hle : eoSlowUtility R cw lam mu a i ≤ 0 := (hbr i).1 ha0.symm
    have hx_le : x ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hpos := (eoSlowUtility_pos_iff hR (hlam i) (hstab i)).mpr
        (by rw [← ha0]; exact hgt)
      linarith
    rw [← ha0, max_eq_left hx_le, min_eq_right zero_le_one]
  · rcases eq_or_lt_of_le (ha_mem i).2 with ha1 | halt1
    · have hge : 0 ≤ eoSlowUtility R cw lam mu a i := (hbr i).2.2 ha1
      have hx_ge : 1 ≤ x := by
        by_contra hlt; push Not at hlt
        have hneg := (eoSlowUtility_neg_iff hR (hlam i) (hstab i)).mpr
          (by rw [ha1]; exact hlt)
        linarith
      rw [ha1, max_eq_right (zero_le_one.trans hx_ge), min_eq_left hx_ge]
    · have hu0 : eoSlowUtility R cw lam mu a i = 0 := (hbr i).2.1 ⟨hapos, halt1⟩
      have hx_eq : a i = x := (eoSlowUtility_eq_zero_iff hR (hlam i) (hstab i)).mp hu0
      have hx_nn : 0 ≤ x := hx_eq ▸ hapos.le
      have hx_le1 : x ≤ 1 := hx_eq ▸ halt1.le
      rw [hx_eq, max_eq_right hx_nn, min_eq_right hx_le1]

end EoSlowTransitions

/-! ### 5. Section 6 numerical example algebraic identities -/

section NumericalExample

/-- Arrival rate vector `![4 / 5, 6 / 5]` (`λ₁ = 0.8, λ₂ = 1.2`) in the Section 6 numerical
example. -/
@[expose] noncomputable def numExampleLam : Fin 2 → ℝ := ![4 / 5, 6 / 5]
theorem numExampleLam_def : numExampleLam = ![4 / 5, 6 / 5] := rfl
@[simp, grind =] theorem numExampleLam_zero : numExampleLam 0 = 4 / 5 := rfl
@[simp, grind =] theorem numExampleLam_one : numExampleLam 1 = 6 / 5 := rfl

/-- Service rate vector `![1, 7 / 5]` (`μ₁ = 1.0, μ₂ = 1.4`) in the Section 6 numerical example. -/
@[expose] noncomputable def numExampleMu : Fin 2 → ℝ := ![1, 7 / 5]
theorem numExampleMu_def : numExampleMu = ![1, 7 / 5] := rfl
@[simp, grind =] theorem numExampleMu_zero : numExampleMu 0 = 1 := rfl
@[simp, grind =] theorem numExampleMu_one : numExampleMu 1 = 7 / 5 := rfl

/-- Service reward `R = 5 / 3` in the Section 6 numerical example. -/
@[expose] noncomputable def numExampleR : ℝ := 5 / 3
theorem numExampleR_def : numExampleR = 5 / 3 := rfl

/-- Waiting cost rate `c_w = 1` in the Section 6 numerical example. -/
@[expose] def numExampleCw : ℝ := 1
theorem numExampleCw_def : numExampleCw = 1 := rfl

/-- Limiting switching-rate ratio `C = 3 / 4` (`0.75`) in the Section 6 numerical example. -/
@[expose] noncomputable def numExampleC : ℝ := 3 / 4
theorem numExampleC_def : numExampleC = 3 / 4 := rfl

/-- Environment marginal probabilities `p_{1•} = 4 / 7, p_{2•} = 3 / 7` for `C = 3 / 4`. -/
theorem numExample_ratioEnvMarginal : ratioEnvMarginal numExampleC = ![4 / 7, 3 / 7] := by
  ext i
  fin_cases i <;>
    norm_num [ratioEnvMarginal_zero, ratioEnvMarginal_one, numExampleC_def]

/-- Slow-transition EO equilibrium `[a_1^*, a_2^*] = [1 / 2, 2 / 3]` in the Section 6 numerical
example (`lines 949–953`). -/
theorem numExample_eoSlowEquilibrium :
    eoSlowEquilibrium numExampleR numExampleCw numExampleLam numExampleMu = ![1 / 2, 2 / 3] := by
  ext i
  fin_cases i <;>
    norm_num [eoSlowEquilibrium_apply, numExampleR_def, numExampleCw_def, numExampleLam_zero,
      numExampleLam_one, numExampleMu_zero, numExampleMu_one]

/-- Rapid-oscillation EO equilibrium locus `8 a_1^* + 9 a_2^* = 10` for `a ∈ [0, 1]^2` in the
Section 6 numerical example (`lines 958–964`). -/
theorem numExample_eoRapidEquilibrium_iff {a : Fin 2 → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    IsEoEquilibrium
        (fun _ b ↦ eoRapidUtility numExampleR numExampleCw numExampleLam numExampleMu
          numExampleC b) a ↔
      8 * a 0 + 9 * a 1 = 10 := by
  have hR : (0 : ℝ) < numExampleR := by norm_num [numExampleR_def]
  have hmuBar : avgRate (ratioEnvMarginal numExampleC) numExampleMu = 41 / 35 := by
    rw [avgRate_def, numExample_ratioEnvMarginal]
    norm_num [numExampleMu_zero, numExampleMu_one]
  have hlamMax : avgRate (ratioEnvMarginal numExampleC) numExampleLam = 34 / 35 := by
    rw [avgRate_def, numExample_ratioEnvMarginal]
    norm_num [numExampleLam_zero, numExampleLam_one]
  have hthresh : avgRate (ratioEnvMarginal numExampleC) numExampleMu -
      numExampleCw / numExampleR = 4 / 7 := by
    rw [hmuBar]
    norm_num [numExampleCw_def, numExampleR_def]
  have hrate_eq : avgRate (ratioEnvMarginal numExampleC) (fun j ↦ a j * numExampleLam j) =
      (16 * a 0 + 18 * a 1) / 35 := by
    rw [avgRate_def, numExample_ratioEnvMarginal]
    norm_num [numExampleLam_zero, numExampleLam_one]
    ring
  have hstab : avgRate (ratioEnvMarginal numExampleC) (fun j ↦ a j * numExampleLam j) <
      avgRate (ratioEnvMarginal numExampleC) numExampleMu := by
    rw [hrate_eq, hmuBar]
    linarith [(ha 0).2, (ha 1).2]
  rw [eoRapidEquilibrium_case2 hR (by linarith) (by linarith) ha hstab, hrate_eq, hthresh]
  constructor <;> intro h <;> linarith

/-- Symmetric rapid-oscillation EO equilibrium `(10 / 17, 10 / 17)` in the Section 6 numerical
example. -/
theorem numExample_eoRapidSymm :
    IsEoEquilibrium
      (fun _ b ↦ eoRapidUtility numExampleR numExampleCw numExampleLam numExampleMu
        numExampleC b)
      (fun _ ↦ 10 / 17) :=
  (numExample_eoRapidEquilibrium_iff fun _ ↦ ⟨by norm_num, by norm_num⟩).mpr (by norm_num)

end NumericalExample

end Papers.arxiv_2609_32345
