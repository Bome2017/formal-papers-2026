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
# Fully Unobservable Two-Phase Queue: Palm Utility, Perturbation Limits, and Equilibria

Expected joining utility, best-response equilibrium conditions, rapid-oscillation and
slow-transition singular-perturbation limits, and closed-form equilibrium strategy classifications
(including the explicit quadratic interior equilibrium root) for an `M/M/1`-type queue in a
two-phase continuous-time Markov environment when neither phase nor queue length is observable
upon arrival (the NO case).

## Main declarations

* **General NO expected utility**: `noUtility`, `noUtility_def`, `noUtility_apply`,
  `noUtility_eq_sum`, `noUtility_eq_div`, `noQbdUtility`, `noQbdUtility_def`, `noQbdUtility_apply`.
* **NO best-response equilibrium condition**: `IsNoEquilibrium`, `isNoEquilibrium_def`,
  `isNoEquilibrium_iff`, `isNoEquilibrium_iff_variational`.
* **Subsection 5.1 — NO rapid environment oscillations**: `noRapidUtility`, `noRapidUtility_def`,
  `noRapidUtility_apply`, `twoPhaseSojourn_const_zero`, `noUtility_noRapidDist`,
  `tendsto_noQbdUtility_rapid`, `noRapidEquilibrium_case1`, `noRapidEquilibrium_case2`,
  `noRapidEquilibrium_case3`.
* **Subsection 5.2 — NO very slow environment transitions**: `noSlowMeanSojourn`,
  `noSlowMeanSojourn_def`, `noSlowMeanSojourn_apply`, `noSlowUtility`, `noSlowUtility_def`,
  `noSlowUtility_apply`, `noSlowMeanSojourn_eq_rho`, `noSlowUtility_eq_rho`,
  `noUtility_noSlowDist`, `tendsto_noQbdUtility_slow`, `noSlowMeanSojourn_sub`,
  `strictMonoOn_noSlowMeanSojourn`, `noSlowMeanSojourn_zero`, `tendsto_noSlowMeanSojourn_nhdsLT`,
  `noSlowDiscriminant`, `noSlowInteriorRoot`, `noSlowDiscriminant_pos`,
  `noSlowInteriorRoot_mem_Ioo`, `noSlowInteriorRoot_eq_one`,
  `noSlowMeanSojourn_noSlowInteriorRoot`, `noSlowEquilibrium_case1`,
  `noSlowEquilibrium_case2a`, `noSlowEquilibrium_case2b`, `noSlowEquilibrium_case3`.

## Source correspondence

Corresponds to Konstantin Avrachenkov and Uri Yechiali, *"Equilibrium Joining Strategies for Queues
in Two-Phase Random Environment"*, `arXiv:2609.32345v1` (`StrategicEnvConfarxiv.tex`):
* Section 5 (`NO case: fully unobservable system`, lines 755–833):
  - Expected utility `\label{eq:ExpUtilNO}` and Palm expansion `\label{ExpUtilNOa}`: `noUtility`,
    `noUtility_eq_sum`, `noUtility_eq_div`, `noQbdUtility`, `IsNoEquilibrium`,
    `isNoEquilibrium_iff_variational`.
* Section 5.1 (`NO case: rapid oscillations of the environment`, lines 835–869):
  - Limiting utility `\label{eq:stationaryCNO}` + `\label{eq:snrapid}` and 3-case equilibrium
    classification: `noRapidUtility`, `noUtility_noRapidDist`, `tendsto_noQbdUtility_rapid`,
    `noRapidEquilibrium_case1`, `noRapidEquilibrium_case2`, `noRapidEquilibrium_case3`.
* Section 5.2 (`NO case: very slow transitions between the environment phases`, lines 870–925):
  - Limiting utility `\label{ExpUtilNO1}`, monotonicity and vertical asymptote at $1/\rho_2$,
    explicit quadratic discriminant $D$ and interior root `\label{eq:astarNO}`, and 3-case
    equilibrium classification: `noSlowMeanSojourn`, `noSlowUtility`, `noSlowMeanSojourn_eq_rho`,
    `noSlowUtility_eq_rho`, `noUtility_noSlowDist`, `tendsto_noQbdUtility_slow`,
    `strictMonoOn_noSlowMeanSojourn`, `noSlowMeanSojourn_zero`, `tendsto_noSlowMeanSojourn_nhdsLT`,
    `noSlowDiscriminant`, `noSlowInteriorRoot`, `noSlowDiscriminant_pos`,
    `noSlowInteriorRoot_mem_Ioo`, `noSlowInteriorRoot_eq_one`,
    `noSlowMeanSojourn_noSlowInteriorRoot`, `noSlowEquilibrium_case1`,
    `noSlowEquilibrium_case2a`, `noSlowEquilibrium_case2b`, `noSlowEquilibrium_case3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32345

open Filter Finset ProbabilityTheory
open scoped Matrix Topology

private lemma fin_two_cases_no (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. General NO expected utility -/

section NoUtility

/-- Expected joining utility
`R - c_w * (∑' n, s_0(n) p^0_{0,n} + ∑' n, s_1(n) p^0_{1,n})` of an arriving customer in the
fully unobservable (NO) two-phase queue under stationary distribution `p` and phase marginal
`pEnv`. -/
noncomputable def noUtility (R cw : ℝ) (lam mu eta pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) : ℝ :=
  R - cw * ((∑' n : ℕ, twoPhaseSojourn mu eta 0 n * twoPhasePalmDist lam pEnv p 0 n) +
    (∑' n : ℕ, twoPhaseSojourn mu eta 1 n * twoPhasePalmDist lam pEnv p 1 n))

theorem noUtility_def :
    noUtility = fun R cw lam mu eta pEnv p ↦
      R - cw * ((∑' n : ℕ, twoPhaseSojourn mu eta 0 n * twoPhasePalmDist lam pEnv p 0 n) +
        (∑' n : ℕ, twoPhaseSojourn mu eta 1 n * twoPhasePalmDist lam pEnv p 1 n)) := rfl

@[simp, grind =] theorem noUtility_apply (R cw : ℝ) (lam mu eta pEnv : Fin 2 → ℝ)
    (p : Fin 2 → ℕ → ℝ) :
    noUtility R cw lam mu eta pEnv p =
      R - cw * ((∑' n : ℕ, twoPhaseSojourn mu eta 0 n * twoPhasePalmDist lam pEnv p 0 n) +
        (∑' n : ℕ, twoPhaseSojourn mu eta 1 n * twoPhasePalmDist lam pEnv p 1 n)) := rfl

/-- Finite-sum form over `Fin 2` of `noUtility`. -/
theorem noUtility_eq_sum (R cw : ℝ) (lam mu eta pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    noUtility R cw lam mu eta pEnv p =
      R - cw * ∑ i : Fin 2, ∑' n : ℕ,
        twoPhaseSojourn mu eta i n * twoPhasePalmDist lam pEnv p i n := by
  rw [noUtility_apply, Fin.sum_univ_two]

/-- Expanded Palm-ratio representation of `noUtility`. -/
theorem noUtility_eq_div (R cw : ℝ) (lam mu eta pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    noUtility R cw lam mu eta pEnv p =
      R - cw *
        ((∑' n : ℕ, twoPhaseSojourn mu eta 0 n * (lam 0 * p 0 n / avgRate pEnv lam)) +
          (∑' n : ℕ, twoPhaseSojourn mu eta 1 n * (lam 1 * p 1 n / avgRate pEnv lam))) := by
  simp only [noUtility_apply, twoPhasePalmDist_apply]

/-- Expected NO joining utility evaluated at the QBD matrix-geometric stationary distribution
`qbdStationaryDist (fun i ↦ a * lam i) mu eta` corresponding to joining probability `a`. -/
noncomputable def noQbdUtility (R cw : ℝ) (lam mu eta : Fin 2 → ℝ) (a : ℝ) : ℝ :=
  noUtility R cw lam mu eta (twoPhaseEnvMarginal eta)
    (qbdStationaryDist (fun i ↦ a * lam i) mu eta)

theorem noQbdUtility_def :
    noQbdUtility = fun R cw lam mu eta a ↦
      noUtility R cw lam mu eta (twoPhaseEnvMarginal eta)
        (qbdStationaryDist (fun i ↦ a * lam i) mu eta) := rfl

@[simp, grind =] theorem noQbdUtility_apply (R cw : ℝ) (lam mu eta : Fin 2 → ℝ) (a : ℝ) :
    noQbdUtility R cw lam mu eta a =
      noUtility R cw lam mu eta (twoPhaseEnvMarginal eta)
        (qbdStationaryDist (fun i ↦ a * lam i) mu eta) := rfl

end NoUtility

/-! ### 2. NO best-response equilibrium condition -/

section NoEquilibrium

/-- Symmetric best-response Nash equilibrium predicate for a randomized joining probability
`a ∈ [0, 1]` in the fully unobservable queue with utility function `U : ℝ → ℝ`. -/
def IsNoEquilibrium (U : ℝ → ℝ) (a : ℝ) : Prop :=
  a ∈ Set.Icc (0 : ℝ) 1 ∧ (a = 0 → U a ≤ 0) ∧ (a ∈ Set.Ioo (0 : ℝ) 1 → U a = 0) ∧
    (a = 1 → 0 ≤ U a)

theorem isNoEquilibrium_def :
    IsNoEquilibrium = fun U a ↦
      a ∈ Set.Icc (0 : ℝ) 1 ∧ (a = 0 → U a ≤ 0) ∧ (a ∈ Set.Ioo (0 : ℝ) 1 → U a = 0) ∧
        (a = 1 → 0 ≤ U a) := rfl

@[simp, grind =] theorem isNoEquilibrium_iff {U : ℝ → ℝ} {a : ℝ} :
    IsNoEquilibrium U a ↔
      a ∈ Set.Icc (0 : ℝ) 1 ∧ (a = 0 → U a ≤ 0) ∧ (a ∈ Set.Ioo (0 : ℝ) 1 → U a = 0) ∧
        (a = 1 → 0 ≤ U a) := Iff.rfl

/-- Variational inequality characterization of `IsNoEquilibrium U a`: `a ∈ [0, 1]` maximizes
`b ↦ b * U a` over `b ∈ [0, 1]`. -/
theorem isNoEquilibrium_iff_variational {U : ℝ → ℝ} {a : ℝ} :
    IsNoEquilibrium U a ↔
      a ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ b ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (a - b) * U a := by
  rw [isNoEquilibrium_iff]
  refine ⟨fun ⟨ha, h0, hoo, h1⟩ ↦ ⟨ha, fun b hb ↦ ?_⟩, fun ⟨ha, hvar⟩ ↦ ⟨ha, ?_, ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hb.1]) (h0 rfl)
    · rcases eq_or_lt_of_le ha.2 with rfl | ha1
      · exact mul_nonneg (by linarith [hb.2]) (h1 rfl)
      · rw [hoo ⟨ha0, ha1⟩, mul_zero]
  · rintro rfl
    have h := hvar 1 ⟨zero_le_one, le_rfl⟩
    linarith
  · intro hoo
    have hle0 := hvar 0 ⟨le_rfl, zero_le_one⟩
    have hle1 := hvar 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_zero] at hle0
    exact le_antisymm (by nlinarith [hoo.2]) (nonneg_of_mul_nonneg_right hle0 hoo.1)
  · rintro rfl
    have h := hvar 0 ⟨le_rfl, zero_le_one⟩
    linarith

end NoEquilibrium

/-! ### 3. Shared dominated-convergence and zero-switching helpers -/

section PerturbationHelper

private lemma summable_succ_mul_pow {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * θ ^ n) := by
  have hnorm : ‖θ‖ < 1 := by rwa [Real.norm_of_nonneg hθ0]
  refine (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).summable.congr fun n ↦ ?_
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]

private lemma twoPhaseSojourn_zero_eta {mu : Fin 2 → ℝ} (hmu0 : mu 0 ≠ 0) (hmu1 : mu 1 ≠ 0)
    (i : Fin 2) (n : ℕ) : twoPhaseSojourn mu 0 i n = (n + 1 : ℝ) / mu i := by
  have hden : twoPhaseSojournDenom mu 0 = mu 0 * mu 1 := by
    rw [twoPhaseSojournDenom_def]; simp
  have hs0 : twoPhaseInitSojourn mu 0 = fun j ↦ 1 / mu j := by
    ext j; rw [twoPhaseInitSojourn_apply, hden]
    rcases fin_two_cases_no j with rfl | rfl <;>
      simp only [otherPhase_zero, otherPhase_one, Pi.zero_apply, add_zero] <;>
      field_simp [hmu0, hmu1]
  have hQ : twoPhaseCompletionMatrix mu 0 = 1 := by
    ext r s
    rw [twoPhaseCompletionMatrix_apply, twoPhaseCompletionDiag_apply, hden, Matrix.one_apply]
    have hdiag (j : Fin 2) : mu j * (mu (otherPhase j) + 0) / (mu 0 * mu 1) = 1 := by
      rcases fin_two_cases_no j with rfl | rfl <;>
        simp only [otherPhase_zero, otherPhase_one, add_zero] <;>
        field_simp [hmu0, hmu1]
    simp only [Pi.zero_apply, hdiag, sub_self]
    by_cases h : s = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [twoPhaseSojourn_def, twoPhaseSojournVec_eq_sum_pow, hQ, hs0]
  rcases fin_two_cases_no i with rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply, div_eq_mul_inv]

private lemma tendsto_noUtility_of_pointwise_dom {α : Type*} {l : Filter α}
    {R cw C : ℝ} {lam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ}
    {p : α → Fin 2 → ℕ → ℝ} {sLim : Fin 2 → ℕ → ℝ} {pLim : Fin 2 → ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C))
    (hp_nonneg : ∀ᶠ x in l, ∀ i n, 0 ≤ p x i n)
    (hgeom : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0, ∀ᶠ x in l, ∀ i n, p x i n ≤ M * θ ^ n)
    (hs_lim : ∀ i n, Tendsto (fun x ↦ twoPhaseSojourn mu (etaFam x) i n) l (𝓝 (sLim i n)))
    (hp_lim : ∀ i n, Tendsto (fun x ↦ p x i n) l (𝓝 (pLim i n))) :
    Tendsto (fun x ↦ noUtility R cw lam mu (etaFam x) (twoPhaseEnvMarginal (etaFam x)) (p x)) l
      (𝓝 (R - cw *
        ((∑' n : ℕ, sLim 0 n * twoPhasePalmDist lam (ratioEnvMarginal C) pLim 0 n) +
          (∑' n : ℕ, sLim 1 n * twoPhasePalmDist lam (ratioEnvMarginal C) pLim 1 n)))) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, M, hM, hev_geom⟩ := hgeom
  have h1C : 1 + C ≠ 0 := (by linarith : 0 < 1 + C).ne'
  have hmarg := tendsto_twoPhaseEnvMarginal_of_tendsto_div h1C
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have havg_lim : Tendsto (fun x ↦ avgRate (twoPhaseEnvMarginal (etaFam x)) lam) l
      (𝓝 (avgRate (ratioEnvMarginal C) lam)) := by
    simp_rw [avgRate_def]
    exact ((tendsto_pi_nhds.mp hmarg 0).mul tendsto_const_nhds).add
      ((tendsto_pi_nhds.mp hmarg 1).mul tendsto_const_nhds)
  have havg_pos : 0 < avgRate (ratioEnvMarginal C) lam := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  have hev_avg : ∀ᶠ x in l, avgRate (ratioEnvMarginal C) lam / 2 <
      avgRate (twoPhaseEnvMarginal (etaFam x)) lam :=
    havg_lim.eventually (lt_mem_nhds (half_lt_self havg_pos))
  let minMu : ℝ := min (mu 0) (mu 1)
  have hminMu_pos : 0 < minMu := lt_min (hmu 0) (hmu 1)
  have hseries (i : Fin 2) :
      Tendsto (fun x ↦ ∑' n : ℕ,
          twoPhaseSojourn mu (etaFam x) i n *
            twoPhasePalmDist lam (twoPhaseEnvMarginal (etaFam x)) (p x) i n) l
        (𝓝 (∑' n : ℕ, sLim i n * twoPhasePalmDist lam (ratioEnvMarginal C) pLim i n)) := by
    let K : ℝ := (lam i / (avgRate (ratioEnvMarginal C) lam / 2)) * M / minMu
    refine tendsto_tsum_of_dominated_convergence
      ((summable_succ_mul_pow hθ0.le hθ1).mul_left K)
      (fun n ↦ ?_)
      ((heta_pos.and (hp_nonneg.and (hev_geom.and hev_avg))).mono fun x
        ⟨hx_pos, hx_nn, hx_geom, hx_avg⟩ n ↦ ?_)
    · have hpalm : Tendsto (fun x ↦
          twoPhasePalmDist lam (twoPhaseEnvMarginal (etaFam x)) (p x) i n) l
          (𝓝 (twoPhasePalmDist lam (ratioEnvMarginal C) pLim i n)) := by
        simp_rw [twoPhasePalmDist_apply]
        exact (tendsto_const_nhds.mul (hp_lim i n)).div havg_lim havg_pos.ne'
      exact (hs_lim i n).mul hpalm
    · have heta_nn : ∀ j, 0 ≤ etaFam x j := fun j ↦ (hx_pos j).le
      have hs_nn : 0 ≤ twoPhaseSojourn mu (etaFam x) i n :=
        (twoPhaseSojourn_pos hmu heta_nn i n).le
      have hs_le : twoPhaseSojourn mu (etaFam x) i n ≤ (n + 1 : ℝ) / minMu :=
        twoPhaseSojourn_le_div_min hmu heta_nn i n
      have hpalm_nn : 0 ≤ twoPhasePalmDist lam (twoPhaseEnvMarginal (etaFam x)) (p x) i n :=
        twoPhasePalmDist_nonneg (fun j ↦ (hlam j).le)
          (twoPhaseEnvMarginal_nonneg heta_nn) (hx_nn) i n
      have hpalm_le : twoPhasePalmDist lam (twoPhaseEnvMarginal (etaFam x)) (p x) i n ≤
          (lam i / (avgRate (ratioEnvMarginal C) lam / 2)) * (M * θ ^ n) := by
        rw [twoPhasePalmDist_apply, div_mul_eq_mul_div]
        exact div_le_div₀
          (mul_nonneg (hlam i).le (mul_nonneg hM.le (pow_nonneg hθ0.le n)))
          (mul_le_mul_of_nonneg_left (hx_geom i n) (hlam i).le) (half_pos havg_pos) hx_avg.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs_nn hpalm_nn)]
      calc twoPhaseSojourn mu (etaFam x) i n *
              twoPhasePalmDist lam (twoPhaseEnvMarginal (etaFam x)) (p x) i n
          ≤ ((n + 1 : ℝ) / minMu) *
              ((lam i / (avgRate (ratioEnvMarginal C) lam / 2)) * (M * θ ^ n)) :=
            mul_le_mul hs_le hpalm_le hpalm_nn (div_nonneg (by positivity) hminMu_pos.le)
        _ = K * ((n + 1 : ℝ) * θ ^ n) := by dsimp only [K]; ring
  simp_rw [noUtility_apply]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ((hseries 0).add (hseries 1)))

end PerturbationHelper

/-! ### 4. Subsection 5.1: NO rapid oscillations -/

section NoRapidOscillations

/-- Asymptotic expected NO joining utility `R - c_w / (μ̄ - a λ̄_{max})` under rapid environment
oscillations. -/
noncomputable def noRapidUtility (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) : ℝ :=
  R - cw / (avgRate (ratioEnvMarginal C) mu - a * avgRate (ratioEnvMarginal C) lam)

theorem noRapidUtility_def :
    noRapidUtility = fun R cw lam mu C a ↦
      R - cw / (avgRate (ratioEnvMarginal C) mu - a * avgRate (ratioEnvMarginal C) lam) := rfl

@[simp, grind =] theorem noRapidUtility_apply (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) :
    noRapidUtility R cw lam mu C a =
      R - cw / (avgRate (ratioEnvMarginal C) mu - a * avgRate (ratioEnvMarginal C) lam) := rfl

/-- Evaluation of `twoPhaseSojourn` at a phase-independent service rate `muBar` and zero
switching rate `0`, recovering `(n + 1) / muBar`. -/
theorem twoPhaseSojourn_const_zero {muBar : ℝ} (hmuBar : muBar ≠ 0) (i : Fin 2) (n : ℕ) :
    twoPhaseSojourn (fun _ ↦ muBar) 0 i n = (n + 1 : ℝ) / muBar :=
  twoPhaseSojourn_zero_eta hmuBar hmuBar i n

/-- Exact series evaluation of `noUtility` on the rapid-oscillation limiting distribution
`ratioEnvMarginal C i * geomQueueDist (a * lamBarMax / muBar) n` (`\label{eq:stationaryCNO}` +
`\label{eq:snrapid}`). -/
theorem noUtility_noRapidDist (R cw : ℝ) {lam mu : Fin 2 → ℝ} {C a : ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (ha : 0 ≤ a)
    (hstab : a * avgRate (ratioEnvMarginal C) lam < avgRate (ratioEnvMarginal C) mu) :
    noUtility R cw lam (fun _ ↦ avgRate (ratioEnvMarginal C) mu) 0 (ratioEnvMarginal C)
        (fun i n ↦ ratioEnvMarginal C i *
          geomQueueDist (a * avgRate (ratioEnvMarginal C) lam /
            avgRate (ratioEnvMarginal C) mu) n) =
      noRapidUtility R cw lam mu C a := by
  let pEnv := ratioEnvMarginal C
  let lamBar := avgRate pEnv lam
  let muBar := avgRate pEnv mu
  let ρBar := a * lamBar / muBar
  have hlamBar_pos : 0 < lamBar := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  have hmuBar_pos : 0 < muBar := avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hρBar_nn : 0 ≤ ρBar := div_nonneg (mul_nonneg ha hlamBar_pos.le) hmuBar_pos.le
  have hρBar_lt : ρBar < 1 := (div_lt_one hmuBar_pos).mpr hstab
  have hterm (i : Fin 2) :
      (∑' n : ℕ, twoPhaseSojourn (fun _ ↦ muBar) 0 i n *
        twoPhasePalmDist lam pEnv (fun j n ↦ pEnv j * geomQueueDist ρBar n) i n) =
      (lam i * pEnv i / (muBar * lamBar)) * (1 - ρBar)⁻¹ := by
    have heq : (fun n : ℕ ↦ twoPhaseSojourn (fun _ ↦ muBar) 0 i n *
        twoPhasePalmDist lam pEnv (fun j n ↦ pEnv j * geomQueueDist ρBar n) i n) =
        fun n : ℕ ↦ (lam i * pEnv i / (muBar * lamBar)) * ((n + 1 : ℝ) * geomQueueDist ρBar n) := by
      ext n
      rw [twoPhaseSojourn_const_zero hmuBar_pos.ne' i n, twoPhasePalmDist_apply]
      dsimp only [lamBar, muBar]
      ring
    rw [heq, tsum_mul_left, tsum_succ_mul_geomQueueDist hρBar_nn hρBar_lt]
  rw [noUtility_apply, noRapidUtility_apply, hterm 0, hterm 1, ← add_mul]
  congr 1; congr 1
  have h1ρ : 1 - ρBar = (muBar - a * lamBar) / muBar := by
    dsimp only [ρBar]; rw [one_sub_div hmuBar_pos.ne']
  rw [h1ρ, inv_div]
  have hsum : lam 0 * pEnv 0 / (muBar * lamBar) + lam 1 * pEnv 1 / (muBar * lamBar) =
      1 / muBar := by
    rw [← add_div, mul_comm (lam 0), mul_comm (lam 1), ← avgRate_def]
    change lamBar / (muBar * lamBar) = 1 / muBar
    field_simp [hmuBar_pos.ne', hlamBar_pos.ne']
  rw [hsum]; dsimp only [pEnv, lamBar, muBar]
  field_simp [hmuBar_pos.ne', (sub_pos.mpr hstab).ne']
  exact div_self hmuBar_pos.ne'

/-- **Rapid-oscillation limit of NO expected utility**: as `etaFam x 1 → ∞` with
`etaFam x 0 / etaFam x 1 → C > 0` under `a * lamBarMax < muBar`,
`noQbdUtility R cw lam mu (etaFam x) a` converges to `noRapidUtility R cw lam mu C a`. -/
theorem tendsto_noQbdUtility_rapid {α : Type*} {l : Filter α} (R cw : ℝ)
    {lam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C a : ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (ha : 0 ≤ a)
    (hstab : a * avgRate (ratioEnvMarginal C) lam < avgRate (ratioEnvMarginal C) mu)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ noQbdUtility R cw lam mu (etaFam x) a) l
      (𝓝 (noRapidUtility R cw lam mu C a)) := by
  let effLam : Fin 2 → ℝ := fun i ↦ a * lam i
  have heff_nn : ∀ i, 0 ≤ effLam i := fun i ↦ mul_nonneg ha (hlam i).le
  have hdrift : avgRate (ratioEnvMarginal C) effLam < avgRate (ratioEnvMarginal C) mu := by
    have heq : avgRate (ratioEnvMarginal C) effLam = a * avgRate (ratioEnvMarginal C) lam := by
      simp only [effLam, avgRate_def]; ring
    rwa [heq]
  have heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i :=
    ((heta_top.eventually_gt_atTop 0).and (heta_ratio.eventually (lt_mem_nhds hC))).mono
      fun x ⟨hx1, hxr⟩ i ↦ by
        rcases fin_two_cases_no i with rfl | rfl
        · rw [← div_mul_cancel₀ (etaFam x 0) hx1.ne']; exact mul_pos hxr hx1
        · exact hx1
  have h1C : 1 + C ≠ 0 := (by linarith : 0 < 1 + C).ne'
  have hmarg := tendsto_twoPhaseEnvMarginal_of_tendsto_div h1C
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have havg_lim : Tendsto (fun x ↦ avgRate (twoPhaseEnvMarginal (etaFam x)) effLam) l
      (𝓝 (avgRate (ratioEnvMarginal C) effLam)) := by
    simp_rw [avgRate_def]
    exact ((tendsto_pi_nhds.mp hmarg 0).mul tendsto_const_nhds).add
      ((tendsto_pi_nhds.mp hmarg 1).mul tendsto_const_nhds)
  have havg_mu : Tendsto (fun x ↦ avgRate (twoPhaseEnvMarginal (etaFam x)) mu) l
      (𝓝 (avgRate (ratioEnvMarginal C) mu)) := by
    simp_rw [avgRate_def]
    exact ((tendsto_pi_nhds.mp hmarg 0).mul tendsto_const_nhds).add
      ((tendsto_pi_nhds.mp hmarg 1).mul tendsto_const_nhds)
  have hev_drift : ∀ᶠ x in l, avgRate (twoPhaseEnvMarginal (etaFam x)) effLam <
      avgRate (twoPhaseEnvMarginal (etaFam x)) mu := havg_lim.eventually_lt havg_mu hdrift
  have hp_nn : ∀ᶠ x in l, ∀ i n, 0 ≤ qbdStationaryDist effLam mu (etaFam x) i n :=
    (heta_pos.and hev_drift).mono fun x ⟨hx_pos, hx_dr⟩ ↦
      qbdStationaryDist_nonneg heff_nn hmu hx_pos hx_dr
  have hmuBar_pos : 0 < avgRate (ratioEnvMarginal C) mu :=
    avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hlim := tendsto_noUtility_of_pointwise_dom (R := R) (cw := cw) hlam hmu hC
    heta_pos heta_ratio hp_nn
    (eventually_qbdStationaryDist_le_geom_rapid heff_nn hmu hC hdrift heta_pos heta_top heta_ratio)
    (fun i n ↦ tendsto_twoPhaseSojourn_rapid hmu hC heta_top heta_ratio i n)
    (fun i n ↦
      tendsto_qbdStationaryDist_rapid heff_nn hmu hC hdrift heta_pos heta_top heta_ratio i n)
  have htarget :
      R - cw *
          ((∑' n : ℕ, ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) *
              twoPhasePalmDist lam (ratioEnvMarginal C)
                (fun j n ↦ ratioEnvMarginal C j *
                  geomQueueDist (avgRate (ratioEnvMarginal C) effLam /
                    avgRate (ratioEnvMarginal C) mu) n) 0 n) +
            (∑' n : ℕ, ((n + 1 : ℝ) / avgRate (ratioEnvMarginal C) mu) *
              twoPhasePalmDist lam (ratioEnvMarginal C)
                (fun j n ↦ ratioEnvMarginal C j *
                  geomQueueDist (avgRate (ratioEnvMarginal C) effLam /
                    avgRate (ratioEnvMarginal C) mu) n) 1 n)) =
        noRapidUtility R cw lam mu C a := by
    have heq_eff : avgRate (ratioEnvMarginal C) effLam = a * avgRate (ratioEnvMarginal C) lam := by
      simp only [effLam, avgRate_def]; ring
    rw [← noUtility_noRapidDist R cw hlam hmu hC ha hstab, noUtility_apply, heq_eff]
    simp_rw [twoPhaseSojourn_const_zero hmuBar_pos.ne']
  rwa [htarget] at hlim

/-- **Subsection 5.1 equilibrium classification, Case 1**: when
`lamBarMax ≤ muBar - cw / R`, joining with probability `a* = 1` is the unique NO rapid-oscillation
equilibrium. -/
theorem noRapidEquilibrium_case1 {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hC : 0 < C)
    (hcase : avgRate (ratioEnvMarginal C) lam ≤ avgRate (ratioEnvMarginal C) mu - cw / R) :
    IsNoEquilibrium (noRapidUtility R cw lam mu C) a ↔ a = 1 := by
  let lamBarMax := avgRate (ratioEnvMarginal C) lam
  let muBar := avgRate (ratioEnvMarginal C) mu
  have hlamBar_pos : 0 < lamBarMax := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  have hcwR_pos : 0 < cw / R := div_pos hcw hR
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
    · rfl
    · exfalso
      have hden_gt : cw / R < muBar - a * lamBarMax := by
        nlinarith [hlamBar_pos, ha1, (show lamBarMax ≤ muBar - cw / R from hcase)]
      have hU_pos : 0 < noRapidUtility R cw lam mu C a := by
        rw [noRapidUtility_apply, sub_pos, div_lt_iff₀ (hcwR_pos.trans hden_gt)]
        have hmul := (div_lt_iff₀ hR).mp hden_gt
        linarith
      rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
      · exact (heq.2.1 rfl).not_gt hU_pos
      · linarith [heq.2.2.1 ⟨ha0, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    refine ⟨⟨zero_le_one, le_rfl⟩, fun h ↦ absurd h one_ne_zero,
      fun h ↦ absurd h.2 (lt_irrefl 1), fun _ ↦ ?_⟩
    rw [noRapidUtility_apply, one_mul, sub_nonneg,
      div_le_iff₀ (hcwR_pos.trans_le (by linarith [show lamBarMax ≤ muBar - cw / R from hcase]))]
    have hmul := (div_le_iff₀ hR).mp (show cw / R ≤ muBar - lamBarMax by
      linarith [show lamBarMax ≤ muBar - cw / R from hcase])
    linarith

/-- **Subsection 5.1 equilibrium classification, Case 2**: when
`0 ≤ muBar - cw / R < lamBarMax`, the interior mixed strategy `a* = (muBar - cw / R) / lamBarMax`
is the unique NO rapid-oscillation equilibrium among strategies satisfying `a * lamBarMax < muBar`.
-/
theorem noRapidEquilibrium_case2 {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hC : 0 < C)
    (hnonneg : 0 ≤ avgRate (ratioEnvMarginal C) mu - cw / R)
    (hlt : avgRate (ratioEnvMarginal C) mu - cw / R < avgRate (ratioEnvMarginal C) lam)
    (hstab : a * avgRate (ratioEnvMarginal C) lam < avgRate (ratioEnvMarginal C) mu) :
    IsNoEquilibrium (noRapidUtility R cw lam mu C) a ↔
      a = (avgRate (ratioEnvMarginal C) mu - cw / R) / avgRate (ratioEnvMarginal C) lam := by
  let lamBarMax := avgRate (ratioEnvMarginal C) lam
  let muBar := avgRate (ratioEnvMarginal C) mu
  let aStar := (muBar - cw / R) / lamBarMax
  have hlamBar_pos : 0 < lamBarMax := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  have hcwR_pos : 0 < cw / R := div_pos hcw hR
  have haStar_ge : 0 ≤ aStar := div_nonneg hnonneg hlamBar_pos.le
  have haStar_lt : aStar < 1 := (div_lt_one hlamBar_pos).mpr hlt
  have haStar_U : noRapidUtility R cw lam mu C aStar = 0 := by
    rw [noRapidUtility_apply]
    have hmul : aStar * lamBarMax = muBar - cw / R := div_mul_cancel₀ _ hlamBar_pos.ne'
    change R - cw / (muBar - aStar * lamBarMax) = 0
    rw [hmul, sub_sub_cancel, div_div_eq_mul_div, mul_div_cancel_left₀ _ hcw.ne', sub_self]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_a | hgt_a
    · have hden_gt : cw / R < muBar - a * lamBarMax := by
        have hmul : a * lamBarMax < muBar - cw / R := (lt_div_iff₀ hlamBar_pos).mp hlt_a
        linarith
      have hU_pos : 0 < noRapidUtility R cw lam mu C a := by
        rw [noRapidUtility_apply, sub_pos, div_lt_iff₀ (hcwR_pos.trans hden_gt)]
        have hmul := (div_lt_iff₀ hR).mp hden_gt
        linarith
      rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
      · exact (heq.2.1 rfl).not_gt hU_pos
      · linarith [heq.2.2.1 ⟨ha0, hlt_a.trans haStar_lt⟩]
    · have hden_pos : 0 < muBar - a * lamBarMax := sub_pos.mpr hstab
      have hden_lt : muBar - a * lamBarMax < cw / R := by
        have hmul : muBar - cw / R < a * lamBarMax := (div_lt_iff₀ hlamBar_pos).mp hgt_a
        linarith
      have hU_neg : noRapidUtility R cw lam mu C a < 0 := by
        rw [noRapidUtility_apply, sub_neg, lt_div_iff₀ hden_pos]
        have hmul := (lt_div_iff₀ hR).mp hden_lt
        linarith
      rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
      · exact (heq.2.2.2 rfl).not_gt hU_neg
      · linarith [heq.2.2.1 ⟨haStar_ge.trans_lt hgt_a, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    exact ⟨⟨haStar_ge, haStar_lt.le⟩, fun _ ↦ haStar_U.le, fun _ ↦ haStar_U,
      fun h ↦ absurd h haStar_lt.ne⟩

/-- **Subsection 5.1 equilibrium classification, Case 3**: when `muBar - cw / R < 0`, pure
balking `a* = 0` is the unique NO rapid-oscillation equilibrium among strategies satisfying
`a * lamBarMax < muBar`. -/
theorem noRapidEquilibrium_case3 {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hcase : avgRate (ratioEnvMarginal C) mu - cw / R < 0)
    (hstab : a * avgRate (ratioEnvMarginal C) lam < avgRate (ratioEnvMarginal C) mu) :
    IsNoEquilibrium (noRapidUtility R cw lam mu C) a ↔ a = 0 := by
  let lamBarMax := avgRate (ratioEnvMarginal C) lam
  let muBar := avgRate (ratioEnvMarginal C) mu
  have hlamBar_pos : 0 < lamBarMax := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  have hmuBar_pos : 0 < muBar := avgRate_pos (ratioEnvMarginal_pos hC) hmu
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
    · rfl
    · exfalso
      have hden_pos : 0 < muBar - a * lamBarMax := sub_pos.mpr hstab
      have hden_lt : muBar - a * lamBarMax < cw / R := by
        nlinarith [hlamBar_pos, ha0, (show muBar - cw / R < 0 from hcase)]
      have hU_neg : noRapidUtility R cw lam mu C a < 0 := by
        rw [noRapidUtility_apply, sub_neg, lt_div_iff₀ hden_pos]
        have hmul := (lt_div_iff₀ hR).mp hden_lt
        linarith
      rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
      · exact (heq.2.2.2 rfl).not_gt hU_neg
      · linarith [heq.2.2.1 ⟨ha0, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ ?_, fun h ↦ absurd h.1 (lt_irrefl 0),
      fun h ↦ absurd h zero_ne_one⟩
    rw [noRapidUtility_apply, zero_mul, sub_zero, sub_nonpos, le_div_iff₀ hmuBar_pos]
    have hmul := (le_div_iff₀ hR).mp (show muBar ≤ cw / R by
      linarith [show muBar - cw / R < 0 from hcase])
    linarith

end NoRapidOscillations

/-! ### 5. Subsection 5.2: NO very slow transitions -/

section NoSlowTransitions

/-- Palm-weighted expected sojourn time
`f(a) = p^0_{0,•} / (μ_0 - a λ_0) + p^0_{1,•} / (μ_1 - a λ_1)` in the slow-transition limit. -/
noncomputable def noSlowMeanSojourn (lam mu : Fin 2 → ℝ) (C a : ℝ) : ℝ :=
  twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a * lam 0) +
    twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / (mu 1 - a * lam 1)

theorem noSlowMeanSojourn_def :
    noSlowMeanSojourn = fun lam mu C a ↦
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a * lam 0) +
        twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / (mu 1 - a * lam 1) := rfl

@[simp, grind =] theorem noSlowMeanSojourn_apply (lam mu : Fin 2 → ℝ) (C a : ℝ) :
    noSlowMeanSojourn lam mu C a =
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a * lam 0) +
        twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / (mu 1 - a * lam 1) := rfl

/-- Asymptotic expected NO joining utility `R - c_w * noSlowMeanSojourn lam mu C a` under very
slow environment transitions. -/
noncomputable def noSlowUtility (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) : ℝ :=
  R - cw * noSlowMeanSojourn lam mu C a

theorem noSlowUtility_def :
    noSlowUtility = fun R cw lam mu C a ↦ R - cw * noSlowMeanSojourn lam mu C a := rfl

@[simp, grind =] theorem noSlowUtility_apply (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) :
    noSlowUtility R cw lam mu C a = R - cw * noSlowMeanSojourn lam mu C a := rfl

/-- Traffic-intensity form of `noSlowMeanSojourn` in terms of `ρ_i = λ_i / μ_i`. -/
theorem noSlowMeanSojourn_eq_rho (lam mu : Fin 2 → ℝ) (C a : ℝ)
    (hmu0 : mu 0 ≠ 0) (hmu1 : mu 1 ≠ 0) :
    noSlowMeanSojourn lam mu C a =
      (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0) /
          (1 - a * (lam 0 / mu 0)) +
        (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1) /
          (1 - a * (lam 1 / mu 1)) := by
  rw [noSlowMeanSojourn_apply]
  congr 1 <;> { field_simp [hmu0, hmu1] }

/-- Traffic-intensity form of `noSlowUtility` in terms of `ρ_i = λ_i / μ_i`. -/
theorem noSlowUtility_eq_rho (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ)
    (hmu0 : mu 0 ≠ 0) (hmu1 : mu 1 ≠ 0) :
    noSlowUtility R cw lam mu C a =
      R - cw *
        ((twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0) /
            (1 - a * (lam 0 / mu 0)) +
          (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1) /
            (1 - a * (lam 1 / mu 1))) := by
  rw [noSlowUtility_apply, noSlowMeanSojourn_eq_rho lam mu C a hmu0 hmu1]

/-- Exact series evaluation of `noUtility` on the slow-transition limiting distribution
`ratioEnvMarginal C i * geomQueueDist (a * lam i / mu i) n` (`\label{eq:stationaryDNO}` +
`\label{eq:snslow}`). -/
theorem noUtility_noSlowDist (R cw : ℝ) {lam mu : Fin 2 → ℝ} {C a : ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (ha : 0 ≤ a)
    (hstab : ∀ i, a * lam i < mu i) :
    noUtility R cw lam mu 0 (ratioEnvMarginal C)
        (fun i n ↦ ratioEnvMarginal C i * geomQueueDist (a * lam i / mu i) n) =
      noSlowUtility R cw lam mu C a := by
  let pEnv := ratioEnvMarginal C
  let lamBar := avgRate pEnv lam
  have hlamBar_pos : 0 < lamBar := avgRate_pos (ratioEnvMarginal_pos hC) hlam
  have hterm (i : Fin 2) :
      (∑' n : ℕ, twoPhaseSojourn mu 0 i n *
        twoPhasePalmDist lam pEnv (fun j n ↦ pEnv j * geomQueueDist (a * lam j / mu j) n) i n) =
      twoPhasePalmPhaseMarginal lam pEnv i / (mu i - a * lam i) := by
    let ρi := a * lam i / mu i
    have hρ0 : 0 ≤ ρi := div_nonneg (mul_nonneg ha (hlam i).le) (hmu i).le
    have hρ1 : ρi < 1 := (div_lt_one (hmu i)).mpr (hstab i)
    have heq : (fun n : ℕ ↦ twoPhaseSojourn mu 0 i n *
        twoPhasePalmDist lam pEnv (fun j n ↦ pEnv j * geomQueueDist (a * lam j / mu j) n) i n) =
        fun n : ℕ ↦ (twoPhasePalmPhaseMarginal lam pEnv i / mu i) *
          ((n + 1 : ℝ) * geomQueueDist ρi n) := by
      ext n
      rw [twoPhaseSojourn_zero_eta (hmu 0).ne' (hmu 1).ne' i n,
        twoPhasePalmDist_apply, twoPhasePalmPhaseMarginal_apply]
      dsimp only [lamBar, ρi]
      ring
    rw [heq, tsum_mul_left, tsum_succ_mul_geomQueueDist hρ0 hρ1]
    have h1ρ : 1 - ρi = (mu i - a * lam i) / mu i := by
      dsimp only [ρi]; rw [one_sub_div (hmu i).ne']
    rw [h1ρ, inv_div]; field_simp [(hmu i).ne', (sub_pos.mpr (hstab i)).ne']
  rw [noUtility_apply, noSlowUtility_apply, noSlowMeanSojourn_apply, hterm 0, hterm 1]

/-- **Slow-transition limit of NO expected utility**: as `etaFam x 1 → 0` with
`etaFam x 0 / etaFam x 1 → C > 0` under within-phase stability `∀ i, a * lam i < mu i`,
`noQbdUtility R cw lam mu (etaFam x) a` converges to `noSlowUtility R cw lam mu C a`. -/
theorem tendsto_noQbdUtility_slow {α : Type*} {l : Filter α} (R cw : ℝ)
    {lam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C a : ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C) (ha : 0 ≤ a)
    (hstab : ∀ i, a * lam i < mu i)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ noQbdUtility R cw lam mu (etaFam x) a) l
      (𝓝 (noSlowUtility R cw lam mu C a)) := by
  let effLam : Fin 2 → ℝ := fun i ↦ a * lam i
  have heff_nn : ∀ i, 0 ≤ effLam i := fun i ↦ mul_nonneg ha (hlam i).le
  have hp_nn : ∀ᶠ x in l, ∀ i n, 0 ≤ qbdStationaryDist effLam mu (etaFam x) i n :=
    heta_pos.mono fun x hx_pos ↦ by
      have hx_dr : avgRate (twoPhaseEnvMarginal (etaFam x)) effLam <
          avgRate (twoPhaseEnvMarginal (etaFam x)) mu := by
        have hp := twoPhaseEnvMarginal_pos hx_pos
        rw [avgRate_def, avgRate_def]
        exact add_lt_add (mul_lt_mul_of_pos_left (hstab 0) (hp 0))
          (mul_lt_mul_of_pos_left (hstab 1) (hp 1))
      exact qbdStationaryDist_nonneg heff_nn hmu hx_pos hx_dr
  have hlim := tendsto_noUtility_of_pointwise_dom (R := R) (cw := cw) hlam hmu hC
    heta_pos heta_ratio hp_nn
    (eventually_qbdStationaryDist_le_geom_slow heff_nn hmu hstab heta_pos heta_zero heta_ratio)
    (fun i n ↦ tendsto_twoPhaseSojourn_slow_of_tendsto_div hmu heta_pos heta_zero heta_ratio i n)
    (fun i n ↦ tendsto_qbdStationaryDist_slow heff_nn hmu hstab hC heta_pos heta_zero
      heta_ratio i n)
  have htarget :
      R - cw *
          ((∑' n : ℕ, ((n + 1 : ℝ) / mu 0) *
              twoPhasePalmDist lam (ratioEnvMarginal C)
                (fun j n ↦ ratioEnvMarginal C j * geomQueueDist (effLam j / mu j) n) 0 n) +
            (∑' n : ℕ, ((n + 1 : ℝ) / mu 1) *
              twoPhasePalmDist lam (ratioEnvMarginal C)
                (fun j n ↦ ratioEnvMarginal C j * geomQueueDist (effLam j / mu j) n) 1 n)) =
        noSlowUtility R cw lam mu C a := by
    rw [← noUtility_noSlowDist R cw hlam hmu hC ha hstab, noUtility_apply]
    simp_rw [twoPhaseSojourn_zero_eta (hmu 0).ne' (hmu 1).ne']; rfl
  rwa [htarget] at hlim

/-- Algebraic increment identity for `noSlowMeanSojourn lam mu C`. -/
theorem noSlowMeanSojourn_sub (lam mu : Fin 2 → ℝ) (C a₁ a₂ : ℝ)
    (h01 : mu 0 - a₁ * lam 0 ≠ 0) (h02 : mu 0 - a₂ * lam 0 ≠ 0)
    (h11 : mu 1 - a₁ * lam 1 ≠ 0) (h12 : mu 1 - a₂ * lam 1 ≠ 0) :
    noSlowMeanSojourn lam mu C a₂ - noSlowMeanSojourn lam mu C a₁ =
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 * lam 0 * (a₂ - a₁) /
          ((mu 0 - a₂ * lam 0) * (mu 0 - a₁ * lam 0)) +
        twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 * lam 1 * (a₂ - a₁) /
          ((mu 1 - a₂ * lam 1) * (mu 1 - a₁ * lam 1)) := by
  rw [noSlowMeanSojourn_apply, noSlowMeanSojourn_apply]
  have e0 : twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a₂ * lam 0) -
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a₁ * lam 0) =
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 * lam 0 * (a₂ - a₁) /
        ((mu 0 - a₂ * lam 0) * (mu 0 - a₁ * lam 0)) := by
    rw [div_sub_div _ _ h02 h01]; congr 1; ring
  have e1 : twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / (mu 1 - a₂ * lam 1) -
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / (mu 1 - a₁ * lam 1) =
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 * lam 1 * (a₂ - a₁) /
        ((mu 1 - a₂ * lam 1) * (mu 1 - a₁ * lam 1)) := by
    rw [div_sub_div _ _ h12 h11]; congr 1; ring
  linarith

private lemma palmPhaseMarginal_ratio_pos {lam : Fin 2 → ℝ} {C : ℝ}
    (hlam : ∀ i, 0 < lam i) (hC : 0 < C) (i : Fin 2) :
    0 < twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) i :=
  div_pos (mul_pos (hlam i) (ratioEnvMarginal_pos hC i))
    (avgRate_pos (ratioEnvMarginal_pos hC) hlam)

/-- Strict monotonicity of `noSlowMeanSojourn lam mu C` on `[0, μ₁ / λ₁)` when `0 < C`,
`0 < λ_i`, `0 < μ_i`, and `λ₀ / μ₀ < λ₁ / μ₁`. -/
theorem strictMonoOn_noSlowMeanSojourn {lam mu : Fin 2 → ℝ} {C : ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) :
    StrictMonoOn (noSlowMeanSojourn lam mu C) (Set.Ico 0 (mu 1 / lam 1)) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hden1 (a : ℝ) (ha : a ∈ Set.Ico 0 (mu 1 / lam 1)) : 0 < mu 1 - a * lam 1 :=
    sub_pos.mpr ((lt_div_iff₀ (hlam 1)).mp ha.2)
  have hden0 (a : ℝ) (ha : a ∈ Set.Ico 0 (mu 1 / lam 1)) : 0 < mu 0 - a * lam 0 := by
    have ha_le : a * (lam 0 / mu 0) ≤ a * (lam 1 / mu 1) :=
      mul_le_mul_of_nonneg_left hrho.le ha.1
    have ha_lt1 : a * (lam 1 / mu 1) < 1 := by
      have h1 : a * lam 1 < mu 1 := (lt_div_iff₀ (hlam 1)).mp ha.2
      rw [← mul_div_assoc]; exact (div_lt_one (hmu 1)).mpr h1
    have ha0_lt : a * (lam 0 / mu 0) < 1 := ha_le.trans_lt ha_lt1
    rw [← mul_div_assoc] at ha0_lt
    exact sub_pos.mpr ((div_lt_one (hmu 0)).mp ha0_lt)
  have hp0 := palmPhaseMarginal_ratio_pos hlam hC 0
  have hp1 := palmPhaseMarginal_ratio_pos hlam hC 1
  rw [← sub_pos, noSlowMeanSojourn_sub lam mu C a₁ a₂ (hden0 a₁ ha₁).ne' (hden0 a₂ ha₂).ne'
    (hden1 a₁ ha₁).ne' (hden1 a₂ ha₂).ne']
  exact add_pos
    (div_pos (mul_pos (mul_pos hp0 (hlam 0)) (sub_pos.mpr hlt))
      (mul_pos (hden0 a₂ ha₂) (hden0 a₁ ha₁)))
    (div_pos (mul_pos (mul_pos hp1 (hlam 1)) (sub_pos.mpr hlt))
      (mul_pos (hden1 a₂ ha₂) (hden1 a₁ ha₁)))

/-- Value of `noSlowMeanSojourn lam mu C` at `a = 0`. -/
theorem noSlowMeanSojourn_zero (lam mu : Fin 2 → ℝ) (C : ℝ) :
    noSlowMeanSojourn lam mu C 0 =
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0 +
        twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1 := by
  simp [noSlowMeanSojourn_apply]

/-- Vertical asymptote of `noSlowMeanSojourn lam mu C` as `a → (μ₁ / λ₁)⁻` when `0 < C`,
`0 < λ_i`, `0 < μ_i`, and `λ₀ / μ₀ < λ₁ / μ₁`. -/
theorem tendsto_noSlowMeanSojourn_nhdsLT {lam mu : Fin 2 → ℝ} {C : ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) :
    Tendsto (noSlowMeanSojourn lam mu C) (𝓝[<] (mu 1 / lam 1)) atTop := by
  let a₂ := mu 1 / lam 1
  have hden0_lim : 0 < mu 0 - a₂ * lam 0 := by
    have h1 : lam 0 * mu 1 < lam 1 * mu 0 := by
      have h := mul_lt_mul_of_pos_right hrho (mul_pos (hmu 0) (hmu 1))
      have e0 : (lam 0 / mu 0) * (mu 0 * mu 1) = lam 0 * mu 1 := by field_simp [(hmu 0).ne']
      have e1 : (lam 1 / mu 1) * (mu 0 * mu 1) = lam 1 * mu 0 := by field_simp [(hmu 1).ne']
      linarith
    have hmul : a₂ * lam 0 < mu 0 := by
      dsimp only [a₂]; rw [div_mul_eq_mul_div, div_lt_iff₀ (hlam 1)]; linarith
    exact sub_pos.mpr hmul
  have hterm0 : Tendsto
      (fun a ↦ twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a * lam 0))
      (𝓝[<] a₂)
      (𝓝 (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a₂ * lam 0))) := by
    have hcont : ContinuousAt
        (fun a ↦ twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / (mu 0 - a * lam 0)) a₂ :=
      ContinuousAt.div continuousAt_const
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden0_lim.ne'
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden1_gt : Tendsto (fun a ↦ mu 1 - a * lam 1) (𝓝[<] a₂) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun a (ha : a < mu 1 / lam 1) ↦
      sub_pos.mpr ((lt_div_iff₀ (hlam 1)).mp ha)⟩
    have hlim : Tendsto (fun a ↦ mu 1 - a * lam 1) (𝓝 a₂) (𝓝 (mu 1 - a₂ * lam 1)) :=
      (tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds))
    have hzero : mu 1 - a₂ * lam 1 = 0 := by
      dsimp only [a₂]; rw [div_mul_cancel₀ _ (hlam 1).ne', sub_self]
    rw [hzero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hp1 := palmPhaseMarginal_ratio_pos hlam hC 1
  have hterm1 : Tendsto
      (fun a ↦ twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / (mu 1 - a * lam 1))
      (𝓝[<] a₂) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      Filter.Tendsto.const_mul_atTop hp1 (tendsto_inv_nhdsGT_zero.comp hden1_gt)
  exact Filter.Tendsto.add_atTop hterm0 hterm1

/-- Discriminant `D` of the quadratic equation determining the interior NO slow-transition
equilibrium joining probability. -/
noncomputable def noSlowDiscriminant (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) : ℝ :=
  let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
  let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
  let ρ0 := lam 0 / mu 0
  let ρ1 := lam 1 / mu 1
  ((ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1) ^ 2 -
    4 * ρ0 * ρ1 * (R / cw) * (R / cw - p0 / mu 0 - p1 / mu 1)

theorem noSlowDiscriminant_def :
    noSlowDiscriminant = fun R cw lam mu C ↦
      let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
      let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
      let ρ0 := lam 0 / mu 0
      let ρ1 := lam 1 / mu 1
      ((ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1) ^ 2 -
        4 * ρ0 * ρ1 * (R / cw) * (R / cw - p0 / mu 0 - p1 / mu 1) := rfl

@[simp, grind =] theorem noSlowDiscriminant_apply (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) :
    noSlowDiscriminant R cw lam mu C =
      let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
      let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
      let ρ0 := lam 0 / mu 0
      let ρ1 := lam 1 / mu 1
      ((ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1) ^ 2 -
        4 * ρ0 * ρ1 * (R / cw) * (R / cw - p0 / mu 0 - p1 / mu 1) := rfl

/-- Closed-form interior equilibrium joining probability `a*` in the slow-transition limit. -/
noncomputable def noSlowInteriorRoot (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) : ℝ :=
  let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
  let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
  let ρ0 := lam 0 / mu 0
  let ρ1 := lam 1 / mu 1
  ((ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1 -
      Real.sqrt (noSlowDiscriminant R cw lam mu C)) /
    (2 * ρ0 * ρ1 * (R / cw))

theorem noSlowInteriorRoot_def :
    noSlowInteriorRoot = fun R cw lam mu C ↦
      let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
      let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
      let ρ0 := lam 0 / mu 0
      let ρ1 := lam 1 / mu 1
      ((ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1 -
          Real.sqrt (noSlowDiscriminant R cw lam mu C)) /
        (2 * ρ0 * ρ1 * (R / cw)) := rfl

@[simp, grind =] theorem noSlowInteriorRoot_apply (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) :
    noSlowInteriorRoot R cw lam mu C =
      let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
      let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
      let ρ0 := lam 0 / mu 0
      let ρ1 := lam 1 / mu 1
      ((ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1 -
          Real.sqrt (noSlowDiscriminant R cw lam mu C)) /
        (2 * ρ0 * ρ1 * (R / cw)) := rfl

private noncomputable def noSlowQuadPoly (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) : ℝ :=
  let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
  let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
  let ρ0 := lam 0 / mu 0
  let ρ1 := lam 1 / mu 1
  let K := R / cw
  (ρ0 * ρ1 * K) * a ^ 2 - ((ρ0 + ρ1) * K - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1) * a +
    (K - p0 / mu 0 - p1 / mu 1)

private lemma noSlowQuadPoly_eq_factor (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) :
    noSlowQuadPoly R cw lam mu C a =
      let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
      let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
      let ρ0 := lam 0 / mu 0
      let ρ1 := lam 1 / mu 1
      (R / cw) * (1 - a * ρ0) * (1 - a * ρ1) -
        (p0 / mu 0) * (1 - a * ρ1) - (p1 / mu 1) * (1 - a * ρ0) := by
  dsimp only [noSlowQuadPoly]; ring

private lemma four_mul_A_mul_noSlowQuadPoly (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C a : ℝ) :
    let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
    let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
    let ρ0 := lam 0 / mu 0
    let ρ1 := lam 1 / mu 1
    let A := ρ0 * ρ1 * (R / cw)
    let B := (ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1
    4 * A * noSlowQuadPoly R cw lam mu C a =
      (2 * A * a - B) ^ 2 - noSlowDiscriminant R cw lam mu C := by
  dsimp only [noSlowQuadPoly, noSlowDiscriminant]; ring

private lemma noSlowQuadPoly_inv_rho1_neg {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) :
    noSlowQuadPoly R cw lam mu C (mu 1 / lam 1) < 0 := by
  let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
  let ρ0 := lam 0 / mu 0
  let ρ1 := lam 1 / mu 1
  have hp1 : 0 < p1 := palmPhaseMarginal_ratio_pos hlam hC 1
  have hρ1 : 0 < ρ1 := div_pos (hlam 1) (hmu 1)
  have hval : noSlowQuadPoly R cw lam mu C (mu 1 / lam 1) =
      -(p1 / mu 1) * (1 - ρ0 / ρ1) := by
    rw [noSlowQuadPoly_eq_factor]
    dsimp only [p1, ρ0, ρ1]
    field_simp [(hlam 1).ne', (hmu 1).ne']
    ring
  rw [hval]
  have hsub : 0 < 1 - ρ0 / ρ1 := sub_pos.mpr ((div_lt_one hρ1).mpr hrho)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hp1 (hmu 1))) hsub

private lemma noSlowQuadPoly_one_eq {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hmu0 : mu 0 ≠ 0) (hmu1 : mu 1 ≠ 0)
    (hρ0 : 1 - lam 0 / mu 0 ≠ 0) (hρ1 : 1 - lam 1 / mu 1 ≠ 0) :
    noSlowQuadPoly R cw lam mu C 1 =
      (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) *
        (R / cw - noSlowMeanSojourn lam mu C 1) := by
  rw [noSlowQuadPoly_eq_factor, noSlowMeanSojourn_eq_rho lam mu C 1 hmu0 hmu1]
  simp only [one_mul]
  have e0 : (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) *
      ((twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0) / (1 - lam 0 / mu 0)) =
      (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0) * (1 - lam 1 / mu 1) := by
    rw [mul_right_comm, mul_div_cancel₀ _ hρ0]
  have e1 : (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) *
      ((twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1) / (1 - lam 1 / mu 1)) =
      (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1) * (1 - lam 0 / mu 0) := by
    rw [mul_assoc, mul_div_cancel₀ _ hρ1, mul_comm]
  calc (R / cw) * (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) -
          (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0) * (1 - lam 1 / mu 1) -
          (twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1) * (1 - lam 0 / mu 0)
      = (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) * (R / cw) -
          (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) *
            ((twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0) / (1 - lam 0 / mu 0)) -
          (1 - lam 0 / mu 0) * (1 - lam 1 / mu 1) *
            ((twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1) /
              (1 - lam 1 / mu 1)) := by
        rw [e0, e1]; ring
    _ = _ := by ring

/-- Strict positivity of the quadratic discriminant `noSlowDiscriminant R cw lam mu C`. -/
theorem noSlowDiscriminant_pos {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) :
    0 < noSlowDiscriminant R cw lam mu C := by
  let ρ0 := lam 0 / mu 0
  let ρ1 := lam 1 / mu 1
  let A := ρ0 * ρ1 * (R / cw)
  have hA : 0 < A := mul_pos (mul_pos (div_pos (hlam 0) (hmu 0)) (div_pos (hlam 1) (hmu 1)))
    (div_pos hR hcw)
  have hP := noSlowQuadPoly_inv_rho1_neg (R := R) (cw := cw) hlam hmu hC hrho
  have hid := four_mul_A_mul_noSlowQuadPoly R cw lam mu C (mu 1 / lam 1)
  have hneg : 4 * A * noSlowQuadPoly R cw lam mu C (mu 1 / lam 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hP
  nlinarith [sq_nonneg (2 * A * (mu 1 / lam 1) -
    ((ρ0 + ρ1) * (R / cw) -
      ρ1 * twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0 -
      ρ0 * twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1))]

private lemma noSlowQuad_discriminant_eq (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) :
    let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
    let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
    let ρ0 := lam 0 / mu 0
    let ρ1 := lam 1 / mu 1
    let K := R / cw
    let A := ρ0 * ρ1 * K
    let B := (ρ0 + ρ1) * K - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1
    let C0 := K - p0 / mu 0 - p1 / mu 1
    noSlowDiscriminant R cw lam mu C = B ^ 2 - 4 * A * C0 := by
  dsimp only [noSlowDiscriminant]; ring

private lemma noSlowInteriorRoot_eq_sub_sqrt (R cw : ℝ) (lam mu : Fin 2 → ℝ) (C : ℝ) :
    let p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
    let p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
    let ρ0 := lam 0 / mu 0
    let ρ1 := lam 1 / mu 1
    let K := R / cw
    let A := ρ0 * ρ1 * K
    let B := (ρ0 + ρ1) * K - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1
    noSlowInteriorRoot R cw lam mu C =
      (B - Real.sqrt (noSlowDiscriminant R cw lam mu C)) / (2 * A) := by
  rw [noSlowInteriorRoot_apply]; dsimp only; ring

/-- Membership of `noSlowInteriorRoot R cw lam mu C` in the open interval `(0, min 1 (μ₁ / λ₁))`
when `f(0) < R / c_w` and either `1 ≤ ρ₂` or `R / c_w < f(1)`. -/
theorem noSlowInteriorRoot_mem_Ioo {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1)
    (hgt0 : noSlowMeanSojourn lam mu C 0 < R / cw)
    (hupper : 1 ≤ lam 1 / mu 1 ∨ R / cw < noSlowMeanSojourn lam mu C 1) :
    noSlowInteriorRoot R cw lam mu C ∈ Set.Ioo 0 (min 1 (mu 1 / lam 1)) := by
  set p0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
  set p1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
  set ρ0 := lam 0 / mu 0
  set ρ1 := lam 1 / mu 1
  set A := ρ0 * ρ1 * (R / cw)
  set B := (ρ0 + ρ1) * (R / cw) - ρ1 * p0 / mu 0 - ρ0 * p1 / mu 1
  set C0 := R / cw - p0 / mu 0 - p1 / mu 1
  have hA : 0 < A := mul_pos (mul_pos (div_pos (hlam 0) (hmu 0)) (div_pos (hlam 1) (hmu 1)))
    (div_pos hR hcw)
  have hC0 : 0 < C0 := by
    dsimp only [C0, p0, p1]; rw [noSlowMeanSojourn_zero] at hgt0; linarith
  have hD : 0 < noSlowDiscriminant R cw lam mu C :=
    noSlowDiscriminant_pos hR hcw hlam hmu hC hrho
  have hsqrt_sq : Real.sqrt (noSlowDiscriminant R cw lam mu C) ^ 2 =
      noSlowDiscriminant R cw lam mu C := Real.sq_sqrt hD.le
  have hsqrt_pos : 0 < Real.sqrt (noSlowDiscriminant R cw lam mu C) := Real.sqrt_pos.mpr hD
  have hD_eq : noSlowDiscriminant R cw lam mu C = B ^ 2 - 4 * A * C0 :=
    noSlowQuad_discriminant_eq R cw lam mu C
  have hP_inv := noSlowQuadPoly_inv_rho1_neg (R := R) (cw := cw) hlam hmu hC hrho
  have hB : 0 < B := by
    have hP_exp : A * (mu 1 / lam 1) ^ 2 - B * (mu 1 / lam 1) + C0 < 0 := hP_inv
    have hpos1 : 0 < A * (mu 1 / lam 1) ^ 2 + C0 :=
      add_pos (mul_pos hA (sq_pos_of_pos (div_pos (hmu 1) (hlam 1)))) hC0
    have hBmul : 0 < B * (mu 1 / lam 1) := by linarith
    exact pos_of_mul_pos_left hBmul (div_pos (hmu 1) (hlam 1)).le
  have hroot_eq : noSlowInteriorRoot R cw lam mu C =
      (B - Real.sqrt (noSlowDiscriminant R cw lam mu C)) / (2 * A) :=
    noSlowInteriorRoot_eq_sub_sqrt R cw lam mu C
  have hroot_pos : 0 < noSlowInteriorRoot R cw lam mu C := by
    rw [hroot_eq]; exact div_pos (by nlinarith) (by positivity)
  have hroot_lt_inv : noSlowInteriorRoot R cw lam mu C < mu 1 / lam 1 := by
    rw [hroot_eq, div_lt_iff₀ (by positivity)]
    have hid := four_mul_A_mul_noSlowQuadPoly R cw lam mu C (mu 1 / lam 1)
    have hneg : 4 * A * noSlowQuadPoly R cw lam mu C (mu 1 / lam 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hP_inv
    nlinarith
  have hroot_lt_one : noSlowInteriorRoot R cw lam mu C < 1 := by
    by_cases hρ1_ge : 1 ≤ ρ1
    · have hinv_le : mu 1 / lam 1 ≤ 1 := by
        rw [div_le_one (hlam 1)]; exact (one_le_div (hmu 1)).mp hρ1_ge
      exact hroot_lt_inv.trans_le hinv_le
    · push Not at hρ1_ge
      have hlt1 : R / cw < noSlowMeanSojourn lam mu C 1 :=
        hupper.resolve_left hρ1_ge.not_ge
      have hρ0_lt : ρ0 < 1 := hrho.trans hρ1_ge
      have hP1 : noSlowQuadPoly R cw lam mu C 1 < 0 := by
        rw [noSlowQuadPoly_one_eq (hmu 0).ne' (hmu 1).ne'
          (sub_pos.mpr hρ0_lt).ne' (sub_pos.mpr hρ1_ge).ne']
        exact mul_neg_of_pos_of_neg
          (mul_pos (sub_pos.mpr hρ0_lt) (sub_pos.mpr hρ1_ge)) (sub_neg.mpr hlt1)
      rw [hroot_eq, div_lt_one (by positivity)]
      have hid := four_mul_A_mul_noSlowQuadPoly R cw lam mu C 1
      have hneg : 4 * A * noSlowQuadPoly R cw lam mu C 1 < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hP1
      nlinarith
  exact ⟨hroot_pos, lt_min hroot_lt_one hroot_lt_inv⟩

/-- Boundary identity `noSlowInteriorRoot R cw lam mu C = 1` when `ρ₂ < 1` and
`R / c_w = noSlowMeanSojourn lam mu C 1`. -/
theorem noSlowInteriorRoot_eq_one {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) (hρ1_lt : lam 1 / mu 1 < 1)
    (hgt0 : noSlowMeanSojourn lam mu C 0 < R / cw)
    (heq1 : R / cw = noSlowMeanSojourn lam mu C 1) :
    noSlowInteriorRoot R cw lam mu C = 1 := by
  have hA : 0 < (lam 0 / mu 0) * (lam 1 / mu 1) * (R / cw) :=
    mul_pos (mul_pos (div_pos (hlam 0) (hmu 0)) (div_pos (hlam 1) (hmu 1))) (div_pos hR hcw)
  have hC0 : 0 < R / cw - twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0 -
      twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1 := by
    rw [noSlowMeanSojourn_zero] at hgt0; linarith
  have hD : 0 < noSlowDiscriminant R cw lam mu C :=
    noSlowDiscriminant_pos hR hcw hlam hmu hC hrho
  have hsqrt_sq : Real.sqrt (noSlowDiscriminant R cw lam mu C) ^ 2 =
      noSlowDiscriminant R cw lam mu C := Real.sq_sqrt hD.le
  have hsqrt_pos : 0 < Real.sqrt (noSlowDiscriminant R cw lam mu C) := Real.sqrt_pos.mpr hD
  have hP1 : noSlowQuadPoly R cw lam mu C 1 = 0 := by
    rw [noSlowQuadPoly_one_eq (hmu 0).ne' (hmu 1).ne'
      (sub_pos.mpr (hrho.trans hρ1_lt)).ne' (sub_pos.mpr hρ1_lt).ne', heq1, sub_self, mul_zero]
  set A := (lam 0 / mu 0) * (lam 1 / mu 1) * (R / cw)
  set B := (lam 0 / mu 0 + lam 1 / mu 1) * (R / cw) -
    (lam 1 / mu 1) * twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0 -
    (lam 0 / mu 0) * twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1
  set C0 := R / cw - twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0 / mu 0 -
    twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1 / mu 1
  have hP1_exp : A - B + C0 = 0 := by
    simpa only [noSlowQuadPoly, one_pow, mul_one] using hP1
  have hB_eq : B = A + C0 := by linarith
  have hinv_gt1 : 1 < mu 1 / lam 1 := (one_lt_div (hlam 1)).mpr ((div_lt_one (hmu 1)).mp hρ1_lt)
  have hP_inv_exp : A * (mu 1 / lam 1) ^ 2 - B * (mu 1 / lam 1) + C0 < 0 :=
    noSlowQuadPoly_inv_rho1_neg (R := R) (cw := cw) hlam hmu hC hrho
  have hAC0 : A < C0 := by
    have hfac : (mu 1 / lam 1 - 1) * (A * (mu 1 / lam 1) - C0) < 0 := by
      have hid_f : (mu 1 / lam 1 - 1) * (A * (mu 1 / lam 1) - C0) =
          A * (mu 1 / lam 1) ^ 2 - (A + C0) * (mu 1 / lam 1) + C0 := by ring
      rw [hB_eq] at hP_inv_exp
      linarith
    have hneg_f : A * (mu 1 / lam 1) - C0 < 0 := by
      by_contra hge; push Not at hge
      linarith [mul_nonneg (sub_pos.mpr hinv_gt1).le hge]
    nlinarith
  have hB_gt_2A : 2 * A < B := by linarith
  have hsq_eq : (B - 2 * A) ^ 2 = noSlowDiscriminant R cw lam mu C := by
    have hid := four_mul_A_mul_noSlowQuadPoly R cw lam mu C 1
    dsimp only [noSlowQuadPoly, noSlowDiscriminant, A, B] at hid hP1 ⊢
    linear_combination 4 * A * hP1 - hid
  have hsqrt_eq : Real.sqrt (noSlowDiscriminant R cw lam mu C) = B - 2 * A := by
    nlinarith [sub_pos.mpr hB_gt_2A]
  rw [noSlowInteriorRoot_eq_sub_sqrt R cw lam mu C]
  change (B - Real.sqrt (noSlowDiscriminant R cw lam mu C)) / (2 * A) = 1
  rw [hsqrt_eq, sub_sub_cancel, div_self (by positivity)]

/-- Exact root property: `noSlowMeanSojourn lam mu C (noSlowInteriorRoot R cw lam mu C) = R / cw`
(and hence `noSlowUtility R cw lam mu C (noSlowInteriorRoot R cw lam mu C) = 0`) whenever
`f(0) < R / c_w` and either `1 ≤ ρ₂` or `R / c_w ≤ f(1)`. -/
theorem noSlowMeanSojourn_noSlowInteriorRoot {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1)
    (hgt0 : noSlowMeanSojourn lam mu C 0 < R / cw)
    (hupper : 1 ≤ lam 1 / mu 1 ∨ R / cw ≤ noSlowMeanSojourn lam mu C 1) :
    noSlowMeanSojourn lam mu C (noSlowInteriorRoot R cw lam mu C) = R / cw := by
  let aStar := noSlowInteriorRoot R cw lam mu C
  let r0 := lam 0 / mu 0
  let r1 := lam 1 / mu 1
  have hD : 0 < noSlowDiscriminant R cw lam mu C :=
    noSlowDiscriminant_pos hR hcw hlam hmu hC hrho
  have haStar_lt_inv : aStar < mu 1 / lam 1 := by
    rcases hupper with hρ1_ge | hle1
    · exact (noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_ge)).2.trans_le
        (min_le_right _ _)
    · rcases eq_or_lt_of_le hle1 with heq1 | hlt1
      · by_cases hρ1_lt : r1 < 1
        · rw [show aStar = 1 from
            noSlowInteriorRoot_eq_one hR hcw hlam hmu hC hrho hρ1_lt hgt0 heq1]
          exact (one_lt_div (hlam 1)).mpr ((div_lt_one (hmu 1)).mp hρ1_lt)
        · push Not at hρ1_lt
          exact (noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_lt)).2.trans_le
            (min_le_right _ _)
      · exact (noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inr hlt1)).2.trans_le
          (min_le_right _ _)
  have hden1 : 0 < 1 - aStar * r1 := by
    have h1 : aStar * lam 1 < mu 1 := (lt_div_iff₀ (hlam 1)).mp haStar_lt_inv
    dsimp only [r1]; rw [← mul_div_assoc]; exact sub_pos.mpr ((div_lt_one (hmu 1)).mpr h1)
  have haStar_nonneg : 0 ≤ aStar := by
    rcases hupper with hρ1_ge | hle1
    · exact (noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_ge)).1.le
    · rcases eq_or_lt_of_le hle1 with heq1 | hlt1
      · by_cases hρ1_lt : r1 < 1
        · rw [show aStar = 1 from
            noSlowInteriorRoot_eq_one hR hcw hlam hmu hC hrho hρ1_lt hgt0 heq1]
          exact zero_le_one
        · push Not at hρ1_lt
          exact (noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_lt)).1.le
      · exact (noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inr hlt1)).1.le
  have hden0 : 0 < 1 - aStar * r0 := by
    have hle : aStar * r0 ≤ aStar * r1 := mul_le_mul_of_nonneg_left hrho.le haStar_nonneg
    linarith
  let q0 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 0
  let q1 := twoPhasePalmPhaseMarginal lam (ratioEnvMarginal C) 1
  let aCoeff := r0 * r1 * (R / cw)
  let bCoeff := (r0 + r1) * (R / cw) - r1 * q0 / mu 0 - r0 * q1 / mu 1
  have haCoeff_pos : 0 < aCoeff :=
    mul_pos (mul_pos (div_pos (hlam 0) (hmu 0)) (div_pos (hlam 1) (hmu 1))) (div_pos hR hcw)
  have hP0 : noSlowQuadPoly R cw lam mu C aStar = 0 := by
    have hid := four_mul_A_mul_noSlowQuadPoly R cw lam mu C aStar
    have ha_eq : aStar = (bCoeff - Real.sqrt (noSlowDiscriminant R cw lam mu C)) / (2 * aCoeff) :=
      noSlowInteriorRoot_eq_sub_sqrt R cw lam mu C
    have h2A : 2 * aCoeff * aStar - bCoeff = -Real.sqrt (noSlowDiscriminant R cw lam mu C) := by
      rw [ha_eq, mul_div_cancel₀ _ (by positivity)]; ring
    have hid' : 4 * aCoeff * noSlowQuadPoly R cw lam mu C aStar =
        (2 * aCoeff * aStar - bCoeff) ^ 2 - noSlowDiscriminant R cw lam mu C := hid
    rw [h2A, neg_sq, Real.sq_sqrt hD.le, sub_self] at hid'
    exact (mul_eq_zero.mp hid').resolve_left (by positivity)
  rw [noSlowQuadPoly_eq_factor] at hP0
  have hP0' : (R / cw) * (1 - aStar * r0) * (1 - aStar * r1) -
      (q0 / mu 0) * (1 - aStar * r1) - (q1 / mu 1) * (1 - aStar * r0) = 0 := hP0
  rw [noSlowMeanSojourn_eq_rho lam mu C aStar (hmu 0).ne' (hmu 1).ne']
  change (q0 / mu 0) / (1 - aStar * r0) + (q1 / mu 1) / (1 - aStar * r1) = R / cw
  rw [div_add_div _ _ hden0.ne' hden1.ne', div_eq_iff (mul_pos hden0 hden1).ne']
  linarith

/-- Utility vanishing `noSlowUtility R cw lam mu C (noSlowInteriorRoot R cw lam mu C) = 0` at the
interior quadratic equilibrium root. -/
theorem noSlowUtility_noSlowInteriorRoot {R cw C : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1)
    (hgt0 : noSlowMeanSojourn lam mu C 0 < R / cw)
    (hupper : 1 ≤ lam 1 / mu 1 ∨ R / cw ≤ noSlowMeanSojourn lam mu C 1) :
    noSlowUtility R cw lam mu C (noSlowInteriorRoot R cw lam mu C) = 0 := by
  rw [noSlowUtility_apply,
    noSlowMeanSojourn_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 hupper,
    mul_div_cancel₀ _ hcw.ne', sub_self]

/-- **Subsection 5.2 equilibrium classification, Case 1**: when
`R / c_w ≤ f(0)`, pure balking `a* = 0` is the unique NO slow-transition equilibrium on
`[0, 1] ∩ (-∞, μ₁ / λ₁)`. -/
theorem noSlowEquilibrium_case1 {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1)
    (hcase : R / cw ≤ noSlowMeanSojourn lam mu C 0)
    (hstab : a < mu 1 / lam 1) :
    IsNoEquilibrium (noSlowUtility R cw lam mu C) a ↔ a = 0 := by
  have hmono := strictMonoOn_noSlowMeanSojourn hlam hmu hC hrho
  have hdom0 : (0 : ℝ) ∈ Set.Ico 0 (mu 1 / lam 1) := ⟨le_rfl, div_pos (hmu 1) (hlam 1)⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
    · rfl
    · exfalso
      have hf_gt : R / cw < noSlowMeanSojourn lam mu C a :=
        hcase.trans_lt (hmono hdom0 ⟨ha0.le, hstab⟩ ha0)
      have hU_neg : noSlowUtility R cw lam mu C a < 0 := by
        rw [noSlowUtility_apply, sub_neg]; exact (div_lt_iff₀' hcw).mp hf_gt
      rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
      · exact (heq.2.2.2 rfl).not_gt hU_neg
      · linarith [heq.2.2.1 ⟨ha0, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ ?_, fun h ↦ absurd h.1 (lt_irrefl 0),
      fun h ↦ absurd h zero_ne_one⟩
    rw [noSlowUtility_apply, sub_nonpos]; exact (div_le_iff₀' hcw).mp hcase

/-- **Subsection 5.2 equilibrium classification, Case 2(a)**: when `ρ₂ < 1` and
`f(1) < R / c_w`, full joining `a* = 1` is the unique NO slow-transition equilibrium. -/
theorem noSlowEquilibrium_case2a {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) (hρ1_lt : lam 1 / mu 1 < 1)
    (hcase : noSlowMeanSojourn lam mu C 1 < R / cw) :
    IsNoEquilibrium (noSlowUtility R cw lam mu C) a ↔ a = 1 := by
  have hinv_gt1 : 1 < mu 1 / lam 1 := (one_lt_div (hlam 1)).mpr ((div_lt_one (hmu 1)).mp hρ1_lt)
  have hmono := strictMonoOn_noSlowMeanSojourn hlam hmu hC hrho
  have hdom1 : (1 : ℝ) ∈ Set.Ico 0 (mu 1 / lam 1) := ⟨zero_le_one, hinv_gt1⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
    · rfl
    · exfalso
      have hf_lt : noSlowMeanSojourn lam mu C a < R / cw :=
        (hmono ⟨heq.1.1, ha1.trans hinv_gt1⟩ hdom1 ha1).trans hcase
      have hU_pos : 0 < noSlowUtility R cw lam mu C a := by
        rw [noSlowUtility_apply, sub_pos]; exact (lt_div_iff₀' hcw).mp hf_lt
      rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
      · exact (heq.2.1 rfl).not_gt hU_pos
      · linarith [heq.2.2.1 ⟨ha0, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    refine ⟨⟨zero_le_one, le_rfl⟩, fun h ↦ absurd h one_ne_zero,
      fun h ↦ absurd h.2 (lt_irrefl 1), fun _ ↦ ?_⟩
    rw [noSlowUtility_apply, sub_nonneg]; exact (le_div_iff₀' hcw).mp hcase.le

/-- **Subsection 5.2 equilibrium classification, Case 2(b)**: when `ρ₂ < 1` and
`f(0) < R / c_w ≤ f(1)`, the explicit quadratic root `noSlowInteriorRoot R cw lam mu C` is the
unique NO slow-transition equilibrium. -/
theorem noSlowEquilibrium_case2b {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) (hρ1_lt : lam 1 / mu 1 < 1)
    (hgt0 : noSlowMeanSojourn lam mu C 0 < R / cw)
    (hle1 : R / cw ≤ noSlowMeanSojourn lam mu C 1) :
    IsNoEquilibrium (noSlowUtility R cw lam mu C) a ↔
      a = noSlowInteriorRoot R cw lam mu C := by
  let aStar := noSlowInteriorRoot R cw lam mu C
  have hinv_gt1 : 1 < mu 1 / lam 1 := (one_lt_div (hlam 1)).mpr ((div_lt_one (hmu 1)).mp hρ1_lt)
  have hmono := strictMonoOn_noSlowMeanSojourn hlam hmu hC hrho
  have haStar_U : noSlowUtility R cw lam mu C aStar = 0 :=
    noSlowUtility_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 (Or.inr hle1)
  have haStar_mem : aStar ∈ Set.Ioc 0 1 := by
    rcases eq_or_lt_of_le hle1 with heq1 | hlt1
    · rw [show aStar = 1 from noSlowInteriorRoot_eq_one hR hcw hlam hmu hC hrho hρ1_lt hgt0 heq1]
      exact ⟨zero_lt_one, le_rfl⟩
    · have hmem := noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inr hlt1)
      exact ⟨hmem.1, hmem.2.le.trans (min_le_left _ _)⟩
  have haStar_dom : aStar ∈ Set.Ico 0 (mu 1 / lam 1) :=
    ⟨haStar_mem.1.le, haStar_mem.2.trans_lt hinv_gt1⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_a | hgt_a
    · have hf_lt : noSlowMeanSojourn lam mu C a < R / cw := by
        rw [← noSlowMeanSojourn_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 (Or.inr hle1)]
        exact hmono ⟨heq.1.1, heq.1.2.trans_lt hinv_gt1⟩ haStar_dom hlt_a
      have hU_pos : 0 < noSlowUtility R cw lam mu C a := by
        rw [noSlowUtility_apply, sub_pos]; exact (lt_div_iff₀' hcw).mp hf_lt
      rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
      · exact (heq.2.1 rfl).not_gt hU_pos
      · linarith [heq.2.2.1 ⟨ha0, hlt_a.trans_le haStar_mem.2⟩]
    · have hf_gt : R / cw < noSlowMeanSojourn lam mu C a := by
        rw [← noSlowMeanSojourn_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 (Or.inr hle1)]
        exact hmono haStar_dom ⟨heq.1.1, heq.1.2.trans_lt hinv_gt1⟩ hgt_a
      have hU_neg : noSlowUtility R cw lam mu C a < 0 := by
        rw [noSlowUtility_apply, sub_neg]; exact (div_lt_iff₀' hcw).mp hf_gt
      rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
      · exact (heq.2.2.2 rfl).not_gt hU_neg
      · linarith [heq.2.2.1 ⟨haStar_mem.1.trans hgt_a, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    exact ⟨⟨haStar_mem.1.le, haStar_mem.2⟩, fun h ↦ absurd h haStar_mem.1.ne',
      fun _ ↦ haStar_U, fun _ ↦ haStar_U.ge⟩

/-- **Subsection 5.2 equilibrium classification, Case 3**: when `1 ≤ ρ₂` and `f(0) < R / c_w`,
the explicit quadratic root `noSlowInteriorRoot R cw lam mu C` is the unique NO slow-transition
equilibrium on `[0, 1] ∩ (-∞, μ₁ / λ₁)`. -/
theorem noSlowEquilibrium_case3 {R cw C a : ℝ} {lam mu : Fin 2 → ℝ}
    (hR : 0 < R) (hcw : 0 < cw) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hrho : lam 0 / mu 0 < lam 1 / mu 1) (hρ1_ge : 1 ≤ lam 1 / mu 1)
    (hgt0 : noSlowMeanSojourn lam mu C 0 < R / cw)
    (hstab : a < mu 1 / lam 1) :
    IsNoEquilibrium (noSlowUtility R cw lam mu C) a ↔
      a = noSlowInteriorRoot R cw lam mu C := by
  let aStar := noSlowInteriorRoot R cw lam mu C
  have hmono := strictMonoOn_noSlowMeanSojourn hlam hmu hC hrho
  have haStar_U : noSlowUtility R cw lam mu C aStar = 0 :=
    noSlowUtility_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_ge)
  have haStar_mem := noSlowInteriorRoot_mem_Ioo hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_ge)
  have haStar_lt1 : aStar < 1 := haStar_mem.2.trans_le (min_le_left _ _)
  have haStar_lt_inv : aStar < mu 1 / lam 1 := haStar_mem.2.trans_le (min_le_right _ _)
  have haStar_dom : aStar ∈ Set.Ico 0 (mu 1 / lam 1) := ⟨haStar_mem.1.le, haStar_lt_inv⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_a | hgt_a
    · have hf_lt : noSlowMeanSojourn lam mu C a < R / cw := by
        rw [← noSlowMeanSojourn_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_ge)]
        exact hmono ⟨heq.1.1, hstab⟩ haStar_dom hlt_a
      have hU_pos : 0 < noSlowUtility R cw lam mu C a := by
        rw [noSlowUtility_apply, sub_pos]; exact (lt_div_iff₀' hcw).mp hf_lt
      rcases eq_or_lt_of_le heq.1.1 with rfl | ha0
      · exact (heq.2.1 rfl).not_gt hU_pos
      · linarith [heq.2.2.1 ⟨ha0, hlt_a.trans haStar_lt1⟩]
    · have hf_gt : R / cw < noSlowMeanSojourn lam mu C a := by
        rw [← noSlowMeanSojourn_noSlowInteriorRoot hR hcw hlam hmu hC hrho hgt0 (Or.inl hρ1_ge)]
        exact hmono haStar_dom ⟨heq.1.1, hstab⟩ hgt_a
      have hU_neg : noSlowUtility R cw lam mu C a < 0 := by
        rw [noSlowUtility_apply, sub_neg]; exact (div_lt_iff₀' hcw).mp hf_gt
      rcases eq_or_lt_of_le heq.1.2 with rfl | ha1
      · exact (heq.2.2.2 rfl).not_gt hU_neg
      · linarith [heq.2.2.1 ⟨haStar_mem.1.trans hgt_a, ha1⟩]
  · rintro rfl
    rw [isNoEquilibrium_iff]
    exact ⟨⟨haStar_mem.1.le, haStar_lt1.le⟩, fun h ↦ absurd h haStar_mem.1.ne',
      fun _ ↦ haStar_U, fun h ↦ absurd h haStar_lt1.ne⟩

end NoSlowTransitions

end Papers.arxiv_2609_32345
