module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Sajad Khodadadian, "Finite-Time
   Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes",
   arXiv:2607.22982 (v1), https://arxiv.org/abs/2607.22982v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22982.MultiStart

import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Geometric Convergence of KL-PMD and Horizon-Only Robust Step Sizes

Global multi-start distribution mismatch coefficient $\vartheta_\rho$, uniform domination
$\vartheta_t \le \vartheta_\rho$, geometric convergence of KL-PMD under increasing step sizes,
the horizon lower bound $\vartheta_\rho \ge H$, upper bounds under general and uniform initial
distributions, the horizon-only robust step-size schedule $\eta_t = \eta_0 (H / (H - 1))^t$,
single-step $H = 1$ boundary identities, and the doubly-stochastic cyclic $0.7 / 0.3$ MDP
attaining $\vartheta_\rho = H$ under standard Lean axioms (`arXiv:2607.22982v1`).

## Main declarations

- `Papers.arxiv_2607_22982.NonstationaryMDP.mismatchCoeff`, `mismatchCoeff_ne_top_iff`,
  `mismatchCoeff_ne_top_of_fullSupport`, `horizon_mul_div_le_toReal_mismatchCoeff`,
  `stepMismatchCoeff_le_mismatchCoeff`: multi-start mismatch coefficient $\vartheta_\rho$,
  support characterization of finiteness, and $\vartheta_t \le \vartheta_\rho$.
- `Papers.arxiv_2607_22982.NonstationaryMDP.multiStartLyapunov_geometric_convergence`,
  `multiStartGap_geometric_convergence`, `geometric_convergence_multistart`: Lyapunov
  contraction and geometric convergence of $J(\pi^\star) - J(\pi_t)$ and
  $V^{\pi^\star, 1}(\rho) - V^{\pi_t, 1}(\rho)$ at rate $(1 - 1 / \vartheta_\rho)^t$.
- `Papers.arxiv_2607_22982.NonstationaryMDP.horizon_le_mismatchCoeff`,
  `horizon_le_toReal_mismatchCoeff`, `mismatchCoeff_ratio_le_horizon_ratio`,
  `toReal_mismatchCoeff_le_horizon_div_min`, `toReal_mismatchCoeff_le_horizon_div_inf`,
  `mismatchCoeff_uniformFintype_ne_top`, `toReal_mismatchCoeff_uniformFintype_le`,
  `valueLaw_one_sub_le_card_mul_uniformFintype`: lower bound $\vartheta_\rho \ge H$, growth
  ratio bound, minimum-mass and uniform upper bounds, and initial-distribution transfer.
- `Papers.arxiv_2607_22982.horizonOnlySchedule`,
  `Papers.arxiv_2607_22982.NonstationaryMDP.horizon_only_growth_sufficient`,
  `horizon_only_stepsize_convergence`, `horizon_only_stepsize_best_case`,
  `multiStartObj_of_horizon_eq_one`, `multiStartVisitation_one_of_horizon_eq_one`,
  `mismatchCoeff_of_horizon_eq_one`: horizon-only robust schedule, general and best-case
  $\vartheta_\rho = H$ convergence bounds, and single-step $H = 1$ boundary identities.
- `Papers.arxiv_2607_22982.cyclicTransition`, `cyclicMDP`,
  `stateVisitationLaw_cyclicMDP_uniform`, `multiStartVisitation_cyclicMDP_uniform`,
  `mismatchCoeff_cyclicMDP_uniform`, `cyclicSimulationReward`,
  `cyclicSimulation_geometric_convergence`: structured $0.7 / 0.3$ cyclic MDP attaining
  $\vartheta_\rho = H$ and non-vacuous $|\mathcal{S}| = 15, |\mathcal{A}| = 5, H = 7$ witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:linear_convergence` (lines 793–860) and Appendix `app:lin` (lines 2417–2504):
  `eq:vartheta_def_repeat`, `lem:vartheta_t_le_vartheta_rho` (`eq:vartheta_t_le_vartheta_rho`),
  `thm:geo_multistart` (`eq:eta_growth_thm`, `eq:linear_rate_J_multistart`).
- Subsection `subsec:robust_increasing` (lines 903–1027) and Appendix `app:linrobust`
  (lines 2610–2732): `lem:vartheta_rho_ge_H` (`eq:ratio_vartheta_by_H`),
  `rem:vartheta_upper_bound`, `lem:horizon_only_growth_sufficient`
  (`eq:eta_growth_H_lem`, `eq:horizon_only_general_bound`), `cor:horizon_only_stepsize`
  (`eq:horizon_only_explicit_schedule`, `eq:horizon_only_best_case_bound`), and $H = 1$ case.
- Subsection `subsec:increasing` (lines 1108–1241): structured $0.7 / 0.3$ cyclic MDP with
  $|\mathcal{S}| = 15, |\mathcal{A}| = 5, H = 7$ attaining $\vartheta_\rho = H$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_22982

/-! ### Horizon-Only Geometric Step-Size Schedule -/

/-- Horizon-only robust geometric step-size schedule $\eta_t = \eta_0 (H / (H - 1))^t$. -/
def horizonOnlySchedule (H : ℕ) (η₀ : ℝ) (t : ℕ) : ℝ :=
  η₀ * ((H : ℝ) / ((H : ℝ) - 1)) ^ t

lemma horizonOnlySchedule_def (H : ℕ) (η₀ : ℝ) (t : ℕ) :
    horizonOnlySchedule H η₀ t = η₀ * ((H : ℝ) / ((H : ℝ) - 1)) ^ t := by rfl

@[simp, grind =]
lemma horizonOnlySchedule_zero (H : ℕ) (η₀ : ℝ) : horizonOnlySchedule H η₀ 0 = η₀ := by
  simp [horizonOnlySchedule_def]

lemma horizonOnlySchedule_succ (H : ℕ) (η₀ : ℝ) (t : ℕ) :
    horizonOnlySchedule H η₀ (t + 1) =
      (H : ℝ) / ((H : ℝ) - 1) * horizonOnlySchedule H η₀ t := by
  rw [horizonOnlySchedule_def, horizonOnlySchedule_def, pow_succ']; ring

/-- Positivity of `horizonOnlySchedule` for $H \ge 2$ and $\eta_0 > 0$. -/
lemma horizonOnlySchedule_pos {H : ℕ} (hH : 2 ≤ H) {η₀ : ℝ} (hη₀ : 0 < η₀) (t : ℕ) :
    0 < horizonOnlySchedule H η₀ t := by
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  rw [horizonOnlySchedule_def]
  exact mul_pos hη₀ (pow_pos (div_pos (by linarith) (by linarith)) t)

/-- Every `PMF` on a finite state type assigns positive probability to at least one state. -/
lemma nonempty_filter_toReal_pos {S : Type*} [Fintype S] (ρ : PMF S) :
    (Finset.univ.filter fun s : S ↦ 0 < (ρ s).toReal).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hzero : ∑ s : S, (ρ s).toReal = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra hlt
    have hmem : s ∈ Finset.univ.filter (fun x : S ↦ 0 < (ρ x).toReal) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ s, not_le.1 hlt⟩
    exact Finset.notMem_empty s (hEmpty ▸ hmem)
  linarith [ρ.sum_toReal_eq_one]

namespace NonstationaryMDP

/-! ### Multi-Start Distribution Mismatch Coefficient and Step Domination -/

section MismatchCoeffCore

variable {S A : Type*} (M : NonstationaryMDP S A)

/-- Global multi-start distribution mismatch coefficient $\vartheta_\rho \in [0, \infty]$:
equal to $H \max_{i \in [H]} \max_{s : \rho(s) > 0} \bar d^{i, \pi^\star}_\rho(s) / \rho(s)$
when $\bar d^{i, \pi^\star}_\rho(s) > 0 \implies \rho(s) > 0$ across $[H] \times \mathcal{S}$,
and $\infty$ otherwise. -/
def mismatchCoeff (ρ : PMF S) (πStar : NonstationaryPolicy S A) : ℝ≥0∞ :=
  by classical exact
    if ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
        0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal then
      (M.horizon : ℝ≥0∞) * ⨆ i ∈ Finset.Icc 1 M.horizon, ⨆ (s : S) (_ : 0 < (ρ s).toReal),
        ENNReal.ofReal (M.multiStartVisitation ρ πStar i s / (ρ s).toReal)
    else ∞

lemma mismatchCoeff_def (ρ : PMF S) (πStar : NonstationaryPolicy S A) :
    M.mismatchCoeff ρ πStar =
      by classical exact
        if ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
            0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal then
          (M.horizon : ℝ≥0∞) * ⨆ i ∈ Finset.Icc 1 M.horizon, ⨆ (s : S) (_ : 0 < (ρ s).toReal),
            ENNReal.ofReal (M.multiStartVisitation ρ πStar i s / (ρ s).toReal)
        else ∞ := by rfl

/-- Explicit formula for `mismatchCoeff` when the support inclusion condition holds. -/
lemma mismatchCoeff_of_pos_imp {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hsupp : ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
      0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal) :
    M.mismatchCoeff ρ πStar =
      (M.horizon : ℝ≥0∞) * ⨆ i ∈ Finset.Icc 1 M.horizon, ⨆ (s : S) (_ : 0 < (ρ s).toReal),
        ENNReal.ofReal (M.multiStartVisitation ρ πStar i s / (ρ s).toReal) := by
  rw [mismatchCoeff_def]; split_ifs; rfl

/-- When support inclusion fails, `mismatchCoeff` takes value $\infty$. -/
lemma mismatchCoeff_of_not_pos_imp {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hnsupp : ¬ ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
      0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal) :
    M.mismatchCoeff ρ πStar = ∞ := by
  rw [mismatchCoeff_def]; split_ifs; rfl

/-- Pointwise ratio bound: whenever $\vartheta_\rho < \infty$, $i \in [H]$, and $\rho(s) > 0$,
$H (\bar d^{i, \pi^\star}_\rho(s) / \rho(s)) \le \vartheta_\rho$. -/
lemma horizon_mul_div_le_toReal_mismatchCoeff {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hϑ : M.mismatchCoeff ρ πStar ≠ ∞) {i : ℕ} (hi : i ∈ Finset.Icc 1 M.horizon) {s : S}
    (hρ : 0 < (ρ s).toReal) :
    (M.horizon : ℝ) * (M.multiStartVisitation ρ πStar i s / (ρ s).toReal) ≤
      (M.mismatchCoeff ρ πStar).toReal := by
  have hsupp : ∀ j ∈ Finset.Icc 1 M.horizon, ∀ x : S,
      0 < M.multiStartVisitation ρ πStar j x → 0 < (ρ x).toReal := by
    by_contra hnsupp; exact hϑ (M.mismatchCoeff_of_not_pos_imp hnsupp)
  have hle : (M.horizon : ℝ≥0∞) *
      ENNReal.ofReal (M.multiStartVisitation ρ πStar i s / (ρ s).toReal) ≤
      M.mismatchCoeff ρ πStar := by
    rw [M.mismatchCoeff_of_pos_imp hsupp]
    exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le i hi (le_iSup₂_of_le s hρ le_rfl)) zero_le
  have hreal := ENNReal.toReal_mono hϑ hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (div_nonneg (M.multiStartVisitation_nonneg ρ πStar i s) hρ.le)]
      at hreal

/-- Uniform domination of the per-step mismatch coefficient by $\vartheta_\rho$:
$\vartheta(\pi^\star, \pi_{\mathrm{next}}) \le \vartheta_\rho$ unconditionally in $[0, \infty]$. -/
theorem stepMismatchCoeff_le_mismatchCoeff (ρ : PMF S)
    (πStar πNext : NonstationaryPolicy S A) :
    M.stepMismatchCoeff ρ πStar πNext ≤ M.mismatchCoeff ρ πStar := by
  by_cases hsupp : ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
      0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal
  · rw [M.stepMismatchCoeff_le_iff]
    intro i hi s hpos
    have hρ : 0 < (ρ s).toReal := hsupp i hi s hpos
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have hHpos : (0 : ℝ) < M.horizon := Nat.cast_pos.2 (le_trans hi1 (Finset.mem_Icc.1 hi).2)
    have hfloor := M.multiStartVisitation_ge_inv_horizon_mul ρ πNext hi1 s
    have hfl_pos : 0 < (M.horizon : ℝ)⁻¹ * (ρ s).toReal := mul_pos (inv_pos.2 hHpos) hρ
    have hNext_pos : 0 < M.multiStartVisitation ρ πNext i s := lt_of_lt_of_le hfl_pos hfloor
    have hdiv_le : M.multiStartVisitation ρ πStar i s / M.multiStartVisitation ρ πNext i s ≤
        (M.horizon : ℝ) * (M.multiStartVisitation ρ πStar i s / (ρ s).toReal) := by
      refine (div_le_div_of_nonneg_left hpos.le hfl_pos hfloor).trans_eq ?_
      field_simp [hHpos.ne', hρ.ne']
    calc
      ENNReal.ofReal (M.multiStartVisitation ρ πStar i s) /
          ENNReal.ofReal (M.multiStartVisitation ρ πNext i s)
        = ENNReal.ofReal
            (M.multiStartVisitation ρ πStar i s / M.multiStartVisitation ρ πNext i s) :=
          (ENNReal.ofReal_div_of_pos hNext_pos).symm
      _ ≤ (M.horizon : ℝ≥0∞) *
            ENNReal.ofReal (M.multiStartVisitation ρ πStar i s / (ρ s).toReal) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hHpos.le]
          exact ENNReal.ofReal_le_ofReal hdiv_le
      _ ≤ M.mismatchCoeff ρ πStar := by
          rw [M.mismatchCoeff_of_pos_imp hsupp]
          exact mul_le_mul_of_nonneg_left
            (le_iSup₂_of_le i hi (le_iSup₂_of_le s hρ le_rfl)) zero_le
  · rw [M.mismatchCoeff_of_not_pos_imp hsupp]; exact le_top

end MismatchCoeffCore

section MismatchCoeffFinite

variable {S A : Type*} [Finite S] (M : NonstationaryMDP S A)

/-- Support characterization of finiteness for `mismatchCoeff` on finite state spaces:
$\vartheta_\rho < \infty$ iff $\bar d^{i, \pi^\star}_\rho(s) > 0 \implies \rho(s) > 0$ for all
$i \in [H]$ and $s \in \mathcal{S}$. -/
theorem mismatchCoeff_ne_top_iff (ρ : PMF S) (πStar : NonstationaryPolicy S A) :
    M.mismatchCoeff ρ πStar ≠ ∞ ↔
      ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
        0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal := by
  refine ⟨fun hne ↦ ?_, fun hsupp ↦ ?_⟩
  · by_contra hnsupp; exact hne (M.mismatchCoeff_of_not_pos_imp hnsupp)
  · classical
    let _ : Fintype S := Fintype.ofFinite S
    rw [M.mismatchCoeff_of_pos_imp hsupp]
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
    rw [← lt_top_iff_ne_top, ← Finset.sup_eq_iSup, Finset.sup_lt_iff bot_lt_top]
    intro i _
    rw [← Finset.sup_univ_eq_iSup, Finset.sup_lt_iff bot_lt_top]
    intro s _
    by_cases hρ : 0 < (ρ s).toReal
    · rw [iSup_pos hρ]; exact ENNReal.ofReal_lt_top
    · simp [hρ]

/-- Full-support initial distributions guarantee $\vartheta_\rho < \infty$. -/
lemma mismatchCoeff_ne_top_of_fullSupport {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (πStar : NonstationaryPolicy S A) :
    M.mismatchCoeff ρ πStar ≠ ∞ :=
  (M.mismatchCoeff_ne_top_iff ρ πStar).2 fun _ _ s _ ↦ hρ s

end MismatchCoeffFinite

/-! ### Geometric Convergence of Global Multi-Start KL-PMD -/

section GeometricConvergence

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

private lemma eta_pos_of_growth {ϑ : ℝ} (hϑ1 : 1 < ϑ) {η : ℕ → ℝ} (hη₀ : 0 < η 0)
    (hGrowth : ∀ t : ℕ, ϑ / (ϑ - 1) * η t ≤ η (t + 1)) (t : ℕ) : 0 < η t := by
  induction t with
  | zero => exact hη₀
  | succ t ih =>
      exact lt_of_lt_of_le (mul_pos (div_pos (by linarith) (by linarith)) ih) (hGrowth t)

/-- Lyapunov contraction along KL-PMD iterates under $\vartheta_\rho \in (1, \infty)$ and
$\eta_{t+1} \ge \frac{\vartheta_\rho}{\vartheta_\rho - 1} \eta_t$:
$\delta_t + \frac{1}{\eta_t(\vartheta_\rho - 1)} D_t^\star \le
(1 - 1/\vartheta_\rho)^t (\delta_0 + \frac{1}{\eta_0(\vartheta_\rho - 1)} D_0^\star)$. -/
theorem multiStartLyapunov_geometric_convergence (ρ : PMF S)
    (πStar : NonstationaryPolicy S A) {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ}
    (hSeq : M.IsPMDSequence πSeq η) (hπ₀ : FullSupportPolicy M.horizon (πSeq 0))
    (hϑ_gt : (1 : ℝ≥0∞) < M.mismatchCoeff ρ πStar)
    (hϑ_lt : M.mismatchCoeff ρ πStar ≠ ∞) (hη₀ : 0 < η 0)
    (hGrowth : ∀ t : ℕ,
      (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) * η t ≤
        η (t + 1))
    (t : ℕ) :
    M.multiStartGap ρ πStar (πSeq t) +
        (η t * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
          M.multiStartKLPotential ρ πStar (πSeq t) ≤
      (1 - ((M.mismatchCoeff ρ πStar).toReal)⁻¹) ^ t *
        (M.multiStartGap ρ πStar (πSeq 0) +
          (η 0 * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
            M.multiStartKLPotential ρ πStar (πSeq 0)) := by
  set ϑ : ℝ := (M.mismatchCoeff ρ πStar).toReal
  have hϑ1 : 1 < ϑ := by
    simpa [ϑ] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hϑ_lt).2 hϑ_gt
  have hϑ_pos : 0 < ϑ := by linarith
  have hϑ_sub : 0 < ϑ - 1 := by linarith
  have hrate_nn : 0 ≤ 1 - ϑ⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hϑ1.le)
  let Φ : ℕ → ℝ := fun k ↦ M.multiStartGap ρ πStar (πSeq k) +
    (η k * (ϑ - 1))⁻¹ * M.multiStartKLPotential ρ πStar (πSeq k)
  have hstep : ∀ k : ℕ, Φ (k + 1) ≤ (1 - ϑ⁻¹) * Φ k := by
    intro k
    have hηk : 0 < η k := eta_pos_of_growth hϑ1 hη₀ hGrowth k
    have hle_enn := M.stepMismatchCoeff_le_mismatchCoeff ρ πStar (πSeq (k + 1))
    have hϑk_lt : M.stepMismatchCoeff ρ πStar (πSeq (k + 1)) ≠ ∞ :=
      ne_top_of_le_ne_top hϑ_lt hle_enn
    have hanti := sub_nonpos.2 (M.multiStartGap_antitone_of_isPMDSequence ρ πStar hSeq hηk)
    have hmul_gap := mul_le_mul_of_nonpos_right (ENNReal.toReal_mono hϑ_lt hle_enn) hanti
    have hrec := M.key_multistart_recursion ρ πStar hSeq hπ₀ hηk hϑk_lt
    have hrearr : ϑ * M.multiStartGap ρ πStar (πSeq (k + 1)) +
          (η k)⁻¹ * M.multiStartKLPotential ρ πStar (πSeq (k + 1)) ≤
        (ϑ - 1) * M.multiStartGap ρ πStar (πSeq k) +
          (η k)⁻¹ * M.multiStartKLPotential ρ πStar (πSeq k) := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hrearr (inv_nonneg.2 hϑ_pos.le)
    have hlhs : ϑ⁻¹ * (ϑ * M.multiStartGap ρ πStar (πSeq (k + 1)) +
          (η k)⁻¹ * M.multiStartKLPotential ρ πStar (πSeq (k + 1))) =
        M.multiStartGap ρ πStar (πSeq (k + 1)) +
          (η k * ϑ)⁻¹ * M.multiStartKLPotential ρ πStar (πSeq (k + 1)) := by
      field_simp [hϑ_pos.ne', hηk.ne']
    have hrhs : ϑ⁻¹ * ((ϑ - 1) * M.multiStartGap ρ πStar (πSeq k) +
          (η k)⁻¹ * M.multiStartKLPotential ρ πStar (πSeq k)) = (1 - ϑ⁻¹) * Φ k := by
      dsimp only [Φ]; field_simp [hϑ_pos.ne', hϑ_sub.ne', hηk.ne']
    rw [hlhs, hrhs] at hdiv
    have hη_prod : η k * ϑ ≤ η (k + 1) * (ϑ - 1) := by
      have hmul := mul_le_mul_of_nonneg_right (hGrowth k) hϑ_sub.le
      have hcancel : ϑ / (ϑ - 1) * η k * (ϑ - 1) = η k * ϑ := by field_simp [hϑ_sub.ne']
      linarith
    have hD_term := mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hηk hϑ_pos) hη_prod)
      (M.multiStartKLPotential_nonneg ρ πStar (πSeq (k + 1)))
    dsimp only [Φ]; linarith
  change Φ t ≤ (1 - ϑ⁻¹) ^ t * Φ 0
  induction t with
  | zero => simp
  | succ k ih =>
      calc
        Φ (k + 1) ≤ (1 - ϑ⁻¹) * Φ k := hstep k
        _ ≤ (1 - ϑ⁻¹) * ((1 - ϑ⁻¹) ^ k * Φ 0) := mul_le_mul_of_nonneg_left ih hrate_nn
        _ = (1 - ϑ⁻¹) ^ (k + 1) * Φ 0 := by rw [pow_succ', mul_assoc]

/-- Geometric convergence of the multi-start suboptimality gap $\delta_t = J(\pi^\star) - J(\pi_t)$
relative to any reference policy $\pi^\star$ under $\vartheta_\rho \in (1, \infty)$ and
$\eta_{t+1} \ge \frac{\vartheta_\rho}{\vartheta_\rho - 1} \eta_t$. -/
theorem multiStartGap_geometric_convergence (ρ : PMF S) (πStar : NonstationaryPolicy S A)
    {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ} (hSeq : M.IsPMDSequence πSeq η)
    (hπ₀ : FullSupportPolicy M.horizon (πSeq 0))
    (hϑ_gt : (1 : ℝ≥0∞) < M.mismatchCoeff ρ πStar)
    (hϑ_lt : M.mismatchCoeff ρ πStar ≠ ∞) (hη₀ : 0 < η 0)
    (hGrowth : ∀ t : ℕ,
      (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) * η t ≤
        η (t + 1))
    (t : ℕ) :
    M.multiStartGap ρ πStar (πSeq t) ≤
      (1 - ((M.mismatchCoeff ρ πStar).toReal)⁻¹) ^ t *
        (M.multiStartGap ρ πStar (πSeq 0) +
          (η 0 * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
            M.multiStartKLPotential ρ πStar (πSeq 0)) := by
  have hϑ1 : 1 < (M.mismatchCoeff ρ πStar).toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hϑ_lt).2 hϑ_gt
  have hηt : 0 < η t := eta_pos_of_growth hϑ1 hη₀ hGrowth t
  have hpot_nn : 0 ≤ (η t * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
      M.multiStartKLPotential ρ πStar (πSeq t) :=
    mul_nonneg (inv_nonneg.2 (mul_nonneg hηt.le (by linarith)))
      (M.multiStartKLPotential_nonneg ρ πStar (πSeq t))
  linarith [M.multiStartLyapunov_geometric_convergence ρ πStar hSeq hπ₀ hϑ_gt hϑ_lt hη₀
    hGrowth t]

/-- Geometric convergence of KL-PMD at horizon $1$: for any optimal policy $\pi^\star$,
$\vartheta_\rho \in (1, \infty)$, $\eta_0 > 0$, and step sizes satisfying
$\eta_{t+1} \ge \frac{\vartheta_\rho}{\vartheta_\rho - 1} \eta_t$, every iterate $t \ge 0$ obeys
$V^{\pi^\star, 1}(\rho) - V^{\pi_t, 1}(\rho) \le H (1 - 1/\vartheta_\rho)^t
(\delta_0 + \frac{1}{\eta_0(\vartheta_\rho - 1)} D_0^\star)$. -/
theorem geometric_convergence_multistart (ρ : PMF S) {πStar : NonstationaryPolicy S A}
    (hStar : M.IsOptimalPolicy πStar) {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ}
    (hSeq : M.IsPMDSequence πSeq η) (hπ₀ : FullSupportPolicy M.horizon (πSeq 0))
    (hϑ_gt : (1 : ℝ≥0∞) < M.mismatchCoeff ρ πStar)
    (hϑ_lt : M.mismatchCoeff ρ πStar ≠ ∞) (hη₀ : 0 < η 0)
    (hGrowth : ∀ t : ℕ,
      (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) * η t ≤
        η (t + 1))
    (t : ℕ) :
    M.valueLaw πStar 1 ρ - M.valueLaw (πSeq t) 1 ρ ≤
      (M.horizon : ℝ) * (1 - ((M.mismatchCoeff ρ πStar).toReal)⁻¹) ^ t *
        (M.multiStartGap ρ πStar (πSeq 0) +
          (η 0 * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
            M.multiStartKLPotential ρ πStar (πSeq 0)) := by
  have h1 := M.valueLaw_one_sub_le_horizon_mul_multiStartGap ρ hStar (πSeq t)
  have h2 := mul_le_mul_of_nonneg_left
    (M.multiStartGap_geometric_convergence ρ πStar hSeq hπ₀ hϑ_gt hϑ_lt hη₀ hGrowth t)
    (Nat.cast_nonneg M.horizon)
  rw [← mul_assoc] at h2
  exact h1.trans h2

end GeometricConvergence

/-! ### Horizon Bounds, Upper Bounds, and Robust Step-Size Schedule -/

section MismatchBoundsFinite

variable {S A : Type*} [Finite S] (M : NonstationaryMDP S A)

/-- Horizon lower bound on `mismatchCoeff`: $H \le \vartheta_\rho$ unconditionally in
$[0, \infty]$. -/
theorem horizon_le_mismatchCoeff (ρ : PMF S) (πStar : NonstationaryPolicy S A) :
    (M.horizon : ℝ≥0∞) ≤ M.mismatchCoeff ρ πStar := by
  let _ : Fintype S := Fintype.ofFinite S
  by_cases hH0 : M.horizon = 0
  · simp [hH0]
  · by_cases hϑ : M.mismatchCoeff ρ πStar = ∞
    · rw [hϑ]; exact le_top
    · have hHne : (M.horizon : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hH0
      have hsupp := (M.mismatchCoeff_ne_top_iff ρ πStar).1 hϑ
      have hmemH : M.horizon ∈ Finset.Icc 1 M.horizon :=
        Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero hH0, le_rfl⟩
      have hpt : ∀ s : S, (M.horizon : ℝ) * M.multiStartVisitation ρ πStar M.horizon s ≤
          (M.mismatchCoeff ρ πStar).toReal * (ρ s).toReal := by
        intro s
        by_cases hρ : 0 < (ρ s).toReal
        · have hmul := mul_le_mul_of_nonneg_right
            (M.horizon_mul_div_le_toReal_mismatchCoeff hϑ hmemH hρ) hρ.le
          have hlhs : (M.horizon : ℝ) *
              (M.multiStartVisitation ρ πStar M.horizon s / (ρ s).toReal) * (ρ s).toReal =
              (M.horizon : ℝ) * M.multiStartVisitation ρ πStar M.horizon s := by
            field_simp [hρ.ne']
          rwa [hlhs] at hmul
        · have hρ0 : (ρ s).toReal = 0 := le_antisymm (not_lt.1 hρ) ENNReal.toReal_nonneg
          have hd0 : M.multiStartVisitation ρ πStar M.horizon s = 0 := by
            by_contra hne
            have hdpos := lt_of_le_of_ne
              (M.multiStartVisitation_nonneg ρ πStar M.horizon s) (Ne.symm hne)
            linarith [hsupp M.horizon hmemH s hdpos]
          simp [hρ0, hd0]
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt s
      rw [← Finset.mul_sum, M.sum_multiStartVisitation, div_self hHne, mul_one,
        ← Finset.mul_sum, ρ.sum_toReal_eq_one, mul_one] at hsum
      calc
        (M.horizon : ℝ≥0∞) = ENNReal.ofReal (M.horizon : ℝ) :=
            (ENNReal.ofReal_natCast M.horizon).symm
        _ ≤ ENNReal.ofReal (M.mismatchCoeff ρ πStar).toReal := ENNReal.ofReal_le_ofReal hsum
        _ = M.mismatchCoeff ρ πStar := ENNReal.ofReal_toReal hϑ

/-- Real-valued horizon lower bound: when $\vartheta_\rho < \infty$, $H \le \vartheta_\rho$. -/
lemma horizon_le_toReal_mismatchCoeff {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hϑ : M.mismatchCoeff ρ πStar ≠ ∞) :
    (M.horizon : ℝ) ≤ (M.mismatchCoeff ρ πStar).toReal := by
  simpa using ENNReal.toReal_mono hϑ (M.horizon_le_mismatchCoeff ρ πStar)

/-- Growth-factor domination: when $H \ge 2$ and $\vartheta_\rho < \infty$,
$\frac{\vartheta_\rho}{\vartheta_\rho - 1} \le \frac{H}{H - 1}$. -/
theorem mismatchCoeff_ratio_le_horizon_ratio (hH : 2 ≤ M.horizon) {ρ : PMF S}
    {πStar : NonstationaryPolicy S A} (hϑ : M.mismatchCoeff ρ πStar ≠ ∞) :
    (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) ≤
      (M.horizon : ℝ) / ((M.horizon : ℝ) - 1) := by
  have hH2 : (2 : ℝ) ≤ M.horizon := by exact_mod_cast hH
  have hH_le := M.horizon_le_toReal_mismatchCoeff hϑ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

/-- Upper bound $\bar d^{i, \pi}_\rho(s) \le 1$ for every stage $i \le H$ and state $s$. -/
lemma multiStartVisitation_le_one (ρ : PMF S) (π : NonstationaryPolicy S A) {i : ℕ}
    (hi : i ≤ M.horizon) (s : S) : M.multiStartVisitation ρ π i s ≤ 1 := by
  let _ : Fintype S := Fintype.ofFinite S
  by_cases hH0 : M.horizon = 0
  · simp [multiStartVisitation_def, hH0]
  · exact (Finset.single_le_sum (fun s' _ ↦ M.multiStartVisitation_nonneg ρ π i s')
      (Finset.mem_univ s)).trans ((M.sum_multiStartVisitation ρ π i).trans_le
        (div_le_one_of_le₀ (Nat.cast_le.2 hi) (Nat.cast_nonneg _)))

/-- Upper bound on $\vartheta_\rho$ from any positive lower bound $c > 0$ on positive $\rho(s)$:
$\vartheta_\rho \le H / c$. -/
theorem toReal_mismatchCoeff_le_horizon_div_min {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hϑ : M.mismatchCoeff ρ πStar ≠ ∞) {c : ℝ} (hc : 0 < c)
    (hmin : ∀ s : S, 0 < (ρ s).toReal → c ≤ (ρ s).toReal) :
    (M.mismatchCoeff ρ πStar).toReal ≤ (M.horizon : ℝ) / c := by
  have hsupp := (M.mismatchCoeff_ne_top_iff ρ πStar).1 hϑ
  have hle_enn : M.mismatchCoeff ρ πStar ≤ ENNReal.ofReal ((M.horizon : ℝ) / c) := by
    rw [M.mismatchCoeff_of_pos_imp hsupp, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg M.horizon), ENNReal.ofReal_natCast]
    refine mul_le_mul_of_nonneg_left (iSup₂_le fun i hi ↦ iSup₂_le fun s hρ ↦ ?_) zero_le
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      M.multiStartVisitation ρ πStar i s / (ρ s).toReal
        ≤ 1 / (ρ s).toReal := div_le_div_of_nonneg_right
            (M.multiStartVisitation_le_one ρ πStar (Finset.mem_Icc.1 hi).2 s) hρ.le
      _ ≤ 1 / c := one_div_le_one_div_of_le hc (hmin s hρ)
      _ = c⁻¹ := one_div c
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hc.le)] at hreal

end MismatchBoundsFinite

section MismatchBounds

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Sharp minimum-positive-mass upper bound
$\vartheta_\rho \le H / \min_{s : \rho(s) > 0} \rho(s)$. -/
theorem toReal_mismatchCoeff_le_horizon_div_inf {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hϑ : M.mismatchCoeff ρ πStar ≠ ∞) :
    (M.mismatchCoeff ρ πStar).toReal ≤
      (M.horizon : ℝ) /
        (Finset.univ.filter fun s : S ↦ 0 < (ρ s).toReal).inf'
          (nonempty_filter_toReal_pos ρ) (fun s ↦ (ρ s).toReal) := by
  have hc : 0 < (Finset.univ.filter fun s : S ↦ 0 < (ρ s).toReal).inf'
      (nonempty_filter_toReal_pos ρ) (fun s ↦ (ρ s).toReal) :=
    (Finset.lt_inf'_iff (nonempty_filter_toReal_pos ρ)).2 fun _ hs ↦ (Finset.mem_filter.1 hs).2
  exact M.toReal_mismatchCoeff_le_horizon_div_min hϑ hc fun s hρ ↦
    Finset.inf'_le (fun x ↦ (ρ x).toReal) (Finset.mem_filter.2 ⟨Finset.mem_univ s, hρ⟩)

/-- Under uniform initialization $\rho = \mathrm{Unif}(\mathcal{S})$, $\vartheta_\rho < \infty$. -/
theorem mismatchCoeff_uniformFintype_ne_top [Nonempty S]
    (πStar : NonstationaryPolicy S A) :
    M.mismatchCoeff (PMF.uniformFintype S) πStar ≠ ∞ := by
  refine M.mismatchCoeff_ne_top_of_fullSupport (fun s ↦ ?_) πStar
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- Polynomial upper bound under uniform initialization:
$\vartheta_{\mathrm{Unif}(\mathcal{S})} \le H |\mathcal{S}|$. -/
theorem toReal_mismatchCoeff_uniformFintype_le [Nonempty S]
    (πStar : NonstationaryPolicy S A) :
    (M.mismatchCoeff (PMF.uniformFintype S) πStar).toReal ≤
      (M.horizon : ℝ) * (Fintype.card S : ℝ) := by
  have hc : 0 < (Fintype.card S : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hle := M.toReal_mismatchCoeff_le_horizon_div_min
    (M.mismatchCoeff_uniformFintype_ne_top πStar) hc fun s _ ↦ by
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rwa [div_inv_eq_mul] at hle

end MismatchBounds

section InitialLawChange

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Change of initial distribution for the horizon-$1$ suboptimality gap under $\mu \le C \rho$. -/
theorem valueLaw_one_sub_le_mul_of_le (hH : 1 ≤ M.horizon)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    {μ ρ : PMF S} {C : ℝ} (hμρ : ∀ s : S, (μ s).toReal ≤ C * (ρ s).toReal)
    (π : NonstationaryPolicy S A) :
    M.valueLaw πStar 1 μ - M.valueLaw π 1 μ ≤
      C * (M.valueLaw πStar 1 ρ - M.valueLaw π 1 ρ) := by
  simp only [valueLaw_def, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hμρ s)
    (sub_nonneg.2 (M.isOptimalPolicy_iff.1 hStar π 1 le_rfl hH s))

/-- Uniform-to-arbitrary initial distribution transfer at horizon $1$:
$V^{\pi^\star, 1}(\mu) - V^{\pi, 1}(\mu) \le |\mathcal{S}|
(V^{\pi^\star, 1}(\mathrm{Unif}(\mathcal{S})) - V^{\pi, 1}(\mathrm{Unif}(\mathcal{S})))$. -/
theorem valueLaw_one_sub_le_card_mul_uniformFintype [Nonempty S] (hH : 1 ≤ M.horizon)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    (μ : PMF S) (π : NonstationaryPolicy S A) :
    M.valueLaw πStar 1 μ - M.valueLaw π 1 μ ≤
      (Fintype.card S : ℝ) *
        (M.valueLaw πStar 1 (PMF.uniformFintype S) -
          M.valueLaw π 1 (PMF.uniformFintype S)) := by
  refine M.valueLaw_one_sub_le_mul_of_le hH hStar (fun s ↦ ?_) π
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one s)

end InitialLawChange

section RobustStepSize

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Sufficiency of the horizon-only step-size growth rate: when $H \ge 2$,
$\vartheta_\rho < \infty$, and positive step sizes satisfy $\eta_{t+1} \ge \frac{H}{H - 1} \eta_t$,
both the mismatch growth condition and the geometric convergence bound hold for all $t \ge 0$. -/
theorem horizon_only_growth_sufficient (hH : 2 ≤ M.horizon) (ρ : PMF S)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ} (hSeq : M.IsPMDSequence πSeq η)
    (hπ₀ : FullSupportPolicy M.horizon (πSeq 0)) (hϑ : M.mismatchCoeff ρ πStar ≠ ∞)
    (hη_pos : ∀ t : ℕ, 0 < η t)
    (hGrowthH : ∀ t : ℕ, (M.horizon : ℝ) / ((M.horizon : ℝ) - 1) * η t ≤ η (t + 1)) :
    (∀ t : ℕ,
        (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) * η t ≤
          η (t + 1)) ∧
      ∀ t : ℕ,
        M.valueLaw πStar 1 ρ - M.valueLaw (πSeq t) 1 ρ ≤
          (M.horizon : ℝ) * (1 - ((M.mismatchCoeff ρ πStar).toReal)⁻¹) ^ t *
            (M.multiStartGap ρ πStar (πSeq 0) +
              (η 0 * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
                M.multiStartKLPotential ρ πStar (πSeq 0)) := by
  have hGrowth : ∀ t : ℕ,
      (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) * η t ≤
        η (t + 1) := fun t ↦
    (mul_le_mul_of_nonneg_right (M.mismatchCoeff_ratio_le_horizon_ratio hH hϑ)
      (hη_pos t).le).trans (hGrowthH t)
  have hϑ_gt : (1 : ℝ≥0∞) < M.mismatchCoeff ρ πStar :=
    lt_of_lt_of_le (by exact_mod_cast (show 1 < M.horizon by omega))
      (M.horizon_le_mismatchCoeff ρ πStar)
  exact ⟨hGrowth,
    M.geometric_convergence_multistart ρ hStar hSeq hπ₀ hϑ_gt hϑ (hη_pos 0) hGrowth⟩

/-- Horizon-only robust step-size corollary: for $H \ge 2$, $\vartheta_\rho < \infty$, and
$\eta_0 > 0$, $\eta_t = \eta_0 (H / (H - 1))^t$ satisfies the growth condition and achieves
geometric convergence at rate $(1 - 1 / \vartheta_\rho)^t$. -/
theorem horizon_only_stepsize_convergence (hH : 2 ≤ M.horizon) (ρ : PMF S)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    {πSeq : ℕ → NonstationaryPolicy S A} {η₀ : ℝ}
    (hSeq : M.IsPMDSequence πSeq (horizonOnlySchedule M.horizon η₀))
    (hπ₀ : FullSupportPolicy M.horizon (πSeq 0)) (hϑ : M.mismatchCoeff ρ πStar ≠ ∞)
    (hη₀ : 0 < η₀) :
    (∀ t : ℕ,
        (M.mismatchCoeff ρ πStar).toReal / ((M.mismatchCoeff ρ πStar).toReal - 1) *
            horizonOnlySchedule M.horizon η₀ t ≤
          horizonOnlySchedule M.horizon η₀ (t + 1)) ∧
      ∀ t : ℕ,
        M.valueLaw πStar 1 ρ - M.valueLaw (πSeq t) 1 ρ ≤
          (M.horizon : ℝ) * (1 - ((M.mismatchCoeff ρ πStar).toReal)⁻¹) ^ t *
            (M.multiStartGap ρ πStar (πSeq 0) +
              (η₀ * ((M.mismatchCoeff ρ πStar).toReal - 1))⁻¹ *
                M.multiStartKLPotential ρ πStar (πSeq 0)) := by
  simpa only [horizonOnlySchedule_zero] using M.horizon_only_growth_sufficient hH ρ hStar hSeq
    hπ₀ hϑ (horizonOnlySchedule_pos hH hη₀)
    (fun t ↦ (horizonOnlySchedule_succ M.horizon η₀ t).ge)

/-- Best-case $\vartheta_\rho = H$ rate under the horizon-only robust schedule:
$V^{\pi^\star, 1}(\rho) - V^{\pi_t, 1}(\rho) \le H (1 - 1/H)^t
(\delta_0 + \frac{D_0^\star}{\eta_0 (H - 1)})$ for all $t \ge 0$. -/
theorem horizon_only_stepsize_best_case (hH : 2 ≤ M.horizon) (ρ : PMF S)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    {πSeq : ℕ → NonstationaryPolicy S A} {η₀ : ℝ}
    (hSeq : M.IsPMDSequence πSeq (horizonOnlySchedule M.horizon η₀))
    (hπ₀ : FullSupportPolicy M.horizon (πSeq 0))
    (hϑ_eq : M.mismatchCoeff ρ πStar = M.horizon) (hη₀ : 0 < η₀) (t : ℕ) :
    M.valueLaw πStar 1 ρ - M.valueLaw (πSeq t) 1 ρ ≤
      (M.horizon : ℝ) * (1 - ((M.horizon : ℝ))⁻¹) ^ t *
        (M.multiStartGap ρ πStar (πSeq 0) +
          (η₀ * ((M.horizon : ℝ) - 1))⁻¹ *
            M.multiStartKLPotential ρ πStar (πSeq 0)) := by
  have hϑ : M.mismatchCoeff ρ πStar ≠ ∞ := hϑ_eq ▸ ENNReal.natCast_ne_top M.horizon
  simpa [hϑ_eq] using (M.horizon_only_stepsize_convergence hH ρ hStar hSeq hπ₀ hϑ hη₀).2 t

end RobustStepSize

/-! ### Single-Step $H = 1$ Boundary Identities -/

section SingleStepHorizonOne

/-- When $H = 1$, the global multi-start objective coincides with the horizon-$1$ value law. -/
lemma multiStartObj_of_horizon_eq_one {S A : Type*} [Fintype S] [Fintype A]
    {M : NonstationaryMDP S A} (hH : M.horizon = 1) (ρ : PMF S)
    (π : NonstationaryPolicy S A) : M.multiStartObj ρ π = M.valueLaw π 1 ρ := by
  rw [multiStartObj_def, hH]; simp

/-- When $H = 1$, the stage-$1$ multi-start visitation measure equals the initial law $\rho$. -/
lemma multiStartVisitation_one_of_horizon_eq_one {S A : Type*} {M : NonstationaryMDP S A}
    (hH : M.horizon = 1) (ρ : PMF S) (π : NonstationaryPolicy S A) (s : S) :
    M.multiStartVisitation ρ π 1 s = (ρ s).toReal := by
  rw [multiStartVisitation_def, hH]; simp

/-- When $H = 1$ and $\vartheta_\rho < \infty$, the mismatch coefficient equals $1$. -/
theorem mismatchCoeff_of_horizon_eq_one {S A : Type*} [Finite S] {M : NonstationaryMDP S A}
    (hH : M.horizon = 1) {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hϑ : M.mismatchCoeff ρ πStar ≠ ∞) : M.mismatchCoeff ρ πStar = 1 := by
  apply le_antisymm
  · have hsupp := (M.mismatchCoeff_ne_top_iff ρ πStar).1 hϑ
    rw [M.mismatchCoeff_of_pos_imp hsupp, hH, Nat.cast_one, one_mul]
    refine iSup₂_le fun i hi ↦ iSup₂_le fun s hρ ↦ ?_
    have hi1 : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
    rw [hi1, multiStartVisitation_one_of_horizon_eq_one hH, div_self hρ.ne', ENNReal.ofReal_one]
  · simpa [hH] using M.horizon_le_mismatchCoeff ρ πStar

end SingleStepHorizonOne

end NonstationaryMDP

/-! ### Structured Doubly-Stochastic Cyclic MDP Attaining $\vartheta_\rho = H$ -/

section CyclicMDPWitness

/-- Action-independent cyclic Markov transition kernel on `Fin n` placing mass $0.7$ on $s$
and mass $0.3$ on $s + 1 \pmod n$. -/
def cyclicTransition (n : ℕ) [NeZero n] (s : Fin n) : PMF (Fin n) :=
  (PMF.pure s).mix (show (7 / 10 : ℝ≥0) + 3 / 10 = 1 by ext; norm_num) (PMF.pure (s + 1))

lemma cyclicTransition_def (n : ℕ) [NeZero n] (s : Fin n) :
    cyclicTransition n s =
      (PMF.pure s).mix (show (7 / 10 : ℝ≥0) + 3 / 10 = 1 by ext; norm_num)
        (PMF.pure (s + 1)) := by rfl

@[simp, grind =]
lemma cyclicTransition_apply (n : ℕ) [NeZero n] (s s' : Fin n) :
    cyclicTransition n s s' =
      (7 / 10 : ℝ≥0∞) * PMF.pure s s' + (3 / 10 : ℝ≥0∞) * PMF.pure (s + 1) s' := by
  rw [cyclicTransition_def, PMF.mix_apply]; norm_num

/-- Real-valued transition probability formula
$P(s' \mid s) = 0.7 \cdot \mathbf{1}\{s' = s\} + 0.3 \cdot \mathbf{1}\{s' = s + 1\}$. -/
lemma toReal_cyclicTransition_apply (n : ℕ) [NeZero n] (s s' : Fin n) :
    (cyclicTransition n s s').toReal =
      (7 / 10 : ℝ) * (if s' = s then 1 else 0) +
        (3 / 10 : ℝ) * (if s' = s + 1 then 1 else 0) := by
  have h7 : (7 / 10 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have h3 : (3 / 10 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  rw [cyclicTransition_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top h7 (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top h3 (PMF.apply_ne_top _ _))]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Doubly-stochastic column-sum property $\sum_{s \in \mathrm{Fin}\,n} P(s' \mid s) = 1$. -/
lemma sum_toReal_cyclicTransition_left (n : ℕ) [NeZero n] (s' : Fin n) :
    ∑ s : Fin n, (cyclicTransition n s s').toReal = 1 := by
  simp_rw [toReal_cyclicTransition_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ s : Fin n, if s' = s then (1 : ℝ) else 0) = 1 := by simp
  have h2 : (∑ s : Fin n, if s' = s + 1 then (1 : ℝ) else 0) = 1 := by
    have heq : ∀ s : Fin n, (s' = s + 1) ↔ (s = s' - 1) := fun s ↦
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp [heq]
  rw [h1, h2]; norm_num

/-- Finite-horizon MDP on `Fin n` with horizon `H`, transition kernel `cyclicTransition n`,
and stagewise reward function `r`. -/
def cyclicMDP {A : Type*} (n H : ℕ) [NeZero n] (r : ℕ → Fin n → A → ℝ) :
    NonstationaryMDP (Fin n) A where
  horizon := H
  transition := fun _ s _ ↦ cyclicTransition n s
  reward := r

lemma cyclicMDP_def {A : Type*} (n H : ℕ) [NeZero n] (r : ℕ → Fin n → A → ℝ) :
    cyclicMDP n H r =
      { horizon := H, transition := fun _ s _ ↦ cyclicTransition n s, reward := r } := by rfl

@[simp, grind =]
lemma cyclicMDP_horizon {A : Type*} (n H : ℕ) [NeZero n] (r : ℕ → Fin n → A → ℝ) :
    (cyclicMDP n H r).horizon = H := by rfl

@[simp, grind =]
lemma cyclicMDP_transition {A : Type*} (n H : ℕ) [NeZero n] (r : ℕ → Fin n → A → ℝ)
    (h : ℕ) (s : Fin n) (a : A) :
    (cyclicMDP n H r).transition h s a = cyclicTransition n s := by rfl

@[simp, grind =]
lemma cyclicMDP_reward {A : Type*} (n H : ℕ) [NeZero n] (r : ℕ → Fin n → A → ℝ) :
    (cyclicMDP n H r).reward = r := by rfl

private lemma stepVisitation_cyclicMDP_uniform {A : Type*} [Finite A] (n H : ℕ) [NeZero n]
    (r : ℕ → Fin n → A → ℝ) (π : NonstationaryPolicy (Fin n) A) (j : ℕ) :
    (cyclicMDP n H r).stepVisitation π j (PMF.uniformFintype (Fin n)) =
      PMF.uniformFintype (Fin n) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  ext s'
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [NonstationaryMDP.toReal_stepVisitation_apply]
  have hinner : ∀ s : Fin n,
      ∑ a : A, (π j s a).toReal * ((cyclicMDP n H r).transition j s a s').toReal =
        (cyclicTransition n s s').toReal := fun s ↦ by
    simp_rw [cyclicMDP_transition, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hinner, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, sum_toReal_cyclicTransition_left, mul_one]

/-- Uniform-distribution invariance across all horizons and policies in `cyclicMDP`:
$d^{h_0 \to i, \pi}_{\mathrm{Unif}(\mathrm{Fin}\,n)} = \mathrm{Unif}(\mathrm{Fin}\,n)$. -/
theorem stateVisitationLaw_cyclicMDP_uniform {A : Type*} [Finite A] (n H : ℕ) [NeZero n]
    (r : ℕ → Fin n → A → ℝ) (π : NonstationaryPolicy (Fin n) A) (h₀ i : ℕ) :
    (cyclicMDP n H r).stateVisitationLaw π h₀ i (PMF.uniformFintype (Fin n)) =
      PMF.uniformFintype (Fin n) := by
  rw [NonstationaryMDP.stateVisitationLaw_def]
  suffices hk : ∀ k : ℕ,
      (cyclicMDP n H r).stateVisitationSteps π h₀ (PMF.uniformFintype (Fin n)) k =
        PMF.uniformFintype (Fin n) from hk (i - h₀)
  intro k; induction k with
  | zero => simp
  | succ k ih =>
      rw [NonstationaryMDP.stateVisitationSteps_succ, ih, stepVisitation_cyclicMDP_uniform]

/-- Closed-form multi-start visitation measure in `cyclicMDP` under uniform initialization:
$\bar d^{i, \pi}_\rho(s) = (i / H) \rho(s)$. -/
theorem multiStartVisitation_cyclicMDP_uniform {A : Type*} [Finite A] (n H : ℕ) [NeZero n]
    (r : ℕ → Fin n → A → ℝ) (π : NonstationaryPolicy (Fin n) A) (i : ℕ) (s : Fin n) :
    (cyclicMDP n H r).multiStartVisitation (PMF.uniformFintype (Fin n)) π i s =
      ((i : ℝ) / (H : ℝ)) * (PMF.uniformFintype (Fin n) s).toReal := by
  rw [NonstationaryMDP.multiStartVisitation_def, cyclicMDP_horizon]
  simp_rw [stateVisitationLaw_cyclicMDP_uniform, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Exact closed-form mismatch coefficient for `cyclicMDP` under uniform initialization:
$\vartheta_\rho = H$ for every $H \ge 1$ and reference policy $\pi^\star$. -/
theorem mismatchCoeff_cyclicMDP_uniform {A : Type*} [Finite A] (n : ℕ) [NeZero n] {H : ℕ}
    (hH : 1 ≤ H) (r : ℕ → Fin n → A → ℝ) (πStar : NonstationaryPolicy (Fin n) A) :
    (cyclicMDP n H r).mismatchCoeff (PMF.uniformFintype (Fin n)) πStar = (H : ℝ≥0∞) := by
  set M := cyclicMDP n H r
  set ρ := PMF.uniformFintype (Fin n)
  apply le_antisymm
  · have hsupp := (M.mismatchCoeff_ne_top_iff ρ πStar).1 (M.mismatchCoeff_uniformFintype_ne_top _)
    rw [M.mismatchCoeff_of_pos_imp hsupp, cyclicMDP_horizon]
    refine mul_le_of_le_one_right' (iSup₂_le fun i hi ↦ iSup₂_le fun s hρ ↦ ?_)
    have hdiv : M.multiStartVisitation ρ πStar i s / (ρ s).toReal ≤ 1 := by
      rw [multiStartVisitation_cyclicMDP_uniform, mul_div_cancel_right₀ _ hρ.ne']
      exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.mem_Icc.1 hi).2) (Nat.cast_pos.2 hH).le
    exact (ENNReal.ofReal_le_ofReal hdiv).trans_eq ENNReal.ofReal_one
  · simpa [M] using M.horizon_le_mismatchCoeff ρ πStar

/-- Explicit non-constant unit-interval reward function on $|\mathcal{S}| = 15$,
$|\mathcal{A}| = 5$, $H = 7$ varying across states, actions, and horizons. -/
def cyclicSimulationReward (h : ℕ) (s : Fin 15) (a : Fin 5) : ℝ :=
  (((s.val + 1 : ℕ) : ℝ) / 15) * ((a.val : ℝ) / 4) * (((h % 2 : ℕ) + 1 : ℝ) / 2)

lemma cyclicSimulationReward_def (h : ℕ) (s : Fin 15) (a : Fin 5) :
    cyclicSimulationReward h s a =
      (((s.val + 1 : ℕ) : ℝ) / 15) * ((a.val : ℝ) / 4) * (((h % 2 : ℕ) + 1 : ℝ) / 2) := by
  rfl

/-- `cyclicSimulationReward` satisfies `HasUnitRewards` on `cyclicMDP 15 7`. -/
lemma hasUnitRewards_cyclicSimulation :
    HasUnitRewards (cyclicMDP 15 7 cyclicSimulationReward) := by
  rw [hasUnitRewards_iff]
  intro h _ _ s a
  rw [cyclicMDP_reward, cyclicSimulationReward_def]
  have hs1 : (((s.val + 1 : ℕ) : ℝ) / 15) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast s.isLt) (by norm_num)
  have ha1 : ((a.val : ℝ) / 4) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ a.isLt) (by norm_num)
  have hh1 : (((h % 2 : ℕ) + 1 : ℝ) / 2) ≤ 1 := by
    have hh_le : ((h % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt h (by decide))
    linarith
  refine ⟨by positivity, (mul_le_of_le_one_right (by positivity) hh1).trans ?_⟩
  exact (mul_le_of_le_one_right (by positivity) ha1).trans hs1

private lemma cyclicSimulation_gap_pos :
    let M := cyclicMDP 15 7 cyclicSimulationReward
    let ρ := PMF.uniformFintype (Fin 15)
    0 < M.valueLaw M.greedyOptimalPolicy 1 ρ -
      M.valueLaw (uniformPolicy (Fin 15) (Fin 5)) 1 ρ := by
  set M := cyclicMDP 15 7 cyclicSimulationReward
  set ρ := PMF.uniformFintype (Fin 15)
  set π₀ := uniformPolicy (Fin 15) (Fin 5)
  let πMax : NonstationaryPolicy (Fin 15) (Fin 5) := fun _ _ ↦ PMF.pure 4
  have hrew_nn : ∀ h s a, 0 ≤ M.reward h s a := fun h s a ↦ by
    simp only [M, cyclicMDP_reward, cyclicSimulationReward_def]; positivity
  have hrew_le : ∀ h s (a : Fin 5), M.reward h s a ≤ M.reward h s 4 := fun h s a ↦ by
    simp only [M, cyclicMDP_reward, cyclicSimulationReward_def]
    have ha : (a.val : ℝ) / 4 ≤ ((4 : Fin 5).val : ℝ) / 4 := by
      have ha4 : (a.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
      change (a.val : ℝ) / 4 ≤ 4 / 4; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
  have hv_nn : ∀ π k s, 0 ≤ M.valueRem π k s := by
    intro π k; induction k with
    | zero => simp
    | succ k ih =>
        intro s; rw [NonstationaryMDP.valueRem_succ]
        exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg (hrew_nn _ s a) (Finset.sum_nonneg fun s' _ ↦
            mul_nonneg ENNReal.toReal_nonneg (ih s')))
  have hpure_step : ∀ k s, ∑ a : Fin 5, (πMax (M.horizon - k) s a).toReal *
      (M.reward (M.horizon - k) s a + ∑ s' : Fin 15,
        (M.transition (M.horizon - k) s a s').toReal * M.valueRem πMax k s') =
      M.reward (M.horizon - k) s 4 +
        ∑ s' : Fin 15, (cyclicTransition 15 s s').toReal * M.valueRem πMax k s' := fun k s ↦ by
    rw [Finset.sum_eq_single 4 (fun a _ ha ↦ by simp [πMax, PMF.pure_apply, ha])
      (fun h ↦ (h (Finset.mem_univ 4)).elim)]
    simp only [πMax, PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul, M,
      cyclicMDP_transition]
  have hrem_le : ∀ k s, M.valueRem π₀ k s ≤ M.valueRem πMax k s := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        intro s
        rw [NonstationaryMDP.valueRem_succ, NonstationaryMDP.valueRem_succ, hpure_step k s]
        have hnn : 0 ≤ M.reward (M.horizon - k) s 4 +
            ∑ s' : Fin 15, (cyclicTransition 15 s s').toReal * M.valueRem πMax k s' :=
          add_nonneg (hrew_nn _ s 4) (Finset.sum_nonneg fun s' _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hv_nn πMax k s'))
        refine PMF.sum_toReal_mul_le (π₀ (M.horizon - k) s) Finset.univ hnn fun a _ ↦ ?_
        refine add_le_add (hrew_le _ s a) (Finset.sum_le_sum fun s' _ ↦ ?_)
        simp only [M, cyclicMDP_transition]
        exact mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg
  have hidx7 : M.horizon + 1 - 1 = 6 + 1 := by simp only [M, cyclicMDP_horizon]
  have hidx1 : M.horizon - 6 = 1 := by simp only [M, cyclicMDP_horizon]
  have hlt0 : M.value π₀ 1 0 < M.value πMax 1 0 := by
    rw [NonstationaryMDP.value_def, NonstationaryMDP.value_def, hidx7,
      NonstationaryMDP.valueRem_succ, NonstationaryMDP.valueRem_succ, hpure_step 6 0, hidx1]
    simp only [M, cyclicMDP_transition]
    set C := ∑ s' : Fin 15, (cyclicTransition 15 0 s').toReal * M.valueRem πMax 6 s'
    have hterm_le : ∀ a : Fin 5, (π₀ 1 0 a).toReal *
        (M.reward 1 0 a + ∑ s' : Fin 15, (cyclicTransition 15 0 s').toReal *
          M.valueRem π₀ 6 s') ≤ (1 / 5 : ℝ) * (M.reward 1 0 4 + C) := fun a ↦ by
      have hp0 : (π₀ 1 0 a).toReal = 1 / 5 := by simp [π₀]
      rw [hp0]
      refine mul_le_mul_of_nonneg_left (add_le_add (hrew_le 1 0 a) ?_) (by norm_num)
      exact Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (hrem_le 6 s') ENNReal.toReal_nonneg
    have hterm0 : (π₀ 1 0 0).toReal *
        (M.reward 1 0 0 + ∑ s' : Fin 15, (cyclicTransition 15 0 s').toReal *
          M.valueRem π₀ 6 s') < (1 / 5 : ℝ) * (M.reward 1 0 4 + C) := by
      have hp0 : (π₀ 1 0 0).toReal = 1 / 5 := by simp [π₀]
      have hr0 : M.reward 1 0 0 = 0 := by
        simp [M, cyclicMDP_reward, cyclicSimulationReward_def]
      have hr4 : 0 < M.reward 1 0 4 := by
        simp only [M, cyclicMDP_reward, cyclicSimulationReward_def]
        norm_num
      have hsum_le : ∑ s' : Fin 15, (cyclicTransition 15 0 s').toReal *
          M.valueRem π₀ 6 s' ≤ C := Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (hrem_le 6 s') ENNReal.toReal_nonneg
      rw [hp0, hr0]; linarith
    have hsum_lt := Finset.sum_lt_sum (fun a _ ↦ hterm_le a) ⟨0, Finset.mem_univ 0, hterm0⟩
    have h5 : ∑ _a : Fin 5, (1 / 5 : ℝ) * (M.reward 1 0 4 + C) = M.reward 1 0 4 + C := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rwa [h5] at hsum_lt
  have hvlaw_lt : M.valueLaw π₀ 1 ρ < M.valueLaw πMax 1 ρ := by
    rw [NonstationaryMDP.valueLaw_def, NonstationaryMDP.valueLaw_def]
    refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
    · rw [NonstationaryMDP.value_def, NonstationaryMDP.value_def]
      exact mul_le_mul_of_nonneg_left (hrem_le _ s) ENNReal.toReal_nonneg
    · have hρ0 : 0 < (ρ 0).toReal := by
        rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
      exact mul_lt_mul_of_pos_left hlt0 hρ0
  have hvlaw_opt : M.valueLaw πMax 1 ρ ≤ M.valueLaw M.greedyOptimalPolicy 1 ρ :=
    NonstationaryMDP.IsOptimalPolicy.valueLaw_le M M.isOptimalPolicy_greedyOptimalPolicy
      πMax le_rfl (by decide) ρ
  linarith

/-- Joint instantiation of the structured $|\mathcal{S}| = 15, |\mathcal{A}| = 5, H = 7$ cyclic MDP
verifying unit rewards, optimal policy existence, full-support uniform initialization, strictly
positive initial optimality gap, exact minimal mismatch $\vartheta_\rho = 7$, and best-case
$(1 - 1/7)^t$ geometric convergence under the horizon-only step-size schedule. -/
theorem cyclicSimulation_geometric_convergence {η₀ : ℝ} (hη₀ : 0 < η₀) (t : ℕ) :
    let M := cyclicMDP 15 7 cyclicSimulationReward
    let ρ := PMF.uniformFintype (Fin 15)
    let π₀ := uniformPolicy (Fin 15) (Fin 5)
    let πStar := M.greedyOptimalPolicy
    let πSeq := M.npgIterates π₀ (horizonOnlySchedule 7 η₀)
    HasUnitRewards M ∧
      M.IsOptimalPolicy πStar ∧
      FullSupportPolicy M.horizon π₀ ∧
      M.IsPMDSequence πSeq (horizonOnlySchedule M.horizon η₀) ∧
      0 < M.valueLaw πStar 1 ρ - M.valueLaw π₀ 1 ρ ∧
      M.mismatchCoeff ρ πStar = 7 ∧
      M.valueLaw πStar 1 ρ - M.valueLaw (πSeq t) 1 ρ ≤
        7 * (1 - (7 : ℝ)⁻¹) ^ t *
          (M.multiStartGap ρ πStar π₀ +
            (η₀ * (7 - 1))⁻¹ * M.multiStartKLPotential ρ πStar π₀) := by
  dsimp only
  set M := cyclicMDP 15 7 cyclicSimulationReward
  set ρ := PMF.uniformFintype (Fin 15)
  set π₀ := uniformPolicy (Fin 15) (Fin 5)
  have hStar : M.IsOptimalPolicy M.greedyOptimalPolicy := M.isOptimalPolicy_greedyOptimalPolicy
  have hπ₀ : FullSupportPolicy M.horizon π₀ :=
    fullSupportPolicy_uniformPolicy (Fin 15) (Fin 5) M.horizon
  have hSeq : M.IsPMDSequence (M.npgIterates π₀ (horizonOnlySchedule M.horizon η₀))
      (horizonOnlySchedule M.horizon η₀) :=
    M.isPMDSequence_npgIterates π₀ (horizonOnlySchedule M.horizon η₀)
  have hϑ : M.mismatchCoeff ρ M.greedyOptimalPolicy = 7 :=
    mismatchCoeff_cyclicMDP_uniform 15 (by decide) cyclicSimulationReward M.greedyOptimalPolicy
  have hconv := M.horizon_only_stepsize_best_case (by decide : 2 ≤ M.horizon) ρ hStar hSeq
    (by simpa using hπ₀) (by simpa [M] using hϑ) hη₀ t
  refine ⟨hasUnitRewards_cyclicSimulation, hStar, hπ₀, hSeq, cyclicSimulation_gap_pos, hϑ, ?_⟩
  simpa [M] using hconv

end CyclicMDPWitness

end Papers.arxiv_2607_22982

end
