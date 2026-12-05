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

public import Papers.arxiv_2607_22982.NPG
public import Papers.arxiv_2607_22982.Visitation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global Multi-Start Objective, Visitation Floor, and One-Step PMD Potential

Global multi-start auxiliary objective $J(\pi)$, horizon-$1$ gap reduction, multi-start state
visitation measure $\bar d^{i,\pi}_\rho$ and its policy-independent $1/H$ floor, multi-start
performance difference identity, iterate monotonicity, Kullback-Leibler potential $D_t^\star$,
per-iteration distribution mismatch coefficient $\vartheta_t$, key one-step recursion, and
simplex optimality of uniform start-horizon weights under standard Lean axioms
(`arXiv:2607.22982v1`).

## Main declarations

- `Papers.arxiv_2607_22982.NonstationaryMDP.multiStartObj`,
  `valueLaw_one_sub_le_horizon_mul_multiStartObj_sub`: global multi-start objective $J(\pi)$ and
  control of the horizon-$1$ optimality gap up to factor $H$.
- `Papers.arxiv_2607_22982.NonstationaryMDP.multiStartVisitation`, `sum_multiStartVisitation`,
  `multiStartVisitation_ge_inv_horizon_mul`, `multiStartObj_sub_eq`: global multi-start visitation
  measure $\bar d^{i,\pi}_\rho$, normalization $i/H$, policy-independent floor $\rho(s)/H$, and
  performance-difference identity for $J$.
- `Papers.arxiv_2607_22982.NonstationaryMDP.valueLaw_mono_of_isPMDStep`,
  `multiStartObj_mono_of_isPMDStep`, `multiStartObj_mono_of_isPMDSequence`, `multiStartGap`,
  `multiStartGap_antitone_of_isPMDSequence`: monotonicity of $J(\pi_t)$ and $\delta_t$.
- `Papers.arxiv_2607_22982.NonstationaryMDP.multiStartKLPotential`,
  `onestep_multistart_potential`, `stepMismatchCoeff`, `stepMismatchCoeff_ne_top_iff`,
  `key_multistart_recursion`: multi-start KL potential $D_t^\star$, one-step potential bound,
  per-iteration mismatch coefficient $\vartheta_t$, and key geometric-convergence recursion.
- `Papers.arxiv_2607_22982.NonstationaryMDP.weightedMultiStartObj`,
  `weightedMultiStartVisitation`, `weightedMultiStartVisitation_ge`,
  `valueLaw_one_sub_le_weightedMultiStartObj_sub`, `inf_weights_le_inv_horizon_iff`: weighted
  multi-start tradeoff and unique maximization of $m_{\min}$ at uniform weights $1/H$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:linear_convergence` (lines 620–792, 862–902) and Appendix `app:lin`
  (lines 2079–2416): `def:global_multistart_J` (`eq:global_multistart_J`),
  `lem:standard_gap_vs_J_gap` (`eq:standard_gap_vs_J_gap`), `eq:bar_d_global`, `lem:global_floor`
  (`eq:global_floor`), `lem:PDLJ` (`eq:PDLJ`), `lem:global_multistart_monotone`,
  `eq:delta_with_J`, `eq:Dtstar_global`, `lem:onestep_multistart_potential`
  (`eq:onestep_multistart_potential`), `def:vartheta_k_multistart` (`eq:vartheta_k_multistart`),
  `prop:key_multistart` (`eq:key_multistart`), and the weighted multi-start discussion.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_22982

namespace NonstationaryMDP

/-! ### Global Multi-Start Objective and Horizon-1 Gap Reduction -/

section MultiStartObjective

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Global multi-start objective
$J(\pi) = \frac{1}{H} \sum_{h_0 = 1}^H V^{\pi, h_0}(\rho)$ averaging expected returns across a
uniformly drawn starting horizon $H_0 \in \{1, \dots, H\}$ reinitialized at $\rho$. -/
def multiStartObj (ρ : PMF S) (π : NonstationaryPolicy S A) : ℝ :=
  (M.horizon : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc 1 M.horizon, M.valueLaw π h₀ ρ

lemma multiStartObj_def (ρ : PMF S) (π : NonstationaryPolicy S A) :
    M.multiStartObj ρ π =
      (M.horizon : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc 1 M.horizon, M.valueLaw π h₀ ρ := by
  rfl

/-- Policy congruence for `multiStartObj`: `M.multiStartObj ρ π` depends only on active stages
$1 \le j \le H$. -/
lemma multiStartObj_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) (ρ : PMF S) :
    M.multiStartObj ρ π₁ = M.multiStartObj ρ π₂ := by
  rw [multiStartObj_def, multiStartObj_def]
  congr 1
  exact Finset.sum_congr rfl fun h₀ hh₀ ↦ M.valueLaw_congr heq (Finset.mem_Icc.1 hh₀).1 ρ

/-- Difference of `multiStartObj` expressed as the uniform average of per-horizon value-law
differences. -/
lemma multiStartObj_sub_eq_avg (ρ : PMF S) (π' π : NonstationaryPolicy S A) :
    M.multiStartObj ρ π' - M.multiStartObj ρ π =
      (M.horizon : ℝ)⁻¹ *
        ∑ h₀ ∈ Finset.Icc 1 M.horizon, (M.valueLaw π' h₀ ρ - M.valueLaw π h₀ ρ) := by
  rw [multiStartObj_def, multiStartObj_def, ← mul_sub, ← Finset.sum_sub_distrib]

/-- The optimality gap in the global multi-start objective controls the horizon-$1$ optimality
gap up to a factor of $H$: for any optimal policy $\pi^\star$ and competitor policy $\pi$,
$V^{\pi^\star, 1}(\rho) - V^{\pi, 1}(\rho) \le H (J(\pi^\star) - J(\pi))$. -/
theorem valueLaw_one_sub_le_horizon_mul_multiStartObj_sub (ρ : PMF S)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    (π : NonstationaryPolicy S A) :
    M.valueLaw πStar 1 ρ - M.valueLaw π 1 ρ ≤
      (M.horizon : ℝ) * (M.multiStartObj ρ πStar - M.multiStartObj ρ π) := by
  by_cases hH0 : M.horizon = 0
  · simp [hH0]
  · have hH1 : 1 ≤ M.horizon := Nat.pos_of_ne_zero hH0
    have hHne : (M.horizon : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hH0
    rw [M.multiStartObj_sub_eq_avg, mul_inv_cancel_left₀ hHne]
    refine Finset.single_le_sum
      (f := fun h₀ ↦ M.valueLaw πStar h₀ ρ - M.valueLaw π h₀ ρ)
      (fun h₀ hh₀ ↦ sub_nonneg.2 (IsOptimalPolicy.valueLaw_le M hStar π
        (Finset.mem_Icc.1 hh₀).1 (Finset.mem_Icc.1 hh₀).2 ρ))
      (Finset.mem_Icc.2 ⟨le_rfl, hH1⟩)

end MultiStartObjective

/-! ### Global Multi-Start Visitation Measure and Policy-Independent Floor -/

section MultiStartVisitationCore

variable {S A : Type*} (M : NonstationaryMDP S A)

/-- Global multi-start horizon-$i$ visitation measure
$\bar d^{i, \pi}_\rho(\tilde{s}) = \frac{1}{H} \sum_{h_0 = 1}^i d^{h_0 \to i, \pi}_\rho(\tilde{s})$
averaging state visitation distributions across admissible starting horizons $h_0 \in [i]$. -/
def multiStartVisitation (ρ : PMF S) (π : NonstationaryPolicy S A) (i : ℕ) (s : S) : ℝ :=
  (M.horizon : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc 1 i, (M.stateVisitationLaw π h₀ i ρ s).toReal

lemma multiStartVisitation_def (ρ : PMF S) (π : NonstationaryPolicy S A) (i : ℕ) (s : S) :
    M.multiStartVisitation ρ π i s =
      (M.horizon : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc 1 i, (M.stateVisitationLaw π h₀ i ρ s).toReal := by
  rfl

/-- Nonnegativity of `multiStartVisitation` at every stage `i` and state `s`. -/
lemma multiStartVisitation_nonneg (ρ : PMF S) (π : NonstationaryPolicy S A) (i : ℕ) (s : S) :
    0 ≤ M.multiStartVisitation ρ π i s :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Policy congruence for `multiStartVisitation` across stages $i \le H + 1$. -/
lemma multiStartVisitation_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) (ρ : PMF S) {i : ℕ}
    (hiH : i ≤ M.horizon + 1) (s : S) :
    M.multiStartVisitation ρ π₁ i s = M.multiStartVisitation ρ π₂ i s := by
  rw [multiStartVisitation_def, multiStartVisitation_def]
  congr 1
  refine Finset.sum_congr rfl fun h₀ hh₀ ↦ ?_
  rw [M.stateVisitationLaw_congr heq (Finset.mem_Icc.1 hh₀).1 hiH ρ]

/-- Policy-independent visitation floor: for every stage $i \ge 1$ and state $s$, the $h_0 = i$
summand yields $\frac{1}{H} \rho(s) \le \bar d^{i, \pi}_\rho(s)$. -/
theorem multiStartVisitation_ge_inv_horizon_mul (ρ : PMF S) (π : NonstationaryPolicy S A)
    {i : ℕ} (hi1 : 1 ≤ i) (s : S) :
    (M.horizon : ℝ)⁻¹ * (ρ s).toReal ≤ M.multiStartVisitation ρ π i s := by
  rw [multiStartVisitation_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  calc
    (ρ s).toReal = (M.stateVisitationLaw π i i ρ s).toReal := by rw [M.stateVisitationLaw_self]
    _ ≤ ∑ h₀ ∈ Finset.Icc 1 i, (M.stateVisitationLaw π h₀ i ρ s).toReal :=
      Finset.single_le_sum (f := fun h₀ ↦ (M.stateVisitationLaw π h₀ i ρ s).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_Icc.2 ⟨hi1, le_rfl⟩)

end MultiStartVisitationCore

section MultiStartVisitationSum

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Total mass of `multiStartVisitation` across $\mathcal{S}$:
$\sum_{s \in \mathcal{S}} \bar d^{i, \pi}_\rho(s) = i / H$. -/
lemma sum_multiStartVisitation (ρ : PMF S) (π : NonstationaryPolicy S A) (i : ℕ) :
    ∑ s : S, M.multiStartVisitation ρ π i s = (i : ℝ) / (M.horizon : ℝ) := by
  simp_rw [multiStartVisitation_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [M.sum_toReal_stateVisitationLaw, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one, div_eq_inv_mul]

end MultiStartVisitationSum

/-! ### Multi-Start Performance Difference and Monotonicity -/

section MultiStartPDLAndMonotonicity

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Triangular finite-sum exchange $\sum_{h_0 = 1}^H \sum_{i = h_0}^H F(h_0, i)
= \sum_{i = 1}^H \sum_{h_0 = 1}^i F(h_0, i)$. -/
private lemma sum_Icc_Icc_comm (H : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ h₀ ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Icc h₀ H, F h₀ i =
      ∑ i ∈ Finset.Icc 1 H, ∑ h₀ ∈ Finset.Icc 1 i, F h₀ i := by
  have hlhs : ∀ h₀ ∈ Finset.Icc 1 H,
      Finset.Icc h₀ H = (Finset.Icc 1 H).filter (fun i ↦ h₀ ≤ i) := by
    intro h₀ hh₀
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter] at hh₀ ⊢
    omega
  have hrhs : ∀ i ∈ Finset.Icc 1 H,
      Finset.Icc 1 i = (Finset.Icc 1 H).filter (fun h₀ ↦ h₀ ≤ i) := by
    intro i hi
    ext h₀
    simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢
    omega
  calc
    ∑ h₀ ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Icc h₀ H, F h₀ i
      = ∑ h₀ ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Icc 1 H, if h₀ ≤ i then F h₀ i else 0 := by
          refine Finset.sum_congr rfl fun h₀ hh₀ ↦ ?_
          rw [hlhs h₀ hh₀, Finset.sum_filter]
    _ = ∑ i ∈ Finset.Icc 1 H, ∑ h₀ ∈ Finset.Icc 1 H, if h₀ ≤ i then F h₀ i else 0 :=
          Finset.sum_comm
    _ = ∑ i ∈ Finset.Icc 1 H, ∑ h₀ ∈ Finset.Icc 1 i, F h₀ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hrhs i hi, Finset.sum_filter]

/-- Performance difference identity for the global multi-start objective:
$J(\pi') - J(\pi) = \sum_{i = 1}^H \sum_{s \in \mathcal{S}} \bar d^{i, \pi'}_\rho(s)
\langle Q^{\pi, i}(s, \cdot), \pi'^i(\cdot \mid s) - \pi^i(\cdot \mid s) \rangle$. -/
theorem multiStartObj_sub_eq (ρ : PMF S) (π π' : NonstationaryPolicy S A) :
    M.multiStartObj ρ π' - M.multiStartObj ρ π =
      ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
        M.multiStartVisitation ρ π' i s *
          ∑ a : A, M.qValue π i s a * ((π' i s a).toReal - (π i s a).toReal) := by
  rw [M.multiStartObj_sub_eq_avg]
  have hpdl : ∑ h₀ ∈ Finset.Icc 1 M.horizon, (M.valueLaw π' h₀ ρ - M.valueLaw π h₀ ρ) =
      ∑ h₀ ∈ Finset.Icc 1 M.horizon, ∑ i ∈ Finset.Icc h₀ M.horizon, ∑ s : S,
        (M.stateVisitationLaw π' h₀ i ρ s).toReal *
          ∑ a : A, M.qValue π i s a * ((π' i s a).toReal - (π i s a).toReal) :=
    Finset.sum_congr rfl fun h₀ hh₀ ↦
      M.performanceDifferenceLaw_eq_sum_qValue π' π (Finset.mem_Icc.1 hh₀).2 ρ
  rw [hpdl, sum_Icc_Icc_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, ← multiStartVisitation_def]

/-- Per-horizon expected value monotonicity for a single KL-PMD step with step size $\eta > 0$:
for every starting horizon $1 \le h_0 \le H$,
$0 \le V^{\pi_{\mathrm{next}}, h_0}(\rho) - V^{\pi, h_0}(\rho)$. -/
theorem valueLaw_mono_of_isPMDStep (ρ : PMF S) {π πNext : NonstationaryPolicy S A} {η : ℝ}
    (hpmd : M.IsPMDStep π πNext η) (hη : 0 < η) {h₀ : ℕ} (hh1 : 1 ≤ h₀)
    (hhH : h₀ ≤ M.horizon) :
    0 ≤ M.valueLaw πNext h₀ ρ - M.valueLaw π h₀ ρ := by
  rw [M.performanceDifferenceLaw_eq_sum_qValue πNext π hhH ρ]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun s _ ↦ ?_
  have hi1 : 1 ≤ i := le_trans hh1 (Finset.mem_Icc.1 hi).1
  have hiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
  exact mul_nonneg ENNReal.toReal_nonneg (M.onestep_pmd_self_nonneg hpmd hη hi1 hiH s)

/-- Monotonicity of `multiStartObj` across a single KL-PMD step with step size $\eta > 0$:
$0 \le J(\pi_{\mathrm{next}}) - J(\pi)$. -/
theorem multiStartObj_mono_of_isPMDStep (ρ : PMF S) {π πNext : NonstationaryPolicy S A}
    {η : ℝ} (hpmd : M.IsPMDStep π πNext η) (hη : 0 < η) :
    0 ≤ M.multiStartObj ρ πNext - M.multiStartObj ρ π := by
  rw [M.multiStartObj_sub_eq_avg]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun h₀ hh₀ ↦
    M.valueLaw_mono_of_isPMDStep ρ hpmd hη (Finset.mem_Icc.1 hh₀).1 (Finset.mem_Icc.1 hh₀).2)

/-- Along any KL-PMD sequence $\{\pi_t\}_{t \ge 0}$ with positive step size $\eta_t > 0$, the
global multi-start objective satisfies
$J(\pi_{t+1}) - J(\pi_t) = \frac{1}{H} \sum_{h_0 = 1}^H
(V^{\pi_{t+1}, h_0}(\rho) - V^{\pi_t, h_0}(\rho)) \ge 0$. -/
theorem multiStartObj_mono_of_isPMDSequence (ρ : PMF S) {πSeq : ℕ → NonstationaryPolicy S A}
    {η : ℕ → ℝ} (hSeq : M.IsPMDSequence πSeq η) {t : ℕ} (hη : 0 < η t) :
    M.multiStartObj ρ (πSeq (t + 1)) - M.multiStartObj ρ (πSeq t) =
        (M.horizon : ℝ)⁻¹ *
          ∑ h₀ ∈ Finset.Icc 1 M.horizon,
            (M.valueLaw (πSeq (t + 1)) h₀ ρ - M.valueLaw (πSeq t) h₀ ρ) ∧
      0 ≤ M.multiStartObj ρ (πSeq (t + 1)) - M.multiStartObj ρ (πSeq t) :=
  ⟨M.multiStartObj_sub_eq_avg ρ (πSeq (t + 1)) (πSeq t),
    M.multiStartObj_mono_of_isPMDStep ρ (M.isPMDSequence_iff.1 hSeq t) hη⟩

/-- Multi-start suboptimality gap $\delta(\pi) = J(\pi^\star) - J(\pi)$ relative to a reference
policy $\pi^\star$. -/
def multiStartGap (ρ : PMF S) (πStar π : NonstationaryPolicy S A) : ℝ :=
  M.multiStartObj ρ πStar - M.multiStartObj ρ π

lemma multiStartGap_def (ρ : PMF S) (πStar π : NonstationaryPolicy S A) :
    M.multiStartGap ρ πStar π = M.multiStartObj ρ πStar - M.multiStartObj ρ π := by
  rfl

/-- Difference of multi-start gaps cancels the reference objective $J(\pi^\star)$:
$\delta(\pi_1) - \delta(\pi_2) = J(\pi_2) - J(\pi_1)$. -/
lemma multiStartGap_sub_multiStartGap (ρ : PMF S) (πStar π₁ π₂ : NonstationaryPolicy S A) :
    M.multiStartGap ρ πStar π₁ - M.multiStartGap ρ πStar π₂ =
      M.multiStartObj ρ π₂ - M.multiStartObj ρ π₁ := by
  rw [multiStartGap_def, multiStartGap_def]
  ring

/-- Nonnegativity of `multiStartGap` when $\pi^\star$ is an optimal policy. -/
lemma multiStartGap_nonneg (ρ : PMF S) {πStar : NonstationaryPolicy S A}
    (hStar : M.IsOptimalPolicy πStar) (π : NonstationaryPolicy S A) :
    0 ≤ M.multiStartGap ρ πStar π := by
  rw [multiStartGap_def, M.multiStartObj_sub_eq_avg]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun h₀ hh₀ ↦
    sub_nonneg.2 (IsOptimalPolicy.valueLaw_le M hStar π
      (Finset.mem_Icc.1 hh₀).1 (Finset.mem_Icc.1 hh₀).2 ρ))

/-- A single KL-PMD step with positive step size decreases `multiStartGap`:
$\delta(\pi_{\mathrm{next}}) \le \delta(\pi)$. -/
lemma multiStartGap_le_of_isPMDStep (ρ : PMF S) (πStar : NonstationaryPolicy S A)
    {π πNext : NonstationaryPolicy S A} {η : ℝ} (hpmd : M.IsPMDStep π πNext η)
    (hη : 0 < η) :
    M.multiStartGap ρ πStar πNext ≤ M.multiStartGap ρ πStar π := by
  have hmono := M.multiStartObj_mono_of_isPMDStep ρ hpmd hη
  rw [multiStartGap_def, multiStartGap_def]
  linarith

/-- Along any KL-PMD sequence with $\eta_t > 0$, the multi-start gap is nonincreasing:
$\delta_{t+1} \le \delta_t$. -/
theorem multiStartGap_antitone_of_isPMDSequence (ρ : PMF S) (πStar : NonstationaryPolicy S A)
    {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ} (hSeq : M.IsPMDSequence πSeq η)
    {t : ℕ} (hη : 0 < η t) :
    M.multiStartGap ρ πStar (πSeq (t + 1)) ≤ M.multiStartGap ρ πStar (πSeq t) :=
  M.multiStartGap_le_of_isPMDStep ρ πStar (M.isPMDSequence_iff.1 hSeq t) hη

/-- Horizon-$1$ optimality gap bound phrased directly in terms of `multiStartGap`:
$V^{\pi^\star, 1}(\rho) - V^{\pi, 1}(\rho) \le H \delta(\pi)$. -/
lemma valueLaw_one_sub_le_horizon_mul_multiStartGap (ρ : PMF S)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    (π : NonstationaryPolicy S A) :
    M.valueLaw πStar 1 ρ - M.valueLaw π 1 ρ ≤
      (M.horizon : ℝ) * M.multiStartGap ρ πStar π :=
  M.valueLaw_one_sub_le_horizon_mul_multiStartObj_sub ρ hStar π

end MultiStartPDLAndMonotonicity

/-! ### Multi-Start KL Potential and One-Step Potential Bound -/

section MultiStartKLPotentialCore

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Multi-start Kullback-Leibler potential
$D^\star(\pi) = \sum_{i = 1}^H \sum_{s \in \mathcal{S}} \bar d^{i, \pi^\star}_\rho(s)\,
D_{\mathrm{KL}}(\pi^{\star, i}(\cdot \mid s) \Vert \pi^i(\cdot \mid s))$. -/
def multiStartKLPotential (ρ : PMF S) (πStar π : NonstationaryPolicy S A) : ℝ :=
  ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
    M.multiStartVisitation ρ πStar i s * (actionKL (πStar i s) (π i s)).toReal

lemma multiStartKLPotential_def (ρ : PMF S) (πStar π : NonstationaryPolicy S A) :
    M.multiStartKLPotential ρ πStar π =
      ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
        M.multiStartVisitation ρ πStar i s * (actionKL (πStar i s) (π i s)).toReal := by
  rfl

/-- Nonnegativity of `multiStartKLPotential`: $D^\star(\pi) \ge 0$ for all policies. -/
lemma multiStartKLPotential_nonneg (ρ : PMF S) (πStar π : NonstationaryPolicy S A) :
    0 ≤ M.multiStartKLPotential ρ πStar π :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (M.multiStartVisitation_nonneg ρ πStar i s) ENNReal.toReal_nonneg

/-- Policy congruence for `multiStartKLPotential` across active stages $1 \le j \le H$. -/
lemma multiStartKLPotential_congr {πStar₁ πStar₂ π₁ π₂ : NonstationaryPolicy S A}
    (hStar : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, πStar₁ j s = πStar₂ j s)
    (hπ : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) (ρ : PMF S) :
    M.multiStartKLPotential ρ πStar₁ π₁ = M.multiStartKLPotential ρ πStar₂ π₂ := by
  rw [multiStartKLPotential_def, multiStartKLPotential_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have hiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
  rw [M.multiStartVisitation_congr hStar ρ (by omega) s, hStar i hi1 hiH s, hπ i hi1 hiH s]

end MultiStartKLPotentialCore

section OneStepPotential

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- One-step KL mirror-descent potential bound under full support: if $\pi_{\mathrm{next}}$ is a
KL-PMD update from a full-support policy $\pi$ with step size $\eta > 0$, then
$\sum_{i = 1}^H \mathbb{E}_{S \sim \bar d^{i, \pi^\star}_\rho}
[\langle Q^{\pi, i}(S, \cdot), \pi^{\star, i}(\cdot \mid S) -
\pi_{\mathrm{next}}^i(\cdot \mid S) \rangle]
\le \frac{1}{\eta}(D^\star(\pi) - D^\star(\pi_{\mathrm{next}}))$. -/
theorem onestep_multistart_potential (ρ : PMF S) (πStar : NonstationaryPolicy S A)
    {π πNext : NonstationaryPolicy S A} {η : ℝ} (hpmd : M.IsPMDStep π πNext η) (hη : 0 < η)
    (hπ : FullSupportPolicy M.horizon π) :
    ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
      M.multiStartVisitation ρ πStar i s *
        ∑ a : A, M.qValue π i s a * ((πStar i s a).toReal - (πNext i s a).toReal) ≤
      η⁻¹ * (M.multiStartKLPotential ρ πStar π - M.multiStartKLPotential ρ πStar πNext) := by
  have hstep : ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
      M.multiStartVisitation ρ πStar i s *
        ∑ a : A, M.qValue π i s a * ((πStar i s a).toReal - (πNext i s a).toReal) ≤
      η⁻¹ * (M.multiStartVisitation ρ πStar i s * (actionKL (πStar i s) (π i s)).toReal -
        M.multiStartVisitation ρ πStar i s * (actionKL (πStar i s) (πNext i s)).toReal) := by
    intro i hi s
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have hiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
    have heq := (M.isPMDStep_iff_eq_npgStep π πNext η).1 hpmd i hi1 hiH s
    have hkl := M.onestep_kl_pmd_le hπ hη hi1 hiH s (πStar i s)
    rw [← heq] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl (M.multiStartVisitation_nonneg ρ πStar i s)
    linarith
  calc
    ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
        M.multiStartVisitation ρ πStar i s *
          ∑ a : A, M.qValue π i s a * ((πStar i s a).toReal - (πNext i s a).toReal)
      ≤ ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
          η⁻¹ * (M.multiStartVisitation ρ πStar i s * (actionKL (πStar i s) (π i s)).toReal -
            M.multiStartVisitation ρ πStar i s *
              (actionKL (πStar i s) (πNext i s)).toReal) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun s _ ↦ hstep i hi s
    _ = η⁻¹ * (M.multiStartKLPotential ρ πStar π - M.multiStartKLPotential ρ πStar πNext) := by
        simp only [multiStartKLPotential_def, ← Finset.mul_sum, Finset.sum_sub_distrib]

end OneStepPotential

/-! ### Per-Iteration Distribution Mismatch Coefficient and Key Recursion -/

section StepMismatchCore

variable {S A : Type*} (M : NonstationaryMDP S A)

/-- Per-iteration multi-start distribution mismatch coefficient
$\vartheta(\pi^\star, \pi_{\mathrm{next}}) = \max_{i \in [H]}
\max_{\tilde{s} : \bar d^{i, \pi^\star}_\rho(\tilde{s}) > 0}
\frac{\bar d^{i, \pi^\star}_\rho(\tilde{s})}{\bar d^{i, \pi_{\mathrm{next}}}_\rho(\tilde{s})}
\in [0, \infty]$, taking value $\infty$ when $\bar d^{i, \pi^\star}_\rho(\tilde{s}) > 0$ and
$\bar d^{i, \pi_{\mathrm{next}}}_\rho(\tilde{s}) = 0$. -/
def stepMismatchCoeff (ρ : PMF S) (πStar πNext : NonstationaryPolicy S A) : ℝ≥0∞ :=
  ⨆ i ∈ Finset.Icc 1 M.horizon, ⨆ (s : S) (_ : 0 < M.multiStartVisitation ρ πStar i s),
    ENNReal.ofReal (M.multiStartVisitation ρ πStar i s) /
      ENNReal.ofReal (M.multiStartVisitation ρ πNext i s)

lemma stepMismatchCoeff_def (ρ : PMF S) (πStar πNext : NonstationaryPolicy S A) :
    M.stepMismatchCoeff ρ πStar πNext =
      ⨆ i ∈ Finset.Icc 1 M.horizon, ⨆ (s : S) (_ : 0 < M.multiStartVisitation ρ πStar i s),
        ENNReal.ofReal (M.multiStartVisitation ρ πStar i s) /
          ENNReal.ofReal (M.multiStartVisitation ρ πNext i s) := by
  rfl

/-- Upper-bound characterization of `stepMismatchCoeff`. -/
lemma stepMismatchCoeff_le_iff (ρ : PMF S) (πStar πNext : NonstationaryPolicy S A)
    (c : ℝ≥0∞) :
    M.stepMismatchCoeff ρ πStar πNext ≤ c ↔
      ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S, 0 < M.multiStartVisitation ρ πStar i s →
        ENNReal.ofReal (M.multiStartVisitation ρ πStar i s) /
          ENNReal.ofReal (M.multiStartVisitation ρ πNext i s) ≤ c := by
  simp [stepMismatchCoeff_def]

/-- If $\bar d^{i, \pi^\star}_\rho(s) > 0$ and $\bar d^{i, \pi_{\mathrm{next}}}_\rho(s) = 0$
for some $i \in [H]$ and $s \in \mathcal{S}$, then `stepMismatchCoeff` equals $\infty$. -/
lemma stepMismatchCoeff_eq_top_of_zero {ρ : PMF S} {πStar πNext : NonstationaryPolicy S A}
    {i : ℕ} (hi : i ∈ Finset.Icc 1 M.horizon) {s : S}
    (hpos : 0 < M.multiStartVisitation ρ πStar i s)
    (hzero : M.multiStartVisitation ρ πNext i s = 0) :
    M.stepMismatchCoeff ρ πStar πNext = ∞ := by
  have hle := (M.stepMismatchCoeff_le_iff ρ πStar πNext _).1 le_rfl i hi s hpos
  rw [hzero, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 hpos).ne',
    top_le_iff] at hle
  exact hle

/-- Pointwise domination by `stepMismatchCoeff`: whenever `stepMismatchCoeff` is finite and
$i \in [H]$,
$\bar d^{i, \pi^\star}_\rho(s) \le \vartheta_t\,\bar d^{i, \pi_{\mathrm{next}}}_\rho(s)$
holds for every state $s \in \mathcal{S}$. -/
lemma multiStartVisitation_le_toReal_stepMismatchCoeff_mul
    {ρ : PMF S} {πStar πNext : NonstationaryPolicy S A}
    (hϑ : M.stepMismatchCoeff ρ πStar πNext ≠ ∞) {i : ℕ} (hi : i ∈ Finset.Icc 1 M.horizon)
    (s : S) :
    M.multiStartVisitation ρ πStar i s ≤
      (M.stepMismatchCoeff ρ πStar πNext).toReal * M.multiStartVisitation ρ πNext i s := by
  by_cases hpos : 0 < M.multiStartVisitation ρ πStar i s
  · have hNextPos : 0 < M.multiStartVisitation ρ πNext i s := by
      by_contra hle
      have hzero : M.multiStartVisitation ρ πNext i s = 0 :=
        le_antisymm (not_lt.1 hle) (M.multiStartVisitation_nonneg ρ πNext i s)
      exact hϑ (M.stepMismatchCoeff_eq_top_of_zero hi hpos hzero)
    have hle_enn := (M.stepMismatchCoeff_le_iff ρ πStar πNext _).1 le_rfl i hi s hpos
    have hle_real := ENNReal.toReal_mono hϑ hle_enn
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hpos.le,
      ENNReal.toReal_ofReal hNextPos.le, div_le_iff₀ hNextPos] at hle_real
    exact hle_real
  · have hzero : M.multiStartVisitation ρ πStar i s = 0 :=
      le_antisymm (not_lt.1 hpos) (M.multiStartVisitation_nonneg ρ πStar i s)
    rw [hzero]
    exact mul_nonneg ENNReal.toReal_nonneg (M.multiStartVisitation_nonneg ρ πNext i s)

end StepMismatchCore

section StepMismatchFinite

variable {S A : Type*} [Finite S] (M : NonstationaryMDP S A)

/-- Finiteness characterization of `stepMismatchCoeff` on finite state spaces:
$\vartheta(\pi^\star, \pi_{\mathrm{next}}) < \infty$ iff for every $i \in [H]$ and
$s \in \mathcal{S}$, $\bar d^{i, \pi^\star}_\rho(s) > 0$ implies
$\bar d^{i, \pi_{\mathrm{next}}}_\rho(s) > 0$. -/
theorem stepMismatchCoeff_ne_top_iff (ρ : PMF S) (πStar πNext : NonstationaryPolicy S A) :
    M.stepMismatchCoeff ρ πStar πNext ≠ ∞ ↔
      ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
        0 < M.multiStartVisitation ρ πStar i s → 0 < M.multiStartVisitation ρ πNext i s := by
  refine ⟨fun hne i hi s hpos ↦ ?_, fun hsupp ↦ ?_⟩
  · by_contra hle
    have hzero : M.multiStartVisitation ρ πNext i s = 0 :=
      le_antisymm (not_lt.1 hle) (M.multiStartVisitation_nonneg ρ πNext i s)
    exact hne (M.stepMismatchCoeff_eq_top_of_zero hi hpos hzero)
  · let _ : Fintype S := Fintype.ofFinite S
    rw [← lt_top_iff_ne_top, stepMismatchCoeff_def, ← Finset.sup_eq_iSup,
      Finset.sup_lt_iff bot_lt_top]
    intro i hi
    rw [← Finset.sup_univ_eq_iSup, Finset.sup_lt_iff bot_lt_top]
    intro s _
    by_cases hpos : 0 < M.multiStartVisitation ρ πStar i s
    · rw [iSup_pos hpos]
      exact ENNReal.div_lt_top ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.2 (hsupp i hi s hpos)).ne'
    · simp [hpos]

/-- Support domination criterion for finiteness of `stepMismatchCoeff`: whenever
$\bar d^{i, \pi^\star}_\rho(s) > 0$ implies $\rho(s) > 0$ across $i \in [H]$, the $1/H$ floor
ensures $\vartheta(\pi^\star, \pi_{\mathrm{next}}) < \infty$ for every policy
$\pi_{\mathrm{next}}$. -/
lemma stepMismatchCoeff_ne_top_of_pos_imp {ρ : PMF S} {πStar : NonstationaryPolicy S A}
    (hsupp : ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
      0 < M.multiStartVisitation ρ πStar i s → 0 < (ρ s).toReal)
    (πNext : NonstationaryPolicy S A) :
    M.stepMismatchCoeff ρ πStar πNext ≠ ∞ := by
  rw [M.stepMismatchCoeff_ne_top_iff]
  intro i hi s hpos
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have hH1 : 1 ≤ M.horizon := le_trans hi1 (Finset.mem_Icc.1 hi).2
  have hHpos : (0 : ℝ) < M.horizon := Nat.cast_pos.2 hH1
  exact lt_of_lt_of_le (mul_pos (inv_pos.2 hHpos) (hsupp i hi s hpos))
    (M.multiStartVisitation_ge_inv_horizon_mul ρ πNext hi1 s)

end StepMismatchFinite

section KeyMultiStartRecursion

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Key one-step multi-start recursion: along any KL-PMD sequence $\{\pi_t\}_{t \ge 0}$ started
from a full-support initial policy $\pi_0$ with step size $\eta_t > 0$, at any iteration $t$
with finite distribution mismatch $\vartheta_t < \infty$,
$\vartheta_t (\delta_{t+1} - \delta_t) + \delta_t \le
\frac{1}{\eta_t}(D_t^\star - D_{t+1}^\star)$. -/
theorem key_multistart_recursion (ρ : PMF S) (πStar : NonstationaryPolicy S A)
    {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ} (hSeq : M.IsPMDSequence πSeq η)
    (hπ₀ : FullSupportPolicy M.horizon (πSeq 0)) {t : ℕ} (hη : 0 < η t)
    (hϑ : M.stepMismatchCoeff ρ πStar (πSeq (t + 1)) ≠ ∞) :
    (M.stepMismatchCoeff ρ πStar (πSeq (t + 1))).toReal *
        (M.multiStartGap ρ πStar (πSeq (t + 1)) - M.multiStartGap ρ πStar (πSeq t)) +
      M.multiStartGap ρ πStar (πSeq t) ≤
      (η t)⁻¹ * (M.multiStartKLPotential ρ πStar (πSeq t) -
        M.multiStartKLPotential ρ πStar (πSeq (t + 1))) := by
  have hpmd : M.IsPMDStep (πSeq t) (πSeq (t + 1)) (η t) := M.isPMDSequence_iff.1 hSeq t
  have hπt : FullSupportPolicy M.horizon (πSeq t) :=
    IsPMDSequence.fullSupportPolicy M hSeq hπ₀ t
  have hstep1 := M.onestep_multistart_potential ρ πStar hpmd hη hπt
  let f : ℕ → S → ℝ := fun i s ↦
    -(∑ a : A, M.qValue (πSeq t) i s a *
      ((πSeq (t + 1) i s a).toReal - (πSeq t i s a).toReal))
  have hsplit : ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
        M.multiStartVisitation ρ πStar i s *
          ∑ a : A, M.qValue (πSeq t) i s a *
            ((πStar i s a).toReal - (πSeq (t + 1) i s a).toReal) =
      (∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S, M.multiStartVisitation ρ πStar i s * f i s) +
        M.multiStartGap ρ πStar (πSeq t) := by
    have hinner : ∀ i s,
        ∑ a : A, M.qValue (πSeq t) i s a *
          ((πStar i s a).toReal - (πSeq (t + 1) i s a).toReal) =
        f i s + ∑ a : A, M.qValue (πSeq t) i s a *
          ((πStar i s a).toReal - (πSeq t i s a).toReal) := fun i s ↦ by
      dsimp only [f]
      rw [← neg_add_eq_iff_eq_add, neg_neg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    rw [← M.multiStartObj_sub_eq ρ (πSeq t) πStar, ← multiStartGap_def]
  have hI_lower : (M.stepMismatchCoeff ρ πStar (πSeq (t + 1))).toReal *
        (M.multiStartGap ρ πStar (πSeq (t + 1)) - M.multiStartGap ρ πStar (πSeq t)) ≤
      ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S, M.multiStartVisitation ρ πStar i s * f i s := by
    have hpt : ∀ i ∈ Finset.Icc 1 M.horizon, ∀ s : S,
        (M.stepMismatchCoeff ρ πStar (πSeq (t + 1))).toReal *
          (M.multiStartVisitation ρ (πSeq (t + 1)) i s * f i s) ≤
        M.multiStartVisitation ρ πStar i s * f i s := by
      intro i hi s
      have hf_nonpos : f i s ≤ 0 := neg_nonpos.2 (M.onestep_pmd_self_nonneg hpmd hη
        (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 s)
      have hd_le := M.multiStartVisitation_le_toReal_stepMismatchCoeff_mul hϑ hi s
      simpa only [mul_assoc] using mul_le_mul_of_nonpos_right hd_le hf_nonpos
    have hsum_f : ∑ i ∈ Finset.Icc 1 M.horizon, ∑ s : S,
          M.multiStartVisitation ρ (πSeq (t + 1)) i s * f i s =
        M.multiStartGap ρ πStar (πSeq (t + 1)) - M.multiStartGap ρ πStar (πSeq t) := by
      simp only [f, mul_neg, Finset.sum_neg_distrib]
      rw [← M.multiStartObj_sub_eq ρ (πSeq t) (πSeq (t + 1)), multiStartGap_sub_multiStartGap]
      ring
    rw [← hsum_f]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun s _ ↦ hpt i hi s
  linarith

end KeyMultiStartRecursion

/-! ### Weighted Multi-Start Generalization and Uniform Simplex Optimality -/

section WeightedMultiStartVisitation

variable {S A : Type*} (M : NonstationaryMDP S A)

/-- Weighted multi-start horizon-$i$ visitation measure
$\bar d^{i, \pi}_{\rho, m}(s) = \sum_{h_0 = 1}^i m_{h_0}\,d^{h_0 \to i, \pi}_\rho(s)$ associated
with start-horizon weights $m : \mathbb{N} \to \mathbb{R}$. -/
def weightedMultiStartVisitation (ρ : PMF S) (m : ℕ → ℝ) (π : NonstationaryPolicy S A)
    (i : ℕ) (s : S) : ℝ :=
  ∑ h₀ ∈ Finset.Icc 1 i, m h₀ * (M.stateVisitationLaw π h₀ i ρ s).toReal

lemma weightedMultiStartVisitation_def (ρ : PMF S) (m : ℕ → ℝ) (π : NonstationaryPolicy S A)
    (i : ℕ) (s : S) :
    M.weightedMultiStartVisitation ρ m π i s =
      ∑ h₀ ∈ Finset.Icc 1 i, m h₀ * (M.stateVisitationLaw π h₀ i ρ s).toReal := by
  rfl

/-- Uniform weights $m_{h_0} = 1/H$ recover `multiStartVisitation`. -/
lemma weightedMultiStartVisitation_const_inv_horizon (ρ : PMF S) (π : NonstationaryPolicy S A)
    (i : ℕ) (s : S) :
    M.weightedMultiStartVisitation ρ (fun _ ↦ (M.horizon : ℝ)⁻¹) π i s =
      M.multiStartVisitation ρ π i s := by
  rw [weightedMultiStartVisitation_def, multiStartVisitation_def, Finset.mul_sum]

/-- Policy-independent floor for `weightedMultiStartVisitation`: when $m_{h_0} \ge 0$ on $[i]$
and $i \ge 1$, $\bar d^{i, \pi}_{\rho, m}(s) \ge m_i \rho(s)$. -/
theorem weightedMultiStartVisitation_ge (ρ : PMF S) {m : ℕ → ℝ} {i : ℕ}
    (hm : ∀ h₀ ∈ Finset.Icc 1 i, 0 ≤ m h₀) (hi1 : 1 ≤ i)
    (π : NonstationaryPolicy S A) (s : S) :
    m i * (ρ s).toReal ≤ M.weightedMultiStartVisitation ρ m π i s := by
  rw [weightedMultiStartVisitation_def]
  calc
    m i * (ρ s).toReal = m i * (M.stateVisitationLaw π i i ρ s).toReal := by
      rw [M.stateVisitationLaw_self]
    _ ≤ ∑ h₀ ∈ Finset.Icc 1 i, m h₀ * (M.stateVisitationLaw π h₀ i ρ s).toReal :=
      Finset.single_le_sum (f := fun h₀ ↦ m h₀ * (M.stateVisitationLaw π h₀ i ρ s).toReal)
        (fun h₀ hh₀ ↦ mul_nonneg (hm h₀ hh₀) ENNReal.toReal_nonneg)
        (Finset.mem_Icc.2 ⟨hi1, le_rfl⟩)

/-- Over any weight vector $m$ summing to $1$ on $\{1, \dots, H\}$ ($H \ge 1$), the minimum
weight $m_{\min} = \min_{i \in [H]} m_i$ satisfies $m_{\min} \le 1/H$, with equality if and only
if $m_i = 1/H$ for every $i \in [H]$. -/
theorem inf_weights_le_inv_horizon_iff (hH : 1 ≤ M.horizon) {m : ℕ → ℝ}
    (hsum : ∑ i ∈ Finset.Icc 1 M.horizon, m i = 1) :
    (Finset.Icc 1 M.horizon).inf' (Finset.nonempty_Icc.2 hH) m ≤ (M.horizon : ℝ)⁻¹ ∧
      ((Finset.Icc 1 M.horizon).inf' (Finset.nonempty_Icc.2 hH) m = (M.horizon : ℝ)⁻¹ ↔
        ∀ i ∈ Finset.Icc 1 M.horizon, m i = (M.horizon : ℝ)⁻¹) := by
  set I : Finset ℕ := Finset.Icc 1 M.horizon
  have hne : I.Nonempty := Finset.nonempty_Icc.2 hH
  have hHpos : (0 : ℝ) < M.horizon := Nat.cast_pos.2 hH
  have hcard : (I.card : ℝ) = M.horizon := by
    simp [I, Nat.card_Icc]
  have hle : I.inf' hne m ≤ (M.horizon : ℝ)⁻¹ := by
    have hmul : (M.horizon : ℝ) * I.inf' hne m ≤ 1 := by
      calc
        (M.horizon : ℝ) * I.inf' hne m
          = ∑ _i ∈ I, I.inf' hne m := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ i ∈ I, m i := Finset.sum_le_sum fun i hi ↦ Finset.inf'_le m hi
        _ = 1 := hsum
    calc
      I.inf' hne m = (M.horizon : ℝ)⁻¹ * ((M.horizon : ℝ) * I.inf' hne m) :=
        (inv_mul_cancel_left₀ hHpos.ne' _).symm
      _ ≤ (M.horizon : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hHpos.le)
      _ = (M.horizon : ℝ)⁻¹ := mul_one _
  refine ⟨hle, ⟨fun heq i hi ↦ ?_, fun hall ↦ ?_⟩⟩
  · have hnn : ∀ j ∈ I, 0 ≤ m j - (M.horizon : ℝ)⁻¹ := fun j hj ↦
      sub_nonneg.2 (heq ▸ Finset.inf'_le m hj)
    have hzero_sum : ∑ j ∈ I, (m j - (M.horizon : ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, hcard,
        mul_inv_cancel₀ hHpos.ne', sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero_sum i hi
    linarith
  · apply le_antisymm
    · exact (Finset.inf'_le m (Finset.mem_Icc.2 ⟨le_rfl, hH⟩)).trans_eq
        (hall 1 (Finset.mem_Icc.2 ⟨le_rfl, hH⟩))
    · exact (Finset.le_inf'_iff hne m).2 fun i hi ↦ (hall i hi).ge

end WeightedMultiStartVisitation

section WeightedMultiStartObjective

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Weighted multi-start objective $J_m(\pi) = \sum_{h_0 = 1}^H m_{h_0}\,V^{\pi, h_0}(\rho)$. -/
def weightedMultiStartObj (ρ : PMF S) (m : ℕ → ℝ) (π : NonstationaryPolicy S A) : ℝ :=
  ∑ h₀ ∈ Finset.Icc 1 M.horizon, m h₀ * M.valueLaw π h₀ ρ

lemma weightedMultiStartObj_def (ρ : PMF S) (m : ℕ → ℝ) (π : NonstationaryPolicy S A) :
    M.weightedMultiStartObj ρ m π = ∑ h₀ ∈ Finset.Icc 1 M.horizon, m h₀ * M.valueLaw π h₀ ρ := by
  rfl

/-- Uniform weights $m_{h_0} = 1/H$ recover `multiStartObj`. -/
lemma weightedMultiStartObj_const_inv_horizon (ρ : PMF S) (π : NonstationaryPolicy S A) :
    M.weightedMultiStartObj ρ (fun _ ↦ (M.horizon : ℝ)⁻¹) π = M.multiStartObj ρ π := by
  rw [weightedMultiStartObj_def, multiStartObj_def, Finset.mul_sum]

/-- Horizon-$1$ reduction for the weighted multi-start objective: when $H \ge 1$, $m_{h_0} \ge 0$
on $[H]$, and $\pi^\star$ is optimal,
$m_1 (V^{\pi^\star, 1}(\rho) - V^{\pi, 1}(\rho)) \le J_m(\pi^\star) - J_m(\pi)$. -/
theorem valueLaw_one_sub_le_weightedMultiStartObj_sub (hH : 1 ≤ M.horizon) (ρ : PMF S)
    {m : ℕ → ℝ} (hm : ∀ h₀ ∈ Finset.Icc 1 M.horizon, 0 ≤ m h₀)
    {πStar : NonstationaryPolicy S A} (hStar : M.IsOptimalPolicy πStar)
    (π : NonstationaryPolicy S A) :
    m 1 * (M.valueLaw πStar 1 ρ - M.valueLaw π 1 ρ) ≤
      M.weightedMultiStartObj ρ m πStar - M.weightedMultiStartObj ρ m π := by
  rw [weightedMultiStartObj_def, weightedMultiStartObj_def, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine Finset.single_le_sum
    (f := fun h₀ ↦ m h₀ * (M.valueLaw πStar h₀ ρ - M.valueLaw π h₀ ρ))
    (fun h₀ hh₀ ↦ mul_nonneg (hm h₀ hh₀) (sub_nonneg.2
      (IsOptimalPolicy.valueLaw_le M hStar π (Finset.mem_Icc.1 hh₀).1
        (Finset.mem_Icc.1 hh₀).2 ρ)))
    (Finset.mem_Icc.2 ⟨le_rfl, hH⟩)

end WeightedMultiStartObjective

end NonstationaryMDP

end Papers.arxiv_2607_22982

end
