module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram
public import Papers.arxiv_2607_00421.AdaptiveSystem
public import Papers.arxiv_2607_00421.BifurcationComparison
public import Papers.arxiv_2607_00421.CenterManifoldExpansion

import Mathlib.Topology.Algebra.Order.Field

/-!
# Slow-Manifold Contact Reduction and Castillo–Chavez–Song Branch Slope

This module establishes the `$O(a^2)$` branch contact-reduction estimate and exact right-hand
branch slope `m₁ = 1 - ρ` along `(s*(a), a, s̃*(a))` in Subsection 5.4 (`\ref{subsec:ccs}`, Eq.
`\eqref{eq:ccs}`) of Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact Behavior
Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. `branchContact_sub_le_sq_of_le_beta` and `adaptiveBranchContact_sub_le_sq`: quadratic `$O(a^2)$`
   contact-reduction bound `0 ≤ c₀ - C^{s*}(s*(a), a, s̃*(a)) ≤ C_branch a²` uniform over
   transmission rates `β ∈ (0, betaMax]`.
2. `tendsto_adaptiveBranchModifier_deriv_zero`: exact slow-manifold modifier slope
   `lim_{a → 0⁺} (M(a) - 1) / a = 1 - ρ`.
3. `tendsto_quotientBranchCurve_deriv_zero` and `tendsto_adaptiveBranchCurve_deriv_zero`: exact
   right-hand derivative at `a = 0` of the adaptive bifurcation curve
   `lim_{a → 0⁺} (R_cl(a) / M(a) - 1) / a = -(γ² / (2 μ² (μ + γ))) a_CCS(1 - ρ)`.

## Main declarations

- `Papers.arxiv_2607_00421.reformedBranch_le_linear`
- `Papers.arxiv_2607_00421.branchContact_sub_le_sq_of_le_beta`
- `Papers.arxiv_2607_00421.adaptiveBranchContact_sub_le_sq`
- `Papers.arxiv_2607_00421.tendsto_adaptiveBranchModifier_deriv_zero`
- `Papers.arxiv_2607_00421.tendsto_quotientBranchCurve_deriv_zero`
- `Papers.arxiv_2607_00421.tendsto_adaptiveBranchCurve_deriv_zero`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Subsection `\label{subsec:ccs}`, Eq. `\label{eq:ccs}`: slow-manifold branch slope `m₁`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-- Linear upper bound `s̃*(a) ≤ (γ / μ) a` on the slow-manifold reformed fraction for `a ≥ 0`. -/
lemma reformedBranch_le_linear {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : 0 ≤ a) :
    reformedBranch p a ≤ (p.γ / p.μ) * a := by
  rw [reformedBranch_def]
  have hden : p.μ ≤ p.φ * a + p.μ := by nlinarith [hp.phi_pos]
  calc
    p.γ * a / (p.φ * a + p.μ) ≤ p.γ * a / p.μ :=
      div_le_div_of_nonneg_left (mul_nonneg hp.gamma_pos.le ha) hp.mu_pos hden
    _ = (p.γ / p.μ) * a := by ring

/-- Uniform quadratic `$O(a^2)$` contact-reduction bound along the slow-manifold branch
`(s*(a), a, s̃*(a))` across all transmission rates `β ∈ (0, betaMax]`. -/
lemma branchContact_sub_le_sq_of_le_beta {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {betaMax : ℝ} (hbm : 0 < betaMax) :
    ∃ a₁ > 0, a₁ ≤ maxAddictedPrevalence p / 2 ∧ ∃ C_branch ≥ 0,
      ∀ {β a : ℝ}, 0 < β → β ≤ betaMax → 0 ≤ a → a ≤ a₁ →
        0 ≤ staticSusceptibleContact q - adaptiveBranchContact { p with β := β } q a ∧
          staticSusceptibleContact q - adaptiveBranchContact { p with β := β } q a ≤
            C_branch * a ^ 2 := by
  set pMax : EpidemiologicalParams := { p with β := betaMax }
  have hpMax : pMax.IsAdmissible := ⟨hbm, hp.2⟩
  set aBar := maxAddictedPrevalence p
  have haBar_pos : 0 < aBar := maxAddictedPrevalence_pos hp
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hca_pos : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  set slopeS : ℝ := 1 + p.γ / p.μ
  have hslopeS_pos : 0 < slopeS := by positivity [hp.gamma_pos, hp.mu_pos]
  set A_coef : ℝ := staticAddictedContact q + (p.γ / p.μ) * c0
  have hAcoef_pos : 0 < A_coef := by positivity [hp.gamma_pos, hp.mu_pos]
  set Lp_coef : ℝ := 16 * betaMax * p.κ * A_coef / c0 ^ 2
  set C_branch : ℝ :=
    2 * valueDiffUpperBound pMax q q.τ * Lp_coef / flowUtilityStrongConcavity q
  have hCbranch_nn : 0 ≤ C_branch := by
    dsimp [C_branch, Lp_coef]
    have hv := valueDiffUpperBound_nonneg hpMax hq q.τ
    have hku := (flowUtilityStrongConcavity_pos hq).le
    have hκ := hp.kappa_pos.le
    positivity
  set a₁ : ℝ :=
    min (min (aBar / 2) (1 / (2 * slopeS))) (contactLowerBoundThreshold pMax q)
  have ha1_pos : 0 < a₁ :=
    lt_min (lt_min (half_pos haBar_pos) (div_pos one_pos (mul_pos two_pos hslopeS_pos)))
      (contactLowerBoundThreshold_pos hpMax hq)
  refine ⟨a₁, ha1_pos, (min_le_left _ _).trans (min_le_left _ _), C_branch, hCbranch_nn,
    fun {β a} hβ0 hβ_le ha0 ha_le ↦ ?_⟩
  set p_β : EpidemiologicalParams := { p with β := β }
  have hp_β : p_β.IsAdmissible := ⟨hβ0, hp.2⟩
  have ha_bar : a ≤ aBar :=
    ha_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (half_le_self haBar_pos.le)))
  set s := susceptibleBranch p a
  set st := reformedBranch p a
  have hs_nn : 0 ≤ s := (susceptibleBranch_nonneg_iff hp ha0).mpr ha_bar
  have hst_nn : 0 ≤ st := reformedBranch_nonneg hp ha0
  have hsum : s + a + st = 1 := by dsimp [s, st]; rw [susceptibleBranch_def]; ring
  have hs_eq' : susceptibleBranch p_β a = s := rfl
  have hst_eq' : reformedBranch p_β a = st := rfl
  have hmem := optimalContact_mem_Icc p_β hq hs_nn ha0 hst_nn hsum q.τ
  refine ⟨sub_nonneg.mpr hmem.2, ?_⟩
  cases htau : q.τ with
  | zero =>
    rw [adaptiveBranchContact_def, hs_eq', hst_eq', htau, optimalContact_zero, sub_self]
    exact mul_nonneg hCbranch_nn (sq_nonneg a)
  | succ k =>
    have hmem' : optimalContact p_β q s a st (k + 1) ∈ Set.Icc 0 c0 := by
      simpa [htau] using hmem
    have hs_ge : 1 / 2 ≤ s := by
      have hst_le : st ≤ (p.γ / p.μ) * a := reformedBranch_le_linear hp ha0
      have ha_sle : a ≤ 1 / (2 * slopeS) :=
        ha_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hprod : slopeS * a ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_left ha_sle hslopeS_pos.le
        have heq : slopeS * (1 / (2 * slopeS)) = 1 / 2 := by field_simp [hslopeS_pos.ne']
        linarith
      dsimp [s, slopeS] at *
      rw [susceptibleBranch_def]
      linarith
    have hth_le : contactLowerBoundThreshold pMax q ≤ contactLowerBoundThreshold p_β q := by
      rw [contactLowerBoundThreshold_def, contactLowerBoundThreshold_def]
      have hnum : 0 ≤ flowUtilityStrongConcavity q * (staticSusceptibleContact q) ^ 2 :=
        mul_nonneg (flowUtilityStrongConcavity_pos hq).le (sq_nonneg _)
      have hden1 : 0 < 16 * asymptoticValueDiffBound q * p_β.β * p_β.κ := by
        have hv : 0 < asymptoticValueDiffBound q := asymptoticValueDiffBound_pos hq
        have hk := hp.kappa_pos
        positivity
      have hden2 : 16 * asymptoticValueDiffBound q * p_β.β * p_β.κ ≤
          16 * asymptoticValueDiffBound q * pMax.β * pMax.κ := by
        have hv := (asymptoticValueDiffBound_pos hq).le
        have hk := hp.kappa_pos.le
        have hβ : p_β.β ≤ pMax.β := hβ_le
        gcongr
      exact div_le_div_of_nonneg_left hnum hden1 hden2
    have ha_th : a ≤ contactLowerBoundThreshold p_β q :=
      (ha_le.trans (min_le_right _ _)).trans hth_le
    set cs := optimalContact p_β q s a st (k + 1)
    have hcs_le_c0 : cs ≤ c0 := hmem'.2
    have hcs_ge : c0 / 2 ≤ cs :=
      optimalContact_ge_half_static hp_β hq hs_ge ha0 hst_nn ha_th (k + 1)
    have hmax := isMaxOn_optimalContact p_β hq hs_nn ha0 hst_nn hsum k
    set Lp := addictionProbIntervalLipschitz p_β q (c0 / 2) s a st
    have hA0_nn : 0 ≤ a * staticAddictedContact q + st * staticReformedContact q :=
      add_nonneg (mul_nonneg ha0 hca_pos.le) (mul_nonneg hst_nn (by rw [hcr_eq]; exact hc0_pos.le))
    have hLp_nn : 0 ≤ Lp := by
      dsimp [Lp]; rw [addictionProbIntervalLipschitz_def]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hp_β.beta_pos.le (reducingFn_pos hp_β hst_nn).le) ha0)
          hA0_nn)
        (sq_nonneg _))
    have hLp_sub : addictionProb p_β q c0 s a st - addictionProb p_β q cs s a st ≤
        Lp * (c0 - cs) := by
      by_cases ha0' : a = 0
      · subst ha0'
        simp only [addictionProb_def, forceOfAddiction_def, mixingRate_def, mul_zero, zero_mul,
          neg_zero, Real.exp_zero, sub_self]
        exact mul_nonneg hLp_nn (sub_nonneg.mpr hcs_le_c0)
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
        have hA0_pos : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
          have h1 : 0 < a * staticAddictedContact q := mul_pos ha_pos hca_pos
          have h2 : 0 ≤ st * staticReformedContact q :=
            mul_nonneg hst_nn (by rw [hcr_eq]; exact hc0_pos.le)
          linarith
        exact (addictionProb_sub_le hp_β hq hs_nn ha0 hst_nn hA0_pos hmem'.1 hmem'.2).trans
          (mul_le_mul_of_nonneg_right (addictionProbIntervalLipschitz_antitone_cLow hp_β hq hs_nn
            ha0 hst_nn hA0_pos (half_pos hc0_pos).le hcs_ge) (sub_nonneg.mpr hmem'.2))
    have hred := contactReduction_le hp_β hq hs_nn ha0 hst_nn hsum (Nat.le_succ k) hmem' hmax
      hLp_nn hLp_sub
    have hLp_bound : Lp ≤ Lp_coef * a ^ 2 := by
      dsimp [Lp]; rw [addictionProbIntervalLipschitz_def]
      have hexp_le : Real.exp (-forceOfAddiction p_β q (c0 / 2) s a st) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact forceOfAddiction_nonneg hp_β hq (half_pos hc0_pos).le hs_nn ha0 hst_nn
      have hg_le : reducingFn p_β st ≤ p.κ := reducingFn_le_kappa hp_β hst_nn
      have hA0_le : a * staticAddictedContact q + st * staticReformedContact q ≤ A_coef * a := by
        have hst_le : st ≤ (p.γ / p.μ) * a := reformedBranch_le_linear hp ha0
        rw [hcr_eq]
        dsimp [A_coef]
        have h1 : st * c0 ≤ ((p.γ / p.μ) * a) * c0 := mul_le_mul_of_nonneg_right hst_le hc0_pos.le
        linarith
      have hmean_ge : c0 / 4 ≤ meanContact q s a st (c0 / 2) := by
        rw [meanContact_def]
        have h1 : c0 / 4 ≤ s * (c0 / 2) := calc
          c0 / 4 = (1 / 2) * (c0 / 2) := by ring
          _ ≤ s * (c0 / 2) := mul_le_mul_of_nonneg_right hs_ge (half_pos hc0_pos).le
        have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha0 hca_pos.le
        have h3 : 0 ≤ st * staticReformedContact q :=
          mul_nonneg hst_nn (by rw [hcr_eq]; exact hc0_pos.le)
        linarith
      have hmean_sq := sq_le_sq' (by linarith) hmean_ge
      have hnum_le : p_β.β * reducingFn p_β st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) ≤
          betaMax * p.κ * A_coef * a ^ 2 := by
        have h1 : p_β.β * reducingFn p_β st * a *
            (a * staticAddictedContact q + st * staticReformedContact q) ≤
            (betaMax * p.κ * a) * (A_coef * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hβ_le hg_le
            (reducingFn_pos hp_β hst_nn).le hbm.le) ha0) hA0_le hA0_nn
            (mul_nonneg (mul_nonneg hbm.le hp.kappa_pos.le) ha0)
        linarith [show (betaMax * p.κ * a) * (A_coef * a) = betaMax * p.κ * A_coef * a ^ 2 by
          ring]
      have hfrac_le : p_β.β * reducingFn p_β st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st (c0 / 2)) ^ 2 ≤ Lp_coef * a ^ 2 := by
        have hnum_nn : 0 ≤ p_β.β * reducingFn p_β st * a *
            (a * staticAddictedContact q + st * staticReformedContact q) :=
          mul_nonneg (mul_nonneg (mul_nonneg hp_β.beta_pos.le (reducingFn_pos hp_β hst_nn).le) ha0)
            hA0_nn
        calc
          p_β.β * reducingFn p_β st * a *
              (a * staticAddictedContact q + st * staticReformedContact q) /
              (meanContact q s a st (c0 / 2)) ^ 2
              ≤ (betaMax * p.κ * A_coef * a ^ 2) / (c0 / 4) ^ 2 :=
                div_le_div₀
                  (mul_nonneg (mul_nonneg (mul_nonneg hbm.le hp.kappa_pos.le) hAcoef_pos.le)
                    (sq_nonneg a))
                  hnum_le (sq_pos_of_pos (by linarith)) hmean_sq
          _ = Lp_coef * a ^ 2 := by
              dsimp [Lp_coef]
              field_simp [hc0_pos.ne']
              ring
      have hfrac_nn : 0 ≤ p_β.β * reducingFn p_β st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st (c0 / 2)) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp_β.beta_pos.le (reducingFn_pos hp_β
          hst_nn).le) ha0) hA0_nn) (sq_nonneg _)
      calc
        Real.exp (-forceOfAddiction p_β q (c0 / 2) s a st) *
            (p_β.β * reducingFn p_β st * a *
              (a * staticAddictedContact q + st * staticReformedContact q) /
                (meanContact q s a st (c0 / 2)) ^ 2)
            ≤ 1 * (p_β.β * reducingFn p_β st * a *
              (a * staticAddictedContact q + st * staticReformedContact q) /
                (meanContact q s a st (c0 / 2)) ^ 2) :=
              mul_le_mul_of_nonneg_right hexp_le hfrac_nn
        _ ≤ Lp_coef * a ^ 2 := by linarith
    have hku_pos := flowUtilityStrongConcavity_pos hq
    have hv_eq : valueDiffUpperBound p_β q (k + 1) = valueDiffUpperBound pMax q q.τ := by
      rw [← htau]
      exact (valueDiffUpperBound_beta_indep p β q q.τ).trans
        (valueDiffUpperBound_beta_indep p betaMax q q.τ).symm
    rw [hv_eq] at hred
    have hK_nn : 0 ≤ 2 * valueDiffUpperBound pMax q q.τ :=
      mul_nonneg two_pos.le (valueDiffUpperBound_nonneg hpMax hq q.τ)
    rw [adaptiveBranchContact_def, hs_eq', hst_eq', htau]
    change c0 - cs ≤ C_branch * a ^ 2
    calc
      c0 - cs ≤ 2 * valueDiffUpperBound pMax q q.τ * Lp / flowUtilityStrongConcavity q := hred
      _ ≤ 2 * valueDiffUpperBound pMax q q.τ * (Lp_coef * a ^ 2) /
            flowUtilityStrongConcavity q := by gcongr
      _ = C_branch * a ^ 2 := by
          dsimp [C_branch]
          ring

/-- Quadratic `$O(a^2)$` contact reduction along the slow-manifold branch `(s*(a), a, s̃*(a))`:
for small `a ≥ 0`, `0 ≤ c₀ - adaptiveBranchContact p q a ≤ C_branch a²`. -/
theorem adaptiveBranchContact_sub_le_sq {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ a₁ > 0, a₁ ≤ maxAddictedPrevalence p / 2 ∧ ∃ C_branch ≥ 0,
      ∀ {a : ℝ}, 0 ≤ a → a ≤ a₁ →
        0 ≤ staticSusceptibleContact q - adaptiveBranchContact p q a ∧
          staticSusceptibleContact q - adaptiveBranchContact p q a ≤ C_branch * a ^ 2 := by
  obtain ⟨a₁, ha1_pos, ha1_le, C_branch, hC_nn, h⟩ :=
    branchContact_sub_le_sq_of_le_beta hp hq hp.beta_pos
  have hp_eq : ({ p with β := p.β } : EpidemiologicalParams) = p := by cases p; rfl
  refine ⟨a₁, ha1_pos, ha1_le, C_branch, hC_nn, fun {a} ha0 ha_le ↦ ?_⟩
  simpa [hp_eq] using h hp.beta_pos le_rfl ha0 ha_le

/-- **Exact branch slope at `a = 0`**: along the endemic branch `(s*(a), a, s̃*(a))`,
`lim_{a → 0⁺} (adaptiveBranchModifier p q a - 1) / a = 1 - activityRatio q` (`m₁ = 1 - ρ`). -/
theorem tendsto_adaptiveBranchModifier_deriv_zero {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    Tendsto (fun a : ℝ ↦ (adaptiveBranchModifier p q a - 1) / a)
      (𝓝[>] 0) (𝓝 (1 - activityRatio q)) := by
  obtain ⟨a₁, ha1_pos, _, C_branch, hC_nn, hbranch_sq⟩ :=
    adaptiveBranchContact_sub_le_sq hp hq
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hca_eq : staticAddictedContact q = activityRatio q * c0 := by
    rw [staticAddictedContact_def, activityRatio_def, show c0 = q.bs / 2 from
      staticSusceptibleContact_def q]
    field_simp [hq.bs_pos.ne']
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  have hmean_tend : Tendsto
      (fun a : ℝ ↦ meanContact q (susceptibleBranch p a) a (reformedBranch p a)
        (adaptiveBranchContact p q a))
      (𝓝[>] 0) (𝓝 c0) := by
    have hcs_tend : Tendsto (adaptiveBranchContact p q) (𝓝[>] 0) (𝓝 c0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set δ := min a₁ (Real.sqrt (ε / (C_branch + 1)))
      have hδ_pos : 0 < δ := lt_min ha1_pos (Real.sqrt_pos.mpr (div_pos hε (by linarith)))
      refine ⟨δ, hδ_pos, fun {a} ha_pos ha_ball ↦ ?_⟩
      have ha_pos' : 0 < a := Set.mem_Ioi.mp ha_pos
      have ha_dist : a < δ := by simpa [Real.dist_eq, abs_of_pos ha_pos'] using ha_ball
      have ha_a1 : a ≤ a₁ := ha_dist.le.trans (min_le_left _ _)
      obtain ⟨hsub0, hsub_sq⟩ := hbranch_sq ha_pos'.le ha_a1
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub0]
      have ha_sq_lt : a ^ 2 < ε / (C_branch + 1) := by
        have h1 : a < Real.sqrt (ε / (C_branch + 1)) := ha_dist.trans_le (min_le_right _ _)
        have hsq := sq_lt_sq' (by linarith) h1
        rwa [Real.sq_sqrt (div_pos hε (by linarith)).le] at hsq
      have hmul : C_branch * a ^ 2 ≤ (C_branch + 1) * a ^ 2 := by nlinarith [sq_nonneg a]
      have hlt : (C_branch + 1) * a ^ 2 < ε := by
        have h := mul_lt_mul_of_pos_left ha_sq_lt (by linarith : 0 < C_branch + 1)
        have heq : (C_branch + 1) * (ε / (C_branch + 1)) = ε := by
          field_simp [(by linarith : C_branch + 1 ≠ 0)]
        linarith
      linarith
    have hs_tend : Tendsto (susceptibleBranch p) (𝓝[>] 0) (𝓝 1) := by
      have h := (hasDerivAt_susceptibleBranch_zero hp).continuousAt.tendsto
      rw [susceptibleBranch_zero] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    have hst_tend : Tendsto (reformedBranch p) (𝓝[>] 0) (𝓝 0) := by
      have h := (hasDerivAt_reformedBranch_zero hp).continuousAt.tendsto
      rw [reformedBranch_zero] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    have hid : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
    have hlim : (1 : ℝ) * c0 + (0 : ℝ) * staticAddictedContact q +
        (0 : ℝ) * staticReformedContact q = c0 := by ring
    rw [← hlim]
    simp_rw [meanContact_def]
    exact ((hs_tend.mul hcs_tend).add
      (hid.mul (tendsto_const_nhds (x := staticAddictedContact q)))).add
      (hst_tend.mul (tendsto_const_nhds (x := staticReformedContact q)))
  have hred_div_tend : Tendsto (fun a : ℝ ↦ (c0 - adaptiveBranchContact p q a) / a)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set δ := min a₁ (ε / (C_branch + 1))
    have hδ_pos : 0 < δ := lt_min ha1_pos (div_pos hε (by linarith))
    refine ⟨δ, hδ_pos, fun {a} ha_pos ha_ball ↦ ?_⟩
    have ha_pos' : 0 < a := Set.mem_Ioi.mp ha_pos
    have ha_dist : a < δ := by simpa [Real.dist_eq, abs_of_pos ha_pos'] using ha_ball
    have ha_a1 : a ≤ a₁ := ha_dist.le.trans (min_le_left _ _)
    obtain ⟨hsub0, hsub_sq⟩ := hbranch_sq ha_pos'.le ha_a1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsub0 ha_pos'.le)]
    have h1 : (c0 - adaptiveBranchContact p q a) / a ≤ C_branch * a := by
      calc
        (c0 - adaptiveBranchContact p q a) / a ≤ (C_branch * a ^ 2) / a :=
          div_le_div_of_nonneg_right hsub_sq ha_pos'.le
        _ = C_branch * a := by field_simp [ha_pos'.ne']
    have h2 : C_branch * a ≤ (C_branch + 1) * a := by nlinarith
    have h3 : (C_branch + 1) * a < ε := by
      have ha_lt := ha_dist.trans_le (min_le_right _ _)
      have h := mul_lt_mul_of_pos_left ha_lt (by linarith : 0 < C_branch + 1)
      have heq : (C_branch + 1) * (ε / (C_branch + 1)) = ε := by
        field_simp [(by linarith : C_branch + 1 ≠ 0)]
      linarith
    linarith
  have hs_tend : Tendsto (susceptibleBranch p) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_susceptibleBranch_zero hp).continuousAt.tendsto
    rw [susceptibleBranch_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hnum_tend : Tendsto
      (fun a : ℝ ↦ c0 * (1 - activityRatio q) -
        (1 - susceptibleBranch p a) * ((c0 - adaptiveBranchContact p q a) / a))
      (𝓝[>] 0) (𝓝 (c0 * (1 - activityRatio q))) := by
    have h1 : Tendsto (fun a : ℝ ↦ 1 - susceptibleBranch p a) (𝓝[>] 0) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hs_tend
    rw [sub_self] at h1
    have h2 : Tendsto
        (fun a : ℝ ↦ c0 * (1 - activityRatio q) -
          (1 - susceptibleBranch p a) * ((c0 - adaptiveBranchContact p q a) / a))
        (𝓝[>] 0) (𝓝 (c0 * (1 - activityRatio q) - 0 * 0)) :=
      tendsto_const_nhds.sub (h1.mul hred_div_tend)
    simpa using h2
  have hq_tend : Tendsto
      (fun a : ℝ ↦ (c0 * (1 - activityRatio q) -
          (1 - susceptibleBranch p a) * ((c0 - adaptiveBranchContact p q a) / a)) /
        meanContact q (susceptibleBranch p a) a (reformedBranch p a)
          (adaptiveBranchContact p q a))
      (𝓝[>] 0) (𝓝 ((c0 * (1 - activityRatio q)) / c0)) :=
    hnum_tend.div hmean_tend hc0_pos.ne'
  have hlim_eq : c0 * (1 - activityRatio q) / c0 = 1 - activityRatio q := by
    field_simp [hc0_pos.ne']
  rw [hlim_eq] at hq_tend
  refine Tendsto.congr' ?_ hq_tend
  filter_upwards [self_mem_nhdsWithin, hmean_tend.eventually_ne hc0_pos.ne'] with a ha hmean_ne
  have ha_ne : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
  set D := meanContact q (susceptibleBranch p a) a (reformedBranch p a)
    (adaptiveBranchContact p q a)
  rw [adaptiveBranchModifier_def, mixingFactor_def]
  change (c0 * (1 - activityRatio q) -
      (1 - susceptibleBranch p a) * ((c0 - adaptiveBranchContact p q a) / a)) / D =
    (adaptiveBranchContact p q a / D - 1) / a
  have hD_ne : D ≠ 0 := hmean_ne
  have hD_eq : D = susceptibleBranch p a * adaptiveBranchContact p q a +
      a * (activityRatio q * c0) + (1 - a - susceptibleBranch p a) * c0 := by
    dsimp [D]
    rw [meanContact_def, hca_eq, hcr_eq, show reformedBranch p a = 1 - a - susceptibleBranch p a
      from by rw [susceptibleBranch_def]; ring]
  field_simp [ha_ne, hD_ne]
  rw [hD_eq]
  ring

/-- General quotient branch slope at `a = 0`: for any modifier `M` with `M(a) = 1 + m₁ a + o(a)`
as `a → 0⁺`, `(R_cl(a) / M(a) - 1) / a → -(γ² / (2 μ² (μ + γ))) a_CCS(m₁)`. -/
lemma tendsto_quotientBranchCurve_deriv_zero {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {M : ℝ → ℝ} {m1 : ℝ}
    (hM_deriv : Tendsto (fun a : ℝ ↦ (M a - 1) / a) (𝓝[>] 0) (𝓝 m1)) :
    Tendsto
      (fun a : ℝ ↦ (classicalBranchCurve p a / M a - 1) / a)
      (𝓝[>] 0)
      (𝓝 (-(p.γ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ))) * adaptiveCCS_a p m1)) := by
  have haBar_pos : 0 < maxAddictedPrevalence p := maxAddictedPrevalence_pos hp
  have hmg_pos : 0 < p.μ + p.γ := add_pos hp.mu_pos hp.gamma_pos
  have hst_div : Tendsto (fun a : ℝ ↦ reformedBranch p a / a) (𝓝[>] 0) (𝓝 (p.γ / p.μ)) := by
    have hev : (fun a : ℝ ↦ reformedBranch p a / a) =ᶠ[𝓝[>] 0]
        fun a : ℝ ↦ p.γ / (p.φ * a + p.μ) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [reformedBranch_def]
      field_simp [(Set.mem_Ioi.mp ha).ne']
    refine Tendsto.congr' hev.symm ?_
    have hden : Tendsto (fun a : ℝ ↦ p.φ * a + p.μ) (𝓝[>] 0) (𝓝 (p.φ * 0 + p.μ)) :=
      (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
        continuous_id.continuousAt.tendsto)).add tendsto_const_nhds
    have hlim : p.γ / (p.φ * 0 + p.μ) = p.γ / p.μ := by ring
    rw [← hlim]
    exact tendsto_const_nhds.div hden (by simp [hp.mu_pos.ne'])
  have hst_zero : Tendsto (reformedBranch p) (𝓝[>] 0) (𝓝 0) := by
    have h := (hasDerivAt_reformedBranch_zero hp).continuousAt.tendsto
    rw [reformedBranch_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hs_one : Tendsto (susceptibleBranch p) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_susceptibleBranch_zero hp).continuousAt.tendsto
    rw [susceptibleBranch_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  set clSlope : ℝ :=
    ((p.ν * (p.μ + p.γ) + (p.μ + p.γ) - p.φ) * (p.γ / p.μ) + (p.μ + p.γ)) / (p.μ + p.γ)
  have hcl_deriv : Tendsto (fun a : ℝ ↦ (classicalBranchCurve p a - 1) / a)
      (𝓝[>] 0) (𝓝 clSlope) := by
    have hnum : Tendsto
        (fun a : ℝ ↦ (p.ν * (p.μ + p.γ) + (p.μ + p.γ) - p.φ) * (reformedBranch p a / a) +
          (p.μ + p.γ) - p.ν * p.φ * (reformedBranch p a * (reformedBranch p a / a)))
        (𝓝[>] 0)
        (𝓝 ((p.ν * (p.μ + p.γ) + (p.μ + p.γ) - p.φ) * (p.γ / p.μ) + (p.μ + p.γ) -
          p.ν * p.φ * (0 * (p.γ / p.μ)))) :=
      ((tendsto_const_nhds.mul hst_div).add tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (hst_zero.mul hst_div))
    have hden : Tendsto (fun a : ℝ ↦ (p.μ + p.γ) * susceptibleBranch p a)
        (𝓝[>] 0) (𝓝 ((p.μ + p.γ) * 1)) :=
      tendsto_const_nhds.mul hs_one
    have hq_tend : Tendsto
        (fun a : ℝ ↦ ((p.ν * (p.μ + p.γ) + (p.μ + p.γ) - p.φ) * (reformedBranch p a / a) +
            (p.μ + p.γ) - p.ν * p.φ * (reformedBranch p a * (reformedBranch p a / a))) /
          ((p.μ + p.γ) * susceptibleBranch p a))
        (𝓝[>] 0)
        (𝓝 (((p.ν * (p.μ + p.γ) + (p.μ + p.γ) - p.φ) * (p.γ / p.μ) + (p.μ + p.γ) -
            p.ν * p.φ * (0 * (p.γ / p.μ))) / ((p.μ + p.γ) * 1))) :=
      hnum.div hden (by simp [hmg_pos.ne'])
    have hlim_eq : ((p.ν * (p.μ + p.γ) + (p.μ + p.γ) - p.φ) * (p.γ / p.μ) + (p.μ + p.γ) -
        p.ν * p.φ * (0 * (p.γ / p.μ))) / ((p.μ + p.γ) * 1) = clSlope := by
      dsimp [clSlope]; ring
    rw [hlim_eq] at hq_tend
    refine Tendsto.congr' ?_ hq_tend
    filter_upwards [Ioo_mem_nhdsGT haBar_pos] with a ha
    have ha_ne : a ≠ 0 := ha.1.ne'
    have hs_ne : susceptibleBranch p a ≠ 0 := ((susceptibleBranch_pos_iff hp ha.1.le).mpr ha.2).ne'
    rw [classicalBranchCurve_def]
    have hst_eq : susceptibleBranch p a = 1 - a - reformedBranch p a := susceptibleBranch_def p a
    field_simp [ha_ne, hmg_pos.ne', hs_ne]
    rw [hst_eq]
    ring
  have hM_one : Tendsto M (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
    have h1 : Tendsto (fun a : ℝ ↦ 1 + a * ((M a - 1) / a))
        (𝓝[>] 0) (𝓝 (1 + 0 * m1)) :=
      tendsto_const_nhds.add (hid.mul hM_deriv)
    have hlim : (1 : ℝ) + 0 * m1 = 1 := by ring
    rw [hlim] at h1
    refine Tendsto.congr' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_ne : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
    field_simp [ha_ne]
    ring
  have hcomb : Tendsto
      (fun a : ℝ ↦ ((classicalBranchCurve p a - 1) / a - (M a - 1) / a) / M a)
      (𝓝[>] 0) (𝓝 ((clSlope - m1) / 1)) :=
    (hcl_deriv.sub hM_deriv).div hM_one one_ne_zero
  have hlim_ccs : (clSlope - m1) / 1 =
      -(p.γ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ))) * adaptiveCCS_a p m1 := by
    dsimp [clSlope]
    rw [adaptiveCCS_a_def, classicalCCS_a_def]
    have hμ : p.μ ≠ 0 := hp.mu_pos.ne'
    have hγ : p.γ ≠ 0 := hp.gamma_pos.ne'
    have hmg : p.μ + p.γ ≠ 0 := hmg_pos.ne'
    field_simp [hμ, hγ, hmg]
    ring
  rw [hlim_ccs] at hcomb
  refine Tendsto.congr' ?_ hcomb
  filter_upwards [self_mem_nhdsWithin, hM_one.eventually_ne one_ne_zero] with a ha hM0
  have ha_ne : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
  field_simp [ha_ne, hM0]
  ring

/-- **Right-hand derivative of the adaptive branch curve at `a = 0`**:
`lim_{a → 0⁺} (R_cl(a) / M(a) - 1) / a = -(γ² / (2 μ² (μ + γ))) a_CCS(1 - ρ)`. -/
theorem tendsto_adaptiveBranchCurve_deriv_zero {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    Tendsto
      (fun a : ℝ ↦
        (classicalBranchCurve p a / adaptiveBranchModifier p q a - 1) / a)
      (𝓝[>] 0)
      (𝓝 (-(p.γ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ))) *
        adaptiveCCS_a p (1 - activityRatio q))) :=
  tendsto_quotientBranchCurve_deriv_zero hp (tendsto_adaptiveBranchModifier_deriv_zero hp hq)

end Papers.arxiv_2607_00421

end
