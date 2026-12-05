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
public import Papers.arxiv_2607_00421.BranchSlopeCCS

import Mathlib.Topology.Algebra.Order.Field

/-!
# Uniform Sub-Threshold Branch Bounds Near $\mathcal{R}_0 = 1$

This module establishes the uniform-in-`R₀ ∈ (0, 1]` branch estimates supporting the
Castillo–Chavez–Song backward-bifurcation theorem (`exists_subthreshold_endemic_of_ccs_pos`) in
Subsection 5.4 (`\ref{subsec:ccs}`, Eq. `\eqref{eq:ccs}`) of Fabio Sanchez, *"When Self-Protection
Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. `uniform_branchContact_sub_sq`: `$O(a^2)$` branch contact-reduction bound uniform over
   `R₀ ∈ (0, 1]`.
2. `subthreshold_branchModifier_lower`: uniform lower envelope `M_low(a) ≤ M(a)` for `R₀ ∈ (0, 1]`
   matching the exact branch slope `m₁ = 1 - ρ` at `a = 0⁺`.
3. `subthreshold_secondDeriv_bound`: uniform Bellman second-derivative bound on `[c₀/2, c₀]` over
   `R₀ ∈ (0, 1]`.

## Main declarations

- `Papers.arxiv_2607_00421.uniform_branchContact_sub_sq`
- `Papers.arxiv_2607_00421.subthreshold_branchModifier_lower`
- `Papers.arxiv_2607_00421.subthreshold_secondDeriv_bound`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Subsection `\label{subsec:ccs}`, Eq. `\label{eq:ccs}`: uniform sub-threshold branch
    reduction, lower modifier envelope, and concavity estimates.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-- Uniform quadratic `$O(a^2)$` branch contact-reduction bound over `R₀ ∈ (0, 1]` with
`β = R₀ β_c`. -/
lemma uniform_branchContact_sub_sq {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ a₁ > 0, a₁ ≤ maxAddictedPrevalence p / 2 ∧ ∃ C_branch ≥ 0,
      ∀ {R0 a : ℝ}, 0 < R0 → R0 ≤ 1 → 0 ≤ a → a ≤ a₁ →
        0 ≤ staticSusceptibleContact q -
          adaptiveBranchContact { p with β := R0 * criticalBeta p } q a ∧
        staticSusceptibleContact q -
          adaptiveBranchContact { p with β := R0 * criticalBeta p } q a ≤
            C_branch * a ^ 2 := by
  have hbetaC_pos : 0 < criticalBeta p := criticalBeta_pos hp
  obtain ⟨a₁, ha1_pos, ha1_le, C_branch, hC_nn, h⟩ :=
    branchContact_sub_le_sq_of_le_beta hp hq hbetaC_pos
  refine ⟨a₁, ha1_pos, ha1_le, C_branch, hC_nn, fun {R0 a} hR0_pos hR0_le ha0 ha_le ↦ ?_⟩
  exact h (mul_pos hR0_pos hbetaC_pos) (mul_le_of_le_one_left hbetaC_pos.le hR0_le) ha0 ha_le

/-- Uniform lower envelope `M_low(a) ≤ M(a)` across `R₀ ∈ (0, 1]` with right-hand slope
`1 - activityRatio q` at `a = 0⁺`. -/
lemma subthreshold_branchModifier_lower {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible)
    {a₁ C_branch : ℝ} (ha1_pos : 0 < a₁) (ha1_le : a₁ ≤ maxAddictedPrevalence p / 2)
    (hC_nn : 0 ≤ C_branch)
    (hunif_red : ∀ {R0 a : ℝ}, 0 < R0 → R0 ≤ 1 → 0 ≤ a → a ≤ a₁ →
      0 ≤ staticSusceptibleContact q -
        adaptiveBranchContact { p with β := R0 * criticalBeta p } q a ∧
      staticSusceptibleContact q -
        adaptiveBranchContact { p with β := R0 * criticalBeta p } q a ≤
          C_branch * a ^ 2) :
    ∃ a₂ > 0, a₂ ≤ a₁ ∧ ∃ M_low : ℝ → ℝ,
      (∀ {a : ℝ}, 0 ≤ a → a ≤ a₂ → 0 < M_low a) ∧
      (∀ {R0 a : ℝ}, 0 < R0 → R0 ≤ 1 → 0 ≤ a → a ≤ a₂ →
        M_low a ≤ adaptiveBranchModifier { p with β := R0 * criticalBeta p } q a) ∧
      Tendsto (fun a : ℝ ↦ (M_low a - 1) / a) (𝓝[>] 0) (𝓝 (1 - activityRatio q)) := by
  set aBar := maxAddictedPrevalence p
  have haBar_pos : 0 < aBar := maxAddictedPrevalence_pos hp
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hca_pos : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  have hcr_nn : 0 ≤ staticReformedContact q := by rw [hcr_eq]; exact hc0_pos.le
  set a₂ : ℝ := min a₁ (Real.sqrt (c0 / (2 * (C_branch + 1))))
  have ha2_pos : 0 < a₂ :=
    lt_min ha1_pos (Real.sqrt_pos.mpr (div_pos hc0_pos (mul_pos two_pos (by linarith))))
  set M_low : ℝ → ℝ := fun a ↦
    (c0 - C_branch * a ^ 2) /
      meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0
  have hMlow_pos : ∀ {a : ℝ}, 0 ≤ a → a ≤ a₂ → 0 < M_low a := by
    intro a ha0 ha_le
    have ha_bar : a < aBar :=
      ha_le.trans_lt ((min_le_left _ _).trans_lt (ha1_le.trans_lt (half_lt_self haBar_pos)))
    have hs_pos : 0 < susceptibleBranch p a := (susceptibleBranch_pos_iff hp ha0).mpr ha_bar
    have hst_nn : 0 ≤ reformedBranch p a := reformedBranch_nonneg hp ha0
    have hC_lt : C_branch * a ^ 2 < c0 := by
      have h1 : C_branch * a ^ 2 ≤ (C_branch + 1) * a ^ 2 := by nlinarith [sq_nonneg a]
      have ha_sq : a ^ 2 ≤ c0 / (2 * (C_branch + 1)) := by
        have h4 : a ≤ Real.sqrt (c0 / (2 * (C_branch + 1))) := ha_le.trans (min_le_right _ _)
        have hsq := sq_le_sq' (by linarith) h4
        rwa [Real.sq_sqrt (div_pos hc0_pos (mul_pos two_pos (by linarith))).le] at hsq
      have ha_sq_lt : a ^ 2 < c0 / (C_branch + 1) := by
        have h5 : c0 / (2 * (C_branch + 1)) < c0 / (C_branch + 1) := by
          rw [div_lt_div_iff₀ (mul_pos two_pos (by linarith)) (by linarith)]
          nlinarith
        exact ha_sq.trans_lt h5
      have h2 : (C_branch + 1) * a ^ 2 < (C_branch + 1) * (c0 / (C_branch + 1)) :=
        mul_lt_mul_of_pos_left ha_sq_lt (by linarith)
      have heq : (C_branch + 1) * (c0 / (C_branch + 1)) = c0 := by
        field_simp [(by linarith : C_branch + 1 ≠ 0)]
      linarith
    have hmean_pos : 0 < meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0 := by
      rw [meanContact_def]
      linarith [mul_pos hs_pos hc0_pos, mul_nonneg ha0 hca_pos.le, mul_nonneg hst_nn hcr_nn]
    exact div_pos (by linarith) hmean_pos
  have hMlow_le : ∀ {R0 a : ℝ}, 0 < R0 → R0 ≤ 1 → 0 ≤ a → a ≤ a₂ →
      M_low a ≤ adaptiveBranchModifier { p with β := R0 * criticalBeta p } q a := by
    intro R0 a hR0_pos hR0_le ha0 ha_le
    set p_R : EpidemiologicalParams := { p with β := R0 * criticalBeta p }
    obtain ⟨_, hcs_sq⟩ := hunif_red hR0_pos hR0_le ha0 (ha_le.trans (min_le_left _ _))
    have ha_bar : a < aBar :=
      ha_le.trans_lt ((min_le_left _ _).trans_lt (ha1_le.trans_lt (half_lt_self haBar_pos)))
    have hs_pos : 0 < susceptibleBranch p a := (susceptibleBranch_pos_iff hp ha0).mpr ha_bar
    have hs_nn : 0 ≤ susceptibleBranch p a := hs_pos.le
    have hst_nn : 0 ≤ reformedBranch p a := reformedBranch_nonneg hp ha0
    have hsum : susceptibleBranch p a + a + reformedBranch p a = 1 := by
      rw [susceptibleBranch_def]; ring
    have hcs_le : adaptiveBranchContact p_R q a ≤ c0 :=
      (optimalContact_mem_Icc p_R hq hs_nn ha0 hst_nn hsum q.τ).2
    have hM_pos := hMlow_pos ha0 ha_le
    have hmean_pos : 0 < meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0 := by
      rw [meanContact_def]
      linarith [mul_pos hs_pos hc0_pos, mul_nonneg ha0 hca_pos.le, mul_nonneg hst_nn hcr_nn]
    have hc0_sub_pos : 0 < c0 - C_branch * a ^ 2 :=
      ((div_pos_iff.mp hM_pos).resolve_right (fun h ↦ by linarith [hmean_pos, h.2])).1
    have hcs_pos : 0 < adaptiveBranchContact p_R q a := by linarith
    have hmean_le : meanContact q (susceptibleBranch p a) a (reformedBranch p a)
          (adaptiveBranchContact p_R q a) ≤
        meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0 := by
      rw [meanContact_def, meanContact_def]
      gcongr
    have hmean_cs_pos : 0 < meanContact q (susceptibleBranch p a) a (reformedBranch p a)
        (adaptiveBranchContact p_R q a) := by
      rw [meanContact_def]
      linarith [mul_pos hs_pos hcs_pos, mul_nonneg ha0 hca_pos.le, mul_nonneg hst_nn hcr_nn]
    rw [adaptiveBranchModifier_def, mixingFactor_def]
    dsimp [M_low]
    have hs_pR : susceptibleBranch p_R a = susceptibleBranch p a := rfl
    have hst_pR : reformedBranch p_R a = reformedBranch p a := rfl
    rw [hs_pR, hst_pR]
    have h1 : c0 - C_branch * a ^ 2 ≤
        meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0 *
          (adaptiveBranchContact p_R q a /
            meanContact q (susceptibleBranch p a) a (reformedBranch p a)
              (adaptiveBranchContact p_R q a)) := by
      calc
        c0 - C_branch * a ^ 2 ≤ adaptiveBranchContact p_R q a := by linarith
        _ = meanContact q (susceptibleBranch p a) a (reformedBranch p a)
              (adaptiveBranchContact p_R q a) *
            (adaptiveBranchContact p_R q a /
              meanContact q (susceptibleBranch p a) a (reformedBranch p a)
                (adaptiveBranchContact p_R q a)) := by field_simp [hmean_cs_pos.ne']
        _ ≤ meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0 *
            (adaptiveBranchContact p_R q a /
              meanContact q (susceptibleBranch p a) a (reformedBranch p a)
                (adaptiveBranchContact p_R q a)) :=
            mul_le_mul_of_nonneg_right hmean_le (div_nonneg hcs_pos.le hmean_cs_pos.le)
    exact (div_le_iff₀' hmean_pos).mpr h1
  have hMlow_deriv : Tendsto (fun a : ℝ ↦ (M_low a - 1) / a)
      (𝓝[>] 0) (𝓝 (1 - activityRatio q)) := by
    have hca_eq : staticAddictedContact q = activityRatio q * c0 := by
      rw [staticAddictedContact_def, activityRatio_def, show c0 = q.bs / 2 from
        staticSusceptibleContact_def q]
      field_simp [hq.bs_pos.ne']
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
    have hmean_tend : Tendsto
        (fun a : ℝ ↦ meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0)
        (𝓝[>] 0) (𝓝 c0) := by
      have hlim : (1 : ℝ) * c0 + (0 : ℝ) * staticAddictedContact q +
          (0 : ℝ) * staticReformedContact q = c0 := by ring
      have ht : Tendsto
          (fun a : ℝ ↦ meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0)
          (𝓝[>] 0) (𝓝 (1 * c0 + 0 * staticAddictedContact q + 0 * staticReformedContact q)) := by
        simp_rw [meanContact_def]
        exact ((hs_tend.mul (tendsto_const_nhds (x := c0))).add
          (hid.mul (tendsto_const_nhds (x := staticAddictedContact q)))).add
          (hst_tend.mul (tendsto_const_nhds (x := staticReformedContact q)))
      rwa [hlim] at ht
    have hnum_tend : Tendsto (fun a : ℝ ↦ c0 * (1 - activityRatio q) - C_branch * a)
        (𝓝[>] 0) (𝓝 (c0 * (1 - activityRatio q) - C_branch * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)
    have hq_tend : Tendsto
        (fun a : ℝ ↦ (c0 * (1 - activityRatio q) - C_branch * a) /
          meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0)
        (𝓝[>] 0) (𝓝 ((c0 * (1 - activityRatio q) - C_branch * 0) / c0)) :=
      hnum_tend.div hmean_tend hc0_pos.ne'
    have hlim_eq : (c0 * (1 - activityRatio q) - C_branch * 0) / c0 = 1 - activityRatio q := by
      field_simp [hc0_pos.ne']
      ring
    rw [hlim_eq] at hq_tend
    refine Tendsto.congr' ?_ hq_tend
    filter_upwards [Ioo_mem_nhdsGT ha2_pos] with a ha
    have ha_ne : a ≠ 0 := ha.1.ne'
    set D := meanContact q (susceptibleBranch p a) a (reformedBranch p a) c0
    have hD_pos : 0 < D := by
      dsimp [D]
      rw [meanContact_def]
      have ha_bar : a < aBar :=
        ha.2.le.trans_lt ((min_le_left _ _).trans_lt (ha1_le.trans_lt (half_lt_self haBar_pos)))
      have hs_pos := (susceptibleBranch_pos_iff hp ha.1.le).mpr ha_bar
      linarith [mul_pos hs_pos hc0_pos, mul_nonneg ha.1.le hca_pos.le,
        mul_nonneg (reformedBranch_nonneg hp ha.1.le) hcr_nn]
    have hD_eq : D = susceptibleBranch p a * c0 + a * (activityRatio q * c0) +
        (1 - a - susceptibleBranch p a) * c0 := by
      dsimp [D]
      rw [meanContact_def, hca_eq, hcr_eq, show reformedBranch p a = 1 - a - susceptibleBranch p a
        from by rw [susceptibleBranch_def]; ring]
    dsimp [M_low]
    change (c0 * (1 - activityRatio q) - C_branch * a) / D = ((c0 - C_branch * a ^ 2) / D - 1) / a
    field_simp [ha_ne, hD_pos.ne']
    rw [hD_eq]
    ring
  exact ⟨a₂, ha2_pos, min_le_left _ _, M_low, hMlow_pos, hMlow_le, hMlow_deriv⟩

/-- Uniform second-derivative Bellman concavity bound across `R₀ ∈ (0, 1]` and `C ∈ [c₀/2, c₀]`. -/
lemma subthreshold_secondDeriv_bound {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {R0 aStar : ℝ}
    (hR0_pos : 0 < R0) (hR0_le : R0 ≤ 1)
    (haStar_le : aStar ≤ min (min (maxAddictedPrevalence p / 2)
      (1 / (2 * (1 + p.γ / p.μ))))
      (Real.sqrt (flowUtilityStrongConcavity q /
        (2 * (q.δ * susceptibleStaticUtility q / (1 - q.δ) + 1) *
          ((criticalBeta p * p.κ * (staticAddictedContact q +
              (p.γ / p.μ) * staticSusceptibleContact q)) ^ 2 /
            (staticSusceptibleContact q / 4) ^ 4 +
          2 * (criticalBeta p * p.κ * (staticAddictedContact q +
              (p.γ / p.μ) * staticSusceptibleContact q)) /
            (staticSusceptibleContact q / 4) ^ 3 + 1))))) :
    let p_R : EpidemiologicalParams := { p with β := R0 * criticalBeta p }
    ∀ a ∈ Set.Icc 0 aStar, ∀ k : ℕ,
      ∀ C ∈ Set.Icc (staticSusceptibleContact q / 2) (staticSusceptibleContact q),
        let s := susceptibleBranch p_R a
        let st := reformedBranch p_R a
        let K := q.δ * (susceptibleValue p_R q s a st k - addictedValue p_R q k)
        let Bc := p_R.β * reducingFn p_R st * a
        let Ac := a * staticAddictedContact q + st * staticReformedContact q
        let D := meanContact q s a st C
        K * ((Bc * Ac / D ^ 2) ^ 2 + 2 * s * (Bc * Ac) / D ^ 3) <
          flowUtilityStrongConcavity q := by
  intro p_R a ha k C hC
  dsimp only
  have hbetaC_pos : 0 < criticalBeta p := criticalBeta_pos hp
  have hpR : p_R.IsAdmissible := ⟨mul_pos hR0_pos hbetaC_pos, hp.2⟩
  have haBar_pos : 0 < maxAddictedPrevalence p := maxAddictedPrevalence_pos hp
  have hc0_pos : 0 < staticSusceptibleContact q := staticSusceptibleContact_pos hq
  have hca_pos : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hcr_eq : staticReformedContact q = staticSusceptibleContact q := staticReformedContact_eq hq
  have hslopeS_pos : 0 < 1 + p.γ / p.μ := by positivity [hp.gamma_pos, hp.mu_pos]
  set c0 := staticSusceptibleContact q
  set slopeS := 1 + p.γ / p.μ
  set A_coef := staticAddictedContact q + (p.γ / p.μ) * c0
  have hAcoef_nn : 0 ≤ A_coef :=
    add_nonneg hca_pos.le (mul_nonneg (div_nonneg hp.gamma_pos.le hp.mu_pos.le) hc0_pos.le)
  set M_pa2 := (criticalBeta p * p.κ * A_coef) ^ 2 / (c0 / 4) ^ 4 +
    2 * (criticalBeta p * p.κ * A_coef) / (c0 / 4) ^ 3
  have hMpa2_nn : 0 ≤ M_pa2 :=
    add_nonneg
      (div_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hc0_pos.le (by norm_num)) 4))
      (div_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg hbetaC_pos.le hp.kappa_pos.le) hAcoef_nn))
        (pow_nonneg (div_nonneg hc0_pos.le (by norm_num)) 3))
  set Kasymp := q.δ * susceptibleStaticUtility q / (1 - q.δ)
  have hKasymp_nn : 0 ≤ Kasymp :=
    div_nonneg (mul_nonneg hq.delta_pos.le (susceptibleStaticUtility_pos hq).le)
      (sub_pos.mpr hq.delta_lt_one).le
  have ha_le : a ≤ min (min (maxAddictedPrevalence p / 2) (1 / (2 * slopeS)))
      (Real.sqrt (flowUtilityStrongConcavity q / (2 * (Kasymp + 1) * (M_pa2 + 1)))) :=
    ha.2.trans haStar_le
  have ha_bar : a ≤ maxAddictedPrevalence p :=
    ha_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (half_le_self haBar_pos.le)))
  have hs_le1 : susceptibleBranch p a ≤ 1 := by
    rw [susceptibleBranch_def]
    linarith only [ha.1, reformedBranch_nonneg hp ha.1]
  have hs_ge : 1 / 2 ≤ susceptibleBranch p a := by
    have hst_le : reformedBranch p a ≤ (p.γ / p.μ) * a := reformedBranch_le_linear hp ha.1
    have ha_sle : a ≤ 1 / (2 * slopeS) :=
      ha_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hprod : slopeS * a ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left ha_sle hslopeS_pos.le
      have heq : slopeS * (1 / (2 * slopeS)) = 1 / 2 := by field_simp [hslopeS_pos.ne']
      linarith only [h, heq]
    dsimp [slopeS] at hprod
    rw [susceptibleBranch_def]
    linarith only [hst_le, hprod]
  have hs_nn : 0 ≤ susceptibleBranch p a := by linarith only [hs_ge]
  have hD_ge : c0 / 4 ≤ meanContact q (susceptibleBranch p a) a (reformedBranch p a) C := by
    rw [meanContact_def]
    have h1 : c0 / 4 ≤ susceptibleBranch p a * C := by
      calc
        c0 / 4 = (1 / 2) * (c0 / 2) := by ring
        _ ≤ susceptibleBranch p a * C :=
            mul_le_mul hs_ge hC.1 (div_nonneg hc0_pos.le (by norm_num)) hs_nn
    have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha.1 hca_pos.le
    have h3 : 0 ≤ reformedBranch p a * staticReformedContact q :=
      mul_nonneg (reformedBranch_nonneg hp ha.1) (by rw [hcr_eq]; exact hc0_pos.le)
    linarith only [h1, h2, h3]
  have hc04_pos : 0 < c0 / 4 := div_pos hc0_pos (by norm_num)
  have hD_pos : 0 < meanContact q (susceptibleBranch p a) a (reformedBranch p a) C :=
    hc04_pos.trans_le hD_ge
  set Bc := p_R.β * reducingFn p_R (reformedBranch p a) * a
  set Ac := a * staticAddictedContact q + reformedBranch p a * staticReformedContact q
  have hBc_nn : 0 ≤ Bc :=
    mul_nonneg (mul_nonneg hpR.beta_pos.le (reducingFn_pos hpR (reformedBranch_nonneg hp ha.1)).le)
      ha.1
  have hAc_nn : 0 ≤ Ac :=
    add_nonneg (mul_nonneg ha.1 hca_pos.le)
      (mul_nonneg (reformedBranch_nonneg hp ha.1) (by rw [hcr_eq]; exact hc0_pos.le))
  have hBc_le : Bc ≤ criticalBeta p * p.κ * a := by
    have hg_le : reducingFn p_R (reformedBranch p a) ≤ p.κ :=
      reducingFn_le_kappa hpR (reformedBranch_nonneg hp ha.1)
    have hβ_le : p_R.β ≤ criticalBeta p := mul_le_of_le_one_left hbetaC_pos.le hR0_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul hβ_le hg_le
      (reducingFn_pos hpR (reformedBranch_nonneg hp ha.1)).le hbetaC_pos.le) ha.1
  have hAc_le : Ac ≤ A_coef * a := by
    have hst_le : reformedBranch p a ≤ (p.γ / p.μ) * a := reformedBranch_le_linear hp ha.1
    dsimp [Ac, A_coef]
    rw [hcr_eq]
    have h1 : reformedBranch p a * c0 ≤ ((p.γ / p.μ) * a) * c0 :=
      mul_le_mul_of_nonneg_right hst_le hc0_pos.le
    linarith only [h1]
  have ha_le1 : a ≤ 1 := ha_bar.trans (maxAddictedPrevalence_lt_one hp).le
  have hBcAc_le : Bc * Ac ≤ (criticalBeta p * p.κ * A_coef) * a ^ 2 := by
    have h1 : Bc * Ac ≤ (criticalBeta p * p.κ * a) * (A_coef * a) :=
      mul_le_mul hBc_le hAc_le hAc_nn (mul_nonneg (mul_nonneg hbetaC_pos.le hp.kappa_pos.le) ha.1)
    exact h1.trans_eq (by ring)
  have hD_sq := sq_le_sq' (by linarith only [hc04_pos, hD_ge]) hD_ge
  have hD_cube : (c0 / 4) ^ 3 ≤
      meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 3 :=
    pow_le_pow_left₀ hc04_pos.le hD_ge 3
  have ht1 : (Bc * Ac / meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 2) ^ 2 ≤
      (criticalBeta p * p.κ * A_coef) ^ 2 / (c0 / 4) ^ 4 * a ^ 2 := by
    have h1 : Bc * Ac / meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 2 ≤
        (criticalBeta p * p.κ * A_coef) * a ^ 2 / (c0 / 4) ^ 2 :=
      div_le_div₀
        (mul_nonneg (mul_nonneg (mul_nonneg hbetaC_pos.le hp.kappa_pos.le) hAcoef_nn) (sq_nonneg a))
        hBcAc_le (sq_pos_of_pos hc04_pos) hD_sq
    have h_nn : 0 ≤ Bc * Ac / meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 2 :=
      div_nonneg (mul_nonneg hBc_nn hAc_nn) (sq_nonneg _)
    have h2 : (Bc * Ac / meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 2) ^ 2 ≤
        ((criticalBeta p * p.κ * A_coef) * a ^ 2 / (c0 / 4) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h_nn h1 2
    have ha4_le2 : a ^ 4 ≤ a ^ 2 := by
      have ha2_le1 : a ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha_le1
      calc
        a ^ 4 = a ^ 2 * a ^ 2 := by ring
        _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right ha2_le1 (sq_nonneg a)
        _ = a ^ 2 := one_mul _
    have hcoef_nn : 0 ≤ (criticalBeta p * p.κ * A_coef) ^ 2 / (c0 / 4) ^ 4 :=
      div_nonneg (sq_nonneg _) (pow_nonneg hc04_pos.le 4)
    have h3 : (criticalBeta p * p.κ * A_coef) ^ 2 / (c0 / 4) ^ 4 * a ^ 4 ≤
        (criticalBeta p * p.κ * A_coef) ^ 2 / (c0 / 4) ^ 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_left ha4_le2 hcoef_nn
    exact h2.trans ((le_of_eq (by ring)).trans h3)
  have ht2 : 2 * susceptibleBranch p a * (Bc * Ac) /
      meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 3 ≤
      2 * (criticalBeta p * p.κ * A_coef) / (c0 / 4) ^ 3 * a ^ 2 := by
    have hnum : 2 * susceptibleBranch p a * (Bc * Ac) ≤
        2 * ((criticalBeta p * p.κ * A_coef) * a ^ 2) :=
      mul_le_mul (by linarith only [hs_le1]) hBcAc_le (mul_nonneg hBc_nn hAc_nn) zero_le_two
    have hrhs_nn : 0 ≤ 2 * ((criticalBeta p * p.κ * A_coef) * a ^ 2) :=
      mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (mul_nonneg hbetaC_pos.le hp.kappa_pos.le) hAcoef_nn)
          (sq_nonneg a))
    have hdiv := div_le_div₀ hrhs_nn hnum (pow_pos hc04_pos 3) hD_cube
    exact hdiv.trans_eq (by ring)
  have hbr_le : (Bc * Ac / meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 2) ^ 2 +
      2 * susceptibleBranch p a * (Bc * Ac) /
        meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 3 ≤
      M_pa2 * a ^ 2 :=
    (add_le_add ht1 ht2).trans_eq (by dsimp [M_pa2]; ring)
  have hK_le : q.δ * (susceptibleValue p_R q (susceptibleBranch p_R a) a
      (reformedBranch p_R a) k - addictedValue p_R q k) ≤ Kasymp := by
    have hsum : susceptibleBranch p_R a + a + reformedBranch p_R a = 1 := by
      rw [susceptibleBranch_def]; ring
    have hvs_le := susceptibleValue_le hpR hq
      ((susceptibleBranch_nonneg_iff hpR ha.1).mpr ha_bar) ha.1
      (reformedBranch_nonneg hpR ha.1) hsum k
    have hva_nn : 0 ≤ addictedValue p_R q k := addictedValue_nonneg hpR hq k
    have h1d_pos : 0 < 1 - q.δ := sub_pos.mpr hq.delta_lt_one
    have hgeom_le : (1 - q.δ ^ k) / (1 - q.δ) ≤ 1 / (1 - q.δ) :=
      div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hq.delta_pos.le k)) h1d_pos.le
    have hus_pos := susceptibleStaticUtility_pos hq
    have hdiff_le : susceptibleValue p_R q (susceptibleBranch p_R a) a
        (reformedBranch p_R a) k - addictedValue p_R q k ≤
        susceptibleStaticUtility q / (1 - q.δ) := by
      calc
        susceptibleValue p_R q (susceptibleBranch p_R a) a
            (reformedBranch p_R a) k - addictedValue p_R q k
            ≤ susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) - 0 :=
              sub_le_sub hvs_le hva_nn
        _ ≤ susceptibleStaticUtility q * (1 / (1 - q.δ)) := by
              rw [sub_zero]
              exact mul_le_mul_of_nonneg_left hgeom_le hus_pos.le
        _ = susceptibleStaticUtility q / (1 - q.δ) := by ring
    calc
      q.δ * (susceptibleValue p_R q (susceptibleBranch p_R a) a
          (reformedBranch p_R a) k - addictedValue p_R q k)
          ≤ q.δ * (susceptibleStaticUtility q / (1 - q.δ)) :=
            mul_le_mul_of_nonneg_left hdiff_le hq.delta_pos.le
      _ = Kasymp := by dsimp [Kasymp]; ring
  have ha_sq_le :
      a ^ 2 ≤ flowUtilityStrongConcavity q / (2 * (Kasymp + 1) * (M_pa2 + 1)) := by
    have h1 : a ≤ Real.sqrt (flowUtilityStrongConcavity q / (2 * (Kasymp + 1) * (M_pa2 + 1))) :=
      ha_le.trans (min_le_right _ _)
    have hsq := pow_le_pow_left₀ ha.1 h1 2
    have hden_pos : 0 < 2 * (Kasymp + 1) * (M_pa2 + 1) :=
      mul_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos hKasymp_nn one_pos))
        (add_pos_of_nonneg_of_pos hMpa2_nn one_pos)
    rwa [Real.sq_sqrt (div_pos (flowUtilityStrongConcavity_pos hq) hden_pos).le] at hsq
  have hbr_nn : 0 ≤ (Bc * Ac / meanContact q (susceptibleBranch p a) a
      (reformedBranch p a) C ^ 2) ^ 2 +
      2 * susceptibleBranch p a * (Bc * Ac) /
        meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 3 :=
    add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hs_nn)
      (mul_nonneg hBc_nn hAc_nn)) (pow_nonneg hD_pos.le 3))
  calc
    q.δ * (susceptibleValue p_R q (susceptibleBranch p_R a) a (reformedBranch p_R a) k -
        addictedValue p_R q k) *
      ((Bc * Ac / meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 2) ^ 2 +
        2 * susceptibleBranch p a * (Bc * Ac) /
          meanContact q (susceptibleBranch p a) a (reformedBranch p a) C ^ 3)
        ≤ Kasymp * (M_pa2 * a ^ 2) := mul_le_mul hK_le hbr_le hbr_nn hKasymp_nn
    _ ≤ (Kasymp + 1) * ((M_pa2 + 1) * a ^ 2) := by
        have hM1_ge : M_pa2 * a ^ 2 ≤ (M_pa2 + 1) * a ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg a)
        have hM1_nn : 0 ≤ (M_pa2 + 1) * a ^ 2 :=
          mul_nonneg (add_nonneg hMpa2_nn zero_le_one) (sq_nonneg a)
        exact (mul_le_mul_of_nonneg_left hM1_ge hKasymp_nn).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM1_nn)
    _ ≤ (Kasymp + 1) * ((M_pa2 + 1) *
          (flowUtilityStrongConcavity q / (2 * (Kasymp + 1) * (M_pa2 + 1)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ha_sq_le (add_nonneg hMpa2_nn zero_le_one))
          (add_nonneg hKasymp_nn zero_le_one)
    _ = flowUtilityStrongConcavity q / 2 := by
        have hK1 : Kasymp + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hKasymp_nn one_pos).ne'
        have hM1 : M_pa2 + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hMpa2_nn one_pos).ne'
        field_simp [hK1, hM1]
    _ < flowUtilityStrongConcavity q := half_lt_self (flowUtilityStrongConcavity_pos hq)

end Papers.arxiv_2607_00421

end
