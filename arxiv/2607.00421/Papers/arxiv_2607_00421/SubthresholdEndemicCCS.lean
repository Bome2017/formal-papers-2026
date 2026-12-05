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
public import Papers.arxiv_2607_00421.ThresholdStability
public import Papers.arxiv_2607_00421.BifurcationComparison
public import Papers.arxiv_2607_00421.CenterManifoldExpansion
public import Papers.arxiv_2607_00421.BranchSlopeCCS
public import Papers.arxiv_2607_00421.BranchContinuityCCS
public import Papers.arxiv_2607_00421.SubthresholdBranchBounds

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sub-Threshold Endemic Equilibria from the Castillo–Chavez–Song Criterion

This module completes Subsection 5.4 (`\ref{subsec:ccs}`, Eq. `\eqref{eq:ccs}`) of Fabio Sanchez,
*"When Self-Protection Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an
Addiction Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. `adaptiveVectorField_branchState_eq_zero`: every point `(s*(a), a, s̃*(a))` on the slow
   manifold satisfying `classicalBranchCurve p a / adaptiveBranchModifier p q a = basicReprodNum p`
   is a genuine equilibrium of the full 3D coupled adaptive SAR ODE vector field.
2. `exists_subthreshold_endemic_of_ccs_pos`: whenever the adaptive Castillo–Chavez–Song
   coefficient `a_CCS(1 - ρ) > 0`, there exists `R_low < 1` such that for every `R₀ ∈ (R_low, 1)`,
   the adaptive SAR ODE with `basicReprodNum = R₀ < 1` admits a genuine interior sub-threshold
   endemic equilibrium in `simplex3`.
3. `ccs_backward_shift_witness`: concrete admissible non-vacuity witness with classical forward
   bifurcation (`a_cl = -1 < 0`) turned into adaptive backward bifurcation (`a_CCS = 2 > 0`).

## Main declarations

- `Papers.arxiv_2607_00421.adaptiveVectorField_branchState_eq_zero`
- `Papers.arxiv_2607_00421.exists_subthreshold_endemic_of_ccs_pos`
- `Papers.arxiv_2607_00421.ccs_backward_shift_witness`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Subsection `\label{subsec:ccs}`, Eq. `\label{eq:ccs}`: backward bifurcation and existence of
    sub-threshold endemic equilibria when `a_{\mathrm{CCS}} > 0`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-- Any point `(s*(a), a, s̃*(a))` on the slow manifold (`a ∈ (0, ā)`) where the adaptive
bifurcation curve equals `R₀` (`classicalBranchCurve p a / adaptiveBranchModifier p q a = R₀`) is
a genuine stationary equilibrium of the full 3D adaptive SAR ODE vector field. -/
theorem adaptiveVectorField_branchState_eq_zero {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams}
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hM : adaptiveBranchModifier p q a ≠ 0)
    (hcurve : classicalBranchCurve p a / adaptiveBranchModifier p q a = basicReprodNum p) :
    adaptiveVectorField p q !₂[susceptibleBranch p a, a, reformedBranch p a] = 0 := by
  set s := susceptibleBranch p a
  set st := reformedBranch p a
  set x : EuclideanSpace ℝ (Fin 3) := !₂[s, a, st]
  have hs_nn : 0 ≤ s := (susceptibleBranch_nonneg_iff hp ha.1.le).mpr ha.2.le
  have hst_nn : 0 ≤ st := reformedBranch_nonneg hp ha.1.le
  have hx_sum : x 0 + x 1 + x 2 = 1 := by
    change s + a + st = 1
    dsimp [s, st]
    rw [susceptibleBranch_def]
    ring
  have hrate : adaptiveEffectiveRate p q x =
      p.β * reducingFn p st * adaptiveBranchModifier p q a := by
    rw [adaptiveEffectiveRate_def]
    change p.β * reducingFn p (max st 0) *
      mixingFactor q (optimalContact p q (max s 0) (max a 0) (max st 0) q.τ)
        (max s 0) (max a 0) (max st 0) =
      p.β * reducingFn p st * adaptiveBranchModifier p q a
    rw [max_eq_left hs_nn, max_eq_left ha.1.le, max_eq_left hst_nn,
      adaptiveBranchModifier_def, adaptiveBranchContact_def]
  have hbal : p.β * reducingFn p st * adaptiveBranchModifier p q a * s + p.φ * st =
      p.μ + p.γ :=
    (endemicBalance_iff hp ha hM).mpr hcurve.symm
  have h2 : adaptiveVectorField p q x 2 = 0 := by
    rw [adaptiveVectorField_two]
    change p.γ * a - p.φ * st * a - p.μ * st = 0
    have hden : p.φ * a + p.μ ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha.1.le) hp.mu_pos).ne'
    dsimp [st]
    rw [reformedBranch_def]
    have hnum : p.γ * a - p.φ * (p.γ * a / (p.φ * a + p.μ)) * a -
        p.μ * (p.γ * a / (p.φ * a + p.μ)) =
        p.γ * a - (p.φ * a + p.μ) * (p.γ * a / (p.φ * a + p.μ)) := by ring
    rw [hnum, mul_div_cancel₀ _ hden, sub_self]
  have h1 : adaptiveVectorField p q x 1 = 0 := by
    rw [adaptiveVectorField_one, hrate]
    change (p.β * reducingFn p st * adaptiveBranchModifier p q a) * a * s +
      p.φ * st * a - (p.μ + p.γ) * a = 0
    linear_combination a * hbal
  have h0 : adaptiveVectorField p q x 0 = 0 := by
    have hsum := adaptiveVectorField_coord_sum p q x
    rw [hx_sum, sub_self, mul_zero, h1, h2, add_zero, add_zero] at hsum
    exact hsum
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma continuousOn_subthresholdBranchCurve {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ a₃ > 0, a₃ ≤ maxAddictedPrevalence p / 2 ∧
      ∀ {R0 aStar : ℝ}, 0 < R0 → R0 ≤ 1 → 0 < aStar → aStar ≤ a₃ →
        ContinuousOn
          (fun a ↦ classicalBranchCurve { p with β := R0 * criticalBeta p } a /
            adaptiveBranchModifier { p with β := R0 * criticalBeta p } q a)
          (Set.Ioc 0 aStar) := by
  set betaC := criticalBeta p
  have hbetaC_pos : 0 < betaC := criticalBeta_pos hp
  set pMax : EpidemiologicalParams := { p with β := betaC }
  have hpMax : pMax.IsAdmissible := ⟨hbetaC_pos, hp.2⟩
  set aBar := maxAddictedPrevalence p
  have haBar_pos : 0 < aBar := maxAddictedPrevalence_pos hp
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hca_pos : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hcr_eq : staticReformedContact q = c0 := staticReformedContact_eq hq
  set slopeS : ℝ := 1 + p.γ / p.μ
  have hslopeS_pos : 0 < slopeS := by positivity [hp.gamma_pos, hp.mu_pos]
  set A_coef : ℝ := staticAddictedContact q + (p.γ / p.μ) * c0
  have hAcoef_nn : 0 ≤ A_coef :=
    add_nonneg hca_pos.le (mul_nonneg (div_nonneg hp.gamma_pos.le hp.mu_pos.le) hc0_pos.le)
  set M_pa2 : ℝ := (betaC * p.κ * A_coef) ^ 2 / (c0 / 4) ^ 4 +
    2 * (betaC * p.κ * A_coef) / (c0 / 4) ^ 3
  have hMpa2_nn : 0 ≤ M_pa2 :=
    add_nonneg
      (div_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hc0_pos.le (by norm_num)) 4))
      (div_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg hbetaC_pos.le hp.kappa_pos.le) hAcoef_nn))
        (pow_nonneg (div_nonneg hc0_pos.le (by norm_num)) 3))
  set Kasymp : ℝ := q.δ * susceptibleStaticUtility q / (1 - q.δ)
  have hKasymp_nn : 0 ≤ Kasymp :=
    div_nonneg (mul_nonneg hq.delta_pos.le (susceptibleStaticUtility_pos hq).le)
      (sub_pos.mpr hq.delta_lt_one).le
  set a3_conc : ℝ := min (min (aBar / 2) (1 / (2 * slopeS)))
    (Real.sqrt (flowUtilityStrongConcavity q / (2 * (Kasymp + 1) * (M_pa2 + 1))))
  have ha3c_pos : 0 < a3_conc :=
    lt_min (lt_min (half_pos haBar_pos) (div_pos one_pos (mul_pos two_pos hslopeS_pos)))
      (Real.sqrt_pos.mpr (div_pos (flowUtilityStrongConcavity_pos hq)
        (mul_pos (mul_pos two_pos (by linarith)) (by linarith))))
  set a₃ : ℝ := min a3_conc (contactLowerBoundThreshold pMax q / 2)
  have ha3_pos : 0 < a₃ := lt_min ha3c_pos (half_pos (contactLowerBoundThreshold_pos hpMax hq))
  refine ⟨a₃, ha3_pos, (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
    fun {R0 aStar} hR0_pos hR0_le haStar_pos haStar_le ↦ ?_⟩
  set p_R : EpidemiologicalParams := { p with β := R0 * betaC }
  have hpR : p_R.IsAdmissible := ⟨mul_pos hR0_pos hbetaC_pos, hp.2⟩
  have haStar_bar : aStar < maxAddictedPrevalence p_R :=
    (haStar_le.trans (min_le_left _ _)).trans_lt
      ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self haBar_pos)))
  have hbound := subthreshold_secondDeriv_bound hp hq hR0_pos hR0_le
    (haStar_le.trans (min_le_left _ _))
  have hdom : ∀ a ∈ Set.Icc 0 aStar, ∀ k : ℕ, ∀ C ∈ Set.Icc 0 (c0 / 2),
      bellmanObj p_R q (susceptibleBranch p_R a) a (reformedBranch p_R a)
        (susceptibleValue p_R q (susceptibleBranch p_R a) a (reformedBranch p_R a) k)
        (addictedValue p_R q k) C <
      bellmanObj p_R q (susceptibleBranch p_R a) a (reformedBranch p_R a)
        (susceptibleValue p_R q (susceptibleBranch p_R a) a (reformedBranch p_R a) k)
        (addictedValue p_R q k) c0 := by
    intro a ha k C hC
    set s := susceptibleBranch p_R a
    set st := reformedBranch p_R a
    set vS := susceptibleValue p_R q s a st k
    set vA := addictedValue p_R q k
    have hs_ge : 1 / 2 ≤ s := by
      have hst_le : reformedBranch p a ≤ (p.γ / p.μ) * a := reformedBranch_le_linear hp ha.1
      have ha_sle : a ≤ 1 / (2 * slopeS) :=
        (ha.2.trans (haStar_le.trans (min_le_left _ _))).trans
          ((min_le_left _ _).trans (min_le_right _ _))
      have hprod : slopeS * a ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_left ha_sle hslopeS_pos.le
        have heq : slopeS * (1 / (2 * slopeS)) = 1 / 2 := by field_simp [hslopeS_pos.ne']
        linarith
      dsimp [s, slopeS] at *
      rw [susceptibleBranch_beta_indep, susceptibleBranch_def]
      change 1 / 2 ≤ 1 - a - reformedBranch p a
      nlinarith
    have hs_pos : 0 < s := by linarith
    have hst_nn : 0 ≤ st := reformedBranch_nonneg hpR ha.1
    set K := q.δ * (vS - vA)
    have hK_nn : 0 ≤ K := mul_nonneg hq.delta_pos.le
      (sub_nonneg.mpr (addictedValue_le_susceptibleValue_of_s_pos hpR hq hs_pos ha.1 hst_nn k))
    have hK_le : K ≤ asymptoticValueDiffBound q :=
      delta_mul_valueDiff_le_asymptotic hpR hq hs_pos ha.1 hst_nn k
    have hpa_C := addictionProb_nonneg hpR hq hC.1 hs_pos.le ha.1 hst_nn
    have hlam_c0 : forceOfAddiction p_R q c0 s a st ≤ 2 * p_R.β * p_R.κ * a := by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p_R hq c0 s a st, mixingFactor_def]
      have hmean_ge : c0 / 2 ≤ meanContact q s a st c0 := by
        rw [meanContact_def]
        have h1 : c0 / 2 ≤ s * c0 := by nlinarith
        have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha.1 hca_pos.le
        have h3 : 0 ≤ st * staticReformedContact q :=
          mul_nonneg hst_nn (by rw [hcr_eq]; exact hc0_pos.le)
        linarith
      have hdiv_le : c0 / meanContact q s a st c0 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hg_le := reducingFn_le_kappa hpR hst_nn
      have hpa_nn : 0 ≤ p_R.β * reducingFn p_R st * a :=
        mul_nonneg (mul_nonneg hpR.beta_pos.le (reducingFn_pos hpR hst_nn).le) ha.1
      calc
        p_R.β * reducingFn p_R st * a * (c0 / meanContact q s a st c0)
            ≤ p_R.β * reducingFn p_R st * a * 2 := mul_le_mul_of_nonneg_left hdiv_le hpa_nn
        _ = 2 * p_R.β * reducingFn p_R st * a := by ring
        _ ≤ 2 * p_R.β * p_R.κ * a :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_le (mul_nonneg two_pos.le hpR.beta_pos.le)) ha.1
    have hpa_c0 : addictionProb p_R q c0 s a st ≤ 2 * p_R.β * p_R.κ * a := by
      rw [addictionProb_def]
      linarith [Real.one_sub_le_exp_neg (forceOfAddiction p_R q c0 s a st)]
    have hu_gap := flowUtility_quadratic_gap hq 0 hC.1 (hC.2.trans (half_le_self hc0_pos.le))
    have hsq_ge : (c0 / 2) ^ 2 ≤ (c0 - C) ^ 2 := sq_le_sq' (by linarith [hC.2]) (by linarith [hC.2])
    have hku_pos := flowUtilityStrongConcavity_pos hq
    have hu_lower : flowUtilityStrongConcavity q / 2 * (c0 / 2) ^ 2 ≤
        flowUtility q.bs 0 q.γu c0 - flowUtility q.bs 0 q.γu C := by
      nlinarith
    have hKpa : K * (addictionProb p_R q c0 s a st - addictionProb p_R q C s a st) ≤
        asymptoticValueDiffBound q * (2 * p_R.β * p_R.κ * a) :=
      (mul_le_mul_of_nonneg_left (by linarith) hK_nn).trans
        (mul_le_mul_of_nonneg_right hK_le
          (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hpR.beta_pos.le) hpR.kappa_pos.le) ha.1))
    have ha_lt_th : a < contactLowerBoundThreshold p_R q := by
      have ha_lt_max : a < contactLowerBoundThreshold pMax q :=
        (ha.2.trans (haStar_le.trans (min_le_right _ _))).trans_lt
          (half_lt_self (contactLowerBoundThreshold_pos hpMax hq))
      have hth_le : contactLowerBoundThreshold pMax q ≤ contactLowerBoundThreshold p_R q := by
        rw [contactLowerBoundThreshold_def, contactLowerBoundThreshold_def]
        have hnum : 0 ≤ flowUtilityStrongConcavity q * (staticSusceptibleContact q) ^ 2 :=
          mul_nonneg hku_pos.le (sq_nonneg _)
        have hden1 : 0 < 16 * asymptoticValueDiffBound q * p_R.β * p_R.κ := by
          have hv : 0 < asymptoticValueDiffBound q := asymptoticValueDiffBound_pos hq
          have hk := hp.kappa_pos
          have hb := hpR.beta_pos
          positivity
        have hden2 : 16 * asymptoticValueDiffBound q * p_R.β * p_R.κ ≤
            16 * asymptoticValueDiffBound q * pMax.β * pMax.κ := by
          have hv := (asymptoticValueDiffBound_pos hq).le
          have hk := hp.kappa_pos.le
          have hβ : p_R.β ≤ pMax.β := by change R0 * betaC ≤ betaC; nlinarith
          gcongr
        exact div_le_div_of_nonneg_left hnum hden1 hden2
      exact ha_lt_max.trans_le hth_le
    have hbound_lt : asymptoticValueDiffBound q * (2 * p_R.β * p_R.κ * a) <
        flowUtilityStrongConcavity q / 2 * (c0 / 2) ^ 2 := by
      have hKinf := asymptoticValueDiffBound_pos hq
      have hcoef : 0 < asymptoticValueDiffBound q * (2 * p_R.β * p_R.κ) :=
        mul_pos hKinf (mul_pos (mul_pos two_pos hpR.beta_pos) hpR.kappa_pos)
      have hmult : asymptoticValueDiffBound q * (2 * p_R.β * p_R.κ * a) <
          asymptoticValueDiffBound q * (2 * p_R.β * p_R.κ * contactLowerBoundThreshold p_R q) := by
        have h := mul_lt_mul_of_pos_left ha_lt_th hcoef
        linarith
      have heq : asymptoticValueDiffBound q *
          (2 * p_R.β * p_R.κ * contactLowerBoundThreshold p_R q) =
          flowUtilityStrongConcavity q / 2 * (c0 / 2) ^ 2 := by
        rw [contactLowerBoundThreshold_def]
        have h1 : asymptoticValueDiffBound q ≠ 0 := hKinf.ne'
        have h2 : p_R.β ≠ 0 := hpR.beta_pos.ne'
        have h3 : p_R.κ ≠ 0 := hpR.kappa_pos.ne'
        field_simp [h1, h2, h3]
        ring
      linarith
    rw [bellmanObj_eq_sub, bellmanObj_eq_sub]
    change flowUtility q.bs 0 q.γu C + q.δ * vS - K * addictionProb p_R q C s a st <
      flowUtility q.bs 0 q.γu c0 + q.δ * vS - K * addictionProb p_R q c0 s a st
    linarith
  exact (continuousOn_branchOptimalContact_of_secondDeriv hpR hq haStar_bar
    (half_pos hc0_pos) (half_lt_self hc0_pos) hdom hbound).2.2

/-- **Castillo–Chavez–Song backward-bifurcation existence theorem**: whenever
`a_CCS(1 - ρ) > 0`, there exists a left threshold `R_low < 1` such that for every
`R₀ ∈ (R_low, 1)`, the full coupled adaptive SAR ODE with transmission rate `β = R₀ β_c`
(`basicReprodNum = R₀ < 1`) admits a genuine interior endemic equilibrium
`(s*(a*), a*, s̃*(a*)) ∈ simplex3` (`a* ∈ (0, ā)`) satisfying `adaptiveVectorField = 0`. -/
theorem exists_subthreshold_endemic_of_ccs_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    (hccs : 0 < adaptiveCCS_a p (1 - activityRatio q)) :
    ∃ R_low < 1, ∀ R0 ∈ Set.Ioo R_low 1,
      let p_R : EpidemiologicalParams := { p with β := R0 * criticalBeta p }
      ∃ aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p_R),
        basicReprodNum p_R = R0 ∧
        !₂[susceptibleBranch p_R aStar, aStar, reformedBranch p_R aStar] ∈ simplex3 ∧
        adaptiveVectorField p_R q
          !₂[susceptibleBranch p_R aStar, aStar, reformedBranch p_R aStar] = 0 := by
  obtain ⟨a₁, ha1_pos, ha1_le, C_branch, hC_nn, hunif_red⟩ :=
    uniform_branchContact_sub_sq hp hq
  obtain ⟨a₂, ha2_pos, _, M_low, hMlow_pos, hMlow_le, hMlow_deriv⟩ :=
    subthreshold_branchModifier_lower hp hq ha1_pos ha1_le hC_nn hunif_red
  obtain ⟨a₃, ha3_pos, ha3_le, hcont_sub⟩ :=
    continuousOn_subthresholdBranchCurve hp hq
  have hU_deriv := tendsto_quotientBranchCurve_deriv_zero hp hMlow_deriv
  have hslope_neg : -(p.γ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ))) *
      adaptiveCCS_a p (1 - activityRatio q) < 0 := by
    have hcoef : 0 < p.γ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ)) := by
      have hμ := hp.mu_pos; have hγ := hp.gamma_pos
      positivity
    nlinarith
  have hev_neg : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (classicalBranchCurve p a / M_low a - 1) / a < 0 :=
    hU_deriv.eventually (gt_mem_nhds hslope_neg)
  obtain ⟨aStar, haStar_neg, haStar_Ioo⟩ :=
    (hev_neg.and (Ioo_mem_nhdsGT (lt_min ha2_pos ha3_pos))).exists
  have haStar_pos : 0 < aStar := haStar_Ioo.1
  have haStar_le2 : aStar ≤ a₂ := haStar_Ioo.2.le.trans (min_le_left _ _)
  have haStar_le3 : aStar ≤ a₃ := haStar_Ioo.2.le.trans (min_le_right _ _)
  have haStar_bar : aStar < maxAddictedPrevalence p :=
    haStar_le3.trans_lt (ha3_le.trans_lt (half_lt_self (maxAddictedPrevalence_pos hp)))
  have hU_lt : classicalBranchCurve p aStar / M_low aStar < 1 := by
    have h1 : classicalBranchCurve p aStar / M_low aStar - 1 < 0 :=
      ((div_neg_iff.mp haStar_neg).resolve_left (fun h ↦ by linarith [haStar_pos, h.2])).1
    linarith
  set R_low := max (1 / 2) (classicalBranchCurve p aStar / M_low aStar)
  have hRlow_lt : R_low < 1 := max_lt (by norm_num) hU_lt
  refine ⟨R_low, hRlow_lt, fun R0 hR0 ↦ ?_⟩
  dsimp only
  set p_R : EpidemiologicalParams := { p with β := R0 * criticalBeta p }
  have hR0_gt_half : 1 / 2 < R0 := lt_of_le_of_lt (le_max_left _ _) hR0.1
  have hR0_pos : 0 < R0 := by linarith
  have hR0_le1 : R0 ≤ 1 := hR0.2.le
  have hpR : p_R.IsAdmissible := ⟨mul_pos hR0_pos (criticalBeta_pos hp), hp.2⟩
  have hR0_eq : basicReprodNum p_R = R0 := by
    rw [basicReprodNum_def]
    change (R0 * criticalBeta p) * p.κ / (p.μ + p.γ) = R0
    rw [criticalBeta_def]
    have hκ : p.κ ≠ 0 := hp.kappa_pos.ne'
    have hmg : p.μ + p.γ ≠ 0 := (add_pos hp.mu_pos hp.gamma_pos).ne'
    field_simp [hκ, hmg]
  have hcont_all :
      ContinuousOn (fun a ↦ classicalBranchCurve p_R a / adaptiveBranchModifier p_R q a)
        (Set.Ioc 0 aStar) :=
    hcont_sub hR0_pos hR0_le1 haStar_pos haStar_le3
  set f_R : ℝ → ℝ := fun a ↦ classicalBranchCurve p_R a / adaptiveBranchModifier p_R q a
  have hf_aStar_lt : f_R aStar < R0 := by
    have hM_le : M_low aStar ≤ adaptiveBranchModifier p_R q aStar :=
      hMlow_le hR0_pos hR0_le1 haStar_pos.le haStar_le2
    have hM_pos : 0 < M_low aStar := hMlow_pos haStar_pos.le haStar_le2
    have hRcl_eq : classicalBranchCurve p_R aStar = classicalBranchCurve p aStar := rfl
    have hRcl_pos : 0 < classicalBranchCurve p aStar :=
      classicalBranchCurve_pos hp ⟨haStar_pos, haStar_bar⟩
    have h1 : f_R aStar ≤ classicalBranchCurve p aStar / M_low aStar := by
      dsimp [f_R]
      rw [hRcl_eq]
      exact div_le_div_of_nonneg_left hRcl_pos.le hM_pos hM_le
    have h2 : classicalBranchCurve p aStar / M_low aStar ≤ R_low := le_max_right _ _
    exact h1.trans_lt (h2.trans_lt hR0.1)
  have hf_tend : Tendsto f_R (𝓝[>] 0) (𝓝 1) := by
    have hcl := tendsto_classicalBranchCurve_zero hpR
    have hMd := tendsto_adaptiveBranchModifier_deriv_zero hpR hq
    have hM : Tendsto (adaptiveBranchModifier p_R q) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
      have h1 : Tendsto (fun a : ℝ ↦ 1 + a * ((adaptiveBranchModifier p_R q a - 1) / a))
          (𝓝[>] 0) (𝓝 (1 + 0 * (1 - activityRatio q))) :=
        tendsto_const_nhds.add (hid.mul hMd)
      have hlim : (1 : ℝ) + 0 * (1 - activityRatio q) = 1 := by ring
      rw [hlim] at h1
      refine Tendsto.congr' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha_ne : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
      field_simp [ha_ne]
      ring
    have hdiv : Tendsto f_R (𝓝[>] 0) (𝓝 (1 / 1)) := hcl.div hM one_ne_zero
    rwa [one_div_one] at hdiv
  have hev_gt : ∀ᶠ a : ℝ in 𝓝[>] 0, R0 < f_R a :=
    hf_tend.eventually (lt_mem_nhds hR0.2)
  obtain ⟨a_low, haLow_gt, haLow_Ioo⟩ :=
    (hev_gt.and (Ioo_mem_nhdsGT haStar_pos)).exists
  have haLow_pos : 0 < a_low := haLow_Ioo.1
  have haLow_lt : a_low < aStar := haLow_Ioo.2
  have hsub_Icc : Set.Icc a_low aStar ⊆ Set.Ioc 0 aStar := fun a ha ↦
    ⟨haLow_pos.trans_le ha.1, ha.2⟩
  have hcont_Icc : ContinuousOn f_R (Set.Icc a_low aStar) := hcont_all.mono hsub_Icc
  obtain ⟨aSol, haSol_mem, haSol_eq⟩ :=
    intermediate_value_Icc' haLow_lt.le hcont_Icc ⟨hf_aStar_lt.le, haLow_gt.le⟩
  have haSol_Ioo : aSol ∈ Set.Ioo 0 (maxAddictedPrevalence p_R) :=
    ⟨haLow_pos.trans_le haSol_mem.1, haSol_mem.2.trans_lt haStar_bar⟩
  have hM_ne : adaptiveBranchModifier p_R q aSol ≠ 0 := by
    intro h0
    have hdiv0 : f_R aSol = 0 := by simp [f_R, h0]
    linarith [haSol_eq]
  refine ⟨aSol, haSol_Ioo, hR0_eq,
    branchState_mem_simplex3 hpR ⟨haSol_Ioo.1.le, haSol_Ioo.2.le⟩,
    adaptiveVectorField_branchState_eq_zero hpR haSol_Ioo hM_ne
      (by simpa [f_R, hR0_eq] using haSol_eq)⟩

/-- **Non-vacuity & backward-shift witness**: for admissible parameters
`p = ⟨2, 1, 1, 7/2, 1, 0⟩` and `q = ⟨4, 1, 4, 1/4, 99/100, 12⟩`, the classical CCS coefficient
is strictly negative (`a_cl = -1 < 0`, forward classical bifurcation) while the adaptive CCS
coefficient is strictly positive (`a_CCS = 2 > 0`), generating sub-threshold (`R₀ < 1`)
endemic equilibria solely from adaptive contact behavior. -/
theorem ccs_backward_shift_witness :
    let p : EpidemiologicalParams := ⟨2, 1, 1, 7 / 2, 1, 0⟩
    let q : BehavioralParams := ⟨4, 1, 4, 1 / 4, 99 / 100, 12⟩
    p.IsAdmissible ∧ q.IsAdmissible ∧
      classicalCCS_a p < 0 ∧
      0 < adaptiveCCS_a p (1 - activityRatio q) ∧
      ∃ R_low < 1, ∀ R0 ∈ Set.Ioo R_low 1,
        let p_R : EpidemiologicalParams := { p with β := R0 * criticalBeta p }
        ∃ aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p_R),
          basicReprodNum p_R = R0 ∧
          !₂[susceptibleBranch p_R aStar, aStar, reformedBranch p_R aStar] ∈ simplex3 ∧
          adaptiveVectorField p_R q
            !₂[susceptibleBranch p_R aStar, aStar, reformedBranch p_R aStar] = 0 := by
  intro p q
  have hp : p.IsAdmissible :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  have hq : q.IsAdmissible :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hcl_neg : classicalCCS_a p < 0 := by
    rw [classicalCCS_a_def]
    dsimp [p]
    norm_num
  have hadap_pos : 0 < adaptiveCCS_a p (1 - activityRatio q) := by
    rw [adaptiveCCS_a_def, classicalCCS_a_def, activityRatio_def]
    dsimp [p, q]
    norm_num
  exact ⟨hp, hq, hcl_neg, hadap_pos, exists_subthreshold_endemic_of_ccs_pos hp hq hadap_pos⟩

end Papers.arxiv_2607_00421

end
