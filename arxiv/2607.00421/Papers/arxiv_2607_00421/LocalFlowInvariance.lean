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

public import Papers.arxiv_2607_00421.PolicyLipschitz
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Optimal Policy Lipschitzness, Retracted Flow, and Positive Invariance of the Adaptive SAR ODE

This module proves strong concavity of the discounted Bellman objective near `afeState = (1, 0, 0)`,
deduces local Lipschitz continuity of `optimalContact`, `adaptiveEffectiveRate`, and
`adaptiveVectorField`, constructs the global flow `adaptiveLocalFlow` via radial retraction, and
proves local positive invariance of `simplex3` for Fabio Sanchez, *"When Self-Protection
Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
Nonlinear Relapse"* (`arXiv:2607.00421v1`).

## Main declarations

- `Papers.arxiv_2607_00421.exists_lipschitzOnWith_adaptiveEffectiveRate`
- `Papers.arxiv_2607_00421.exists_lipschitzOnWith_adaptiveVectorField`
- `Papers.arxiv_2607_00421.adaptiveRetractedVectorField`
- `Papers.arxiv_2607_00421.adaptiveLocalFlow`
- `Papers.arxiv_2607_00421.hasDerivAt_adaptiveLocalFlow`
- `Papers.arxiv_2607_00421.adaptiveLocalFlow_afe`
- `Papers.arxiv_2607_00421.adaptiveLocalFlow_eq_self_of_eq_afe`
- `Papers.arxiv_2607_00421.adaptiveLocalFlow_mem_simplex3`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section `\label{subsec:extended}`, Eq. `\label{eq:sar_adaptive}` and Section
    `\label{sec:analysis}`: local Lipschitzness, local flow existence/uniqueness, and positive
    invariance of the population simplex `Δ` near `afeState`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2607_00421

private def objDeriv (p : EpidemiologicalParams) (q : BehavioralParams)
    (s a st K C : ℝ) : ℝ :=
  q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1) * (q.bs - 2 * C) -
    K * addictionProbIntervalLipschitz p q C s a st

private lemma objDeriv_sub_abs_ge {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ r_sc : ℝ, 0 < r_sc ∧ r_sc ≤ 1 / 4 ∧
      ∀ {s a st K : ℝ}, 3 / 4 ≤ s → s ≤ 5 / 4 → 0 ≤ a → a ≤ r_sc → 0 ≤ st → st ≤ r_sc →
        0 ≤ K → K ≤ asymptoticValueDiffBound q →
        ∀ {c₁ c₂ : ℝ},
          c₁ ∈ Set.Icc (staticSusceptibleContact q / 2) (staticSusceptibleContact q) →
          c₂ ∈ Set.Icc (staticSusceptibleContact q / 2) (staticSusceptibleContact q) →
          (flowUtilityStrongConcavity q / 2) * |c₁ - c₂| ≤
            |objDeriv p q s a st K c₁ - objDeriv p q s a st K c₂| := by
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  set cr := staticReformedContact q
  set ku := flowUtilityStrongConcavity q
  have hca_pos : 0 < ca := staticAddictedContact_pos hq
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hcr_pos : 0 < cr := by rw [show cr = c0 from staticReformedContact_eq hq]; exact hc0_pos
  have hku_pos : 0 < ku := flowUtilityStrongConcavity_pos hq
  have hKinf_pos : 0 < asymptoticValueDiffBound q := asymptoticValueDiffBound_pos hq
  set dMin : ℝ := 3 * c0 / 8
  set M_pa2 : ℝ := (p.β * p.κ * (ca + cr)) ^ 2 / dMin ^ 4 +
    2 * (5 / 4) * p.β * p.κ * (ca + cr) / dMin ^ 3
  have hdMin_pos : 0 < dMin := by dsimp [dMin]; linarith
  have hM_pa2_pos : 0 < M_pa2 := by
    dsimp [M_pa2]; have := hp.beta_pos; have := hp.kappa_pos; positivity
  set r_sc := min (1 / 4) (ku / (2 * asymptoticValueDiffBound q * M_pa2))
  refine ⟨r_sc, lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun {s a st K} hs0 hs1 ha0 ha1 hst0 hst1 hK0 hK1 {c₁ c₂} hc₁ hc₂ ↦ ?_⟩
  have hr_le14 : r_sc ≤ 1 / 4 := min_le_left _ _
  have hr_le2 : r_sc ≤ ku / (2 * asymptoticValueDiffBound q * M_pa2) := min_le_right _ _
  have hderiv : ∀ C ∈ Set.Icc (c0 / 2) c0, ∃ g' : ℝ,
      HasDerivAt (objDeriv p q s a st K) g' C ∧ g' ≤ -(ku / 2) := by
    intro C hC
    have hC_pos : 0 < C := by linarith [hC.1]
    have hC_bs : C < q.bs := by
      have : c0 < q.bs := by
        rw [show c0 = q.bs / 2 from staticSusceptibleContact_def q]; linarith [hq.bs_pos]
      linarith [hC.2]
    have hu2 := hasDerivAt_flowUtilityDeriv (b := q.bs) (γu := q.γu) (C := C) ⟨hC_pos, hC_bs⟩
    have hu2_neg := flowUtilityStrongConcavity_le_neg_secondDeriv hq hC_pos hC.2
    have hu2_le : q.γu * (q.γu - 1) * (q.bs * C - C ^ 2) ^ (q.γu - 2) * (q.bs - 2 * C) ^ 2 -
        2 * q.γu * (q.bs * C - C ^ 2) ^ (q.γu - 1) ≤ -ku := by linarith
    set Bc := p.β * reducingFn p st * a
    set Ac := a * ca + st * cr
    set D : ℝ → ℝ := fun c ↦ s * c + Ac
    have hD_ge : dMin ≤ D C := by
      dsimp [D, Ac, dMin]; have : 3 * c0 / 8 ≤ s * C := by nlinarith [hC.1]
      nlinarith [mul_nonneg ha0 hca_pos.le, mul_nonneg hst0 hcr_pos.le]
    have hD_pos : 0 < D C := lt_of_lt_of_le hdMin_pos hD_ge
    have hD_deriv : HasDerivAt D s C := by
      simpa [D] using ((hasDerivAt_id C).const_mul s).add_const Ac
    have hlam_eq : (fun c ↦ forceOfAddiction p q c s a st) = fun c ↦ Bc * c / D c := by
      ext c
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c s a st, mixingFactor_def,
        meanContact_def]
      dsimp [Bc, D, Ac]
      ring
    have hlam_deriv : HasDerivAt (fun c ↦ Bc * c / D c) (Bc * Ac / (D C) ^ 2) C := by
      convert ((hasDerivAt_id C).const_mul Bc).div hD_deriv hD_pos.ne' using 1
      · ext c; rfl
      · dsimp [D]; ring
    have hexp_deriv : HasDerivAt (fun c ↦ Real.exp (-(Bc * c / D c)))
        (Real.exp (-(Bc * C / D C)) * (-(Bc * Ac / (D C) ^ 2))) C :=
      hlam_deriv.neg.exp
    have hfrac_deriv : HasDerivAt (fun c ↦ Bc * Ac / (D c) ^ 2)
        (-(Bc * Ac * (2 * D C * s)) / ((D C) ^ 2) ^ 2) C := by
      have hD2 : HasDerivAt (fun c ↦ (D c) ^ 2) (2 * D C ^ 1 * s) C := hD_deriv.pow 2
      convert (hasDerivAt_const C (Bc * Ac)).div hD2 (pow_ne_zero 2 hD_pos.ne') using 1
      simp only [zero_mul, zero_sub, pow_one]
    have hpa_lip_eq : (fun c ↦ addictionProbIntervalLipschitz p q c s a st) =
        fun c ↦ Real.exp (-(Bc * c / D c)) * (Bc * Ac / (D c) ^ 2) := by
      ext c
      rw [addictionProbIntervalLipschitz_def,
        show forceOfAddiction p q c s a st = Bc * c / D c from congrFun hlam_eq c,
        meanContact_def]
      dsimp [Bc, D, Ac, ca, cr]
      ring
    have hpa2_deriv : HasDerivAt (fun c ↦ addictionProbIntervalLipschitz p q c s a st)
        (Real.exp (-(Bc * C / D C)) * (-(Bc * Ac / (D C) ^ 2)) * (Bc * Ac / (D C) ^ 2) +
          Real.exp (-(Bc * C / D C)) * (-(Bc * Ac * (2 * D C * s)) / ((D C) ^ 2) ^ 2)) C := by
      rw [hpa_lip_eq]
      exact hexp_deriv.mul hfrac_deriv
    set pa2 := Real.exp (-(Bc * C / D C)) * (-(Bc * Ac / (D C) ^ 2)) * (Bc * Ac / (D C) ^ 2) +
      Real.exp (-(Bc * C / D C)) * (-(Bc * Ac * (2 * D C * s)) / ((D C) ^ 2) ^ 2)
    have hBc_nn : 0 ≤ Bc := mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst0).le) ha0
    have hAc_nn : 0 ≤ Ac := add_nonneg (mul_nonneg ha0 hca_pos.le) (mul_nonneg hst0 hcr_pos.le)
    have hBc_le : Bc ≤ p.β * p.κ * r_sc :=
      mul_le_mul (mul_le_mul_of_nonneg_left (reducingFn_le_kappa hp hst0) hp.beta_pos.le)
        ha1 ha0 (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
    have hAc_le : Ac ≤ (ca + cr) * r_sc := by nlinarith
    have hr_sc_nn : 0 ≤ r_sc := (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity)).le
    have hBcAc_le : Bc * Ac ≤ p.β * p.κ * (ca + cr) * r_sc ^ 2 := by
      calc
        Bc * Ac ≤ (p.β * p.κ * r_sc) * ((ca + cr) * r_sc) :=
          mul_le_mul hBc_le hAc_le hAc_nn
            (mul_nonneg (mul_nonneg hp.beta_pos.le hp.kappa_pos.le) hr_sc_nn)
        _ = p.β * p.κ * (ca + cr) * r_sc ^ 2 := by ring
    have hBcAc_le1 : Bc * Ac ≤ p.β * p.κ * (ca + cr) * r_sc := by
      have hr2_le : r_sc ^ 2 ≤ r_sc := by nlinarith
      have hcc_nn : 0 ≤ ca + cr := (add_pos hca_pos hcr_pos).le
      have hcoef_nn : 0 ≤ p.β * p.κ * (ca + cr) :=
        mul_nonneg (mul_nonneg hp.beta_pos.le hp.kappa_pos.le) hcc_nn
      exact hBcAc_le.trans (mul_le_mul_of_nonneg_left hr2_le hcoef_nn)
    have hexp_le : Real.exp (-(Bc * C / D C)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hBc_nn hC_pos.le) hD_pos.le))
    have hpa2_abs : |pa2| ≤ M_pa2 * r_sc := by
      have hnum_b : 0 ≤ p.β * p.κ * (ca + cr) * r_sc :=
        mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
          (add_pos hca_pos hcr_pos).le) hr_sc_nn
      have hterm1 : (Bc * Ac / (D C) ^ 2) ^ 2 ≤ (p.β * p.κ * (ca + cr)) ^ 2 / dMin ^ 4 * r_sc := by
        have h1 : Bc * Ac / (D C) ^ 2 ≤ p.β * p.κ * (ca + cr) * r_sc / dMin ^ 2 :=
          div_le_div₀ hnum_b hBcAc_le1 (sq_pos_of_pos hdMin_pos) (sq_le_sq' (by linarith) hD_ge)
        have h2 : (Bc * Ac / (D C) ^ 2) ^ 2 ≤ (p.β * p.κ * (ca + cr) * r_sc / dMin ^ 2) ^ 2 :=
          sq_le_sq' (by linarith [div_nonneg (mul_nonneg hBc_nn hAc_nn) (sq_nonneg (D C))]) h1
        have hr2_le : r_sc ^ 2 ≤ r_sc := by nlinarith
        have h3 : (p.β * p.κ * (ca + cr)) ^ 2 / dMin ^ 4 * r_sc ^ 2 ≤
            (p.β * p.κ * (ca + cr)) ^ 2 / dMin ^ 4 * r_sc :=
          mul_le_mul_of_nonneg_left hr2_le (div_nonneg (sq_nonneg _) (pow_nonneg hdMin_pos.le 4))
        linarith [show (p.β * p.κ * (ca + cr) * r_sc / dMin ^ 2) ^ 2 =
          (p.β * p.κ * (ca + cr)) ^ 2 / dMin ^ 4 * r_sc ^ 2 by ring]
      have hterm2 : Bc * Ac * (2 * D C * s) / ((D C) ^ 2) ^ 2 ≤
          2 * (5 / 4) * p.β * p.κ * (ca + cr) / dMin ^ 3 * r_sc := by
        have heq_s : Bc * Ac * (2 * D C * s) / ((D C) ^ 2) ^ 2 =
            2 * s * (Bc * Ac) / (D C) ^ 3 := by
          field_simp [hD_pos.ne']
        rw [heq_s]
        have hnum : 2 * s * (Bc * Ac) ≤ 2 * (5 / 4) * (p.β * p.κ * (ca + cr) * r_sc) := by
          have h1 : 2 * s ≤ 2 * (5 / 4) := by linarith
          exact mul_le_mul h1 hBcAc_le1 (mul_nonneg hBc_nn hAc_nn) (by norm_num)
        have hnum2_b : 0 ≤ 2 * (5 / 4) * (p.β * p.κ * (ca + cr) * r_sc) :=
          mul_nonneg (by norm_num) hnum_b
        have hden : dMin ^ 3 ≤ (D C) ^ 3 := pow_le_pow_left₀ hdMin_pos.le hD_ge 3
        calc
          2 * s * (Bc * Ac) / (D C) ^ 3 ≤
              2 * (5 / 4) * (p.β * p.κ * (ca + cr) * r_sc) / dMin ^ 3 :=
            div_le_div₀ hnum2_b hnum (pow_pos hdMin_pos 3) hden
          _ = 2 * (5 / 4) * p.β * p.κ * (ca + cr) / dMin ^ 3 * r_sc := by ring
      have hpa2_neg : pa2 = -(Real.exp (-(Bc * C / D C)) *
          ((Bc * Ac / (D C) ^ 2) ^ 2 + Bc * Ac * (2 * D C * s) / ((D C) ^ 2) ^ 2)) := by
        dsimp [pa2]; ring
      have hsum_nn : 0 ≤ (Bc * Ac / (D C) ^ 2) ^ 2 +
          Bc * Ac * (2 * D C * s) / ((D C) ^ 2) ^ 2 := by
        have := mul_nonneg hBc_nn hAc_nn
        have := hs0
        positivity
      rw [hpa2_neg, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hsum_nn)]
      calc
        Real.exp (-(Bc * C / D C)) *
            ((Bc * Ac / (D C) ^ 2) ^ 2 + Bc * Ac * (2 * D C * s) / ((D C) ^ 2) ^ 2)
            ≤ 1 * ((p.β * p.κ * (ca + cr)) ^ 2 / dMin ^ 4 * r_sc +
                2 * (5 / 4) * p.β * p.κ * (ca + cr) / dMin ^ 3 * r_sc) :=
              mul_le_mul hexp_le (add_le_add hterm1 hterm2) hsum_nn zero_le_one
        _ = M_pa2 * r_sc := by dsimp [M_pa2]; ring
    have hKpa2 : |K * pa2| ≤ ku / 2 := by
      rw [abs_mul, abs_of_nonneg hK0]
      calc
        K * |pa2| ≤ asymptoticValueDiffBound q * (M_pa2 * r_sc) :=
          mul_le_mul hK1 hpa2_abs (abs_nonneg _) hKinf_pos.le
        _ ≤ asymptoticValueDiffBound q *
              (M_pa2 * (ku / (2 * asymptoticValueDiffBound q * M_pa2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr_le2 hM_pa2_pos.le) hKinf_pos.le
        _ = ku / 2 := by
            field_simp [hKinf_pos.ne', hM_pa2_pos.ne']
    refine ⟨_, hu2.sub (hpa2_deriv.const_mul K), ?_⟩
    linarith [neg_abs_le (K * pa2), abs_neg (K * pa2)]
  rcases lt_trichotomy c₁ c₂ with h12 | rfl | h21
  · have hsub : Set.Icc c₁ c₂ ⊆ Set.Icc (c0 / 2) c0 := fun c hc ↦
      ⟨hc₁.1.trans hc.1, hc.2.trans hc₂.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (objDeriv p q s a st K)
      (fun c ↦ if hc : c ∈ Set.Icc (c0 / 2) c0 then Classical.choose (hderiv c hc) else 0)
      h12
      (fun c hc ↦ (Classical.choose_spec (hderiv c (hsub hc))).1.continuousAt.continuousWithinAt)
      (fun c hc ↦ by
        have hcm := hsub (Ioo_subset_Icc_self hc)
        simpa only [hcm, ↓reduceDIte] using (Classical.choose_spec (hderiv c hcm)).1)
    have hξ_mem := hsub (Ioo_subset_Icc_self hξ)
    have hite : (if hc : ξ ∈ Set.Icc (c0 / 2) c0 then Classical.choose (hderiv ξ hc) else 0) =
        Classical.choose (hderiv ξ hξ_mem) := by
      simp only [hξ_mem, ↓reduceDIte]
    rw [hite] at hslope
    have hle := (Classical.choose_spec (hderiv ξ hξ_mem)).2
    have hslope' : (objDeriv p q s a st K c₂ - objDeriv p q s a st K c₁) / (c₂ - c₁) =
        Classical.choose (hderiv ξ hξ_mem) := hslope.symm
    have heq : objDeriv p q s a st K c₂ - objDeriv p q s a st K c₁ =
        Classical.choose (hderiv ξ hξ_mem) * (c₂ - c₁) := by
      rw [← hslope', div_mul_cancel₀ _ (sub_ne_zero.mpr h12.ne')]
    have hpos : ku / 2 * (c₂ - c₁) ≤ objDeriv p q s a st K c₁ - objDeriv p q s a st K c₂ := by
      nlinarith
    rw [abs_of_neg (sub_neg.mpr h12)]
    calc
      ku / 2 * -(c₁ - c₂) = ku / 2 * (c₂ - c₁) := by ring
      _ ≤ objDeriv p q s a st K c₁ - objDeriv p q s a st K c₂ := hpos
      _ ≤ |objDeriv p q s a st K c₁ - objDeriv p q s a st K c₂| := le_abs_self _
  · simp
  · have hsub : Set.Icc c₂ c₁ ⊆ Set.Icc (c0 / 2) c0 := fun c hc ↦
      ⟨hc₂.1.trans hc.1, hc.2.trans hc₁.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (objDeriv p q s a st K)
      (fun c ↦ if hc : c ∈ Set.Icc (c0 / 2) c0 then Classical.choose (hderiv c hc) else 0)
      h21
      (fun c hc ↦ (Classical.choose_spec (hderiv c (hsub hc))).1.continuousAt.continuousWithinAt)
      (fun c hc ↦ by
        have hcm := hsub (Ioo_subset_Icc_self hc)
        simpa only [hcm, ↓reduceDIte] using (Classical.choose_spec (hderiv c hcm)).1)
    have hξ_mem := hsub (Ioo_subset_Icc_self hξ)
    have hite : (if hc : ξ ∈ Set.Icc (c0 / 2) c0 then Classical.choose (hderiv ξ hc) else 0) =
        Classical.choose (hderiv ξ hξ_mem) := by
      simp only [hξ_mem, ↓reduceDIte]
    rw [hite] at hslope
    have hle := (Classical.choose_spec (hderiv ξ hξ_mem)).2
    have hslope' : (objDeriv p q s a st K c₁ - objDeriv p q s a st K c₂) / (c₁ - c₂) =
        Classical.choose (hderiv ξ hξ_mem) := hslope.symm
    have heq : objDeriv p q s a st K c₁ - objDeriv p q s a st K c₂ =
        Classical.choose (hderiv ξ hξ_mem) * (c₁ - c₂) := by
      rw [← hslope', div_mul_cancel₀ _ (sub_ne_zero.mpr h21.ne')]
    rw [abs_of_pos (sub_pos.mpr h21)]
    have hpos : ku / 2 * (c₁ - c₂) ≤ objDeriv p q s a st K c₂ - objDeriv p q s a st K c₁ := by
      nlinarith
    rw [abs_sub_comm]
    exact hpos.trans (le_abs_self _)

private lemma objDeriv_optimalContact_eq_zero {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 1 / 2 ≤ s) (ha0 : 0 ≤ a) (ha_le : a ≤ contactLowerBoundThreshold p q)
    (hst : 0 ≤ st) (k : ℕ) :
    objDeriv p q s a st (q.δ * (susceptibleValue p q s a st k - addictedValue p q k))
      (optimalContact p q s a st (k + 1)) = 0 := by
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hs_pos : 0 < s := by linarith
  set cs := optimalContact p q s a st (k + 1)
  have hmem := optimalContact_mem_Icc_of_s_pos p hq hs_pos ha0 hst (k + 1)
  have hge := optimalContact_ge_half_static_of_s_pos hp hq hs ha0 hst ha_le (k + 1)
  have hmax := isMaxOn_optimalContact_of_s_pos p hq hs_pos ha0 hst k
  rcases ha0.eq_or_lt with rfl | ha_pos
  · have hcs_eq : cs = c0 := optimalContact_eq_static_of_a_eq_zero p hq hs_pos hst (k + 1)
    rw [hcs_eq, objDeriv, addictionProbIntervalLipschitz_def]
    have hc0_bs : q.bs - 2 * c0 = 0 := by
      rw [show c0 = q.bs / 2 from staticSusceptibleContact_def q]; ring
    simp [hc0_bs]
  · rcases lt_or_eq_of_le hmem.2 with hlt | heq
    · have hfoc := bellman_foc_eq_zero_of_s_pos p hq hs_pos ha0 hst ⟨by linarith, hlt⟩ hmax
      rw [objDeriv]
      linarith
    · have hcs_eq : cs = c0 := heq
      rw [hcs_eq]
      cases k with
      | zero =>
        rw [objDeriv]
        have hc0_bs : q.bs - 2 * c0 = 0 := by
          rw [show c0 = q.bs / 2 from staticSusceptibleContact_def q]; ring
        simp [hc0_bs]
      | succ m =>
        set K := q.δ * (susceptibleValue p q s a st (m + 1) - addictedValue p q (m + 1))
        have hK_pos : 0 < K := mul_pos hq.delta_pos
          (sub_pos.mpr (addictedValue_lt_susceptibleValue_of_s_pos hp hq hs_pos ha0 hst m))
        have hmean_pos := meanContact_pos_of_s_pos hq hs_pos ha0 hst hc0_pos.le (Or.inl ha_pos)
        have hLp_pos : 0 < addictionProbIntervalLipschitz p q c0 s a st := by
          rw [addictionProbIntervalLipschitz_def]
          have hA0_pos : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
            have h1 : 0 < a * staticAddictedContact q :=
              mul_pos ha_pos (staticAddictedContact_pos hq)
            have h2 : 0 ≤ st * staticReformedContact q := mul_nonneg hst
              (by rw [staticReformedContact_eq hq]; exact hc0_pos.le)
            linarith
          exact mul_pos (Real.exp_pos _) (div_pos (mul_pos (mul_pos (mul_pos hp.beta_pos
            (reducingFn_pos hp hst)) ha_pos) hA0_pos) (sq_pos_of_pos hmean_pos))
        have hc0_bs : q.bs - 2 * c0 = 0 := by
          rw [show c0 = q.bs / 2 from staticSusceptibleContact_def q]; ring
        have hderiv_neg : objDeriv p q s a st K c0 < 0 := by
          rw [objDeriv, hc0_bs]
          nlinarith
        have hc0_bs_int : c0 ∈ Set.Ioo 0 q.bs :=
          ⟨hc0_pos, by rw [show c0 =
            q.bs / 2 from staticSusceptibleContact_def q]; linarith [hq.bs_pos]⟩
        have hu := hasDerivAt_flowUtility (b := q.bs) (aConst := 0) (γu := q.γu) hc0_bs_int
        have hpa := hasDerivAt_addictionProb p hq hmean_pos.ne'
        have hobj : HasDerivAt (bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1))) (objDeriv p q s a st K c0) c0 := by
          have hfun : bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
              (addictedValue p q (m + 1)) =
              fun c ↦ flowUtility q.bs 0 q.γu c + q.δ * susceptibleValue p q s a st (m + 1) -
                K * addictionProb p q c s a st := by
            ext c; exact bellmanObj_eq_sub p q s a st _ _ c
          rw [hfun, objDeriv]
          exact (hu.add_const _).sub (hpa.const_mul K)
        have hslope := hobj.tendsto_slope_zero_left
        have hev1 : ∀ᶠ t : ℝ in 𝓝[<] 0,
            t⁻¹ * (bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
              (addictedValue p q (m + 1)) (c0 + t) -
              bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
              (addictedValue p q (m + 1)) c0) < 0 := by
          simpa [smul_eq_mul] using hslope.eventually (gt_mem_nhds hderiv_neg)
        have hev2 : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Set.Ioo (-c0) 0 :=
          Ioo_mem_nhdsLT (neg_lt_zero.mpr hc0_pos)
        obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
        have hmem_t : c0 + t ∈ Set.Icc 0 c0 := ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
        have hcs_m : optimalContact p q s a st (m + 1 + 1) = c0 := hcs_eq
        have hle_t : bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1)) (c0 + t) ≤
            bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1)) c0 := by
          have h := hmax hmem_t
          change bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1)) (c0 + t) ≤
            bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1)) (optimalContact p q s a st (m + 1 + 1)) at h
          rwa [hcs_m] at h
        have hprod_nn : 0 ≤ t⁻¹ * (bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1)) (c0 + t) -
            bellmanObj p q s a st (susceptibleValue p q s a st (m + 1))
            (addictedValue p q (m + 1)) c0) :=
          mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht2.2.le) (sub_nonpos.mpr hle_t)
        linarith

private lemma exists_lipschitzOnWith_optimalContact {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ r0 > 0, r0 ≤ 1 / 4 ∧ r0 ≤ contactLowerBoundThreshold p q ∧
      ∃ Lc : ℝ, 0 ≤ Lc ∧
        ∀ x ∈ Metric.closedBall afeState r0, ∀ y ∈ Metric.closedBall afeState r0,
          |optimalContact p q (sPos x) (aPos x) (stPos x) q.τ -
            optimalContact p q (sPos y) (aPos y) (stPos y) q.τ| ≤ Lc * ‖x - y‖ := by
  set c0 := staticSusceptibleContact q
  set ku := flowUtilityStrongConcavity q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hku_pos : 0 < ku := flowUtilityStrongConcavity_pos hq
  obtain ⟨L_pa, hL_pa_nn, hL_pa⟩ := addictionProb_x_sub_abs_le hp hq
  obtain ⟨L_lip, M_lip, hL_lip_nn, hM_lip_nn, hL_lip⟩ :=
    addictionProbIntervalLipschitz_x_sub_abs_le hp hq
  obtain ⟨r_sc, hr_sc_pos, hr_sc_le14, hsc⟩ := objDeriv_sub_abs_ge hp hq
  set r0 := min r_sc (contactLowerBoundThreshold p q)
  have hr0_pos : 0 < r0 := lt_min hr_sc_pos (contactLowerBoundThreshold_pos hp hq)
  have hr0_sc : r0 ≤ r_sc := min_le_left _ _
  have hr0_th : r0 ≤ contactLowerBoundThreshold p q := min_le_right _ _
  have hr0_14 : r0 ≤ 1 / 4 := hr0_sc.trans hr_sc_le14
  set B := Metric.closedBall afeState r0
  have hind : ∀ k : ℕ, ∃ Lv Lc : ℝ, 0 ≤ Lv ∧ 0 ≤ Lc ∧
      (∀ x ∈ B, ∀ y ∈ B,
        |susceptibleValue p q (sPos x) (aPos x) (stPos x) k -
          susceptibleValue p q (sPos y) (aPos y) (stPos y) k| ≤ Lv * ‖x - y‖) ∧
      (∀ x ∈ B, ∀ y ∈ B,
        |optimalContact p q (sPos x) (aPos x) (stPos x) k -
          optimalContact p q (sPos y) (aPos y) (stPos y) k| ≤ Lc * ‖x - y‖) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 0, le_rfl, le_rfl, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
      · simp
      · simp [optimalContact_zero]
    | succ m ih =>
      obtain ⟨Lv, _, hLv_nn, _, hLv, _⟩ := ih
      set Lv' := q.δ * Lv + L_pa * asymptoticValueDiffBound q
      set Lc' := (2 / ku) * (q.δ * Lv * M_lip + asymptoticValueDiffBound q * L_lip)
      have hLv'_nn : 0 ≤ Lv' := by
        have := hq.delta_pos
        have hKinf := (asymptoticValueDiffBound_pos hq).le
        dsimp [Lv']
        positivity
      have hLc'_nn : 0 ≤ Lc' := by
        have := hq.delta_pos
        have hKinf := (asymptoticValueDiffBound_pos hq).le
        dsimp [Lc']
        positivity
      refine ⟨Lv', Lc', hLv'_nn, hLc'_nn, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
      · have hobj_sub : ∀ u ∈ B, ∀ v ∈ B, ∀ C ∈ Set.Icc 0 c0,
            bellmanObj p q (sPos u) (aPos u) (stPos u)
              (susceptibleValue p q (sPos u) (aPos u) (stPos u) m) (addictedValue p q m) C -
            bellmanObj p q (sPos v) (aPos v) (stPos v)
              (susceptibleValue p q (sPos v) (aPos v) (stPos v) m) (addictedValue p q m) C ≤
            Lv' * ‖u - v‖ := by
          intro u hu v hv C hC
          obtain ⟨hsu0, _, hau0, _, hstu0, _⟩ := closedBall_coords_bounds hr0_14 hu
          obtain ⟨hsv0, _, hav0, _, hstv0, _⟩ := closedBall_coords_bounds hr0_14 hv
          have hsu_pos : 0 < sPos u := lt_of_lt_of_le (by norm_num) hsu0
          have hsv_pos : 0 < sPos v := lt_of_lt_of_le (by norm_num) hsv0
          have hpa_u0 := addictionProb_nonneg hp hq hC.1 hsu_pos.le hau0 hstu0
          have hpa_u1 := addictionProb_lt_one p q C (sPos u) (aPos u) (stPos u)
          have hK_v_nn : 0 ≤ q.δ * (susceptibleValue p q (sPos v) (aPos v) (stPos v) m -
              addictedValue p q m) :=
            mul_nonneg hq.delta_pos.le
              (sub_nonneg.mpr (addictedValue_le_susceptibleValue_of_s_pos hp hq hsv_pos hav0
                hstv0 m))
          have hK_v_le := delta_mul_valueDiff_le_asymptotic hp hq hsv_pos hav0 hstv0 m
          have hpa_sub := hL_pa hr0_14 hv hu C hC
          rw [norm_sub_rev v u] at hpa_sub
          have heq : bellmanObj p q (sPos u) (aPos u) (stPos u)
                (susceptibleValue p q (sPos u) (aPos u) (stPos u) m) (addictedValue p q m) C -
              bellmanObj p q (sPos v) (aPos v) (stPos v)
                (susceptibleValue p q (sPos v) (aPos v) (stPos v) m) (addictedValue p q m) C =
              q.δ * (1 - addictionProb p q C (sPos u) (aPos u) (stPos u)) *
                (susceptibleValue p q (sPos u) (aPos u) (stPos u) m -
                  susceptibleValue p q (sPos v) (aPos v) (stPos v) m) +
              (addictionProb p q C (sPos v) (aPos v) (stPos v) -
                addictionProb p q C (sPos u) (aPos u) (stPos u)) *
                (q.δ * (susceptibleValue p q (sPos v) (aPos v) (stPos v) m -
                  addictedValue p q m)) := by
            rw [bellmanObj_def, bellmanObj_def]; ring
          rw [heq]
          have hterm1 : q.δ * (1 - addictionProb p q C (sPos u) (aPos u) (stPos u)) *
              (susceptibleValue p q (sPos u) (aPos u) (stPos u) m -
                susceptibleValue p q (sPos v) (aPos v) (stPos v) m) ≤ q.δ * Lv * ‖u - v‖ := by
            set dV := susceptibleValue p q (sPos u) (aPos u) (stPos u) m -
              susceptibleValue p q (sPos v) (aPos v) (stPos v) m
            have hdV_le : dV ≤ Lv * ‖u - v‖ := (le_abs_self dV).trans (hLv u hu v hv)
            have hcoef_nn : 0 ≤ q.δ * (1 - addictionProb p q C (sPos u) (aPos u) (stPos u)) :=
              mul_nonneg hq.delta_pos.le (by linarith)
            have hcoef_le : q.δ * (1 - addictionProb p q C (sPos u) (aPos u) (stPos u)) ≤ q.δ := by
              nlinarith [hq.delta_pos]
            by_cases hdV_nn : 0 ≤ dV
            · calc
                q.δ * (1 - addictionProb p q C (sPos u) (aPos u) (stPos u)) * dV
                    ≤ q.δ * (Lv * ‖u - v‖) := mul_le_mul hcoef_le hdV_le hdV_nn hq.delta_pos.le
                _ = q.δ * Lv * ‖u - v‖ := by ring
            · push Not at hdV_nn
              have hnonpos : q.δ * (1 - addictionProb p q C (sPos u) (aPos u) (stPos u)) * dV ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hcoef_nn hdV_nn.le
              exact hnonpos.trans (mul_nonneg (mul_nonneg hq.delta_pos.le hLv_nn) (norm_nonneg _))
          have hterm2 : (addictionProb p q C (sPos v) (aPos v) (stPos v) -
                addictionProb p q C (sPos u) (aPos u) (stPos u)) *
              (q.δ * (susceptibleValue p q (sPos v) (aPos v) (stPos v) m -
                addictedValue p q m)) ≤ L_pa * asymptoticValueDiffBound q * ‖u - v‖ := by
            calc
              (addictionProb p q C (sPos v) (aPos v) (stPos v) -
                    addictionProb p q C (sPos u) (aPos u) (stPos u)) *
                  (q.δ * (susceptibleValue p q (sPos v) (aPos v) (stPos v) m -
                    addictedValue p q m))
                  ≤ (L_pa * ‖u - v‖) * asymptoticValueDiffBound q :=
                    mul_le_mul ((le_abs_self _).trans hpa_sub) hK_v_le hK_v_nn
                      (mul_nonneg hL_pa_nn (norm_nonneg _))
              _ = L_pa * asymptoticValueDiffBound q * ‖u - v‖ := by ring
          linarith
        have hv_one : ∀ u ∈ B, ∀ v ∈ B,
            susceptibleValue p q (sPos u) (aPos u) (stPos u) (m + 1) -
              susceptibleValue p q (sPos v) (aPos v) (stPos v) (m + 1) ≤ Lv' * ‖u - v‖ := by
          intro u hu v hv
          obtain ⟨hsu0, _, hau0, _, hstu0, _⟩ := closedBall_coords_bounds hr0_14 hu
          obtain ⟨hsv0, _, hav0, _, hstv0, _⟩ := closedBall_coords_bounds hr0_14 hv
          have hsu_pos : 0 < sPos u := lt_of_lt_of_le (by norm_num) hsu0
          have hsv_pos : 0 < sPos v := lt_of_lt_of_le (by norm_num) hsv0
          set cu := optimalContact p q (sPos u) (aPos u) (stPos u) (m + 1)
          have hcu_mem := optimalContact_mem_Icc_of_s_pos p hq hsu_pos hau0 hstu0 (m + 1)
          have hcu_max := isMaxOn_optimalContact_of_s_pos p hq hsu_pos hau0 hstu0 m
          have hcv_mem := optimalContact_mem_Icc_of_s_pos p hq hsv_pos hav0 hstv0 (m + 1)
          have hcv_max := isMaxOn_optimalContact_of_s_pos p hq hsv_pos hav0 hstv0 m
          rw [susceptibleValue_succ_eq_bellmanObj p q _ _ _ m hcu_mem hcu_max,
            susceptibleValue_succ_eq_bellmanObj p q _ _ _ m hcv_mem hcv_max]
          have hle_v : bellmanObj p q (sPos v) (aPos v) (stPos v)
                (susceptibleValue p q (sPos v) (aPos v) (stPos v) m) (addictedValue p q m) cu ≤
              bellmanObj p q (sPos v) (aPos v) (stPos v)
                (susceptibleValue p q (sPos v) (aPos v) (stPos v) m) (addictedValue p q m)
                (optimalContact p q (sPos v) (aPos v) (stPos v) (m + 1)) := hcv_max hcu_mem
          linarith [hobj_sub u hu v hv cu hcu_mem]
        rw [abs_le]
        have h_sym := hv_one y hy x hx
        rw [norm_sub_rev y x] at h_sym
        exact ⟨by linarith, hv_one x hx y hy⟩
      · obtain ⟨hsx0, hsx1, hax0, hax1, hstx0, hstx1⟩ := closedBall_coords_bounds hr0_14 hx
        obtain ⟨hsy0, hsy1, hay0, hay1, hsty0, hsty1⟩ := closedBall_coords_bounds hr0_14 hy
        have hsx_pos : 0 < sPos x := lt_of_lt_of_le (by norm_num) hsx0
        have hsy_pos : 0 < sPos y := lt_of_lt_of_le (by norm_num) hsy0
        have hsx_half : 1 / 2 ≤ sPos x := by linarith
        have hsy_half : 1 / 2 ≤ sPos y := by linarith
        set cx := optimalContact p q (sPos x) (aPos x) (stPos x) (m + 1)
        set cy := optimalContact p q (sPos y) (aPos y) (stPos y) (m + 1)
        have hcx_ge := optimalContact_ge_half_static_of_s_pos hp hq hsx_half hax0 hstx0
          (hax1.trans hr0_th) (m + 1)
        have hcy_ge := optimalContact_ge_half_static_of_s_pos hp hq hsy_half hay0 hsty0
          (hay1.trans hr0_th) (m + 1)
        have hcx_le := (optimalContact_mem_Icc_of_s_pos p hq hsx_pos hax0 hstx0 (m + 1)).2
        have hcy_le := (optimalContact_mem_Icc_of_s_pos p hq hsy_pos hay0 hsty0 (m + 1)).2
        set Kx := q.δ * (susceptibleValue p q (sPos x) (aPos x) (stPos x) m - addictedValue p q m)
        set Ky := q.δ * (susceptibleValue p q (sPos y) (aPos y) (stPos y) m - addictedValue p q m)
        have hKx_nn : 0 ≤ Kx := mul_nonneg hq.delta_pos.le
          (sub_nonneg.mpr (addictedValue_le_susceptibleValue_of_s_pos hp hq hsx_pos hax0 hstx0 m))
        have hKy_nn : 0 ≤ Ky := mul_nonneg hq.delta_pos.le
          (sub_nonneg.mpr (addictedValue_le_susceptibleValue_of_s_pos hp hq hsy_pos hay0 hsty0 m))
        have hKx_le := delta_mul_valueDiff_le_asymptotic hp hq hsx_pos hax0 hstx0 m
        have hKy_le := delta_mul_valueDiff_le_asymptotic hp hq hsy_pos hay0 hsty0 m
        have hsc_x :=
          hsc hsx0 hsx1 hax0 (hax1.trans hr0_sc) hstx0 (hstx1.trans hr0_sc) hKx_nn hKx_le
          ⟨hcx_ge, hcx_le⟩ ⟨hcy_ge, hcy_le⟩
        have hfoc_x := objDeriv_optimalContact_eq_zero hp hq hsx_half hax0 (hax1.trans hr0_th)
          hstx0 m
        have hfoc_y := objDeriv_optimalContact_eq_zero hp hq hsy_half hay0 (hay1.trans hr0_th)
          hsty0 m
        have hdiff_eq : objDeriv p q (sPos x) (aPos x) (stPos x) Kx cx -
            objDeriv p q (sPos x) (aPos x) (stPos x) Kx cy =
            (Kx - Ky) * addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) +
            Ky * (addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
              addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y)) := by
          have h0 : objDeriv p q (sPos x) (aPos x) (stPos x) Kx cx = 0 := hfoc_x
          have h1 : objDeriv p q (sPos y) (aPos y) (stPos y) Ky cy = 0 := hfoc_y
          rw [h0, ← h1, objDeriv, objDeriv]
          ring
        obtain ⟨hM_cy, hL_cy⟩ := hL_lip hr0_14 hx hy cy ⟨hcy_ge, hcy_le⟩
        have hK_sub : |Kx - Ky| ≤ q.δ * Lv * ‖x - y‖ := by
          have : Kx - Ky = q.δ * (susceptibleValue p q (sPos x) (aPos x) (stPos x) m -
              susceptibleValue p q (sPos y) (aPos y) (stPos y) m) := by dsimp [Kx, Ky]; ring
          rw [this, abs_mul, abs_of_pos hq.delta_pos]
          calc
            q.δ * |susceptibleValue p q (sPos x) (aPos x) (stPos x) m -
                  susceptibleValue p q (sPos y) (aPos y) (stPos y) m|
                ≤ q.δ * (Lv * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLv x hx y hy) hq.delta_pos.le
            _ = q.δ * Lv * ‖x - y‖ := by ring
        have hobj_le : |objDeriv p q (sPos x) (aPos x) (stPos x) Kx cx -
            objDeriv p q (sPos x) (aPos x) (stPos x) Kx cy| ≤
            (q.δ * Lv * M_lip + asymptoticValueDiffBound q * L_lip) * ‖x - y‖ := by
          rw [hdiff_eq]
          have habs : |(Kx - Ky) *
            addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) +
              Ky * (addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y))| ≤
              |Kx - Ky| * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x)| +
                Ky * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                  addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y)| := by
            calc
              |(Kx - Ky) * addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) +
                  Ky * (addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                    addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y))|
                  ≤ |(Kx - Ky) *
                    addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x)| +
                      |Ky * (addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                        addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y))| :=
                    abs_add_le _ _
              _ = |Kx - Ky| * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x)| +
                    Ky * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                      addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y)| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hKy_nn]
          have ht1 : |Kx - Ky| *
            |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x)| ≤
              (q.δ * Lv * ‖x - y‖) * M_lip :=
            mul_le_mul hK_sub hM_cy (abs_nonneg _)
              (mul_nonneg (mul_nonneg hq.delta_pos.le hLv_nn) (norm_nonneg _))
          have ht2 : Ky * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
              addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y)| ≤
              asymptoticValueDiffBound q * (L_lip * ‖x - y‖) :=
            mul_le_mul hKy_le hL_cy (abs_nonneg _) (asymptoticValueDiffBound_pos hq).le
          calc
            |(Kx - Ky) * addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) +
                Ky * (addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                  addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y))|
                ≤ |Kx - Ky| * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x)| +
                    Ky * |addictionProbIntervalLipschitz p q cy (sPos x) (aPos x) (stPos x) -
                      addictionProbIntervalLipschitz p q cy (sPos y) (aPos y) (stPos y)| := habs
            _ ≤ (q.δ * Lv * ‖x - y‖) * M_lip + asymptoticValueDiffBound q * (L_lip * ‖x - y‖) :=
                add_le_add ht1 ht2
            _ = (q.δ * Lv * M_lip + asymptoticValueDiffBound q * L_lip) * ‖x - y‖ := by ring
        have hku2 : 0 < ku / 2 := half_pos hku_pos
        have hsc_x' : (ku / 2) * |cx - cy| ≤
            |objDeriv p q (sPos x) (aPos x) (stPos x) Kx cx -
              objDeriv p q (sPos x) (aPos x) (stPos x) Kx cy| :=
          hsc_x
        have hmul : (ku / 2) * |cx - cy| ≤
            (q.δ * Lv * M_lip + asymptoticValueDiffBound q * L_lip) * ‖x - y‖ :=
          hsc_x'.trans hobj_le
        calc
          |cx - cy| = (2 / ku) * ((ku / 2) * |cx - cy|) := by
              field_simp [hku_pos.ne']
          _ ≤ (2 / ku) * ((q.δ * Lv * M_lip + asymptoticValueDiffBound q * L_lip) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = Lc' * ‖x - y‖ := by dsimp [Lc']; ring
  obtain ⟨_, Lc, _, hLc_nn, _, hLc⟩ := hind q.τ
  exact ⟨r0, hr0_pos, hr0_14, hr0_th, Lc, hLc_nn, hLc⟩

lemma exists_lipschitzOnWith_adaptiveEffectiveRate {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ r0 > 0, r0 ≤ 1 / 4 ∧ ∃ M_rate L_rate : ℝ, 0 ≤ M_rate ∧ 0 ≤ L_rate ∧
      (∀ x ∈ Metric.closedBall afeState r0,
        0 ≤ adaptiveEffectiveRate p q x ∧ adaptiveEffectiveRate p q x ≤ M_rate) ∧
      (∀ x ∈ Metric.closedBall afeState r0, ∀ y ∈ Metric.closedBall afeState r0,
        |adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y| ≤ L_rate * ‖x - y‖) := by
  obtain ⟨r0, hr0_pos, hr0_14, hr0_th, Lc, hLc_nn, hLc⟩ :=
    exists_lipschitzOnWith_optimalContact hp hq
  set B := Metric.closedBall afeState r0
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  set cr := staticReformedContact q
  have hca_pos : 0 < ca := staticAddictedContact_pos hq
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hcr_pos : 0 < cr := by rw [show cr = c0 from staticReformedContact_eq hq]; exact hc0_pos
  set cs : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    optimalContact p q (sPos x) (aPos x) (stPos x) q.τ
  have hcs_bounds : ∀ x ∈ B, c0 / 2 ≤ cs x ∧ cs x ≤ c0 := fun x hx ↦ by
    obtain ⟨hsx0, _, hax0, hax1, hstx0, _⟩ := closedBall_coords_bounds hr0_14 hx
    exact ⟨optimalContact_ge_half_static_of_s_pos hp hq (by linarith) hax0 hstx0
      (hax1.trans hr0_th) q.τ,
      (optimalContact_mem_Icc_of_s_pos p hq (by linarith) hax0 hstx0 q.τ).2⟩
  set dMin : ℝ := 3 * c0 / 8
  set dMax : ℝ := 2 * c0 + ca + cr
  set L_D : ℝ := c0 + (5 / 4) * Lc + ca + cr
  set L_mix : ℝ := (Lc * dMax + c0 * L_D) / dMin ^ 2
  set M_mix : ℝ := c0 / dMin
  set L_rate : ℝ := p.β * p.κ * L_mix + p.β * p.κ * p.ν * M_mix
  set M_rate : ℝ := p.β * p.κ * M_mix
  have hdMin_pos : 0 < dMin := by dsimp [dMin]; linarith
  have hdMax_pos : 0 < dMax := by dsimp [dMax]; linarith
  have hLD_pos : 0 < L_D := by dsimp [L_D]; nlinarith
  have hLmix_nn : 0 ≤ L_mix := by dsimp [L_mix]; positivity
  have hMmix_nn : 0 ≤ M_mix := by dsimp [M_mix]; positivity
  have hL_rate_nn : 0 ≤ L_rate := by
    dsimp [L_rate]; have := hp.beta_pos; have := hp.kappa_pos; have := hp.nu_nonneg; positivity
  have hM_rate_nn : 0 ≤ M_rate := by
    dsimp [M_rate]; have := hp.beta_pos; have := hp.kappa_pos; positivity
  refine ⟨r0, hr0_pos, hr0_14, M_rate, L_rate, hM_rate_nn, hL_rate_nn, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · obtain ⟨hsx0, _, hax0, _, hstx0, _⟩ := closedBall_coords_bounds hr0_14 hx
    obtain ⟨hcs0, hcs1⟩ := hcs_bounds x hx
    have hD_ge : dMin ≤ meanContact q (sPos x) (aPos x) (stPos x) (cs x) := by
      rw [meanContact_def]
      have hsc : 3 * c0 / 8 ≤ sPos x * cs x := by nlinarith
      have h1 : 0 ≤ aPos x * ca := mul_nonneg hax0 hca_pos.le
      have h2 : 0 ≤ stPos x * cr := mul_nonneg hstx0 hcr_pos.le
      dsimp only [dMin]
      linarith
    have hD_pos : 0 < meanContact q (sPos x) (aPos x) (stPos x) (cs x) :=
      lt_of_lt_of_le hdMin_pos hD_ge
    have hmix_nn : 0 ≤ mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) := by
      rw [mixingFactor_def]; exact div_nonneg (by linarith) hD_pos.le
    have hmix_le : mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) ≤ M_mix := by
      rw [mixingFactor_def]; exact div_le_div₀ (by linarith) hcs1 hdMin_pos hD_ge
    rw [adaptiveEffectiveRate_def]
    refine ⟨mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hstx0).le) hmix_nn, ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left (reducingFn_le_kappa hp hstx0) hp.beta_pos.le)
      hmix_le hmix_nn (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
  · obtain ⟨hsx0, hsx1, hax0, hax1, hstx0, hstx1⟩ := closedBall_coords_bounds hr0_14 hx
    obtain ⟨hsy0, hsy1, hay0, hay1, hsty0, hsty1⟩ := closedBall_coords_bounds hr0_14 hy
    obtain ⟨hcsx0, hcsx1⟩ := hcs_bounds x hx
    obtain ⟨hcsy0, hcsy1⟩ := hcs_bounds y hy
    have hax_le : aPos x ≤ 1 / 4 := hax1.trans hr0_14
    have hay_le : aPos y ≤ 1 / 4 := hay1.trans hr0_14
    have hstx_le : stPos x ≤ 1 / 4 := hstx1.trans hr0_14
    have hsty_le : stPos y ≤ 1 / 4 := hsty1.trans hr0_14
    set Dx := meanContact q (sPos x) (aPos x) (stPos x) (cs x)
    set Dy := meanContact q (sPos y) (aPos y) (stPos y) (cs y)
    have hDx_ge : dMin ≤ Dx := by
      dsimp only [Dx]; rw [meanContact_def]
      have hsc : 3 * c0 / 8 ≤ sPos x * cs x := by nlinarith
      have h1 : 0 ≤ aPos x * ca := mul_nonneg hax0 hca_pos.le
      have h2 : 0 ≤ stPos x * cr := mul_nonneg hstx0 hcr_pos.le
      dsimp only [dMin]; linarith
    have hDy_ge : dMin ≤ Dy := by
      dsimp only [Dy]; rw [meanContact_def]
      have hsc : 3 * c0 / 8 ≤ sPos y * cs y := by nlinarith
      have h1 : 0 ≤ aPos y * ca := mul_nonneg hay0 hca_pos.le
      have h2 : 0 ≤ stPos y * cr := mul_nonneg hsty0 hcr_pos.le
      dsimp only [dMin]; linarith
    have hDy_le : Dy ≤ dMax := by
      dsimp only [Dy, dMax]; rw [meanContact_def]; nlinarith
    have hDx_pos : 0 < Dx := lt_of_lt_of_le hdMin_pos hDx_ge
    have hDy_pos : 0 < Dy := lt_of_lt_of_le hdMin_pos hDy_ge
    have hds : |sPos x - sPos y| ≤ ‖x - y‖ :=
      (max_zero_sub_abs_le (x 0) (y 0)).trans (coord_sub_abs_le x y 0)
    have hda : |aPos x - aPos y| ≤ ‖x - y‖ :=
      (max_zero_sub_abs_le (x 1) (y 1)).trans (coord_sub_abs_le x y 1)
    have hdst : |stPos x - stPos y| ≤ ‖x - y‖ :=
      (max_zero_sub_abs_le (x 2) (y 2)).trans (coord_sub_abs_le x y 2)
    have hdcs : |cs x - cs y| ≤ Lc * ‖x - y‖ := hLc x hx y hy
    have hD_lip : |Dx - Dy| ≤ L_D * ‖x - y‖ := by
      have heq : Dx - Dy = (sPos x - sPos y) * cs x + sPos y * (cs x - cs y) +
          (aPos x - aPos y) * ca + (stPos x - stPos y) * cr := by
        dsimp [Dx, Dy]; rw [meanContact_def, meanContact_def]; ring
      rw [heq]
      have h1 : |sPos x - sPos y| * cs x ≤ ‖x - y‖ * c0 :=
        mul_le_mul hds hcsx1 (by linarith) (norm_nonneg _)
      have h2 : sPos y * |cs x - cs y| ≤ (5 / 4) * (Lc * ‖x - y‖) :=
        mul_le_mul hsy1 hdcs (abs_nonneg _) (by norm_num)
      have h3 : |aPos x - aPos y| * ca ≤ ‖x - y‖ * ca :=
        mul_le_mul_of_nonneg_right hda hca_pos.le
      have h4 : |stPos x - stPos y| * cr ≤ ‖x - y‖ * cr :=
        mul_le_mul_of_nonneg_right hdst hcr_pos.le
      calc
        |(sPos x - sPos y) * cs x + sPos y * (cs x - cs y) +
            (aPos x - aPos y) * ca + (stPos x - stPos y) * cr|
            ≤ |sPos x - sPos y| * cs x + sPos y * |cs x - cs y| +
                |aPos x - aPos y| * ca + |stPos x - stPos y| * cr := by
              grw [abs_add_le, abs_add_le, abs_add_le, abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (by linarith : 0 ≤ cs x),
                abs_of_nonneg (by linarith : 0 ≤ sPos y),
                abs_of_pos hca_pos, abs_of_pos hcr_pos]
        _ ≤ ‖x - y‖ * c0 + (5 / 4) * (Lc * ‖x - y‖) + ‖x - y‖ * ca + ‖x - y‖ * cr := by linarith
        _ = L_D * ‖x - y‖ := by dsimp [L_D]; ring
    have hmix_lip : |mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
        mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)| ≤ L_mix * ‖x - y‖ := by
      rw [mixingFactor_def, mixingFactor_def, div_sub_div _ _ hDx_pos.ne' hDy_pos.ne']
      have heq : cs x * Dy - Dx * cs y = (cs x - cs y) * Dy + cs y * (Dy - Dx) := by ring
      rw [heq, abs_div, abs_of_pos (mul_pos hDx_pos hDy_pos)]
      have hnum : |(cs x - cs y) * Dy + cs y * (Dy - Dx)| ≤ (Lc * dMax + c0 * L_D) * ‖x - y‖ := by
        have h1 : |cs x - cs y| * Dy ≤ (Lc * ‖x - y‖) * dMax :=
          mul_le_mul hdcs hDy_le hDy_pos.le (mul_nonneg hLc_nn (norm_nonneg _))
        have h2 : cs y * |Dx - Dy| ≤ c0 * (L_D * ‖x - y‖) :=
          mul_le_mul hcsy1 hD_lip (abs_nonneg _) hc0_pos.le
        calc
          |(cs x - cs y) * Dy + cs y * (Dy - Dx)|
              ≤ |cs x - cs y| * Dy + cs y * |Dx - Dy| := by
                grw [abs_add_le, abs_mul, abs_mul, abs_of_pos hDy_pos,
                  abs_of_nonneg (by linarith : 0 ≤ cs y), abs_sub_comm Dy Dx]
          _ ≤ (Lc * ‖x - y‖) * dMax + c0 * (L_D * ‖x - y‖) := by linarith
          _ = (Lc * dMax + c0 * L_D) * ‖x - y‖ := by ring
      have hden : dMin ^ 2 ≤ Dx * Dy := by
        have : dMin * dMin ≤ Dx * Dy := mul_le_mul hDx_ge hDy_ge hdMin_pos.le hDx_pos.le
        linarith
      calc
        |(cs x - cs y) * Dy + cs y * (Dy - Dx)| / (Dx * Dy)
            ≤ (Lc * dMax + c0 * L_D) * ‖x - y‖ / dMin ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hdMin_pos) hden
        _ = L_mix * ‖x - y‖ := by dsimp [L_mix]; ring
    have hmix_y_nn : 0 ≤ mixingFactor q (cs y) (sPos y) (aPos y) (stPos y) := by
      rw [mixingFactor_def]; exact div_nonneg (by linarith) hDy_pos.le
    have hmix_y_le : mixingFactor q (cs y) (sPos y) (aPos y) (stPos y) ≤ M_mix := by
      rw [mixingFactor_def]; exact div_le_div₀ (by linarith) hcsy1 hdMin_pos hDy_ge
    rw [adaptiveEffectiveRate_def, adaptiveEffectiveRate_def]
    change |p.β * reducingFn p (stPos x) * mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
        p.β * reducingFn p (stPos y) * mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)| ≤
        L_rate * ‖x - y‖
    have hsplit : p.β * reducingFn p (stPos x) * mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
        p.β * reducingFn p (stPos y) * mixingFactor q (cs y) (sPos y) (aPos y) (stPos y) =
        p.β * reducingFn p (stPos x) *
          (mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
            mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)) +
        p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
          mixingFactor q (cs y) (sPos y) (aPos y) (stPos y) := by ring
    rw [hsplit]
    calc
      |p.β * reducingFn p (stPos x) *
            (mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
              mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)) +
          p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
            mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)|
          ≤ p.β * reducingFn p (stPos x) *
              |mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
                mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)| +
              p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| *
                mixingFactor q (cs y) (sPos y) (aPos y) (stPos y) := by
            grw [abs_add_le, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos hp.beta_pos, abs_of_nonneg (reducingFn_pos hp hstx0).le,
              abs_of_nonneg hmix_y_nn]
      _ ≤ p.β * p.κ * (L_mix * ‖x - y‖) + p.β * (p.κ * p.ν * ‖x - y‖) * M_mix := by
          have hg_x := reducingFn_le_kappa hp hstx0
          have hg_lip := (reducingFn_sub_abs_le hp hstx0 hsty0).trans
            (mul_le_mul_of_nonneg_left hdst (mul_nonneg hp.kappa_pos.le hp.nu_nonneg))
          have h1 : p.β * reducingFn p (stPos x) *
              |mixingFactor q (cs x) (sPos x) (aPos x) (stPos x) -
                mixingFactor q (cs y) (sPos y) (aPos y) (stPos y)| ≤
              p.β * p.κ * (L_mix * ‖x - y‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_x hp.beta_pos.le) hmix_lip (abs_nonneg _)
              (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
          have h2 : p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| *
              mixingFactor q (cs y) (sPos y) (aPos y) (stPos y) ≤
              p.β * (p.κ * p.ν * ‖x - y‖) * M_mix :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_lip hp.beta_pos.le) hmix_y_le hmix_y_nn
              (mul_nonneg hp.beta_pos.le
                (mul_nonneg (mul_nonneg hp.kappa_pos.le hp.nu_nonneg) (norm_nonneg _)))
          linarith
      _ = L_rate * ‖x - y‖ := by dsimp [L_rate]; ring



/-- **Local Lipschitz continuity of the adaptive SAR vector field**: for any admissible
epidemiological and behavioral parameters, there exists `r > 0` and `K : ℝ≥0` such that
`adaptiveVectorField p q` is `K`-Lipschitz on `Metric.closedBall afeState r`. -/
theorem exists_lipschitzOnWith_adaptiveVectorField {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ r > 0, ∃ K : ℝ≥0,
      LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r) := by
  obtain ⟨r0, hr0_pos, hr0_14, M_rate, L_rate, hM_rate_nn, hL_rate_nn, hrate_bounds, hrate_lip⟩ :=
    exists_lipschitzOnWith_adaptiveEffectiveRate hp hq
  set L_inf := L_rate * (5 / 4) + M_rate * (1 + 5 / 4)
  set K0 := L_inf + p.μ
  set K1 := L_inf + p.φ * (1 / 4 + 1 / 4) + (p.μ + p.γ)
  set K2 := p.γ + p.φ * (1 / 4 + 1 / 4) + p.μ
  set K_vec : ℝ := Real.sqrt (K0 ^ 2 + K1 ^ 2 + K2 ^ 2)
  have hK_nn : 0 ≤ K_vec := Real.sqrt_nonneg _
  refine ⟨r0, hr0_pos, ⟨K_vec, hK_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hx_b : |x 0| ≤ 5 / 4 ∧ |x 1| ≤ 1 / 4 ∧ |x 2| ≤ 1 / 4 := by
    have h0 := (coord_sub_abs_le x afeState 0).trans ((Metric.mem_closedBall.mp hx).trans hr0_14)
    have h1 := (coord_sub_abs_le x afeState 1).trans ((Metric.mem_closedBall.mp hx).trans hr0_14)
    have h2 := (coord_sub_abs_le x afeState 2).trans ((Metric.mem_closedBall.mp hx).trans hr0_14)
    simp only [afeState_zero, afeState_one, afeState_two, sub_zero] at h0 h1 h2
    rw [abs_le] at h0 h1 h2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hy_b : |y 0| ≤ 5 / 4 ∧ |y 1| ≤ 1 / 4 ∧ |y 2| ≤ 1 / 4 := by
    have h0 := (coord_sub_abs_le y afeState 0).trans ((Metric.mem_closedBall.mp hy).trans hr0_14)
    have h1 := (coord_sub_abs_le y afeState 1).trans ((Metric.mem_closedBall.mp hy).trans hr0_14)
    have h2 := (coord_sub_abs_le y afeState 2).trans ((Metric.mem_closedBall.mp hy).trans hr0_14)
    simp only [afeState_zero, afeState_one, afeState_two, sub_zero] at h0 h1 h2
    rw [abs_le] at h0 h1 h2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨hRx_nn, hRx_le⟩ := hrate_bounds x hx
  obtain ⟨hRy_nn, hRy_le⟩ := hrate_bounds y hy
  have hR_lip := hrate_lip x hx y hy
  have hinf_lip : |adaptiveEffectiveRate p q x * x 1 * x 0 -
      adaptiveEffectiveRate p q y * y 1 * y 0| ≤ L_inf * ‖x - y‖ := by
    have heq : adaptiveEffectiveRate p q x * x 1 * x 0 - adaptiveEffectiveRate p q y * y 1 * y 0 =
        (adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y) * (x 1 * x 0) +
        adaptiveEffectiveRate p q y * ((x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)) := by ring
    have hx10 : |x 1 * x 0| ≤ 5 / 4 := by
      rw [abs_mul]
      calc |x 1| * |x 0| ≤ (1 / 4) * (5 / 4) :=
        mul_le_mul hx_b.2.1 hx_b.1 (abs_nonneg _) (by norm_num)
        _ ≤ 5 / 4 := by norm_num
    have h10_lip : |(x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)| ≤ (1 + 5 / 4) * ‖x - y‖ := by
      calc
        |(x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)|
            ≤ |x 1 - y 1| * |x 0| + |y 1| * |x 0 - y 0| := by grw [abs_add_le, abs_mul, abs_mul]
        _ ≤ ‖x - y‖ * (5 / 4) + (1 / 4) * ‖x - y‖ :=
            add_le_add (mul_le_mul (coord_sub_abs_le x y 1) hx_b.1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hy_b.2.1 (coord_sub_abs_le x y 0) (abs_nonneg _) (by norm_num))
        _ ≤ (1 + 5 / 4) * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    rw [heq]
    have habs : |(adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y) * (x 1 * x 0) +
        adaptiveEffectiveRate p q y * ((x 1 - y 1) * x 0 + y 1 * (x 0 - y 0))| ≤
        |adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y| * |x 1 * x 0| +
          adaptiveEffectiveRate p q y * |(x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)| := by
      simpa only [abs_mul, abs_of_nonneg hRy_nn] using abs_add_le
        ((adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y) * (x 1 * x 0))
        (adaptiveEffectiveRate p q y * ((x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)))
    have hterm1 : |adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y| * |x 1 * x 0| ≤
        (L_rate * ‖x - y‖) * (5 / 4) :=
      mul_le_mul hR_lip hx10 (abs_nonneg _) (mul_nonneg hL_rate_nn (norm_nonneg _))
    have hterm2 : adaptiveEffectiveRate p q y * |(x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)| ≤
        M_rate * ((1 + 5 / 4) * ‖x - y‖) :=
      mul_le_mul hRy_le h10_lip (abs_nonneg _) hM_rate_nn
    calc
      |(adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y) * (x 1 * x 0) +
          adaptiveEffectiveRate p q y * ((x 1 - y 1) * x 0 + y 1 * (x 0 - y 0))|
          ≤ |adaptiveEffectiveRate p q x - adaptiveEffectiveRate p q y| * |x 1 * x 0| +
              adaptiveEffectiveRate p q y * |(x 1 - y 1) * x 0 + y 1 * (x 0 - y 0)| := habs
      _ ≤ (L_rate * ‖x - y‖) * (5 / 4) + M_rate * ((1 + 5 / 4) * ‖x - y‖) := by linarith
      _ = L_inf * ‖x - y‖ := by dsimp [L_inf]; ring
  have hphi_lip : |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| ≤ p.φ * (1 / 4 + 1 / 4) * ‖x - y‖ := by
    have heq : p.φ * x 2 * x 1 - p.φ * y 2 * y 1 =
        p.φ * ((x 2 - y 2) * x 1 + y 2 * (x 1 - y 1)) := by ring
    rw [heq, abs_mul, abs_of_pos hp.phi_pos]
    have habs : |(x 2 - y 2) * x 1 + y 2 * (x 1 - y 1)| ≤
        |x 2 - y 2| * |x 1| + |y 2| * |x 1 - y 1| := by
      simpa only [abs_mul] using abs_add_le ((x 2 - y 2) * x 1) (y 2 * (x 1 - y 1))
    have h1 : |x 2 - y 2| * |x 1| + |y 2| * |x 1 - y 1| ≤
        ‖x - y‖ * (1 / 4) + (1 / 4) * ‖x - y‖ :=
      add_le_add (mul_le_mul (coord_sub_abs_le x y 2) hx_b.2.1 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hy_b.2.2 (coord_sub_abs_le x y 1) (abs_nonneg _) (by norm_num))
    calc
      p.φ * |(x 2 - y 2) * x 1 + y 2 * (x 1 - y 1)|
          ≤ p.φ * (‖x - y‖ * (1 / 4) + (1 / 4) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (habs.trans h1) hp.phi_pos.le
      _ = p.φ * (1 / 4 + 1 / 4) * ‖x - y‖ := by ring
  have hc0_lip : |adaptiveVectorField p q x 0 - adaptiveVectorField p q y 0| ≤ K0 * ‖x - y‖ := by
    simp only [adaptiveVectorField_zero]
    have heq : p.μ - adaptiveEffectiveRate p q x * x 1 * x 0 - p.μ * x 0 -
        (p.μ - adaptiveEffectiveRate p q y * y 1 * y 0 - p.μ * y 0) =
        (adaptiveEffectiveRate p q y * y 1 * y 0 - adaptiveEffectiveRate p q x * x 1 * x 0) -
        p.μ * (x 0 - y 0) := by ring
    rw [heq]
    have h1 : p.μ * |x 0 - y 0| ≤ p.μ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (coord_sub_abs_le x y 0) hp.mu_pos.le
    calc
      |(adaptiveEffectiveRate p q y * y 1 * y 0 - adaptiveEffectiveRate p q x * x 1 * x 0) -
          p.μ * (x 0 - y 0)|
          ≤ |adaptiveEffectiveRate p q y * y 1 * y 0 - adaptiveEffectiveRate p q x * x 1 * x 0| +
              |p.μ * (x 0 - y 0)| := abs_sub _ _
      _ = |adaptiveEffectiveRate p q x * x 1 * x 0 - adaptiveEffectiveRate p q y * y 1 * y 0| +
            p.μ * |x 0 - y 0| := by
          rw [abs_sub_comm, abs_mul, abs_of_pos hp.mu_pos]
      _ ≤ L_inf * ‖x - y‖ + p.μ * ‖x - y‖ := by linarith
      _ = K0 * ‖x - y‖ := by dsimp [K0]; ring
  have hc1_lip : |adaptiveVectorField p q x 1 - adaptiveVectorField p q y 1| ≤ K1 * ‖x - y‖ := by
    simp only [adaptiveVectorField_one]
    have heq : adaptiveEffectiveRate p q x * x 1 * x 0 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1 -
        (adaptiveEffectiveRate p q y * y 1 * y 0 + p.φ * y 2 * y 1 - (p.μ + p.γ) * y 1) =
        (adaptiveEffectiveRate p q x * x 1 * x 0 - adaptiveEffectiveRate p q y * y 1 * y 0) +
        (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - (p.μ + p.γ) * (x 1 - y 1) := by ring
    rw [heq]
    have h1_c1 : (p.μ + p.γ) * |x 1 - y 1| ≤ (p.μ + p.γ) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (coord_sub_abs_le x y 1) (add_pos hp.mu_pos hp.gamma_pos).le
    calc
      |(adaptiveEffectiveRate p q x * x 1 * x 0 - adaptiveEffectiveRate p q y * y 1 * y 0) +
          (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - (p.μ + p.γ) * (x 1 - y 1)|
          ≤ |(adaptiveEffectiveRate p q x * x 1 * x 0 - adaptiveEffectiveRate p q y * y 1 * y 0) +
              (p.φ * x 2 * x 1 - p.φ * y 2 * y 1)| + |(p.μ + p.γ) * (x 1 - y 1)| := abs_sub _ _
      _ ≤ |adaptiveEffectiveRate p q x * x 1 * x 0 - adaptiveEffectiveRate p q y * y 1 * y 0| +
            |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| + (p.μ + p.γ) * |x 1 - y 1| := by
          grw [abs_add_le, abs_mul, abs_of_pos (add_pos hp.mu_pos hp.gamma_pos)]
      _ ≤ L_inf * ‖x - y‖ + p.φ * (1 / 4 + 1 / 4) * ‖x - y‖ + (p.μ + p.γ) * ‖x - y‖ := by
          linarith
      _ = K1 * ‖x - y‖ := by dsimp [K1]; ring
  have hc2_lip : |adaptiveVectorField p q x 2 - adaptiveVectorField p q y 2| ≤ K2 * ‖x - y‖ := by
    simp only [adaptiveVectorField_two]
    have heq : p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2 -
        (p.γ * y 1 - p.φ * y 2 * y 1 - p.μ * y 2) =
        p.γ * (x 1 - y 1) - (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - p.μ * (x 2 - y 2) := by ring
    rw [heq]
    have h1 : p.γ * |x 1 - y 1| ≤ p.γ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (coord_sub_abs_le x y 1) hp.gamma_pos.le
    have h2 : p.μ * |x 2 - y 2| ≤ p.μ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left (coord_sub_abs_le x y 2) hp.mu_pos.le
    calc
      |p.γ * (x 1 - y 1) - (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - p.μ * (x 2 - y 2)|
          ≤ |p.γ * (x 1 - y 1) - (p.φ * x 2 * x 1 - p.φ * y 2 * y 1)| +
              |p.μ * (x 2 - y 2)| := abs_sub _ _
      _ ≤ |p.γ * (x 1 - y 1)| + |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| + |p.μ * (x 2 - y 2)| :=
            add_le_add_left (abs_sub _ _) _
      _ = p.γ * |x 1 - y 1| + |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| + p.μ * |x 2 - y 2| := by
          rw [abs_mul, abs_of_pos hp.gamma_pos, abs_mul, abs_of_pos hp.mu_pos]
      _ ≤ p.γ * ‖x - y‖ + p.φ * (1 / 4 + 1 / 4) * ‖x - y‖ + p.μ * ‖x - y‖ := by linarith
      _ = K2 * ‖x - y‖ := by dsimp [K2]; ring
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq_sum : (adaptiveVectorField p q x 0 - adaptiveVectorField p q y 0) ^ 2 +
      (adaptiveVectorField p q x 1 - adaptiveVectorField p q y 1) ^ 2 +
      (adaptiveVectorField p q x 2 - adaptiveVectorField p q y 2) ^ 2 ≤
      (K0 ^ 2 + K1 ^ 2 + K2 ^ 2) * ‖x - y‖ ^ 2 := by
    have ha0 : 0 ≤ |adaptiveVectorField p q x 0 - adaptiveVectorField p q y 0| := abs_nonneg _
    have ha1 : 0 ≤ |adaptiveVectorField p q x 1 - adaptiveVectorField p q y 1| := abs_nonneg _
    have ha2 : 0 ≤ |adaptiveVectorField p q x 2 - adaptiveVectorField p q y 2| := abs_nonneg _
    have h0 := sq_le_sq' (by linarith) hc0_lip
    have h1 := sq_le_sq' (by linarith) hc1_lip
    have h2 := sq_le_sq' (by linarith) hc2_lip
    rw [sq_abs] at h0 h1 h2
    linarith [show (K0 * ‖x - y‖) ^ 2 + (K1 * ‖x - y‖) ^ 2 + (K2 * ‖x - y‖) ^ 2 =
      (K0 ^ 2 + K1 ^ 2 + K2 ^ 2) * ‖x - y‖ ^ 2 by ring]
  calc
    Real.sqrt ((adaptiveVectorField p q x 0 - adaptiveVectorField p q y 0) ^ 2 +
        (adaptiveVectorField p q x 1 - adaptiveVectorField p q y 1) ^ 2 +
        (adaptiveVectorField p q x 2 - adaptiveVectorField p q y 2) ^ 2)
        ≤ Real.sqrt ((K0 ^ 2 + K1 ^ 2 + K2 ^ 2) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq_sum
    _ = Real.sqrt (K0 ^ 2 + K1 ^ 2 + K2 ^ 2) * Real.sqrt (‖x - y‖ ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = K_vec * ‖x - y‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Radially retracted adaptive SAR vector field `v ∘ centeredRadialRetraction afeState r`,
which is globally Lipschitz on `EuclideanSpace ℝ (Fin 3)` whenever `v` is Lipschitz on
`Metric.closedBall afeState r`. -/
def adaptiveRetractedVectorField (p : EpidemiologicalParams) (q : BehavioralParams)
    (r : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  (adaptiveVectorField p q) ∘ TauCeti.centeredRadialRetraction afeState r

lemma adaptiveRetractedVectorField_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveRetractedVectorField p q r x =
      adaptiveVectorField p q (TauCeti.centeredRadialRetraction afeState r x) :=
  rfl

lemma adaptiveRetractedVectorField_eq_of_mem_closedBall (p : EpidemiologicalParams)
    (q : BehavioralParams) {r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.closedBall afeState r) :
    adaptiveRetractedVectorField p q r x = adaptiveVectorField p q x := by
  rw [adaptiveRetractedVectorField_def, TauCeti.centeredRadialRetraction_of_mem_closedBall hx]

/-- Global flow on `EuclideanSpace ℝ (Fin 3)` generated by the radially retracted adaptive SAR
vector field around `afeState`. On `Metric.ball afeState r`, its orbits are exact integral
curves of `adaptiveVectorField p q`. -/
def adaptiveLocalFlow (p : EpidemiologicalParams) (q : BehavioralParams)
    {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r)) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (adaptiveRetractedVectorField p q r)
    (hLip.comp_centeredRadialRetraction hr)

lemma adaptiveLocalFlow_apply (p : EpidemiologicalParams) (q : BehavioralParams)
    {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveLocalFlow p q hr hLip t x =
      TauCeti.flowOfLipschitz (adaptiveRetractedVectorField p q r)
        (hLip.comp_centeredRadialRetraction hr) t x :=
  rfl

/-- While an orbit of `adaptiveLocalFlow` remains inside `Metric.ball afeState r`, it satisfies
the exact un-retracted adaptive SAR ODE `x'(t) = adaptiveVectorField p q (x(t))`. -/
theorem hasDerivAt_adaptiveLocalFlow (p : EpidemiologicalParams) (q : BehavioralParams)
    {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r))
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : adaptiveLocalFlow p q hr hLip t x ∈ Metric.ball afeState r) :
    HasDerivAt (fun s ↦ adaptiveLocalFlow p q hr hLip s x)
      (adaptiveVectorField p q (adaptiveLocalFlow p q hr hLip t x)) t := by
  have hd := TauCeti.hasDerivAt_flowOfLipschitz (hLip.comp_centeredRadialRetraction hr) x t
  change HasDerivAt (fun s ↦ adaptiveLocalFlow p q hr hLip s x)
    (adaptiveRetractedVectorField p q r (adaptiveLocalFlow p q hr hLip t x)) t at hd
  rwa [adaptiveRetractedVectorField_eq_of_mem_closedBall p q (Metric.ball_subset_closedBall
    ht)] at hd

/-- The addiction-free equilibrium `afeState` is fixed for all time by `adaptiveLocalFlow`. -/
theorem adaptiveLocalFlow_afe (p : EpidemiologicalParams) (q : BehavioralParams)
    {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r))
    (t : ℝ) :
    adaptiveLocalFlow p q hr hLip t afeState = afeState := by
  refine (TauCeti.forall_flowOfLipschitz_eq_self_iff
    (hLip.comp_centeredRadialRetraction hr) afeState).mpr ?_ t
  change adaptiveRetractedVectorField p q r afeState = 0
  rw [adaptiveRetractedVectorField_eq_of_mem_closedBall p q (Metric.mem_closedBall_self hr),
    adaptiveVectorField_afe]

/-- If an orbit of `adaptiveLocalFlow` reaches `afeState` at any time `s`, it equals `afeState`
for all `t : ℝ`. -/
theorem adaptiveLocalFlow_eq_self_of_eq_afe (p : EpidemiologicalParams) (q : BehavioralParams)
    {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r))
    {x : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hs : adaptiveLocalFlow p q hr hLip s x = afeState) (t : ℝ) :
    adaptiveLocalFlow p q hr hLip t x = afeState := by
  have hzero : adaptiveRetractedVectorField p q r
      (TauCeti.flowOfLipschitz (adaptiveRetractedVectorField p q r)
        (hLip.comp_centeredRadialRetraction hr) s x) = 0 := by
    have hs' : TauCeti.flowOfLipschitz (adaptiveRetractedVectorField p q r)
        (hLip.comp_centeredRadialRetraction hr) s x = afeState := hs
    rw [hs', adaptiveRetractedVectorField_eq_of_mem_closedBall p q (Metric.mem_closedBall_self hr),
      adaptiveVectorField_afe]
  have hx_eq : adaptiveLocalFlow p q hr hLip s x = x :=
    TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero
      (hLip.comp_centeredRadialRetraction hr) hzero s
  have ht_eq : adaptiveLocalFlow p q hr hLip t x = x :=
    TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero
      (hLip.comp_centeredRadialRetraction hr) hzero t
  exact ht_eq.trans (hx_eq.symm.trans hs)

/-- **Local positive invariance of `simplex3`**: any orbit starting in `simplex3` that stays in
`Metric.ball afeState r` (`r ≤ 1 / 4`) on `[0, t]` remains in `simplex3` at time `t`, and
preserves strict positivity `0 < x 1 → 0 < (φ t x) 1`. -/
theorem adaptiveLocalFlow_mem_simplex3 {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 4)
    {K : ℝ≥0} (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ simplex3) {t : ℝ} (ht : 0 ≤ t)
    (hball : ∀ τ ∈ Set.Icc 0 t, adaptiveLocalFlow p q hr_pos.le hLip τ x ∈ Metric.ball afeState r) :
    adaptiveLocalFlow p q hr_pos.le hLip t x ∈ simplex3 ∧
      (0 < x 1 → 0 < (adaptiveLocalFlow p q hr_pos.le hLip t x) 1) := by
  set φ := adaptiveLocalFlow p q hr_pos.le hLip
  rcases hx with ⟨hx0, hx1, hx2, hxsum⟩
  have ht_mem : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have hφ_cont : Continuous (fun τ ↦ φ τ x) := φ.continuous continuous_id continuous_const
  have hcoord_cont : ∀ i : Fin 3, Continuous (fun τ ↦ (φ τ x) i) := fun i ↦
    (coordCLM i).continuous.comp hφ_cont
  have hderiv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt (fun s ↦ φ s x) (adaptiveVectorField p q (φ τ x)) τ :=
    fun τ hτ ↦ hasDerivAt_adaptiveLocalFlow p q hr_pos.le hLip x (hball τ hτ)
  have hcoord_deriv : ∀ τ ∈ Set.Icc 0 t, ∀ i : Fin 3,
      HasDerivAt (fun s ↦ (φ s x) i) (adaptiveVectorField p q (φ τ x) i) τ := fun τ hτ i ↦
    (coordCLM i).hasFDerivAt.comp_hasDerivAt τ (hderiv τ hτ)
  have hy0_gt : ∀ τ ∈ Set.Icc 0 t, 3 / 4 < (φ τ x) 0 := fun τ hτ ↦ by
    have hb := Metric.mem_ball.mp (hball τ hτ)
    rw [dist_eq_norm] at hb
    have h0 : |(φ τ x) 0 - 1| < 1 / 4 := by
      simpa [afeState_zero] using (coord_sub_abs_le (φ τ x) afeState 0).trans_lt (hb.trans_le hr_le)
    linarith [(abs_lt.mp h0).1]
  have hy2_gt : ∀ τ ∈ Set.Icc 0 t, -(1 / 4) < (φ τ x) 2 := fun τ hτ ↦ by
    have hb := Metric.mem_ball.mp (hball τ hτ)
    rw [dist_eq_norm] at hb
    have h2 : |(φ τ x) 2| < 1 / 4 := by
      simpa [afeState_two] using (coord_sub_abs_le (φ τ x) afeState 2).trans_lt (hb.trans_le hr_le)
    exact (abs_lt.mp h2).1
  have hsum_t : (φ t x) 0 + (φ t x) 1 + (φ t x) 2 = 1 := by
    set E : ℝ → ℝ := fun τ ↦ ((φ τ x) 0 + (φ τ x) 1 + (φ τ x) 2 - 1) ^ 2
    have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
      ((((hcoord_cont 0).add (hcoord_cont 1)).add (hcoord_cont 2)).sub
        continuous_const).pow 2 |>.continuousOn
    have hE_deriv : ∀ τ ∈ Set.Ioo 0 t, DifferentiableAt ℝ E τ ∧ deriv E τ ≤ 0 * E τ := by
      intro τ hτ
      have hd := hcoord_deriv τ (Ioo_subset_Icc_self hτ)
      have hdz : HasDerivAt (fun s ↦ (φ s x) 0 + (φ s x) 1 + (φ s x) 2 - 1)
          (-p.μ * ((φ τ x) 0 + (φ τ x) 1 + (φ τ x) 2 - 1)) τ := by
        convert (((hd 0).add (hd 1)).add (hd 2)).sub_const 1 using 1
        rw [adaptiveVectorField_coord_sum]
        ring
      have hE_eq : HasDerivAt E (-2 * p.μ * E τ) τ := by
        convert hdz.pow 2 using 1
        dsimp [E]; ring
      refine ⟨hE_eq.differentiableAt, ?_⟩
      rw [hE_eq.deriv]
      have hEnn : 0 ≤ E τ := sq_nonneg _
      nlinarith [hp.mu_pos]
    have hE0 : E 0 = 0 := by
      dsimp [E]
      rw [φ.map_zero']
      have h0 : x 0 + x 1 + x 2 - 1 = 0 := by linarith
      rw [h0]
      norm_num
    have hEq := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun τ hτ ↦ (hE_deriv τ hτ).1) hE0 (fun τ _ ↦ sq_nonneg _)
      (fun τ hτ ↦ (hE_deriv τ hτ).2)
    have heq0 : E t = 0 := hEq ht_mem
    dsimp [E] at heq0
    linarith [sq_eq_zero_iff.mp heq0]
  have hy0_t : 0 ≤ (φ t x) 0 := by linarith [hy0_gt t ht_mem]
  rcases hx1.eq_or_lt with hx1_eq | hx1_pos
  · set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun τ ↦ !₂[1 - x 2 * Real.exp (-p.μ * τ), 0, x 2 * Real.exp (-p.μ * τ)]
    have hγ0 : γ 0 = x := by
      ext i
      fin_cases i
      · simp [γ]; linarith
      · simp [γ, ← hx1_eq]
      · simp [γ]
    have hx_ball : x ∈ Metric.ball afeState r := by
      have h0 := hball 0 ⟨le_rfl, ht⟩
      rwa [φ.map_zero'] at h0
    have hγ_ball : ∀ τ ≥ 0, γ τ ∈ Metric.closedBall afeState r := by
      intro τ hτ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hexp_le : Real.exp (-p.μ * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hp.mu_pos])
      have hnorm_γ : ‖γ τ - afeState‖ ^ 2 = 2 * (x 2 * Real.exp (-p.μ * τ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, γ, afeState_zero, afeState_one,
          afeState_two]
        simp
        ring
      have hnorm_x : ‖x - afeState‖ ^ 2 = 2 * x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, afeState_zero, afeState_one,
          afeState_two, Fin.isValue]
        have hx01 : x 0 - 1 = -x 2 := by linarith
        rw [hx01, ← hx1_eq]
        ring
      have hsq_le : ‖γ τ - afeState‖ ^ 2 ≤ ‖x - afeState‖ ^ 2 := by
        rw [hnorm_γ, hnorm_x]
        have habs : |x 2 * Real.exp (-p.μ * τ)| ≤ |x 2| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hexp_le
        have h1 : (x 2 * Real.exp (-p.μ * τ)) ^ 2 ≤ x 2 ^ 2 := sq_le_sq.mpr habs
        linarith
      have hnorm_le : ‖γ τ - afeState‖ ≤ ‖x - afeState‖ :=
        le_of_sq_le_sq hsq_le (norm_nonneg _)
      have hx_norm : ‖x - afeState‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx_ball
      exact hnorm_le.trans hx_norm.le
    have hγ_deriv : ∀ τ ≥ 0, HasDerivAt γ (adaptiveRetractedVectorField p q r (γ τ)) τ := by
      intro τ hτ
      rw [adaptiveRetractedVectorField_eq_of_mem_closedBall p q (hγ_ball τ hτ)]
      have hexp_d : HasDerivAt (fun s : ℝ ↦ x 2 * Real.exp (-p.μ * s))
          (-p.μ * (x 2 * Real.exp (-p.μ * τ))) τ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -p.μ * s) (-p.μ) τ := by
          simpa using (hasDerivAt_id τ).const_mul (-p.μ)
        convert hlin.exp.const_mul (x 2) using 1
        ring
      have hγ_eq : γ = fun s : ℝ ↦ afeState + (x 2 * Real.exp (-p.μ * s)) • !₂[-1, 0, 1] := by
        ext s i
        fin_cases i
        · simp [γ, afeState_zero]; ring
        · simp [γ, afeState_one]
        · simp [γ, afeState_two]
      rw [hγ_eq]
      convert (hexp_d.smul_const (!₂[-1, 0,
        1] : EuclideanSpace ℝ (Fin 3))).const_add afeState using 1
      ext i
      fin_cases i
      · simp [adaptiveVectorField_zero, afeState_zero, afeState_one]; ring
      · simp [adaptiveVectorField_one, afeState_one]
      · simp [adaptiveVectorField_two, afeState_one, afeState_two]
    have hφ_eq : φ t x = γ t := by
      have huniq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
        (hLip.comp_centeredRadialRetraction hr_pos.le)
        (s := Set.Ici 0) (fun τ hτ ↦ (hγ_deriv τ hτ).hasDerivWithinAt)
        (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
      rw [hγ0] at huniq
      exact huniq.symm
    refine ⟨⟨hy0_t, ?_, ?_, hsum_t⟩, fun hpos ↦ by linarith⟩
    · rw [hφ_eq]; dsimp only [γ]; rfl
    · rw [hφ_eq]; dsimp only [γ]; exact mul_nonneg hx2 (Real.exp_pos _).le
  · have hy1_pos : ∀ τ ∈ Set.Icc 0 t, 0 < (φ τ x) 1 := by
      by_contra hnot
      push Not at hnot
      set S : Set ℝ := {τ ∈ Set.Icc 0 t | (φ τ x) 1 ≤ 0}
      have hS_ne : S.Nonempty := hnot
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le (hcoord_cont 1) continuous_const)
      have hS_bdd : BddBelow S := ⟨0, fun τ hτ ↦ hτ.1.1⟩
      set t1 := sInf S
      have ht1_mem : t1 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht1_pos : 0 < t1 := by
        rcases ht1_mem.1.1.eq_or_lt with h0 | hpos
        · have h1 := ht1_mem.2
          rw [← h0, φ.map_zero'] at h1
          linarith
        · exact hpos
      have hy1_lt : ∀ τ ∈ Set.Ico 0 t1, 0 < (φ τ x) 1 := fun τ hτ ↦ by
        by_contra hle
        push Not at hle
        have hmem : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans ht1_mem.1.2⟩, hle⟩
        exact (csInf_le hS_bdd hmem).not_gt hτ.2
      set q1 : ℝ → ℝ := fun τ ↦
        adaptiveEffectiveRate p q (φ τ x) * (φ τ x) 0 + p.φ * (φ τ x) 2 - (p.μ + p.γ)
      set M1 : ℝ := p.φ / 4 + p.μ + p.γ
      have hq1_bound : ∀ τ ∈ Set.Ico 0 t1, -M1 ≤ q1 τ := fun τ hτ ↦ by
        have hτ_cc : τ ∈ Set.Icc 0 t := ⟨hτ.1, hτ.2.le.trans ht1_mem.1.2⟩
        have hy0 := hy0_gt τ hτ_cc
        have hy2 := hy2_gt τ hτ_cc
        have hrate_nn : 0 ≤ adaptiveEffectiveRate p q (φ τ x) := by
          rw [adaptiveEffectiveRate_def]
          set s_v := max ((φ τ x) 0) 0
          set a_v := max ((φ τ x) 1) 0
          set st_v := max ((φ τ x) 2) 0
          have hs_v : 0 < s_v := lt_of_lt_of_le (by norm_num) (hy0.le.trans (le_max_left _ _))
          have ha_v : 0 ≤ a_v := le_max_right _ _
          have hst_v : 0 ≤ st_v := le_max_right _ _
          have hcs := optimalContact_mem_Icc_of_s_pos p hq hs_v ha_v hst_v q.τ
          have hca_pos := staticAddictedContact_pos hq
          have hcr_pos : 0 < staticReformedContact q := by
            rw [staticReformedContact_eq hq]; exact staticSusceptibleContact_pos hq
          have hmean_nn : 0 ≤ meanContact q s_v a_v st_v (optimalContact p q s_v a_v st_v q.τ) := by
            rw [meanContact_def]
            exact add_nonneg (add_nonneg (mul_nonneg hs_v.le hcs.1) (mul_nonneg ha_v hca_pos.le))
              (mul_nonneg hst_v hcr_pos.le)
          have hmix_nn : 0 ≤ mixingFactor q (optimalContact p q s_v a_v st_v q.τ) s_v a_v st_v := by
            rw [mixingFactor_def]
            exact div_nonneg hcs.1 hmean_nn
          exact mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst_v).le) hmix_nn
        have h1 : 0 ≤ adaptiveEffectiveRate p q (φ τ x) * (φ τ x) 0 :=
          mul_nonneg hrate_nn (by linarith)
        have h2 : -(p.φ / 4) ≤ p.φ * (φ τ x) 2 := by nlinarith [hp.phi_pos]
        dsimp [q1, M1]
        linarith
      have hrate_eq : ∀ τ ∈ Set.Ico 0 t1, adaptiveEffectiveRate p q (φ τ x) =
          (p.μ - adaptiveVectorField p q (φ τ x) 0 - p.μ * (φ τ x) 0) /
            ((φ τ x) 1 * (φ τ x) 0) := fun τ hτ ↦ by
        have hτ_cc : τ ∈ Set.Icc 0 t := ⟨hτ.1, hτ.2.le.trans ht1_mem.1.2⟩
        have hy0 := hy0_gt τ hτ_cc
        have hy1 := hy1_lt τ hτ
        have hden : (φ τ x) 1 * (φ τ x) 0 ≠ 0 := mul_ne_zero hy1.ne' (by linarith)
        rw [adaptiveVectorField_zero]
        field_simp [hden]
        ring
      have hvec_cont : ContinuousOn (fun τ ↦ adaptiveVectorField p q (φ τ x)) (Set.Icc 0 t) :=
        hLip.continuousOn.comp hφ_cont.continuousOn
          (fun τ hτ ↦ Metric.ball_subset_closedBall (hball τ hτ))
      have hlower : ∀ b ∈ Set.Ioo 0 t1, x 1 * Real.exp (-(M1 * t1)) ≤ (φ b x) 1 := by
        intro b hb
        have hsub : Set.Icc 0 b ⊆ Set.Ico 0 t1 := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt hb.2⟩
        have hsub_cc : Set.Icc 0 b ⊆ Set.Icc 0 t := fun τ hτ ↦
          ⟨hτ.1, hτ.2.trans (hb.2.le.trans ht1_mem.1.2)⟩
        have hq1_cont : ContinuousOn q1 (Set.Icc 0 b) := by
          have hq1_eq : Set.EqOn q1 (fun τ ↦
              ((p.μ - adaptiveVectorField p q (φ τ x) 0 - p.μ * (φ τ x) 0) /
                ((φ τ x) 1 * (φ τ x) 0)) * (φ τ x) 0 + p.φ * (φ τ x) 2 - (p.μ + p.γ))
              (Set.Icc 0 b) := fun τ hτ ↦ by
            dsimp [q1]
            exact congrArg (fun r ↦ r * (φ τ x) 0 + p.φ * (φ τ x) 2 - (p.μ + p.γ))
              (hrate_eq τ (hsub hτ))
          refine ContinuousOn.congr ?_ hq1_eq
          have hφ0 : ContinuousOn (fun τ ↦ (φ τ x) 0) (Set.Icc 0 b) := (hcoord_cont 0).continuousOn
          have hφ1 : ContinuousOn (fun τ ↦ (φ τ x) 1) (Set.Icc 0 b) := (hcoord_cont 1).continuousOn
          have hφ2 : ContinuousOn (fun τ ↦ (φ τ x) 2) (Set.Icc 0 b) := (hcoord_cont 2).continuousOn
          have hv0 : ContinuousOn (fun τ ↦ adaptiveVectorField p q (φ τ x) 0) (Set.Icc 0 b) :=
            (coordCLM 0).continuous.comp_continuousOn (hvec_cont.mono hsub_cc)
          refine (((((continuousOn_const.sub hv0).sub (continuousOn_const.mul hφ0)).div
            (hφ1.mul hφ0) fun τ hτ ↦ ?_).mul hφ0).add
            (continuousOn_const.mul hφ2)).sub continuousOn_const
          exact mul_ne_zero (hy1_lt τ (hsub hτ)).ne' (by linarith [hy0_gt τ (hsub_cc hτ)])
        have hy1_cont : ContinuousOn (fun τ ↦ (φ τ x) 1) (Set.Icc 0 b) :=
          (hcoord_cont 1).continuousOn
        have hy1_deriv : ∀ τ ∈ Set.Ioo 0 b,
            HasDerivAt (fun s ↦ (φ s x) 1) (q1 τ * (φ τ x) 1) τ := fun τ hτ ↦ by
          have hd := hcoord_deriv τ (hsub_cc (Ioo_subset_Icc_self hτ)) 1
          convert hd using 1
          rw [adaptiveVectorField_one]
          dsimp [q1]
          ring
        have hq1_int : IntervalIntegrable (-q1) MeasureTheory.volume 0 b :=
          hq1_cont.neg.intervalIntegrable_of_Icc hb.1.le
        have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hb.1.le hy1_cont
          (hq1_cont.neg.mono Ioo_subset_Icc_self) hq1_int hy1_deriv
          (fun τ _ ↦ by dsimp [q1]; ring_nf; exact le_rfl)
        rw [φ.map_zero'] at hcomp
        have hint_le : ∫ τ in (0 : ℝ)..b, -q1 τ ≤ M1 * t1 := by
          have h1 : ∫ τ in (0 : ℝ)..b, -q1 τ ≤ ∫ _ in (0 : ℝ)..b, M1 :=
            intervalIntegral.integral_mono_on hb.1.le hq1_int
              intervalIntegrable_const fun τ hτ ↦ neg_le.mpr (hq1_bound τ (hsub hτ))
          have h2 : ∫ _ in (0 : ℝ)..b, M1 = M1 * b := by
            simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          have hM1_nn : 0 ≤ M1 := by
            dsimp [M1]; have := hp.phi_pos; have := hp.mu_pos; have := hp.gamma_pos; linarith
          have h3 : M1 * b ≤ M1 * t1 := mul_le_mul_of_nonneg_left hb.2.le hM1_nn
          linarith
        have hexp_ge : Real.exp (-(M1 * t1)) ≤ Real.exp (-(∫ τ in (0 : ℝ)..b, -q1 τ)) :=
          Real.exp_le_exp.mpr (neg_le_neg hint_le)
        calc
          x 1 * Real.exp (-(M1 * t1)) ≤ x 1 * Real.exp (-(∫ τ in (0 : ℝ)..b, -q1 τ)) :=
            mul_le_mul_of_nonneg_left hexp_ge hx1_pos.le
          _ ≤ (φ b x) 1 := hcomp
      have htend : Filter.Tendsto (fun b ↦ (φ b x) 1) (𝓝[<] t1) (𝓝 ((φ t1 x) 1)) :=
        (hcoord_cont 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ b in 𝓝[<] t1, x 1 * Real.exp (-(M1 * t1)) ≤ (φ b x) 1 := by
        filter_upwards [Ioo_mem_nhdsLT ht1_pos] with b hb
        exact hlower b hb
      have ht1_ge : x 1 * Real.exp (-(M1 * t1)) ≤ (φ t1 x) 1 :=
        ge_of_tendsto htend hev
      have hpos_t1 : 0 < x 1 * Real.exp (-(M1 * t1)) := mul_pos hx1_pos (Real.exp_pos _)
      linarith [ht1_mem.2]
    refine ⟨⟨hy0_t, (hy1_pos t ht_mem).le, ?_, hsum_t⟩, fun _ ↦ hy1_pos t ht_mem⟩
    set q2 : ℝ → ℝ := fun τ ↦ p.φ * (φ τ x) 1 + p.μ
    have hq2_cont : ContinuousOn q2 (Set.Icc 0 t) :=
      ((continuousOn_const.mul (hcoord_cont 1).continuousOn).add continuousOn_const)
    have hy2_cont : ContinuousOn (fun τ ↦ (φ τ x) 2) (Set.Icc 0 t) :=
      (hcoord_cont 2).continuousOn
    have hy2_deriv : ∀ τ ∈ Set.Ioo 0 t,
        HasDerivAt (fun s ↦ (φ s x) 2) (p.γ * (φ τ x) 1 - q2 τ * (φ τ x) 2) τ := fun τ hτ ↦ by
      have hd := hcoord_deriv τ (Ioo_subset_Icc_self hτ) 2
      convert hd using 1
      rw [adaptiveVectorField_two]
      dsimp [q2]
      ring
    have hineq2 : ∀ τ ∈ Set.Ioo 0 t,
        0 ≤ (p.γ * (φ τ x) 1 - q2 τ * (φ τ x) 2) + q2 τ * (φ τ x) 2 := fun τ hτ ↦ by
      have h1 : 0 ≤ p.γ * (φ τ x) 1 :=
        mul_nonneg hp.gamma_pos.le (hy1_pos τ (Ioo_subset_Icc_self hτ)).le
      linarith
    have hq2_int : IntervalIntegrable q2 MeasureTheory.volume 0 t :=
      hq2_cont.intervalIntegrable_of_Icc ht
    have hcomp2 := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hy2_cont
      (hq2_cont.mono Ioo_subset_Icc_self) hq2_int hy2_deriv hineq2
    rw [φ.map_zero'] at hcomp2
    exact (mul_nonneg hx2 (Real.exp_pos _).le).trans hcomp2




end Papers.arxiv_2607_00421

end
