module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36212.InverseOptimal

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Optimal GAS and Global Cost Minimality (Theorem 1)

Completion of Theorem 1 from
`3D_IOC_ACC_V2.tex` Section III:

1. **Global Asymptotic Stability**:
   - `isGASOnD_dampingFeedback`: Eq. (25) damping feedback renders `Θ = 0` GAS on `domainD`.
   - `isGASOnD_optimalFeedback`: Eq. (24) inverse-optimal feedback renders `Θ = 0` GAS on
     `domainD`.
2. **Global Inverse Optimality (Theorem 1 Step 3, Eqs. (22)–(38))**:
   - `tendsto_sphericalCLF_zero_of_hasTotalCost`: any admissible input with finite total cost
     automatically satisfies `V(Θ(t)) → 0` as `t → ∞`.
   - `hasTotalCost_ge_clf`: `J(u) ≥ V(Θ(t₀))` for every admissible input `(v, q, r̃)` in
     `domainD`.
   - `hasTotalCost_optimalFeedback`: `J(u*) = V(Θ(t₀))` along every optimal trajectory.
   - `hasTotalCost_eq_clf_iff_optimalFeedback`: `J(u) = V(Θ(t₀))` iff `(v, q, r̃) = (v*, q*, r̃*)`
     almost everywhere on `[t₀, ∞)`.

## Source correspondence

- `3D_IOC_ACC_V2.tex`, Section III,
  Theorem 1 (`\label{thm:IOC_3d}`, lines 271–432).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Real intervalIntegral
open scoped NNReal

namespace Papers.arxiv_2609_36212

/-! ## 1. Theorem 1: GAS of Damping and Optimal Feedback Laws -/

section Theorem1GAS

/-- **Theorem 1 (Damping Law Global Asymptotic Stability)**: under `dampingFeedback` (Eq. (25)),
`Θ = 0` is globally asymptotically stable on `domainD` in the sense of `IsGASOnD` (Definition 1). -/
theorem isGASOnD_dampingFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) :
    IsGASOnD (dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁)
      (dampingPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂)
      (dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) := by
  have hcont := continuousOn_dampingFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
    (k₅ := k₅) hμ₁ hμ₂ hμ₃ hε₁.continuousOn_domainD hε₂.continuousOn_domainD
    hε₃.continuousOn_domainD
  let V := sphericalCLF k₁ k₂ k₃ k₄ k₅
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    legendreFenchel w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| +
      legendreFenchel w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| +
      legendreFenchel w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|
  have hW_cont : ContinuousOn W domainSigma := by
    have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hc1 := (continuous_legendreFenchel hμ₁).comp_continuousOn ((hε₁.1.mul hnu1).abs)
    have hc2 := (continuous_legendreFenchel hμ₂).comp_continuousOn ((hε₂.1.mul hnu2).abs)
    have hc3 := (continuous_legendreFenchel hμ₃).comp_continuousOn ((hε₃.1.mul hnu3).abs)
    exact (hc1.add hc2).add hc3
  have hW_nonneg : ∀ Θ ∈ domainSigma, 0 ≤ W Θ := fun Θ _ ↦ by
    dsimp [W]
    exact add_nonneg
      (add_nonneg (legendreFenchel_nonneg hμ₁ (abs_nonneg _))
        (legendreFenchel_nonneg hμ₂ (abs_nonneg _)))
      (legendreFenchel_nonneg hμ₃ (abs_nonneg _))
  have hW_pos : ∀ Θ ∈ domainSigma, metricGaugeD Θ ≠ 0 → 0 < W Θ := by
    intro Θ hΘ hne
    have hΘ_ne : Θ ≠ 0 := fun h0 ↦ hne (h0 ▸ metricGaugeD_zero)
    have hnu_ne : nu1 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨ nu2 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨
        nu3 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hΘ_ne ((nu_eq_zero_iff hk₁ hk₂ hk₃ hk₄ hk₅ hΘ).mp hzero)
    dsimp [W]
    have hl1 := legendreFenchel_nonneg hμ₁ (abs_nonneg (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))
    have hl2 := legendreFenchel_nonneg hμ₂ (abs_nonneg (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))
    have hl3 := legendreFenchel_nonneg hμ₃ (abs_nonneg (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))
    rcases hnu_ne with h1 | h2 | h3
    · have hp : 0 < |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| :=
        abs_pos.mpr (mul_ne_zero (hε₁.2 Θ hΘ).ne' h1)
      linarith [legendreFenchel_pos hμ₁ hp]
    · have hp : 0 < |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| :=
        abs_pos.mpr (mul_ne_zero (hε₂.2 Θ hΘ).ne' h2)
      linarith [legendreFenchel_pos hμ₂ hp]
    · have hp : 0 < |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| :=
        abs_pos.mpr (mul_ne_zero (hε₃.2 Θ hΘ).ne' h3)
      linarith [legendreFenchel_pos hμ₃ hp]
  have hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      V Θ ≤ c → |dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0| ≤ B := by
    intro c hc
    let K : Set (EuclideanSpace ℝ (Fin 5)) := {Θ ∈ domainSigma | V Θ ≤ c}
    have hK_comp : IsCompact K := isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c
    let g : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
      ε₁ Θ * |dampingGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)|
    have hg_cont : ContinuousOn g K := by
      have hsub : K ⊆ openCylinderOmega := fun _ h ↦ domainSigma_subset_openCylinderOmega h.1
      have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub
      have hε_K : ContinuousOn ε₁ K := hε₁.1.mono fun _ h ↦ h.1
      exact hε_K.mul (((continuous_dampingGain hμ₁).comp_continuousOn (hε_K.mul hnu1)).abs)
    rcases K.eq_empty_or_nonempty with hemp | hK_ne
    · refine ⟨0, le_rfl, fun Θ hΘ hV ↦ ?_⟩
      exfalso
      have hmem : Θ ∈ K := ⟨domainD_subset_domainSigma hΘ, hV⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨M, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
      refine ⟨max (g M) 0, le_max_right _ _, fun Θ hΘ hV ↦ ?_⟩
      have heq : |dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0| = g Θ := by
        rw [dampingSurgeLaw_def]
        have hρ : Θ 0 ≠ 0 := hΘ.1.ne'
        have heq0 : (-Θ 0 * ε₁ Θ * dampingGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) / Θ 0 =
            -(ε₁ Θ * dampingGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) := by
          field_simp [hρ]
        rw [heq0, abs_neg, abs_mul, abs_of_pos (hε₁.pos_domainD hΘ)]
      rw [heq]
      exact (hM_max ⟨domainD_subset_domainSigma hΘ, hV⟩).trans (le_max_left _ _)
  exact isGASOnD_of_lyapunov_dissipation hk₁ hk₂ hk₃ hk₄ hk₅
    hcont.1 hcont.2.1 hcont.2.2.1 hsurge_bdd hW_cont hW_nonneg hW_pos fun Θ hΘ ↦ by
      rw [vdot_dampingFeedback hΘ.1.ne']

/-- **Theorem 1 (Optimal Feedback Global Asymptotic Stability)**: under `optimalFeedback`
(Eq. (24)), `Θ = 0` is globally asymptotically stable on `domainD` in the sense of `IsGASOnD`
(Definition 1). -/
theorem isGASOnD_optimalFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) :
    IsGASOnD (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁)
      (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂)
      (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) := by
  have hcont := continuousOn_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
    (k₅ := k₅) hμ₁ hμ₂ hμ₃ hε₁.continuousOn_domainD hε₂.continuousOn_domainD
    hε₃.continuousOn_domainD
  let V := sphericalCLF k₁ k₂ k₃ k₄ k₅
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    legendreFenchel w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| +
      legendreFenchel w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| +
      legendreFenchel w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|
  have hW_cont : ContinuousOn W domainSigma := by
    have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hc1 := (continuous_legendreFenchel hμ₁).comp_continuousOn ((hε₁.1.mul hnu1).abs)
    have hc2 := (continuous_legendreFenchel hμ₂).comp_continuousOn ((hε₂.1.mul hnu2).abs)
    have hc3 := (continuous_legendreFenchel hμ₃).comp_continuousOn ((hε₃.1.mul hnu3).abs)
    exact (hc1.add hc2).add hc3
  have hW_nonneg : ∀ Θ ∈ domainSigma, 0 ≤ W Θ := fun Θ _ ↦ by
    dsimp [W]
    exact add_nonneg
      (add_nonneg (legendreFenchel_nonneg hμ₁ (abs_nonneg _))
        (legendreFenchel_nonneg hμ₂ (abs_nonneg _)))
      (legendreFenchel_nonneg hμ₃ (abs_nonneg _))
  have hW_pos : ∀ Θ ∈ domainSigma, metricGaugeD Θ ≠ 0 → 0 < W Θ := by
    intro Θ hΘ hne
    have hΘ_ne : Θ ≠ 0 := fun h0 ↦ hne (h0 ▸ metricGaugeD_zero)
    have hnu_ne : nu1 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨ nu2 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨
        nu3 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hΘ_ne ((nu_eq_zero_iff hk₁ hk₂ hk₃ hk₄ hk₅ hΘ).mp hzero)
    dsimp [W]
    have hl1 := legendreFenchel_nonneg hμ₁ (abs_nonneg (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))
    have hl2 := legendreFenchel_nonneg hμ₂ (abs_nonneg (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))
    have hl3 := legendreFenchel_nonneg hμ₃ (abs_nonneg (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))
    rcases hnu_ne with h1 | h2 | h3
    · have hp : 0 < |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| :=
        abs_pos.mpr (mul_ne_zero (hε₁.2 Θ hΘ).ne' h1)
      linarith [legendreFenchel_pos hμ₁ hp]
    · have hp : 0 < |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| :=
        abs_pos.mpr (mul_ne_zero (hε₂.2 Θ hΘ).ne' h2)
      linarith [legendreFenchel_pos hμ₂ hp]
    · have hp : 0 < |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| :=
        abs_pos.mpr (mul_ne_zero (hε₃.2 Θ hΘ).ne' h3)
      linarith [legendreFenchel_pos hμ₃ hp]
  have hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      V Θ ≤ c → |optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0| ≤ B := by
    intro c hc
    let K : Set (EuclideanSpace ℝ (Fin 5)) := {Θ ∈ domainSigma | V Θ ≤ c}
    have hK_comp : IsCompact K := isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c
    let g : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
      ε₁ Θ * |optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)|
    have hg_cont : ContinuousOn g K := by
      have hsub : K ⊆ openCylinderOmega := fun _ h ↦ domainSigma_subset_openCylinderOmega h.1
      have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub
      have hε_K : ContinuousOn ε₁ K := hε₁.1.mono fun _ h ↦ h.1
      exact hε_K.mul (((continuous_optimalGain hμ₁).comp_continuousOn (hε_K.mul hnu1)).abs)
    rcases K.eq_empty_or_nonempty with hemp | hK_ne
    · refine ⟨0, le_rfl, fun Θ hΘ hV ↦ ?_⟩
      exfalso
      have hmem : Θ ∈ K := ⟨domainD_subset_domainSigma hΘ, hV⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨M, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
      refine ⟨max (g M) 0, le_max_right _ _, fun Θ hΘ hV ↦ ?_⟩
      have heq : |optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0| = g Θ := by
        rw [optimalSurgeLaw_def]
        have hρ : Θ 0 ≠ 0 := hΘ.1.ne'
        have heq0 : (-Θ 0 * ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) / Θ 0 =
            -(ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) := by
          field_simp [hρ]
        rw [heq0, abs_neg, abs_mul, abs_of_pos (hε₁.pos_domainD hΘ)]
      rw [heq]
      exact (hM_max ⟨domainD_subset_domainSigma hΘ, hV⟩).trans (le_max_left _ _)
  exact isGASOnD_of_lyapunov_dissipation hk₁ hk₂ hk₃ hk₄ hk₅
    hcont.1 hcont.2.1 hcont.2.2.1 hsurge_bdd hW_cont hW_nonneg hW_pos fun Θ hΘ ↦ by
      have hle := (vdot_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
        hμ₁ hμ₂ hμ₃ hΘ.1 (hε₁.pos_domainD hΘ) (hε₂.pos_domainD hΘ) (hε₃.pos_domainD hΘ)).2.2
      refine hle.trans (neg_le_neg ?_)
      dsimp [W]
      rw [runningCost_def, abs_mul, abs_of_pos (hε₁.pos_domainD hΘ),
        abs_mul, abs_of_pos (hε₂.pos_domainD hΘ), abs_mul, abs_of_pos (hε₃.pos_domainD hΘ)]

end Theorem1GAS

/-! ## 2. Global Optimality `J(u) ≥ V(Θ(t₀)) = J(u*)` and Equality Rigidity -/

section GlobalOptimality

private lemma intervalIntegral_vdot_eq_sub {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal}
    {μ₁ μ₂ μ₃ : ℝ → ℝ} (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {t₀ : ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ}
    (hadm : IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde)
    (hint : ∀ T ≥ t₀, IntervalIntegrable
      (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t))
      volume t₀ T)
    {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    ∫ t in a..b,
      (nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) + nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t +
        nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t) =
      sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ b) - sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ a) := by
  let V := sphericalCLF k₁ k₂ k₃ k₄ k₅
  let Vdot : ℝ → ℝ := fun t ↦
    nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) + nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t +
      nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t
  have hV_deriv : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ Θ) (Vdot t) (Ici t₀) t := fun t ht ↦
    hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
      (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hadm.1 t ht)))
      (hadm.2.1 t ht)
  have hV_cont : ContinuousOn (V ∘ Θ) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ (hV_deriv t (ha.trans ht.1)).continuousWithinAt.mono fun _ hs ↦ ha.trans hs.1
  have hVdot_ae : ∀ t ∈ Ioo a b, deriv (V ∘ Θ) t = Vdot t := fun t ht ↦
    ((hV_deriv t (ha.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt ht.1))).deriv
  have hint_ab : IntervalIntegrable
      (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t))
      volume a b :=
    (hint a ha).symm.trans (hint b (ha.trans hab))
  have hmeas_deriv : AEStronglyMeasurable (deriv (V ∘ Θ)) (volume.restrict (uIoc a b)) :=
    (measurable_deriv (V ∘ Θ)).aestronglyMeasurable
  have hmeas_Vdot : AEStronglyMeasurable Vdot (volume.restrict (uIoc a b)) := by
    refine hmeas_deriv.congr ?_
    rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hVdot_ae t ht
  have hint_Vdot : IntervalIntegrable Vdot volume a b := by
    refine hint_ab.mono_fun hmeas_Vdot ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : t₀ ≤ t := ha.trans ht.1.le
    have hΘt := hadm.1 t ht0
    have hsc_nn := stageCost_nonneg (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
      hμ₁ hμ₂ hμ₃ hΘt.1 (hε₁.pos_domainD hΘt) (hε₂.pos_domainD hΘt) (hε₃.pos_domainD hΘt)
      (hadm.2.2.1 t ht0) (hadm.2.2.2.1 t ht0) (hadm.2.2.2.2 t ht0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
    exact abs_vdot_le_stageCost hμ₁ hμ₂ hμ₃ hΘt.1
      (hε₁.pos_domainD hΘt) (hε₂.pos_domainD hΘt) (hε₃.pos_domainD hΘt)
      (hadm.2.2.1 t ht0) (hadm.2.2.2.1 t ht0) (hadm.2.2.2.2 t ht0)
  have hderiv_Ioo : ∀ t ∈ Ioo (min a b) (max a b), HasDerivWithinAt (V ∘ Θ) (Vdot t) (Ioi t) t := by
    intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact ((hV_deriv t (ha.trans ht.1.le)).hasDerivAt
      (Ici_mem_nhds (ha.trans_lt ht.1))).hasDerivWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hV_cont hderiv_Ioo hint_Vdot

/-- **Automatic asymptotic stability of finite-cost trajectories**: any admissible input trajectory
with finite total cost `HasTotalCost ... J` automatically satisfies `V(Θ(t)) → 0` as `t → ∞`. -/
theorem tendsto_sphericalCLF_zero_of_hasTotalCost
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {t₀ J : ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ}
    (hadm : IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde)
    (hJ : HasTotalCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde J) :
    Tendsto (fun t ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t)) atTop (𝓝 0) := by
  let V := sphericalCLF k₁ k₂ k₃ k₄ k₅
  let S := fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t)
  let Vdot := fun t ↦ nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) +
    nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t
  have hS_nn : ∀ t ≥ t₀, 0 ≤ S t := fun t ht ↦
    stageCost_nonneg hμ₁ hμ₂ hμ₃ (hadm.1 t ht).1 (hε₁.pos_domainD (hadm.1 t ht))
      (hε₂.pos_domainD (hadm.1 t ht)) (hε₃.pos_domainD (hadm.1 t ht))
      (hadm.2.2.1 t ht) (hadm.2.2.2.1 t ht) (hadm.2.2.2.2 t ht)
  have hV_nonneg : ∀ t : ℝ, 0 ≤ V (Θ t) := fun t ↦ by dsimp [V]; rw [sphericalCLF_def]; positivity
  have hV_sub_le : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b → |V (Θ b) - V (Θ a)| ≤ ∫ t in a..b, S t := by
    intro a b ha hab
    rw [← intervalIntegral_vdot_eq_sub hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hJ.1 ha hab]
    have hint_ab : IntervalIntegrable S volume a b := (hJ.1 a ha).symm.trans (hJ.1 b (ha.trans hab))
    have hint_Vdot : IntervalIntegrable Vdot volume a b := by
      have hmeas : AEStronglyMeasurable Vdot (volume.restrict (uIoc a b)) := by
        have hV_deriv : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ Θ) (Vdot t) (Ici t₀) t := fun t ht ↦
          hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
            (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hadm.1 t ht)))
            (hadm.2.1 t ht)
        refine (measurable_deriv (V ∘ Θ)).aestronglyMeasurable.congr ?_
        rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ((hV_deriv t (ha.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt ht.1))).deriv
      refine hint_ab.mono_fun hmeas ?_
      rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : t₀ ≤ t := ha.trans ht.1.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hS_nn t ht0)]
      exact abs_vdot_le_stageCost hμ₁ hμ₂ hμ₃ (hadm.1 t ht0).1 (hε₁.pos_domainD (hadm.1 t ht0))
        (hε₂.pos_domainD (hadm.1 t ht0)) (hε₃.pos_domainD (hadm.1 t ht0))
        (hadm.2.2.1 t ht0) (hadm.2.2.2.1 t ht0) (hadm.2.2.2.2 t ht0)
    have hnorm : |∫ t in a..b, Vdot t| ≤ ∫ t in a..b, |Vdot t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := Vdot) (μ := volume) hab
    have hle_int := intervalIntegral.integral_mono_on hab hint_Vdot.norm hint_ab fun t ht ↦ by
      have ht0 : t₀ ≤ t := ha.trans ht.1
      rw [Real.norm_eq_abs]
      exact abs_vdot_le_stageCost hμ₁ hμ₂ hμ₃ (hadm.1 t ht0).1 (hε₁.pos_domainD (hadm.1 t ht0))
        (hε₂.pos_domainD (hadm.1 t ht0)) (hε₃.pos_domainD (hadm.1 t ht0))
        (hadm.2.2.1 t ht0) (hadm.2.2.2.1 t ht0) (hadm.2.2.2.2 t ht0)
    exact hnorm.trans hle_int
  have hI_le_J : ∀ T ≥ t₀, ∫ t in t₀..T, S t ≤ J := fun T hT ↦ by
    have hmono : MonotoneOn (fun U ↦ ∫ t in t₀..U, S t) (Ici t₀) := fun a ha b hb hab ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hJ.1 a ha)
        ((hJ.1 a ha).symm.trans (hJ.1 b hb))
      have hnn : 0 ≤ ∫ t in a..b, S t := intervalIntegral.integral_nonneg hab fun t ht ↦
        hS_nn t (ha.trans ht.1)
      linarith
    exact ge_of_tendsto hJ.2 (by
      filter_upwards [eventually_ge_atTop T] with U hU
      exact hmono hT (hT.trans hU) hU)
  have hV_bdd : ∀ t ≥ t₀, V (Θ t) ≤ V (Θ t₀) + J := fun t ht ↦ by
    have hsub := (le_abs_self _).trans (hV_sub_le le_rfl ht)
    linarith [hI_le_J t ht]
  have hJ_nn : 0 ≤ J := by
    have hI0 : (∫ t in t₀..t₀, S t) = 0 := intervalIntegral.integral_same
    linarith [hI_le_J t₀ le_rfl]
  have hV_cauchy : CauchySeq (fun t ↦ V (Θ t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hIc : CauchySeq (fun T ↦ ∫ t in t₀..T, S t) := hJ.2.cauchySeq
    rw [Metric.cauchySeq_iff] at hIc
    obtain ⟨N, hN⟩ := hIc ε hε
    refine ⟨max N t₀, fun a ha b hb ↦ ?_⟩
    rcases le_total a b with hab | hba
    · have haN : N ≤ a := (le_max_left N t₀).trans ha
      have hbN : N ≤ b := (le_max_left N t₀).trans hb
      have ha0 : t₀ ≤ a := (le_max_right N t₀).trans ha
      have hdist_int : dist (∫ t in t₀..b, S t) (∫ t in t₀..a, S t) < ε := hN b hbN a haN
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hJ.1 a ha0)
        ((hJ.1 a ha0).symm.trans (hJ.1 b (ha0.trans hab)))
      have hnn : 0 ≤ ∫ t in a..b, S t := intervalIntegral.integral_nonneg hab fun t ht ↦
        hS_nn t (ha0.trans ht.1)
      have heq_int : ∫ t in a..b, S t = dist (∫ t in t₀..b, S t) (∫ t in t₀..a, S t) := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      rw [dist_comm, Real.dist_eq]
      exact (hV_sub_le ha0 hab).trans_lt (heq_int ▸ hdist_int)
    · have haN : N ≤ a := (le_max_left N t₀).trans ha
      have hbN : N ≤ b := (le_max_left N t₀).trans hb
      have hb0 : t₀ ≤ b := (le_max_right N t₀).trans hb
      have hdist_int : dist (∫ t in t₀..a, S t) (∫ t in t₀..b, S t) < ε := hN a haN b hbN
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hJ.1 b hb0)
        ((hJ.1 b hb0).symm.trans (hJ.1 a (hb0.trans hba)))
      have hnn : 0 ≤ ∫ t in b..a, S t := intervalIntegral.integral_nonneg hba fun t ht ↦
        hS_nn t (hb0.trans ht.1)
      have heq_int : ∫ t in b..a, S t = dist (∫ t in t₀..a, S t) (∫ t in t₀..b, S t) := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      rw [Real.dist_eq]
      exact (hV_sub_le hb0 hba).trans_lt (heq_int ▸ hdist_int)
  obtain ⟨Vinf, hV_lim⟩ := cauchySeq_tendsto_of_complete hV_cauchy
  have hVinf_nn : 0 ≤ Vinf := ge_of_tendsto hV_lim (Eventually.of_forall hV_nonneg)
  rcases eq_or_lt_of_le hVinf_nn with hzero | hpos
  · exact hzero ▸ hV_lim
  · exfalso
    let c₀ : ℝ := Vinf / 2
    let c₁ : ℝ := V (Θ t₀) + J
    let A : Set (EuclideanSpace ℝ (Fin 5)) := {Θx ∈ domainSigma | c₀ ≤ V Θx ∧ V Θx ≤ c₁}
    have hKc : IsCompact {Θx ∈ domainSigma | V Θx ≤ c₁} :=
      isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c₁
    have hV_cont_K : ContinuousOn V {Θx ∈ domainSigma | V Θx ≤ c₁} :=
      (contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).continuousOn.mono
        fun _ h ↦ domainSigma_subset_openCylinderOmega h.1
    have hA_comp : IsCompact A := by
      refine hKc.of_isClosed_subset ?_ fun _ h ↦ ⟨h.1, h.2.2⟩
      have heq : A = {Θx ∈ domainSigma | V Θx ≤ c₁} ∩ V ⁻¹' Ici c₀ := by
        ext Θx; exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩
      rw [heq]
      exact hV_cont_K.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici
    let lfn := runningCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
    have hl_cont : ContinuousOn lfn domainSigma := by
      have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
      have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
      have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
      exact (((continuous_legendreFenchel hμ₁).comp_continuousOn (hε₁.1.mul hnu1.abs)).add
        ((continuous_legendreFenchel hμ₂).comp_continuousOn (hε₂.1.mul hnu2.abs))).add
        ((continuous_legendreFenchel hμ₃).comp_continuousOn (hε₃.1.mul hnu3.abs))
    have hl_pos : ∀ Θx ∈ A, 0 < lfn Θx := by
      intro Θx hΘx
      have hΘx_ne : Θx ≠ 0 := by
        intro h0
        have hV0 : sphericalCLF k₁ k₂ k₃ k₄ k₅ Θx = 0 := by
          rw [h0]; exact sphericalCLF_zero k₁ k₂ k₃ k₄ k₅
        have hc0_le : Vinf / 2 ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θx := hΘx.2.1
        linarith
      have hnu_ne : nu1 k₁ k₂ k₃ k₄ k₅ Θx ≠ 0 ∨ nu2 k₁ k₂ k₃ k₄ k₅ Θx ≠ 0 ∨
          nu3 k₁ k₂ k₃ k₄ k₅ Θx ≠ 0 := by
        by_contra hzero; push Not at hzero
        exact hΘx_ne ((nu_eq_zero_iff hk₁ hk₂ hk₃ hk₄ hk₅ hΘx.1).mp hzero)
      have hl1 := legendreFenchel_nonneg hμ₁
        (mul_nonneg (hε₁.2 Θx hΘx.1).le (abs_nonneg (nu1 k₁ k₂ k₃ k₄ k₅ Θx)))
      have hl2 := legendreFenchel_nonneg hμ₂
        (mul_nonneg (hε₂.2 Θx hΘx.1).le (abs_nonneg (nu2 k₁ k₂ k₃ k₄ k₅ Θx)))
      have hl3 := legendreFenchel_nonneg hμ₃
        (mul_nonneg (hε₃.2 Θx hΘx.1).le (abs_nonneg (nu3 k₁ k₂ k₃ k₄ k₅ Θx)))
      dsimp [lfn]; rw [runningCost_def]
      rcases hnu_ne with h1 | h2 | h3
      · linarith [legendreFenchel_pos hμ₁ (mul_pos (hε₁.2 Θx hΘx.1) (abs_pos.mpr h1))]
      · linarith [legendreFenchel_pos hμ₂ (mul_pos (hε₂.2 Θx hΘx.1) (abs_pos.mpr h2))]
      · linarith [legendreFenchel_pos hμ₃ (mul_pos (hε₃.2 Θx hΘx.1) (abs_pos.mpr h3))]
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hV_lim) (Vinf / 2) (half_pos hpos)
    let T₁ : ℝ := max T₀ t₀
    have hA_ne : A.Nonempty := by
      refine ⟨Θ T₁, domainD_subset_domainSigma (hadm.1 T₁ (le_max_right _ _)), ?_,
        hV_bdd T₁ (le_max_right _ _)⟩
      have hdist := hT₀ T₁ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      dsimp [c₀]; linarith
    obtain ⟨Θmin, hΘmin, hmin⟩ :=
      hA_comp.exists_isMinOn hA_ne (hl_cont.mono fun _ h ↦ h.1)
    let η : ℝ := lfn Θmin
    have hη_pos : 0 < η := hl_pos Θmin hΘmin
    let T₂ : ℝ := T₁ + (J + 1) / η
    have hT₁₂ : T₁ ≤ T₂ := by
      dsimp [T₂]
      have : 0 ≤ (J + 1) / η := div_nonneg (by linarith) hη_pos.le
      linarith
    have hint_12 : IntervalIntegrable S volume T₁ T₂ :=
      (hJ.1 T₁ (le_max_right _ _)).symm.trans (hJ.1 T₂ ((le_max_right _ _).trans hT₁₂))
    have hlow_int : η * (T₂ - T₁) ≤ ∫ t in T₁..T₂, S t := by
      calc η * (T₂ - T₁) = ∫ _ in T₁..T₂, η := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in T₁..T₂, S t := by
            refine intervalIntegral.integral_mono_on hT₁₂ intervalIntegrable_const hint_12
              fun t ht ↦ ?_
            have ht0 : t₀ ≤ t := (le_max_right T₀ t₀).trans ht.1
            have hdist := hT₀ t ((le_max_left T₀ t₀).trans ht.1)
            rw [Real.dist_eq, abs_lt] at hdist
            have hΘt_A : Θ t ∈ A := ⟨domainD_subset_domainSigma (hadm.1 t ht0),
              by dsimp [c₀]; linarith, hV_bdd t ht0⟩
            have hle_l : η ≤ lfn (Θ t) := hmin hΘt_A
            have hm1 := hμ₁.isClassKInfOn.nonneg
              ⟨div_nonneg (abs_nonneg _) (mul_pos (hε₁.pos_domainD (hadm.1 t ht0))
                (hadm.1 t ht0).1).le, hadm.2.2.1 t ht0⟩
            have hm2 := hμ₂.isClassKInfOn.nonneg
              ⟨div_nonneg (abs_nonneg _) (hε₂.pos_domainD (hadm.1 t ht0)).le, hadm.2.2.2.1 t ht0⟩
            have hm3 := hμ₃.isClassKInfOn.nonneg
              ⟨div_nonneg (abs_nonneg _) (hε₃.pos_domainD (hadm.1 t ht0)).le, hadm.2.2.2.2 t ht0⟩
            dsimp [S]; rw [stageCost_def]; dsimp [lfn] at hle_l; linarith
    have hη_eq : η * (T₂ - T₁) = J + 1 := by
      dsimp [T₂]
      rw [show T₁ + (J + 1) / η - T₁ = (J + 1) / η by ring, mul_div_cancel₀ _ hη_pos.ne']
    have hsub_le : ∫ t in T₁..T₂, S t ≤ J := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hJ.1 T₁ (le_max_right _ _)) hint_12
      have hnn : 0 ≤ ∫ t in t₀..T₁, S t := intervalIntegral.integral_nonneg (le_max_right _ _)
        fun t ht ↦ hS_nn t ht.1
      linarith [hI_le_J T₂ ((le_max_right _ _).trans hT₁₂)]
    linarith

private lemma intervalIntegral_vdot_add_stageCost {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal}
    {μ₁ μ₂ μ₃ : ℝ → ℝ} (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {t₀ : ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ}
    (hadm : IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde)
    (hint : ∀ T ≥ t₀, IntervalIntegrable
      (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t))
      volume t₀ T)
    {T : ℝ} (hT : t₀ ≤ T) :
    ∫ t in t₀..T,
      (stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t) +
        (nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) + nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t +
          nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t)) =
      (∫ t in t₀..T, stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
        (Θ t) (v t) (q t) (rTilde t)) -
        (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) - sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T)) := by
  let Vdot : ℝ → ℝ := fun t ↦ nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) +
    nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t
  have hint_Vdot : IntervalIntegrable Vdot volume t₀ T := by
    have hmeas : AEStronglyMeasurable Vdot (volume.restrict (uIoc t₀ T)) := by
      have hV_deriv : ∀ t ≥ t₀,
          HasDerivWithinAt (sphericalCLF k₁ k₂ k₃ k₄ k₅ ∘ Θ) (Vdot t) (Ici t₀) t :=
        fun t ht ↦ hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
          (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hadm.1 t ht)))
          (hadm.2.1 t ht)
      refine (measurable_deriv (sphericalCLF k₁ k₂ k₃ k₄ k₅ ∘ Θ)).aestronglyMeasurable.congr ?_
      rw [uIoc_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ((hV_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).deriv
    refine (hint T hT).mono_fun hmeas ?_
    rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsc_nn := stageCost_nonneg (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
      hμ₁ hμ₂ hμ₃ (hadm.1 t ht.1.le).1
      (hε₁.pos_domainD (hadm.1 t ht.1.le)) (hε₂.pos_domainD (hadm.1 t ht.1.le))
      (hε₃.pos_domainD (hadm.1 t ht.1.le)) (hadm.2.2.1 t ht.1.le)
      (hadm.2.2.2.1 t ht.1.le) (hadm.2.2.2.2 t ht.1.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
    exact abs_vdot_le_stageCost hμ₁ hμ₂ hμ₃ (hadm.1 t ht.1.le).1
      (hε₁.pos_domainD (hadm.1 t ht.1.le)) (hε₂.pos_domainD (hadm.1 t ht.1.le))
      (hε₃.pos_domainD (hadm.1 t ht.1.le)) (hadm.2.2.1 t ht.1.le)
      (hadm.2.2.2.1 t ht.1.le) (hadm.2.2.2.2 t ht.1.le)
  rw [intervalIntegral.integral_add (hint T hT) hint_Vdot,
    intervalIntegral_vdot_eq_sub hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hint le_rfl hT]
  ring

/-- **Theorem 1 Step 3 (Global Optimality `J(u) ≥ V(Θ(t₀))`)**: for every admissible control
input `(v, q, r̃)` on `[t₀, ∞)` inside `domainD` with finite cost `HasTotalCost ... J`, one has
`V(Θ(t₀)) ≤ J`. -/
theorem hasTotalCost_ge_clf
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {t₀ J : ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ}
    (hadm : IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde)
    (hJ : HasTotalCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde J) :
    sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) ≤ J := by
  have hlimV := tendsto_sphericalCLF_zero_of_hasTotalCost hk₁ hk₂ hk₃ hk₄ hk₅
    hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hJ
  have hlow : ∀ T ≥ t₀, sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) -
      sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T) ≤
      ∫ t in t₀..T, stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
        (Θ t) (v t) (q t) (rTilde t) := by
    intro T hT
    have heq := intervalIntegral_vdot_add_stageCost hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hJ.1 hT
    have hnn : 0 ≤ ∫ t in t₀..T,
        (stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t) +
          (nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) + nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t +
            nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t)) := by
      refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
      have hge := (stageCost_ge_neg_vdot (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
        hμ₁ hμ₂ hμ₃ (hadm.1 t ht.1).1
        (hε₁.pos_domainD (hadm.1 t ht.1)) (hε₂.pos_domainD (hadm.1 t ht.1))
        (hε₃.pos_domainD (hadm.1 t ht.1)) (hadm.2.2.1 t ht.1)
        (hadm.2.2.2.1 t ht.1) (hadm.2.2.2.2 t ht.1)).1
      linarith
    linarith
  have hlim_diff : Tendsto (fun T : ℝ ↦
      sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) - sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T))
      atTop (𝓝 (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlimV
  exact le_of_tendsto_of_tendsto hlim_diff hJ.2
    (eventually_ge_atTop t₀ |>.mono fun T hT ↦ hlow T hT)

/-- **Theorem 1 Step 3 (Optimal Value Attainment `J(u*) = V(Θ(t₀))`)**: along any trajectory of
the inverse-optimal feedback `(v*, q*, r̃*)` starting in `domainD`, the control input is admissible
and achieves exact total cost `V(Θ(t₀))`. -/
theorem hasTotalCost_optimalFeedback
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {t₀ : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hΘ : IsClosedLoopTrajectoryFrom
      (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁)
      (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂)
      (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) t₀ Θ) :
    let v := fun t ↦ optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ (Θ t)
    let q := fun t ↦ optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ (Θ t)
    let rT := fun t ↦ optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ (Θ t)
    IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ v q rT ∧
      HasTotalCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ t₀ Θ v q rT
        (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀)) := by
  dsimp only
  let vLaw := optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁
  let qLaw := optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂
  let rLaw := optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃
  have hadm : IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ (fun t ↦ vLaw (Θ t))
      (fun t ↦ qLaw (Θ t)) (fun t ↦ rLaw (Θ t)) := by
    refine ⟨hΘ.1, hΘ.2, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have heq : |vLaw (Θ t)| / (ε₁ (Θ t) * Θ t 0) =
          invDerivPenalty w₁ μ₁ (ε₁ (Θ t) * |nu1 k₁ k₂ k₃ k₄ k₅ (Θ t)|) := by
        dsimp [vLaw]; rw [optimalSurgeLaw_def, abs_mul, abs_mul, abs_neg,
          abs_of_pos (hΘ.1 t ht).1, abs_of_pos (hε₁.pos_domainD (hΘ.1 t ht)),
          abs_optimalGain hμ₁, abs_mul, abs_of_pos (hε₁.pos_domainD (hΘ.1 t ht))]
        field_simp [(hε₁.pos_domainD (hΘ.1 t ht)).ne', (hΘ.1 t ht).1.ne']
      rw [heq]; exact (hμ₁.invDerivPenalty_mem_penaltyDom _).2
    · have heq : |qLaw (Θ t)| / ε₂ (Θ t) =
          invDerivPenalty w₂ μ₂ (ε₂ (Θ t) * |nu2 k₁ k₂ k₃ k₄ k₅ (Θ t)|) := by
        dsimp [qLaw]; rw [optimalPitchRateLaw_def, abs_mul, abs_neg,
          abs_of_pos (hε₂.pos_domainD (hΘ.1 t ht)), abs_optimalGain hμ₂,
          abs_mul, abs_of_pos (hε₂.pos_domainD (hΘ.1 t ht))]
        field_simp [(hε₂.pos_domainD (hΘ.1 t ht)).ne']
      rw [heq]; exact (hμ₂.invDerivPenalty_mem_penaltyDom _).2
    · have heq : |rLaw (Θ t)| / ε₃ (Θ t) =
          invDerivPenalty w₃ μ₃ (ε₃ (Θ t) * |nu3 k₁ k₂ k₃ k₄ k₅ (Θ t)|) := by
        dsimp [rLaw]; rw [optimalRegYawRateLaw_def, abs_mul, abs_neg,
          abs_of_pos (hε₃.pos_domainD (hΘ.1 t ht)), abs_optimalGain hμ₃,
          abs_mul, abs_of_pos (hε₃.pos_domainD (hΘ.1 t ht))]
        field_simp [(hε₃.pos_domainD (hΘ.1 t ht)).ne']
      rw [heq]; exact (hμ₃.invDerivPenalty_mem_penaltyDom _).2
  have hS_cont : ContinuousOn
      (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
        (Θ t) (vLaw (Θ t)) (qLaw (Θ t)) (rLaw (Θ t))) (Ici t₀) := by
    let Vdot := fun t ↦ -(nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (vLaw (Θ t) / Θ t 0) +
      nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * qLaw (Θ t) + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rLaw (Θ t))
    have hEq : EqOn
        (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
          (Θ t) (vLaw (Θ t)) (qLaw (Θ t)) (rLaw (Θ t))) Vdot (Ici t₀) := fun t ht ↦ by
      have hv := (vdot_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
        hμ₁ hμ₂ hμ₃ (hΘ.1 t ht).1 (hε₁.pos_domainD (hΘ.1 t ht)) (hε₂.pos_domainD (hΘ.1 t ht))
        (hε₃.pos_domainD (hΘ.1 t ht))).2.1
      dsimp [Vdot, vLaw, qLaw, rLaw]; linarith
    refine ContinuousOn.congr ?_ hEq
    have hcont_fb := continuousOn_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
      (k₅ := k₅) hμ₁ hμ₂ hμ₃ hε₁.continuousOn_domainD hε₂.continuousOn_domainD
      hε₃.continuousOn_domainD
    have hΘ_cont : ContinuousOn Θ (Ici t₀) := fun t ht ↦ (hΘ.2 t ht).continuousWithinAt
    have hsub := domainD_subset_domainSigma.trans domainSigma_subset_openCylinderOmega
    have hnu1 := ((continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub).comp hΘ_cont hΘ.1
    have hnu2 := ((continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono hsub).comp hΘ_cont hΘ.1
    have hnu3 := ((continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono hsub).comp hΘ_cont hΘ.1
    have hv_t := hcont_fb.1.comp hΘ_cont hΘ.1
    have hq_t := hcont_fb.2.1.comp hΘ_cont hΘ.1
    have hr_t := hcont_fb.2.2.1.comp hΘ_cont hΘ.1
    have hp0 := ((PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn).comp hΘ_cont
      (fun _ _ ↦ mem_univ _)
    exact (((hnu1.mul (hv_t.div hp0 fun t ht ↦ (hΘ.1 t ht).1.ne')).add (hnu2.mul hq_t)).add
      (hnu3.mul hr_t)).neg
  have hint : ∀ T ≥ t₀, IntervalIntegrable
      (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
        (Θ t) (vLaw (Θ t)) (qLaw (Θ t)) (rLaw (Θ t))) volume t₀ T := fun T hT ↦
    (hS_cont.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hgas := isGASOnD_optimalFeedback hk₁ hk₂ hk₃ hk₄ hk₅ hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃
  obtain ⟨_, _, _, _, β, hβ, hβ_bound⟩ := hgas
  have hΘ_zero : Tendsto (fun t ↦ metricGaugeD (Θ t)) atTop (𝓝 0) := by
    have hlimβ : Tendsto (fun t ↦ β (metricGaugeD (Θ t₀)) (t - t₀)) atTop (𝓝 0) :=
      (hβ.tendsto_right (metricGaugeD_nonneg _)).comp
        (tendsto_id.atTop_add tendsto_const_nhds)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ metricGaugeD_nonneg _)
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hβ_bound t₀ Θ hΘ t ht) hlimβ
  obtain ⟨_, c₂, _, _, hsand⟩ := sphericalCLF_quadratic_sandwich hk₁ hk₂ hk₃ hk₄ hk₅
  have hV_zero : Tendsto (fun t ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t)) atTop (𝓝 0) := by
    have hc₂_zero : Tendsto (fun t ↦ c₂ * (metricGaugeD (Θ t)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hΘ_zero.pow 2))
    refine squeeze_zero' (Eventually.of_forall fun t ↦ by rw [sphericalCLF_def]; positivity)
      ?_ hc₂_zero
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hsand (Θ t) (domainD_subset_domainSigma (hΘ.1 t ht))).2
  refine ⟨hadm, hint, ?_⟩
  have heq_ev : ∀ᶠ T in atTop,
      (∫ t in t₀..T, stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
        (Θ t) (vLaw (Θ t)) (qLaw (Θ t)) (rLaw (Θ t))) =
      sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) - sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T) := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    have heq := intervalIntegral_vdot_eq_sub hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hint le_rfl hT
    have hneg : ∀ t ∈ uIcc t₀ T,
        stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃
          (Θ t) (vLaw (Θ t)) (qLaw (Θ t)) (rLaw (Θ t)) =
        -(nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (vLaw (Θ t) / Θ t 0) +
          nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * qLaw (Θ t) +
          nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rLaw (Θ t)) := fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      have hv := (vdot_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
        hμ₁ hμ₂ hμ₃ (hΘ.1 t ht.1).1 (hε₁.pos_domainD (hΘ.1 t ht.1))
        (hε₂.pos_domainD (hΘ.1 t ht.1)) (hε₃.pos_domainD (hΘ.1 t ht.1))).2.1
      dsimp [vLaw, qLaw, rLaw]; linarith
    rw [intervalIntegral.integral_congr hneg, intervalIntegral.integral_neg, heq]
    ring
  refine Tendsto.congr' (EventuallyEq.symm heq_ev) ?_
  simpa only [sub_zero] using tendsto_const_nhds.sub hV_zero

/-- **Global Optimality Uniqueness Characterization**: an admissible input triple `(v, q, r̃)` on
`[t₀, ∞)` inside `domainD` attains total cost `V(Θ(t₀))` if and only if
`(v t, q t, r̃ t) = (v*(Θ t), q*(Θ t), r̃*(Θ t))` almost everywhere on `Ici t₀`. -/
theorem hasTotalCost_eq_clf_iff_optimalFeedback
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {t₀ : ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ}
    (hadm : IsAdmissibleInput w₁ w₂ w₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde)
    (hint : ∀ T ≥ t₀, IntervalIntegrable
      (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t))
      volume t₀ T) :
    HasTotalCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde
        (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀)) ↔
      ∀ᵐ t ∂(volume.restrict (Ici t₀)),
        v t = optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ (Θ t) ∧
        q t = optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ (Θ t) ∧
        rTilde t = optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ (Θ t) := by
  let S := fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t)
  let Vdot := fun t ↦ nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) +
    nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t
  let D := fun t ↦ S t + Vdot t
  have hD_nn : ∀ t ≥ t₀, 0 ≤ D t := fun t ht ↦ by
    have hge := (stageCost_ge_neg_vdot (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
      hμ₁ hμ₂ hμ₃ (hadm.1 t ht).1 (hε₁.pos_domainD (hadm.1 t ht))
      (hε₂.pos_domainD (hadm.1 t ht)) (hε₃.pos_domainD (hadm.1 t ht))
      (hadm.2.2.1 t ht) (hadm.2.2.2.1 t ht) (hadm.2.2.2.2 t ht)).1
    dsimp [D, S, Vdot]; linarith
  have hD_zero_iff : ∀ t ≥ t₀, D t = 0 ↔
      v t = optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ (Θ t) ∧
      q t = optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ (Θ t) ∧
      rTilde t = optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ (Θ t) := fun t ht ↦ by
    have hiff := (stageCost_ge_neg_vdot (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
      hμ₁ hμ₂ hμ₃ (hadm.1 t ht).1 (hε₁.pos_domainD (hadm.1 t ht))
      (hε₂.pos_domainD (hadm.1 t ht)) (hε₃.pos_domainD (hadm.1 t ht))
      (hadm.2.2.1 t ht) (hadm.2.2.2.1 t ht) (hadm.2.2.2.2 t ht)).2
    dsimp [D, S, Vdot]
    rw [show S t + Vdot t = 0 ↔ S t = -Vdot t by constructor <;> intro h <;> linarith]
    exact hiff
  have hint_D : ∀ T ≥ t₀, IntervalIntegrable D volume t₀ T := fun T hT ↦ by
    have hint_Vdot : IntervalIntegrable Vdot volume t₀ T := by
      have hmeas : AEStronglyMeasurable Vdot (volume.restrict (uIoc t₀ T)) := by
        have hV_deriv : ∀ t ≥ t₀,
            HasDerivWithinAt (sphericalCLF k₁ k₂ k₃ k₄ k₅ ∘ Θ) (Vdot t) (Ici t₀) t :=
          fun t ht ↦ hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
            (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hadm.1 t ht)))
            (hadm.2.1 t ht)
        refine (measurable_deriv (sphericalCLF k₁ k₂ k₃ k₄ k₅ ∘ Θ)).aestronglyMeasurable.congr ?_
        rw [uIoc_of_le hT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ((hV_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).deriv
      refine (hint T hT).mono_fun hmeas ?_
      rw [uIoc_of_le hT]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsc_nn := stageCost_nonneg (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (k₅ := k₅)
        hμ₁ hμ₂ hμ₃ (hadm.1 t ht.1.le).1
        (hε₁.pos_domainD (hadm.1 t ht.1.le)) (hε₂.pos_domainD (hadm.1 t ht.1.le))
        (hε₃.pos_domainD (hadm.1 t ht.1.le)) (hadm.2.2.1 t ht.1.le)
        (hadm.2.2.2.1 t ht.1.le) (hadm.2.2.2.2 t ht.1.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
      exact abs_vdot_le_stageCost hμ₁ hμ₂ hμ₃ (hadm.1 t ht.1.le).1
        (hε₁.pos_domainD (hadm.1 t ht.1.le)) (hε₂.pos_domainD (hadm.1 t ht.1.le))
        (hε₃.pos_domainD (hadm.1 t ht.1.le)) (hadm.2.2.1 t ht.1.le)
        (hadm.2.2.2.1 t ht.1.le) (hadm.2.2.2.2 t ht.1.le)
    exact (hint T hT).add hint_Vdot
  constructor
  · intro hJ
    have hlimV := tendsto_sphericalCLF_zero_of_hasTotalCost hk₁ hk₂ hk₃ hk₄ hk₅
      hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hJ
    have hlim_D : Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, D t) atTop (𝓝 0) := by
      have heq : ∀ᶠ T in atTop,
          (∫ t in t₀..T, D t) =
            (∫ t in t₀..T, S t) -
              (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) - sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T)) := by
        filter_upwards [eventually_ge_atTop t₀] with T hT
        exact intervalIntegral_vdot_add_stageCost hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hint hT
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hc : Tendsto (fun _ : ℝ ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀)) atTop
          (𝓝 (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀))) := tendsto_const_nhds
      have hsub := hJ.2.sub (hc.sub hlimV)
      simpa only [sub_sub_cancel_left, sub_zero, sub_self] using hsub
    have hD_int0 : ∀ T ≥ t₀, ∫ t in t₀..T, D t = 0 := fun T hT ↦ by
      have hmono : MonotoneOn (fun U ↦ ∫ t in t₀..U, D t) (Ici t₀) := fun a ha b hb hab ↦ by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_D a ha)
          ((hint_D a ha).symm.trans (hint_D b hb))
        have hnn : 0 ≤ ∫ t in a..b, D t := intervalIntegral.integral_nonneg hab fun t ht ↦
          hD_nn t (ha.trans ht.1)
        linarith
      have hle0 : ∫ t in t₀..T, D t ≤ 0 := ge_of_tendsto hlim_D (by
        filter_upwards [eventually_ge_atTop T] with U hU
        exact hmono hT (hT.trans hU) hU)
      have hge0 : 0 ≤ ∫ t in t₀..T, D t := intervalIntegral.integral_nonneg hT fun t ht ↦
        hD_nn t ht.1
      linarith
    have hD_ae : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioc t₀ (t₀ + (n : ℝ)))), D t = 0 := fun n ↦ by
      have hle : t₀ ≤ t₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnn : ∀ᵐ t ∂(volume.restrict (Ioc t₀ (t₀ + (n : ℝ)))), 0 ≤ D t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hD_nn t ht.1.le
      have hint_set : IntegrableOn D (Ioc t₀ (t₀ + (n : ℝ))) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hint_D _ hle)
      have hzero : ∫ t in Ioc t₀ (t₀ + (n : ℝ)), D t = 0 := by
        rw [← intervalIntegral.integral_of_le hle]
        exact hD_int0 _ hle
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hint_set).mp hzero
    have hIci_union : Ici t₀ = {t₀} ∪ ⋃ n : ℕ, Ioc t₀ (t₀ + (n : ℝ)) := by
      ext t; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_iUnion, mem_Ioc]
      constructor
      · intro ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact Or.inl rfl
        · right
          obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀)
          exact ⟨n, hlt, by linarith⟩
      · rintro (rfl | ⟨n, hlt, _⟩)
        · exact le_rfl
        · exact hlt.le
    rw [hIci_union, Measure.restrict_union (by simp [disjoint_singleton_left])
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc)]
    simp only [ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.restrict_singleton, show (volume {t₀} : ENNReal) = 0 from measure_singleton t₀]
      simp
    · rw [ae_restrict_iUnion_iff (fun _ ↦ Ioc t₀ _)]
      intro n
      filter_upwards [hD_ae n, ae_restrict_mem measurableSet_Ioc] with t hDt ht
      exact (hD_zero_iff t ht.1.le).mp hDt
  · intro hae
    have hS_eq_sub : ∀ T ≥ t₀,
        ∫ t in t₀..T, S t = sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) -
          sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T) := fun T hT ↦ by
      have hD_zero : ∀ᵐ t ∂(volume.restrict (uIoc t₀ T)), D t = 0 := by
        rw [uIoc_of_le hT]
        have hsub : Ioc t₀ T ⊆ Ici t₀ := fun _ h ↦ h.1.le
        have hae' : ∀ᵐ t ∂(volume.restrict (Ioc t₀ T)),
            v t = optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ (Θ t) ∧
            q t = optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ (Θ t) ∧
            rTilde t = optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ (Θ t) :=
          ae_restrict_of_ae_restrict_of_subset hsub hae
        filter_upwards [hae', ae_restrict_mem measurableSet_Ioc] with t ht hmem
        exact (hD_zero_iff t hmem.1.le).mpr ht
      have hIntD0 : ∫ t in t₀..T, D t = 0 := by
        rw [intervalIntegral.integral_of_le hT]
        exact integral_eq_zero_of_ae (uIoc_of_le hT ▸ hD_zero)
      have heq := intervalIntegral_vdot_add_stageCost hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hint hT
      linarith
    have hS_nn : ∀ t ≥ t₀, 0 ≤ S t := fun t ht ↦
      stageCost_nonneg hμ₁ hμ₂ hμ₃ (hadm.1 t ht).1 (hε₁.pos_domainD (hadm.1 t ht))
        (hε₂.pos_domainD (hadm.1 t ht)) (hε₃.pos_domainD (hadm.1 t ht))
        (hadm.2.2.1 t ht) (hadm.2.2.2.1 t ht) (hadm.2.2.2.2 t ht)
    have hmono : MonotoneOn (fun T ↦ ∫ t in t₀..T, S t) (Ici t₀) := fun a ha b hb hab ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint a ha)
        ((hint a ha).symm.trans (hint b hb))
      have hnn : 0 ≤ ∫ t in a..b, S t := intervalIntegral.integral_nonneg hab fun t ht ↦
        hS_nn t (ha.trans ht.1)
      linarith
    have hbdd : ∀ T ≥ t₀, ∫ t in t₀..T, S t ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) := fun T hT ↦ by
      rw [hS_eq_sub T hT]
      have hV_nn : 0 ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ T) := by rw [sphericalCLF_def]; positivity
      linarith
    have hlim_ex : ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in t₀..T, S t) atTop (𝓝 J) := by
      let J := sSup ((fun T ↦ ∫ t in t₀..T, S t) '' Ici t₀)
      refine ⟨J, ?_⟩
      have hne : ((fun T ↦ ∫ t in t₀..T, S t) '' Ici t₀).Nonempty := ⟨_, t₀, le_rfl, rfl⟩
      have hba : BddAbove ((fun T ↦ ∫ t in t₀..T, S t) '' Ici t₀) :=
        ⟨sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀), by rintro _ ⟨T, hT, rfl⟩; exact hbdd T hT⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨y, ⟨T₀, hT₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self J hε)
      refine ⟨T₀, fun T hT ↦ ?_⟩
      have hle_J : ∫ t in t₀..T, S t ≤ J := le_csSup hba ⟨T, hT₀.trans hT, rfl⟩
      have hge_y : ∫ t in t₀..T₀, S t ≤ ∫ t in t₀..T, S t := hmono hT₀ (hT₀.trans hT) hT
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨J, hJ_lim⟩ := hlim_ex
    have hJ : HasTotalCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ t₀ Θ v q rTilde J :=
      ⟨hint, hJ_lim⟩
    have hJ_ge : sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) ≤ J :=
      hasTotalCost_ge_clf hk₁ hk₂ hk₃ hk₄ hk₅ hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₃ hadm hJ
    have hJ_le : J ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) :=
      le_of_tendsto hJ_lim (eventually_ge_atTop t₀ |>.mono fun T hT ↦ hbdd T hT)
    have hJ_eq : J = sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) := le_antisymm hJ_le hJ_ge
    exact hJ_eq ▸ hJ

end GlobalOptimality

end Papers.arxiv_2609_36212
